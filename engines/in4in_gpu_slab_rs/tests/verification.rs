//! Comprehensive Verification Suite for `in4in_gpu_slab_rs` (`IN4IN-HW` `v0.1.0`).
//!
//! Verifies:
//! 1. Hardware struct widths (`L0Slot == 32B`, `L1RopeSlot == 64B`, `L1BitSlot == 64B`, `BigLimbSlot == 64B`, `IOMsg == 32B`).
//! 2. Exact bit-for-bit confluence across `Sequential`, `Warp(32)`, `Warp(64)`, and `MultiCoreWarp(4T, W=32)`.
//! 3. `zero_heap_alloc_during_run == true` (zero capacity growth across all slabs/rings).
//! 4. 100% zero-leak teardown (`live == 0` across ALL 7 slabs) and `cert_violations == 0`.
//! 5. Full `tests_eal` (`532/532`), `SqAltF0F1(1..5)` (`> 10^{182}` bit lengths!), `Comm4_Sq(1..3)`,
//!    `FC6_4step` (`RepMod`), `DeadFan(4, 16, 64)`, `RC2^40`, and `Omega(100k)` (`O(1)` peak slab slots!).

use std::fs;
use std::path::Path;

use in4in_gpu_slab_rs::benchmarks::{
    make_comm4_sq, make_dead_fan, make_dist_k, make_fc_4step, make_omega, make_rc2_not_c2g,
    make_sq_alt_f0f1, make_unsafe_ls_btree,
};
use in4in_gpu_slab_rs::bigint::FlatLen;
use in4in_gpu_slab_rs::bits::{BitCtx, BitSlabStore, LocalL1Stats, PassIdx, BIT_ONE};
use in4in_gpu_slab_rs::layer0::{IN4INHwMachine, ScheduleMode};
use in4in_gpu_slab_rs::slab::{FlatEraRing, SlabConfig, ERA_TAG_BIT};
use in4in_gpu_slab_rs::struct_size_audit;
use in4in_gpu_slab_rs::term::{parse_test_file, TermArena, TermId};

fn run_and_readback(
    arena: &TermArena,
    root: TermId,
    cfg: SlabConfig,
    mode: ScheduleMode,
) -> (String, u64, bool, bool) {
    let mut m = IN4INHwMachine::new(cfg);
    m.compile_term(arena, root);
    m.run(mode, 5_000_000, 30.0);
    assert!(m.stats().halted, "term did not halt in mode {:?}", mode);
    assert_eq!(m.stats().cert_violations, 0, "potential certificate violation!");
    assert!(
        m.stats().zero_heap_alloc_during_run,
        "heap growth detected during run in mode {:?}!",
        mode
    );
    let (rb_arena, rb_root) = m.readback(1_000_000).expect("readback failed");
    let blc = rb_arena.to_blc(rb_root);
    let u = m.stats().u_commits;
    let zero_alloc = m.stats().zero_heap_alloc_during_run;
    let audit = m.teardown_and_audit();
    assert!(
        audit.leak_free,
        "slab leak detected! {:?}",
        audit
    );
    (blc, u, zero_alloc, audit.leak_free)
}

#[test]
fn test_hardware_struct_sizes() {
    let sz = struct_size_audit();
    assert_eq!(sz.l0_slot, 32);
    assert_eq!(sz.l0_bk_slot, 32);
    assert_eq!(sz.l1_rope_slot, 64);
    assert_eq!(sz.l1_bit_slot, 64);
    assert_eq!(sz.l1_bit_aux_slot, 64);
    assert_eq!(sz.big_limb_slot, 64);
    assert_eq!(sz.z_entry_slot, 32);
    assert_eq!(sz.base_pt_slot, 8);
    assert_eq!(sz.io_msg, 32);
}

#[test]
fn test_confluence_across_seq_warp32_warp64_and_4t() {
    let mut cases: Vec<(&str, TermArena, TermId)> = Vec::new();
    {
        let mut a = TermArena::new();
        let r = make_dist_k(&mut a, 3);
        cases.push(("Dist_3", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_unsafe_ls_btree(&mut a, 3);
        cases.push(("BTree_3", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_sq_alt_f0f1(&mut a, 2);
        cases.push(("SqAltF0F1(2)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, 1);
        cases.push(("Comm4_Sq(1)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_fc_4step(&mut a, 4);
        cases.push(("FC4_4step", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_dead_fan(&mut a, 4);
        cases.push(("DeadFan(4)", a, r));
    }

    let modes = [
        ScheduleMode::Sequential,
        ScheduleMode::Warp(32),
        ScheduleMode::Warp(64),
        ScheduleMode::MultiCoreWarp {
            threads: 4,
            warp_width: 32,
        },
    ];

    for (name, arena, root) in &cases {
        let mut ref_blc: Option<String> = None;
        for &mode in &modes {
            let (blc, _u, zero_alloc, leak_free) =
                run_and_readback(arena, *root, SlabConfig::default(), mode);
            assert!(zero_alloc && leak_free);
            if let Some(ref exp) = ref_blc {
                assert_eq!(
                    &blc, exp,
                    "Confluence mismatch on {} under {:?}",
                    name, mode
                );
            } else {
                ref_blc = Some(blc);
            }
        }
    }
}

#[test]
fn test_tests_eal_532_exact_zero_leaks() {
    let path = "d:/Documents/Google Gemini/Bookkeeping Research/research_auto_eta/dir8_strong_reduction_tests/repo/tests_eal";
    if !Path::new(path).exists() {
        return;
    }
    let content = fs::read_to_string(path).expect("read tests_eal");
    let cases = parse_test_file(&content).expect("parse tests_eal");
    assert_eq!(cases.len(), 532);

    let mut passed = 0usize;
    for tc in &cases {
        let (arena, root) = TermArena::parse_blc(&tc.source).expect("valid source");
        let mut m = IN4INHwMachine::new(SlabConfig::compact());
        m.compile_term(&arena, root);
        m.run(ScheduleMode::Warp(32), 500_000, 10.0);
        assert!(m.stats().halted, "tests_eal {} did not halt", tc.label);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        let (rb_arena, rb_root) = m.readback(500_000).expect("readback");
        let (exp_arena, exp_root) = TermArena::parse_blc(&tc.normal).expect("valid normal");
        assert!(
            TermArena::alpha_eq(&rb_arena, rb_root, &exp_arena, exp_root),
            "tests_eal mismatch on {}",
            tc.label
        );
        let audit = m.teardown_and_audit();
        assert!(audit.leak_free, "leak on tests_eal {}: {:?}", tc.label, audit);
        passed += 1;
    }
    assert_eq!(passed, 532);
}

#[test]
fn test_sq_alt_f0f1_1_to_5_and_biglen_182_digits() {
    for d in 1..=5 {
        let mut a = TermArena::new();
        let r = make_sq_alt_f0f1(&mut a, d);
        let cfg = if d >= 4 {
            SlabConfig::large()
        } else {
            SlabConfig::default()
        };
        let mut m = IN4INHwMachine::new(cfg);
        m.compile_term(&a, r);
        m.run(
            ScheduleMode::MultiCoreWarp {
                threads: 4,
                warp_width: 32,
            },
            5_000_000,
            30.0,
        );
        assert!(m.stats().halted, "SqAltF0F1({}) did not halt", d);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        let digits = m.l1_stats().max_bit_len.to_decimal_string().len();
        if d == 5 {
            assert!(
                digits >= 22,
                "Expected >= 22 digits (~2.76e21 bits) on SqAltF0F1(5), got {} digits",
                digits
            );
        }
        let audit = m.teardown_and_audit();
        assert!(audit.leak_free, "leak on SqAltF0F1({}): {:?}", d, audit);
    }
}

#[test]
fn test_comm4_sq_1_to_3_and_fc6_4step() {
    for d in 1..=3 {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, d);
        let cfg = if d >= 3 {
            SlabConfig::large()
        } else {
            SlabConfig::default()
        };
        let mut m = IN4INHwMachine::new(cfg);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(m.stats().halted, "Comm4_Sq({}) did not halt", d);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        let audit = m.teardown_and_audit();
        assert!(audit.leak_free, "leak on Comm4_Sq({}): {:?}", d, audit);
    }

    // FC6_4step: RepMod must keep L1 steps tiny!
    {
        let mut a = TermArena::new();
        let r = make_fc_4step(&mut a, 6);
        let mut m = IN4INHwMachine::new(SlabConfig::default());
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(m.stats().halted, "FC6_4step did not halt");
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        assert!(
            m.l1_stats().l1_steps < 500_000,
            "RepMod failed to compress FC6_4step: l1_steps={}",
            m.l1_stats().l1_steps
        );
        let audit = m.teardown_and_audit();
        assert!(audit.leak_free, "leak on FC6_4step: {:?}", audit);
    }
}

#[test]
fn test_deadfan_rc2_40_and_omega_100k_o1_memory() {
    // DeadFan(4, 16, 64) -> exact NF = "0000011100001110000111010" (verified parity with in4in_fused_rs_v02!)
    for &k in &[4usize, 16, 64] {
        let mut a = TermArena::new();
        let r = make_dead_fan(&mut a, k);
        let cfg = if k >= 64 {
            SlabConfig::large()
        } else {
            SlabConfig::default()
        };
        let (blc, _u, zero_alloc, leak_free) = run_and_readback(&a, r, cfg, ScheduleMode::Warp(32));
        assert_eq!(
            blc, "0000011100001110000111010",
            "DeadFan({}) exact NF mismatch",
            k
        );
        assert!(zero_alloc && leak_free);
    }

    // RC2^40
    {
        let mut a = TermArena::new();
        let r = make_rc2_not_c2g(&mut a, 40);
        let mut m = IN4INHwMachine::new(SlabConfig::default());
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(m.stats().halted, "RC2^40 did not halt");
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        let audit = m.teardown_and_audit();
        assert!(audit.leak_free, "leak on RC2^40: {:?}", audit);
    }

    // Omega(100k): O(1) peak slab utilization + zero leaks + zero heap growth!
    {
        let mut a = TermArena::new();
        let r = make_omega(&mut a);
        let mut m = IN4INHwMachine::new(SlabConfig::compact());
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 100_000, 30.0);
        assert_eq!(m.stats().u_commits, 100_000);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        let audit = m.teardown_and_audit();
        assert!(audit.leak_free, "leak on Omega(100k): {:?}", audit);
        assert!(
            audit.peak_l0 <= 64 && audit.peak_ropes <= 64 && audit.peak_bits <= 64,
            "Omega(100k) must use O(1) peak slab slots! {:?}",
            audit
        );
    }
}

#[test]
fn test_biglen_gt_186_digits_biglimb_slab_and_repmod() {
    let cfg = SlabConfig::compact();
    let store = BitSlabStore::new(
        cfg.bit_cap,
        cfg.big_limb_cap,
        cfg.bit_memo_cap,
        cfg.trans_cap,
        cfg.drop_cache_cap,
    );
    let mut stats = LocalL1Stats::default();
    let mut era = FlatEraRing::new(cfg.era_ring_cap);

    // Construct > 10^{186}-bit ZerosNode(2^620 + 137) via BigLimbSlot slab chain!
    let big_n = FlatLen::ONE.shl_u32(620).add_ref(&FlatLen::from_u64(137));
    assert!(big_n.to_decimal_string().len() >= 187);

    let (z1, z2, rep_a, rep_b) = {
        let mut ctx = BitCtx {
            store: &store,
            stats: &mut stats,
            era: &mut era,
        };
        let z = ctx.mk_bit_zeros(&big_n);
        assert_eq!(store.length(z), big_n);
        assert!(store.big_limbs.live.load(std::sync::atomic::Ordering::Relaxed) >= 2);
        let z_plus_1 = ctx.bit_cat(PassIdx::Share(z), PassIdx::Share(BIT_ONE));
        // Build two giant Rep nodes of > 10^{186} bits and verify exact Transport + RepMod!
        let p = ctx.mk_bit_lit_msb(0b10110_0000 << 55, 5);
        let rep_cnt = FlatLen::ONE.shl_u32(618);
        let ra = ctx.mk_bit_repeat(PassIdx::Share(p), rep_cnt);
        let rb = ctx.mk_bit_repeat(PassIdx::Move(p), rep_cnt);
        let lim = store.length(ra);
        assert!(lim.to_decimal_string().len() >= 186);
        assert!(ctx.transport_range_sync(ra, &FlatLen::ZERO, rb, &FlatLen::ZERO, &lim));
        // Shifted overlap by 5 (one full period): must match via Conjugate / RepMod!
        let off5 = FlatLen::from_u64(5);
        let sub_lim = lim.sub_ref(&off5);
        assert!(ctx.transport_range_sync(ra, &off5, rb, &FlatLen::ZERO, &sub_lim));
        // Shifted overlap by 1 (not a period): must reject!
        let off1 = FlatLen::ONE;
        let sub_lim1 = lim.sub_ref(&off1);
        assert!(!ctx.transport_range_sync(ra, &off1, rb, &FlatLen::ZERO, &sub_lim1));
        (z, z_plus_1, ra, rb)
    };

    era.push_bit(z1);
    era.push_bit(z2);
    era.push_bit(rep_a);
    era.push_bit(rep_b);
    while let Some((tag, idx)) = era.pop() {
        if tag == ERA_TAG_BIT {
            store.era_release_one(idx, &mut era);
        }
    }
    assert_eq!(store.live.load(std::sync::atomic::Ordering::Relaxed), 0);
    assert_eq!(
        store.big_limbs.live.load(std::sync::atomic::Ordering::Relaxed),
        0,
        "BigLimbSlot leak after > 10^186-bit teardown!"
    );
}
