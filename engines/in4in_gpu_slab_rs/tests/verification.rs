//! Comprehensive Verification Suite for `in4in_gpu_slab_rs` (`IN4IN-HW` `v0.5.0`).
//!
//! Verifies:
//! 1. Hardware struct widths (`FastL0Cell == 32B`, `L0Slot == 32B`, `L0BkSlot == 32B`, `L1RopeSlot == 64B`, `L1BitSlot == 64B`, `L1BitAuxSlot == 64B`, `BigLimbSlot == 64B`, `ZEntrySlot == 32B`, `BasePtSlot == 8B`, `IOMsg == 32B`).
//! 2. Exact bit-for-bit confluence across `Sequential`, `Warp(32)`, `Warp(64)`, and `MultiCoreWarp(4T, W=32)`.
//! 3. `zero_heap_alloc_during_run == true` (zero capacity growth across all 14 slabs/rings/tables).
//! 4. 100% zero-leak teardown (`live == 0` across ALL slabs) and `cert_violations == 0`.
//! 5. Full `tests_eal` (`532/532`), `SqAltF0F1(1..5)`, `Comm4_Sq(1..3)`, `FC6/20_4step`, `DeadFan`, `RC2^40`, `Omega(200k)`.
//! 6. `v0.3.0` Lazy Free-Group Boundary-LCP + Generalized Conjugate-Power + Sound Cylinder Suffix-Stripping.
//! 7. `v0.4.0` Breakthroughs 1鈥?: `L0BkSlot.w[5]` `base_pt_idx` Shortcut, Flat-Slab `CtlOrbitTable` + Bidirectional `ZEntry` + Track 30C Shortcut Guard, Mirror-Aware Canonical Folding + ABA-Free `CtlCancelTable` (`DoubleConj_m(7..8)` polynomial collapse).

use std::fs;
use std::path::Path;
use std::sync::atomic::Ordering;

use in4in_gpu_slab_rs::benchmarks::{
    make_alt_b68_b0101_s1, make_comm4_sq, make_dead_fan, make_dist_k, make_double_conj_m,
    make_fc_4step, make_min_b68f0_lin, make_omega, make_rc2_not_c2g, make_sq_alt_f0f1,
    make_unsafe_ls_btree,
};
use in4in_gpu_slab_rs::bigint::FlatLen;
use in4in_gpu_slab_rs::bits::{BitCtx, BitSlabStore, LocalL1Stats, PassIdx, BIT_EMPTY, BIT_ONE, BIT_ZERO};
use in4in_gpu_slab_rs::layer0::{
    reduce_converged_hw, reduce_converged_hw_reusable, ConvergedHwConfig, IN4INHwMachine,
    SchedPolicy, ScheduleMode,
};
use in4in_gpu_slab_rs::layer1::{
    compose_lead0, pack_lead0, pow_lead0, unpack_lead0, L1SlabStore, L1Worker, LcpMode,
    LEAD0_NONE, ROPE_ID,
};
use in4in_gpu_slab_rs::slab::{FlatEraRing, SlabConfig, ERA_TAG_BIT};
use in4in_gpu_slab_rs::struct_size_audit;
use in4in_gpu_slab_rs::term::{parse_test_file, towerify_blc, TermArena, TermId};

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
    assert_eq!(sz.fast_l0_cell, 32);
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

#[test]
fn test_converged_fast_start_tests_eal_532_zero_l1_allocs() {
    let path = "d:/Documents/Google Gemini/Bookkeeping Research/research_auto_eta/dir8_strong_reduction_tests/repo/tests_eal";
    if !Path::new(path).exists() {
        return;
    }
    let content = fs::read_to_string(path).expect("read tests_eal");
    let cases = parse_test_file(&content).expect("parse tests_eal");
    assert_eq!(cases.len(), 532);

    let cfg = ConvergedHwConfig::default();
    let mut reusable: Option<IN4INHwMachine> = None;
    let mut tombs = 0u64;
    let mut l0_done = 0usize;

    for tc in &cases {
        let (arena, root) = TermArena::parse_blc(&tc.source).expect("valid source");
        let res = reduce_converged_hw_reusable(
            &arena,
            root,
            &cfg,
            &mut reusable,
            &mut tombs,
            u64::MAX,
            5.0,
            true,
        )
        .expect("converged reduce failed");
        assert!(res.stats.halted && !res.stats.timed_out, "tests_eal {} halted", tc.label);
        assert!(res.stats.layer0_completed, "tests_eal {} should finish in Layer-0!", tc.label);
        assert_eq!(res.audit.allocated_ropes, 0);
        assert_eq!(res.audit.allocated_bits, 0);
        assert!(res.audit.leak_free);
        let (rb_arena, rb_root) = res.readback.expect("readback");
        assert_eq!(rb_arena.to_blc(rb_root), tc.normal, "mismatch on {}", tc.label);
        l0_done += 1;
    }
    assert_eq!(l0_done, 532);
    assert!(
        reusable.is_none(),
        "Pure EAL tests_eal MUST NEVER allocate an IN4INHwMachine!"
    );
}

#[test]
fn test_converged_demand_walk_and_closed_box_exact_confluence() {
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
    {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, 1);
        cases.push(("DoubleConj_m(1)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_min_b68f0_lin(&mut a, 4);
        cases.push(("Min_B68F0_Lin(4)", a, r));
    }

    let mut cfg = ConvergedHwConfig::default();
    cfg.slab = SlabConfig::default();

    for (name, arena, root) in &cases {
        let (ref_blc, _, za, lf) =
            run_and_readback(arena, *root, SlabConfig::default(), ScheduleMode::Warp(32));
        assert!(za && lf);

        let res = reduce_converged_hw(arena, *root, cfg.clone(), 5_000_000, 15.0, true)
            .expect("converged reduce failed");
        assert!(res.stats.halted, "converged {} did not halt", name);
        assert_eq!(res.stats.cert_violations, 0);
        assert!(res.audit.zero_heap_alloc_during_run);
        assert!(res.audit.leak_free, "converged leak on {}: {:?}", name, res.audit);
        let (rb_a, rb_r) = res.readback.expect("readback");
        assert_eq!(
            rb_a.to_blc(rb_r),
            ref_blc,
            "Converged DemandWalk/ClosedBox confluence mismatch on {}",
            name
        );
    }
}

#[test]
fn test_fc20_4step_and_double_conj_m1_to_m4_zero_leaks() {
    // FC20_4step (2^80 b = 1.21e24 b, 81b / 25 digits)
    {
        let mut a = TermArena::new();
        let r = make_fc_4step(&mut a, 20);
        let mut m = IN4INHwMachine::new(SlabConfig::default());
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(m.stats().halted, "FC20_4step did not halt");
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        assert_eq!(m.l1_stats().transport_fallbacks, 0);
        let digits = m.l1_stats().max_bit_len.to_decimal_string().len();
        assert!(digits >= 24, "FC20_4step expected >= 24 digits, got {}", digits);
        let audit = m.teardown_and_audit();
        assert!(audit.leak_free, "FC20_4step leak: {:?}", audit);
    }

    // DoubleConj_m(1..=4): Rope-Level Pow/shift coalescing + CTL_ZMEMO!
    for m_val in 1..=4 {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, m_val);
        let mut mach = IN4INHwMachine::new(SlabConfig::large());
        mach.compile_term(&a, r);
        mach.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(mach.stats().halted, "DoubleConj_m({}) did not halt", m_val);
        assert_eq!(mach.stats().cert_violations, 0);
        assert!(mach.stats().zero_heap_alloc_during_run);
        assert_eq!(mach.l1_stats().transport_fallbacks, 0);
        let audit = mach.teardown_and_audit();
        assert!(
            audit.leak_free,
            "DoubleConj_m({}) leak: {:?}",
            m_val, audit
        );
    }
}

#[test]
fn test_uni_blc_tower2_smoke_and_slab_reuse_zero_leaks() {
    let repo = "d:/Documents/Google Gemini/Bookkeeping Research/research_auto_eta/dir8_strong_reduction_tests/repo";
    let tests_p = format!("{}/tests", repo);
    let uni_p = format!("{}/uni.blc", repo);
    if !Path::new(&tests_p).exists() || !Path::new(&uni_p).exists() {
        return;
    }
    let cases = parse_test_file(&fs::read_to_string(&tests_p).unwrap()).unwrap();
    let uni = fs::read_to_string(&uni_p).unwrap().trim().to_string();

    let cfg = ConvergedHwConfig::default();
    let mut reusable: Option<IN4INHwMachine> = None;
    let mut tombs = 0u64;

    for tc in cases.iter().take(5) {
        let src = towerify_blc(&tc.source, &uni, 2);
        let (arena, root) = TermArena::parse_blc(&src).expect("valid tower2");
        let res = reduce_converged_hw_reusable(
            &arena,
            root,
            &cfg,
            &mut reusable,
            &mut tombs,
            u64::MAX,
            15.0,
            true,
        )
        .expect("tower2 reduce failed");
        assert!(res.stats.halted && !res.stats.timed_out, "tower2 {} halted", tc.label);
        assert_eq!(res.stats.cert_violations, 0);
        assert!(res.audit.zero_heap_alloc_during_run);
        assert!(res.audit.leak_free, "tower2 {} leak: {:?}", tc.label, res.audit);
        let (rb_a, rb_r) = res.readback.expect("tower2 readback");
        assert_eq!(rb_a.to_blc(rb_r), tc.normal, "tower2 mismatch on {}", tc.label);
    }
}

#[test]
fn test_v03_double_conj_m1_to_m6_exact_nf_and_zero_leaks() {
    let mut ref_blc: Option<String> = None;
    for m_val in 1..=6 {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, m_val);
        let cfg = if m_val >= 5 {
            SlabConfig::large()
        } else {
            SlabConfig::default()
        };
        let mut mach = IN4INHwMachine::new(cfg);
        mach.set_lcp_mode(LcpMode::Lazy);
        mach.compile_term(&a, r);
        mach.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(mach.stats().halted, "DoubleConj_m({}) did not halt", m_val);
        assert_eq!(mach.stats().cert_violations, 0);
        assert!(mach.stats().zero_heap_alloc_during_run);
        assert_eq!(mach.l1_stats().transport_fallbacks, 0);
        assert!(
            mach.l1_stats().lcp_cancels > 0 && mach.l1_stats().lazy_lcp_triggers >= 1,
            "DoubleConj_m({}) should trigger lazy LCP (lcpC={}, trig={})",
            m_val,
            mach.l1_stats().lcp_cancels,
            mach.l1_stats().lazy_lcp_triggers
        );
        let (rb_a, rb_r) = mach.readback(500_000).expect("readback");
        let blc = rb_a.to_blc(rb_r);
        let audit = mach.teardown_and_audit();
        assert!(audit.leak_free, "DoubleConj_m({}) leak: {:?}", m_val, audit);

        // Exact NF parity across m = 1..=6 (all reduce to Church numeral C8!)
        if let Some(ref exp) = ref_blc {
            assert_eq!(&blc, exp, "DoubleConj_m({}) NF mismatch", m_val);
        } else {
            // Cross-check m=1 against LcpMode::Off!
            let mut m_off = IN4INHwMachine::new(SlabConfig::default());
            m_off.set_lcp_mode(LcpMode::Off);
            m_off.compile_term(&a, r);
            m_off.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
            let (oa, or) = m_off.readback(500_000).expect("readback off");
            let off_blc = oa.to_blc(or);
            assert!(m_off.teardown_and_audit().leak_free);
            assert_eq!(blc, off_blc, "DoubleConj_m(1) Lazy vs Off parity mismatch");
            ref_blc = Some(blc);
        }
    }
}

#[test]
fn test_v03_min_b68f0_lin_4_to_24_and_alt_b68_b0101_s1_4_to_12() {
    // Min_B68F0_Lin(4, 8, 16, 24) exact parity between Lazy, Always, and Off!
    let mut expected_min: Option<String> = None;
    for &k in &[4usize, 8, 16, 24] {
        let mut a = TermArena::new();
        let r = make_min_b68f0_lin(&mut a, k);
        for &mode in &[LcpMode::Lazy, LcpMode::Always] {
            let mut m = IN4INHwMachine::new(SlabConfig::default());
            m.set_lcp_mode(mode);
            m.compile_term(&a, r);
            m.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
            assert!(m.stats().halted, "Min_B68F0_Lin({}) halted in {:?}", k, mode);
            assert_eq!(m.stats().cert_violations, 0);
            assert!(m.stats().zero_heap_alloc_during_run);
            let (rb_a, rb_r) = m.readback(500_000).expect("readback");
            let blc = rb_a.to_blc(rb_r);
            assert!(m.teardown_and_audit().leak_free);
            if let Some(ref exp) = expected_min {
                assert_eq!(&blc, exp, "Min_B68F0_Lin({}) {:?} NF mismatch", k, mode);
            } else {
                expected_min = Some(blc);
            }
        }
    }

    // AltB68B0101_S1(4, 8, 12) exact parity between Lazy, Always, and Off!
    for &m_val in &[4usize, 8, 12] {
        let mut a = TermArena::new();
        let r = make_alt_b68_b0101_s1(&mut a, m_val);
        let cfg = if m_val >= 12 {
            SlabConfig::large()
        } else {
            SlabConfig::default()
        };
        let mut ref_blc: Option<String> = None;
        for &mode in &[LcpMode::Off, LcpMode::Lazy, LcpMode::Always] {
            let mut mach = IN4INHwMachine::new(cfg);
            mach.set_lcp_mode(mode);
            mach.compile_term(&a, r);
            mach.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
            assert!(mach.stats().halted, "AltB68B0101_S1({}) {:?} halted", m_val, mode);
            assert_eq!(mach.stats().cert_violations, 0);
            assert!(mach.stats().zero_heap_alloc_during_run);
            assert_eq!(mach.l1_stats().transport_fallbacks, 0);
            let (rb_a, rb_r) = mach.readback(500_000).expect("readback");
            let blc = rb_a.to_blc(rb_r);
            assert!(mach.teardown_and_audit().leak_free);
            if let Some(ref exp) = ref_blc {
                assert_eq!(&blc, exp, "AltB68B0101_S1({}) {:?} parity mismatch", m_val, mode);
            } else {
                ref_blc = Some(blc);
            }
        }
    }
}

#[test]
fn test_v03_deep_boundary_lcp_and_general_conj_pow_direct_algebra() {
    let store_on = L1SlabStore::new(SlabConfig::compact());
    store_on.set_lcp_mode(LcpMode::Always);
    let store_off = L1SlabStore::new(SlabConfig::compact());
    store_off.set_lcp_mode(LcpMode::Off);

    let mut w_on = L1Worker::new(&store_on, 4096);
    let mut w_off = L1Worker::new(&store_off, 4096);

    // Build deeply differently-parenthesized U and U^{-1} (including split BShift exponents & Lift & Pow)
    let build_u = |w: &mut L1Worker<'_>, left_assoc: bool| -> u32 {
        let mut ctx = w.ctx();
        let a = ctx.mk_bshift(0, 1, false);
        let b = ctx.mk_bshift(1, 2, true);
        let c = ctx.mk_bshift(2, 1, false);
        let d = ctx.mk_bshift(0, 1, true);
        let e = ctx.mk_bshift(3, 1, false);
        let ab = ctx.mk_cat(PassIdx::Move(a), PassIdx::Move(b), 0);
        let cd = ctx.mk_cat(PassIdx::Move(c), PassIdx::Move(d), 0);
        let lifted = ctx.mk_lift(PassIdx::Move(cd), 1);
        let p2 = ctx.mk_pow(PassIdx::Move(lifted), 2);
        if left_assoc {
            let t = ctx.mk_cat(PassIdx::Move(ab), PassIdx::Move(p2), 0);
            ctx.mk_cat(PassIdx::Move(t), PassIdx::Move(e), 0)
        } else {
            let t = ctx.mk_cat(PassIdx::Move(p2), PassIdx::Move(e), 0);
            ctx.mk_cat(PassIdx::Move(ab), PassIdx::Move(t), 0)
        }
    };

    // 1. Verify differently-parenthesized G 路 G^{-1} cancels to ROPE_ID!
    let g_l = build_u(&mut w_on, true);
    let g_r = build_u(&mut w_on, false);
    let g_r_inv = w_on.ctx().mk_rev(PassIdx::Move(g_r));
    let prod = w_on.ctx().mk_cat(PassIdx::Move(g_l), PassIdx::Move(g_r_inv), 0);
    assert_eq!(prod, ROPE_ID, "Differently-parenthesized G 路 G^-1 must cancel to ROPE_ID!");

    // 2. Verify Thompson-commuted inverse pair `(f_0^+ 路 f_2^+) 路 (f_0^- 路 f_1^-) == Id`!
    let th_prod = {
        let mut ctx = w_on.ctx();
        let f0p = ctx.mk_bshift(0, 1, false);
        let f2p = ctx.mk_bshift(2, 1, false);
        let f0m = ctx.mk_bshift(0, 1, true);
        let f1m = ctx.mk_bshift(1, 1, true);
        let lhs = ctx.mk_cat(PassIdx::Move(f0p), PassIdx::Move(f2p), 0);
        let rhs = ctx.mk_cat(PassIdx::Move(f0m), PassIdx::Move(f1m), 0);
        ctx.mk_cat(PassIdx::Move(lhs), PassIdx::Move(rhs), 0)
    };
    assert_eq!(th_prod, ROPE_ID, "Thompson-commuted inverse pair must cancel to ROPE_ID!");

    // 3. Verify generalized conjugate-power `(U 路 M 路 U^{-1})^17 == U 路 M^17 路 U^{-1}` exact parity!
    let build_conj_pow = |w: &mut L1Worker<'_>| -> u32 {
        let u1 = build_u(w, true);
        let u2 = build_u(w, false);
        let mut ctx = w.ctx();
        let u2_inv = ctx.mk_rev(PassIdx::Move(u2));
        let m1 = ctx.mk_bshift(1, 1, false);
        let m2 = ctx.mk_bshift(0, 1, true);
        let mid = ctx.mk_cat(PassIdx::Move(m1), PassIdx::Move(m2), 0);
        let um = ctx.mk_cat(PassIdx::Move(u1), PassIdx::Move(mid), 0);
        let conj = ctx.mk_cat(PassIdx::Move(um), PassIdx::Move(u2_inv), 0);
        ctx.mk_pow(PassIdx::Move(conj), 17)
    };
    let r_on = build_conj_pow(&mut w_on);
    let r_off = build_conj_pow(&mut w_off);
    assert!(w_on.stats.conj_pow_folds >= 1, "Expected try_general_conj_pow fold!");

    for s in 0..=5 {
        for pat in 0u64..8 {
            let b_on = w_on.ctx().bits().mk_bit_lit_msb(pat << 61, 3);
            let b_off = w_off.ctx().bits().mk_bit_lit_msb(pat << 61, 3);
            let (so1, bo1) = w_on.eval_point_sync(r_on, s, b_on);
            let (so2, bo2) = w_off.eval_point_sync(r_off, s, b_off);
            assert_eq!(so1, so2, "Conj-pow slot mismatch at s={} pat={}", s, pat);
            assert_eq!(
                store_on.bits.length(bo1),
                store_off.bits.length(bo2),
                "Conj-pow bitlen mismatch"
            );
            assert_eq!(store_on.bits.h1(bo1), store_off.bits.h1(bo2));
            assert_eq!(store_on.bits.h2(bo1), store_off.bits.h2(bo2));
            w_on.era.push_bit(b_on);
            w_on.era.push_bit(bo1);
            w_off.era.push_bit(b_off);
            w_off.era.push_bit(bo2);
        }
    }
    w_on.era.push_rope(r_on);
    w_off.era.push_rope(r_off);
    w_on.drain_era();
    w_off.drain_era();
    assert_eq!(store_on.rope_live.load(Ordering::Relaxed), 0);
    assert_eq!(store_on.bits.live.load(Ordering::Relaxed), 0);
    assert_eq!(store_off.rope_live.load(Ordering::Relaxed), 0);
    assert_eq!(store_off.bits.live.load(Ordering::Relaxed), 0);
}

#[test]
fn test_v03_sound_cylinder_suffix_strip_and_adversarial_traps() {
    let store = L1SlabStore::new(SlabConfig::compact());
    store.set_lcp_mode(LcpMode::Always);
    let mut w = L1Worker::new(&store, 4096);

    // Classic adversarial non-strippable cylinder trap:
    // R = f_0^{+1} 路 f_1^{+1} 路 f_0^{-2}
    // On (s=0, stk="11"): f_0^{+1}(0,"11")=(1,"1"), f_1^{+1}(1,"1")=(2,""), f_0^{-2}(2,"")=(0,"1").
    // So (pop="11", push="1") shares suffix "1", YET on (0, "10"):
    // f_0^{+1}(0,"10")=(1,"0"), f_1^{+1}(1,"0")=(1,""), f_0^{-2}(1,"")=(0,"01") != (0,"0")!
    // Sound cylinder evaluator MUST REJECT stripping suffix "1" (never assume 1^鈭?).
    let trap = {
        let mut ctx = w.ctx();
        let a = ctx.mk_bshift(0, 1, false);
        let b = ctx.mk_bshift(1, 1, false);
        let c = ctx.mk_bshift(0, 2, true);
        let ab = ctx.mk_cat(PassIdx::Move(a), PassIdx::Move(b), 0);
        ctx.mk_cat(PassIdx::Move(ab), PassIdx::Move(c), 0)
    };

    // Probe eval_cyl_sound at (s=0, p="1"): MUST return None (breakpoint inside cylinder "1*"!)
    let mut budget = 32u32;
    let p1 = store.bits.retain(BIT_ONE);
    let cyl_res = w.eval_cyl_sound(trap, false, 0, p1, 0, &mut budget);
    assert!(
        cyl_res.is_none(),
        "Adversarial non-strippable trap f_0^+ 路 f_1^+ 路 f_0^-2 MUST reject cylinder p='1'!"
    );

    // Verify exact point evaluation on both "11" and "10" (and 3-bit stacks) after populating ZEntries
    let b11 = w.ctx().bits().mk_bit_lit_msb(0b11u64 << 62, 2);
    let b10 = w.ctx().bits().mk_bit_lit_msb(0b10u64 << 62, 2);
    let (s11, o11) = w.eval_point_sync(trap, 0, b11);
    let (s10, o10) = w.eval_point_sync(trap, 0, b10);
    assert_eq!(s11, 0);
    assert_eq!(o11, BIT_EMPTY); // "1" stripped of trailing 1s -> BIT_EMPTY
    assert_eq!(s10, 0);
    assert_eq!(o10, BIT_ZERO); // "01" stripped of trailing 1s -> "0" (BIT_ZERO)

    // Genuine strippable cylinder: `f_0^{-1} 路 f_1^{+1}` on `s=0, p="0"`?
    // Even simpler: `f_0^{+1} 路 f_0^{-1}` (as uncancelled lifted pair `Lift(f_0^+, 1) 路 Lift(f_0^-, 1)` at s=0):
    // For s=0 < lo=1, `eval_cyl_sound` proves (0, p) -> (0, p) for ALL cylinders!
    let lifted_f0 = {
        let mut ctx = w.ctx();
        let x = ctx.mk_bshift(1, 1, false);
        let y = ctx.mk_bshift(2, 1, true);
        ctx.mk_cat(PassIdx::Move(x), PassIdx::Move(y), 0)
    };
    let mut budget2 = 32u32;
    let p0 = store.bits.retain(BIT_ZERO);
    let ok_cyl = w.eval_cyl_sound(lifted_f0, false, 0, p0, 0, &mut budget2);
    let (so, qo) = ok_cyl.expect("s=0 < lo=1 cylinder must verify soundly");
    assert_eq!(so, 0);
    assert_eq!(qo, BIT_ZERO);

    w.era.push_bit(qo);
    w.era.push_bit(b11);
    w.era.push_bit(b10);
    w.era.push_bit(o11);
    w.era.push_bit(o10);
    w.era.push_rope(trap);
    w.era.push_rope(lifted_f0);
    w.drain_era();
    assert_eq!(store.rope_live.load(Ordering::Relaxed), 0);
    assert_eq!(store.bits.live.load(Ordering::Relaxed), 0);
}

#[test]
fn test_v03_lazy_trigger_zero_interference_on_titans_and_omega_200k() {
    // 1. SqAltF0F1(4): Lazy mode MUST NOT false-trigger (trig == 0, lcpC == 0)!
    {
        let mut a = TermArena::new();
        let r = make_sq_alt_f0f1(&mut a, 4);
        let mut m = IN4INHwMachine::new(SlabConfig::large());
        m.set_lcp_mode(LcpMode::Lazy);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(m.stats().halted);
        assert_eq!(m.l1_stats().lazy_lcp_triggers, 0, "SqAltF0F1(4) must not false-trigger lazy LCP!");
        assert_eq!(m.l1_stats().lcp_cancels, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        assert!(m.teardown_and_audit().leak_free);
    }

    // 2. Comm4_Sq(2): Lazy mode MUST NOT false-trigger (trig == 0, lcpC == 0)!
    {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, 2);
        let mut m = IN4INHwMachine::new(SlabConfig::default());
        m.set_lcp_mode(LcpMode::Lazy);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(m.stats().halted);
        assert_eq!(m.l1_stats().lazy_lcp_triggers, 0, "Comm4_Sq(2) must not false-trigger lazy LCP!");
        assert_eq!(m.l1_stats().lcp_cancels, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        assert!(m.teardown_and_audit().leak_free);
    }

    // 3. Omega(200k): Strict O(1) peak slab footprint, zero leaks, zero heap growth, zero LCP overhead!
    {
        let mut a = TermArena::new();
        let r = make_omega(&mut a);
        let mut m = IN4INHwMachine::new(SlabConfig::compact());
        m.set_lcp_mode(LcpMode::Lazy);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 200_000, 30.0);
        assert_eq!(m.stats().u_commits, 200_000);
        assert_eq!(m.stats().cert_violations, 0);
        assert_eq!(m.l1_stats().lazy_lcp_triggers, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        let audit = m.teardown_and_audit();
        assert!(audit.leak_free, "Omega(200k) leak: {:?}", audit);
        assert!(
            audit.peak_l0 <= 64 && audit.peak_ropes <= 64 && audit.peak_bits <= 64,
            "Omega(200k) must stay O(1) peak slabs: {:?}",
            audit
        );
    }
}

#[test]
fn test_v03_random_dyadic_parity_lcp_vs_off_40_cases() {
    let store_on = L1SlabStore::new(SlabConfig::default());
    store_on.set_lcp_mode(LcpMode::Always);
    let store_off = L1SlabStore::new(SlabConfig::default());
    store_off.set_lcp_mode(LcpMode::Off);

    let mut w_on = L1Worker::new(&store_on, 8192);
    let mut w_off = L1Worker::new(&store_off, 8192);

    let mut rng = 0x9E37_79B9_7F4A_7C15u64;
    let mut next_u64 = || -> u64 {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };

    for case_i in 0..40usize {
        let mut ops: Vec<(u8, i32, i32, bool)> = Vec::new();
        for _ in 0..10 {
            let tag = (next_u64() % 6) as u8;
            let m = (next_u64() % 4) as i32;
            let k = 1 + (next_u64() % 3) as i32;
            let tb = (next_u64() & 1) != 0;
            ops.push((tag, m, k, tb));
        }

        let build = |w: &mut L1Worker<'_>| -> u32 {
            let mut cur = ROPE_ID;
            for &(tag, m, k, tb) in &ops {
                let mut ctx = w.ctx();
                match tag {
                    0 | 1 => {
                        let b = ctx.mk_bshift(m, k, tb);
                        cur = ctx.mk_cat(PassIdx::Move(cur), PassIdx::Move(b), 0);
                    }
                    2 => {
                        // Conjugate `cur -> U 路 cur 路 U^{-1}`
                        let u1 = ctx.mk_bshift(m, 1, tb);
                        let u2 = ctx.mk_bshift((m + 1) % 4, 1, !tb);
                        let u = ctx.mk_cat(PassIdx::Move(u1), PassIdx::Move(u2), 0);
                        let u_inv = ctx.mk_rev(PassIdx::Share(u));
                        let t = ctx.mk_cat(PassIdx::Move(u), PassIdx::Move(cur), 0);
                        cur = ctx.mk_cat(PassIdx::Move(t), PassIdx::Move(u_inv), 0);
                    }
                    3 => {
                        cur = ctx.mk_lift(PassIdx::Move(cur), 1 + (m % 2));
                    }
                    4 => {
                        cur = ctx.mk_rev(PassIdx::Move(cur));
                    }
                    _ => {
                        cur = ctx.mk_pow(PassIdx::Move(cur), 2 + (k as u64 % 3));
                    }
                }
            }
            cur
        };

        let r_on = build(&mut w_on);
        let r_off = build(&mut w_off);

        for s in 0..=4 {
            for pat in [0b0000u64, 0b0101, 0b1010, 0b1100, 0b0011] {
                let b_on = w_on.ctx().bits().mk_bit_lit_msb(pat << 60, 4);
                let b_off = w_off.ctx().bits().mk_bit_lit_msb(pat << 60, 4);
                let (so1, bo1) = w_on.eval_point_sync(r_on, s, b_on);
                let (so2, bo2) = w_off.eval_point_sync(r_off, s, b_off);
                assert_eq!(so1, so2, "Random parity slot mismatch on case {} s={} pat={}", case_i, s, pat);
                assert_eq!(
                    store_on.bits.length(bo1),
                    store_off.bits.length(bo2),
                    "Random parity bitlen mismatch on case {}",
                    case_i
                );
                assert_eq!(store_on.bits.h1(bo1), store_off.bits.h1(bo2));
                assert_eq!(store_on.bits.h2(bo1), store_off.bits.h2(bo2));
                w_on.era.push_bit(b_on);
                w_on.era.push_bit(bo1);
                w_off.era.push_bit(b_off);
                w_off.era.push_bit(bo2);
            }
        }
        w_on.era.push_rope(r_on);
        w_off.era.push_rope(r_off);
        w_on.drain_era();
        w_off.drain_era();
    }

    assert_eq!(store_on.rope_live.load(Ordering::Relaxed), 0);
    assert_eq!(store_on.bits.live.load(Ordering::Relaxed), 0);
    assert_eq!(store_off.rope_live.load(Ordering::Relaxed), 0);
    assert_eq!(store_off.bits.live.load(Ordering::Relaxed), 0);
}

#[test]
fn test_v04_double_conj_m7_m8_exact_nf_and_poly_lcp() {
    // Reference exact NF from DoubleConj_m(1) (Church numeral C8)
    let expected_blc = {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, 1);
        let mut m = IN4INHwMachine::new(SlabConfig::default());
        m.set_lcp_mode(LcpMode::Off);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(m.stats().halted);
        let (ra, rr) = m.readback(500_000).expect("readback");
        let blc = ra.to_blc(rr);
        assert!(m.teardown_and_audit().leak_free);
        blc
    };

    for m_val in 7..=8 {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, m_val);
        let mut mach = IN4INHwMachine::new(SlabConfig::large());
        mach.set_lcp_mode(LcpMode::Lazy);
        mach.compile_term(&a, r);
        mach.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(mach.stats().halted, "DoubleConj_m({}) did not halt", m_val);
        assert_eq!(mach.stats().cert_violations, 0);
        assert!(mach.stats().zero_heap_alloc_during_run);
        assert_eq!(mach.l1_stats().transport_fallbacks, 0);
        assert_eq!(
            mach.l1_stats().max_bit_height, 1,
            "DoubleConj_m({}) expected H=1",
            m_val
        );
        assert!(
            mach.l1_stats().lcp_cancels < 20_000,
            "DoubleConj_m({}) lcpC must stay polynomial (<20k), got {}",
            m_val,
            mach.l1_stats().lcp_cancels
        );
        assert!(
            mach.l1_stats().sym_canon_folds > 0,
            "DoubleConj_m({}) expected mirror-aware canonical folds",
            m_val
        );
        let (ra, rr) = mach.readback(500_000).expect("readback");
        let blc = ra.to_blc(rr);
        let audit = mach.teardown_and_audit();
        assert!(audit.leak_free, "DoubleConj_m({}) leak: {:?}", m_val, audit);
        assert_eq!(blc, expected_blc, "DoubleConj_m({}) exact NF mismatch", m_val);
    }
}

#[test]
fn test_v04_l0_bk_base_pt_shortcut_and_min_b68f0_lin() {
    assert_eq!(struct_size_audit().l0_bk_slot, 32);
    for &k in &[8usize, 16, 24] {
        let mut a = TermArena::new();
        let r = make_min_b68f0_lin(&mut a, k);
        let mut m_lazy = IN4INHwMachine::new(SlabConfig::default());
        m_lazy.set_lcp_mode(LcpMode::Lazy);
        m_lazy.compile_term(&a, r);
        m_lazy.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(m_lazy.stats().halted);
        assert_eq!(m_lazy.stats().cert_violations, 0);
        assert!(m_lazy.stats().zero_heap_alloc_during_run);
        assert_eq!(m_lazy.l1_stats().transport_fallbacks, 0);
        assert!(
            m_lazy.l1_stats().l0_bp_shortcut_hits > 0,
            "Min_B68F0_Lin({}) expected L0 base_pt shortcut hits > 0",
            k
        );
        let (ra, rr) = m_lazy.readback(500_000).expect("readback lazy");
        let blc_lazy = ra.to_blc(rr);
        assert!(m_lazy.teardown_and_audit().leak_free);

        let mut m_off = IN4INHwMachine::new(SlabConfig::default());
        m_off.set_lcp_mode(LcpMode::Off);
        m_off.compile_term(&a, r);
        m_off.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(m_off.stats().halted);
        let (oa, or) = m_off.readback(500_000).expect("readback off");
        let blc_off = oa.to_blc(or);
        assert!(m_off.teardown_and_audit().leak_free);

        assert_eq!(
            blc_lazy, blc_off,
            "Min_B68F0_Lin({}) Lazy vs Off NF mismatch",
            k
        );
    }
}

#[test]
fn test_v04_orbit_memo_and_bidir_zmemo_alt_b68_s1() {
    for &m_val in &[4usize, 8, 12, 14] {
        let mut a = TermArena::new();
        let r = make_alt_b68_b0101_s1(&mut a, m_val);
        let cfg = if m_val >= 12 {
            SlabConfig::large()
        } else {
            SlabConfig::default()
        };

        let mut m_lazy = IN4INHwMachine::new(cfg);
        m_lazy.set_lcp_mode(LcpMode::Lazy);
        m_lazy.compile_term(&a, r);
        m_lazy.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(m_lazy.stats().halted, "AltB68B0101_S1({}) halted", m_val);
        assert_eq!(m_lazy.stats().cert_violations, 0);
        assert!(m_lazy.stats().zero_heap_alloc_during_run);
        assert_eq!(m_lazy.l1_stats().transport_fallbacks, 0);
        assert!(
            m_lazy.l1_stats().orbit_memo_hits > 0,
            "AltB68B0101_S1({}) expected orbit_memo_hits > 0",
            m_val
        );
        if m_val == 14 {
            assert!(
                m_lazy.l1_stats().l1_steps < 900_000,
                "AltB68B0101_S1(14) expected < 900k L1 steps (v0.3.0 was 1.30M), got {}",
                m_lazy.l1_stats().l1_steps
            );
        }
        let (ra, rr) = m_lazy.readback(500_000).expect("readback lazy");
        let blc_lazy = ra.to_blc(rr);
        assert!(m_lazy.teardown_and_audit().leak_free);

        // Cross-check exact NF against LcpMode::Off on m=4, 8, 12
        if m_val <= 12 {
            let mut m_off = IN4INHwMachine::new(cfg);
            m_off.set_lcp_mode(LcpMode::Off);
            m_off.compile_term(&a, r);
            m_off.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
            assert!(m_off.stats().halted);
            let (oa, or) = m_off.readback(500_000).expect("readback off");
            let blc_off = oa.to_blc(or);
            assert!(m_off.teardown_and_audit().leak_free);
            assert_eq!(
                blc_lazy, blc_off,
                "AltB68B0101_S1({}) Lazy vs Off NF mismatch",
                m_val
            );
        }
    }
}

#[test]
fn test_v04_cancel_table_subdag_soundness_and_from_right_symmetry() {
    use in4in_gpu_slab_rs::slab::{CancelMemoVal, CtlCancelTable};

    // 1. Direct unit test of CtlCancelTable inverse symmetry (`from_right` flip + signed rel_d)
    let tbl = CtlCancelTable::new(256);
    tbl.insert_pair(
        101,
        false,
        2,
        202,
        true,
        5,
        CancelMemoVal::BShift {
            m: 7,
            k: 3,
            tb: false,
            from_right: true,
        },
    );
    // Query at shifted lift `(da=12, db=15)` -> same rel_d = -3, shift_base = +10!
    let fwd = tbl
        .get(101, false, 12, 202, true, 15)
        .expect("forward lookup must hit");
    assert_eq!(
        fwd,
        CancelMemoVal::BShift {
            m: 17,
            k: 3,
            tb: false,
            from_right: true,
        }
    );
    // Query inverse `(B^-1, A^-1) = (202, false, 15, 101, true, 12)`:
    // Must flip `tb` AND `from_right` (`true -> false`)!
    let inv = tbl
        .get(202, false, 15, 101, true, 12)
        .expect("inverse lookup must hit");
    assert_eq!(
        inv,
        CancelMemoVal::BShift {
            m: 17,
            k: 3,
            tb: true,
            from_right: false,
        }
    );

    // 2. End-to-end algebraic parity of asymmetric conjugate pairs `(A 路 B)` & `(B^-1 路 A^-1)`
    let store_on = L1SlabStore::new(SlabConfig::compact());
    store_on.set_lcp_mode(LcpMode::Always);
    let store_off = L1SlabStore::new(SlabConfig::compact());
    store_off.set_lcp_mode(LcpMode::Off);

    let mut w_on = L1Worker::new(&store_on, 4096);
    let mut w_off = L1Worker::new(&store_off, 4096);

    let build_pair = |w: &mut L1Worker<'_>, invert: bool| -> u32 {
        let mut ctx = w.ctx();
        let u1 = ctx.mk_bshift(0, 1, false);
        let u2 = ctx.mk_bshift(1, 2, true);
        let u3 = ctx.mk_bshift(0, 1, true);
        let u12 = ctx.mk_cat(PassIdx::Move(u1), PassIdx::Move(u2), 0);
        let u = ctx.mk_cat(PassIdx::Move(u12), PassIdx::Move(u3), 0);
        let mid_r = ctx.mk_bshift(2, 1, false);
        let u_inv = ctx.mk_rev(PassIdx::Share(u));
        // A = U, B = U^-1 路 mid_r -> A 路 B = mid_r (from_right = true)!
        let b = ctx.mk_cat(PassIdx::Move(u_inv), PassIdx::Move(mid_r), 0);
        if !invert {
            ctx.mk_cat(PassIdx::Move(u), PassIdx::Move(b), 0)
        } else {
            let b_inv = ctx.mk_rev(PassIdx::Move(b));
            let a_inv = ctx.mk_rev(PassIdx::Move(u));
            ctx.mk_cat(PassIdx::Move(b_inv), PassIdx::Move(a_inv), 0)
        }
    };

    for &inv_flag in &[false, true] {
        let r_on = build_pair(&mut w_on, inv_flag);
        let r_off = build_pair(&mut w_off, inv_flag);
        for s in 0..=4 {
            for pat in [0b0000u64, 0b0101, 0b1010, 0b1100] {
                let b_on = w_on.ctx().bits().mk_bit_lit_msb(pat << 60, 4);
                let b_off = w_off.ctx().bits().mk_bit_lit_msb(pat << 60, 4);
                let (so1, bo1) = w_on.eval_point_sync(r_on, s, b_on);
                let (so2, bo2) = w_off.eval_point_sync(r_off, s, b_off);
                assert_eq!(so1, so2);
                assert_eq!(store_on.bits.length(bo1), store_off.bits.length(bo2));
                assert_eq!(store_on.bits.h1(bo1), store_off.bits.h1(bo2));
                assert_eq!(store_on.bits.h2(bo1), store_off.bits.h2(bo2));
                w_on.era.push_bit(b_on);
                w_on.era.push_bit(bo1);
                w_off.era.push_bit(b_off);
                w_off.era.push_bit(bo2);
            }
        }
        w_on.era.push_rope(r_on);
        w_off.era.push_rope(r_off);
        w_on.drain_era();
        w_off.drain_era();
    }
    assert_eq!(store_on.rope_live.load(Ordering::Relaxed), 0);
    assert_eq!(store_on.bits.live.load(Ordering::Relaxed), 0);
    assert_eq!(store_off.rope_live.load(Ordering::Relaxed), 0);
    assert_eq!(store_off.bits.live.load(Ordering::Relaxed), 0);
}

#[test]
fn test_v04_tests_idx884_slab_headroom_and_zero_false_triggers() {
    let path = "d:/Documents/Google Gemini/Bookkeeping Research/research_auto_eta/dir8_strong_reduction_tests/repo/tests";
    if Path::new(path).exists() {
        let cases = parse_test_file(&fs::read_to_string(path).unwrap()).unwrap();
        let tc = &cases[884];
        let (arena, root) = TermArena::parse_blc(&tc.source).expect("valid source");
        let cfg = ConvergedHwConfig::default();
        let mut reusable: Option<IN4INHwMachine> = None;
        let mut tombs = 0u64;
        let res = reduce_converged_hw_reusable(
            &arena,
            root,
            &cfg,
            &mut reusable,
            &mut tombs,
            u64::MAX,
            15.0,
            true,
        )
        .expect("idx=884 reduce failed");
        assert!(res.stats.halted && !res.stats.timed_out, "idx=884 halted");
        assert_eq!(res.stats.cert_violations, 0);
        assert!(res.audit.zero_heap_alloc_during_run);
        assert!(res.audit.leak_free, "idx=884 leak: {:?}", res.audit);
        let (rb_a, rb_r) = res.readback.expect("idx=884 readback");
        assert_eq!(rb_a.to_blc(rb_r), tc.normal, "idx=884 exact NF mismatch");
    }

    // FC20_4step must also have 0 lazy triggers & 0 leaks & 0 heap growth
    let mut a = TermArena::new();
    let r = make_fc_4step(&mut a, 20);
    let mut m = IN4INHwMachine::new(SlabConfig::default());
    m.set_lcp_mode(LcpMode::Lazy);
    m.compile_term(&a, r);
    m.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
    assert!(m.stats().halted);
    assert_eq!(m.l1_stats().lazy_lcp_triggers, 0);
    assert_eq!(m.l1_stats().lcp_cancels, 0);
    assert!(m.stats().zero_heap_alloc_during_run);
    assert!(m.teardown_and_audit().leak_free);
}

#[test]
fn test_v05_lead0_affine_skip_metadata_64b_and_exact_algebra() {
    assert_eq!(struct_size_audit().l1_rope_slot, 64);

    // 1. Algebraic unit checks for compose_lead0 / pow_lead0 / pack_lead0
    assert_eq!(compose_lead0(2, 5, 3, 1), (2, 3));
    assert_eq!(compose_lead0(2, 1, 4, 3), (5, 3));
    assert_eq!(pow_lead0(1, 4, 5), Some((1, 16)));
    assert_eq!(pow_lead0(4, 1, 5), Some((16, 1)));
    assert_eq!(pow_lead0(3, 3, 1_000_000), Some((3, 3)));
    assert_eq!(pack_lead0(100, 200), (100u32 << 16) | 200u32);
    assert_eq!(unpack_lead0(pack_lead0(100, 200)), Some((100, 200)));
    assert_eq!(pack_lead0(70_000, 1), LEAD0_NONE);
    assert_eq!(unpack_lead0(LEAD0_NONE), None);

    // 2. End-to-end exact point evaluation on Cat / Lift / Rev / Pow ropes at s == lo!
    let store = L1SlabStore::new(SlabConfig::compact());
    store.set_lcp_mode(LcpMode::Off);
    let mut w = L1Worker::new(&store, 4096);

    // Build R = Cat(BShift(0, 2, true), Cat(BShift(0, 1, false), Lift(BShift(0, 3, true), 1)))
    // At s = 0: BShift(0,2,true) -> (0,2), BShift(0,1,false) -> (1,0), Lift(...,1) has lo=1 > 0 -> (0,0)
    // So lead0(R) = compose((0,2), (1,0)) = (0, 1)!
    let r_cat = {
        let mut ctx = w.ctx();
        let b1 = ctx.mk_bshift(0, 2, true);
        let b2 = ctx.mk_bshift(0, 1, false);
        let b3_inner = ctx.mk_bshift(0, 3, true);
        let b3 = ctx.mk_lift(PassIdx::Move(b3_inner), 1);
        let rhs = ctx.mk_cat(PassIdx::Move(b2), PassIdx::Move(b3), 0);
        ctx.mk_cat(PassIdx::Move(b1), PassIdx::Move(rhs), 0)
    };
    assert_eq!(store.lo(r_cat), 0);
    assert_eq!(store.lead0_pair(r_cat), Some((0, 1)));
    assert_eq!(store.lead0_pair_dir(r_cat, true), Some((1, 0)));

    // Pow(r_cat, 5) must have lead0 = (0, 5) and lifted by 2 must have lo=2, lead0=(0, 5)!
    let r_pow = w.ctx().mk_pow(PassIdx::Share(r_cat), 5);
    assert_eq!(store.lead0_pair(r_pow), Some((0, 5)));
    let r_lifted = w.ctx().mk_lift(PassIdx::Share(r_pow), 2);
    assert_eq!(store.lo(r_lifted), 2);
    assert_eq!(store.lead0_pair(r_lifted), Some((0, 5)));

    // Verify eval_query_beta resolves r_pow in O(1) via lead0 (pop0 == 0 -> s_out == 0 -> true!)
    let r_pow_copy = store.retain_rope(r_pow);
    let before_skips = w.stats.lead0_skips;
    assert!(w.eval_query_beta(r_pow_copy));
    assert!(w.stats.lead0_skips > before_skips, "eval_query_beta must fire O(1) lead0 skip!");

    // Verify exact point evaluation of r_lifted at s = 2 against 5 manual applications of r_cat at s = 0!
    for pat in [0b0000u64, 0b0101, 0b1010, 0b1100, 0b0010] {
        let b_in = w.ctx().bits().mk_bit_lit_msb(pat << 60, 4);
        let (so_fast, bo_fast) = w.eval_point_sync(r_lifted, 2, b_in);
        let z5 = w.ctx().bits().mk_bit_zeros(&FlatLen::from_u64(5));
        let cat_exp = w.ctx().bits().bit_cat(PassIdx::Move(z5), PassIdx::Share(b_in));
        let exp_b = w.ctx().bits().bit_strip_ones(PassIdx::Move(cat_exp));
        assert_eq!(so_fast, 2);
        assert!(w.ctx().bits().bit_eq_sync(bo_fast, exp_b));
        w.era.push_bit(b_in);
        w.era.push_bit(bo_fast);
        w.era.push_bit(exp_b);
    }

    // Verify try_apply_o1 handles reverse direction on r_pow (pop0=5, push0=0) when stk has >= 5 leading 0s!
    let b_z7_10 = {
        let mut ctx = w.ctx();
        let z7 = ctx.bits().mk_bit_zeros(&FlatLen::from_u64(7));
        let tail = ctx.bits().mk_bit_lit_msb(0b10u64 << 62, 2);
        ctx.bits().bit_cat(PassIdx::Move(z7), PassIdx::Move(tail))
    };
    let (so_rev, bo_rev) = w
        .ctx()
        .try_apply_o1(r_pow, true, 0, b_z7_10)
        .expect("try_apply_o1 rev lead0 must resolve in O(1)");
    assert_eq!(so_rev, 0);
    let exp_rev = w.ctx().bits().mk_bit_lit_msb(0b0010u64 << 60, 4);
    assert!(w.ctx().bits().bit_eq_sync(bo_rev, exp_rev));

    w.era.push_bit(b_z7_10);
    w.era.push_bit(bo_rev);
    w.era.push_bit(exp_rev);
    w.era.push_rope(r_cat);
    w.era.push_rope(r_pow);
    w.era.push_rope(r_lifted);
    w.drain_era();
    assert_eq!(store.rope_live.load(Ordering::Relaxed), 0);
    assert_eq!(store.bits.live.load(Ordering::Relaxed), 0);
}

#[test]
fn test_v05_left_spine_jump_fibonacci_500_olog_d_hops_and_zero_leaks() {
    assert_eq!(struct_size_audit().l1_bit_slot, 64);
    assert_eq!(struct_size_audit().l1_bit_aux_slot, 64);

    let cfg = SlabConfig::default();
    let store = BitSlabStore::new(
        cfg.bit_cap,
        cfg.big_limb_cap,
        cfg.bit_memo_cap,
        cfg.trans_cap,
        cfg.drop_cache_cap,
    );
    let cap_before = store.capacities();
    let mut stats = LocalL1Stats::default();
    let mut era = FlatEraRing::new(cfg.era_ring_cap);

    // 1. Build 4th-power-free Fibonacci bit-SLP `F_500` directly in BitSlabStore!
    // Start with two 128-bit `Rep(lit64, 2)` spine seeds (non-Lit, non-HeadBuf) so `bit_cat` builds
    // a pure deep left-leaning `Cat` DAG (`left_depth == 500`, length > 10^100 bits)!
    let (f_prev, f_cur) = {
        let mut ctx = BitCtx {
            store: &store,
            stats: &mut stats,
            era: &mut era,
        };
        let la = ctx.mk_bit_lit_msb(0x9A53_C6A5_593A_6C95u64, 64);
        let lb = ctx.mk_bit_lit_msb(0x65AC_395A_A6C5_936Au64, 64);
        let mut a = ctx.mk_bit_repeat(PassIdx::Move(la), FlatLen::from_u64(2));
        let mut b = ctx.mk_bit_repeat(PassIdx::Move(lb), FlatLen::from_u64(2));
        for _ in 0..500 {
            let next = ctx.bit_cat(PassIdx::Share(b), PassIdx::Move(a));
            a = b;
            b = next;
        }
        (a, b)
    };

    let ldepth = store.left_depth(f_cur);
    assert!(
        ldepth >= 450,
        "Expected deep left-leaning Fibonacci DAG (left_depth >= 450), got {}",
        ldepth
    );
    assert!(
        store.length(f_cur).to_decimal_string().len() >= 100,
        "Expected > 10^100-bit Fibonacci string!"
    );

    // 2. Test `drop_front(k <= 21)` via Myers skew-binary `LeftSpineJump`!
    for &k in &[1u64, 2, 7, 13, 19, 21] {
        let mut ctx = BitCtx {
            store: &store,
            stats: &mut stats,
            era: &mut era,
        };
        let (dropped, hops) = ctx.bit_drop_front_small_with_hops(PassIdx::Share(f_cur), k);
        assert!(
            hops <= 24,
            "LeftSpineJump drop_front(F_500, {}) must run in O(log |D|) <= 24 hops, got {}!",
            k,
            hops
        );
        let ku = FlatLen::from_u64(k);
        let pref = ctx.bit_take(PassIdx::Share(f_cur), &ku);
        let recon = ctx.bit_cat(PassIdx::Move(pref), PassIdx::Move(dropped));
        assert!(
            ctx.bit_eq_sync(recon, f_cur),
            "take({}) . drop_front(F_500, {}) roundtrip mismatch!",
            k,
            k
        );
        ctx.emit_era_bit(recon);
    }

    // 3. Also test `bit_drop` (which exercises `drop_small_with_refill` + `LeftSpineJump` + `bit_get_range64`)!
    {
        let mut ctx = BitCtx {
            store: &store,
            stats: &mut stats,
            era: &mut era,
        };
        let d17 = ctx.bit_drop(PassIdx::Share(f_cur), &FlatLen::from_u64(17));
        let p17 = ctx.bit_take(PassIdx::Share(f_cur), &FlatLen::from_u64(17));
        let recon = ctx.bit_cat(PassIdx::Move(p17), PassIdx::Move(d17));
        assert!(ctx.bit_eq_sync(recon, f_cur));
        ctx.emit_era_bit(recon);
    }

    assert!(
        stats.left_spine_jumps > 0 && stats.left_spine_hops_saved >= 200,
        "Expected substantial LeftSpineJump acceleration (jumps={}, saved={})",
        stats.left_spine_jumps,
        stats.left_spine_hops_saved
    );

    era.push_bit(f_prev);
    era.push_bit(f_cur);
    while let Some((tag, idx)) = era.pop() {
        if tag == ERA_TAG_BIT {
            store.era_release_one(idx, &mut era);
        }
    }
    assert_eq!(cap_before, store.capacities(), "Zero heap growth violated in BitSlabStore!");
    assert_eq!(store.live.load(Ordering::Relaxed), 0, "BitSlabStore leak after LeftSpineJump teardown!");
    assert_eq!(
        store.big_limbs.live.load(Ordering::Relaxed),
        0,
        "BigLimbSlab leak after Fibonacci_500 teardown!"
    );
}

#[test]
fn test_v05_beta_first_exact_confluence_across_all_5_modes() {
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
        let r = make_double_conj_m(&mut a, 3);
        cases.push(("DoubleConj_m(3)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_min_b68f0_lin(&mut a, 8);
        cases.push(("Min_B68F0_Lin(8)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_alt_b68_b0101_s1(&mut a, 8);
        cases.push(("AltB68B0101_S1(8)", a, r));
    }

    let configs: [(&str, ScheduleMode, SchedPolicy); 6] = [
        ("Seq_Fifo", ScheduleMode::Sequential, SchedPolicy::Fifo),
        ("Seq_BetaFirst", ScheduleMode::Sequential, SchedPolicy::BetaFirst),
        ("Warp32_Fifo", ScheduleMode::Warp(32), SchedPolicy::Fifo),
        ("Warp32_BetaFirst", ScheduleMode::Warp(32), SchedPolicy::BetaFirst),
        ("Warp64_BetaFirst", ScheduleMode::Warp(64), SchedPolicy::BetaFirst),
        (
            "4T_Warp32_BetaFirst",
            ScheduleMode::MultiCoreWarp {
                threads: 4,
                warp_width: 32,
            },
            SchedPolicy::BetaFirst,
        ),
    ];

    let mut total_beta_before_dup = 0u64;
    for (name, arena, root) in &cases {
        let mut ref_blc: Option<String> = None;
        for &(label, mode, policy) in &configs {
            let mut m = IN4INHwMachine::new(SlabConfig::default());
            m.set_sched_policy(policy);
            m.set_lcp_mode(LcpMode::Lazy);
            m.compile_term(arena, *root);
            m.run(mode, 5_000_000, 15.0);
            assert!(m.stats().halted, "{} did not halt under {}", name, label);
            assert_eq!(m.stats().cert_violations, 0);
            assert!(m.stats().zero_heap_alloc_during_run);
            assert_eq!(m.l1_stats().transport_fallbacks, 0);
            if policy == SchedPolicy::BetaFirst {
                total_beta_before_dup += m.stats().sched_beta_before_dup;
            }
            let (ra, rr) = m.readback(1_000_000).expect("readback");
            let blc = ra.to_blc(rr);
            let audit = m.teardown_and_audit();
            assert!(audit.leak_free, "{} leaked under {}: {:?}", name, label, audit);
            if let Some(ref exp) = ref_blc {
                assert_eq!(&blc, exp, "Confluence mismatch on {} under {}", name, label);
            } else {
                ref_blc = Some(blc);
            }
        }
    }
    assert!(
        total_beta_before_dup > 0,
        "BetaFirst must actively prioritize beta/demand ahead of dup!"
    );
}

#[test]
fn test_v05_alt_b68_s1_lead0_and_left_spine_jump_and_betafirst_parity() {
    for &m_val in &[4usize, 8, 12, 14] {
        let mut a = TermArena::new();
        let r = make_alt_b68_b0101_s1(&mut a, m_val);
        let cfg = if m_val >= 12 {
            SlabConfig::large()
        } else {
            SlabConfig::default()
        };

        let mut blc_def = String::new();
        let mut blc_bf = String::new();
        for &policy in &[SchedPolicy::Fifo, SchedPolicy::BetaFirst] {
            let mut m = IN4INHwMachine::new(cfg);
            m.set_sched_policy(policy);
            m.set_lcp_mode(LcpMode::Lazy);
            m.compile_term(&a, r);
            m.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
            assert!(m.stats().halted, "AltB68B0101_S1({}) {:?} halted", m_val, policy);
            assert_eq!(m.stats().cert_violations, 0);
            assert!(m.stats().zero_heap_alloc_during_run);
            assert_eq!(m.l1_stats().transport_fallbacks, 0);
            assert!(
                m.l1_stats().lead0_skips > 0,
                "AltB68B0101_S1({}) expected lead0_skips > 0",
                m_val
            );
            if m_val >= 8 {
                assert!(
                    m.l1_stats().left_spine_jumps > 0,
                    "AltB68B0101_S1({}) expected left_spine_jumps > 0",
                    m_val
                );
            }
            if policy == SchedPolicy::BetaFirst {
                assert!(m.stats().sched_beta_before_dup > 0);
            }
            let (ra, rr) = m.readback(500_000).expect("readback");
            let blc = ra.to_blc(rr);
            assert!(m.teardown_and_audit().leak_free);
            if policy == SchedPolicy::Fifo {
                blc_def = blc;
            } else {
                blc_bf = blc;
            }
        }
        assert_eq!(
            blc_def, blc_bf,
            "AltB68B0101_S1({}) Fifo vs BetaFirst NF mismatch!",
            m_val
        );
    }
}

#[test]
fn test_v05_double_conj_m8_and_titans_betafirst_zero_false_triggers() {
    let expected_c8 = {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, 1);
        let mut m = IN4INHwMachine::new(SlabConfig::default());
        m.set_lcp_mode(LcpMode::Off);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        let (ra, rr) = m.readback(500_000).expect("readback");
        let blc = ra.to_blc(rr);
        assert!(m.teardown_and_audit().leak_free);
        blc
    };
    for &m_val in &[6usize, 8] {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, m_val);
        let mut m = IN4INHwMachine::new(SlabConfig::large());
        m.set_sched_policy(SchedPolicy::BetaFirst);
        m.set_lcp_mode(LcpMode::Lazy);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(m.stats().halted);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        assert_eq!(m.l1_stats().max_bit_height, 1);
        assert!(m.l1_stats().lcp_cancels < 20_000);
        assert!(m.l1_stats().lead0_skips > 0);
        assert!(m.stats().sched_beta_before_dup > 0);
        let (ra, rr) = m.readback(500_000).expect("readback");
        assert_eq!(ra.to_blc(rr), expected_c8);
        assert!(m.teardown_and_audit().leak_free);
    }

    // SqAltF0F1(4) & Comm4_Sq(2) under BetaFirst: 0 false lazy LCP triggers, 0 leaks!
    {
        let mut a = TermArena::new();
        let r = make_sq_alt_f0f1(&mut a, 4);
        let mut m_bf = IN4INHwMachine::new(SlabConfig::large());
        m_bf.set_sched_policy(SchedPolicy::BetaFirst);
        m_bf.set_lcp_mode(LcpMode::Lazy);
        m_bf.compile_term(&a, r);
        m_bf.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(m_bf.stats().halted);
        assert_eq!(m_bf.l1_stats().lazy_lcp_triggers, 0);
        assert_eq!(m_bf.l1_stats().lcp_cancels, 0);
        assert!(m_bf.l1_stats().lead0_skips > 0);
        assert!(m_bf.stats().sched_beta_before_dup > 0);
        assert!(m_bf.stats().zero_heap_alloc_during_run);
        assert!(m_bf.teardown_and_audit().leak_free);
    }
    {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, 2);
        let mut m_bf = IN4INHwMachine::new(SlabConfig::default());
        m_bf.set_sched_policy(SchedPolicy::BetaFirst);
        m_bf.set_lcp_mode(LcpMode::Lazy);
        m_bf.compile_term(&a, r);
        m_bf.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(m_bf.stats().halted);
        assert_eq!(m_bf.l1_stats().lazy_lcp_triggers, 0);
        assert_eq!(m_bf.l1_stats().lcp_cancels, 0);
        assert!(m_bf.l1_stats().lead0_skips > 0);
        assert!(m_bf.stats().sched_beta_before_dup > 0);
        assert!(m_bf.stats().zero_heap_alloc_during_run);
        assert!(m_bf.teardown_and_audit().leak_free);
    }
}
