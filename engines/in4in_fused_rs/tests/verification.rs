//! Comprehensive Unit, Differential, >2^600-Bit Arbitrary-Precision, Forged 128-Bit KR Collision,
//! Persistent Two-Ended Deque, Concurrent `OnceLock` Shortcut Zero-Leak Audit, 13-Schedule +
//! 1T/2T/4T Multi-Core Confluence, `DeadFan_k`, and `Omega(100k)` Strict O(1) Space Verification
//! Suite for `in4in_fused_rs` `v0.2.0` — Candidate 101 (`s8s10-cdd101`).

use std::fs;
use std::sync::atomic::Ordering;
use std::thread;

use in4in_fused_rs::benchmarks::{
    make_comm4_sq, make_dead_fan, make_dist_k, make_evo_1034, make_fc_4step, make_multiquery,
    make_omega, make_omega_era, make_rc2_not_c2g, make_sq_alt_f0f1, make_unsafe_ls_btree, std_env,
};
use in4in_fused_rs::bigint::{live_bigs_count, BitLen, BitOff, Rng64};
use in4in_fused_rs::bits::{BitCtx, BitKind, BitRef, Pass};
use in4in_fused_rs::fast_layer0::{AccelConfig, Layer0Cell, Placement, RootDemand, Schedule as FastSchedule};
use in4in_fused_rs::layer0::{reduce_converged, ConvergedConfig, IN4INMachine, Schedule1T};
use in4in_fused_rs::layer1::{EraQueue, L1Config, L1Net1T, L1Worker, RopeRef, SharedL1Store};
use in4in_fused_rs::term::{parse_named, parse_test_file, TermArena, TermId};

fn run_and_readback(
    arena: &TermArena,
    root: TermId,
    mode: &str,
    max_commits: u64,
) -> (String, u64, u64, u64, usize) {
    let mut m = IN4INMachine::new(L1Config::default());
    m.compile_term(arena, root);
    match mode {
        "fifo_sync" => m.run_1t(Schedule1T::FifoSync, max_commits, 0.0),
        "lifo_sync" => m.run_1t(Schedule1T::LifoSync, max_commits, 0.0),
        "fifo_interleaved" => m.run_1t(Schedule1T::FifoInterleaved, max_commits, 0.0),
        "l0_greedy" => m.run_1t(Schedule1T::L0Greedy, max_commits, 0.0),
        "1t" => m.run_mt(1, max_commits, 0.0),
        "2t" => m.run_mt(2, max_commits, 0.0),
        "4t" => m.run_mt(4, max_commits, 0.0),
        s if s.starts_with("rand_") => {
            let seed: u64 = s["rand_".len()..].parse().unwrap();
            m.run_1t(Schedule1T::RandomInterleaved(seed), max_commits, 0.0);
        }
        other => panic!("unknown mode {}", other),
    }
    assert!(m.stats.halted, "Term did not halt under mode {}", mode);
    assert_eq!(m.stats.cert_violations, 0, "BipolarAF cert violation under {}", mode);
    let (rb_arena, rb_root) = m.readback(500_000).expect("readback failed");
    let blc = rb_arena.to_blc(rb_root);
    let u = m.stats.u_commits;
    let ann = m.stats.dup_ann;
    let comm = m.stats.dup_comm;
    let audit = m.teardown_and_audit_rc();
    assert!(
        audit.leak_free,
        "RC leak under {}: alloc={} recl={} live={} rope_dir={} bit_dir={}",
        mode,
        audit.allocated_memo_cells,
        audit.reclaimed_memo_cells,
        audit.live_memo_cells_after_teardown,
        audit.rope_dir_size,
        audit.bit_dir_size
    );
    assert_eq!(
        audit.live_bigs_after_teardown, 0,
        "BigUInt leak under {}: live_bigs={}",
        mode, audit.live_bigs_after_teardown
    );
    (blc, u, ann, comm, audit.max_live_memo_cells)
}

#[test]
fn test_bitlen_bitoff_gt_600bits_and_zeros_node() {
    assert_eq!(std::mem::size_of::<BitLen>(), 24);
    assert_eq!(std::mem::size_of::<BitOff>(), 24);
    assert_eq!(live_bigs_count(), 0);

    {
        // Construct > 2^650 BitLen values (~10^195!)
        let pow650 = BitLen::ONE.shl_u32(650);
        assert!(pow650.is_big());
        assert_eq!(pow650.bit_len(), 651);
        let a = pow650.add_ref(&BitLen::from_u64(123456789));
        let b = BitLen::ONE.shl_u32(640).add_ref(&BitLen::from_u64(987654321));
        let (q, r) = a.div_rem(&b);
        assert_eq!(q.mul_ref(&b).add_ref(&r), a);
        assert!(r < b);

        let g = BitLen::gcd(&a.mul_u64(7), &a.mul_u64(13));
        assert_eq!(g, a);

        let off = BitOff::from_diff(&b, &a);
        assert!(off.is_neg());
        assert_eq!(off.add_len(&a), BitOff::from_len(&b));
        let er = off.euclid_rem(&b);
        assert!(er < b);

        // Test O(1)-height ZerosNode(BitLen) & prefix_hash_exact & verify_overlap at > 2^650 bits!
        let store = SharedL1Store::new(L1Config::default());
        let mut l1 = L1Net1T::new(store.clone());
        let (z1, z2, z_cat) = {
            let mut ctx = l1.ctx();
            let mut bc = ctx.bits();
            let z1 = bc.mk_bit_zeros(&a);
            assert_eq!(z1.kind(), BitKind::Zeros);
            assert_eq!(z1.height(), 1);
            let z2 = bc.mk_bit_zeros(&b);
            let z_sum = bc.mk_bit_zeros(&a.add_ref(&b));
            let z_c = bc.bit_cat(Pass::Share(&z1), Pass::Share(&z2));
            assert!(z_c.ptr_eq(&z_sum), "ZerosNode cat must coalesce into O(1) ZerosNode");
            bc.emit_era_bit(z_sum);
            (z1, z2, z_c)
        };

        // Construct `1 · 0^{2^650} · 1` vs `1 · 0^{2^640} · 0^{2^650 - 2^640} · 1`
        let (s1, s2, s3) = {
            let mut ctx = l1.ctx();
            let mut bc = ctx.bits();
            let z650 = bc.mk_bit_zeros(&pow650);
            let s1_a = bc.bit_cat(Pass::Share(&BitRef::One), Pass::Share(&z650));
            let s1 = bc.bit_cat(Pass::Move(s1_a), Pass::Share(&BitRef::One));

            let half = BitLen::ONE.shl_u32(649);
            let zh = bc.mk_bit_zeros(&half);
            let z_rep = bc.mk_bit_repeat(Pass::Move(zh), BitLen::from_u64(2));
            let s2_a = bc.bit_cat(Pass::Share(&BitRef::One), Pass::Move(z_rep));
            let s2 = bc.bit_cat(Pass::Move(s2_a), Pass::Share(&BitRef::One));

            let s3_a = bc.bit_cat(Pass::Share(&BitRef::One), Pass::Move(z650));
            let s3 = bc.bit_cat(Pass::Move(s3_a), Pass::Share(&BitRef::Zero));
            (s1, s2, s3)
        };
        assert!(l1.ctx().bits().bit_eq_sync(&s1, &s2));
        assert!(!l1.ctx().bits().bit_eq_sync(&s1, &s3));
        assert_eq!(l1.stats.transport_fallbacks, 0);

        let pref_len = pow650.add_ref(&BitLen::ONE);
        let (h1a, h2a, _, _) = l1.ctx().bits().prefix_hash_exact(&s1, &pref_len);
        let (h1b, h2b, _, _) = l1.ctx().bits().prefix_hash_exact(&s3, &pref_len);
        assert_eq!((h1a, h2a), (h1b, h2b));

        // Drop a small prefix (17 bits) from a >2^650-bit stream!
        let dropped = l1.ctx().bits().bit_drop(Pass::Share(&s1), &BitLen::from_u64(17));
        assert_eq!(dropped.length(), s1.length().sub_ref(&BitLen::from_u64(17)));
        assert_eq!(dropped.lead_zeros(), pow650.sub_ref(&BitLen::from_u64(16)));

        l1.era.push_bit_era(z1);
        l1.era.push_bit_era(z2);
        l1.era.push_bit_era(z_cat);
        l1.era.push_bit_era(s1);
        l1.era.push_bit_era(s2);
        l1.era.push_bit_era(s3);
        l1.era.push_bit_era(dropped);
        l1.drain_era();
        store.teardown_constants(&mut l1.stats, &mut l1.era);
        assert_eq!(store.counters.live_bits.load(Ordering::Relaxed), 0);
        assert_eq!(store.counters.live_ropes.load(Ordering::Relaxed), 0);
        assert_eq!(store.bit_dir.total_entries(), 0);
    }
    assert_eq!(live_bigs_count(), 0, "All BigUInt allocations must be reclaimed!");
}

#[test]
fn test_forged_128bit_kr_hash_collision_zero_fp() {
    let store = SharedL1Store::new(L1Config::default());
    let mut l1 = L1Net1T::new(store.clone());

    // Two distinct 256-bit strings sharing identical first 80 bits and last 80 bits
    // (same length, head64, lead_zeros, lead_ones, trail_zeros, trail_ones!) differing at bit 128.
    let prefix = "10110010101100110100101100101011001101001011001010110011010010110010101100110100";
    let suffix = "01001101010011001011010011010100110010110100110101001100101101001101010011001010";
    let mid_a = "001100110011001100110011001100110011001100110011001100110011001100110011001100110011001100110011";
    let mid_b = "001100110011001100110011001100110011001100110011101100110011001100110011001100110011001100110011";
    let sa = format!("{}{}{}", prefix, mid_a, suffix);
    let sb = format!("{}{}{}", prefix, mid_b, suffix);
    assert_ne!(sa, sb);

    let (a, b_real, b_forged, full_a) = {
        let mut ctx = l1.ctx();
        let mut bc = ctx.bits();
        let a = bc.bit_from_str(&sa);
        let b_real = bc.bit_from_str(&sb);
        // Maliciously forge b_real's 128-bit KR hash (h1, h2) to collide EXACTLY with a!
        let b_forged = bc.forge_hash_collision_clone(&b_real, a.h1(), a.h2());
        let tail_ext = bc.bit_from_str("101010101111000010101010");
        let full_a = bc.bit_cat(Pass::Share(&a), Pass::Move(tail_ext));
        (a, b_real, b_forged, full_a)
    };
    assert_eq!(a.h1(), b_forged.h1());
    assert_eq!(a.h2(), b_forged.h2());
    assert_eq!(a.head64(), b_forged.head64());
    assert_eq!(a.length(), b_forged.length());

    // ZERO false positives under forged 128-bit KR collision!
    assert!(!l1.ctx().bits().bit_eq_sync(&a, &b_forged), "MUST reject forged KR collision!");
    assert!(!l1.ctx().bits().bit_eq_sync(&b_forged, &a), "Symmetric rejection failed!");
    assert!(
        !l1.ctx().bits().bit_is_prefix_sync(&b_forged, &full_a),
        "Prefix check MUST reject forged KR collision!"
    );
    let mut budget = 1_000_000u64;
    assert_eq!(
        l1.ctx().bits().verify_overlap(&a, &b_forged, BitOff::ZERO, &mut budget),
        Some(false)
    );
    assert_eq!(l1.stats.transport_fallbacks, 0);

    l1.era.push_bit_era(a);
    l1.era.push_bit_era(b_real);
    l1.era.push_bit_era(b_forged);
    l1.era.push_bit_era(full_a);
    l1.drain_era();
    store.teardown_constants(&mut l1.stats, &mut l1.era);
    assert_eq!(store.counters.live_bits.load(Ordering::Relaxed), 0);
    assert_eq!(store.bit_dir.total_entries(), 0);
    assert_eq!(live_bigs_count(), 0);
}

#[test]
fn test_deque_cons_snoc_deep_spine_parity() {
    let store = SharedL1Store::new(L1Config::default());
    let mut l1 = L1Net1T::new(store.clone());
    let mut rng = Rng64::new(0xdead_beef_cafe_1234);

    let mut cur = BitRef::Empty;
    let mut expected = String::new();

    // 400 alternating front-pushes, back-pushes, small front-drops, and takes!
    for step in 0..400 {
        let op = step % 5;
        if op == 0 || op == 1 || expected.len() < 120 {
            let chunk_len = (rng.gen_range(24) + 1) as usize;
            let mut cs = String::with_capacity(chunk_len);
            for _ in 0..chunk_len {
                cs.push(if (rng.next_u64() & 1) == 0 { '0' } else { '1' });
            }
            let cbit = l1.ctx().bits().bit_from_str(&cs);
            if op == 0 {
                cur = l1.ctx().bits().bit_cat(Pass::Move(cbit), Pass::Move(cur));
                expected = format!("{}{}", cs, expected);
            } else {
                cur = l1.ctx().bits().bit_cat(Pass::Move(cur), Pass::Move(cbit));
                expected.push_str(&cs);
            }
        } else if op == 2 || op == 3 {
            let drop_k = (rng.gen_range(20) + 1).min(expected.len());
            cur = l1
                .ctx()
                .bits()
                .bit_drop(Pass::Move(cur), &BitLen::from_u64(drop_k as u64));
            expected = expected[drop_k..].to_string();
        } else {
            // Take a long prefix and verify prefix_hash_exact + bit_is_prefix_sync!
            let take_k = (expected.len() * 3 / 4).max(1);
            let pref = l1
                .ctx()
                .bits()
                .bit_take(Pass::Share(&cur), &BitLen::from_u64(take_k as u64));
            assert!(l1.ctx().bits().bit_is_prefix_sync(&pref, &cur));
            let (ph1, ph2, _, _) = l1
                .ctx()
                .bits()
                .prefix_hash_exact(&cur, &BitLen::from_u64(take_k as u64));
            assert_eq!((ph1, ph2), (pref.h1(), pref.h2()));
            l1.era.push_bit_era(pref);
        }
        if step % 20 == 0 {
            let got = BitCtx::<EraQueue>::bit_to_str(&cur, 200_000).unwrap();
            assert_eq!(got, expected, "Deque parity drift at step {}", step);
        }
    }
    let final_s = BitCtx::<EraQueue>::bit_to_str(&cur, 200_000).unwrap();
    assert_eq!(final_s, expected);
    assert!(
        l1.stats.max_bit_height <= 32,
        "Deque height exploded: {}",
        l1.stats.max_bit_height
    );
    assert!(l1.stats.deque_head_hits > 0, "Expected HeadBuf/TailBuf hits");

    l1.era.push_bit_era(cur);
    l1.drain_era();
    store.teardown_constants(&mut l1.stats, &mut l1.era);
    assert_eq!(store.counters.live_bits.load(Ordering::Relaxed), 0);
    assert_eq!(store.bit_dir.total_entries(), 0);
    assert_eq!(live_bigs_count(), 0);
}

#[test]
fn test_oncelock_shortcut_concurrency_and_zero_leaks() {
    // Disable AVL during construction to build a deep imbalanced Cat spine (depth ~ 80)
    // where `OnceLock` interior shortcuts MUST install & flatten across concurrent readers!
    let mut cfg_sc = L1Config::default();
    cfg_sc.enable_dag_safe_avl = false;
    cfg_sc.enable_boundary_cancel = false;
    cfg_sc.enable_thompson_shift = false;
    cfg_sc.enable_pow = false;
    cfg_sc.enable_shortcut = true;

    let mut cfg_nosc = cfg_sc;
    cfg_nosc.enable_shortcut = false;

    let build_deep_spine = |store: &std::sync::Arc<SharedL1Store>| -> (RopeRef, L1Net1T) {
        let mut l1 = L1Net1T::new(store.clone());
        let mut r = RopeRef::Id;
        for i in 0..80i64 {
            let b = l1.ctx().mk_bshift(i % 4, 1, (i & 1) == 0);
            r = l1.ctx().mk_cat(Pass::Move(r), Pass::Move(b), 0);
        }
        (r, l1)
    };

    let store_ref = SharedL1Store::new(cfg_nosc);
    let (rope_ref, mut l1_ref) = build_deep_spine(&store_ref);
    let mut ref_worker = L1Worker::new(store_ref.clone());
    let (exp_s, exp_b) = ref_worker.eval_base_mt(&rope_ref);
    let exp_str = BitCtx::<EraQueue>::bit_to_str(&exp_b, 100_000).unwrap();
    ref_worker.era.push_bit_era(exp_b);
    ref_worker.drain_era();
    l1_ref.era.push_rope_era(rope_ref);
    l1_ref.drain_era();
    store_ref.teardown_constants(&mut l1_ref.stats, &mut l1_ref.era);
    assert_eq!(store_ref.counters.live_ropes.load(Ordering::Relaxed), 0);

    // Now test concurrent 4-thread evaluation on a shared (rc > 1) deep spine with OnceLock shortcut!
    let store_sc = SharedL1Store::new(cfg_sc);
    let (rope_sc, mut l1_sc) = build_deep_spine(&store_sc);
    assert!(rope_sc.depth() >= 60, "Expected deep imbalanced spine, got {}", rope_sc.depth());

    let mut handles = Vec::new();
    for _ in 0..4 {
        let st = store_sc.clone();
        let rc = rope_sc.clone();
        let exp_str_c = exp_str.clone();
        handles.push(thread::spawn(move || {
            let mut w = L1Worker::new(st);
            for _ in 0..10 {
                let (s_out, b_out) = w.eval_base_mt(&rc);
                assert_eq!(s_out, exp_s);
                let got_str = BitCtx::<EraQueue>::bit_to_str(&b_out, 100_000).unwrap();
                assert_eq!(got_str, exp_str_c);
                w.era.push_bit_era(b_out);
                // Also evaluate directly via eval_bbox at multiple slots to exercise shortcut_hits!
                let (s2, p2, pop2, rem2) = w.eval_bbox(&rc, false, 1, BitRef::Empty);
                let _ = s2;
                w.era.push_bit_era(p2);
                w.era.push_bit_era(pop2);
                w.era.push_bit_era(rem2);
            }
            w.era.push_rope_era(rc);
            w.drain_era();
            w.stats
        }));
    }

    let mut tot_installs = 0u64;
    let mut tot_hits = 0u64;
    for h in handles {
        let st = h.join().unwrap();
        tot_installs += st.shortcut_installs;
        tot_hits += st.shortcut_hits;
    }
    assert!(tot_installs > 0, "Expected OnceLock shortcut installs > 0");
    assert!(tot_hits > 0, "Expected OnceLock shortcut hits > 0");

    l1_sc.era.push_rope_era(rope_sc);
    l1_sc.drain_era();
    store_sc.teardown_constants(&mut l1_sc.stats, &mut l1_sc.era);
    let alloc_r = store_sc.counters.rope_allocated.load(Ordering::Relaxed);
    let recl_r = store_sc.counters.rope_reclaimed.load(Ordering::Relaxed);
    let alloc_b = store_sc.counters.bit_allocated.load(Ordering::Relaxed);
    let recl_b = store_sc.counters.bit_reclaimed.load(Ordering::Relaxed);
    assert_eq!(alloc_r, recl_r, "OnceLock shortcut leaked RopeCells!");
    assert_eq!(alloc_b, recl_b, "OnceLock shortcut leaked BitCells!");
    assert_eq!(store_sc.counters.live_ropes.load(Ordering::Relaxed), 0);
    assert_eq!(store_sc.counters.live_bits.load(Ordering::Relaxed), 0);
    assert_eq!(store_sc.rope_dir.total_entries(), 0);
    assert_eq!(store_sc.bit_dir.total_entries(), 0);
    assert_eq!(live_bigs_count(), 0);
}

#[test]
fn test_conjugate_power_2_60_and_transport_lcp() {
    let store = SharedL1Store::new(L1Config::default());
    let mut l1 = L1Net1T::new(store.clone());

    let (lhs, rhs, rhs_flip) = {
        let mut ctx = l1.ctx();
        let mut bc = ctx.bits();
        let u = bc.bit_from_str("01100101001");
        let v = bc.bit_from_str("1001101011010");
        let uv = bc.bit_cat(Pass::Share(&u), Pass::Share(&v));
        let vu = bc.bit_cat(Pass::Share(&v), Pass::Share(&u));
        let exp = BitLen::from_u64(1u64 << 60);
        let uv_pow = bc.mk_bit_repeat(Pass::Move(uv), exp.clone());
        let vu_pow = bc.mk_bit_repeat(Pass::Move(vu), exp.clone());
        let lhs = bc.bit_cat(Pass::Move(uv_pow), Pass::Share(&u));
        let rhs = bc.bit_cat(Pass::Share(&u), Pass::Move(vu_pow));

        let u_flip = bc.bit_from_str("11100101001");
        let vu2 = bc.bit_cat(Pass::Share(&v), Pass::Share(&u));
        let vu_pow2 = bc.mk_bit_repeat(Pass::Move(vu2), exp);
        let rhs_flip = bc.bit_cat(Pass::Move(u_flip), Pass::Move(vu_pow2));

        bc.emit_era_bit(u);
        bc.emit_era_bit(v);
        (lhs, rhs, rhs_flip)
    };
    l1.drain_era();

    let steps_before = l1.stats.l1_steps;
    let eq = l1.ctx().bits().bit_eq_sync(&lhs, &rhs);
    let eq_steps = l1.stats.l1_steps - steps_before;
    assert!(eq, "(uv)^(2^60) u == u (vu)^(2^60) must hold");
    assert!(eq_steps <= 128, "Conjugate power equality took too many steps: {}", eq_steps);

    let steps_f0 = l1.stats.l1_steps;
    let neq = l1.ctx().bits().bit_eq_sync(&lhs, &rhs_flip);
    let flip_steps = l1.stats.l1_steps - steps_f0;
    assert!(!neq, "1-bit flip must be rejected");
    assert!(flip_steps <= 16, "1-bit flip took too many steps: {}", flip_steps);

    let lcp_eq = l1.ctx().bits().transport_lcp_sync(
        &lhs,
        &BitLen::ZERO,
        &rhs,
        &BitLen::ZERO,
        lhs.length_ref(),
    );
    assert_eq!(lcp_eq, lhs.length());
    let lcp_flip = l1.ctx().bits().transport_lcp_sync(
        &lhs,
        &BitLen::ZERO,
        &rhs_flip,
        &BitLen::ZERO,
        lhs.length_ref(),
    );
    assert_eq!(lcp_flip, BitLen::ZERO);
    assert_eq!(l1.stats.transport_fallbacks, 0);

    l1.era.push_bit_era(lhs);
    l1.era.push_bit_era(rhs);
    l1.era.push_bit_era(rhs_flip);
    l1.drain_era();
    store.teardown_constants(&mut l1.stats, &mut l1.era);
    assert_eq!(
        store.counters.bit_allocated.load(Ordering::Relaxed),
        store.counters.bit_reclaimed.load(Ordering::Relaxed)
    );
    assert_eq!(store.counters.live_bits.load(Ordering::Relaxed), 0);
    assert_eq!(store.bit_dir.total_entries(), 0);
    assert_eq!(live_bigs_count(), 0);
}

#[test]
fn test_randomized_transport_lcp_and_cursor_queries() {
    let store = SharedL1Store::new(L1Config::default());
    let mut l1 = L1Net1T::new(store.clone());
    let mut rng = Rng64::new(0x1234_5678_9abc_def0);

    fn gen_tree(l1: &mut L1Net1T, rng: &mut Rng64, depth: usize) -> (BitRef, String) {
        if depth == 0 || rng.gen_range(4) == 0 {
            let len = rng.gen_range(24) + 1;
            let mut s = String::with_capacity(len);
            for _ in 0..len {
                s.push(if (rng.next_u64() & 1) == 0 { '0' } else { '1' });
            }
            let b = l1.ctx().bits().bit_from_str(&s);
            return (b, s);
        }
        if rng.gen_range(3) == 0 {
            let (base, bs) = gen_tree(l1, rng, depth - 1);
            let cnt = rng.gen_range(4) + 1;
            let rep = l1
                .ctx()
                .bits()
                .mk_bit_repeat(Pass::Move(base), BitLen::from_u64(cnt as u64));
            return (rep, bs.repeat(cnt));
        }
        let (a, sa) = gen_tree(l1, rng, depth - 1);
        let (b, sb) = gen_tree(l1, rng, depth - 1);
        let c = l1.ctx().bits().bit_cat(Pass::Move(a), Pass::Move(b));
        (c, format!("{}{}", sa, sb))
    }

    for _ in 0..200 {
        let (a, sa) = gen_tree(&mut l1, &mut rng, 4);
        let (b, sb) = gen_tree(&mut l1, &mut rng, 4);
        assert_eq!(BitCtx::<EraQueue>::bit_to_str(&a, 200_000).unwrap(), sa);
        assert_eq!(BitCtx::<EraQueue>::bit_to_str(&b, 200_000).unwrap(), sb);

        let la = sa.len();
        let lb = sb.len();
        let oa = rng.gen_range(la);
        let ob = rng.gen_range(lb);
        let max_lim = (la - oa).min(lb - ob);
        let lim = rng.gen_range(max_lim + 1);

        let sa_sub = &sa.as_bytes()[oa..oa + lim];
        let sb_sub = &sb.as_bytes()[ob..ob + lim];
        let exp_lcp = sa_sub
            .iter()
            .zip(sb_sub.iter())
            .take_while(|(x, y)| x == y)
            .count();

        let oa_l = BitLen::from_u64(oa as u64);
        let ob_l = BitLen::from_u64(ob as u64);
        let lim_l = BitLen::from_u64(lim as u64);

        let got_lcp = l1
            .ctx()
            .bits()
            .transport_lcp_sync(&a, &oa_l, &b, &ob_l, &lim_l);
        assert_eq!(got_lcp, BitLen::from_u64(exp_lcp as u64));

        let got_eq = l1
            .ctx()
            .bits()
            .transport_range_sync(&a, &oa_l, &b, &ob_l, &lim_l);
        assert_eq!(got_eq, exp_lcp == lim);

        let exp_lz = sa_sub.iter().take_while(|&&c| c == b'0').count();
        let got_lz = l1.ctx().bits().bit_lead_zeros_at(&a, &oa_l, &lim_l);
        assert_eq!(got_lz, BitLen::from_u64(exp_lz as u64));

        let exp_lo = sa_sub.iter().take_while(|&&c| c == b'1').count();
        let got_lo = l1.ctx().bits().bit_lead_ones_at(&a, &oa_l, &lim_l);
        assert_eq!(got_lo, BitLen::from_u64(exp_lo as u64));

        let end_p = rng.gen_range(la + 1);
        let exp_tz = sa.as_bytes()[..end_p]
            .iter()
            .rev()
            .take_while(|&&c| c == b'0')
            .count();
        let got_tz = l1
            .ctx()
            .bits()
            .bit_trail_zeros_at(&a, &BitLen::from_u64(end_p as u64));
        assert_eq!(got_tz, BitLen::from_u64(exp_tz as u64));

        l1.era.push_bit_era(a);
        l1.era.push_bit_era(b);
        l1.drain_era();
    }

    store.teardown_constants(&mut l1.stats, &mut l1.era);
    assert_eq!(store.counters.live_bits.load(Ordering::Relaxed), 0);
    assert_eq!(store.counters.live_ropes.load(Ordering::Relaxed), 0);
    assert_eq!(live_bigs_count(), 0);
}

#[test]
fn test_dead_fan_exact_readback_and_multicore_confluence() {
    let expected_nf = "0000011100001110000111010";
    for k in [4usize, 8, 12, 16] {
        let mut arena = TermArena::new();
        let root = make_dead_fan(&mut arena, k);
        for mode in ["fifo_sync", "1t", "2t", "4t"] {
            let (blc, _, _, _, _) = run_and_readback(&arena, root, mode, 500_000);
            assert_eq!(
                blc, expected_nf,
                "DeadFan({}) NF mismatch under {}",
                k, mode
            );
        }
    }
}

#[test]
fn test_tests_eal_subset_exact_readback_and_zero_leaks() {
    let path = r"d:\Documents\Google Gemini\Bookkeeping Research\research_auto_eta\dir8_strong_reduction_tests\repo\tests_eal";
    let txt = fs::read_to_string(path).expect("read tests_eal");
    let cases = parse_test_file(&txt).expect("parse tests_eal");
    assert!(cases.len() >= 100);

    for tc in &cases[..100] {
        let (arena, root) = TermArena::parse_blc(&tc.source).unwrap();
        let (blc_1t, _, _, _, _) = run_and_readback(&arena, root, "fifo_sync", 2_000_000);
        let (blc_4t, _, _, _, _) = run_and_readback(&arena, root, "4t", 2_000_000);
        assert_eq!(blc_1t, tc.normal, "tests_eal mismatch on {}", tc.label);
        assert_eq!(blc_4t, tc.normal, "tests_eal 4T mismatch on {}", tc.label);
    }
}

#[test]
fn test_core_families_1t_2t_4t_exact_confluence_and_zero_leaks() {
    let cases: Vec<(&str, TermArena, TermId)> = vec![
        { let mut a = TermArena::new(); let r = make_dist_k(&mut a, 1); ("dist_1", a, r) },
        { let mut a = TermArena::new(); let r = make_dist_k(&mut a, 4); ("dist_4", a, r) },
        { let mut a = TermArena::new(); let r = make_dist_k(&mut a, 8); ("dist_8", a, r) },
        { let mut a = TermArena::new(); let r = make_dist_k(&mut a, 12); ("dist_12", a, r) },
        { let mut a = TermArena::new(); let r = make_rc2_not_c2g(&mut a, 8); ("RC2^8", a, r) },
        { let mut a = TermArena::new(); let r = make_rc2_not_c2g(&mut a, 16); ("RC2^16", a, r) },
        { let mut a = TermArena::new(); let r = make_rc2_not_c2g(&mut a, 24); ("RC2^24", a, r) },
        { let mut a = TermArena::new(); let r = make_rc2_not_c2g(&mut a, 32); ("RC2^32", a, r) },
        { let mut a = TermArena::new(); let r = make_multiquery(&mut a, 4); ("MultiQuery(4)", a, r) },
        { let mut a = TermArena::new(); let r = make_multiquery(&mut a, 8); ("MultiQuery(8)", a, r) },
        { let mut a = TermArena::new(); let r = make_multiquery(&mut a, 12); ("MultiQuery(12)", a, r) },
        { let mut a = TermArena::new(); let r = make_unsafe_ls_btree(&mut a, 8); ("btree(8)", a, r) },
        { let mut a = TermArena::new(); let r = make_unsafe_ls_btree(&mut a, 16); ("btree(16)", a, r) },
        { let mut a = TermArena::new(); let r = make_unsafe_ls_btree(&mut a, 32); ("btree(32)", a, r) },
        { let mut a = TermArena::new(); let r = make_sq_alt_f0f1(&mut a, 1); ("SqAlt(1)", a, r) },
        { let mut a = TermArena::new(); let r = make_sq_alt_f0f1(&mut a, 2); ("SqAlt(2)", a, r) },
        { let mut a = TermArena::new(); let r = make_sq_alt_f0f1(&mut a, 3); ("SqAlt(3)", a, r) },
        { let mut a = TermArena::new(); let r = make_sq_alt_f0f1(&mut a, 4); ("SqAlt(4)", a, r) },
        { let mut a = TermArena::new(); let r = make_comm4_sq(&mut a, 1); ("Comm4_Sq(1)", a, r) },
        { let mut a = TermArena::new(); let r = make_comm4_sq(&mut a, 2); ("Comm4_Sq(2)", a, r) },
    ];

    for (name, arena, root) in &cases {
        let (nf_exp, u_exp, ann_exp, comm_exp, _) = run_and_readback(arena, *root, "fifo_sync", 200_000);
        for mode in ["1t", "2t", "4t"] {
            let (nf, u, ann, comm, _) = run_and_readback(arena, *root, mode, 200_000);
            assert_eq!(nf, nf_exp, "NF mismatch on {} under {}", name, mode);
            assert_eq!(ann, ann_exp, "dup_ann mismatch on {} under {}", name, mode);
            assert_eq!(comm, comm_exp, "dup_comm mismatch on {} under {}", name, mode);
            assert_eq!(u, u_exp, "u_commits mismatch on {} under {}", name, mode);
        }
    }

    let mut evo_a = TermArena::new();
    let evo_r = make_evo_1034(&mut evo_a);
    for th in [1usize, 2, 4] {
        let mut m = IN4INMachine::new(L1Config::default());
        m.compile_term(&evo_a, evo_r);
        m.run_mt(th, 5_000, 0.0);
        assert_eq!(m.stats.u_commits, 5_000);
        assert_eq!(m.stats.cert_violations, 0);
        let audit = m.teardown_and_audit_rc();
        assert!(audit.leak_free, "evo_1034 leak under {}T", th);
        assert_eq!(audit.live_bigs_after_teardown, 0);
    }
}

#[test]
fn test_10_schedule_and_multicore_confluence() {
    let schedules = [
        "fifo_sync",
        "lifo_sync",
        "fifo_interleaved",
        "l0_greedy",
        "rand_1",
        "rand_2",
        "rand_3",
        "rand_4",
        "rand_5",
        "rand_6",
        "1t",
        "2t",
        "4t",
    ];
    let stress_cases: Vec<(&str, TermArena, TermId)> = vec![
        { let mut a = TermArena::new(); let r = make_dist_k(&mut a, 4); ("dist_4", a, r) },
        { let mut a = TermArena::new(); let r = make_multiquery(&mut a, 8); ("MultiQuery(8)", a, r) },
        { let mut a = TermArena::new(); let r = make_sq_alt_f0f1(&mut a, 2); ("SqAlt(2)", a, r) },
        { let mut a = TermArena::new(); let r = make_comm4_sq(&mut a, 1); ("Comm4_Sq(1)", a, r) },
        { let mut a = TermArena::new(); let r = make_unsafe_ls_btree(&mut a, 12); ("btree(12)", a, r) },
    ];

    for (name, arena, root) in &stress_cases {
        let mut ref_nf = String::new();
        let mut ref_ann = 0u64;
        let mut ref_comm = 0u64;
        for (idx, &sched) in schedules.iter().enumerate() {
            let (nf, _, ann, comm, _) = run_and_readback(arena, *root, sched, 100_000);
            if idx == 0 {
                ref_nf = nf;
                ref_ann = ann;
                ref_comm = comm;
            } else {
                assert_eq!(nf, ref_nf, "Confluence NF drift on {} ({})", name, sched);
                assert_eq!(ann, ref_ann, "Confluence ANN drift on {} ({})", name, sched);
                assert_eq!(comm, ref_comm, "Confluence COMM drift on {} ({})", name, sched);
            }
        }
    }
}

#[test]
fn test_omega_100k_strict_o1_space_and_zero_leaks() {
    let mut arena = TermArena::new();
    let root = make_omega(&mut arena);

    // 1. Explicit 1T first-order agent schedule
    {
        let mut m = IN4INMachine::new(L1Config::default());
        m.compile_term(&arena, root);
        m.run_1t(Schedule1T::FifoSync, 100_000, 0.0);
        let reach = m.audit_live_reachability();
        let u = m.stats.u_commits;
        let max_l0 = m.stats.max_live_l0;
        let certs = m.stats.cert_violations;
        let audit = m.teardown_and_audit_rc();

        assert_eq!(u, 100_000);
        assert_eq!(certs, 0);
        assert!(max_l0 <= 16, "Omega(100k) max_live_L0={} not O(1)", max_l0);
        assert!(
            audit.max_live_l1_agents <= 16,
            "Omega(100k) max_live_L1={} not O(1)",
            audit.max_live_l1_agents
        );
        assert!(
            audit.max_live_memo_cells <= 24,
            "Omega(100k) max_live_MemoCells={} exceeded 24!",
            audit.max_live_memo_cells
        );
        assert_eq!(reach.unreachable_total, 0, "Omega(100k) online unreachable != 0");
        assert!(audit.leak_free, "Omega(100k) teardown leak!");
        assert_eq!(audit.live_bigs_after_teardown, 0);
    }

    // 2. Worker 1T, 2T, 4T on Omega(100k)
    for th in [1usize, 2, 4] {
        let mut m = IN4INMachine::new(L1Config::default());
        m.compile_term(&arena, root);
        m.run_mt(th, 100_000, 0.0);
        let reach = m.audit_live_reachability();
        let audit = m.teardown_and_audit_rc();
        assert_eq!(m.stats.u_commits, 100_000);
        assert_eq!(m.stats.cert_violations, 0);
        assert!(m.stats.max_live_l0 <= 16);
        assert!(
            audit.max_live_memo_cells <= 24,
            "Omega(100k) {}T max_live_MemoCells={} exceeded 24!",
            th,
            audit.max_live_memo_cells
        );
        assert_eq!(reach.unreachable_total, 0);
        assert!(audit.leak_free);
        assert_eq!(audit.live_bigs_after_teardown, 0);
    }

    // 3. Omega_ERA(10k)
    let mut era_a = TermArena::new();
    let era_r = make_omega_era(&mut era_a);
    let mut m = IN4INMachine::new(L1Config::default());
    m.compile_term(&era_a, era_r);
    m.run_1t(Schedule1T::FifoSync, 10_000, 0.0);
    let reach = m.audit_live_reachability();
    let audit = m.teardown_and_audit_rc();
    assert_eq!(m.stats.u_commits, 10_000);
    assert_eq!(m.stats.cert_violations, 0);
    assert!(m.stats.max_live_l0 <= 24);
    assert!(audit.max_live_memo_cells <= 24);
    assert_eq!(reach.unreachable_total, 0);
    assert!(audit.leak_free);
    assert_eq!(audit.live_bigs_after_teardown, 0);
}

#[test]
fn test_v02_repmod_fc6_4step_and_shifted_rep_exactness() {
    // 1. Direct exactness test for Period-Modulo `RepMod` (2-copy & `c0 >= 1` canonicalization):
    let store = SharedL1Store::new(L1Config::default());
    let mut l1 = L1Net1T::new(store.clone());

    // Build non-unary base `P` of length 130 ( > 64 so it isn't collapsed to Lit)
    let p_str: String = (0..130)
        .map(|i| if (i * 7 + i / 3) % 5 < 2 { '1' } else { '0' })
        .collect();
    let p_ref = l1.ctx().bits().bit_from_str(&p_str);
    let rep_big = l1
        .ctx()
        .bits()
        .mk_bit_repeat(Pass::Share(&p_ref), BitLen::from_u64(10_000));

    // Take shifted windows of `P^10000` crossing 1 period boundary (`ov_len <= |P|`) and > 1 period (`ov_len > |P|`)
    let mut doubled = String::new();
    for _ in 0..4 {
        doubled.push_str(&p_str);
    }
    for &(shift, wlen) in &[
        (130 * 500 + 80usize, 100usize),
        (130 * 4999 + 115, 95),
        (130 * 1234 + 37, 210),
        (130 * 8888 + 1, 129),
    ] {
        let in_p = shift % 130;
        let win_str = &doubled[in_p..in_p + wlen];
        let win_ref = l1.ctx().bits().bit_from_str(win_str);
        // True overlap: `rep_big` at 0, `win_ref` at `+shift` -> `verify_overlap(rep_big, win_ref, +shift)` == true
        let mut budget = 100_000u64;
        let ok1 = l1.ctx().bits().verify_overlap(
            &rep_big,
            &win_ref,
            BitOff::from_i64(shift as i64),
            &mut budget,
        );
        assert_eq!(ok1, Some(true), "RepMod true match failed (a=Rep) shift={}", shift);
        // Symmetric: `win_ref` at 0, `rep_big` at `-shift`
        let mut budget2 = 100_000u64;
        let ok2 = l1.ctx().bits().verify_overlap(
            &win_ref,
            &rep_big,
            BitOff::from_neg_len(&BitLen::from_u64(shift as u64)),
            &mut budget2,
        );
        assert_eq!(ok2, Some(true), "RepMod true match failed (b=Rep) shift={}", shift);

        // Mutate 1 bit near the end -> MUST return false!
        let mut bad_bytes = win_str.as_bytes().to_vec();
        let flip_idx = wlen - 3;
        bad_bytes[flip_idx] = if bad_bytes[flip_idx] == b'0' { b'1' } else { b'0' };
        let bad_str = String::from_utf8(bad_bytes).unwrap();
        let bad_ref = l1.ctx().bits().bit_from_str(&bad_str);
        let mut b3 = 100_000u64;
        assert_eq!(
            l1.ctx().bits().verify_overlap(
                &rep_big,
                &bad_ref,
                BitOff::from_i64(shift as i64),
                &mut b3
            ),
            Some(false),
            "RepMod false positive (a=Rep) shift={}",
            shift
        );
        let mut b4 = 100_000u64;
        assert_eq!(
            l1.ctx().bits().verify_overlap(
                &bad_ref,
                &rep_big,
                BitOff::from_neg_len(&BitLen::from_u64(shift as u64)),
                &mut b4
            ),
            Some(false),
            "RepMod false positive (b=Rep) shift={}",
            shift
        );

        l1.era.push_bit_era(win_ref);
        l1.era.push_bit_era(bad_ref);
        l1.drain_era();
    }

    l1.era.push_bit_era(p_ref);
    l1.era.push_bit_era(rep_big);
    l1.drain_era();
    store.teardown_constants(&mut l1.stats, &mut l1.era);
    assert_eq!(store.counters.live_bits.load(Ordering::Relaxed), 0);
    assert_eq!(live_bigs_count(), 0);

    // 2. Track 26E adversarial family `FC6_4step`: must halt cleanly, zero fallbacks, 1T/4T exact confluence!
    let mut arena = TermArena::new();
    let root = make_fc_4step(&mut arena, 6);
    let (nf_1t, u_1t, ann_1t, comm_1t, _) = run_and_readback(&arena, root, "1t", 500_000);
    let (nf_4t, u_4t, ann_4t, comm_4t, _) = run_and_readback(&arena, root, "4t", 500_000);
    assert_eq!(nf_1t, nf_4t);
    assert_eq!(u_1t, u_4t);
    assert_eq!(ann_1t, ann_4t);
    assert_eq!(comm_1t, comm_4t);
    assert!(u_1t > 0);
}

#[test]
fn test_v03_layer0_32b_fast_start_demand_walk_and_closed_box_convergence() {
    // 1. Exact 32-byte Layer0Cell layout (0.5 L1 cache line, 100% safe Rust!)
    assert_eq!(std::mem::size_of::<Layer0Cell>(), 32);

    let mut arena = TermArena::new();
    let mut env = std_env(&mut arena);
    let i_blc = arena.to_blc(env["I"]);
    let c6_blc = arena.to_blc(env["C6"]);

    // 2. EAL term (`C2 C3`) completes purely in Layer-0 with ZERO Layer-1 MemoCell allocations!
    let eal_term = parse_named(&mut arena, "C2 C3", &env).unwrap();
    let res_eal = reduce_converged(&arena, eal_term, ConvergedConfig::default(), 100_000, 5.0, true)
        .unwrap();
    assert!(res_eal.stats.halted);
    assert!(res_eal.stats.layer0_completed, "EAL term must complete in Layer-0!");
    assert!(!res_eal.stats.layer0_fallback);
    assert_eq!(res_eal.audit.allocated_memo_cells, 0, "Zero Layer-1 MemoCells on EAL!");
    assert!(res_eal.audit.leak_free);
    let (ra, rr) = res_eal.readback.unwrap();
    let c9 = arena.church(9);
    let c9_blc = arena.to_blc(c9);
    assert_eq!(ra.to_blc(rr), c9_blc);

    // 3. Non-EAL term (`SqAltF0F1(2)`) hits first `dup_comm` in Layer-0 and promotes seamlessly
    //    to Two-Layer Fused IN4IN under DemandWalk with 0 leaks and exact NF parity!
    let sq2 = make_sq_alt_f0f1(&mut arena, 2);
    let (nf_ref, _, _, _, _) = run_and_readback(&arena, sq2, "1t", 200_000);
    let res_sq2 = reduce_converged(
        &arena,
        sq2,
        ConvergedConfig {
            enable_layer0_fast_start: true,
            accel: AccelConfig::default(),
            schedule: FastSchedule::DemandWalk,
            ..ConvergedConfig::default()
        },
        500_000,
        10.0,
        true,
    )
    .unwrap();
    assert!(res_sq2.stats.halted);
    assert!(!res_sq2.stats.layer0_completed);
    assert!(res_sq2.stats.layer0_fallback, "Expected seamless Layer-0 -> IN4IN promotion!");
    assert!(res_sq2.audit.leak_free);
    assert_eq!(res_sq2.audit.live_bigs_after_teardown, 0);
    let (ra2, rr2) = res_sq2.readback.unwrap();
    assert_eq!(ra2.to_blc(rr2), nf_ref);

    // 4. WHNF K I Omega + Y-combinator factorial(3) == C6 + Infinite stream head under DemandWalk
    //    tested BOTH with Layer-0 fast-start ON and OFF (forcing Two-Layer Fused IN4IN DemandWalk!).
    let k_i_omega = parse_named(&mut arena, "K I ((λx. x x) (λx. x x))", &env).unwrap();
    let y = parse_named(&mut arena, "λf. (λx. f (x x)) (λx. f (x x))", &env).unwrap();
    env.insert("Y".into(), y);
    let tru = parse_named(&mut arena, "λa b. a", &env).unwrap();
    let fls = parse_named(&mut arena, "λa b. b", &env).unwrap();
    env.insert("TRUE".into(), tru);
    env.insert("FALSE".into(), fls);
    let iszero = parse_named(&mut arena, "λn. n (λx. FALSE) TRUE", &env).unwrap();
    env.insert("ISZERO".into(), iszero);
    let pred = parse_named(&mut arena, "λn f x. n (λg h. h (g f)) (λu. x) (λu. u)", &env).unwrap();
    env.insert("PRED".into(), pred);
    let mult = parse_named(&mut arena, "λm n f x. m (n f) x", &env).unwrap();
    env.insert("MULT".into(), mult);
    let fact3 = parse_named(
        &mut arena,
        "Y (λf n. ISZERO n C1 (MULT n (f (PRED n)))) C3",
        &env,
    )
    .unwrap();
    let inf_head = parse_named(&mut arena, "(Y (λs k. k I s)) (λh t. h)", &env).unwrap();

    for &use_l0 in &[true, false] {
        let cfg = ConvergedConfig {
            enable_layer0_fast_start: use_l0,
            accel: AccelConfig::default(),
            schedule: FastSchedule::DemandWalk,
            placement: Placement::AllLapp,
            root_demand: RootDemand::None,
            ..ConvergedConfig::default()
        };
        let r1 = reduce_converged(&arena, k_i_omega, cfg.clone(), 100_000, 5.0, true).unwrap();
        assert!(r1.stats.halted, "K I Omega did not halt (l0={})", use_l0);
        assert!(r1.audit.leak_free, "K I Omega leaked (l0={})", use_l0);
        let (a1, id1) = r1.readback.unwrap();
        assert_eq!(a1.to_blc(id1), i_blc);

        let r2 = reduce_converged(&arena, fact3, cfg.clone(), 200_000, 5.0, true).unwrap();
        assert!(r2.stats.halted, "Y fact 3 did not halt (l0={})", use_l0);
        assert!(r2.audit.leak_free, "Y fact 3 leaked (l0={})", use_l0);
        let (a2, id2) = r2.readback.unwrap();
        assert!(TermArena::eta_eq_blc(&a2.to_blc(id2), &c6_blc).unwrap());

        let r3 = reduce_converged(&arena, inf_head, cfg, 100_000, 5.0, true).unwrap();
        assert!(r3.stats.halted, "inf_head did not halt (l0={})", use_l0);
        assert!(r3.audit.leak_free, "inf_head leaked (l0={})", use_l0);
        let (a3, id3) = r3.readback.unwrap();
        assert_eq!(a3.to_blc(id3), i_blc);
    }

    assert_eq!(live_bigs_count(), 0);
}
