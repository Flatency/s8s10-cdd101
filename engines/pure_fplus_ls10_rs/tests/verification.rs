use std::cmp::Ordering;
use std::mem::size_of;

use ls10_bk_rs_v38::benchmarks::{
    make_barrington_4wire_cvp, make_c2_tower, make_comm4_sq, make_dead_fan, make_dist_k,
    make_double_conj_m, make_evo_1034, make_evo_cubic_chain, make_fc_4step, make_lm_b,
    make_min_b68f0_lin, make_mixed_barr_c2, make_multiquery, make_omega, make_rc2_not_c2g,
    make_sq_alt_f0f1, make_unsafe_ls_btree_v1, std_env,
};
use ls10_bk_rs_v38::bits::{
    fast_is_prefix, live_bigs_count, live_bits_count, BitLen, BitNode, BitOff, BitSlp, BitView,
    LSDyadicPoint, LocalBitOps, INLINE_MAX_LEN,
};
use ls10_bk_rs_v38::layer0::{AccelConfig, Layer0Cell, Placement, PortId, RootDemand, Schedule};
use ls10_bk_rs_v38::layer1::{reduce_term, EngineConfig, LS10Cell};
use ls10_bk_rs_v38::rope::{
    live_ropes_count, BShiftOp, CacheSlot, CatCache16, CatCache8, InlineBShift, LSRope,
    LSRopeConfig, LSRopeEval, LSSafeRope, LSSafeRopeOps, TarjanMode,
};
use ls10_bk_rs_v38::term::{parse_named, TermArena, TermId};

#[test]
fn test_memory_layouts() {
    assert_eq!(size_of::<PortId>(), 8);
    assert_eq!(size_of::<BitSlp>(), 8); // -8B vs v2 (8-byte tagged register value!)
    assert_eq!(size_of::<LSDyadicPoint>(), 16); // -8B vs v2 (fits in 2 registers!)
    assert_eq!(size_of::<Layer0Cell>(), 32); // 0.5 L1 cache line
    assert_eq!(size_of::<InlineBShift>(), 12);
    assert_eq!(size_of::<LSRope>(), 16);
    assert_eq!(size_of::<LS10Cell>(), 96); // -8B vs v2 (EXACT 1.5 L1 cache lines!)
    assert_eq!(size_of::<BitNode>(), 112); // -48B vs v3.5! Hybrid 16B BitLen (Inline127|BigUInt) + u16 height + p1/p2 + head64 + uid!
    assert_eq!(size_of::<BitLen>(), 16);
    assert_eq!(size_of::<BitOff>(), 24);
    assert_eq!(size_of::<BShiftOp>(), 16);
    assert_eq!(size_of::<LSSafeRope>(), 72); // -8B vs v2 (deleted unfolded_len!)
    assert_eq!(size_of::<CacheSlot>(), 24); // -24B vs v2!
    assert_eq!(size_of::<CatCache8>(), 272); // -128B vs v2 (1-cache-line SoA keys!)
    assert_eq!(size_of::<CatCache16>(), 528); // -256B vs v2!
}

#[test]
fn test_inline_bits_and_avl_boundary() {
    let mut b = LocalBitOps::new();
    let s1 = b.from_str("000101100");
    let s2 = b.from_str("000101100");
    let s3 = b.from_str("000101110");
    assert!(matches!(s1.view(), BitView::Inline { len: 9, .. }));
    assert!(b.eq(&s1, &s2));
    assert!(!b.eq(&s1, &s3));
    assert_eq!(b.lcp(&s1, &s3), 7);
    assert_eq!(s1.lead_zeros(), 3);
    assert_eq!(s1.trail_zeros(), 2);
    assert_eq!(s1.trail_ones(), 0);
    assert_eq!(b.from_str("010111").trail_ones(), 3);
    let s_o1 = b.from_str("010111");
    let st_o1 = b.strip_ones(s_o1);
    assert_eq!(b.to_string(&st_o1), "010");
    let s_o2 = b.from_str("1111");
    let st_o2 = b.strip_ones(s_o2);
    assert_eq!(b.to_string(&st_o2), "");

    // Exact 56-bit inline boundary, zero-alloc Zeros(n > 56), and 65-bit Node promotion + strip_ones back!
    let z56 = b.mk_zeros(56);
    assert!(matches!(z56.view(), BitView::Inline { len: 56, .. }));
    let z64 = b.mk_zeros(64);
    assert!(matches!(z64.view(), BitView::Zeros(64)));
    assert_eq!(b.allocated, 0, "Pure Zeros(64) must allocate 0 heap BitNodes");
    let z64_1 = b.cat(z64, BitSlp::ONE);
    assert!(matches!(z64_1.view(), BitView::Node(_)));
    assert_eq!(z64_1.len(), 65);
    assert_eq!(z64_1.lead_zeros(), 64);
    assert_eq!(z64_1.trail_ones(), 1);
    let stripped = b.strip_ones(z64_1.clone());
    assert!(matches!(stripped.view(), BitView::Zeros(64)));
    assert_eq!(stripped.lead_zeros(), 64);

    // Complemented point total order Psi(s, stk · 1^∞): "" (1.0) > "10" (0.75) > "0" (0.5) > "010" (0.375) > "00" (0.25)
    let p_100 = LSDyadicPoint::new(0, b.from_str(""));
    let p_075 = LSDyadicPoint::new(0, b.from_str("10"));
    let p_050 = LSDyadicPoint::new(0, b.from_str("0"));
    let p_0375 = LSDyadicPoint::new(0, b.from_str("010"));
    let p_025 = LSDyadicPoint::new(0, b.from_str("00"));
    assert_eq!(b.cmp_point(&p_025, &p_0375), Ordering::Less);
    assert_eq!(b.cmp_point(&p_0375, &p_050), Ordering::Less);
    assert_eq!(b.cmp_point(&p_050, &p_075), Ordering::Less);
    assert_eq!(b.cmp_point(&p_075, &p_100), Ordering::Less);
    assert_eq!(b.cmp_point(&p_100, &p_050), Ordering::Greater);
    drop((s1, s2, s3, st_o1, st_o2, z56, z64_1, stripped, p_100, p_075, p_050, p_0375, p_025));
    assert_eq!(live_bits_count(), 0);
}

#[test]
fn test_lean4_module9_identities() {
    let mut ops = LSSafeRopeOps::new(LSRopeConfig {
        enable_fast: false,
        ..LSRopeConfig::default()
    });
    let mut bits = LocalBitOps::new();
    let mut ev = LSRopeEval::new(8);

    let bit_samples = ["", "0", "00", "10", "010", "110", "0010", "01100"];
    let mut pts = Vec::new();
    for s in 0..=6u64 {
        for bs in &bit_samples {
            pts.push(LSDyadicPoint::new(s, bits.from_str(bs)));
        }
    }

    // 1. Total Bijection: eval(rev(f_m^k), eval(f_m^k, x)) == x for ALL m, k, x (zero None/Err!)
    for m in 0..=4u64 {
        for k in 1..=4u64 {
            for &tb in &[false, true] {
                let r = ops.mk_bshift(m, k, tb, true);
                let rr = ops.rev(&r);
                for x in &pts {
                    let y = ev.eval_point(&mut bits, &r, x).unwrap();
                    let z = ev.eval_point(&mut bits, &rr, &y).unwrap();
                    assert_eq!(z.slot, x.slot, "bijection slot mismatch m={} k={} tb={}", m, k, tb);
                    assert!(bits.eq(&z.bits, &x.bits), "bijection bits mismatch");
                }
            }
        }
    }

    // 2. Lift equivariance: eval(lift(r, d), (s+d, stk)) == (eval(r, (s, stk)).slot + d, ...)
    //    and lift(r, d) fixes all s < d!
    let r1 = ops.mk_bshift(0, 2, false, true);
    let r2 = ops.mk_bshift(1, 1, true, true);
    let r = ops.cat(r1, r2);
    for d in 1..=3u64 {
        let lr = ops.lift(r.clone(), d);
        for x in &pts {
            if x.slot < d {
                let y = ev.eval_point(&mut bits, &lr, x).unwrap();
                assert_eq!(y.slot, x.slot);
                assert!(bits.eq(&y.bits, &x.bits));
            }
            let shifted_x = LSDyadicPoint::new(x.slot + d, x.bits.clone());
            let y1 = ev.eval_point(&mut bits, &lr, &shifted_x).unwrap();
            let y2 = ev.eval_point(&mut bits, &r, x).unwrap();
            assert_eq!(y1.slot, y2.slot + d);
            assert!(bits.eq(&y1.bits, &y2.bits));
        }
    }

    // 3. Thompson-F relation: f_{m1}(f_{m2}(x)) = f_{m2+1}(f_{m1}(x)) for m1 < m2
    //    In left-to-right `cat(a, b)` order (apply `a` then `b`): cat(f_{m2}, f_{m1}) == cat(f_{m1}, f_{m2+1})
    for m1 in 0..=2u64 {
        for m2 in (m1 + 1)..=4u64 {
            let a1 = ops.mk_bshift(m2, 1, false, true);
            let a2 = ops.mk_bshift(m1, 1, false, true);
            let lhs = ops.cat(a1, a2);
            let b1 = ops.mk_bshift(m1, 1, false, true);
            let b2 = ops.mk_bshift(m2 + 1, 1, false, true);
            let rhs = ops.cat(b1, b2);
            for x in &pts {
                let y1 = ev.eval_point(&mut bits, &lhs, x).unwrap();
                let y2 = ev.eval_point(&mut bits, &rhs, x).unwrap();
                assert_eq!(y1.slot, y2.slot);
                assert!(bits.eq(&y1.bits, &y2.bits));
            }
        }
    }

    // 4. Universal beta Dichotomy Theorem (Lean 4 Module 9):
    //    For minimal Ore pair (L, R), w = L · R:
    //    if eval(w, (0, "")).slot == 0 -> lift(L,1)·del0·R == del0·w
    //    else                          -> lift(L,1)·del0·R == lift(w,1)·del0
    let del0 = ops.mk_bshift(0, 1, true, true);
    let p1 = (ops.mk_bshift(1, 2, false, true), ops.mk_bshift(0, 1, true, true));
    let p2 = (ops.mk_bshift(0, 2, false, true), ops.mk_bshift(2, 1, true, true));
    let p3 = (ops.mk_bshift(2, 1, false, true), ops.mk_bshift(1, 2, true, true));
    let pairs: Vec<(LSRope, LSRope)> = vec![p1, p2, p3];
    for (l, r) in pairs {
        let w = ops.cat(l.clone(), r.clone());
        let l_lifted = ops.lift(l, 1);
        let ld = ops.cat(l_lifted, del0.clone());
        let lhs = ops.cat(ld, r);
        let iv0 = ev.eval_point(&mut bits, &w, &LSDyadicPoint::integer(0)).unwrap();
        let rhs = if iv0.slot == 0 {
            ops.cat(del0.clone(), w)
        } else {
            let wl = ops.lift(w, 1);
            ops.cat(wl, del0.clone())
        };
        for x in &pts {
            let y1 = ev.eval_point(&mut bits, &lhs, x).unwrap();
            let y2 = ev.eval_point(&mut bits, &rhs, x).unwrap();
            assert_eq!(y1.slot, y2.slot, "beta dichotomy slot mismatch");
            assert!(bits.eq(&y1.bits, &y2.bits), "beta dichotomy bits mismatch");
        }
    }

    // 5. Brown-Geoghegan Thompson-F normal-form sorting in fast-path `cat` vs exact POL_MIX eval:
    //    test interleaved POL_L & POL_R shifts with ungated_zero_absorb=false on ALL points (incl. sub-unit!)
    let mut ops_fast = LSSafeRopeOps::new(LSRopeConfig {
        enable_fast: true,
        ungated_zero_absorb: false,
        fast_max_len: 64,
        ..LSRopeConfig::default()
    });
    let seq: &[(u64, u64, bool)] = &[
        (3, 1, false), (0, 2, false), (2, 1, false), (0, 1, false),
        (1, 2, true),  (4, 1, true),  (0, 1, true),  (2, 1, false),
    ];
    let mut r_mix = LSRope::Id;
    let mut r_fast = LSRope::Id;
    for &(m, k, tb) in seq {
        let s_m = ops.mk_bshift(m, k, tb, true);
        r_mix = ops.cat(r_mix, s_m);
        let s_f = ops_fast.mk_bshift(m, k, tb, false);
        r_fast = ops_fast.cat(r_fast, s_f);
    }
    for x in &pts {
        let y1 = ev.eval_point(&mut bits, &r_mix, x).unwrap();
        let y2 = ev.eval_point(&mut bits, &r_fast, x).unwrap();
        assert_eq!(y1.slot, y2.slot, "Thompson-F NF slot mismatch");
        assert!(bits.eq(&y1.bits, &y2.bits), "Thompson-F NF bits mismatch");
    }
}

#[test]
fn test_whnf_k_i_omega_and_y_combinator_traps() {
    let mut arena = TermArena::new();
    let mut env = std_env(&mut arena);
    let i_blc = arena.to_blc(env["I"]);
    let c6_blc = arena.to_blc(env["C6"]);

    // 1. WHNF_K_I_Omega under both DemandWalk and DemandPrio, Layer-0 on & off
    let k_i_omega = parse_named(&mut arena, "K I ((λx. x x) (λx. x x))", &env).unwrap();
    for &l0 in &[true, false] {
        for &(sched, rd) in &[
            (Schedule::DemandWalk, RootDemand::None),
            (Schedule::DemandPrio, RootDemand::Nfrc),
            (Schedule::DemandPrio, RootDemand::Frc),
        ] {
            let cfg = EngineConfig {
                enable_orig_fast_start: l0,
                schedule: sched,
                ..EngineConfig::default()
            };
            let (st, rb) = reduce_term(
                &arena,
                k_i_omega,
                Placement::AllLapp,
                rd,
                cfg,
                100_000,
                None,
                true,
            )
            .unwrap();
            assert!(st.halted, "K I Omega did not halt (l0={}, sched={:?})", l0, sched);
            let (ra, rr) = rb.unwrap();
            assert_eq!(ra.to_blc(rr), i_blc);
        }
    }

    // 2. Y-combinator factorial(3) = 6 (C6) — exercises recursive lazy demand + dup_comm!
    let y = parse_named(&mut arena, "λf. (λx. f (x x)) (λx. f (x x))", &env).unwrap();
    env.insert("Y".into(), y);
    let tru = parse_named(&mut arena, "λa b. a", &env).unwrap();
    let fls = parse_named(&mut arena, "λa b. b", &env).unwrap();
    env.insert("TRUE".into(), tru);
    env.insert("FALSE".into(), fls);
    let iszero = parse_named(&mut arena, "λn. n (λx. FALSE) TRUE", &env).unwrap();
    env.insert("ISZERO".into(), iszero);
    let fact = parse_named(
        &mut arena,
        "Y (λf n. ISZERO n C1 (MULT n (f (PRED n)))) C3",
        &env,
    )
    .unwrap();

    for &l0 in &[true, false] {
        let cfg = EngineConfig {
            enable_orig_fast_start: l0,
            schedule: Schedule::DemandWalk,
            ..EngineConfig::default()
        };
        let (st, rb) = reduce_term(
            &arena,
            fact,
            Placement::AllLapp,
            RootDemand::None,
            cfg,
            200_000,
            None,
            true,
        )
        .unwrap();
        assert!(st.halted, "Y fact 3 did not halt (l0={})", l0);
        let (ra, rr) = rb.unwrap();
        assert!(
            TermArena::eta_eq_blc(&ra.to_blc(rr), &c6_blc).unwrap(),
            "Y fact 3 != C6"
        );
    }

    // 3. Infinite stream via Y: head (Y (λs. λk. k I s)) == I
    let inf_head = parse_named(&mut arena, "(Y (λs k. k I s)) (λh t. h)", &env).unwrap();
    let (st, rb) = reduce_term(
        &arena,
        inf_head,
        Placement::AllLapp,
        RootDemand::None,
        EngineConfig {
            enable_orig_fast_start: false,
            schedule: Schedule::DemandWalk,
            ..EngineConfig::default()
        },
        100_000,
        None,
        true,
    )
    .unwrap();
    assert!(st.halted);
    let (ra, rr) = rb.unwrap();
    assert_eq!(ra.to_blc(rr), i_blc);
}

#[test]
fn test_lm_b_8_safe_eta_sub_unit_guard_and_zero_gc_leaks() {
    // 1. LM_B_8 normalizes to I and closed_lam_opt fires!
    {
        let mut a = TermArena::new();
        let env = std_env(&mut a);
        let i_blc = a.to_blc(env["I"]);
        let r = make_lm_b(&mut a, 8);
        let (st, rb) = reduce_term(
            &a,
            r,
            Placement::AllApp,
            RootDemand::Nfrc,
            EngineConfig {
                accel: AccelConfig::disabled(),
                closed_lam_opt: true,
                enable_orig_fast_start: false,
                schedule: Schedule::Fifo,
                ..EngineConfig::default()
            },
            200_000,
            None,
            true,
        )
        .unwrap();
        assert!(st.halted);
        assert!(st.closed_lam_absorbs > 0, "closed_lam_opt should fire on LM_B_8");
        let (ra, rr) = rb.unwrap();
        assert_eq!(ra.to_blc(rr), i_blc);
    }

    // 2. evo_cubic_chain(16): Base vs +Safe-eta under both Disabled and StrictOpt -> exact beta-eta parity!
    for &accel in &[AccelConfig::disabled(), AccelConfig::strict_opt()] {
        let mut a = TermArena::new();
        let r = make_evo_cubic_chain(&mut a, 16, true);
        let (st_base, rb_base) = reduce_term(
            &a,
            r,
            Placement::AllApp,
            RootDemand::Nfrc,
            EngineConfig {
                accel,
                enable_orig_fast_start: false,
                enable_safe_eta: false,
                schedule: Schedule::Fifo,
                ..EngineConfig::default()
            },
            200_000,
            None,
            true,
        )
        .unwrap();
        let (st_eta, rb_eta) = reduce_term(
            &a,
            r,
            Placement::AllApp,
            RootDemand::Nfrc,
            EngineConfig {
                accel,
                enable_orig_fast_start: false,
                enable_safe_eta: true,
                schedule: Schedule::Fifo,
                ..EngineConfig::default()
            },
            200_000,
            None,
            true,
        )
        .unwrap();
        assert!(st_base.halted && st_eta.halted);
        assert!(st_eta.eta_commits > 0, "Safe-eta should fire on evo_cubic_chain(16)");
        let (ab, rb) = rb_base.unwrap();
        let (ae, re) = rb_eta.unwrap();
        assert!(TermArena::eta_eq_blc(&ab.to_blc(rb), &ae.to_blc(re)).unwrap());
    }

    // 3. unsafe_LS_btree_v1(12): Safe-eta with sub-unit guard must preserve exact beta-eta NF!
    for &accel in &[AccelConfig::disabled(), AccelConfig::strict_opt()] {
        let mut a = TermArena::new();
        let r = make_unsafe_ls_btree_v1(&mut a, 12);
        let (st_base, rb_base) = reduce_term(
            &a,
            r,
            Placement::AllApp,
            RootDemand::Nfrc,
            EngineConfig {
                accel,
                enable_orig_fast_start: false,
                enable_safe_eta: false,
                schedule: Schedule::Fifo,
                ..EngineConfig::default()
            },
            200_000,
            None,
            true,
        )
        .unwrap();
        let (st_eta, rb_eta) = reduce_term(
            &a,
            r,
            Placement::AllApp,
            RootDemand::Nfrc,
            EngineConfig {
                accel,
                enable_orig_fast_start: false,
                enable_safe_eta: true,
                schedule: Schedule::Fifo,
                ..EngineConfig::default()
            },
            200_000,
            None,
            true,
        )
        .unwrap();
        assert!(st_base.halted && st_eta.halted);
        let (ab, rb) = rb_base.unwrap();
        let (ae, re) = rb_eta.unwrap();
        assert!(
            TermArena::eta_eq_blc(&ab.to_blc(rb), &ae.to_blc(re)).unwrap(),
            "Safe-eta sub-unit guard failed beta-eta soundness on unsafe_LS_btree_v1(12)!"
        );
    }

    // 4. BarrA5_4WireCVP(4) Layer-0 vs Layer-1 & C2^4 / dist_4 / evo_1034 K=8 vs K=16 vs overflow
    {
        let mut a = TermArena::new();
        let b4 = make_barrington_4wire_cvp(&mut a, 4);
        let (s0, r0) = reduce_term(
            &a,
            b4,
            Placement::AllApp,
            RootDemand::Nfrc,
            EngineConfig {
                enable_orig_fast_start: true,
                schedule: Schedule::Fifo,
                ..EngineConfig::default()
            },
            200_000,
            None,
            true,
        )
        .unwrap();
        let (s1, r1) = reduce_term(
            &a,
            b4,
            Placement::AllApp,
            RootDemand::Nfrc,
            EngineConfig {
                enable_orig_fast_start: false,
                schedule: Schedule::Fifo,
                ..EngineConfig::default()
            },
            200_000,
            None,
            true,
        )
        .unwrap();
        assert!(s0.halted && s0.layer0_completed && s1.halted);
        assert_eq!(s0.u_commits, s1.u_commits);
        assert_eq!(r0.as_ref().unwrap().0.to_blc(r0.as_ref().unwrap().1), r1.as_ref().unwrap().0.to_blc(r1.as_ref().unwrap().1));

        let c4 = make_c2_tower(&mut a, 4);
        let d4 = make_dist_k(&mut a, 4);
        let evo = make_evo_1034(&mut a);
        for &(root, steps) in &[(c4, 100_000u64), (d4, 50_000u64), (evo, 5_000u64)] {
            let (s8, _) = reduce_term(
                &a,
                root,
                Placement::AllApp,
                RootDemand::Nfrc,
                EngineConfig {
                    rope: LSRopeConfig {
                        cache_k: 8,
                        enable_overflow_trie: false,
                        ..LSRopeConfig::default()
                    },
                    enable_orig_fast_start: false,
                    schedule: Schedule::Fifo,
                    ..EngineConfig::default()
                },
                steps,
                None,
                false,
            )
            .unwrap();
            let (s16, _) = reduce_term(
                &a,
                root,
                Placement::AllApp,
                RootDemand::Nfrc,
                EngineConfig {
                    rope: LSRopeConfig {
                        cache_k: 16,
                        enable_overflow_trie: true,
                        ..LSRopeConfig::default()
                    },
                    enable_orig_fast_start: false,
                    schedule: Schedule::Fifo,
                    ..EngineConfig::default()
                },
                steps,
                None,
                false,
            )
            .unwrap();
            assert_eq!(s8.u_commits, s16.u_commits);
            assert_eq!(s8.beta_commits, s16.beta_commits);
            assert_eq!(s8.dup_ann, s16.dup_ann);
            assert_eq!(s8.dup_comm, s16.dup_comm);
            assert_eq!(s8.max_slot, s16.max_slot);
            assert_eq!(s8.max_bit_len, s16.max_bit_len);
        }
    }

    // 5. Cycle-free rev_weak + exact 0-leak GC check!
    {
        let mut ops = LSSafeRopeOps::new(LSRopeConfig::default());
        let mut bits = LocalBitOps::new();
        let mut ev = LSRopeEval::new(8);
        let s1 = ops.mk_bshift(0, 1, false, true);
        let s2 = ops.mk_bshift(1, 1, true, true);
        let c = ops.cat(s1, s2);
        let r1 = ops.rev(&c);
        let r2 = ops.rev(&c);
        assert!(ops.rev_weak_hits >= 1);
        let _ = ev.eval_point(&mut bits, &r1, &LSDyadicPoint::integer(1)).unwrap();
        let _ = (r1, r2, c);
    }
    assert_eq!(live_ropes_count(), 0, "Arc cycle / rope leak detected!");
    assert_eq!(live_bits_count(), 0, "BitNode leak detected!");
}

#[test]
fn test_v2_local_bg_absorb_and_single_owner_avl() {
    let mut bits = LocalBitOps::new();
    let mut ev = LSRopeEval::new(8);

    let bit_samples = ["", "0", "00", "10", "010", "110", "0010", "01100"];
    let mut pts = Vec::new();
    for s in 0..=5u64 {
        for bs in &bit_samples {
            pts.push(LSDyadicPoint::new(s, bits.from_str(bs)));
        }
    }

    // 1. Exact semantic parity of Feature 2 (Local BG Absorption) vs raw POL_MIX Cat on ALL dyadic points
    {
        let mut ops_raw = LSSafeRopeOps::new(LSRopeConfig {
            enable_fast: false,
            enable_local_bg_absorb: false,
            enable_single_owner_avl: false,
            ..LSRopeConfig::default()
        });
        let mut ops_bg = LSSafeRopeOps::new(LSRopeConfig {
            enable_fast: false,
            enable_local_bg_absorb: true,
            enable_single_owner_avl: true,
            ..LSRopeConfig::default()
        });

        let seq: &[(u64, u64, bool)] = &[
            (0, 2, false),
            (1, 3, true),
            (1, 2, false), // same-m partial cancel with previous
            (1, 1, false), // finishes exact cancel with (1, 3, true)!
            (2, 1, false),
            (2, 4, false), // same-m coalesce!
            (0, 1, true),
            (0, 1, false), // mirror cancel!
            (2, 5, true),  // boundary mirror cancel with (2, 5, false)!
            (3, 2, true),
            (0, 1, false),
        ];

        let mut r_raw = LSRope::Id;
        let mut r_bg = LSRope::Id;
        for &(m, k, tb) in seq {
            let sr = ops_raw.mk_bshift(m, k, tb, true);
            r_raw = ops_raw.cat(r_raw, sr);
            let sb = ops_bg.mk_bshift(m, k, tb, true);
            r_bg = ops_bg.cat(r_bg, sb);
        }
        assert!(
            ops_bg.bg_mix_absorbs > 0,
            "Expected local BG absorptions to fire"
        );
        for x in &pts {
            let y1 = ev.eval_point(&mut bits, &r_raw, x).unwrap();
            let y2 = ev.eval_point(&mut bits, &r_bg, x).unwrap();
            assert_eq!(y1.slot, y2.slot, "BG absorb slot mismatch");
            assert!(bits.eq(&y1.bits, &y2.bits), "BG absorb bits mismatch");
        }
    }

    // 2. Feature 3: Pure Single-Owner AVL balances a 400-node linear spine
    //    built atop a SHARED squaring DAG node WITHOUT touching the shared node!
    {
        let mut ops_so = LSSafeRopeOps::new(LSRopeConfig {
            enable_fast: false,
            enable_local_bg_absorb: true,
            enable_single_owner_avl: true,
            enable_pow: false,
            ..LSRopeConfig::default()
        });
        let mut ops_ref = LSSafeRopeOps::new(LSRopeConfig {
            enable_fast: false,
            enable_local_bg_absorb: false,
            enable_single_owner_avl: false,
            enable_pow: false,
            ..LSRopeConfig::default()
        });

        // Build a 16-level squaring DAG node `sq` (unfolded_len = 2^16 = 65536 >> 4*depth)
        let mut sq = ops_so.mk_bshift(0, 1, false, true);
        let mut sq_ref = ops_ref.mk_bshift(0, 1, false, true);
        let s_alt = ops_so.mk_bshift(1, 1, true, true);
        let s_alt_ref = ops_ref.mk_bshift(1, 1, true, true);
        sq = ops_so.cat(sq, s_alt);
        sq_ref = ops_ref.cat(sq_ref, s_alt_ref);
        for _ in 0..15 {
            sq = ops_so.cat(sq.clone(), sq);
            sq_ref = ops_ref.cat(sq_ref.clone(), sq_ref);
        }
        // Keep an extra Arc handle so `sq` has strong_count >= 2 (shared squaring node!)
        let sq_pinned = sq.clone();
        let sq_depth_before = match &sq_pinned {
            LSRope::Node(n) => n.depth.get(),
            _ => 0,
        };

        // Now append a 300-step single-owner linear spine alternating non-coalescing m values
        let mut chain = sq;
        let mut chain_ref = sq_ref;
        for i in 0..300u64 {
            let m = (i % 4) + 1;
            let tb = (i & 1) == 0;
            let s1 = ops_so.mk_bshift(m, 1, tb, true);
            chain = ops_so.cat(chain, s1);
            let s2 = ops_ref.mk_bshift(m, 1, tb, true);
            chain_ref = ops_ref.cat(chain_ref, s2);
        }
        let chain_depth = match &chain {
            LSRope::Node(n) => n.depth.get(),
            _ => 0,
        };
        let ref_depth = match &chain_ref {
            LSRope::Node(n) => n.depth.get(),
            _ => 0,
        };
        assert!(
            ops_so.single_owner_rotations > 100,
            "Expected single-owner AVL rotations on linear spine, got {}",
            ops_so.single_owner_rotations
        );
        assert!(
            chain_depth < sq_depth_before + 30 && chain_depth * 5 < ref_depth,
            "Expected O(log N) balanced depth (got {}, ref {}, sq {})",
            chain_depth,
            ref_depth,
            sq_depth_before
        );
        for x in &pts {
            let y1 = ev.eval_point(&mut bits, &chain, x).unwrap();
            let y2 = ev.eval_point(&mut bits, &chain_ref, x).unwrap();
            assert_eq!(y1.slot, y2.slot, "Single-owner AVL slot mismatch");
            assert!(bits.eq(&y1.bits, &y2.bits), "Single-owner AVL bits mismatch");
        }
        drop(sq_pinned);
    }

    assert_eq!(live_ropes_count(), 0, "Rope leak after BG/AVL test!");
    assert_eq!(live_bits_count(), 0, "BitNode leak after BG/AVL test!");
}

#[test]
fn test_v2_closed_box_solo_adversarial_traps() {
    let mut arena = TermArena::new();
    let mut env = std_env(&mut arena);
    let tru = parse_named(&mut arena, "λa b. a", &env).unwrap();
    let fls = parse_named(&mut arena, "λa b. b", &env).unwrap();
    let y = parse_named(&mut arena, "λf. (λx. f (x x)) (λx. f (x x))", &env).unwrap();
    env.insert("TRUE".into(), tru);
    env.insert("FALSE".into(), fls);
    env.insert("Y".into(), y);

    // Adversarial traps specifically targeting `solo == false` (paired DupPos/DupNeg + EraNeg),
    // closed-box unboxing, dynamic closed components (Y-knot), and DemandWalk + Safe-eta `rb_pinned`!
    let trap_exprs = [
        // dup_era_tricky: outer lambda duplicated, inner arg erased on one copy and used on the other!
        "(λf. f (f TRUE) (f FALSE)) (λx y. x)",
        // shared_open_era: open closure duplicated then one branch erased
        "λz. (λg. g (λa b. a) (g (λa b. b) z)) (λk w. k z w)",
        // nested_polmix: Church 2 applied to Church 2 with selective erasure
        "(λf. f (f TRUE)) (λp. p FALSE TRUE)",
        // Y-combinator with dead branch (exercises DynClone + Solo + DeadAppEra!)
        "(Y (λf b. b TRUE (f TRUE))) FALSE",
        // ClosedBox inside closed beta-redex inside Church numeral
        "C2 (λx. (λy. y) ((λz. z) x)) I",
        // DemandWalk + Safe-eta trap: eta-redexes nested under apps & lambdas
        "λa b. (λx. a x) (λy. (λz. b y z))",
        // Bookkeeping-closedness regression (#1174 pattern): higher-order Church constructors
        // creating DupPos inside a dynamically closed 1-port lambda under nested duplication
        "(λview deep one two empty. view (deep (one (λf x. f x)) empty (two (λf x. f (f x)) (λf x. f (f (f x)))))) (λt. t (λa b c. a (λx. x))) (λl m r k. k l m r) (λa k. k a) (λa b k. k a b) (λk. k)",
    ];

    let configs: &[(&str, bool, AccelConfig, bool)] = &[
        ("baseline_L1", false, AccelConfig::disabled(), false),
        ("default_L01", true, AccelConfig::default(), false),
        ("default_L1", false, AccelConfig::default(), false),
        ("strict_L01", true, AccelConfig::strict_opt(), false),
        ("strict_L1", false, AccelConfig::strict_opt(), false),
        ("default_L1_safeEta", false, AccelConfig::default(), true),
    ];

    for src in &trap_exprs {
        let root = parse_named(&mut arena, src, &env).unwrap();
        let mut baseline_blc: Option<String> = None;
        for &(cname, l0, accel, safe_eta) in configs {
            let cfg = EngineConfig {
                accel,
                enable_orig_fast_start: l0,
                enable_safe_eta: safe_eta,
                schedule: Schedule::DemandWalk,
                ..EngineConfig::default()
            };
            let (st, rb) = reduce_term(
                &arena,
                root,
                Placement::AllLapp,
                RootDemand::None,
                cfg,
                200_000,
                None,
                true,
            )
            .unwrap_or_else(|e| panic!("Trap {:?} [{}] err: {}", src, cname, e));
            assert!(st.halted, "Trap {:?} [{}] did not halt", src, cname);
            let (ra, rr) = rb.unwrap();
            let got = ra.to_blc(rr);
            if let Some(ref exp) = baseline_blc {
                if safe_eta {
                    assert!(
                        TermArena::eta_eq_blc(&got, exp).unwrap(),
                        "Trap {:?} [{}] beta-eta mismatch: got {} exp {}",
                        src,
                        cname,
                        got,
                        exp
                    );
                } else {
                    assert_eq!(
                        &got, exp,
                        "Trap {:?} [{}] alpha mismatch: got {} exp {}",
                        src, cname, got, exp
                    );
                }
            } else {
                baseline_blc = Some(got);
            }
        }
    }

    assert_eq!(live_ropes_count(), 0, "Rope leak after trap tests!");
    assert_eq!(live_bits_count(), 0, "BitNode leak after trap tests!");
}

/// Deterministic PRNG (xorshift64*) for 500-random-closed-term soundness fuzzing.
struct Rng(u64);
impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545F4914F6CDD1D)
    }
    fn gen_range(&mut self, n: usize) -> usize {
        (self.next_u64() as usize) % n
    }
}

fn gen_random_closed_term(rng: &mut Rng, arena: &mut TermArena, depth: u32, fuel: u32) -> TermId {
    if fuel == 0 {
        if depth == 0 {
            let v0 = arena.var(0);
            return arena.lam(v0);
        }
        return arena.var(rng.gen_range(depth as usize) as u32);
    }
    let roll = rng.gen_range(100);
    if depth == 0 {
        if roll < 55 {
            let b = gen_random_closed_term(rng, arena, 1, fuel - 1);
            arena.lam(b)
        } else {
            let f = gen_random_closed_term(rng, arena, 0, fuel - 1);
            let a = gen_random_closed_term(rng, arena, 0, fuel - 1);
            arena.app(f, a)
        }
    } else if roll < 30 {
        // Variable
        arena.var(rng.gen_range(depth as usize) as u32)
    } else if roll < 58 {
        // Lambda (some closed by resetting, some open)
        let b = gen_random_closed_term(rng, arena, depth + 1, fuel - 1);
        arena.lam(b)
    } else if roll < 70 {
        // Explicitly embed a statically closed sub-lambda inside an open context!
        let b = gen_random_closed_term(rng, arena, 1, (fuel - 1).min(3));
        arena.lam(b)
    } else {
        // Application
        let f = gen_random_closed_term(rng, arena, depth, fuel - 1);
        let a = gen_random_closed_term(rng, arena, depth, fuel - 1);
        arena.app(f, a)
    }
}

#[test]
fn test_v2_500_random_closed_terms_soundness_fuzzer() {
    let mut rng = Rng(0x5EED_18B0_2026_1211);
    let mut arena = TermArena::new();
    let mut verified_terminating = 0usize;
    let mut total_box_dups = 0u64;
    let mut total_solo = 0u64;
    let mut total_dyn = 0u64;

    for idx in 0..500usize {
        let fuel = 3 + (idx as u32 % 4);
        let root = gen_random_closed_term(&mut rng, &mut arena, 0, fuel);
        assert!(arena.is_closed(root));

        let (st_base, rb_base) = reduce_term(
            &arena,
            root,
            Placement::AllLapp,
            RootDemand::None,
            EngineConfig {
                accel: AccelConfig::disabled(),
                enable_orig_fast_start: false,
                schedule: Schedule::DemandWalk,
                ..EngineConfig::default()
            },
            20_000,
            None,
            true,
        )
        .unwrap_or_else(|e| panic!("Fuzz #{} baseline error: {}", idx, e));

        if !st_base.halted {
            continue;
        }
        let exp_blc = {
            let (ra, rr) = rb_base.unwrap();
            ra.to_blc(rr)
        };
        verified_terminating += 1;

        for &(label, l0, accel) in &[
            ("default_L01", true, AccelConfig::default()),
            ("default_L1", false, AccelConfig::default()),
            ("strict_L01", true, AccelConfig::strict_opt()),
            ("strict_L1", false, AccelConfig::strict_opt()),
        ] {
            let (st, rb) = reduce_term(
                &arena,
                root,
                Placement::AllLapp,
                RootDemand::None,
                EngineConfig {
                    accel,
                    enable_orig_fast_start: l0,
                    schedule: Schedule::DemandWalk,
                    ..EngineConfig::default()
                },
                20_000,
                None,
                true,
            )
            .unwrap_or_else(|e| panic!("Fuzz #{} [{}] error: {}", idx, label, e));
            assert!(
                st.halted,
                "Fuzz #{} [{}] failed to halt when baseline halted (src={})",
                idx,
                label,
                arena.to_blc(root)
            );
            let (ra, rr) = rb.unwrap();
            let got_blc = ra.to_blc(rr);
            assert_eq!(
                got_blc,
                exp_blc,
                "Fuzz #{} [{}] SOUNDNESS MISMATCH!\nsrc={}\ngot={}\nexp={}",
                idx,
                label,
                arena.to_blc(root),
                got_blc,
                exp_blc
            );
            total_box_dups += st.box_dups;
            total_solo += st.solo_shortcuts;
            total_dyn += st.dyn_clones;
        }
    }

    assert!(
        verified_terminating >= 350,
        "Expected >= 350 terminating random terms out of 500, got {}",
        verified_terminating
    );
    assert!(
        total_box_dups > 0 && total_solo > 0,
        "Expected accelerators to exercise (box_dups={}, solo={}, dyn={})",
        total_box_dups,
        total_solo,
        total_dyn
    );
    assert_eq!(live_ropes_count(), 0, "Rope leak after 500-term fuzzer!");
    assert_eq!(live_bits_count(), 0, "BitNode leak after 500-term fuzzer!");
}

#[test]
fn test_v21_8byte_bitslp_fuzzer_omega_8node_rc2_and_rule_m() {
    // 1. 3,500-op randomized 8-byte BitSlp fuzzer (incl. trail_ones, strip_ones, cmp_point, fast_is_prefix)
    {
        let mut rng = Rng(0x2026_19D0_B175_F022);
        let mut b = LocalBitOps::new();
        let mut pool: Vec<(BitSlp, String)> = Vec::new();
        for s in [
            "",
            "0",
            "1",
            "00",
            "01",
            "10",
            "11",
            &"0".repeat(55),
            &"0".repeat(56),
            &"0".repeat(57),
            &"1".repeat(56),
            &"1".repeat(57),
            &"0".repeat(64),
            &"1".repeat(65),
            &format!("{}111", "0".repeat(62)),
            &format!("{}0", "1".repeat(64)),
        ] {
            pool.push((b.from_str(s), s.to_string()));
        }
        for _ in 0..180 {
            let len = rng.gen_range(180);
            let mut s = String::with_capacity(len);
            let mode = rng.gen_range(5);
            for _ in 0..len {
                if mode == 0 {
                    s.push('0');
                } else if mode == 1 {
                    s.push('1');
                } else if rng.gen_range(2) == 0 {
                    s.push('0');
                } else {
                    s.push('1');
                }
            }
            let slp = b.from_str(&s);
            assert_eq!(b.to_string(&slp), s);
            pool.push((slp, s));
        }

        let check = |slp: &BitSlp, txt: &str| {
            let l = txt.len() as u64;
            let all_z = txt.bytes().all(|c| c == b'0');
            assert_eq!(slp.len(), l);
            match slp.view() {
                BitView::Empty => assert_eq!(l, 0),
                BitView::Inline { len, .. } => assert!(l >= 1 && l <= INLINE_MAX_LEN && len as u64 == l),
                BitView::Zeros(n) => assert!(l > INLINE_MAX_LEN && all_z && n == l),
                BitView::InlineRepeat { pat_len, count, .. } => {
                    assert!(l > INLINE_MAX_LEN && !all_z && (pat_len as u64) * count == l)
                }
                BitView::Node(n) => assert!(l > INLINE_MAX_LEN && !all_z && n.length == BitLen::from_u64(l)),
            }
            assert_eq!(slp.lead_zeros(), txt.bytes().take_while(|&c| c == b'0').count() as u64);
            assert_eq!(slp.trail_zeros(), txt.bytes().rev().take_while(|&c| c == b'0').count() as u64);
            assert_eq!(slp.trail_ones(), txt.bytes().rev().take_while(|&c| c == b'1').count() as u64);
        };

        for _ in 0..3500 {
            let op = rng.gen_range(7);
            let i = rng.gen_range(pool.len());
            let j = rng.gen_range(pool.len());
            let (ref sa, ref ta) = pool[i];
            let (ref sb, ref tb) = pool[j];
            match op {
                0 => {
                    if ta.len() + tb.len() <= 300 {
                        let c = b.cat(sa.clone(), sb.clone());
                        let exp = format!("{}{}", ta, tb);
                        assert_eq!(b.to_string(&c), exp);
                        check(&c, &exp);
                        if pool.len() < 400 {
                            pool.push((c, exp));
                        }
                    }
                }
                1 => {
                    let k = if ta.is_empty() { 0 } else { rng.gen_range(ta.len() + 2) as u64 };
                    let tk = b.take_bits(sa, k);
                    let exp = &ta[..ta.len().min(k as usize)];
                    assert_eq!(b.to_string(&tk), exp);
                    check(&tk, exp);
                }
                2 => {
                    let k = if ta.is_empty() { 0 } else { rng.gen_range(ta.len() + 1) as u64 };
                    let dr = b.drop_bits(sa, k);
                    let exp = &ta[k as usize..];
                    assert_eq!(b.to_string(&dr), exp);
                    check(&dr, exp);
                }
                3 => {
                    let st = b.strip_ones(sa.clone());
                    let exp = ta.trim_end_matches('1');
                    assert_eq!(b.to_string(&st), exp);
                    check(&st, exp);
                }
                4 => {
                    assert_eq!(b.eq(sa, sb), ta == tb);
                    let exp_lcp = ta.bytes().zip(tb.bytes()).take_while(|(x, y)| x == y).count() as u64;
                    assert_eq!(b.lcp(sa, sb), exp_lcp);
                    if let Some(m) = fast_is_prefix(sa, sb) {
                        assert_eq!(m, ta.starts_with(tb.as_str()));
                    }
                }
                5 => {
                    let ca = b.strip_ones(sa.clone());
                    let cb = b.strip_ones(sb.clone());
                    let eta = ta.trim_end_matches('1');
                    let etb = tb.trim_end_matches('1');
                    let got = b.cmp_point(&LSDyadicPoint::new(0, ca), &LSDyadicPoint::new(0, cb));
                    let exp = if eta == etb {
                        Ordering::Equal
                    } else if etb.starts_with(eta) {
                        Ordering::Greater
                    } else if eta.starts_with(etb) {
                        Ordering::Less
                    } else {
                        eta.cmp(etb)
                    };
                    assert_eq!(got, exp, "cmp_point mismatch: '{}' vs '{}'", eta, etb);
                }
                _ => {
                    if !ta.is_empty() {
                        let idx = rng.gen_range(ta.len()) as u64;
                        let exp = if ta.as_bytes()[idx as usize] == b'1' { 1 } else { 0 };
                        assert_eq!(b.bit_at(sa, idx), exp);
                    }
                }
            }
        }
        drop(pool);
        assert_eq!(live_bits_count(), 0);
    }

    // 2. Track 2 Theorem T2.3: Omega = (λx. x x)(λy. y y) exact 8-node O(1) HYB periodicity over 99,998 steps!
    {
        let mut a = TermArena::new();
        let r = make_omega(&mut a);
        let cfg = EngineConfig {
            rope: LSRopeConfig {
                enable_fast: true,
                ungated_zero_absorb: true,
                enable_local_bg_absorb: true,
                enable_single_owner_avl: true,
                fast_max_len: 64,
                cache_k: 8,
                enable_overflow_trie: false,
                ..LSRopeConfig::default()
            },
            accel: AccelConfig::disabled(),
            closed_lam_opt: false,
            enable_orig_fast_start: false,
            enable_orig_bypass: true,
            enable_safe_eta: false,
            mirrored_eta: true,
            schedule: Schedule::Fifo,
            ..EngineConfig::default()
        };
        let (st, _) = reduce_term(&a, r, Placement::AllApp, RootDemand::Nfrc, cfg, 99_998, None, false).unwrap();
        assert!(!st.halted);
        assert_eq!(st.u_commits, 99_998);
        assert_eq!(st.live_cells_end, 8, "Track 2 Theorem T2.3: expected exact 8 live cells on Omega HYB!");
        assert_eq!(st.a3p_evals, 0, "Expected 0 A3P evals on Omega HYB!");
        assert_eq!(st.max_bit_len, 0, "Expected max_bit_len == 0 on Omega HYB!");
        assert_eq!(st.total_alloc_bits, 0, "Expected 0 heap BitNodes on Omega HYB!");
    }

    // 3. Track 3 Theorem 1.3: RC2^40_NOT_C2g -> EXACT u=576, dc=4:
    //    closed_lam_opt=false -> max_bit_len = 3*2^40 + 40 + 3 = 3,298,534,883,371!
    //    closed_lam_opt=true  -> max_bit_len = 3*2^40          = 3,298,534,883,328!
    {
        let mut a = TermArena::new();
        let r = make_rc2_not_c2g(&mut a, 40);
        for &(cl_opt, exp_bits) in &[
            (false, 3 * (1u64 << 40) + 40 + 3),
            (true, 3 * (1u64 << 40)),
        ] {
            let cfg = EngineConfig {
                rope: LSRopeConfig {
                    enable_fast: true,
                    ungated_zero_absorb: true,
                    enable_local_bg_absorb: true,
                    enable_single_owner_avl: true,
                    fast_max_len: 8,
                    cache_k: 8,
                    enable_overflow_trie: false,
                    ..LSRopeConfig::default()
                },
                accel: AccelConfig::disabled(),
                closed_lam_opt: cl_opt,
                enable_orig_fast_start: false,
                enable_orig_bypass: true,
                enable_safe_eta: false,
                mirrored_eta: true,
                schedule: Schedule::Fifo,
                ..EngineConfig::default()
            };
            let (st, _) = reduce_term(&a, r, Placement::AllApp, RootDemand::Nfrc, cfg, 100_000, None, false).unwrap();
            assert!(st.halted, "RC2^40_NOT_C2g (cl={}) must halt!", cl_opt);
            assert_eq!(st.u_commits, 13 * 40 + 56);
            assert_eq!(st.dup_comm, 4);
            assert_eq!(
                st.max_bit_len, exp_bits,
                "Track 3 Theorem 1.3 exact max_bit_len mismatch (cl={})!",
                cl_opt
            );
        }
    }

    // 4. Per-Origin Layer-0 Rule M on mixed EAL + higher-order `pair(BarrA5_CVP4, C2^3 I)`
    {
        let mut a = TermArena::new();
        let r = make_mixed_barr_c2(&mut a, 4, 3);
        let mk_cfg = |bypass: bool| EngineConfig {
            rope: LSRopeConfig {
                enable_fast: true,
                ungated_zero_absorb: true,
                enable_local_bg_absorb: true,
                enable_single_owner_avl: true,
                fast_max_len: 8,
                cache_k: 8,
                enable_overflow_trie: false,
                ..LSRopeConfig::default()
            },
            accel: AccelConfig::disabled(),
            closed_lam_opt: true,
            enable_orig_fast_start: false,
            enable_orig_bypass: bypass,
            enable_safe_eta: false,
            mirrored_eta: true,
            schedule: Schedule::Fifo,
            ..EngineConfig::default()
        };
        let (st_off, rb_off) = reduce_term(&a, r, Placement::AllApp, RootDemand::Nfrc, mk_cfg(false), 200_000, None, true).unwrap();
        let (st_on, rb_on) = reduce_term(&a, r, Placement::AllApp, RootDemand::Nfrc, mk_cfg(true), 200_000, None, true).unwrap();
        assert!(st_off.halted && st_on.halted);
        assert!(st_on.dup_comm > 0);
        assert!(st_on.orig_bypass_hits > 100, "Expected Rule M bypasses, got {}", st_on.orig_bypass_hits);
        assert!(st_on.strict_ram_ops < st_off.strict_ram_ops);
        assert_eq!(
            rb_on.as_ref().unwrap().0.to_blc(rb_on.as_ref().unwrap().1),
            rb_off.as_ref().unwrap().0.to_blc(rb_off.as_ref().unwrap().1)
        );
    }

    assert_eq!(live_ropes_count(), 0, "v2.1 test leaked ropes!");
    assert_eq!(live_bits_count(), 0, "v2.1 test leaked bits!");
}


// =============================================================================
// Sprint 20 Track 20E (Candidate 102 `ls10_bk_rs_v3`) Verification Tests
// =============================================================================

#[test]
fn test_cdd102_tarjan_halving_splay_and_r4096_flat_o1() {
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            self.0 >> 16
        }
        fn range(&mut self, n: usize) -> usize {
            (self.next() as usize) % n
        }
    }

    let mut rng = Rng(0xC0DE_102_2026);
    let bit_samples = ["", "0", "00", "10", "010", "110", "0010"];

    // 1. Random DAG soundness parity across None vs Halving vs Splay
    for _ in 0..40 {
        let mut ops_ref = LSSafeRopeOps::new(LSRopeConfig {
            enable_fast: false,
            enable_local_bg_absorb: false,
            enable_single_owner_avl: false,
            tarjan_mode: TarjanMode::None,
            enable_sym_intervals: false,
            enable_pow: false,
            ..LSRopeConfig::default()
        });
        let mut ops_h = LSSafeRopeOps::new(LSRopeConfig {
            enable_fast: false,
            enable_local_bg_absorb: false,
            enable_single_owner_avl: false,
            tarjan_mode: TarjanMode::Halving,
            enable_sym_intervals: true,
            enable_pow: false,
            ..LSRopeConfig::default()
        });
        let mut ops_s = LSSafeRopeOps::new(LSRopeConfig {
            enable_fast: false,
            enable_local_bg_absorb: false,
            enable_single_owner_avl: false,
            tarjan_mode: TarjanMode::Splay,
            enable_sym_intervals: true,
            enable_pow: false,
            ..LSRopeConfig::default()
        });

        let mut r_ref = LSRope::Id;
        let mut r_h = LSRope::Id;
        let mut r_s = LSRope::Id;
        let len = 12 + rng.range(24);
        for _ in 0..len {
            let m = rng.range(10) as u64;
            let k = 1 + rng.range(3) as u64;
            let tb = (rng.next() & 1) == 0;
            let s1 = ops_ref.mk_bshift(m, k, tb, true);
            let s2 = ops_h.mk_bshift(m, k, tb, true);
            let s3 = ops_s.mk_bshift(m, k, tb, true);
            if (rng.next() & 3) == 0 {
                r_ref = ops_ref.cat(s1, r_ref);
                r_h = ops_h.cat(s2, r_h);
                r_s = ops_s.cat(s3, r_s);
            } else {
                r_ref = ops_ref.cat(r_ref, s1);
                r_h = ops_h.cat(r_h, s2);
                r_s = ops_s.cat(r_s, s3);
            }
            if (rng.next() & 7) == 0 {
                r_ref = ops_ref.rev_owned(r_ref);
                r_h = ops_h.rev_owned(r_h);
                r_s = ops_s.rev_owned(r_s);
            }
            if (rng.next() & 7) == 0 {
                let d = 1 + rng.range(2) as u64;
                r_ref = ops_ref.lift(r_ref, d);
                r_h = ops_h.lift(r_h, d);
                r_s = ops_s.lift(r_s, d);
            }
        }

        let mut bits = LocalBitOps::new();
        let mut ev_ref = LSRopeEval::from_config(&ops_ref.cfg);
        let mut ev_h = LSRopeEval::from_config(&ops_h.cfg);
        let mut ev_s = LSRopeEval::from_config(&ops_s.cfg);

        for s in 0..14u64 {
            for bs in &bit_samples {
                let pt = LSDyadicPoint::new(s, bits.from_str(bs));
                let y_ref = ev_ref.eval_point(&mut bits, &r_ref, &pt).unwrap();
                let y_h = ev_h.eval_point(&mut bits, &r_h, &pt).unwrap();
                let y_s = ev_s.eval_point(&mut bits, &r_s, &pt).unwrap();
                assert_eq!(y_h.slot, y_ref.slot, "Tarjan Halving slot mismatch");
                assert!(bits.eq(&y_h.bits, &y_ref.bits), "Tarjan Halving bits mismatch");
                assert_eq!(y_s.slot, y_ref.slot, "Tarjan Splay slot mismatch");
                assert!(bits.eq(&y_s.bits, &y_ref.bits), "Tarjan Splay bits mismatch");
            }
        }
    }

    // 2. R_4096_left (`s_1 · ... · s_4096` with `s_j = bshift(j, 1, towards_b=true, POL_MIX)`):
    //    Tarjan Halving flattens sequential queries to O(1) amortized with ZERO heap allocs!
    {
        let cfg_h = LSRopeConfig {
            enable_fast: false,
            enable_local_bg_absorb: false,
            enable_single_owner_avl: false,
            tarjan_mode: TarjanMode::Halving,
            enable_sym_intervals: true,
            enable_pow: false,
            cache_k: 8,
            enable_overflow_trie: true,
            ..LSRopeConfig::default()
        };
        let mut ops = LSSafeRopeOps::new(cfg_h.clone());
        let mut bits = LocalBitOps::new();
        let mut ev = LSRopeEval::from_config(&cfg_h);
        let mut chain = LSRope::Id;
        for j in 1..=4096u64 {
            let s = ops.mk_bshift(j, 1, true, true);
            chain = ops.cat(chain, s);
        }
        let alloc_before = ops.allocated;
        for q in 2..=4097u64 {
            let y = ev.eval_point(&mut bits, &chain, &LSDyadicPoint::integer(q)).unwrap();
            assert_eq!(y.slot, (q + 1) / 2, "R_4096_left slot mismatch at q={}", q);
        }
        let calls_per_q = (ev.total_calls as f64) / 4096.0;
        assert_eq!(ops.allocated, alloc_before, "Tarjan compression must allocate 0 ropes");
        assert!(ev.tarjan_rotations > 500, "Expected Tarjan rotations, got {}", ev.tarjan_rotations);
        assert!(
            calls_per_q < 13.0,
            "Expected flat O(1) calls/q (<13) on R_4096_left, got {:.2}",
            calls_per_q
        );
    }

    assert_eq!(live_ropes_count(), 0);
    assert_eq!(live_bits_count(), 0);
    assert_eq!(live_bigs_count(), 0);
}



#[test]
fn test_cdd102_symbolic_affine_intervals_soundness() {
    let cfg_iv = LSRopeConfig {
        enable_fast: false,
        enable_local_bg_absorb: false,
        enable_single_owner_avl: false,
        tarjan_mode: TarjanMode::None,
        enable_sym_intervals: true,
        enable_pow: false,
        cache_k: 8,
        enable_overflow_trie: true,
        ..LSRopeConfig::default()
    };
    let mut cfg_no = cfg_iv.clone();
    cfg_no.enable_sym_intervals = false;

    let mut ops = LSSafeRopeOps::new(cfg_iv.clone());
    // Construct a sparse-gap rope with wide affine gaps `[1, 10)` and `[12, 25)`!
    let s0 = ops.mk_bshift(0, 1, false, true);
    let s10 = ops.mk_bshift(10, 2, false, true);
    let s25 = ops.mk_bshift(25, 1, true, true);
    let r1 = ops.cat(s0, s10);
    let r = ops.cat(r1, s25);
    let r_lift = ops.lift(r.clone(), 3);
    let r_full = ops.cat(r, r_lift);

    let mut bits = LocalBitOps::new();
    let mut ev_iv = LSRopeEval::from_config(&cfg_iv);
    let mut ev_no = LSRopeEval::from_config(&cfg_no);
    let bit_samples = ["", "0", "10", "010"];
    for s in 0..40u64 {
        for bs in &bit_samples {
            let pt = LSDyadicPoint::new(s, bits.from_str(bs));
            let y1 = ev_iv.eval_point(&mut bits, &r_full, &pt).unwrap();
            let y2 = ev_no.eval_point(&mut bits, &r_full, &pt).unwrap();
            assert_eq!(y1.slot, y2.slot, "SymInt slot mismatch at s={}", s);
            assert!(bits.eq(&y1.bits, &y2.bits), "SymInt bits mismatch at s={}", s);
        }
    }
    assert!(ev_iv.interval_inserts > 0, "Expected wide interval inserts");
    assert!(ev_iv.interval_hits > 20, "Expected wide interval hits, got {}", ev_iv.interval_hits);
    assert!(ev_iv.total_calls < ev_no.total_calls, "Expected fewer calls with wide SymInt");
    drop((r_full, bits));
    assert_eq!(live_ropes_count(), 0);
    assert_eq!(live_bits_count(), 0);
    assert_eq!(live_bigs_count(), 0);
}



#[test]
fn test_cdd102_pow_orbit_jump_and_inline_repeat() {
    // 1. InlineRepeat (8B BitSlp Tag 10, 0 heap allocs!) & large RepeatNode (leaf_bit == 6)
    {
        let mut b = LocalBitOps::new();
        let u01 = b.from_str("01");
        let rep_inline = b.mk_repeat(u01.clone(), 100);
        assert!(matches!(rep_inline.view(), BitView::InlineRepeat { pat: 1, pat_len: 2, count: 100 }));
        assert_eq!(b.allocated, 0, "InlineRepeat must allocate 0 heap BitNodes!");
        assert_eq!(rep_inline.len(), 200);
        assert_eq!(rep_inline.lead_zeros(), 1);
        assert_eq!(rep_inline.trail_ones(), 1);
        assert_eq!(b.count_prefix_repeats(&rep_inline, &u01, 500), 100);

        // Verify drop/take/lcp/eq on InlineRepeat vs explicit string
        let exp_200 = "01".repeat(100);
        assert_eq!(b.to_string(&rep_inline), exp_200);
        let d3 = b.drop_bits(&rep_inline, 3);
        assert_eq!(b.to_string(&d3), &exp_200[3..]);
        let t77 = b.take_bits(&rep_inline, 77);
        assert_eq!(b.to_string(&t77), &exp_200[..77]);
        let cat_same = b.cat(rep_inline.clone(), rep_inline.clone());
        assert!(matches!(cat_same.view(), BitView::InlineRepeat { pat: 1, pat_len: 2, count: 200 }));

        // Fine & Wilf canonicality: (0101)^50 == (01)^100 bit-for-bit!
        let u0101 = b.from_str("0101");
        let rep_0101 = b.mk_repeat(u0101, 50);
        assert!(b.eq(&rep_inline, &rep_0101));
        assert_eq!(b.lcp(&rep_inline, &rep_0101), 200);

        // Large count > 2^42 promotes cleanly to 64B Repeat BitNode (leaf_bit == 6)
        let big = b.mk_repeat(u01.clone(), 1u64 << 45);
        assert!(matches!(big.view(), BitView::Node(_)));
        assert_eq!(big.len(), 1u64 << 46);
        assert_eq!(b.bit_at(&big, 0), 0);
        assert_eq!(b.bit_at(&big, 1), 1);
        assert_eq!(b.bit_at(&big, (1u64 << 46) - 1), 1);
        assert_eq!(b.count_prefix_repeats(&big, &u01, 1u64 << 44), 1u64 << 44);
    }

    // 2. Order-Preserving Pow(R, e) Orbit-Jump across all 5 Laminar cases (incl. non-dyadic 1/3!)
    {
        let cfg = LSRopeConfig {
            enable_fast: false,
            enable_pow: true,
            enable_orbit_jump: true,
            ..LSRopeConfig::default()
        };
        let mut ops = LSSafeRopeOps::new(cfg.clone());
        let mut bits = LocalBitOps::new();
        let mut ev = LSRopeEval::from_config(&cfg);

        // Contracting non-dyadic attractor x* = 1/3 (`010101...`):
        // r = bshift(0, 1, false) · bshift(1, 1, true) · bshift(0, 1, true)
        // Wait: f_0(0, w) = (0, 0w) [tb=true]; let's test direct contracting and expanding ropes:
        let s0_tb = ops.mk_bshift(0, 1, true, true);  // (0, w) -> (0, 0w), (1, w) -> (0, 1w)
        let s1_tb = ops.mk_bshift(1, 1, true, true);  // (1, w) -> (1, 0w), (2, w) -> (1, 1w)
        let s0_fb = ops.mk_bshift(0, 1, false, true); // inverse of s0_tb
        // Push "01": first push 1 on slot 0 via s0_tb(1, w) = (0, 1w), preceded by shift +1 on slot 0:
        // Or compose `c = bshift(0, 1, true) · bshift(0, 1, false)` -> identity;
        // `g = bshift(0, 1, false) · bshift(1, 1, true)`:
        // On (0, "0" · w): f0_fb(0, "0"w) = (0, w); wait on (0, "1" · w): f0_fb -> (1, w), then s1_tb -> (1, "0"w)
        // Even better: `h = s0_tb · s0_tb` pushes "00", and `g_non_dyadic`:
        // At (0, w): `s0_tb` maps (0, w) -> (0, "0"w), `s0_fb` maps (0, "0"w) -> (0, w).
        // Let `r_mix = cat(bshift(1, 1, false), bshift(0, 2, true))` — verify exact parity vs iterated eval on e = 0..16!
        let a1 = ops.mk_bshift(0, 1, true, true);
        let a2 = ops.mk_bshift(0, 1, false, true);
        let b1 = ops.mk_bshift(1, 2, false, true);
        let r_list = vec![
            s0_tb.clone(),
            s0_fb.clone(),
            ops.cat(a1.clone(), s1_tb.clone()),
            ops.cat(b1, a1),
            ops.cat(a2, s1_tb),
        ];
        let test_pts = [
            (0u64, ""),
            (0, "0"),
            (0, "00010"),
            (0, "0101010"),
            (1, ""),
            (1, "0"),
            (3, "010"),
        ];
        for r in &r_list {
            for &(s, bs) in &test_pts {
                let pt0 = LSDyadicPoint::new(s, bits.from_str(bs));
                let mut cur = pt0.clone();
                for e in 0..=12u64 {
                    let pe = ops.mk_pow(r.clone(), e);
                    let got = ev.eval_point(&mut bits, &pe, &pt0).unwrap();
                    assert_eq!(got.slot, cur.slot, "Pow parity slot mismatch at e={}", e);
                    assert!(bits.eq(&got.bits, &cur.bits), "Pow parity bits mismatch at e={}", e);
                    cur = ev.eval_point(&mut bits, r, &cur).unwrap();
                }
            }
        }
        // Jump e = 2^40 in O(1)!
        let big_pow = ops.mk_pow(s0_tb, 1u64 << 40);
        let pt_z = LSDyadicPoint::new(0, bits.from_str("0"));
        let y_big = ev.eval_point(&mut bits, &big_pow, &pt_z).unwrap();
        assert_eq!(y_big.slot, 0);
        assert_eq!(y_big.bits.len(), (1u64 << 40) + 1);
    }

    // 3. Full-net parity on RC2^40_NOT_C2g & MultiQuery(16) (Pow ON vs OFF)
    {
        let mut a = TermArena::new();
        let r_rc = make_rc2_not_c2g(&mut a, 40);
        let cfg_on = EngineConfig {
            rope: LSRopeConfig {
                fast_max_len: 8,
                enable_pow: true,
                enable_orbit_jump: true,
                ..LSRopeConfig::default()
            },
            accel: AccelConfig::disabled(),
            enable_orig_fast_start: false,
            schedule: Schedule::Fifo,
            ..EngineConfig::default()
        };
        let mut cfg_off = cfg_on.clone();
        cfg_off.rope.enable_pow = false;
        cfg_off.rope.enable_orbit_jump = false;

        let (st_on, _) = reduce_term(&a, r_rc, Placement::AllApp, RootDemand::Nfrc, cfg_on.clone(), 100_000, None, false).unwrap();
        let (st_off, _) = reduce_term(&a, r_rc, Placement::AllApp, RootDemand::Nfrc, cfg_off.clone(), 100_000, None, false).unwrap();
        assert!(st_on.halted && st_off.halted);
        assert_eq!(st_on.u_commits, st_off.u_commits);
        assert_eq!(st_on.dup_ann, st_off.dup_ann);
        assert_eq!(st_on.dup_comm, st_off.dup_comm);
        assert_eq!(st_on.max_bit_len, st_off.max_bit_len);

        let r_mq = make_multiquery(&mut a, 16);
        let (mq_on, rb_on) = reduce_term(&a, r_mq, Placement::AllApp, RootDemand::Nfrc, cfg_on, 200_000, None, true).unwrap();
        let (mq_off, rb_off) = reduce_term(&a, r_mq, Placement::AllApp, RootDemand::Nfrc, cfg_off, 200_000, None, true).unwrap();
        assert!(mq_on.halted && mq_off.halted);
        assert_eq!(mq_on.u_commits, mq_off.u_commits);
        assert_eq!(mq_on.dup_ann, mq_off.dup_ann);
        assert_eq!(mq_on.dup_comm, mq_off.dup_comm);
        assert_eq!(
            rb_on.as_ref().unwrap().0.to_blc(rb_on.as_ref().unwrap().1),
            rb_off.as_ref().unwrap().0.to_blc(rb_off.as_ref().unwrap().1)
        );
    }

    assert_eq!(live_ropes_count(), 0);
    assert_eq!(live_bits_count(), 0);
    assert_eq!(live_bigs_count(), 0);
}



#[test]
fn test_cdd102_cert_cache_zero_error_parity() {
    let mk_cfg = |cert: bool| EngineConfig {
        rope: LSRopeConfig {
            fast_max_len: 8,
            ..LSRopeConfig::default()
        },
        accel: AccelConfig::disabled(),
        enable_cert_cache: cert,
        enable_orig_fast_start: false,
        schedule: Schedule::Fifo,
        ..EngineConfig::default()
    };

    // Exact parity on SqAltF0F1(1..3), Comm4_Sq(1), dist_8, unsafe_LS_btree(16)
    let mut a = TermArena::new();
    let cases = vec![
        ("SqAltF0F1(1)", make_sq_alt_f0f1(&mut a, 1), true),
        ("SqAltF0F1(2)", make_sq_alt_f0f1(&mut a, 2), true),
        ("SqAltF0F1(3)", make_sq_alt_f0f1(&mut a, 3), false),
        ("Comm4_Sq(1)", make_comm4_sq(&mut a, 1), false),
        ("dist_8", make_dist_k(&mut a, 8), true),
        ("unsafe_LS_btree(16)", make_unsafe_ls_btree_v1(&mut a, 16), true),
    ];
    let mut total_cert_activity = 0u64;
    for (name, root, do_rb) in cases {
        let (s_off, rb_off) = reduce_term(&a, root, Placement::AllApp, RootDemand::Nfrc, mk_cfg(false), 200_000, None, do_rb).unwrap();
        let (s_on, rb_on) = reduce_term(&a, root, Placement::AllApp, RootDemand::Nfrc, mk_cfg(true), 200_000, None, do_rb).unwrap();
        assert!(s_off.halted && s_on.halted, "{} did not halt", name);
        assert_eq!(s_on.u_commits, s_off.u_commits, "{} u_commits mismatch", name);
        assert_eq!(s_on.dup_ann, s_off.dup_ann, "{} dup_ann mismatch", name);
        assert_eq!(s_on.dup_comm, s_off.dup_comm, "{} dup_comm mismatch", name);
        assert_eq!(s_on.max_bit_len, s_off.max_bit_len, "{} max_bit_len mismatch", name);
        total_cert_activity += s_on.cert_hits + s_on.cert_uf_hits + s_on.cert_verifies;
        if do_rb {
            let b_off = rb_off.as_ref().unwrap().0.to_blc(rb_off.as_ref().unwrap().1);
            let b_on = rb_on.as_ref().unwrap().0.to_blc(rb_on.as_ref().unwrap().1);
            assert_eq!(b_on, b_off, "{} readback mismatch with --cert-cache!", name);
        }
    }
    assert!(
        total_cert_activity > 0,
        "Expected CertCache hits/verifies on SqAltF0F1/Comm4_Sq!"
    );

    assert_eq!(live_ropes_count(), 0, "CertCache test leaked ropes!");
    assert_eq!(live_bits_count(), 0, "CertCache test leaked bits!");
}

// =============================================================================
// Sprint 21B Track 21D (Candidate 101 `ls10_bk_rs_v36`) Verification Tests
// =============================================================================

#[test]
fn test_v35_transport_conjugate_power_2_60_and_u256_scale() {
    let mut b = LocalBitOps::new();

    // 1. Short conjugate power: `(u·v)^{2^60} · u == u · (v·u)^{2^60}` (length > 2^64 -> U256!)
    let u = b.from_str("1011001010011"); // 13 bits
    let v = b.from_str("00101110110");   // 11 bits
    let uv = b.cat(u.clone(), v.clone());
    let vu = b.cat(v.clone(), u.clone());
    let m: u64 = 1u64 << 60;
    let rep_uv = b.mk_repeat(uv.clone(), m);
    let rep_vu = b.mk_repeat(vu.clone(), m);
    let lhs = b.cat(rep_uv.clone(), u.clone());
    let rhs = b.cat(u.clone(), rep_vu.clone());
    let expected_len = BitLen::from_u64(24).mul_u64(m).add_ref(&BitLen::from_u64(13));
    assert_eq!(lhs.len_exact(), expected_len);
    assert_eq!(rhs.len_exact(), expected_len);
    assert!(!expected_len.fits_u64(), "Expected length > u64::MAX");

    let alloc0 = b.allocated;
    let conj0 = b.transport_conj_hits;
    assert!(b.eq(&lhs, &rhs), "(uv)^{{2^60}} u == u (vu)^{{2^60}} MUST hold!");
    assert_eq!(b.allocated, alloc0, "Zero-slicing Transport must allocate 0 BitNodes!");
    assert!(b.transport_conj_hits > conj0, "Expected conjugate power rule to fire!");
    assert_eq!(b.transport_fallbacks, 0, "Expected trans_fb == 0!");

    // Negative 1-bit flip in trailing `u`, leading `u`, and inside `v`
    let u_bad = b.from_str("1011001010010");
    let rhs_bad1 = b.cat(u_bad.clone(), rep_vu.clone());
    assert!(!b.eq(&lhs, &rhs_bad1), "Leading 1-bit flip must be rejected!");
    let lhs_bad2 = b.cat(rep_uv.clone(), u_bad);
    assert!(!b.eq(&lhs_bad2, &rhs), "Trailing 1-bit flip must be rejected!");
    let v_bad = b.from_str("00101010110");
    let vu_bad = b.cat(v_bad, u.clone());
    let rep_vu_bad = b.mk_repeat(vu_bad, m);
    let rhs_bad3 = b.cat(u.clone(), rep_vu_bad);
    assert!(!b.eq(&lhs, &rhs_bad3), "Interior 1-bit flip must be rejected!");

    // 2. Large multi-node Cat conjugate power (|u| = 100, |v| = 97, m = 2^60 -> > 2.2e20 bits!)
    let u_big_s = "10110010100110101101".repeat(5);
    let v_big_s = format!("{}01101", "01001101011001010011011".repeat(4));
    let u_big = b.from_str(&u_big_s);
    let v_big = b.from_str(&v_big_s);
    let uv_big = b.cat(u_big.clone(), v_big.clone());
    let vu_big = b.cat(v_big.clone(), u_big.clone());
    let rep_uv_big = b.mk_repeat(uv_big, m);
    let rep_vu_big = b.mk_repeat(vu_big, m);
    let lhs_big = b.cat(rep_uv_big, u_big.clone());
    let rhs_big = b.cat(u_big.clone(), rep_vu_big);
    let alloc1 = b.allocated;
    assert!(b.eq(&lhs_big, &rhs_big), "Large Cat conjugate power failed!");
    assert_eq!(b.allocated, alloc1, "Large Cat conjugate power allocated nodes!");
    assert_eq!(b.transport_fallbacks, 0);

    // 3. 2^160-bit squaring DAG (exceeds u128::MAX — Comm4_Sq(3) scale!)
    let mut sq = b.from_str("0110100110010110");
    for _ in 0..160 {
        sq = b.cat(sq.clone(), sq);
    }
    assert_eq!(sq.len_exact().bit_len(), 165); // 16 * 2^160 = 2^164
    // Prepend 7 bits and drop 7 bits on a 2^164-bit string in O(1)!
    let p7 = b.from_str("1011001");
    let sq_p = b.cat(p7, sq.clone());
    let sq_back = b.drop_bits(&sq_p, 7);
    assert!(b.eq(&sq_back, &sq));
    // Drop 13 bits from 2^164-bit string twice and verify prefix bits!
    let d13 = b.drop_bits(&sq, 13);
    let d20 = b.drop_bits(&d13, 7);
    let d20_direct = b.drop_bits(&sq, 20);
    assert!(b.eq(&d20, &d20_direct));
    assert_eq!(b.transport_fallbacks, 0);

    drop((u, v, uv, vu, rep_uv, rep_vu, lhs, rhs, rhs_bad1, lhs_bad2, rhs_bad3, u_big, v_big, lhs_big, rhs_big, sq, sq_p, sq_back, d13, d20, d20_direct));
    assert_eq!(live_bits_count(), 0, "BitNode leak in conjugate/BitLen test!");
    assert_eq!(live_bigs_count(), 0, "BigUInt leak in conjugate/BitLen test!");
}

#[test]
fn test_v35_forged_128bit_kr_collisions_zero_false_positives() {
    let mut rng = Rng(0xDEAD_BEEF_128B_C011);
    let mut b = LocalBitOps::new();
    let mut false_positives = 0usize;

    for trial in 0..200usize {
        let len = 90 + rng.gen_range(260);
        let mut s_bytes: Vec<u8> = Vec::with_capacity(len);
        // Ensure leading and trailing bits are varied so head64, lead_zeros, trail_run match!
        for i in 0..len {
            if i == 0 || i == len - 1 {
                s_bytes.push(b'1');
            } else {
                s_bytes.push(if rng.gen_range(2) == 0 { b'0' } else { b'1' });
            }
        }
        let s_orig = String::from_utf8(s_bytes.clone()).unwrap();
        // Flip 1 bit strictly AFTER bit 64 and BEFORE last 5 bits so head64, lead_zeros, trail_run, last_bit ALL MATCH!
        let flip_pos = 64 + rng.gen_range(len - 70);
        s_bytes[flip_pos] = if s_bytes[flip_pos] == b'0' { b'1' } else { b'0' };
        let s_flip = String::from_utf8(s_bytes).unwrap();
        assert_ne!(s_orig, s_flip);

        // Build via different parenthesizations / HeadBuf / Cat shapes
        let split1 = 10 + rng.gen_range(len - 20);
        let split2 = 10 + rng.gen_range(len - 20);
        let a_l = b.from_str(&s_orig[..split1]);
        let a_r = b.from_str(&s_orig[split1..]);
        let a = b.cat(a_l, a_r);

        let b_l = b.from_str(&s_flip[..split2]);
        let b_r = b.from_str(&s_flip[split2..]);
        let b_real = b.cat(b_l, b_r);

        let (h1_a, h2_a) = match a.view() {
            BitView::Node(na) => (na.h1, na.h2),
            _ => panic!("Expected BitNode for len={}", len),
        };
        // Maliciously overwrite b_real's 128-bit KR hashes with a's exact hashes!
        let b_forged = b.forge_hash_collision_clone(&b_real, h1_a, h2_a);
        if b.eq(&a, &b_forged) {
            false_positives += 1;
        }
        // Also test swapped order!
        if b.eq(&b_forged, &a) {
            false_positives += 1;
        }
        assert_eq!(false_positives, 0, "FALSE POSITIVE on forged 128-bit KR collision trial {}!", trial);
    }
    assert_eq!(false_positives, 0, "Expected strictly 0 false positives under forged 128-bit KR collisions!");
    assert_eq!(b.transport_fallbacks, 0, "Expected trans_fb == 0!");
    assert_eq!(live_bits_count(), 0, "BitNode leak in forged-collision test!");
}

#[test]
fn test_v35_persistent_deque_deep_left_spine_and_random_parens() {
    let mut rng = Rng(0xDE00_C0DE_21D0_F1A7);
    let mut b = LocalBitOps::new();

    // 1. Deep left-skewed spine of 400 concatenations + 1,000 consecutive `drop(k <= 20)` & `push(<= 20)`
    //    with persistent branching and 100% exact string parity!
    let mut s_ref = String::new();
    let mut slp = BitSlp::EMPTY;
    for _ in 0..400 {
        let clen = 3 + rng.gen_range(18);
        let mut chunk = String::with_capacity(clen);
        for _ in 0..clen {
            chunk.push(if rng.gen_range(2) == 0 { '0' } else { '1' });
        }
        let c_slp = b.from_str(&chunk);
        slp = b.cat(slp, c_slp);
        s_ref.push_str(&chunk);
    }
    assert_eq!(b.to_string(&slp), s_ref);

    // Save a persistent snapshot to verify non-destructive persistence!
    let snap_slp = slp.clone();
    let snap_ref = s_ref.clone();

    let mut cur_slp = slp;
    let mut cur_ref = s_ref;
    for step in 0..600 {
        if step % 3 == 0 && cur_ref.len() > 25 {
            // Drop k <= 20 bits from the front!
            let k = 1 + rng.gen_range(20);
            cur_slp = b.drop_bits(&cur_slp, k as u64);
            cur_ref = cur_ref[k..].to_string();
        } else if step % 3 == 1 {
            // Push k <= 20 bits to the front!
            let k = 1 + rng.gen_range(20);
            let mut p = String::with_capacity(k);
            for _ in 0..k {
                p.push(if rng.gen_range(2) == 0 { '0' } else { '1' });
            }
            let p_slp = b.from_str(&p);
            cur_slp = b.cat(p_slp, cur_slp);
            cur_ref = format!("{}{}", p, cur_ref);
        } else if cur_ref.len() > 25 {
            // Drop again (also test persistent double-drop on snapshot!)
            let k = 1 + rng.gen_range(20);
            let d1 = b.drop_bits(&snap_slp, k as u64);
            let d2 = b.drop_bits(&snap_slp, k as u64);
            assert!(b.eq(&d1, &d2));
            assert_eq!(b.to_string(&d1)[..64], snap_ref[k..k + 64]);
            cur_slp = b.drop_bits(&cur_slp, k as u64);
            cur_ref = cur_ref[k..].to_string();
        }
        assert_eq!(cur_slp.len() as usize, cur_ref.len());
        let check_n = cur_ref.len().min(64);
        if check_n > 0 {
            let pref = b.take_bits(&cur_slp, check_n as u64);
            assert_eq!(b.to_string(&pref), &cur_ref[..check_n]);
        }
    }
    assert_eq!(b.to_string(&cur_slp), cur_ref);
    assert_eq!(b.to_string(&snap_slp), snap_ref);
    assert!(b.deque_head_hits > 100, "Expected HeadBuf O(1) hits, got {}", b.deque_head_hits);

    // 2. 500 random parenthesizations + 1-bit flip negative tests!
    fn build_random_paren(b: &mut LocalBitOps, rng: &mut Rng, s: &str) -> BitSlp {
        if s.len() <= 16 || rng.gen_range(5) == 0 {
            return b.from_str(s);
        }
        let mid = 1 + rng.gen_range(s.len() - 1);
        let l = build_random_paren(b, rng, &s[..mid]);
        let r = build_random_paren(b, rng, &s[mid..]);
        b.cat(l, r)
    }

    for _ in 0..500 {
        let len = 80 + rng.gen_range(220);
        let mut bytes: Vec<u8> = Vec::with_capacity(len);
        for _ in 0..len {
            bytes.push(if rng.gen_range(2) == 0 { b'0' } else { b'1' });
        }
        let txt = String::from_utf8(bytes.clone()).unwrap();
        let t1 = build_random_paren(&mut b, &mut rng, &txt);
        let t2 = build_random_paren(&mut b, &mut rng, &txt);
        assert!(b.eq(&t1, &t2), "Random parenthesization equality failed!");
        let fp = rng.gen_range(len);
        bytes[fp] = if bytes[fp] == b'0' { b'1' } else { b'0' };
        let txt_bad = String::from_utf8(bytes).unwrap();
        let t_bad = build_random_paren(&mut b, &mut rng, &txt_bad);
        assert!(!b.eq(&t1, &t_bad), "Random parenthesization 1-bit flip not rejected!");
    }
    assert_eq!(b.transport_fallbacks, 0, "Expected trans_fb == 0!");
    drop((cur_slp, snap_slp));
    assert_eq!(live_bits_count(), 0, "BitNode leak in deque/paren test!");
}

#[test]
fn test_v35_mechanism_b_zero_fallback_parity() {
    let mut a = TermArena::new();
    let cfg = EngineConfig {
        rope: LSRopeConfig {
            fast_max_len: 8,
            enable_single_owner_avl: false,
            tarjan_mode: TarjanMode::None,
            ..LSRopeConfig::default()
        },
        accel: AccelConfig::disabled(),
        enable_cert_cache: false,
        enable_orig_fast_start: false,
        schedule: Schedule::Fifo,
        ..EngineConfig::default()
    };

    // SqAltF0F1(1..4) and Comm4_Sq(1..2) MUST halt with trans_fb == 0!
    let expected: Vec<(&str, TermId, u64)> = vec![
        ("SqAltF0F1(1)", make_sq_alt_f0f1(&mut a, 1), 143),
        ("SqAltF0F1(2)", make_sq_alt_f0f1(&mut a, 2), 445),
        ("SqAltF0F1(3)", make_sq_alt_f0f1(&mut a, 3), 1419),
        ("SqAltF0F1(4)", make_sq_alt_f0f1(&mut a, 4), 4889),
        ("Comm4_Sq(1)", make_comm4_sq(&mut a, 1), 561),
        ("Comm4_Sq(2)", make_comm4_sq(&mut a, 2), 6735),
    ];
    for (name, root, exp_u) in expected {
        let (st, _) = reduce_term(
            &a,
            root,
            Placement::AllApp,
            RootDemand::Nfrc,
            cfg.clone(),
            200_000,
            None,
            false,
        )
        .unwrap();
        assert!(st.halted, "{} must halt!", name);
        assert_eq!(st.u_commits, exp_u, "{} u_commits mismatch!", name);
        assert_eq!(st.transport_fallbacks, 0, "{} had trans_fb > 0!", name);
    }
    assert_eq!(live_ropes_count(), 0);
    assert_eq!(live_bits_count(), 0);
    assert_eq!(live_bigs_count(), 0);
}

#[test]
fn test_v36_arbitrary_bitlen_over_1024_bits_and_zero_bigs_leak() {
    use std::collections::hash_map::DefaultHasher;
    use std::hash::{Hash, Hasher};

    fn hash_of<T: Hash>(v: &T) -> u64 {
        let mut h = DefaultHasher::new();
        v.hash(&mut h);
        h.finish()
    }

    // 1. Boundary arithmetic around 2^64, 2^127 (Inline127 <-> BigUInt), 2^256, 2^512, 2^608, 2^768 (12-limb <-> Vec), 2^1024!
    let mut p = BitLen::ONE;
    for exp in 0..=1050u32 {
        assert_eq!(p.bit_len(), exp + 1, "2^{} bit_len mismatch", exp);
        let p_minus_1 = p.sub_ref(&BitLen::ONE);
        let back = p_minus_1.add_ref(&BitLen::ONE);
        assert_eq!(back, p, "add/sub roundtrip failed at 2^{}", exp);
        assert_eq!(hash_of(&back), hash_of(&p), "hash mismatch at 2^{}", exp);
        if exp == 127 {
            // `p_minus_1` = 2^127 - 1 must normalize back to Inline127 with exact Eq/Hash!
            assert_eq!(p_minus_1.bit_len(), 127);
        }
        if exp == 608 {
            // 2^608 has 184 decimal digits (> 10^183)
            let dec = p.to_decimal_string();
            assert_eq!(dec.len(), 184, "2^608 decimal length mismatch: {}", dec);
        }
        p = p.add_ref(&p);
    }

    // 2. Exact div_rem and BitOff euclid_rem across > 600-bit operands!
    let mut big_a = BitLen::from_u64(0xDEAD_BEEF_CAFE_BABEu64);
    for _ in 0..15 {
        big_a = big_a.mul_u64(1_000_000_007).add_ref(&BitLen::from_u64(1337));
    }
    let mut big_d = BitLen::from_u64(0x1234_5678_9ABC_DEF1u64);
    for _ in 0..6 {
        big_d = big_d.mul_u64(998_244_353).add_ref(&BitLen::from_u64(42));
    }
    assert!(big_a.bit_len() > 450);
    assert!(big_d.bit_len() > 200);
    let (q, r) = big_a.div_rem(&big_d);
    assert!(r < big_d);
    // Verify `big_a == q * big_d + r` by binary doubling!
    let mut prod = BitLen::ZERO;
    let mut cur = big_d.clone();
    for wi in 0..q.num_limbs() {
        let w = q.limb(wi);
        for bi in 0..64 {
            if ((w >> bi) & 1) != 0 {
                prod = prod.add_ref(&cur);
            }
            cur = cur.add_ref(&cur);
        }
    }
    assert_eq!(prod.add_ref(&r), big_a, "div_rem identity failed on >450-bit BigUInt!");

    // Negative BitOff euclid_rem: (-big_a) mod big_d == big_d - r
    let neg_off = BitOff::from_len(big_a.clone()).negate();
    let er = neg_off.euclid_rem(&big_d);
    assert_eq!(er, big_d.sub_ref(&r));
    assert_eq!(neg_off.add_len(&big_a), BitOff::ZERO);

    drop((p, big_a, big_d, q, r, prod, cur, neg_off, er));
    assert_eq!(live_bigs_count(), 0, "BitLen/BigUInt leak detected!");
}

#[test]
fn test_v36_bitslp_over_600_bits_zerosnode_prefix_hash_and_forged_kr() {
    {
        let mut b = LocalBitOps::new();

        // 1. O(1)-height arbitrary-precision ZerosNode(2^600 + 137) (> 10^180 bits!)
        let mut zlen = BitLen::ONE;
        for _ in 0..600 {
            zlen = zlen.add_ref(&zlen);
        }
        let zlen = zlen.add_ref(&BitLen::from_u64(137));
        let znode = b.mk_zeros_exact(&zlen);
        assert_eq!(znode.len_exact(), zlen);
        assert_eq!(znode.lead_zeros_exact(), zlen);
        match znode.view() {
            BitView::Node(n) => {
                assert_eq!(n.height(), 1, "ZerosNode(2^600+137) must have height == 1!");
                assert_eq!(n.leaf_bit, 12);
            }
            _ => panic!("Expected heap ZerosNode for > 2^600 bits"),
        }

        // 2. Build two differently-parenthesized > 2^605-bit strings (`> 10^182` bits!):
        let seed_a = b.from_str("1011001011100101101100101110010110110010111001011011001011100101"); // 64b
        let mut sq = seed_a.clone();
        for _ in 0..602 {
            sq = b.cat(sq.clone(), sq);
        }
        assert_eq!(sq.len_exact().bit_len(), 609); // 2^608 bits (> 10^183 bits!)
        let pref_bits = b.from_str("1101001");
        let suf_bits = b.from_str("00111");
        let sq_suf = b.cat(sq.clone(), suf_bits.clone());
        let s1 = b.cat(pref_bits.clone(), sq_suf);
        let pref_sq = b.cat(pref_bits.clone(), sq.clone());
        let s2 = b.cat(pref_sq, suf_bits.clone());
        assert!(b.eq(&s1, &s2), "2^608-bit differently-parenthesized equality failed!");

        // Prefix checks: true prefix + 1-bit flipped false prefix past offset 2^608!
        let true_pref = b.cat(pref_bits.clone(), sq.clone());
        assert!(b.is_prefix_of(&true_pref, &s1));
        assert!(b.is_prefix_of(&true_pref, &s2));
        let bad_tail = b.from_str("00110");
        let bad_suf = b.cat(true_pref.clone(), bad_tail);
        assert!(!b.eq(&s1, &bad_suf));
        let long_s1 = b.cat(s1.clone(), znode.clone());
        assert!(b.is_prefix_of(&s1, &long_s1));
        assert!(!b.is_prefix_of(&bad_suf, &long_s1));

        // Exact drop/take at > 2^600 offset!
        let dropped = b.drop_bits_exact(&s1, &BitLen::from_u64(7));
        let taken_sq = b.take_bits_exact(&dropped, &sq.len_exact());
        assert!(b.eq(&taken_sq, &sq));

        // 3. 50 forged 128-bit KR collisions at > 2^300-bit scale -> strictly 0/50 false positives!
        let mut sq300 = b.from_str("1010110011100010101011001110001010101100111000101010110011100010");
        for _ in 0..300 {
            sq300 = b.cat(sq300.clone(), sq300);
        }
        let t_tail = b.from_str("10101");
        let target300 = b.cat(sq300.clone(), t_tail);
        let (th1, th2) = match target300.view() {
            BitView::Node(n) => (n.h1, n.h2),
            _ => unreachable!(),
        };
        let mut false_pos = 0usize;
        let ext_bits = b.from_str("010101");
        for i in 0..50usize {
            let tail = if i % 2 == 1 { "10111" } else { "10100" };
            let w_tail = b.from_str(tail);
            let wrong = b.cat(sq300.clone(), w_tail);
            let forged = b.forge_hash_collision_clone(&wrong, th1, th2);
            if b.eq(&target300, &forged) {
                false_pos += 1;
            }
            let long_t = b.cat(target300.clone(), ext_bits.clone());
            if b.is_prefix_of(&forged, &long_t) {
                false_pos += 1;
            }
        }
        assert_eq!(false_pos, 0, "Forged 128-bit KR collision at >2^300 bits accepted!");
        assert_eq!(b.transport_fallbacks, 0, "Expected trans_fb == 0 at >2^608 bits!");
    }
    assert_eq!(live_bits_count(), 0);
    assert_eq!(live_bigs_count(), 0);
}

#[test]
fn test_v36_thompson_forward_shift_and_omega_staircase_parity() {
    let mut bits = LocalBitOps::new();
    // Build a test harness comparing `enable_local_bg_absorb = true` (with Thompson Forward Shift)
    // vs `enable_local_bg_absorb = false` (raw unreduced POL_MIX reference) on 60 dyadic points!
    let mut ops_opt = LSSafeRopeOps::new(LSRopeConfig {
        fast_max_len: 4,
        enable_local_bg_absorb: true,
        ..LSRopeConfig::default()
    });
    let mut ops_raw = LSSafeRopeOps::new(LSRopeConfig {
        fast_max_len: 4,
        enable_local_bg_absorb: false,
        enable_single_owner_avl: false,
        enable_pow: false,
        ..LSRopeConfig::default()
    });
    let mut ev_opt = LSRopeEval::new(8);
    let mut ev_raw = LSRopeEval::new(8);

    // Helper: build a deep POL_MIX rope `A` with `A.lo >= 1`
    let build_a = |ops: &mut LSSafeRopeOps| -> LSRope {
        let g1 = ops.mk_bshift(1, 2, false, true);
        let g2 = ops.mk_bshift(2, 1, true, true);
        let g3 = ops.mk_bshift(1, 1, true, true);
        let g4 = ops.mk_bshift(3, 2, false, true);
        let c1 = ops.cat(g1, g2);
        let c2 = ops.cat(g3, g4);
        ops.cat(c1, c2)
    };

    let sample_pts = |b: &mut LocalBitOps| -> Vec<LSDyadicPoint> {
        let bit_strs = ["", "0", "10", "00", "010", "110", "000", "1010", "01100", "1110"];
        let mut pts = Vec::new();
        for slot in 0..6u64 {
            for &bs in &bit_strs {
                pts.push(LSDyadicPoint::new(slot, b.from_str(bs)));
            }
        }
        pts
    };
    let pts = sample_pts(&mut bits);

    let assert_same_semantics = |b: &mut LocalBitOps,
                                 eo: &mut LSRopeEval,
                                 er: &mut LSRopeEval,
                                 r_opt: &LSRope,
                                 r_raw: &LSRope,
                                 label: &str| {
        for pt in &pts {
            let p1 = eo.eval_point(b, r_opt, pt).unwrap();
            let p2 = er.eval_point(b, r_raw, pt).unwrap();
            assert_eq!(p1.slot, p2.slot, "{} slot mismatch on slot={}", label, pt.slot);
            assert!(
                b.eq(&p1.bits, &p2.bits),
                "{} bits mismatch on slot={}: {} vs {}",
                label,
                pt.slot,
                b.to_string(&p1.bits),
                b.to_string(&p2.bits)
            );
        }
    };

    // 1. T1: `lift(A, d) · x_0^{-d}` for d = 1, 2, 3
    for d in 1..=3u64 {
        let a_opt = build_a(&mut ops_opt);
        let a_raw = build_a(&mut ops_raw);
        let la_opt = ops_opt.lift(a_opt, d);
        let la_raw = ops_raw.lift(a_raw, d);
        let x0_opt = ops_opt.mk_bshift(0, d, true, true);
        let x0_raw = ops_raw.mk_bshift(0, d, true, true);
        let r_opt = ops_opt.cat(la_opt, x0_opt);
        let r_raw = ops_raw.cat(la_raw, x0_raw);
        assert_same_semantics(&mut bits, &mut ev_opt, &mut ev_raw, &r_opt, &r_raw, "T1");
    }

    // 2. T2: `x_0^{+d} · lift(A, d)` for d = 1, 2, 3
    for d in 1..=3u64 {
        let a_opt = build_a(&mut ops_opt);
        let a_raw = build_a(&mut ops_raw);
        let la_opt = ops_opt.lift(a_opt, d);
        let la_raw = ops_raw.lift(a_raw, d);
        let x0_opt = ops_opt.mk_bshift(0, d, false, true);
        let x0_raw = ops_raw.mk_bshift(0, d, false, true);
        let r_opt = ops_opt.cat(x0_opt, la_opt);
        let r_raw = ops_raw.cat(x0_raw, la_raw);
        assert_same_semantics(&mut bits, &mut ev_opt, &mut ev_raw, &r_opt, &r_raw, "T2");
    }

    // 3. Generalized OMEGA_STAIRCASE_COLLAPSE: `lift(w^{-1}, 1) · x_0^{-1} · w == x_1^{+b} · x_0^{-(b+1)}`
    //    for arbitrary `POL_MIX` `A` (`A.lo >= 1`) and `w = A · x_0^{-b}` under BOTH parenthesizations!
    for b_exp in 1..=4u64 {
        let a_opt = build_a(&mut ops_opt);
        let x0b_opt = ops_opt.mk_bshift(0, b_exp, true, true);
        let w_opt = ops_opt.cat(a_opt, x0b_opt);
        let rev_w_opt = ops_opt.rev(&w_opt);
        let lrw_opt = ops_opt.lift(rev_w_opt, 1);
        let x01_opt = ops_opt.mk_bshift(0, 1, true, true);

        // Left-associated: `(lift(w^{-1}, 1) · x_0^{-1}) · w`
        let left_mid = ops_opt.cat(lrw_opt.clone(), x01_opt.clone());
        let lhs_assoc = ops_opt.cat(left_mid, w_opt.clone());
        // Right-associated: `lift(w^{-1}, 1) · (x_0^{-1} · w)`
        let right_mid = ops_opt.cat(x01_opt, w_opt);
        let rhs_assoc = ops_opt.cat(lrw_opt, right_mid);

        // Expected closed-form collapse: `x_1^{+b} · x_0^{-(b+1)}`
        let exp_l = ops_raw.mk_bshift(1, b_exp, false, true);
        let exp_r = ops_raw.mk_bshift(0, b_exp + 1, true, true);
        let expected = ops_raw.cat(exp_l, exp_r);

        assert_same_semantics(&mut bits, &mut ev_opt, &mut ev_raw, &lhs_assoc, &expected, "OmegaLeft");
        assert_same_semantics(&mut bits, &mut ev_opt, &mut ev_raw, &rhs_assoc, &expected, "OmegaRight");
    }

    assert!(
        ops_opt.thompson_shifts >= 8,
        "Expected Thompson Forward Shift to fire >= 8 times, got {}",
        ops_opt.thompson_shifts
    );

    // 4. Soundness boundary guard (`A.lo == 0`): `lift(x_0^{+1}, 1) · x_0^{-1} != Id` on `(1, "0")`!
    let shifts_before = ops_opt.thompson_shifts;
    let x0p_opt = ops_opt.mk_bshift(0, 1, false, true);
    let x0p_raw = ops_raw.mk_bshift(0, 1, false, true);
    let l0_opt = ops_opt.lift(x0p_opt, 1);
    let l0_raw = ops_raw.lift(x0p_raw, 1);
    let x0m_opt = ops_opt.mk_bshift(0, 1, true, true);
    let x0m_raw = ops_raw.mk_bshift(0, 1, true, true);
    let guard_opt = ops_opt.cat(l0_opt, x0m_opt);
    let guard_raw = ops_raw.cat(l0_raw, x0m_raw);
    assert_eq!(ops_opt.thompson_shifts, shifts_before, "T1 MUST NOT fire when A.lo == 0!");
    assert_same_semantics(&mut bits, &mut ev_opt, &mut ev_raw, &guard_opt, &guard_raw, "LoZeroGuard");

    drop((pts, guard_opt, guard_raw, ops_opt, ops_raw, ev_opt, ev_raw, bits));
    assert_eq!(live_ropes_count(), 0);
    assert_eq!(live_bits_count(), 0);
    assert_eq!(live_bigs_count(), 0);
}

#[test]
fn test_v36_iterative_bitnode_drop_depth_5000_no_stack_overflow() {
    let mut b = LocalBitOps::new();
    let chunk = b.from_str("10110010111001011011001011100101101100101110010110110010111001011"); // 65b
    let mut cur = chunk.clone();
    // Alternate prepend and append of 65-bit nodes to force deep spine height > 3,000!
    for i in 0..3500usize {
        if i % 2 == 0 {
            cur = b.cat(chunk.clone(), cur);
        } else {
            cur = b.cat(cur, chunk.clone());
        }
    }
    let h = match cur.view() {
        BitView::Node(n) => n.height(),
        _ => 0,
    };
    assert!(h > 1000, "Expected deep spine height > 1000, got {}", h);
    drop((cur, chunk, b));
    assert_eq!(live_bits_count(), 0);
    assert_eq!(live_bigs_count(), 0);
}

#[test]
fn test_v37_repmod_fc6_fc10_fc20_and_nested_non_unary_rep_soundness() {
    // 1. FC6_4step, FC10_4step, FC20_4step (2^80 bits!) must halt fast with trans_fb == 0 and 0 leaks!
    let cfg = EngineConfig {
        rope: LSRopeConfig {
            fast_max_len: 8,
            cache_k: 8,
            ..LSRopeConfig::default()
        },
        accel: AccelConfig::disabled(),
        enable_cert_cache: false,
        closed_lam_opt: true,
        enable_orig_fast_start: false,
        enable_orig_bypass: true,
        enable_safe_eta: false,
        mirrored_eta: true,
        schedule: Schedule::Fifo,
    };
    for &r in &[6usize, 10usize, 20usize] {
        let mut a = TermArena::new();
        let root = make_fc_4step(&mut a, r);
        let (st, _) = reduce_term(
            &a,
            root,
            Placement::AllApp,
            RootDemand::Nfrc,
            cfg.clone(),
            500_000,
            None,
            false,
        )
        .unwrap();
        assert!(st.halted, "FC{}_4step did not halt!", r);
        assert_eq!(st.transport_fallbacks, 0, "FC{}_4step had trans_fb > 0!", r);
        assert!(
            st.transport_ops < 200_000,
            "FC{}_4step exploded transport_ops={} without RepMod!",
            r,
            st.transport_ops
        );
    }

    // 2. Direct nested non-unary Rep vs shifted Cat tree soundness:
    //    true periodic overlaps, single-bit flip negative tests across period boundaries,
    //    AND forged 128-bit KR collisions -> strictly 0 false positives, trans_fb == 0!
    {
        let mut b = LocalBitOps::new();
        // Non-unary 73-bit aperiodic pattern P (prime length 73 > 64)
        let pat_str = "1011001011101001010110011010010110101100101011100101001101011001011010011";
        assert_eq!(pat_str.len(), 73);
        let pat = b.from_str(pat_str);
        // Inner Rep(P, 1000) and nested outer Rep(Rep(P, 1000) · "11010", 1_000_000)
        let rep_in = b.mk_repeat(pat.clone(), 1_000);
        let sep = b.from_str("11010");
        let outer_unit = b.cat(rep_in.clone(), sep.clone());
        let nested_rep = b.mk_repeat(outer_unit.clone(), 1_000_000);

        // Positive test: build a shifted Cat tree spanning period boundaries of `nested_rep`!
        let pre = b.from_str("0010110101"); // 10 bits
        let shift_k = BitLen::from_u64(73 * 437 + 29); // deep inside outer_unit copy 0, mid-period of P
        let slice_len = BitLen::from_u64(73 * 5 + 17); // spans 5+ inner periods
        let mid_slice = {
            let d = b.drop_bits_exact(&nested_rep, &shift_k);
            b.take_bits_exact(&d, &slice_len)
        };
        let shifted_cat = b.cat(pre.clone(), mid_slice.clone());
        let target_from_rep = {
            let d = b.drop_bits_exact(&nested_rep, &shift_k);
            let t = b.take_bits_exact(&d, &slice_len);
            b.cat(pre.clone(), t)
        };
        assert!(b.eq(&shifted_cat, &target_from_rep));

        // Direct Rep vs shifted Cat overlap via `is_prefix_of`:
        // Take a multi-period window starting at copy 123_456 + shift_k (testing `c0 > 0` canonicalization!)
        let big_off = outer_unit.len_exact().mul_u64(123_456).add_ref(&shift_k);
        let big_win_len = outer_unit.len_exact().mul_u64(2).add_ref(&BitLen::from_u64(137));
        let shifted_from_big = {
            let d = b.drop_bits_exact(&nested_rep, &big_off);
            b.take_bits_exact(&d, &big_win_len)
        };
        let rep_tail_from_big = b.drop_bits_exact(&nested_rep, &big_off);
        assert!(b.is_prefix_of(&shifted_from_big, &rep_tail_from_big));

        // Negative test: single-bit flip at EVERY critical offset (start, across 1st period boundary,
        // middle of 2nd outer period, last bit) MUST return false!
        for &flip_pos in &[0u64, 44, 72, 73, 74, 150, 73_004, 73_005, 73_006] {
            let fp = BitLen::from_u64(flip_pos);
            let left = b.take_bits_exact(&shifted_from_big, &fp);
            let orig_bit = b.bit_at_exact(&shifted_from_big, &fp);
            let flipped_bit = if orig_bit == 0 { BitSlp::ONE } else { BitSlp::ZERO };
            let right = b.drop_bits_exact(&shifted_from_big, &fp.add_ref(&BitLen::ONE));
            let c1 = b.cat(left, flipped_bit);
            let corrupted = b.cat(c1, right);
            assert!(
                !b.eq(&corrupted, &shifted_from_big),
                "Single-bit flip at {} NOT rejected by eq!",
                flip_pos
            );
            assert!(
                !b.is_prefix_of(&corrupted, &rep_tail_from_big),
                "Single-bit flip at {} NOT rejected by is_prefix_of!",
                flip_pos
            );

            // Adversarial forged 128-bit KR collision on corrupted nested Rep slice -> MUST reject!
            if let BitView::Node(tn) = shifted_from_big.view() {
                let (th1, th2) = (tn.h1, tn.h2);
                let forged = b.forge_hash_collision_clone(&corrupted, th1, th2);
                assert!(
                    !b.eq(&forged, &shifted_from_big),
                    "Forged 128-bit KR collision at flip {} accepted by eq!",
                    flip_pos
                );
                assert!(
                    !b.is_prefix_of(&forged, &rep_tail_from_big),
                    "Forged 128-bit KR collision at flip {} accepted by is_prefix_of!",
                    flip_pos
                );
            }
        }

        // Also test `DeadFan(4)` produces exact NF `λv a. v (λb. a (λc. b c))` (`0000011100001110000111010`)
        let mut da = TermArena::new();
        let dr = make_dead_fan(&mut da, 4);
        let (dst, drb) = reduce_term(
            &da,
            dr,
            Placement::AllApp,
            RootDemand::Nfrc,
            cfg.clone(),
            500_000,
            None,
            true,
        )
        .unwrap();
        assert!(dst.halted);
        assert_eq!(dst.transport_fallbacks, 0);
        let (dra, drr) = drb.unwrap();
        assert_eq!(dra.to_blc(drr), "0000011100001110000111010");

        assert_eq!(b.transport_fallbacks, 0, "Expected trans_fb == 0 in RepMod tests!");
    }
    assert_eq!(live_ropes_count(), 0);
    assert_eq!(live_bits_count(), 0);
    assert_eq!(live_bigs_count(), 0);
}

// =============================================================================
// Sprint 28 Track 28N (`ls10_bk_rs_v38`) Verification Tests
// =============================================================================

#[test]
fn test_v38_min_b68f0_lin_linear_scaling_and_exact_nf_parity() {
    let cfg_v38 = EngineConfig {
        rope: LSRopeConfig::default(),
        accel: AccelConfig::disabled(),
        enable_cert_cache: false,
        closed_lam_opt: false,
        enable_orig_fast_start: false,
        enable_orig_bypass: true,
        enable_safe_eta: false,
        mirrored_eta: true,
        schedule: Schedule::Fifo,
    };
    let cfg_v37_compat = EngineConfig {
        rope: LSRopeConfig {
            fast_max_len: 8,
            enable_overflow_trie: true,
            enable_hash_cons: false,
            enable_boundary_lcp: false,
            enable_suffix_strip: false,
            ..LSRopeConfig::default()
        },
        ..cfg_v38.clone()
    };

    for &k in &[4usize, 8, 12, 16, 20, 24] {
        let mut a = TermArena::new();
        let root = make_min_b68f0_lin(&mut a, k);
        let (st, rb) = reduce_term(
            &a,
            root,
            Placement::AllApp,
            RootDemand::Nfrc,
            cfg_v38.clone(),
            500_000,
            None,
            true,
        )
        .unwrap();
        assert!(st.halted, "Min_B68F0_Lin({}) must halt!", k);
        assert_eq!(st.u_commits, (31 * k + 68) as u64);
        assert_eq!(st.transport_fallbacks, 0);
        assert!(st.lcp_cancels > 0, "Expected boundary-LCP cancellations on Min_B68F0_Lin({})", k);
        let (ra, rr) = rb.unwrap();
        let blc_v38 = ra.to_blc(rr);
        assert_eq!(
            blc_v38,
            "0000011100111001110011100111001110011100111010",
            "Min_B68F0_Lin({}) must reduce to C8",
            k
        );

        if k <= 12 {
            let (st_ref, rb_ref) = reduce_term(
                &a,
                root,
                Placement::AllApp,
                RootDemand::Nfrc,
                cfg_v37_compat.clone(),
                500_000,
                None,
                true,
            )
            .unwrap();
            assert!(st_ref.halted);
            let (ra_ref, rr_ref) = rb_ref.unwrap();
            assert_eq!(blc_v38, ra_ref.to_blc(rr_ref), "NF parity mismatch at k={}", k);
        }
        if k == 24 {
            assert!(
                st.eval_ops < 15_000,
                "Expected O(u) eval_ops < 15,000 on Min_B68F0_Lin(24), got {}",
                st.eval_ops
            );
            assert!(
                st.t_bk_per_u() < 35.0,
                "Expected flat O(1) ram/u < 35 on Min_B68F0_Lin(24), got {:.2}",
                st.t_bk_per_u()
            );
        }
    }
    assert_eq!(live_ropes_count(), 0);
    assert_eq!(live_bits_count(), 0);
    assert_eq!(live_bigs_count(), 0);
}

#[test]
fn test_v38_double_conj_m_crushes_quartic_bottleneck_and_exact_nf_parity() {
    let cfg_v38 = EngineConfig {
        rope: LSRopeConfig::default(),
        accel: AccelConfig::disabled(),
        enable_cert_cache: false,
        closed_lam_opt: false,
        enable_orig_fast_start: false,
        enable_orig_bypass: true,
        enable_safe_eta: false,
        mirrored_eta: true,
        schedule: Schedule::Fifo,
    };
    let cfg_v37_compat = EngineConfig {
        rope: LSRopeConfig {
            fast_max_len: 8,
            enable_overflow_trie: true,
            enable_hash_cons: false,
            enable_boundary_lcp: false,
            enable_suffix_strip: false,
            ..LSRopeConfig::default()
        },
        ..cfg_v38.clone()
    };

    for &m in &[1usize, 2, 3, 4, 5] {
        let mut a = TermArena::new();
        let root = make_double_conj_m(&mut a, m);
        let (st, rb) = reduce_term(
            &a,
            root,
            Placement::AllApp,
            RootDemand::Nfrc,
            cfg_v38.clone(),
            500_000,
            None,
            true,
        )
        .unwrap();
        assert!(st.halted, "DoubleConj_m({}) must halt!", m);
        assert_eq!(st.u_commits, (226 * m + 363) as u64);
        assert_eq!(st.transport_fallbacks, 0);
        assert!(st.lcp_cancels > 100, "Expected deep boundary-LCP cancels on DoubleConj_m({})", m);
        let (ra, rr) = rb.unwrap();
        let blc_v38 = ra.to_blc(rr);
        assert_eq!(
            blc_v38,
            "0000011100111001110011100111001110011100111010",
            "DoubleConj_m({}) must reduce to C8",
            m
        );

        if m <= 2 {
            let (st_ref, rb_ref) = reduce_term(
                &a,
                root,
                Placement::AllApp,
                RootDemand::Nfrc,
                cfg_v37_compat.clone(),
                500_000,
                None,
                true,
            )
            .unwrap();
            assert!(st_ref.halted);
            let (ra_ref, rr_ref) = rb_ref.unwrap();
            assert_eq!(blc_v38, ra_ref.to_blc(rr_ref), "NF parity mismatch at m={}", m);
        }
        if m == 5 {
            assert!(
                st.eval_ops < 40_000,
                "Expected crushed eval_ops < 40,000 on DoubleConj_m(5), got {}",
                st.eval_ops
            );
            assert!(
                st.resolved_records < 4_000,
                "Expected crushed cat_misses < 4,000 on DoubleConj_m(5), got {}",
                st.resolved_records
            );
        }
    }
    assert_eq!(live_ropes_count(), 0);
    assert_eq!(live_bits_count(), 0);
    assert_eq!(live_bigs_count(), 0);
}

#[test]
fn test_v38_boundary_lcp_and_general_conjugate_power_soundness_fuzzer() {
    let mut bits = LocalBitOps::new();
    let cfg_v38 = LSRopeConfig {
        enable_fast: false,
        ungated_zero_absorb: false,
        enable_hash_cons: true,
        enable_boundary_lcp: true,
        enable_suffix_strip: true,
        enable_overflow_trie: true,
        ..LSRopeConfig::default()
    };
    let cfg_raw = LSRopeConfig {
        enable_fast: false,
        ungated_zero_absorb: false,
        enable_local_bg_absorb: false,
        enable_single_owner_avl: false,
        tarjan_mode: TarjanMode::None,
        enable_sym_intervals: false,
        enable_pow: false,
        enable_orbit_jump: false,
        enable_hash_cons: false,
        enable_boundary_lcp: false,
        enable_suffix_strip: false,
        enable_overflow_trie: true,
        ..LSRopeConfig::default()
    };

    let mut ops_v38 = LSSafeRopeOps::new(cfg_v38.clone());
    let mut ops_raw = LSSafeRopeOps::new(cfg_raw.clone());
    let mut ev_v38 = LSRopeEval::from_config(&cfg_v38);
    let mut ev_raw = LSRopeEval::from_config(&cfg_raw);

    let bit_strs = ["", "0", "10", "00", "010", "110", "000", "0010", "01100", "1010"];
    let mut pts = Vec::new();
    for s in 0..8u64 {
        for &bs in &bit_strs {
            pts.push(LSDyadicPoint::new(s, bits.from_str(bs)));
        }
    }

    // 1. Differently-parenthesized deep mirror pair: (((g0·g1)·g2)·g3) · (g3^-1·(g2^-1·(g1^-1·g0^-1))) == Id!
    let specs: &[(u64, u64, bool)] = &[
        (0, 2, false),
        (1, 3, true),
        (2, 1, false),
        (0, 1, true),
        (3, 2, false),
        (1, 1, false),
    ];
    let mut left_assoc = LSRope::Id;
    for &(m, k, tb) in specs {
        let g = ops_v38.mk_bshift(m, k, tb, true);
        left_assoc = ops_v38.cat(left_assoc, g);
    }
    let mut right_assoc_inv = LSRope::Id;
    for &(m, k, tb) in specs {
        let g_inv = ops_v38.mk_bshift(m, k, !tb, true);
        right_assoc_inv = ops_v38.cat(g_inv, right_assoc_inv);
    }
    let cancelled = ops_v38.cat(left_assoc, right_assoc_inv);
    assert!(cancelled.is_id(), "Differently-parenthesized deep mirror pair must cancel to Id!");
    assert!(ops_v38.lcp_cancels >= 6);

    // 2. Partial opposite-sign BShift cancellation: (g0 · f_1^{+5}) · (f_1^{-2} · (f_1^{-3} · g0^{-1})) == Id!
    let g0 = ops_v38.mk_bshift(0, 2, true, true);
    let g0_inv = ops_v38.mk_bshift(0, 2, false, true);
    let p5 = ops_v38.mk_bshift(1, 5, false, true);
    let m2 = ops_v38.mk_bshift(1, 2, true, true);
    let m3 = ops_v38.mk_bshift(1, 3, true, true);
    let lhs = ops_v38.cat(g0, p5);
    let rhs_in = ops_v38.cat(m3, g0_inv);
    let rhs = ops_v38.cat(m2, rhs_in);
    let res_partial = ops_v38.cat(lhs, rhs);
    assert!(res_partial.is_id(), "Partial BShift cancellation across parenthesization must yield Id!");

    // 3. Generalized multi-factor conjugate-power folding: (U · M · U^{-1})^e == U · M^e · U^{-1}
    let build_u = |ops: &mut LSSafeRopeOps| -> LSRope {
        let a = ops.mk_bshift(0, 1, false, true);
        let b = ops.mk_bshift(1, 2, true, true);
        let c = ops.mk_bshift(2, 1, false, true);
        let ab = ops.cat(a, b);
        ops.cat(ab, c)
    };
    let build_m = |ops: &mut LSSafeRopeOps| -> LSRope {
        let m1 = ops.mk_bshift(0, 1, true, true);
        let m2 = ops.mk_bshift(1, 1, false, true);
        ops.cat(m1, m2)
    };
    let u_opt = build_u(&mut ops_v38);
    let u_inv_opt = {
        let c_i = ops_v38.mk_bshift(2, 1, true, true);
        let b_i = ops_v38.mk_bshift(1, 2, false, true);
        let a_i = ops_v38.mk_bshift(0, 1, true, true);
        let ba = ops_v38.cat(b_i, a_i);
        ops_v38.cat(c_i, ba) // deliberately right-associated vs U's left-association!
    };
    let m_opt = build_m(&mut ops_v38);
    let conj_opt = {
        let um = ops_v38.cat(u_opt, m_opt);
        ops_v38.cat(um, u_inv_opt)
    };
    let u_raw = build_u(&mut ops_raw);
    let u_inv_raw = ops_raw.rev(&u_raw);
    let m_raw = build_m(&mut ops_raw);
    let conj_raw = {
        let um = ops_raw.cat(u_raw, m_raw);
        ops_raw.cat(um, u_inv_raw)
    };
    let folds_before = ops_v38.conj_pow_folds;
    let cp_opt = ops_v38.mk_pow(conj_opt, 5);
    assert!(
        ops_v38.conj_pow_folds > folds_before,
        "Expected generalized multi-factor conjugate-power fold to fire!"
    );
    let mut cp_raw = LSRope::Id;
    for _ in 0..5 {
        cp_raw = ops_raw.cat(cp_raw, conj_raw.clone());
    }
    for pt in &pts {
        let y1 = ev_v38.eval_point(&mut bits, &cp_opt, pt).unwrap();
        let y2 = ev_raw.eval_point(&mut bits, &cp_raw, pt).unwrap();
        assert_eq!(y1.slot, y2.slot, "Generalized ConjPow slot mismatch");
        assert!(bits.eq(&y1.bits, &y2.bits), "Generalized ConjPow bits mismatch");
    }

    // 4. 40 random deep Cat/Rev/Lift/Pow compositions: 100% exact dyadic parity vs raw evaluator!
    let mut rng = Rng(0x28EE_0380_C0DE_7777);
    for case_idx in 0..40usize {
        let mut pool_opt: Vec<LSRope> = Vec::new();
        let mut pool_raw: Vec<LSRope> = Vec::new();
        for _ in 0..6 {
            let m = rng.gen_range(5) as u64;
            let k = 1 + rng.gen_range(3) as u64;
            let tb = rng.gen_range(2) == 0;
            pool_opt.push(ops_v38.mk_bshift(m, k, tb, true));
            pool_raw.push(ops_raw.mk_bshift(m, k, tb, true));
        }
        for _ in 0..18 {
            let op = rng.gen_range(5);
            let i = rng.gen_range(pool_opt.len());
            let j = rng.gen_range(pool_opt.len());
            let (no, nr) = match op {
                0 | 1 => (
                    ops_v38.cat(pool_opt[i].clone(), pool_opt[j].clone()),
                    ops_raw.cat(pool_raw[i].clone(), pool_raw[j].clone()),
                ),
                2 => (ops_v38.rev(&pool_opt[i]), ops_raw.rev(&pool_raw[i])),
                3 => {
                    let d = 1 + rng.gen_range(2) as u64;
                    (
                        ops_v38.lift(pool_opt[i].clone(), d),
                        ops_raw.lift(pool_raw[i].clone(), d),
                    )
                }
                _ => {
                    let e = 2 + rng.gen_range(3) as u64;
                    let po = ops_v38.mk_pow(pool_opt[i].clone(), e);
                    let mut pr = LSRope::Id;
                    for _ in 0..e {
                        pr = ops_raw.cat(pr, pool_raw[i].clone());
                    }
                    (po, pr)
                }
            };
            pool_opt.push(no);
            pool_raw.push(nr);
        }
        let ro = pool_opt.last().unwrap();
        let rr = pool_raw.last().unwrap();
        for pt in &pts {
            let y1 = ev_v38.eval_point(&mut bits, ro, pt).unwrap();
            let y2 = ev_raw.eval_point(&mut bits, rr, pt).unwrap();
            assert_eq!(
                y1.slot, y2.slot,
                "Fuzz case {} slot mismatch on ({}, {})",
                case_idx, pt.slot, bits.to_string(&pt.bits)
            );
            assert!(
                bits.eq(&y1.bits, &y2.bits),
                "Fuzz case {} bits mismatch on ({}, {})",
                case_idx, pt.slot, bits.to_string(&pt.bits)
            );
        }
    }

    drop((pts, cp_opt, cp_raw, conj_raw, ops_v38, ops_raw, ev_v38, ev_raw, bits));
    assert_eq!(live_ropes_count(), 0);
    assert_eq!(live_bits_count(), 0);
    assert_eq!(live_bigs_count(), 0);
}

#[test]
fn test_v38_sound_cylinder_suffix_strip_and_hash_cons_tarjan_safety() {
    let mut bits = LocalBitOps::new();

    // 1. Adversarial non-strippable common-suffix trap:
    //    Construct `R = f_0^{+1} · f_1^{+1} · f_0^{-2}` (acts on slot 0):
    //    - On `(0, "00"·w)`: f_0^{+1} -> (0, "0"·w) -> f_1^{+1} -> (0, "0"·w) -> f_0^{-2} -> (0, "000"·w)
    //    - On `(0, "01"·w)`: f_0^{+1} -> (0, "1"·w) -> f_1^{+1} -> (0, "1"·w) -> f_0^{-2} -> (0, "001"·w)
    //    - On `(0, "10"·w)`: f_0^{+1} -> (1, "0"·w) -> f_1^{+1} -> (1, w) -> f_0^{-2} -> (0, "01"·w)  (pop="10", push="01")
    //    - On `(0, "11"·w)`: f_0^{+1} -> (1, "1"·w) -> f_1^{+1} -> (2, w) -> f_0^{-2} -> (0, "1"·w)   (pop="11", push="1" -> shares suffix "1"!)
    //    Stripping "1" from (pop="11", push="1") would FALSELY claim (0, "1"·*) -> (0, ""·*),
    //    which FAILS on `(0, "10"·w)`! Our cylinder-verified stripper MUST reject that strip!
    let cfg_strip = LSRopeConfig {
        enable_fast: false,
        ungated_zero_absorb: false,
        enable_local_bg_absorb: false,
        enable_single_owner_avl: false,
        tarjan_mode: TarjanMode::None,
        enable_overflow_trie: true,
        enable_suffix_strip: true,
        cache_k: 8,
        ..LSRopeConfig::default()
    };
    let cfg_nocache = LSRopeConfig {
        cache_k: 0,
        enable_suffix_strip: false,
        ..cfg_strip.clone()
    };
    let mut ops = LSSafeRopeOps::new(cfg_strip.clone());
    let f0p = ops.mk_bshift(0, 1, false, true);
    let f1p = ops.mk_bshift(1, 1, false, true);
    let f0m2 = ops.mk_bshift(0, 2, true, true);
    let r_mid = ops.cat(f0p, f1p);
    let trap = ops.cat(r_mid, f0m2);

    let mut ev_strip = LSRopeEval::from_config(&cfg_strip);
    let mut ev_raw = LSRopeEval::from_config(&cfg_nocache);

    // Force `trap` into CatOverflow (> 8 distinct slot/bit entries) BEFORE querying `(0, "11"·*)` and `(0, "10"·*)`!
    let mut test_pts: Vec<LSDyadicPoint> = Vec::new();
    for s in 1..12u64 {
        test_pts.push(LSDyadicPoint::integer(s));
    }
    for bs in &[
        "110", "11", "", "10", "100", "1010", "00", "010", "000", "0010", "0110",
    ] {
        test_pts.push(LSDyadicPoint::new(0, bits.from_str(bs)));
    }
    for pt in &test_pts {
        let y_s = ev_strip.eval_point(&mut bits, &trap, pt).unwrap();
        let y_r = ev_raw.eval_point(&mut bits, &trap, pt).unwrap();
        assert_eq!(
            y_s.slot, y_r.slot,
            "Adversarial suffix-strip trap slot mismatch on ({}, {})!",
            pt.slot, bits.to_string(&pt.bits)
        );
        assert!(
            bits.eq(&y_s.bits, &y_r.bits),
            "Adversarial suffix-strip trap bits mismatch on ({}, {})!",
            pt.slot, bits.to_string(&pt.bits)
        );
    }

    // 2. Weak hash-consing + Tarjan rc==1 in-place rotation safety:
    //    Build a left-skewed chain `((s1·s2)·s3)·s4`, trigger Tarjan rotation on it,
    //    then re-construct `(s1·s2)` via `ops.cat` and verify it evaluates identically to `s1·s2`!
    let cfg_tj = LSRopeConfig {
        enable_fast: false,
        enable_local_bg_absorb: false,
        enable_single_owner_avl: false,
        tarjan_mode: TarjanMode::Halving,
        enable_hash_cons: true,
        enable_boundary_lcp: false,
        enable_overflow_trie: true,
        ..LSRopeConfig::default()
    };
    let mut ops_tj = LSSafeRopeOps::new(cfg_tj.clone());
    let mut ev_tj = LSRopeEval::from_config(&cfg_tj);
    let s1 = ops_tj.mk_bshift(1, 1, true, true);
    let s2 = ops_tj.mk_bshift(2, 1, true, true);
    let s3 = ops_tj.mk_bshift(3, 1, true, true);
    let s4 = ops_tj.mk_bshift(4, 1, true, true);
    let c12 = ops_tj.cat(s1.clone(), s2.clone());
    let c123 = ops_tj.cat(c12, s3);
    let c1234 = ops_tj.cat(c123, s4);
    for q in 1..=6u64 {
        let _ = ev_tj.eval_point(&mut bits, &c1234, &LSDyadicPoint::integer(q)).unwrap();
    }
    // Reconstruct `s1 · s2` after Tarjan may have rotated `c12` in-place inside `c1234`!
    let c12_fresh = ops_tj.cat(s1.clone(), s2.clone());
    for q in 0..=6u64 {
        let pt = LSDyadicPoint::integer(q);
        let y_fresh = ev_tj.eval_point(&mut bits, &c12_fresh, &pt).unwrap();
        let y1 = ev_raw.eval_point(&mut bits, &s1, &pt).unwrap();
        let y_exp = ev_raw.eval_point(&mut bits, &s2, &y1).unwrap();
        assert_eq!(y_fresh.slot, y_exp.slot, "Hash-cons + Tarjan rotation stale slot mismatch!");
        assert!(bits.eq(&y_fresh.bits, &y_exp.bits), "Hash-cons + Tarjan rotation stale bits mismatch!");
    }

    drop((test_pts, trap, c1234, c12_fresh, s1, s2, ops, ops_tj, ev_strip, ev_raw, ev_tj, bits));
    assert_eq!(live_ropes_count(), 0);
    assert_eq!(live_bits_count(), 0);
    assert_eq!(live_bigs_count(), 0);
}
