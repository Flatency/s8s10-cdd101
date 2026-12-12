use std::cmp::Ordering;
use std::mem::size_of;

use ls10_bk_rs_v21::benchmarks::{
    make_barrington_4wire_cvp, make_c2_tower, make_dist_k, make_evo_1034, make_evo_cubic_chain,
    make_lm_b, make_mixed_barr_c2, make_omega, make_rc2_not_c2g, make_unsafe_ls_btree_v1, std_env,
};
use ls10_bk_rs_v21::bits::{
    fast_is_prefix, live_bits_count, BitNode, BitSlp, BitView, LSDyadicPoint, LocalBitOps,
    INLINE_MAX_LEN,
};
use ls10_bk_rs_v21::layer0::{AccelConfig, Layer0Cell, Placement, PortId, RootDemand, Schedule};
use ls10_bk_rs_v21::layer1::{reduce_term, EngineConfig, LS10Cell};
use ls10_bk_rs_v21::rope::{
    live_ropes_count, BShiftOp, CacheSlot, CatCache16, CatCache8, InlineBShift, LSRope,
    LSRopeConfig, LSRopeEval, LSSafeRope, LSSafeRopeOps,
};
use ls10_bk_rs_v21::term::{parse_named, TermArena, TermId};

#[test]
fn test_memory_layouts() {
    assert_eq!(size_of::<PortId>(), 8);
    assert_eq!(size_of::<BitSlp>(), 8); // -8B vs v2 (8-byte tagged register value!)
    assert_eq!(size_of::<LSDyadicPoint>(), 16); // -8B vs v2 (fits in 2 registers!)
    assert_eq!(size_of::<Layer0Cell>(), 32); // 0.5 L1 cache line
    assert_eq!(size_of::<InlineBShift>(), 12);
    assert_eq!(size_of::<LSRope>(), 16);
    assert_eq!(size_of::<LS10Cell>(), 96); // -8B vs v2 (EXACT 1.5 L1 cache lines!)
    assert_eq!(size_of::<BitNode>(), 64); // -8B vs v2 (EXACT 1.0 L1 cache line!)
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
            ..LSRopeConfig::default()
        });
        let mut ops_ref = LSSafeRopeOps::new(LSRopeConfig {
            enable_fast: false,
            enable_local_bg_absorb: false,
            enable_single_owner_avl: false,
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
            LSRope::Node(n) => n.depth,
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
            LSRope::Node(n) => n.depth,
            _ => 0,
        };
        let ref_depth = match &chain_ref {
            LSRope::Node(n) => n.depth,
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
                BitView::Node(n) => assert!(l > INLINE_MAX_LEN && !all_z && n.length == l),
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
            },
            accel: AccelConfig::disabled(),
            closed_lam_opt: false,
            enable_orig_fast_start: false,
            enable_orig_bypass: true,
            enable_safe_eta: false,
            mirrored_eta: true,
            schedule: Schedule::Fifo,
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
                },
                accel: AccelConfig::disabled(),
                closed_lam_opt: cl_opt,
                enable_orig_fast_start: false,
                enable_orig_bypass: true,
                enable_safe_eta: false,
                mirrored_eta: true,
                schedule: Schedule::Fifo,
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
            },
            accel: AccelConfig::disabled(),
            closed_lam_opt: true,
            enable_orig_fast_start: false,
            enable_orig_bypass: bypass,
            enable_safe_eta: false,
            mirrored_eta: true,
            schedule: Schedule::Fifo,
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
