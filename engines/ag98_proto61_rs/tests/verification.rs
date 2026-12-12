use std::collections::HashMap;
use std::mem::size_of;

use s8s10_bk_rs_v31::benchmarks::{
    make_barrington_4wire_cvp, make_c2_tower, make_dist_k, make_evo_1034, make_evo_cubic_chain,
    make_mixed_barr_c2, make_omega, make_rc2_not_c2g, make_unsafe_ls_btree_v1, std_env,
};
use s8s10_bk_rs_v31::bits::{
    bit_len, bit_lz, bit_tz, fast_is_prefix, live_bits_count, BitNode, BitSlp, BitView,
    DyadicInterval, IntervalRel, LocalBitOps, INLINE_MAX_LEN,
};
use s8s10_bk_rs_v31::layer0::{Layer0Cell, Placement, PortId, RootDemand, Schedule};
use s8s10_bk_rs_v31::layer1::{reduce_term, EngineConfig, Proto61Cell};
use s8s10_bk_rs_v31::rope::{
    live_ropes_count, CacheSlot, CatCache16, CatCache8, FixedCacheRopeEval, GCSafeRope,
    GCSafeRopeOps, InlineShift, Rope, RopeConfig, ShiftOp,
};
use s8s10_bk_rs_v31::term::{parse_named, TermArena, TermId};

#[test]
fn test_memory_layouts() {
    assert_eq!(size_of::<PortId>(), 8);
    assert_eq!(size_of::<BitSlp>(), 8); // 8-byte tagged register value!
    assert_eq!(size_of::<DyadicInterval>(), 16); // -8B vs v2!
    assert_eq!(size_of::<Layer0Cell>(), 32); // ZERO struct bloat!
    assert_eq!(size_of::<InlineShift>(), 16);
    assert_eq!(size_of::<Rope>(), 24);
    assert_eq!(size_of::<Proto61Cell>(), 120); // -8B vs v2, matches v1's 120B!
    assert_eq!(size_of::<BitNode>(), 64); // EXACT 1 L1 cache line (chunked leaf)!
    assert_eq!(size_of::<ShiftOp>(), 16);
    assert_eq!(size_of::<CacheSlot>(), 24); // -16B vs v2!
    assert_eq!(size_of::<CatCache8>(), 272); // -128B vs v2, exact v1 size + SoA 64B keys!
    assert_eq!(size_of::<CatCache16>(), 528); // -256B vs v2, exact v1 size!
    assert_eq!(size_of::<GCSafeRope>(), 72); // -8B vs v3 (deleted unfolded_len)!
}

#[test]
fn test_bit_slp_ops() {
    let mut b = LocalBitOps::new();
    let s1 = b.from_str("000101100");
    let s2 = b.from_str("000101100");
    let s3 = b.from_str("000101110");
    assert!(b.eq(&s1, &s2));
    assert!(!b.eq(&s1, &s3));
    assert_eq!(b.lcp(&s1, &s3), 7);
    assert_eq!(b.bit_at(&s1, 7), 0);
    assert_eq!(b.bit_at(&s3, 7), 1);
    assert_eq!(b.interval_rel(3, &s1, 3, &s3), IntervalRel::Lt);
    assert_eq!(b.interval_rel(3, &s1, 3, &s2), IntervalRel::Eq);

    let pref = b.take_bits(&s1, 4);
    assert_eq!(b.to_string(&pref), "0001");
    let suf = b.drop_bits(&s1, 4);
    assert_eq!(b.to_string(&suf), "01100");
    let z = b.mk_zeros(100_000);
    let one = b.from_str("1");
    let z1 = b.cat(z, one);
    assert_eq!(bit_len(&z1), 100_001);
    assert_eq!(bit_lz(&z1), 100_000);
    assert_eq!(b.bit_at(&z1, 99_999), 0);
    assert_eq!(b.bit_at(&z1, 100_000), 1);

    // Zero heap allocations for all operations staying <= 64 bits!
    let mut b2 = LocalBitOps::new();
    let a = b2.mk_zeros(32);
    let c = b2.from_str("1011001010110010");
    let ac = b2.cat(a, c);
    assert_eq!(bit_len(&ac), 48);
    assert_eq!(b2.allocated, 0, "Expected 0 heap BitNode allocs for len <= 64");
    let d = b2.drop_bits(&ac, 30);
    assert_eq!(b2.to_string(&d), "001011001010110010");
    assert_eq!(b2.allocated, 0);
    drop((s1, s2, s3, pref, suf, z1, ac, d));
    assert_eq!(live_bits_count(), 0);
}

#[test]
fn test_inline_bits_randomized_fuzz_parity() {
    let mut seed: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut next_u64 = || -> u64 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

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
        &"0".repeat(63),
        &"0".repeat(64),
        &"0".repeat(65),
        &"1".repeat(64),
        &"1".repeat(65),
        &"1".repeat(130),
        &format!("{}1", "0".repeat(55)),
        &format!("{}1", "0".repeat(56)),
        &format!("{}1", "0".repeat(63)),
        &format!("{}1", "0".repeat(64)),
        &format!("1{}", "0".repeat(55)),
        &format!("1{}", "0".repeat(56)),
        &format!("1{}", "0".repeat(63)),
        &format!("1{}", "0".repeat(64)),
    ] {
        pool.push((b.from_str(s), s.to_string()));
    }

    for _ in 0..200 {
        let len = (next_u64() % 201) as usize;
        let zeros_only = (next_u64() % 5) == 0;
        let mut s = String::with_capacity(len);
        for _ in 0..len {
            if zeros_only || (next_u64() % 3) != 0 {
                s.push('0');
            } else {
                s.push('1');
            }
        }
        let slp = b.from_str(&s);
        assert_eq!(b.to_string(&slp), s);
        pool.push((slp, s));
    }

    for _ in 0..3500 {
        let op = next_u64() % 7;
        let i = (next_u64() as usize) % pool.len();
        let j = (next_u64() as usize) % pool.len();
        let (ref sa, ref ta) = pool[i];
        let (ref sb, ref tb) = pool[j];

        let check_canonical = |slp: &BitSlp, txt: &str| {
            let l = txt.len() as u64;
            let all_zero = txt.bytes().all(|c| c == b'0');
            assert_eq!(bit_len(slp), l);
            match slp.view() {
                BitView::Empty => assert_eq!(l, 0),
                BitView::Inline { bits, len } => {
                    assert!(l >= 1 && l <= INLINE_MAX_LEN);
                    assert_eq!(len as u64, l);
                    assert_eq!(bits & ((1u64 << (64 - len)) - 1), 0);
                }
                BitView::Zeros(n) => {
                    assert!(l > INLINE_MAX_LEN && all_zero && n == l);
                }
                BitView::Node(n) => assert!(l > INLINE_MAX_LEN && !all_zero && n.length == l),
            }
            let exp_lz = txt.bytes().take_while(|&c| c == b'0').count() as u64;
            let exp_tz = txt.bytes().rev().take_while(|&c| c == b'0').count() as u64;
            assert_eq!(bit_lz(slp), exp_lz, "lz mismatch for '{}'", txt);
            assert_eq!(bit_tz(slp), exp_tz, "tz mismatch for '{}'", txt);
        };

        match op {
            0 => {
                if ta.len() + tb.len() <= 320 {
                    let c = b.cat(sa.clone(), sb.clone());
                    let exp = format!("{}{}", ta, tb);
                    assert_eq!(b.to_string(&c), exp);
                    check_canonical(&c, &exp);
                    if pool.len() < 450 {
                        pool.push((c, exp));
                    }
                }
            }
            1 => {
                let k = if ta.is_empty() { 0 } else { next_u64() % ((ta.len() as u64) + 3) };
                let tk = b.take_bits(sa, k);
                let exp = &ta[..ta.len().min(k as usize)];
                assert_eq!(b.to_string(&tk), exp);
                check_canonical(&tk, exp);
            }
            2 => {
                let k = if ta.is_empty() { 0 } else { next_u64() % ((ta.len() as u64) + 1) };
                let dr = b.drop_bits(sa, k);
                let exp = &ta[(k as usize)..];
                assert_eq!(b.to_string(&dr), exp);
                check_canonical(&dr, exp);
            }
            3 => {
                assert_eq!(b.eq(sa, sb), ta == tb);
                let exp_lcp = ta
                    .bytes()
                    .zip(tb.bytes())
                    .take_while(|(x, y)| x == y)
                    .count() as u64;
                assert_eq!(b.lcp(sa, sb), exp_lcp);
                if let Some(pref_ok) = fast_is_prefix(sa, sb) {
                    assert_eq!(pref_ok, ta.starts_with(tb.as_str()));
                }
            }
            4 => {
                if !ta.is_empty() {
                    let idx = next_u64() % (ta.len() as u64);
                    let exp = if ta.as_bytes()[idx as usize] == b'1' { 1 } else { 0 };
                    assert_eq!(b.bit_at(sa, idx), exp);
                }
            }
            5 => {
                let got = b.interval_rel(7, sa, 7, sb);
                let exp = if ta == tb {
                    IntervalRel::Eq
                } else if ta.starts_with(tb.as_str()) || tb.starts_with(ta.as_str()) {
                    IntervalRel::Overlap
                } else if ta < tb {
                    IntervalRel::Lt
                } else {
                    IntervalRel::Gt
                };
                assert_eq!(got, exp, "interval_rel mismatch: '{}' vs '{}'", ta, tb);
            }
            _ => {
                let k = next_u64() % 140;
                let z = b.mk_zeros(k);
                let exp = "0".repeat(k as usize);
                assert_eq!(b.to_string(&z), exp);
                check_canonical(&z, &exp);
            }
        }
    }
    drop(pool);
    assert_eq!(live_bits_count(), 0, "Fuzz test leaked BitNodes!");
}

#[test]
fn test_lean_14c_nontight_headon_guard() {
    let mut ops = GCSafeRopeOps::new(RopeConfig::default());
    let top = ops.mk_shift(3, -2, 3, true, true, false);
    let cur = ops.mk_shift(4, 1, 4, true, false, false);
    let _c = ops.cat(top, cur);
    assert_eq!(
        ops.headon_nontight_guard_blocks, 1,
        "14C Case 1 non-tight head-on guard did not fire!"
    );

    let top2 = ops.mk_shift(4, 1, 4, true, true, false);
    let cur2 = ops.mk_shift(3, -2, 3, true, false, false);
    let _c2 = ops.cat(top2, cur2);
    assert_eq!(
        ops.headon_nontight_guard_blocks, 2,
        "14C Case 2 non-tight head-on guard did not fire!"
    );
}

#[test]
fn test_k_i_omega_strong_nf_lazy_demand() {
    let mut arena = TermArena::new();
    let env = std_env(&mut arena);
    let term = parse_named(&mut arena, "K I ((λx. x x) (λx. x x))", &env).unwrap();
    let i_blc = arena.to_blc(env["I"]);

    for &l0 in &[true, false] {
        for &strict in &[false, true] {
            for &(sched, rd) in &[
                (Schedule::DemandPrio, RootDemand::Nfrc),
                (Schedule::DemandWalk, RootDemand::None),
            ] {
                let mut cfg = if strict {
                    EngineConfig::strict_opt()
                } else {
                    EngineConfig::default()
                };
                cfg.enable_orig_fast_start = l0;
                cfg.schedule = sched;
                let (st, rb) = reduce_term(
                    &arena,
                    term,
                    Placement::AllLapp,
                    rd,
                    cfg,
                    100_000,
                    None,
                    true,
                )
                .unwrap();
                assert!(
                    st.halted,
                    "K I Omega did not halt (l0={}, strict={}, sched={:?})",
                    l0, strict, sched
                );
                let (ra, rr) = rb.unwrap();
                assert_eq!(ra.to_blc(rr), i_blc);
            }
        }
    }
    assert_eq!(live_ropes_count(), 0);
    assert_eq!(live_bits_count(), 0);
}

#[test]
fn test_closedbox_dynclone_solo_soundness_fuzzer() {
    // 1. Adversarial edge cases (K I Omega, C2^3, Y (K I), dup_era_tricky, shared_open_era, nested_polmix)
    let mut edge_cases: Vec<(&str, TermArena, TermId)> = Vec::new();
    let edge_srcs = [
        ("K_I_Omega", "K I ((λx. x x) (λx. x x))"),
        ("C2_3", "C2 C2 C2"),
        ("C2_2_I", "C2 C2 I"),
        ("Y_KI", "(λf. (λx. f (x x)) (λx. f (x x))) (K I)"),
        ("dup_era_tricky", "(λf. (λa b. a) (f (λx. x)) (f (λy. y))) (λz w. z)"),
        (
            "shared_open_era",
            "(λx. (λf. (λa b. a) (f x) (f (λz. z))) (λy k. k y x)) (λu. u)",
        ),
        (
            "nested_polmix",
            "((λn. n (λf x. f (f x))) (λf x. f (f (f x)))) (λz. z)",
        ),
        (
            "dead_app_cascade",
            "(λf. (λa b. b) (f (f (λx. x))) (f (λy. y))) (λg z. g (g z))",
        ),
        (
            "closed_in_open",
            "(λx. (λf. f x (f (λy. y) x)) (λa b. (λu v. u) a b)) (λw. w)",
        ),
    ];
    for &(name, src) in &edge_srcs {
        let mut a = TermArena::new();
        let env = std_env(&mut a);
        let r = parse_named(&mut a, src, &env).unwrap();
        edge_cases.push((name, a, r));
    }

    // 2. Deterministic generator of 400 random normalizing closed λ-terms
    let mut seed: u64 = 0x2026_1801_5EED_CAFE;
    let mut next_u64 = || -> u64 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    fn gen_closed(arena: &mut TermArena, depth: usize, env_len: u32, rng: &mut impl FnMut() -> u64) -> TermId {
        let pick_comb = |arena: &mut TermArena, which: u64| -> TermId {
            match which % 8 {
                0 => {
                    let v0 = arena.var(0);
                    arena.lam(v0) // I
                }
                1 => {
                    let v1 = arena.var(1);
                    let l = arena.lam(v1);
                    arena.lam(l) // K
                }
                2 => {
                    let v0 = arena.var(0);
                    let l = arena.lam(v0);
                    arena.lam(l) // KI
                }
                3 => {
                    // S = λx y z. x z (y z)
                    let v2 = arena.var(2);
                    let v0a = arena.var(0);
                    let a1 = arena.app(v2, v0a);
                    let v1 = arena.var(1);
                    let v0b = arena.var(0);
                    let a2 = arena.app(v1, v0b);
                    let a3 = arena.app(a1, a2);
                    let l1 = arena.lam(a3);
                    let l2 = arena.lam(l1);
                    arena.lam(l2)
                }
                4 => arena.church(2),
                5 => arena.church(3),
                6 => {
                    // B = λf g x. f (g x)
                    let v2 = arena.var(2);
                    let v1 = arena.var(1);
                    let v0 = arena.var(0);
                    let a1 = arena.app(v1, v0);
                    let a2 = arena.app(v2, a1);
                    let l1 = arena.lam(a2);
                    let l2 = arena.lam(l1);
                    arena.lam(l2)
                }
                _ => {
                    // W = λf x. f x x
                    let v1 = arena.var(1);
                    let v0a = arena.var(0);
                    let a1 = arena.app(v1, v0a);
                    let v0b = arena.var(0);
                    let a2 = arena.app(a1, v0b);
                    let l1 = arena.lam(a2);
                    arena.lam(l1)
                }
            }
        };
        if depth == 0 {
            if env_len > 0 && (rng() % 100) < 70 {
                return arena.var((rng() as u32) % env_len);
            }
            return pick_comb(arena, rng());
        }
        let r = rng() % 100;
        if r < 34 {
            let b = gen_closed(arena, depth - 1, env_len + 1, rng);
            arena.lam(b)
        } else if r < 78 {
            let f = gen_closed(arena, depth - 1, env_len, rng);
            let a = gen_closed(arena, depth - 1, env_len, rng);
            arena.app(f, a)
        } else if env_len > 0 && r < 92 {
            arena.var((rng() as u32) % env_len)
        } else {
            pick_comb(arena, rng())
        }
    }

    // Build ground truth via frozen Layer-1 DemandWalk baseline (no ClosedBox/Solo/DynClone)
    let base_cfg = EngineConfig {
        enable_orig_fast_start: false,
        enable_eager_era: false,
        enable_solo: false,
        enable_dead_app: false,
        enable_closed_lam: false,
        enable_closed_box: false,
        closed_nf_only: false,
        max_dyn_clone: 0,
        enable_hybrid_escape: false,
        schedule: Schedule::DemandWalk,
        ..EngineConfig::default()
    };

    let mut suite: Vec<(String, TermArena, TermId, String)> = Vec::new();
    for (name, a, r) in edge_cases {
        let (st, rb) = reduce_term(&a, r, Placement::AllLapp, RootDemand::None, base_cfg.clone(), 50_000, None, true).unwrap();
        assert!(st.halted, "Baseline failed to halt on edge case {}", name);
        let (ra, rr) = rb.unwrap();
        assert!(ra.is_beta_nf(rr), "Baseline NF not beta-NF on {}", name);
        suite.push((name.to_string(), a, r, ra.to_blc(rr)));
    }

    let mut attempts = 0usize;
    while suite.len() < 400 + edge_srcs.len() && attempts < 4000 {
        attempts += 1;
        let mut a = TermArena::new();
        let depth = 3 + ((next_u64() % 3) as usize);
        let r = gen_closed(&mut a, depth, 0, &mut next_u64);
        if let Ok((st, Some((ra, rr)))) =
            reduce_term(&a, r, Placement::AllLapp, RootDemand::None, base_cfg.clone(), 4_000, None, true)
        {
            if !st.halted {
                continue;
            }
            let blc = ra.to_blc(rr);
            if blc.len() > 600 {
                continue;
            }
            if st.beta_commits == 0 && (next_u64() % 10) < 8 {
                continue;
            }
            suite.push((format!("rand_{}", suite.len()), a, r, blc));
        }
    }
    assert!(suite.len() >= 400, "Generated too few random terms: {}", suite.len());

    // Verify ALL 5 accelerated configurations against ground truth!
    let test_configs: Vec<(&str, EngineConfig, RootDemand, bool)> = vec![
        ("StrictOpt_L01", EngineConfig::strict_opt(), RootDemand::None, false),
        ("Default_Dyn16_L01", EngineConfig::default(), RootDemand::None, false),
        (
            "Default_Dyn64_L1",
            EngineConfig {
                enable_orig_fast_start: false,
                max_dyn_clone: 64,
                ..EngineConfig::default()
            },
            RootDemand::None,
            false,
        ),
        (
            "DemandPrio_StrictOpt",
            EngineConfig {
                schedule: Schedule::DemandPrio,
                ..EngineConfig::strict_opt()
            },
            RootDemand::Nfrc,
            false,
        ),
        (
            "SafeEta_DemandWalk_Default",
            EngineConfig {
                enable_safe_eta: true,
                enable_orig_fast_start: false,
                ..EngineConfig::default()
            },
            RootDemand::None,
            true,
        ),
    ];

    for (cname, cfg, rd, is_eta) in test_configs {
        for (tname, a, r, exp_blc) in &suite {
            let (st, rb) = reduce_term(a, *r, Placement::AllLapp, rd, cfg.clone(), 80_000, None, true)
                .unwrap_or_else(|e| panic!("Config {} crashed on {}: {}", cname, tname, e));
            assert!(st.halted, "Config {} failed to halt on {}", cname, tname);
            assert_eq!(
                st.safe_cancel_violations, 0,
                "safe_cancel_violation in {} on {}",
                cname, tname
            );
            let (ra, rr) = rb.unwrap();
            let got_blc = ra.to_blc(rr);
            if is_eta {
                assert!(
                    ra.is_beta_nf(rr),
                    "Config {} produced non-beta-NF on {}",
                    cname, tname
                );
                assert!(
                    TermArena::eta_eq_blc(&got_blc, exp_blc).unwrap(),
                    "Config {} beta-eta mismatch on {}!",
                    cname, tname
                );
            } else {
                assert_eq!(
                    &got_blc, exp_blc,
                    "Config {} alpha-eq mismatch on {}!",
                    cname, tname
                );
            }
        }
    }

    assert_eq!(live_ropes_count(), 0, "Fuzzer leaked ropes!");
    assert_eq!(live_bits_count(), 0, "Fuzzer leaked bits!");
}

#[test]
fn test_k8_vs_k16_and_safe_eta_parity_and_zero_gc_leaks() {
    // 1. C2^4
    {
        let mut a = TermArena::new();
        let r = make_c2_tower(&mut a, 4);
        let (st8, rb8) = reduce_term(
            &a,
            r,
            Placement::AllApp,
            RootDemand::Nfrc,
            EngineConfig::torture_baseline(8, false, true, Schedule::Fifo),
            200_000,
            None,
            true,
        )
        .unwrap();
        let (st16, rb16) = reduce_term(
            &a,
            r,
            Placement::AllApp,
            RootDemand::Nfrc,
            EngineConfig::torture_baseline(16, false, false, Schedule::Fifo),
            200_000,
            None,
            true,
        )
        .unwrap();
        assert!(st8.halted && st16.halted);
        assert_eq!(st8.u_commits, st16.u_commits);
        let (a8, r8) = rb8.unwrap();
        let (a16, r16) = rb16.unwrap();
        assert_eq!(a8.to_blc(r8), a16.to_blc(r16));
    }

    // 2. evo_cubic_chain(16): Base vs +Safe-eta -> exact beta-eta-NF parity!
    {
        let mut a = TermArena::new();
        let r = make_evo_cubic_chain(&mut a, 16, true);
        let (st_base, rb_base) = reduce_term(
            &a,
            r,
            Placement::AllApp,
            RootDemand::Nfrc,
            EngineConfig::torture_baseline(8, false, false, Schedule::Fifo),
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
            EngineConfig::torture_baseline(8, true, false, Schedule::Fifo),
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

    // 3. BarrA5_4WireCVP(4): Layer-0 zero-BK vs Layer-1 exact parity
    {
        let mut a = TermArena::new();
        let r = make_barrington_4wire_cvp(&mut a, 4);
        let (st0, rb0) = reduce_term(
            &a,
            r,
            Placement::AllApp,
            RootDemand::Nfrc,
            EngineConfig::torture_baseline(8, false, true, Schedule::Fifo),
            200_000,
            None,
            true,
        )
        .unwrap();
        let (st1, rb1) = reduce_term(
            &a,
            r,
            Placement::AllApp,
            RootDemand::Nfrc,
            EngineConfig::torture_baseline(8, false, false, Schedule::Fifo),
            200_000,
            None,
            true,
        )
        .unwrap();
        assert!(st0.halted && st0.layer0_completed);
        assert!(st1.halted);
        assert_eq!(st0.u_commits, st1.u_commits);
        let (a0, r0) = rb0.unwrap();
        let (a1, r1) = rb1.unwrap();
        assert_eq!(a0.to_blc(r0), a1.to_blc(r1));
    }

    // 4. Heavy killers: dist_4, unsafe_LS_btree_v1(12), evo_1034 (5k) -> K=8 vs K=16 exact lockstep
    {
        let mut a = TermArena::new();
        let d4 = make_dist_k(&mut a, 4);
        let u12 = make_unsafe_ls_btree_v1(&mut a, 12);
        let evo = make_evo_1034(&mut a);
        for &(root, steps) in &[(d4, 50_000u64), (u12, 50_000u64), (evo, 5_000u64)] {
            let (s8, _) = reduce_term(
                &a,
                root,
                Placement::AllApp,
                RootDemand::Nfrc,
                EngineConfig::torture_baseline(8, false, false, Schedule::Fifo),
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
                EngineConfig::torture_baseline(16, false, false, Schedule::Fifo),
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

    // 5. Verify rev_weak cache + zero Arc cycles after dropping everything!
    {
        let mut ops = GCSafeRopeOps::new(RopeConfig::default());
        let mut bits = LocalBitOps::new();
        let mut ev = FixedCacheRopeEval::new(8);
        let s1 = ops.mk_shift(0, 1, 0, false, false, true);
        let s2 = ops.mk_shift(1, 1, 1, false, true, true);
        let c = ops.cat(s1, s2);
        let r1 = ops.rev(&c);
        let r2 = ops.rev(&c);
        assert!(ops.rev_weak_hits >= 1);
        let _ = ev.eval_interval(&mut bits, &r1, &DyadicInterval::integer(1));
        let _ = (r1, r2, c);
    }
    assert_eq!(live_ropes_count(), 0, "Arc cycle / rope leak detected!");
    assert_eq!(live_bits_count(), 0, "BitNode leak detected!");
    let _ = HashMap::<String, u32>::new();
}

#[test]
fn test_v31_single_owner_avl_r512_rule_m_omega_and_rc2() {
    // 1. Pure Single-Owner AVL on R_512 and R_512_shared_base (O(log k) depth = 10 & 18!)
    {
        let mut ops_so = GCSafeRopeOps::new(RopeConfig {
            enable_fast: false,
            enable_neg: true,
            enable_single_owner_avl: true,
            fast_max_len: 8,
            cache_k: 8,
            enable_overflow_trie: false,
        });
        let mut ops_nb = GCSafeRopeOps::new(RopeConfig {
            enable_fast: false,
            enable_neg: true,
            enable_single_owner_avl: false,
            fast_max_len: 8,
            cache_k: 8,
            enable_overflow_trie: false,
        });
        let mut bits = LocalBitOps::new();
        let mut ev = FixedCacheRopeEval::new(8);

        // Pure linear chain R_512_left (towards_b=true pushes bits, total on all integer slots!)
        let mut c_so = Rope::Id;
        let mut c_nb = Rope::Id;
        for i in 0..512u64 {
            let s1 = ops_so.mk_shift(i + 2, 1, i + 2, false, true, true);
            c_so = ops_so.cat(c_so, s1);
            let s2 = ops_nb.mk_shift(i + 2, 1, i + 2, false, true, true);
            c_nb = ops_nb.cat(c_nb, s2);
        }
        let d_so = match &c_so {
            Rope::Node(n) => n.depth,
            _ => 0,
        };
        let d_nb = match &c_nb {
            Rope::Node(n) => n.depth,
            _ => 0,
        };
        assert_eq!(d_nb, 512);
        assert!(d_so <= 14, "Expected O(log 512) depth <= 14, got {}", d_so);
        for q in [2u64, 10, 128, 256, 513] {
            let y1 = ev.eval_interval(&mut bits, &c_so, &DyadicInterval::integer(q)).unwrap();
            let y2 = ev.eval_interval(&mut bits, &c_nb, &DyadicInterval::integer(q)).unwrap();
            assert_eq!(y1.slot, y2.slot);
            assert!(bits.eq(&y1.bits, &y2.bits));
        }

        // Shared squaring base (sq16) + 512 linear appends
        let mut sq = ops_so.mk_shift(0, 1, 0, false, true, true);
        let s1 = ops_so.mk_shift(1, 1, 1, false, true, true);
        sq = ops_so.cat(sq, s1);
        for _ in 0..15 {
            sq = ops_so.cat(sq.clone(), sq);
        }
        let sq_pin = sq.clone();
        let mut sh_so = sq;
        for i in 0..512u64 {
            let s = ops_so.mk_shift(i + 2, 1, i + 2, false, true, true);
            sh_so = ops_so.cat(sh_so, s);
        }
        let d_sh = match &sh_so {
            Rope::Node(n) => n.depth,
            _ => 0,
        };
        assert!(d_sh <= 25, "Expected O(log) shared-base depth <= 25, got {}", d_sh);
        drop(sq_pin);
    }

    // 2. Per-Origin Layer-0 Rule M on mixed EAL + higher-order `pair(BarrA5_CVP4, C2^3 I)`
    {
        let mut a = TermArena::new();
        let r = make_mixed_barr_c2(&mut a, 4, 3);
        let mut cfg_off = EngineConfig::torture_baseline(8, false, false, Schedule::Fifo);
        cfg_off.enable_orig_bypass = false;
        let (st_off, rb_off) =
            reduce_term(&a, r, Placement::AllApp, RootDemand::Nfrc, cfg_off, 200_000, None, true).unwrap();
        let mut cfg_on = EngineConfig::torture_baseline(8, false, false, Schedule::Fifo);
        cfg_on.enable_orig_bypass = true;
        let (st_on, rb_on) =
            reduce_term(&a, r, Placement::AllApp, RootDemand::Nfrc, cfg_on, 200_000, None, true).unwrap();
        assert!(st_off.halted && st_on.halted);
        assert!(st_on.dup_comm > 0, "Expected dup_comm > 0 from C2^3");
        assert!(
            st_on.orig_bypass_hits > 100,
            "Expected Rule M to bypass BarrA5 dup_ann even with dup_comm > 0, got {}",
            st_on.orig_bypass_hits
        );
        assert!(st_on.strict_ram_ops < st_off.strict_ram_ops);
        assert_eq!(
            rb_on.as_ref().unwrap().0.to_blc(rb_on.as_ref().unwrap().1),
            rb_off.as_ref().unwrap().0.to_blc(rb_off.as_ref().unwrap().1)
        );
    }

    // 3. Omega = (λx. x x)(λy. y y) over 100k steps -> O(1) live cells & 0 leaks!
    {
        let mut a = TermArena::new();
        let r = make_omega(&mut a);
        let mut cfg = EngineConfig::default();
        cfg.schedule = Schedule::Fifo;
        let (st, _) = reduce_term(&a, r, Placement::AllApp, RootDemand::Nfrc, cfg, 100_000, None, false).unwrap();
        assert!(!st.halted);
        assert_eq!(st.u_commits, 100_000);
        assert!(
            st.live_cells_end <= 16,
            "Expected O(1) live cells on Omega 100k, got {}",
            st.live_cells_end
        );
    }

    // 4. Track 3 RC2^k_NOT_C2g (k = 16) -> halts with 0 errors and 0 leaks!
    {
        let mut a = TermArena::new();
        let r = make_rc2_not_c2g(&mut a, 16);
        let cfg = EngineConfig::torture_baseline(8, false, false, Schedule::Fifo);
        let (st, rb) = reduce_term(&a, r, Placement::AllApp, RootDemand::Nfrc, cfg, 100_000, None, true).unwrap();
        assert!(st.halted, "RC2^16_NOT_C2g did not halt");
        assert!(rb.is_some());
    }

    assert_eq!(live_ropes_count(), 0, "v3.1 test leaked ropes!");
    assert_eq!(live_bits_count(), 0, "v3.1 test leaked bits!");
}
