//! Comprehensive Unit, Differential, 10-Schedule + 1T/2T/4T Multi-Core Confluence,
//! Exact Readback, Leak Audit, and `Omega(100k)` Strict O(1) Space Verification Suite
//! for `in4in_fused_rs` — Candidate 101 (`s8s10-cdd101`).

use std::fs;

use in4in_fused_rs::benchmarks::{
    make_comm4_sq, make_dist_k, make_evo_1034, make_multiquery, make_omega, make_omega_era,
    make_rc2_not_c2g, make_sq_alt_f0f1, make_unsafe_ls_btree,
};
use in4in_fused_rs::bits::{BitCtx, BitRef, Pass};
use in4in_fused_rs::layer0::{IN4INMachine, Schedule1T};
use in4in_fused_rs::layer1::{EraQueue, L1Config, L1Net1T, SharedL1Store};
use in4in_fused_rs::num256::{Rng64, U256};
use in4in_fused_rs::term::{parse_test_file, TermArena, TermId};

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
    (blc, u, ann, comm, audit.max_live_memo_cells)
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
        let exp = U256::from_u64(1u64 << 60);
        let uv_pow = bc.mk_bit_repeat(Pass::Move(uv), exp);
        let vu_pow = bc.mk_bit_repeat(Pass::Move(vu), exp);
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
    let eq = l1
        .ctx()
        .bits()
        .transport_range_sync(&lhs, U256::ZERO, &rhs, U256::ZERO, lhs.length());
    let eq_steps = l1.stats.l1_steps - steps_before;
    assert!(eq, "(uv)^(2^60) u == u (vu)^(2^60) must hold");
    assert!(eq_steps <= 64, "Conjugate power equality took too many steps: {}", eq_steps);

    let steps_f0 = l1.stats.l1_steps;
    let neq = l1
        .ctx()
        .bits()
        .transport_range_sync(&lhs, U256::ZERO, &rhs_flip, U256::ZERO, lhs.length());
    let flip_steps = l1.stats.l1_steps - steps_f0;
    assert!(!neq, "1-bit flip must be rejected");
    assert!(flip_steps <= 4, "1-bit flip took too many steps: {}", flip_steps);

    let lcp_eq = l1
        .ctx()
        .bits()
        .transport_lcp_sync(&lhs, U256::ZERO, &rhs, U256::ZERO, lhs.length());
    assert_eq!(lcp_eq, lhs.length());
    let lcp_flip = l1
        .ctx()
        .bits()
        .transport_lcp_sync(&lhs, U256::ZERO, &rhs_flip, U256::ZERO, lhs.length());
    assert_eq!(lcp_flip, U256::ZERO);

    l1.era.push_bit_era(lhs);
    l1.era.push_bit_era(rhs);
    l1.era.push_bit_era(rhs_flip);
    l1.drain_era();
    store.teardown_constants(&mut l1.stats, &mut l1.era);
    assert_eq!(
        store.counters.bit_allocated.load(std::sync::atomic::Ordering::Relaxed),
        store.counters.bit_reclaimed.load(std::sync::atomic::Ordering::Relaxed)
    );
    assert_eq!(store.counters.live_bits.load(std::sync::atomic::Ordering::Relaxed), 0);
    assert_eq!(store.bit_dir.total_entries(), 0);
}

#[test]
fn test_randomized_transport_lcp_and_cursor_queries() {
    let store = SharedL1Store::new(L1Config::default());
    let mut l1 = L1Net1T::new(store.clone());
    let mut rng = Rng64::new(0x1234_5678_9abc_def0);

    fn gen_tree(l1: &mut L1Net1T, rng: &mut Rng64, depth: usize) -> (BitRef, String) {
        if depth == 0 || rng.gen_range(4) == 0 {
            let len = rng.gen_range(12) + 1;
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
                .mk_bit_repeat(Pass::Move(base), U256::from_u64(cnt as u64));
            return (rep, bs.repeat(cnt));
        }
        let (a, sa) = gen_tree(l1, rng, depth - 1);
        let (b, sb) = gen_tree(l1, rng, depth - 1);
        let c = l1.ctx().bits().bit_cat(Pass::Move(a), Pass::Move(b));
        (c, format!("{}{}", sa, sb))
    }

    for _ in 0..200 {
        let (a, sa) = gen_tree(&mut l1, &mut rng, 3);
        let (b, sb) = gen_tree(&mut l1, &mut rng, 3);
        assert_eq!(BitCtx::<EraQueue>::bit_to_str(&a, 100_000).unwrap(), sa);
        assert_eq!(BitCtx::<EraQueue>::bit_to_str(&b, 100_000).unwrap(), sb);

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

        let got_lcp = l1.ctx().bits().transport_lcp_sync(
            &a,
            U256::from_u64(oa as u64),
            &b,
            U256::from_u64(ob as u64),
            U256::from_u64(lim as u64),
        );
        assert_eq!(got_lcp, U256::from_u64(exp_lcp as u64));

        let got_eq = l1.ctx().bits().transport_range_sync(
            &a,
            U256::from_u64(oa as u64),
            &b,
            U256::from_u64(ob as u64),
            U256::from_u64(lim as u64),
        );
        assert_eq!(got_eq, exp_lcp == lim);

        let exp_lz = sa_sub.iter().take_while(|&&c| c == b'0').count();
        let got_lz = l1.ctx().bits().bit_lead_zeros_at(
            &a,
            U256::from_u64(oa as u64),
            U256::from_u64(lim as u64),
        );
        assert_eq!(got_lz, U256::from_u64(exp_lz as u64));

        let exp_lo = sa_sub.iter().take_while(|&&c| c == b'1').count();
        let got_lo = l1.ctx().bits().bit_lead_ones_at(
            &a,
            U256::from_u64(oa as u64),
            U256::from_u64(lim as u64),
        );
        assert_eq!(got_lo, U256::from_u64(exp_lo as u64));

        let end_p = rng.gen_range(la + 1);
        let exp_tz = sa.as_bytes()[..end_p]
            .iter()
            .rev()
            .take_while(|&&c| c == b'0')
            .count();
        let got_tz = l1
            .ctx()
            .bits()
            .bit_trail_zeros_at(&a, U256::from_u64(end_p as u64));
        assert_eq!(got_tz, U256::from_u64(exp_tz as u64));

        l1.era.push_bit_era(a);
        l1.era.push_bit_era(b);
        l1.drain_era();
    }

    store.teardown_constants(&mut l1.stats, &mut l1.era);
    assert_eq!(store.counters.live_bits.load(std::sync::atomic::Ordering::Relaxed), 0);
    assert_eq!(store.counters.live_ropes.load(std::sync::atomic::Ordering::Relaxed), 0);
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

    // Also test non-terminating evo_1034 (5k commits) across 1T, 2T, 4T for 0 certs & 0 leaks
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

    // 1. Explicit 1T first-order agent schedule (exact O(1) L0, O(1) L1, <= 24 MemoCells!)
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
}
