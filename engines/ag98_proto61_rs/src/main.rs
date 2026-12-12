//! CLI driver & benchmark harness for `s8s10_bk_rs_v31` (Sprint 19D — AG98 v3.1 Convergence).

use std::env;
use std::fs;
use std::mem::size_of;
use std::path::Path;
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

use s8s10_bk_rs_v31::benchmarks::{
    make_barrington_4wire_cvp, make_c2_tower, make_dist_k, make_evo_1034, make_evo_cubic_chain,
    make_g_l, make_ls_btree, make_mixed_barr_c2, make_omega, make_rc2_not_c2g,
    make_unsafe_ls_btree_v1,
};
use s8s10_bk_rs_v31::bits::{live_bits_count, BitNode, BitSlp, DyadicInterval, LocalBitOps};
use s8s10_bk_rs_v31::layer0::{Layer0Cell, Placement, PortId, RootDemand, Schedule};
use s8s10_bk_rs_v31::layer1::{reduce_term, EngineConfig, Proto61Cell, RunStats};
use s8s10_bk_rs_v31::rope::{
    live_ropes_count, CacheSlot, CatCache16, CatCache8, FixedCacheRopeEval, GCSafeRope,
    GCSafeRopeOps, InlineShift, Rope, RopeConfig, ShiftOp,
};
use s8s10_bk_rs_v31::term::{parse_test_file, towerify_blc, TermArena, TestCase};

#[derive(Clone, Debug)]
struct SuiteSummary {
    name: String,
    total: usize,
    passed_alpha: usize,
    passed_beta_eta: usize,
    timeouts: usize,
    failed: usize,
    errors: usize,
    layer0_completed: usize,
    layer0_fallback: usize,
    total_wall_ms: f64,
    median_us: f64,
    p99_us: f64,
    max_ms: f64,
    total_commits: u64,
    total_box_dups: u64,
    total_dyn_clones: u64,
    total_solo: u64,
    ns_per_commit: f64,
    slowest: Vec<(usize, String, f64, u64, String)>,
    failures: Vec<(usize, String, String)>,
}

fn run_blc_suite(
    name: &str,
    cases: &[TestCase],
    uni_blc: Option<&str>,
    tower_height: usize,
    timeout_s: f64,
    cfg: &EngineConfig,
    num_threads: usize,
) -> SuiteSummary {
    let t_all = Instant::now();
    let n = cases.len();
    let shared_cases = Arc::new(cases.to_vec());
    let shared_uni = uni_blc.map(|s| Arc::new(s.to_string()));
    let next_idx = Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let done_cnt = Arc::new(std::sync::atomic::AtomicUsize::new(0));

    struct OneRes {
        idx: usize,
        label: String,
        elapsed_us: f64,
        commits: u64,
        box_dups: u64,
        dyn_clones: u64,
        solo: u64,
        l0_done: bool,
        l0_fb: bool,
        outcome: u8, // 0=alpha, 1=eta, 2=timeout, 3=fail, 4=err
        status: String,
        fail_msg: Option<String>,
    }

    let workers = num_threads.max(1);
    let mut handles = Vec::with_capacity(workers);
    for _ in 0..workers {
        let cases_c = Arc::clone(&shared_cases);
        let uni_c = shared_uni.clone();
        let idx_c = Arc::clone(&next_idx);
        let done_c = Arc::clone(&done_cnt);
        let cfg_c = cfg.clone();
        let name_c = name.to_string();
        handles.push(thread::spawn(move || -> Vec<OneRes> {
            let mut local = Vec::new();
            loop {
                let idx = idx_c.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if idx >= cases_c.len() {
                    break;
                }
                let tc = &cases_c[idx];
                let t_one = Instant::now();
                let dl = t_one + Duration::from_secs_f64(timeout_s);
                let src_owned;
                let src: &str = if tower_height > 0 {
                    src_owned = towerify_blc(&tc.source, uni_c.as_ref().unwrap(), tower_height);
                    &src_owned
                } else {
                    &tc.source
                };

                let parsed = TermArena::parse_blc(src);
                let (arena, root) = match parsed {
                    Ok(v) => v,
                    Err(e) => {
                        local.push(OneRes {
                            idx: idx + 1,
                            label: tc.label.clone(),
                            elapsed_us: t_one.elapsed().as_secs_f64() * 1e6,
                            commits: 0,
                            box_dups: 0,
                            dyn_clones: 0,
                            solo: 0,
                            l0_done: false,
                            l0_fb: false,
                            outcome: 4,
                            status: "ERR".into(),
                            fail_msg: Some(format!("parse_blc: {}", e)),
                        });
                        continue;
                    }
                };

                let rd = if cfg_c.schedule == Schedule::DemandWalk {
                    RootDemand::None
                } else {
                    RootDemand::Nfrc
                };
                let res = reduce_term(
                    &arena,
                    root,
                    Placement::AllLapp,
                    rd,
                    cfg_c.clone(),
                    u64::MAX,
                    Some(dl),
                    true,
                );
                let elapsed_us = t_one.elapsed().as_secs_f64() * 1e6;
                let finished = done_c.fetch_add(1, std::sync::atomic::Ordering::Relaxed) + 1;
                if finished % 200 == 0 || finished == cases_c.len() {
                    eprintln!(
                        "  [{}] done {}/{} (wall={:.1}s)",
                        name_c,
                        finished,
                        cases_c.len(),
                        t_all.elapsed().as_secs_f64()
                    );
                }

                match res {
                    Err(e) => {
                        local.push(OneRes {
                            idx: idx + 1,
                            label: tc.label.clone(),
                            elapsed_us,
                            commits: 0,
                            box_dups: 0,
                            dyn_clones: 0,
                            solo: 0,
                            l0_done: false,
                            l0_fb: false,
                            outcome: 4,
                            status: "ERR".into(),
                            fail_msg: Some(format!("engine err: {}", e)),
                        });
                    }
                    Ok((st, rb_opt)) => {
                        let (outcome, status, fail_msg) = if st.timed_out || !st.halted {
                            (2u8, "TIMEOUT".to_string(), None)
                        } else if let Some((rb_arena, rb_root)) = rb_opt {
                            let got_blc = rb_arena.to_blc(rb_root);
                            if got_blc == tc.normal {
                                (0u8, "PASS_ALPHA".to_string(), None)
                            } else if TermArena::eta_eq_blc(&got_blc, &tc.normal).unwrap_or(false) {
                                (1u8, "PASS_ETA".to_string(), None)
                            } else {
                                (
                                    3u8,
                                    "FAIL".to_string(),
                                    Some(format!(
                                        "mismatch: got len={} ({:.40}), exp len={} ({:.40})",
                                        got_blc.len(),
                                        got_blc,
                                        tc.normal.len(),
                                        tc.normal
                                    )),
                                )
                            }
                        } else {
                            (4u8, "ERR".to_string(), Some("missing readback".into()))
                        };
                        local.push(OneRes {
                            idx: idx + 1,
                            label: tc.label.clone(),
                            elapsed_us,
                            commits: st.u_commits,
                            box_dups: st.box_dups,
                            dyn_clones: st.dyn_clones,
                            solo: st.solo_shortcuts,
                            l0_done: st.layer0_completed,
                            l0_fb: st.layer0_fallback,
                            outcome,
                            status,
                            fail_msg,
                        });
                    }
                }
            }
            local
        }));
    }

    let mut passed_alpha = 0usize;
    let mut passed_beta_eta = 0usize;
    let mut timeouts = 0usize;
    let mut failed = 0usize;
    let mut errors = 0usize;
    let mut layer0_completed = 0usize;
    let mut layer0_fallback = 0usize;
    let mut total_commits = 0u64;
    let mut total_box_dups = 0u64;
    let mut total_dyn_clones = 0u64;
    let mut total_solo = 0u64;
    let mut latencies_us: Vec<f64> = Vec::with_capacity(n);
    let mut slowest: Vec<(usize, String, f64, u64, String)> = Vec::new();
    let mut failures: Vec<(usize, String, String)> = Vec::new();

    for h in handles {
        for r in h.join().unwrap() {
            latencies_us.push(r.elapsed_us);
            total_commits += r.commits;
            total_box_dups += r.box_dups;
            total_dyn_clones += r.dyn_clones;
            total_solo += r.solo;
            if r.l0_done {
                layer0_completed += 1;
            }
            if r.l0_fb {
                layer0_fallback += 1;
            }
            match r.outcome {
                0 => {
                    passed_alpha += 1;
                    passed_beta_eta += 1;
                }
                1 => {
                    passed_beta_eta += 1;
                }
                2 => timeouts += 1,
                3 => failed += 1,
                _ => errors += 1,
            }
            if let Some(msg) = r.fail_msg {
                failures.push((r.idx, r.label.clone(), msg));
            }
            slowest.push((r.idx, r.label, r.elapsed_us / 1000.0, r.commits, r.status));
        }
    }

    let total_wall_ms = t_all.elapsed().as_secs_f64() * 1000.0;
    latencies_us.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let median_us = if latencies_us.is_empty() {
        0.0
    } else {
        latencies_us[latencies_us.len() / 2]
    };
    let p99_us = if latencies_us.is_empty() {
        0.0
    } else {
        latencies_us[(latencies_us.len() * 99) / 100]
    };
    let max_ms = latencies_us.last().copied().unwrap_or(0.0) / 1000.0;
    slowest.sort_by(|a, b| b.2.partial_cmp(&a.2).unwrap());
    slowest.truncate(10);
    let sum_latency_ns: f64 = latencies_us.iter().sum::<f64>() * 1000.0;
    let ns_per_commit = if total_commits > 0 {
        sum_latency_ns / (total_commits as f64)
    } else {
        0.0
    };

    SuiteSummary {
        name: name.to_string(),
        total: n,
        passed_alpha,
        passed_beta_eta,
        timeouts,
        failed,
        errors,
        layer0_completed,
        layer0_fallback,
        total_wall_ms,
        median_us,
        p99_us,
        max_ms,
        total_commits,
        total_box_dups,
        total_dyn_clones,
        total_solo,
        ns_per_commit,
        slowest,
        failures,
    }
}

fn print_suite_summary(s: &SuiteSummary) {
    println!("\n=== {} ({} tests) ===", s.name, s.total);
    println!(
        "  Passed (alpha-eq): {} / {} | Passed (beta-eta-eq): {} / {} | Timeout: {} | Failed: {} | Errors: {}",
        s.passed_alpha, s.total, s.passed_beta_eta, s.total, s.timeouts, s.failed, s.errors
    );
    println!(
        "  Wall: {:.2} ms | Median: {:.1} us | p99: {:.1} us | Max: {:.2} ms | Commits: {} ({:.1} ns/commit)",
        s.total_wall_ms, s.median_us, s.p99_us, s.max_ms, s.total_commits, s.ns_per_commit
    );
    let l0_pct = 100.0 * (s.layer0_completed as f64) / (s.total.max(1) as f64);
    println!(
        "  Layer-0 Zero-BK Completed: {} / {} ({:.1}%) | Layer-0->1 Fallbacks: {} | box_dups={} dyn_clones={} solo={}",
        s.layer0_completed, s.total, l0_pct, s.layer0_fallback, s.total_box_dups, s.total_dyn_clones, s.total_solo
    );
    if !s.failures.is_empty() {
        println!("  First failures:");
        for (idx, lbl, msg) in s.failures.iter().take(5) {
            println!("    #{}: [{}] {}", idx, lbl.trim(), msg);
        }
    }
    println!("  Top 10 slowest:");
    for (idx, _lbl, ms, u, st) in s.slowest.iter().take(10) {
        println!("    #{} {:>8.2} ms | u={:>8} | {}", idx, ms, u, st);
    }
}

#[derive(Clone, Debug)]
struct TortureRow {
    name: String,
    variant: String,
    cache_k: usize,
    safe_eta: bool,
    layer0_fs: bool,
    schedule: String,
    stats: RunStats,
}

fn run_torture_case(
    name: &str,
    variant: &str,
    arena: &TermArena,
    root: s8s10_bk_rs_v31::term::TermId,
    placement: Placement,
    root_demand: RootDemand,
    schedule: Schedule,
    cache_k: usize,
    safe_eta: bool,
    layer0_fs: bool,
    max_steps: u64,
) -> TortureRow {
    let cfg = EngineConfig::torture_baseline(cache_k, safe_eta, layer0_fs, schedule);
    let (st, _) = reduce_term(arena, root, placement, root_demand, cfg, max_steps, None, false)
        .unwrap_or_else(|e| panic!("Torture {} ({}) failed: {}", name, variant, e));
    let ms = (st.wall_ns as f64) / 1e6;
    let ns_per_u = (st.wall_ns as f64) / (st.u_commits.max(1) as f64);
    println!(
        "  {:<28} {:<16} K={:<2} | u={:>7} beta={:>6} dupC={:>6} eta={:>5} | {:>8.3} ms ({:>6.1} ns/u) | ropes={:>7} bits={:>7} ram={:>8} evals={:>6} calls={:>7} evict={:>6} halted={}",
        name,
        variant,
        cache_k,
        st.u_commits,
        st.beta_commits,
        st.dup_comm,
        st.eta_commits,
        ms,
        ns_per_u,
        st.total_alloc_ropes,
        st.total_alloc_bits,
        st.strict_ram_ops,
        st.a3p_evals,
        st.a3p_calls,
        st.cache_evictions,
        st.halted,
    );
    TortureRow {
        name: name.to_string(),
        variant: variant.to_string(),
        cache_k,
        safe_eta,
        layer0_fs,
        schedule: format!("{:?}", schedule),
        stats: st,
    }
}

fn run_r512_microbench() {
    println!("\n=== PURE SINGLE-OWNER AVL MICROBENCH: R_512 & R_512_shared_base ===");
    for &(shared_base, label) in &[(false, "R_512_left"), (true, "R_512_shared_base")] {
        for &(so_avl, mode) in &[(false, "NoBalance"), (true, "SingleOwnerAVL")] {
            let t0 = Instant::now();
            let mut ops = GCSafeRopeOps::new(RopeConfig {
                enable_fast: false,
                enable_neg: true,
                enable_single_owner_avl: so_avl,
                fast_max_len: 8,
                cache_k: 8,
                enable_overflow_trie: false,
            });
            let mut bits = LocalBitOps::new();
            let mut ev = FixedCacheRopeEval::new(8);
            let mut chain = if shared_base {
                let s0 = ops.mk_shift(0, 1, 0, false, true, true);
                let s1 = ops.mk_shift(1, 1, 1, false, true, true);
                let mut sq = ops.cat(s0, s1);
                for _ in 0..15 {
                    sq = ops.cat(sq.clone(), sq);
                }
                sq
            } else {
                Rope::Id
            };
            let _pin = if shared_base { Some(chain.clone()) } else { None };
            for i in 0..512u64 {
                let s = ops.mk_shift(i + 2, 1, i + 2, false, true, true);
                chain = ops.cat(chain, s);
            }
            let depth = match &chain {
                Rope::Node(n) => n.depth,
                _ => 1,
            };
            for q in 2..=513u64 {
                ev.eval_interval(&mut bits, &chain, &DyadicInterval::integer(q)).unwrap();
            }
            let ms = t0.elapsed().as_secs_f64() * 1000.0;
            println!(
                "  {:<20} {:<15} | depth={:>3} | eval_calls={:>7} | so_rots={:>4} | ms={:>7.3}",
                label, mode, depth, ev.total_calls, ops.single_owner_rotations, ms
            );
        }
    }
}

fn run_torture_suite() -> Vec<TortureRow> {
    println!("\n=== SCOREBOARD 5: SPRINT 10-19 TORTURE KILLERS (NATIVE RUST v3.1 RELEASE) ===");
    let mut rows = Vec::new();

    for &(k, name) in &[(4usize, "C2^4"), (5usize, "C2^5")] {
        let mut a = TermArena::new();
        let r = make_c2_tower(&mut a, k);
        rows.push(run_torture_case(name, "L0+L1_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 8, false, true, 500_000));
        rows.push(run_torture_case(name, "L1_K16", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 16, false, false, 500_000));
    }

    for &(k, name) in &[(8usize, "dist_8"), (12usize, "dist_12")] {
        let mut a = TermArena::new();
        let r = make_dist_k(&mut a, k);
        rows.push(run_torture_case(name, "L1_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 8, false, false, 500_000));
        rows.push(run_torture_case(name, "L1_K16", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 16, false, false, 500_000));
    }

    {
        let mut a = TermArena::new();
        let r = make_ls_btree(&mut a, 16);
        rows.push(run_torture_case("LS_btree(16)", "L1_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 8, false, false, 500_000));
        rows.push(run_torture_case("LS_btree(16)", "L1_K16", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 16, false, false, 500_000));
    }

    {
        let mut a = TermArena::new();
        let r = make_g_l(&mut a, 15);
        for &(steps, name) in &[(15_000u64, "G_15_15k"), (100_000u64, "G_15_100k")] {
            rows.push(run_torture_case(name, "L1_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::MinId, 8, false, false, steps));
            rows.push(run_torture_case(name, "L1_K16", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::MinId, 16, false, false, steps));
        }
    }

    {
        let mut a = TermArena::new();
        let r = make_evo_1034(&mut a);
        for &(steps, name) in &[(50_000u64, "evo_1034_50k"), (200_000u64, "evo_1034_200k")] {
            rows.push(run_torture_case(name, "L1_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 8, false, false, steps));
            rows.push(run_torture_case(name, "L1_K16", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 16, false, false, steps));
        }
    }

    for &(k, name) in &[(32usize, "unsafe_LS_btree_v1(32)"), (64usize, "unsafe_LS_btree_v1(64)")] {
        let mut a = TermArena::new();
        let r = make_unsafe_ls_btree_v1(&mut a, k);
        rows.push(run_torture_case(name, "Base_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 8, false, false, 500_000));
        rows.push(run_torture_case(name, "Base_K16", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 16, false, false, 500_000));
        rows.push(run_torture_case(name, "SafeEta_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 8, true, false, 500_000));
        rows.push(run_torture_case(name, "SafeEta_K16", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 16, true, false, 500_000));
    }

    for &(k, name) in &[(48usize, "evo_cubic_chain(48)"), (64usize, "evo_cubic_chain(64)")] {
        let mut a = TermArena::new();
        let r = make_evo_cubic_chain(&mut a, k, true);
        rows.push(run_torture_case(name, "Base_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 8, false, false, 500_000));
        rows.push(run_torture_case(name, "Base_K16", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 16, false, false, 500_000));
        rows.push(run_torture_case(name, "SafeEta_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 8, true, false, 500_000));
        rows.push(run_torture_case(name, "SafeEta_K16", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 16, true, false, 500_000));
    }

    for &(d, name) in &[(6usize, "BarrA5_4WireCVP(6)"), (10usize, "BarrA5_4WireCVP(10)")] {
        let mut a = TermArena::new();
        let r = make_barrington_4wire_cvp(&mut a, d);
        rows.push(run_torture_case(name, "Layer0_ZeroBK", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 8, false, true, 1_000_000));
        rows.push(run_torture_case(name, "Layer1_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 8, false, false, 1_000_000));
    }

    // Per-Origin Rule M hybrid EAL + Higher-Order benchmark: pair(BarrA5_CVP6, C2^4 I)
    {
        let mut a = TermArena::new();
        let r = make_mixed_barr_c2(&mut a, 6, 4);
        let mut cfg_off = EngineConfig::torture_baseline(8, false, false, Schedule::Fifo);
        cfg_off.enable_orig_bypass = false;
        let (st_off, _) = reduce_term(&a, r, Placement::AllApp, RootDemand::Nfrc, cfg_off, 500_000, None, false).unwrap();
        let mut cfg_on = EngineConfig::torture_baseline(8, false, false, Schedule::Fifo);
        cfg_on.enable_orig_bypass = true;
        let (st_on, _) = reduce_term(&a, r, Placement::AllApp, RootDemand::Nfrc, cfg_on, 500_000, None, false).unwrap();
        println!(
            "  {:<28} {:<16} K=8  | u={:>7} dupC={:>6} bypass={:>5} | {:>8.3} ms | ram={:>8} (vs off ram={} {:.1}%)",
            "pair(BarrA5_6,C2^4_I)",
            "RuleM_PerOrig",
            st_on.u_commits,
            st_on.dup_comm,
            st_on.orig_bypass_hits,
            (st_on.wall_ns as f64) / 1e6,
            st_on.strict_ram_ops,
            st_off.strict_ram_ops,
            100.0 * (1.0 - (st_on.strict_ram_ops as f64) / (st_off.strict_ram_ops.max(1) as f64)),
        );
        rows.push(TortureRow {
            name: "pair(BarrA5_6,C2^4_I)".into(),
            variant: "RuleM_BypassOff".into(),
            cache_k: 8,
            safe_eta: false,
            layer0_fs: false,
            schedule: "Fifo".into(),
            stats: st_off,
        });
        rows.push(TortureRow {
            name: "pair(BarrA5_6,C2^4_I)".into(),
            variant: "RuleM_PerOrig".into(),
            cache_k: 8,
            safe_eta: false,
            layer0_fs: false,
            schedule: "Fifo".into(),
            stats: st_on,
        });
    }

    // Track 3: RC2^k_NOT_C2g (linear-u 2^{\Theta(u)} coordinate bomb)
    for &(k, name) in &[
        (16usize, "RC2^16_NOT_C2g"),
        (32usize, "RC2^32_NOT_C2g"),
        (40usize, "RC2^40_NOT_C2g"),
    ] {
        let mut a = TermArena::new();
        let r = make_rc2_not_c2g(&mut a, k);
        rows.push(run_torture_case(name, "L1_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 8, false, false, 100_000));
    }

    // Track 2 / Delta-Nets: Omega = (λx. x x)(λy. y y) over 100k steps (O(1) memory verification!)
    {
        let mut a = TermArena::new();
        let r = make_omega(&mut a);
        rows.push(run_torture_case("Omega_100k", "L1_Base_Fifo", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 8, false, false, 100_000));
        let mut cfg_acc = EngineConfig::default();
        cfg_acc.schedule = Schedule::Fifo;
        let (st_acc, _) = reduce_term(&a, r, Placement::AllApp, RootDemand::Nfrc, cfg_acc, 100_000, None, false).unwrap();
        println!(
            "  {:<28} {:<16} K=8  | u={:>7} beta={:>6} dupC={:>6} live_cells={:>3} | {:>8.3} ms ({:>5.1} ns/u) | ropes={:>7} bits={:>7} l0={}",
            "Omega_100k",
            "Default_Boxed",
            st_acc.u_commits,
            st_acc.beta_commits,
            st_acc.dup_comm,
            st_acc.live_cells_end,
            (st_acc.wall_ns as f64) / 1e6,
            (st_acc.wall_ns as f64) / (st_acc.u_commits.max(1) as f64),
            st_acc.total_alloc_ropes,
            st_acc.total_alloc_bits,
            st_acc.layer0_completed,
        );
        rows.push(TortureRow {
            name: "Omega_100k".into(),
            variant: "Default_Boxed".into(),
            cache_k: 8,
            safe_eta: false,
            layer0_fs: true,
            schedule: "Fifo".into(),
            stats: st_acc,
        });
    }

    run_r512_microbench();

    rows
}

#[derive(Clone, Debug)]
struct MultiCoreRow {
    threads: usize,
    workload: String,
    wall_ms: f64,
    speedup: f64,
    total_commits: u64,
    m_commits_per_sec: f64,
}

fn run_multicore_smoke(tests_cases: &[TestCase], cfg: &EngineConfig) -> Vec<MultiCoreRow> {
    println!("\n=== MULTI-CORE SCALING BENCHMARK (1, 2, 4, 8 THREADS, ZERO GLOBAL LOCKS) ===");
    let mut rows = Vec::new();

    let shared_cases = Arc::new(tests_cases.to_vec());
    let mut base_ms_a = 0.0f64;
    for &nt in &[1usize, 2, 4, 8] {
        let t0 = Instant::now();
        let reps = 4usize;
        let total_jobs = shared_cases.len() * reps;
        let next_idx = Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let mut handles = Vec::with_capacity(nt);
        for _ in 0..nt {
            let cases_c = Arc::clone(&shared_cases);
            let idx_c = Arc::clone(&next_idx);
            let cfg_c = cfg.clone();
            handles.push(thread::spawn(move || -> u64 {
                let mut local_u = 0u64;
                let n = cases_c.len();
                loop {
                    let j = idx_c.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if j >= total_jobs {
                        break;
                    }
                    let tc = &cases_c[j % n];
                    if let Ok((arena, root)) = TermArena::parse_blc(&tc.source) {
                        if let Ok((st, _)) = reduce_term(
                            &arena,
                            root,
                            Placement::AllLapp,
                            if cfg_c.schedule == Schedule::DemandWalk {
                                RootDemand::None
                            } else {
                                RootDemand::Nfrc
                            },
                            cfg_c.clone(),
                            u64::MAX,
                            Some(Instant::now() + Duration::from_secs(5)),
                            true,
                        ) {
                            local_u += st.u_commits;
                        }
                    }
                }
                local_u
            }));
        }
        let mut total_u = 0u64;
        for h in handles {
            total_u += h.join().unwrap();
        }
        let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
        if nt == 1 {
            base_ms_a = wall_ms;
        }
        let speedup = base_ms_a / wall_ms.max(1e-9);
        let mcps = (total_u as f64) / (wall_ms * 1000.0);
        println!(
            "  tests_x4 ({:>2} threads): {:>8.2} ms | speedup={:>5.2}x | commits={:>9} ({:>6.2} M commits/s)",
            nt, wall_ms, speedup, total_u, mcps
        );
        rows.push(MultiCoreRow {
            threads: nt,
            workload: "strong_tests_4x_batch".into(),
            wall_ms,
            speedup,
            total_commits: total_u,
            m_commits_per_sec: mcps,
        });
    }

    let mut base_ms_b = 0.0f64;
    for &nt in &[1usize, 2, 4, 8] {
        let t0 = Instant::now();
        let total_jobs = 8usize;
        let next_idx = Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let mut handles = Vec::with_capacity(nt);
        for _ in 0..nt {
            let idx_c = Arc::clone(&next_idx);
            handles.push(thread::spawn(move || -> u64 {
                let mut local_u = 0u64;
                loop {
                    let j = idx_c.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if j >= total_jobs {
                        break;
                    }
                    let mut a = TermArena::new();
                    let r = make_evo_1034(&mut a);
                    let cfg_c = EngineConfig::torture_baseline(8, false, false, Schedule::Fifo);
                    let (st, _) = reduce_term(
                        &a,
                        r,
                        Placement::AllApp,
                        RootDemand::Nfrc,
                        cfg_c,
                        50_000,
                        None,
                        false,
                    )
                    .unwrap();
                    local_u += st.u_commits;
                }
                local_u
            }));
        }
        let mut total_u = 0u64;
        for h in handles {
            total_u += h.join().unwrap();
        }
        let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
        if nt == 1 {
            base_ms_b = wall_ms;
        }
        let speedup = base_ms_b / wall_ms.max(1e-9);
        let mcps = (total_u as f64) / (wall_ms * 1000.0);
        println!(
            "  evo1034_8x ({:>2} threads): {:>8.2} ms | speedup={:>5.2}x | commits={:>9} ({:>6.2} M commits/s)",
            nt, wall_ms, speedup, total_u, mcps
        );
        rows.push(MultiCoreRow {
            threads: nt,
            workload: "evo_1034_50k_x8_layer1".into(),
            wall_ms,
            speedup,
            total_commits: total_u,
            m_commits_per_sec: mcps,
        });
    }
    rows
}

fn print_memory_layout_and_gc_audit() -> (isize, isize) {
    println!("=== MEMORY LAYOUT & ZERO-CYCLE GC AUDIT ===");
    println!("  size_of::<PortId>()         = {} bytes", size_of::<PortId>());
    println!("  size_of::<BitSlp>()         = {} bytes", size_of::<BitSlp>());
    println!("  size_of::<DyadicInterval>() = {} bytes", size_of::<DyadicInterval>());
    println!("  size_of::<Layer0Cell>()     = {} bytes", size_of::<Layer0Cell>());
    println!("  size_of::<InlineShift>()    = {} bytes", size_of::<InlineShift>());
    println!("  size_of::<Rope>()           = {} bytes", size_of::<Rope>());
    println!("  size_of::<Proto61Cell>()    = {} bytes", size_of::<Proto61Cell>());
    println!("  size_of::<BitNode>()        = {} bytes", size_of::<BitNode>());
    println!("  size_of::<ShiftOp>()        = {} bytes", size_of::<ShiftOp>());
    println!("  size_of::<GCSafeRope>()     = {} bytes", size_of::<GCSafeRope>());
    println!("  size_of::<CacheSlot>()      = {} bytes", size_of::<CacheSlot>());
    println!("  size_of::<CatCache8>()      = {} bytes", size_of::<CatCache8>());
    println!("  size_of::<CatCache16>()     = {} bytes", size_of::<CatCache16>());

    {
        let mut a = TermArena::new();
        let r = make_evo_1034(&mut a);
        let cfg = EngineConfig::torture_baseline(8, false, false, Schedule::Fifo);
        let (st, _) = reduce_term(&a, r, Placement::AllApp, RootDemand::Nfrc, cfg, 50_000, None, false).unwrap();
        println!(
            "  GC stress (evo_1034 50k): allocated {} ropes, {} bits, {} rev_weak_hits, {} mirror_cancels",
            st.total_alloc_ropes, st.total_alloc_bits, st.rev_weak_hits, st.mirror_cancels
        );
    }
    let lr = live_ropes_count();
    let lb = live_bits_count();
    println!("  After drop: live_ropes = {} (expected 0), live_bits = {} (expected 0)", lr, lb);
    assert_eq!(lr, 0, "MEMORY LEAK / ARC CYCLE DETECTED: live_ropes != 0");
    assert_eq!(lb, 0, "MEMORY LEAK DETECTED: live_bits != 0");
    (lr, lb)
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 8);
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

fn suite_to_json(s: &SuiteSummary) -> String {
    let mut slowest_j = String::from("[");
    for (i, (idx, lbl, ms, u, st)) in s.slowest.iter().enumerate() {
        if i > 0 {
            slowest_j.push(',');
        }
        slowest_j.push_str(&format!(
            "{{\"idx\":{},\"label\":\"{}\",\"ms\":{:.3},\"u_commits\":{},\"status\":\"{}\"}}",
            idx,
            json_escape(lbl),
            ms,
            u,
            st
        ));
    }
    slowest_j.push(']');

    let mut fail_j = String::from("[");
    for (i, (idx, lbl, msg)) in s.failures.iter().take(20).enumerate() {
        if i > 0 {
            fail_j.push(',');
        }
        fail_j.push_str(&format!(
            "{{\"idx\":{},\"label\":\"{}\",\"reason\":\"{}\"}}",
            idx,
            json_escape(lbl),
            json_escape(msg)
        ));
    }
    fail_j.push(']');

    format!(
        "{{\"name\":\"{}\",\"total\":{},\"passed_alpha\":{},\"passed_beta_eta\":{},\"timeouts\":{},\"failed\":{},\"errors\":{},\"layer0_completed\":{},\"layer0_fallback\":{},\"layer0_pct\":{:.2},\"total_wall_ms\":{:.3},\"median_us\":{:.2},\"p99_us\":{:.2},\"max_ms\":{:.3},\"total_commits\":{},\"total_box_dups\":{},\"total_dyn_clones\":{},\"total_solo\":{},\"ns_per_commit\":{:.2},\"slowest\":{},\"failures\":{}}}",
        json_escape(&s.name),
        s.total,
        s.passed_alpha,
        s.passed_beta_eta,
        s.timeouts,
        s.failed,
        s.errors,
        s.layer0_completed,
        s.layer0_fallback,
        100.0 * (s.layer0_completed as f64) / (s.total.max(1) as f64),
        s.total_wall_ms,
        s.median_us,
        s.p99_us,
        s.max_ms,
        s.total_commits,
        s.total_box_dups,
        s.total_dyn_clones,
        s.total_solo,
        s.ns_per_commit,
        slowest_j,
        fail_j
    )
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut suites_dir = String::new();
    let mut json_out = String::new();
    let mut cache_k = 8usize;
    let mut overflow_trie = false;
    let mut safe_eta = false;
    let mut eager_era = true;
    let mut solo = true;
    let mut dead_app = true;
    let mut closed_lam = true;
    let mut closed_box = true;
    let mut closed_nf_only = false;
    let mut max_dyn_clone = 16usize;
    let mut hybrid_escape = true;
    let mut run_all = false;
    let mut run_mem = false;
    let mut run_tests = false;
    let mut run_eal = false;
    let mut run_tower = false;
    let mut run_tower2 = false;
    let mut tower_height = 1usize;
    let mut limit_cases: Option<usize> = None;
    let mut run_torture = false;
    let mut run_mc = false;
    let mut inspect_idx: Option<usize> = None;
    let mut suite_threads = 1usize;
    let mut timeout_s = 5.0f64;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--suites-dir" => {
                i += 1;
                suites_dir = args[i].clone();
            }
            "--json-out" => {
                i += 1;
                json_out = args[i].clone();
            }
            "--cache-k" => {
                i += 1;
                cache_k = args[i].parse().unwrap();
            }
            "--overflow-trie" => overflow_trie = true,
            "--timeout" => {
                i += 1;
                timeout_s = args[i].parse().unwrap();
            }
            "--threads" => {
                i += 1;
                suite_threads = args[i].parse().unwrap();
            }
            "--strict-opt" => {
                closed_box = true;
                closed_nf_only = true;
                max_dyn_clone = 0;
            }
            "--no-closed-box" => {
                closed_box = false;
                max_dyn_clone = 0;
            }
            "--dyn-clone" => {
                i += 1;
                max_dyn_clone = args[i].parse().unwrap();
            }
            "--safe-eta" => safe_eta = true,
            "--closed-lam" => closed_lam = true,
            "--no-closed-lam" => closed_lam = false,
            "--eager-era" => eager_era = true,
            "--no-eager-era" => eager_era = false,
            "--no-solo" => solo = false,
            "--no-dead-app" => dead_app = false,
            "--hybrid-escape" => hybrid_escape = true,
            "--no-hybrid-escape" => hybrid_escape = false,
            "--mem-layout" => run_mem = true,
            "--tests" => run_tests = true,
            "--tests-eal" => run_eal = true,
            "--tower" => run_tower = true,
            "--tower2" => run_tower2 = true,
            "--tower-height" => {
                i += 1;
                tower_height = args[i].parse().unwrap();
            }
            "--limit" => {
                i += 1;
                limit_cases = Some(args[i].parse().unwrap());
            }
            "--torture" => run_torture = true,
            "--multicore" => run_mc = true,
            "--inspect" => {
                i += 1;
                inspect_idx = Some(args[i].parse().unwrap());
            }
            "--all" => run_all = true,
            other => {
                eprintln!("Unknown arg: {}", other);
                std::process::exit(1);
            }
        }
        i += 1;
    }

    if run_all {
        run_mem = true;
        run_tests = true;
        run_eal = true;
        run_tower = true;
        run_tower2 = true;
        run_torture = true;
        run_mc = true;
    }

    let cfg = EngineConfig {
        rope: RopeConfig {
            enable_fast: true,
            enable_neg: true,
            enable_single_owner_avl: true,
            fast_max_len: 8,
            cache_k,
            enable_overflow_trie: overflow_trie,
        },
        enable_orig_fast_start: true,
        enable_orig_bypass: true,
        enable_safe_eta: safe_eta,
        mirrored_eta: true,
        enable_eager_era: eager_era,
        enable_solo: solo,
        enable_dead_app: dead_app,
        enable_closed_lam: closed_lam,
        enable_closed_box: closed_box,
        closed_nf_only,
        max_dyn_clone,
        enable_hybrid_escape: hybrid_escape,
        schedule: Schedule::DemandWalk,
    };

    let mode_tag = if !closed_box {
        "NoClosedBox"
    } else if closed_nf_only {
        "StrictOpt(ClosedNFBox+Solo)"
    } else {
        "Default(ClosedBox+DynClone+Solo)"
    };

    let (lr, lb) = if run_mem {
        print_memory_layout_and_gc_audit()
    } else {
        (0, 0)
    };

    let tests_cases = if run_tests || run_tower || run_tower2 || run_mc || inspect_idx.is_some() {
        let p = Path::new(&suites_dir).join("tests");
        let txt = fs::read_to_string(&p)
            .unwrap_or_else(|e| panic!("Failed reading {}: {}", p.display(), e));
        parse_test_file(&txt).unwrap()
    } else {
        Vec::new()
    };

    if let Some(one_based) = inspect_idx {
        let tc = &tests_cases[one_based - 1];
        let src_owned;
        let src: &str = if run_tower || run_tower2 {
            let p = Path::new(&suites_dir).join("uni.blc");
            let uni = fs::read_to_string(&p).unwrap().trim().to_string();
            let h = if run_tower2 { 2 } else { tower_height };
            src_owned = towerify_blc(&tc.source, &uni, h);
            &src_owned
        } else {
            &tc.source
        };
        let (arena, root) = TermArena::parse_blc(src).unwrap();
        println!("=== INSPECT #{} ({}) [src={}b] ===", one_based, mode_tag, src.len());
        for &(sname, sched, rd) in &[
            ("DemandWalk", Schedule::DemandWalk, RootDemand::None),
            ("DemandPrio", Schedule::DemandPrio, RootDemand::Nfrc),
            ("Fifo", Schedule::Fifo, RootDemand::Nfrc),
        ] {
            let mut c = cfg.clone();
            c.schedule = sched;
            c.enable_orig_fast_start = true;
            let t0 = Instant::now();
            let dl = t0 + Duration::from_secs_f64(timeout_s);
            let res = reduce_term(&arena, root, Placement::AllLapp, rd, c, u64::MAX, Some(dl), true);
            match res {
                Ok((st, rb)) => {
                    let ok = rb.map(|(a, r)| a.to_blc(r) == tc.normal).unwrap_or(false);
                    println!(
                        "  #{} {:<10} | {:>8.2} ms | u={} beta={} dupC={} bdup={} bera={} bunb={} dcl={} solo={} dapp={} evals={} ropes={} bits={} l0={} l0fb={} hyb={} halted={} to={} ok={}",
                        one_based, sname, (st.wall_ns as f64)/1e6, st.u_commits, st.beta_commits,
                        st.dup_comm, st.box_dups, st.box_eras, st.box_unboxes, st.dyn_clones, st.solo_shortcuts, st.dead_app_eras,
                        st.a3p_evals, st.total_alloc_ropes, st.total_alloc_bits, st.layer0_completed, st.layer0_fallback, st.hybrid_escaped,
                        st.halted, st.timed_out, ok
                    );
                }
                Err(e) => println!("  #{} {:<10} | ERR: {}", one_based, sname, e),
            }
        }
        assert_eq!(live_ropes_count(), 0);
        assert_eq!(live_bits_count(), 0);
        return;
    }

    let s1 = if run_tests {
        let slice = match limit_cases {
            Some(lim) => &tests_cases[..lim.min(tests_cases.len())],
            None => &tests_cases[..],
        };
        let title = format!("Scoreboard 1: strong-reduction-tests [{}]", mode_tag);
        let s = run_blc_suite(&title, slice, None, 0, timeout_s, &cfg, suite_threads);
        print_suite_summary(&s);
        Some(s)
    } else {
        None
    };

    let s2 = if run_eal {
        let p = Path::new(&suites_dir).join("tests_eal");
        let txt = fs::read_to_string(&p)
            .unwrap_or_else(|e| panic!("Failed reading {}: {}", p.display(), e));
        let eal_cases = parse_test_file(&txt).unwrap();
        let title = format!("Scoreboard 2: tests_eal (532 EAL) [{}]", mode_tag);
        let s = run_blc_suite(&title, &eal_cases, None, 0, timeout_s, &cfg, suite_threads);
        print_suite_summary(&s);
        Some(s)
    } else {
        None
    };

    let s3 = if run_tower {
        let p = Path::new(&suites_dir).join("uni.blc");
        let uni = fs::read_to_string(&p)
            .unwrap_or_else(|e| panic!("Failed reading {}: {}", p.display(), e))
            .trim()
            .to_string();
        let slice = match limit_cases {
            Some(lim) => &tests_cases[..lim.min(tests_cases.len())],
            None => &tests_cases[..],
        };
        let title = format!("Scoreboard 3: uni.blc Tower Height {} [{}]", tower_height, mode_tag);
        let s = run_blc_suite(&title, slice, Some(&uni), tower_height, timeout_s, &cfg, suite_threads);
        print_suite_summary(&s);
        Some(s)
    } else {
        None
    };

    let s3_h2 = if run_tower2 {
        let p = Path::new(&suites_dir).join("uni.blc");
        let uni = fs::read_to_string(&p)
            .unwrap_or_else(|e| panic!("Failed reading {}: {}", p.display(), e))
            .trim()
            .to_string();
        let lim = limit_cases.unwrap_or(50).min(tests_cases.len());
        let slice = &tests_cases[..lim];
        let title = format!("Scoreboard 4: uni.blc Tower Height 2 (first {}) [{}]", lim, mode_tag);
        let s = run_blc_suite(&title, slice, Some(&uni), 2, timeout_s, &cfg, suite_threads);
        print_suite_summary(&s);
        Some(s)
    } else {
        None
    };

    let s4 = if run_torture {
        run_torture_suite()
    } else {
        Vec::new()
    };

    let mc = if run_mc {
        run_multicore_smoke(&tests_cases, &cfg)
    } else {
        Vec::new()
    };

    let final_lr = live_ropes_count();
    let final_lb = live_bits_count();
    println!(
        "\n=== FINAL POST-SUITE GC CHECK ===\n  live_ropes = {} | live_bits = {}",
        final_lr, final_lb
    );
    assert_eq!(final_lr, 0, "POST-SUITE ARC LEAK: live_ropes != 0");
    assert_eq!(final_lb, 0, "POST-SUITE BIT LEAK: live_bits != 0");

    if !json_out.is_empty() {
        let mut torture_j = String::from("[");
        for (idx, r) in s4.iter().enumerate() {
            if idx > 0 {
                torture_j.push(',');
            }
            let ms = (r.stats.wall_ns as f64) / 1e6;
            let ns_per_u = (r.stats.wall_ns as f64) / (r.stats.u_commits.max(1) as f64);
            torture_j.push_str(&format!(
                "{{\"name\":\"{}\",\"variant\":\"{}\",\"cache_k\":{},\"safe_eta\":{},\"layer0_fs\":{},\"schedule\":\"{}\",\"u_commits\":{},\"beta_commits\":{},\"dup_ann\":{},\"dup_comm\":{},\"eta_commits\":{},\"eval_commits\":{},\"a3p_evals\":{},\"a3p_calls\":{},\"a3p_hits\":{},\"a3p_skips\":{},\"cache_evictions\":{},\"max_slot\":{},\"max_bit_len\":{},\"total_alloc_ropes\":{},\"total_alloc_bits\":{},\"strict_ram_ops\":{},\"halted\":{},\"layer0_completed\":{},\"wall_ms\":{:.4},\"ns_per_commit\":{:.2}}}",
                json_escape(&r.name),
                json_escape(&r.variant),
                r.cache_k,
                r.safe_eta,
                r.layer0_fs,
                r.schedule,
                r.stats.u_commits,
                r.stats.beta_commits,
                r.stats.dup_ann,
                r.stats.dup_comm,
                r.stats.eta_commits,
                r.stats.eval_commits,
                r.stats.a3p_evals,
                r.stats.a3p_calls,
                r.stats.a3p_hits,
                r.stats.a3p_skips,
                r.stats.cache_evictions,
                r.stats.max_slot,
                r.stats.max_bit_len,
                r.stats.total_alloc_ropes,
                r.stats.total_alloc_bits,
                r.stats.strict_ram_ops,
                r.stats.halted,
                r.stats.layer0_completed,
                ms,
                ns_per_u
            ));
        }
        torture_j.push(']');

        let mut mc_j = String::from("[");
        for (idx, r) in mc.iter().enumerate() {
            if idx > 0 {
                mc_j.push(',');
            }
            mc_j.push_str(&format!(
                "{{\"workload\":\"{}\",\"threads\":{},\"wall_ms\":{:.3},\"speedup\":{:.3},\"total_commits\":{},\"m_commits_per_sec\":{:.3}}}",
                r.workload, r.threads, r.wall_ms, r.speedup, r.total_commits, r.m_commits_per_sec
            ));
        }
        mc_j.push(']');

        let json = format!(
            "{{\n  \"mode\": \"{}\",\n  \"max_dyn_clone\": {},\n  \"memory_layout\": {{\n    \"PortId\": {},\n    \"BitSlp\": {},\n    \"DyadicInterval\": {},\n    \"InlineShift\": {},\n    \"Rope\": {},\n    \"Layer0Cell\": {},\n    \"Proto61Cell\": {},\n    \"BitNode\": {},\n    \"ShiftOp\": {},\n    \"GCSafeRope\": {},\n    \"CacheSlot\": {},\n    \"CatCache8\": {},\n    \"CatCache16\": {},\n    \"gc_live_ropes_after_drop\": {},\n    \"gc_live_bits_after_drop\": {},\n    \"gc_live_ropes_post_all\": {},\n    \"gc_live_bits_post_all\": {}\n  }},\n  \"scoreboard_1_tests\": {},\n  \"scoreboard_2_tests_eal\": {},\n  \"scoreboard_3_uni_tower1\": {},\n  \"scoreboard_4_uni_tower2\": {},\n  \"scoreboard_5_torture\": {},\n  \"multicore_smoke\": {}\n}}\n",
            json_escape(mode_tag),
            max_dyn_clone,
            size_of::<PortId>(),
            size_of::<BitSlp>(),
            size_of::<DyadicInterval>(),
            size_of::<InlineShift>(),
            size_of::<Rope>(),
            size_of::<Layer0Cell>(),
            size_of::<Proto61Cell>(),
            size_of::<BitNode>(),
            size_of::<ShiftOp>(),
            size_of::<GCSafeRope>(),
            size_of::<CacheSlot>(),
            size_of::<CatCache8>(),
            size_of::<CatCache16>(),
            lr,
            lb,
            final_lr,
            final_lb,
            s1.as_ref().map(suite_to_json).unwrap_or_else(|| "null".into()),
            s2.as_ref().map(suite_to_json).unwrap_or_else(|| "null".into()),
            s3.as_ref().map(suite_to_json).unwrap_or_else(|| "null".into()),
            s3_h2.as_ref().map(suite_to_json).unwrap_or_else(|| "null".into()),
            torture_j,
            mc_j
        );
        fs::write(&json_out, json).unwrap();
        println!("Wrote results JSON -> {}", json_out);
    }
}
