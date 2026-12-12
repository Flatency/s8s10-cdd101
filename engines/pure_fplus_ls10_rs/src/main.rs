//! CLI driver & benchmark harness for `ls10_bk_rs_v21` (Sprint 19D — Pure-$F^+$ LS10 v2.1 Convergence).

use std::env;
use std::fs;
use std::mem::size_of;
use std::path::Path;
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

use ls10_bk_rs_v21::benchmarks::{
    make_barrington_4wire_cvp, make_c2_tower, make_dist_k, make_evo_1034, make_evo_cubic_chain,
    make_g_l, make_lm_b, make_ls_btree, make_mixed_barr_c2, make_omega, make_rc2_not_c2g,
    make_unsafe_ls_btree_v1,
};
use ls10_bk_rs_v21::bits::{live_bits_count, BitNode, BitSlp, LSDyadicPoint, LocalBitOps};
use ls10_bk_rs_v21::layer0::{AccelConfig, Layer0Cell, Placement, PortId, RootDemand, Schedule};
use ls10_bk_rs_v21::layer1::{reduce_term, EngineConfig, LS10Cell, RunStats};
use ls10_bk_rs_v21::rope::{
    live_ropes_count, BShiftOp, CacheSlot, CatCache16, CatCache8, InlineBShift, LSRope,
    LSRopeConfig, LSRopeEval, LSSafeRope, LSSafeRopeOps,
};
use ls10_bk_rs_v21::term::{parse_test_file, towerify_blc, TermArena, TestCase};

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
    total_bg_mix: u64,
    total_so_avl: u64,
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
        bg_mix: u64,
        so_avl: u64,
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
                            bg_mix: 0,
                            so_avl: 0,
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
                if finished % 100 == 0 || finished == cases_c.len() {
                    eprintln!(
                        "  [{}] done {}/{} (wall={:.2}s)",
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
                            bg_mix: 0,
                            so_avl: 0,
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
                            bg_mix: st.bg_mix_absorbs,
                            so_avl: st.single_owner_rotations,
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
    let mut total_bg_mix = 0u64;
    let mut total_so_avl = 0u64;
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
            total_bg_mix += r.bg_mix;
            total_so_avl += r.so_avl;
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
        total_bg_mix,
        total_so_avl,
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
        "  Layer-0 Zero-BK Completed: {} / {} ({:.1}%) | Layer-0->1 Fallbacks: {}",
        s.layer0_completed, s.total, l0_pct, s.layer0_fallback
    );
    println!(
        "  v2 Telemetry: box_dups={} | dyn_clones={} | solo={} | bg_mix_absorbs={} | single_owner_avl={}",
        s.total_box_dups, s.total_dyn_clones, s.total_solo, s.total_bg_mix, s.total_so_avl
    );
    if !s.failures.is_empty() {
        println!("  First failures:");
        for (idx, lbl, msg) in s.failures.iter().take(5) {
            println!("    #{}: [{}] {}", idx, lbl.trim(), msg);
        }
    }
    println!("  Top 5 slowest:");
    for (idx, _lbl, ms, u, st) in s.slowest.iter().take(5) {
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
    root: ls10_bk_rs_v21::term::TermId,
    placement: Placement,
    root_demand: RootDemand,
    schedule: Schedule,
    cache_k: usize,
    fast_max_len: usize,
    safe_eta: bool,
    layer0_fs: bool,
    accel: AccelConfig,
    enable_local_bg_absorb: bool,
    enable_single_owner_avl: bool,
    max_steps: u64,
) -> TortureRow {
    let cfg = EngineConfig {
        rope: LSRopeConfig {
            enable_fast: true,
            ungated_zero_absorb: true,
            enable_local_bg_absorb,
            enable_single_owner_avl,
            fast_max_len,
            cache_k,
            enable_overflow_trie: false,
        },
        accel,
        closed_lam_opt: true,
        enable_orig_fast_start: layer0_fs,
        enable_orig_bypass: true,
        enable_safe_eta: safe_eta,
        mirrored_eta: true,
        schedule,
    };
    let (st, _) = reduce_term(arena, root, placement, root_demand, cfg, max_steps, None, false)
        .unwrap_or_else(|e| panic!("Torture {} ({}) failed: {}", name, variant, e));
    let ms = (st.wall_ns as f64) / 1e6;
    let ns_per_u = (st.wall_ns as f64) / (st.u_commits.max(1) as f64);
    println!(
        "  {:<26} {:<16} K={:<2} | u={:>7} beta={:>6} dupC={:>6} eta={:>4} | {:>8.3} ms ({:>6.1} ns/u) | ropes={:>7} bits={:>6} bgA={:>6} soAvl={:>5} evals={:>6} halted={}",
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
        st.bg_mix_absorbs,
        st.single_owner_rotations,
        st.a3p_evals,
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
    println!("\n=== PURE SINGLE-OWNER AVL MICROBENCH (LS10 v2.1): R_512 & R_512_shared_base ===");
    for &(shared_base, label) in &[(false, "R_512_left"), (true, "R_512_shared_base")] {
        for &(so_avl, mode) in &[(false, "NoBalance"), (true, "SingleOwnerAVL")] {
            let t0 = Instant::now();
            let mut ops = LSSafeRopeOps::new(LSRopeConfig {
                enable_fast: false,
                ungated_zero_absorb: true,
                enable_local_bg_absorb: true,
                enable_single_owner_avl: so_avl,
                fast_max_len: 8,
                cache_k: 8,
                enable_overflow_trie: false,
            });
            let mut bits = LocalBitOps::new();
            let mut ev = LSRopeEval::new(8);
            let mut chain = if shared_base {
                let s0 = ops.mk_bshift(0, 1, false, true);
                let s1 = ops.mk_bshift(1, 1, true, true);
                let mut sq = ops.cat(s0, s1);
                for _ in 0..15 {
                    sq = ops.cat(sq.clone(), sq);
                }
                sq
            } else {
                LSRope::Id
            };
            let _pin = if shared_base { Some(chain.clone()) } else { None };
            for i in 0..512u64 {
                let m = (i % 4) + 1;
                let tb = (i & 1) == 0;
                let s = ops.mk_bshift(m, 1, tb, true);
                chain = ops.cat(chain, s);
            }
            let depth = match &chain {
                LSRope::Node(n) => n.depth,
                _ => 1,
            };
            for q in 0..64u64 {
                ev.eval_point(&mut bits, &chain, &LSDyadicPoint::integer(q)).unwrap();
            }
            let ms = t0.elapsed().as_secs_f64() * 1000.0;
            println!(
                "  {:<20} {:<15} | depth={:>3} | eval_calls={:>7} | so_rots={:>4} | ms={:>7.3}",
                label, mode, depth, ev.total_calls, ops.single_owner_rotations, ms
            );
        }
    }
}

fn run_torture_suite(
    fast_max_len: usize,
    accel: AccelConfig,
    enable_local_bg_absorb: bool,
    enable_single_owner_avl: bool,
) -> Vec<TortureRow> {
    println!(
        "\n=== SCOREBOARD 5: SPRINT 10-19 TORTURE KILLERS (LS10 v2.1 RELEASE, fml={}, bg={}, so_avl={}, box={}) ===",
        fast_max_len, enable_local_bg_absorb, enable_single_owner_avl, accel.enable_closed_box
    );
    let mut rows = Vec::new();

    // 1. C2^4 & C2^5
    for &(k, name) in &[(4usize, "C2^4"), (5usize, "C2^5")] {
        let mut a = TermArena::new();
        let r = make_c2_tower(&mut a, k);
        rows.push(run_torture_case(name, "L0+L1_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 8, fast_max_len, false, true, accel, enable_local_bg_absorb, enable_single_owner_avl, 500_000));
        rows.push(run_torture_case(name, "L1_K16", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 16, fast_max_len, false, false, accel, enable_local_bg_absorb, enable_single_owner_avl, 500_000));
    }

    // 2. LM_B_8
    {
        let mut a = TermArena::new();
        let r = make_lm_b(&mut a, 8);
        rows.push(run_torture_case("LM_B_8", "L1_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 8, fast_max_len, false, false, accel, enable_local_bg_absorb, enable_single_owner_avl, 500_000));
        rows.push(run_torture_case("LM_B_8", "L1_K16", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 16, fast_max_len, false, false, accel, enable_local_bg_absorb, enable_single_owner_avl, 500_000));
    }

    // 3. dist_8 & dist_12
    for &(k, name) in &[(8usize, "dist_8"), (12usize, "dist_12")] {
        let mut a = TermArena::new();
        let r = make_dist_k(&mut a, k);
        rows.push(run_torture_case(name, "L1_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 8, fast_max_len, false, false, accel, enable_local_bg_absorb, enable_single_owner_avl, 500_000));
        rows.push(run_torture_case(name, "L1_K16", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 16, fast_max_len, false, false, accel, enable_local_bg_absorb, enable_single_owner_avl, 500_000));
    }

    // 4. LS_btree(16)
    {
        let mut a = TermArena::new();
        let r = make_ls_btree(&mut a, 16);
        rows.push(run_torture_case("LS_btree(16)", "L1_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 8, fast_max_len, false, false, accel, enable_local_bg_absorb, enable_single_owner_avl, 500_000));
        rows.push(run_torture_case("LS_btree(16)", "L1_K16", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 16, fast_max_len, false, false, accel, enable_local_bg_absorb, enable_single_owner_avl, 500_000));
    }

    // 5. G_15 (15k & 100k, min_id)
    {
        let mut a = TermArena::new();
        let r = make_g_l(&mut a, 15);
        for &(steps, name) in &[(15_000u64, "G_15_15k"), (100_000u64, "G_15_100k")] {
            rows.push(run_torture_case(name, "L1_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::MinId, 8, fast_max_len, false, false, accel, enable_local_bg_absorb, enable_single_owner_avl, steps));
            rows.push(run_torture_case(name, "L1_K16", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::MinId, 16, fast_max_len, false, false, accel, enable_local_bg_absorb, enable_single_owner_avl, steps));
        }
    }

    // 6. evo_1034 (50k & 200k, fifo)
    {
        let mut a = TermArena::new();
        let r = make_evo_1034(&mut a);
        for &(steps, name) in &[(50_000u64, "evo_1034_50k"), (200_000u64, "evo_1034_200k")] {
            rows.push(run_torture_case(name, "L1_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 8, fast_max_len, false, false, accel, enable_local_bg_absorb, enable_single_owner_avl, steps));
            rows.push(run_torture_case(name, "L1_K16", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 16, fast_max_len, false, false, accel, enable_local_bg_absorb, enable_single_owner_avl, steps));
        }
    }

    // 7. unsafe_LS_btree_v1(32/64) — Base vs +Safe-eta
    for &(k, name) in &[(32usize, "unsafe_LS_btree_v1(32)"), (64usize, "unsafe_LS_btree_v1(64)")] {
        let mut a = TermArena::new();
        let r = make_unsafe_ls_btree_v1(&mut a, k);
        rows.push(run_torture_case(name, "Base_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 8, fast_max_len, false, false, accel, enable_local_bg_absorb, enable_single_owner_avl, 500_000));
        rows.push(run_torture_case(name, "Base_K16", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 16, fast_max_len, false, false, accel, enable_local_bg_absorb, enable_single_owner_avl, 500_000));
        rows.push(run_torture_case(name, "SafeEta_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 8, fast_max_len, true, false, accel, enable_local_bg_absorb, enable_single_owner_avl, 500_000));
        rows.push(run_torture_case(name, "SafeEta_K16", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 16, fast_max_len, true, false, accel, enable_local_bg_absorb, enable_single_owner_avl, 500_000));
    }

    // 8. evo_cubic_chain(48/64) — Base vs +Safe-eta
    for &(k, name) in &[(48usize, "evo_cubic_chain(48)"), (64usize, "evo_cubic_chain(64)")] {
        let mut a = TermArena::new();
        let r = make_evo_cubic_chain(&mut a, k, true);
        rows.push(run_torture_case(name, "Base_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 8, fast_max_len, false, false, accel, enable_local_bg_absorb, enable_single_owner_avl, 500_000));
        rows.push(run_torture_case(name, "Base_K16", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 16, fast_max_len, false, false, accel, enable_local_bg_absorb, enable_single_owner_avl, 500_000));
        rows.push(run_torture_case(name, "SafeEta_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 8, fast_max_len, true, false, accel, enable_local_bg_absorb, enable_single_owner_avl, 500_000));
        rows.push(run_torture_case(name, "SafeEta_K16", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 16, fast_max_len, true, false, accel, enable_local_bg_absorb, enable_single_owner_avl, 500_000));
    }

    // 9. BarrA5_4WireCVP(6/10) — Layer-0 vs Layer-1
    for &(d, name) in &[(6usize, "BarrA5_4WireCVP(6)"), (10usize, "BarrA5_4WireCVP(10)")] {
        let mut a = TermArena::new();
        let r = make_barrington_4wire_cvp(&mut a, d);
        rows.push(run_torture_case(name, "Layer0_ZeroBK", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 8, fast_max_len, false, true, accel, enable_local_bg_absorb, enable_single_owner_avl, 1_000_000));
        rows.push(run_torture_case(name, "Layer1_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 8, fast_max_len, false, false, accel, enable_local_bg_absorb, enable_single_owner_avl, 1_000_000));
    }

    // 10. Per-Origin Rule M hybrid EAL + Higher-Order: pair(BarrA5_CVP6, C2^4 I)
    {
        let mut a = TermArena::new();
        let r = make_mixed_barr_c2(&mut a, 6, 4);
        let mk_cfg = |bypass: bool| EngineConfig {
            rope: LSRopeConfig {
                enable_fast: true,
                ungated_zero_absorb: true,
                enable_local_bg_absorb,
                enable_single_owner_avl,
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
        let (st_off, _) = reduce_term(&a, r, Placement::AllApp, RootDemand::Nfrc, mk_cfg(false), 500_000, None, false).unwrap();
        let (st_on, _) = reduce_term(&a, r, Placement::AllApp, RootDemand::Nfrc, mk_cfg(true), 500_000, None, false).unwrap();
        println!(
            "  {:<26} {:<16} K=8  | u={:>7} dupC={:>6} bypass={:>5} | {:>8.3} ms | ram={:>8} (vs off {} -{:.1}%)",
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

    // 11. Track 3: RC2^k_NOT_C2g (linear-u 2^{\Theta(u)} coordinate bomb: max_bit_len = 3*2^k + k + 3!)
    for &(k, name) in &[
        (16usize, "RC2^16_NOT_C2g"),
        (32usize, "RC2^32_NOT_C2g"),
        (40usize, "RC2^40_NOT_C2g"),
    ] {
        let mut a = TermArena::new();
        let r = make_rc2_not_c2g(&mut a, k);
        rows.push(run_torture_case(name, "L1_K8_fml8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo, 8, 8, false, false, AccelConfig::disabled(), enable_local_bg_absorb, enable_single_owner_avl, 100_000));
    }

    // 12. Track 2 Theorem T2.3: Omega = (λx. x x)(λy. y y) 8-node O(1) HYB check over 99,998 (= 2 + 6*16666) steps!
    {
        let mut a = TermArena::new();
        let r = make_omega(&mut a);
        let cfg_hyb = EngineConfig {
            rope: LSRopeConfig {
                enable_fast: true,
                ungated_zero_absorb: true,
                enable_local_bg_absorb,
                enable_single_owner_avl,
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
        let (st_hyb, _) = reduce_term(&a, r, Placement::AllApp, RootDemand::Nfrc, cfg_hyb, 99_998, None, false).unwrap();
        println!(
            "  {:<26} {:<16} K=8  | u={:>7} live_cells={:>3} evals={:>3} max_bit={:>3} bits={:>3} | {:>8.3} ms ({:>5.1} ns/u)",
            "Omega_100k",
            "HYB_8Node_O1",
            st_hyb.u_commits,
            st_hyb.live_cells_end,
            st_hyb.a3p_evals,
            st_hyb.max_bit_len,
            st_hyb.total_alloc_bits,
            (st_hyb.wall_ns as f64) / 1e6,
            (st_hyb.wall_ns as f64) / (st_hyb.u_commits.max(1) as f64),
        );
        rows.push(TortureRow {
            name: "Omega_100k".into(),
            variant: "HYB_8Node_O1".into(),
            cache_k: 8,
            safe_eta: false,
            layer0_fs: false,
            schedule: "Fifo".into(),
            stats: st_hyb,
        });
    }

    run_r512_microbench();

    rows
}

fn print_memory_layout_and_gc_audit() -> (isize, isize) {
    println!("=== LS10 v2.1 MEMORY LAYOUT & ZERO-CYCLE GC AUDIT ===");
    println!("  size_of::<PortId>()        = {} bytes", size_of::<PortId>());
    println!("  size_of::<BitSlp>()        = {} bytes", size_of::<BitSlp>());
    println!("  size_of::<LSDyadicPoint>() = {} bytes", size_of::<LSDyadicPoint>());
    println!("  size_of::<Layer0Cell>()    = {} bytes", size_of::<Layer0Cell>());
    println!("  size_of::<InlineBShift>()  = {} bytes", size_of::<InlineBShift>());
    println!("  size_of::<LSRope>()        = {} bytes", size_of::<LSRope>());
    println!("  size_of::<LS10Cell>()      = {} bytes", size_of::<LS10Cell>());
    println!("  size_of::<BitNode>()       = {} bytes", size_of::<BitNode>());
    println!("  size_of::<BShiftOp>()      = {} bytes", size_of::<BShiftOp>());
    println!("  size_of::<LSSafeRope>()    = {} bytes", size_of::<LSSafeRope>());
    println!("  size_of::<CacheSlot>()     = {} bytes", size_of::<CacheSlot>());
    println!("  size_of::<CatCache8>()     = {} bytes", size_of::<CatCache8>());
    println!("  size_of::<CatCache16>()    = {} bytes", size_of::<CatCache16>());

    {
        let mut a = TermArena::new();
        let r = make_evo_1034(&mut a);
        let cfg = EngineConfig {
            rope: LSRopeConfig {
                cache_k: 8,
                ..LSRopeConfig::default()
            },
            accel: AccelConfig::disabled(),
            closed_lam_opt: true,
            enable_orig_fast_start: false,
            enable_orig_bypass: true,
            enable_safe_eta: false,
            mirrored_eta: true,
            schedule: Schedule::Fifo,
        };
        let (st, _) =
            reduce_term(&a, r, Placement::AllApp, RootDemand::Nfrc, cfg, 50_000, None, false)
                .unwrap();
        println!(
            "  GC stress (evo_1034 50k): allocated {} ropes, {} heap bits, {} rev_weak_hits, {} mirror_cancels, {} bg_mix, {} so_avl",
            st.total_alloc_ropes, st.total_alloc_bits, st.rev_weak_hits, st.mirror_cancels, st.bg_mix_absorbs, st.single_owner_rotations
        );
    }
    let lr = live_ropes_count();
    let lb = live_bits_count();
    println!(
        "  After drop: live_ropes = {} (expected 0), live_bits = {} (expected 0)",
        lr, lb
    );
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
        "{{\"name\":\"{}\",\"total\":{},\"passed_alpha\":{},\"passed_beta_eta\":{},\"timeouts\":{},\"failed\":{},\"errors\":{},\"layer0_completed\":{},\"layer0_fallback\":{},\"layer0_pct\":{:.2},\"total_wall_ms\":{:.3},\"median_us\":{:.2},\"p99_us\":{:.2},\"max_ms\":{:.3},\"total_commits\":{},\"box_dups\":{},\"dyn_clones\":{},\"solo_shortcuts\":{},\"bg_mix_absorbs\":{},\"single_owner_rotations\":{},\"ns_per_commit\":{:.2},\"slowest\":{},\"failures\":{}}}",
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
        s.total_bg_mix,
        s.total_so_avl,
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
    let mut fast_max_len = 64usize;
    let mut overflow_trie = false;
    let mut safe_eta = false;
    let mut closed_lam_opt = true;
    let mut ungated_zero_absorb = true;
    let mut enable_local_bg_absorb = true;
    let mut enable_single_owner_avl = true;
    let mut accel = AccelConfig::default();
    let mut torture_accel_disabled = true; // default: apples-to-apples commit count on torture
    let mut run_all = false;
    let mut run_mem = false;
    let mut run_tests = false;
    let mut run_eal = false;
    let mut run_tower = false;
    let mut run_tower2 = false;
    let mut tower2_limit = 50usize;
    let mut run_torture = false;
    let mut run_multicore = false;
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
            "--fast-max-len" => {
                i += 1;
                fast_max_len = args[i].parse().unwrap();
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
            "--safe-eta" => safe_eta = true,
            "--no-closed-lam" => closed_lam_opt = false,
            "--no-zero-absorb" => ungated_zero_absorb = false,
            "--no-local-bg" => enable_local_bg_absorb = false,
            "--no-single-owner-avl" => enable_single_owner_avl = false,
            "--strict-opt" => {
                accel = AccelConfig::strict_opt();
            }
            "--no-accel" => {
                accel = AccelConfig::disabled();
            }
            "--torture-with-accel" => {
                torture_accel_disabled = false;
            }
            "--max-dyn-clone" => {
                i += 1;
                accel.max_dyn_clone = args[i].parse().unwrap();
            }
            "--mem-layout" => run_mem = true,
            "--tests" => run_tests = true,
            "--tests-eal" => run_eal = true,
            "--tower" => run_tower = true,
            "--tower2" => run_tower2 = true,
            "--tower2-limit" => {
                i += 1;
                tower2_limit = args[i].parse().unwrap();
            }
            "--torture" => run_torture = true,
            "--multicore" => run_multicore = true,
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
    }
    if !run_mem
        && !run_tests
        && !run_eal
        && !run_tower
        && !run_tower2
        && !run_torture
        && !run_multicore
        && inspect_idx.is_none()
    {
        run_mem = true;
        run_torture = true;
    }

    let mut json_parts: Vec<String> = Vec::new();

    if run_mem {
        let (lr, lb) = print_memory_layout_and_gc_audit();
        json_parts.push(format!(
            "\"memory_layout\":{{\"PortId\":{},\"BitSlp\":{},\"LSDyadicPoint\":{},\"Layer0Cell\":{},\"InlineBShift\":{},\"LSRope\":{},\"LS10Cell\":{},\"BitNode\":{},\"BShiftOp\":{},\"LSSafeRope\":{},\"CacheSlot\":{},\"CatCache8\":{},\"CatCache16\":{},\"gc_live_ropes\":{},\"gc_live_bits\":{}}}",
            size_of::<PortId>(),
            size_of::<BitSlp>(),
            size_of::<LSDyadicPoint>(),
            size_of::<Layer0Cell>(),
            size_of::<InlineBShift>(),
            size_of::<LSRope>(),
            size_of::<LS10Cell>(),
            size_of::<BitNode>(),
            size_of::<BShiftOp>(),
            size_of::<LSSafeRope>(),
            size_of::<CacheSlot>(),
            size_of::<CatCache8>(),
            size_of::<CatCache16>(),
            lr,
            lb
        ));
    }

    let suite_cfg = EngineConfig {
        rope: LSRopeConfig {
            enable_fast: true,
            ungated_zero_absorb,
            enable_local_bg_absorb,
            enable_single_owner_avl,
            fast_max_len,
            cache_k,
            enable_overflow_trie: overflow_trie,
        },
        accel,
        closed_lam_opt,
        enable_orig_fast_start: true,
        enable_orig_bypass: true,
        enable_safe_eta: safe_eta,
        mirrored_eta: true,
        schedule: Schedule::DemandWalk,
    };

    let mode_tag = if !accel.enable_closed_box && !accel.enable_eager_era {
        "noaccel"
    } else if accel.closed_nf_only && accel.max_dyn_clone == 0 {
        "strict_opt"
    } else {
        "default"
    };

    if let Some(tidx) = inspect_idx {
        let tests_path = Path::new(&suites_dir).join("tests");
        let txt = fs::read_to_string(&tests_path).expect("read tests");
        let cases = parse_test_file(&txt).expect("parse tests");
        let tc = &cases[tidx - 1];
        println!(
            "Inspecting test #{} [mode={}]: [{}] src_bits={} exp_bits={}",
            tidx,
            mode_tag,
            tc.label.trim(),
            tc.source.len(),
            tc.normal.len()
        );
        let (arena, root) = TermArena::parse_blc(&tc.source).unwrap();
        let dl = Instant::now() + Duration::from_secs_f64(timeout_s);
        let res = reduce_term(
            &arena,
            root,
            Placement::AllLapp,
            RootDemand::None,
            suite_cfg.clone(),
            u64::MAX,
            Some(dl),
            true,
        );
        match res {
            Ok((st, rb)) => {
                println!(
                    "  halted={} timed_out={} l0={} wall={:.2}ms u={} beta={} dup_ann={} dup_comm={} box_dups={} dyn_cl={} solo={} dead_app={} bg_mix={} so_avl={} evals={} calls={} ropes={} bits={}",
                    st.halted,
                    st.timed_out,
                    st.layer0_completed,
                    (st.wall_ns as f64) / 1e6,
                    st.u_commits,
                    st.beta_commits,
                    st.dup_ann,
                    st.dup_comm,
                    st.box_dups,
                    st.dyn_clones,
                    st.solo_shortcuts,
                    st.dead_app_eras,
                    st.bg_mix_absorbs,
                    st.single_owner_rotations,
                    st.a3p_evals,
                    st.a3p_calls,
                    st.total_alloc_ropes,
                    st.total_alloc_bits
                );
                if let Some((ra, rr)) = rb {
                    let got = ra.to_blc(rr);
                    println!("  alpha_eq={}", got == tc.normal);
                }
            }
            Err(e) => println!("  ERR: {}", e),
        }
    }

    if run_eal {
        let p = Path::new(&suites_dir).join("tests_eal");
        let txt = fs::read_to_string(&p).expect("read tests_eal");
        let cases = parse_test_file(&txt).expect("parse tests_eal");
        let sum = run_blc_suite(
            &format!("tests_eal_{}_{}T", mode_tag, suite_threads),
            &cases,
            None,
            0,
            timeout_s,
            &suite_cfg,
            suite_threads,
        );
        print_suite_summary(&sum);
        json_parts.push(format!("\"scoreboard_2_tests_eal\":{}", suite_to_json(&sum)));
    }

    if run_tests {
        let p = Path::new(&suites_dir).join("tests");
        let txt = fs::read_to_string(&p).expect("read tests");
        let cases = parse_test_file(&txt).expect("parse tests");
        let sum = run_blc_suite(
            &format!(
                "tests_{}_K{}_ovf{}_{}T",
                mode_tag, cache_k, overflow_trie as u8, suite_threads
            ),
            &cases,
            None,
            0,
            timeout_s,
            &suite_cfg,
            suite_threads,
        );
        print_suite_summary(&sum);
        json_parts.push(format!("\"scoreboard_1_tests\":{}", suite_to_json(&sum)));
    }

    if run_tower {
        let p = Path::new(&suites_dir).join("tests");
        let u = Path::new(&suites_dir).join("uni.blc");
        let txt = fs::read_to_string(&p).expect("read tests");
        let uni = fs::read_to_string(&u).expect("read uni.blc").trim().to_string();
        let cases = parse_test_file(&txt).expect("parse tests");
        let sum = run_blc_suite(
            &format!(
                "uni_tower1_{}_K{}_ovf{}_{}T",
                mode_tag, cache_k, overflow_trie as u8, suite_threads
            ),
            &cases,
            Some(&uni),
            1,
            timeout_s,
            &suite_cfg,
            suite_threads,
        );
        print_suite_summary(&sum);
        json_parts.push(format!("\"scoreboard_3_uni_tower1\":{}", suite_to_json(&sum)));
    }

    if run_tower2 {
        let p = Path::new(&suites_dir).join("tests");
        let u = Path::new(&suites_dir).join("uni.blc");
        let txt = fs::read_to_string(&p).expect("read tests");
        let uni = fs::read_to_string(&u).expect("read uni.blc").trim().to_string();
        let mut cases = parse_test_file(&txt).expect("parse tests");
        if cases.len() > tower2_limit {
            cases.truncate(tower2_limit);
        }
        let sum = run_blc_suite(
            &format!(
                "uni_tower2_n{}_{}_K{}_ovf{}_{}T",
                cases.len(),
                mode_tag,
                cache_k,
                overflow_trie as u8,
                suite_threads
            ),
            &cases,
            Some(&uni),
            2,
            timeout_s,
            &suite_cfg,
            suite_threads,
        );
        print_suite_summary(&sum);
        json_parts.push(format!("\"scoreboard_4_uni_tower2\":{}", suite_to_json(&sum)));
    }

    if run_multicore {
        let p = Path::new(&suites_dir).join("tests");
        let txt = fs::read_to_string(&p).expect("read tests");
        let cases = parse_test_file(&txt).expect("parse tests");
        let mut mc_j = String::from("[");
        for (idx_t, &nt) in [1usize, 2, 4, 8].iter().enumerate() {
            let sum = run_blc_suite(
                &format!("tests_{}_mc_{}T", mode_tag, nt),
                &cases,
                None,
                0,
                timeout_s,
                &suite_cfg,
                nt,
            );
            print_suite_summary(&sum);
            if idx_t > 0 {
                mc_j.push(',');
            }
            mc_j.push_str(&format!("{{\"threads\":{},\"summary\":{}}}", nt, suite_to_json(&sum)));
        }
        mc_j.push(']');
        json_parts.push(format!("\"multicore_scaling\":{}", mc_j));
    }

    if run_torture {
        let t_accel = if torture_accel_disabled {
            AccelConfig::disabled()
        } else {
            accel
        };
        let rows = run_torture_suite(
            fast_max_len,
            t_accel,
            enable_local_bg_absorb,
            enable_single_owner_avl,
        );
        let mut tj = String::from("[");
        for (i, r) in rows.iter().enumerate() {
            if i > 0 {
                tj.push(',');
            }
            let ms = (r.stats.wall_ns as f64) / 1e6;
            let ns_u = (r.stats.wall_ns as f64) / (r.stats.u_commits.max(1) as f64);
            tj.push_str(&format!(
                "{{\"name\":\"{}\",\"variant\":\"{}\",\"cache_k\":{},\"safe_eta\":{},\"layer0_fs\":{},\"schedule\":\"{}\",\"u_commits\":{},\"beta_commits\":{},\"dup_ann\":{},\"dup_comm\":{},\"eta_commits\":{},\"closed_lam_absorbs\":{},\"zero_absorbs\":{},\"bg_mix_absorbs\":{},\"single_owner_rotations\":{},\"avl_rotations\":{},\"wall_ms\":{:.3},\"ns_per_u\":{:.2},\"total_alloc_ropes\":{},\"total_alloc_bits\":{},\"strict_ram_ops\":{},\"a3p_evals\":{},\"a3p_calls\":{},\"a3p_hits\":{},\"cache_evictions\":{},\"max_slot\":{},\"max_bit_len\":{},\"has_sub_unit_dup\":{},\"halted\":{}}}",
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
                r.stats.closed_lam_absorbs,
                r.stats.zero_absorbs,
                r.stats.bg_mix_absorbs,
                r.stats.single_owner_rotations,
                r.stats.avl_rotations,
                ms,
                ns_u,
                r.stats.total_alloc_ropes,
                r.stats.total_alloc_bits,
                r.stats.strict_ram_ops,
                r.stats.a3p_evals,
                r.stats.a3p_calls,
                r.stats.a3p_hits,
                r.stats.cache_evictions,
                r.stats.max_slot,
                r.stats.max_bit_len,
                r.stats.has_sub_unit_dup,
                r.stats.halted,
            ));
        }
        tj.push(']');
        json_parts.push(format!("\"scoreboard_5_torture\":{}", tj));
    }

    let lr = live_ropes_count();
    let lb = live_bits_count();
    println!("\n=== POST-RUN GC CHECK: live_ropes = {}, live_bits = {} ===", lr, lb);
    assert_eq!(lr, 0, "POST-RUN ROPE LEAK: {}", lr);
    assert_eq!(lb, 0, "POST-RUN BIT LEAK: {}", lb);
    json_parts.push(format!(
        "\"post_run_gc\":{{\"live_ropes\":{},\"live_bits\":{}}}",
        lr, lb
    ));

    if !json_out.is_empty() {
        let body = format!("{{\n  {}\n}}\n", json_parts.join(",\n  "));
        fs::write(&json_out, body).expect("write json_out");
        println!("Wrote JSON results to {}", json_out);
    }
}
