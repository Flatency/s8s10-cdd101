//! CLI driver & benchmark harness for `ls10_bk_rs_v38` (Sprint 28 Track 28N — Candidate 101 / `s8s10-cdd101` Pure-$F^+$ LS10 v3.8: Boundary-LCP + Generalized Conjugate-Power + Weak Hash-Consing + Sound Suffix-Strip).

use std::env;
use std::fs;
use std::mem::size_of;
use std::path::Path;
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

use ls10_bk_rs_v38::benchmarks::{
    make_barrington_4wire_cvp, make_c2_tower, make_comm4_sq, make_dead_fan, make_dist_k,
    make_double_conj_m, make_evo_1034, make_evo_cubic_chain, make_fc_4step, make_g_l, make_lm_b,
    make_ls_btree, make_min_b68f0_lin, make_mixed_barr_c2, make_multiquery, make_omega,
    make_rc2_not_c2g, make_sq_alt_f0f1, make_unsafe_ls_btree_v1,
};
use ls10_bk_rs_v38::bits::{
    live_bigs_count, live_bits_count, BitLen, BitNode, BitOff, BitSlp, LSDyadicPoint, LocalBitOps,
};
use ls10_bk_rs_v38::layer0::{AccelConfig, Layer0Cell, Placement, PortId, RootDemand, Schedule};
use ls10_bk_rs_v38::layer1::{
    reduce_term, reduce_term_with_trace, EngineConfig, LS10Cell, LS10Net, RunStats,
};
use ls10_bk_rs_v38::rope::{
    live_ropes_count, BShiftOp, CacheSlot, CatCache16, CatCache8, InlineBShift, LSRope,
    LSRopeConfig, LSRopeEval, LSSafeRope, LSSafeRopeOps, TarjanMode,
};
use ls10_bk_rs_v38::term::{parse_test_file, towerify_blc, TermArena, TermId, TestCase};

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
    total_tarjan_rots: u64,
    total_iv_hits: u64,
    total_pow_jumps: u64,
    total_cert_hits: u64,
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
        tarjan_rots: u64,
        iv_hits: u64,
        pow_jumps: u64,
        cert_hits: u64,
        l0_done: bool,
        l0_fb: bool,
        outcome: u8,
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
                            tarjan_rots: 0,
                            iv_hits: 0,
                            pow_jumps: 0,
                            cert_hits: 0,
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
                            tarjan_rots: 0,
                            iv_hits: 0,
                            pow_jumps: 0,
                            cert_hits: 0,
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
                            tarjan_rots: st.tarjan_rotations,
                            iv_hits: st.interval_hits,
                            pow_jumps: st.pow_jumps,
                            cert_hits: st.cert_hits + st.cert_uf_hits,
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
    let mut total_tarjan_rots = 0u64;
    let mut total_iv_hits = 0u64;
    let mut total_pow_jumps = 0u64;
    let mut total_cert_hits = 0u64;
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
            total_tarjan_rots += r.tarjan_rots;
            total_iv_hits += r.iv_hits;
            total_pow_jumps += r.pow_jumps;
            total_cert_hits += r.cert_hits;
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
        total_tarjan_rots,
        total_iv_hits,
        total_pow_jumps,
        total_cert_hits,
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
        "  v3 Telemetry: box_dups={} | dyn_cl={} | solo={} | bg_mix={} | tarjan_rots={} | so_avl={} | iv_hits={} | pow_jumps={} | cert_hits={}",
        s.total_box_dups,
        s.total_dyn_clones,
        s.total_solo,
        s.total_bg_mix,
        s.total_tarjan_rots,
        s.total_so_avl,
        s.total_iv_hits,
        s.total_pow_jumps,
        s.total_cert_hits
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

#[allow(clippy::too_many_arguments)]
fn run_torture_case(
    name: &str,
    variant: &str,
    arena: &TermArena,
    root: TermId,
    placement: Placement,
    root_demand: RootDemand,
    schedule: Schedule,
    rope_base: &LSRopeConfig,
    cache_k: usize,
    fast_max_len: usize,
    enable_cert_cache: bool,
    safe_eta: bool,
    layer0_fs: bool,
    accel: AccelConfig,
    max_steps: u64,
    timeout_s: Option<f64>,
) -> TortureRow {
    let mut rope = rope_base.clone();
    rope.cache_k = cache_k;
    rope.fast_max_len = fast_max_len;
    let cfg = EngineConfig {
        rope,
        accel,
        enable_cert_cache,
        closed_lam_opt: true,
        enable_orig_fast_start: layer0_fs,
        enable_orig_bypass: true,
        enable_safe_eta: safe_eta,
        mirrored_eta: true,
        schedule,
    };
    let dl = timeout_s.map(|s| Instant::now() + Duration::from_secs_f64(s));
    let (st, _) = reduce_term(arena, root, placement, root_demand, cfg, max_steps, dl, false)
        .unwrap_or_else(|e| panic!("Torture {} ({}) failed: {}", name, variant, e));
    let ms = (st.wall_ns as f64) / 1e6;
    let ns_per_u = (st.wall_ns as f64) / (st.u_commits.max(1) as f64);
    println!(
        "  {:<24} {:<16} | u={:>7} | {:>8.3} ms ({:>6.1} ns/u) | ram/u={:>6.2} ram/ulog={:>5.2} ram/ulog2={:>5.3} | R/u={:>5.2} w/u={:>6.1} | tOps={:>6} tH={:>5} tFb={} deqH={:>6} deqR={:>5} deqC={:>5} | bOps={:>7} eOps={:>6} certH={:>6} maxB={} halted={}",
        name,
        variant,
        st.u_commits,
        ms,
        ns_per_u,
        st.t_bk_per_u(),
        st.t_bk_per_u_log2(),
        st.t_bk_per_u_log2_sq(),
        st.r_dq_per_u(),
        st.words_read_per_u(),
        st.transport_ops,
        st.transport_hits,
        st.transport_fallbacks,
        st.deque_head_hits,
        st.deque_refills,
        st.deque_cache_hits,
        st.bits_ops,
        st.eval_ops,
        st.cert_hits + st.cert_uf_hits,
        st.max_bit_len_exact,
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

#[derive(Clone, Debug)]
struct ChainBenchRow {
    chain: String,
    k: usize,
    mode: String,
    depth_before: u32,
    depth_after: u32,
    calls_per_q: f64,
    ram_per_q: f64,
    tarjan_rots: u64,
    so_rots: u64,
    iv_hits: u64,
    ms: f64,
}

fn run_r_chain_microbench() -> Vec<ChainBenchRow> {
    println!("\n=== TARJAN rc==1 PATH COMPRESSION vs SINGLE-OWNER AVL MICROBENCH (R_64..R_4096) ===");
    let mut out = Vec::new();
    let specs: &[(&str, usize, &str)] = &[
        ("R_64_left", 64, "left"),
        ("R_256_left", 256, "left"),
        ("R_1024_left", 1024, "left"),
        ("R_4096_left", 4096, "left"),
        ("R_4096_right", 4096, "right"),
        ("R_4096_zigzag", 4096, "zigzag"),
        ("R_4096_shared_base", 4096, "shared_base"),
    ];
    let modes: &[(&str, bool, TarjanMode, bool)] = &[
        ("SingleOwnerAVL", true, TarjanMode::None, false),
        ("TarjanHalving", false, TarjanMode::Halving, true),
        ("TarjanSplay", false, TarjanMode::Splay, true),
    ];

    for &(label, k, shape) in specs {
        for &(mode_name, so_avl, tj_mode, sym_iv) in modes {
            let t0 = Instant::now();
            let cfg = LSRopeConfig {
                enable_fast: false,
                ungated_zero_absorb: true,
                enable_local_bg_absorb: false,
                enable_single_owner_avl: so_avl,
                tarjan_mode: tj_mode,
                enable_sym_intervals: sym_iv,
                enable_contract_pol: true,
                enable_pow: false,
                enable_orbit_jump: false,
                fast_max_len: 8,
                cache_k: 8,
                enable_overflow_trie: true,
                ..LSRopeConfig::default()
            };
            let mut ops = LSSafeRopeOps::new(cfg.clone());
            let mut bits = LocalBitOps::new();
            let mut ev = LSRopeEval::from_config(&cfg);

            let mut _pin: Option<LSRope> = None;
            let mut chain = match shape {
                "left" => {
                    let mut c = LSRope::Id;
                    for j in 1..=(k as u64) {
                        let s = ops.mk_bshift(j, 1, true, true);
                        c = ops.cat(c, s);
                    }
                    c
                }
                "right" => {
                    let mut c = LSRope::Id;
                    for j in (1..=(k as u64)).rev() {
                        let s = ops.mk_bshift(j, 1, true, true);
                        c = ops.cat(s, c);
                    }
                    c
                }
                "zigzag" => {
                    let mid = (k as u64) / 2;
                    let mut c = ops.mk_bshift(mid, 1, true, true);
                    let mut lo_i = mid - 1;
                    let mut hi_i = mid + 1;
                    while lo_i >= 1 || hi_i <= (k as u64) {
                        if hi_i <= (k as u64) {
                            let s = ops.mk_bshift(hi_i, 1, true, true);
                            c = ops.cat(c, s);
                            hi_i += 1;
                        }
                        if lo_i >= 1 {
                            let s = ops.mk_bshift(lo_i, 1, true, true);
                            c = ops.cat(s, c);
                            lo_i -= 1;
                        }
                    }
                    c
                }
                _ => {
                    // shared_base: 16-level squaring sub-DAG pinned at rc >= 2, followed by k shifts!
                    let s0 = ops.mk_bshift(0, 1, false, true);
                    let s1 = ops.mk_bshift(1, 1, true, true);
                    let mut sq = ops.cat(s0, s1);
                    for _ in 0..15 {
                        sq = ops.cat(sq.clone(), sq);
                    }
                    _pin = Some(sq.clone());
                    let mut c = sq;
                    for j in 1..=(k as u64) {
                        let s = ops.mk_bshift(j + 2, 1, true, true);
                        c = ops.cat(c, s);
                    }
                    c
                }
            };
            let depth_before = match &chain {
                LSRope::Node(n) => n.depth.get(),
                _ => 1,
            };
            let nq = k as u64;
            let e0 = ev.ops;
            let b0 = bits.ops;
            let base_q = if shape == "shared_base" { 4u64 } else { 2u64 };
            for q in 0..nq {
                ev.eval_point(&mut bits, &chain, &LSDyadicPoint::integer(base_q + q))
                    .unwrap();
            }
            let depth_after = match &chain {
                LSRope::Node(n) => n.depth.get(),
                _ => 1,
            };
            let _ = &mut chain;
            let ms = t0.elapsed().as_secs_f64() * 1000.0;
            let calls_per_q = (ev.total_calls as f64) / (nq as f64);
            let ram_per_q = ((ev.ops - e0 + bits.ops - b0) as f64) / (nq as f64);
            println!(
                "  {:<20} {:<16} | d={:>4}->{:>4} | calls/q={:>6.2} | ram/q={:>7.2} | tjR={:>5} soR={:>5} ivH={:>4} | {:>7.3} ms",
                label,
                mode_name,
                depth_before,
                depth_after,
                calls_per_q,
                ram_per_q,
                ev.tarjan_rotations,
                ops.single_owner_rotations,
                ev.interval_hits,
                ms
            );
            out.push(ChainBenchRow {
                chain: label.to_string(),
                k,
                mode: mode_name.to_string(),
                depth_before,
                depth_after,
                calls_per_q,
                ram_per_q,
                tarjan_rots: ev.tarjan_rotations,
                so_rots: ops.single_owner_rotations,
                iv_hits: ev.interval_hits,
                ms,
            });
        }
    }
    out
}

fn run_all_9_reviewer_torture_families(
    rope_base: &LSRopeConfig,
    fast_max_len: usize,
    enable_cert_cache: bool,
    accel: AccelConfig,
) -> (Vec<TortureRow>, Vec<ChainBenchRow>) {
    println!(
        "\n=== CANDIDATE 101 (`ls10_bk_rs_v36`) ALL 9 REVIEWER TORTURE FAMILIES (tarjan={:?}, so_avl={}, sym_iv={}, pow={}, cert={}, fml={}) ===",
        rope_base.tarjan_mode,
        rope_base.enable_single_owner_avl,
        rope_base.enable_sym_intervals,
        rope_base.enable_pow,
        enable_cert_cache,
        fast_max_len
    );
    let mut rows = Vec::new();

    // 1. RC2^4..40 (Wall A1b: exponential coordinate bomb up to 3.30T bits!)
    for &k in &[4usize, 8, 12, 16, 20, 24, 32, 40] {
        let mut a = TermArena::new();
        let r = make_rc2_not_c2g(&mut a, k);
        let name = format!("RC2^{}_NOT_C2g", k);
        rows.push(run_torture_case(
            &name, "v3_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo,
            rope_base, 8, 8, enable_cert_cache, false, false, AccelConfig::disabled(), 100_000, None,
        ));
    }

    // 2. MultiQuery(4..24) (Wall A1a: Track 3 Bit-SLP Omega(u^2) killer!)
    for &k in &[4usize, 8, 12, 16, 20, 24] {
        let mut a = TermArena::new();
        let r = make_multiquery(&mut a, k);
        let name = format!("MultiQuery({})", k);
        rows.push(run_torture_case(
            &name, "v3_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo,
            rope_base, 8, 8, enable_cert_cache, false, false, AccelConfig::disabled(), 200_000, None,
        ));
    }

    // 3. SqAltF0F1(1..6) (Wall A2a / Mechanism B — pushing all the way to SqAltF0F1(6) 1.035e41 bits!)
    for &d in &[1usize, 2, 3, 4, 5, 6] {
        let mut a = TermArena::new();
        let r = make_sq_alt_f0f1(&mut a, d);
        let name = format!("SqAltF0F1({})", d);
        rows.push(run_torture_case(
            &name, "v36_K8_trans", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo,
            rope_base, 8, 8, false, false, false, AccelConfig::disabled(), 500_000, Some(30.0),
        ));
    }

    // 4. Comm4_Sq(1..3) (Wall A2b / Mechanism B — Comm4_Sq(2) 13.07T bits & Comm4_Sq(3) 2.87e47 bits!)
    for &d in &[1usize, 2, 3] {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, d);
        let name = format!("Comm4_Sq({})", d);
        rows.push(run_torture_case(
            &name, "v36_K8_trans", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo,
            rope_base, 8, 8, false, false, false, AccelConfig::disabled(), 500_000, Some(30.0),
        ));
    }

    // 5. dist_1..12 (exponential slope 3^k)
    for &k in &[1usize, 4, 8, 12] {
        let mut a = TermArena::new();
        let r = make_dist_k(&mut a, k);
        let name = format!("dist_{}", k);
        rows.push(run_torture_case(
            &name, "v3_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo,
            rope_base, 8, fast_max_len, enable_cert_cache, false, false, accel, 500_000, None,
        ));
    }

    // 6. unsafe_LS_btree(8..40) + LS_btree(16)
    for &k in &[8usize, 16, 24, 32, 40] {
        let mut a = TermArena::new();
        let r = make_unsafe_ls_btree_v1(&mut a, k);
        let name = format!("unsafe_LS_btree({})", k);
        rows.push(run_torture_case(
            &name, "v3_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo,
            rope_base, 8, fast_max_len, enable_cert_cache, false, false, accel, 500_000, None,
        ));
    }
    {
        let mut a = TermArena::new();
        let r = make_ls_btree(&mut a, 16);
        rows.push(run_torture_case(
            "LS_btree(16)", "v3_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo,
            rope_base, 8, fast_max_len, enable_cert_cache, false, false, accel, 500_000, None,
        ));
    }

    // 7. evo_1034(10k..200k)
    {
        let mut a = TermArena::new();
        let r = make_evo_1034(&mut a);
        for &(steps, name) in &[
            (10_000u64, "evo_1034_10k"),
            (25_000u64, "evo_1034_25k"),
            (50_000u64, "evo_1034_50k"),
            (100_000u64, "evo_1034_100k"),
            (200_000u64, "evo_1034_200k"),
        ] {
            rows.push(run_torture_case(
                name, "v3_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo,
                rope_base, 8, fast_max_len, enable_cert_cache, false, false, accel, steps, None,
            ));
        }
    }

    // 8. G_15_100k & C2^5 & LM_B_8 & BarrA5 & Rule M
    {
        let mut a = TermArena::new();
        let r = make_g_l(&mut a, 15);
        rows.push(run_torture_case(
            "G_15_100k", "v3_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::MinId,
            rope_base, 8, fast_max_len, enable_cert_cache, false, false, accel, 100_000, None,
        ));
        rows.push(run_torture_case(
            "G_15_100k", "v3_K16", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::MinId,
            rope_base, 16, fast_max_len, enable_cert_cache, false, false, accel, 100_000, None,
        ));
    }
    {
        let mut a = TermArena::new();
        let r = make_c2_tower(&mut a, 5);
        rows.push(run_torture_case(
            "C2^5", "v3_L0L1_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo,
            rope_base, 8, fast_max_len, enable_cert_cache, false, true, accel, 500_000, None,
        ));
    }
    {
        let mut a = TermArena::new();
        let r = make_lm_b(&mut a, 8);
        rows.push(run_torture_case(
            "LM_B_8", "v3_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo,
            rope_base, 8, fast_max_len, enable_cert_cache, false, false, accel, 500_000, None,
        ));
    }
    {
        let mut a = TermArena::new();
        let r = make_evo_cubic_chain(&mut a, 64, true);
        rows.push(run_torture_case(
            "evo_cubic_chain(64)", "SafeEta_K8", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo,
            rope_base, 8, fast_max_len, enable_cert_cache, true, false, accel, 500_000, None,
        ));
    }
    {
        let mut a = TermArena::new();
        let r = make_barrington_4wire_cvp(&mut a, 10);
        rows.push(run_torture_case(
            "BarrA5_4WireCVP(10)", "Layer0_ZeroBK", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo,
            rope_base, 8, fast_max_len, enable_cert_cache, false, true, accel, 1_000_000, None,
        ));
    }
    {
        let mut a = TermArena::new();
        let r = make_mixed_barr_c2(&mut a, 6, 4);
        rows.push(run_torture_case(
            "pair(BarrA5_6,C2^4_I)", "RuleM_PerOrig", &a, r, Placement::AllApp, RootDemand::Nfrc, Schedule::Fifo,
            rope_base, 8, 8, enable_cert_cache, false, false, AccelConfig::disabled(), 500_000, None,
        ));
    }

    // 9. Omega_100k (Track 2 Theorem T2.3: exact 8-node O(1) HYB loop!)
    {
        let mut a = TermArena::new();
        let r = make_omega(&mut a);
        let mut r_cfg = rope_base.clone();
        r_cfg.fast_max_len = 64;
        r_cfg.cache_k = 8;
        let cfg_hyb = EngineConfig {
            rope: r_cfg,
            accel: AccelConfig::disabled(),
            enable_cert_cache: false,
            closed_lam_opt: false,
            enable_orig_fast_start: false,
            enable_orig_bypass: true,
            enable_safe_eta: false,
            mirrored_eta: true,
            schedule: Schedule::Fifo,
        };
        let (st_hyb, _) =
            reduce_term(&a, r, Placement::AllApp, RootDemand::Nfrc, cfg_hyb, 99_998, None, false)
                .unwrap();
        let ms = (st_hyb.wall_ns as f64) / 1e6;
        let ns_u = (st_hyb.wall_ns as f64) / (st_hyb.u_commits.max(1) as f64);
        println!(
            "  {:<24} {:<16} | u={:>7} | {:>8.3} ms ({:>6.1} ns/u) | live_cells={} evals={} maxB={} bits={}",
            "Omega_100k",
            "HYB_8Node_O1",
            st_hyb.u_commits,
            ms,
            ns_u,
            st_hyb.live_cells_end,
            st_hyb.a3p_evals,
            st_hyb.max_bit_len,
            st_hyb.total_alloc_bits,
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

    let chain_rows = run_r_chain_microbench();
    (rows, chain_rows)
}

fn print_memory_layout_and_gc_audit() -> (isize, isize, isize) {
    println!("=== CANDIDATE 101 (`ls10_bk_rs_v36`) MEMORY LAYOUT & ZERO-CYCLE GC AUDIT ===");
    println!("  size_of::<PortId>()        = {} bytes", size_of::<PortId>());
    println!("  size_of::<BitSlp>()        = {} bytes", size_of::<BitSlp>());
    println!("  size_of::<BitLen>()        = {} bytes", size_of::<BitLen>());
    println!("  size_of::<BitOff>()        = {} bytes", size_of::<BitOff>());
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
            rope: LSRopeConfig::default(),
            accel: AccelConfig::disabled(),
            enable_cert_cache: true,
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
            "  GC stress (evo_1034 50k): ropes={} bits={} tarjan_rots={} iv_hits={} pow_jumps={} cert_hits={}",
            st.total_alloc_ropes,
            st.total_alloc_bits,
            st.tarjan_rotations,
            st.interval_hits,
            st.pow_jumps,
            st.cert_hits + st.cert_uf_hits
        );
    }
    let lr = live_ropes_count();
    let lb = live_bits_count();
    let lbig = live_bigs_count();
    println!(
        "  After drop: live_ropes = {} (expected 0), live_bits = {} (expected 0), live_bigs = {} (expected 0)",
        lr, lb, lbig
    );
    assert_eq!(lr, 0, "MEMORY LEAK / ARC CYCLE DETECTED: live_ropes != 0");
    assert_eq!(lb, 0, "MEMORY LEAK DETECTED: live_bits != 0");
    assert_eq!(lbig, 0, "MEMORY LEAK DETECTED: live_bigs != 0");
    (lr, lb, lbig)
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
        "{{\"name\":\"{}\",\"total\":{},\"passed_alpha\":{},\"passed_beta_eta\":{},\"timeouts\":{},\"failed\":{},\"errors\":{},\"layer0_completed\":{},\"layer0_fallback\":{},\"layer0_pct\":{:.2},\"total_wall_ms\":{:.3},\"median_us\":{:.2},\"p99_us\":{:.2},\"max_ms\":{:.3},\"total_commits\":{},\"box_dups\":{},\"dyn_clones\":{},\"solo_shortcuts\":{},\"bg_mix_absorbs\":{},\"single_owner_rotations\":{},\"tarjan_rotations\":{},\"interval_hits\":{},\"pow_jumps\":{},\"cert_hits\":{},\"ns_per_commit\":{:.2},\"slowest\":{},\"failures\":{}}}",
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
        s.total_tarjan_rots,
        s.total_iv_hits,
        s.total_pow_jumps,
        s.total_cert_hits,
        s.ns_per_commit,
        slowest_j,
        fail_j
    )
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut suites_dir = String::new();
    let mut json_out = String::new();
    let mut trace_out = String::new();
    let mut trace_bench = String::from("evo_1034_50k");
    let mut cache_k = 8usize;
    let mut fast_max_len = 64usize;
    let mut overflow_trie = true;
    let mut enable_fast = true;
    let mut enable_hash_cons = true;
    let mut enable_boundary_lcp = true;
    let mut enable_suffix_strip = true;
    let mut safe_eta = false;
    let mut closed_lam_opt = true;
    let mut ungated_zero_absorb = true;
    let mut enable_local_bg_absorb = true;
    let mut enable_single_owner_avl = true;
    let mut tarjan_mode = TarjanMode::Halving;
    let mut enable_sym_intervals = true;
    let mut enable_contract_pol = true;
    let mut enable_pow = true;
    let mut enable_orbit_jump = true;
    let mut enable_cert_cache = false;
    let mut accel = AccelConfig::default();
    let mut torture_accel_disabled = true;
    let mut run_all = false;
    let mut run_mem = false;
    let mut run_tests = false;
    let mut run_eal = false;
    let mut run_tower = false;
    let mut run_tower2 = false;
    let mut tower2_limit = 50usize;
    let mut run_torture = false;
    let mut run_ladders = false;
    let mut run_probe_comm4_4 = false;
    let mut comm4_timeout_s = 90.0f64;
    let mut comm4_max_steps = 3_000_000u64;
    let mut inspect_idx: Option<usize> = None;
    let mut single_case: Option<String> = None;
    let mut case_max_steps: Option<u64> = None;
    let mut case_timeout_s: Option<f64> = None;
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
            "--export-trace" => {
                i += 1;
                trace_out = args[i].clone();
            }
            "--trace-bench" => {
                i += 1;
                trace_bench = args[i].clone();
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
            "--no-overflow-trie" => overflow_trie = false,
            "--no-fast" => enable_fast = false,
            "--no-hash-cons" => enable_hash_cons = false,
            "--no-boundary-lcp" => enable_boundary_lcp = false,
            "--no-suffix-strip" => enable_suffix_strip = false,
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
            "--single-owner-avl" => enable_single_owner_avl = true,
            "--no-single-owner-avl" => enable_single_owner_avl = false,
            "--tarjan" => {
                i += 1;
                tarjan_mode = match args[i].as_str() {
                    "halving" => TarjanMode::Halving,
                    "splay" => TarjanMode::Splay,
                    "none" => TarjanMode::None,
                    other => {
                        eprintln!("Unknown --tarjan mode: {} (use halving|splay|none)", other);
                        std::process::exit(1);
                    }
                };
            }
            "--no-sym-iv" => enable_sym_intervals = false,
            "--no-cpol" => enable_contract_pol = false,
            "--no-pow" => {
                enable_pow = false;
                enable_orbit_jump = false;
            }
            "--cert-cache" => enable_cert_cache = true,
            "--strict-opt" => accel = AccelConfig::strict_opt(),
            "--no-accel" => accel = AccelConfig::disabled(),
            "--torture-with-accel" => torture_accel_disabled = false,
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
            "--torture" | "--reviewer-curves" => run_torture = true,
            "--bench-ladders" => run_ladders = true,
            "--probe-comm4-4" => run_probe_comm4_4 = true,
            "--comm4-timeout" => {
                i += 1;
                comm4_timeout_s = args[i].parse().unwrap();
            }
            "--comm4-max-steps" => {
                i += 1;
                comm4_max_steps = args[i].parse().unwrap();
            }
            "--inspect" => {
                i += 1;
                inspect_idx = Some(args[i].parse().unwrap());
            }
            "--case" => {
                i += 1;
                single_case = Some(args[i].clone());
            }
            "--max-steps" => {
                i += 1;
                case_max_steps = Some(args[i].parse().unwrap());
            }
            "--case-timeout" => {
                i += 1;
                case_timeout_s = Some(args[i].parse().unwrap());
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
        && !run_ladders
        && !run_probe_comm4_4
        && inspect_idx.is_none()
        && single_case.is_none()
        && trace_out.is_empty()
    {
        run_mem = true;
        run_torture = true;
    }

    let rope_cfg = LSRopeConfig {
        enable_fast,
        ungated_zero_absorb,
        enable_local_bg_absorb,
        enable_single_owner_avl,
        tarjan_mode,
        enable_sym_intervals,
        enable_contract_pol,
        enable_pow,
        enable_orbit_jump,
        fast_max_len,
        cache_k,
        enable_overflow_trie: overflow_trie,
        enable_hash_cons,
        enable_boundary_lcp,
        enable_suffix_strip,
    };

    let mut json_parts: Vec<String> = Vec::new();

    if run_mem {
        let (lr, lb, lbig) = print_memory_layout_and_gc_audit();
        json_parts.push(format!(
            "\"memory_layout\":{{\"PortId\":{},\"BitSlp\":{},\"BitLen\":{},\"BitOff\":{},\"LSDyadicPoint\":{},\"Layer0Cell\":{},\"InlineBShift\":{},\"LSRope\":{},\"LS10Cell\":{},\"BitNode\":{},\"BShiftOp\":{},\"LSSafeRope\":{},\"CacheSlot\":{},\"CatCache8\":{},\"CatCache16\":{},\"gc_live_ropes\":{},\"gc_live_bits\":{},\"gc_live_bigs\":{}}}",
            size_of::<PortId>(),
            size_of::<BitSlp>(),
            size_of::<BitLen>(),
            size_of::<BitOff>(),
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
            lb,
            lbig
        ));
    }

    if !trace_out.is_empty() {
        let mut a = TermArena::new();
        let (root, max_steps, sched) = match trace_bench.as_str() {
            "evo_1034_50k" => (make_evo_1034(&mut a), 50_000u64, Schedule::Fifo),
            "rc2_40" => (make_rc2_not_c2g(&mut a, 40), 100_000u64, Schedule::Fifo),
            "multiquery_24" => (make_multiquery(&mut a, 24), 200_000u64, Schedule::Fifo),
            "btree_32" => (make_unsafe_ls_btree_v1(&mut a, 32), 500_000u64, Schedule::Fifo),
            "sqalt_3" => (make_sq_alt_f0f1(&mut a, 3), 200_000u64, Schedule::Fifo),
            "comm4_1" => (make_comm4_sq(&mut a, 1), 200_000u64, Schedule::Fifo),
            _ => (make_evo_1034(&mut a), 50_000u64, Schedule::Fifo),
        };
        let trace_cfg = EngineConfig {
            rope: rope_cfg.clone(),
            accel: AccelConfig::disabled(),
            enable_cert_cache,
            closed_lam_opt: true,
            enable_orig_fast_start: false,
            enable_orig_bypass: true,
            enable_safe_eta: false,
            mirrored_eta: true,
            schedule: sched,
        };
        let (st, _) = reduce_term_with_trace(
            &a,
            root,
            Placement::AllApp,
            RootDemand::Nfrc,
            trace_cfg,
            max_steps,
            None,
            false,
            &trace_bench,
            &trace_out,
        )
        .unwrap();
        println!(
            "Exported JSONL BK trace for {} to {} | u={} T_BK/u={:.2} T_BK/(u log2 u)={:.2} T_BK/(u log2^2 u)={:.3} |R(D,Q)|/u={:.2} words_read/u={:.1}",
            trace_bench,
            trace_out,
            st.u_commits,
            st.t_bk_per_u(),
            st.t_bk_per_u_log2(),
            st.t_bk_per_u_log2_sq(),
            st.r_dq_per_u(),
            st.words_read_per_u(),
        );
    }

    let suite_cfg = EngineConfig {
        rope: rope_cfg.clone(),
        accel,
        enable_cert_cache,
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

    if let Some(cname) = single_case {
        let mut a = TermArena::new();
        let (root, def_steps, def_to, use_l0_fs) = match cname.as_str() {
            "SqAltF0F1(6)" => (make_sq_alt_f0f1(&mut a, 6), 5_000_000u64, Some(30.0), false),
            "Comm4_Sq(3)" => (make_comm4_sq(&mut a, 3), 5_000_000u64, Some(30.0), false),
            "Comm4_Sq(4)" => (make_comm4_sq(&mut a, 4), 1_000_000u64, Some(30.0), false),
            "Omega_100k" => (make_omega(&mut a), 99_998u64, None, false),
            "RC2^40" => (make_rc2_not_c2g(&mut a, 40), 100_000u64, None, false),
            "MultiQuery(24)" => (make_multiquery(&mut a, 24), 200_000u64, None, false),
            s if s.starts_with("FC") && s.ends_with("_4step") => {
                let r: usize = s["FC".len()..s.len() - "_4step".len()].parse().unwrap();
                (make_fc_4step(&mut a, r), 5_000_000u64, Some(30.0), false)
            }
            s if s.starts_with("DeadFan(") && s.ends_with(')') => {
                let k: usize = s["DeadFan(".len()..s.len() - 1].parse().unwrap();
                (make_dead_fan(&mut a, k), 5_000_000u64, Some(30.0), false)
            }
            s if s.starts_with("SqAltF0F1(") && s.ends_with(')') => {
                let d: usize = s["SqAltF0F1(".len()..s.len() - 1].parse().unwrap();
                (make_sq_alt_f0f1(&mut a, d), 5_000_000u64, Some(30.0), false)
            }
            s if s.starts_with("Comm4_Sq(") && s.ends_with(')') => {
                let d: usize = s["Comm4_Sq(".len()..s.len() - 1].parse().unwrap();
                (make_comm4_sq(&mut a, d), 5_000_000u64, Some(30.0), false)
            }
            s if s.starts_with("Min_B68F0_Lin(") && s.ends_with(')') => {
                let k: usize = s["Min_B68F0_Lin(".len()..s.len() - 1].parse().unwrap();
                (make_min_b68f0_lin(&mut a, k), 500_000u64, Some(30.0), false)
            }
            s if s.starts_with("DoubleConj_m(") && s.ends_with(')') => {
                let m: usize = s["DoubleConj_m(".len()..s.len() - 1].parse().unwrap();
                (make_double_conj_m(&mut a, m), 500_000u64, Some(30.0), false)
            }
            other => panic!("Unknown --case {}", other),
        };
        let mut r_cfg = rope_cfg.clone();
        r_cfg.fast_max_len = 8;
        r_cfg.cache_k = cache_k;
        let max_s = case_max_steps.unwrap_or(def_steps);
        let to = case_timeout_s.or(def_to);
        let dl = to.map(|s| Instant::now() + Duration::from_secs_f64(s));
        let c_cfg = EngineConfig {
            rope: r_cfg,
            accel: if torture_accel_disabled { AccelConfig::disabled() } else { accel },
            enable_cert_cache,
            closed_lam_opt: if cname == "Omega_100k" { false } else { closed_lam_opt },
            enable_orig_fast_start: use_l0_fs,
            enable_orig_bypass: true,
            enable_safe_eta: safe_eta,
            mirrored_eta: true,
            schedule: Schedule::Fifo,
        };
        let (st, _) = reduce_term(
            &a,
            root,
            Placement::AllApp,
            RootDemand::Nfrc,
            c_cfg,
            max_s,
            dl,
            false,
        )
        .unwrap();
        let ms = (st.wall_ns as f64) / 1e6;
        let b_dec = st.max_bit_len_exact.to_decimal_string();
        let b_bits = st.max_bit_len_exact.bit_len();
        let u_commits = st.u_commits;
        let dup_ann = st.dup_ann;
        let dup_comm = st.dup_comm;
        let strict_ram_ops = st.strict_ram_ops;
        let t_bk_u = st.t_bk_per_u();
        let t_bk_u_lg2 = st.t_bk_per_u_log2_sq();
        let transport_calls = st.transport_calls;
        let transport_ops = st.transport_ops;
        let transport_hits = st.transport_hits;
        let transport_conj_hits = st.transport_conj_hits;
        let transport_fallbacks = st.transport_fallbacks;
        let max_bit_height = st.max_bit_height;
        let live_cells_end = st.live_cells_end;
        let a3p_evals = st.a3p_evals;
        let halted = st.halted;
        let timed_out = st.timed_out;
        drop(st);
        let lr = live_ropes_count();
        let lb = live_bits_count();
        let lbig = live_bigs_count();
        println!(
            "{{\"engine\":\"ls10_bk_rs_v38\",\"name\":\"{}\",\"u_commits\":{},\"dup_ann\":{},\"dup_comm\":{},\"wall_ms\":{:.4},\"strict_ram_ops\":{},\"t_bk_per_u\":{:.4},\"t_bk_per_u_log2_sq\":{:.4},\"transport_calls\":{},\"transport_ops\":{},\"transport_hits\":{},\"transport_conj_hits\":{},\"transport_fallbacks\":{},\"max_bit_height\":{},\"max_bit_len_bits\":{},\"max_bit_len_digits\":{},\"max_bit_len\":\"{}\",\"live_cells_end\":{},\"a3p_evals\":{},\"halted\":{},\"timed_out\":{},\"leak_free\":{}}}",
            json_escape(&cname),
            u_commits,
            dup_ann,
            dup_comm,
            ms,
            strict_ram_ops,
            t_bk_u,
            t_bk_u_lg2,
            transport_calls,
            transport_ops,
            transport_hits,
            transport_conj_hits,
            transport_fallbacks,
            max_bit_height,
            b_bits,
            b_dec.len(),
            b_dec,
            live_cells_end,
            a3p_evals,
            halted,
            timed_out,
            lr == 0 && lb == 0 && lbig == 0,
        );
        return;
    }

    if let Some(tidx) = inspect_idx {
        let tests_path = Path::new(&suites_dir).join("tests");
        let txt = fs::read_to_string(&tests_path).expect("read tests");
        let cases = parse_test_file(&txt).expect("parse tests");
        let tc = &cases[tidx - 1];
        println!(
            "Inspecting test #{} [mode={} tarjan={:?} so_avl={} sym_iv={} pow={} cert={}]: [{}]",
            tidx,
            mode_tag,
            tarjan_mode,
            enable_single_owner_avl,
            enable_sym_intervals,
            enable_pow,
            enable_cert_cache,
            tc.label.trim()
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
                    "  halted={} wall={:.2}ms u={} ram/u={:.2} tjR={} soAvl={} ivH={} powJ={} certH={} evals={} calls={} ropes={} bits={}",
                    st.halted,
                    (st.wall_ns as f64) / 1e6,
                    st.u_commits,
                    st.t_bk_per_u(),
                    st.tarjan_rotations,
                    st.single_owner_rotations,
                    st.interval_hits,
                    st.pow_jumps,
                    st.cert_hits + st.cert_uf_hits,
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

    if run_torture {
        let t_accel = if torture_accel_disabled {
            AccelConfig::disabled()
        } else {
            accel
        };
        let (rows, chain_rows) = run_all_9_reviewer_torture_families(
            &rope_cfg,
            fast_max_len,
            enable_cert_cache,
            t_accel,
        );
        let mut tj = String::from("[");
        for (i, r) in rows.iter().enumerate() {
            if i > 0 {
                tj.push(',');
            }
            let ms = (r.stats.wall_ns as f64) / 1e6;
            let ns_u = (r.stats.wall_ns as f64) / (r.stats.u_commits.max(1) as f64);
            tj.push_str(&format!(
                "{{\"name\":\"{}\",\"variant\":\"{}\",\"cache_k\":{},\"safe_eta\":{},\"layer0_fs\":{},\"schedule\":\"{}\",\"u_commits\":{},\"dup_ann\":{},\"dup_comm\":{},\"wall_ms\":{:.3},\"ns_per_u\":{:.2},\"strict_ram_ops\":{},\"t_bk_per_u\":{:.4},\"t_bk_per_u_log2\":{:.4},\"t_bk_per_u_log2_sq\":{:.4},\"r_dq\":{},\"r_dq_per_u\":{:.4},\"words_read\":{},\"words_read_per_u\":{:.4},\"tarjan_rotations\":{},\"single_owner_rotations\":{},\"thompson_shifts\":{},\"interval_hits\":{},\"interval_inserts\":{},\"pow_nodes\":{},\"max_pow_exp\":{},\"pow_jumps\":{},\"repeat_nodes\":{},\"cert_hits\":{},\"cert_uf_hits\":{},\"transport_calls\":{},\"transport_ops\":{},\"transport_hits\":{},\"transport_conj_hits\":{},\"transport_fallbacks\":{},\"deque_head_hits\":{},\"deque_refills\":{},\"deque_cache_hits\":{},\"max_bit_height\":{},\"rope_build_ops\":{},\"eval_ops\":{},\"bits_ops\":{},\"total_alloc_ropes\":{},\"total_alloc_bits\":{},\"a3p_evals\":{},\"a3p_calls\":{},\"a3p_hits\":{},\"max_bit_len\":{},\"max_bit_len_bits\":{},\"max_bit_len_digits\":{},\"max_bit_len_exact\":\"{}\",\"live_cells_end\":{},\"halted\":{}}}",
                json_escape(&r.name),
                json_escape(&r.variant),
                r.cache_k,
                r.safe_eta,
                r.layer0_fs,
                json_escape(&r.schedule),
                r.stats.u_commits,
                r.stats.dup_ann,
                r.stats.dup_comm,
                ms,
                ns_u,
                r.stats.strict_ram_ops,
                r.stats.t_bk_per_u(),
                r.stats.t_bk_per_u_log2(),
                r.stats.t_bk_per_u_log2_sq(),
                r.stats.resolved_records,
                r.stats.r_dq_per_u(),
                r.stats.words_read,
                r.stats.words_read_per_u(),
                r.stats.tarjan_rotations,
                r.stats.single_owner_rotations,
                r.stats.thompson_shifts,
                r.stats.interval_hits,
                r.stats.interval_inserts,
                r.stats.pow_nodes_created,
                r.stats.max_pow_exp,
                r.stats.pow_jumps,
                r.stats.repeat_nodes,
                r.stats.cert_hits,
                r.stats.cert_uf_hits,
                r.stats.transport_calls,
                r.stats.transport_ops,
                r.stats.transport_hits,
                r.stats.transport_conj_hits,
                r.stats.transport_fallbacks,
                r.stats.deque_head_hits,
                r.stats.deque_refills,
                r.stats.deque_cache_hits,
                r.stats.max_bit_height,
                r.stats.rope_build_ops,
                r.stats.eval_ops,
                r.stats.bits_ops,
                r.stats.total_alloc_ropes,
                r.stats.total_alloc_bits,
                r.stats.a3p_evals,
                r.stats.a3p_calls,
                r.stats.a3p_hits,
                r.stats.max_bit_len,
                r.stats.max_bit_len_exact.bit_len(),
                r.stats.max_bit_len_exact.to_decimal_string().len(),
                r.stats.max_bit_len_exact,
                r.stats.live_cells_end,
                r.stats.halted,
            ));
        }
        tj.push(']');
        json_parts.push(format!("\"scoreboard_5_torture\":{}", tj));

        let mut cj = String::from("[");
        for (i, c) in chain_rows.iter().enumerate() {
            if i > 0 {
                cj.push(',');
            }
            cj.push_str(&format!(
                "{{\"chain\":\"{}\",\"k\":{},\"mode\":\"{}\",\"depth_before\":{},\"depth_after\":{},\"calls_per_q\":{:.3},\"ram_per_q\":{:.3},\"tarjan_rots\":{},\"so_rots\":{},\"iv_hits\":{},\"ms\":{:.3}}}",
                json_escape(&c.chain),
                c.k,
                json_escape(&c.mode),
                c.depth_before,
                c.depth_after,
                c.calls_per_q,
                c.ram_per_q,
                c.tarjan_rots,
                c.so_rots,
                c.iv_hits,
                c.ms,
            ));
        }
        cj.push(']');
        json_parts.push(format!("\"r_chain_tarjan_vs_avl\":{}", cj));
    }

    if run_ladders {
        let mut ladder_rows = Vec::new();
        let mut ladder_cases: Vec<(String, TermArena, TermId)> = Vec::new();
        for &k in &[4usize, 8, 12, 16, 20, 24] {
            let mut a = TermArena::new();
            let r = make_min_b68f0_lin(&mut a, k);
            ladder_cases.push((format!("Min_B68F0_Lin({})", k), a, r));
        }
        for &m in &[1usize, 2, 3, 4, 5] {
            let mut a = TermArena::new();
            let r = make_double_conj_m(&mut a, m);
            ladder_cases.push((format!("DoubleConj_m({})", m), a, r));
        }
        println!(
            "\n=== LADDER BENCHMARKS (v3.8, cache_k={}, ovf={}, fast_max_len={}, hc={}, lcp={}, suf={}) ===",
            cache_k, overflow_trie, fast_max_len, enable_hash_cons, enable_boundary_lcp, enable_suffix_strip
        );
        println!(
            "{:<18} | {:>5} | {:>9} | {:>9} | {:>8} | {:>8} | {:>7} | {:>6} | {:>6} | {:>6} | {:>5}",
            "Case", "u", "wall_ms", "eval_ops", "cat_miss", "ram_ops", "ram/u", "lcpC", "intH", "sufS", "halt"
        );
        for (name, arena, root) in &ladder_cases {
            let mut r_cfg = rope_cfg.clone();
            r_cfg.cache_k = cache_k;
            r_cfg.enable_overflow_trie = overflow_trie;
            r_cfg.fast_max_len = fast_max_len;
            let cfg = EngineConfig {
                rope: r_cfg,
                accel: AccelConfig::disabled(),
                enable_cert_cache,
                closed_lam_opt: false,
                enable_orig_fast_start: false,
                enable_orig_bypass: true,
                enable_safe_eta: false,
                mirrored_eta: true,
                schedule: Schedule::Fifo,
            };
            let mut best_ms = f64::MAX;
            let mut last_st = RunStats::default();
            let mut nf_hash: u64 = 0;
            for rep in 0..3 {
                let (st, rb) = reduce_term(
                    arena,
                    *root,
                    Placement::AllApp,
                    RootDemand::Nfrc,
                    cfg.clone(),
                    500_000,
                    Some(Instant::now() + Duration::from_secs(10)),
                    rep == 0,
                )
                .unwrap();
                let ms = (st.wall_ns as f64) / 1e6;
                if ms < best_ms {
                    best_ms = ms;
                }
                if rep == 0 {
                    if let Some((ra, rr)) = rb {
                        let s = ra.to_blc(rr);
                        let mut h: u64 = 14695981039346656037;
                        for b in s.bytes() {
                            h ^= b as u64;
                            h = h.wrapping_mul(1099511628211);
                        }
                        nf_hash = h;
                    }
                    last_st = st;
                }
                if ms > 500.0 {
                    break;
                }
            }
            let st = last_st;
            println!(
                "{:<18} | {:>5} | {:>9.3} | {:>9} | {:>8} | {:>8} | {:>7.1} | {:>6} | {:>6} | {:>6} | {:>5}",
                name,
                st.u_commits,
                best_ms,
                st.eval_ops,
                st.resolved_records,
                st.strict_ram_ops,
                st.t_bk_per_u(),
                st.lcp_cancels,
                st.intern_hits,
                st.suffix_strips,
                st.halted,
            );
            ladder_rows.push(format!(
                "{{\"name\":\"{}\",\"u\":{},\"wall_ms\":{:.4},\"eval_ops\":{},\"cat_misses\":{},\"strict_ram_ops\":{},\"ram_per_u\":{:.3},\"a3p_evals\":{},\"a3p_calls\":{},\"a3p_hits\":{},\"interval_hits\":{},\"interval_inserts\":{},\"pow_nodes\":{},\"pow_jumps\":{},\"thompson_shifts\":{},\"bg_mix_absorbs\":{},\"mirror_cancels\":{},\"lcp_cancels\":{},\"intern_hits\":{},\"conj_pow_folds\":{},\"suffix_strips\":{},\"suffix_strip_ops\":{},\"cache_evictions\":{},\"tarjan_rotations\":{},\"bits_ops\":{},\"rope_build_ops\":{},\"transport_fallbacks\":{},\"halted\":{},\"nf_hash\":\"{:016x}\"}}",
                json_escape(name),
                st.u_commits,
                best_ms,
                st.eval_ops,
                st.resolved_records,
                st.strict_ram_ops,
                st.t_bk_per_u(),
                st.a3p_evals,
                st.a3p_calls,
                st.a3p_hits,
                st.interval_hits,
                st.interval_inserts,
                st.pow_nodes_created,
                st.pow_jumps,
                st.thompson_shifts,
                st.bg_mix_absorbs,
                st.mirror_cancels,
                st.lcp_cancels,
                st.intern_hits,
                st.conj_pow_folds,
                st.suffix_strips,
                st.suffix_strip_ops,
                st.cache_evictions,
                st.tarjan_rotations,
                st.bits_ops,
                st.rope_build_ops,
                st.transport_fallbacks,
                st.halted,
                nf_hash,
            ));
        }
        json_parts.push(format!("\"ladders\":[{}]", ladder_rows.join(",")));
    }

    if run_probe_comm4_4 {
        println!(
            "\n=== CANDIDATE 101 (`ls10_bk_rs_v36`) EXTREME TITAN PROBE: Comm4_Sq(4) (timeout={:.1}s, max_steps={}) ===",
            comm4_timeout_s, comm4_max_steps
        );
        let mut a = TermArena::new();
        let r4 = make_comm4_sq(&mut a, 4);
        let mut r_cfg = rope_cfg.clone();
        r_cfg.fast_max_len = 8;
        r_cfg.cache_k = 8;
        let p_cfg = EngineConfig {
            rope: r_cfg,
            accel: AccelConfig::disabled(),
            enable_cert_cache: false,
            closed_lam_opt: true,
            enable_orig_fast_start: false,
            enable_orig_bypass: true,
            enable_safe_eta: false,
            mirrored_eta: true,
            schedule: Schedule::Fifo,
        };
        let t0 = Instant::now();
        let dl = t0 + Duration::from_secs_f64(comm4_timeout_s);
        let mut net = LS10Net::new(p_cfg);
        net.compile_term(&a, r4, Placement::AllApp, RootDemand::Nfrc);
        let chunk_size = 250_000u64;
        let mut ckpts: Vec<String> = Vec::new();
        while net.stats.u_commits < comm4_max_steps && !net.stats.halted && !net.stats.timed_out {
            let rem = comm4_max_steps - net.stats.u_commits;
            let step_lim = rem.min(chunk_size);
            net.run(step_lim, Some(dl)).unwrap();
            let ms = t0.elapsed().as_secs_f64() * 1000.0;
            let st = &net.stats;
            let b_bits = st.max_bit_len_exact.bit_len();
            let b_dec = st.max_bit_len_exact.to_decimal_string();
            println!(
                "  Comm4_Sq(4) | u={:>8} | {:>9.1} ms | ram/u={:>6.2} ram/ulog2={:>5.3} | bOps={:>10} eOps={:>10} | allocB={:>8} maxH={:>4} | tC={:>4} tOps={:>9} tH={:>7} tFb={} | maxB={}b ({}d) halt={} to={}",
                st.u_commits,
                ms,
                st.t_bk_per_u(),
                st.t_bk_per_u_log2_sq(),
                st.bits_ops,
                st.eval_ops,
                st.total_alloc_bits,
                st.max_bit_height,
                st.transport_calls,
                st.transport_ops,
                st.transport_hits,
                st.transport_fallbacks,
                b_bits,
                b_dec.len(),
                st.halted,
                st.timed_out,
            );
            ckpts.push(format!(
                "{{\"u_commits\":{},\"wall_ms\":{:.3},\"strict_ram_ops\":{},\"t_bk_per_u\":{:.4},\"t_bk_per_u_log2\":{:.4},\"t_bk_per_u_log2_sq\":{:.4},\"bits_ops\":{},\"eval_ops\":{},\"total_alloc_bits\":{},\"max_bit_height\":{},\"transport_calls\":{},\"transport_ops\":{},\"transport_hits\":{},\"transport_fallbacks\":{},\"max_bit_len_bits\":{},\"max_bit_len_digits\":{},\"halted\":{},\"timed_out\":{}}}",
                st.u_commits,
                ms,
                st.strict_ram_ops,
                st.t_bk_per_u(),
                st.t_bk_per_u_log2(),
                st.t_bk_per_u_log2_sq(),
                st.bits_ops,
                st.eval_ops,
                st.total_alloc_bits,
                st.max_bit_height,
                st.transport_calls,
                st.transport_ops,
                st.transport_hits,
                st.transport_fallbacks,
                b_bits,
                b_dec.len(),
                st.halted,
                st.timed_out,
            ));
            if Instant::now() >= dl {
                break;
            }
        }
        let total_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let st = &net.stats;
        let b_bits = st.max_bit_len_exact.bit_len();
        let b_dec = st.max_bit_len_exact.to_decimal_string();
        json_parts.push(format!(
            "\"comm4_sq4_probe\":{{\"name\":\"Comm4_Sq(4)\",\"variant\":\"v36_K8_trans\",\"timeout_s\":{:.1},\"max_steps\":{},\"u_commits\":{},\"wall_ms\":{:.3},\"strict_ram_ops\":{},\"t_bk_per_u\":{:.4},\"t_bk_per_u_log2\":{:.4},\"t_bk_per_u_log2_sq\":{:.4},\"rope_build_ops\":{},\"eval_ops\":{},\"bits_ops\":{},\"total_alloc_ropes\":{},\"total_alloc_bits\":{},\"max_bit_height\":{},\"thompson_shifts\":{},\"transport_calls\":{},\"transport_ops\":{},\"transport_hits\":{},\"transport_conj_hits\":{},\"transport_fallbacks\":{},\"deque_head_hits\":{},\"deque_refills\":{},\"deque_cache_hits\":{},\"max_bit_len_bits\":{},\"max_bit_len_digits\":{},\"max_bit_len_exact\":\"{}\",\"live_cells_end\":{},\"halted\":{},\"timed_out\":{},\"checkpoints\":[{}]}}",
            comm4_timeout_s,
            comm4_max_steps,
            st.u_commits,
            total_ms,
            st.strict_ram_ops,
            st.t_bk_per_u(),
            st.t_bk_per_u_log2(),
            st.t_bk_per_u_log2_sq(),
            st.rope_build_ops,
            st.eval_ops,
            st.bits_ops,
            st.total_alloc_ropes,
            st.total_alloc_bits,
            st.max_bit_height,
            st.thompson_shifts,
            st.transport_calls,
            st.transport_ops,
            st.transport_hits,
            st.transport_conj_hits,
            st.transport_fallbacks,
            st.deque_head_hits,
            st.deque_refills,
            st.deque_cache_hits,
            b_bits,
            b_dec.len(),
            b_dec,
            st.live_cells_end,
            st.halted,
            st.timed_out,
            ckpts.join(","),
        ));
        drop(net);
    }

    let lr = live_ropes_count();
    let lb = live_bits_count();
    let lbig = live_bigs_count();
    println!(
        "\n=== POST-RUN GC CHECK: live_ropes = {}, live_bits = {}, live_bigs = {} ===",
        lr, lb, lbig
    );
    assert_eq!(lr, 0, "POST-RUN ROPE LEAK: {}", lr);
    assert_eq!(lb, 0, "POST-RUN BIT LEAK: {}", lb);
    assert_eq!(lbig, 0, "POST-RUN BIGUINT LEAK: {}", lbig);
    json_parts.push(format!(
        "\"post_run_gc\":{{\"live_ropes\":{},\"live_bits\":{},\"live_bigs\":{}}}",
        lr, lb, lbig
    ));

    if !json_out.is_empty() {
        let body = format!("{{\n  {}\n}}\n", json_parts.join(",\n  "));
        fs::write(&json_out, body).expect("write json_out");
        println!("Wrote JSON results to {}", json_out);
    }
}
