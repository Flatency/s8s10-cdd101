//! CLI Runner & Multi-Core Benchmark Suite for `in4in_fused_rs` `v0.3.0` — Candidate 101 (`s8s10-cdd101`).

use std::env;
use std::fs;
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Instant;

use in4in_fused_rs::benchmarks::{
    make_comm4_sq, make_dead_fan, make_dist_k, make_evo_1034, make_fc_4step, make_multiquery,
    make_omega, make_omega_era, make_rc2_not_c2g, make_sq_alt_f0f1, make_unsafe_ls_btree,
};
use in4in_fused_rs::bigint::live_bigs_count;
use in4in_fused_rs::fast_layer0::{AccelConfig, Placement, RootDemand, Schedule as FastSchedule};
use in4in_fused_rs::layer0::{reduce_converged, ConvergedConfig, IN4INMachine, Schedule1T};
use in4in_fused_rs::layer1::L1Config;
use in4in_fused_rs::term::{parse_test_file, towerify_blc, TermArena, TermId, TestCase};

#[derive(Clone, Debug)]
struct BenchRunResult {
    name: String,
    mode: String,
    threads: usize,
    u_commits: u64,
    l0_silent: u64,
    l1_steps: u64,
    l1_per_u: f64,
    l1_per_u_log2: f64,
    l1_per_u_log2_sq: f64,
    wall_ms: f64,
    max_live_l0: usize,
    max_live_l1: usize,
    max_live_memo: usize,
    unreachable_online: usize,
    allocated_memo: u64,
    reclaimed_memo: u64,
    live_bigs_after: isize,
    leak_free: bool,
    cert_violations: u64,
    halted: bool,
    dup_ann: u64,
    dup_comm: u64,
    dup_lam: u64,
    dup_app: u64,
    max_bit_len_bits: u32,
    max_bit_len_digits: usize,
    max_bit_len: String,
    max_bit_height: u16,
    mt_dispatched: u64,
    mt_worker_exec: u64,
    mt_inline_fast: u64,
    max_concurrent_waits: usize,
    l0_steps_in_flight: u64,
    thompson_shifts: u64,
    era_steps: u64,
    transport_steps: u64,
    transport_lcp_steps: u64,
    transport_cache_hits: u64,
    transport_conj_hits: u64,
    transport_hash_rejects: u64,
    transport_fallbacks: u64,
    deque_head_hits: u64,
    deque_refills: u64,
    deque_cache_hits: u64,
    shortcut_installs: u64,
    shortcut_hits: u64,
    bbox_steps: u64,
}

impl BenchRunResult {
    fn to_json(&self) -> String {
        format!(
            concat!(
                "{{",
                "\"name\":\"{}\",\"mode\":\"{}\",\"threads\":{},",
                "\"u_commits\":{},\"l0_silent\":{},\"l1_steps\":{},",
                "\"l1_per_u\":{:.4},\"l1_per_u_log2\":{:.4},\"l1_per_u_log2_sq\":{:.4},",
                "\"wall_ms\":{:.4},\"max_live_l0\":{},\"max_live_l1\":{},\"max_live_memo\":{},",
                "\"unreachable_online\":{},\"allocated_memo\":{},\"reclaimed_memo\":{},",
                "\"live_bigs_after\":{},\"leak_free\":{},\"cert_violations\":{},\"halted\":{},",
                "\"dup_ann\":{},\"dup_comm\":{},\"dup_lam\":{},\"dup_app\":{},",
                "\"max_bit_len_bits\":{},\"max_bit_len_digits\":{},\"max_bit_len\":\"{}\",",
                "\"max_bit_height\":{},",
                "\"mt_dispatched\":{},\"mt_worker_exec\":{},\"mt_inline_fast\":{},",
                "\"max_concurrent_waits\":{},\"l0_steps_in_flight\":{},",
                "\"thompson_shifts\":{},\"era_steps\":{},",
                "\"transport_steps\":{},\"transport_lcp_steps\":{},\"transport_cache_hits\":{},",
                "\"transport_conj_hits\":{},\"transport_hash_rejects\":{},\"transport_fallbacks\":{},",
                "\"deque_head_hits\":{},\"deque_refills\":{},\"deque_cache_hits\":{},",
                "\"shortcut_installs\":{},\"shortcut_hits\":{},\"bbox_steps\":{}",
                "}}"
            ),
            self.name,
            self.mode,
            self.threads,
            self.u_commits,
            self.l0_silent,
            self.l1_steps,
            self.l1_per_u,
            self.l1_per_u_log2,
            self.l1_per_u_log2_sq,
            self.wall_ms,
            self.max_live_l0,
            self.max_live_l1,
            self.max_live_memo,
            self.unreachable_online,
            self.allocated_memo,
            self.reclaimed_memo,
            self.live_bigs_after,
            self.leak_free,
            self.cert_violations,
            self.halted,
            self.dup_ann,
            self.dup_comm,
            self.dup_lam,
            self.dup_app,
            self.max_bit_len_bits,
            self.max_bit_len_digits,
            self.max_bit_len,
            self.max_bit_height,
            self.mt_dispatched,
            self.mt_worker_exec,
            self.mt_inline_fast,
            self.max_concurrent_waits,
            self.l0_steps_in_flight,
            self.thompson_shifts,
            self.era_steps,
            self.transport_steps,
            self.transport_lcp_steps,
            self.transport_cache_hits,
            self.transport_conj_hits,
            self.transport_hash_rejects,
            self.transport_fallbacks,
            self.deque_head_hits,
            self.deque_refills,
            self.deque_cache_hits,
            self.shortcut_installs,
            self.shortcut_hits,
            self.bbox_steps,
        )
    }
}

fn run_single_bench(
    name: &str,
    arena: &TermArena,
    root: TermId,
    threads: usize,
    explicit_1t: bool,
    use_lifo: bool,
    max_commits: u64,
    max_wall_s: f64,
    do_online_audit: bool,
) -> BenchRunResult {
    let mut m = IN4INMachine::new(L1Config::default());
    m.compile_term(arena, root);
    let mode = if explicit_1t {
        let sched = if use_lifo {
            Schedule1T::LifoSync
        } else {
            Schedule1T::FifoSync
        };
        m.run_1t(sched, max_commits, max_wall_s);
        if use_lifo {
            "explicit_1t_lifo".to_string()
        } else {
            "explicit_1t".to_string()
        }
    } else if threads <= 1 {
        m.run_mt_sched(1, use_lifo, max_commits, max_wall_s);
        if use_lifo {
            "worker_1t_lifo".to_string()
        } else {
            "worker_1t".to_string()
        }
    } else {
        m.run_mt_sched(threads, use_lifo, max_commits, max_wall_s);
        if use_lifo {
            format!("worker_{}t_lifo", threads)
        } else {
            format!("worker_{}t", threads)
        }
    };
    let unreach = if do_online_audit {
        m.audit_live_reachability().unreachable_total
    } else {
        0
    };
    let u = m.stats.u_commits;
    let l1_steps_before_teardown = m.l1.stats.l1_steps;
    let max_bit_len_bits = m.l1.stats.max_bit_len.bit_len();
    let max_bit_len = m.l1.stats.max_bit_len.to_decimal_string();
    let max_bit_len_digits = max_bit_len.len();
    let max_bit_height = m.l1.stats.max_bit_height;
    let thompson_shifts = m.l1.stats.thompson_shifts;
    let era_steps = m.l1.stats.era_steps;
    let transport_steps = m.l1.stats.transport_steps;
    let transport_lcp_steps = m.l1.stats.transport_lcp_steps;
    let transport_cache_hits = m.l1.stats.transport_cache_hits;
    let transport_conj_hits = m.l1.stats.transport_conj_hits;
    let transport_hash_rejects = m.l1.stats.transport_hash_rejects;
    let transport_fallbacks = m.l1.stats.transport_fallbacks;
    let deque_head_hits = m.l1.stats.deque_head_hits;
    let deque_refills = m.l1.stats.deque_refills;
    let deque_cache_hits = m.l1.stats.deque_cache_hits;
    let shortcut_installs = m.l1.stats.shortcut_installs;
    let shortcut_hits = m.l1.stats.shortcut_hits;
    let bbox_steps = m.l1.stats.bbox_steps;
    let audit = m.teardown_and_audit_rc();

    let uf = (u.max(1)) as f64;
    let lg = (uf.max(2.0)).log2();
    let l1_per_u = (l1_steps_before_teardown as f64) / uf;
    let l1_per_u_log2 = l1_per_u / lg;
    let l1_per_u_log2_sq = l1_per_u / (lg * lg);

    BenchRunResult {
        name: name.to_string(),
        mode,
        threads: if explicit_1t { 1 } else { threads },
        u_commits: u,
        l0_silent: m.stats.l0_silent_steps,
        l1_steps: l1_steps_before_teardown,
        l1_per_u,
        l1_per_u_log2,
        l1_per_u_log2_sq,
        wall_ms: m.stats.wall_ms,
        max_live_l0: m.stats.max_live_l0,
        max_live_l1: audit.max_live_l1_agents,
        max_live_memo: audit.max_live_memo_cells,
        unreachable_online: unreach,
        allocated_memo: audit.allocated_memo_cells,
        reclaimed_memo: audit.reclaimed_memo_cells,
        live_bigs_after: audit.live_bigs_after_teardown,
        leak_free: audit.leak_free && audit.live_bigs_after_teardown == 0,
        cert_violations: m.stats.cert_violations,
        halted: m.stats.halted,
        dup_ann: m.stats.dup_ann,
        dup_comm: m.stats.dup_comm,
        dup_lam: m.stats.dup_lam,
        dup_app: m.stats.dup_app,
        max_bit_len_bits,
        max_bit_len_digits,
        max_bit_len,
        max_bit_height,
        mt_dispatched: m.stats.mt_dispatched_queries,
        mt_worker_exec: m.stats.mt_worker_executed_queries,
        mt_inline_fast: m.stats.mt_inline_fast_queries,
        max_concurrent_waits: m.stats.max_concurrent_wait_nodes,
        l0_steps_in_flight: m.stats.l0_steps_while_query_in_flight,
        thompson_shifts,
        era_steps,
        transport_steps,
        transport_lcp_steps,
        transport_cache_hits,
        transport_conj_hits,
        transport_hash_rejects,
        transport_fallbacks,
        deque_head_hits,
        deque_refills,
        deque_cache_hits,
        shortcut_installs,
        shortcut_hits,
        bbox_steps,
    }
}

#[derive(Clone, Debug)]
struct SuiteSummary {
    suite_name: String,
    threads: usize,
    total: usize,
    passed: usize,
    passed_beta_eta: usize,
    halted: usize,
    mismatches: usize,
    timeouts: usize,
    leaks: usize,
    layer0_completed: usize,
    layer0_fallback: usize,
    cert_violations: u64,
    total_u: u64,
    total_l1_steps: u64,
    max_live_memo: usize,
    wall_ms: f64,
}

impl SuiteSummary {
    fn to_json(&self) -> String {
        let uf = (self.total_u.max(1)) as f64;
        let lg = (uf.max(2.0)).log2();
        let l1_u = (self.total_l1_steps as f64) / uf;
        format!(
            concat!(
                "{{",
                "\"suite\":\"{}\",\"threads\":{},\"total\":{},\"passed\":{},\"passed_beta_eta\":{},\"halted\":{},",
                "\"mismatches\":{},\"timeouts\":{},\"leaks\":{},\"layer0_completed\":{},\"layer0_fallback\":{},",
                "\"cert_violations\":{},\"total_u\":{},\"total_l1_steps\":{},\"l1_per_u\":{:.4},\"l1_per_u_log2_sq\":{:.4},",
                "\"max_live_memo\":{},\"wall_ms\":{:.4}",
                "}}"
            ),
            self.suite_name,
            self.threads,
            self.total,
            self.passed,
            self.passed_beta_eta,
            self.halted,
            self.mismatches,
            self.timeouts,
            self.leaks,
            self.layer0_completed,
            self.layer0_fallback,
            self.cert_violations,
            self.total_u,
            self.total_l1_steps,
            l1_u,
            l1_u / (lg * lg),
            self.max_live_memo,
            self.wall_ms,
        )
    }
}

fn run_suite(
    suite_name: &str,
    cases: &[TestCase],
    uni_blc: Option<&str>,
    tower_height: usize,
    threads: usize,
    per_case_wall_s: f64,
    per_case_max_commits: u64,
    enable_layer0: bool,
) -> SuiteSummary {
    let t0 = Instant::now();
    let total = cases.len();
    let next_idx = Arc::new(AtomicUsize::new(0));
    let shared_cases = Arc::new(cases.to_vec());
    let shared_uni = uni_blc.map(|s| Arc::new(s.to_string()));
    #[derive(Default)]
    struct Agg {
        passed: usize,
        passed_beta_eta: usize,
        halted: usize,
        mismatches: usize,
        timeouts: usize,
        leaks: usize,
        l0_done: usize,
        l0_fb: usize,
        certs: u64,
        tot_u: u64,
        tot_l1: u64,
        max_memo: usize,
    }
    let agg = Arc::new(Mutex::new(Agg::default()));

    let run_worker = move |next_idx: Arc<AtomicUsize>,
                           shared_cases: Arc<Vec<TestCase>>,
                           shared_uni: Option<Arc<String>>,
                           agg: Arc<Mutex<Agg>>| {
        let mut loc = Agg::default();
        loop {
            let idx = next_idx.fetch_add(1, Ordering::Relaxed);
            if idx >= shared_cases.len() {
                break;
            }
            let tc = &shared_cases[idx];
            let src_owned;
            let src: &str = if tower_height > 0 {
                src_owned = towerify_blc(&tc.source, shared_uni.as_ref().unwrap(), tower_height);
                &src_owned
            } else {
                &tc.source
            };
            let (arena, root) = TermArena::parse_blc(src).expect("valid source BLC");
            let cfg = ConvergedConfig {
                l1: L1Config::default(),
                accel: AccelConfig::default(),
                enable_layer0_fast_start: enable_layer0,
                placement: Placement::AllLapp,
                root_demand: RootDemand::None,
                schedule: FastSchedule::DemandWalk,
                threads: 1,
            };
            match reduce_converged(&arena, root, cfg, per_case_max_commits, per_case_wall_s, true) {
                Ok(res) => {
                    loc.tot_u += res.stats.u_commits;
                    loc.tot_l1 += res.l1_stats.l1_steps;
                    loc.certs += res.stats.cert_violations;
                    if res.stats.layer0_completed {
                        loc.l0_done += 1;
                    }
                    if res.stats.layer0_fallback {
                        loc.l0_fb += 1;
                    }
                    if !res.audit.leak_free {
                        loc.leaks += 1;
                    }
                    if res.audit.max_live_memo_cells > loc.max_memo {
                        loc.max_memo = res.audit.max_live_memo_cells;
                    }
                    if res.stats.halted && !res.stats.timed_out {
                        loc.halted += 1;
                        if let Some((rb_arena, rb_root)) = res.readback {
                            let got_blc = rb_arena.to_blc(rb_root);
                            if got_blc == tc.normal {
                                loc.passed += 1;
                                loc.passed_beta_eta += 1;
                            } else if TermArena::eta_eq_blc(&got_blc, &tc.normal).unwrap_or(false) {
                                loc.passed_beta_eta += 1;
                            } else {
                                loc.mismatches += 1;
                            }
                        } else {
                            loc.mismatches += 1;
                        }
                    } else {
                        loc.timeouts += 1;
                    }
                }
                Err(_) => {
                    loc.mismatches += 1;
                }
            }
        }
        let mut g = agg.lock().unwrap();
        g.passed += loc.passed;
        g.passed_beta_eta += loc.passed_beta_eta;
        g.halted += loc.halted;
        g.mismatches += loc.mismatches;
        g.timeouts += loc.timeouts;
        g.leaks += loc.leaks;
        g.l0_done += loc.l0_done;
        g.l0_fb += loc.l0_fb;
        g.certs += loc.certs;
        g.tot_u += loc.tot_u;
        g.tot_l1 += loc.tot_l1;
        if loc.max_memo > g.max_memo {
            g.max_memo = loc.max_memo;
        }
    };

    if threads <= 1 {
        run_worker(next_idx, shared_cases, shared_uni, agg.clone());
    } else {
        let handles: Vec<_> = (0..threads)
            .map(|_| {
                let ni = next_idx.clone();
                let sc = shared_cases.clone();
                let su = shared_uni.clone();
                let ag = agg.clone();
                thread::Builder::new()
                    .stack_size(16 * 1024 * 1024)
                    .spawn(move || run_worker(ni, sc, su, ag))
                    .expect("spawn suite worker")
            })
            .collect();
        for h in handles {
            h.join().unwrap();
        }
    }

    let g = agg.lock().unwrap();
    SuiteSummary {
        suite_name: suite_name.to_string(),
        threads,
        total,
        passed: g.passed,
        passed_beta_eta: g.passed_beta_eta,
        halted: g.halted,
        mismatches: g.mismatches,
        timeouts: g.timeouts,
        leaks: g.leaks,
        layer0_completed: g.l0_done,
        layer0_fallback: g.l0_fb,
        cert_violations: g.certs,
        total_u: g.tot_u,
        total_l1_steps: g.tot_l1,
        max_live_memo: g.max_memo,
        wall_ms: t0.elapsed().as_secs_f64() * 1000.0,
    }
}

fn build_named_term(name: &str) -> Option<(TermArena, TermId, u64, f64, bool)> {
    let mut arena = TermArena::new();
    let (root, max_c, max_w, audit_online) = match name {
        "dist_12" => (make_dist_k(&mut arena, 12), 100_000, 0.0, false),
        "RC2^32" => (make_rc2_not_c2g(&mut arena, 32), 100_000, 0.0, false),
        "RC2^40" => (make_rc2_not_c2g(&mut arena, 40), 100_000, 0.0, false),
        "MultiQuery(16)" => (make_multiquery(&mut arena, 16), 100_000, 0.0, false),
        "MultiQuery(24)" => (make_multiquery(&mut arena, 24), 100_000, 0.0, false),
        "unsafe_LS_btree(32)" => (make_unsafe_ls_btree(&mut arena, 32), 200_000, 0.0, false),
        "SqAltF0F1(1)" => (make_sq_alt_f0f1(&mut arena, 1), 100_000, 0.0, false),
        "SqAltF0F1(2)" => (make_sq_alt_f0f1(&mut arena, 2), 100_000, 0.0, false),
        "SqAltF0F1(3)" => (make_sq_alt_f0f1(&mut arena, 3), 100_000, 0.0, false),
        "SqAltF0F1(4)" => (make_sq_alt_f0f1(&mut arena, 4), 200_000, 0.0, false),
        "SqAltF0F1(5)" => (make_sq_alt_f0f1(&mut arena, 5), 500_000, 0.0, false),
        "SqAltF0F1(6)" => (make_sq_alt_f0f1(&mut arena, 6), 5_000_000, 0.0, false),
        "Comm4_Sq(1)" => (make_comm4_sq(&mut arena, 1), 100_000, 0.0, false),
        "Comm4_Sq(2)" => (make_comm4_sq(&mut arena, 2), 200_000, 0.0, false),
        "Comm4_Sq(3)" => (make_comm4_sq(&mut arena, 3), 5_000_000, 0.0, false),
        "Comm4_Sq(4)" => (make_comm4_sq(&mut arena, 4), 1_000_000, 30.0, false),
        "evo_1034_50k" => (make_evo_1034(&mut arena), 50_000, 0.0, false),
        "Omega_100k" => (make_omega(&mut arena), 100_000, 0.0, true),
        "Omega_ERA_10k" => (make_omega_era(&mut arena), 10_000, 0.0, true),
        s if s.starts_with("DeadFan(") && s.ends_with(')') => {
            let k: usize = s["DeadFan(".len()..s.len() - 1].parse().ok()?;
            (make_dead_fan(&mut arena, k), 5_000_000, 0.0, false)
        }
        s if s.starts_with("FC") && s.ends_with("_4step") => {
            let r: usize = s["FC".len()..s.len() - "_4step".len()].parse().ok()?;
            (make_fc_4step(&mut arena, r), 5_000_000, 0.0, false)
        }
        _ => return None,
    };
    Some((arena, root, max_c, max_w, audit_online))
}

fn export_deadfan_suite(out_dir: &str) {
    fs::create_dir_all(out_dir).expect("create deadfan suite dir");
    let mut lines = String::new();
    // Exact normal form of `make_dead_fan(k)` (`SqAltF0F1(2)` PolClass::Mix + `L=2k` dead-fan chain)
    // is `λv a. v (λb. a (λc. b c))` = BLC `"0000011100001110000111010"` for every `k >= 1`!
    for k in [4usize, 8, 12, 16, 20, 24, 32, 64, 128] {
        let mut arena = TermArena::new();
        let root = make_dead_fan(&mut arena, k);
        let blc = arena.to_blc(root);
        lines.push_str(&format!("DeadFan({}): {} - 0000011100001110000111010\n", k, blc));
    }
    let p = Path::new(out_dir).join("tests");
    fs::write(&p, lines).expect("write deadfan tests file");
    println!("Exported DeadFan BLC suite to {}", p.display());
}

fn main() {
    // Run on a 32 MiB stack thread (100% safe `std::thread::Builder`) so deep `Comm4_Sq(4)`
    // (`height > 4,500`) never hits Windows' 1 MiB default main-thread stack limit.
    let h = thread::Builder::new()
        .name("in4in-main".into())
        .stack_size(32 * 1024 * 1024)
        .spawn(run_cli)
        .expect("spawn main thread");
    h.join().expect("main thread panicked");
}

fn run_cli() {
    let args: Vec<String> = env::args().collect();
    let mut bench_all = false;
    let mut suite_only = false;
    let mut suite_kind: Option<String> = None;
    let mut enable_layer0 = true;
    let mut tower2_limit: usize = 50;
    let mut threads_arg: usize = 1;
    let mut explicit_1t = false;
    let mut use_lifo = false;
    let mut single_case: Option<String> = None;
    let mut json_out: Option<String> = None;
    let mut export_deadfan: Option<String> = None;
    let mut max_commits_override: Option<u64> = None;
    let mut max_wall_override: Option<f64> = None;
    let mut repo_dir = String::from(
        r"d:\Documents\Google Gemini\Bookkeeping Research\research_auto_eta\dir8_strong_reduction_tests\repo",
    );
    let mut tests_limit: usize = 1197;
    let mut per_case_timeout: f64 = 5.0;
    let mut trials: usize = 1;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--bench-all" => bench_all = true,
            "--suite-only" => suite_only = true,
            "--suite" => {
                i += 1;
                suite_kind = Some(args[i].clone());
            }
            "--no-layer0" => enable_layer0 = false,
            "--tower2-limit" => {
                i += 1;
                tower2_limit = args[i].parse().expect("valid --tower2-limit");
            }
            "--explicit-1t" => explicit_1t = true,
            "--lifo" => use_lifo = true,
            "--threads" => {
                i += 1;
                threads_arg = args[i].parse().expect("valid --threads");
            }
            "--case" => {
                i += 1;
                single_case = Some(args[i].clone());
            }
            "--max-commits" => {
                i += 1;
                max_commits_override = Some(args[i].parse().expect("valid --max-commits"));
            }
            "--max-wall-s" => {
                i += 1;
                max_wall_override = Some(args[i].parse().expect("valid --max-wall-s"));
            }
            "--export-deadfan-suite" => {
                i += 1;
                export_deadfan = Some(args[i].clone());
            }
            "--json-out" => {
                i += 1;
                json_out = Some(args[i].clone());
            }
            "--repo" => {
                i += 1;
                repo_dir = args[i].clone();
            }
            "--tests-limit" => {
                i += 1;
                tests_limit = args[i].parse().expect("valid --tests-limit");
            }
            "--timeout" => {
                i += 1;
                per_case_timeout = args[i].parse().expect("valid --timeout");
            }
            "--trials" => {
                i += 1;
                trials = args[i].parse().expect("valid --trials");
            }
            other => {
                eprintln!("Unknown arg: {}", other);
                std::process::exit(1);
            }
        }
        i += 1;
    }

    if let Some(dir) = export_deadfan {
        export_deadfan_suite(&dir);
        return;
    }

    if let Some(cname) = single_case {
        let (arena, root, max_c, max_w, do_audit) =
            build_named_term(&cname).unwrap_or_else(|| panic!("Unknown case: {}", cname));
        let mc = max_commits_override.unwrap_or(max_c);
        let mw = max_wall_override.unwrap_or(max_w);
        let res = run_single_bench(
            &cname,
            &arena,
            root,
            threads_arg,
            explicit_1t,
            use_lifo,
            mc,
            mw,
            do_audit,
        );
        println!("{}", res.to_json());
        return;
    }

    if let Some(sk) = suite_kind {
        let s = match sk.as_str() {
            "tests_eal" => {
                let p = format!(r"{}\tests_eal", repo_dir);
                let txt = fs::read_to_string(&p).expect("read tests_eal");
                let cases = parse_test_file(&txt).expect("parse tests_eal");
                run_suite(
                    "tests_eal",
                    &cases,
                    None,
                    0,
                    threads_arg,
                    per_case_timeout,
                    u64::MAX,
                    enable_layer0,
                )
            }
            "tests" => {
                let p = format!(r"{}\tests", repo_dir);
                let txt = fs::read_to_string(&p).expect("read tests");
                let mut cases = parse_test_file(&txt).expect("parse tests");
                if cases.len() > tests_limit {
                    cases.truncate(tests_limit);
                }
                run_suite(
                    "tests",
                    &cases,
                    None,
                    0,
                    threads_arg,
                    per_case_timeout,
                    u64::MAX,
                    enable_layer0,
                )
            }
            "uni_tower2" => {
                let p = format!(r"{}\tests", repo_dir);
                let u = format!(r"{}\uni.blc", repo_dir);
                let txt = fs::read_to_string(&p).expect("read tests");
                let uni = fs::read_to_string(&u).expect("read uni.blc").trim().to_string();
                let mut cases = parse_test_file(&txt).expect("parse tests");
                if cases.len() > tower2_limit {
                    cases.truncate(tower2_limit);
                }
                run_suite(
                    "uni_tower2",
                    &cases,
                    Some(&uni),
                    2,
                    threads_arg,
                    per_case_timeout,
                    u64::MAX,
                    enable_layer0,
                )
            }
            other => panic!("Unknown --suite {} (use tests_eal|tests|uni_tower2)", other),
        };
        assert_eq!(live_bigs_count(), 0, "BigUInt leak detected after suite!");
        println!("{}", s.to_json());
        return;
    }

    if suite_only {
        let tests_path = format!(r"{}\tests", repo_dir);
        let tests_txt = fs::read_to_string(&tests_path).expect("read tests");
        let mut all_cases = parse_test_file(&tests_txt).expect("parse tests");
        if all_cases.len() > tests_limit {
            all_cases.truncate(tests_limit);
        }
        let s = run_suite(
            "tests",
            &all_cases,
            None,
            0,
            threads_arg,
            per_case_timeout,
            u64::MAX,
            enable_layer0,
        );
        println!("{}", s.to_json());
        return;
    }

    if !bench_all {
        println!("in4in_fused_rs v0.3.0 — Candidate 101 (s8s10-cdd101)");
        println!("Usage: in4in_fused_rs --bench-all [--json-out results.json] [--tests-limit N] [--timeout S]");
        println!("       in4in_fused_rs --suite tests_eal|tests|uni_tower2 [--threads 1|4] [--timeout S] [--repo DIR]");
        println!("       in4in_fused_rs --case <NAME> [--threads 1|2|4] [--explicit-1t] [--max-commits N] [--max-wall-s S]");
        println!("       in4in_fused_rs --export-deadfan-suite <DIR>");
        return;
    }

    let t_total = Instant::now();
    let bench_names = [
        "RC2^40",
        "MultiQuery(24)",
        "SqAltF0F1(1)",
        "SqAltF0F1(2)",
        "SqAltF0F1(3)",
        "SqAltF0F1(4)",
        "SqAltF0F1(5)",
        "SqAltF0F1(6)",
        "Comm4_Sq(1)",
        "Comm4_Sq(2)",
        "Comm4_Sq(3)",
        "Comm4_Sq(4)",
        "DeadFan(4)",
        "DeadFan(8)",
        "DeadFan(12)",
        "DeadFan(16)",
        "DeadFan(20)",
        "DeadFan(24)",
        "DeadFan(32)",
        "Omega_100k",
    ];

    let mut term_runs: Vec<BenchRunResult> = Vec::new();
    println!("=== Candidate 101 (s8s10-cdd101) — in4in_fused_rs v0.2.0 Multi-Core Benchmarks ===");
    println!(
        "{:<18} {:>10} {:>9} {:>10} {:>8} {:>7} {:>7} {:>6} {:>6} {:>6} {:>5}",
        "Case", "Mode", "u", "wall_ms", "L1/u", "maxB_b", "maxH", "tFb", "scHit", "halt", "leak0"
    );

    for &name in &bench_names {
        let (arena, root, max_c, max_w, do_audit) = build_named_term(name).unwrap();
        let thread_list: &[usize] = if name == "Comm4_Sq(4)" {
            &[1, 4]
        } else if name.starts_with("DeadFan(") {
            &[1, 4]
        } else {
            &[1, 2, 4]
        };
        for &th in thread_list {
            let n = if name == "Comm4_Sq(4)" || name == "Comm4_Sq(3)" || name == "SqAltF0F1(6)" {
                1
            } else {
                trials.max(1)
            };
            let mut runs: Vec<BenchRunResult> = Vec::with_capacity(n);
            for _ in 0..n {
                runs.push(run_single_bench(
                    name, &arena, root, th, false, false, max_c, max_w, do_audit,
                ));
            }
            runs.sort_by(|a, b| a.wall_ms.partial_cmp(&b.wall_ms).unwrap());
            let r = runs.remove(runs.len() / 2);
            println!(
                "{:<18} {:>10} {:>9} {:>10.2} {:>8.2} {:>7} {:>7} {:>6} {:>6} {:>6} {:>5}",
                r.name,
                r.mode,
                r.u_commits,
                r.wall_ms,
                r.l1_per_u,
                r.max_bit_len_bits,
                r.max_bit_height,
                r.transport_fallbacks,
                r.shortcut_hits,
                r.halted,
                r.leak_free
            );
            term_runs.push(r);
        }
    }

    // Run tests_eal (532) across 1T & 4T
    let mut suite_runs: Vec<SuiteSummary> = Vec::new();
    let eal_path = format!(r"{}\tests_eal", repo_dir);
    if let Ok(eal_txt) = fs::read_to_string(&eal_path) {
        let eal_cases = parse_test_file(&eal_txt).expect("parse tests_eal");
        println!("\n--- Suite: tests_eal ({} cases) ---", eal_cases.len());
        for &th in &[1usize, 4usize] {
            let s = run_suite(
                "tests_eal",
                &eal_cases,
                None,
                0,
                th,
                per_case_timeout,
                u64::MAX,
                enable_layer0,
            );
            println!(
                "tests_eal {}T: {}/{} pass (L0={}/{}), {} leaks, {} certs, wall={:.2} ms, L1/u={:.2}",
                th,
                s.passed,
                s.total,
                s.layer0_completed,
                s.total,
                s.leaks,
                s.cert_violations,
                s.wall_ms,
                (s.total_l1_steps as f64) / (s.total_u.max(1) as f64)
            );
            suite_runs.push(s);
        }
    }

    // Run tests subset across 1T & 4T
    let tests_path = format!(r"{}\tests", repo_dir);
    if let Ok(tests_txt) = fs::read_to_string(&tests_path) {
        let mut all_cases = parse_test_file(&tests_txt).expect("parse tests");
        if all_cases.len() > tests_limit {
            all_cases.truncate(tests_limit);
        }
        println!(
            "\n--- Suite: tests ({} cases, timeout={}s) ---",
            all_cases.len(),
            per_case_timeout
        );
        for &th in &[1usize, 4usize] {
            let s = run_suite(
                "tests",
                &all_cases,
                None,
                0,
                th,
                per_case_timeout,
                u64::MAX,
                enable_layer0,
            );
            println!(
                "tests ({}) {}T: {}/{} pass (eta {}/{}, L0={}, fb={}, {} timeouts), {} leaks, wall={:.2} ms",
                all_cases.len(),
                th,
                s.passed,
                s.total,
                s.passed_beta_eta,
                s.total,
                s.layer0_completed,
                s.layer0_fallback,
                s.timeouts,
                s.leaks,
                s.wall_ms
            );
            suite_runs.push(s);
        }
    }

    let final_live_bigs = live_bigs_count();
    let total_wall_s = t_total.elapsed().as_secs_f64();
    println!(
        "\nPOST-RUN AUDIT: live_bigs={} | Total benchmark wall time: {:.2} s",
        final_live_bigs, total_wall_s
    );
    assert_eq!(final_live_bigs, 0, "BigUInt leak detected!");

    if let Some(out_path) = json_out {
        let term_json: Vec<String> = term_runs.iter().map(|r| r.to_json()).collect();
        let suite_json: Vec<String> = suite_runs.iter().map(|s| s.to_json()).collect();
        let full_json = format!(
            "{{\n  \"project\": \"Candidate 101 (s8s10-cdd101) — Sprint 26 Track 26A: in4in_fused_rs v0.2.0\",\n  \"total_wall_s\": {:.4},\n  \"final_live_bigs\": {},\n  \"term_benchmarks\": [\n    {}\n  ],\n  \"suite_benchmarks\": [\n    {}\n  ]\n}}\n",
            total_wall_s,
            final_live_bigs,
            term_json.join(",\n    "),
            suite_json.join(",\n    "),
        );
        fs::write(&out_path, full_json).expect("write results.json");
        println!("Wrote JSON results to {}", out_path);
    }
}
