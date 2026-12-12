//! CLI Runner & Multi-Core Benchmark Suite for `in4in_fused_rs` — Candidate 101 (`s8s10-cdd101`).

use std::env;
use std::fs;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Instant;

use in4in_fused_rs::benchmarks::{
    make_comm4_sq, make_dist_k, make_evo_1034, make_multiquery, make_omega, make_omega_era,
    make_rc2_not_c2g, make_sq_alt_f0f1, make_unsafe_ls_btree,
};
use in4in_fused_rs::layer0::{IN4INMachine, Schedule1T};
use in4in_fused_rs::layer1::L1Config;
use in4in_fused_rs::term::{parse_test_file, TermArena, TermId, TestCase};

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
    leak_free: bool,
    cert_violations: u64,
    halted: bool,
    dup_ann: u64,
    dup_comm: u64,
    max_bit_len: String,
    mt_dispatched: u64,
    mt_worker_exec: u64,
    mt_inline_fast: u64,
    max_concurrent_waits: usize,
    l0_steps_in_flight: u64,
    thompson_shifts: u64,
    era_steps: u64,
    transport_lcp_steps: u64,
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
                "\"leak_free\":{},\"cert_violations\":{},\"halted\":{},",
                "\"dup_ann\":{},\"dup_comm\":{},\"max_bit_len\":\"{}\",",
                "\"mt_dispatched\":{},\"mt_worker_exec\":{},\"mt_inline_fast\":{},",
                "\"max_concurrent_waits\":{},\"l0_steps_in_flight\":{},",
                "\"thompson_shifts\":{},\"era_steps\":{},\"transport_lcp_steps\":{}",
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
            self.leak_free,
            self.cert_violations,
            self.halted,
            self.dup_ann,
            self.dup_comm,
            self.max_bit_len,
            self.mt_dispatched,
            self.mt_worker_exec,
            self.mt_inline_fast,
            self.max_concurrent_waits,
            self.l0_steps_in_flight,
            self.thompson_shifts,
            self.era_steps,
            self.transport_lcp_steps,
        )
    }
}

fn run_single_bench(
    name: &str,
    arena: &TermArena,
    root: TermId,
    threads: usize,
    explicit_1t: bool,
    max_commits: u64,
    max_wall_s: f64,
    do_online_audit: bool,
) -> BenchRunResult {
    let mut m = IN4INMachine::new(L1Config::default());
    m.compile_term(arena, root);
    let mode = if explicit_1t {
        m.run_1t(Schedule1T::FifoSync, max_commits, max_wall_s);
        "explicit_1t".to_string()
    } else if threads <= 1 {
        m.run_mt(1, max_commits, max_wall_s);
        "worker_1t".to_string()
    } else {
        m.run_mt(threads, max_commits, max_wall_s);
        format!("worker_{}t", threads)
    };
    let unreach = if do_online_audit {
        m.audit_live_reachability().unreachable_total
    } else {
        0
    };
    let u = m.stats.u_commits;
    let l1_steps_before_teardown = m.l1.stats.l1_steps;
    let max_bit_len = m.l1.stats.max_bit_len.to_decimal_string();
    let thompson_shifts = m.l1.stats.thompson_shifts;
    let era_steps = m.l1.stats.era_steps;
    let transport_lcp_steps = m.l1.stats.transport_lcp_steps;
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
        leak_free: audit.leak_free,
        cert_violations: m.stats.cert_violations,
        halted: m.stats.halted,
        dup_ann: m.stats.dup_ann,
        dup_comm: m.stats.dup_comm,
        max_bit_len,
        mt_dispatched: m.stats.mt_dispatched_queries,
        mt_worker_exec: m.stats.mt_worker_executed_queries,
        mt_inline_fast: m.stats.mt_inline_fast_queries,
        max_concurrent_waits: m.stats.max_concurrent_wait_nodes,
        l0_steps_in_flight: m.stats.l0_steps_while_query_in_flight,
        thompson_shifts,
        era_steps,
        transport_lcp_steps,
    }
}

#[derive(Clone, Debug)]
struct SuiteSummary {
    suite_name: String,
    threads: usize,
    total: usize,
    passed: usize,
    halted: usize,
    mismatches: usize,
    timeouts: usize,
    leaks: usize,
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
                "\"suite\":\"{}\",\"threads\":{},\"total\":{},\"passed\":{},\"halted\":{},",
                "\"mismatches\":{},\"timeouts\":{},\"leaks\":{},\"cert_violations\":{},",
                "\"total_u\":{},\"total_l1_steps\":{},\"l1_per_u\":{:.4},\"l1_per_u_log2_sq\":{:.4},",
                "\"max_live_memo\":{},\"wall_ms\":{:.4}",
                "}}"
            ),
            self.suite_name,
            self.threads,
            self.total,
            self.passed,
            self.halted,
            self.mismatches,
            self.timeouts,
            self.leaks,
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
    threads: usize,
    per_case_wall_s: f64,
    per_case_max_commits: u64,
    all_lapp: bool,
) -> SuiteSummary {
    let t0 = Instant::now();
    let total = cases.len();
    let next_idx = Arc::new(AtomicUsize::new(0));
    let shared_cases = Arc::new(cases.to_vec());
    let agg = Arc::new(Mutex::new((0usize, 0usize, 0usize, 0usize, 0usize, 0u64, 0u64, 0u64, 0usize)));

    let run_worker = move |next_idx: Arc<AtomicUsize>,
                           shared_cases: Arc<Vec<TestCase>>,
                           agg: Arc<Mutex<(usize, usize, usize, usize, usize, u64, u64, u64, usize)>>| {
        let mut passed = 0usize;
        let mut halted = 0usize;
        let mut mismatches = 0usize;
        let mut timeouts = 0usize;
        let mut leaks = 0usize;
        let mut certs = 0u64;
        let mut tot_u = 0u64;
        let mut tot_l1 = 0u64;
        let mut max_memo = 0usize;

        loop {
            let idx = next_idx.fetch_add(1, Ordering::Relaxed);
            if idx >= shared_cases.len() {
                break;
            }
            let tc = &shared_cases[idx];
            let (arena, root) = TermArena::parse_blc(&tc.source).expect("valid source BLC");
            let mut m = IN4INMachine::new(L1Config::default());
            m.use_demand_prio = all_lapp;
            m.compile_term_with_placement(&arena, root, all_lapp);
            m.run_mt(1, per_case_max_commits, per_case_wall_s);
            tot_u += m.stats.u_commits;
            tot_l1 += m.l1.stats.l1_steps;
            certs += m.stats.cert_violations;
            if m.stats.halted {
                halted += 1;
                match m.readback(500_000) {
                    Ok((rb_arena, rb_root)) => {
                        let (exp_arena, exp_root) =
                            TermArena::parse_blc(&tc.normal).expect("valid normal BLC");
                        if TermArena::alpha_eq(&rb_arena, rb_root, &exp_arena, exp_root) {
                            passed += 1;
                        } else {
                            mismatches += 1;
                        }
                    }
                    Err(_) => {
                        mismatches += 1;
                    }
                }
            } else {
                timeouts += 1;
            }
            let audit = m.teardown_and_audit_rc();
            if !audit.leak_free {
                leaks += 1;
            }
            if audit.max_live_memo_cells > max_memo {
                max_memo = audit.max_live_memo_cells;
            }
        }
        let mut g = agg.lock().unwrap();
        g.0 += passed;
        g.1 += halted;
        g.2 += mismatches;
        g.3 += timeouts;
        g.4 += leaks;
        g.5 += certs;
        g.6 += tot_u;
        g.7 += tot_l1;
        if max_memo > g.8 {
            g.8 = max_memo;
        }
    };

    if threads <= 1 {
        run_worker(next_idx, shared_cases, agg.clone());
    } else {
        let handles: Vec<_> = (0..threads)
            .map(|_| {
                let ni = next_idx.clone();
                let sc = shared_cases.clone();
                let ag = agg.clone();
                thread::spawn(move || run_worker(ni, sc, ag))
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
        passed: g.0,
        halted: g.1,
        mismatches: g.2,
        timeouts: g.3,
        leaks: g.4,
        cert_violations: g.5,
        total_u: g.6,
        total_l1_steps: g.7,
        max_live_memo: g.8,
        wall_ms: t0.elapsed().as_secs_f64() * 1000.0,
    }
}

fn build_named_term(name: &str) -> Option<(TermArena, TermId, u64, bool)> {
    let mut arena = TermArena::new();
    let (root, max_c, audit_online) = match name {
        "dist_12" => (make_dist_k(&mut arena, 12), 100_000, false),
        "RC2^32" => (make_rc2_not_c2g(&mut arena, 32), 100_000, false),
        "RC2^40" => (make_rc2_not_c2g(&mut arena, 40), 100_000, false),
        "MultiQuery(16)" => (make_multiquery(&mut arena, 16), 100_000, false),
        "MultiQuery(24)" => (make_multiquery(&mut arena, 24), 100_000, false),
        "unsafe_LS_btree(32)" => (make_unsafe_ls_btree(&mut arena, 32), 200_000, false),
        "SqAltF0F1(1)" => (make_sq_alt_f0f1(&mut arena, 1), 100_000, false),
        "SqAltF0F1(2)" => (make_sq_alt_f0f1(&mut arena, 2), 100_000, false),
        "SqAltF0F1(3)" => (make_sq_alt_f0f1(&mut arena, 3), 100_000, false),
        "SqAltF0F1(4)" => (make_sq_alt_f0f1(&mut arena, 4), 200_000, false),
        "SqAltF0F1(5)" => (make_sq_alt_f0f1(&mut arena, 5), 500_000, false),
        "Comm4_Sq(1)" => (make_comm4_sq(&mut arena, 1), 100_000, false),
        "Comm4_Sq(2)" => (make_comm4_sq(&mut arena, 2), 200_000, false),
        "evo_1034_50k" => (make_evo_1034(&mut arena), 50_000, false),
        "Omega_100k" => (make_omega(&mut arena), 100_000, true),
        "Omega_ERA_10k" => (make_omega_era(&mut arena), 10_000, true),
        _ => return None,
    };
    Some((arena, root, max_c, audit_online))
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut bench_all = false;
    let mut suite_only = false;
    let mut threads_arg: usize = 1;
    let mut explicit_1t = false;
    let mut single_case: Option<String> = None;
    let mut json_out: Option<String> = None;
    let mut repo_dir = String::from(
        r"d:\Documents\Google Gemini\Bookkeeping Research\research_auto_eta\dir8_strong_reduction_tests\repo",
    );
    let mut tests_limit: usize = 1197;
    let mut per_case_timeout: f64 = 5.0;
    let mut trials: usize = 3;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--bench-all" => bench_all = true,
            "--suite-only" => suite_only = true,
            "--explicit-1t" => explicit_1t = true,
            "--threads" => {
                i += 1;
                threads_arg = args[i].parse().expect("valid --threads");
            }
            "--case" => {
                i += 1;
                single_case = Some(args[i].clone());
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

    if let Some(cname) = single_case {
        let (arena, root, max_c, do_audit) =
            build_named_term(&cname).unwrap_or_else(|| panic!("Unknown case: {}", cname));
        let res = run_single_bench(&cname, &arena, root, threads_arg, explicit_1t, max_c, 0.0, do_audit);
        println!("{}", res.to_json());
        return;
    }

    if suite_only {
        let tests_path = format!(r"{}\tests", repo_dir);
        let tests_txt = fs::read_to_string(&tests_path).expect("read tests");
        let mut all_cases = parse_test_file(&tests_txt).expect("parse tests");
        if all_cases.len() > tests_limit {
            all_cases.truncate(tests_limit);
        }
        let s = run_suite("tests", &all_cases, threads_arg, per_case_timeout, 10_000_000, true);
        println!("{}", s.to_json());
        return;
    }

    if !bench_all {
        println!("in4in_fused_rs — Candidate 101 (s8s10-cdd101)");
        println!("Usage: in4in_fused_rs --bench-all [--json-out results.json] [--tests-limit N] [--timeout S]");
        println!("       in4in_fused_rs --case <NAME> [--threads 1|2|4] [--explicit-1t]");
        return;
    }

    let t_total = Instant::now();
    let bench_names = [
        "dist_12",
        "RC2^40",
        "MultiQuery(24)",
        "unsafe_LS_btree(32)",
        "SqAltF0F1(1)",
        "SqAltF0F1(2)",
        "SqAltF0F1(3)",
        "SqAltF0F1(4)",
        "SqAltF0F1(5)",
        "Comm4_Sq(1)",
        "Comm4_Sq(2)",
        "evo_1034_50k",
        "Omega_100k",
        "Omega_ERA_10k",
    ];

    let mut term_runs: Vec<BenchRunResult> = Vec::new();
    println!("=== Candidate 101 (s8s10-cdd101) — in4in_fused_rs Multi-Core Benchmarks ===");
    println!(
        "{:<22} {:>11} {:>8} {:>10} {:>9} {:>9} {:>9} {:>8} {:>6}",
        "Case", "Mode", "u", "wall_ms", "L1/u", "L1/ulog2^2", "maxMemo", "wExec", "leak0"
    );

    for &name in &bench_names {
        let (arena, root, max_c, do_audit) = build_named_term(name).unwrap();
        let run_median = |th: usize, exp1t: bool| -> BenchRunResult {
            let n = trials.max(1);
            let mut runs: Vec<BenchRunResult> = Vec::with_capacity(n);
            for _ in 0..n {
                runs.push(run_single_bench(name, &arena, root, th, exp1t, max_c, 0.0, do_audit));
            }
            runs.sort_by(|a, b| a.wall_ms.partial_cmp(&b.wall_ms).unwrap());
            runs.remove(runs.len() / 2)
        };
        if matches!(
            name,
            "Omega_100k" | "Omega_ERA_10k" | "dist_12" | "RC2^40" | "SqAltF0F1(4)" | "Comm4_Sq(2)"
        ) {
            let r_exp = run_median(1, true);
            println!(
                "{:<22} {:>11} {:>8} {:>10.3} {:>9.2} {:>9.3} {:>9} {:>8} {:>6}",
                r_exp.name,
                r_exp.mode,
                r_exp.u_commits,
                r_exp.wall_ms,
                r_exp.l1_per_u,
                r_exp.l1_per_u_log2_sq,
                r_exp.max_live_memo,
                r_exp.mt_worker_exec,
                r_exp.leak_free
            );
            term_runs.push(r_exp);
        }
        for &th in &[1usize, 2usize, 4usize] {
            let r = run_median(th, false);
            println!(
                "{:<22} {:>11} {:>8} {:>10.3} {:>9.2} {:>9.3} {:>9} {:>8} {:>6}",
                r.name,
                r.mode,
                r.u_commits,
                r.wall_ms,
                r.l1_per_u,
                r.l1_per_u_log2_sq,
                r.max_live_memo,
                r.mt_worker_exec,
                r.leak_free
            );
            term_runs.push(r);
        }
    }

    // Run tests_eal (532) across 1T, 2T, 4T
    let mut suite_runs: Vec<SuiteSummary> = Vec::new();
    let eal_path = format!(r"{}\tests_eal", repo_dir);
    if let Ok(eal_txt) = fs::read_to_string(&eal_path) {
        let eal_cases = parse_test_file(&eal_txt).expect("parse tests_eal");
        println!("\n--- Suite: tests_eal ({} cases) ---", eal_cases.len());
        for &th in &[1usize, 2usize, 4usize] {
            let s = run_suite("tests_eal", &eal_cases, th, per_case_timeout, 5_000_000, false);
            println!(
                "tests_eal {}T: {}/{} pass, {} leaks, {} certs, wall={:.2} ms, L1/u={:.2}",
                th,
                s.passed,
                s.total,
                s.leaks,
                s.cert_violations,
                s.wall_ms,
                (s.total_l1_steps as f64) / (s.total_u.max(1) as f64)
            );
            suite_runs.push(s);
        }
    }

    // Run tests (up to tests_limit) across 1T, 2T, 4T
    let tests_path = format!(r"{}\tests", repo_dir);
    if let Ok(tests_txt) = fs::read_to_string(&tests_path) {
        let mut all_cases = parse_test_file(&tests_txt).expect("parse tests");
        if all_cases.len() > tests_limit {
            all_cases.truncate(tests_limit);
        }
        println!("\n--- Suite: tests ({} cases, timeout={}s) ---", all_cases.len(), per_case_timeout);
        for &th in &[1usize, 2usize, 4usize] {
            let s = run_suite("tests", &all_cases, th, per_case_timeout, 10_000_000, true);
            println!(
                "tests ({}) {}T: {}/{} pass ({} halted, {} mismatches, {} timeouts), {} leaks, wall={:.2} ms",
                all_cases.len(),
                th,
                s.passed,
                s.total,
                s.halted,
                s.mismatches,
                s.timeouts,
                s.leaks,
                s.wall_ms
            );
            suite_runs.push(s);
        }
    }

    let total_wall_s = t_total.elapsed().as_secs_f64();
    println!("\nTotal benchmark wall time: {:.2} s", total_wall_s);

    if let Some(out_path) = json_out {
        let term_json: Vec<String> = term_runs.iter().map(|r| r.to_json()).collect();
        let suite_json: Vec<String> = suite_runs.iter().map(|s| s.to_json()).collect();
        let full_json = format!(
            "{{\n  \"project\": \"Candidate 101 (s8s10-cdd101) — Sprint 23 Track 23A: in4in_fused_rs\",\n  \"total_wall_s\": {:.4},\n  \"term_benchmarks\": [\n    {}\n  ],\n  \"suite_benchmarks\": [\n    {}\n  ]\n}}\n",
            total_wall_s,
            term_json.join(",\n    "),
            suite_json.join(",\n    "),
        );
        fs::write(&out_path, full_json).expect("write results.json");
        println!("Wrote JSON results to {}", out_path);
    }
}
