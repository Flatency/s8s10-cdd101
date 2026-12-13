//! CLI Benchmark & Hardware Telemetry Suite for `in4in_gpu_slab_rs` (`IN4IN-HW` `v0.1.0`).

use std::env;
use std::fs;
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use in4in_gpu_slab_rs::benchmarks::{
    make_comm4_sq, make_dead_fan, make_fc_4step, make_omega, make_rc2_not_c2g, make_sq_alt_f0f1,
};
use in4in_gpu_slab_rs::layer0::{IN4INHwMachine, ScheduleMode};
use in4in_gpu_slab_rs::slab::SlabConfig;
use in4in_gpu_slab_rs::struct_size_audit;
use in4in_gpu_slab_rs::term::{parse_test_file, TermArena, TermId, TestCase};

#[derive(Clone, Debug)]
struct BenchRow {
    name: String,
    mode: String,
    threads: usize,
    warp_width: usize,
    u_commits: u64,
    l0_silent: u64,
    l1_steps: u64,
    l1_per_u: f64,
    wall_ms: f64,
    wavefronts: u64,
    mean_warp_occupancy: f64,
    mean_lanes_per_wf: f64,
    max_warp_lanes: usize,
    l0_eal_hit_rate_pct: f64,
    l0_no_io_hit_rate_pct: f64,
    bytes_per_commit: f64,
    io_msgs_sent: u64,
    io_worker_exec: u64,
    io_inline_fast: u64,
    rep_mod_hits: u64,
    transport_cache_hits: u64,
    shortcut_hits: u64,
    peak_l0: usize,
    peak_l0_bk: usize,
    peak_ropes: usize,
    peak_bits: usize,
    peak_big_limbs: usize,
    peak_base_pts: usize,
    peak_zentries: usize,
    max_bit_len_bits: u32,
    max_bit_len_digits: usize,
    zero_heap_alloc_during_run: bool,
    leak_free: bool,
    cert_violations: u64,
    halted: bool,
}

impl BenchRow {
    fn to_json(&self) -> String {
        format!(
            concat!(
                "{{",
                "\"name\":\"{}\",\"mode\":\"{}\",\"threads\":{},\"warp_width\":{},",
                "\"u_commits\":{},\"l0_silent\":{},\"l1_steps\":{},\"l1_per_u\":{:.4},",
                "\"wall_ms\":{:.4},\"wavefronts\":{},\"mean_warp_occupancy\":{:.4},",
                "\"mean_lanes_per_wf\":{:.3},\"max_warp_lanes\":{},",
                "\"l0_eal_hit_rate_pct\":{:.2},\"l0_no_io_hit_rate_pct\":{:.2},",
                "\"bytes_per_commit\":{:.2},\"io_msgs_sent\":{},\"io_worker_exec\":{},\"io_inline_fast\":{},",
                "\"rep_mod_hits\":{},\"transport_cache_hits\":{},\"shortcut_hits\":{},",
                "\"peak_l0\":{},\"peak_l0_bk\":{},\"peak_ropes\":{},\"peak_bits\":{},",
                "\"peak_big_limbs\":{},\"peak_base_pts\":{},\"peak_zentries\":{},",
                "\"max_bit_len_bits\":{},\"max_bit_len_digits\":{},",
                "\"zero_heap_alloc_during_run\":{},\"leak_free\":{},\"cert_violations\":{},\"halted\":{}",
                "}}"
            ),
            self.name,
            self.mode,
            self.threads,
            self.warp_width,
            self.u_commits,
            self.l0_silent,
            self.l1_steps,
            self.l1_per_u,
            self.wall_ms,
            self.wavefronts,
            self.mean_warp_occupancy,
            self.mean_lanes_per_wf,
            self.max_warp_lanes,
            self.l0_eal_hit_rate_pct,
            self.l0_no_io_hit_rate_pct,
            self.bytes_per_commit,
            self.io_msgs_sent,
            self.io_worker_exec,
            self.io_inline_fast,
            self.rep_mod_hits,
            self.transport_cache_hits,
            self.shortcut_hits,
            self.peak_l0,
            self.peak_l0_bk,
            self.peak_ropes,
            self.peak_bits,
            self.peak_big_limbs,
            self.peak_base_pts,
            self.peak_zentries,
            self.max_bit_len_bits,
            self.max_bit_len_digits,
            self.zero_heap_alloc_during_run,
            self.leak_free,
            self.cert_violations,
            self.halted,
        )
    }
}

fn run_one(
    name: &str,
    arena: &TermArena,
    root: TermId,
    cfg: SlabConfig,
    mode: ScheduleMode,
    max_commits: u64,
    max_wall_s: f64,
) -> BenchRow {
    let mut m = IN4INHwMachine::new(cfg);
    m.compile_term(arena, root);
    m.run(mode, max_commits, max_wall_s);

    let st = m.stats().clone();
    let l1 = m.l1_stats().clone();
    let max_bit_len_bits = l1.max_bit_len.bit_len();
    let max_bit_len_digits = l1.max_bit_len.to_decimal_string().len();
    let audit = m.teardown_and_audit();

    let (mode_str, threads, ww) = match mode {
        ScheduleMode::Sequential => ("seq_1t".to_string(), 1, 1),
        ScheduleMode::Warp(w) => (format!("warp{}_1t", w), 1, w),
        ScheduleMode::MultiCoreWarp {
            threads,
            warp_width,
        } => (format!("warp{}_{}t", warp_width, threads), threads, warp_width),
    };
    let u = st.u_commits;
    BenchRow {
        name: name.to_string(),
        mode: mode_str,
        threads,
        warp_width: ww,
        u_commits: u,
        l0_silent: st.l0_silent_steps,
        l1_steps: l1.l1_steps,
        l1_per_u: (l1.l1_steps as f64) / (u.max(1) as f64),
        wall_ms: st.wall_ms,
        wavefronts: st.wavefronts,
        mean_warp_occupancy: st.mean_warp_occupancy(),
        mean_lanes_per_wf: st.mean_lanes_per_wavefront(),
        max_warp_lanes: st.max_warp_lanes_fired,
        l0_eal_hit_rate_pct: st.l0_eal_hit_rate_pct(),
        l0_no_io_hit_rate_pct: st.l0_no_io_hit_rate_pct(),
        bytes_per_commit: st.bytes_per_commit(&l1),
        io_msgs_sent: st.io_msgs_sent,
        io_worker_exec: st.io_worker_executed,
        io_inline_fast: st.io_inline_fast,
        rep_mod_hits: l1.rep_mod_hits,
        transport_cache_hits: l1.transport_cache_hits,
        shortcut_hits: l1.shortcut_hits,
        peak_l0: audit.peak_l0,
        peak_l0_bk: audit.peak_l0_bk,
        peak_ropes: audit.peak_ropes,
        peak_bits: audit.peak_bits,
        peak_big_limbs: audit.peak_big_limbs,
        peak_base_pts: audit.peak_base_pts,
        peak_zentries: audit.peak_zentries,
        max_bit_len_bits,
        max_bit_len_digits,
        zero_heap_alloc_during_run: audit.zero_heap_alloc_during_run,
        leak_free: audit.leak_free,
        cert_violations: st.cert_violations,
        halted: st.halted,
    }
}

struct SuiteRow {
    suite: String,
    threads: usize,
    total: usize,
    passed: usize,
    halted: usize,
    mismatches: usize,
    timeouts: usize,
    leaks: usize,
    heap_growths: usize,
    cert_violations: u64,
    total_u: u64,
    total_l1_steps: u64,
    mean_eal_hit_pct: f64,
    wall_ms: f64,
}

impl SuiteRow {
    fn to_json(&self) -> String {
        format!(
            concat!(
                "{{",
                "\"suite\":\"{}\",\"threads\":{},\"total\":{},\"passed\":{},\"halted\":{},",
                "\"mismatches\":{},\"timeouts\":{},\"leaks\":{},\"heap_growths\":{},",
                "\"cert_violations\":{},\"total_u\":{},\"total_l1_steps\":{},",
                "\"mean_eal_hit_pct\":{:.2},\"wall_ms\":{:.4}",
                "}}"
            ),
            self.suite,
            self.threads,
            self.total,
            self.passed,
            self.halted,
            self.mismatches,
            self.timeouts,
            self.leaks,
            self.heap_growths,
            self.cert_violations,
            self.total_u,
            self.total_l1_steps,
            self.mean_eal_hit_pct,
            self.wall_ms,
        )
    }
}

fn run_suite(
    suite_name: &str,
    cases: &[TestCase],
    threads: usize,
    all_lapp: bool,
    per_case_max_commits: u64,
    per_case_wall_s: f64,
) -> SuiteRow {
    let t0 = Instant::now();
    let total = cases.len();
    let next_idx = AtomicUsize::new(0);
    let n_workers = threads.max(1);

    let mut passed = 0usize;
    let mut halted = 0usize;
    let mut mismatches = 0usize;
    let mut timeouts = 0usize;
    let mut leaks = 0usize;
    let mut heap_growths = 0usize;
    let mut certs = 0u64;
    let mut tot_u = 0u64;
    let mut tot_l1 = 0u64;
    let mut tot_eal_hits = 0u64;
    let mut tot_rewrites = 0u64;

    std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(n_workers);
        for _ in 0..n_workers {
            let next_ref = &next_idx;
            let h = scope.spawn(move || {
                let mut lp = 0usize;
                let mut lh = 0usize;
                let mut lm = 0usize;
                let mut lt = 0usize;
                let mut ll = 0usize;
                let mut lhg = 0usize;
                let mut lc = 0u64;
                let mut lu = 0u64;
                let mut ll1 = 0u64;
                let mut leal = 0u64;
                let mut lrew = 0u64;
                loop {
                    let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                    if idx >= cases.len() {
                        break;
                    }
                    let tc = &cases[idx];
                    let (arena, root) = TermArena::parse_blc(&tc.source).expect("valid source BLC");
                    let mut m = IN4INHwMachine::new(SlabConfig::compact());
                    m.set_demand_prio(all_lapp);
                    m.compile_term_with_placement(&arena, root, all_lapp);
                    m.run(ScheduleMode::Warp(32), per_case_max_commits, per_case_wall_s);
                    lu += m.stats().u_commits;
                    ll1 += m.l1_stats().l1_steps;
                    lc += m.stats().cert_violations;
                    leal += m.stats().l0_eal_fast_hits;
                    lrew += m.stats().l0_total_rewrites;
                    if !m.stats().zero_heap_alloc_during_run {
                        lhg += 1;
                    }
                    if m.stats().halted {
                        lh += 1;
                        match m.readback(500_000) {
                            Ok((rb_arena, rb_root)) => {
                                let (exp_arena, exp_root) =
                                    TermArena::parse_blc(&tc.normal).expect("valid normal BLC");
                                if TermArena::alpha_eq(&rb_arena, rb_root, &exp_arena, exp_root) {
                                    lp += 1;
                                } else {
                                    lm += 1;
                                }
                            }
                            Err(_) => lm += 1,
                        }
                    } else {
                        lt += 1;
                    }
                    let audit = m.teardown_and_audit();
                    if !audit.leak_free {
                        ll += 1;
                    }
                }
                (lp, lh, lm, lt, ll, lhg, lc, lu, ll1, leal, lrew)
            });
            handles.push(h);
        }
        for h in handles {
            let (lp, lh, lm, lt, ll, lhg, lc, lu, ll1, leal, lrew) = h.join().unwrap();
            passed += lp;
            halted += lh;
            mismatches += lm;
            timeouts += lt;
            leaks += ll;
            heap_growths += lhg;
            certs += lc;
            tot_u += lu;
            tot_l1 += ll1;
            tot_eal_hits += leal;
            tot_rewrites += lrew;
        }
    });

    SuiteRow {
        suite: suite_name.to_string(),
        threads: n_workers,
        total,
        passed,
        halted,
        mismatches,
        timeouts,
        leaks,
        heap_growths,
        cert_violations: certs,
        total_u: tot_u,
        total_l1_steps: tot_l1,
        mean_eal_hit_pct: if tot_rewrites == 0 {
            0.0
        } else {
            100.0 * (tot_eal_hits as f64) / (tot_rewrites as f64)
        },
        wall_ms: t0.elapsed().as_secs_f64() * 1000.0,
    }
}

fn find_suite_file(filename: &str) -> Option<String> {
    let candidates = [
        format!(
            "d:/Documents/Google Gemini/Bookkeeping Research/research_auto_eta/dir8_strong_reduction_tests/repo/{}",
            filename
        ),
        format!("../../../research_auto_eta/dir8_strong_reduction_tests/repo/{}", filename),
        format!("../../research_auto_eta/dir8_strong_reduction_tests/repo/{}", filename),
    ];
    for c in &candidates {
        if Path::new(c).exists() {
            return Some(c.clone());
        }
    }
    None
}

fn main() {
    let h = std::thread::Builder::new()
        .name("in4in_hw_main".to_string())
        .stack_size(32 * 1024 * 1024)
        .spawn(run_cli)
        .expect("spawn main thread");
    h.join().expect("main thread panicked");
}

fn run_cli() {
    let args: Vec<String> = env::args().collect();
    let mut json_out: Option<String> = None;
    let mut i = 1;
    while i < args.len() {
        if args[i] == "--json-out" && i + 1 < args.len() {
            json_out = Some(args[i + 1].clone());
            i += 2;
        } else {
            i += 1;
        }
    }

    let sz = struct_size_audit();
    println!(
        "IN4IN-HW (in4in_gpu_slab_rs v0.1.0) Struct Sizes: L0Slot={}B, L0BkSlot={}B, L1RopeSlot={}B, L1BitSlot={}B, L1BitAuxSlot={}B, BigLimbSlot={}B, ZEntrySlot={}B, BasePtSlot={}B, IOMsg={}B",
        sz.l0_slot,
        sz.l0_bk_slot,
        sz.l1_rope_slot,
        sz.l1_bit_slot,
        sz.l1_bit_aux_slot,
        sz.big_limb_slot,
        sz.z_entry_slot,
        sz.base_pt_slot,
        sz.io_msg
    );

    let mut suites = Vec::new();
    let mut benches = Vec::new();

    if let Some(p) = find_suite_file("tests_eal") {
        let content = fs::read_to_string(&p).expect("read tests_eal");
        let cases = parse_test_file(&content).expect("parse tests_eal");
        let s1 = run_suite("tests_eal_1t", &cases, 1, false, 500_000, 10.0);
        println!(
            "[suite] tests_eal (1T): {}/{} passed, leaks={}, heap_growths={}, eal_hit={:.1}%, wall={:.2}ms",
            s1.passed, s1.total, s1.leaks, s1.heap_growths, s1.mean_eal_hit_pct, s1.wall_ms
        );
        suites.push(s1);
        let s4 = run_suite("tests_eal_4t", &cases, 4, false, 500_000, 10.0);
        println!(
            "[suite] tests_eal (4T): {}/{} passed, leaks={}, heap_growths={}, eal_hit={:.1}%, wall={:.2}ms",
            s4.passed, s4.total, s4.leaks, s4.heap_growths, s4.mean_eal_hit_pct, s4.wall_ms
        );
        suites.push(s4);
    }

    if let Some(p) = find_suite_file("tests") {
        let content = fs::read_to_string(&p).expect("read tests");
        let all_cases = parse_test_file(&content).expect("parse tests");
        let sub = &all_cases[..all_cases.len().min(200)];
        let s = run_suite("tests_sub200", sub, 4, true, 500_000, 2.0);
        println!(
            "[suite] tests_sub200: {}/{} passed, halted={}, leaks={}, heap_growths={}, eal_hit={:.1}%, wall={:.2}ms",
            s.passed, s.total, s.halted, s.leaks, s.heap_growths, s.mean_eal_hit_pct, s.wall_ms
        );
        suites.push(s);
    }

    // SqAltF0F1(1..5): Warp-32 1T, Seq 1T (d=5), Warp-64 1T, Warp-32 4T
    for d in 1..=5 {
        let mut a = TermArena::new();
        let r = make_sq_alt_f0f1(&mut a, d);
        let cfg = if d >= 4 { SlabConfig::large() } else { SlabConfig::default() };
        let b1 = run_one(&format!("SqAltF0F1({})", d), &a, r, cfg, ScheduleMode::Warp(32), 5_000_000, 30.0);
        println!(
            "[bench] {:15} {:10}: u={:7} l1/u={:7.2} wall={:8.2}ms wf={:6} occ={:.3} eal={:5.1}% max_digits={:3} B/u={:6.0} leak={} zero_alloc={}",
            b1.name, b1.mode, b1.u_commits, b1.l1_per_u, b1.wall_ms, b1.wavefronts, b1.mean_warp_occupancy, b1.l0_eal_hit_rate_pct, b1.max_bit_len_digits, b1.bytes_per_commit, b1.leak_free, b1.zero_heap_alloc_during_run
        );
        benches.push(b1);

        if d == 5 {
            let bs = run_one(&format!("SqAltF0F1({})", d), &a, r, cfg, ScheduleMode::Sequential, 5_000_000, 30.0);
            println!(
                "[bench] {:15} {:10}: u={:7} l1/u={:7.2} wall={:8.2}ms wf={:6} occ={:.3} eal={:5.1}% max_digits={:3} B/u={:6.0} leak={} zero_alloc={}",
                bs.name, bs.mode, bs.u_commits, bs.l1_per_u, bs.wall_ms, bs.wavefronts, bs.mean_warp_occupancy, bs.l0_eal_hit_rate_pct, bs.max_bit_len_digits, bs.bytes_per_commit, bs.leak_free, bs.zero_heap_alloc_during_run
            );
            benches.push(bs);
        }

        if d >= 3 && d <= 5 {
            let b64 = run_one(&format!("SqAltF0F1({})", d), &a, r, cfg, ScheduleMode::Warp(64), 5_000_000, 30.0);
            println!(
                "[bench] {:15} {:10}: u={:7} l1/u={:7.2} wall={:8.2}ms wf={:6} occ={:.3} eal={:5.1}% max_digits={:3} B/u={:6.0} leak={} zero_alloc={}",
                b64.name, b64.mode, b64.u_commits, b64.l1_per_u, b64.wall_ms, b64.wavefronts, b64.mean_warp_occupancy, b64.l0_eal_hit_rate_pct, b64.max_bit_len_digits, b64.bytes_per_commit, b64.leak_free, b64.zero_heap_alloc_during_run
            );
            benches.push(b64);
        }

        if d >= 3 {
            let b4 = run_one(
                &format!("SqAltF0F1({})", d),
                &a,
                r,
                cfg,
                ScheduleMode::MultiCoreWarp {
                    threads: 4,
                    warp_width: 32,
                },
                5_000_000,
                30.0,
            );
            println!(
                "[bench] {:15} {:10}: u={:7} l1/u={:7.2} wall={:8.2}ms wf={:6} occ={:.3} worker_exec={:5} leak={} zero_alloc={}",
                b4.name, b4.mode, b4.u_commits, b4.l1_per_u, b4.wall_ms, b4.wavefronts, b4.mean_warp_occupancy, b4.io_worker_exec, b4.leak_free, b4.zero_heap_alloc_during_run
            );
            benches.push(b4);
        }
    }

    // Comm4_Sq(1..3): Warp-32 1T and Warp-32 4T
    for d in 1..=3 {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, d);
        let cfg = if d >= 3 { SlabConfig::large() } else { SlabConfig::default() };
        let b1 = run_one(&format!("Comm4_Sq({})", d), &a, r, cfg, ScheduleMode::Warp(32), 5_000_000, 30.0);
        println!(
            "[bench] {:15} {:10}: u={:7} l1/u={:7.2} wall={:8.2}ms wf={:6} occ={:.3} eal={:5.1}% max_digits={:3} B/u={:6.0} leak={} zero_alloc={}",
            b1.name, b1.mode, b1.u_commits, b1.l1_per_u, b1.wall_ms, b1.wavefronts, b1.mean_warp_occupancy, b1.l0_eal_hit_rate_pct, b1.max_bit_len_digits, b1.bytes_per_commit, b1.leak_free, b1.zero_heap_alloc_during_run
        );
        benches.push(b1);

        if d >= 2 {
            if d == 3 {
                let bs = run_one(&format!("Comm4_Sq({})", d), &a, r, cfg, ScheduleMode::Sequential, 5_000_000, 30.0);
                println!(
                    "[bench] {:15} {:10}: u={:7} l1/u={:7.2} wall={:8.2}ms wf={:6} occ={:.3} max_digits={:3} B/u={:6.0} leak={} zero_alloc={}",
                    bs.name, bs.mode, bs.u_commits, bs.l1_per_u, bs.wall_ms, bs.wavefronts, bs.mean_warp_occupancy, bs.max_bit_len_digits, bs.bytes_per_commit, bs.leak_free, bs.zero_heap_alloc_during_run
                );
                benches.push(bs);

                let b64 = run_one(&format!("Comm4_Sq({})", d), &a, r, cfg, ScheduleMode::Warp(64), 5_000_000, 30.0);
                println!(
                    "[bench] {:15} {:10}: u={:7} l1/u={:7.2} wall={:8.2}ms wf={:6} occ={:.3} max_digits={:3} B/u={:6.0} leak={} zero_alloc={}",
                    b64.name, b64.mode, b64.u_commits, b64.l1_per_u, b64.wall_ms, b64.wavefronts, b64.mean_warp_occupancy, b64.max_bit_len_digits, b64.bytes_per_commit, b64.leak_free, b64.zero_heap_alloc_during_run
                );
                benches.push(b64);
            }
            let b4 = run_one(
                &format!("Comm4_Sq({})", d),
                &a,
                r,
                cfg,
                ScheduleMode::MultiCoreWarp {
                    threads: 4,
                    warp_width: 32,
                },
                5_000_000,
                30.0,
            );
            println!(
                "[bench] {:15} {:10}: u={:7} l1/u={:7.2} wall={:8.2}ms wf={:6} occ={:.3} worker_exec={:5} leak={} zero_alloc={}",
                b4.name, b4.mode, b4.u_commits, b4.l1_per_u, b4.wall_ms, b4.wavefronts, b4.mean_warp_occupancy, b4.io_worker_exec, b4.leak_free, b4.zero_heap_alloc_during_run
            );
            benches.push(b4);
        }
    }

    // FC6_4step & FC10_4step (RepMod!)
    for &r_val in &[6usize, 10] {
        let mut a = TermArena::new();
        let r = make_fc_4step(&mut a, r_val);
        let b = run_one(&format!("FC{}_4step", r_val), &a, r, SlabConfig::default(), ScheduleMode::Warp(32), 5_000_000, 30.0);
        println!(
            "[bench] {:15} {:10}: u={:7} l1/u={:7.2} wall={:8.2}ms rep_mod={:5} tcache={:5} max_digits={:3} leak={} zero_alloc={}",
            b.name, b.mode, b.u_commits, b.l1_per_u, b.wall_ms, b.rep_mod_hits, b.transport_cache_hits, b.max_bit_len_digits, b.leak_free, b.zero_heap_alloc_during_run
        );
        benches.push(b);
    }

    // DeadFan(4, 16, 64)
    for &k in &[4usize, 16, 64] {
        let mut a = TermArena::new();
        let r = make_dead_fan(&mut a, k);
        let cfg = if k >= 64 { SlabConfig::large() } else { SlabConfig::default() };
        let b = run_one(&format!("DeadFan({})", k), &a, r, cfg, ScheduleMode::Warp(32), 5_000_000, 30.0);
        println!(
            "[bench] {:15} {:10}: u={:7} l1/u={:7.2} wall={:8.2}ms wf={:6} occ={:.3} eal={:5.1}% no_io={:5.1}% leak={} zero_alloc={}",
            b.name, b.mode, b.u_commits, b.l1_per_u, b.wall_ms, b.wavefronts, b.mean_warp_occupancy, b.l0_eal_hit_rate_pct, b.l0_no_io_hit_rate_pct, b.leak_free, b.zero_heap_alloc_during_run
        );
        benches.push(b);
    }

    // RC2^40
    {
        let mut a = TermArena::new();
        let r = make_rc2_not_c2g(&mut a, 40);
        let b = run_one("RC2^40", &a, r, SlabConfig::default(), ScheduleMode::Warp(32), 5_000_000, 30.0);
        println!(
            "[bench] {:15} {:10}: u={:7} l1/u={:7.2} wall={:8.2}ms wf={:6} occ={:.3} leak={} zero_alloc={}",
            b.name, b.mode, b.u_commits, b.l1_per_u, b.wall_ms, b.wavefronts, b.mean_warp_occupancy, b.leak_free, b.zero_heap_alloc_during_run
        );
        benches.push(b);
    }

    // Omega(100k): O(1) peak slab slots!
    {
        let mut a = TermArena::new();
        let r = make_omega(&mut a);
        let b = run_one("Omega(100k)", &a, r, SlabConfig::compact(), ScheduleMode::Warp(32), 100_000, 30.0);
        println!(
            "[bench] {:15} {:10}: u={:7} wall={:8.2}ms peak_l0={:3} peak_ropes={:3} peak_bits={:3} leak={} zero_alloc={}",
            b.name, b.mode, b.u_commits, b.wall_ms, b.peak_l0, b.peak_ropes, b.peak_bits, b.leak_free, b.zero_heap_alloc_during_run
        );
        benches.push(b);
    }

    if let Some(out_path) = json_out {
        let suites_json: Vec<String> = suites.iter().map(|s| s.to_json()).collect();
        let benches_json: Vec<String> = benches.iter().map(|b| b.to_json()).collect();
        let json = format!(
            concat!(
                "{{\n",
                "  \"engine\": \"in4in_gpu_slab_rs\",\n",
                "  \"version\": \"0.1.0\",\n",
                "  \"struct_sizes\": {{\"L0Slot\":{},\"L0BkSlot\":{},\"L1RopeSlot\":{},\"L1BitSlot\":{},\"L1BitAuxSlot\":{},\"BigLimbSlot\":{},\"ZEntrySlot\":{},\"BasePtSlot\":{},\"IOMsg\":{}}},\n",
                "  \"suites\": [\n    {}\n  ],\n",
                "  \"benchmarks\": [\n    {}\n  ]\n",
                "}}\n"
            ),
            sz.l0_slot,
            sz.l0_bk_slot,
            sz.l1_rope_slot,
            sz.l1_bit_slot,
            sz.l1_bit_aux_slot,
            sz.big_limb_slot,
            sz.z_entry_slot,
            sz.base_pt_slot,
            sz.io_msg,
            suites_json.join(",\n    "),
            benches_json.join(",\n    "),
        );
        fs::write(&out_path, json).expect("write results.json");
        println!("Wrote JSON telemetry to {}", out_path);
    }
}
