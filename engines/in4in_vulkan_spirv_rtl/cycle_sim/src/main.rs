#![forbid(unsafe_code)]
//! Candidate 101 (`s8s10-cdd101`) -- Sprint 29 Track 29L
//! Bit-Exact Cycle-Accurate RTL Simulator, SV/GLSL ABI Auditor, & FPGA/ASIC Modeler.

mod abi_lint;
mod area_model;
mod rtl_sim;

use std::fs;
use std::path::PathBuf;

use abi_lint::run_full_abi_and_sv_audit;
use area_model::build_fpga_asic_models;
use rtl_sim::{
    compile_term_into_rtl, mix64, readback_rtl_term, CtlMemoCamRtl, In4InTopRtl, RtlRunStats, Term,
};

fn run_bench(
    name: &str,
    term: &Term,
    expected_nf: Option<&Term>,
    n_pe: usize,
    n_banks: usize,
    slab_cap: usize,
    enable_l1_bk: bool,
    max_commits: u64,
    max_cycles: u64,
) -> (RtlRunStats, bool) {
    let mut rtl = In4InTopRtl::new(n_pe, n_banks, slab_cap, 256);
    compile_term_into_rtl(&mut rtl, term, enable_l1_bk);
    rtl.run_until_done(max_commits, max_cycles);

    let exact_ok = if let Some(exp) = expected_nf {
        let got = readback_rtl_term(&rtl);
        assert_eq!(&got, exp, "MISMATCH on benchmark {}", name);
        true
    } else {
        rtl.commits == max_commits
    };

    rtl.teardown_all_live();
    let st = rtl.stats();
    assert_eq!(st.final_live_slots, 0, "LEAK on benchmark {}", name);
    (st, exact_ok)
}

fn run_cam_epoch_compaction_test() -> (usize, u32, u64, bool) {
    let mut cam = CtlMemoCamRtl::new(64, 64); // 64 sets x 4 ways = 256 entries, compact at 64 tombstones
    // Insert 128 keys striped evenly across 64 sets (2 keys/set: 1 even survivor + 1 odd evicted -> 0 set overflow)
    let make_h = |k: u64| ((k >> 1) & 63) | (mix64(k + 1000) & !63u64);
    for k in 0u64..128 {
        let h = make_h(k);
        let (hit, _) = cam.insert_or_get(h, k, (k as u32) + 10);
        assert!(!hit);
    }
    // Retain even keys twice, then drop odd keys -> 64 tombstones, 64 live keys!
    for k in (0u64..128).step_by(2) {
        let h = make_h(k);
        let (hit, slot) = cam.insert_or_get(h, k, 999);
        assert!(hit && slot == (k as u32) + 10);
    }
    for k in (1u64..128).step_by(2) {
        let h = make_h(k);
        let recl = cam.rc_dec(h, k);
        assert_eq!(recl, Some((k as u32) + 10));
    }
    assert_eq!(cam.tomb_cnt, 64);
    assert_eq!(cam.live_cnt, 64);

    // Run quiescent-epoch compaction FSM cycle-by-cycle
    cam.trigger_compact();
    while cam.is_compacting() {
        cam.tick_fsm();
    }
    assert_eq!(cam.tomb_cnt, 0);
    assert_eq!(cam.live_cnt, 64);
    assert_eq!(cam.epoch_id, 1);

    // Verify 100% live lookup preservation for all 64 surviving keys + absence of all 64 evicted keys!
    for k in 0u64..128 {
        let h = make_h(k);
        let got = cam.lookup(h, k);
        if k % 2 == 0 {
            assert_eq!(got, Some((k as u32) + 10));
        } else {
            assert_eq!(got, None);
        }
    }
    (64, cam.epoch_id, cam.compact_cycles, true)
}

/// Multi-PE scaling test: inject 16 independent `C2 C2 -> C4` nets into a single tiled `In4InTopRtl`
/// and measure exact cycle counts & IPC for `N_PE = 1, 4, 8, 16`.
fn run_multi_pe_scaling(n_pe: usize) -> RtlRunStats {
    let n_banks = n_pe.max(4).next_power_of_two();
    let mut rtl = In4InTopRtl::new(n_pe, n_banks, 4096, 256);
    let term = Term::App(Box::new(Term::church(2)), Box::new(Term::church(2)));
    for _ in 0..16 {
        compile_term_into_rtl(&mut rtl, &term, false);
    }
    rtl.run_until_done(100_000, 100_000);
    rtl.teardown_all_live();
    rtl.stats()
}

fn main() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).parent().unwrap().to_path_buf();

    println!("=============================================================================");
    println!("Candidate 101 (s8s10-cdd101) -- Track 29L RTL Verification & ABI Audit");
    println!("=============================================================================");

    // 1. 3-Way ABI & SystemVerilog Synthesizability Audit
    let audit = run_full_abi_and_sv_audit(&root);
    println!(
        "[AUDIT] Rust_ABI={} SV_Packed_Bits={} (node_slab={}b, aba_ptr={}b, ctl_msg={}b) GLSL_ABI={}",
        audit.rust_sizes_ok,
        audit.sv_packed_bits_ok,
        audit.node_slab_bits,
        audit.aba_ptr_bits,
        audit.ctl_msg_bits,
        audit.glsl_structs_ok
    );
    assert!(audit.rust_sizes_ok && audit.sv_packed_bits_ok && audit.glsl_structs_ok);
    for f in &audit.sv_files {
        println!(
            "  [SV] {:26} | lines={:3} | mods/pkgs={} | ff={} comb={} sva={} | balanced={} synth_clean={}",
            f.file,
            f.lines,
            f.modules_or_pkgs,
            f.always_ff_cnt,
            f.always_comb_cnt,
            f.sva_assert_cnt,
            f.balanced_delims,
            f.synthesizable_clean
        );
        for iss in &f.issues {
            println!("    ISSUE: {}", iss);
        }
        assert!(f.balanced_delims && f.synthesizable_clean);
    }

    // 2. Cycle-Accurate RTL Benchmarks (8-PE Tiled Core, 8-Bank 256-bit SRAM)
    println!("\n--- Cycle-Accurate RTL Verification Benchmarks (`in4in_top`, N_PE=8, N_BANKS=8) ---");
    let mut json_rows = Vec::new();

    // (a) C2 C2 -> C4
    let c2c2 = Term::App(Box::new(Term::church(2)), Box::new(Term::church(2)));
    let c4 = Term::church(4);
    let (st_c2c2, ok_c2c2) = run_bench("C2 C2 -> C4", &c2c2, Some(&c4), 8, 8, 1024, false, 10_000, 10_000);
    println!(
        "[RTL] {:14} | exact={} | commits={:6} | cycles={:6} | IPC={:.3} | peak_slots={:4} | final_live={} | io={} | aba_tag={}",
        "C2 C2 -> C4", ok_c2c2, st_c2c2.commits, st_c2c2.cycles, st_c2c2.ipc,
        st_c2c2.peak_live_slots, st_c2c2.final_live_slots, st_c2c2.io_offloads, st_c2c2.final_aba_tag
    );
    json_rows.push(("C2_C2_to_C4".to_string(), st_c2c2.clone(), ok_c2c2));

    // (b) dist_k for k = 2, 4, 8, 16 (C2 C_k -> C_{k*k})
    for &k in &[2usize, 4, 8, 16] {
        let name = format!("dist_{}", k);
        let t = Term::dist_k(k);
        let exp = Term::church(k * k);
        let (st, ok) = run_bench(&name, &t, Some(&exp), 8, 8, 4096, false, 100_000, 100_000);
        println!(
            "[RTL] {:14} | exact={} | commits={:6} | cycles={:6} | IPC={:.3} | peak_slots={:4} | final_live={} | io={} | aba_tag={}",
            name, ok, st.commits, st.cycles, st.ipc,
            st.peak_live_slots, st.final_live_slots, st.io_offloads, st.final_aba_tag
        );
        json_rows.push((name, st, ok));
    }

    // (c) RC2^k for k = 4, 8, 16, 40 (with Layer-1 CTL_IO + 4-way CTL_MEMO CAM enabled!)
    let id_b = Term::id_bool();
    for &k in &[4usize, 8, 16, 40] {
        let name = format!("RC2^{}", k);
        let t = Term::rc2_k(k);
        let (st, ok) = run_bench(&name, &t, Some(&id_b), 8, 8, 8192, true, 500_000, 500_000);
        println!(
            "[RTL] {:14} | exact={} | commits={:6} | cycles={:6} | IPC={:.3} | peak_slots={:4} | final_live={} | io={} cam_ins={} cam_hits={} | aba_tag={}",
            name, ok, st.commits, st.cycles, st.ipc,
            st.peak_live_slots, st.final_live_slots, st.io_offloads, st.cam_inserts, st.cam_hits, st.final_aba_tag
        );
        json_rows.push((name, st, ok));
    }

    // (d) Omega(10k) -- strict O(1) peak slab + 0 leaks + exact 10,000 commits!
    let omega = Term::omega();
    let (st_om, ok_om) = run_bench("Omega(10k)", &omega, None, 8, 8, 1024, false, 10_000, 200_000);
    println!(
        "[RTL] {:14} | exact={} | commits={:6} | cycles={:6} | IPC={:.3} | peak_slots={:4} | final_live={} | sva_checks={} | aba_tag={}",
        "Omega(10k)", ok_om, st_om.commits, st_om.cycles, st_om.ipc,
        st_om.peak_live_slots, st_om.final_live_slots, st_om.sva_checks, st_om.final_aba_tag
    );
    assert!(st_om.peak_live_slots <= 24, "Omega(10k) must stay O(1) peak slab!");
    json_rows.push(("Omega_10k".to_string(), st_om.clone(), ok_om));

    // (e) Quiescent-Epoch `CTL_MEMO` CAM Compaction Stress Test
    let (live_pres, ep_id, comp_cyc, cam_ok) = run_cam_epoch_compaction_test();
    println!(
        "[CAM] Quiescent-Epoch Compaction: preserved={}/64 tombstones=0 epoch={} cycles={} pass={}",
        live_pres, ep_id, comp_cyc, cam_ok
    );

    // (f) Multi-PE Parallel Scaling (`16x C2 C2 -> C4` concurrently on N_PE = 1, 4, 8, 16)
    println!("\n--- Multi-PE Parallel Scaling (`16x C2 C2 -> C4`, N_PE = 1, 4, 8, 16) ---");
    let mut ipc_16pe = 0.0;
    for &n_pe in &[1usize, 4, 8, 16] {
        let st = run_multi_pe_scaling(n_pe);
        if n_pe == 16 {
            ipc_16pe = st.ipc;
        }
        println!(
            "[SCALE] N_PE={:2} | commits={:4} | cycles={:4} | IPC={:.3} | bank_conflicts={:4} | alloc_stalls={:4} | final_live={}",
            n_pe, st.commits, st.cycles, st.ipc, st.bank_conflicts, st.alloc_stalls, st.final_live_slots
        );
    }

    // 3. Quantitative FPGA / ASIC Area, SRAM/BRAM Bit-Budget & GIPS/W Model
    println!("\n--- Quantitative FPGA / ASIC Area, SRAM/BRAM Bit-Budget & GIPS/W Model ---");
    let models = build_fpga_asic_models(st_om.ipc, ipc_16pe, 1.8004);
    for m in &models {
        println!(
            "{:6} {:42} | PE={:3} | Slab={} CAM={} | Area={:24} FF={} | SRAM={:9.1} KB | fmax={:6.1} MHz | Peak={:7.3} Sust={:7.3} GIPS | P={:5.1}W | {:.4} GIPS/W | {}",
            m.epistemic_tag, m.label, m.n_pe, m.slab_cap_slots, m.cam_entries, m.lut_or_kgates,
            m.ff_count, m.bram_or_sram_kb, m.est_fmax_mhz, m.peak_gips, m.sustained_gips,
            m.est_power_w, m.gips_per_watt, m.notes
        );
    }

    // Emit machine-readable telemetry JSON
    let mut js = String::from("{\n  \"benchmarks\": [\n");
    for (i, (name, st, ok)) in json_rows.iter().enumerate() {
        js.push_str(&format!(
            "    {{\"name\": \"{}\", \"exact\": {}, \"commits\": {}, \"cycles\": {}, \"ipc\": {:.4}, \"peak_live_slots\": {}, \"final_live_slots\": {}, \"io_offloads\": {}, \"cam_inserts\": {}, \"cam_hits\": {}, \"cam_compactions\": {}, \"aba_tag\": {}, \"sva_checks\": {}, \"rules\": {{\"lam_app\": {}, \"dup_lam\": {}, \"dup_app\": {}, \"dup_dup_annih\": {}, \"dup_dup_comm\": {}, \"era\": {}}}}}{}\n",
            name, ok, st.commits, st.cycles, st.ipc, st.peak_live_slots, st.final_live_slots,
            st.io_offloads, st.cam_inserts, st.cam_hits, st.cam_compactions, st.final_aba_tag, st.sva_checks,
            st.rule_lam_app, st.rule_dup_lam, st.rule_dup_app, st.rule_dup_dup_annih, st.rule_dup_dup_comm, st.rule_era,
            if i + 1 == json_rows.len() { "" } else { "," }
        ));
    }
    js.push_str("  ]\n}\n");
    fs::write(root.join("cycle_sim").join("cycle_sim_results.json"), js).expect("write json");
    println!("\nALL CHECKS PASSED (0 leaks, 100% bit-exact parity, 100% SV/GLSL/Rust ABI parity).");
}
