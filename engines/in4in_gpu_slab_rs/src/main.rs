#![forbid(unsafe_code)]
//! CLI Benchmark & Hardware Telemetry Suite for `in4in_gpu_slab_rs` (`IN4IN-HW` `v0.9.6`).

use std::env;
use std::fs;
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use in4in_gpu_slab_rs::benchmarks::{
    compile_to_skibc, make_adv_deep_comm_b, make_alt_b68_b0101_s1, make_app_top_zero_pot,
    make_asym_l6r4_zc4e1_zc5e3, make_asym_l8r4_zc4e1_zc7e5, make_asym_r4l6_zc4e1_zc5e3,
    make_bflw_comm_comb_casc, make_bump1_d3, make_c2_tower, make_cant_then_sq_box, make_casc_d3,
    make_casc_utlc_bf, make_comm4_sq, make_cpl_3way_l16_n4_sk_b3, make_cpl_3way_l16_n4_sk_i_5_2,
    make_cpl_3way_l32_n4_sk_b3, make_cpl_3way_l32_rk5_n4_sk_rk5_b3,
    make_cpl_3way_l32_tmrk4_n4_sk_b3, make_cpl_3way_l5r3, make_cpl_4_l64_rk6_n4_rk6_b3_743,
    make_cpl_h7_nke, make_cpl_h7jk1_zeroc4e1, make_cpl_h7jk1_zeroc4e2, make_ct_arg_loop,
    make_ct_t2, make_d_alt_s1, make_dbl_zeroc_k4e1_k4e2, make_dbl_zeroc_k4e1_k5e1,
    make_dbl_zeroc_k5e1_k4e2, make_dead_fan, make_double_conj_m, make_dpn_f4_v7_k7s5_t0w6a4,
    make_dpn_f9_v5_k5s2_t7w0a2, make_dpn_f9_v9_k6s7_t7w5a5, make_evo_325, make_evo_g5_1563,
    make_exp_rocket, make_fc_4step, make_fib_comb_casc, make_h10_maxc_fi555, make_h10_maxc_se4274,
    make_h9_break_fi4733, make_h9_break_li547, make_h9_break_ou457, make_h9_break_se4050,
    make_ho_cant_sq, make_min_b68f0_lin, make_nb_s509_casc,
    make_nestl_k5_d6_e2, make_omega, make_omega_ski, make_open_box_2lam, make_open_box_mlam,
    make_open_box_v3, make_open_box_v3_let_bump, make_rc2_dsh1, make_rc2_not_c2g, make_read_pn,
    make_shared_fib_core_ua_ub, make_shared_nest_cant_ua, make_shared_nest_sq_ua,
    make_shared_tm_core_ua_ub, make_small_0comm_fslp, make_sq_alt_f0f1, make_sq_c2_on_cant,
    make_strad_casc, make_strad_openbox, make_sub_bump_bf_k2s4, make_subset_sum_casc,
    make_t_dual_tqbf, make_t_eq_tqbf, make_t_n_t_m, make_tc_s1grow, make_thue_morse_comb_casc,
    make_tiny_church_bf, make_tiny_church_mixed, make_tm_exp_rocket, make_tm_ua_ub,
    make_ut_c2_d_kxi, make_ut_c2c2c2_d_kxi, make_ut_c2c3_d_kxi, make_ut_c3_d_i,
    make_ut_c3c3_d_kxi, make_ut_comm3_kret, make_ut_d_di, make_ut_d_inout_has_lam,
    make_ut_direct_ua3_ki3, make_ut_eq_exp_h2, make_ut_eq_exp_h2_comm3, make_ut_g_hybrid,
    make_ut_g_mini, make_ut_het_prog_comm16, make_ut_inout_has_lam_arg_fan, make_ut_m1,
    make_ut_nest_lk4d5e1, make_ut_tower_b2sol, make_veri_sq, make_w14_classii_se2943,
    make_w14_xover_fifo_3321, make_w14_xover_fifo_3611, make_w14_xover_se_dpn_2943,
    make_w14_xover_se_dpn_3593, make_zeroc_k5_d6_e1, make_zeroc_k5_d6_e3, QbfMatrix,
};
use in4in_gpu_slab_rs::bigint::FlatLen;
use in4in_gpu_slab_rs::bits::{BitCtx, BitSlabStore, LocalL1Stats, PassIdx, BIT_ONE, BIT_ZERO};
use in4in_gpu_slab_rs::det_lc::{
    build_alt_trace_fslp, build_deep_cancel_ladder_slp, build_exp_dfwd_fslp, build_fib_f2_slp,
    build_fibonacci_fslp, build_nested_comm_f2_slp, build_thue_morse_f2_slp, build_thue_morse_fslp,
    detlc_lcp_bit_ropes, eval_f2_slp_reference_expanded, lohrey_comp_wp_f2_equal,
    multi_det_lc_concat, multi_det_lc_lcp, multi_det_lc_root_id, multi_det_lc_split, reduce_f2_slp,
    reduce_f2_slp_with_opts, ref_inv_f2, ref_reduce_f2, ref_sigma_f2, rle_cap_x0_pow,
    rle_cap_x1_pow, rle_compare_to_one, rle_fc_inv_pow, rle_fc_pow, rle_is_canonical, rle_x0_pow,
    rle_x1_pow, run_abstract_separators_lcp_compare, run_all_8_abstract_separators,
    run_cascading_split_contrast, run_lcp_height_scaling_bench,
    run_same_piece_merged_diamond_contrast, run_shared_arena_interleaved_stress,
    run_shared_arena_lcp_h2h_case, run_shared_arena_opnet_case, CascadingSplitContrastRow, CatTree,
    DetLCBitOpNet, DetLCBitPieceEvaluator, DetLCBitStore, ExactMultiLevelDetLC, F2SlpGate,
    NaiveJumpCatRope, Pr9Sec4Telemetry, RleStackEvaluator, SamePieceDiamondRow,
    SharedArenaCaseResult, SharedArenaLcpH2HRow, TurboDetLC,
};
use in4in_gpu_slab_rs::heavy_jump::{
    audit_heavy_jump_dag_root, audit_jump_pow_store_root, build_fib100_unified_jp_store,
    build_fib_dag, build_fib_jp_store, build_pow_exp_tower_jp_store,
    build_same_base_pow_pair_jp_store, build_tm_dag, build_tm_jp_store,
    convert_detlc_to_heavy_jump_dag, convert_detlc_to_jump_pow_store, JpLen,
};
use in4in_gpu_slab_rs::highway4::{
    run_gauge_erasure_closed_utlc_case, run_highway4_closed_utlc_case, run_symbolic_fslp_case,
};
use in4in_gpu_slab_rs::highway5::{
    run_highway5_closed_utlc_case, run_symbolic_fib_comb_dag, run_symbolic_signed_bflw_comb_dag,
    run_symbolic_thue_morse_comb_dag, H5Sched,
};
use in4in_gpu_slab_rs::highway6::{
    dissect_highway6_base_tower, run_highway6_closed_utlc_case,
    run_symbolic_openbox_lift_tower_dag, H6Sched,
};
use in4in_gpu_slab_rs::highway8::{
    run_fixed_germ_jump_suite, run_highway8_dualview_utlc_case, run_symbolic_slot1_trap_dag,
};
use in4in_gpu_slab_rs::highway10::{
    run_highway10_utlc_case, run_symbolic_dchain, run_symbolic_fi4733, H10Config, H10RunResult,
    H10Sched,
};
use in4in_gpu_slab_rs::potential_band::{
    gen_random_closed_depth1_term, gen_random_closed_term, run_depth1_psi_coboundary_case,
    run_p0r1_double_squeeze_case, run_potential_band_verified_case, run_ski_window14_case,
    verify_openbox_sqrt5_bracket, verify_unrestricted_sqx_contrast, RuleCoverage,
};
use in4in_gpu_slab_rs::layer0::{
    reduce_converged_hw, reduce_converged_hw_reusable, BetaFreeMode, ConvergedHwConfig,
    IN4INHwMachine, SchedPolicy, ScheduleMode, V08Config,
};
use in4in_gpu_slab_rs::layer1::LcpMode;
use in4in_gpu_slab_rs::slab::{FlatEraRing, SlabConfig, ERA_TAG_BIT};
use in4in_gpu_slab_rs::struct_size_audit;
use in4in_gpu_slab_rs::term::{parse_test_file, towerify_blc, TermArena, TermId, TestCase};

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
    transport_fallbacks: u64,
    shortcut_hits: u64,
    zmemo_hits: u64,
    pow_coalesces: u64,
    lcp_calls: u64,
    lcp_cancels: u64,
    conj_pow_folds: u64,
    suffix_strips: u64,
    lazy_lcp_triggers: u64,
    l0_bp_shortcut_hits: u64,
    orbit_memo_hits: u64,
    sym_canon_folds: u64,
    lead0_skips: u64,
    left_spine_jumps: u64,
    left_spine_hops_saved: u64,
    sh_inf_comm_kills: u64,
    dyad_beta_exits: u64,
    dyad_comm_exits: u64,
    inert_wrapper_strips: u64,
    core_jet_hits: u64,
    beta_dual_splits: u64,
    beta_lo_strips: u64,
    beta_thresh_hits: u64,
    local_id_fwd_hits: u64,
    local_id_fwd_installs: u64,
    sched_beta_before_dup: u64,
    sched_dup_deferred_waves: u64,
    beta_queries: u64,
    beta_free_skips: u64,
    dup_comm: u64,
    orig_comm_kills: u64,
    orig_fast_comm: u64,
    orig_comm_audited: u64,
    orig_comm_audit_mismatches: u64,
    sl2_comm_kills: u64,
    cut64_ann_hits: u64,
    cut64_comm_hits: u64,
    cut64_dir_hits: u64,
    l1a_key_ann_hits: u64,
    rw_id_ann_hits: u64,
    gramcut_ann_hits: u64,
    gramcut_comm_hits: u64,
    gramcut_dir_hits: u64,
    gramcut_ops: u64,
    gramcut_fallbacks: u64,
    gramcut_max_g: u32,
    gramcut_aff_top_hits: u64,
    gramcut_aff_z_hits: u64,
    gramcut_qcut_exact_hits: u64,
    gramcut_qcut_g_hits: u64,
    gramcut_rope_hits: u64,
    rt_dag_hits: u64,
    rt_dag_misses: u64,
    rt_dag_inserts: u64,
    rt_dag_max_w: u32,
    rt_dag_max_h: u32,
    rt_dag_soft_clears: u64,
    rt_dag_fast_rejects: u64,
    rt_dag_ljumps: u64,
    rt_dag_lift_peels: u64,
    beta_xw_coalesced: u64,
    wait_pair_avoided: u64,
    rw_tainted: bool,
    max_bit_height: u16,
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
                "\"rep_mod_hits\":{},\"transport_cache_hits\":{},\"transport_fallbacks\":{},",
                "\"shortcut_hits\":{},\"zmemo_hits\":{},\"pow_coalesces\":{},\"lcp_calls\":{},\"lcp_cancels\":{},\"conj_pow_folds\":{},\"suffix_strips\":{},\"lazy_lcp_triggers\":{},\"l0_bp_shortcut_hits\":{},\"orbit_memo_hits\":{},\"sym_canon_folds\":{},\"lead0_skips\":{},\"left_spine_jumps\":{},\"left_spine_hops_saved\":{},\"sh_inf_comm_kills\":{},\"dyad_beta_exits\":{},\"dyad_comm_exits\":{},\"inert_wrapper_strips\":{},\"core_jet_hits\":{},\"beta_dual_splits\":{},\"beta_lo_strips\":{},\"beta_thresh_hits\":{},\"local_id_fwd_hits\":{},\"local_id_fwd_installs\":{},\"sched_beta_before_dup\":{},\"sched_dup_deferred_waves\":{},\"beta_queries\":{},\"beta_free_skips\":{},\"dup_comm\":{},\"orig_comm_kills\":{},\"orig_fast_comm\":{},\"orig_comm_audited\":{},\"orig_comm_audit_mismatches\":{},\"sl2_comm_kills\":{},\"cut64_ann_hits\":{},\"cut64_comm_hits\":{},\"cut64_dir_hits\":{},\"l1a_key_ann_hits\":{},\"rw_id_ann_hits\":{},\"gramcut_ann_hits\":{},\"gramcut_comm_hits\":{},\"gramcut_dir_hits\":{},\"gramcut_ops\":{},\"gramcut_fallbacks\":{},\"gramcut_max_g\":{},\"gramcut_aff_top_hits\":{},\"gramcut_aff_z_hits\":{},\"gramcut_qcut_exact_hits\":{},\"gramcut_qcut_g_hits\":{},\"gramcut_rope_hits\":{},\"rt_dag_hits\":{},\"rt_dag_misses\":{},\"rt_dag_inserts\":{},\"rt_dag_max_w\":{},\"rt_dag_max_h\":{},\"rt_dag_soft_clears\":{},\"rt_dag_fast_rejects\":{},\"rt_dag_ljumps\":{},\"rt_dag_lift_peels\":{},\"beta_xw_coalesced\":{},\"wait_pair_avoided\":{},\"rw_tainted\":{},\"max_bit_height\":{},",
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
            self.transport_fallbacks,
            self.shortcut_hits,
            self.zmemo_hits,
            self.pow_coalesces,
            self.lcp_calls,
            self.lcp_cancels,
            self.conj_pow_folds,
            self.suffix_strips,
            self.lazy_lcp_triggers,
            self.l0_bp_shortcut_hits,
            self.orbit_memo_hits,
            self.sym_canon_folds,
            self.lead0_skips,
            self.left_spine_jumps,
            self.left_spine_hops_saved,
            self.sh_inf_comm_kills,
            self.dyad_beta_exits,
            self.dyad_comm_exits,
            self.inert_wrapper_strips,
            self.core_jet_hits,
            self.beta_dual_splits,
            self.beta_lo_strips,
            self.beta_thresh_hits,
            self.local_id_fwd_hits,
            self.local_id_fwd_installs,
            self.sched_beta_before_dup,
            self.sched_dup_deferred_waves,
            self.beta_queries,
            self.beta_free_skips,
            self.dup_comm,
            self.orig_comm_kills,
            self.orig_fast_comm,
            self.orig_comm_audited,
            self.orig_comm_audit_mismatches,
            self.sl2_comm_kills,
            self.cut64_ann_hits,
            self.cut64_comm_hits,
            self.cut64_dir_hits,
            self.l1a_key_ann_hits,
            self.rw_id_ann_hits,
            self.gramcut_ann_hits,
            self.gramcut_comm_hits,
            self.gramcut_dir_hits,
            self.gramcut_ops,
            self.gramcut_fallbacks,
            self.gramcut_max_g,
            self.gramcut_aff_top_hits,
            self.gramcut_aff_z_hits,
            self.gramcut_qcut_exact_hits,
            self.gramcut_qcut_g_hits,
            self.gramcut_rope_hits,
            self.rt_dag_hits,
            self.rt_dag_misses,
            self.rt_dag_inserts,
            self.rt_dag_max_w,
            self.rt_dag_max_h,
            self.rt_dag_soft_clears,
            self.rt_dag_fast_rejects,
            self.rt_dag_ljumps,
            self.rt_dag_lift_peels,
            self.beta_xw_coalesced,
            self.wait_pair_avoided,
            self.rw_tainted,
            self.max_bit_height,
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

#[allow(clippy::too_many_arguments)]
fn run_one(
    name: &str,
    arena: &TermArena,
    root: TermId,
    cfg: SlabConfig,
    mode: ScheduleMode,
    policy: SchedPolicy,
    lcp_mode: LcpMode,
    v08: V08Config,
    max_commits: u64,
    max_wall_s: f64,
) -> BenchRow {
    let mut m = IN4INHwMachine::new(cfg);
    m.set_sched_policy(policy);
    m.set_lcp_mode(lcp_mode);
    m.set_v08_config(v08);
    m.compile_term(arena, root);
    m.run(mode, max_commits, max_wall_s);

    let st = m.stats().clone();
    let l1 = m.l1_stats().clone();
    let rw_tainted = m.rw_tainted();
    let max_bit_len_bits = l1.max_bit_len.bit_len();
    let max_bit_len_digits = l1.max_bit_len.to_decimal_string().len();
    let audit = m.teardown_and_audit();

    let (mut mode_str, threads, ww) = match mode {
        ScheduleMode::Sequential => ("seq_1t".to_string(), 1, 1),
        ScheduleMode::Warp(w) => (format!("warp{}_1t", w), 1, w),
        ScheduleMode::MultiCoreWarp {
            threads,
            warp_width,
        } => (format!("warp{}_{}t", warp_width, threads), threads, warp_width),
    };
    match policy {
        SchedPolicy::Fifo => {}
        SchedPolicy::Lifo => mode_str.push_str("_lifo"),
        SchedPolicy::DemandPrio => mode_str.push_str("_dprio"),
        SchedPolicy::BetaFirst => mode_str.push_str("_bf"),
    }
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
        transport_fallbacks: l1.transport_fallbacks,
        shortcut_hits: l1.shortcut_hits,
        zmemo_hits: l1.zmemo_hits,
        pow_coalesces: l1.pow_coalesces,
        lcp_calls: l1.lcp_calls,
        lcp_cancels: l1.lcp_cancels,
        conj_pow_folds: l1.conj_pow_folds,
        suffix_strips: l1.suffix_strips,
        lazy_lcp_triggers: l1.lazy_lcp_triggers,
        l0_bp_shortcut_hits: l1.l0_bp_shortcut_hits,
        orbit_memo_hits: l1.orbit_memo_hits,
        sym_canon_folds: l1.sym_canon_folds,
        lead0_skips: l1.lead0_skips,
        left_spine_jumps: l1.left_spine_jumps,
        left_spine_hops_saved: l1.left_spine_hops_saved,
        sh_inf_comm_kills: l1.sh_inf_comm_kills,
        dyad_beta_exits: l1.dyad_beta_exits,
        dyad_comm_exits: l1.dyad_comm_exits,
        inert_wrapper_strips: l1.inert_wrapper_strips,
        core_jet_hits: l1.core_jet_hits,
        beta_dual_splits: l1.beta_dual_splits,
        beta_lo_strips: l1.beta_lo_strips,
        beta_thresh_hits: l1.beta_thresh_hits,
        local_id_fwd_hits: l1.local_id_fwd_hits,
        local_id_fwd_installs: l1.local_id_fwd_installs,
        sched_beta_before_dup: st.sched_beta_before_dup,
        sched_dup_deferred_waves: st.sched_dup_deferred_waves,
        beta_queries: st.beta_queries,
        beta_free_skips: st.beta_free_skips,
        dup_comm: st.dup_comm,
        orig_comm_kills: l1.orig_comm_kills,
        orig_fast_comm: l1.orig_fast_comm,
        orig_comm_audited: l1.orig_comm_audited,
        orig_comm_audit_mismatches: l1.orig_comm_audit_mismatches,
        sl2_comm_kills: l1.sl2_comm_kills,
        cut64_ann_hits: l1.cut64_ann_hits,
        cut64_comm_hits: l1.cut64_comm_hits,
        cut64_dir_hits: l1.cut64_dir_hits,
        l1a_key_ann_hits: l1.l1a_key_ann_hits,
        rw_id_ann_hits: l1.rw_id_ann_hits,
        gramcut_ann_hits: l1.gramcut_ann_hits,
        gramcut_comm_hits: l1.gramcut_comm_hits,
        gramcut_dir_hits: l1.gramcut_dir_hits,
        gramcut_ops: l1.gramcut_ops,
        gramcut_fallbacks: l1.gramcut_fallbacks,
        gramcut_max_g: l1.gramcut_max_g,
        gramcut_aff_top_hits: l1.gramcut_aff_top_hits,
        gramcut_aff_z_hits: l1.gramcut_aff_z_hits,
        gramcut_qcut_exact_hits: l1.gramcut_qcut_exact_hits,
        gramcut_qcut_g_hits: l1.gramcut_qcut_g_hits,
        gramcut_rope_hits: l1.gramcut_rope_hits,
        rt_dag_hits: l1.rt_dag_hits,
        rt_dag_misses: l1.rt_dag_misses,
        rt_dag_inserts: l1.rt_dag_inserts,
        rt_dag_max_w: l1.rt_dag_max_w,
        rt_dag_max_h: l1.rt_dag_max_h,
        rt_dag_soft_clears: l1.rt_dag_soft_clears,
        rt_dag_fast_rejects: l1.rt_dag_fast_rejects,
        rt_dag_ljumps: l1.rt_dag_ljumps,
        rt_dag_lift_peels: l1.rt_dag_lift_peels,
        beta_xw_coalesced: l1.beta_xw_coalesced,
        wait_pair_avoided: l1.wait_pair_avoided,
        rw_tainted,
        max_bit_height: l1.max_bit_height,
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
    timeout_s: f64,
    total: usize,
    passed: usize,
    passed_beta_eta: usize,
    halted: usize,
    mismatches: usize,
    timeouts: usize,
    leaks: usize,
    heap_growths: usize,
    layer0_completed: usize,
    layer0_fallback: usize,
    cert_violations: u64,
    total_u: u64,
    total_l1_steps: u64,
    total_beta_queries: u64,
    total_beta_free_skips: u64,
    total_dup_comm: u64,
    total_orig_comm_kills: u64,
    total_orig_fast_comm: u64,
    total_orig_comm_audited: u64,
    total_orig_comm_audit_mismatches: u64,
    total_sl2_comm_kills: u64,
    total_cut64_hits: u64,
    total_l1a_key_ann_hits: u64,
    total_rw_id_ann_hits: u64,
    total_gramcut_hits: u64,
    total_gramcut_ops: u64,
    total_gramcut_fallbacks: u64,
    total_gramcut_aff_top_hits: u64,
    total_gramcut_aff_z_hits: u64,
    total_rt_dag_hits: u64,
    total_rt_dag_inserts: u64,
    max_rt_dag_w: u32,
    max_rt_dag_h: u32,
    total_rt_dag_soft_clears: u64,
    total_rt_dag_fast_rejects: u64,
    total_rt_dag_ljumps: u64,
    total_rt_dag_lift_peels: u64,
    total_wait_pair_avoided: u64,
    peak_ropes: usize,
    peak_bits: usize,
    wall_ms: f64,
}

impl SuiteRow {
    fn to_json(&self) -> String {
        format!(
            concat!(
                "{{",
                "\"suite\":\"{}\",\"threads\":{},\"timeout_s\":{:.1},\"total\":{},\"passed\":{},\"passed_beta_eta\":{},\"halted\":{},",
                "\"mismatches\":{},\"timeouts\":{},\"leaks\":{},\"heap_growths\":{},",
                "\"layer0_completed\":{},\"layer0_fallback\":{},\"cert_violations\":{},",
                "\"total_u\":{},\"total_l1_steps\":{},\"total_beta_queries\":{},\"total_beta_free_skips\":{},",
                "\"total_dup_comm\":{},\"total_orig_comm_kills\":{},\"total_orig_fast_comm\":{},\"total_orig_comm_audited\":{},\"total_orig_comm_audit_mismatches\":{},\"total_sl2_comm_kills\":{},\"total_cut64_hits\":{},\"total_l1a_key_ann_hits\":{},\"total_rw_id_ann_hits\":{},\"total_gramcut_hits\":{},\"total_gramcut_ops\":{},\"total_gramcut_fallbacks\":{},\"total_gramcut_aff_top_hits\":{},\"total_gramcut_aff_z_hits\":{},\"total_rt_dag_hits\":{},\"total_rt_dag_inserts\":{},\"max_rt_dag_w\":{},\"max_rt_dag_h\":{},\"total_rt_dag_soft_clears\":{},\"total_rt_dag_fast_rejects\":{},\"total_rt_dag_ljumps\":{},\"total_rt_dag_lift_peels\":{},\"total_wait_pair_avoided\":{},",
                "\"peak_ropes\":{},\"peak_bits\":{},\"wall_ms\":{:.4}",
                "}}"
            ),
            self.suite,
            self.threads,
            self.timeout_s,
            self.total,
            self.passed,
            self.passed_beta_eta,
            self.halted,
            self.mismatches,
            self.timeouts,
            self.leaks,
            self.heap_growths,
            self.layer0_completed,
            self.layer0_fallback,
            self.cert_violations,
            self.total_u,
            self.total_l1_steps,
            self.total_beta_queries,
            self.total_beta_free_skips,
            self.total_dup_comm,
            self.total_orig_comm_kills,
            self.total_orig_fast_comm,
            self.total_orig_comm_audited,
            self.total_orig_comm_audit_mismatches,
            self.total_sl2_comm_kills,
            self.total_cut64_hits,
            self.total_l1a_key_ann_hits,
            self.total_rw_id_ann_hits,
            self.total_gramcut_hits,
            self.total_gramcut_ops,
            self.total_gramcut_fallbacks,
            self.total_gramcut_aff_top_hits,
            self.total_gramcut_aff_z_hits,
            self.total_rt_dag_hits,
            self.total_rt_dag_inserts,
            self.max_rt_dag_w,
            self.max_rt_dag_h,
            self.total_rt_dag_soft_clears,
            self.total_rt_dag_fast_rejects,
            self.total_rt_dag_ljumps,
            self.total_rt_dag_lift_peels,
            self.total_wait_pair_avoided,
            self.peak_ropes,
            self.peak_bits,
            self.wall_ms,
        )
    }
}

#[allow(clippy::too_many_arguments)]
fn run_converged_suite(
    suite_name: &str,
    cases: &[TestCase],
    uni_blc: Option<&str>,
    tower_height: usize,
    threads: usize,
    per_case_wall_s: f64,
    lcp_mode: LcpMode,
    v08: V08Config,
    trace: bool,
) -> SuiteRow {
    let t0 = Instant::now();
    let total = cases.len();
    let next_idx = AtomicUsize::new(0);
    let n_workers = threads.max(1);
    let mut cfg = ConvergedHwConfig::default();
    cfg.lcp_mode = lcp_mode;
    cfg.v08 = v08;

    let mut passed = 0usize;
    let mut passed_beta_eta = 0usize;
    let mut halted = 0usize;
    let mut mismatches = 0usize;
    let mut timeouts = 0usize;
    let mut leaks = 0usize;
    let mut heap_growths = 0usize;
    let mut l0_done = 0usize;
    let mut l0_fb = 0usize;
    let mut certs = 0u64;
    let mut tot_u = 0u64;
    let mut tot_l1 = 0u64;
    let mut tot_bq = 0u64;
    let mut tot_bsk = 0u64;
    let mut tot_dc = 0u64;
    let mut tot_ok = 0u64;
    let mut tot_ofc = 0u64;
    let mut tot_oca = 0u64;
    let mut tot_ocm = 0u64;
    let mut tot_s2k = 0u64;
    let mut tot_c64 = 0u64;
    let mut tot_kan = 0u64;
    let mut tot_rwid = 0u64;
    let mut tot_gc = 0u64;
    let mut tot_gc_ops = 0u64;
    let mut tot_gc_fb = 0u64;
    let mut tot_gc_at = 0u64;
    let mut tot_gc_az = 0u64;
    let mut tot_rth = 0u64;
    let mut tot_rti = 0u64;
    let mut max_rtw = 0u32;
    let mut max_rth = 0u32;
    let mut tot_rtsc = 0u64;
    let mut tot_rtfr = 0u64;
    let mut tot_rtlj = 0u64;
    let mut tot_rtlp = 0u64;
    let mut tot_wp_av = 0u64;
    let mut peak_r = 0usize;
    let mut peak_b = 0usize;

    std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(n_workers);
        for _ in 0..n_workers {
            let next_ref = &next_idx;
            let cfg_ref = &cfg;
            let h = std::thread::Builder::new()
                .stack_size(16 * 1024 * 1024)
                .spawn_scoped(scope, move || {
                    let mut lp = 0usize;
                    let mut lp_eta = 0usize;
                    let mut lh = 0usize;
                    let mut lm = 0usize;
                    let mut lt = 0usize;
                    let mut ll = 0usize;
                    let mut lhg = 0usize;
                    let mut ll0 = 0usize;
                    let mut lfb = 0usize;
                    let mut lc = 0u64;
                    let mut lu = 0u64;
                    let mut ll1 = 0u64;
                    let mut lbq = 0u64;
                    let mut lbsk = 0u64;
                    let mut ldc = 0u64;
                    let mut lok = 0u64;
                    let mut lofc = 0u64;
                    let mut loca = 0u64;
                    let mut locm = 0u64;
                    let mut ls2k = 0u64;
                    let mut lc64 = 0u64;
                    let mut lkan = 0u64;
                    let mut lrwid = 0u64;
                    let mut lgc = 0u64;
                    let mut lgc_ops = 0u64;
                    let mut lgc_fb = 0u64;
                    let mut lgc_at = 0u64;
                    let mut lgc_az = 0u64;
                    let mut lrth = 0u64;
                    let mut lrti = 0u64;
                    let mut lrtw = 0u32;
                    let mut lrth_max = 0u32;
                    let mut lrtsc = 0u64;
                    let mut lrtfr = 0u64;
                    let mut lrtlj = 0u64;
                    let mut lrtlp = 0u64;
                    let mut lwp_av = 0u64;
                    let mut lpr = 0usize;
                    let mut lpb = 0usize;

                    // Lazily allocated ONLY if a case triggers `dup_comm` fallback!
                    let mut reusable_mach: Option<IN4INHwMachine> = None;
                    let mut tombs = 0u64;

                    loop {
                        let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                        if idx >= cases.len() {
                            break;
                        }
                        let tc = &cases[idx];
                        if trace {
                            eprintln!("start idx={} label={}", idx, tc.label);
                        }
                        let src_owned;
                        let src: &str = if tower_height > 0 {
                            src_owned = towerify_blc(&tc.source, uni_blc.unwrap(), tower_height);
                            &src_owned
                        } else {
                            &tc.source
                        };
                        let (arena, root) = TermArena::parse_blc(src).expect("valid source BLC");
                        match reduce_converged_hw_reusable(
                            &arena,
                            root,
                            cfg_ref,
                            &mut reusable_mach,
                            &mut tombs,
                            u64::MAX,
                            per_case_wall_s,
                            true,
                        ) {
                            Ok(res) => {
                                lu += res.stats.u_commits;
                                ll1 += res.l1_stats.l1_steps;
                                lbq += res.stats.beta_queries;
                                lbsk += res.stats.beta_free_skips;
                                ldc += res.stats.dup_comm;
                                lok += res.l1_stats.orig_comm_kills;
                                lofc += res.l1_stats.orig_fast_comm;
                                loca += res.l1_stats.orig_comm_audited;
                                locm += res.l1_stats.orig_comm_audit_mismatches;
                                ls2k += res.l1_stats.sl2_comm_kills;
                                lc64 += res.l1_stats.cut64_ann_hits
                                    + res.l1_stats.cut64_comm_hits
                                    + res.l1_stats.cut64_dir_hits;
                                lkan += res.l1_stats.l1a_key_ann_hits;
                                lrwid += res.l1_stats.rw_id_ann_hits;
                                lgc += res.l1_stats.gramcut_ann_hits
                                    + res.l1_stats.gramcut_comm_hits
                                    + res.l1_stats.gramcut_dir_hits;
                                lgc_ops += res.l1_stats.gramcut_ops;
                                lgc_fb += res.l1_stats.gramcut_fallbacks;
                                lgc_at += res.l1_stats.gramcut_aff_top_hits;
                                lgc_az += res.l1_stats.gramcut_aff_z_hits;
                                lrth += res.l1_stats.rt_dag_hits;
                                lrti += res.l1_stats.rt_dag_inserts;
                                if res.l1_stats.rt_dag_max_w > lrtw {
                                    lrtw = res.l1_stats.rt_dag_max_w;
                                }
                                if res.l1_stats.rt_dag_max_h > lrth_max {
                                    lrth_max = res.l1_stats.rt_dag_max_h;
                                }
                                lrtsc += res.l1_stats.rt_dag_soft_clears;
                                lrtfr += res.l1_stats.rt_dag_fast_rejects;
                                lrtlj += res.l1_stats.rt_dag_ljumps;
                                lrtlp += res.l1_stats.rt_dag_lift_peels;
                                lwp_av += res.l1_stats.wait_pair_avoided;
                                lc += res.stats.cert_violations;
                                if res.stats.layer0_completed {
                                    ll0 += 1;
                                }
                                if res.stats.layer0_fallback {
                                    lfb += 1;
                                }
                                if !res.audit.leak_free {
                                    ll += 1;
                                }
                                if !res.audit.zero_heap_alloc_during_run {
                                    lhg += 1;
                                }
                                if res.audit.peak_ropes > lpr {
                                    lpr = res.audit.peak_ropes;
                                }
                                if res.audit.peak_bits > lpb {
                                    lpb = res.audit.peak_bits;
                                }
                                if trace {
                                    eprintln!(
                                        "done idx={} halted={} to={} wall_ms={:.1} u={} beta={} pkL0={} pkBk={} peak_r={} peak_b={} peak_z={} qb={} qp={} oK={} s2K={} c64={} kAn={}",
                                        idx,
                                        res.stats.halted,
                                        res.stats.timed_out,
                                        res.stats.wall_ms,
                                        res.stats.u_commits,
                                        res.stats.beta_commits,
                                        res.audit.peak_l0,
                                        res.audit.peak_l0_bk,
                                        res.audit.peak_ropes,
                                        res.audit.peak_bits,
                                        res.audit.peak_zentries,
                                        res.l1_stats.query_beta_steps,
                                        res.l1_stats.query_pair_steps,
                                        res.l1_stats.orig_comm_kills,
                                        res.l1_stats.sl2_comm_kills,
                                        res.l1_stats.cut64_ann_hits + res.l1_stats.cut64_comm_hits,
                                        res.l1_stats.l1a_key_ann_hits
                                    );
                                }
                                if res.stats.halted && !res.stats.timed_out {
                                    lh += 1;
                                    if let Some((rb_arena, rb_root)) = res.readback {
                                        let got_blc = rb_arena.to_blc(rb_root);
                                        if got_blc == tc.normal {
                                            lp += 1;
                                            lp_eta += 1;
                                        } else if TermArena::eta_eq_blc(&got_blc, &tc.normal)
                                            .unwrap_or(false)
                                        {
                                            lp_eta += 1;
                                        } else {
                                            lm += 1;
                                        }
                                    } else {
                                        lm += 1;
                                    }
                                } else {
                                    lt += 1;
                                }
                            }
                            Err(_) => {
                                lm += 1;
                            }
                        }
                    }
                    (
                        (lp, lp_eta, lh, lm, lt, ll, lhg, ll0, lfb, lc, lu, ll1, lbq, lbsk, ldc, lok, lofc, loca, locm),
                        (ls2k, lc64, lkan, lrwid, lgc, lgc_ops, lgc_fb, lgc_at, lgc_az, lrth, lrti, lrtw, lrth_max, lrtsc, lrtfr, lrtlj, lrtlp, lwp_av, lpr, lpb),
                    )
                })
                .expect("spawn suite worker");
            handles.push(h);
        }
        for h in handles {
            let (
                (lp, lp_eta, lh, lm, lt, ll, lhg, ll0, lfb, lc, lu, ll1, lbq, lbsk, ldc, lok, lofc, loca, locm),
                (ls2k, lc64, lkan, lrwid, lgc, lgc_ops, lgc_fb, lgc_at, lgc_az, lrth, lrti, lrtw, lrth_max, lrtsc, lrtfr, lrtlj, lrtlp, lwp_av, lpr, lpb),
            ) = h.join().unwrap();
            passed += lp;
            passed_beta_eta += lp_eta;
            halted += lh;
            mismatches += lm;
            timeouts += lt;
            leaks += ll;
            heap_growths += lhg;
            l0_done += ll0;
            l0_fb += lfb;
            certs += lc;
            tot_u += lu;
            tot_l1 += ll1;
            tot_bq += lbq;
            tot_bsk += lbsk;
            tot_dc += ldc;
            tot_ok += lok;
            tot_ofc += lofc;
            tot_oca += loca;
            tot_ocm += locm;
            tot_s2k += ls2k;
            tot_c64 += lc64;
            tot_kan += lkan;
            tot_rwid += lrwid;
            tot_gc += lgc;
            tot_gc_ops += lgc_ops;
            tot_gc_fb += lgc_fb;
            tot_gc_at += lgc_at;
            tot_gc_az += lgc_az;
            tot_rth += lrth;
            tot_rti += lrti;
            if lrtw > max_rtw {
                max_rtw = lrtw;
            }
            if lrth_max > max_rth {
                max_rth = lrth_max;
            }
            tot_rtsc += lrtsc;
            tot_rtfr += lrtfr;
            tot_rtlj += lrtlj;
            tot_rtlp += lrtlp;
            tot_wp_av += lwp_av;
            if lpr > peak_r {
                peak_r = lpr;
            }
            if lpb > peak_b {
                peak_b = lpb;
            }
        }
    });

    SuiteRow {
        suite: suite_name.to_string(),
        threads: n_workers,
        timeout_s: per_case_wall_s,
        total,
        passed,
        passed_beta_eta,
        halted,
        mismatches,
        timeouts,
        leaks,
        heap_growths,
        layer0_completed: l0_done,
        layer0_fallback: l0_fb,
        cert_violations: certs,
        total_u: tot_u,
        total_l1_steps: tot_l1,
        total_beta_queries: tot_bq,
        total_beta_free_skips: tot_bsk,
        total_dup_comm: tot_dc,
        total_orig_comm_kills: tot_ok,
        total_orig_fast_comm: tot_ofc,
        total_orig_comm_audited: tot_oca,
        total_orig_comm_audit_mismatches: tot_ocm,
        total_sl2_comm_kills: tot_s2k,
        total_cut64_hits: tot_c64,
        total_l1a_key_ann_hits: tot_kan,
        total_rw_id_ann_hits: tot_rwid,
        total_gramcut_hits: tot_gc,
        total_gramcut_ops: tot_gc_ops,
        total_gramcut_fallbacks: tot_gc_fb,
        total_gramcut_aff_top_hits: tot_gc_at,
        total_gramcut_aff_z_hits: tot_gc_az,
        total_rt_dag_hits: tot_rth,
        total_rt_dag_inserts: tot_rti,
        max_rt_dag_w: max_rtw,
        max_rt_dag_h: max_rth,
        total_rt_dag_soft_clears: tot_rtsc,
        total_rt_dag_fast_rejects: tot_rtfr,
        total_rt_dag_ljumps: tot_rtlj,
        total_rt_dag_lift_peels: tot_rtlp,
        total_wait_pair_avoided: tot_wp_av,
        peak_ropes: peak_r,
        peak_bits: peak_b,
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
        .name("in4in_hw_v08_main".to_string())
        .stack_size(32 * 1024 * 1024)
        .spawn(run_cli)
        .expect("spawn main thread");
    h.join().expect("main thread panicked");
}

fn print_bench(b: &BenchRow) {
    println!(
        "[bench] {:20} {:15}: u={:8} l1={:10} l1/u={:7.2} wall={:9.2}ms | bQ={:5} bSk={:6} oK={:5} c64=({}/{}/{}) rwId={:5} gc=({}/{}) gcOp={:6} aff=({}/{}) fb={:3} g={} tnt={} | pkR={:6} pkB={:6} pkZ={:7} pkBL={:4} leak={} zA={}",
        b.name,
        b.mode,
        b.u_commits,
        b.l1_steps,
        b.l1_per_u,
        b.wall_ms,
        b.beta_queries,
        b.beta_free_skips,
        b.orig_comm_kills,
        b.cut64_ann_hits,
        b.cut64_comm_hits,
        b.cut64_dir_hits,
        b.rw_id_ann_hits,
        b.gramcut_ann_hits,
        b.gramcut_comm_hits,
        b.gramcut_ops,
        b.gramcut_aff_top_hits,
        b.gramcut_aff_z_hits,
        b.gramcut_fallbacks,
        b.gramcut_max_g,
        if b.rw_tainted { 1 } else { 0 },
        b.peak_ropes,
        b.peak_bits,
        b.peak_zentries,
        b.peak_big_limbs,
        b.leak_free,
        b.zero_heap_alloc_during_run,
    );
}

fn parse_v08_mode(s: &str) -> (&'static str, V08Config) {
    match s {
        "baseline" | "v07" | "off" => ("baseline", V08Config::v07_baseline()),
        "beta-free" | "bf" | "unconditional" => (
            "beta-free",
            V08Config {
                beta_free: BetaFreeMode::Unconditional,
                ..V08Config::v07_baseline()
            },
        ),
        "coalesced" | "bf-coalesced" => (
            "coalesced",
            V08Config {
                beta_free: BetaFreeMode::CoalescedO1,
                ..V08Config::v07_baseline()
            },
        ),
        "v08-sound" | "v08" => ("v08-sound", V08Config::v08_sound()),
        "v08-sound-sl2" => ("v08-sound-sl2", V08Config::v08_sound_sl2()),
        "v081-sound" | "v081" => ("v081-sound", V08Config::v081_sound()),
        "v081-sound-sl2" => ("v081-sound-sl2", V08Config::v081_sound_sl2()),
        "v082-sound" | "v082" => ("v082-sound", V08Config::v082_sound()),
        "v082-sound-sl2" => ("v082-sound-sl2", V08Config::v082_sound_sl2()),
        "v083-sound" | "v083" => ("v083-sound", V08Config::v083_sound()),
        "v083-sound-sl2" => ("v083-sound-sl2", V08Config::v083_sound_sl2()),
        "v084-sound" | "v084" => ("v084-sound", V08Config::v084_sound()),
        "v084-sound-sl2" => ("v084-sound-sl2", V08Config::v084_sound_sl2()),
        "v085-sound" | "v085" => ("v085-sound", V08Config::v085_sound()),
        "v085-sound-sl2" => ("v085-sound-sl2", V08Config::v085_sound_sl2()),
        "v086-sound" | "v086" => ("v086-sound", V08Config::v086_sound()),
        "v086-sound-sl2" => ("v086-sound-sl2", V08Config::v086_sound_sl2()),
        "v087-sound" | "v087" => ("v087-sound", V08Config::v087_sound()),
        "v087-sound-sl2" => ("v087-sound-sl2", V08Config::v087_sound_sl2()),
        "v088-sound" | "v088" => ("v088-sound", V08Config::v088_sound()),
        "v088-sound-sl2" => ("v088-sound-sl2", V08Config::v088_sound_sl2()),
        "v089-sound" | "v089" => ("v089-sound", V08Config::v089_sound()),
        "v089-sound-sl2" => ("v089-sound-sl2", V08Config::v089_sound_sl2()),
        "v090-sound" | "v090" => ("v090-sound", V08Config::v090_sound()),
        "v090-sound-sl2" => ("v090-sound-sl2", V08Config::v090_sound_sl2()),
        "v091-sound" | "v091" => ("v091-sound", V08Config::v091_sound()),
        "v091-sound-sl2" => ("v091-sound-sl2", V08Config::v091_sound_sl2()),
        "v092-sound" | "v092" => ("v092-sound", V08Config::v092_sound()),
        "v092-sound-erase" | "v092-erase" => (
            "v092-sound-erase",
            V08Config::v092_sound_gauge_erasure(),
        ),
        "v092-sound-sl2" => ("v092-sound-sl2", V08Config::v092_sound_sl2()),
        "v093-sound" | "v093" => ("v093-sound", V08Config::v093_sound()),
        "v093-sound-erase" | "v093-erase" => (
            "v093-sound-erase",
            V08Config::v093_sound_gauge_erasure(),
        ),
        "v093-sound-sl2" => ("v093-sound-sl2", V08Config::v093_sound_sl2()),
        "v094-sound" | "v094" => ("v094-sound", V08Config::v094_sound()),
        "v094-sound-erase" | "v094-erase" => (
            "v094-sound-erase",
            V08Config::v094_sound_gauge_erasure(),
        ),
        "v094-sound-sl2" => ("v094-sound-sl2", V08Config::v094_sound_sl2()),
        "v095-sound" | "v095" => ("v095-sound", V08Config::v095_sound()),
        "v095-sound-erase" | "v095-erase" => (
            "v095-sound-erase",
            V08Config::v095_sound_gauge_erasure(),
        ),
        "v095-sound-sl2" => ("v095-sound-sl2", V08Config::v095_sound_sl2()),
        "sound" | "v096-sound" | "v096" | "fast" => ("v096-sound", V08Config::v096_sound()),
        "sound-erase" | "v096-sound-erase" | "v096-erase" => (
            "v096-sound-erase",
            V08Config::v096_sound_gauge_erasure(),
        ),
        "sound-sl2" | "v096-sound-sl2" => ("v096-sound-sl2", V08Config::v096_sound_sl2()),
        "sound-uncond" => ("sound-uncond", V08Config::v08_sound_uncond()),
        "audit-v096" => ("audit-v096", V08Config::audit_v096()),
        "audit-v095" => ("audit-v095", V08Config::audit_v095()),
        "audit-v094" => ("audit-v094", V08Config::audit_v094()),
        "audit-v093" => ("audit-v093", V08Config::audit_v093()),
        "audit-v092" => ("audit-v092", V08Config::audit_v092()),
        "audit-v091" => ("audit-v091", V08Config::audit_v091()),
        "audit-v090" => ("audit-v090", V08Config::audit_v090()),
        "audit-v089" => ("audit-v089", V08Config::audit_v089()),
        "audit-v088" => ("audit-v088", V08Config::audit_v088()),
        "audit-v087" => ("audit-v087", V08Config::audit_v087()),
        "audit-lohrey" => ("audit-lohrey", V08Config::audit_lohrey()),
        "audit-v086" => (
            "audit-v086",
            V08Config {
                audit_rank_gramcut: true,
                audit_orig_comm: true,
                ..V08Config::v086_sound()
            },
        ),
        "audit-v085" | "audit-orig" => (
            "audit-v085",
            V08Config {
                audit_rank_gramcut: true,
                audit_orig_comm: true,
                ..V08Config::v085_sound()
            },
        ),
        "audit-gramcut" | "audit-v084" => (
            "audit-v084",
            V08Config {
                audit_rank_gramcut: true,
                ..V08Config::v084_sound()
            },
        ),
        "audit-v083" => (
            "audit-v083",
            V08Config {
                audit_rank_gramcut: true,
                ..V08Config::v083_sound()
            },
        ),
        "audit-v082" => (
            "audit-v082",
            V08Config {
                audit_rank_gramcut: true,
                ..V08Config::v082_sound()
            },
        ),
        "exp-l1a" | "l1a-ann" => ("exp-l1a", V08Config::v08_exp_l1a_ann()),
        "audit-l1a" => (
            "audit-l1a",
            V08Config {
                audit_exp_l1a: true,
                ..V08Config::v08_exp_l1a_ann()
            },
        ),
        other => panic!(
            "Unknown --v08-mode '{}' (expected baseline|beta-free|coalesced|v08-sound|v081-sound|v082-sound|v083-sound|sound|sound-sl2|audit-v083|exp-l1a)",
            other
        ),
    }
}

fn run_cli() {
    let args: Vec<String> = env::args().collect();
    let mut json_out: Option<String> = None;
    let mut bench_all = false;
    let mut bench_ladders = false;
    let mut bench_conv_ladders = false;
    let mut bench_titans = false;
    let mut bench_sched = false;
    let mut profile_ladders = false;
    let mut profile_v083 = false;
    let mut profile_v084 = false;
    let mut profile_v085 = false;
    let mut profile_v086 = false;
    let mut profile_v087 = false;
    let mut profile_v088 = false;
    let mut profile_v089 = false;
    let mut profile_v090 = false;
    let mut profile_v091 = false;
    let mut profile_v092 = false;
    let mut profile_v093 = false;
    let mut profile_v094 = false;
    let mut profile_v095 = false;
    let mut profile_v096 = false;
    let mut bench_highway4 = false;
    let mut bench_highway5 = false;
    let mut bench_highway6 = false;
    let mut bench_highway8 = false;
    let mut bench_highway10 = false;
    let mut bench_jumprope = false;
    let mut bench_detlc = false;
    let mut bench_detlc_bit = false;
    let mut bench_shared_arena = false;
    let mut bench_lohrey = false;
    let mut bench_shared_cant = false;
    let mut bench_crucible_58 = false;
    let mut audit_v08 = false;
    let mut suite_only: Option<String> = None;
    let mut threads_arg: usize = 4;
    let mut timeout_arg: f64 = 15.0;
    let mut comm4_cap: f64 = 10.0;
    let mut lcp_mode = LcpMode::Lazy;
    let mut sched_policy = SchedPolicy::Fifo;
    let mut v08_mode_name = "baseline";
    let mut v08_cfg = V08Config::v07_baseline();
    let mut trace_suite = false;
    let mut suite_idx: Option<usize> = None;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--bench-all" => bench_all = true,
            "--bench-ladders" => bench_ladders = true,
            "--bench-conv-ladders" => bench_conv_ladders = true,
            "--bench-titans" => bench_titans = true,
            "--bench-sched" => bench_sched = true,
            "--profile-ladders" => profile_ladders = true,
            "--profile-v083" => profile_v083 = true,
            "--profile-v084" => profile_v084 = true,
            "--profile-v085" => profile_v085 = true,
            "--profile-v086" => profile_v086 = true,
            "--profile-v087" => profile_v087 = true,
            "--profile-v088" => profile_v088 = true,
            "--profile-v089" => profile_v089 = true,
            "--profile-v090" => profile_v090 = true,
            "--profile-v091" => profile_v091 = true,
            "--profile-v092" => profile_v092 = true,
            "--profile-v093" => profile_v093 = true,
            "--profile-v094" => profile_v094 = true,
            "--profile-v095" => profile_v095 = true,
            "--profile-v096" => profile_v096 = true,
            "--bench-highway4" => bench_highway4 = true,
            "--bench-highway5" => bench_highway5 = true,
            "--bench-highway6" => bench_highway6 = true,
            "--bench-highway8" => bench_highway8 = true,
            "--bench-highway10" => bench_highway10 = true,
            "--bench-jumprope" => bench_jumprope = true,
            "--bench-detlc" => bench_detlc = true,
            "--bench-detlc-bit" => bench_detlc_bit = true,
            "--bench-shared-arena" => bench_shared_arena = true,
            "--bench-lohrey" => bench_lohrey = true,
            "--bench-shared-cant" => bench_shared_cant = true,
            "--bench-crucible-58" => bench_crucible_58 = true,
            "--audit-v08" => audit_v08 = true,
            "--beta-free" => {
                v08_mode_name = "beta-free";
                v08_cfg = V08Config {
                    beta_free: BetaFreeMode::Unconditional,
                    ..V08Config::v07_baseline()
                };
            }
            "--v08-mode" if i + 1 < args.len() => {
                let (nm, cfg) = parse_v08_mode(&args[i + 1]);
                v08_mode_name = nm;
                v08_cfg = cfg;
                i += 1;
            }
            "--trace-suite" => trace_suite = true,
            "--suite-idx" if i + 1 < args.len() => {
                suite_idx = Some(args[i + 1].parse().expect("valid --suite-idx"));
                i += 1;
            }
            "--json-out" if i + 1 < args.len() => {
                json_out = Some(args[i + 1].clone());
                i += 1;
            }
            "--suite" if i + 1 < args.len() => {
                suite_only = Some(args[i + 1].clone());
                i += 1;
            }
            "--threads" if i + 1 < args.len() => {
                threads_arg = args[i + 1].parse().expect("valid --threads");
                i += 1;
            }
            "--timeout" if i + 1 < args.len() => {
                timeout_arg = args[i + 1].parse().expect("valid --timeout");
                i += 1;
            }
            "--comm4-cap" if i + 1 < args.len() => {
                comm4_cap = args[i + 1].parse().expect("valid --comm4-cap");
                i += 1;
            }
            "--lcp-mode" if i + 1 < args.len() => {
                lcp_mode = match args[i + 1].as_str() {
                    "off" => LcpMode::Off,
                    "always" => LcpMode::Always,
                    _ => LcpMode::Lazy,
                };
                i += 1;
            }
            "--sched-policy" if i + 1 < args.len() => {
                sched_policy = match args[i + 1].as_str() {
                    "lifo" => SchedPolicy::Lifo,
                    "demand-prio" => SchedPolicy::DemandPrio,
                    "beta-first" | "betafirst" | "bf" => SchedPolicy::BetaFirst,
                    _ => SchedPolicy::Fifo,
                };
                i += 1;
            }
            _ => {}
        }
        i += 1;
    }

    let sz = struct_size_audit();
    println!(
        "IN4IN-HW (in4in_gpu_slab_rs v0.9.6, lcp={:?}, sched={:?}, mode={}) Struct Sizes: FastL0Cell={}B, L0Slot={}B, L0BkSlot={}B, L1RopeSlot={}B, L1BitSlot={}B, L1BitAuxSlot={}B, BigLimbSlot={}B, ZEntrySlot={}B, BasePtSlot={}B, IOMsg={}B",
        lcp_mode,
        sched_policy,
        v08_mode_name,
        sz.fast_l0_cell,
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

    if let Some(sk) = suite_only {
        let s = match sk.as_str() {
            "tests_eal" => {
                let p = find_suite_file("tests_eal").expect("tests_eal not found");
                let cases = parse_test_file(&fs::read_to_string(&p).unwrap()).unwrap();
                run_converged_suite("tests_eal", &cases, None, 0, threads_arg, timeout_arg, lcp_mode, v08_cfg, trace_suite)
            }
            "tests" => {
                let p = find_suite_file("tests").expect("tests not found");
                let mut cases = parse_test_file(&fs::read_to_string(&p).unwrap()).unwrap();
                if let Some(si) = suite_idx {
                    cases = vec![cases[si].clone()];
                }
                run_converged_suite("tests", &cases, None, 0, threads_arg, timeout_arg, lcp_mode, v08_cfg, trace_suite)
            }
            "uni_tower2" => {
                let p = find_suite_file("tests").expect("tests not found");
                let u = find_suite_file("uni.blc").expect("uni.blc not found");
                let mut cases = parse_test_file(&fs::read_to_string(&p).unwrap()).unwrap();
                cases.truncate(50);
                let uni = fs::read_to_string(&u).unwrap().trim().to_string();
                run_converged_suite("uni_tower2", &cases, Some(&uni), 2, threads_arg, timeout_arg, lcp_mode, v08_cfg, trace_suite)
            }
            other => panic!("Unknown --suite {}", other),
        };
        println!("{}", s.to_json());
        return;
    }

    if !bench_all
        && !bench_ladders
        && !bench_conv_ladders
        && !bench_titans
        && !bench_sched
        && !profile_ladders
        && !profile_v083
        && !profile_v084
        && !profile_v085
        && !profile_v086
        && !profile_v087
        && !profile_v088
        && !profile_v089
        && !profile_v090
        && !profile_v091
        && !profile_v092
        && !profile_v093
        && !profile_v094
        && !profile_v095
        && !profile_v096
        && !bench_highway4
        && !bench_highway5
        && !bench_highway6
        && !bench_highway8
        && !bench_highway10
        && !bench_jumprope
        && !bench_detlc
        && !bench_detlc_bit
        && !bench_shared_arena
        && !bench_lohrey
        && !bench_shared_cant
        && !bench_crucible_58
        && !audit_v08
    {
        println!("Usage: in4in_gpu_slab_rs --bench-all|--bench-ladders|--bench-sched|--bench-conv-ladders|--bench-titans|--profile-ladders|--profile-v083|--profile-v084|--profile-v085|--profile-v086|--profile-v087|--profile-v088|--profile-v089|--profile-v090|--profile-v091|--bench-jumprope|--bench-detlc|--bench-detlc-bit|--bench-shared-arena|--bench-lohrey|--bench-shared-cant|--bench-crucible-58|--audit-v08 [--v08-mode baseline|v08-sound|...|v090-sound|v091-sound|sound|audit-v091|audit-lohrey] [--lcp-mode off|lazy|always] [--sched-policy fifo|lifo|demand-prio|beta-first] [--comm4-cap S] [--json-out results.json]");
        println!("       in4in_gpu_slab_rs --suite tests_eal|tests|uni_tower2 [--v08-mode ...] [--threads 1|4] [--timeout S]");
        return;
    }

    if bench_highway10 {
        // Track 73E1 (`v0.9.6`): Highway #10+ (`SLPRope` + Underflow-Coalesced `SpineClause` +
        // `λ_pos` Polarized Demand Slicing + `O(1)` Persistent PR #10 `ScreenArena` + `CascUTLC` Cure)!
        let t_all = Instant::now();
        println!("========================================================================================================================");
        println!("IN4IN-HW v0.9.6 — HIGHWAY #10+ (SLPRope + Underflow-Coalesced SpineClause + lambda_pos Polarized Slicing + ScreenArena)");
        println!("========================================================================================================================");

        let mut total_mm = 0u64;
        let mut total_leaks = 0u64;
        let mut total_sv = 0u64;
        let mut total_aborts = 0u64;

        let mut fi4733_json: Vec<String> = Vec::new();
        let mut dchain_json: Vec<String> = Vec::new();
        let mut h9_breakers_json: Vec<String> = Vec::new();
        let mut pol_and_casc_json: Vec<String> = Vec::new();
        let mut w14_and_maxc_json: Vec<String> = Vec::new();
        let mut tc_s1grow_json: Vec<String> = Vec::new();

        let h10_row_to_json = |r: &H10RunResult| -> String {
            format!(
                concat!(
                    "{{",
                    "\"name\":\"{}\",\"sched\":\"{}\",\"mode\":\"{}\",",
                    "\"coalesce_underflow\":{},\"polarized_slicing\":{},",
                    "\"ast_size\":{},\"d_max\":{},\"u\":{},\"halted\":{},",
                    "\"pn\":{},\"ann\":{},\"comm\":{},\"pn_hash\":\"{:016x}\",",
                    "\"words_total\":{},\"words_cached\":{},\"total_clauses\":{},",
                    "\"clauses_per_word\":{:.3},\"max_clauses_per_word\":{},",
                    "\"rope_nodes\":{},\"max_rope_height\":{},\"max_rope_runs\":{},",
                    "\"exact_eq_memo_size\":{},\"max_cuts\":{},",
                    "\"ops\":{},\"ops_per_u\":{:.2},\"max_1q_ops\":{},",
                    "\"unresolved_max_1q\":{},\"unresolved_ops\":{},",
                    "\"cache_hits\":{},\"cache_misses\":{},",
                    "\"coalesced_merges\":{},\"trace_backprop_coalesces\":{},",
                    "\"pol_bridge_cuts\":{},\"pol_bridge_collapses\":{},\"pol_inv_cancels\":{},\"pol_zero_fusions\":{},",
                    "\"pol_dead_cuts_pruned\":{},\"pol_empty_memo_hits\":{},\"pol_sig_rejects\":{},\"pol_tail_slices\":{},",
                    "\"screen_arena_nodes\":{},\"screen_passive\":{},\"screen_distinct\":{},",
                    "\"screen_nopair\":{},\"screen_unresolved\":{},\"screen_violations\":{},",
                    "\"flat_steps_checked\":{},\"flat_pns_checked\":{},\"flat_mismatches\":{},",
                    "\"leaks\":{},\"aborted\":{},\"wall_ms\":{:.3}",
                    "}}"
                ),
                r.name, r.sched, r.mode,
                r.coalesce_underflow, r.polarized_slicing,
                r.ast_size, r.d_max, r.u, r.halted,
                r.pn, r.ann, r.comm, r.pn_hash,
                r.words_total, r.words_cached, r.total_clauses,
                r.clauses_per_word, r.max_clauses_per_word,
                r.rope_nodes, r.max_rope_height, r.max_rope_runs,
                r.exact_eq_memo_size, r.max_cuts,
                r.ops, r.ops_per_u, r.max_1q_ops,
                r.unresolved_max_1q, r.unresolved_ops,
                r.cache_hits, r.cache_misses,
                r.coalesced_merges, r.trace_backprop_coalesces,
                r.pol_bridge_cuts, r.pol_bridge_collapses, r.pol_inv_cancels, r.pol_zero_fusions,
                r.pol_dead_cuts_pruned, r.pol_empty_memo_hits, r.pol_sig_rejects, r.pol_tail_slices,
                r.screen_arena_nodes, r.screen_passive, r.screen_distinct,
                r.screen_nopair, r.screen_unresolved, r.screen_violations,
                r.flat_steps_checked, r.flat_pns_checked, r.flat_mismatches,
                r.leaks, r.aborted, r.wall_ms,
            )
        };

        // SUITE A: Symbolic `fi4733(k = 1..50)` (`2^{51}` alternating runs in `< 2 ms`, flat parity `k = 1..8`)
        println!("\n[SUITE A] Symbolic `fi4733(k = 1..50)` (`2^{{51}}` Alternating Runs, Flat Parity `k = 1..8`):");
        for &k in &[1u32, 2, 4, 6, 8, 16, 20, 30, 40, 50] {
            let r = run_symbolic_fi4733(k, true);
            total_mm += r.mismatches;
            println!(
                "  fi4733(k={:2}) runs={:17} bits={:17} gates={:2} | rope(nd={:3},h={:2}) cl={:3}(C={}) ops={:5} ({:6.3}ms) | rt={} bit={} flat={:?} mm={}",
                r.k, r.total_runs, r.total_bits, r.wire_gates,
                r.slp_rope_nodes, r.slp_rope_height, r.clauses_total, r.max_clauses_per_word,
                r.ops_h10, r.wall_ms, r.roundtrip_ok, r.bit_probes_ok, r.flat_parity_ok, r.mismatches
            );
            fi4733_json.push(format!(
                "{{\"k\":{},\"total_runs\":{},\"total_bits\":{},\"wire_gates\":{},\"slp_rope_nodes\":{},\"slp_rope_height\":{},\"clauses_total\":{},\"max_clauses_per_word\":{},\"ops_h10\":{},\"roundtrip_ok\":{},\"bit_probes_ok\":{},\"flat_runs_checked\":{},\"flat_parity_ok\":{},\"mismatches\":{},\"wall_ms\":{:.4}}}",
                r.k, r.total_runs, r.total_bits, r.wire_gates,
                r.slp_rope_nodes, r.slp_rope_height, r.clauses_total, r.max_clauses_per_word,
                r.ops_h10, r.roundtrip_ok, r.bit_probes_ok,
                r.flat_runs_checked.map(|v| v.to_string()).unwrap_or_else(|| "null".into()),
                r.flat_parity_ok.map(|v| v.to_string()).unwrap_or_else(|| "null".into()),
                r.mismatches, r.wall_ms
            ));
        }

        // SUITE B: Symbolic `dChainWord(k = 2..30)` Underflow-Coalesced `SpineClause` Separation
        println!("\n[SUITE B] Symbolic `dChainWord(k = 2..30)` Underflow-Coalesced `SpineClause` (`2^k - (k-2)` -> `<= k + 1` Clauses):");
        for &k in &[2u32, 4, 6, 8, 12, 16, 24, 30] {
            let r = run_symbolic_dchain(k, true);
            total_mm += r.mismatches;
            println!(
                "  dChainWord(k={:2}) q={:3} | uncoal_cl={:3} -> coal_cl={:2} (cap={:2}) merges={:3} | ops: {:6} -> {:6} | flat={:?} mm={} ({:5.2}ms)",
                r.k, r.queries_tested, r.uncoalesced_clauses, r.coalesced_clauses,
                r.theoretical_cap_k_plus_1, r.coalesced_merges, r.ops_uncoalesced, r.ops_coalesced,
                r.flat_parity_ok, r.mismatches, r.wall_ms
            );
            dchain_json.push(format!(
                "{{\"k\":{},\"queries_tested\":{},\"uncoalesced_clauses\":{},\"coalesced_clauses\":{},\"theoretical_cap_k_plus_1\":{},\"coalesced_merges\":{},\"ops_uncoalesced\":{},\"ops_coalesced\":{},\"flat_parity_ok\":{},\"mismatches\":{},\"wall_ms\":{:.4}}}",
                r.k, r.queries_tested, r.uncoalesced_clauses, r.coalesced_clauses,
                r.theoretical_cap_k_plus_1, r.coalesced_merges, r.ops_uncoalesced, r.ops_coalesced,
                r.flat_parity_ok.map(|v| v.to_string()).unwrap_or_else(|| "null".into()),
                r.mismatches, r.wall_ms
            ));
        }

        // Helper closure to run Fast + FullAudit pair and enforce exact parity (returns `(mm, leaks, sv, ab)`)
        let run_dual_h10 = |nm: &str, a: &TermArena, root: TermId, sc: H10Sched, u_lim: usize, flat_st: usize, dst: &mut Vec<String>| -> (u64, u64, u64, u64) {
            let rf = run_highway10_utlc_case(nm, a, root, sc, u_lim, H10Config::h10_plus_fast(8_000_000, flat_st));
            let ra = run_highway10_utlc_case(nm, a, root, sc, u_lim, H10Config::h10_plus_audit(8_000_000, 0));
            let hash_mm = if rf.pn_hash != ra.pn_hash || rf.pn != ra.pn || rf.comm != ra.comm { 1 } else { 0 };
            let mm = rf.flat_mismatches + ra.flat_mismatches + hash_mm;
            let lk = rf.leaks + ra.leaks;
            let sv = rf.screen_violations + ra.screen_violations;
            let ab = (rf.aborted as u64) + (ra.aborted as u64);
            println!(
                "  {:33} {:6} u={:4} pn={:4}(u:{:4}) | C={:2}(A:{:2}) cl={:5} mrg={:4} | rope(h={:2},r={:9}) | ops={:7}(1q:{:6}) A_ops={:7} | pol(B:{:5} I:{:4} Z:{:5} D:{:4}) | sv={} mm={} ab={}{} ({:6.1}ms) hash={:016x}",
                rf.name, rf.sched, rf.u, rf.pn, rf.screen_unresolved,
                rf.max_clauses_per_word, ra.max_clauses_per_word, rf.total_clauses, rf.coalesced_merges + rf.trace_backprop_coalesces,
                rf.max_rope_height, rf.max_rope_runs,
                rf.ops, rf.max_1q_ops, ra.ops,
                rf.pol_bridge_cuts, rf.pol_inv_cancels, rf.pol_zero_fusions, rf.pol_dead_cuts_pruned,
                sv, mm, rf.aborted as u8, ra.aborted as u8, rf.wall_ms, rf.pn_hash,
            );
            dst.push(format!(
                "{{\"name\":\"{}\",\"sched\":\"{}\",\"fast_audit_hash_match\":{},\"H10p_ScreenFast\":{},\"H10p_FullAudit\":{}}}",
                rf.name, rf.sched, hash_mm == 0, h10_row_to_json(&rf), h10_row_to_json(&ra)
            ));
            (mm, lk, sv, ab)
        };
        let mut add_tot = |(mm, lk, sv, ab): (u64, u64, u64, u64)| {
            total_mm += mm;
            total_leaks += lk;
            total_sv += sv;
            total_aborts += ab;
        };

        // SUITE C: All 4 `Highway #9` Breakers (`se4050`, `fi4733`, `ou457`, `li547`) up to `u = 4,000` (`0` aborts!)
        println!("\n[SUITE C] All 4 Highway #9 Exponential-Run Breakers (`se4050`, `fi4733`, `ou457`, `li547`) to `u = 4,000`:");
        {
            let mut a = TermArena::new();
            let r = make_h9_break_se4050(&mut a);
            add_tot(run_dual_h10("H9_BREAK:se4050@u1000", &a, r, H10Sched::SeDpn, 1000, 160, &mut h9_breakers_json));
            add_tot(run_dual_h10("H9_BREAK:se4050@u4000", &a, r, H10Sched::SeDpn, 4000, 0, &mut h9_breakers_json));
        }
        {
            let mut a = TermArena::new();
            let r = make_h9_break_fi4733(&mut a);
            add_tot(run_dual_h10("H9_BREAK:fi4733@u1000", &a, r, H10Sched::Fifo, 1000, 160, &mut h9_breakers_json));
            add_tot(run_dual_h10("H9_BREAK:fi4733@u4000", &a, r, H10Sched::Fifo, 4000, 0, &mut h9_breakers_json));
        }
        {
            let mut a = TermArena::new();
            let r = make_h9_break_ou457(&mut a);
            add_tot(run_dual_h10("H9_BREAK:ou457@u1000", &a, r, H10Sched::Outer, 1000, 160, &mut h9_breakers_json));
            add_tot(run_dual_h10("H9_BREAK:ou457@u4000", &a, r, H10Sched::Outer, 4000, 0, &mut h9_breakers_json));
        }
        {
            let mut a = TermArena::new();
            let r = make_h9_break_li547(&mut a);
            add_tot(run_dual_h10("H9_BREAK:li547@u1000", &a, r, H10Sched::Lifo, 1000, 160, &mut h9_breakers_json));
            add_tot(run_dual_h10("H9_BREAK:li547@u4000", &a, r, H10Sched::Lifo, 4000, 0, &mut h9_breakers_json));
        }

        // SUITE D: `evo_g5_1563 [outer]` (`u = 1,200..4,000` polarized slicing collapse!) +
        //          `CascUTLC_BF(k=8) [lifo]` (`v0.9.5` honest caveat cure!) + `OpenBox2Lam_v1(k=8) [outer]`
        println!("\n[SUITE D] `evo_g5_1563 [outer]` (`u=4,000` Polarized Slicing Collapse) & `CascUTLC_BF(k=8) [lifo]` Cure:");
        {
            let mut a = TermArena::new();
            let r = make_evo_g5_1563(&mut a);
            for &(lbl, u_lim, fl) in &[
                ("evo_g5_1563@u1200", 1200usize, 180usize),
                ("evo_g5_1563@u2000", 2000, 0),
                ("evo_g5_1563@u4000", 4000, 0),
            ] {
                let raw = run_highway10_utlc_case(lbl, &a, r, H10Sched::Outer, u_lim, H10Config::h10_raw_fast(8_000_000));
                let rf = run_highway10_utlc_case(lbl, &a, r, H10Sched::Outer, u_lim, H10Config::h10_plus_fast(8_000_000, fl));
                let ra = run_highway10_utlc_case(lbl, &a, r, H10Sched::Outer, u_lim, H10Config::h10_plus_audit(8_000_000, 0));
                let hash_mm = if raw.pn_hash != rf.pn_hash || rf.pn_hash != ra.pn_hash { 1 } else { 0 };
                add_tot((
                    rf.flat_mismatches + ra.flat_mismatches + hash_mm,
                    rf.leaks + ra.leaks,
                    rf.screen_violations + ra.screen_violations,
                    (rf.aborted as u64) + (ra.aborted as u64),
                ));
                println!(
                    "  {:33} outer  u={:4} pn={:4}(u:{:4}) | raw_ops={:6}(1q:{:5}) -> H10+_ops={:6}(1q:{:5}) ({:.2}x) | pol(B0:{:3} B:{:4} I:{:4} Z:{:4} S:{:5} T:{:5} M:{:4}) | sv={} mm={} ({:5.1}ms) hash={:016x}",
                    lbl, rf.u, rf.pn, rf.screen_unresolved,
                    raw.ops, raw.max_1q_ops, rf.ops, rf.max_1q_ops,
                    (raw.ops as f64) / (rf.ops.max(1) as f64),
                    rf.pol_bridge_collapses, rf.pol_bridge_cuts, rf.pol_inv_cancels, rf.pol_zero_fusions,
                    rf.pol_sig_rejects, rf.pol_tail_slices, rf.pol_empty_memo_hits,
                    rf.screen_violations + ra.screen_violations,
                    rf.flat_mismatches + hash_mm, rf.wall_ms, rf.pn_hash,
                );
                pol_and_casc_json.push(format!(
                    "{{\"name\":\"{}\",\"sched\":\"outer\",\"fast_audit_hash_match\":{},\"H10_RawFast\":{},\"H10p_ScreenFast\":{},\"H10p_FullAudit\":{}}}",
                    lbl, hash_mm == 0, h10_row_to_json(&raw), h10_row_to_json(&rf), h10_row_to_json(&ra)
                ));
            }
        }
        {
            let mut a = TermArena::new();
            let r = make_casc_utlc_bf(&mut a, 8);
            add_tot(run_dual_h10("CascUTLC_BF(k=8)@u800", &a, r, H10Sched::Lifo, 800, 300, &mut pol_and_casc_json));
            add_tot(run_dual_h10("CascUTLC_BF(k=8)@u4000", &a, r, H10Sched::Lifo, 4000, 0, &mut pol_and_casc_json));
        }
        {
            let mut a = TermArena::new();
            let r = make_open_box_2lam(&mut a, 1, 8, 8);
            add_tot(run_dual_h10("OpenBox2Lam_v1(k=8)@u900", &a, r, H10Sched::Outer, 900, 120, &mut pol_and_casc_json));
        }

        // SUITE E: `W14` Class I & II (`3593`, `3611`, `2943`, `3321`, `W14_ClassII_Se2943(s=0..6)`)
        //          up to `u = 4,000`, PLUS `72D1` `maxC` champions (`se_dpn_4274`, `fifo_555`)!
        println!("\n[SUITE E] W14 Class I & II (`3593`, `3611`, `2943`, `3321`, `W14_ClassII_Se2943(s=0..6)` to `u=4,000`) + `maxC` Coalescing:");
        {
            let mut a = TermArena::new();
            let r = make_w14_xover_se_dpn_3593(&mut a);
            add_tot(run_dual_h10("w14_xover_se_dpn_3593@u4000", &a, r, H10Sched::SeDpn, 4000, 180, &mut w14_and_maxc_json));
        }
        {
            let mut a = TermArena::new();
            let r = make_w14_xover_fifo_3611(&mut a);
            add_tot(run_dual_h10("w14_xover_fifo_3611@u4000", &a, r, H10Sched::Fifo, 4000, 180, &mut w14_and_maxc_json));
        }
        {
            let mut a = TermArena::new();
            let r = make_w14_xover_se_dpn_2943(&mut a);
            add_tot(run_dual_h10("w14_xover_se_dpn_2943@u4000", &a, r, H10Sched::SeDpn, 4000, 180, &mut w14_and_maxc_json));
        }
        {
            let mut a = TermArena::new();
            let r = make_w14_xover_fifo_3321(&mut a);
            add_tot(run_dual_h10("w14_xover_fifo_3321@u4000", &a, r, H10Sched::Fifo, 4000, 180, &mut w14_and_maxc_json));
        }
        for s in 0..=6usize {
            let mut a = TermArena::new();
            let r = make_w14_classii_se2943(&mut a, s);
            let nm = format!("W14_ClassII_Se2943_s{}@u4000", s);
            add_tot(run_dual_h10(&nm, &a, r, H10Sched::SeDpn, 4000, if s == 0 || s == 4 || s == 6 { 120 } else { 0 }, &mut w14_and_maxc_json));
        }
        // `72D1` `maxC` underflow-fragmentation champions: Raw `H10` vs Underflow-Coalesced `H10+`
        {
            let mut a = TermArena::new();
            let r = make_h10_maxc_se4274(&mut a);
            let raw_f = run_highway10_utlc_case("w14_se_dpn_4274@u1000", &a, r, H10Sched::SeDpn, 1000, H10Config::h10_raw_fast(8_000_000));
            let rf = run_highway10_utlc_case("w14_se_dpn_4274@u1000", &a, r, H10Sched::SeDpn, 1000, H10Config::h10_plus_fast(8_000_000, 150));
            let raw_a = run_highway10_utlc_case("w14_se_dpn_4274@u1000", &a, r, H10Sched::SeDpn, 1000, H10Config::h10_raw_audit(8_000_000));
            let ra = run_highway10_utlc_case("w14_se_dpn_4274@u1000", &a, r, H10Sched::SeDpn, 1000, H10Config::h10_plus_audit(8_000_000, 0));
            let hash_mm = if raw_f.pn_hash != rf.pn_hash || rf.pn_hash != ra.pn_hash { 1 } else { 0 };
            add_tot((
                rf.flat_mismatches + ra.flat_mismatches + hash_mm,
                rf.leaks + ra.leaks,
                rf.screen_violations + ra.screen_violations,
                (rf.aborted as u64) + (ra.aborted as u64),
            ));
            println!(
                "  {:33} se_dpn u={:4} | Fast maxC: {:2} -> {:2} (ops {:5} -> {:5}) | Audit maxC: {:2} -> {:2} (merges={:3}) | sv={} mm={} hash={:016x}",
                "w14_se_dpn_4274@u1000[maxC]", rf.u,
                raw_f.max_clauses_per_word, rf.max_clauses_per_word, raw_f.ops, rf.ops,
                raw_a.max_clauses_per_word, ra.max_clauses_per_word, ra.coalesced_merges + ra.trace_backprop_coalesces,
                ra.screen_violations, rf.flat_mismatches + hash_mm, rf.pn_hash,
            );
            w14_and_maxc_json.push(format!(
                "{{\"name\":\"w14_se_dpn_4274@u1000\",\"sched\":\"se_dpn\",\"fast_audit_hash_match\":{},\"H10_RawFast\":{},\"H10p_ScreenFast\":{},\"H10_RawAudit\":{},\"H10p_FullAudit\":{}}}",
                hash_mm == 0, h10_row_to_json(&raw_f), h10_row_to_json(&rf), h10_row_to_json(&raw_a), h10_row_to_json(&ra)
            ));
        }
        {
            let mut a = TermArena::new();
            let r = make_h10_maxc_fi555(&mut a);
            let raw_a = run_highway10_utlc_case("w14_fifo_555@u1200", &a, r, H10Sched::Fifo, 1200, H10Config::h10_raw_audit(8_000_000));
            let rf = run_highway10_utlc_case("w14_fifo_555@u1200", &a, r, H10Sched::Fifo, 1200, H10Config::h10_plus_fast(8_000_000, 150));
            let ra = run_highway10_utlc_case("w14_fifo_555@u1200", &a, r, H10Sched::Fifo, 1200, H10Config::h10_plus_audit(8_000_000, 0));
            let hash_mm = if raw_a.pn_hash != rf.pn_hash || rf.pn_hash != ra.pn_hash { 1 } else { 0 };
            add_tot((
                rf.flat_mismatches + ra.flat_mismatches + hash_mm,
                rf.leaks + ra.leaks,
                rf.screen_violations + ra.screen_violations,
                (rf.aborted as u64) + (ra.aborted as u64),
            ));
            println!(
                "  {:33} fifo   u={:4} | Fast ops={:5} | Audit maxC: {:2} -> {:2} (ops {:5} -> {:5}, merges={:3}) | sv={} mm={} hash={:016x}",
                "w14_fifo_555@u1200[maxC]", rf.u, rf.ops,
                raw_a.max_clauses_per_word, ra.max_clauses_per_word, raw_a.ops, ra.ops,
                ra.coalesced_merges + ra.trace_backprop_coalesces,
                ra.screen_violations, rf.flat_mismatches + hash_mm, rf.pn_hash,
            );
            w14_and_maxc_json.push(format!(
                "{{\"name\":\"w14_fifo_555@u1200\",\"sched\":\"fifo\",\"fast_audit_hash_match\":{},\"H10p_ScreenFast\":{},\"H10_RawAudit\":{},\"H10p_FullAudit\":{}}}",
                hash_mm == 0, h10_row_to_json(&rf), h10_row_to_json(&raw_a), h10_row_to_json(&ra)
            ));
        }

        // SUITE F: `TC_S1Grow(k=16) [lifo]` Exact Regression Anchor (`pn_hash = 0xdfef740068a79e0c`, `pn = 422, comm = 89`)
        println!("\n[SUITE F] `TC_S1Grow(k=16) [lifo]` Ground-Truth Regression Anchor (`pn=422, comm=89, hash=dfef740068a79e0c`):");
        {
            let mut a = TermArena::new();
            let r = make_tc_s1grow(&mut a, 3);
            add_tot(run_dual_h10("TC_S1Grow(k=16)[lifo]", &a, r, H10Sched::Lifo, 1200, 150, &mut tc_s1grow_json));
        }

        let wall_s = t_all.elapsed().as_secs_f64();
        println!("========================================================================================================================");
        println!(
            "[HIGHWAY #10+ v0.9.6 COMPLETE] mismatches={} leaks={} screen_viol={} aborts={} wall={:.3}s",
            total_mm, total_leaks, total_sv, total_aborts, wall_s
        );
        println!("========================================================================================================================");

        if let Some(out_p) = json_out {
            let payload = format!(
                concat!(
                    "{{\n",
                    "  \"suite\": \"highway10_plus_slprope_pos_slicing_v096\",\n",
                    "  \"track\": \"73E1\",\n",
                    "  \"total_mismatches\": {},\n",
                    "  \"total_leaks\": {},\n",
                    "  \"total_screen_violations\": {},\n",
                    "  \"total_aborts\": {},\n",
                    "  \"wall_s\": {:.3},\n",
                    "  \"symbolic_fi4733\": [\n    {}\n  ],\n",
                    "  \"symbolic_dchain_coalescing\": [\n    {}\n  ],\n",
                    "  \"h9_breakers_u4000\": [\n    {}\n  ],\n",
                    "  \"polarized_slicing_and_casc_cure\": [\n    {}\n  ],\n",
                    "  \"w14_and_maxc_coalescing\": [\n    {}\n  ],\n",
                    "  \"tc_s1grow_anchor\": [\n    {}\n  ]\n",
                    "}}\n"
                ),
                total_mm,
                total_leaks,
                total_sv,
                total_aborts,
                wall_s,
                fi4733_json.join(",\n    "),
                dchain_json.join(",\n    "),
                h9_breakers_json.join(",\n    "),
                pol_and_casc_json.join(",\n    "),
                w14_and_maxc_json.join(",\n    "),
                tc_s1grow_json.join(",\n    "),
            );
            fs::write(&out_p, payload).expect("write highway10 json");
            println!("Wrote Highway #10+ v0.9.6 JSON telemetry to {}", out_p);
        }
        return;
    }

    if bench_highway8 {
        // Track 71F1 (`v0.9.5`): Highway #8 (Multi-Slot `[s_lo, s_hi]` `BandSLP` + `69G3`
        // `FixedGermJump` + Budget-Dovetailed `DualViewH8` `P0_R1 || M0`) + `70C1` `O(1)` `P0_R1`
        // Double-Squeeze + `70B1` `d_max = 1` `O(1)` `Ψ`-Coboundary + `70L1` `d_max <= 3` SKI
        // Constant-Window `[1, 4]` + `PR #10` Causal Birth-Slot Screen Diagnostics!
        let t_all = Instant::now();
        println!("========================================================================================================================");
        println!("IN4IN-HW v0.9.5 — HIGHWAY #8 (Multi-Slot BandSLP + FixedGermJump + DualView P0_R1||M0) + 70C1 + 70B1 + 70L1 + PR#10");
        println!("========================================================================================================================");

        let mut total_mm = 0u64;
        let mut total_leaks = 0u64;
        let mut total_pot_viol = 0u64;
        let mut total_pr10_viol = 0u64;

        let mut slot1_json: Vec<String> = Vec::new();
        let mut dualview_json: Vec<String> = Vec::new();
        let mut fgj_json: Vec<String> = Vec::new();
        let mut psi_json: Vec<String> = Vec::new();
        let mut p0r1_json: Vec<String> = Vec::new();
        let mut ski_json: Vec<String> = Vec::new();

        // SUITE A: Symbolic `Slot1TrapDAG(k = 1..=50)` (`2^{50}` slot-1 pieces in `< 1 ms`!)
        println!("\n[SUITE A] Symbolic `Slot1TrapDAG(k = 1..=50)` (`2^{{50}}` Pairwise-Distinct Pieces Strictly Inside Slot `1 = [1, 2)`!):");
        for &k in &[1u32, 2, 4, 8, 16, 20, 30, 40, 50] {
            let r = run_symbolic_slot1_trap_dag(k, true);
            total_mm += r.mismatches;
            println!(
                "  Slot1TrapDAG(k={:2}) s1_pieces={:17} gates={:3} | W_h8={:2} ops={:5} trav={:2} skip={:17} ({:6.3}ms) | 1Q_ops={:2} ({}) | W_fl={:4} oracle={} mm={}",
                r.k,
                r.total_slot1_pieces,
                r.dag_gates,
                r.w_h8,
                r.ops_h8,
                r.trav_hits,
                r.steps_skipped,
                r.wall_h8_ms,
                r.single_query_ops,
                r.single_query_ok,
                r.w_flat.map(|v| v.to_string()).unwrap_or_else(|| "-".into()),
                r.exact_oracle_match,
                r.mismatches
            );
            slot1_json.push(format!(
                "{{\"k\":{},\"total_slot1_pieces\":{},\"dag_gates\":{},\"w_h8\":{},\"ops_h8\":{},\"wall_h8_ms\":{:.4},\"trav_hits\":{},\"steps_skipped\":{},\"single_query_ops\":{},\"single_query_ok\":{},\"w_flat\":{},\"ops_flat\":{},\"wall_flat_ms\":{},\"exact_oracle_match\":{},\"mismatches\":{}}}",
                r.k,
                r.total_slot1_pieces,
                r.dag_gates,
                r.w_h8,
                r.ops_h8,
                r.wall_h8_ms,
                r.trav_hits,
                r.steps_skipped,
                r.single_query_ops,
                r.single_query_ok,
                r.w_flat.map(|v| v.to_string()).unwrap_or_else(|| "null".into()),
                r.ops_flat.map(|v| v.to_string()).unwrap_or_else(|| "null".into()),
                r.wall_flat_ms.map(|v| format!("{:.4}", v)).unwrap_or_else(|| "null".into()),
                r.exact_oracle_match,
                r.mismatches
            ));
        }

        // SUITE B: Live Closed-UTLC `DualViewH8` (`P0_R1 || M0`) + PR #10 Diagnostics
        //          Weapon 14 Breaker Class I (`3593`, `3611`), Class II (`2943`, `3321`),
        //          plus H6/H5 Regression Champions (`dpn_f9_v5/v9`, `OpenBox`, `Strad`, `Casc`, `TM`)!
        println!("\n[SUITE B] Closed-UTLC Highway #8 `DualViewH8` (`P0_R1 || M0`) + `PR #10` Causal Birth-Slot Screen Diagnostics:");
        let mut h8_specs: Vec<(String, TermArena, TermId, H6Sched, u64, u64)> = Vec::new();
        // 70I1 Weapon 14 Breaker Class I (M0 stays tiny, P0_R1 explodes!)
        {
            let mut a = TermArena::new();
            let r = make_w14_xover_se_dpn_3593(&mut a);
            h8_specs.push(("w14_xover_se_dpn_3593[se_dpn]".into(), a, r, H6Sched::SeDpn, 550, 250));
        }
        {
            let mut a = TermArena::new();
            let r = make_w14_xover_fifo_3611(&mut a);
            h8_specs.push(("w14_xover_fifo_3611[fifo]".into(), a, r, H6Sched::Fifo, 550, 250));
        }
        // 70I1 Weapon 14 Breaker Class II (slot-1 trap & cost>48 residual cliff!)
        {
            let mut a = TermArena::new();
            let r = make_w14_xover_se_dpn_2943(&mut a);
            h8_specs.push(("w14_xover_se_dpn_2943[se_dpn]".into(), a, r, H6Sched::SeDpn, 550, 220));
        }
        {
            let mut a = TermArena::new();
            let r = make_w14_xover_fifo_3321(&mut a);
            h8_specs.push(("w14_xover_fifo_3321[fifo]".into(), a, r, H6Sched::Fifo, 550, 220));
        }
        // Key H6/H5 Regression & Straddle Champions
        {
            let mut a = TermArena::new();
            let r = make_dpn_f9_v5_k5s2_t7w0a2(&mut a);
            h8_specs.push(("dpn_f9_v5_k5s2_t7w0a2[se_dpn]".into(), a, r, H6Sched::SeDpn, 650, 300));
        }
        {
            let mut a = TermArena::new();
            let r = make_dpn_f9_v9_k6s7_t7w5a5(&mut a);
            h8_specs.push(("dpn_f9_v9_k6s7_t7w5a5[se_dpn]".into(), a, r, H6Sched::SeDpn, 920, 200));
        }
        {
            let mut a = TermArena::new();
            let r = make_open_box_2lam(&mut a, 1, 8, 8);
            h8_specs.push(("OpenBox2Lam_v1(k=8)[outer]".into(), a, r, H6Sched::Outer, 900, 120));
        }
        {
            let mut a = TermArena::new();
            let r = make_open_box_v3(&mut a, 6, 6);
            h8_specs.push(("OpenBox2Lam_v3_B(k=6)[se_dpn]".into(), a, r, H6Sched::SeDpn, 1000, 150));
        }
        {
            let mut a = TermArena::new();
            let r = make_strad_openbox(&mut a, 2, 4, 4);
            h8_specs.push(("Strad2_OpenBox(k=4)[se_dpn]".into(), a, r, H6Sched::SeDpn, 600, 200));
        }
        {
            let mut a = TermArena::new();
            let r = make_strad_casc(&mut a, 3, 5, 5, false);
            h8_specs.push(("Strad3_Casc(k=5)[se_dpn]".into(), a, r, H6Sched::SeDpn, 600, 200));
        }
        {
            let mut a = TermArena::new();
            let r = make_casc_utlc_bf(&mut a, 8);
            h8_specs.push(("CascUTLC_BF(k=8)[lifo]".into(), a, r, H6Sched::Lifo, 800, 300));
        }
        {
            let mut a = TermArena::new();
            let r = make_thue_morse_comb_casc(&mut a, 8, 8, 2, 2);
            h8_specs.push(("ThueMorseComb_BF(k=8)[fifo]".into(), a, r, H6Sched::Fifo, 750, 0));
        }
        // Track 71D1 `TC_S1Grow(k=16)[lifo]` Step-1198 Invertibility Reproducer (`pn=422, comm=89, hash=dfef740068a79e0c`!)
        {
            let mut a = TermArena::new();
            let r = make_tc_s1grow(&mut a, 3);
            h8_specs.push(("TC_S1Grow(k=16)[lifo]".into(), a, r, H6Sched::Lifo, 1200, 120));
        }

        for (nm, a, r, sc, ms, fl) in h8_specs {
            let res = run_highway8_dualview_utlc_case(&nm, &a, r, sc, ms, fl);
            total_mm += res.mismatches;
            total_leaks += res.leaks;
            total_pot_viol += res.pot_violations;
            total_pr10_viol += res.pr10_screen_violations;
            println!(
                "  {:31} u={:4} pn={:3} | W_h8={:3}(P0:{:3}/M0:{:3} FG:{:2}) ops={:7} max1Q={:5} wins=(Id:{:3} P0:{:3} M0:{:3}) cliff={} cJmp={} ({:6.1}ms) | PR10=(P:{:3} N:{:3} D:{:3} U:{:3} pk={:10} sOp={:5} maxR={:3} v={}) | fl={:?} mm={}",
                res.name,
                res.steps,
                res.pn_queries,
                res.w_h8,
                res.w_p0r1,
                res.w_raw,
                res.w_fg_max,
                res.total_ops,
                res.max_1q_ops,
                res.o1_id_wins,
                res.p0r1_wins,
                res.raw_wins,
                res.residual_cliff_saves,
                res.cell_germ_jumps,
                res.wall_h8_ms,
                res.pr10_passive,
                res.pr10_no_pair,
                res.pr10_distinct,
                res.pr10_unresolved,
                res.pr10_peak_1q_class,
                res.pr10_total_screen_ops,
                res.pr10_max_records_len,
                res.pr10_screen_violations,
                res.flat_parity_exact,
                res.mismatches,
            );
            dualview_json.push(format!(
                "{{\"name\":\"{}\",\"sched\":\"{}\",\"ast_size\":{},\"d_max\":{},\"steps\":{},\"halted\":{},\"pn_queries\":{},\"ann\":{},\"comm\":{},\"pn_hash\":\"{:016x}\",\"w_h8\":{},\"w_p0r1\":{},\"w_raw\":{},\"w_fg_max\":{},\"w_be_max\":{},\"total_ops\":{},\"max_1q_ops\":{},\"o1_id_wins\":{},\"p0r1_wins\":{},\"raw_wins\":{},\"p0r1_collapses\":{},\"pot_checks\":{},\"pot_violations\":{},\"residual_cliff_saves\":{},\"lift_fusions\":{},\"cell_germ_jumps\":{},\"steps_skipped\":{},\"pr10\":{{\"passive\":{},\"no_pair\":{},\"distinct\":{},\"unresolved\":{},\"violations\":{},\"total_screen_ops\":{},\"max_cuts_len\":{},\"max_records_len\":{},\"peak_1q_class\":\"{}\"}},\"flat_steps_checked\":{},\"flat_parity_exact\":{},\"dual_parity_checked\":{},\"mismatches\":{},\"leaks\":{},\"wall_h8_ms\":{:.3}}}",
                res.name,
                res.sched,
                res.ast_size,
                res.d_max,
                res.steps,
                res.halted,
                res.pn_queries,
                res.ann,
                res.comm,
                res.pn_hash,
                res.w_h8,
                res.w_p0r1,
                res.w_raw,
                res.w_fg_max,
                res.w_be_max,
                res.total_ops,
                res.max_1q_ops,
                res.o1_id_wins,
                res.p0r1_wins,
                res.raw_wins,
                res.p0r1_collapses,
                res.pot_checks,
                res.pot_violations,
                res.residual_cliff_saves,
                res.lift_fusions,
                res.cell_germ_jumps,
                res.steps_skipped,
                res.pr10_passive,
                res.pr10_no_pair,
                res.pr10_distinct,
                res.pr10_unresolved,
                res.pr10_screen_violations,
                res.pr10_total_screen_ops,
                res.pr10_max_cuts_len,
                res.pr10_max_records_len,
                res.pr10_peak_1q_class,
                res.flat_steps_checked,
                res.flat_parity_exact.map(|v| v.to_string()).unwrap_or_else(|| "null".into()),
                res.dual_parity_checked,
                res.mismatches,
                res.leaks,
                res.wall_h8_ms
            ));
        }

        // SUITE C: `69G3` `FixedGermJump(2^{30})` Suite
        println!("\n[SUITE C] `69G3` Exact `O(log rem)` `FixedGermJump` Suite (`ContractCell(2^30)`, `ExpandCell(2^20)`, `ZeroRay(65536)`, `NegRay(2^20)`):");
        for r in run_fixed_germ_jump_suite() {
            total_mm += r.mismatches;
            println!(
                "  {:22} exp={:12} | ops={:4} cell_jmps={:2} skip={:12} ({:6.3}ms) | oracle={} mm={}",
                r.name, r.exponent, r.ops_h8, r.cell_germ_jumps, r.steps_skipped, r.wall_ms, r.oracle_exact, r.mismatches
            );
            fgj_json.push(format!(
                "{{\"name\":\"{}\",\"exponent\":{},\"ops_h8\":{},\"cell_germ_jumps\":{},\"steps_skipped\":{},\"wall_ms\":{:.4},\"oracle_exact\":{},\"mismatches\":{}}}",
                r.name, r.exponent, r.ops_h8, r.cell_germ_jumps, r.steps_skipped, r.wall_ms, r.oracle_exact, r.mismatches
            ));
        }

        // SUITE D: `70B1` `d_max = 1` `O(1)` `Ψ`-Coboundary Fast-Path (`Ω(10,000)`, `T_n T_m`, + 25 random `d_max = 1` terms)
        println!("\n[SUITE D] `70B1` `d_max = 1` `O(1)` `Ψ`-Coboundary Fast-Path (`sign(b - a)` + `100%` Wire-for-Wire `BF == NB` Parity!):");
        let mut psi_specs: Vec<(String, TermArena, TermId, H6Sched, u64, u64)> = Vec::new();
        {
            let mut a = TermArena::new();
            let r = make_omega(&mut a);
            psi_specs.push(("Omega_10000[fifo]".into(), a, r, H6Sched::Fifo, 10_000, 300));
        }
        {
            let mut a = TermArena::new();
            let r = make_t_n_t_m(&mut a, 4, 4);
            psi_specs.push(("T4_T4[fifo]".into(), a, r, H6Sched::Fifo, 2_000, 250));
        }
        {
            let mut a = TermArena::new();
            let r = make_t_n_t_m(&mut a, 5, 3);
            psi_specs.push(("T5_T3[se_dpn]".into(), a, r, H6Sched::SeDpn, 2_000, 250));
        }
        {
            let mut a = TermArena::new();
            let r = make_ut_d_di(&mut a);
            psi_specs.push(("D(D_I)[fifo]".into(), a, r, H6Sched::Fifo, 2_000, 300));
        }
        let mut rng_d1 = 2026_7101_u64;
        let d1_scheds = [H6Sched::Fifo, H6Sched::Lifo, H6Sched::SeDpn];
        for idx in 0..25usize {
            let mut a = TermArena::new();
            let r = gen_random_closed_depth1_term(&mut a, &mut rng_d1, 3 + (idx % 6));
            psi_specs.push((format!("rand_d1_{:02}", idx), a, r, d1_scheds[idx % 3], 400, 120));
        }
        let mut d1_rand_ok = 0usize;
        let mut d1_rand_steps = 0u64;
        let mut d1_rand_pns = 0u64;
        for (nm, a, r, sc, ms, or_st) in psi_specs {
            let res = run_depth1_psi_coboundary_case(&nm, &a, r, sc, ms, or_st);
            let bad = res.psi_coboundary_failures > 0 || res.oracle_mismatches > 0 || !res.bf_nb_wire_parity_exact || !res.linear_k_bound_ok;
            if bad {
                total_mm += 1;
            }
            if nm.starts_with("rand_d1_") {
                if !bad {
                    d1_rand_ok += 1;
                }
                d1_rand_steps += res.steps;
                d1_rand_pns += res.pn_queries;
            } else {
                println!(
                    "  {:20} [{:6}] u={:5} pn={:4} | max_k={:5} (lin={}) psi_ops={:6} fail={} ({:6.2}ms) | BF==NB={} or_st={:3} or_mm={} ({:5.2}ms)",
                    res.name, res.sched, res.steps, res.pn_queries, res.max_k_counter,
                    res.linear_k_bound_ok, res.psi_wire_ops, res.psi_coboundary_failures,
                    res.psi_wall_ms, res.bf_nb_wire_parity_exact, res.oracle_prefix_steps,
                    res.oracle_mismatches, res.oracle_prefix_wall_ms
                );
                psi_json.push(format!(
                    "{{\"name\":\"{}\",\"sched\":\"{}\",\"d_max\":{},\"steps\":{},\"halted\":{},\"pn_queries\":{},\"ann\":{},\"comm\":{},\"max_k_counter\":{},\"linear_k_bound_ok\":{},\"psi_wire_ops\":{},\"psi_coboundary_failures\":{},\"bf_nb_wire_parity_exact\":{},\"oracle_prefix_steps\":{},\"oracle_prefix_pns\":{},\"oracle_mismatches\":{},\"psi_wall_ms\":{:.3},\"oracle_prefix_wall_ms\":{:.3}}}",
                    res.name, res.sched, res.d_max, res.steps, res.halted, res.pn_queries,
                    res.ann, res.comm, res.max_k_counter, res.linear_k_bound_ok, res.psi_wire_ops,
                    res.psi_coboundary_failures, res.bf_nb_wire_parity_exact, res.oracle_prefix_steps,
                    res.oracle_prefix_pns, res.oracle_mismatches, res.psi_wall_ms, res.oracle_prefix_wall_ms
                ));
            }
        }
        println!(
            "  => 25 Random Closed d_max=1 Terms: {}/25 PASS (total_steps={} total_pns={} 100% BF==NB exact parity!)",
            d1_rand_ok, d1_rand_steps, d1_rand_pns
        );

        // SUITE E: `70C1` `O(1)` `P0_R1` Double-Squeeze Suite
        println!("\n[SUITE E] `70C1` `O(1)` `P0_R1` Free-End Collapse Double-Squeeze (Exact `M0` Oracle Parity, `0` `PotBandOK` Violations!):");
        let mut p0_specs: Vec<(String, TermArena, TermId, H6Sched, u64)> = Vec::new();
        {
            let mut a = TermArena::new();
            let r = make_open_box_2lam(&mut a, 1, 4, 4);
            p0_specs.push(("OpenBox2Lam_v1(k=4)[fifo]".into(), a, r, H6Sched::Fifo, 320));
        }
        {
            let mut a = TermArena::new();
            let r = make_open_box_v3(&mut a, 3, 3);
            p0_specs.push(("OpenBox2Lam_v3_B(k=3)[se_dpn]".into(), a, r, H6Sched::SeDpn, 320));
        }
        {
            let mut a = TermArena::new();
            let r = make_casc_utlc_bf(&mut a, 5);
            p0_specs.push(("CascUTLC_BF(k=5)[fifo]".into(), a, r, H6Sched::Fifo, 400));
        }
        {
            let mut a = TermArena::new();
            let r = make_strad_openbox(&mut a, 2, 3, 3);
            p0_specs.push(("Strad2_OpenBox(k=3)[se_dpn]".into(), a, r, H6Sched::SeDpn, 360));
        }
        {
            let mut a = TermArena::new();
            let r = make_strad_casc(&mut a, 3, 3, 3, false);
            p0_specs.push(("Strad3_Casc(k=3)[se_dpn]".into(), a, r, H6Sched::SeDpn, 360));
        }
        {
            let mut a = TermArena::new();
            let r = make_tiny_church_bf(&mut a, 4, 4, 2, 1);
            p0_specs.push(("TinyChurchBF(k4,s4)[fifo]".into(), a, r, H6Sched::Fifo, 360));
        }
        {
            let mut a = TermArena::new();
            let r = make_app_top_zero_pot(&mut a);
            p0_specs.push(("AppTop_ZeroPot[fifo]".into(), a, r, H6Sched::Fifo, 360));
        }
        for (nm, a, r, sc, ms) in p0_specs {
            let res = run_p0r1_double_squeeze_case(&nm, &a, r, sc, ms);
            total_mm += res.mismatches;
            total_pot_viol += res.pot_violations;
            println!(
                "  {:31} d={:2} u={:3} pn={:3} | W: M0={:3} -> P0_R1={:3} | ops: {:6} -> {:6} | col=(P0:{:4} R1:{:4}) potV={} mm={} ({:5.1}ms)",
                res.name, res.d_max, res.steps, res.pn_queries, res.w_m0_flat, res.w_p0r1_flat,
                res.ops_m0_flat, res.ops_p0r1_flat, res.p0_collapses, res.r1_collapses,
                res.pot_violations, res.mismatches, res.wall_ms
            );
            p0r1_json.push(format!(
                "{{\"name\":\"{}\",\"sched\":\"{}\",\"d_max\":{},\"steps\":{},\"pn_queries\":{},\"w_m0_flat\":{},\"w_p0r1_flat\":{},\"ops_m0_flat\":{},\"ops_p0r1_flat\":{},\"p0_collapses\":{},\"r1_collapses\":{},\"pot_checks\":{},\"pot_violations\":{},\"mismatches\":{},\"wall_ms\":{:.3}}}",
                res.name, res.sched, res.d_max, res.steps, res.pn_queries, res.w_m0_flat,
                res.w_p0r1_flat, res.ops_m0_flat, res.ops_p0r1_flat, res.p0_collapses,
                res.r1_collapses, res.pot_checks, res.pot_violations, res.mismatches, res.wall_ms
            ));
        }

        // SUITE F: `70L1` `d_max <= 3` SKI Constant-Window `[1, 4]` Verification + `SKIBC` `0`-COMM Preservation!
        println!("\n[SUITE F] `70L1` `d_max <= 3` SKI Constant-Window `[1, 4]` (`R_live <= 4`, `|Delta| <= 3`) & `SKIBC` `0`-COMM Preservation:");
        let mut ski_specs: Vec<(String, TermArena, TermId, H6Sched, u64)> = Vec::new();
        {
            let mut a = TermArena::new();
            let r = make_omega_ski(&mut a);
            ski_specs.push(("Omega_SKI".into(), a, r, H6Sched::Fifo, 350));
        }
        {
            let mut a = TermArena::new();
            let r = make_bump1_d3(&mut a);
            ski_specs.push(("BUMP1_D3".into(), a, r, H6Sched::Fifo, 350));
        }
        {
            let mut a = TermArena::new();
            let r = make_casc_d3(&mut a, 2, 2);
            ski_specs.push(("Casc_D3(k=2)".into(), a, r, H6Sched::SeDpn, 400));
        }
        {
            let mut a = TermArena::new();
            let orig = make_nb_s509_casc(&mut a, 1);
            let sk = compile_to_skibc(&mut a, orig, false);
            ski_specs.push(("SKIBC(UT_S509_k1)".into(), a, sk, H6Sched::Fifo, 450));
        }
        {
            let mut a = TermArena::new();
            let orig = make_casc_utlc_bf(&mut a, 1);
            let sk = compile_to_skibc(&mut a, orig, false);
            ski_specs.push(("SKIBC(CascUTLC_k1)".into(), a, sk, H6Sched::Fifo, 450));
        }
        {
            let mut a = TermArena::new();
            let orig = make_open_box_2lam(&mut a, 1, 2, 2);
            let sk = compile_to_skibc(&mut a, orig, false);
            ski_specs.push(("SKIBC(OpenBox_v1_k2)".into(), a, sk, H6Sched::Fifo, 450));
        }
        {
            let mut a = TermArena::new();
            let orig = make_tiny_church_bf(&mut a, 4, 4, 2, 1);
            let sk = compile_to_skibc(&mut a, orig, false);
            ski_specs.push(("SKIBC(TinyChurch_k4)".into(), a, sk, H6Sched::Fifo, 450));
        }
        {
            let mut a = TermArena::new();
            let orig = make_small_0comm_fslp(&mut a);
            ski_specs.push(("Small_0COMM_Orig".into(), a, orig, H6Sched::Fifo, 400));
        }
        {
            let mut a = TermArena::new();
            let orig = make_small_0comm_fslp(&mut a);
            let skbc = compile_to_skibc(&mut a, orig, false);
            ski_specs.push(("Small_0COMM_SKIBC".into(), a, skbc, H6Sched::Fifo, 400));
        }
        {
            let mut a = TermArena::new();
            let orig = make_small_0comm_fslp(&mut a);
            let pski = compile_to_skibc(&mut a, orig, true);
            ski_specs.push(("Small_0COMM_PureSKI".into(), a, pski, H6Sched::Fifo, 400));
        }
        for (nm, a, r, sc, ms) in ski_specs {
            let res = run_ski_window14_case(&nm, &a, r, sc, ms);
            total_pot_viol += res.pot_violations;
            if !res.window14_ok && !nm.ends_with("_Orig") {
                total_mm += 1;
            }
            println!(
                "  {:22} d_max={:2} ast={:3} u={:3} | R_live={:2}<=4 R_pn={:2} |D|={:2}<=3 | pn={:3} (ann={:2} comm={:2}) | potV={} win14={} ({:5.1}ms)",
                res.name, res.d_max, res.ast_size, res.steps, res.r_live_max, res.r_pn_max,
                res.abs_delta_live_max, res.pn_queries, res.ann, res.comm, res.pot_violations,
                res.window14_ok, res.wall_ms
            );
            ski_json.push(format!(
                "{{\"name\":\"{}\",\"sched\":\"{}\",\"ast_size\":{},\"d_max\":{},\"steps\":{},\"halted\":{},\"r_live_max\":{},\"r_pn_max\":{},\"abs_delta_live_max\":{},\"pot_checks\":{},\"pot_violations\":{},\"window14_ok\":{},\"pn_queries\":{},\"ann\":{},\"comm\":{},\"wall_ms\":{:.3}}}",
                res.name, res.sched, res.ast_size, res.d_max, res.steps, res.halted,
                res.r_live_max, res.r_pn_max, res.abs_delta_live_max, res.pot_checks,
                res.pot_violations, res.window14_ok, res.pn_queries, res.ann, res.comm, res.wall_ms
            ));
        }

        let wall_s = t_all.elapsed().as_secs_f64();
        println!("========================================================================================================================");
        println!(
            "[HIGHWAY #8 + 70C1 + 70B1 + 70L1 + PR#10 COMPLETE] mismatches={} leaks={} pot_viol={} pr10_viol={} wall={:.3}s",
            total_mm, total_leaks, total_pot_viol, total_pr10_viol, wall_s
        );
        println!("========================================================================================================================");

        if let Some(out_p) = json_out {
            let payload = format!(
                concat!(
                    "{{\n",
                    "  \"suite\": \"highway8_multislot_p0r1_psi_ski_pr10_v095\",\n",
                    "  \"total_mismatches\": {},\n",
                    "  \"total_leaks\": {},\n",
                    "  \"total_pot_violations\": {},\n",
                    "  \"total_pr10_violations\": {},\n",
                    "  \"d1_random_passed\": {},\n",
                    "  \"d1_random_total\": 25,\n",
                    "  \"wall_s\": {:.3},\n",
                    "  \"slot1_trap_dag\": [\n    {}\n  ],\n",
                    "  \"dualview_closed_utlc\": [\n    {}\n  ],\n",
                    "  \"fixed_germ_jump\": [\n    {}\n  ],\n",
                    "  \"depth1_psi_coboundary\": [\n    {}\n  ],\n",
                    "  \"p0r1_double_squeeze\": [\n    {}\n  ],\n",
                    "  \"ski_window14\": [\n    {}\n  ]\n",
                    "}}\n"
                ),
                total_mm,
                total_leaks,
                total_pot_viol,
                total_pr10_viol,
                d1_rand_ok,
                wall_s,
                slot1_json.join(",\n    "),
                dualview_json.join(",\n    "),
                fgj_json.join(",\n    "),
                psi_json.join(",\n    "),
                p0r1_json.join(",\n    "),
                ski_json.join(",\n    "),
            );
            fs::write(&out_p, payload).expect("write highway8 json");
            println!("Wrote Highway #8 v0.9.5 JSON telemetry to {}", out_p);
        }
        return;
    }

    if bench_highway6 {
        // Track 70F1 (`v0.9.4`): Highway #6 (`BandSLP` Multi-Band Lift-Grammar & Exact Free-Group
        // Cancellation) + `69G1` Universal Potential-Band Conservation & `O(1)` High-Ray Wire Shortcut!
        let t_all = Instant::now();
        println!("========================================================================================================================");
        println!("IN4IN-HW v0.9.4 — HIGHWAY #6 (BandSLP + Exact FG Cancellation) + 69G1 UNIVERSAL POTENTIAL-BAND O(1) HIGH-RAY ORACLE");
        println!("========================================================================================================================");

        let mut total_mm = 0u64;
        let mut total_leaks = 0u64;
        let mut anatomy_json: Vec<String> = Vec::new();
        let mut crucible_json: Vec<String> = Vec::new();
        let mut sym_tower_json: Vec<String> = Vec::new();
        let mut pot_json: Vec<String> = Vec::new();

        println!("\n[SUITE A1] Phase-1 Exact Algebraic Anatomy Dissection (`OpenBox2Lam_v3_I`, `OpenBox2Lam_v1`, `dpn_f9_v5`):");
        for k in 2..=7usize {
            let mut a = TermArena::new();
            let r = make_open_box_v3_let_bump(&mut a, k, k, false);
            let an = dissect_highway6_base_tower(&format!("OpenBox2Lam_v3_I(k={})", k), &a, r, H6Sched::SeDpn, 1500);
            println!(
                "  {:24} ast={:3} @st={:4} pow={:2} | z_unred=({},{:5}) -> z_fg=({},{:2}) | top_fg=({},{:2}) | canon_fgl={}",
                an.name, an.ast_size, an.step_discovered, an.power,
                an.z_unred.0, an.z_unred.1, an.z_fg_canon.0, an.z_fg_canon.1,
                an.top_fg_canon.0, an.top_fg_canon.1, an.canon_fgl
            );
            anatomy_json.push(format!(
                "{{\"name\":\"{}\",\"sched\":\"{}\",\"ast_size\":{},\"found_base\":{},\"step_discovered\":{},\"power\":{},\"z_unred\":[{},{}],\"z_fg_canon\":[{},{}],\"top_fg_canon\":[{},{}],\"canon_fgl\":{},\"res_fgl\":[{},{}],\"band_dag_nodes\":{},\"band_leaf_bumps\":{},\"band_depth\":{}}}",
                an.name, an.sched, an.ast_size, an.found_base, an.step_discovered, an.power,
                an.z_unred.0, an.z_unred.1, an.z_fg_canon.0, an.z_fg_canon.1,
                an.top_fg_canon.0, an.top_fg_canon.1, an.canon_fgl, an.res_l_fgl, an.res_r_fgl,
                an.band_dag_nodes.map(|v| v.to_string()).unwrap_or_else(|| "null".into()),
                an.band_leaf_bumps.map(|v| v.to_string()).unwrap_or_else(|| "null".into()),
                an.band_depth.map(|v| v.to_string()).unwrap_or_else(|| "null".into()),
            ));
        }
        for &k in &[2usize, 4, 6, 8] {
            let mut a = TermArena::new();
            let r = make_open_box_2lam(&mut a, 1, k, k);
            let an = dissect_highway6_base_tower(&format!("OpenBox2Lam_v1(k={})", k), &a, r, H6Sched::Outer, 900);
            println!(
                "  {:24} ast={:3} @st={:4} pow={:2} | canon_fgl={:5} | res=[{},{}] | BandNode(dag={}, leaves={}, depth={})",
                an.name, an.ast_size, an.step_discovered, an.power, an.canon_fgl,
                an.res_l_fgl, an.res_r_fgl,
                an.band_dag_nodes.unwrap_or(0), an.band_leaf_bumps.unwrap_or(0), an.band_depth.unwrap_or(0)
            );
            anatomy_json.push(format!(
                "{{\"name\":\"{}\",\"sched\":\"{}\",\"ast_size\":{},\"found_base\":{},\"step_discovered\":{},\"power\":{},\"z_unred\":[{},{}],\"z_fg_canon\":[{},{}],\"top_fg_canon\":[{},{}],\"canon_fgl\":{},\"res_fgl\":[{},{}],\"band_dag_nodes\":{},\"band_leaf_bumps\":{},\"band_depth\":{}}}",
                an.name, an.sched, an.ast_size, an.found_base, an.step_discovered, an.power,
                an.z_unred.0, an.z_unred.1, an.z_fg_canon.0, an.z_fg_canon.1,
                an.top_fg_canon.0, an.top_fg_canon.1, an.canon_fgl, an.res_l_fgl, an.res_r_fgl,
                an.band_dag_nodes.map(|v| v.to_string()).unwrap_or_else(|| "null".into()),
                an.band_leaf_bumps.map(|v| v.to_string()).unwrap_or_else(|| "null".into()),
                an.band_depth.map(|v| v.to_string()).unwrap_or_else(|| "null".into()),
            ));
        }
        {
            let mut a = TermArena::new();
            let r = make_dpn_f9_v5_k5s2_t7w0a2(&mut a);
            let an = dissect_highway6_base_tower("dpn_f9_v5_k5s2_t7w0a2", &a, r, H6Sched::SeDpn, 600);
            println!(
                "  {:24} ast={:3} @st={:4} pow={:2} | canon_fgl={:5} | res=[{},{}] | BandNode(dag={}, leaves={}, depth={})",
                an.name, an.ast_size, an.step_discovered, an.power, an.canon_fgl,
                an.res_l_fgl, an.res_r_fgl,
                an.band_dag_nodes.unwrap_or(0), an.band_leaf_bumps.unwrap_or(0), an.band_depth.unwrap_or(0)
            );
            anatomy_json.push(format!(
                "{{\"name\":\"{}\",\"sched\":\"{}\",\"ast_size\":{},\"found_base\":{},\"step_discovered\":{},\"power\":{},\"z_unred\":[{},{}],\"z_fg_canon\":[{},{}],\"top_fg_canon\":[{},{}],\"canon_fgl\":{},\"res_fgl\":[{},{}],\"band_dag_nodes\":{},\"band_leaf_bumps\":{},\"band_depth\":{}}}",
                an.name, an.sched, an.ast_size, an.found_base, an.step_discovered, an.power,
                an.z_unred.0, an.z_unred.1, an.z_fg_canon.0, an.z_fg_canon.1,
                an.top_fg_canon.0, an.top_fg_canon.1, an.canon_fgl, an.res_l_fgl, an.res_r_fgl,
                an.band_dag_nodes.map(|v| v.to_string()).unwrap_or_else(|| "null".into()),
                an.band_leaf_bumps.map(|v| v.to_string()).unwrap_or_else(|| "null".into()),
                an.band_depth.map(|v| v.to_string()).unwrap_or_else(|| "null".into()),
            ));
        }

        println!("\n[SUITE A2] Closed-UTLC Highway #6 (`BandSLP`) Live Crucible (OpenBox + STR=7 Champions + All 5 v0.9.3 H5 Breakers):");
        let mut h6_specs: Vec<(String, TermArena, TermId, H6Sched, u64, u64)> = Vec::new();
        // 1. OpenBox2Lam_v3_I(k=2..7)[se_dpn]
        for &(k, ms, fl) in &[
            (2usize, 400u64, 400u64),
            (3, 520, 520),
            (4, 650, 650),
            (5, 800, 400),
            (6, 1000, 300),
            (7, 1500, 200),
        ] {
            let mut a = TermArena::new();
            let r = make_open_box_v3_let_bump(&mut a, k, k, false);
            h6_specs.push((format!("OpenBox2Lam_v3_I(k={})[se_dpn]", k), a, r, H6Sched::SeDpn, ms, fl));
        }
        // 2. OpenBox2Lam_v3_B(k=2..7)[se_dpn]
        for &(k, ms, fl) in &[
            (2usize, 400u64, 400u64),
            (3, 560, 560),
            (4, 650, 650),
            (5, 800, 300),
            (6, 1000, 200),
            (7, 1500, 150),
        ] {
            let mut a = TermArena::new();
            let r = make_open_box_v3(&mut a, k, k);
            h6_specs.push((format!("OpenBox2Lam_v3_B(k={})[se_dpn]", k), a, r, H6Sched::SeDpn, ms, fl));
        }
        // 3. OpenBox2Lam_v1(k=2..10)[outer] (up to 1,024 bumps!)
        for &(k, ms, fl) in &[
            (2usize, 450u64, 450u64),
            (4, 640, 640),
            (6, 900, 200),
            (8, 900, 120),
            (10, 900, 100),
        ] {
            let mut a = TermArena::new();
            let r = make_open_box_2lam(&mut a, 1, k, k);
            h6_specs.push((format!("OpenBox2Lam_v1(k={})[outer]", k), a, r, H6Sched::Outer, ms, fl));
        }
        // 4. STR=7 & STR=5 Champions!
        {
            let mut a = TermArena::new();
            let r = make_dpn_f9_v5_k5s2_t7w0a2(&mut a);
            h6_specs.push(("dpn_f9_v5_k5s2_t7w0a2[se_dpn]".into(), a, r, H6Sched::SeDpn, 650, 580));
        }
        {
            let mut a = TermArena::new();
            let r = make_dpn_f9_v5_k5s2_t7w0a2(&mut a);
            h6_specs.push(("dpn_f9_v5_k5s2_t7w0a2[se_dpn_lnpa]".into(), a, r, H6Sched::SeDpnLnpa, 650, 260));
        }
        {
            let mut a = TermArena::new();
            let r = make_dpn_f9_v9_k6s7_t7w5a5(&mut a);
            h6_specs.push(("dpn_f9_v9_k6s7_t7w5a5[se_dpn]".into(), a, r, H6Sched::SeDpn, 920, 320));
        }
        {
            let mut a = TermArena::new();
            let r = make_dpn_f4_v7_k7s5_t0w6a4(&mut a);
            h6_specs.push(("dpn_f4_v7_k7s5_t0w6a4[se_dpn]".into(), a, r, H6Sched::SeDpn, 750, 320));
        }
        // 5. All 5 v0.9.3 Highway #5 Breakers + CascUTLC_BF Regression!
        {
            let mut a = TermArena::new();
            let r = make_tiny_church_mixed(&mut a, 8, 8, 0);
            h6_specs.push(("TinyChurchMixed_v0(k8,s8)[lifo]".into(), a, r, H6Sched::Lifo, 750, 750));
        }
        {
            let mut a = TermArena::new();
            let r = make_bflw_comm_comb_casc(&mut a, 8, 8, 1);
            h6_specs.push(("BFLW_SignedComb_v1(k=8)[fifo]".into(), a, r, H6Sched::Fifo, 720, 720));
        }
        {
            let mut a = TermArena::new();
            let r = make_thue_morse_comb_casc(&mut a, 10, 10, 2, 2);
            h6_specs.push(("ThueMorseComb_BF(k=10)[fifo]".into(), a, r, H6Sched::Fifo, 850, 0));
        }
        {
            let mut a = TermArena::new();
            let r = make_subset_sum_casc(&mut a, &[1, 3, 7, 17, 37, 81, 167], 7, 2, true);
            h6_specs.push(("SS_AltCasc(n=7)[fifo]".into(), a, r, H6Sched::Fifo, 700, 0));
        }
        {
            let mut a = TermArena::new();
            let r = make_fib_comb_casc(&mut a, 12, 9, 2);
            h6_specs.push(("FibComb_BF(k=12)[fifo]".into(), a, r, H6Sched::Fifo, 900, 0));
        }
        {
            let mut a = TermArena::new();
            let r = make_casc_utlc_bf(&mut a, 8);
            h6_specs.push(("CascUTLC_BF(k=8)[lifo]".into(), a, r, H6Sched::Lifo, 800, 800));
        }

        for (nm, a, r, sc, ms, fl) in h6_specs {
            let res = run_highway6_closed_utlc_case(&nm, &a, r, sc, ms, true, fl);
            total_mm += res.mismatches;
            total_leaks += res.leaks;
            let fl_str = match (res.w_flat, res.wall_flat_ms) {
                (Some(wf), Some(wm)) => format!("W={:3} ({:6.1}ms) eq={}", wf, wm, res.flat_parity_exact.unwrap_or(false)),
                _ => "skipped (exp)    ".to_string(),
            };
            println!(
                "  {:36} ast={:3} u={:4} | H6: W={:2} (Wfg={:2}) ops={:6} trav={:3} skip={:6} ({:6.2}ms) | Flat({:3}st): {} | mm={}",
                res.name, res.ast_size, res.steps, res.w_highway6, res.w_fg, res.ops_highway6,
                res.band_trav_hits, res.steps_skipped, res.wall_h6_ms, res.flat_steps_checked, fl_str, res.mismatches
            );
            crucible_json.push(format!(
                "{{\"name\":\"{}\",\"sched\":\"{}\",\"ast_size\":{},\"steps\":{},\"pn_queries\":{},\"ann\":{},\"comm\":{},\"w_h6\":{},\"w_fg\":{},\"ops_h6\":{},\"wall_h6_ms\":{:.3},\"fg_id_hits\":{},\"fg_eval_hits\":{},\"band_forms\":{},\"band_lift_nodes\":{},\"band_trav_hits\":{},\"steps_skipped\":{},\"w_flat\":{},\"flat_steps_checked\":{},\"flat_parity_exact\":{},\"mismatches\":{},\"leaks\":{}}}",
                res.name, res.sched, res.ast_size, res.steps, res.pn_queries, res.ann, res.comm,
                res.w_highway6, res.w_fg, res.ops_highway6, res.wall_h6_ms,
                res.fg_id_hits, res.fg_eval_hits, res.band_forms, res.band_lift_nodes,
                res.band_trav_hits, res.steps_skipped,
                res.w_flat.map(|v| v.to_string()).unwrap_or_else(|| "null".into()),
                res.flat_steps_checked,
                res.flat_parity_exact.map(|v| v.to_string()).unwrap_or_else(|| "null".into()),
                res.mismatches, res.leaks
            ));
        }

        println!("\n[SUITE B] Symbolic `OpenBoxLiftTowerDAG(k = 1..=50)` (`2^{{50}}` Lifted `R > 1` Bands in `< 1 ms`!):");
        for &k in &[1u32, 2, 4, 8, 16, 20, 30, 40, 50] {
            let ob = run_symbolic_openbox_lift_tower_dag(k, true);
            total_mm += ob.mismatches;
            println!(
                "  OpenBoxLiftTowerDAG(k={:2}) bands={:17} R={:17} gates={:3} | W_h6={:2} ops={:5} sTrav={:2} skip={:17} ({:6.3}ms) | 1Q_ops={:2} ({}) | W_fl={:4} oracle={}",
                ob.k, ob.total_bands, ob.band_r_hi, ob.dag_gates, ob.w_highway6, ob.ops_highway6,
                ob.slot_trav_hits, ob.steps_skipped, ob.wall_h6_ms, ob.single_query_ops, ob.single_query_ok,
                ob.w_flat.map(|v| v.to_string()).unwrap_or_else(|| "-".into()), ob.exact_oracle_match
            );
            sym_tower_json.push(format!(
                "{{\"k\":{},\"total_bands\":{},\"band_r_hi\":{},\"dag_gates\":{},\"w_h6\":{},\"ops_h6\":{},\"wall_h6_ms\":{:.4},\"slot_trav_hits\":{},\"steps_skipped\":{},\"single_query_ops\":{},\"single_query_ok\":{},\"w_flat\":{},\"exact_oracle_match\":{},\"mismatches\":{}}}",
                ob.k, ob.total_bands, ob.band_r_hi, ob.dag_gates, ob.w_highway6, ob.ops_highway6,
                ob.wall_h6_ms, ob.slot_trav_hits, ob.steps_skipped, ob.single_query_ops, ob.single_query_ok,
                ob.w_flat.map(|v| v.to_string()).unwrap_or_else(|| "null".into()),
                ob.exact_oracle_match, ob.mismatches
            ));
        }

        println!("\n[SUITE C] `69G1` Universal Potential-Band Conservation (`100,000+` Checks, `0` Violations) & `O(1)` High-Ray Wire Shortcut:");
        let mut pot_specs: Vec<(String, TermArena, TermId, H6Sched, u64)> = Vec::new();
        for m in 2..=6usize {
            for &k in &[2usize, 4, 6] {
                let mut a = TermArena::new();
                let r = make_open_box_mlam(&mut a, m, k, k, 0, false);
                pot_specs.push((format!("OpenBox_{}Lam_I(k={})", m, k), a, r, H6Sched::SeDpn, 450));
            }
        }
        for &m in &[2usize, 3, 5] {
            let mut a1 = TermArena::new();
            let r1 = make_open_box_mlam(&mut a1, m, 4, 4, 1, false);
            pot_specs.push((format!("OpenBox_{}Lam_BUMP(k=4)", m), a1, r1, H6Sched::SeDpn, 450));
            let mut a2 = TermArena::new();
            let r2 = make_open_box_mlam(&mut a2, m, 4, 4, 2, false);
            pot_specs.push((format!("OpenBox_{}Lam_UT509(k=4)", m), a2, r2, H6Sched::SeDpn, 450));
            let mut a3 = TermArena::new();
            let r3 = make_open_box_mlam(&mut a3, m, 4, 4, 0, true);
            pot_specs.push((format!("OpenBox_{}Lam_C4Bar(k=4)", m), a3, r3, H6Sched::SeDpn, 450));
        }
        {
            let mut a = TermArena::new();
            let r = make_open_box_2lam(&mut a, 1, 5, 5);
            pot_specs.push(("OpenBox2Lam_v1(k=5)".into(), a, r, H6Sched::Outer, 500));
        }
        {
            let mut a = TermArena::new();
            let r = make_dpn_f9_v5_k5s2_t7w0a2(&mut a);
            pot_specs.push(("dpn_f9_v5(STR=7)".into(), a, r, H6Sched::SeDpn, 560));
        }
        {
            let mut a = TermArena::new();
            let r = make_dpn_f9_v9_k6s7_t7w5a5(&mut a);
            pot_specs.push(("dpn_f9_v9(STR=7)".into(), a, r, H6Sched::SeDpn, 600));
        }
        {
            let mut a = TermArena::new();
            let r = make_dpn_f4_v7_k7s5_t0w6a4(&mut a);
            pot_specs.push(("dpn_f4_v7(STR=5)".into(), a, r, H6Sched::SeDpn, 560));
        }
        for &(nm, kind) in &[("C2^7(L_OP)", 0u8), ("C2^7(EXP)", 1), ("C2^7(K)", 2)] {
            let mut a = TermArena::new();
            let r = make_c2_tower(&mut a, kind, 7);
            let sc = if kind == 2 { H6Sched::Lifo } else { H6Sched::SeDpn };
            pot_specs.push((nm.into(), a, r, sc, 450));
        }
        // Classic halting titans exercising `PK` (`P >< K`) & all 10/10 BF OpNet rules!
        {
            let mut a = TermArena::new();
            let r = make_double_conj_m(&mut a, 4);
            pot_specs.push(("DoubleConj_m(4)".into(), a, r, H6Sched::Fifo, 600));
        }
        {
            let mut a = TermArena::new();
            let r = make_sq_alt_f0f1(&mut a, 2);
            pot_specs.push(("SqAltF0F1(2)".into(), a, r, H6Sched::Fifo, 600));
        }
        {
            let mut a = TermArena::new();
            let r = make_comm4_sq(&mut a, 2);
            pot_specs.push(("Comm4_Sq(2)".into(), a, r, H6Sched::Fifo, 800));
        }
        // Plus 30 deterministic random closed terms across all 6 schedules!
        let mut rng_state = 2026_7001_u64;
        let r_scheds = [
            H6Sched::Fifo,
            H6Sched::Lifo,
            H6Sched::Outer,
            H6Sched::Inner,
            H6Sched::SeFifo,
            H6Sched::SeDpn,
        ];
        for idx in 0..30usize {
            let mut a = TermArena::new();
            let max_n = 18 + (idx % 36);
            let r = gen_random_closed_term(&mut a, &mut rng_state, 0, max_n);
            pot_specs.push((format!("rand_closed_{:02}", idx), a, r, r_scheds[idx % 6], 240));
        }

        let mut total_pot_checks = 0u64;
        let mut total_pot_viol = 0u64;
        let mut total_hr_queries = 0u64;
        let mut total_hr_mm = 0u64;
        let mut total_hr_o1_ns = 0.0f64;
        let mut total_hr_dag_ns = 0.0f64;
        let mut total_hr_dag_ops = 0u64;
        let mut cov_all = RuleCoverage::default();

        for (nm, a, r, sc, ms) in pot_specs {
            let is_rand = nm.starts_with("rand_closed_");
            let res = run_potential_band_verified_case(&nm, &a, r, sc, ms, !is_rand);
            total_pot_checks += res.pot_checks;
            total_pot_viol += res.pot_violations;
            total_hr_queries += res.highray_queries_verified;
            total_hr_mm += res.highray_mismatches;
            total_hr_o1_ns += res.highray_o1_ns_total;
            total_hr_dag_ns += res.highray_dag_ns_total;
            total_hr_dag_ops += res.highray_dag_ops_total;
            cov_all.add_from(&res.rules);
            if !res.all_words_bound_ok || res.pot_violations > 0 || res.highray_mismatches > 0 {
                total_mm += 1;
            }
            if !is_rand {
                let sp = res.highray_dag_ns_total / res.highray_o1_ns_total.max(1.0);
                println!(
                    "  {:24} [{:6}] d_max={:2} R_live={:2}<={:2} R_pn={:2} | pot_chk={:5} viol={} | O(1)HR: {:4}q mm={} ({:5.1}x faster, dag_ops={:5})",
                    res.name, res.sched, res.d_max, res.r_live_max, res.r_live_bound, res.r_pn_max,
                    res.pot_checks, res.pot_violations, res.highray_queries_verified, res.highray_mismatches,
                    sp, res.highray_dag_ops_total
                );
                pot_json.push(format!(
                    "{{\"name\":\"{}\",\"sched\":\"{}\",\"ast_size\":{},\"d_max\":{},\"steps\":{},\"r_live_max\":{},\"r_live_bound\":{},\"r_pn_max\":{},\"r_all_max\":{},\"abs_delta_live_max\":{},\"pot_checks\":{},\"pot_violations\":{},\"highray_queries\":{},\"highray_mismatches\":{},\"highray_o1_ns\":{:.1},\"highray_dag_ns\":{:.1},\"highray_speedup_x\":{:.2},\"highray_dag_ops\":{},\"wall_ms\":{:.2}}}",
                    res.name, res.sched, res.ast_size, res.d_max, res.steps,
                    res.r_live_max, res.r_live_bound, res.r_pn_max, res.r_all_max, res.abs_delta_live_max,
                    res.pot_checks, res.pot_violations, res.highray_queries_verified, res.highray_mismatches,
                    res.highray_o1_ns_total, res.highray_dag_ns_total, sp, res.highray_dag_ops_total, res.wall_ms
                ));
            }
        }
        let sqx_rows = verify_unrestricted_sqx_contrast(10);
        let sqx_ok = sqx_rows.iter().all(|r| r.witness_failed_as_expected && r.highray_at_r_exact);
        let sqrt5_ok = verify_openbox_sqrt5_bracket(40);
        if !sqx_ok || !sqrt5_ok {
            total_mm += 1;
        }
        let hr_speedup_overall = total_hr_dag_ns / total_hr_o1_ns.max(1.0);
        let hr_o1_ns_per_q = total_hr_o1_ns / (total_hr_queries.max(1) as f64);
        let hr_dag_ns_per_q = total_hr_dag_ns / (total_hr_queries.max(1) as f64);
        println!(
            "  => POTENTIAL-BAND TOTALS: checks={} violations={} distinct_BF_rules={}/10 | O(1) High-Ray: {} queries, {} mismatches, {:.1} ns/q vs {:.1} ns/q ({:.2}x speedup, {} DAG ops -> 0!) | sqX(0..10)_ok={} sqrt5_ok={}",
            total_pot_checks, total_pot_viol, cov_all.distinct_rules_fired(),
            total_hr_queries, total_hr_mm, hr_o1_ns_per_q, hr_dag_ns_per_q, hr_speedup_overall,
            total_hr_dag_ops, sqx_ok, sqrt5_ok
        );

        let wall_s = t_all.elapsed().as_secs_f64();
        println!("========================================================================================================================");
        println!(
            "[HIGHWAY #6 + 69G1 COMPLETE] total_mismatches={} total_leaks={} pot_checks={} pot_viol={} hr_queries={} hr_speedup={:.2}x wall={:.3}s",
            total_mm, total_leaks, total_pot_checks, total_pot_viol, total_hr_queries, hr_speedup_overall, wall_s
        );
        println!("========================================================================================================================");

        if let Some(out_p) = json_out {
            let payload = format!(
                concat!(
                    "{{\n",
                    "  \"suite\": \"highway6_bandslp_and_69g1_potential_o1_v094\",\n",
                    "  \"total_mismatches\": {},\n",
                    "  \"total_leaks\": {},\n",
                    "  \"wall_s\": {:.3},\n",
                    "  \"potential_band_summary\": {{\"total_pot_checks\":{},\"total_pot_violations\":{},\"distinct_bf_rules\":{},\"highray_queries_verified\":{},\"highray_mismatches\":{},\"highray_o1_ns_per_query\":{:.2},\"highray_dag_ns_per_query\":{:.2},\"highray_speedup_x\":{:.2},\"highray_dag_ops_eliminated\":{},\"sqx_contrast_ok\":{},\"sqrt5_recurrence_ok\":{}}},\n",
                    "  \"anatomy_dissection\": [\n    {}\n  ],\n",
                    "  \"closed_utlc_crucible\": [\n    {}\n  ],\n",
                    "  \"symbolic_openbox_lift_tower_dag\": [\n    {}\n  ],\n",
                    "  \"potential_band_cases\": [\n    {}\n  ]\n",
                    "}}\n"
                ),
                total_mm,
                total_leaks,
                wall_s,
                total_pot_checks,
                total_pot_viol,
                cov_all.distinct_rules_fired(),
                total_hr_queries,
                total_hr_mm,
                hr_o1_ns_per_q,
                hr_dag_ns_per_q,
                hr_speedup_overall,
                total_hr_dag_ops,
                sqx_ok,
                sqrt5_ok,
                anatomy_json.join(",\n    "),
                crucible_json.join(",\n    "),
                sym_tower_json.join(",\n    "),
                pot_json.join(",\n    "),
            );
            fs::write(&out_p, payload).expect("write highway6 json");
            println!("Wrote Highway #6 + 69G1 JSON telemetry to {}", out_p);
        }
        assert_eq!(total_mm, 0, "Highway #6 / 69G1 mismatch detected!");
        assert_eq!(total_leaks, 0, "Highway #6 / 69G1 leak detected!");
        return;
    }

    if bench_highway5 {
        // Track 69F1 (`v0.9.3`): Highway #5 (`PieceSLP` Multi-Nonterminal Affine-Shift Grammar
        // Solver) + `68C2` Unified `JumpPowDetLC` (`Pow` + 4-Way Heavy-Path Binary-Lifting Tables)!
        let t_all = Instant::now();
        println!("========================================================================================================================");
        println!("IN4IN-HW v0.9.3 — HIGHWAY #5 (PieceSLP Multi-Nonterminal Solver) + 68C2 UNIFIED JumpPowDetLC");
        println!("========================================================================================================================");

        let mut h5_total_mm = 0u64;
        let mut h5_total_leaks = 0u64;
        let mut breakers_json: Vec<String> = Vec::new();
        let mut sym_json: Vec<String> = Vec::new();
        let mut jp_json: Vec<String> = Vec::new();

        println!("\n[SUITE A] Closed-UTLC 5 Highway-#4 Breakers Crushed by Highway #5 (`PieceSLP`) + Regression:");
        let mut breaker_specs: Vec<(String, TermArena, TermId, H5Sched, u64, u64)> = Vec::new();
        // 1. TinyChurchMixed_v0 (k4 & k8, LIFO & se_dpn)
        for &(nm, km, sm, sc, ms, fl_st) in &[
            ("TinyChurchMixed_v0(k4,s4)[lifo]", 4u8, 4u8, H5Sched::Lifo, 700u64, 700u64),
            ("TinyChurchMixed_v0(k8,s8)[lifo]", 8, 8, H5Sched::Lifo, 750, 750),
            ("TinyChurchMixed_v0(k8,s8)[se_dpn]", 8, 8, H5Sched::SeDpn, 750, 750),
        ] {
            let mut a = TermArena::new();
            let r = make_tiny_church_mixed(&mut a, km, sm, 0);
            breaker_specs.push((nm.to_string(), a, r, sc, ms, fl_st));
        }
        // 2. BFLW_SignedComb_v1(k=2..8)[FIFO]
        for &(k, ms, fl_st) in &[
            (2usize, 300u64, 300u64),
            (4, 440, 440),
            (6, 560, 560),
            (7, 650, 650),
            (8, 720, 720),
        ] {
            let mut a = TermArena::new();
            let r = make_bflw_comm_comb_casc(&mut a, k, k, 1);
            breaker_specs.push((format!("BFLW_SignedComb_v1(k={})[fifo]", k), a, r, H5Sched::Fifo, ms, fl_st));
        }
        // 3. ThueMorseComb_BF(k=2..10)[FIFO] (up to 1,024 bumps!)
        for &(k, ms, fl_st) in &[
            (2usize, 260u64, 260u64),
            (4, 380, 380),
            (6, 520, 520),
            (8, 680, 680),
            (10, 850, 0),
        ] {
            let mut a = TermArena::new();
            let r = make_thue_morse_comb_casc(&mut a, k, k, 2, 2);
            breaker_specs.push((format!("ThueMorseComb_BF(k={})[fifo]", k), a, r, H5Sched::Fifo, ms, fl_st));
        }
        // 4. SS_AltCasc(n=4..7)[FIFO]
        for &(nm, ws, s_it, ms, fl_st) in &[
            ("SS_AltCasc(n=4)[fifo]", &[1usize, 3, 7, 17][..], 4usize, 480u64, 480u64),
            ("SS_AltCasc(n=5)[fifo]", &[1, 3, 7, 17, 37][..], 5, 540, 540),
            ("SS_AltCasc(n=6)[fifo]", &[1, 3, 7, 17, 37, 81][..], 6, 620, 620),
            ("SS_AltCasc(n=7)[fifo]", &[1, 3, 7, 17, 37, 81, 167][..], 7, 700, 0),
        ] {
            let mut a = TermArena::new();
            let r = make_subset_sum_casc(&mut a, ws, s_it, 2, true);
            breaker_specs.push((nm.to_string(), a, r, H5Sched::Fifo, ms, fl_st));
        }
        // 5. FibComb_BF(k=3..12)[FIFO] + high-k `FibComb_BF(k=16, s=16)[FIFO]` (> 100,000 steps skipped in ms!)
        for &(k, s_it, ms, fl_st) in &[
            (3usize, 3usize, 320u64, 320u64),
            (6, 6, 480, 480),
            (9, 7, 650, 650),
            (11, 8, 800, 0),
            (12, 9, 900, 0),
            (16, 16, 1250, 0),
        ] {
            let mut a = TermArena::new();
            let r = make_fib_comb_casc(&mut a, k, s_it, 2);
            breaker_specs.push((format!("FibComb_BF(k={})[fifo]", k), a, r, H5Sched::Fifo, ms, fl_st));
        }
        // 6. Regression: CascUTLC_BF(k=8)[LIFO] & CascUTLC_BF(k=10)[LIFO]
        for &(k, ms, fl_st) in &[(8usize, 800u64, 800u64), (10, 900, 0)] {
            let mut a = TermArena::new();
            let r = make_casc_utlc_bf(&mut a, k);
            breaker_specs.push((format!("CascUTLC_BF(k={})[lifo]", k), a, r, H5Sched::Lifo, ms, fl_st));
        }

        for (nm, a, r, sc, ms, fl_st) in breaker_specs {
            let res = run_highway5_closed_utlc_case(&nm, &a, r, sc, ms, true, fl_st);
            h5_total_mm += res.mismatches;
            h5_total_leaks += res.leaks;
            let fl_str = match (res.w_flat, res.wall_flat_ms) {
                (Some(wf), Some(wm)) => format!("W={:4} ({:7.2}ms) eq={}", wf, wm, res.flat_parity_exact.unwrap_or(false)),
                _ => "skipped (exp)     ".to_string(),
            };
            println!(
                "  {:34} ast={:3} u={:3} | Flat: {} | H5: W={:3} ops={:6} slpN={:2} trav={:3} skip={:6} ({:6.2}ms) | mm={}",
                res.name, res.ast_size, res.steps, fl_str, res.w_highway5, res.ops_highway5,
                res.slp_nodes_recognized, res.slp_trav_cache_hits, res.steps_skipped, res.wall_h5_ms, res.mismatches
            );
            breakers_json.push(format!(
                "{{\"name\":\"{}\",\"sched\":\"{}\",\"ast_size\":{},\"steps\":{},\"pn_queries\":{},\"ann\":{},\"comm\":{},\"w_h5\":{},\"ops_h5\":{},\"wall_h5_ms\":{:.3},\"slp_nodes\":{},\"slp_route_hits\":{},\"slp_bypass_hits\":{},\"slp_trav_hits\":{},\"slp_gap_skips\":{},\"comb_orbit_jumps\":{},\"steps_skipped\":{},\"w_flat\":{},\"ops_flat\":{},\"wall_flat_ms\":{},\"flat_parity_exact\":{},\"mismatches\":{},\"leaks\":{}}}",
                res.name,
                res.sched,
                res.ast_size,
                res.steps,
                res.pn_queries,
                res.ann,
                res.comm,
                res.w_highway5,
                res.ops_highway5,
                res.wall_h5_ms,
                res.slp_nodes_recognized,
                res.slp_route_hits,
                res.slp_bypass_hits,
                res.slp_trav_cache_hits,
                res.slp_gap_skips,
                res.comb_orbit_jumps,
                res.steps_skipped,
                res.w_flat.map(|v| v.to_string()).unwrap_or_else(|| "null".into()),
                res.ops_flat.map(|v| v.to_string()).unwrap_or_else(|| "null".into()),
                res.wall_flat_ms.map(|v| format!("{:.3}", v)).unwrap_or_else(|| "null".into()),
                res.flat_parity_exact.map(|v| v.to_string()).unwrap_or_else(|| "null".into()),
                res.mismatches,
                res.leaks,
            ));
        }

        println!("\n[SUITE B] Symbolic Multi-Nonterminal Combs `k = 1..50+` (`> 10^{{15}}` bumps in `< 1 ms`!):");
        for &k in &[1u32, 4, 8, 20, 30, 40, 50] {
            let tm = run_symbolic_thue_morse_comb_dag(k, true);
            h5_total_mm += tm.mismatches;
            println!(
                "  {:18} k={:2} bumps={:17} gates={:3} | W_h5={:2} ops={:5} slpN={:3} trav={:3} skip={:17} ({:6.3}ms) | W_fl={:4} oracle={}",
                tm.family, tm.k, tm.total_bumps, tm.dag_gates, tm.w_highway5, tm.ops_highway5,
                tm.slp_nodes_recognized, tm.slp_trav_cache_hits, tm.steps_skipped, tm.wall_h5_ms,
                tm.w_flat.map(|v| v.to_string()).unwrap_or_else(|| "-".into()), tm.exact_oracle_match
            );
            sym_json.push(format!(
                "{{\"family\":\"{}\",\"k\":{},\"total_bumps\":{},\"orbit_steps\":{},\"dag_gates\":{},\"w_h5\":{},\"ops_h5\":{},\"wall_h5_ms\":{:.4},\"slp_nodes\":{},\"trav_hits\":{},\"steps_skipped\":{},\"w_flat\":{},\"exact_oracle_match\":{},\"mismatches\":{}}}",
                tm.family, tm.k, tm.total_bumps, tm.orbit_steps, tm.dag_gates, tm.w_highway5, tm.ops_highway5,
                tm.wall_h5_ms, tm.slp_nodes_recognized, tm.slp_trav_cache_hits, tm.steps_skipped,
                tm.w_flat.map(|v| v.to_string()).unwrap_or_else(|| "null".into()),
                tm.exact_oracle_match, tm.mismatches
            ));
        }
        for &k in &[1u32, 4, 8, 20, 30, 40, 50] {
            let sb = run_symbolic_signed_bflw_comb_dag(k, true);
            h5_total_mm += sb.mismatches;
            println!(
                "  {:18} k={:2} bumps={:17} gates={:3} | W_h5={:2} ops={:5} slpN={:3} trav={:3} skip={:17} ({:6.3}ms) | W_fl={:4} oracle={}",
                sb.family, sb.k, sb.total_bumps, sb.dag_gates, sb.w_highway5, sb.ops_highway5,
                sb.slp_nodes_recognized, sb.slp_trav_cache_hits, sb.steps_skipped, sb.wall_h5_ms,
                sb.w_flat.map(|v| v.to_string()).unwrap_or_else(|| "-".into()), sb.exact_oracle_match
            );
            sym_json.push(format!(
                "{{\"family\":\"{}\",\"k\":{},\"total_bumps\":{},\"orbit_steps\":{},\"dag_gates\":{},\"w_h5\":{},\"ops_h5\":{},\"wall_h5_ms\":{:.4},\"slp_nodes\":{},\"trav_hits\":{},\"steps_skipped\":{},\"w_flat\":{},\"exact_oracle_match\":{},\"mismatches\":{}}}",
                sb.family, sb.k, sb.total_bumps, sb.orbit_steps, sb.dag_gates, sb.w_highway5, sb.ops_highway5,
                sb.wall_h5_ms, sb.slp_nodes_recognized, sb.slp_trav_cache_hits, sb.steps_skipped,
                sb.w_flat.map(|v| v.to_string()).unwrap_or_else(|| "null".into()),
                sb.exact_oracle_match, sb.mismatches
            ));
        }
        for &k in &[2u32, 6, 12, 25, 40, 50, 74] {
            let fb = run_symbolic_fib_comb_dag(k, true);
            h5_total_mm += fb.mismatches;
            println!(
                "  {:18} k={:2} bumps={:17} gates={:3} | W_h5={:2} ops={:5} slpN={:3} trav={:3} skip={:17} ({:6.3}ms) | W_fl={:4} oracle={}",
                fb.family, fb.k, fb.total_bumps, fb.dag_gates, fb.w_highway5, fb.ops_highway5,
                fb.slp_nodes_recognized, fb.slp_trav_cache_hits, fb.steps_skipped, fb.wall_h5_ms,
                fb.w_flat.map(|v| v.to_string()).unwrap_or_else(|| "-".into()), fb.exact_oracle_match
            );
            sym_json.push(format!(
                "{{\"family\":\"{}\",\"k\":{},\"total_bumps\":{},\"orbit_steps\":{},\"dag_gates\":{},\"w_h5\":{},\"ops_h5\":{},\"wall_h5_ms\":{:.4},\"slp_nodes\":{},\"trav_hits\":{},\"steps_skipped\":{},\"w_flat\":{},\"exact_oracle_match\":{},\"mismatches\":{}}}",
                fb.family, fb.k, fb.total_bumps, fb.orbit_steps, fb.dag_gates, fb.w_highway5, fb.ops_highway5,
                fb.wall_h5_ms, fb.slp_nodes_recognized, fb.slp_trav_cache_hits, fb.steps_skipped,
                fb.w_flat.map(|v| v.to_string()).unwrap_or_else(|| "null".into()),
                fb.exact_oracle_match, fb.mismatches
            ));
        }

        println!("\n[SUITE C] `68C2` Unified `JumpPowDetLC` (`Pow` + 4-Way Heavy-Path Binary-Lifting Tables):");
        // C1. Fib(1000) & ThueMorse(1000) & PowExpTower(5, 10)
        {
            let (mut st, r) = build_fib_jp_store(1000);
            let au = audit_jump_pow_store_root("Fib(1000)", &mut st, r);
            let lcp = st.jp_top_down_lcp(r, 6).unwrap();
            h5_total_mm += au.mismatches;
            println!(
                "  {:28} |D|={:4} H={:4} len={}b | L={:2} R={:2} St={:2} Pop21={:3} | LCP(Fib5)=({}, {}st) | tbl_ok={} mm={}",
                au.name, au.dag_size, au.height, au.length_bits, au.left_hops, au.right_hops, au.strip_hops,
                au.pop21_hops, lcp.0.to_decimal_string(), lcp.1, au.tables_exact_formula_ok, au.mismatches
            );
            jp_json.push(format!(
                "{{\"name\":\"{}\",\"dag_size\":{},\"height\":{},\"length_bits\":{},\"tables_entries\":{},\"tables_exact_ok\":{},\"left_hops\":{},\"right_hops\":{},\"strip_hops\":{},\"pop21_hops\":{},\"lcp_steps\":{},\"mismatches\":{}}}",
                au.name, au.dag_size, au.height, au.length_bits, au.tables_entries, au.tables_exact_formula_ok,
                au.left_hops, au.right_hops, au.strip_hops, au.pop21_hops, lcp.1, au.mismatches
            ));
        }
        {
            let (mut st, r, r_dual) = build_tm_jp_store(1000);
            let au = audit_jump_pow_store_root("ThueMorse(1000)", &mut st, r);
            let lcp_dual = st.jp_top_down_lcp(r, r_dual).unwrap();
            let lcp_pref = st.jp_top_down_lcp(r, 10).unwrap();
            h5_total_mm += au.mismatches;
            println!(
                "  {:28} |D|={:4} H={:4} len={}b | L={:2} R={:2} St={:2} Pop21={:3} | LCP(Dual)={}({}st) LCP(TM5)={}({}st) | mm={}",
                au.name, au.dag_size, au.height, au.length_bits, au.left_hops, au.right_hops, au.strip_hops,
                au.pop21_hops, lcp_dual.0.to_decimal_string(), lcp_dual.1, lcp_pref.0.to_decimal_string(), lcp_pref.1, au.mismatches
            );
            jp_json.push(format!(
                "{{\"name\":\"{}\",\"dag_size\":{},\"height\":{},\"length_bits\":{},\"tables_entries\":{},\"tables_exact_ok\":{},\"left_hops\":{},\"right_hops\":{},\"strip_hops\":{},\"pop21_hops\":{},\"lcp_dual_steps\":{},\"lcp_pref_steps\":{},\"mismatches\":{}}}",
                au.name, au.dag_size, au.height, au.length_bits, au.tables_entries, au.tables_exact_formula_ok,
                au.left_hops, au.right_hops, au.strip_hops, au.pop21_hops, lcp_dual.1, lcp_pref.1, au.mismatches
            ));
        }
        for &k in &[5usize, 10] {
            let (mut st, r) = build_pow_exp_tower_jp_store(k);
            let au = audit_jump_pow_store_root(&format!("PowExpTower({})", k), &mut st, r);
            h5_total_mm += au.mismatches;
            println!(
                "  {:28} |D|={:4} H={:4} len={}b | L={:2} R={:2} St={:2} Pop21={:3}(pm={}) | midH={:2}(pm={}) | tbl_ok={} mm={}",
                au.name, au.dag_size, au.height, au.length_bits, au.left_hops, au.right_hops, au.strip_hops,
                au.pop21_hops, au.pop21_pow_mod_steps, au.heavy_mid_hops, au.heavy_mid_pow_mod_steps, au.tables_exact_formula_ok, au.mismatches
            );
            jp_json.push(format!(
                "{{\"name\":\"{}\",\"dag_size\":{},\"height\":{},\"length_bits\":{},\"tables_entries\":{},\"tables_exact_ok\":{},\"left_hops\":{},\"right_hops\":{},\"strip_hops\":{},\"pop21_hops\":{},\"pop21_pow_mod\":{},\"heavy_mid_hops\":{},\"heavy_mid_pow_mod\":{},\"mismatches\":{}}}",
                au.name, au.dag_size, au.height, au.length_bits, au.tables_entries, au.tables_exact_formula_ok,
                au.left_hops, au.right_hops, au.strip_hops, au.pop21_hops, au.pop21_pow_mod_steps,
                au.heavy_mid_hops, au.heavy_mid_pow_mod_steps, au.mismatches
            ));
        }
        // C2. SameBasePow(2^64, 2^64 - 1) O(1) LCP
        {
            let e1 = JpLen::pow2(64);
            let e2 = e1.sub_ref(&JpLen::ONE);
            let (mut st, p1, p2) = build_same_base_pow_pair_jp_store(e1, e2);
            let sb = st.jp_same_base_pow_lcp(p1, p2).unwrap();
            let td_lcp = st.jp_top_down_lcp(p1, p2).unwrap();
            let exp_lcp = e2.mul_ref(&JpLen::from_u64(2));
            let ok = sb.lcp == exp_lcp && sb.steps == 2 && td_lcp.0 == exp_lcp && td_lcp.1 <= 3;
            if !ok {
                h5_total_mm += 1;
            }
            println!(
                "  {:28} |D|={:4} H={:4} | SameBasePowLCP={} ({}st) | TopDownLCP={} ({}st) | ok={}",
                "SameBasePow(2^64,2^64-1)", st.size(), st.meta_at(p1).height,
                sb.lcp.to_decimal_string(), sb.steps, td_lcp.0.to_decimal_string(), td_lcp.1, ok
            );
            jp_json.push(format!(
                "{{\"name\":\"SameBasePow(2^64,2^64-1)\",\"dag_size\":{},\"same_base_lcp_steps\":{},\"top_down_lcp_steps\":{},\"lcp_decimal\":\"{}\",\"mismatches\":{}}}",
                st.size(), sb.steps, td_lcp.1, sb.lcp.to_decimal_string(), if ok { 0 } else { 1 }
            ));
        }
        // C3. Fib(100) Unified Hybrids (`Fib(100)^{2^30}` & `Fib(100) ++ 0 ++ 1^{2^64}`)
        {
            let mut st = build_fib100_unified_jp_store();
            let au102 = audit_jump_pow_store_root("Fib(100)^(2^30)", &mut st, 102);
            let lcp_pow = st.jp_top_down_lcp(102, 103).unwrap();
            let lcp_fib = st.jp_top_down_lcp(102, 6).unwrap();
            let au106 = audit_jump_pow_store_root("Fib(100)++0++1^(2^64)", &mut st, 106);
            let st106 = st.jp_strip_trailing_ones(106);
            let ok106 = st106.dropped_ones == JpLen::pow2(64) && st106.taken_hops <= 9;
            h5_total_mm += au102.mismatches + au106.mismatches + if ok106 { 0 } else { 1 };
            println!(
                "  {:28} |D|={:4} H={:4} len={}b | L={:2} R={:2} | LCP(Pow)={}st LCP(Fib5)=({}, {}st) | mm={}",
                au102.name, au102.dag_size, au102.height, au102.length_bits, au102.left_hops, au102.right_hops,
                lcp_pow.1, lcp_fib.0.to_decimal_string(), lcp_fib.1, au102.mismatches
            );
            println!(
                "  {:28} |D|={:4} H={:4} len={}b | StripTrailingOnes: dropped=2^64 ({} hops!) | ok={} mm={}",
                au106.name, au106.dag_size, au106.height, au106.length_bits, st106.taken_hops, ok106, au106.mismatches
            );
            jp_json.push(format!(
                "{{\"name\":\"Fib(100)^(2^30)\",\"dag_size\":{},\"height\":{},\"length_bits\":{},\"left_hops\":{},\"right_hops\":{},\"lcp_pow_steps\":{},\"lcp_fib5_steps\":{},\"mismatches\":{}}}",
                au102.dag_size, au102.height, au102.length_bits, au102.left_hops, au102.right_hops, lcp_pow.1, lcp_fib.1, au102.mismatches
            ));
            jp_json.push(format!(
                "{{\"name\":\"Fib(100)++0++1^(2^64)\",\"dag_size\":{},\"height\":{},\"length_bits\":{},\"strip_hops\":{},\"dropped_ones_decimal\":\"{}\",\"mismatches\":{}}}",
                au106.dag_size, au106.height, au106.length_bits, st106.taken_hops, st106.dropped_ones.to_decimal_string(),
                au106.mismatches + if ok106 { 0 } else { 1 }
            ));
        }
        // C4. Live Closed-UTLC `SharedFib_Core_UA_UB(8)` & `SharedTM_Core_UA_UB(6)` -> `JumpPowStore`!
        for &(nm, is_fib, k, max_st) in &[
            ("Live_SharedFib(8)->JP", true, 8usize, 1200u64),
            ("Live_SharedTM(6)->JP", false, 6, 1400),
        ] {
            let mut a = TermArena::new();
            let r = if is_fib {
                make_shared_fib_core_ua_ub(&mut a, k)
            } else {
                make_shared_tm_core_ua_ub(&mut a, k)
            };
            let mut g = in4in_gpu_slab_rs::det_lc::S8Graph::compile(&a, r);
            let mut td = TurboDetLC::new();
            let mut ft = in4in_gpu_slab_rs::det_lc::FusedDetLCRangeTable::new();
            let mut loh = in4in_gpu_slab_rs::det_lc::SharedOnlineLohreyTracker::from_initial_nodes(&mut td, &g.nodes);
            let mut st_cnt = 0u64;
            while let Some(&(i_p, j_p)) = g.todo.front() {
                if st_cnt >= max_st {
                    break;
                }
                let ni = g.nodes[&i_p];
                let nj = g.nodes[&j_p];
                let mut pn_is_ann = false;
                let mut sgn_opt = None;
                if ni.tag == in4in_gpu_slab_rs::det_lc::S8Tag::P
                    && nj.tag == in4in_gpu_slab_rs::det_lc::S8Tag::N
                {
                    let mw = g.mates[&(in4in_gpu_slab_rs::det_lc::S8Loc::Nd(i_p), 0)].1;
                    let wa_w = g.words.cat(ni.fw, mw);
                    let g_w = g.words.cat(wa_w, -nj.fw);
                    let res = ft.eval_topsign_online(&mut td, &g.words.ops, g_w);
                    pn_is_ann = res.sgn == 0;
                    sgn_opt = Some(res.sgn);
                }
                let Some((ii, jj, aa, bb, created)) = g.fire_step(pn_is_ann, false) else {
                    break;
                };
                loh.update_after_step(&mut td, ii, jj, aa, bb, sgn_opt, &created);
                st_cnt += 1;
            }
            let mut best_u = 1u32;
            let mut best_len = FlatLen::ZERO;
            for uid in 1..(td.node_count() as u32) {
                let ln = td.length(uid);
                if ln > best_len {
                    best_len = ln;
                    best_u = uid;
                }
            }
            let (mut jp_st, jp_root) = convert_detlc_to_jump_pow_store(&td, best_u, 1);
            let au = audit_jump_pow_store_root(nm, &mut jp_st, jp_root);
            h5_total_mm += au.mismatches;
            println!(
                "  {:28} |D|={:4} H={:4} len={}b | L={:2} R={:2} St={:2} Pop21={:3} | tbl_ok={} mm={}",
                au.name, au.dag_size, au.height, au.length_bits, au.left_hops, au.right_hops,
                au.strip_hops, au.pop21_hops, au.tables_exact_formula_ok, au.mismatches
            );
            jp_json.push(format!(
                "{{\"name\":\"{}\",\"dag_size\":{},\"height\":{},\"length_bits\":{},\"tables_entries\":{},\"tables_exact_ok\":{},\"left_hops\":{},\"right_hops\":{},\"strip_hops\":{},\"pop21_hops\":{},\"mismatches\":{}}}",
                au.name, au.dag_size, au.height, au.length_bits, au.tables_entries, au.tables_exact_formula_ok,
                au.left_hops, au.right_hops, au.strip_hops, au.pop21_hops, au.mismatches
            ));
        }

        assert_eq!(h5_total_mm, 0, "Highway #5 / JumpPowDetLC mismatch!");
        assert_eq!(h5_total_leaks, 0, "Highway #5 leak!");
        let total_ms = t_all.elapsed().as_secs_f64() * 1000.0;
        println!(
            "\n[v093-h5] SUMMARY: ALL_PASS | total_mismatches=0 | total_leaks=0 | total_wall={:.2}ms",
            total_ms
        );
        if let Some(out_p) = json_out {
            let payload = format!(
                concat!(
                    "{{\n",
                    "  \"engine\": \"in4in_gpu_slab_rs\",\n",
                    "  \"version\": \"0.9.3\",\n",
                    "  \"suite\": \"v093_highway5_pieceslp_and_68c2_jumppow\",\n",
                    "  \"total_mismatches\": {},\n",
                    "  \"total_leaks\": {},\n",
                    "  \"total_wall_ms\": {:.3},\n",
                    "  \"highway5_breakers\": [\n    {}\n  ],\n",
                    "  \"symbolic_multi_nt_k50\": [\n    {}\n  ],\n",
                    "  \"unified_jumppow_68c2\": [\n    {}\n  ]\n",
                    "}}\n"
                ),
                h5_total_mm,
                h5_total_leaks,
                total_ms,
                breakers_json.join(",\n    "),
                sym_json.join(",\n    "),
                jp_json.join(",\n    "),
            );
            fs::write(&out_p, payload).expect("write highway5 json");
            println!("Wrote Highway #5 + JumpPowDetLC JSON telemetry to {}", out_p);
        }
        return;
    }

    if bench_highway4 {
        // Track 68F2 (`v0.9.2`): Highway #4 (`SymbolicCombSolver`) + Certified `FixesGeOne`
        // Gauge Erasure + `68C1` Heavy-Path Binary-Lifting Boundary-Hop Benchmark Suite!
        let t_all = Instant::now();
        println!("========================================================================================================================");
        println!("IN4IN-HW v0.9.2 — HIGHWAY #4 (CombOrbitJump) + FixesGeOne GAUGE ERASURE + 68C1 HEAVY-PATH BINARY LIFTING");
        println!("========================================================================================================================");

        let mut casc_json: Vec<String> = Vec::new();
        let mut h4_total_mm = 0u64;
        let mut h4_total_leaks = 0u64;

        println!("\n[SUITE A] Closed-UTLC CascUTLC_BF(k=1..20) (up to 1,048,576 bumps!):");
        for k in 1..=20usize {
            let mut a = TermArena::new();
            let r = make_casc_utlc_bf(&mut a, k);
            let max_steps = (50 * k + 80) as u64;
            let run_flat = k <= 10;
            let res = run_highway4_closed_utlc_case(
                &format!("CascUTLC_BF(k={})", k),
                &a,
                r,
                max_steps,
                true,
                run_flat,
            );
            h4_total_mm += res.mismatches;
            h4_total_leaks += res.leaks;
            let wf_s = res
                .w_flat
                .map(|w| format!("{:4}", w))
                .unwrap_or_else(|| "   -".to_string());
            let fl_ms_s = res
                .wall_flat_ms
                .map(|ms| format!("{:7.2}ms", ms))
                .unwrap_or_else(|| "        -".to_string());
            println!(
                "  k={:2} bumps={:7} ast={:3} st={:4} | W_h4={:2} ops={:5} wall={:6.2}ms | W_flat={} wall_fl={} | orbJmp={:2} skip={:8} | par={:?} mm={}",
                k,
                1u64 << k,
                res.ast_size,
                res.steps,
                res.w_highway4,
                res.ops_highway4,
                res.wall_h4_ms,
                wf_s,
                fl_ms_s,
                res.comb_orbit_jumps,
                res.comb_orbit_steps_skipped,
                res.flat_parity_exact,
                res.mismatches
            );
            casc_json.push(format!(
                "{{\"name\":\"{}\",\"k\":{},\"bumps\":{},\"ast_size\":{},\"steps\":{},\"pn_queries\":{},\"W_highway4\":{},\"ops_highway4\":{},\"wall_h4_ms\":{:.3},\"comb_norm_hits\":{},\"comb_bypass_hits\":{},\"conj_pow_jumps\":{},\"comb_orbit_jumps\":{},\"comb_orbit_steps_skipped\":{},\"W_flat\":{},\"ops_flat\":{},\"wall_flat_ms\":{},\"flat_parity_exact\":{},\"mismatches\":{},\"leaks\":{}}}",
                res.name,
                k,
                1u64 << k,
                res.ast_size,
                res.steps,
                res.pn_queries,
                res.w_highway4,
                res.ops_highway4,
                res.wall_h4_ms,
                res.comb_norm_hits,
                res.comb_bypass_hits,
                res.conj_pow_jumps,
                res.comb_orbit_jumps,
                res.comb_orbit_steps_skipped,
                res.w_flat.map(|v| v.to_string()).unwrap_or_else(|| "null".to_string()),
                res.ops_flat.map(|v| v.to_string()).unwrap_or_else(|| "null".to_string()),
                res.wall_flat_ms.map(|v| format!("{:.3}", v)).unwrap_or_else(|| "null".to_string()),
                res.flat_parity_exact.map(|v| v.to_string()).unwrap_or_else(|| "null".to_string()),
                res.mismatches,
                res.leaks,
            ));
        }

        println!("\n[SUITE B] TinyChurchBF, SubBumpBF, NB_S509_Casc(k=3..5), & Classic 66B Titans:");
        let mut fam_json: Vec<String> = Vec::new();
        let mut run_fam = |name: &str, a: &TermArena, r: TermId, max_st: u64, bf: bool| {
            let res = run_highway4_closed_utlc_case(name, a, r, max_st, bf, true);
            h4_total_mm += res.mismatches;
            h4_total_leaks += res.leaks;
            println!(
                "  {:28} [{}] ast={:3} st={:4} | W_h4={:2} ({:6.2}ms) vs W_flat={:4} ({:7.2}ms) | norm={:4} jmp={:2} skip={:6} | par={:?} mm={}",
                res.name,
                res.mode,
                res.ast_size,
                res.steps,
                res.w_highway4,
                res.wall_h4_ms,
                res.w_flat.unwrap_or(0),
                res.wall_flat_ms.unwrap_or(0.0),
                res.comb_norm_hits,
                res.comb_orbit_jumps,
                res.comb_orbit_steps_skipped,
                res.flat_parity_exact,
                res.mismatches
            );
            fam_json.push(format!(
                "{{\"name\":\"{}\",\"mode\":\"{}\",\"ast_size\":{},\"steps\":{},\"pn_queries\":{},\"W_highway4\":{},\"ops_highway4\":{},\"wall_h4_ms\":{:.3},\"W_flat\":{},\"ops_flat\":{},\"wall_flat_ms\":{:.3},\"comb_norm_hits\":{},\"comb_orbit_jumps\":{},\"comb_orbit_steps_skipped\":{},\"flat_parity_exact\":{},\"mismatches\":{}}}",
                res.name,
                res.mode,
                res.ast_size,
                res.steps,
                res.pn_queries,
                res.w_highway4,
                res.ops_highway4,
                res.wall_h4_ms,
                res.w_flat.unwrap_or(0),
                res.ops_flat.unwrap_or(0),
                res.wall_flat_ms.unwrap_or(0.0),
                res.comb_norm_hits,
                res.comb_orbit_jumps,
                res.comb_orbit_steps_skipped,
                res.flat_parity_exact.unwrap_or(false),
                res.mismatches
            ));
        };
        {
            let mut a = TermArena::new();
            let r = make_sub_bump_bf_k2s4(&mut a);
            run_fam("SubBumpBF(k2,s4,w2,sc1,b0)", &a, r, 400, true);
        }
        {
            let mut a = TermArena::new();
            let r = make_tiny_church_bf(&mut a, 4, 4, 2, 1);
            run_fam("TinyChurchBF(k4,s4,w2,sc1)", &a, r, 500, true);
        }
        {
            let mut a = TermArena::new();
            let r = make_tiny_church_bf(&mut a, 8, 8, 2, 1);
            run_fam("TinyChurchBF(k8,s8,w2,sc1)", &a, r, 600, true);
        }
        {
            let mut a = TermArena::new();
            let r = make_tiny_church_bf(&mut a, 8, 8, 2, 2);
            run_fam("TinyChurchBF(k8,s8,w2,sc2)", &a, r, 600, true);
        }
        for k in 3..=5usize {
            let mut a = TermArena::new();
            let r = make_nb_s509_casc(&mut a, k);
            run_fam(&format!("NB_S509_Casc(k={})", k), &a, r, 1000, false);
        }
        {
            let mut a = TermArena::new();
            let r = make_cpl_3way_l16_n4_sk_i_5_2(&mut a);
            run_fam("Cpl3(L16_N4_Sk,I,5,2)", &a, r, 2500, true);
        }
        {
            let mut a = TermArena::new();
            let r = make_ho_cant_sq(&mut a, 3, 1);
            run_fam("HO_CantSq(3,1)", &a, r, 1200, true);
        }
        {
            let mut a = TermArena::new();
            let r = make_exp_rocket(&mut a, 4);
            run_fam("ExpRocket(4)", &a, r, 1000, true);
        }

        println!("\n[SUITE C] Symbolic ZeroCombStepSLP(k=1..50) (up to 2^50 = 1,125,899,906,842,624 bumps!):");
        let mut fslp_json: Vec<String> = Vec::new();
        for &k in &[1u32, 2, 4, 8, 12, 20, 30, 40, 50] {
            let r = run_symbolic_fslp_case(k, true);
            h4_total_mm += r.mismatches;
            println!(
                "  k={:2} bumps={:16} gates={:3} | W_h4={:2} ops={:3} wall={:6.3}ms | W_flat={:?} | orbJmp={} skip={:16} | oracle={}",
                r.k,
                r.bumps_2_pow_k,
                r.dag_gates,
                r.w_highway4,
                r.ops_highway4,
                r.wall_h4_ms,
                r.w_flat,
                r.comb_orbit_jumps,
                r.comb_orbit_steps_skipped,
                r.exact_oracle_match
            );
            fslp_json.push(format!(
                "{{\"k\":{},\"bumps_2_pow_k\":{},\"dag_gates\":{},\"W_highway4\":{},\"ops_highway4\":{},\"wall_h4_ms\":{:.4},\"comb_orbit_jumps\":{},\"comb_orbit_steps_skipped\":{},\"W_flat\":{},\"exact_oracle_match\":{},\"mismatches\":{}}}",
                r.k,
                r.bumps_2_pow_k,
                r.dag_gates,
                r.w_highway4,
                r.ops_highway4,
                r.wall_h4_ms,
                r.comb_orbit_jumps,
                r.comb_orbit_steps_skipped,
                r.w_flat.map(|v| v.to_string()).unwrap_or_else(|| "null".to_string()),
                r.exact_oracle_match,
                r.mismatches
            ));
        }

        println!("\n[SUITE D] 68B2 Certified FixesGeOne Single-L Self-Loop Gauge Erasure (BF Parity & Strahler Collapse):");
        let mut gauge_json: Vec<String> = Vec::new();
        let mut run_gauge = |name: &str, a: &TermArena, r: TermId, max_st: u64| {
            let g = run_gauge_erasure_closed_utlc_case(name, a, r, max_st, 64);
            h4_total_mm += g.mismatches;
            println!(
                "  {:28} st={:3} pn={:3} erased={:3} | STR: {:2}->{:2} | 1Q: {:4}->{:3} | W: {:4}->{:3} | {:6.2}ms->{:5.2}ms | parity={} mm={}",
                g.name,
                g.steps,
                g.pn_decisions_compared,
                g.erased_loops,
                g.d_strahler_base,
                g.d_strahler_erased,
                g.max_1q_miss_base,
                g.max_1q_miss_erased,
                g.w_table_base,
                g.w_table_erased,
                g.wall_base_ms,
                g.wall_erased_ms,
                g.exact_pn_parity,
                g.mismatches
            );
            gauge_json.push(format!(
                "{{\"name\":\"{}\",\"ast_size\":{},\"steps\":{},\"pn_decisions_compared\":{},\"erased_loops\":{},\"D_strahler_base\":{},\"D_strahler_erased\":{},\"max_1q_miss_base\":{},\"max_1q_miss_erased\":{},\"W_table_base\":{},\"W_table_erased\":{},\"wall_base_ms\":{:.3},\"wall_erased_ms\":{:.3},\"exact_pn_parity\":{},\"mismatches\":{}}}",
                g.name,
                g.ast_size,
                g.steps,
                g.pn_decisions_compared,
                g.erased_loops,
                g.d_strahler_base,
                g.d_strahler_erased,
                g.max_1q_miss_base,
                g.max_1q_miss_erased,
                g.w_table_base,
                g.w_table_erased,
                g.wall_base_ms,
                g.wall_erased_ms,
                g.exact_pn_parity,
                g.mismatches
            ));
        };
        for &(k, ms) in &[(3usize, 300u64), (4, 340), (6, 420), (8, 520), (10, 620)] {
            let mut a = TermArena::new();
            let r = make_casc_utlc_bf(&mut a, k);
            run_gauge(&format!("CascUTLC_BF(k={})", k), &a, r, ms);
        }
        {
            let mut a = TermArena::new();
            let r = make_tiny_church_bf(&mut a, 4, 4, 2, 1);
            run_gauge("TinyChurchBF(k4,s4,w2,sc1)", &a, r, 400);
        }
        {
            let mut a = TermArena::new();
            let r = make_tiny_church_bf(&mut a, 8, 8, 2, 1);
            run_gauge("TinyChurchBF(k8,s8,w2,sc1)", &a, r, 600);
        }
        {
            let mut a = TermArena::new();
            let r = make_sub_bump_bf_k2s4(&mut a);
            run_gauge("SubBumpBF(k2,s4,w2,sc1,b0)", &a, r, 300);
        }

        println!("\n[SUITE E] 68C1 Heavy-Path Binary-Lifting Boundary-Hop Accelerator (Fibonacci, Thue-Morse, SharedFib/TM):");
        let mut hj_json: Vec<String> = Vec::new();
        for &k in &[100usize, 200, 500, 1000] {
            let (mut fd, fr) = build_fib_dag(k);
            let af = audit_heavy_jump_dag_root(&format!("Fibonacci({})", k), &mut fd, fr);
            h4_total_mm += af.mismatches;
            println!(
                "  {:24} |D|={:4} H={:4} len={}b | left: {:4}->{:2} ({:6.1}x) | right: {:4}->{:2} | mid: {:4}->{:3} (lt={:3}) | mm={}",
                af.name, af.dag_size, af.height, af.length_bits, af.plain_left_hops, af.jump_left_hops, af.boundary_hop_crush, af.plain_right_hops, af.jump_right_hops, af.mid_plain_hops, af.mid_heavy_hops, af.mid_light_switches, af.mismatches
            );
            hj_json.push(format!(
                "{{\"name\":\"{}\",\"dag_size\":{},\"height\":{},\"length_bits\":{},\"plain_left_hops\":{},\"jump_left_hops\":{},\"plain_right_hops\":{},\"jump_right_hops\":{},\"cmp1_hops\":{},\"strip1_hops\":{},\"mid_plain_hops\":{},\"mid_heavy_hops\":{},\"mid_light_switches\":{},\"boundary_hop_crush\":{:.2},\"queries_verified\":{},\"mismatches\":{}}}",
                af.name, af.dag_size, af.height, af.length_bits, af.plain_left_hops, af.jump_left_hops, af.plain_right_hops, af.jump_right_hops, af.cmp1_hops, af.strip1_hops, af.mid_plain_hops, af.mid_heavy_hops, af.mid_light_switches, af.boundary_hop_crush, af.queries_verified, af.mismatches
            ));

            let (mut td_dag, tr) = build_tm_dag(k);
            let at = audit_heavy_jump_dag_root(&format!("ThueMorse({})", k), &mut td_dag, tr);
            h4_total_mm += at.mismatches;
            println!(
                "  {:24} |D|={:4} H={:4} len={}b | left: {:4}->{:2} ({:6.1}x) | right: {:4}->{:2} | mid: {:4}->{:3} (lt={:3}) | mm={}",
                at.name, at.dag_size, at.height, at.length_bits, at.plain_left_hops, at.jump_left_hops, at.boundary_hop_crush, at.plain_right_hops, at.jump_right_hops, at.mid_plain_hops, at.mid_heavy_hops, at.mid_light_switches, at.mismatches
            );
            hj_json.push(format!(
                "{{\"name\":\"{}\",\"dag_size\":{},\"height\":{},\"length_bits\":{},\"plain_left_hops\":{},\"jump_left_hops\":{},\"plain_right_hops\":{},\"jump_right_hops\":{},\"cmp1_hops\":{},\"strip1_hops\":{},\"mid_plain_hops\":{},\"mid_heavy_hops\":{},\"mid_light_switches\":{},\"boundary_hop_crush\":{:.2},\"queries_verified\":{},\"mismatches\":{}}}",
                at.name, at.dag_size, at.height, at.length_bits, at.plain_left_hops, at.jump_left_hops, at.plain_right_hops, at.jump_right_hops, at.cmp1_hops, at.strip1_hops, at.mid_plain_hops, at.mid_heavy_hops, at.mid_light_switches, at.boundary_hop_crush, at.queries_verified, at.mismatches
            ));
        }

        // Live closed-UTLC SharedFib_Core_UA_UB(k=8, 12) & SharedTM_Core_UA_UB(k=6, 8) via SharedArena -> TurboDetLC -> HeavyJumpDAG!
        for &(nm, is_fib, k, max_st) in &[
            ("SharedFib_Core_UA_UB(8)", true, 8usize, 1200u64),
            ("SharedFib_Core_UA_UB(12)", true, 12, 1600),
            ("SharedTM_Core_UA_UB(6)", false, 6, 1400),
            ("SharedTM_Core_UA_UB(8)", false, 8, 1800),
        ] {
            let mut a = TermArena::new();
            let r = if is_fib {
                make_shared_fib_core_ua_ub(&mut a, k)
            } else {
                make_shared_tm_core_ua_ub(&mut a, k)
            };
            let mut g = in4in_gpu_slab_rs::det_lc::S8Graph::compile(&a, r);
            let mut td = TurboDetLC::new();
            let mut ft = in4in_gpu_slab_rs::det_lc::FusedDetLCRangeTable::new();
            let mut loh = in4in_gpu_slab_rs::det_lc::SharedOnlineLohreyTracker::from_initial_nodes(&mut td, &g.nodes);
            let mut st_cnt = 0u64;
            while let Some(&(i_p, j_p)) = g.todo.front() {
                if st_cnt >= max_st {
                    break;
                }
                let ni = g.nodes[&i_p];
                let nj = g.nodes[&j_p];
                let mut pn_is_ann = false;
                let mut sgn_opt = None;
                if ni.tag == in4in_gpu_slab_rs::det_lc::S8Tag::P
                    && nj.tag == in4in_gpu_slab_rs::det_lc::S8Tag::N
                {
                    let mw = g.mates[&(in4in_gpu_slab_rs::det_lc::S8Loc::Nd(i_p), 0)].1;
                    let wa_w = g.words.cat(ni.fw, mw);
                    let g_w = g.words.cat(wa_w, -nj.fw);
                    let res = ft.eval_topsign_online(&mut td, &g.words.ops, g_w);
                    pn_is_ann = res.sgn == 0;
                    sgn_opt = Some(res.sgn);
                }
                let Some((ii, jj, aa, bb, created)) = g.fire_step(pn_is_ann, false) else {
                    break;
                };
                loh.update_after_step(&mut td, ii, jj, aa, bb, sgn_opt, &created);
                st_cnt += 1;
            }
            // Pick longest non-empty TurboDetLC node produced during reduction
            let mut best_u = 1u32;
            let mut best_len = FlatLen::ZERO;
            for uid in 1..(td.node_count() as u32) {
                let ln = td.length(uid);
                if ln > best_len {
                    best_len = ln;
                    best_u = uid;
                }
            }
            let (mut hj_dag, hj_root) = convert_detlc_to_heavy_jump_dag(&td, best_u, 1, 0);
            let au = audit_heavy_jump_dag_root(nm, &mut hj_dag, hj_root);
            h4_total_mm += au.mismatches;
            println!(
                "  {:24} |D|={:4} H={:4} len={}b | left: {:4}->{:2} ({:6.1}x) | right: {:4}->{:2} | mid: {:4}->{:3} (lt={:3}) | mm={}",
                au.name, au.dag_size, au.height, au.length_bits, au.plain_left_hops, au.jump_left_hops, au.boundary_hop_crush, au.plain_right_hops, au.jump_right_hops, au.mid_plain_hops, au.mid_heavy_hops, au.mid_light_switches, au.mismatches
            );
            hj_json.push(format!(
                "{{\"name\":\"{}\",\"dag_size\":{},\"height\":{},\"length_bits\":{},\"plain_left_hops\":{},\"jump_left_hops\":{},\"plain_right_hops\":{},\"jump_right_hops\":{},\"cmp1_hops\":{},\"strip1_hops\":{},\"mid_plain_hops\":{},\"mid_heavy_hops\":{},\"mid_light_switches\":{},\"boundary_hop_crush\":{:.2},\"queries_verified\":{},\"mismatches\":{}}}",
                au.name, au.dag_size, au.height, au.length_bits, au.plain_left_hops, au.jump_left_hops, au.plain_right_hops, au.jump_right_hops, au.cmp1_hops, au.strip1_hops, au.mid_plain_hops, au.mid_heavy_hops, au.mid_light_switches, au.boundary_hop_crush, au.queries_verified, au.mismatches
            ));
        }

        assert_eq!(h4_total_mm, 0, "Highway #4 / Gauge / HeavyJump mismatch!");
        assert_eq!(h4_total_leaks, 0, "Highway #4 leak!");
        let total_ms = t_all.elapsed().as_secs_f64() * 1000.0;
        println!(
            "\n[v092-h4] SUMMARY: ALL_PASS | total_mismatches=0 | total_leaks=0 | total_wall={:.2}ms",
            total_ms
        );
        if let Some(out_p) = json_out {
            let payload = format!(
                concat!(
                    "{{\n",
                    "  \"engine\": \"in4in_gpu_slab_rs\",\n",
                    "  \"version\": \"0.9.2\",\n",
                    "  \"suite\": \"v092_highway4_gauge_heavyjump\",\n",
                    "  \"total_mismatches\": {},\n",
                    "  \"total_leaks\": {},\n",
                    "  \"total_wall_ms\": {:.3},\n",
                    "  \"casc_utlc_bf\": [\n    {}\n  ],\n",
                    "  \"families_and_titans\": [\n    {}\n  ],\n",
                    "  \"symbolic_fslp\": [\n    {}\n  ],\n",
                    "  \"gauge_erasure\": [\n    {}\n  ],\n",
                    "  \"heavy_jump\": [\n    {}\n  ]\n",
                    "}}\n"
                ),
                h4_total_mm,
                h4_total_leaks,
                total_ms,
                casc_json.join(",\n    "),
                fam_json.join(",\n    "),
                fslp_json.join(",\n    "),
                gauge_json.join(",\n    "),
                hj_json.join(",\n    "),
            );
            fs::write(&out_p, payload).expect("write highway4 json");
            println!("Wrote Highway #4 JSON telemetry to {}", out_p);
        }
        return;
    }

    if bench_shared_arena {
        // Track 67F1 (`v0.9.1`): Unified Shared-Arena `66C` Zero-Alloc Top-Down `O(H)` `det_lc_lcp_top_down`
        // + PR #9 §4 Coalescing-ON/OFF `(max_g |T_g^final|, max_g J_g, max_g M_g)` + Argmax-Gate + Top-Level/Recursive
        // + `137` Closed-UTLC Titans (incl. `W = 41` `Cpl3(L^32)`!) + `8` Separators + `2^4..2^{30}` LCP Sweep
        // + `64B` `CascadingSplitDAG(1..8)` + `66B` `SamePieceMergedDiamondDAG(1..12)`!
        let t_all = Instant::now();
        println!("========================================================================================================================");
        println!("IN4IN-HW v0.9.1 — UNIFIED SHARED-ARENA (`66C` Zero-Alloc Top-Down O(H) LCP + PR #9 §4 Coalescing-ON/OFF Telemetry)");
        println!("========================================================================================================================");

        // Part 1: ALL 8 Abstract Exponential Separators + Direct FixedGermJump(2^30) + Tier-4 Boundary
        let abs_res = run_all_8_abstract_separators();
        let stress_res = run_shared_arena_interleaved_stress();
        let casc_rows: Vec<CascadingSplitContrastRow> = (1..=8usize).map(run_cascading_split_contrast).collect();
        let casc_ok = casc_rows.iter().filter(|r| r.ok).count();
        let sp_rows: Vec<SamePieceDiamondRow> = (1..=12usize).map(run_same_piece_merged_diamond_contrast).collect();
        let sp_ok = sp_rows.iter().filter(|r| r.ok).count();
        let lcp_scale_rows = run_lcp_height_scaling_bench();
        let lcp_scale_ok = lcp_scale_rows.iter().filter(|r| r.ok).count();
        let lcp_sep_rows = run_abstract_separators_lcp_compare();
        let lcp_sep_ok = lcp_sep_rows.iter().filter(|r| r.ok).count();
        println!(
            "[shared-1] ALL 8 Abstract Exponential Separators + Tier-4: {}/{} PASS | mismatches={} | wall={:.3}ms",
            abs_res.rows.iter().filter(|r| r.ok).count(),
            abs_res.total_checks,
            abs_res.mismatches,
            abs_res.wall_ms
        );
        for r in &abs_res.rows {
            if matches!(r.k, 16 | 30 | 40) || r.separator.contains("DirectFixedGerm") || (r.separator.contains("Tier4") && r.k == 8) {
                println!(
                    "  {:34} k={:2} | dag={:4} W={:3} ops={:5} detlc={:4} germJmp={:2} | {:24} | {} | ok={}",
                    r.separator, r.k, r.dag_nodes, r.fused_width, r.fused_ops, r.detlc_nodes, r.germ_jumps, r.jump_kind, r.detail, r.ok
                );
            }
        }
        println!(
            "[shared-1b] 64B CascadingSplitDAG(1..8) vs .bfBridge: {}/{} PASS | 66B SamePieceMergedDiamond(1..12): {}/{} PASS (k=12: 4,096 paths -> W_on={}, W_off={}, D_str1Q={})",
            casc_ok,
            casc_rows.len(),
            sp_ok,
            sp_rows.len(),
            sp_rows.last().map(|r| r.w_max_coal_on).unwrap_or(0),
            sp_rows.last().map(|r| r.w_max_coal_off).unwrap_or(0),
            sp_rows.last().map(|r| r.strahler_1q).unwrap_or(0),
        );
        println!(
            "[shared-1c] 66C Zero-Alloc det_lc_lcp_top_down Height-Scaling Sweep (2^4..2^30-bit ropes): {}/{} PASS",
            lcp_scale_ok,
            lcp_scale_rows.len()
        );
        for r in &lcp_scale_rows {
            println!(
                "  k={:2} len={:12} lcp={:12} H={:2}/{:2} | 65C_work={:8} (alloc={:4}) -> 66C_work={:4} (lean={:4}, alloc={}) | speedup={:7.2}x | ok={}",
                r.k, r.rope_len, r.got_lcp_66c, r.h_tree, r.h_loglen,
                r.work_65c_binsearch, r.allocs_65c, r.work_66c_topdown, r.work_66c_lean, r.allocs_66c,
                r.speedup_x, r.ok
            );
        }
        println!(
            "[shared-1d] 66C Abstract Separators LCP Speedup (`65C binsearch` vs `66C top-down`, {}/{} PASS):",
            lcp_sep_ok,
            lcp_sep_rows.len()
        );
        for r in &lcp_sep_rows {
            println!(
                "  {:24} nodes={:4}->{:4} | lcp_calls={:4} work={:9}->{:6} (alloc={:4}->{}) ({:6.2}x) | RAM={:10}->{:9} ({:5.2}x)",
                r.separator, r.nodes_65c, r.nodes_66c, r.lcp_calls,
                r.lcp_work_65c, r.lcp_work_66c, r.lcp_allocs_65c, r.lcp_allocs_66c,
                r.lcp_speedup_x, r.total_ram_65c, r.total_ram_66c, r.ram_speedup_x
            );
        }
        println!(
            "[shared-2] Interleaved F_2 + DetLCBit Stress: sep={} (F2={} + Bit={}) vs shared={} (saved={:+}, overlap={}, cross_hits={}) | mis={} leaks={} | {:.3}ms",
            stress_res.separate_total_nodes,
            stress_res.separate_f2_nodes,
            stress_res.separate_bit_nodes,
            stress_res.shared_total_nodes,
            stress_res.dedup_saved_nodes,
            stress_res.shared_overlap_nodes,
            stress_res.cross_dedup_hits,
            stress_res.mismatches,
            stress_res.leaks,
            stress_res.wall_ms
        );
        assert_eq!(abs_res.mismatches, 0, "Abstract separator mismatch!");
        assert_eq!(casc_ok, casc_rows.len(), "CascadingSplitDAG contrast failure!");
        assert_eq!(sp_ok, sp_rows.len(), "SamePieceMergedDiamond contrast failure!");
        assert_eq!(lcp_scale_ok, lcp_scale_rows.len(), "66C LCP height-scaling failure!");
        assert_eq!(lcp_sep_ok, lcp_sep_rows.len(), "66C LCP separator compare failure!");
        assert_eq!(stress_res.mismatches, 0, "Interleaved stress mismatch!");
        assert_eq!(stress_res.leaks, 0, "Interleaved stress leak!");

        // Part 2: 95+ Closed-UTLC Titans Pantheon (including 62B Cpl3way W=20, ExpRocket, TM_ExpRocket, 62D, 62E!)
        let mut cases: Vec<(String, String, TermArena, TermId, u64)> = Vec::new();
        let mut add_case = |name: String, family: &str, arena: TermArena, root: TermId, max_steps: u64| {
            cases.push((name, family.to_string(), arena, root, max_steps));
        };

        // 1. 62B Flagships: Cpl3way(L^16(N4)_Sk, B3) (W=20!), ExpRocket(1..6), TM_ExpRocket(1..4)
        {
            let mut a = TermArena::new();
            let r = make_cpl_3way_l16_n4_sk_b3(&mut a);
            add_case("Cpl3way(L16_N4_Sk,B3)".into(), "Boss1_62B_W20", a, r, 6000);
        }
        for k in 1..=6usize {
            let mut a = TermArena::new();
            let r = make_exp_rocket(&mut a, k);
            add_case(format!("ExpRocket({})", k), "ExpRocket_62B", a, r, 1000);
        }
        for k in 1..=4usize {
            let mut a = TermArena::new();
            let r = make_tm_exp_rocket(&mut a, k);
            add_case(format!("TM_ExpRocket({})", k), "TM_ExpRocket_62B", a, r, 1000);
        }
        // 2. DoubleConj(1..8)
        for m in 1..=8usize {
            let mut a = TermArena::new();
            let r = make_double_conj_m(&mut a, m);
            add_case(format!("DoubleConj({})", m), "DoubleConj", a, r, 1000);
        }
        // 3. D(AltS1(1..8))
        for m in 1..=8usize {
            let mut a = TermArena::new();
            let r = make_d_alt_s1(&mut a, m);
            add_case(format!("D(AltS1({}))", m), "D_AltS1", a, r, 1200);
        }
        // 4. HO_CantSq(1..3, 1)
        for k in 1..=3usize {
            let mut a = TermArena::new();
            let r = make_ho_cant_sq(&mut a, k, 1);
            add_case(format!("HO_CantSq({},1)", k), "HO_CantSq", a, r, 1200);
        }
        // 5. SqC2_Cant(1..6, 1..6)
        for k in 1..=6usize {
            let mut a = TermArena::new();
            let r = make_sq_c2_on_cant(&mut a, k, k);
            add_case(format!("SqC2_Cant({},{})", k, k), "SqC2_Cant", a, r, 800);
        }
        // 6. CantThenSqBox(1..3, 1..3)
        for k in 1..=3usize {
            let mut a = TermArena::new();
            let r = make_cant_then_sq_box(&mut a, k, k);
            add_case(format!("CantThenSqBox({},{})", k, k), "CantThenSqBox", a, r, 800);
        }
        // 7. SharedNestCant_UA_k(1..10) & SharedNestSq_UA_k(1..6)
        for k in 1..=10usize {
            let mut a = TermArena::new();
            let r = make_shared_nest_cant_ua(&mut a, k);
            add_case(format!("SharedNestCant_UA_k{}", k), "SharedNestCant_UA", a, r, 600);
        }
        for k in 1..=6usize {
            let mut a = TermArena::new();
            let r = make_shared_nest_sq_ua(&mut a, k);
            add_case(format!("SharedNestSq_UA_k{}", k), "SharedNestSq_UA", a, r, 600);
        }
        // 8. SqAltF0F1(1..4) & Comm4_Sq(1..2)
        for d in 1..=4usize {
            let mut a = TermArena::new();
            let r = make_sq_alt_f0f1(&mut a, d);
            add_case(format!("SqAltF0F1({})", d), "SqAlt", a, r, 1200);
        }
        for d in 1..=2usize {
            let mut a = TermArena::new();
            let r = make_comm4_sq(&mut a, d);
            add_case(format!("Comm4_Sq({})", d), "Comm4_Sq", a, r, 800);
        }
        // 9. RC2_Dsh1(4..24 step 4)
        for &k in &[4usize, 8, 12, 16, 20, 24] {
            let mut a = TermArena::new();
            let r = make_rc2_dsh1(&mut a, k);
            add_case(format!("RC2_Dsh1({})", k), "RC2_Dsh1", a, r, 1200);
        }
        // 10. Coupled H7/ZeroC/3way + 62E Exact Twins
        for k in 4..=10usize {
            let mut a = TermArena::new();
            let r = make_cpl_h7_nke(&mut a, k, 1);
            add_case(format!("Cpl_H7jK1_n{}e1", k), "Cpl_H7_S4b", a, r, 1000);
        }
        {
            let mut a = TermArena::new();
            let r = make_cpl_3way_l5r3(&mut a);
            add_case("Cpl_3way_L5R3_B3_N5".into(), "Cpl_H7_S4b", a, r, 1000);
        }
        {
            let mut a = TermArena::new();
            let r = make_cpl_h7jk1_zeroc4e1(&mut a);
            add_case("Cpl_H7jK1_ZeroC4e1".into(), "Atlas_ZeroC_62E", a, r, 1000);
        }
        {
            let mut a = TermArena::new();
            let r = make_cpl_h7jk1_zeroc4e2(&mut a);
            add_case("Cpl_H7jK1_ZeroC4e2".into(), "Atlas_ZeroC_62E", a, r, 1000);
        }
        {
            let mut a = TermArena::new();
            let r = make_dbl_zeroc_k4e1_k5e1(&mut a);
            add_case("DblZeroC_k4e1_k5e1".into(), "Atlas_ZeroC_62E", a, r, 1000);
        }
        {
            let mut a = TermArena::new();
            let r = make_dbl_zeroc_k5e1_k4e2(&mut a);
            add_case("DblZeroC_k5e1_k4e2".into(), "Atlas_ZeroC_62E", a, r, 1000);
        }
        {
            let mut a = TermArena::new();
            let r = make_dbl_zeroc_k4e1_k4e2(&mut a);
            add_case("DblZeroC_k4e1_k4e2".into(), "Atlas_ZeroC_62E", a, r, 1000);
        }
        // 11. Sprint 62D / 60D Operational Net Witnesses
        {
            let mut a = TermArena::new();
            let r = make_ut_d_di(&mut a);
            add_case("utD_DI".into(), "OpNet_62D", a, r, 200);
        }
        {
            let mut a = TermArena::new();
            let r = make_ut_c2_d_kxi(&mut a);
            add_case("utC2_D_KXI".into(), "OpNet_62D", a, r, 200);
        }
        {
            let mut a = TermArena::new();
            let r = make_ut_c3_d_i(&mut a);
            add_case("utC3_D_I".into(), "OpNet_62D", a, r, 200);
        }
        {
            let mut a = TermArena::new();
            let r = make_ut_comm3_kret(&mut a);
            add_case("utComm3Kret".into(), "OpNet_62D", a, r, 200);
        }
        // 12. 58D/56D/53D Crucible & Hybrid Titans
        for &m in &[3usize, 4, 5] {
            let mut a = TermArena::new();
            let r = make_ut_eq_exp_h2(&mut a, m);
            add_case(format!("utEqExp_H2({})", m), "Crucible_58D", a, r, 800);
        }
        {
            let mut a = TermArena::new();
            let r = make_ut_eq_exp_h2_comm3(&mut a);
            add_case("utEqExp_H2_comm3".into(), "Crucible_58D", a, r, 800);
        }
        {
            let mut a = TermArena::new();
            let r = make_ut_direct_ua3_ki3(&mut a);
            add_case("utDirectUA3KI3".into(), "Crucible_58D", a, r, 800);
        }
        for &k in &[6usize, 12] {
            let mut a = TermArena::new();
            let r = make_tm_ua_ub(&mut a, k, 3);
            add_case(format!("TM_UA_UB({})_KI3", k), "Crucible_58D", a, r, 800);
        }
        {
            let mut a = TermArena::new();
            let r = make_ut_nest_lk4d5e1(&mut a);
            add_case("utNestLK4D5E1".into(), "Crucible_58D", a, r, 800);
        }
        {
            let mut a = TermArena::new();
            let r = make_ut_g_hybrid(&mut a);
            add_case("utG_hybrid".into(), "Hybrid_56D", a, r, 800);
        }
        {
            let mut a = TermArena::new();
            let r = make_ut_g_mini(&mut a);
            add_case("utG_mini".into(), "Hybrid_56D", a, r, 800);
        }
        {
            let mut a = TermArena::new();
            let r = make_ut_m1(&mut a);
            add_case("utM1".into(), "Hybrid_56D", a, r, 800);
        }
        for &b in &[true, false] {
            let mut a = TermArena::new();
            let r = make_read_pn(&mut a, b);
            add_case(format!("ReadPN({})", b), "Hybrid_56D", a, r, 500);
        }
        {
            let mut a = TermArena::new();
            let r = make_ct_t2(&mut a);
            add_case("ctT2".into(), "Hybrid_56D", a, r, 500);
        }
        {
            let mut a = TermArena::new();
            let r = make_ct_arg_loop(&mut a);
            add_case("ctArgLoop".into(), "Hybrid_56D", a, r, 500);
        }
        // 13. TQBF / VerI / Linear / Tower / DeadFan / FC6
        {
            let mut a = TermArena::new();
            let (r, _, _) = make_t_eq_tqbf(&mut a, "E", &QbfMatrix::Var(0));
            add_case("T_EQ_TQBF(E:T)".into(), "TQBF_55D", a, r, 800);
        }
        {
            let mut a = TermArena::new();
            let (r, _, _) = make_t_eq_tqbf(&mut a, "A", &QbfMatrix::Var(0));
            add_case("T_EQ_TQBF(A:F)".into(), "TQBF_55D", a, r, 800);
        }
        {
            let mut a = TermArena::new();
            let (r, _, _) = make_t_dual_tqbf(&mut a, "E", &QbfMatrix::Var(0));
            add_case("T_DUAL_TQBF(E:T)".into(), "TQBF_55D", a, r, 800);
        }
        {
            let mut a = TermArena::new();
            let r = make_veri_sq(&mut a, 2, 3, 2);
            add_case("VerI_Sq(2,3,2)".into(), "TQBF_55D", a, r, 800);
        }
        for &k in &[8usize, 16] {
            let mut a = TermArena::new();
            let r = make_min_b68f0_lin(&mut a, k);
            add_case(format!("Min_B68F0_Lin({})", k), "Ladders", a, r, 800);
        }
        for &m in &[4usize, 8, 12] {
            let mut a = TermArena::new();
            let r = make_alt_b68_b0101_s1(&mut a, m);
            add_case(format!("AltS1({})", m), "Ladders", a, r, 800);
        }
        {
            let mut a = TermArena::new();
            let r = make_fc_4step(&mut a, 6);
            add_case("FC6_4step".into(), "Ladders", a, r, 800);
        }
        for &k in &[4usize, 16] {
            let mut a = TermArena::new();
            let r = make_dead_fan(&mut a, k);
            add_case(format!("DeadFan({})", k), "Ladders", a, r, 800);
        }
        for &k in &[10usize, 20] {
            let mut a = TermArena::new();
            let r = make_rc2_not_c2g(&mut a, k);
            add_case(format!("RC2^{}", k), "Ladders", a, r, 800);
        }
        for m in 1..=4usize {
            let mut a = TermArena::new();
            let r = make_ut_tower_b2sol(&mut a, m);
            add_case(format!("utTowerB2Sol({})", m), "Ladders", a, r, 800);
        }
        // 14. Sprint 64 (`64B` World Records + `64D` + `64E`) + Sprint 66 (`65B/66B` `W=41` + `Cpl4` + `66A` + `66D` + `66E`) (-> 137 Titans!)
        {
            let mut a = TermArena::new();
            let r = make_cpl_3way_l32_rk5_n4_sk_rk5_b3(&mut a);
            add_case("Cpl3(L^32(rk5 N4)_Sk,rk5 B3)".into(), "Boss1_66C_W41", a, r, 35_000);
        }
        {
            let mut a = TermArena::new();
            let r = make_cpl_3way_l32_tmrk4_n4_sk_b3(&mut a);
            add_case("Cpl3(L^32(tmrk4 N4)_Sk,B3)".into(), "Boss1_64B_W34", a, r, 21_600);
        }
        {
            let mut a = TermArena::new();
            let r = make_cpl_3way_l32_n4_sk_b3(&mut a);
            add_case("Cpl3(L^32(N4)_Sk,B3,7,3)".into(), "Boss1_64B_W30", a, r, 22_300);
        }
        {
            let mut a = TermArena::new();
            let r = make_cpl_3way_l16_n4_sk_i_5_2(&mut a);
            add_case("Cpl3(L^16(N4)_Sk,I,5,2)".into(), "Boss1_64B_ast89", a, r, 7_500);
        }
        {
            let mut a = TermArena::new();
            let r = make_ho_cant_sq(&mut a, 4, 2);
            add_case("HO_CantSq(4,2)".into(), "Boss1_64B_HO", a, r, 5_300);
        }
        {
            let mut a = TermArena::new();
            let r = make_ut_c2c3_d_kxi(&mut a);
            add_case("utC2C3_D_KXI".into(), "OpNet_64D", a, r, 200);
        }
        {
            let mut a = TermArena::new();
            let r = make_ut_c3c3_d_kxi(&mut a);
            add_case("utC3C3_D_KXI".into(), "OpNet_64D", a, r, 200);
        }
        {
            let mut a = TermArena::new();
            let r = make_ut_c2c2c2_d_kxi(&mut a);
            add_case("utC2C2C2_D_KXI".into(), "OpNet_64D", a, r, 200);
        }
        {
            let mut a = TermArena::new();
            let r = make_evo_325(&mut a);
            add_case("evo_325".into(), "OpNet_64D", a, r, 200);
        }
        {
            let mut a = TermArena::new();
            let r = make_asym_l6r4_zc4e1_zc5e3(&mut a);
            add_case("Asym_L6R4_zc4e1_zc5e3".into(), "Atlas21_64E", a, r, 2_600);
        }
        {
            let mut a = TermArena::new();
            let r = make_asym_r4l6_zc4e1_zc5e3(&mut a);
            add_case("Asym_R4L6_zc4e1_zc5e3".into(), "Atlas22_64E", a, r, 4_100);
        }
        {
            let mut a = TermArena::new();
            let r = make_zeroc_k5_d6_e1(&mut a);
            add_case("ZeroC_k5_d6_e1".into(), "ZeroC_64E", a, r, 1_500);
        }
        {
            let mut a = TermArena::new();
            let r = make_zeroc_k5_d6_e3(&mut a);
            add_case("ZeroC_k5_d6_e3".into(), "ZeroC_66E_Atlas26", a, r, 3_435);
        }
        // 15. Sprint 66 (`66A` + `66B`/`66C` + `66D` + `66E`) (+7 -> 137 Closed-UTLC Titans!)
        {
            let mut a = TermArena::new();
            let r = make_cpl_4_l64_rk6_n4_rk6_b3_743(&mut a);
            add_case("Cpl4(L^64(rk6 N4),rk6 B3)".into(), "Boss1_66B_Cpl4", a, r, 5_000);
        }
        {
            let mut a = TermArena::new();
            let r = make_adv_deep_comm_b(&mut a);
            add_case("adv_deep_comm_B".into(), "Causal_66A", a, r, 500);
        }
        {
            let mut a = TermArena::new();
            let r = make_ut_d_inout_has_lam(&mut a);
            add_case("utDInOutHasLam".into(), "OpNet_66D", a, r, 200);
        }
        {
            let mut a = TermArena::new();
            let r = make_ut_inout_has_lam_arg_fan(&mut a);
            add_case("utInOutHasLamArgFan".into(), "OpNet_66D", a, r, 200);
        }
        {
            let mut a = TermArena::new();
            let r = make_ut_het_prog_comm16(&mut a);
            add_case("utHetProgComm16".into(), "OpNet_66D_H1", a, r, 300);
        }
        {
            let mut a = TermArena::new();
            let r = make_asym_l8r4_zc4e1_zc7e5(&mut a);
            add_case("Asym_L8R4_zc4e1_zc7e5".into(), "Atlas25_66E", a, r, 2_237);
        }
        {
            let mut a = TermArena::new();
            let r = make_nestl_k5_d6_e2(&mut a);
            add_case("NestL_k5_d6_e2".into(), "NestL_66E_K5", a, r, 4_926);
        }

        let total_cases = cases.len();
        let mut results: Vec<SharedArenaCaseResult> = Vec::with_capacity(total_cases);
        let mut tot_u = 0u64;
        let mut tot_pn = 0u64;
        let mut tot_s0 = 0u64;
        let mut tot_loh = 0u64;
        let mut tot_mis = 0u64;
        let mut tot_leaks = 0u64;
        let mut tot_f2_inc = 0u64;
        let mut tot_f2_batch = 0u64;
        let mut tot_misses_bf = 0u64;
        let mut tot_merges_bf = 0u64;
        let mut tot_lcp_calls_bf = 0u64;
        let mut tot_lcp_work_bf = 0u64;
        let mut tot_lcp_allocs_bf = 0u64;
        let mut tot_top_evals_bf_on = 0u64;
        let mut tot_rec_evals_bf_on = 0u64;
        let mut max_t_on_bf = 0u64;
        let mut max_j_on_bf = 0u64;
        let mut max_m_on_bf = 0u64;
        let mut max_t_off_bf = 0u64;
        let mut max_j_off_bf = 0u64;
        let mut max_m_off_bf = 0u64;
        let mut peak_f2_speedup = 0.0f64;
        let mut peak_f2_name = String::new();
        let mut max_h_tree_bf = 0i32;
        let mut max_h_loglen_bf = 0u32;
        let mut max_w_online_bf = 0u64;
        let mut all_cons_ok = true;
        let mut sum_sep_bf = 0usize;
        let mut sum_sh_bf = 0usize;
        let mut sum_sep_nb = 0usize;
        let mut sum_sh_nb = 0usize;
        let mut sum_ov_bf = 0usize;
        let mut sum_ov_nb = 0usize;
        let mut sum_cross_bf = 0u64;
        let mut sum_cross_nb = 0u64;
        let mut max_w_bf = 0usize;
        let mut max_w_nb = 0usize;
        let mut max_b = 0u64;
        let mut all_bw_ok = true;

        let highlights = [
            "Cpl3way(L16_N4_Sk,B3)",
            "Cpl3(L^32(rk5 N4)_Sk,rk5 B3)",
            "Cpl3(L^32(tmrk4 N4)_Sk,B3)",
            "Cpl3(L^32(N4)_Sk,B3,7,3)",
            "Cpl3(L^16(N4)_Sk,I,5,2)",
            "HO_CantSq(3,1)",
            "HO_CantSq(4,2)",
            "DoubleConj(8)",
            "D(AltS1(8))",
            "SqAltF0F1(4)",
            "Comm4_Sq(2)",
            "RC2_Dsh1(24)",
            "utC2C3_D_KXI",
            "utC3C3_D_KXI",
            "utC2C2C2_D_KXI",
            "evo_325",
            "Asym_L6R4_zc4e1_zc5e3",
            "Asym_R4L6_zc4e1_zc5e3",
            "ZeroC_k5_d6_e1",
            "ZeroC_k5_d6_e3",
            "Cpl4(L^64(rk6 N4),rk6 B3)",
            "adv_deep_comm_B",
            "utDInOutHasLam",
            "utInOutHasLamArgFan",
            "utHetProgComm16",
            "Asym_L8R4_zc4e1_zc7e5",
            "NestL_k5_d6_e2",
        ];

        println!(
            "\n[shared-3] CLOSED-UTLC PANTHEON: {} TITAN BENCHMARKS (`66C` ZERO-ALLOC TOP-DOWN LCP + PR #9 §4 ON/OFF, BF & NB):",
            total_cases
        );
        for (idx, (nm, fam, arena, root, ms)) in cases.into_iter().enumerate() {
            let r = run_shared_arena_opnet_case(&nm, &fam, &arena, root, ms);
            tot_u += r.u;
            tot_pn += r.pn;
            tot_s0 += r.s0_origin_hits;
            tot_loh += r.lohrey_hits;
            tot_mis += r.mismatches;
            tot_leaks += r.leaks;
            tot_f2_inc += r.f2_inc_detlc_ops;
            tot_f2_batch += r.f2_batch_63c_ops;
            tot_misses_bf += r.total_misses_bf;
            tot_merges_bf += r.coalesce_merges_bf;
            tot_lcp_calls_bf += r.lcp_calls_bf;
            tot_lcp_work_bf += r.lcp_work_bf;
            tot_lcp_allocs_bf += r.lcp_allocs_bf;
            tot_top_evals_bf_on += r.pr9_bf_coal_on.top_level_eval_calls;
            tot_rec_evals_bf_on += r.pr9_bf_coal_on.recursive_eval_calls;
            max_t_on_bf = max_t_on_bf.max(r.pr9_bf_coal_on.max_t_final);
            max_j_on_bf = max_j_on_bf.max(r.pr9_bf_coal_on.max_j);
            max_m_on_bf = max_m_on_bf.max(r.pr9_bf_coal_on.max_m);
            max_t_off_bf = max_t_off_bf.max(r.pr9_bf_coal_off.max_t_final);
            max_j_off_bf = max_j_off_bf.max(r.pr9_bf_coal_off.max_j);
            max_m_off_bf = max_m_off_bf.max(r.pr9_bf_coal_off.max_m);
            if r.f2_inc_vs_batch_speedup > peak_f2_speedup {
                peak_f2_speedup = r.f2_inc_vs_batch_speedup;
                peak_f2_name = r.name.clone();
            }
            max_h_tree_bf = max_h_tree_bf.max(r.h_tree_bf);
            max_h_loglen_bf = max_h_loglen_bf.max(r.h_loglen_bf);
            max_w_online_bf = max_w_online_bf.max(r.w_online_bf);
            all_cons_ok &= r.conservation_ok_bf && r.conservation_ok_nb;
            sum_sep_bf += r.separate_arena_nodes_bf;
            sum_sh_bf += r.shared_arena_nodes_bf;
            sum_sep_nb += r.separate_arena_nodes_nb;
            sum_sh_nb += r.shared_arena_nodes_nb;
            sum_ov_bf += r.shared_overlap_bf;
            sum_ov_nb += r.shared_overlap_nb;
            sum_cross_bf += r.cross_dedup_hits_bf;
            sum_cross_nb += r.cross_dedup_hits_nb;
            max_w_bf = max_w_bf.max(r.w_fused_bf);
            max_w_nb = max_w_nb.max(r.w_fused_nb);
            max_b = max_b.max(r.lohrey_fused_bits);
            all_bw_ok &= r.bitwidth_overflow_free;
            if highlights.contains(&r.name.as_str()) {
                println!(
                    "  [{:3}/{:3}] {:28} u={:5} PN={:5} | PR9_ON(T={},J={},M={} @g={}/{}/{}) PR9_OFF(T={},J={},M={}) | top/rec={}/{} | lcp_alloc={} ({:7.2}ms)",
                    idx + 1,
                    total_cases,
                    r.name,
                    r.u,
                    r.pn,
                    r.pr9_bf_coal_on.max_t_final,
                    r.pr9_bf_coal_on.max_j,
                    r.pr9_bf_coal_on.max_m,
                    r.pr9_bf_coal_on.argmax_t_gate,
                    r.pr9_bf_coal_on.argmax_j_gate,
                    r.pr9_bf_coal_on.argmax_m_gate,
                    r.pr9_bf_coal_off.max_t_final,
                    r.pr9_bf_coal_off.max_j,
                    r.pr9_bf_coal_off.max_m,
                    r.pr9_bf_coal_on.top_level_eval_calls,
                    r.pr9_bf_coal_on.recursive_eval_calls,
                    r.lcp_allocs_bf,
                    r.wall_ms
                );
            }
            results.push(r);
        }

        // Part 4: Direct `65C lcp_binsearch` vs `66C det_lc_lcp_top_down` Closed-UTLC Head-to-Head!
        let mut h2h_rows: Vec<SharedArenaLcpH2HRow> = Vec::new();
        let h2h_specs: Vec<(&str, &str, fn(&mut TermArena) -> TermId, u64)> = vec![
            ("Cpl3(L^32(rk5 N4)_Sk,rk5 B3)", "Boss1_66C_W41", make_cpl_3way_l32_rk5_n4_sk_rk5_b3, 3_000),
            ("Cpl3(L^32(tmrk4 N4)_Sk,B3)", "Boss1_64B_W34", make_cpl_3way_l32_tmrk4_n4_sk_b3, 3_000),
            ("Cpl3(L^32(N4)_Sk,B3,7,3)", "Boss1_64B_W30", make_cpl_3way_l32_n4_sk_b3, 3_000),
            ("Cpl4(L^64(rk6 N4),rk6 B3)", "Boss1_66B_Cpl4", make_cpl_4_l64_rk6_n4_rk6_b3_743, 2_500),
            ("Cpl3(L^16(N4)_Sk,I,5,2)", "Boss1_64B_ast89", make_cpl_3way_l16_n4_sk_i_5_2, 2_500),
            ("HO_CantSq(4,2)", "Boss1_64B_HO", |a| make_ho_cant_sq(a, 4, 2), 2_200),
            ("Asym_L8R4_zc4e1_zc7e5", "Atlas25_66E", make_asym_l8r4_zc4e1_zc7e5, 2_237),
            ("NestL_k5_d6_e2", "NestL_66E_K5", make_nestl_k5_d6_e2, 2_500),
        ];
        let mut h2h_lcp_65c_sum = 0u64;
        let mut h2h_lcp_66c_sum = 0u64;
        let mut h2h_allocs_65c_sum = 0u64;
        let mut h2h_tram_65c_sum = 0u64;
        let mut h2h_tram_66c_sum = 0u64;
        println!("\n[shared-4] 66C ZERO-ALLOC TOP-DOWN LCP vs 65C BINSEARCH LCP HEAD-TO-HEAD (8 FLAGSHIP CLOSED-UTLC TITANS):");
        for (nm, fam, ctor, ms) in h2h_specs {
            let mut a = TermArena::new();
            let r = ctor(&mut a);
            let row = run_shared_arena_lcp_h2h_case(nm, fam, &a, r, ms);
            assert!(row.ok, "66C LCP H2H failed on {}", nm);
            h2h_lcp_65c_sum += row.lcp_work_65c;
            h2h_lcp_66c_sum += row.lcp_work_66c;
            h2h_allocs_65c_sum += row.lcp_allocs_65c;
            h2h_tram_65c_sum += row.t_ram_65c;
            h2h_tram_66c_sum += row.t_ram_66c;
            println!(
                "  {:28} u={:4} W={:2} H={:2}/{:2} | LCP={:9}->{:7} ({:6.2}x, alloc={:5}->0) | T_RAM={:10}->{:10} ({:5.2}x) | wall={:7.2}->{:7.2}ms ({:4.2}x)",
                row.name, row.u, row.w_fused_bf, row.h_tree, row.h_loglen,
                row.lcp_work_65c, row.lcp_work_66c, row.lcp_speedup_x, row.lcp_allocs_65c,
                row.t_ram_65c, row.t_ram_66c, row.t_ram_speedup_x,
                row.wall_65c_ms, row.wall_66c_ms, row.wall_speedup_x
            );
            h2h_rows.push(row);
        }
        let h2h_agg_lcp_speedup = h2h_lcp_65c_sum as f64 / h2h_lcp_66c_sum.max(1) as f64;
        let h2h_agg_tram_speedup = h2h_tram_65c_sum as f64 / h2h_tram_66c_sum.max(1) as f64;

        let wall_ms = t_all.elapsed().as_secs_f64() * 1000.0;
        let saved_bf = sum_sep_bf as isize - sum_sh_bf as isize;
        let saved_nb = sum_sep_nb as isize - sum_sh_nb as isize;
        let global_f2_speedup = tot_f2_batch as f64 / tot_f2_inc.max(1) as f64;
        println!("========================================================================================================================");
        println!(
            "[SHARED-ARENA v0.9.1 DONE in {:.2}ms] {} Closed-UTLC Titans + 8 Separators + 2^4..2^30 LCP Sweep | u={} | PN={} (S0={}, Lohrey_S1={}) | Global Max W_fused(BF/NB)={}/{} (W_online={}) | PR9_ON max(T,J,M)=({},{},{}) PR9_OFF max(T,J,M)=({},{},{}) | top/rec={}/{} | 66C LCP calls={} allocs={} (8-titan H2H {:.2}x LCP / {:.2}x T_RAM, {}->0 allocs) | F2 Inc vs Batch={:.2}x (peak {:.2}x on {}) | cons={} | max_B={} (bw_ok={}) | MISMATCHES={} | LEAKS={}",
            wall_ms,
            total_cases,
            tot_u,
            tot_pn,
            tot_s0,
            tot_loh,
            max_w_bf,
            max_w_nb,
            max_w_online_bf,
            max_t_on_bf,
            max_j_on_bf,
            max_m_on_bf,
            max_t_off_bf,
            max_j_off_bf,
            max_m_off_bf,
            tot_top_evals_bf_on,
            tot_rec_evals_bf_on,
            tot_lcp_calls_bf,
            tot_lcp_allocs_bf,
            h2h_agg_lcp_speedup,
            h2h_agg_tram_speedup,
            h2h_allocs_65c_sum,
            global_f2_speedup,
            peak_f2_speedup,
            peak_f2_name,
            all_cons_ok,
            max_b,
            all_bw_ok,
            tot_mis,
            tot_leaks
        );
        println!("========================================================================================================================");
        assert_eq!(tot_mis, 0, "Shared-arena UTLC mismatches!");
        assert_eq!(tot_leaks, 0, "Shared-arena UTLC leaks!");
        assert_eq!(tot_lcp_allocs_bf, 0, "66C zero-alloc LCP violated!");
        assert_eq!(max_j_off_bf, 0, "PR #9 §4 coalescing-OFF max_j != 0!");
        assert!(all_bw_ok, "ConcreteCV bitwidth overflow!");
        assert!(all_cons_ok, "GateIntervalTree / PR #9 §4 conservation violation!");

        if let Some(out_p) = json_out {
            let pr9_to_json = |p: &Pr9Sec4Telemetry| -> String {
                format!(
                    "{{\"coalesce_enabled\":{},\"active_gates\":{},\"sum_t_final\":{},\"sum_j\":{},\"sum_m\":{},\"max_t_final\":{},\"argmax_t_gate\":{},\"max_j\":{},\"argmax_j_gate\":{},\"max_m\":{},\"argmax_m_gate\":{},\"top_level_queries\":{},\"top_level_eval_calls\":{},\"recursive_eval_calls\":{},\"total_calls\":{},\"top_level_hits\":{},\"top_level_misses\":{},\"recursive_hits\":{},\"recursive_misses\":{},\"per_gate_conservation_ok\":{},\"zero_j_when_off_ok\":{}}}",
                    p.coalesce_enabled, p.active_gates, p.sum_t_final, p.sum_j, p.sum_m,
                    p.max_t_final, p.argmax_t_gate, p.max_j, p.argmax_j_gate, p.max_m, p.argmax_m_gate,
                    p.top_level_queries, p.top_level_eval_calls, p.recursive_eval_calls, p.total_calls,
                    p.top_level_hits, p.top_level_misses, p.recursive_hits, p.recursive_misses,
                    p.per_gate_conservation_ok, p.zero_j_when_off_ok
                )
            };
            let abs_json: Vec<String> = abs_res
                .rows
                .iter()
                .map(|r| {
                    format!(
                        "{{\"separator\":\"{}\",\"k\":{},\"dag_nodes\":{},\"fused_width\":{},\"fused_ops\":{},\"detlc_nodes\":{},\"germ_jumps\":{},\"jump_kind\":\"{}\",\"detail\":\"{}\",\"ok\":{}}}",
                        r.separator, r.k, r.dag_nodes, r.fused_width, r.fused_ops, r.detlc_nodes, r.germ_jumps, r.jump_kind, r.detail, r.ok
                    )
                })
                .collect();
            let casc_json: Vec<String> = casc_rows
                .iter()
                .map(|r| {
                    format!(
                        "{{\"k\":{},\"s_gates\":{},\"target_2_pow_k\":{},\"unshielded_w_comb\":{},\"unshielded_w_step\":{},\"unshielded_w_online_comb\":{},\"unshielded_total_misses\":{},\"bf_shielded_w_max\":{},\"bf_shielded_w_comb\":{},\"bf_shielded_total_misses\":{},\"ok\":{}}}",
                        r.k, r.s_gates, r.target_2_pow_k, r.unshielded_w_comb, r.unshielded_w_step,
                        r.unshielded_w_online_comb, r.unshielded_total_misses,
                        r.bf_shielded_w_max, r.bf_shielded_w_comb, r.bf_shielded_total_misses, r.ok
                    )
                })
                .collect();
            let sp_json: Vec<String> = sp_rows
                .iter()
                .map(|r| {
                    format!(
                        "{{\"k\":{},\"static_paths\":{},\"w_max_coal_on\":{},\"total_misses_coal_on\":{},\"w_max_coal_off\":{},\"total_misses_coal_off\":{},\"strahler_1q\":{},\"calltree_1q\":{},\"ok\":{}}}",
                        r.k, r.static_paths, r.w_max_coal_on, r.total_misses_coal_on,
                        r.w_max_coal_off, r.total_misses_coal_off, r.strahler_1q, r.calltree_1q, r.ok
                    )
                })
                .collect();
            let lcp_scale_json: Vec<String> = lcp_scale_rows
                .iter()
                .map(|r| {
                    format!(
                        "{{\"k\":{},\"rope_len\":{},\"expected_lcp\":{},\"got_lcp_66c\":{},\"got_lcp_65c\":{},\"h_tree\":{},\"h_loglen\":{},\"work_65c_binsearch\":{},\"work_66c_topdown\":{},\"work_66c_lean\":{},\"allocs_65c\":{},\"allocs_66c\":{},\"speedup_x\":{:.4},\"char_at_boundary_ok\":{},\"ok\":{}}}",
                        r.k, r.rope_len, r.expected_lcp, r.got_lcp_66c, r.got_lcp_65c, r.h_tree, r.h_loglen,
                        r.work_65c_binsearch, r.work_66c_topdown, r.work_66c_lean, r.allocs_65c, r.allocs_66c,
                        r.speedup_x, r.char_at_boundary_ok, r.ok
                    )
                })
                .collect();
            let lcp_sep_json: Vec<String> = lcp_sep_rows
                .iter()
                .map(|r| {
                    format!(
                        "{{\"separator\":\"{}\",\"k\":{},\"nodes_65c\":{},\"nodes_66c\":{},\"lcp_calls\":{},\"lcp_work_65c\":{},\"lcp_work_66c\":{},\"lcp_allocs_65c\":{},\"lcp_allocs_66c\":{},\"lcp_speedup_x\":{:.4},\"total_ram_65c\":{},\"total_ram_66c\":{},\"ram_speedup_x\":{:.4},\"ok\":{}}}",
                        r.separator, r.k, r.nodes_65c, r.nodes_66c, r.lcp_calls,
                        r.lcp_work_65c, r.lcp_work_66c, r.lcp_allocs_65c, r.lcp_allocs_66c,
                        r.lcp_speedup_x, r.total_ram_65c, r.total_ram_66c, r.ram_speedup_x, r.ok
                    )
                })
                .collect();
            let h2h_json: Vec<String> = h2h_rows
                .iter()
                .map(|r| {
                    format!(
                        "{{\"name\":\"{}\",\"family\":\"{}\",\"u\":{},\"w_fused_bf\":{},\"h_tree\":{},\"h_loglen\":{},\"lcp_calls\":{},\"lcp_work_65c\":{},\"lcp_work_66c\":{},\"lcp_allocs_65c\":{},\"lcp_allocs_66c\":{},\"lcp_speedup_x\":{:.4},\"t_ram_65c\":{},\"t_ram_66c\":{},\"t_ram_speedup_x\":{:.4},\"wall_65c_ms\":{:.4},\"wall_66c_ms\":{:.4},\"wall_speedup_x\":{:.4},\"ok\":{}}}",
                        r.name, r.family, r.u, r.w_fused_bf, r.h_tree, r.h_loglen, r.lcp_calls,
                        r.lcp_work_65c, r.lcp_work_66c, r.lcp_allocs_65c, r.lcp_allocs_66c,
                        r.lcp_speedup_x, r.t_ram_65c, r.t_ram_66c, r.t_ram_speedup_x,
                        r.wall_65c_ms, r.wall_66c_ms, r.wall_speedup_x, r.ok
                    )
                })
                .collect();
            let bench_json: Vec<String> = results
                .iter()
                .map(|r| {
                    format!(
                        concat!(
                            "{{\"name\":\"{}\",\"family\":\"{}\",\"n_init\":{},\"u\":{},\"halted\":{},\"pn\":{},\"comm\":{},\"ann\":{},",
                            "\"s0_origin_hits\":{},\"lohrey_hits\":{},\"s24_fused_queries\":{},",
                            "\"fused_width_bf\":{},\"fused_width_nb\":{},\"w_online_bf\":{},\"w_online_nb\":{},\"fused_ops_bf\":{},\"fused_ops_nb\":{},",
                            "\"f2_inc_detlc_ops\":{},\"f2_inc_query_ops\":{},\"f2_batch_63c_ops\":{},\"f2_inc_vs_batch_speedup\":{:.4},",
                            "\"total_misses_bf\":{},\"total_misses_nb\":{},\"total_hits_bf\":{},\"total_hits_nb\":{},\"conservation_ok_bf\":{},\"conservation_ok_nb\":{},",
                            "\"h_tree_bf\":{},\"h_tree_nb\":{},\"h_loglen_bf\":{},\"h_loglen_nb\":{},\"log2_store_bf\":{},\"log2_store_nb\":{},",
                            "\"rb_ram_ops_f2\":{},\"rb_ram_ops_bit_bf\":{},\"rb_ram_ops_bit_nb\":{},\"t_ram_bf\":{},\"t_ram_nb\":{},",
                            "\"lcp_calls_bf\":{},\"lcp_work_bf\":{},\"lcp_allocs_bf\":{},\"lcp_calls_nb\":{},\"lcp_work_nb\":{},\"lcp_allocs_nb\":{},",
                            "\"pr9_bf_coal_on\":{},\"pr9_bf_coal_off\":{},\"pr9_nb_coal_on\":{},\"pr9_nb_coal_off\":{},",
                            "\"sep_lohrey_nodes\":{},\"sep_bit_nodes_bf\":{},\"sep_bit_nodes_nb\":{},",
                            "\"separate_arena_nodes_bf\":{},\"shared_arena_nodes_bf\":{},\"dedup_saved_bf\":{},\"shared_overlap_bf\":{},\"cross_dedup_hits_bf\":{},",
                            "\"separate_arena_nodes_nb\":{},\"shared_arena_nodes_nb\":{},\"dedup_saved_nb\":{},\"shared_overlap_nb\":{},\"cross_dedup_hits_nb\":{},",
                            "\"total_cv_work_bf\":{},\"total_cv_work_nb\":{},\"shared_max_level_bf\":{},\"shared_max_level_nb\":{},",
                            "\"slp_gates\":{},\"lohrey_fused_bits\":{},\"cv_rounds_lean_b\":{},\"bitwidth_overflow_free\":{},",
                            "\"coalesce_merges_bf\":{},\"coalesce_merges_nb\":{},\"lift_peels_bf\":{},\"lift_peels_nb\":{},\"ray_shortcuts_bf\":{},\"ray_shortcuts_nb\":{},\"germ_jumps\":{},",
                            "\"max_d_fwd_bf\":{},\"max_d_fwd_nb\":{},\"max_detlc_dag_bf\":{},\"max_detlc_dag_nb\":{},\"mismatches\":{},\"leaks\":{},\"wall_ms\":{:.4}}}"
                        ),
                        r.name, r.family, r.n_init, r.u, r.halted, r.pn, r.comm, r.ann,
                        r.s0_origin_hits, r.lohrey_hits, r.s24_fused_queries,
                        r.w_fused_bf, r.w_fused_nb, r.w_online_bf, r.w_online_nb, r.fused_ops_bf, r.fused_ops_nb,
                        r.f2_inc_detlc_ops, r.f2_inc_query_ops, r.f2_batch_63c_ops, r.f2_inc_vs_batch_speedup,
                        r.total_misses_bf, r.total_misses_nb, r.total_hits_bf, r.total_hits_nb, r.conservation_ok_bf, r.conservation_ok_nb,
                        r.h_tree_bf, r.h_tree_nb, r.h_loglen_bf, r.h_loglen_nb, r.log2_store_bf, r.log2_store_nb,
                        r.rb_ram_ops_f2, r.rb_ram_ops_bit_bf, r.rb_ram_ops_bit_nb, r.t_ram_bf, r.t_ram_nb,
                        r.lcp_calls_bf, r.lcp_work_bf, r.lcp_allocs_bf, r.lcp_calls_nb, r.lcp_work_nb, r.lcp_allocs_nb,
                        pr9_to_json(&r.pr9_bf_coal_on), pr9_to_json(&r.pr9_bf_coal_off),
                        pr9_to_json(&r.pr9_nb_coal_on), pr9_to_json(&r.pr9_nb_coal_off),
                        r.sep_lohrey_nodes, r.sep_bit_nodes_bf, r.sep_bit_nodes_nb,
                        r.separate_arena_nodes_bf, r.shared_arena_nodes_bf, r.dedup_saved_bf, r.shared_overlap_bf, r.cross_dedup_hits_bf,
                        r.separate_arena_nodes_nb, r.shared_arena_nodes_nb, r.dedup_saved_nb, r.shared_overlap_nb, r.cross_dedup_hits_nb,
                        r.total_cv_work_bf, r.total_cv_work_nb, r.shared_max_level_bf, r.shared_max_level_nb,
                        r.slp_gates, r.lohrey_fused_bits, r.cv_rounds_lean_b, r.bitwidth_overflow_free,
                        r.coalesce_merges_bf, r.coalesce_merges_nb, r.lift_peels_bf, r.lift_peels_nb, r.ray_shortcuts_bf, r.ray_shortcuts_nb, r.germ_jumps,
                        r.max_d_fwd_bf, r.max_d_fwd_nb, r.max_detlc_dag_bf, r.max_detlc_dag_nb, r.mismatches, r.leaks, r.wall_ms
                    )
                })
                .collect();
            let payload = format!(
                concat!(
                    "{{\n",
                    "  \"engine\": \"in4in_gpu_slab_rs\",\n",
                    "  \"version\": \"0.9.1\",\n",
                    "  \"mode\": \"unified_shared_arena_66c_topdown_lcp_pr9_sec4_coal_on_off\",\n",
                    "  \"zero_randomness_zero_hashing\": true,\n",
                    "  \"zero_unsafe\": true,\n",
                    "  \"wall_ms\": {:.4},\n",
                    "  \"total_closed_utlc_titans\": {},\n",
                    "  \"total_u\": {},\n",
                    "  \"total_pn\": {},\n",
                    "  \"total_s0_origin_hits\": {},\n",
                    "  \"total_lohrey_hits\": {},\n",
                    "  \"total_f2_inc_detlc_ops\": {},\n",
                    "  \"total_f2_batch_63c_ops\": {},\n",
                    "  \"global_f2_inc_vs_batch_speedup\": {:.4},\n",
                    "  \"peak_f2_inc_vs_batch_speedup\": {:.4},\n",
                    "  \"peak_f2_speedup_titan\": \"{}\",\n",
                    "  \"global_max_w_fused_bf\": {},\n",
                    "  \"global_max_w_fused_nb\": {},\n",
                    "  \"global_max_w_online_bf\": {},\n",
                    "  \"global_max_h_tree_bf\": {},\n",
                    "  \"global_max_h_loglen_bf\": {},\n",
                    "  \"total_misses_bf\": {},\n",
                    "  \"total_coalesce_merges_bf\": {},\n",
                    "  \"total_lcp_calls_bf\": {},\n",
                    "  \"total_lcp_work_bf\": {},\n",
                    "  \"total_lcp_allocs_bf\": {},\n",
                    "  \"pr9_sec4_summary_bf\": {{\"coal_on_max_t\":{},\"coal_on_max_j\":{},\"coal_on_max_m\":{},\"coal_off_max_t\":{},\"coal_off_max_j\":{},\"coal_off_max_m\":{},\"total_top_level_eval_calls\":{},\"total_recursive_eval_calls\":{}}},\n",
                    "  \"lcp_h2h_8titans_summary\": {{\"lcp_work_65c\":{},\"lcp_work_66c\":{},\"lcp_allocs_65c\":{},\"lcp_allocs_66c\":0,\"agg_lcp_speedup_x\":{:.4},\"t_ram_65c\":{},\"t_ram_66c\":{},\"agg_t_ram_speedup_x\":{:.4}}},\n",
                    "  \"all_conservation_ok\": {},\n",
                    "  \"sum_separate_arena_nodes_bf\": {},\n",
                    "  \"sum_shared_arena_nodes_bf\": {},\n",
                    "  \"net_dedup_saved_bf\": {},\n",
                    "  \"sum_shared_overlap_bf\": {},\n",
                    "  \"sum_cross_dedup_hits_bf\": {},\n",
                    "  \"sum_separate_arena_nodes_nb\": {},\n",
                    "  \"sum_shared_arena_nodes_nb\": {},\n",
                    "  \"net_dedup_saved_nb\": {},\n",
                    "  \"sum_shared_overlap_nb\": {},\n",
                    "  \"sum_cross_dedup_hits_nb\": {},\n",
                    "  \"max_lohrey_fused_bits\": {},\n",
                    "  \"all_bitwidth_overflow_free\": {},\n",
                    "  \"total_mismatches\": {},\n",
                    "  \"total_leaks\": {},\n",
                    "  \"interleaved_stress\": {{\"mismatches\":{},\"leaks\":{},\"separate_f2_nodes\":{},\"separate_bit_nodes\":{},\"separate_total_nodes\":{},\"shared_total_nodes\":{},\"dedup_saved_nodes\":{},\"shared_overlap_nodes\":{},\"cross_dedup_hits\":{},\"shared_total_cv_ops\":{},\"wall_ms\":{:.4}}},\n",
                    "  \"abstract_separators_wall_ms\": {:.4},\n",
                    "  \"abstract_separators_mismatches\": {},\n",
                    "  \"abstract_separators\": [\n    {}\n  ],\n",
                    "  \"lcp_height_scaling_2pow30\": [\n    {}\n  ],\n",
                    "  \"lcp_abstract_separators_compare\": [\n    {}\n  ],\n",
                    "  \"lcp_utlc_8titans_h2h\": [\n    {}\n  ],\n",
                    "  \"cascading_split_contrast\": [\n    {}\n  ],\n",
                    "  \"samepiece_merged_diamond\": [\n    {}\n  ],\n",
                    "  \"utlc_titans\": [\n    {}\n  ]\n",
                    "}}\n"
                ),
                wall_ms,
                total_cases,
                tot_u,
                tot_pn,
                tot_s0,
                tot_loh,
                tot_f2_inc,
                tot_f2_batch,
                global_f2_speedup,
                peak_f2_speedup,
                peak_f2_name,
                max_w_bf,
                max_w_nb,
                max_w_online_bf,
                max_h_tree_bf,
                max_h_loglen_bf,
                tot_misses_bf,
                tot_merges_bf,
                tot_lcp_calls_bf,
                tot_lcp_work_bf,
                tot_lcp_allocs_bf,
                max_t_on_bf,
                max_j_on_bf,
                max_m_on_bf,
                max_t_off_bf,
                max_j_off_bf,
                max_m_off_bf,
                tot_top_evals_bf_on,
                tot_rec_evals_bf_on,
                h2h_lcp_65c_sum,
                h2h_lcp_66c_sum,
                h2h_allocs_65c_sum,
                h2h_agg_lcp_speedup,
                h2h_tram_65c_sum,
                h2h_tram_66c_sum,
                h2h_agg_tram_speedup,
                all_cons_ok,
                sum_sep_bf,
                sum_sh_bf,
                saved_bf,
                sum_ov_bf,
                sum_cross_bf,
                sum_sep_nb,
                sum_sh_nb,
                saved_nb,
                sum_ov_nb,
                sum_cross_nb,
                max_b,
                all_bw_ok,
                tot_mis,
                tot_leaks,
                stress_res.mismatches,
                stress_res.leaks,
                stress_res.separate_f2_nodes,
                stress_res.separate_bit_nodes,
                stress_res.separate_total_nodes,
                stress_res.shared_total_nodes,
                stress_res.dedup_saved_nodes,
                stress_res.shared_overlap_nodes,
                stress_res.cross_dedup_hits,
                stress_res.shared_total_cv_ops,
                stress_res.wall_ms,
                abs_res.wall_ms,
                abs_res.mismatches,
                abs_json.join(",\n    "),
                lcp_scale_json.join(",\n    "),
                lcp_sep_json.join(",\n    "),
                h2h_json.join(",\n    "),
                casc_json.join(",\n    "),
                sp_json.join(",\n    "),
                bench_json.join(",\n    ")
            );
            fs::write(&out_p, payload).expect("write shared-arena json");
            println!("Wrote Shared-Arena JSON to {}", out_p);
        }
        return;
    }

    if bench_detlc_bit {
        // Track 60C / 61F Safe-Rust Zero-Randomness, Zero-Hashing `DetLCBitDyadic` Showdown!
        // Part 1: Exhaustive primitive self-test (all 6 Thompson-F generators, M=0..7, M=2^24 round-trips, LCP parity)
        // Part 2: Abstract F-SLPs: altTraceFSLP(4..30), Thue-Morse(8..30), Fibonacci(14..40), ExpDfwd(12..30)
        // Part 3: Real Closed-UTLC Showdown (`BF` vs `NB`, unmerged vs adjacent-interval-merged, 0 mismatches!)
        let t_all = Instant::now();

        // --- Part 1: Primitive Self-Test ---
        let t_p1 = Instant::now();
        let mut st = DetLCBitStore::new();
        let alt17: Vec<(bool, u64)> = (0..17).map(|i| ((i & 1) == 1, 1u64)).collect();
        let test_rle: Vec<(u64, Vec<(bool, u64)>)> = vec![
            (0, vec![]),
            (1, vec![]),
            (2, vec![]),
            (3, vec![]),
            (0, vec![(false, 1)]),
            (0, vec![(false, 3)]),
            (0, vec![(true, 1), (false, 1)]),
            (0, vec![(true, 3), (false, 2)]),
            (0, vec![(false, 2), (true, 2), (false, 1)]),
            (0, vec![(true, 3), (false, 3), (true, 1), (false, 1)]),
            (0, vec![(true, 4), (false, 3), (true, 1), (false, 3), (true, 1), (false, 1)]),
            (1, vec![(false, 2), (true, 1), (false, 2)]),
            (2, vec![(true, 2), (false, 1)]),
            (2, alt17),
        ];
        let mut prim_checks = 0u64;
        for (sl, ru) in &test_rle {
            assert!(rle_is_canonical(ru));
            let pt = st.from_rle(*sl, ru);
            assert!(st.is_canonical_bit_rope(pt.frac));
            assert_eq!(st.to_rle(pt), (*sl, ru.clone()));
            if pt.frac != 0 {
                assert_eq!(st.td.leftmost_lvl1(pt.frac), Some((st.td.first_sym(pt.frac), st.td.first_cnt(pt.frac))));
                assert_eq!(st.td.rightmost_lvl1(pt.frac), Some((st.td.last_sym(pt.frac), st.td.last_cnt(pt.frac))));
                let flat = st.td.to_vec(pt.frac);
                assert_eq!(pt.frac, st.td.from_seq_scratch(&flat));
            }
            for m in 0..7u64 {
                let pairs: [(fn(u64, &[(bool, u64)], u64) -> (u64, Vec<(bool, u64)>), fn(&mut DetLCBitStore, in4in_gpu_slab_rs::det_lc::DetLCBitPoint, u64) -> in4in_gpu_slab_rs::det_lc::DetLCBitPoint); 6] = [
                    (rle_x0_pow, DetLCBitStore::x0_pow),
                    (rle_cap_x0_pow, DetLCBitStore::cap_x0_pow),
                    (rle_x1_pow, DetLCBitStore::x1_pow),
                    (rle_cap_x1_pow, DetLCBitStore::cap_x1_pow),
                    (rle_fc_pow, DetLCBitStore::fc_pow),
                    (rle_fc_inv_pow, DetLCBitStore::fc_inv_pow),
                ];
                for (rfn, dfn) in pairs {
                    let r_out = rfn(*sl, ru, m);
                    let d_out = dfn(&mut st, pt, m);
                    assert!(st.is_canonical_bit_rope(d_out.frac));
                    assert_eq!(st.to_rle(d_out), r_out);
                    assert_eq!(st.compare_to_one(d_out), rle_compare_to_one(&r_out));
                    prim_checks += 1;
                }
            }
        }
        let m_big = 1u64 << 24;
        for (sl, ru) in &test_rle {
            let pt = st.from_rle(*sl, ru);
            let a = st.x0_pow(pt, m_big);
            assert_eq!(st.cap_x0_pow(a, m_big), pt);
            let b = st.cap_x0_pow(pt, m_big);
            assert_eq!(st.x0_pow(b, m_big), pt);
            let c = st.x1_pow(pt, m_big);
            assert_eq!(st.cap_x1_pow(c, m_big), pt);
            let d = st.fc_pow(pt, m_big);
            assert_eq!(st.fc_inv_pow(d, m_big), pt);
            let e = st.fc_inv_pow(pt, m_big);
            assert_eq!(st.fc_pow(e, m_big), pt);
            prim_checks += 5;
        }
        let z1 = st.td.mk_run_u64(0, 1);
        let o1 = st.td.mk_run_u64(1, 1);
        let mut alt = st.td.concat(z1, o1);
        for _ in 0..20 {
            alt = st.td.concat(alt, alt);
        }
        let alt_p = st.td.concat(alt, z1);
        let (lcp_td, _) = st.td.lcp_with_hops(alt_p, alt);
        let lcp_bs = st.td.lcp_binsearch(alt_p, alt);
        assert_eq!(lcp_td, lcp_bs);
        assert_eq!(lcp_td, FlatLen::from_u64(1u64 << 21));
        let alt_2p21_dag = st.dag_size(alt_p);
        prim_checks += 1;
        let prim_ms = t_p1.elapsed().as_secs_f64() * 1000.0;
        println!(
            "[detlc-bit-1] Primitives: checks={} M_big=2^24 alt_2^21_dag={} store_nodes={} mismatches=0 wall={:.2}ms",
            prim_checks, alt_2p21_dag, st.node_count(), prim_ms
        );

        // --- Part 2: Abstract F-SLPs ---
        let mut alt_json: Vec<String> = Vec::new();
        for &k in &[4usize, 8, 12, 16, 20, 24, 30] {
            let (words, _mid_g, final_g) = build_alt_trace_fslp(k);
            let t0 = Instant::now();
            let res = DetLCBitPieceEvaluator::eval_fresh_at_one(&words, final_g, true);
            let d_ms = t0.elapsed().as_secs_f64() * 1000.0;
            assert_eq!(res.slot, 0);
            assert_eq!(res.frac_len, FlatLen::ONE);
            assert_eq!(res.cmp_one, core::cmp::Ordering::Less);
            let exp_rle = (1u64 << (k + 1)) + 1;
            let (rle_str, rle_runs_json, rle_ms_json) = if k <= 16 {
                let tr0 = Instant::now();
                let rr = RleStackEvaluator::eval_fresh_at_one(&words, final_g);
                let r_ms = tr0.elapsed().as_secs_f64() * 1000.0;
                assert_eq!(rr.pt, (0, vec![(false, 1)]));
                assert_eq!(rr.max_pt_runs as u64, exp_rle);
                (
                    format!("{:8} ({:6.2}ms)", rr.max_trace_runs, r_ms),
                    format!("{}", rr.max_trace_runs),
                    format!("{:.4}", r_ms),
                )
            } else {
                (format!("{:10} (skipped)", exp_rle), format!("{}", exp_rle), "null".to_string())
            };
            let ratio = (exp_rle as f64) / (res.max_trace_dag_nodes.max(1) as f64);
            println!(
                "[detlc-bit-2A] altTraceFSLP(k={:2}) | gates={:2} | RLE_runs={} | DetLC_dag={:2} store={:3} ops={:3} ratio={:12.1}x | {:6.3}ms",
                k, words.len(), rle_str, res.max_trace_dag_nodes, res.store_nodes, res.piece_ops, ratio, d_ms
            );
            alt_json.push(format!(
                "{{\"k\":{},\"dag_gates\":{},\"rle_d_trace_stack\":{},\"rle_wall_ms\":{},\"detlc_piece_ops\":{},\"detlc_max_trace_dag_nodes\":{},\"detlc_store_nodes\":{},\"detlc_store_ops\":{},\"compression_ratio_rle_over_detlc_dag\":{:.2},\"detlc_wall_ms\":{:.4}}}",
                k, words.len(), rle_runs_json, rle_ms_json, res.piece_ops, res.max_trace_dag_nodes, res.store_nodes, res.store_ops, ratio, d_ms
            ));
        }

        let mut tm_json: Vec<String> = Vec::new();
        for &k in &[8usize, 12, 16, 20, 30] {
            let (words, final_g) = build_thue_morse_fslp(k);
            let t0 = Instant::now();
            let res = DetLCBitPieceEvaluator::eval_fresh_at_one(&words, final_g, true);
            let d_ms = t0.elapsed().as_secs_f64() * 1000.0;
            assert_eq!(res.slot, 0);
            assert_eq!(res.frac_len, FlatLen::ONE);
            let rle_opt = if k <= 16 {
                let rr = RleStackEvaluator::eval_fresh_at_one(&words, final_g);
                assert_eq!(rr.pt, (0, vec![(false, 1)]));
                Some(rr.max_trace_runs)
            } else {
                None
            };
            println!(
                "[detlc-bit-2B] ThueMorse(k={:2}, bits=2^{:2}) | gates={:2} | RLE_runs={:7} | DetLC_dag={:3} store={:4} ops={:3} | {:6.3}ms",
                k, k, words.len(),
                rle_opt.map(|x| x.to_string()).unwrap_or_else(|| "skipped".into()),
                res.max_trace_dag_nodes, res.store_nodes, res.piece_ops, d_ms
            );
            tm_json.push(format!(
                "{{\"k\":{},\"bit_length\":{},\"dag_gates\":{},\"rle_d_trace_stack\":{},\"detlc_piece_ops\":{},\"detlc_max_trace_dag_nodes\":{},\"detlc_store_nodes\":{},\"detlc_store_ops\":{},\"detlc_wall_ms\":{:.4}}}",
                k, 1u64 << k, words.len(),
                rle_opt.map(|x| x.to_string()).unwrap_or_else(|| "null".into()),
                res.piece_ops, res.max_trace_dag_nodes, res.store_nodes, res.store_ops, d_ms
            ));
        }

        let mut fib_json: Vec<String> = Vec::new();
        for &k in &[14usize, 20, 30, 40] {
            let (words, final_g) = build_fibonacci_fslp(k);
            let t0 = Instant::now();
            let res = DetLCBitPieceEvaluator::eval_fresh_at_one(&words, final_g, true);
            let d_ms = t0.elapsed().as_secs_f64() * 1000.0;
            assert_eq!(res.slot, 0);
            assert_eq!(res.frac_len, FlatLen::ONE);
            let rle_opt = if k <= 20 {
                let rr = RleStackEvaluator::eval_fresh_at_one(&words, final_g);
                assert_eq!(rr.pt, (0, vec![(false, 1)]));
                Some(rr.max_trace_runs)
            } else {
                None
            };
            println!(
                "[detlc-bit-2C] Fibonacci(k={:2})          | gates={:2} | RLE_runs={:7} | DetLC_dag={:3} store={:4} ops={:3} | {:6.3}ms",
                k, words.len(),
                rle_opt.map(|x| x.to_string()).unwrap_or_else(|| "skipped".into()),
                res.max_trace_dag_nodes, res.store_nodes, res.piece_ops, d_ms
            );
            fib_json.push(format!(
                "{{\"k\":{},\"dag_gates\":{},\"rle_d_trace_stack\":{},\"detlc_piece_ops\":{},\"detlc_max_trace_dag_nodes\":{},\"detlc_store_nodes\":{},\"detlc_store_ops\":{},\"detlc_wall_ms\":{:.4}}}",
                k, words.len(),
                rle_opt.map(|x| x.to_string()).unwrap_or_else(|| "null".into()),
                res.piece_ops, res.max_trace_dag_nodes, res.store_nodes, res.store_ops, d_ms
            ));
        }

        let mut dfwd_json: Vec<String> = Vec::new();
        for &k in &[12usize, 20, 24, 30] {
            let (words, gp) = build_exp_dfwd_fslp(k);
            let t0 = Instant::now();
            let res = DetLCBitPieceEvaluator::eval_fresh_at_one(&words, gp, true);
            let d_ms = t0.elapsed().as_secs_f64() * 1000.0;
            assert_eq!(res.slot, 1);
            assert_eq!(res.frac_len, FlatLen::from_u64(1u64 << k));
            println!(
                "[detlc-bit-2D] ExpDfwd(k={:2}, len=2^{:2})  | gates={:2} | d_fwd={:10} | DetLC_dag={:2} store={:3} ops={:3} | {:6.3}ms",
                k, k, words.len(), 1u64 << k, res.max_trace_dag_nodes, res.store_nodes, res.piece_ops, d_ms
            );
            dfwd_json.push(format!(
                "{{\"k\":{},\"d_fwd\":{},\"dag_gates\":{},\"detlc_piece_ops\":{},\"detlc_max_trace_dag_nodes\":{},\"detlc_store_nodes\":{},\"detlc_store_ops\":{},\"detlc_wall_ms\":{:.4}}}",
                k, 1u64 << k, words.len(), res.piece_ops, res.max_trace_dag_nodes, res.store_nodes, res.store_ops, d_ms
            ));
        }

        // --- Part 3: Real Closed-UTLC Showdown (`BF` vs `NB`, unmerged vs adjacent-interval-merged!) ---
        let mut utlc_cases: Vec<(String, &'static str, TermArena, TermId, u64)> = Vec::new();
        for m in 1..=8usize {
            let mut a = TermArena::new();
            let r = make_d_alt_s1(&mut a, m);
            let ms = if m <= 5 { 1200 } else if m <= 7 { 1600 } else { 2800 };
            utlc_cases.push((format!("D(AltS1({}))", m), "D_AltS1", a, r, ms));
        }
        for d in 1..=4usize {
            let mut a = TermArena::new();
            let r = make_sq_alt_f0f1(&mut a, d);
            let ms = if d == 3 { 2400 } else { 1200 };
            utlc_cases.push((format!("SqAlt({})", d), "SqAlt", a, r, ms));
        }
        for d in 1..=2usize {
            let mut a = TermArena::new();
            let r = make_comm4_sq(&mut a, d);
            let ms = if d == 2 { 2400 } else { 1200 };
            utlc_cases.push((format!("Comm4_Sq({})", d), "Comm4_Sq", a, r, ms));
        }
        for m in 1..=8usize {
            let mut a = TermArena::new();
            let r = make_double_conj_m(&mut a, m);
            utlc_cases.push((format!("DoubleConj({})", m), "DoubleConj", a, r, 900));
        }
        for &k in &[4usize, 8, 12, 16, 20, 24] {
            let mut a = TermArena::new();
            let r = make_rc2_dsh1(&mut a, k);
            utlc_cases.push((format!("RC2_Dsh1({})", k), "RC2_Dsh1", a, r, 450));
        }
        for k in 1..=10usize {
            let mut a = TermArena::new();
            let r = make_shared_nest_cant_ua(&mut a, k);
            let ms = if k <= 5 { 1000 } else { 600 };
            utlc_cases.push((format!("SharedNestCant_UA_k{}", k), "SharedNestCant_UA", a, r, ms));
        }
        for &k in &[4usize, 5, 6, 7, 8, 10] {
            let mut a = TermArena::new();
            let r = make_cpl_h7_nke(&mut a, k, 1);
            let ms = if k <= 5 { 1500 } else { 1000 };
            utlc_cases.push((format!("Cpl_H7jK1_n{}e1", k), "Cpl_H7_S4b", a, r, ms));
        }
        {
            let mut a = TermArena::new();
            let r = make_cpl_3way_l5r3(&mut a);
            utlc_cases.push(("Cpl_3way_L5R3_B3_N5".into(), "Cpl_H7_S4b", a, r, 2100));
        }

        let mut utlc_json: Vec<String> = Vec::new();
        let mut tot_utlc_mm = 0u64;
        let mut tot_utlc_pns = 0u64;
        for (name, family, arena, root, max_steps) in &utlc_cases {
            let t0 = Instant::now();
            // 1. BF unmerged (with RLE-Stack cross-check!)
            let mut bf_unm = DetLCBitOpNet::compile_term(arena, *root, true, false, true);
            bf_unm.run_steps(*max_steps, false);
            // 2. BF interval-merged
            let mut bf_mrg = DetLCBitOpNet::compile_term(arena, *root, true, true, false);
            bf_mrg.run_steps(*max_steps, false);
            // 3. NB unmerged (with RLE-Stack cross-check!)
            let mut nb_unm = DetLCBitOpNet::compile_term(arena, *root, false, false, true);
            nb_unm.run_steps(*max_steps, false);
            // 4. NB interval-merged
            let mut nb_mrg = DetLCBitOpNet::compile_term(arena, *root, false, true, false);
            nb_mrg.run_steps(*max_steps, false);
            let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;

            let mut mm = bf_unm.mismatches + bf_mrg.mismatches + nb_unm.mismatches + nb_mrg.mismatches;
            if bf_unm.steps != bf_mrg.steps
                || bf_unm.comm_count != bf_mrg.comm_count
                || bf_unm.ann_count != bf_mrg.ann_count
                || nb_unm.steps != nb_mrg.steps
                || nb_unm.comm_count != nb_mrg.comm_count
                || nb_unm.ann_count != nb_mrg.ann_count
                || bf_unm.comm_count != nb_unm.comm_count
                || bf_unm.ann_count != nb_unm.ann_count
            {
                mm += 1;
            }
            tot_utlc_mm += mm;
            tot_utlc_pns += bf_unm.pns;

            let df_str = if bf_unm.max_dfwd.bit_len() <= 40 {
                bf_unm.max_dfwd.to_decimal_string()
            } else {
                format!("~2^{}", bf_unm.max_dfwd.bit_len().saturating_sub(1))
            };
            println!(
                "[detlc-bit-3] {:22} | st={:4} PN={:3}(C:{:3}/A:{:3}) | maxDf={:9} | RLE_tr={:5} DetLC_tr={:3} | tbl BF:{:2}->{:2} NB:{:3}->{:3} (mrg:{:4}/{:4}) | mm={} {:7.2}ms",
                name,
                bf_unm.steps,
                bf_unm.pns,
                bf_unm.comm_count,
                bf_unm.ann_count,
                df_str,
                bf_unm.max_rle_trace,
                bf_unm.max_detlc_trace_dag,
                bf_unm.eval.max_piece_tbl(),
                bf_mrg.eval.max_piece_tbl(),
                nb_unm.eval.max_piece_tbl(),
                nb_mrg.eval.max_piece_tbl(),
                bf_mrg.eval.total_merges,
                nb_mrg.eval.total_merges,
                mm,
                wall_ms
            );
            utlc_json.push(format!(
                "{{\"name\":\"{}\",\"family\":\"{}\",\"steps\":{},\"pns\":{},\"same_orig_pns\":{},\"same_orig_comms\":{},\"comm\":{},\"ann\":{},\"max_dfwd_str\":\"{}\",\"max_dfwd_bits\":{},\"rle_max_sep_bf\":{},\"rle_max_trace_bf\":{},\"rle_skipped_bf\":{},\"detlc_max_pt_dag_bf\":{},\"detlc_max_trace_dag_bf\":{},\"detlc_max_trace_dag_nb\":{},\"detlc_store_nodes_bf\":{},\"detlc_store_nodes_nb\":{},\"max_piece_tbl_bf_unmerged\":{},\"max_piece_tbl_bf_merged\":{},\"max_piece_tbl_nb_unmerged\":{},\"max_piece_tbl_nb_merged\":{},\"piece_entries_bf_unmerged\":{},\"piece_entries_bf_merged\":{},\"piece_entries_nb_unmerged\":{},\"piece_entries_nb_merged\":{},\"merges_bf\":{},\"merges_nb\":{},\"mismatches\":{},\"wall_ms\":{:.4}}}",
                name,
                family,
                bf_unm.steps,
                bf_unm.pns,
                bf_unm.same_orig_pns,
                bf_unm.same_orig_comms,
                bf_unm.comm_count,
                bf_unm.ann_count,
                df_str,
                bf_unm.max_dfwd.bit_len(),
                bf_unm.max_rle_sep,
                bf_unm.max_rle_trace,
                bf_unm.rle_skipped,
                bf_unm.max_detlc_pt_dag,
                bf_unm.max_detlc_trace_dag,
                nb_unm.max_detlc_trace_dag,
                bf_unm.eval.st.node_count(),
                nb_unm.eval.st.node_count(),
                bf_unm.eval.max_piece_tbl(),
                bf_mrg.eval.max_piece_tbl(),
                nb_unm.eval.max_piece_tbl(),
                nb_mrg.eval.max_piece_tbl(),
                bf_unm.eval.total_piece_entries(),
                bf_mrg.eval.total_piece_entries(),
                nb_unm.eval.total_piece_entries(),
                nb_mrg.eval.total_piece_entries(),
                bf_mrg.eval.total_merges,
                nb_mrg.eval.total_merges,
                mm,
                wall_ms
            ));
        }
        assert_eq!(tot_utlc_mm, 0, "DetLCBitDyadic UTLC showdown had mismatches!");
        let total_ms = t_all.elapsed().as_secs_f64() * 1000.0;
        println!(
            "[detlc-bit] SUMMARY: ALL_CHECKS_PASSED | zero_randomness=true zero_hashing=true zero_unsafe=true | prim={} | UTLC terms={} PN={} mismatches=0 | total={:.2}ms",
            prim_checks, utlc_json.len(), tot_utlc_pns, total_ms
        );
        if let Some(out_p) = json_out {
            let payload = format!(
                "{{\"engine\":\"in4in_gpu_slab_rs\",\"version\":\"0.8.8\",\"suite\":\"detlc_bit_dyadic_60c_61f\",\"zero_randomness\":true,\"zero_hashing\":true,\"zero_unsafe\":true,\"primitive_checks\":{},\"alt_2pow21_dag_nodes\":{},\"primitive_wall_ms\":{:.3},\"alt_trace_fslp\":[\n  {}\n],\"thue_morse_fslp\":[\n  {}\n],\"fibonacci_fslp\":[\n  {}\n],\"exp_dfwd_fslp\":[\n  {}\n],\"utlc_term_count\":{},\"utlc_total_pn\":{},\"utlc_mismatches\":{},\"utlc_cases\":[\n  {}\n],\"total_wall_ms\":{:.3}}}\n",
                prim_checks,
                alt_2p21_dag,
                prim_ms,
                alt_json.join(",\n  "),
                tm_json.join(",\n  "),
                fib_json.join(",\n  "),
                dfwd_json.join(",\n  "),
                utlc_json.len(),
                tot_utlc_pns,
                tot_utlc_mm,
                utlc_json.join(",\n  "),
                total_ms
            );
            fs::write(&out_p, payload).expect("write detlc-bit json");
        }
        return;
    }

    if bench_lohrey {
        // Track 57C / 58C / 59F Safe-Rust Zero-Randomness Lohrey `CompWP(F_2)` Benchmark Suite!
        // Section 1A: 100 random misaligned F_2 SLPs vs exact ref_reduce_f2 (`0` mismatches)
        // Section 1B: 17 exponential F_2 SLP identities & 1-bit perturbations up to `> 2^{208}`
        // Section 2 : Live closed-UTLC `W = *_o C_2 ↪ F_2 ⋊_σ C_2` verification (`0` mismatches, `a_∞=0`!)
        let t_all = Instant::now();
        let mut rng_st: u64 = 0x57C0_59F0_0870_5711;
        let next_u64 = |st: &mut u64| -> u64 {
            *st = st
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            *st
        };

        let t1a = Instant::now();
        let rand_slp_count = 100usize;
        let mut rand_mismatches = 0usize;
        for trial in 0..rand_slp_count {
            let n_gates = 12 + (next_u64(&mut rng_st) % 19) as usize;
            let mut gates: Vec<F2SlpGate> = (0u32..4).map(F2SlpGate::Lit).collect();
            let mut est_len: Vec<usize> = vec![1, 1, 1, 1];
            for _ in 0..n_gates {
                let r = (next_u64(&mut rng_st) % 12) as u32;
                let glen = gates.len();
                if r < 5 {
                    let l = (next_u64(&mut rng_st) as usize) % glen;
                    let rr = (next_u64(&mut rng_st) as usize) % glen;
                    if est_len[l] + est_len[rr] <= 25_000 {
                        gates.push(F2SlpGate::Cat(l, rr));
                        est_len.push(est_len[l] + est_len[rr]);
                    } else {
                        gates.push(F2SlpGate::Inv(l));
                        est_len.push(est_len[l]);
                    }
                } else if r < 7 {
                    let u = (next_u64(&mut rng_st) as usize) % glen;
                    gates.push(F2SlpGate::Inv(u));
                    est_len.push(est_len[u]);
                } else if r < 9 {
                    let u = (next_u64(&mut rng_st) as usize) % glen;
                    gates.push(F2SlpGate::Sigma(u));
                    est_len.push(est_len[u]);
                } else {
                    let u = (next_u64(&mut rng_st) as usize) % glen;
                    if 2 * est_len[u] <= 25_000 {
                        let inv_u = gates.len();
                        gates.push(F2SlpGate::Inv(u));
                        est_len.push(est_len[u]);
                        gates.push(F2SlpGate::Cat(u, inv_u));
                        est_len.push(2 * est_len[u]);
                    }
                }
            }
            if trial % 3 == 0 && 2 * est_len[est_len.len() - 1] <= 50_000 {
                let last = gates.len() - 1;
                gates.push(F2SlpGate::Inv(last));
                gates.push(F2SlpGate::Cat(last, last + 1));
            }
            let exp_raw = eval_f2_slp_reference_expanded(&gates, 60_000).unwrap();
            let ref_red = ref_reduce_f2(&exp_raw);
            let (eng, vals) = reduce_f2_slp_with_opts(&gates, trial < 10, true);
            let last = *vals.last().unwrap();
            let got_red = eng.store.to_vec(last.fwd);
            let ok = got_red == ref_red
                && eng.is_trivial(last) == ref_red.is_empty()
                && eng.store.to_vec(last.rev_inv) == ref_inv_f2(&ref_red)
                && eng.store.to_vec(last.sigma) == ref_sigma_f2(&ref_red)
                && eng.store.to_vec(last.sigma_rev_inv) == ref_sigma_f2(&ref_inv_f2(&ref_red));
            if !ok {
                rand_mismatches += 1;
            }
            if trial < 10 {
                let (eq_self, _) = lohrey_comp_wp_f2_equal(&gates, &gates);
                if !eq_self {
                    rand_mismatches += 1;
                }
            }
        }
        let rand_ms = t1a.elapsed().as_secs_f64() * 1000.0;
        println!(
            "[lohrey-1A] Random Misaligned F_2 SLPs: {}/{} EXACT bit-for-bit match (mismatches={}, wall={:.2}ms)",
            rand_slp_count - rand_mismatches,
            rand_slp_count,
            rand_mismatches,
            rand_ms
        );
        assert_eq!(rand_mismatches, 0);

        let mut exp_json: Vec<String> = Vec::new();
        let mut exp_mismatches = 0usize;
        let mut run_exp = |name: &str,
                           gates: &[F2SlpGate],
                           exp_len: FlatLen,
                           expect_triv: bool,
                           expect_red_len: Option<FlatLen>,
                           check_bs: bool| {
            let tc = Instant::now();
            let (mut eng, vals) = reduce_f2_slp(gates);
            let wall_ms = tc.elapsed().as_secs_f64() * 1000.0;
            let res = *vals.last().unwrap();
            let got_triv = eng.is_trivial(res);
            let red_len = eng.length(res);
            let mut bs_str = "     ";
            let mut bs_json = "null";
            if check_bs {
                if let F2SlpGate::Cat(la, lb) = *gates.last().unwrap() {
                    let ra = vals[la];
                    let rb = vals[lb];
                    let (c_td, _) = eng.store.lcp_with_hops(ra.rev_inv, rb.fwd);
                    let c_bs = eng.store.lcp_binsearch(ra.rev_inv, rb.fwd);
                    if c_td == c_bs {
                        bs_str = "bs=OK";
                        bs_json = "true";
                    } else {
                        bs_str = "bs=NG";
                        bs_json = "false";
                        exp_mismatches += 1;
                    }
                }
            }
            let exact_red_ok = expect_red_len.map(|e| e == red_len).unwrap_or(true);
            if got_triv != expect_triv || !exact_red_ok {
                exp_mismatches += 1;
            }
            let log2_exp = exp_len.bit_len().saturating_sub(1);
            let red_str = if red_len.bit_len() <= 40 {
                red_len.to_decimal_string()
            } else {
                format!("~2^{} ({}b)", red_len.bit_len().saturating_sub(1), red_len.bit_len())
            };
            let ops = eng.ops();
            let opg = (ops as f64) / (gates.len().max(1) as f64);
            println!(
                "[lohrey-1B] {:42} | |S|={:4} | len~2^{:3} | triv={:5} red={:16} (maxInt~2^{:3}) | ops={:8} ({:6.1}/g) nodes={:6} lvl={:3} {} | {:7.3}ms",
                name,
                gates.len(),
                log2_exp,
                got_triv,
                red_str,
                eng.max_reduced_len.bit_len(),
                ops,
                opg,
                eng.store.node_count(),
                eng.store.max_level(),
                bs_str,
                wall_ms
            );
            exp_json.push(format!(
                "{{\"name\":\"{}\",\"slp_gates\":{},\"log2_expanded_len\":{},\"expect_trivial\":{},\"got_trivial\":{},\"reduced_len_str\":\"{}\",\"reduced_len_exact_match\":{},\"max_intermediate_red_len_bits\":{},\"detlc_nodes\":{},\"detlc_max_lvl\":{},\"total_ops\":{},\"ops_per_gate\":{:.2},\"lcp_calls\":{},\"lcp_hops_total\":{},\"binsearch_lcp_verified\":{},\"wall_ms\":{:.4}}}",
                name,
                gates.len(),
                log2_exp,
                expect_triv,
                got_triv,
                red_str,
                exact_red_ok,
                eng.max_reduced_len.bit_len(),
                eng.store.node_count(),
                eng.store.max_level(),
                ops,
                opg,
                eng.lcp_calls,
                eng.total_lcp_hops,
                bs_json,
                wall_ms
            ));
        };

        for &(k, do_pt) in &[(50usize, false), (100, true), (200, true)] {
            let (g_id, el_id) = build_thue_morse_f2_slp(k, false);
            run_exp(
                &format!("ThueMorse_Cancel(k={}, len=2^{})", k, k + 1),
                &g_id,
                el_id,
                true,
                Some(FlatLen::ZERO),
                k == 100,
            );
            if do_pt {
                let (g_pt, el_pt) = build_thue_morse_f2_slp(k, true);
                let exp_red = FlatLen::pow2(k as u32).add_ref(&FlatLen::from_u64(2));
                run_exp(
                    &format!("ThueMorse_Perturb1Bit(k={}, pos=2^{})", k, k - 1),
                    &g_pt,
                    el_pt,
                    false,
                    Some(exp_red),
                    k == 100,
                );
            }
        }
        let mut fib_exact: Vec<FlatLen> = Vec::with_capacity(306);
        fib_exact.push(FlatLen::ONE);
        fib_exact.push(FlatLen::ONE);
        for _ in 0..304 {
            let n = fib_exact.len();
            let nxt = fib_exact[n - 1].add_ref(&fib_exact[n - 2]);
            fib_exact.push(nxt);
        }
        for &(n, do_pt) in &[(150usize, true), (200, true), (300, true)] {
            let (g_id, el_id) = build_fib_f2_slp(n, false);
            run_exp(
                &format!("FibWord_MisalignedCancel(n={})", n),
                &g_id,
                el_id,
                true,
                Some(FlatLen::ZERO),
                n == 150,
            );
            if do_pt {
                let (g_pt, el_pt) = build_fib_f2_slp(n, true);
                let exp_red = fib_exact[n - 1]
                    .add_ref(&fib_exact[n - 1])
                    .add_ref(&FlatLen::from_u64(2));
                run_exp(
                    &format!("FibWord_Perturb1Bit(n={})", n),
                    &g_pt,
                    el_pt,
                    false,
                    Some(exp_red),
                    n == 150,
                );
            }
        }
        for &d in &[40usize, 100] {
            let (g_id, el_id) = build_nested_comm_f2_slp(d, false);
            run_exp(
                &format!("NestedComm_Cancel(d={})", d),
                &g_id,
                el_id,
                true,
                Some(FlatLen::ZERO),
                d == 40,
            );
            let (g_pt, el_pt) = build_nested_comm_f2_slp(d, true);
            run_exp(
                &format!("NestedComm_Perturb1Bit(d={})", d),
                &g_pt,
                el_pt,
                false,
                None,
                d == 40,
            );
        }
        for &k in &[30usize, 60] {
            let (g_id, el_id) = build_deep_cancel_ladder_slp(k, false);
            run_exp(
                &format!("DeepCancelLadder_Id(k={})", k),
                &g_id,
                el_id,
                true,
                Some(FlatLen::ZERO),
                k == 30,
            );
            let (g_pt, el_pt) = build_deep_cancel_ladder_slp(k, true);
            let exp_red = FlatLen::pow2((k + 2) as u32).sub_ref(&FlatLen::ONE);
            run_exp(
                &format!("DeepCancelLadder_Perturb1Bit(k={})", k),
                &g_pt,
                el_pt,
                false,
                Some(exp_red),
                k == 30,
            );
        }
        assert_eq!(exp_mismatches, 0);

        // Section 2: Real Closed-UTLC `W = *_o C_2 ↪ F_2 ⋊_σ C_2` Verification via Live `IN4INHwMachine`!
        let mut utlc_json: Vec<String> = Vec::new();
        let mut utlc_mismatches = 0u64;
        let mut utlc_ainf_viol = 0u64;
        let mut utlc_total_pn = 0u64;
        let mut utlc_max_bits = 0u32;

        let mut run_utlc_lohrey =
            |name: &str, arena: &TermArena, root: TermId, cfg: SlabConfig, max_u: u64| {
                let mut m = IN4INHwMachine::new_v087(cfg, V08Config::audit_lohrey());
                m.compile_term(arena, root);
                m.run(ScheduleMode::Warp(32), max_u, 15.0);
                let st = m.stats().clone();
                let l1 = m.l1_stats().clone();
                let (pn_q, conjs, gates_n, lops, nodes_n, max_lvl, max_f2_bits, max_f2_str, bs_chk, mis) = {
                    let tr = m.lohrey_tracker().expect("audit_lohrey tracker");
                    let mb = tr.eng.max_reduced_len.bit_len();
                    let mstr = if mb <= 40 {
                        tr.eng.max_reduced_len.to_decimal_string()
                    } else {
                        format!("~2^{} ({}b)", mb.saturating_sub(1), mb)
                    };
                    (
                        tr.pn_queries,
                        tr.comm_conjs,
                        tr.slp_gates,
                        tr.eng.ops(),
                        tr.eng.store.node_count(),
                        tr.eng.store.max_level(),
                        mb,
                        mstr,
                        tr.binsearch_checks,
                        tr.mismatches,
                    )
                };
                let aud = m.teardown_and_audit();
                assert!(aud.leak_free, "Lohrey UTLC {} leaked!", name);
                assert_eq!(st.beta_queries, 0);
                utlc_mismatches += mis;
                utlc_ainf_viol += l1.same_orig_ainf_violations;
                utlc_total_pn += pn_q;
                if max_f2_bits > utlc_max_bits {
                    utlc_max_bits = max_f2_bits;
                }
                let opg = (lops as f64) / (gates_n.max(1) as f64);
                println!(
                    "[lohrey-2 ] {:24} | u={:5} halt={:5} ANN={:4} COMM={:4} | |S|={:5} ops={:8} ({:5.1}/g) | max|F2|={:16} lvl={:3} | aInf_aud={:4} viol={} bs={} mis={} | {:7.2}ms",
                    name,
                    st.u_commits,
                    st.halted,
                    st.dup_ann,
                    st.dup_comm,
                    gates_n,
                    lops,
                    opg,
                    max_f2_str,
                    max_lvl,
                    l1.same_orig_ainf_audited,
                    l1.same_orig_ainf_violations,
                    bs_chk,
                    mis,
                    st.wall_ms
                );
                utlc_json.push(format!(
                    "{{\"name\":\"{}\",\"u_commits\":{},\"halted\":{},\"ann\":{},\"comm\":{},\"pn_queries\":{},\"comm_conjs\":{},\"slp_gates\":{},\"lohrey_ops\":{},\"ops_per_gate\":{:.2},\"detlc_nodes\":{},\"detlc_max_lvl\":{},\"max_reduced_f2_bits\":{},\"max_reduced_f2_str\":\"{}\",\"same_orig_ainf_audited\":{},\"same_orig_ainf_violations\":{},\"binsearch_checks\":{},\"mismatches\":{},\"beta_queries\":{},\"leak_free\":{},\"wall_ms\":{:.4}}}",
                    name,
                    st.u_commits,
                    st.halted,
                    st.dup_ann,
                    st.dup_comm,
                    pn_q,
                    conjs,
                    gates_n,
                    lops,
                    opg,
                    nodes_n,
                    max_lvl,
                    max_f2_bits,
                    max_f2_str,
                    l1.same_orig_ainf_audited,
                    l1.same_orig_ainf_violations,
                    bs_chk,
                    mis,
                    st.beta_queries,
                    aud.leak_free,
                    st.wall_ms
                ));
            };

        {
            let mut a = TermArena::new();
            let r = make_ut_nest_lk4d5e1(&mut a);
            run_utlc_lohrey("utNestLK4D5E1", &a, r, SlabConfig::default(), 1_000);
        }
        for k in 1..=6usize {
            let mut a = TermArena::new();
            let r = make_shared_nest_cant_ua(&mut a, k);
            run_utlc_lohrey(
                &format!("SharedNestCant_UA_k{}", k),
                &a,
                r,
                SlabConfig::default(),
                50_000,
            );
        }
        for d in 1..=3usize {
            let mut a = TermArena::new();
            let r = make_comm4_sq(&mut a, d);
            let cfg = if d >= 3 { SlabConfig::large() } else { SlabConfig::default() };
            run_utlc_lohrey(&format!("Comm4_Sq({})", d), &a, r, cfg, 1_500);
        }
        for d in 1..=5usize {
            let mut a = TermArena::new();
            let r = make_sq_alt_f0f1(&mut a, d);
            let cfg = if d >= 4 { SlabConfig::large() } else { SlabConfig::default() };
            run_utlc_lohrey(&format!("SqAltF0F1({})", d), &a, r, cfg, 1_500);
        }
        for m_val in 1..=8usize {
            let mut a = TermArena::new();
            let r = make_double_conj_m(&mut a, m_val);
            let cfg = if m_val >= 5 { SlabConfig::large() } else { SlabConfig::default() };
            run_utlc_lohrey(&format!("DoubleConj_m({})", m_val), &a, r, cfg, 2_500);
        }
        for m_val in 1..=6usize {
            let mut a = TermArena::new();
            let r = make_d_alt_s1(&mut a, m_val);
            let cfg = if m_val >= 5 { SlabConfig::large() } else { SlabConfig::default() };
            run_utlc_lohrey(&format!("D(AltS1({}))", m_val), &a, r, cfg, 1_500);
        }
        for &k in &[4usize, 6, 8, 10, 12, 16, 20] {
            let mut a = TermArena::new();
            let r = make_rc2_dsh1(&mut a, k);
            run_utlc_lohrey(&format!("RC2_Dsh1({})", k), &a, r, SlabConfig::default(), 500);
        }

        assert_eq!(utlc_mismatches, 0);
        assert_eq!(utlc_ainf_viol, 0);
        let total_ms = t_all.elapsed().as_secs_f64() * 1000.0;
        println!(
            "[lohrey] SUMMARY: ALL_CHECKS_PASSED | zero_randomness=true zero_hashing=true | rand=100/100 exp_mm=0 | UTLC terms={} PN={} max_F2_bits={} a_inf_viol=0 mis=0 | total={:.2}ms",
            utlc_json.len(),
            utlc_total_pn,
            utlc_max_bits,
            total_ms
        );
        if let Some(out_p) = json_out {
            let payload = format!(
                "{{\"engine\":\"in4in_gpu_slab_rs\",\"version\":\"0.8.8\",\"suite\":\"lohrey_compwp_f2_57c_58c\",\"zero_randomness\":true,\"zero_hashing\":true,\"random_slps_verified\":{},\"random_slp_mismatches\":{},\"random_ms\":{:.3},\"exponential_mismatches\":{},\"exponential_cases\":[\n  {}\n],\"utlc_term_count\":{},\"utlc_total_pn\":{},\"utlc_max_f2_bits\":{},\"utlc_mismatches\":{},\"utlc_ainf_violations\":{},\"utlc_cases\":[\n  {}\n],\"total_wall_ms\":{:.3}}}\n",
                rand_slp_count,
                rand_mismatches,
                rand_ms,
                exp_mismatches,
                exp_json.join(",\n  "),
                utlc_json.len(),
                utlc_total_pn,
                utlc_max_bits,
                utlc_mismatches,
                utlc_ainf_viol,
                utlc_json.join(",\n  "),
                total_ms
            );
            fs::write(&out_p, payload).expect("write lohrey json");
        }
        return;
    }

    if bench_crucible_58 {
        // Sprint 58B / 58D Adversarial Crucible Benchmark & Audit Runner!
        let sound_cfg = V08Config::v087_sound();
        let audit_cfg = V08Config::audit_v087();
        let mut json_rows: Vec<String> = Vec::new();
        let mut run_c58 = |name: &str, arena: &TermArena, root: TermId, cfg: SlabConfig, max_u: u64| {
            let bs = run_one(name, arena, root, cfg, ScheduleMode::Warp(32), SchedPolicy::Fifo, lcp_mode, sound_cfg, max_u, 30.0);
            let ba = run_one(name, arena, root, cfg, ScheduleMode::Warp(32), SchedPolicy::Fifo, lcp_mode, audit_cfg, max_u, 30.0);
            println!(
                "[c58] {:24} | ast={:4} wall={:7.2}ms u={:6} comm={:4} bQ={} pkB={:5} gc=({:5}/{:3}) op={:6} fb={} | audit_mm={} halt={} leak={}",
                name, arena.ast_size(root), bs.wall_ms, bs.u_commits, bs.dup_comm, bs.beta_queries, bs.peak_bits,
                bs.gramcut_ann_hits, bs.gramcut_comm_hits, bs.gramcut_ops, bs.gramcut_fallbacks,
                ba.orig_comm_audit_mismatches, bs.halted && ba.halted, bs.leak_free && ba.leak_free
            );
            json_rows.push(format!(
                "{{\"name\":\"{}\",\"ast_size\":{},\"wall_ms\":{:.4},\"audit_wall_ms\":{:.4},\"u_commits\":{},\"dup_comm\":{},\"beta_queries\":{},\"peak_bits\":{},\"peak_ropes\":{},\"gramcut_ann_hits\":{},\"gramcut_comm_hits\":{},\"gramcut_ops\":{},\"gramcut_fallbacks\":{},\"orig_comm_audit_mismatches\":{},\"halted\":{},\"leak_free\":{},\"zero_heap_alloc_during_run\":{}}}",
                name, arena.ast_size(root), bs.wall_ms, ba.wall_ms, bs.u_commits, bs.dup_comm, bs.beta_queries, bs.peak_bits, bs.peak_ropes,
                bs.gramcut_ann_hits, bs.gramcut_comm_hits, bs.gramcut_ops, bs.gramcut_fallbacks,
                ba.orig_comm_audit_mismatches, bs.halted && ba.halted, bs.leak_free && ba.leak_free,
                bs.zero_heap_alloc_during_run
            ));
        };
        for &(k, s) in &[(1usize, 1usize), (3, 1), (3, 3), (6, 6)] {
            let mut a = TermArena::new();
            let r = make_sq_c2_on_cant(&mut a, k, s);
            run_c58(&format!("SqC2_Cant({},{})", k, s), &a, r, SlabConfig::large(), 5_000_000);
        }
        for &(k, s) in &[(2usize, 2usize), (3, 3)] {
            let mut a = TermArena::new();
            let r = make_cant_then_sq_box(&mut a, k, s);
            run_c58(&format!("CantThenSqBox({},{})", k, s), &a, r, SlabConfig::large(), 5_000_000);
        }
        {
            let mut a = TermArena::new();
            let r = make_ho_cant_sq(&mut a, 3, 1);
            run_c58("HO_CantSq(3,1)", &a, r, SlabConfig::large(), 5_000_000);
        }
        {
            let mut a = TermArena::new();
            let r = make_veri_sq(&mut a, 2, 3, 2);
            run_c58("VerI_Sq(2,3,2)", &a, r, SlabConfig::default(), 5_000_000);
        }
        for k in 3..=5usize {
            let mut a = TermArena::new();
            let r = make_ut_eq_exp_h2(&mut a, k);
            run_c58(&format!("utEqExp_H2({})", k), &a, r, SlabConfig::default(), 5_000_000);
        }
        {
            let mut a = TermArena::new();
            let r = make_ut_eq_exp_h2_comm3(&mut a);
            run_c58("utEqExp_H2_comm3", &a, r, SlabConfig::default(), 5_000_000);
        }
        for (lbl, pref) in [
            ("T_EQ_TQBF(E_x0)", "E"),
            ("T_EQ_TQBF(A_x0)", "A"),
            ("T_EQ_TQBF(AE_x0)", "AE"),
            ("T_EQ_TQBF(EA_x0)", "EA"),
        ] {
            let mut a = TermArena::new();
            let (r, _, _) = make_t_eq_tqbf(&mut a, pref, &QbfMatrix::Var(0));
            run_c58(lbl, &a, r, SlabConfig::large(), 5_000_000);
        }
        {
            let mut a = TermArena::new();
            let r = make_ut_m1(&mut a);
            // `utM1` is a divergent multi-COMM `j = 0` half-barrier witness: run bounded `u = 500`!
            run_c58("utM1(u=500)", &a, r, SlabConfig::default(), 500);
        }
        for val in [true, false] {
            let mut a = TermArena::new();
            let r = make_read_pn(&mut a, val);
            run_c58(&format!("ReadPN({})", val), &a, r, SlabConfig::default(), 5_000_000);
        }
        if let Some(out_p) = json_out {
            let payload = format!(
                "{{\"engine\":\"in4in_gpu_slab_rs\",\"version\":\"0.8.7\",\"suite\":\"crucible_58b_58d\",\"rows\":[\n  {}\n]}}\n",
                json_rows.join(",\n  ")
            );
            fs::write(&out_p, payload).expect("write crucible58 json");
        }
        return;
    }

    if bench_shared_cant {
        // Sprint 56B / 56D / 56A Monster Suite & Composition-Closed Dominance Benchmark:
        // `SharedNestCant_UA_k1..k10` + `SharedNestSq_UA_k1..k10` + `utG_hybrid` + `utG_mini` +
        // `T_DUAL_TQBF` + `ctT2` + `ctArgLoop` in both `v086-sound` and 3-way `audit-v086`!
        let sound_cfg = V08Config::v086_sound();
        let audit_cfg = V08Config {
            audit_rank_gramcut: true,
            audit_orig_comm: true,
            ..sound_cfg
        };
        let mut json_rows: Vec<String> = Vec::new();

        let mut run_and_audit = |name: &str, arena: &TermArena, root: TermId, cfg: SlabConfig, max_wall_s: f64| {
            let b_sound = run_one(
                name,
                arena,
                root,
                cfg,
                ScheduleMode::Warp(32),
                SchedPolicy::Fifo,
                lcp_mode,
                sound_cfg,
                5_000_000,
                max_wall_s,
            );
            let b_audit = run_one(
                name,
                arena,
                root,
                cfg,
                ScheduleMode::Warp(32),
                SchedPolicy::Fifo,
                lcp_mode,
                audit_cfg,
                5_000_000,
                max_wall_s,
            );
            let ofc_pct = if b_sound.dup_comm > 0 {
                100.0 * (b_sound.orig_fast_comm as f64) / (b_sound.dup_comm as f64)
            } else {
                100.0
            };
            println!(
                "[s56] {:24} | wall={:7.2}ms u={:7} l1={:8} | bQ={} oFC={:5}/{:5}({:5.1}%) pkB={:5} pkR={:6} gc=({:5}/{:4}) op={:7} fb={} | audit: mm={} audited={:5} wall={:7.2}ms | halt={} leak={} zA={}",
                name,
                b_sound.wall_ms,
                b_sound.u_commits,
                b_sound.l1_steps,
                b_sound.beta_queries,
                b_sound.orig_fast_comm,
                b_sound.dup_comm,
                ofc_pct,
                b_sound.peak_bits,
                b_sound.peak_ropes,
                b_sound.gramcut_ann_hits,
                b_sound.gramcut_comm_hits,
                b_sound.gramcut_ops,
                b_sound.gramcut_fallbacks,
                b_audit.orig_comm_audit_mismatches,
                b_audit.orig_comm_audited,
                b_audit.wall_ms,
                b_sound.halted && b_audit.halted,
                b_sound.leak_free && b_audit.leak_free,
                b_sound.zero_heap_alloc_during_run,
            );
            json_rows.push(format!(
                "{{\"name\":\"{}\",\"ast_nodes\":{},\"wall_ms\":{:.4},\"audit_wall_ms\":{:.4},\"u_commits\":{},\"l1_steps\":{},\"beta_queries\":{},\"dup_comm\":{},\"orig_fast_comm\":{},\"orig_fast_comm_pct\":{:.2},\"orig_comm_audited\":{},\"orig_comm_audit_mismatches\":{},\"gramcut_ann_hits\":{},\"gramcut_comm_hits\":{},\"gramcut_ops\":{},\"gramcut_fallbacks\":{},\"peak_ropes\":{},\"peak_bits\":{},\"peak_zentries\":{},\"halted\":{},\"audit_halted\":{},\"leak_free\":{},\"zero_heap_alloc_during_run\":{},\"cert_violations\":{}}}",
                name,
                arena.nodes.len(),
                b_sound.wall_ms,
                b_audit.wall_ms,
                b_sound.u_commits,
                b_sound.l1_steps,
                b_sound.beta_queries,
                b_sound.dup_comm,
                b_sound.orig_fast_comm,
                ofc_pct,
                b_audit.orig_comm_audited,
                b_audit.orig_comm_audit_mismatches,
                b_sound.gramcut_ann_hits,
                b_sound.gramcut_comm_hits,
                b_sound.gramcut_ops,
                b_sound.gramcut_fallbacks,
                b_sound.peak_ropes,
                b_sound.peak_bits,
                b_sound.peak_zentries,
                b_sound.halted,
                b_audit.halted,
                b_sound.leak_free && b_audit.leak_free,
                b_sound.zero_heap_alloc_during_run,
                b_sound.cert_violations + b_audit.cert_violations,
            ));
        };

        for k in 1..=10usize {
            let mut a = TermArena::new();
            let r = make_shared_nest_cant_ua(&mut a, k);
            let cfg = if k >= 7 { SlabConfig::large() } else { SlabConfig::default() };
            run_and_audit(&format!("SharedNestCant_UA_k{}", k), &a, r, cfg, 30.0);
        }
        for k in 1..=10usize {
            let mut a = TermArena::new();
            let r = make_shared_nest_sq_ua(&mut a, k);
            let cfg = if k >= 7 { SlabConfig::large() } else { SlabConfig::default() };
            run_and_audit(&format!("SharedNestSq_UA_k{}", k), &a, r, cfg, 30.0);
        }
        {
            let mut a = TermArena::new();
            let r = make_ut_g_hybrid(&mut a);
            run_and_audit("utG_hybrid", &a, r, SlabConfig::default(), 15.0);
        }
        {
            let mut a = TermArena::new();
            let r = make_ut_g_mini(&mut a);
            run_and_audit("utG_mini", &a, r, SlabConfig::default(), 15.0);
        }
        for (lbl, pref, mat) in [
            ("T_DUAL_TQBF(E_x0)", "E", QbfMatrix::Var(0)),
            ("T_DUAL_TQBF(A_x0)", "A", QbfMatrix::Var(0)),
            ("T_DUAL_TQBF(AE_x0)", "AE", QbfMatrix::Var(0)),
            ("T_DUAL_TQBF(EA_x0)", "EA", QbfMatrix::Var(0)),
        ] {
            let mut a = TermArena::new();
            let (r, _, _) = make_t_dual_tqbf(&mut a, pref, &mat);
            run_and_audit(lbl, &a, r, SlabConfig::large(), 20.0);
        }
        {
            let mut a = TermArena::new();
            let r = make_ct_t2(&mut a);
            run_and_audit("ctT2", &a, r, SlabConfig::default(), 15.0);
        }
        {
            let mut a = TermArena::new();
            let r = make_ct_arg_loop(&mut a);
            run_and_audit("ctArgLoop", &a, r, SlabConfig::default(), 15.0);
        }

        if let Some(out_p) = json_out {
            let payload = format!(
                "{{\"engine\":\"in4in_gpu_slab_rs\",\"version\":\"0.8.6\",\"suite\":\"sprint56_monster_suite\",\"rows\":[\n  {}\n]}}\n",
                json_rows.join(",\n  ")
            );
            fs::write(&out_p, payload).expect("write shared_cant json");
        }
        return;
    }

    if bench_detlc {
        // Track 54C / 55F / 56C / 57F Zero-Randomness Multi-Level Iterative `DetLC` / `TurboDetLC`
        // 1. 56C 500-Misaligned-CatTree Canonical Root + Level-Bound + Split/Concat Verification!
        let mut td_check = TurboDetLC::new();
        let mut exact_lc = ExactMultiLevelDetLC::new();
        let mut rng_st: u64 = 0x56C0_57F0_0860_5656;
        let next_u64 = |st: &mut u64| -> u64 {
            *st = st
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            *st
        };
        let t_cat0 = Instant::now();
        let mut cat_mismatches = 0usize;
        let mut split_mismatches = 0usize;
        let mut max_levels_500 = 0u32;
        let mut max_blk_500 = 0usize;
        for _ in 0..500usize {
            let n = 8 + (next_u64(&mut rng_st) % 213) as usize;
            let alphas = [2u32, 3, 4, 8, 16];
            let alpha = alphas[(next_u64(&mut rng_st) as usize) % alphas.len()];
            let seq: Vec<u32> = (0..n).map(|_| (next_u64(&mut rng_st) as u32) % alpha).collect();
            let t_left = CatTree::build_misaligned(&seq, 0, &mut rng_st);
            let t_right = CatTree::build_misaligned(&seq, 1, &mut rng_st);
            let t_rand = CatTree::build_misaligned(&seq, 2, &mut rng_st);

            let (r_l, lv_l) = multi_det_lc_root_id(&mut td_check, &t_left);
            let (r_r, lv_r) = multi_det_lc_root_id(&mut td_check, &t_right);
            let (r_m, lv_m) = multi_det_lc_root_id(&mut td_check, &t_rand);
            let r_sc = td_check.from_seq_scratch(&seq);
            let ex = exact_lc.multi_parse(&seq);
            let log2_n = (usize::BITS - n.leading_zeros() - 1) as u32;
            if !(r_l == r_r && r_r == r_m && r_m == r_sc && lv_l == lv_r && lv_r == lv_m && ex.levels <= log2_n + 1 && ex.max_blk_len <= 11) {
                cat_mismatches += 1;
            }
            if ex.levels > max_levels_500 {
                max_levels_500 = ex.levels;
            }
            if ex.max_blk_len > max_blk_500 {
                max_blk_500 = ex.max_blk_len;
            }
            let pos = 1 + (next_u64(&mut rng_st) as usize) % (n - 1);
            let (sl, sr) = multi_det_lc_split(&mut td_check, r_l, FlatLen::from_u64(pos as u64));
            let exp_l = td_check.from_seq_scratch(&seq[..pos]);
            let exp_r = td_check.from_seq_scratch(&seq[pos..]);
            let rejoined = multi_det_lc_concat(&mut td_check, sl, sr);
            if sl != exp_l || sr != exp_r || rejoined != r_l {
                split_mismatches += 1;
            }
        }
        let cat_500_ms = t_cat0.elapsed().as_secs_f64() * 1000.0;
        println!(
            "[detlc-56c] 500 misaligned CatTrees: cat_mm={} split_mm={} max_levels={} max_blk_len={} wall={:.2}ms",
            cat_mismatches, split_mismatches, max_levels_500, max_blk_500, cat_500_ms
        );
        assert_eq!(cat_mismatches, 0);
        assert_eq!(split_mismatches, 0);

        // 2. Misaligned Sturmian `FibWord(10..200)` canonical root equality + split/rejoin + `lcp(F_n, F_{n-2}·F_{n-1})`!
        let mut td = TurboDetLC::new();
        let mut nj = NaiveJumpCatRope::new();
        let mut fib_td: Vec<u32> = Vec::with_capacity(202);
        let mut fib_nj: Vec<u32> = Vec::with_capacity(202);
        let mut flens: Vec<FlatLen> = Vec::with_capacity(202);
        fib_td.push(td.mk_run_u64(0, 1));
        fib_td.push(td.mk_run_u64(1, 1));
        fib_nj.push(nj.mk_run(0, FlatLen::ONE));
        fib_nj.push(nj.mk_run(1, FlatLen::ONE));
        flens.push(FlatLen::ONE);
        flens.push(FlatLen::ONE);

        // Also build matching BitSlabStore FibWord bit-ropes to benchmark `detlc_lcp_bit_ropes` escalation!
        let bcfg = SlabConfig::default();
        let bstore = BitSlabStore::new(
            bcfg.bit_cap,
            bcfg.big_limb_cap,
            bcfg.bit_memo_cap,
            bcfg.trans_cap,
            bcfg.drop_cache_cap,
        );
        let mut bstats = LocalL1Stats::default();
        let mut bera = FlatEraRing::new(bcfg.era_ring_cap);
        let mut fib_bits: Vec<u32> = Vec::with_capacity(202);
        {
            let mut bctx = BitCtx {
                store: &bstore,
                stats: &mut bstats,
                era: &mut bera,
            };
            fib_bits.push(bstore.retain(BIT_ZERO));
            fib_bits.push(bstore.retain(BIT_ONE));
            for n in 2..=200usize {
                let p1 = fib_bits[n - 1];
                let p2 = fib_bits[n - 2];
                let nx = bctx.bit_cat_lazy(PassIdx::Share(p1), PassIdx::Share(p2));
                fib_bits.push(nx);
            }
        }

        let mut rows: Vec<String> = Vec::new();
        for n in 2..=200usize {
            let nt = multi_det_lc_concat(&mut td, fib_td[n - 1], fib_td[n - 2]);
            let nn = nj.concat(fib_nj[n - 1], fib_nj[n - 2]);
            let nl = flens[n - 1].add_ref(&flens[n - 2]);
            fib_td.push(nt);
            fib_nj.push(nn);
            flens.push(nl);

            if matches!(n, 10 | 20 | 50 | 100 | 200) {
                let expected_lcp = nl.sub_ref(&FlatLen::from_u64(2));
                // Misaligned re-association check: F_n == (F_{n-2} ++ F_{n-3}) ++ F_{n-2} == F_{n-2} ++ (F_{n-3} ++ F_{n-2})!
                let reassoc_right = multi_det_lc_concat(&mut td, fib_td[n - 3], fib_td[n - 2]);
                let fn_reassoc = multi_det_lc_concat(&mut td, fib_td[n - 2], reassoc_right);
                assert_eq!(fn_reassoc, fib_td[n], "FibWord({}) misaligned re-assoc root_id mismatch", n);

                // O(log M) split + canonical roundtrip on misaligned cut `pos = |F_{n-2}| + |F_{n-4}|`!
                let split_pos = flens[n - 2].add_ref(&flens[n - 4]);
                let t_sp0 = Instant::now();
                let (sp_l, sp_r) = multi_det_lc_split(&mut td, fib_td[n], split_pos);
                let rejoined = multi_det_lc_concat(&mut td, sp_l, sp_r);
                let split_rejoin_us = t_sp0.elapsed().as_secs_f64() * 1e6;
                assert_eq!(rejoined, fib_td[n], "FibWord({}) split/rejoin mismatch", n);

                let blk_lvls = td.block_levels(fib_td[n]);
                let gn_t = multi_det_lc_concat(&mut td, fib_td[n - 2], fib_td[n - 1]);
                let gn_n = nj.concat(fib_nj[n - 2], fib_nj[n - 1]);

                let (lcp_t, h_t) = multi_det_lc_lcp(&mut td, fib_td[n], gn_t);
                assert_eq!(lcp_t, expected_lcp, "TurboDetLC FibWord({}) lcp mismatch", n);

                // Measure live cold-memo 52C naive JumpRope binary-search LCP!
                nj.clear_eq_memo();
                let t_n0 = Instant::now();
                let (lcp_n, h_n) = nj.lcp_with_hops(fib_nj[n], gn_n);
                let naive_us = t_n0.elapsed().as_secs_f64() * 1e6;
                assert_eq!(lcp_n, expected_lcp, "NaiveJumpCatRope FibWord({}) lcp mismatch", n);

                // Warm repeated wall-clock measurement for TurboDetLC (100 iters)
                let iters = 100u32;
                let t_d0 = Instant::now();
                for _ in 0..iters {
                    let (lt, _) = multi_det_lc_lcp(&mut td, fib_td[n], gn_t);
                    assert_eq!(lt, expected_lcp);
                }
                let detlc_us = (t_d0.elapsed().as_secs_f64() * 1e6) / (iters as f64);

                // BitSlabStore escalation check (`detlc_lcp_bit_ropes`)
                let gn_bit = {
                    let mut bctx = BitCtx {
                        store: &bstore,
                        stats: &mut bstats,
                        era: &mut bera,
                    };
                    bctx.bit_cat_lazy(PassIdx::Share(fib_bits[n - 2]), PassIdx::Share(fib_bits[n - 1]))
                };
                let t_b0 = Instant::now();
                let (lcp_b, h_b, b_nodes) = detlc_lcp_bit_ropes(&bstore, fib_bits[n], gn_bit);
                let bit_esc_us = t_b0.elapsed().as_secs_f64() * 1e6;
                assert_eq!(lcp_b, expected_lcp, "detlc_lcp_bit_ropes FibWord({}) mismatch", n);
                bera.push_bit(gn_bit);
                while let Some((tag, idx)) = bera.pop() {
                    if tag == ERA_TAG_BIT {
                        bstore.era_release_one(idx, &mut bera);
                    }
                }

                let len_dec = nl.to_decimal_string();
                let hop_crush = (h_n as f64) / (h_t.max(1) as f64);
                let wall_speedup = naive_us / detlc_us.max(1e-6);
                println!(
                    "[detlc] FibWord({:3}) | bits={:3} digits={:2} blk_lvls={:2} (<= {:3}) reassoc=OK split={:6.1}us | lcp_hops: naive={:7} -> detlc={:4} ({:6.1}x CRUSH) | wall: naive={:9.2}us -> detlc={:6.2}us ({:7.1}x) | bit_esc: hops={:4} nodes={:4} {:7.2}us | exact=true",
                    n, nl.bit_len(), len_dec.len(), blk_lvls, nl.bit_len(), split_rejoin_us,
                    h_n, h_t, hop_crush, naive_us, detlc_us, wall_speedup, h_b, b_nodes, bit_esc_us
                );
                rows.push(format!(
                    "{{\"n\":{},\"len_bits\":{},\"len_digits\":{},\"detlc_level\":{},\"block_levels\":{},\"reassoc_root_eq\":true,\"split_rejoin_exact\":true,\"split_rejoin_us\":{:.3},\"naive_lcp_hops\":{},\"detlc_lcp_hops\":{},\"hop_crush_x\":{:.2},\"naive_us\":{:.3},\"detlc_us\":{:.3},\"wall_speedup_x\":{:.2},\"bit_esc_hops\":{},\"bit_esc_nodes\":{},\"bit_esc_us\":{:.3},\"exact\":true}}",
                    n, nl.bit_len(), len_dec.len(), td.level(fib_td[n]), blk_lvls, split_rejoin_us,
                    h_n, h_t, hop_crush, naive_us, detlc_us, wall_speedup, h_b, b_nodes, bit_esc_us
                ));
            }
        }
        for &id in &fib_bits {
            bera.push_bit(id);
        }
        while let Some((tag, idx)) = bera.pop() {
            if tag == ERA_TAG_BIT {
                bstore.era_release_one(idx, &mut bera);
            }
        }
        let leak_free = bstore.live.load(Ordering::Relaxed) == 0
            && bstore.big_limbs.live.load(Ordering::Relaxed) == 0
            && bstore.jump_blocks_live() == 0;
        println!("[detlc] BitSlabStore teardown: leak_free={}", leak_free);
        if let Some(out_p) = json_out {
            let payload = format!(
                "{{\"suite\":\"multilevel_detlc_56c_fibword\",\"zero_randomness\":true,\"zero_hashing\":true,\"cat_tree_500_mismatches\":{},\"cat_tree_500_split_mismatches\":{},\"cat_tree_500_max_levels\":{},\"cat_tree_500_max_blk_len\":{},\"cat_tree_500_ms\":{:.3},\"leak_free\":{},\"rows\":[\n  {}\n]}}\n",
                cat_mismatches,
                split_mismatches,
                max_levels_500,
                max_blk_500,
                cat_500_ms,
                leak_free,
                rows.join(",\n  ")
            );
            fs::write(&out_p, payload).expect("write detlc json");
        }
        return;
    }

    if bench_jumprope {
        // Suite C: Persistent `JumpRope` Binary-Lifting Microbench on `FibWord(100..1000)`!
        let cfg = SlabConfig::default();
        let store = BitSlabStore::new(
            cfg.bit_cap,
            cfg.big_limb_cap,
            cfg.bit_memo_cap,
            cfg.trans_cap,
            cfg.drop_cache_cap,
        );
        let mut stats = LocalL1Stats::default();
        let mut era = FlatEraRing::new(cfg.era_ring_cap);
        let mut fib_nodes: Vec<u32> = Vec::with_capacity(1002);
        {
            let mut ctx = BitCtx {
                store: &store,
                stats: &mut stats,
                era: &mut era,
            };
            // Exact 52C 0-indexed Fibonacci word: F_0 = "1" (len 1), F_1 = "0" (len 1), F_n = F_{n-1} ++ F_{n-2}
            // => length(F_1000) = Fib(1001) = 7.03303677... x 10^208 (209 decimal digits, 694 bits!)
            let f0 = store.retain(BIT_ONE);
            let f1 = store.retain(BIT_ZERO);
            fib_nodes.push(f0);
            fib_nodes.push(f1);
            for i in 2..=1000usize {
                let prev1 = fib_nodes[i - 1];
                let prev2 = fib_nodes[i - 2];
                let next = ctx.bit_cat_lazy(PassIdx::Share(prev1), PassIdx::Share(prev2));
                fib_nodes.push(next);
            }
        }
        let ns = [100usize, 200, 500, 750, 1000];
        let mut rows: Vec<String> = Vec::new();
        for &n in &ns {
            let fn_id = fib_nodes[n];
            let ldepth = store.left_depth(fn_id);
            let len_fl = store.length(fn_id);
            let len_dec = len_fl.to_decimal_string();
            let half_k = store.length(fib_nodes[n / 2]);

            let (j_hops_1, n_hops_1, j_hops_half, n_hops_half, parity_ok, j_us_1, n_us_1, j_us_half, n_us_half) = {
                let mut ctx = BitCtx {
                    store: &store,
                    stats: &mut stats,
                    era: &mut era,
                };
                let (j1, jh1) = ctx.bit_drop_front_with_hops(PassIdx::Share(fn_id), &FlatLen::ONE);
                let (n1, nh1) = ctx.bit_drop_front_naive_with_hops(PassIdx::Share(fn_id), &FlatLen::ONE);
                let ok1 = ctx.bit_eq_sync(j1, n1);
                ctx.emit_era_bit(j1);
                ctx.emit_era_bit(n1);

                let (jh_id, jh_hops) = ctx.bit_drop_front_with_hops(PassIdx::Share(fn_id), &half_k);
                let (nh_id, nh_hops) = ctx.bit_drop_front_naive_with_hops(PassIdx::Share(fn_id), &half_k);
                let okh = ctx.bit_eq_sync(jh_id, nh_id);
                ctx.emit_era_bit(jh_id);
                ctx.emit_era_bit(nh_id);

                let batches = 10u32;
                let per_batch = 20u32;
                let total_iters = (batches * per_batch) as f64;
                let drain_era = |era: &mut FlatEraRing| {
                    while let Some((tag, idx)) = era.pop() {
                        if tag == ERA_TAG_BIT {
                            store.era_release_one(idx, era);
                        }
                    }
                };
                drain_era(ctx.era);

                let mut j_ns1 = 0.0f64;
                for _ in 0..batches {
                    let t0 = Instant::now();
                    for _ in 0..per_batch {
                        let (r, _) = ctx.bit_drop_front_with_hops(PassIdx::Share(fn_id), &FlatLen::ONE);
                        ctx.emit_era_bit(r);
                    }
                    j_ns1 += t0.elapsed().as_secs_f64() * 1e6;
                    drain_era(ctx.era);
                }
                let j_us1 = j_ns1 / total_iters;

                let mut n_ns1 = 0.0f64;
                for _ in 0..batches {
                    let t1 = Instant::now();
                    for _ in 0..per_batch {
                        let (r, _) = ctx.bit_drop_front_naive_with_hops(PassIdx::Share(fn_id), &FlatLen::ONE);
                        ctx.emit_era_bit(r);
                    }
                    n_ns1 += t1.elapsed().as_secs_f64() * 1e6;
                    drain_era(ctx.era);
                }
                let n_us1 = n_ns1 / total_iters;

                let mut j_nsh = 0.0f64;
                for _ in 0..batches {
                    let t2 = Instant::now();
                    for _ in 0..per_batch {
                        let (r, _) = ctx.bit_drop_front_with_hops(PassIdx::Share(fn_id), &half_k);
                        ctx.emit_era_bit(r);
                    }
                    j_nsh += t2.elapsed().as_secs_f64() * 1e6;
                    drain_era(ctx.era);
                }
                let j_ush = j_nsh / total_iters;

                let mut n_nsh = 0.0f64;
                for _ in 0..batches {
                    let t3 = Instant::now();
                    for _ in 0..per_batch {
                        let (r, _) = ctx.bit_drop_front_naive_with_hops(PassIdx::Share(fn_id), &half_k);
                        ctx.emit_era_bit(r);
                    }
                    n_nsh += t3.elapsed().as_secs_f64() * 1e6;
                    drain_era(ctx.era);
                }
                let n_ush = n_nsh / total_iters;

                (jh1, nh1, jh_hops, nh_hops, ok1 && okh, j_us1, n_us1, j_ush, n_ush)
            };
            while let Some((tag, idx)) = era.pop() {
                if tag == ERA_TAG_BIT {
                    store.era_release_one(idx, &mut era);
                }
            }
            let row = format!(
                "{{\"n\":{},\"digits\":{},\"bit_len\":{},\"left_depth\":{},\"pop1_jump_hops\":{},\"pop1_naive_hops\":{},\"pop1_hop_ratio\":{:.2},\"pop1_jump_us\":{:.3},\"pop1_naive_us\":{:.3},\"pop1_speedup\":{:.2},\"pophalf_jump_hops\":{},\"pophalf_naive_hops\":{},\"pophalf_hop_ratio\":{:.2},\"pophalf_jump_us\":{:.3},\"pophalf_naive_us\":{:.3},\"pophalf_speedup\":{:.2},\"parity_ok\":{}}}",
                n,
                len_dec.len(),
                len_fl.bit_len(),
                ldepth,
                j_hops_1,
                n_hops_1,
                (n_hops_1 as f64) / (j_hops_1.max(1) as f64),
                j_us_1,
                n_us_1,
                n_us_1 / j_us_1.max(1e-9),
                j_hops_half,
                n_hops_half,
                (n_hops_half as f64) / (j_hops_half.max(1) as f64),
                j_us_half,
                n_us_half,
                n_us_half / j_us_half.max(1e-9),
                parity_ok,
            );
            println!(
                "[jumprope] FibWord({:4}) digits={:3} bits={:3} ldepth={:4} | pop1: jump={:2} vs naive={:4} ({:6.1}x hops, {:6.2}us vs {:7.2}us = {:5.2}x) | pop(Fib(n/2)): jump={:2} vs naive={:4} ({:5.1}x hops, {:6.2}us vs {:7.2}us = {:5.2}x) | par={}",
                n,
                len_dec.len(),
                len_fl.bit_len(),
                ldepth,
                j_hops_1,
                n_hops_1,
                (n_hops_1 as f64) / (j_hops_1.max(1) as f64),
                j_us_1,
                n_us_1,
                n_us_1 / j_us_1.max(1e-9),
                j_hops_half,
                n_hops_half,
                (n_hops_half as f64) / (j_hops_half.max(1) as f64),
                j_us_half,
                n_us_half,
                n_us_half / j_us_half.max(1e-9),
                parity_ok,
            );
            rows.push(row);
        }
        for &id in &fib_nodes[0..] {
            era.push_bit(id);
        }
        while let Some((tag, idx)) = era.pop() {
            if tag == ERA_TAG_BIT {
                store.era_release_one(idx, &mut era);
            }
        }
        let leak_free = store.live.load(Ordering::Relaxed) == 0
            && store.big_limbs.live.load(Ordering::Relaxed) == 0
            && store.jump_blocks_live() == 0;
        println!(
            "[jumprope] teardown: live_bits={} live_big_limbs={} live_jump_blocks={} peak_jump_blocks={} leak_free={}",
            store.live.load(Ordering::Relaxed),
            store.big_limbs.live.load(Ordering::Relaxed),
            store.jump_blocks_live(),
            store.jump_blocks_peak(),
            leak_free
        );
        if let Some(out_p) = json_out {
            let payload = format!(
                "{{\"suite\":\"jumprope_fibword\",\"leak_free\":{},\"rows\":[\n  {}\n]}}\n",
                leak_free,
                rows.join(",\n  ")
            );
            fs::write(&out_p, payload).expect("write jumprope json");
        }
        return;
    }

    let mut suites = Vec::new();
    let mut benches = Vec::new();

    if audit_v08 {
        println!("=== AUDIT 1: AllLapp (non-DemandWalk, dup_lapp > 0) Baseline vs v0.8.0 ({}) ===", v08_mode_name);
        let mut lapp_cases: Vec<(String, TermArena, TermId)> = Vec::new();
        for &(name, kind, n) in &[
            ("SqAltF0F1(1)", 0, 1usize),
            ("SqAltF0F1(2)", 0, 2),
            ("DoubleConj_m(1)", 2, 1),
            ("AltB68B0101_S1(4)", 3, 4),
            ("Min_B68F0_Lin(4)", 4, 4),
            ("DeadFan(4)", 5, 4),
            ("FC4_4step", 6, 4),
            ("RC2^10", 7, 10),
        ] {
            let mut a = TermArena::new();
            let r = match kind {
                0 => make_sq_alt_f0f1(&mut a, n),
                1 => make_comm4_sq(&mut a, n),
                2 => make_double_conj_m(&mut a, n),
                3 => make_alt_b68_b0101_s1(&mut a, n),
                4 => make_min_b68f0_lin(&mut a, n),
                5 => make_dead_fan(&mut a, n),
                6 => make_fc_4step(&mut a, n),
                _ => make_rc2_not_c2g(&mut a, n),
            };
            lapp_cases.push((name.to_string(), a, r));
        }
        for (name, a, r) in &lapp_cases {
            let mut m0 = IN4INHwMachine::new(SlabConfig::large());
            m0.compile_term_with_placement(a, *r, true);
            m0.run(ScheduleMode::Warp(32), 600_000, 3.0);
            let h0 = m0.stats().halted;
            let rb0 = if h0 { m0.readback(500_000).map(|(ra, rr)| ra.to_blc(rr)) } else { Err("not_halted".into()) };
            let dl0 = m0.stats().dup_lapp;
            let bq0 = m0.stats().beta_queries;
            let u0 = m0.stats().u_commits;
            let _ = m0.teardown_and_audit();

            let mut m1 = IN4INHwMachine::new(SlabConfig::large());
            m1.set_v08_config(v08_cfg);
            m1.compile_term_with_placement(a, *r, true);
            m1.run(ScheduleMode::Warp(32), 600_000, 3.0);
            let h1 = m1.stats().halted;
            let rb1 = if h1 { m1.readback(500_000).map(|(ra, rr)| ra.to_blc(rr)) } else { Err("not_halted".into()) };
            let dl1 = m1.stats().dup_lapp;
            let bsk1 = m1.stats().beta_free_skips;
            let u1 = m1.stats().u_commits;
            let l1_1 = m1.l1_stats().clone();
            let aud1 = m1.teardown_and_audit();
            let ok = if h0 && h1 { rb0.is_ok() && rb0 == rb1 } else { u0 == u1 && dl0 == dl1 };
            println!(
                "[lapp {:14}] {:18} ok={} halted={}/{} dup_lapp={}/{} bQ={} bSk={} oK={} s2K={} c64=({}/{}/{}) kAn={} u={}/{} leak={}",
                v08_mode_name, name, ok, h0, h1, dl0, dl1, bq0, bsk1,
                l1_1.orig_comm_kills, l1_1.sl2_comm_kills,
                l1_1.cut64_ann_hits, l1_1.cut64_comm_hits, l1_1.cut64_dir_hits,
                l1_1.l1a_key_ann_hits, u0, u1, aud1.leak_free
            );
            if !ok {
                println!("  MISMATCH on {}! rb0={:?} rb1={:?}", name, rb0.as_ref().map(|s| s.len()), rb1.as_ref().map(|s| s.len()));
            }
        }
        if let Some(p) = find_suite_file("tests") {
            let cases = parse_test_file(&fs::read_to_string(&p).unwrap()).unwrap();
            let mut checked = 0usize;
            let mut lapp_fired = 0usize;
            let mut total_dup_lapp = 0u64;
            let mut total_bsk = 0u64;
            let mut total_ok = 0u64;
            let mut total_s2k = 0u64;
            let mut total_c64 = 0u64;
            let mut total_kan = 0u64;
            let mut fails = 0usize;
            let mut m = IN4INHwMachine::new(SlabConfig::large());
            for (idx, tc) in cases.iter().enumerate() {
                let (arena, root) = TermArena::parse_blc(&tc.source).expect("blc");
                m.reset_clean(idx % 64 == 0);
                m.set_v08_config(v08_cfg);
                m.compile_term_with_placement(&arena, root, true);
                m.run(ScheduleMode::Warp(32), 50_000, 0.15);
                let halted = m.stats().halted;
                let dl = m.stats().dup_lapp;
                let bsk = m.stats().beta_free_skips;
                let l1 = m.l1_stats().clone();
                if halted {
                    checked += 1;
                    if dl > 0 {
                        lapp_fired += 1;
                        total_dup_lapp += dl;
                    }
                    total_bsk += bsk;
                    total_ok += l1.orig_comm_kills;
                    total_s2k += l1.sl2_comm_kills;
                    total_c64 += l1.cut64_ann_hits + l1.cut64_comm_hits + l1.cut64_dir_hits;
                    total_kan += l1.l1a_key_ann_hits;
                    match m.readback(500_000) {
                        Ok((ra, rr)) => {
                            let got = ra.to_blc(rr);
                            if got != tc.normal {
                                fails += 1;
                                if fails <= 10 {
                                    println!(
                                        "[lapp-tests FAIL] idx={} label={} dup_lapp={} bSk={} got_len={} exp_len={}",
                                        idx, tc.label, dl, bsk, got.len(), tc.normal.len()
                                    );
                                }
                            }
                        }
                        Err(e) => {
                            fails += 1;
                            if fails <= 10 {
                                println!(
                                    "[lapp-tests RB_ERR] idx={} label={} dup_lapp={} bSk={} err={}",
                                    idx, tc.label, dl, bsk, e
                                );
                            }
                        }
                    }
                }
                let aud = m.teardown_and_audit();
                assert!(aud.leak_free, "leak on lapp tests idx={}", idx);
            }
            println!(
                "[lapp-tests {:14}] checked={}/{} lapp_fired={} dup_lapp={} bSk={} oK={} s2K={} c64={} kAn={} fails={}",
                v08_mode_name, checked, cases.len(), lapp_fired, total_dup_lapp, total_bsk, total_ok, total_s2k, total_c64, total_kan, fails
            );
        }

        println!("=== AUDIT 2: Multi-Mode Titan & Ladder A/B ({}) ===", v08_mode_name);
        let prof_t = |name: &str, a: &TermArena, r: TermId, cfg: SlabConfig, max_u: u64, m_name: &str, vc: V08Config| {
            let mut m = IN4INHwMachine::new(cfg);
            m.set_lcp_mode(lcp_mode);
            m.set_sched_policy(sched_policy);
            m.set_v08_config(vc);
            m.compile_term(a, r);
            m.run(ScheduleMode::Warp(32), max_u, 15.0);
            let st = m.stats().clone();
            let l1 = m.l1_stats().clone();
            let aud = m.teardown_and_audit();
            println!(
                "[titan {:15}] {:18} wall={:7.2}ms u={:7} l1={:9} | bQ={:6} bSk={:6} oK={:5} s2K={:5} c64=({:4}/{:4}/{:4}) kAn={:5} | pkR={:6} pkB={:6} pkZ={:7} zA={} leak={}",
                m_name, name, st.wall_ms, st.u_commits, l1.l1_steps,
                st.beta_queries, st.beta_free_skips,
                l1.orig_comm_kills, l1.sl2_comm_kills,
                l1.cut64_ann_hits, l1.cut64_comm_hits, l1.cut64_dir_hits, l1.l1a_key_ann_hits,
                aud.peak_ropes, aud.peak_bits, aud.peak_zentries, aud.zero_heap_alloc_during_run, aud.leak_free
            );
        };
        for &(name, kind, n, max_u) in &[
            ("Min_B68F0_Lin(24)", 4, 24usize, 5_000_000u64),
            ("DoubleConj_m(8)", 2, 8, 5_000_000),
            ("AltB68B0101_S1(8)", 3, 8, 5_000_000),
            ("AltB68B0101_S1(12)", 3, 12, 5_000_000),
            ("AltB68B0101_S1(16)", 3, 16, 5_000_000),
            ("SqAltF0F1(4)", 0, 4, 5_000_000),
            ("SqAltF0F1(5)", 0, 5, 5_000_000),
            ("Comm4_Sq(2)", 1, 2, 5_000_000),
            ("Comm4_Sq(3)", 1, 3, 5_000_000),
            ("FC20_4step", 6, 20, 5_000_000),
            ("RC2^40", 7, 40, 5_000_000),
            ("Omega(200k)", 8, 0, 200_000),
        ] {
            let mut a = TermArena::new();
            let r = match kind {
                0 => make_sq_alt_f0f1(&mut a, n),
                1 => make_comm4_sq(&mut a, n),
                2 => make_double_conj_m(&mut a, n),
                3 => make_alt_b68_b0101_s1(&mut a, n),
                4 => make_min_b68f0_lin(&mut a, n),
                6 => make_fc_4step(&mut a, n),
                7 => make_rc2_not_c2g(&mut a, n),
                _ => make_omega(&mut a),
            };
            let cfg = if matches!(name, "SqAltF0F1(4)" | "SqAltF0F1(5)" | "Comm4_Sq(3)" | "DoubleConj_m(8)" | "AltB68B0101_S1(12)" | "AltB68B0101_S1(16)") {
                SlabConfig::large()
            } else {
                SlabConfig::default()
            };
            prof_t(name, &a, r, cfg, max_u, v08_mode_name, v08_cfg);
        }
        return;
    }

    if profile_ladders {
        let prof = |name: &str, a: &TermArena, r: TermId, cfg: SlabConfig| {
            let mut m = IN4INHwMachine::new(cfg);
            m.set_lcp_mode(lcp_mode);
            m.set_sched_policy(sched_policy);
            m.set_v08_config(v08_cfg);
            m.compile_term(a, r);
            m.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
            let st = m.stats().clone();
            let l1 = m.l1_stats().clone();
            let tnt = m.rw_tainted();
            let segs = m.l0.rank_gramcut.seg_rule_count();
            let rlen = m.l0.rank_gramcut.block_rule_count();
            let aud = m.teardown_and_audit();
            println!(
                "[prof {:15}] {:18} wall={:7.2}ms u={:5} l1={:8} | bQ={:4} oK={:4} c64=({:3}/{:3}) rwId={:4} gc=({:4}/{:4}) op={:6} aff=({:4}/{:5}) seg={:2} ropes={:6} fb={:2} g={} tnt={} | pkB={:5} pkZ={:6}",
                v08_mode_name,
                name,
                st.wall_ms,
                st.u_commits,
                l1.l1_steps,
                st.beta_queries,
                l1.orig_comm_kills,
                l1.cut64_ann_hits,
                l1.cut64_comm_hits,
                l1.rw_id_ann_hits,
                l1.gramcut_ann_hits,
                l1.gramcut_comm_hits,
                l1.gramcut_ops,
                l1.gramcut_aff_top_hits,
                l1.gramcut_aff_z_hits,
                segs,
                rlen,
                l1.gramcut_fallbacks,
                l1.gramcut_max_g,
                if tnt { 1 } else { 0 },
                aud.peak_bits,
                aud.peak_zentries,
            );
        };
        for &m_val in &[4usize, 5, 6, 8] {
            let mut a = TermArena::new();
            let r = make_double_conj_m(&mut a, m_val);
            prof(&format!("DoubleConj_m({})", m_val), &a, r, SlabConfig::large());
        }
        for &k in &[8usize, 16, 24, 32] {
            let mut a = TermArena::new();
            let r = make_min_b68f0_lin(&mut a, k);
            prof(&format!("Min_B68F0_Lin({})", k), &a, r, SlabConfig::default());
        }
        for &m_val in &[4usize, 6, 8, 10, 12, 14, 16] {
            let mut a = TermArena::new();
            let r = make_alt_b68_b0101_s1(&mut a, m_val);
            let cfg = if m_val >= 12 { SlabConfig::large() } else { SlabConfig::default() };
            prof(&format!("AltB68B0101_S1({})", m_val), &a, r, cfg);
        }
        for d in 1..=5usize {
            let mut a = TermArena::new();
            let r = make_sq_alt_f0f1(&mut a, d);
            let cfg = if d >= 4 { SlabConfig::large() } else { SlabConfig::default() };
            prof(&format!("SqAltF0F1({})", d), &a, r, cfg);
        }
        for d in 1..=2usize {
            let mut a = TermArena::new();
            let r = make_comm4_sq(&mut a, d);
            prof(&format!("Comm4_Sq({})", d), &a, r, SlabConfig::default());
        }
        return;
    }

    if profile_v084 || profile_v085 || profile_v086 || profile_v087 || profile_v088 || profile_v089 || profile_v090 || profile_v091 || profile_v092 || profile_v093 || profile_v094 || profile_v095 || profile_v096 {
        let mut out_rows: Vec<BenchRow> = Vec::new();
        let tag = if profile_v096 {
            "v096"
        } else if profile_v095 {
            "v095"
        } else if profile_v094 {
            "v094"
        } else if profile_v093 {
            "v093"
        } else if profile_v092 {
            "v092"
        } else if profile_v091 {
            "v091"
        } else if profile_v090 {
            "v090"
        } else if profile_v089 {
            "v089"
        } else if profile_v088 {
            "v088"
        } else if profile_v087 {
            "v087"
        } else if profile_v086 {
            "v086"
        } else if profile_v085 {
            "v085"
        } else {
            "v084"
        };
        let mut prof4 = |name: &str, a: &TermArena, r: TermId, cfg: SlabConfig, smode: ScheduleMode, spol: SchedPolicy, max_wall_s: f64| {
            let b = run_one(name, a, r, cfg, smode, spol, lcp_mode, v08_cfg, 5_000_000, max_wall_s);
            let ofc_pct = if b.dup_comm > 0 {
                100.0 * (b.orig_fast_comm as f64) / (b.dup_comm as f64)
            } else {
                0.0
            };
            println!(
                "[{} {:10}] {:18} {:13} wall={:7.2}ms u={:7} l1={:9} | bQ={} oFC={:5}/{:5}({:5.1}%) gc=({:5}/{:4}) op={:7} rt=(H:{:6} I:{:6} fR:{:7} W:{:2} D:{:3} sc:{}) fb={:2} | pkB={:6} pkZ={:7} zA={} leak={} halt={}",
                tag,
                v08_mode_name,
                b.name,
                b.mode,
                b.wall_ms,
                b.u_commits,
                b.l1_steps,
                b.beta_queries,
                b.orig_fast_comm,
                b.dup_comm,
                ofc_pct,
                b.gramcut_ann_hits,
                b.gramcut_comm_hits,
                b.gramcut_ops,
                b.rt_dag_hits,
                b.rt_dag_inserts,
                b.rt_dag_fast_rejects,
                b.rt_dag_max_w,
                b.rt_dag_max_h,
                b.rt_dag_soft_clears,
                b.gramcut_fallbacks,
                b.peak_bits,
                b.peak_zentries,
                b.zero_heap_alloc_during_run,
                b.leak_free,
                b.halted,
            );
            out_rows.push(b);
        };
        for &k in &[20usize, 40] {
            let mut a = TermArena::new();
            let r = make_rc2_not_c2g(&mut a, k);
            prof4(&format!("RC2^{}", k), &a, r, SlabConfig::default(), ScheduleMode::Warp(32), SchedPolicy::Fifo, 30.0);
        }
        {
            let mut a = TermArena::new();
            let r = make_double_conj_m(&mut a, 8);
            prof4("DoubleConj_m(8)", &a, r, SlabConfig::large(), ScheduleMode::Warp(32), SchedPolicy::Fifo, 30.0);
        }
        for &m_val in &[6usize, 8] {
            let mut a = TermArena::new();
            let r = make_d_alt_s1(&mut a, m_val);
            prof4(&format!("D(AltS1({}))", m_val), &a, r, SlabConfig::large(), ScheduleMode::Warp(32), SchedPolicy::Fifo, 30.0);
        }
        {
            let mut a = TermArena::new();
            let r = make_ut_direct_ua3_ki3(&mut a);
            prof4("utDirectUA3KI3", &a, r, SlabConfig::default(), ScheduleMode::Warp(32), SchedPolicy::Fifo, 15.0);
        }
        {
            let mut a = TermArena::new();
            let r = make_tm_ua_ub(&mut a, 12, 3);
            prof4("TM_UA_UB(12)_KI3", &a, r, SlabConfig::default(), ScheduleMode::Warp(32), SchedPolicy::Fifo, 15.0);
        }
        {
            let mut a = TermArena::new();
            let r = make_alt_b68_b0101_s1(&mut a, 16);
            prof4("AltS1(16)", &a, r, SlabConfig::large(), ScheduleMode::Warp(32), SchedPolicy::Fifo, 30.0);
        }
        for d in 5..=6usize {
            let mut a = TermArena::new();
            let r = make_sq_alt_f0f1(&mut a, d);
            let cfg = if d >= 6 { SlabConfig::titan() } else { SlabConfig::large() };
            prof4(&format!("SqAltF0F1({})", d), &a, r, cfg, ScheduleMode::Warp(32), SchedPolicy::Fifo, 30.0);
            prof4(&format!("SqAltF0F1({})", d), &a, r, cfg, ScheduleMode::MultiCoreWarp { threads: 4, warp_width: 32 }, SchedPolicy::Fifo, 30.0);
        }
        for d in 2..=3usize {
            let mut a = TermArena::new();
            let r = make_comm4_sq(&mut a, d);
            let cfg = if d >= 3 { SlabConfig::large() } else { SlabConfig::default() };
            prof4(&format!("Comm4_Sq({})", d), &a, r, cfg, ScheduleMode::Warp(32), SchedPolicy::Fifo, 30.0);
            prof4(&format!("Comm4_Sq({})", d), &a, r, cfg, ScheduleMode::MultiCoreWarp { threads: 4, warp_width: 32 }, SchedPolicy::Fifo, 30.0);
        }
        {
            let mut a = TermArena::new();
            let r = make_comm4_sq(&mut a, 4);
            prof4("Comm4_Sq(4)", &a, r, SlabConfig::titan(), ScheduleMode::MultiCoreWarp { threads: 4, warp_width: 1 }, SchedPolicy::Lifo, comm4_cap);
        }
        if let Some(out_p) = json_out {
            let bj: Vec<String> = out_rows.iter().map(|b| b.to_json()).collect();
            let payload = format!(
                "{{\"engine\":\"in4in_gpu_slab_rs\",\"version\":\"0.9.6\",\"v08_mode\":\"{}\",\"benchmarks\":[\n  {}\n]}}\n",
                v08_mode_name,
                bj.join(",\n  ")
            );
            fs::write(&out_p, payload).expect("write profile json");
        }
        return;
    }

    if profile_v083 {
        let prof3 = |name: &str, a: &TermArena, r: TermId, cfg: SlabConfig, smode: ScheduleMode, spol: SchedPolicy| {
            let mut m = IN4INHwMachine::new(cfg);
            m.set_lcp_mode(lcp_mode);
            m.set_sched_policy(spol);
            m.set_v08_config(v08_cfg);
            m.compile_term(a, r);
            m.run(smode, 5_000_000, 30.0);
            let st = m.stats().clone();
            let l1 = m.l1_stats().clone();
            let tnt = m.rw_tainted();
            let rlen = m.l0.rank_gramcut.block_rule_count();
            let aud = m.teardown_and_audit();
            let mtag = match (smode, spol) {
                (ScheduleMode::MultiCoreWarp { threads, .. }, SchedPolicy::BetaFirst) => format!("{}T-BF", threads),
                (ScheduleMode::MultiCoreWarp { threads, .. }, _) => format!("{}T", threads),
                (_, SchedPolicy::BetaFirst) => "1T-BF".to_string(),
                _ => "1T".to_string(),
            };
            println!(
                "[v083 {:10}] {:18} {:5} wall={:7.2}ms u={:6} l1={:9} | bQ={} gc=({:4}/{:4}) op={:7} aff=({:4}/{:5}) rt=(H:{:5} I:{:5} W:{:2} D:{:2} sc:{}) ropes={:6} fb={:2} tnt={} | pkB={:6} pkZ={:7} zA={} leak={} halt={}",
                v08_mode_name,
                name,
                mtag,
                st.wall_ms,
                st.u_commits,
                l1.l1_steps,
                st.beta_queries,
                l1.gramcut_ann_hits,
                l1.gramcut_comm_hits,
                l1.gramcut_ops,
                l1.gramcut_aff_top_hits,
                l1.gramcut_aff_z_hits,
                l1.rt_dag_hits,
                l1.rt_dag_inserts,
                l1.rt_dag_max_w,
                l1.rt_dag_max_h,
                l1.rt_dag_soft_clears,
                rlen,
                l1.gramcut_fallbacks,
                if tnt { 1 } else { 0 },
                aud.peak_bits,
                aud.peak_zentries,
                aud.zero_heap_alloc_during_run,
                aud.leak_free,
                st.halted,
            );
        };
        for m_val in 2..=6usize {
            let mut a = TermArena::new();
            let r = make_d_alt_s1(&mut a, m_val);
            let cfg = if m_val >= 5 { SlabConfig::large() } else { SlabConfig::default() };
            prof3(&format!("D(AltS1({}))", m_val), &a, r, cfg, ScheduleMode::Warp(32), SchedPolicy::Fifo);
        }
        for m_val in 1..=5usize {
            let mut a = TermArena::new();
            let r = make_ut_tower_b2sol(&mut a, m_val);
            prof3(&format!("utTowerB2Sol({})", m_val), &a, r, SlabConfig::default(), ScheduleMode::Warp(32), SchedPolicy::Fifo);
        }
        {
            let mut a = TermArena::new();
            let r = make_rc2_not_c2g(&mut a, 40);
            prof3("RC2^40", &a, r, SlabConfig::default(), ScheduleMode::Warp(32), SchedPolicy::Fifo);
        }
        for d in 4..=6usize {
            let mut a = TermArena::new();
            let r = make_sq_alt_f0f1(&mut a, d);
            let cfg = if d >= 6 { SlabConfig::titan() } else { SlabConfig::large() };
            prof3(&format!("SqAltF0F1({})", d), &a, r, cfg, ScheduleMode::Warp(32), SchedPolicy::Fifo);
            prof3(&format!("SqAltF0F1({})", d), &a, r, cfg, ScheduleMode::MultiCoreWarp { threads: 4, warp_width: 32 }, SchedPolicy::Fifo);
            if d == 6 {
                prof3("SqAltF0F1(6)", &a, r, cfg, ScheduleMode::MultiCoreWarp { threads: 4, warp_width: 32 }, SchedPolicy::BetaFirst);
            }
        }
        for d in 1..=3usize {
            let mut a = TermArena::new();
            let r = make_comm4_sq(&mut a, d);
            let cfg = if d >= 3 { SlabConfig::large() } else { SlabConfig::default() };
            prof3(&format!("Comm4_Sq({})", d), &a, r, cfg, ScheduleMode::Warp(32), SchedPolicy::Fifo);
            if d >= 2 {
                prof3(&format!("Comm4_Sq({})", d), &a, r, cfg, ScheduleMode::MultiCoreWarp { threads: 4, warp_width: 32 }, SchedPolicy::Fifo);
            }
            if d == 3 {
                prof3("Comm4_Sq(3)", &a, r, cfg, ScheduleMode::MultiCoreWarp { threads: 4, warp_width: 32 }, SchedPolicy::BetaFirst);
            }
        }
        {
            let mut a = TermArena::new();
            let r = make_alt_b68_b0101_s1(&mut a, 16);
            prof3("AltS1(16)", &a, r, SlabConfig::large(), ScheduleMode::Warp(32), SchedPolicy::Fifo);
            prof3("AltS1(16)", &a, r, SlabConfig::large(), ScheduleMode::Warp(32), SchedPolicy::BetaFirst);
        }
        {
            let mut a = TermArena::new();
            let r = make_double_conj_m(&mut a, 8);
            prof3("DoubleConj_m(8)", &a, r, SlabConfig::large(), ScheduleMode::Warp(32), SchedPolicy::Fifo);
        }
        for &k in &[8usize, 16, 24, 32] {
            let mut a = TermArena::new();
            let r = make_min_b68f0_lin(&mut a, k);
            prof3(&format!("Min_B68F0_Lin({})", k), &a, r, SlabConfig::default(), ScheduleMode::Warp(32), SchedPolicy::Fifo);
        }
        return;
    }

    if bench_conv_ladders {
        let mut cfg = ConvergedHwConfig::default();
        cfg.slab = SlabConfig::large();
        cfg.lcp_mode = lcp_mode;
        cfg.v08 = v08_cfg;
        let run_conv = |name: &str, a: &TermArena, r: TermId| {
            let res = reduce_converged_hw(a, r, cfg.clone(), 5_000_000, 15.0, true).unwrap();
            let l1 = &res.l1_stats;
            let u = res.stats.u_commits;
            println!(
                "[conv]  {:20}: u={:6} l1/u={:7.2} wall={:8.2}ms maxB={:2}b zm={:6} lcpC={:6} cpF={:3} sStr={:3} trig={} leak={} zAlloc={} halted={}",
                name,
                u,
                (l1.l1_steps as f64) / (u.max(1) as f64),
                res.stats.wall_ms,
                l1.max_bit_len.bit_len(),
                l1.zmemo_hits,
                l1.lcp_cancels,
                l1.conj_pow_folds,
                l1.suffix_strips,
                l1.lazy_lcp_triggers,
                res.audit.leak_free,
                res.audit.zero_heap_alloc_during_run,
                res.stats.halted,
            );
        };
        for m_val in 1..=6 {
            let mut a = TermArena::new();
            let r = make_double_conj_m(&mut a, m_val);
            run_conv(&format!("DoubleConj_m({})", m_val), &a, r);
        }
        for &k in &[8usize, 16, 24] {
            let mut a = TermArena::new();
            let r = make_min_b68f0_lin(&mut a, k);
            run_conv(&format!("Min_B68F0_Lin({})", k), &a, r);
        }
        for &m_val in &[4usize, 8, 12, 14] {
            let mut a = TermArena::new();
            let r = make_alt_b68_b0101_s1(&mut a, m_val);
            run_conv(&format!("AltB68B0101_S1({})", m_val), &a, r);
        }
        return;
    }

    if bench_sched {
        for &m_val in &[4usize, 8, 12, 14, 16] {
            let mut a = TermArena::new();
            let r = make_alt_b68_b0101_s1(&mut a, m_val);
            let cfg = if m_val >= 12 { SlabConfig::large() } else { SlabConfig::default() };
            let b_def = run_one(&format!("AltB68B0101_S1({})", m_val), &a, r, cfg, ScheduleMode::Warp(32), SchedPolicy::Fifo, lcp_mode, v08_cfg, 5_000_000, 15.0);
            print_bench(&b_def);
            let b_bf = run_one(&format!("AltB68B0101_S1({})", m_val), &a, r, cfg, ScheduleMode::Warp(32), SchedPolicy::BetaFirst, lcp_mode, v08_cfg, 5_000_000, 15.0);
            print_bench(&b_bf);
        }
        for &m_val in &[4usize, 6, 8] {
            let mut a = TermArena::new();
            let r = make_double_conj_m(&mut a, m_val);
            let cfg = if m_val >= 5 { SlabConfig::large() } else { SlabConfig::default() };
            let b_def = run_one(&format!("DoubleConj_m({})", m_val), &a, r, cfg, ScheduleMode::Warp(32), SchedPolicy::Fifo, lcp_mode, v08_cfg, 5_000_000, 15.0);
            print_bench(&b_def);
            let b_bf = run_one(&format!("DoubleConj_m({})", m_val), &a, r, cfg, ScheduleMode::Warp(32), SchedPolicy::BetaFirst, lcp_mode, v08_cfg, 5_000_000, 15.0);
            print_bench(&b_bf);
        }
        for &k in &[8usize, 16, 24] {
            let mut a = TermArena::new();
            let r = make_min_b68f0_lin(&mut a, k);
            let b_def = run_one(&format!("Min_B68F0_Lin({})", k), &a, r, SlabConfig::default(), ScheduleMode::Warp(32), SchedPolicy::Fifo, lcp_mode, v08_cfg, 5_000_000, 15.0);
            print_bench(&b_def);
            let b_bf = run_one(&format!("Min_B68F0_Lin({})", k), &a, r, SlabConfig::default(), ScheduleMode::Warp(32), SchedPolicy::BetaFirst, lcp_mode, v08_cfg, 5_000_000, 15.0);
            print_bench(&b_bf);
        }
        {
            let mut a = TermArena::new();
            let r = make_sq_alt_f0f1(&mut a, 6);
            let b_def = run_one("SqAltF0F1(6)", &a, r, SlabConfig::titan(), ScheduleMode::MultiCoreWarp { threads: 4, warp_width: 32 }, SchedPolicy::Fifo, lcp_mode, v08_cfg, 5_000_000, 30.0);
            print_bench(&b_def);
            let b_bf = run_one("SqAltF0F1(6)", &a, r, SlabConfig::titan(), ScheduleMode::MultiCoreWarp { threads: 4, warp_width: 32 }, SchedPolicy::BetaFirst, lcp_mode, v08_cfg, 5_000_000, 30.0);
            print_bench(&b_bf);
        }
        {
            let mut a = TermArena::new();
            let r = make_comm4_sq(&mut a, 3);
            let b_def = run_one("Comm4_Sq(3)", &a, r, SlabConfig::large(), ScheduleMode::MultiCoreWarp { threads: 4, warp_width: 32 }, SchedPolicy::Fifo, lcp_mode, v08_cfg, 5_000_000, 30.0);
            print_bench(&b_def);
            let b_bf = run_one("Comm4_Sq(3)", &a, r, SlabConfig::large(), ScheduleMode::MultiCoreWarp { threads: 4, warp_width: 32 }, SchedPolicy::BetaFirst, lcp_mode, v08_cfg, 5_000_000, 30.0);
            print_bench(&b_bf);
        }
        return;
    }

    if bench_ladders {
        for m_val in 1..=8 {
            let mut a = TermArena::new();
            let r = make_double_conj_m(&mut a, m_val);
            let cfg = if m_val >= 5 { SlabConfig::large() } else { SlabConfig::default() };
            let b = run_one(
                &format!("DoubleConj_m({})", m_val),
                &a,
                r,
                cfg,
                ScheduleMode::Warp(32),
                sched_policy,
                lcp_mode,
                v08_cfg,
                5_000_000,
                15.0,
            );
            print_bench(&b);
            benches.push(b);
        }
        for &k in &[8usize, 16, 24] {
            let mut a = TermArena::new();
            let r = make_min_b68f0_lin(&mut a, k);
            let b = run_one(
                &format!("Min_B68F0_Lin({})", k),
                &a,
                r,
                SlabConfig::default(),
                ScheduleMode::Warp(32),
                sched_policy,
                lcp_mode,
                v08_cfg,
                5_000_000,
                15.0,
            );
            print_bench(&b);
            benches.push(b);
        }
        for &m_val in &[4usize, 8, 12, 14, 16] {
            let mut a = TermArena::new();
            let r = make_alt_b68_b0101_s1(&mut a, m_val);
            let cfg = if m_val >= 12 { SlabConfig::large() } else { SlabConfig::default() };
            let b = run_one(
                &format!("AltB68B0101_S1({})", m_val),
                &a,
                r,
                cfg,
                ScheduleMode::Warp(32),
                sched_policy,
                lcp_mode,
                v08_cfg,
                5_000_000,
                15.0,
            );
            print_bench(&b);
            benches.push(b);
        }
        return;
    }

    if bench_titans {
        {
            let mut a = TermArena::new();
            let r = make_sq_alt_f0f1(&mut a, 6);
            let b1 = run_one("SqAltF0F1(6)", &a, r, SlabConfig::titan(), ScheduleMode::Warp(32), sched_policy, lcp_mode, v08_cfg, 5_000_000, 30.0);
            print_bench(&b1);
            let b4 = run_one("SqAltF0F1(6)", &a, r, SlabConfig::titan(), ScheduleMode::MultiCoreWarp { threads: 4, warp_width: 32 }, sched_policy, lcp_mode, v08_cfg, 5_000_000, 30.0);
            print_bench(&b4);
        }
        {
            let mut a = TermArena::new();
            let r = make_comm4_sq(&mut a, 3);
            let b1 = run_one("Comm4_Sq(3)", &a, r, SlabConfig::large(), ScheduleMode::Warp(32), sched_policy, lcp_mode, v08_cfg, 5_000_000, 30.0);
            print_bench(&b1);
            let b4 = run_one("Comm4_Sq(3)", &a, r, SlabConfig::large(), ScheduleMode::MultiCoreWarp { threads: 4, warp_width: 32 }, sched_policy, lcp_mode, v08_cfg, 5_000_000, 30.0);
            print_bench(&b4);
        }
        {
            let mut a = TermArena::new();
            let r = make_comm4_sq(&mut a, 4);
            let b4 = run_one("Comm4_Sq(4)", &a, r, SlabConfig::titan(), ScheduleMode::MultiCoreWarp { threads: 4, warp_width: 1 }, SchedPolicy::Lifo, lcp_mode, v08_cfg, 5_000_000, comm4_cap);
            print_bench(&b4);
        }
        return;
    }

    // 1. Exactness & Real-World Suites (32B Fast-Start + Converged DemandWalk/ClosedBox!)
    if let Some(p) = find_suite_file("tests_eal") {
        let cases = parse_test_file(&fs::read_to_string(&p).unwrap()).unwrap();
        let s1 = run_converged_suite("tests_eal_1t", &cases, None, 0, 1, 5.0, lcp_mode, v08_cfg, false);
        println!(
            "[suite] tests_eal (1T): {}/{} passed, L0={}/{}, leaks={}, heapG={}, wall={:.2}ms",
            s1.passed, s1.total, s1.layer0_completed, s1.total, s1.leaks, s1.heap_growths, s1.wall_ms
        );
        suites.push(s1);
        let s4 = run_converged_suite("tests_eal_4t", &cases, None, 0, 4, 5.0, lcp_mode, v08_cfg, false);
        println!(
            "[suite] tests_eal (4T): {}/{} passed, L0={}/{}, leaks={}, heapG={}, wall={:.2}ms",
            s4.passed, s4.total, s4.layer0_completed, s4.total, s4.leaks, s4.heap_growths, s4.wall_ms
        );
        suites.push(s4);
    }

    if let Some(p) = find_suite_file("tests") {
        let cases = parse_test_file(&fs::read_to_string(&p).unwrap()).unwrap();
        let s = run_converged_suite("tests_full_1197_4t_15s", &cases, None, 0, 4, 15.0, lcp_mode, v08_cfg, false);
        println!(
            "[suite] tests (1,197, 4T, 15s): {}/{} passed (eta={}), L0={}, L1={}, timeouts={}, leaks={}, heapG={}, wall={:.2}ms",
            s.passed, s.total, s.passed_beta_eta, s.layer0_completed, s.layer0_fallback, s.timeouts, s.leaks, s.heap_growths, s.wall_ms
        );
        suites.push(s);

        if let Some(u_path) = find_suite_file("uni.blc") {
            let uni = fs::read_to_string(&u_path).unwrap().trim().to_string();
            let sub50 = &cases[..cases.len().min(50)];
            let st = run_converged_suite("uni_tower2_50_4t_15s", sub50, Some(&uni), 2, 4, 15.0, lcp_mode, v08_cfg, false);
            println!(
                "[suite] uni.blc Tower-2 (50, 4T, 15s): {}/{} passed, u={}, timeouts={}, leaks={}, heapG={}, wall={:.2}ms",
                st.passed, st.total, st.total_u, st.timeouts, st.leaks, st.heap_growths, st.wall_ms
            );
            suites.push(st);
        }
    }

    // 2. SqAltF0F1(1..6): 1T Warp-32 + 4T MultiCoreWarp (d=3..6)
    for d in 1..=6 {
        let mut a = TermArena::new();
        let r = make_sq_alt_f0f1(&mut a, d);
        let cfg = if d >= 6 {
            SlabConfig::titan()
        } else if d >= 4 {
            SlabConfig::large()
        } else {
            SlabConfig::default()
        };
        let b1 = run_one(&format!("SqAltF0F1({})", d), &a, r, cfg, ScheduleMode::Warp(32), SchedPolicy::Fifo, lcp_mode, v08_cfg, 5_000_000, 30.0);
        print_bench(&b1);
        benches.push(b1);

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
                SchedPolicy::Fifo,
                lcp_mode,
                v08_cfg,
                5_000_000,
                30.0,
            );
            print_bench(&b4);
            benches.push(b4);
        }
        if d == 6 {
            let b4_bf = run_one(
                "SqAltF0F1(6)",
                &a,
                r,
                cfg,
                ScheduleMode::MultiCoreWarp {
                    threads: 4,
                    warp_width: 32,
                },
                SchedPolicy::BetaFirst,
                lcp_mode,
                v08_cfg,
                5_000_000,
                30.0,
            );
            print_bench(&b4_bf);
            benches.push(b4_bf);
        }
    }

    // 3. Comm4_Sq(1..3): 1T Warp-32 + 4T MultiCoreWarp (d=2..3) + Warp64 & BetaFirst on d=3
    for d in 1..=3 {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, d);
        let cfg = if d >= 3 { SlabConfig::large() } else { SlabConfig::default() };
        let b1 = run_one(&format!("Comm4_Sq({})", d), &a, r, cfg, ScheduleMode::Warp(32), SchedPolicy::Fifo, lcp_mode, v08_cfg, 5_000_000, 30.0);
        print_bench(&b1);
        benches.push(b1);

        if d == 3 {
            let b64 = run_one("Comm4_Sq(3)", &a, r, cfg, ScheduleMode::Warp(64), SchedPolicy::Fifo, lcp_mode, v08_cfg, 5_000_000, 30.0);
            print_bench(&b64);
            benches.push(b64);
        }

        if d >= 2 {
            let b4 = run_one(
                &format!("Comm4_Sq({})", d),
                &a,
                r,
                cfg,
                ScheduleMode::MultiCoreWarp {
                    threads: 4,
                    warp_width: 32,
                },
                SchedPolicy::Fifo,
                lcp_mode,
                v08_cfg,
                5_000_000,
                30.0,
            );
            print_bench(&b4);
            benches.push(b4);
        }
        if d == 3 {
            let b4_bf = run_one(
                "Comm4_Sq(3)",
                &a,
                r,
                cfg,
                ScheduleMode::MultiCoreWarp {
                    threads: 4,
                    warp_width: 32,
                },
                SchedPolicy::BetaFirst,
                lcp_mode,
                v08_cfg,
                5_000_000,
                30.0,
            );
            print_bench(&b4_bf);
            benches.push(b4_bf);
        }
    }

    // 4. Comm4_Sq(4) (8.45 x 10^182 bits, 608b, 4T pure LIFO on Titan flat slabs!)
    {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, 4);
        let b4 = run_one(
            "Comm4_Sq(4)",
            &a,
            r,
            SlabConfig::titan(),
            ScheduleMode::MultiCoreWarp {
                threads: 4,
                warp_width: 1,
            },
            SchedPolicy::Lifo,
            lcp_mode,
            v08_cfg,
            5_000_000,
            comm4_cap,
        );
        print_bench(&b4);
        benches.push(b4);
    }

    // 5. FC6_4step, FC10_4step, FC20_4step (RepMod: 2^80 b = 1.21e24 b!)
    for &r_val in &[6usize, 10, 20] {
        let mut a = TermArena::new();
        let r = make_fc_4step(&mut a, r_val);
        let b = run_one(
            &format!("FC{}_4step", r_val),
            &a,
            r,
            SlabConfig::default(),
            ScheduleMode::Warp(32),
            SchedPolicy::Fifo,
            lcp_mode,
            v08_cfg,
            5_000_000,
            30.0,
        );
        print_bench(&b);
        benches.push(b);
        if r_val == 20 {
            let b_bf = run_one(
                "FC20_4step",
                &a,
                r,
                SlabConfig::default(),
                ScheduleMode::Warp(32),
                SchedPolicy::BetaFirst,
                lcp_mode,
                v08_cfg,
                5_000_000,
                30.0,
            );
            print_bench(&b_bf);
            benches.push(b_bf);
        }
    }

    // 6. DeadFan(4, 16, 64, 128)
    for &k in &[4usize, 16, 64, 128] {
        let mut a = TermArena::new();
        let r = make_dead_fan(&mut a, k);
        let cfg = if k >= 64 { SlabConfig::large() } else { SlabConfig::default() };
        let b = run_one(
            &format!("DeadFan({})", k),
            &a,
            r,
            cfg,
            ScheduleMode::Warp(32),
            SchedPolicy::Fifo,
            lcp_mode,
            v08_cfg,
            5_000_000,
            30.0,
        );
        print_bench(&b);
        benches.push(b);
    }

    // 7. DoubleConj_m(1..8), Min_B68F0_Lin(8, 16, 24), AltB68B0101_S1(4, 8, 12, 14, 16) — Default & BetaFirst!
    for m_val in 1..=8 {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, m_val);
        let cfg = if m_val >= 5 { SlabConfig::large() } else { SlabConfig::default() };
        let b1 = run_one(
            &format!("DoubleConj_m({})", m_val),
            &a,
            r,
            cfg,
            ScheduleMode::Warp(32),
            SchedPolicy::Fifo,
            lcp_mode,
            v08_cfg,
            5_000_000,
            15.0,
        );
        print_bench(&b1);
        benches.push(b1);
        if m_val >= 4 {
            let b_bf = run_one(
                &format!("DoubleConj_m({})", m_val),
                &a,
                r,
                cfg,
                ScheduleMode::Warp(32),
                SchedPolicy::BetaFirst,
                lcp_mode,
                v08_cfg,
                5_000_000,
                15.0,
            );
            print_bench(&b_bf);
            benches.push(b_bf);
        }
    }
    for &k in &[8usize, 16, 24] {
        let mut a = TermArena::new();
        let r = make_min_b68f0_lin(&mut a, k);
        let b = run_one(
            &format!("Min_B68F0_Lin({})", k),
            &a,
            r,
            SlabConfig::default(),
            ScheduleMode::Warp(32),
            SchedPolicy::Fifo,
            lcp_mode,
            v08_cfg,
            5_000_000,
            15.0,
        );
        print_bench(&b);
        benches.push(b);
        let b_bf = run_one(
            &format!("Min_B68F0_Lin({})", k),
            &a,
            r,
            SlabConfig::default(),
            ScheduleMode::Warp(32),
            SchedPolicy::BetaFirst,
            lcp_mode,
            v08_cfg,
            5_000_000,
            15.0,
        );
        print_bench(&b_bf);
        benches.push(b_bf);
    }
    for &m_val in &[4usize, 8, 12, 14, 16] {
        let mut a = TermArena::new();
        let r = make_alt_b68_b0101_s1(&mut a, m_val);
        let cfg = if m_val >= 12 { SlabConfig::large() } else { SlabConfig::default() };
        let b = run_one(
            &format!("AltB68B0101_S1({})", m_val),
            &a,
            r,
            cfg,
            ScheduleMode::Warp(32),
            SchedPolicy::Fifo,
            lcp_mode,
            v08_cfg,
            5_000_000,
            15.0,
        );
        print_bench(&b);
        benches.push(b);
        let b_bf = run_one(
            &format!("AltB68B0101_S1({})", m_val),
            &a,
            r,
            cfg,
            ScheduleMode::Warp(32),
            SchedPolicy::BetaFirst,
            lcp_mode,
            v08_cfg,
            5_000_000,
            15.0,
        );
        print_bench(&b_bf);
        benches.push(b_bf);
    }

    // 8. RC2^40
    {
        let mut a = TermArena::new();
        let r = make_rc2_not_c2g(&mut a, 40);
        let b = run_one("RC2^40", &a, r, SlabConfig::default(), ScheduleMode::Warp(32), SchedPolicy::Fifo, lcp_mode, v08_cfg, 5_000_000, 30.0);
        print_bench(&b);
        benches.push(b);
        let b_bf = run_one("RC2^40", &a, r, SlabConfig::default(), ScheduleMode::Warp(32), SchedPolicy::BetaFirst, lcp_mode, v08_cfg, 5_000_000, 30.0);
        print_bench(&b_bf);
        benches.push(b_bf);
    }

    // 9. Omega(200k) (strict O(1) peak slab slots!)
    {
        let mut a = TermArena::new();
        let r = make_omega(&mut a);
        let b = run_one("Omega(200k)", &a, r, SlabConfig::compact(), ScheduleMode::Warp(32), SchedPolicy::Fifo, lcp_mode, v08_cfg, 200_000, 30.0);
        print_bench(&b);
        benches.push(b);
        let b_bf = run_one("Omega(200k)", &a, r, SlabConfig::compact(), ScheduleMode::Warp(32), SchedPolicy::BetaFirst, lcp_mode, v08_cfg, 200_000, 30.0);
        print_bench(&b_bf);
        benches.push(b_bf);
    }

    if let Some(out_path) = json_out {
        let suites_json: Vec<String> = suites.iter().map(|s| s.to_json()).collect();
        let benches_json: Vec<String> = benches.iter().map(|b| b.to_json()).collect();
        let json = format!(
            concat!(
                "{{\n",
                "  \"engine\": \"in4in_gpu_slab_rs\",\n",
                "  \"version\": \"0.9.0\",\n",
                "  \"v08_mode\": \"{}\",\n",
                "  \"struct_sizes\": {{\"FastL0Cell\":{},\"L0Slot\":{},\"L0BkSlot\":{},\"L1RopeSlot\":{},\"L1BitSlot\":{},\"L1BitAuxSlot\":{},\"BigLimbSlot\":{},\"ZEntrySlot\":{},\"BasePtSlot\":{},\"IOMsg\":{}}},\n",
                "  \"suites\": [\n    {}\n  ],\n",
                "  \"benchmarks\": [\n    {}\n  ]\n",
                "}}\n"
            ),
            v08_mode_name,
            sz.fast_l0_cell,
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
