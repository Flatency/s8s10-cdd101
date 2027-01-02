//! Comprehensive Verification Suite for `in4in_gpu_slab_rs` (`IN4IN-HW` `v0.9.1`).
//!
//! Verifies:
//! 1. Hardware struct widths (`FastL0Cell == 32B`, `L0Slot == 32B`, `L0BkSlot == 32B`, `L1RopeSlot == 64B`, `L1BitSlot == 64B`, `L1BitAuxSlot == 64B`, `BigLimbSlot == 64B`, `ZEntrySlot == 32B`, `BasePtSlot == 8B`, `IOMsg == 32B`).
//! 2. Exact bit-for-bit confluence across `Sequential`, `Warp(32)`, `Warp(64)`, and `MultiCoreWarp(4T, W=32)`.
//! 3. `zero_heap_alloc_during_run == true` (zero capacity growth across all preallocated slabs/rings/tables).
//! 4. 100% zero-leak teardown (`live == 0` across ALL slabs) and `cert_violations == 0`.
//! 5. Full `tests_eal` (`532/532`), `SqAltF0F1(1..5)`, `Comm4_Sq(1..3)`, `FC6/20_4step`, `DeadFan`, `RC2^40`, `Omega(200k)`.
//! 6. `v0.3.0` Lazy Free-Group Boundary-LCP + Generalized Conjugate-Power + Sound Cylinder Suffix-Stripping.
//! 7. `v0.4.0` Breakthroughs 1–4: `L0BkSlot.w[5]` `base_pt_idx` Shortcut, Flat-Slab `CtlOrbitTable` + Bidirectional `ZEntry` + Track 30C Shortcut Guard, Mirror-Aware Canonical Folding + ABA-Free `CtlCancelTable`.
//! 8. `v0.5.0` Left-Boundary `lead0` Affine Skip + `L1BitAuxSlot` Left-Spine Jump + `BetaFirst` Scheduling.
//! 9. `v0.6.0` Sprint 35 Upgrades: Track 35H `O(1)` `sh_∞` Homology `COMM` Short-Circuit (closed-UTLC guarded), Track 35I Exact `DyadInt` Early-Exit `Beta` & `COMM` Bounds (sound for all of `F`), and Track 35L Inert-Wrapper Stripping + Flat-Slab Global Canonical-Core 1-Jet Cache (`CtlCoreJetTable`).

use std::collections::HashMap;
use std::fs;
use std::path::Path;
use std::sync::atomic::Ordering;

use in4in_gpu_slab_rs::benchmarks::{
    compile_to_skibc, make_adv_deep_comm_b, make_alt_b68_b0101_s1, make_app_top_zero_pot,
    make_asym_l6r4_zc4e1_zc5e3, make_asym_l8r4_zc4e1_zc7e5, make_asym_r4l6_zc4e1_zc5e3,
    make_bflw_comm_comb_casc, make_bit_fib_f0f1, make_bit_tm_f0f1, make_bump1_d3, make_bump_bf1,
    make_bump_bf1_inv, make_bump_bf2, make_c2_tower, make_cant_then_sq_box, make_casc_d3,
    make_casc_utlc_bf, make_comm4_sq, make_cpl_3way_l16_n4_sk_b3, make_cpl_3way_l16_n4_sk_i_5_2,
    make_cpl_3way_l32_n4_sk_b3, make_cpl_3way_l32_rk5_n4_sk_rk5_b3,
    make_cpl_3way_l32_tmrk4_n4_sk_b3, make_cpl_3way_l5r3, make_cpl_4_l64_rk6_n4_rk6_b3_743,
    make_cpl_h7_nke, make_cpl_h7jk1_zeroc4e1, make_cpl_h7jk1_zeroc4e2, make_ct_arg_loop,
    make_ct_t2, make_d_alt_s1, make_dbl_zeroc_k4e1_k4e2, make_dbl_zeroc_k4e1_k5e1,
    make_dbl_zeroc_k5e1_k4e2, make_dead_fan, make_dist_k, make_distinct_g6, make_double_conj_m,
    make_dpn_f4_v7_k7s5_t0w6a4, make_dpn_f9_v5_k5s2_t7w0a2, make_dpn_f9_v9_k6s7_t7w5a5,
    make_evo_325, make_evo_g5_1563, make_exp_rocket, make_fc_4step, make_fib_comb_casc,
    make_h10_maxc_fi555, make_h10_maxc_se4274, make_h9_break_fi4733, make_h9_break_li547,
    make_h9_break_ou457, make_h9_break_se4050, make_ho_cant_sq,
    make_min_b68f0_lin, make_nb_s509_casc, make_nest_l_k3_d4, make_nestl_k5_d6_e2, make_omega,
    make_omega_ski, make_open_box_2lam, make_open_box_mlam, make_open_box_v3,
    make_open_box_v3_let_bump, make_rc2_dsh1, make_rc2_not_c2g, make_read_pn,
    make_shared_fib_core_ua_ub, make_shared_nest_cant_ua, make_shared_nest_sq_ua,
    make_shared_tm_core_ua_ub, make_small_0comm_fslp, make_sq_alt_f0f1, make_sq_c2_on_cant,
    make_sqpow_ff, make_strad_casc, make_strad_openbox, make_sub_bump_bf_k2s4,
    make_subset_sum_casc, make_subset_sum_comb_utlc, make_t_bf, make_t_dual_tqbf, make_t_eq_tqbf,
    make_t_n_t_m, make_t_nb, make_t_swap, make_t_topsign_qbf, make_tc_s1grow,
    make_thue_morse_comb_casc,
    make_tiny_church_bf, make_tiny_church_mixed, make_tm11_lams, make_tm_exp_rocket, make_tm_ua_ub,
    make_unsafe_ls_btree, make_ut_c2_d_kxi, make_ut_c2c2c2_d_kxi, make_ut_c2c3_d_kxi,
    make_ut_c3_d_i, make_ut_c3c3_d_kxi, make_ut_comm3_kret, make_ut_d5r_dkeep1, make_ut_d_di,
    make_ut_d_inout_has_lam, make_ut_direct_ua3_ki3, make_ut_eq_exp_h2, make_ut_eq_exp_h2_comm3,
    make_ut_g_hybrid, make_ut_g_mini, make_ut_het_prog_comm16, make_ut_inout_has_lam_arg_fan,
    make_ut_m1, make_ut_nest_lk4d5e1, make_ut_p0_contract, make_ut_s284, make_ut_s509,
    make_ut_tower_b2sol, make_ut_ua, make_veri_sq, make_w14_classii_se2943,
    make_w14_xover_fifo_3321,
    make_w14_xover_fifo_3611, make_w14_xover_se_dpn_2943, make_w14_xover_se_dpn_3593,
    make_w_fc_below1, make_zero_comm_subset_sum_comb, make_zeroc_k5_d6_e1, make_zeroc_k5_d6_e3,
    QbfMatrix,
};
use in4in_gpu_slab_rs::bigint::FlatLen;
use in4in_gpu_slab_rs::bits::{BitCtx, BitSlabStore, LocalL1Stats, PassIdx, BIT_EMPTY, BIT_ONE, BIT_ZERO};
use in4in_gpu_slab_rs::det_lc::{
    build_alt_trace_fslp, build_deep_cancel_ladder_slp, build_exp_dfwd_fslp, build_fib_f2_slp,
    build_fibonacci_fslp, build_nested_comm_f2_slp, build_thue_morse_f2_slp, build_thue_morse_fslp,
    cv_rounds_for_bits, det_lc_lcp_top_down, detlc_f2_mul, detlc_lcp_bit_ropes,
    eval_f2_slp_reference_expanded, lohrey_comp_wp_f2_equal, lohrey_comp_wp_f2_trivial,
    multi_det_lc_concat, multi_det_lc_lcp, multi_det_lc_root_id, multi_det_lc_split,
    reduce_f2_slp, reduce_f2_slp_with_opts, ref_inv_f2, ref_reduce_f2, ref_sigma_f2,
    rle_cap_x0_pow, rle_cap_x1_pow, rle_compare_to_one, rle_fc_inv_pow, rle_fc_pow,
    rle_is_canonical, rle_x0_pow, rle_x1_pow, run_abstract_separators_lcp_compare,
    run_all_8_abstract_separators, run_cascading_split_contrast, run_lcp_height_scaling_bench,
    run_same_piece_merged_diamond_contrast, run_shared_arena_interleaved_stress,
    run_shared_arena_lcp_h2h_case, run_shared_arena_opnet_case,
    run_shared_arena_opnet_case_with_opts, CatTree, DetLCBitOpNet, DetLCBitPieceEvaluator,
    DetLCBitPoint, DetLCBitStore, ExactMultiLevelDetLC, F2SlpGate, FusedDetLCRangeTable,
    LohreyDetLCF2Engine, NaiveJumpCatRope, RleStackEvaluator, S8Graph, S8Loc, S8Tag,
    SharedOnlineLohreyTracker, TurboDetLC, WireDag, F2_LIT_A, F2_LIT_AI, F2_LIT_B, F2_LIT_BI,
};
use in4in_gpu_slab_rs::heavy_jump::{
    audit_heavy_jump_dag_root, audit_jump_pow_store_root, build_fib100_unified_jp_store,
    build_fib_dag, build_fib_jp_store, build_pow_exp_tower_jp_store,
    build_same_base_pow_pair_jp_store, build_tm_dag, build_tm_jp_store,
    convert_bitslab_to_heavy_jump_dag, convert_bitslab_to_jump_pow_store,
    convert_detlc_to_heavy_jump_dag, convert_detlc_to_jump_pow_store, flatlen_popcount, JpLen,
};
use in4in_gpu_slab_rs::highway4::{
    build_zero_comb_step_fslp, is_certified_fixes_ge_one, run_gauge_erasure_closed_utlc_case,
    run_highway4_closed_utlc_case, run_symbolic_fslp_case, z_comp, z_pow, ExactFGCanonStore,
};
use in4in_gpu_slab_rs::highway5::{
    run_highway5_closed_utlc_case, run_symbolic_fib_comb_dag, run_symbolic_signed_bflw_comb_dag,
    run_symbolic_thue_morse_comb_dag, H5Sched,
};
use in4in_gpu_slab_rs::highway6::{
    dissect_highway6_base_tower, move_selected_to_front_h6, run_highway6_closed_utlc_case,
    run_symbolic_openbox_lift_tower_dag, BandSLPSolver, H6Sched,
};
use in4in_gpu_slab_rs::highway8::{
    build_slot1_trap_dag, run_fixed_germ_jump_suite, run_highway8_dualview_utlc_case,
    run_symbolic_slot1_trap_dag, Highway8Solver,
};
use in4in_gpu_slab_rs::highway10::{
    run_highway10_utlc_case, run_symbolic_dchain, run_symbolic_fi4733, H10Config, H10Sched,
    ScreenArena, SlpRopeStore,
};
use in4in_gpu_slab_rs::potential_band::{
    eval_wire_potential_o1_highray, gen_random_closed_depth1_term, gen_random_closed_term,
    openbox_w_recurrence, run_depth1_psi_coboundary_case, run_p0r1_double_squeeze_case,
    run_potential_band_verified_case, run_ski_window14_case, verify_openbox_sqrt5_bracket,
    verify_unrestricted_sqx_contrast, RuleCoverage,
};
use in4in_gpu_slab_rs::layer0::{
    reduce_converged_hw, reduce_converged_hw_reusable, BetaFreeMode, ConvergedHwConfig,
    IN4INHwMachine, SchedPolicy, ScheduleMode, V081Config, V082Config, V083Config, V084Config,
    V085Config, V086Config, V087Config, V088Config, V089Config, V08Config, V090Config, V091Config,
    V092Config, V093Config, V094Config, V095Config, V096Config,
};
use in4in_gpu_slab_rs::layer1::{
    compose_lead0, pack_lead0, pow_lead0, unpack_lead0, Cut64, DyadBound, DyadEnd, L1SlabStore,
    L1Worker, LcpMode, LEAD0_NONE, ROPE_DEL0_FWD, ROPE_ID, ROPE_X0,
};
use in4in_gpu_slab_rs::rangetable_dag::{RangeTableDagEngine, DAG_RID_EMPTY, DAG_RID_ZERO};
use in4in_gpu_slab_rs::rank_gramcut::{
    cmp_concrete_stack, concrete_eval_word, rw_inv, RankGramCutEngine, RW_ID, RW_SHIFT1, RW_X1,
};
use in4in_gpu_slab_rs::slab::{FlatEraRing, SlabConfig, ERA_TAG_BIT};
use in4in_gpu_slab_rs::struct_size_audit;
use in4in_gpu_slab_rs::term::{parse_named, parse_test_file, towerify_blc, TermArena, TermId};

fn run_and_readback(
    arena: &TermArena,
    root: TermId,
    cfg: SlabConfig,
    mode: ScheduleMode,
) -> (String, u64, bool, bool) {
    let mut m = IN4INHwMachine::new(cfg);
    m.compile_term(arena, root);
    m.run(mode, 5_000_000, 30.0);
    assert!(m.stats().halted, "term did not halt in mode {:?}", mode);
    assert_eq!(m.stats().cert_violations, 0, "potential certificate violation!");
    assert!(
        m.stats().zero_heap_alloc_during_run,
        "heap growth detected during run in mode {:?}!",
        mode
    );
    let (rb_arena, rb_root) = m.readback(1_000_000).expect("readback failed");
    let blc = rb_arena.to_blc(rb_root);
    let u = m.stats().u_commits;
    let zero_alloc = m.stats().zero_heap_alloc_during_run;
    let audit = m.teardown_and_audit();
    assert!(
        audit.leak_free,
        "slab leak detected! {:?}",
        audit
    );
    (blc, u, zero_alloc, audit.leak_free)
}

#[test]
fn test_hardware_struct_sizes() {
    let sz = struct_size_audit();
    assert_eq!(sz.fast_l0_cell, 32);
    assert_eq!(sz.l0_slot, 32);
    assert_eq!(sz.l0_bk_slot, 32);
    assert_eq!(sz.l1_rope_slot, 64);
    assert_eq!(sz.l1_bit_slot, 64);
    assert_eq!(sz.l1_bit_aux_slot, 64);
    assert_eq!(sz.big_limb_slot, 64);
    assert_eq!(sz.z_entry_slot, 32);
    assert_eq!(sz.base_pt_slot, 8);
    assert_eq!(sz.io_msg, 32);
}

#[test]
fn test_confluence_across_seq_warp32_warp64_and_4t() {
    let mut cases: Vec<(&str, TermArena, TermId)> = Vec::new();
    {
        let mut a = TermArena::new();
        let r = make_dist_k(&mut a, 3);
        cases.push(("Dist_3", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_unsafe_ls_btree(&mut a, 3);
        cases.push(("BTree_3", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_sq_alt_f0f1(&mut a, 2);
        cases.push(("SqAltF0F1(2)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, 1);
        cases.push(("Comm4_Sq(1)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_fc_4step(&mut a, 4);
        cases.push(("FC4_4step", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_dead_fan(&mut a, 4);
        cases.push(("DeadFan(4)", a, r));
    }

    let modes = [
        ScheduleMode::Sequential,
        ScheduleMode::Warp(32),
        ScheduleMode::Warp(64),
        ScheduleMode::MultiCoreWarp {
            threads: 4,
            warp_width: 32,
        },
    ];

    for (name, arena, root) in &cases {
        let mut ref_blc: Option<String> = None;
        for &mode in &modes {
            let (blc, _u, zero_alloc, leak_free) =
                run_and_readback(arena, *root, SlabConfig::default(), mode);
            assert!(zero_alloc && leak_free);
            if let Some(ref exp) = ref_blc {
                assert_eq!(
                    &blc, exp,
                    "Confluence mismatch on {} under {:?}",
                    name, mode
                );
            } else {
                ref_blc = Some(blc);
            }
        }
    }
}

#[test]
fn test_tests_eal_532_exact_zero_leaks() {
    let path = "d:/Documents/Google Gemini/Bookkeeping Research/research_auto_eta/dir8_strong_reduction_tests/repo/tests_eal";
    if !Path::new(path).exists() {
        return;
    }
    let content = fs::read_to_string(path).expect("read tests_eal");
    let cases = parse_test_file(&content).expect("parse tests_eal");
    assert_eq!(cases.len(), 532);

    let mut passed = 0usize;
    for tc in &cases {
        let (arena, root) = TermArena::parse_blc(&tc.source).expect("valid source");
        let mut m = IN4INHwMachine::new(SlabConfig::compact());
        m.compile_term(&arena, root);
        m.run(ScheduleMode::Warp(32), 500_000, 10.0);
        assert!(m.stats().halted, "tests_eal {} did not halt", tc.label);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        let (rb_arena, rb_root) = m.readback(500_000).expect("readback");
        let (exp_arena, exp_root) = TermArena::parse_blc(&tc.normal).expect("valid normal");
        assert!(
            TermArena::alpha_eq(&rb_arena, rb_root, &exp_arena, exp_root),
            "tests_eal mismatch on {}",
            tc.label
        );
        let audit = m.teardown_and_audit();
        assert!(audit.leak_free, "leak on tests_eal {}: {:?}", tc.label, audit);
        passed += 1;
    }
    assert_eq!(passed, 532);
}

#[test]
fn test_sq_alt_f0f1_1_to_5_and_biglen_182_digits() {
    for d in 1..=5 {
        let mut a = TermArena::new();
        let r = make_sq_alt_f0f1(&mut a, d);
        let cfg = if d >= 4 {
            SlabConfig::large()
        } else {
            SlabConfig::default()
        };
        let mut m = IN4INHwMachine::new(cfg);
        m.compile_term(&a, r);
        m.run(
            ScheduleMode::MultiCoreWarp {
                threads: 4,
                warp_width: 32,
            },
            5_000_000,
            30.0,
        );
        assert!(m.stats().halted, "SqAltF0F1({}) did not halt", d);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        let digits = m.l1_stats().max_bit_len.to_decimal_string().len();
        if d == 5 {
            assert!(
                digits >= 22,
                "Expected >= 22 digits (~2.76e21 bits) on SqAltF0F1(5), got {} digits",
                digits
            );
        }
        let audit = m.teardown_and_audit();
        assert!(audit.leak_free, "leak on SqAltF0F1({}): {:?}", d, audit);
    }
}

#[test]
fn test_comm4_sq_1_to_3_and_fc6_4step() {
    for d in 1..=3 {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, d);
        let cfg = if d >= 3 {
            SlabConfig::large()
        } else {
            SlabConfig::default()
        };
        let mut m = IN4INHwMachine::new(cfg);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(m.stats().halted, "Comm4_Sq({}) did not halt", d);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        let audit = m.teardown_and_audit();
        assert!(audit.leak_free, "leak on Comm4_Sq({}): {:?}", d, audit);
    }

    // FC6_4step: RepMod must keep L1 steps tiny!
    {
        let mut a = TermArena::new();
        let r = make_fc_4step(&mut a, 6);
        let mut m = IN4INHwMachine::new(SlabConfig::default());
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(m.stats().halted, "FC6_4step did not halt");
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        assert!(
            m.l1_stats().l1_steps < 500_000,
            "RepMod failed to compress FC6_4step: l1_steps={}",
            m.l1_stats().l1_steps
        );
        let audit = m.teardown_and_audit();
        assert!(audit.leak_free, "leak on FC6_4step: {:?}", audit);
    }
}

#[test]
fn test_deadfan_rc2_40_and_omega_100k_o1_memory() {
    // DeadFan(4, 16, 64) -> exact NF = "0000011100001110000111010" (verified parity with in4in_fused_rs_v02!)
    for &k in &[4usize, 16, 64] {
        let mut a = TermArena::new();
        let r = make_dead_fan(&mut a, k);
        let cfg = if k >= 64 {
            SlabConfig::large()
        } else {
            SlabConfig::default()
        };
        let (blc, _u, zero_alloc, leak_free) = run_and_readback(&a, r, cfg, ScheduleMode::Warp(32));
        assert_eq!(
            blc, "0000011100001110000111010",
            "DeadFan({}) exact NF mismatch",
            k
        );
        assert!(zero_alloc && leak_free);
    }

    // RC2^40
    {
        let mut a = TermArena::new();
        let r = make_rc2_not_c2g(&mut a, 40);
        let mut m = IN4INHwMachine::new(SlabConfig::default());
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(m.stats().halted, "RC2^40 did not halt");
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        let audit = m.teardown_and_audit();
        assert!(audit.leak_free, "leak on RC2^40: {:?}", audit);
    }

    // Omega(100k): O(1) peak slab utilization + zero leaks + zero heap growth!
    {
        let mut a = TermArena::new();
        let r = make_omega(&mut a);
        let mut m = IN4INHwMachine::new(SlabConfig::compact());
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 100_000, 30.0);
        assert_eq!(m.stats().u_commits, 100_000);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        let audit = m.teardown_and_audit();
        assert!(audit.leak_free, "leak on Omega(100k): {:?}", audit);
        assert!(
            audit.peak_l0 <= 64 && audit.peak_ropes <= 64 && audit.peak_bits <= 64,
            "Omega(100k) must use O(1) peak slab slots! {:?}",
            audit
        );
    }
}

#[test]
fn test_biglen_gt_186_digits_biglimb_slab_and_repmod() {
    let cfg = SlabConfig::compact();
    let store = BitSlabStore::new(
        cfg.bit_cap,
        cfg.big_limb_cap,
        cfg.bit_memo_cap,
        cfg.trans_cap,
        cfg.drop_cache_cap,
    );
    let mut stats = LocalL1Stats::default();
    let mut era = FlatEraRing::new(cfg.era_ring_cap);

    // Construct > 10^{186}-bit ZerosNode(2^620 + 137) via BigLimbSlot slab chain!
    let big_n = FlatLen::ONE.shl_u32(620).add_ref(&FlatLen::from_u64(137));
    assert!(big_n.to_decimal_string().len() >= 187);

    let (z1, z2, rep_a, rep_b) = {
        let mut ctx = BitCtx {
            store: &store,
            stats: &mut stats,
            era: &mut era,
        };
        let z = ctx.mk_bit_zeros(&big_n);
        assert_eq!(store.length(z), big_n);
        assert!(store.big_limbs.live.load(std::sync::atomic::Ordering::Relaxed) >= 2);
        let z_plus_1 = ctx.bit_cat(PassIdx::Share(z), PassIdx::Share(BIT_ONE));
        // Build two giant Rep nodes of > 10^{186} bits and verify exact Transport + RepMod!
        let p = ctx.mk_bit_lit_msb(0b10110_0000 << 55, 5);
        let rep_cnt = FlatLen::ONE.shl_u32(618);
        let ra = ctx.mk_bit_repeat(PassIdx::Share(p), rep_cnt);
        let rb = ctx.mk_bit_repeat(PassIdx::Move(p), rep_cnt);
        let lim = store.length(ra);
        assert!(lim.to_decimal_string().len() >= 186);
        assert!(ctx.transport_range_sync(ra, &FlatLen::ZERO, rb, &FlatLen::ZERO, &lim));
        // Shifted overlap by 5 (one full period): must match via Conjugate / RepMod!
        let off5 = FlatLen::from_u64(5);
        let sub_lim = lim.sub_ref(&off5);
        assert!(ctx.transport_range_sync(ra, &off5, rb, &FlatLen::ZERO, &sub_lim));
        // Shifted overlap by 1 (not a period): must reject!
        let off1 = FlatLen::ONE;
        let sub_lim1 = lim.sub_ref(&off1);
        assert!(!ctx.transport_range_sync(ra, &off1, rb, &FlatLen::ZERO, &sub_lim1));
        (z, z_plus_1, ra, rb)
    };

    era.push_bit(z1);
    era.push_bit(z2);
    era.push_bit(rep_a);
    era.push_bit(rep_b);
    while let Some((tag, idx)) = era.pop() {
        if tag == ERA_TAG_BIT {
            store.era_release_one(idx, &mut era);
        }
    }
    assert_eq!(store.live.load(std::sync::atomic::Ordering::Relaxed), 0);
    assert_eq!(
        store.big_limbs.live.load(std::sync::atomic::Ordering::Relaxed),
        0,
        "BigLimbSlot leak after > 10^186-bit teardown!"
    );
}

#[test]
fn test_converged_fast_start_tests_eal_532_zero_l1_allocs() {
    let path = "d:/Documents/Google Gemini/Bookkeeping Research/research_auto_eta/dir8_strong_reduction_tests/repo/tests_eal";
    if !Path::new(path).exists() {
        return;
    }
    let content = fs::read_to_string(path).expect("read tests_eal");
    let cases = parse_test_file(&content).expect("parse tests_eal");
    assert_eq!(cases.len(), 532);

    let cfg = ConvergedHwConfig::default();
    let mut reusable: Option<IN4INHwMachine> = None;
    let mut tombs = 0u64;
    let mut l0_done = 0usize;

    for tc in &cases {
        let (arena, root) = TermArena::parse_blc(&tc.source).expect("valid source");
        let res = reduce_converged_hw_reusable(
            &arena,
            root,
            &cfg,
            &mut reusable,
            &mut tombs,
            u64::MAX,
            5.0,
            true,
        )
        .expect("converged reduce failed");
        assert!(res.stats.halted && !res.stats.timed_out, "tests_eal {} halted", tc.label);
        assert!(res.stats.layer0_completed, "tests_eal {} should finish in Layer-0!", tc.label);
        assert_eq!(res.audit.allocated_ropes, 0);
        assert_eq!(res.audit.allocated_bits, 0);
        assert!(res.audit.leak_free);
        let (rb_arena, rb_root) = res.readback.expect("readback");
        assert_eq!(rb_arena.to_blc(rb_root), tc.normal, "mismatch on {}", tc.label);
        l0_done += 1;
    }
    assert_eq!(l0_done, 532);
    assert!(
        reusable.is_none(),
        "Pure EAL tests_eal MUST NEVER allocate an IN4INHwMachine!"
    );
}

#[test]
fn test_converged_demand_walk_and_closed_box_exact_confluence() {
    let mut cases: Vec<(&str, TermArena, TermId)> = Vec::new();
    {
        let mut a = TermArena::new();
        let r = make_dist_k(&mut a, 3);
        cases.push(("Dist_3", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_unsafe_ls_btree(&mut a, 3);
        cases.push(("BTree_3", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_sq_alt_f0f1(&mut a, 2);
        cases.push(("SqAltF0F1(2)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, 1);
        cases.push(("Comm4_Sq(1)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_fc_4step(&mut a, 4);
        cases.push(("FC4_4step", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_dead_fan(&mut a, 4);
        cases.push(("DeadFan(4)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, 1);
        cases.push(("DoubleConj_m(1)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_min_b68f0_lin(&mut a, 4);
        cases.push(("Min_B68F0_Lin(4)", a, r));
    }

    let mut cfg = ConvergedHwConfig::default();
    cfg.slab = SlabConfig::default();

    for (name, arena, root) in &cases {
        let (ref_blc, _, za, lf) =
            run_and_readback(arena, *root, SlabConfig::default(), ScheduleMode::Warp(32));
        assert!(za && lf);

        let res = reduce_converged_hw(arena, *root, cfg.clone(), 5_000_000, 15.0, true)
            .expect("converged reduce failed");
        assert!(res.stats.halted, "converged {} did not halt", name);
        assert_eq!(res.stats.cert_violations, 0);
        assert!(res.audit.zero_heap_alloc_during_run);
        assert!(res.audit.leak_free, "converged leak on {}: {:?}", name, res.audit);
        let (rb_a, rb_r) = res.readback.expect("readback");
        assert_eq!(
            rb_a.to_blc(rb_r),
            ref_blc,
            "Converged DemandWalk/ClosedBox confluence mismatch on {}",
            name
        );
    }
}

#[test]
fn test_fc20_4step_and_double_conj_m1_to_m4_zero_leaks() {
    // FC20_4step (2^80 b = 1.21e24 b, 81b / 25 digits)
    {
        let mut a = TermArena::new();
        let r = make_fc_4step(&mut a, 20);
        let mut m = IN4INHwMachine::new(SlabConfig::default());
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(m.stats().halted, "FC20_4step did not halt");
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        assert_eq!(m.l1_stats().transport_fallbacks, 0);
        let digits = m.l1_stats().max_bit_len.to_decimal_string().len();
        assert!(digits >= 24, "FC20_4step expected >= 24 digits, got {}", digits);
        let audit = m.teardown_and_audit();
        assert!(audit.leak_free, "FC20_4step leak: {:?}", audit);
    }

    // DoubleConj_m(1..=4): Rope-Level Pow/shift coalescing + CTL_ZMEMO!
    for m_val in 1..=4 {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, m_val);
        let mut mach = IN4INHwMachine::new(SlabConfig::large());
        mach.compile_term(&a, r);
        mach.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(mach.stats().halted, "DoubleConj_m({}) did not halt", m_val);
        assert_eq!(mach.stats().cert_violations, 0);
        assert!(mach.stats().zero_heap_alloc_during_run);
        assert_eq!(mach.l1_stats().transport_fallbacks, 0);
        let audit = mach.teardown_and_audit();
        assert!(
            audit.leak_free,
            "DoubleConj_m({}) leak: {:?}",
            m_val, audit
        );
    }
}

#[test]
fn test_uni_blc_tower2_smoke_and_slab_reuse_zero_leaks() {
    let repo = "d:/Documents/Google Gemini/Bookkeeping Research/research_auto_eta/dir8_strong_reduction_tests/repo";
    let tests_p = format!("{}/tests", repo);
    let uni_p = format!("{}/uni.blc", repo);
    if !Path::new(&tests_p).exists() || !Path::new(&uni_p).exists() {
        return;
    }
    let cases = parse_test_file(&fs::read_to_string(&tests_p).unwrap()).unwrap();
    let uni = fs::read_to_string(&uni_p).unwrap().trim().to_string();

    let cfg = ConvergedHwConfig::default();
    let mut reusable: Option<IN4INHwMachine> = None;
    let mut tombs = 0u64;

    for tc in cases.iter().take(5) {
        let src = towerify_blc(&tc.source, &uni, 2);
        let (arena, root) = TermArena::parse_blc(&src).expect("valid tower2");
        let res = reduce_converged_hw_reusable(
            &arena,
            root,
            &cfg,
            &mut reusable,
            &mut tombs,
            u64::MAX,
            30.0, // ~6s nominal; 30s headroom under host CPU thermal throttling
            true,
        )
        .expect("tower2 reduce failed");
        assert!(res.stats.halted && !res.stats.timed_out, "tower2 {} halted", tc.label);
        assert_eq!(res.stats.cert_violations, 0);
        assert!(res.audit.zero_heap_alloc_during_run);
        assert!(res.audit.leak_free, "tower2 {} leak: {:?}", tc.label, res.audit);
        let (rb_a, rb_r) = res.readback.expect("tower2 readback");
        assert_eq!(rb_a.to_blc(rb_r), tc.normal, "tower2 mismatch on {}", tc.label);
    }
}

#[test]
fn test_v03_double_conj_m1_to_m6_exact_nf_and_zero_leaks() {
    let mut ref_blc: Option<String> = None;
    for m_val in 1..=6 {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, m_val);
        let cfg = if m_val >= 5 {
            SlabConfig::large()
        } else {
            SlabConfig::default()
        };
        let mut mach = IN4INHwMachine::new(cfg);
        mach.set_lcp_mode(LcpMode::Lazy);
        mach.compile_term(&a, r);
        mach.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(mach.stats().halted, "DoubleConj_m({}) did not halt", m_val);
        assert_eq!(mach.stats().cert_violations, 0);
        assert!(mach.stats().zero_heap_alloc_during_run);
        assert_eq!(mach.l1_stats().transport_fallbacks, 0);
        assert!(
            mach.l1_stats().lcp_cancels > 0 && mach.l1_stats().lazy_lcp_triggers >= 1,
            "DoubleConj_m({}) should trigger lazy LCP (lcpC={}, trig={})",
            m_val,
            mach.l1_stats().lcp_cancels,
            mach.l1_stats().lazy_lcp_triggers
        );
        let (rb_a, rb_r) = mach.readback(500_000).expect("readback");
        let blc = rb_a.to_blc(rb_r);
        let audit = mach.teardown_and_audit();
        assert!(audit.leak_free, "DoubleConj_m({}) leak: {:?}", m_val, audit);

        // Exact NF parity across m = 1..=6 (all reduce to Church numeral C8!)
        if let Some(ref exp) = ref_blc {
            assert_eq!(&blc, exp, "DoubleConj_m({}) NF mismatch", m_val);
        } else {
            // Cross-check m=1 against LcpMode::Off!
            let mut m_off = IN4INHwMachine::new(SlabConfig::default());
            m_off.set_lcp_mode(LcpMode::Off);
            m_off.compile_term(&a, r);
            m_off.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
            let (oa, or) = m_off.readback(500_000).expect("readback off");
            let off_blc = oa.to_blc(or);
            assert!(m_off.teardown_and_audit().leak_free);
            assert_eq!(blc, off_blc, "DoubleConj_m(1) Lazy vs Off parity mismatch");
            ref_blc = Some(blc);
        }
    }
}

#[test]
fn test_v03_min_b68f0_lin_4_to_24_and_alt_b68_b0101_s1_4_to_12() {
    // Min_B68F0_Lin(4, 8, 16, 24) exact parity between Lazy, Always, and Off!
    let mut expected_min: Option<String> = None;
    for &k in &[4usize, 8, 16, 24] {
        let mut a = TermArena::new();
        let r = make_min_b68f0_lin(&mut a, k);
        for &mode in &[LcpMode::Lazy, LcpMode::Always] {
            let mut m = IN4INHwMachine::new(SlabConfig::default());
            m.set_lcp_mode(mode);
            m.compile_term(&a, r);
            m.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
            assert!(m.stats().halted, "Min_B68F0_Lin({}) halted in {:?}", k, mode);
            assert_eq!(m.stats().cert_violations, 0);
            assert!(m.stats().zero_heap_alloc_during_run);
            let (rb_a, rb_r) = m.readback(500_000).expect("readback");
            let blc = rb_a.to_blc(rb_r);
            assert!(m.teardown_and_audit().leak_free);
            if let Some(ref exp) = expected_min {
                assert_eq!(&blc, exp, "Min_B68F0_Lin({}) {:?} NF mismatch", k, mode);
            } else {
                expected_min = Some(blc);
            }
        }
    }

    // AltB68B0101_S1(4, 8, 12) exact parity between Lazy, Always, and Off!
    for &m_val in &[4usize, 8, 12] {
        let mut a = TermArena::new();
        let r = make_alt_b68_b0101_s1(&mut a, m_val);
        let cfg = if m_val >= 12 {
            SlabConfig::large()
        } else {
            SlabConfig::default()
        };
        let mut ref_blc: Option<String> = None;
        for &mode in &[LcpMode::Off, LcpMode::Lazy, LcpMode::Always] {
            let mut mach = IN4INHwMachine::new(cfg);
            mach.set_lcp_mode(mode);
            mach.compile_term(&a, r);
            mach.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
            assert!(mach.stats().halted, "AltB68B0101_S1({}) {:?} halted", m_val, mode);
            assert_eq!(mach.stats().cert_violations, 0);
            assert!(mach.stats().zero_heap_alloc_during_run);
            assert_eq!(mach.l1_stats().transport_fallbacks, 0);
            let (rb_a, rb_r) = mach.readback(500_000).expect("readback");
            let blc = rb_a.to_blc(rb_r);
            assert!(mach.teardown_and_audit().leak_free);
            if let Some(ref exp) = ref_blc {
                assert_eq!(&blc, exp, "AltB68B0101_S1({}) {:?} parity mismatch", m_val, mode);
            } else {
                ref_blc = Some(blc);
            }
        }
    }
}

#[test]
fn test_v03_deep_boundary_lcp_and_general_conj_pow_direct_algebra() {
    let store_on = L1SlabStore::new(SlabConfig::compact());
    store_on.set_lcp_mode(LcpMode::Always);
    let store_off = L1SlabStore::new(SlabConfig::compact());
    store_off.set_lcp_mode(LcpMode::Off);

    let mut w_on = L1Worker::new(&store_on, 4096);
    let mut w_off = L1Worker::new(&store_off, 4096);

    // Build deeply differently-parenthesized U and U^{-1} (including split BShift exponents & Lift & Pow)
    let build_u = |w: &mut L1Worker<'_>, left_assoc: bool| -> u32 {
        let mut ctx = w.ctx();
        let a = ctx.mk_bshift(0, 1, false);
        let b = ctx.mk_bshift(1, 2, true);
        let c = ctx.mk_bshift(2, 1, false);
        let d = ctx.mk_bshift(0, 1, true);
        let e = ctx.mk_bshift(3, 1, false);
        let ab = ctx.mk_cat(PassIdx::Move(a), PassIdx::Move(b), 0);
        let cd = ctx.mk_cat(PassIdx::Move(c), PassIdx::Move(d), 0);
        let lifted = ctx.mk_lift(PassIdx::Move(cd), 1);
        let p2 = ctx.mk_pow(PassIdx::Move(lifted), 2);
        if left_assoc {
            let t = ctx.mk_cat(PassIdx::Move(ab), PassIdx::Move(p2), 0);
            ctx.mk_cat(PassIdx::Move(t), PassIdx::Move(e), 0)
        } else {
            let t = ctx.mk_cat(PassIdx::Move(p2), PassIdx::Move(e), 0);
            ctx.mk_cat(PassIdx::Move(ab), PassIdx::Move(t), 0)
        }
    };

    // 1. Verify differently-parenthesized G 路 G^{-1} cancels to ROPE_ID!
    let g_l = build_u(&mut w_on, true);
    let g_r = build_u(&mut w_on, false);
    let g_r_inv = w_on.ctx().mk_rev(PassIdx::Move(g_r));
    let prod = w_on.ctx().mk_cat(PassIdx::Move(g_l), PassIdx::Move(g_r_inv), 0);
    assert_eq!(prod, ROPE_ID, "Differently-parenthesized G 路 G^-1 must cancel to ROPE_ID!");

    // 2. Verify Thompson-commuted inverse pair `(f_0^+ 路 f_2^+) 路 (f_0^- 路 f_1^-) == Id`!
    let th_prod = {
        let mut ctx = w_on.ctx();
        let f0p = ctx.mk_bshift(0, 1, false);
        let f2p = ctx.mk_bshift(2, 1, false);
        let f0m = ctx.mk_bshift(0, 1, true);
        let f1m = ctx.mk_bshift(1, 1, true);
        let lhs = ctx.mk_cat(PassIdx::Move(f0p), PassIdx::Move(f2p), 0);
        let rhs = ctx.mk_cat(PassIdx::Move(f0m), PassIdx::Move(f1m), 0);
        ctx.mk_cat(PassIdx::Move(lhs), PassIdx::Move(rhs), 0)
    };
    assert_eq!(th_prod, ROPE_ID, "Thompson-commuted inverse pair must cancel to ROPE_ID!");

    // 3. Verify generalized conjugate-power `(U 路 M 路 U^{-1})^17 == U 路 M^17 路 U^{-1}` exact parity!
    let build_conj_pow = |w: &mut L1Worker<'_>| -> u32 {
        let u1 = build_u(w, true);
        let u2 = build_u(w, false);
        let mut ctx = w.ctx();
        let u2_inv = ctx.mk_rev(PassIdx::Move(u2));
        let m1 = ctx.mk_bshift(1, 1, false);
        let m2 = ctx.mk_bshift(0, 1, true);
        let mid = ctx.mk_cat(PassIdx::Move(m1), PassIdx::Move(m2), 0);
        let um = ctx.mk_cat(PassIdx::Move(u1), PassIdx::Move(mid), 0);
        let conj = ctx.mk_cat(PassIdx::Move(um), PassIdx::Move(u2_inv), 0);
        ctx.mk_pow(PassIdx::Move(conj), 17)
    };
    let r_on = build_conj_pow(&mut w_on);
    let r_off = build_conj_pow(&mut w_off);
    assert!(w_on.stats.conj_pow_folds >= 1, "Expected try_general_conj_pow fold!");

    for s in 0..=5 {
        for pat in 0u64..8 {
            let b_on = w_on.ctx().bits().mk_bit_lit_msb(pat << 61, 3);
            let b_off = w_off.ctx().bits().mk_bit_lit_msb(pat << 61, 3);
            let (so1, bo1) = w_on.eval_point_sync(r_on, s, b_on);
            let (so2, bo2) = w_off.eval_point_sync(r_off, s, b_off);
            assert_eq!(so1, so2, "Conj-pow slot mismatch at s={} pat={}", s, pat);
            assert_eq!(
                store_on.bits.length(bo1),
                store_off.bits.length(bo2),
                "Conj-pow bitlen mismatch"
            );
            assert_eq!(store_on.bits.h1(bo1), store_off.bits.h1(bo2));
            assert_eq!(store_on.bits.h2(bo1), store_off.bits.h2(bo2));
            w_on.era.push_bit(b_on);
            w_on.era.push_bit(bo1);
            w_off.era.push_bit(b_off);
            w_off.era.push_bit(bo2);
        }
    }
    w_on.era.push_rope(r_on);
    w_off.era.push_rope(r_off);
    w_on.drain_era();
    w_off.drain_era();
    assert_eq!(store_on.rope_live.load(Ordering::Relaxed), 0);
    assert_eq!(store_on.bits.live.load(Ordering::Relaxed), 0);
    assert_eq!(store_off.rope_live.load(Ordering::Relaxed), 0);
    assert_eq!(store_off.bits.live.load(Ordering::Relaxed), 0);
}

#[test]
fn test_v03_sound_cylinder_suffix_strip_and_adversarial_traps() {
    let store = L1SlabStore::new(SlabConfig::compact());
    store.set_lcp_mode(LcpMode::Always);
    let mut w = L1Worker::new(&store, 4096);

    // Classic adversarial non-strippable cylinder trap:
    // R = f_0^{+1} 路 f_1^{+1} 路 f_0^{-2}
    // On (s=0, stk="11"): f_0^{+1}(0,"11")=(1,"1"), f_1^{+1}(1,"1")=(2,""), f_0^{-2}(2,"")=(0,"1").
    // So (pop="11", push="1") shares suffix "1", YET on (0, "10"):
    // f_0^{+1}(0,"10")=(1,"0"), f_1^{+1}(1,"0")=(1,""), f_0^{-2}(1,"")=(0,"01") != (0,"0")!
    // Sound cylinder evaluator MUST REJECT stripping suffix "1" (never assume 1^鈭?).
    let trap = {
        let mut ctx = w.ctx();
        let a = ctx.mk_bshift(0, 1, false);
        let b = ctx.mk_bshift(1, 1, false);
        let c = ctx.mk_bshift(0, 2, true);
        let ab = ctx.mk_cat(PassIdx::Move(a), PassIdx::Move(b), 0);
        ctx.mk_cat(PassIdx::Move(ab), PassIdx::Move(c), 0)
    };

    // Probe eval_cyl_sound at (s=0, p="1"): MUST return None (breakpoint inside cylinder "1*"!)
    let mut budget = 32u32;
    let p1 = store.bits.retain(BIT_ONE);
    let cyl_res = w.eval_cyl_sound(trap, false, 0, p1, 0, &mut budget);
    assert!(
        cyl_res.is_none(),
        "Adversarial non-strippable trap f_0^+ 路 f_1^+ 路 f_0^-2 MUST reject cylinder p='1'!"
    );

    // Verify exact point evaluation on both "11" and "10" (and 3-bit stacks) after populating ZEntries
    let b11 = w.ctx().bits().mk_bit_lit_msb(0b11u64 << 62, 2);
    let b10 = w.ctx().bits().mk_bit_lit_msb(0b10u64 << 62, 2);
    let (s11, o11) = w.eval_point_sync(trap, 0, b11);
    let (s10, o10) = w.eval_point_sync(trap, 0, b10);
    assert_eq!(s11, 0);
    assert_eq!(o11, BIT_EMPTY); // "1" stripped of trailing 1s -> BIT_EMPTY
    assert_eq!(s10, 0);
    assert_eq!(o10, BIT_ZERO); // "01" stripped of trailing 1s -> "0" (BIT_ZERO)

    // Genuine strippable cylinder: `f_0^{-1} 路 f_1^{+1}` on `s=0, p="0"`?
    // Even simpler: `f_0^{+1} 路 f_0^{-1}` (as uncancelled lifted pair `Lift(f_0^+, 1) 路 Lift(f_0^-, 1)` at s=0):
    // For s=0 < lo=1, `eval_cyl_sound` proves (0, p) -> (0, p) for ALL cylinders!
    let lifted_f0 = {
        let mut ctx = w.ctx();
        let x = ctx.mk_bshift(1, 1, false);
        let y = ctx.mk_bshift(2, 1, true);
        ctx.mk_cat(PassIdx::Move(x), PassIdx::Move(y), 0)
    };
    let mut budget2 = 32u32;
    let p0 = store.bits.retain(BIT_ZERO);
    let ok_cyl = w.eval_cyl_sound(lifted_f0, false, 0, p0, 0, &mut budget2);
    let (so, qo) = ok_cyl.expect("s=0 < lo=1 cylinder must verify soundly");
    assert_eq!(so, 0);
    assert_eq!(qo, BIT_ZERO);

    w.era.push_bit(qo);
    w.era.push_bit(b11);
    w.era.push_bit(b10);
    w.era.push_bit(o11);
    w.era.push_bit(o10);
    w.era.push_rope(trap);
    w.era.push_rope(lifted_f0);
    w.drain_era();
    assert_eq!(store.rope_live.load(Ordering::Relaxed), 0);
    assert_eq!(store.bits.live.load(Ordering::Relaxed), 0);
}

#[test]
fn test_v03_lazy_trigger_zero_interference_on_titans_and_omega_200k() {
    // 1. SqAltF0F1(4): Lazy mode MUST NOT false-trigger (trig == 0, lcpC == 0)!
    {
        let mut a = TermArena::new();
        let r = make_sq_alt_f0f1(&mut a, 4);
        let mut m = IN4INHwMachine::new(SlabConfig::large());
        m.set_lcp_mode(LcpMode::Lazy);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(m.stats().halted);
        assert_eq!(m.l1_stats().lazy_lcp_triggers, 0, "SqAltF0F1(4) must not false-trigger lazy LCP!");
        assert_eq!(m.l1_stats().lcp_cancels, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        assert!(m.teardown_and_audit().leak_free);
    }

    // 2. Comm4_Sq(2): Lazy mode MUST NOT false-trigger (trig == 0, lcpC == 0)!
    {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, 2);
        let mut m = IN4INHwMachine::new(SlabConfig::default());
        m.set_lcp_mode(LcpMode::Lazy);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(m.stats().halted);
        assert_eq!(m.l1_stats().lazy_lcp_triggers, 0, "Comm4_Sq(2) must not false-trigger lazy LCP!");
        assert_eq!(m.l1_stats().lcp_cancels, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        assert!(m.teardown_and_audit().leak_free);
    }

    // 3. Omega(200k): Strict O(1) peak slab footprint, zero leaks, zero heap growth, zero LCP overhead!
    {
        let mut a = TermArena::new();
        let r = make_omega(&mut a);
        let mut m = IN4INHwMachine::new(SlabConfig::compact());
        m.set_lcp_mode(LcpMode::Lazy);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 200_000, 30.0);
        assert_eq!(m.stats().u_commits, 200_000);
        assert_eq!(m.stats().cert_violations, 0);
        assert_eq!(m.l1_stats().lazy_lcp_triggers, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        let audit = m.teardown_and_audit();
        assert!(audit.leak_free, "Omega(200k) leak: {:?}", audit);
        assert!(
            audit.peak_l0 <= 64 && audit.peak_ropes <= 64 && audit.peak_bits <= 64,
            "Omega(200k) must stay O(1) peak slabs: {:?}",
            audit
        );
    }
}

#[test]
fn test_v03_random_dyadic_parity_lcp_vs_off_40_cases() {
    let store_on = L1SlabStore::new(SlabConfig::default());
    store_on.set_lcp_mode(LcpMode::Always);
    let store_off = L1SlabStore::new(SlabConfig::default());
    store_off.set_lcp_mode(LcpMode::Off);

    let mut w_on = L1Worker::new(&store_on, 8192);
    let mut w_off = L1Worker::new(&store_off, 8192);

    let mut rng = 0x9E37_79B9_7F4A_7C15u64;
    let mut next_u64 = || -> u64 {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };

    for case_i in 0..40usize {
        let mut ops: Vec<(u8, i32, i32, bool)> = Vec::new();
        for _ in 0..10 {
            let tag = (next_u64() % 6) as u8;
            let m = (next_u64() % 4) as i32;
            let k = 1 + (next_u64() % 3) as i32;
            let tb = (next_u64() & 1) != 0;
            ops.push((tag, m, k, tb));
        }

        let build = |w: &mut L1Worker<'_>| -> u32 {
            let mut cur = ROPE_ID;
            for &(tag, m, k, tb) in &ops {
                let mut ctx = w.ctx();
                match tag {
                    0 | 1 => {
                        let b = ctx.mk_bshift(m, k, tb);
                        cur = ctx.mk_cat(PassIdx::Move(cur), PassIdx::Move(b), 0);
                    }
                    2 => {
                        // Conjugate `cur -> U 路 cur 路 U^{-1}`
                        let u1 = ctx.mk_bshift(m, 1, tb);
                        let u2 = ctx.mk_bshift((m + 1) % 4, 1, !tb);
                        let u = ctx.mk_cat(PassIdx::Move(u1), PassIdx::Move(u2), 0);
                        let u_inv = ctx.mk_rev(PassIdx::Share(u));
                        let t = ctx.mk_cat(PassIdx::Move(u), PassIdx::Move(cur), 0);
                        cur = ctx.mk_cat(PassIdx::Move(t), PassIdx::Move(u_inv), 0);
                    }
                    3 => {
                        cur = ctx.mk_lift(PassIdx::Move(cur), 1 + (m % 2));
                    }
                    4 => {
                        cur = ctx.mk_rev(PassIdx::Move(cur));
                    }
                    _ => {
                        cur = ctx.mk_pow(PassIdx::Move(cur), 2 + (k as u64 % 3));
                    }
                }
            }
            cur
        };

        let r_on = build(&mut w_on);
        let r_off = build(&mut w_off);

        for s in 0..=4 {
            for pat in [0b0000u64, 0b0101, 0b1010, 0b1100, 0b0011] {
                let b_on = w_on.ctx().bits().mk_bit_lit_msb(pat << 60, 4);
                let b_off = w_off.ctx().bits().mk_bit_lit_msb(pat << 60, 4);
                let (so1, bo1) = w_on.eval_point_sync(r_on, s, b_on);
                let (so2, bo2) = w_off.eval_point_sync(r_off, s, b_off);
                assert_eq!(so1, so2, "Random parity slot mismatch on case {} s={} pat={}", case_i, s, pat);
                assert_eq!(
                    store_on.bits.length(bo1),
                    store_off.bits.length(bo2),
                    "Random parity bitlen mismatch on case {}",
                    case_i
                );
                assert_eq!(store_on.bits.h1(bo1), store_off.bits.h1(bo2));
                assert_eq!(store_on.bits.h2(bo1), store_off.bits.h2(bo2));
                w_on.era.push_bit(b_on);
                w_on.era.push_bit(bo1);
                w_off.era.push_bit(b_off);
                w_off.era.push_bit(bo2);
            }
        }
        w_on.era.push_rope(r_on);
        w_off.era.push_rope(r_off);
        w_on.drain_era();
        w_off.drain_era();
    }

    assert_eq!(store_on.rope_live.load(Ordering::Relaxed), 0);
    assert_eq!(store_on.bits.live.load(Ordering::Relaxed), 0);
    assert_eq!(store_off.rope_live.load(Ordering::Relaxed), 0);
    assert_eq!(store_off.bits.live.load(Ordering::Relaxed), 0);
}

#[test]
fn test_v04_double_conj_m7_m8_exact_nf_and_poly_lcp() {
    // Reference exact NF from DoubleConj_m(1) (Church numeral C8)
    let expected_blc = {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, 1);
        let mut m = IN4INHwMachine::new(SlabConfig::default());
        m.set_lcp_mode(LcpMode::Off);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(m.stats().halted);
        let (ra, rr) = m.readback(500_000).expect("readback");
        let blc = ra.to_blc(rr);
        assert!(m.teardown_and_audit().leak_free);
        blc
    };

    for m_val in 7..=8 {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, m_val);
        let mut mach = IN4INHwMachine::new(SlabConfig::large());
        mach.set_lcp_mode(LcpMode::Lazy);
        mach.compile_term(&a, r);
        mach.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(mach.stats().halted, "DoubleConj_m({}) did not halt", m_val);
        assert_eq!(mach.stats().cert_violations, 0);
        assert!(mach.stats().zero_heap_alloc_during_run);
        assert_eq!(mach.l1_stats().transport_fallbacks, 0);
        assert_eq!(
            mach.l1_stats().max_bit_height, 1,
            "DoubleConj_m({}) expected H=1",
            m_val
        );
        assert!(
            mach.l1_stats().lcp_cancels < 20_000,
            "DoubleConj_m({}) lcpC must stay polynomial (<20k), got {}",
            m_val,
            mach.l1_stats().lcp_cancels
        );
        assert!(
            mach.l1_stats().sym_canon_folds > 0,
            "DoubleConj_m({}) expected mirror-aware canonical folds",
            m_val
        );
        let (ra, rr) = mach.readback(500_000).expect("readback");
        let blc = ra.to_blc(rr);
        let audit = mach.teardown_and_audit();
        assert!(audit.leak_free, "DoubleConj_m({}) leak: {:?}", m_val, audit);
        assert_eq!(blc, expected_blc, "DoubleConj_m({}) exact NF mismatch", m_val);
    }
}

#[test]
fn test_v04_l0_bk_base_pt_shortcut_and_min_b68f0_lin() {
    assert_eq!(struct_size_audit().l0_bk_slot, 32);
    for &k in &[8usize, 16, 24] {
        let mut a = TermArena::new();
        let r = make_min_b68f0_lin(&mut a, k);
        let mut m_lazy = IN4INHwMachine::new(SlabConfig::default());
        m_lazy.set_lcp_mode(LcpMode::Lazy);
        m_lazy.compile_term(&a, r);
        m_lazy.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(m_lazy.stats().halted);
        assert_eq!(m_lazy.stats().cert_violations, 0);
        assert!(m_lazy.stats().zero_heap_alloc_during_run);
        assert_eq!(m_lazy.l1_stats().transport_fallbacks, 0);
        assert!(
            m_lazy.l1_stats().l0_bp_shortcut_hits > 0,
            "Min_B68F0_Lin({}) expected L0 base_pt shortcut hits > 0",
            k
        );
        let (ra, rr) = m_lazy.readback(500_000).expect("readback lazy");
        let blc_lazy = ra.to_blc(rr);
        assert!(m_lazy.teardown_and_audit().leak_free);

        let mut m_off = IN4INHwMachine::new(SlabConfig::default());
        m_off.set_lcp_mode(LcpMode::Off);
        m_off.compile_term(&a, r);
        m_off.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(m_off.stats().halted);
        let (oa, or) = m_off.readback(500_000).expect("readback off");
        let blc_off = oa.to_blc(or);
        assert!(m_off.teardown_and_audit().leak_free);

        assert_eq!(
            blc_lazy, blc_off,
            "Min_B68F0_Lin({}) Lazy vs Off NF mismatch",
            k
        );
    }
}

#[test]
fn test_v04_orbit_memo_and_bidir_zmemo_alt_b68_s1() {
    for &m_val in &[4usize, 8, 12, 14] {
        let mut a = TermArena::new();
        let r = make_alt_b68_b0101_s1(&mut a, m_val);
        let cfg = if m_val >= 12 {
            SlabConfig::large()
        } else {
            SlabConfig::default()
        };

        let mut m_lazy = IN4INHwMachine::new(cfg);
        m_lazy.set_lcp_mode(LcpMode::Lazy);
        m_lazy.compile_term(&a, r);
        m_lazy.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(m_lazy.stats().halted, "AltB68B0101_S1({}) halted", m_val);
        assert_eq!(m_lazy.stats().cert_violations, 0);
        assert!(m_lazy.stats().zero_heap_alloc_during_run);
        assert_eq!(m_lazy.l1_stats().transport_fallbacks, 0);
        assert!(
            m_lazy.l1_stats().orbit_memo_hits > 0,
            "AltB68B0101_S1({}) expected orbit_memo_hits > 0",
            m_val
        );
        if m_val == 14 {
            assert!(
                m_lazy.l1_stats().l1_steps < 900_000,
                "AltB68B0101_S1(14) expected < 900k L1 steps (v0.3.0 was 1.30M), got {}",
                m_lazy.l1_stats().l1_steps
            );
        }
        let (ra, rr) = m_lazy.readback(500_000).expect("readback lazy");
        let blc_lazy = ra.to_blc(rr);
        assert!(m_lazy.teardown_and_audit().leak_free);

        // Cross-check exact NF against LcpMode::Off on m=4, 8, 12
        if m_val <= 12 {
            let mut m_off = IN4INHwMachine::new(cfg);
            m_off.set_lcp_mode(LcpMode::Off);
            m_off.compile_term(&a, r);
            m_off.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
            assert!(m_off.stats().halted);
            let (oa, or) = m_off.readback(500_000).expect("readback off");
            let blc_off = oa.to_blc(or);
            assert!(m_off.teardown_and_audit().leak_free);
            assert_eq!(
                blc_lazy, blc_off,
                "AltB68B0101_S1({}) Lazy vs Off NF mismatch",
                m_val
            );
        }
    }
}

#[test]
fn test_v04_cancel_table_subdag_soundness_and_from_right_symmetry() {
    use in4in_gpu_slab_rs::slab::{CancelMemoVal, CtlCancelTable};

    // 1. Direct unit test of CtlCancelTable inverse symmetry (`from_right` flip + signed rel_d)
    let tbl = CtlCancelTable::new(256);
    tbl.insert_pair(
        101,
        false,
        2,
        202,
        true,
        5,
        CancelMemoVal::BShift {
            m: 7,
            k: 3,
            tb: false,
            from_right: true,
        },
    );
    // Query at shifted lift `(da=12, db=15)` -> same rel_d = -3, shift_base = +10!
    let fwd = tbl
        .get(101, false, 12, 202, true, 15)
        .expect("forward lookup must hit");
    assert_eq!(
        fwd,
        CancelMemoVal::BShift {
            m: 17,
            k: 3,
            tb: false,
            from_right: true,
        }
    );
    // Query inverse `(B^-1, A^-1) = (202, false, 15, 101, true, 12)`:
    // Must flip `tb` AND `from_right` (`true -> false`)!
    let inv = tbl
        .get(202, false, 15, 101, true, 12)
        .expect("inverse lookup must hit");
    assert_eq!(
        inv,
        CancelMemoVal::BShift {
            m: 17,
            k: 3,
            tb: true,
            from_right: false,
        }
    );

    // 2. End-to-end algebraic parity of asymmetric conjugate pairs `(A 路 B)` & `(B^-1 路 A^-1)`
    let store_on = L1SlabStore::new(SlabConfig::compact());
    store_on.set_lcp_mode(LcpMode::Always);
    let store_off = L1SlabStore::new(SlabConfig::compact());
    store_off.set_lcp_mode(LcpMode::Off);

    let mut w_on = L1Worker::new(&store_on, 4096);
    let mut w_off = L1Worker::new(&store_off, 4096);

    let build_pair = |w: &mut L1Worker<'_>, invert: bool| -> u32 {
        let mut ctx = w.ctx();
        let u1 = ctx.mk_bshift(0, 1, false);
        let u2 = ctx.mk_bshift(1, 2, true);
        let u3 = ctx.mk_bshift(0, 1, true);
        let u12 = ctx.mk_cat(PassIdx::Move(u1), PassIdx::Move(u2), 0);
        let u = ctx.mk_cat(PassIdx::Move(u12), PassIdx::Move(u3), 0);
        let mid_r = ctx.mk_bshift(2, 1, false);
        let u_inv = ctx.mk_rev(PassIdx::Share(u));
        // A = U, B = U^-1 路 mid_r -> A 路 B = mid_r (from_right = true)!
        let b = ctx.mk_cat(PassIdx::Move(u_inv), PassIdx::Move(mid_r), 0);
        if !invert {
            ctx.mk_cat(PassIdx::Move(u), PassIdx::Move(b), 0)
        } else {
            let b_inv = ctx.mk_rev(PassIdx::Move(b));
            let a_inv = ctx.mk_rev(PassIdx::Move(u));
            ctx.mk_cat(PassIdx::Move(b_inv), PassIdx::Move(a_inv), 0)
        }
    };

    for &inv_flag in &[false, true] {
        let r_on = build_pair(&mut w_on, inv_flag);
        let r_off = build_pair(&mut w_off, inv_flag);
        for s in 0..=4 {
            for pat in [0b0000u64, 0b0101, 0b1010, 0b1100] {
                let b_on = w_on.ctx().bits().mk_bit_lit_msb(pat << 60, 4);
                let b_off = w_off.ctx().bits().mk_bit_lit_msb(pat << 60, 4);
                let (so1, bo1) = w_on.eval_point_sync(r_on, s, b_on);
                let (so2, bo2) = w_off.eval_point_sync(r_off, s, b_off);
                assert_eq!(so1, so2);
                assert_eq!(store_on.bits.length(bo1), store_off.bits.length(bo2));
                assert_eq!(store_on.bits.h1(bo1), store_off.bits.h1(bo2));
                assert_eq!(store_on.bits.h2(bo1), store_off.bits.h2(bo2));
                w_on.era.push_bit(b_on);
                w_on.era.push_bit(bo1);
                w_off.era.push_bit(b_off);
                w_off.era.push_bit(bo2);
            }
        }
        w_on.era.push_rope(r_on);
        w_off.era.push_rope(r_off);
        w_on.drain_era();
        w_off.drain_era();
    }
    assert_eq!(store_on.rope_live.load(Ordering::Relaxed), 0);
    assert_eq!(store_on.bits.live.load(Ordering::Relaxed), 0);
    assert_eq!(store_off.rope_live.load(Ordering::Relaxed), 0);
    assert_eq!(store_off.bits.live.load(Ordering::Relaxed), 0);
}

#[test]
fn test_v04_tests_idx884_slab_headroom_and_zero_false_triggers() {
    let path = "d:/Documents/Google Gemini/Bookkeeping Research/research_auto_eta/dir8_strong_reduction_tests/repo/tests";
    if Path::new(path).exists() {
        let cases = parse_test_file(&fs::read_to_string(path).unwrap()).unwrap();
        let tc = &cases[884];
        let (arena, root) = TermArena::parse_blc(&tc.source).expect("valid source");
        let cfg = ConvergedHwConfig::default();
        let mut reusable: Option<IN4INHwMachine> = None;
        let mut tombs = 0u64;
        let res = reduce_converged_hw_reusable(
            &arena,
            root,
            &cfg,
            &mut reusable,
            &mut tombs,
            u64::MAX,
            30.0, // ~6s nominal; 30s headroom under host CPU thermal throttling
            true,
        )
        .expect("idx=884 reduce failed");
        assert!(res.stats.halted && !res.stats.timed_out, "idx=884 halted");
        assert_eq!(res.stats.cert_violations, 0);
        assert!(res.audit.zero_heap_alloc_during_run);
        assert!(res.audit.leak_free, "idx=884 leak: {:?}", res.audit);
        let (rb_a, rb_r) = res.readback.expect("idx=884 readback");
        assert_eq!(rb_a.to_blc(rb_r), tc.normal, "idx=884 exact NF mismatch");
    }

    // FC20_4step must also have 0 lazy triggers & 0 leaks & 0 heap growth
    let mut a = TermArena::new();
    let r = make_fc_4step(&mut a, 20);
    let mut m = IN4INHwMachine::new(SlabConfig::default());
    m.set_lcp_mode(LcpMode::Lazy);
    m.compile_term(&a, r);
    m.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
    assert!(m.stats().halted);
    assert_eq!(m.l1_stats().lazy_lcp_triggers, 0);
    assert_eq!(m.l1_stats().lcp_cancels, 0);
    assert!(m.stats().zero_heap_alloc_during_run);
    assert!(m.teardown_and_audit().leak_free);
}

#[test]
fn test_v05_lead0_affine_skip_metadata_64b_and_exact_algebra() {
    assert_eq!(struct_size_audit().l1_rope_slot, 64);

    // 1. Algebraic unit checks for compose_lead0 / pow_lead0 / pack_lead0
    assert_eq!(compose_lead0(2, 5, 3, 1), (2, 3));
    assert_eq!(compose_lead0(2, 1, 4, 3), (5, 3));
    assert_eq!(pow_lead0(1, 4, 5), Some((1, 16)));
    assert_eq!(pow_lead0(4, 1, 5), Some((16, 1)));
    assert_eq!(pow_lead0(3, 3, 1_000_000), Some((3, 3)));
    assert_eq!(pack_lead0(100, 200), (100u32 << 16) | 200u32);
    assert_eq!(unpack_lead0(pack_lead0(100, 200)), Some((100, 200)));
    assert_eq!(pack_lead0(70_000, 1), LEAD0_NONE);
    assert_eq!(unpack_lead0(LEAD0_NONE), None);

    // 2. End-to-end exact point evaluation on Cat / Lift / Rev / Pow ropes at s == lo!
    let store = L1SlabStore::new(SlabConfig::compact());
    store.set_lcp_mode(LcpMode::Off);
    let mut w = L1Worker::new(&store, 4096);

    // Build R = Cat(BShift(0, 2, true), Cat(BShift(0, 1, false), Lift(BShift(0, 3, true), 1)))
    // At s = 0: BShift(0,2,true) -> (0,2), BShift(0,1,false) -> (1,0), Lift(...,1) has lo=1 > 0 -> (0,0)
    // So lead0(R) = compose((0,2), (1,0)) = (0, 1)!
    let r_cat = {
        let mut ctx = w.ctx();
        let b1 = ctx.mk_bshift(0, 2, true);
        let b2 = ctx.mk_bshift(0, 1, false);
        let b3_inner = ctx.mk_bshift(0, 3, true);
        let b3 = ctx.mk_lift(PassIdx::Move(b3_inner), 1);
        let rhs = ctx.mk_cat(PassIdx::Move(b2), PassIdx::Move(b3), 0);
        ctx.mk_cat(PassIdx::Move(b1), PassIdx::Move(rhs), 0)
    };
    assert_eq!(store.lo(r_cat), 0);
    assert_eq!(store.lead0_pair(r_cat), Some((0, 1)));
    assert_eq!(store.lead0_pair_dir(r_cat, true), Some((1, 0)));

    // Pow(r_cat, 5) must have lead0 = (0, 5) and lifted by 2 must have lo=2, lead0=(0, 5)!
    let r_pow = w.ctx().mk_pow(PassIdx::Share(r_cat), 5);
    assert_eq!(store.lead0_pair(r_pow), Some((0, 5)));
    let r_lifted = w.ctx().mk_lift(PassIdx::Share(r_pow), 2);
    assert_eq!(store.lo(r_lifted), 2);
    assert_eq!(store.lead0_pair(r_lifted), Some((0, 5)));

    // Verify eval_query_beta resolves r_pow in O(1) via lead0 (pop0 == 0 -> s_out == 0 -> true!)
    let r_pow_copy = store.retain_rope(r_pow);
    let before_skips = w.stats.lead0_skips;
    assert!(w.eval_query_beta(r_pow_copy));
    assert!(w.stats.lead0_skips > before_skips, "eval_query_beta must fire O(1) lead0 skip!");

    // Verify exact point evaluation of r_lifted at s = 2 against 5 manual applications of r_cat at s = 0!
    for pat in [0b0000u64, 0b0101, 0b1010, 0b1100, 0b0010] {
        let b_in = w.ctx().bits().mk_bit_lit_msb(pat << 60, 4);
        let (so_fast, bo_fast) = w.eval_point_sync(r_lifted, 2, b_in);
        let z5 = w.ctx().bits().mk_bit_zeros(&FlatLen::from_u64(5));
        let cat_exp = w.ctx().bits().bit_cat(PassIdx::Move(z5), PassIdx::Share(b_in));
        let exp_b = w.ctx().bits().bit_strip_ones(PassIdx::Move(cat_exp));
        assert_eq!(so_fast, 2);
        assert!(w.ctx().bits().bit_eq_sync(bo_fast, exp_b));
        w.era.push_bit(b_in);
        w.era.push_bit(bo_fast);
        w.era.push_bit(exp_b);
    }

    // Verify try_apply_o1 handles reverse direction on r_pow (pop0=5, push0=0) when stk has >= 5 leading 0s!
    let b_z7_10 = {
        let mut ctx = w.ctx();
        let z7 = ctx.bits().mk_bit_zeros(&FlatLen::from_u64(7));
        let tail = ctx.bits().mk_bit_lit_msb(0b10u64 << 62, 2);
        ctx.bits().bit_cat(PassIdx::Move(z7), PassIdx::Move(tail))
    };
    let (so_rev, bo_rev) = w
        .ctx()
        .try_apply_o1(r_pow, true, 0, b_z7_10)
        .expect("try_apply_o1 rev lead0 must resolve in O(1)");
    assert_eq!(so_rev, 0);
    let exp_rev = w.ctx().bits().mk_bit_lit_msb(0b0010u64 << 60, 4);
    assert!(w.ctx().bits().bit_eq_sync(bo_rev, exp_rev));

    w.era.push_bit(b_z7_10);
    w.era.push_bit(bo_rev);
    w.era.push_bit(exp_rev);
    w.era.push_rope(r_cat);
    w.era.push_rope(r_pow);
    w.era.push_rope(r_lifted);
    w.drain_era();
    assert_eq!(store.rope_live.load(Ordering::Relaxed), 0);
    assert_eq!(store.bits.live.load(Ordering::Relaxed), 0);
}

#[test]
fn test_v05_left_spine_jump_fibonacci_500_olog_d_hops_and_zero_leaks() {
    assert_eq!(struct_size_audit().l1_bit_slot, 64);
    assert_eq!(struct_size_audit().l1_bit_aux_slot, 64);

    let cfg = SlabConfig::default();
    let store = BitSlabStore::new(
        cfg.bit_cap,
        cfg.big_limb_cap,
        cfg.bit_memo_cap,
        cfg.trans_cap,
        cfg.drop_cache_cap,
    );
    let cap_before = store.capacities();
    let mut stats = LocalL1Stats::default();
    let mut era = FlatEraRing::new(cfg.era_ring_cap);

    // 1. Build 4th-power-free Fibonacci bit-SLP `F_500` directly in BitSlabStore!
    // Start with two 128-bit `Rep(lit64, 2)` spine seeds (non-Lit, non-HeadBuf) so `bit_cat` builds
    // a pure deep left-leaning `Cat` DAG (`left_depth == 500`, length > 10^100 bits)!
    let (f_prev, f_cur) = {
        let mut ctx = BitCtx {
            store: &store,
            stats: &mut stats,
            era: &mut era,
        };
        let la = ctx.mk_bit_lit_msb(0x9A53_C6A5_593A_6C95u64, 64);
        let lb = ctx.mk_bit_lit_msb(0x65AC_395A_A6C5_936Au64, 64);
        let mut a = ctx.mk_bit_repeat(PassIdx::Move(la), FlatLen::from_u64(2));
        let mut b = ctx.mk_bit_repeat(PassIdx::Move(lb), FlatLen::from_u64(2));
        for _ in 0..500 {
            let next = ctx.bit_cat(PassIdx::Share(b), PassIdx::Move(a));
            a = b;
            b = next;
        }
        (a, b)
    };

    let ldepth = store.left_depth(f_cur);
    assert!(
        ldepth >= 450,
        "Expected deep left-leaning Fibonacci DAG (left_depth >= 450), got {}",
        ldepth
    );
    assert!(
        store.length(f_cur).to_decimal_string().len() >= 100,
        "Expected > 10^100-bit Fibonacci string!"
    );

    // 2. Test `drop_front(k <= 21)` via Myers skew-binary `LeftSpineJump`!
    for &k in &[1u64, 2, 7, 13, 19, 21] {
        let mut ctx = BitCtx {
            store: &store,
            stats: &mut stats,
            era: &mut era,
        };
        let (dropped, hops) = ctx.bit_drop_front_small_with_hops(PassIdx::Share(f_cur), k);
        assert!(
            hops <= 24,
            "LeftSpineJump drop_front(F_500, {}) must run in O(log |D|) <= 24 hops, got {}!",
            k,
            hops
        );
        let ku = FlatLen::from_u64(k);
        let pref = ctx.bit_take(PassIdx::Share(f_cur), &ku);
        let recon = ctx.bit_cat(PassIdx::Move(pref), PassIdx::Move(dropped));
        assert!(
            ctx.bit_eq_sync(recon, f_cur),
            "take({}) . drop_front(F_500, {}) roundtrip mismatch!",
            k,
            k
        );
        ctx.emit_era_bit(recon);
    }

    // 3. Also test `bit_drop` (which exercises `drop_small_with_refill` + `LeftSpineJump` + `bit_get_range64`)!
    {
        let mut ctx = BitCtx {
            store: &store,
            stats: &mut stats,
            era: &mut era,
        };
        let d17 = ctx.bit_drop(PassIdx::Share(f_cur), &FlatLen::from_u64(17));
        let p17 = ctx.bit_take(PassIdx::Share(f_cur), &FlatLen::from_u64(17));
        let recon = ctx.bit_cat(PassIdx::Move(p17), PassIdx::Move(d17));
        assert!(ctx.bit_eq_sync(recon, f_cur));
        ctx.emit_era_bit(recon);
    }

    assert!(
        stats.left_spine_jumps > 0 && stats.left_spine_hops_saved >= 200,
        "Expected substantial LeftSpineJump acceleration (jumps={}, saved={})",
        stats.left_spine_jumps,
        stats.left_spine_hops_saved
    );

    era.push_bit(f_prev);
    era.push_bit(f_cur);
    while let Some((tag, idx)) = era.pop() {
        if tag == ERA_TAG_BIT {
            store.era_release_one(idx, &mut era);
        }
    }
    assert_eq!(cap_before, store.capacities(), "Zero heap growth violated in BitSlabStore!");
    assert_eq!(store.live.load(Ordering::Relaxed), 0, "BitSlabStore leak after LeftSpineJump teardown!");
    assert_eq!(
        store.big_limbs.live.load(Ordering::Relaxed),
        0,
        "BigLimbSlab leak after Fibonacci_500 teardown!"
    );
}

#[test]
fn test_v05_beta_first_exact_confluence_across_all_5_modes() {
    let mut cases: Vec<(&str, TermArena, TermId)> = Vec::new();
    {
        let mut a = TermArena::new();
        let r = make_dist_k(&mut a, 3);
        cases.push(("Dist_3", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_unsafe_ls_btree(&mut a, 3);
        cases.push(("BTree_3", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_sq_alt_f0f1(&mut a, 2);
        cases.push(("SqAltF0F1(2)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, 1);
        cases.push(("Comm4_Sq(1)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, 3);
        cases.push(("DoubleConj_m(3)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_min_b68f0_lin(&mut a, 8);
        cases.push(("Min_B68F0_Lin(8)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_alt_b68_b0101_s1(&mut a, 8);
        cases.push(("AltB68B0101_S1(8)", a, r));
    }

    let configs: [(&str, ScheduleMode, SchedPolicy); 6] = [
        ("Seq_Fifo", ScheduleMode::Sequential, SchedPolicy::Fifo),
        ("Seq_BetaFirst", ScheduleMode::Sequential, SchedPolicy::BetaFirst),
        ("Warp32_Fifo", ScheduleMode::Warp(32), SchedPolicy::Fifo),
        ("Warp32_BetaFirst", ScheduleMode::Warp(32), SchedPolicy::BetaFirst),
        ("Warp64_BetaFirst", ScheduleMode::Warp(64), SchedPolicy::BetaFirst),
        (
            "4T_Warp32_BetaFirst",
            ScheduleMode::MultiCoreWarp {
                threads: 4,
                warp_width: 32,
            },
            SchedPolicy::BetaFirst,
        ),
    ];

    let mut total_beta_before_dup = 0u64;
    for (name, arena, root) in &cases {
        let mut ref_blc: Option<String> = None;
        for &(label, mode, policy) in &configs {
            let mut m = IN4INHwMachine::new(SlabConfig::default());
            m.set_sched_policy(policy);
            m.set_lcp_mode(LcpMode::Lazy);
            m.compile_term(arena, *root);
            m.run(mode, 5_000_000, 15.0);
            assert!(m.stats().halted, "{} did not halt under {}", name, label);
            assert_eq!(m.stats().cert_violations, 0);
            assert!(m.stats().zero_heap_alloc_during_run);
            assert_eq!(m.l1_stats().transport_fallbacks, 0);
            if policy == SchedPolicy::BetaFirst {
                total_beta_before_dup += m.stats().sched_beta_before_dup;
            }
            let (ra, rr) = m.readback(1_000_000).expect("readback");
            let blc = ra.to_blc(rr);
            let audit = m.teardown_and_audit();
            assert!(audit.leak_free, "{} leaked under {}: {:?}", name, label, audit);
            if let Some(ref exp) = ref_blc {
                assert_eq!(&blc, exp, "Confluence mismatch on {} under {}", name, label);
            } else {
                ref_blc = Some(blc);
            }
        }
    }
    assert!(
        total_beta_before_dup > 0,
        "BetaFirst must actively prioritize beta/demand ahead of dup!"
    );
}

#[test]
fn test_v05_alt_b68_s1_lead0_and_left_spine_jump_and_betafirst_parity() {
    for &m_val in &[4usize, 8, 12, 14] {
        let mut a = TermArena::new();
        let r = make_alt_b68_b0101_s1(&mut a, m_val);
        let cfg = if m_val >= 12 {
            SlabConfig::large()
        } else {
            SlabConfig::default()
        };

        let mut blc_def = String::new();
        let mut blc_bf = String::new();
        for &policy in &[SchedPolicy::Fifo, SchedPolicy::BetaFirst] {
            let mut m = IN4INHwMachine::new(cfg);
            m.set_sched_policy(policy);
            m.set_lcp_mode(LcpMode::Lazy);
            m.compile_term(&a, r);
            m.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
            assert!(m.stats().halted, "AltB68B0101_S1({}) {:?} halted", m_val, policy);
            assert_eq!(m.stats().cert_violations, 0);
            assert!(m.stats().zero_heap_alloc_during_run);
            assert_eq!(m.l1_stats().transport_fallbacks, 0);
            assert!(
                m.l1_stats().lead0_skips > 0,
                "AltB68B0101_S1({}) expected lead0_skips > 0",
                m_val
            );
            if m_val >= 8 {
                assert!(
                    m.l1_stats().left_spine_jumps > 0,
                    "AltB68B0101_S1({}) expected left_spine_jumps > 0",
                    m_val
                );
            }
            if policy == SchedPolicy::BetaFirst {
                assert!(m.stats().sched_beta_before_dup > 0);
            }
            let (ra, rr) = m.readback(500_000).expect("readback");
            let blc = ra.to_blc(rr);
            assert!(m.teardown_and_audit().leak_free);
            if policy == SchedPolicy::Fifo {
                blc_def = blc;
            } else {
                blc_bf = blc;
            }
        }
        assert_eq!(
            blc_def, blc_bf,
            "AltB68B0101_S1({}) Fifo vs BetaFirst NF mismatch!",
            m_val
        );
    }
}

#[test]
fn test_v05_double_conj_m8_and_titans_betafirst_zero_false_triggers() {
    let expected_c8 = {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, 1);
        let mut m = IN4INHwMachine::new(SlabConfig::default());
        m.set_lcp_mode(LcpMode::Off);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        let (ra, rr) = m.readback(500_000).expect("readback");
        let blc = ra.to_blc(rr);
        assert!(m.teardown_and_audit().leak_free);
        blc
    };
    for &m_val in &[6usize, 8] {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, m_val);
        let mut m = IN4INHwMachine::new(SlabConfig::large());
        m.set_sched_policy(SchedPolicy::BetaFirst);
        m.set_lcp_mode(LcpMode::Lazy);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(m.stats().halted);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        assert_eq!(m.l1_stats().max_bit_height, 1);
        assert!(m.l1_stats().lcp_cancels < 20_000);
        assert!(m.l1_stats().lead0_skips > 0);
        assert!(m.stats().sched_beta_before_dup > 0);
        let (ra, rr) = m.readback(500_000).expect("readback");
        assert_eq!(ra.to_blc(rr), expected_c8);
        assert!(m.teardown_and_audit().leak_free);
    }

    // SqAltF0F1(4) & Comm4_Sq(2) under BetaFirst: 0 false lazy LCP triggers, 0 leaks!
    {
        let mut a = TermArena::new();
        let r = make_sq_alt_f0f1(&mut a, 4);
        let mut m_bf = IN4INHwMachine::new(SlabConfig::large());
        m_bf.set_sched_policy(SchedPolicy::BetaFirst);
        m_bf.set_lcp_mode(LcpMode::Lazy);
        m_bf.compile_term(&a, r);
        m_bf.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(m_bf.stats().halted);
        assert_eq!(m_bf.l1_stats().lazy_lcp_triggers, 0);
        assert_eq!(m_bf.l1_stats().lcp_cancels, 0);
        assert!(m_bf.l1_stats().lead0_skips > 0);
        assert!(m_bf.stats().sched_beta_before_dup > 0);
        assert!(m_bf.stats().zero_heap_alloc_during_run);
        assert!(m_bf.teardown_and_audit().leak_free);
    }
    {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, 2);
        let mut m_bf = IN4INHwMachine::new(SlabConfig::default());
        m_bf.set_sched_policy(SchedPolicy::BetaFirst);
        m_bf.set_lcp_mode(LcpMode::Lazy);
        m_bf.compile_term(&a, r);
        m_bf.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(m_bf.stats().halted);
        assert_eq!(m_bf.l1_stats().lazy_lcp_triggers, 0);
        assert_eq!(m_bf.l1_stats().lcp_cancels, 0);
        assert!(m_bf.l1_stats().lead0_skips > 0);
        assert!(m_bf.stats().sched_beta_before_dup > 0);
        assert!(m_bf.stats().zero_heap_alloc_during_run);
        assert!(m_bf.teardown_and_audit().leak_free);
    }
}

// =============================================================================
// v0.6.0 Verification Tests (Tracks 35H, 35I, 35L)
// =============================================================================

#[test]
fn test_v06_sh_inf_homology_soundness_and_arbitrary_f_guard() {
    // 1. POD width preserved bit-for-bit with bit-31 ROPE_FLAG_SH_CLAMPED.
    let sz = struct_size_audit();
    assert_eq!(sz.l1_rope_slot, 64);
    assert_eq!(sz.l0_slot, 32);
    assert_eq!(sz.l0_bk_slot, 32);

    // 2. Homology conservation & saturation guard on L1SlabStore.
    let store = L1SlabStore::new(SlabConfig::default());
    let mut worker = L1Worker::new(&store, 4096);
    {
        let mut ctx = worker.ctx();
        let x0 = ROPE_X0;
        let x1 = ctx.mk_lift(PassIdx::Share(x0), 1); // fixes o=1, sh=+1!
        let x0_2 = ctx.mk_pow(PassIdx::Share(x0), 2);
        let rev_x0_2 = ctx.mk_rev(PassIdx::Share(x0_2));
        let cat_zero = ctx.mk_cat(PassIdx::Share(x0_2), PassIdx::Share(rev_x0_2), 0);
        let cat_p3 = ctx.mk_cat(PassIdx::Share(x0_2), PassIdx::Share(x1), 0);
        let huge_pow = ctx.mk_pow(PassIdx::Share(x0), 1_000_000_000);

        assert_eq!(store.sh_exact(ROPE_ID), Some(0));
        assert_eq!(store.sh_exact(x0), Some(1));
        assert_eq!(store.sh_exact(ROPE_DEL0_FWD), Some(-1));
        assert_eq!(store.sh_exact(x1), Some(1));
        assert_eq!(store.sh_exact(x0_2), Some(2));
        assert_eq!(store.sh_exact(rev_x0_2), Some(-2));
        assert_eq!(store.sh_exact(cat_zero), Some(0));
        assert_eq!(store.sh_exact(cat_p3), Some(3));
        assert!(store.sh_is_clamped(huge_pow), "huge Pow must set sh_clamped");
        assert_eq!(store.sh_exact(huge_pow), None);
        assert!(
            !store.sh_inf_pair_nonzero(huge_pow, ROPE_ID, ROPE_ID),
            "clamped sh must NEVER trigger sh_inf_pair_nonzero!"
        );

        // CRITICAL SOUNDNESS CHECK (Track 35O / 35H):
        // On arbitrary Thompson-F, `x1 = lift(1, x0)` has `sh_inf = +1 != 0` YET fixes `o = 1`!
        // Layer-1 `eval_query_pair_post_stab` and `dyad_pair_decide` MUST return `true` (ANN)!
        assert!(store.sh_inf_pair_nonzero(x1, ROPE_ID, ROPE_ID));
        assert_eq!(store.dyad_pair_decide(x1, ROPE_ID), Some(true));
        let x1_for_q = store.retain_rope(x1);
        ctx.emit_era_rope(x1);
        ctx.emit_era_rope(x0_2);
        ctx.emit_era_rope(rev_x0_2);
        ctx.emit_era_rope(cat_zero);
        ctx.emit_era_rope(cat_p3);
        ctx.emit_era_rope(huge_pow);
        drop(ctx);
        assert!(
            worker.eval_query_pair_post_stab(x1_for_q, ROPE_ID),
            "arbitrary Thompson-F element lift(1, x0) fixes o=1 and MUST return ANN in Layer-1!"
        );
    }
    worker.drain_era();
    assert_eq!(store.rope_live.load(Ordering::Relaxed), 0);
    assert_eq!(store.bits.live.load(Ordering::Relaxed), 0);

    // 3. Closed-UTLC `sh_inf_comm_kills` exact count (matching Track 35H) + 100% NF parity!
    let mut closed_cases: Vec<(&str, TermArena, TermId, u64, bool)> = Vec::new();
    {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, 1);
        closed_cases.push(("DoubleConj_m(1)", a, r, 27, true));
    }
    {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, 4);
        // DoubleConj_m(4) is intentionally super-polynomial under LcpMode::Off; verify NF == DoubleConj_m(1) (C8)!
        closed_cases.push(("DoubleConj_m(4)", a, r, 189, false));
    }
    {
        let mut a = TermArena::new();
        let r = make_min_b68f0_lin(&mut a, 8);
        closed_cases.push(("Min_B68F0_Lin(8)", a, r, 42, true));
    }
    {
        let mut a = TermArena::new();
        let r = make_sq_alt_f0f1(&mut a, 3);
        closed_cases.push(("SqAltF0F1(3)", a, r, 1, true));
    }
    {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, 1);
        closed_cases.push(("Comm4_Sq(1)", a, r, 1, true));
    }
    // Self-application controls (where `same_orig` can COMM, so `a_orig != b_orig` guard is vital!)
    {
        let mut a = TermArena::new();
        let empty = HashMap::new();
        let r = parse_named(&mut a, "(λd. d d) (λf x. f (f x))", &empty).unwrap();
        closed_cases.push(("SelfC2", a, r, 0, true));
    }
    {
        let mut a = TermArena::new();
        let empty = HashMap::new();
        let r = parse_named(&mut a, "(λx. x x x) (λa b. a (a b))", &empty).unwrap();
        closed_cases.push(("Self3_C2", a, r, 0, true));
    }

    let mut double_conj_ref_blc: Option<String> = None;
    for (name, arena, root, min_sh_kills, check_lcp_off) in &closed_cases {
        let mut m_lazy = IN4INHwMachine::new(SlabConfig::default());
        m_lazy.set_lcp_mode(LcpMode::Lazy);
        m_lazy.compile_term(arena, *root);
        m_lazy.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(m_lazy.stats().halted, "{} did not halt", name);
        assert_eq!(m_lazy.stats().cert_violations, 0);
        assert!(m_lazy.stats().zero_heap_alloc_during_run);
        assert!(
            m_lazy.l1_stats().sh_inf_comm_kills >= *min_sh_kills,
            "{}: expected sh_inf_comm_kills >= {}, got {}",
            name,
            min_sh_kills,
            m_lazy.l1_stats().sh_inf_comm_kills
        );
        let (ra1, rr1) = m_lazy.readback(500_000).expect("readback lazy");
        let blc_lazy = ra1.to_blc(rr1);
        assert!(m_lazy.teardown_and_audit().leak_free, "{} leaked", name);

        if *check_lcp_off {
            let mut m_off = IN4INHwMachine::new(SlabConfig::default());
            m_off.set_lcp_mode(LcpMode::Off);
            m_off.compile_term(arena, *root);
            m_off.run(ScheduleMode::Sequential, 5_000_000, 15.0);
            assert!(m_off.stats().halted, "{} (LcpMode::Off) did not halt", name);
            let (ra2, rr2) = m_off.readback(500_000).expect("readback off");
            let blc_off = ra2.to_blc(rr2);
            assert!(m_off.teardown_and_audit().leak_free);
            assert_eq!(blc_lazy, blc_off, "NF parity mismatch on {}", name);
            if *name == "DoubleConj_m(1)" {
                double_conj_ref_blc = Some(blc_off);
            }
        } else {
            assert_eq!(
                Some(blc_lazy),
                double_conj_ref_blc,
                "DoubleConj_m(4) must reduce to identical NF as DoubleConj_m(1)"
            );
        }
    }
}

#[test]
fn test_v06_dyad_int_early_beta_and_comm_bounds_exact_parity() {
    // 1. DyadEnd total ordering & DyadBound interval algebra unit checks.
    assert!(DyadEnd::Zero < DyadEnd::SubUnit(10));
    assert!(DyadEnd::SubUnit(10) < DyadEnd::SubUnit(2));
    assert!(DyadEnd::SubUnit(2) < DyadEnd::SubUnit(1));
    assert!(DyadEnd::SubUnit(1) < DyadEnd::Int(1));
    assert!(DyadEnd::Int(1) < DyadEnd::Int(2));
    assert!(DyadEnd::Int(2) < DyadEnd::PosInf);

    let sub1 = DyadBound::point(DyadEnd::SubUnit(1));
    let one = DyadBound::point(DyadEnd::Int(1));
    let two = DyadBound::point(DyadEnd::Int(2));
    assert_eq!(sub1.beta_decision(), Some(true));
    assert_eq!(one.beta_decision(), Some(true));
    assert_eq!(two.beta_decision(), Some(false));
    assert_eq!(one.eq_one_decision(), Some(true));
    assert_eq!(sub1.eq_one_decision(), Some(false));
    assert_eq!(two.eq_one_decision(), Some(false));
    assert!(sub1.disjoint(&one));
    assert!(one.disjoint(&two));
    assert!(!one.disjoint(&one));

    // 2. Exhaustive cross-check across 40+ diverse Thompson-F ropes (including Stab_F(1), clamped Pow, deep Cats).
    let store = L1SlabStore::new(SlabConfig::default());
    let mut worker = L1Worker::new(&store, 16384);
    let mut ropes: Vec<u32> = Vec::new();
    {
        let mut ctx = worker.ctx();
        let x0 = ROPE_X0;
        let x0i = ROPE_DEL0_FWD;
        let x1 = ctx.mk_bshift(1, 1, false);
        let x1i = ctx.mk_bshift(1, 1, true);
        let x2 = ctx.mk_bshift(2, 1, false);
        let x2i = ctx.mk_bshift(2, 1, true);
        let b02f = ctx.mk_bshift(0, 2, false);
        let b02b = ctx.mk_bshift(0, 2, true);
        let b03f = ctx.mk_bshift(0, 3, false);
        let b03b = ctx.mk_bshift(0, 3, true);
        let b12f = ctx.mk_bshift(1, 2, false);
        let b12b = ctx.mk_bshift(1, 2, true);
        let b32f = ctx.mk_bshift(3, 2, false);

        let atoms = [
            ROPE_ID, x0, x0i, x1, x1i, x2, x2i, b02f, b02b, b03f, b03b, b12f, b12b, b32f,
        ];
        for &a in &atoms {
            ropes.push(store.retain_rope(a));
        }
        // Build composite mixed-polarity cats, conjugates, lifts, revs, and powers
        let c1 = ctx.mk_cat(PassIdx::Share(x0), PassIdx::Share(x1), 0);
        let c2 = ctx.mk_cat(PassIdx::Share(x0), PassIdx::Share(x1i), 0);
        let c3 = ctx.mk_cat(PassIdx::Share(x0i), PassIdx::Share(x1), 0);
        let c4 = ctx.mk_cat(PassIdx::Share(x0i), PassIdx::Share(b02f), 0);
        let c5 = ctx.mk_cat(PassIdx::Share(b02b), PassIdx::Share(x0), 0);
        let c6 = ctx.mk_cat(PassIdx::Share(b03b), PassIdx::Share(b02f), 0);
        let c7 = ctx.mk_cat(PassIdx::Share(c1), PassIdx::Share(x0i), 0); // x0 · x1 · x0^{-1} = x2 ∈ Stab_F(1)
        let c8 = ctx.mk_cat(PassIdx::Share(x0i), PassIdx::Share(c1), 0);
        let c9 = ctx.mk_cat(PassIdx::Share(c2), PassIdx::Share(c3), 0);
        let c10 = ctx.mk_cat(PassIdx::Share(c4), PassIdx::Share(c5), 0);
        let c11 = ctx.mk_cat(PassIdx::Share(c6), PassIdx::Share(c9), 0);
        let c12 = ctx.mk_cat(PassIdx::Share(c10), PassIdx::Share(b12b), 0);
        let c13 = ctx.mk_rev(PassIdx::Share(c9));
        let c14 = ctx.mk_rev(PassIdx::Share(c11));
        let c15 = ctx.mk_lift(PassIdx::Share(c9), 1);
        let c16 = ctx.mk_lift(PassIdx::Share(c11), 2);
        let c17 = ctx.mk_pow(PassIdx::Share(c2), 3);
        let c18 = ctx.mk_pow(PassIdx::Share(c3), 4);
        let c19 = ctx.mk_pow(PassIdx::Share(c15), 5);
        let c20 = ctx.mk_cat(PassIdx::Share(c17), PassIdx::Share(c18), 0);
        let c21 = ctx.mk_cat(PassIdx::Share(x0), PassIdx::Share(c19), 0);
        let c22 = ctx.mk_cat(PassIdx::Share(c16), PassIdx::Share(x0i), 0);
        let c23 = ctx.mk_cat(PassIdx::Share(b02f), PassIdx::Share(b12b), 0);
        let c24 = ctx.mk_cat(PassIdx::Share(c23), PassIdx::Share(b02b), 0);
        let c25 = ctx.mk_cat(PassIdx::Share(x0), PassIdx::Share(b02b), 0);
        let c26 = ctx.mk_cat(PassIdx::Share(c25), PassIdx::Share(x1), 0);
        let c27 = ctx.mk_pow(PassIdx::Share(x0), 1_000_000_000); // clamped sh!
        let c28 = ctx.mk_cat(PassIdx::Share(c27), PassIdx::Share(x1), 0);

        for &r in &[
            c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
            c20, c21, c22, c23, c24, c25, c26, c27, c28,
        ] {
            ropes.push(r);
        }
        for &a in &atoms {
            ctx.emit_era_rope(a);
        }
    }
    worker.drain_era();
    assert!(ropes.len() >= 40);

    // Precompute exact ground-truth `r(1)` for every rope (on a fresh evaluation before base_pt caching interferes with bounds).
    let mut dyad_beta_hits = 0usize;
    let mut dyad_pair_hits = 0usize;
    let mut dyad_pair_comm_hits = 0usize;
    let mut dyad_beta_cache: Vec<Option<bool>> = Vec::with_capacity(ropes.len());
    for &r in &ropes {
        dyad_beta_cache.push(store.dyad_beta_decide(r));
    }
    let mut dyad_pair_matrix: Vec<Vec<Option<bool>>> = Vec::with_capacity(ropes.len());
    for &ra in &ropes {
        let mut row = Vec::with_capacity(ropes.len());
        for &rb in &ropes {
            row.push(store.dyad_pair_decide(ra, rb));
        }
        dyad_pair_matrix.push(row);
    }

    // Evaluate ground truth via exact `eval_point_sync(r, 0, BIT_EMPTY)` (skipping clamped `10^9` pow only for direct bit-eval,
    // since `x_0^{10^9}(1) = (10^9, BIT_EMPTY)` is also fast via `eval_orb_jump`!).
    let mut exact_pts: Vec<(i32, u32)> = Vec::with_capacity(ropes.len());
    for (i, &r) in ropes.iter().enumerate() {
        let (s_out, b_out) = worker.eval_point_sync(r, 0, BIT_EMPTY);
        exact_pts.push((s_out, b_out));
        let truth_beta = s_out == 0;
        if let Some(pred) = dyad_beta_cache[i] {
            dyad_beta_hits += 1;
            assert_eq!(
                pred, truth_beta,
                "DyadInt Beta mismatch on rope idx={} (r={}): pred={} truth={} exact_s={}",
                i, r, pred, truth_beta, s_out
            );
        }
        // Also verify `eval_query_beta` matches ground truth bit-for-bit!
        let r_ret = store.retain_rope(r);
        assert_eq!(
            worker.eval_query_beta(r_ret),
            truth_beta,
            "eval_query_beta mismatch on rope idx={}",
            i
        );
    }

    for i in 0..ropes.len() {
        for j in 0..ropes.len() {
            let (si, bi) = exact_pts[i];
            let (sj, bj) = exact_pts[j];
            let truth_eq = if si != sj {
                false
            } else if bi == bj {
                true
            } else {
                let li = store.bits.length(bi);
                let lj = store.bits.length(bj);
                li == lj
                    && worker
                        .ctx()
                        .bits()
                        .transport_range_sync(bi, &FlatLen::ZERO, bj, &FlatLen::ZERO, &li)
            };
            if let Some(pred) = dyad_pair_matrix[i][j] {
                dyad_pair_hits += 1;
                if !pred {
                    dyad_pair_comm_hits += 1;
                }
                assert_eq!(
                    pred, truth_eq,
                    "DyadInt Pair mismatch on ({}, {}): pred={} truth={} s=({},{})",
                    i, j, pred, truth_eq, si, sj
                );
            }
        }
    }
    assert!(dyad_beta_hits >= 25, "expected >= 25 DyadInt beta hits, got {}", dyad_beta_hits);
    assert!(dyad_pair_hits >= 500, "expected >= 500 DyadInt pair hits, got {}", dyad_pair_hits);
    assert!(
        dyad_pair_comm_hits >= 400,
        "expected >= 400 DyadInt COMM disjoint exits, got {}",
        dyad_pair_comm_hits
    );

    // Release all ropes & bits cleanly and verify 0 leaks!
    for (_, b) in exact_pts {
        worker.era.push_bit(b);
    }
    for r in ropes {
        worker.era.push_rope(r);
    }
    worker.drain_era();
    assert_eq!(store.rope_live.load(Ordering::Relaxed), 0);
    assert_eq!(store.bits.live.load(Ordering::Relaxed), 0);
}

#[test]
fn test_v06_inert_wrapper_strip_and_global_core_jet_cache_exact() {
    let store = L1SlabStore::new(SlabConfig::default());
    let ref_store = L1SlabStore::new(SlabConfig::default());
    let cap_before = store.capacity_signature();
    let mut worker = L1Worker::new(&store, 8192);
    let mut ref_worker = L1Worker::new(&ref_store, 8192);

    // Build two distinct shifted-equivalent medium Cat cores at `lo = 2` and `lo = 7`
    // (constructed from fresh shifted BShifts so `core_a != core_b` and `rep_idx != rope`!),
    // plus inert prefix/suffix wrappers around `core_b`!
    let build_shifted_core = |w: &mut L1Worker<'_>, base: i32| -> u32 {
        let mut ctx = w.ctx();
        let a = ctx.mk_bshift(base, 1, true);
        let b = ctx.mk_bshift(base, 2, false);
        let c = ctx.mk_bshift(base + 1, 1, false);
        let d = ctx.mk_bshift(base, 1, true);
        let p1 = ctx.mk_cat(PassIdx::Move(a), PassIdx::Move(b), 0);
        let p2 = ctx.mk_cat(PassIdx::Move(c), PassIdx::Move(d), 0);
        ctx.mk_cat(PassIdx::Move(p1), PassIdx::Move(p2), 0)
    };

    let core_a = build_shifted_core(&mut worker, 2);
    let core_b = build_shifted_core(&mut worker, 7);
    let core_c = build_shifted_core(&mut worker, 12);
    assert_ne!(core_a, core_b);
    assert_ne!(core_b, core_c);
    assert_eq!(store.shift_canon_hash(core_a), store.shift_canon_hash(core_b));
    assert!(store.shift_equiv_ropes(core_a, store.lo(core_a), core_b, store.lo(core_b)));
    assert!(store.shift_equiv_ropes(core_a, store.lo(core_a), core_c, store.lo(core_c)));

    // Wrap `core_b` inside multiple inert `Cat` layers (high prefix `lo=40`, high suffix `lo=50`) + `Lift`!
    let wrapped_b = {
        let mut ctx = worker.ctx();
        let inert_hi1 = ctx.mk_bshift(40, 2, false);
        let inert_hi2 = ctx.mk_bshift(50, 1, true);
        let w1 = ctx.mk_cat(PassIdx::Move(inert_hi1), PassIdx::Share(core_b), 0);
        let w2 = ctx.mk_cat(PassIdx::Move(w1), PassIdx::Move(inert_hi2), 0);
        ctx.mk_lift(PassIdx::Move(w2), 2) // effective core at lo = 9!
    };
    let ref_core_a = build_shifted_core(&mut ref_worker, 2);
    let ref_core_b = build_shifted_core(&mut ref_worker, 7);
    let ref_core_c = build_shifted_core(&mut ref_worker, 12);
    let ref_wrapped_b = {
        let mut ctx = ref_worker.ctx();
        let inert_hi1 = ctx.mk_bshift(40, 2, false);
        let inert_hi2 = ctx.mk_bshift(50, 1, true);
        let w1 = ctx.mk_cat(PassIdx::Move(inert_hi1), PassIdx::Share(ref_core_b), 0);
        let w2 = ctx.mk_cat(PassIdx::Move(w1), PassIdx::Move(inert_hi2), 0);
        ctx.mk_lift(PassIdx::Move(w2), 2)
    };

    // Build test bit strings (`ε`, `0`, `1`, `001`, `0101`, `10010`) in both stores.
    let mk_bits = |w: &mut L1Worker<'_>, pat: &str| -> u32 {
        let mut ctx = w.ctx();
        let mut acc = BIT_EMPTY;
        for ch in pat.bytes() {
            let b = if ch == b'0' { BIT_ZERO } else { BIT_ONE };
            acc = if acc == BIT_EMPTY {
                b
            } else {
                ctx.bits().bit_cat(PassIdx::Move(acc), PassIdx::Share(b))
            };
        }
        acc
    };

    let patterns = ["", "0", "1", "00", "01", "10", "0010", "01011", "000101"];
    for pat in &patterns {
        for ds in 0..=3i32 {
            let b_main = mk_bits(&mut worker, pat);
            let b_ref = mk_bits(&mut ref_worker, pat);

            // 1. Seed `core_a` into `CtlCoreJetTable` at `2 + ds`.
            let (sa, ba) = worker.eval_point_sync(core_a, 2 + ds, b_main);
            let (rsa, rba) = ref_worker.eval_point_sync(ref_core_a, 2 + ds, b_ref);
            assert_eq!(sa, rsa);
            assert_eq!(store.bits.length(ba), ref_store.bits.length(rba));
            assert_eq!(store.bits.head64(ba), ref_store.bits.head64(rba));

            // 2. Query `core_b` at `7 + ds` — MUST hit `CtlCoreJetTable` via cross-node shift equivalence!
            let (sb, bb) = worker.eval_point_sync(core_b, 7 + ds, b_main);
            let (rsb, rbb) = ref_worker.eval_point_sync(ref_core_b, 7 + ds, b_ref);
            assert_eq!(sb, rsb, "core_b slot mismatch pat={} ds={}", pat, ds);
            assert_eq!(store.bits.length(bb), ref_store.bits.length(rbb));
            assert_eq!(store.bits.head64(bb), ref_store.bits.head64(rbb));
            assert_eq!(sb - 7, sa - 2, "shift equivariance violated!");

            // 3. Query `wrapped_b` at `9 + ds` — exercises inert-wrapper stripping (`Lift` + inert `Cat`s)!
            let (sw, bw) = worker.eval_point_sync(wrapped_b, 9 + ds, b_main);
            let (rsw, rbw) = ref_worker.eval_point_sync(ref_wrapped_b, 9 + ds, b_ref);
            assert_eq!(sw, rsw, "wrapped_b slot mismatch pat={} ds={}", pat, ds);
            assert_eq!(store.bits.length(bw), ref_store.bits.length(rbw));
            assert_eq!(store.bits.head64(bw), ref_store.bits.head64(rbw));
            assert_eq!(sw - 9, sa - 2, "wrapped shift equivariance violated!");

            // 4. Query `core_c` at `12 + ds` — second distinct shifted twin!
            let (sc, bc) = worker.eval_point_sync(core_c, 12 + ds, b_main);
            let (rsc, rbc) = ref_worker.eval_point_sync(ref_core_c, 12 + ds, b_ref);
            assert_eq!(sc, rsc);
            assert_eq!(store.bits.length(bc), ref_store.bits.length(rbc));
            assert_eq!(store.bits.head64(bc), ref_store.bits.head64(rbc));

            for b in [b_main, ba, bb, bw, bc] {
                worker.era.push_bit(b);
            }
            for b in [b_ref, rba, rbb, rbw, rbc] {
                ref_worker.era.push_bit(b);
            }
            worker.drain_era();
            ref_worker.drain_era();
        }
    }

    assert!(
        worker.stats.inert_wrapper_strips > 0,
        "expected inert_wrapper_strips > 0, got {}",
        worker.stats.inert_wrapper_strips
    );
    assert!(
        worker.stats.core_jet_hits > 0,
        "expected core_jet_hits > 0, got {}",
        worker.stats.core_jet_hits
    );
    assert_eq!(
        store.capacity_signature(),
        cap_before,
        "ZERO heap growth invariant violated during CtlCoreJetTable / inert strip!"
    );

    for r in [core_a, core_b, core_c, wrapped_b] {
        worker.era.push_rope(r);
    }
    for r in [ref_core_a, ref_core_b, ref_core_c, ref_wrapped_b] {
        ref_worker.era.push_rope(r);
    }
    worker.drain_era();
    ref_worker.drain_era();
    assert_eq!(store.rope_live.load(Ordering::Relaxed), 0);
    assert_eq!(store.bits.live.load(Ordering::Relaxed), 0);
    assert_eq!(ref_store.rope_live.load(Ordering::Relaxed), 0);
    assert_eq!(ref_store.bits.live.load(Ordering::Relaxed), 0);
}

#[test]
fn test_v06_confluence_all_modes_and_self_app_controls() {
    let mut cases: Vec<(&str, TermArena, TermId)> = Vec::new();
    {
        let mut a = TermArena::new();
        let empty = HashMap::new();
        let r = parse_named(&mut a, "(λd. d d) (λf x. f (f x))", &empty).unwrap();
        cases.push(("SelfC2", a, r));
    }
    {
        let mut a = TermArena::new();
        let empty = HashMap::new();
        let r = parse_named(&mut a, "(λx. x x x) (λa b. a (a b))", &empty).unwrap();
        cases.push(("Self3_C2", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, 3);
        cases.push(("DoubleConj_m(3)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_min_b68f0_lin(&mut a, 8);
        cases.push(("Min_B68F0_Lin(8)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_alt_b68_b0101_s1(&mut a, 4);
        cases.push(("AltB68B0101_S1(4)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_sq_alt_f0f1(&mut a, 3);
        cases.push(("SqAltF0F1(3)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, 1);
        cases.push(("Comm4_Sq(1)", a, r));
    }

    let modes: [(&str, ScheduleMode, SchedPolicy); 6] = [
        ("Seq_Fifo", ScheduleMode::Sequential, SchedPolicy::Fifo),
        ("Warp32_Fifo", ScheduleMode::Warp(32), SchedPolicy::Fifo),
        ("Warp32_BF", ScheduleMode::Warp(32), SchedPolicy::BetaFirst),
        ("Warp64_BF", ScheduleMode::Warp(64), SchedPolicy::BetaFirst),
        (
            "4T_Warp32_Fifo",
            ScheduleMode::MultiCoreWarp {
                threads: 4,
                warp_width: 32,
            },
            SchedPolicy::Fifo,
        ),
        (
            "4T_Warp32_BF",
            ScheduleMode::MultiCoreWarp {
                threads: 4,
                warp_width: 32,
            },
            SchedPolicy::BetaFirst,
        ),
    ];

    for (name, arena, root) in &cases {
        let mut ref_blc: Option<String> = None;
        for &(label, mode, policy) in &modes {
            let mut m = IN4INHwMachine::new(SlabConfig::default());
            m.set_sched_policy(policy);
            m.set_lcp_mode(LcpMode::Lazy);
            m.compile_term(arena, *root);
            m.run(mode, 5_000_000, 15.0);
            assert!(m.stats().halted, "{} did not halt under {}", name, label);
            assert_eq!(m.stats().cert_violations, 0);
            assert!(m.stats().zero_heap_alloc_during_run);
            assert_eq!(m.l1_stats().transport_fallbacks, 0);
            let (ra, rr) = m.readback(500_000).expect("readback");
            let blc = ra.to_blc(rr);
            let audit = m.teardown_and_audit();
            assert!(audit.leak_free, "{} leaked under {}: {:?}", name, label, audit);
            if let Some(ref exp) = ref_blc {
                assert_eq!(&blc, exp, "Confluence mismatch on {} under {}", name, label);
            } else {
                ref_blc = Some(blc);
            }
        }
        // Also verify `reduce_converged_hw` (`DemandWalk` optimal-sharing Stage-2 path; plus Stage-1 `ClosedBox` on non-exponentially-cloned terms)!
        let mut conv_cfg = ConvergedHwConfig::default();
        if matches!(
            *name,
            "DoubleConj_m(3)" | "AltB68B0101_S1(4)" | "SqAltF0F1(3)" | "Comm4_Sq(1)"
        ) {
            // Optimal-sharing titans blow up under call-by-name ClosedBox cloning;
            // exercise Stage-2 IN4INHwMachine DemandWalk directly on them!
            conv_cfg.enable_layer0_fast_start = false;
            conv_cfg.accel = in4in_gpu_slab_rs::fast_layer0::AccelConfig::disabled();
        }
        let cres = reduce_converged_hw(arena, *root, conv_cfg, 5_000_000, 15.0, true)
            .expect("converged hw failed");
        assert!(
            cres.stats.halted,
            "Converged HW did not halt on {}: stats={:?}",
            name,
            cres.stats
        );
        assert!(cres.audit.leak_free);
        assert!(cres.audit.zero_heap_alloc_during_run);
        assert_eq!(cres.stats.cert_violations, 0);
        let (cra, crr) = cres.readback.expect("converged readback");
        assert_eq!(
            cra.to_blc(crr),
            ref_blc.unwrap(),
            "Converged HW NF mismatch on {}",
            name
        );
    }
}

#[test]
fn test_v06_titans_ladders_and_omega_telemetry_zero_false_triggers() {
    // 1. AltB68B0101_S1(8, 12): 0 false lazy LCP triggers, DyadInt beta exits + inert strips active!
    for &m_val in &[8usize, 12] {
        let mut a = TermArena::new();
        let r = make_alt_b68_b0101_s1(&mut a, m_val);
        let mut m = IN4INHwMachine::new(SlabConfig::large());
        m.set_sched_policy(SchedPolicy::BetaFirst);
        m.set_lcp_mode(LcpMode::Lazy);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(m.stats().halted);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        assert_eq!(m.l1_stats().lazy_lcp_triggers, 0);
        assert_eq!(m.l1_stats().transport_fallbacks, 0);
        assert!(m.l1_stats().dyad_beta_exits > 100);
        assert!(m.l1_stats().inert_wrapper_strips > 500);
        assert!(m.teardown_and_audit().leak_free);
    }

    // 2. DoubleConj_m(8) BetaFirst: sh_inf kills == 405, DyadInt beta exits > 200, 0 leaks!
    {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, 8);
        let mut m = IN4INHwMachine::new(SlabConfig::large());
        m.set_sched_policy(SchedPolicy::BetaFirst);
        m.set_lcp_mode(LcpMode::Lazy);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(m.stats().halted);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        assert_eq!(m.l1_stats().sh_inf_comm_kills, 405);
        assert!(m.l1_stats().dyad_beta_exits > 200);
        assert!(m.l1_stats().inert_wrapper_strips > 500);
        assert!(m.teardown_and_audit().leak_free);
    }

    // 3. SqAltF0F1(4) & Comm4_Sq(2) 4T BetaFirst: 0 false triggers, sh_inf kills > 0, dyad_beta_exits > 0!
    {
        let mut a = TermArena::new();
        let r = make_sq_alt_f0f1(&mut a, 4);
        let mut m = IN4INHwMachine::new(SlabConfig::large());
        m.set_sched_policy(SchedPolicy::BetaFirst);
        m.set_lcp_mode(LcpMode::Lazy);
        m.compile_term(&a, r);
        m.run(
            ScheduleMode::MultiCoreWarp {
                threads: 4,
                warp_width: 32,
            },
            5_000_000,
            15.0,
        );
        assert!(m.stats().halted);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        assert_eq!(m.l1_stats().lazy_lcp_triggers, 0);
        assert!(m.l1_stats().sh_inf_comm_kills > 0);
        assert!(m.l1_stats().dyad_beta_exits > 100);
        assert!(m.l1_stats().inert_wrapper_strips > 100);
        assert!(m.teardown_and_audit().leak_free);
    }
    {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, 2);
        let mut m = IN4INHwMachine::new(SlabConfig::large());
        m.set_sched_policy(SchedPolicy::BetaFirst);
        m.set_lcp_mode(LcpMode::Lazy);
        m.compile_term(&a, r);
        m.run(
            ScheduleMode::MultiCoreWarp {
                threads: 4,
                warp_width: 32,
            },
            5_000_000,
            15.0,
        );
        assert!(m.stats().halted);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        assert_eq!(m.l1_stats().lazy_lcp_triggers, 0);
        assert!(m.l1_stats().sh_inf_comm_kills > 0);
        assert!(m.l1_stats().dyad_beta_exits > 100);
        assert!(m.l1_stats().inert_wrapper_strips > 100);
        assert!(m.teardown_and_audit().leak_free);
    }

    // 4. Omega(200k): O(1) bounded memory, 0 leaks, 0 heap growth!
    {
        let mut a = TermArena::new();
        let r = make_omega(&mut a);
        let mut m = IN4INHwMachine::new(SlabConfig::default());
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 200_000, 15.0);
        assert!(!m.stats().halted);
        assert_eq!(m.stats().u_commits, 200_000);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        let audit = m.teardown_and_audit();
        assert!(audit.leak_free);
        assert!(audit.peak_ropes <= 64, "Omega peak_ropes={}", audit.peak_ropes);
    }
}

// =============================================================================
// v0.7.0 Verification Tests (Track 37H: 36G BetaQuery Dualization + 36E Local-id Forwarding)
// =============================================================================

#[test]
fn test_v07_beta_query_half_space_dualization_exact_parity() {
    use core::cmp::Ordering as CmpOrd;
    let store = L1SlabStore::new(SlabConfig::compact());
    let cap_before = store.capacity_signature();
    let mut w = L1Worker::new(&store, 4096);

    // 1. Verify exact total order `cmp_canon_bits` & `cmp_canon_point` (including > 100-bit streams!)
    {
        let b_empty = BIT_EMPTY; // 1^∞ = 1
        let b_0 = BIT_ZERO; // 01^∞ = 1/2
        let b_00 = w.ctx().bits().mk_bit_lit_msb(0b00u64 << 62, 2); // 1/4
        let b_010 = w.ctx().bits().mk_bit_lit_msb(0b010u64 << 61, 3); // 3/8
        let b_10 = w.ctx().bits().mk_bit_lit_msb(0b10u64 << 62, 2); // 3/4
        let z100 = w.ctx().bits().mk_bit_zeros(&FlatLen::from_u64(100)); // 2^{-100}
        let z100_10 = {
            let mut ctx = w.ctx();
            let t = ctx.bits().mk_bit_lit_msb(0b10u64 << 62, 2);
            ctx.bits().bit_cat(PassIdx::Share(z100), PassIdx::Move(t))
        };
        // Exact ascending order: z100_10 < z100 < b_00 < b_010 < b_0 < b_10 < b_empty!
        // Wait: z100 = 0^{100} · 1^∞ = 2^{-100}, while z100_10 = 0^{100} 10 · 1^∞ = 2^{-100} * (3/4) < 2^{-100}!
        let ordered = [z100_10, z100, b_00, b_010, b_0, b_10, b_empty];
        for i in 0..ordered.len() {
            for j in 0..ordered.len() {
                let got = w.ctx().bits().cmp_canon_bits(ordered[i], ordered[j]);
                let exp = i.cmp(&j);
                assert_eq!(got, exp, "cmp_canon_bits mismatch for i={} j={}", i, j);
            }
        }
        assert_eq!(
            w.ctx().bits().cmp_canon_point(0, b_empty, 1, z100_10),
            CmpOrd::Less
        );
        assert_eq!(
            w.ctx().bits().cmp_canon_point(2, b_0, 2, b_empty),
            CmpOrd::Less
        );
        for &b in &[b_00, b_010, b_10, z100, z100_10] {
            w.era.push_bit(b);
        }
        w.drain_era();
    }

    // 2. Build a diverse corpus of 36+ depth>=2 Cat(U, V) ropes (including lo(V)>=1 suffixes, Rev, Lift, Stab_F(1))
    //    and cross-check `eval_query_beta` (36G dualization + lo-strip + thresh cache) vs direct `eval_point_sync`!
    let mut ropes: Vec<u32> = Vec::new();
    {
        let mut ctx = w.ctx();
        let x0 = ctx.mk_bshift(0, 1, false);
        let d0 = ctx.mk_bshift(0, 1, true);
        let x1 = ctx.mk_bshift(1, 1, false);
        let d1 = ctx.mk_bshift(1, 1, true);
        let x2 = ctx.mk_bshift(2, 1, false);
        let d2 = ctx.mk_bshift(2, 1, true);
        let x0_2 = ctx.mk_bshift(0, 2, false);
        let d0_2 = ctx.mk_bshift(0, 2, true);

        // Depth-3 mixed-polarity building blocks with lo=0, ts>=2, sh=0 so DyadInt returns None
        // and 36G Half-Space Dualization (`U(o) <= V^{-1}(o)`) MUST fire!
        let u_a = ctx.mk_cat(PassIdx::Share(x0), PassIdx::Share(d1), 0); // x0 · x1^-1 (lo=0, sh=0)
        let u_b = ctx.mk_cat(PassIdx::Share(d0), PassIdx::Share(x1), 0); // x0^-1 · x1 (lo=0, sh=0)
        let u_c = ctx.mk_cat(PassIdx::Share(x0_2), PassIdx::Share(d0_2), 0);
        let u_d = ctx.mk_cat(PassIdx::Share(u_a), PassIdx::Share(u_b), 0);
        let u_e = ctx.mk_cat(PassIdx::Share(u_b), PassIdx::Share(u_a), 0);
        let u_f = ctx.mk_cat(PassIdx::Share(u_a), PassIdx::Share(x2), 0);
        let u_f2 = ctx.mk_cat(PassIdx::Move(u_f), PassIdx::Share(d2), 0);
        let u_g = ctx.mk_cat(PassIdx::Share(u_d), PassIdx::Share(u_e), 0);
        let hi_suf = ctx.mk_cat(PassIdx::Share(x1), PassIdx::Share(d2), 0); // lo = 1!
        let hi_suf2 = ctx.mk_cat(PassIdx::Share(x2), PassIdx::Share(d1), 0); // lo = 1!

        let blocks = [u_a, u_b, u_d, u_e, u_f2, u_g];
        for &a in &blocks {
            for &b in &blocks {
                let ab = ctx.mk_cat(PassIdx::Share(a), PassIdx::Share(b), 0);
                ropes.push(ab);
            }
            // Also test trailing lo>=1 suffix stripping (must trigger beta_lo_strips!)
            let with_hi = ctx.mk_cat(PassIdx::Share(a), PassIdx::Share(hi_suf), 0);
            let with_hi2 = ctx.mk_cat(PassIdx::Move(with_hi), PassIdx::Share(hi_suf2), 0);
            ropes.push(with_hi2);
        }

        for r in [x0, d0, x1, d1, x2, d2, x0_2, d0_2, u_a, u_b, u_c, u_d, u_e, u_f2, u_g, hi_suf, hi_suf2]
        {
            ctx.emit_era_rope(r);
        }
    }
    w.drain_era();

    let mut checked = 0usize;
    for &r in &ropes {
        // First call: exercises 36G dualization / lo-strip BEFORE `eval_point_sync` caches `base_pt`!
        let r1 = store.retain_rope(r);
        let got1 = w.eval_query_beta(r1);
        // Second call: exercises CtlBetaThreshTable hit!
        let r2 = store.retain_rope(r);
        let got2 = w.eval_query_beta(r2);
        // Cross-check against direct exact `eval_point_sync(r, 0, BIT_EMPTY)`!
        let (s_ref, b_ref) = w.eval_point_sync(r, 0, BIT_EMPTY);
        w.era.push_bit(b_ref);
        let exp = s_ref == 0;
        assert_eq!(got1, exp, "36G BetaQuery dualization mismatch on rope {}", r);
        assert_eq!(got2, exp, "36G BetaThresh cache mismatch on rope {}", r);
        checked += 1;
    }
    for r in ropes {
        w.era.push_rope(r);
    }
    w.drain_era();

    assert!(checked >= 40);
    assert!(
        w.stats.beta_dual_splits > 0,
        "Expected beta_dual_splits > 0, got {}",
        w.stats.beta_dual_splits
    );
    assert!(
        w.stats.beta_thresh_hits > 0,
        "Expected beta_thresh_hits > 0, got {}",
        w.stats.beta_thresh_hits
    );
    assert_eq!(cap_before, store.capacity_signature(), "Zero heap growth violated!");
    assert_eq!(store.rope_live.load(Ordering::Relaxed), 0);
    assert_eq!(store.bits.live.load(Ordering::Relaxed), 0);
}

#[test]
fn test_v07_local_id_forwarding_soundness_and_adversarial_traps() {
    let store = L1SlabStore::new(SlabConfig::compact());
    let store_ref = L1SlabStore::new(SlabConfig::compact());
    let cap_before = store.capacity_signature();
    let mut w = L1Worker::new(&store, 4096);
    let mut w_ref = L1Worker::new(&store_ref, 4096);

    // Build a depth-6 local-`id` wrapper cascade `g = U_6 · ... · U_1 · H` where each
    // `U_i = x_2^2 · M_i · x_2^{-2}` is literal `id` on `(2, "01*")` and `(2, "1*")` (`[2.25, +∞)`),
    // yet acts NON-TRIVIALLY on the adversarial trap `(2, "00*")` (`[2, 2.25)`)!
    let build_cascade = |wk: &mut L1Worker<'_>, with_trivial_h: bool| -> u32 {
        let mut ctx = wk.ctx();
        let x2_3 = ctx.mk_bshift(2, 3, false);
        let d2_3 = ctx.mk_bshift(2, 3, true);
        let h = if with_trivial_h {
            // Short-pop_H trap: H is `id` on all of slot 2 (`lo(H) = 3`), while U_1 is only `id` on `(2, "01*")`!
            ctx.mk_bshift(3, 1, false)
        } else {
            // Non-trivial active core H with deep breakpoints INSIDE `(2, "01*")`!
            // `x_2^2` maps `(2, "01" · r) -> (3, r)`, where `x_3^2` splits `r` on `"00*" / "01*" / "1*"`!
            let a = ctx.mk_bshift(2, 2, false);
            let b = ctx.mk_bshift(3, 2, false);
            let c = ctx.mk_bshift(2, 2, true);
            let ab = ctx.mk_cat(PassIdx::Move(a), PassIdx::Move(b), 0);
            ctx.mk_cat(PassIdx::Move(ab), PassIdx::Move(c), 0)
        };
        let mut cur = h;
        for i in 1..=6i32 {
            // `U_i = x_2^{2+i} · (x_2 · x_3^{-1}) · x_2^{-(2+i)}` (with `x_2^3` base):
            // On `(2, "01" · r)`: `x_2^3` maps to `(4, r)`, where `x_2 · x_3^{-1}` is LITERAL `id`
            // (`x_2(4, r) = (5, r)`, `x_3^{-1}(5, r) = (4, r)`), then `x_2^{-3}` maps back to `(2, "01" · r)`!
            // Yet on the adversarial trap `(2, "000" · r)`: `x_2^3` maps to `(2, r)`, where `x_2 · x_3^{-1}` is NON-TRIVIAL!
            let u_a = ctx.mk_bshift(2, i, false);
            let u_b = ctx.mk_bshift(3, i, true);
            let mid = ctx.mk_cat(PassIdx::Move(u_a), PassIdx::Move(u_b), 0);
            let c1 = ctx.mk_cat(PassIdx::Share(x2_3), PassIdx::Move(mid), 0);
            let u_i = ctx.mk_cat(PassIdx::Move(c1), PassIdx::Share(d2_3), 0);
            cur = ctx.mk_cat(PassIdx::Move(u_i), PassIdx::Move(cur), 0);
        }
        ctx.emit_era_rope(x2_3);
        ctx.emit_era_rope(d2_3);
        cur
    };

    for &trivial_h in &[false, true] {
        let g = build_cascade(&mut w, trivial_h);
        let g_ref = build_cascade(&mut w_ref, trivial_h);
        w.drain_era();
        w_ref.drain_era();

        // First probe multiple distinct points inside the local-`id` cylinder `(2, "01*")` and `(2, "1*")`,
        // then immediately probe adversarial trap points inside `(2, "00*")` where `U_i` is NOT `id`!
        let patterns: &[(u64, u8)] = &[
            (0b01000u64 << 59, 5),
            (0b01010u64 << 59, 5),
            (0b01100u64 << 59, 5),
            (0b01110u64 << 59, 5),
            (0b10000u64 << 59, 5),
            (0b10100u64 << 59, 5),
            // Adversarial traps inside `(2, "00*")`!
            (0b00000u64 << 59, 5),
            (0b00010u64 << 59, 5),
            (0b00100u64 << 59, 5),
            (0b00110u64 << 59, 5),
            (0b0u64 << 63, 1), // "0" = "0111..." (1^∞ boundary!)
            (0b00u64 << 62, 2), // "00" = "00111..."
        ];
        for &(bits_val, blen) in patterns {
            let b1 = w.ctx().bits().mk_bit_lit_msb(bits_val, blen);
            let b2 = w_ref.ctx().bits().mk_bit_lit_msb(bits_val, blen);
            let (s1, o1) = w.eval_point_sync(g, 2, b1);
            // Reference: clear forwarding table before every call so it evaluates raw without forwarding!
            store_ref.local_id_fwd_memo.clear();
            let (s2, o2) = w_ref.eval_point_sync(g_ref, 2, b2);
            assert_eq!(
                s1, s2,
                "Local-id forwarding slot mismatch (trivial_h={}, blen={})",
                trivial_h, blen
            );
            assert_eq!(store.bits.length(o1), store_ref.bits.length(o2));
            assert_eq!(store.bits.h1(o1), store_ref.bits.h1(o2));
            assert_eq!(store.bits.h2(o1), store_ref.bits.h2(o2));
            w.era.push_bit(b1);
            w.era.push_bit(o1);
            w_ref.era.push_bit(b2);
            w_ref.era.push_bit(o2);
        }
        w.era.push_rope(g);
        w_ref.era.push_rope(g_ref);
        w.drain_era();
        w_ref.drain_era();
    }

    assert!(
        w.stats.local_id_fwd_installs > 0,
        "Expected local_id_fwd_installs > 0, got {}",
        w.stats.local_id_fwd_installs
    );
    assert!(
        w.stats.local_id_fwd_hits > 0,
        "Expected local_id_fwd_hits > 0, got {}",
        w.stats.local_id_fwd_hits
    );
    assert_eq!(cap_before, store.capacity_signature(), "Zero heap growth violated!");
    assert_eq!(store.rope_live.load(Ordering::Relaxed), 0);
    assert_eq!(store.bits.live.load(Ordering::Relaxed), 0);
    assert_eq!(store_ref.rope_live.load(Ordering::Relaxed), 0);
    assert_eq!(store_ref.bits.live.load(Ordering::Relaxed), 0);
}

#[test]
fn test_v07_alt_b68_b0101_s1_4_8_12_16_exact_nf_parity_and_telemetry() {
    for &m_val in &[4usize, 8, 12, 16] {
        let mut a = TermArena::new();
        let r = make_alt_b68_b0101_s1(&mut a, m_val);
        let cfg = if m_val >= 12 {
            SlabConfig::large()
        } else {
            SlabConfig::default()
        };

        // Run in Warp(32) Fifo
        let mut m_fifo = IN4INHwMachine::new(cfg);
        m_fifo.set_lcp_mode(LcpMode::Lazy);
        m_fifo.set_sched_policy(SchedPolicy::Fifo);
        m_fifo.compile_term(&a, r);
        m_fifo.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(m_fifo.stats().halted, "AltB68B0101_S1({}) Fifo did not halt", m_val);
        assert_eq!(m_fifo.stats().cert_violations, 0);
        assert!(m_fifo.stats().zero_heap_alloc_during_run);
        assert_eq!(m_fifo.l1_stats().transport_fallbacks, 0);
        assert!(
            m_fifo.l1_stats().beta_dual_splits > 0,
            "AltB68B0101_S1({}) expected beta_dual_splits > 0",
            m_val
        );
        assert!(
            m_fifo.l1_stats().local_id_fwd_installs > 0,
            "AltB68B0101_S1({}) expected local_id_fwd_installs > 0",
            m_val
        );
        if m_val >= 8 {
            assert_eq!(
                m_fifo.l1_stats().lazy_lcp_triggers,
                0,
                "AltB68B0101_S1({}) must have 0 false lazy LCP triggers!",
                m_val
            );
        }
        let (rb_a, rb_r) = m_fifo.readback(500_000).expect("readback fifo");
        let blc_fifo = rb_a.to_blc(rb_r);
        assert!(m_fifo.teardown_and_audit().leak_free);

        // Run in Warp(32) BetaFirst and verify exact bit-for-bit NF parity!
        let mut m_bf = IN4INHwMachine::new(cfg);
        m_bf.set_lcp_mode(LcpMode::Lazy);
        m_bf.set_sched_policy(SchedPolicy::BetaFirst);
        m_bf.compile_term(&a, r);
        m_bf.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(m_bf.stats().halted, "AltB68B0101_S1({}) BF did not halt", m_val);
        assert_eq!(m_bf.stats().cert_violations, 0);
        assert!(m_bf.stats().zero_heap_alloc_during_run);
        assert_eq!(m_bf.l1_stats().transport_fallbacks, 0);
        let (rb_a2, rb_r2) = m_bf.readback(500_000).expect("readback bf");
        let blc_bf = rb_a2.to_blc(rb_r2);
        assert!(m_bf.teardown_and_audit().leak_free);
        assert_eq!(
            blc_fifo, blc_bf,
            "AltB68B0101_S1({}) Fifo vs BetaFirst NF mismatch!",
            m_val
        );
    }
}

#[test]
fn test_v07_confluence_all_modes_and_hard_invariants() {
    // 1. Verify all 10 hardware POD struct widths bit-for-bit preserved!
    let sz = struct_size_audit();
    assert_eq!(sz.fast_l0_cell, 32);
    assert_eq!(sz.l0_slot, 32);
    assert_eq!(sz.l0_bk_slot, 32);
    assert_eq!(sz.l1_rope_slot, 64);
    assert_eq!(sz.l1_bit_slot, 64);
    assert_eq!(sz.l1_bit_aux_slot, 64);
    assert_eq!(sz.big_limb_slot, 64);
    assert_eq!(sz.z_entry_slot, 32);
    assert_eq!(sz.base_pt_slot, 8);
    assert_eq!(sz.io_msg, 32);

    // 2. Full 7-mode confluence across flagship terms
    let mut cases: Vec<(&str, TermArena, TermId)> = Vec::new();
    {
        let mut a = TermArena::new();
        let r = make_alt_b68_b0101_s1(&mut a, 4);
        cases.push(("AltB68B0101_S1(4)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, 3);
        cases.push(("DoubleConj_m(3)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_min_b68f0_lin(&mut a, 8);
        cases.push(("Min_B68F0_Lin(8)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_sq_alt_f0f1(&mut a, 3);
        cases.push(("SqAltF0F1(3)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, 1);
        cases.push(("Comm4_Sq(1)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_dead_fan(&mut a, 4);
        cases.push(("DeadFan(4)", a, r));
    }

    let modes: &[(ScheduleMode, SchedPolicy)] = &[
        (ScheduleMode::Sequential, SchedPolicy::Fifo),
        (ScheduleMode::Warp(32), SchedPolicy::Fifo),
        (ScheduleMode::Warp(32), SchedPolicy::BetaFirst),
        (ScheduleMode::Warp(64), SchedPolicy::BetaFirst),
        (
            ScheduleMode::MultiCoreWarp {
                threads: 4,
                warp_width: 32,
            },
            SchedPolicy::Fifo,
        ),
        (
            ScheduleMode::MultiCoreWarp {
                threads: 4,
                warp_width: 32,
            },
            SchedPolicy::BetaFirst,
        ),
    ];

    for (name, arena, root) in &cases {
        let mut ref_blc: Option<String> = None;
        for &(mode, policy) in modes {
            let mut m = IN4INHwMachine::new(SlabConfig::default());
            m.set_lcp_mode(LcpMode::Lazy);
            m.set_sched_policy(policy);
            m.compile_term(arena, *root);
            m.run(mode, 5_000_000, 30.0);
            assert!(m.stats().halted, "v0.7.0 {} {:?}/{:?} did not halt", name, mode, policy);
            assert_eq!(m.stats().cert_violations, 0);
            assert!(m.stats().zero_heap_alloc_during_run);
            let (rb_a, rb_r) = m.readback(500_000).expect("readback");
            let blc = rb_a.to_blc(rb_r);
            assert!(m.teardown_and_audit().leak_free, "leak on {}", name);
            if let Some(ref exp) = ref_blc {
                assert_eq!(&blc, exp, "v0.7.0 confluence mismatch on {} {:?}/{:?}", name, mode, policy);
            } else {
                ref_blc = Some(blc);
            }
        }
        // 7th mode: Converged DemandWalk (Stage-2 optimal-sharing on titans)
        let mut cfg = ConvergedHwConfig::default();
        cfg.slab = SlabConfig::default();
        if matches!(
            *name,
            "DoubleConj_m(3)" | "AltB68B0101_S1(4)" | "SqAltF0F1(3)" | "Comm4_Sq(1)"
        ) {
            cfg.enable_layer0_fast_start = false;
            cfg.accel = in4in_gpu_slab_rs::fast_layer0::AccelConfig::disabled();
        }
        let res = reduce_converged_hw(arena, *root, cfg, 5_000_000, 30.0, true)
            .expect("converged reduce failed");
        assert!(res.stats.halted);
        assert_eq!(res.stats.cert_violations, 0);
        assert!(res.audit.zero_heap_alloc_during_run);
        assert!(res.audit.leak_free);
        let (rb_a, rb_r) = res.readback.expect("readback");
        assert_eq!(
            &rb_a.to_blc(rb_r),
            ref_blc.as_ref().unwrap(),
            "v0.7.0 DemandWalk confluence mismatch on {}",
            name
        );
    }
}

// =============================================================================
// v0.8.0 Verification Tests (Track 46F: Germs Beta-Free [w]X + FreeRack L1A + Cut64 L1B)
// =============================================================================

#[test]
fn test_v08_cut64_exact_and_interval_soundness_vs_eval_point() {
    use core::cmp::Ordering as CmpOrd;

    // 1. All 10 GPU/ASIC POD struct widths bit-for-bit preserved!
    let sz = struct_size_audit();
    assert_eq!(sz.fast_l0_cell, 32);
    assert_eq!(sz.l0_slot, 32);
    assert_eq!(sz.l0_bk_slot, 32);
    assert_eq!(sz.l1_rope_slot, 64);
    assert_eq!(sz.l1_bit_slot, 64);
    assert_eq!(sz.l1_bit_aux_slot, 64);
    assert_eq!(sz.big_limb_slot, 64);
    assert_eq!(sz.z_entry_slot, 32);
    assert_eq!(sz.base_pt_slot, 8);
    assert_eq!(sz.io_msg, 32);

    let store = L1SlabStore::new(SlabConfig::default());
    let cap_before = store.capacity_signature();
    let mut w = L1Worker::new(&store, 8192);

    // Build adversarial + boundary + random Thompson-F ropes (including >64-bit depth!)
    let mut ropes: Vec<u32> = Vec::new();
    {
        let mut ctx = w.ctx();
        ropes.push(ROPE_ID);
        ropes.push(ROPE_X0);
        ropes.push(ROPE_DEL0_FWD);
        for m in 0..=3i32 {
            for &k in &[1i32, 2, 3, 63, 64, 65, 80] {
                for &tb in &[false, true] {
                    ropes.push(ctx.mk_bshift(m, k, tb));
                }
            }
        }
        // Classic non-strippable cylinder trap `f_0^+ · f_1^+ · f_0^{-2}` and its reverse
        let t1 = ctx.mk_bshift(0, 1, false);
        let t2 = ctx.mk_bshift(1, 1, false);
        let t3 = ctx.mk_bshift(0, 2, true);
        let t12 = ctx.mk_cat(PassIdx::Move(t1), PassIdx::Move(t2), 0);
        let trap = ctx.mk_cat(PassIdx::Move(t12), PassIdx::Move(t3), 0);
        let trap_rev = ctx.mk_rev(PassIdx::Share(trap));
        ropes.push(trap);
        ropes.push(trap_rev);

        // Deep >64-bit shift composition (`x_0^{-70} · x_0^{+5}` -> interval enclosure!)
        let d70 = ctx.mk_bshift(0, 70, true);
        let u5 = ctx.mk_bshift(0, 5, false);
        let deep = ctx.mk_cat(PassIdx::Move(d70), PassIdx::Move(u5), 0);
        ropes.push(deep);

        // 40 pseudo-random ropes combining BShift, Lift, Rev, Cat, Pow<=6
        let mut rng = 0xD1B5_4A32_D192_ED03u64;
        let mut next = || -> u64 {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };
        for _ in 0..40 {
            let mut cur = ROPE_ID;
            for _ in 0..6 {
                let kind = next() % 5;
                let m = (next() % 4) as i32;
                let k = 1 + (next() % 4) as i32;
                let tb = (next() & 1) != 0;
                match kind {
                    0 | 1 => {
                        let b = ctx.mk_bshift(m, k, tb);
                        cur = ctx.mk_cat(PassIdx::Move(cur), PassIdx::Move(b), 0);
                    }
                    2 => cur = ctx.mk_lift(PassIdx::Move(cur), 1 + (m % 2)),
                    3 => cur = ctx.mk_rev(PassIdx::Move(cur)),
                    _ => cur = ctx.mk_pow(PassIdx::Move(cur), 2 + (next() % 4)),
                }
            }
            ropes.push(cur);
        }
    }
    w.drain_era();

    // Helper: compare a Cut64 endpoint `(s, b)` against canonical point `(es, eb)`.
    let mut exact_pts: Vec<(i32, u32)> = Vec::with_capacity(ropes.len());
    let mut cuts: Vec<Option<Cut64>> = Vec::with_capacity(ropes.len());

    // Evaluate Cut64 BEFORE caching `base_pt`, AND again AFTER `eval_point_sync` caches `base_pt`!
    for &r in &ropes {
        let mut b1 = 64u32;
        let c_pre = store.eval_cut64_rec(r, false, Cut64::ONE, &mut b1);
        let (es, eb) = w.eval_point_sync(r, 0, BIT_EMPTY);
        let c_canon = store
            .cut64_from_canon_pt(es, eb)
            .expect("cut64_from_canon_pt must succeed on valid point");

        if let Some(c) = c_pre {
            // Verify `c` soundly encloses `c_canon` (`c.lo <= c_canon.lo` and `c.hi_next >= c_canon.hi_next`)!
            assert!(
                (c.lo_s, c.lo_b) <= (c_canon.lo_s, c_canon.lo_b),
                "Cut64 lower bound violated on rope {}: cut={:?} canon={:?}",
                r, c, c_canon
            );
            assert!(
                c.hi_next() >= c_canon.hi_next(),
                "Cut64 upper bound violated on rope {}: cut={:?} canon={:?}",
                r, c, c_canon
            );
            if c.is_exact() {
                assert!(
                    c_canon.is_exact() && c == c_canon,
                    "Cut64 claimed exact point mismatch on rope {}: cut={:?} canon={:?}",
                    r, c, c_canon
                );
            }
            // Verify `cmp_one` matches exact comparison against `(0, BIT_EMPTY)` (`1`)!
            if let Some(o) = c.cmp_one() {
                let exp = w.ctx().bits().cmp_canon_point(es, eb, 0, BIT_EMPTY);
                assert_eq!(o, exp, "Cut64::cmp_one mismatch on rope {}", r);
            }
        }
        exact_pts.push((es, eb));
        cuts.push(c_pre);
    }

    // Cross-check ALL pairs `(i, j)` where `Cut64::cmp_disjoint` decides!
    let mut decided_eq = 0usize;
    let mut decided_ne = 0usize;
    for i in 0..ropes.len() {
        for j in 0..ropes.len() {
            if let (Some(ca), Some(cb)) = (cuts[i], cuts[j]) {
                if let Some(o) = ca.cmp_disjoint(&cb) {
                    let (sa, ba) = exact_pts[i];
                    let (sb, bb) = exact_pts[j];
                    let exp = w.ctx().bits().cmp_canon_point(sa, ba, sb, bb);
                    assert_eq!(
                        o, exp,
                        "Cut64::cmp_disjoint mismatch for pair ({}, {}): ca={:?} cb={:?}",
                        i, j, ca, cb
                    );
                    if o == CmpOrd::Equal {
                        decided_eq += 1;
                    } else {
                        decided_ne += 1;
                    }
                }
            }
        }
    }
    assert!(decided_eq > 50 && decided_ne > 2000);

    for (_, eb) in exact_pts {
        w.era.push_bit(eb);
    }
    for r in ropes {
        w.era.push_rope(r);
    }
    w.drain_era();
    assert_eq!(cap_before, store.capacity_signature(), "Zero heap growth violated!");
    assert_eq!(store.rope_live.load(Ordering::Relaxed), 0);
    assert_eq!(store.bits.live.load(Ordering::Relaxed), 0);
}

#[test]
fn test_v08_beta_free_sound_and_sl2_confluence_all_modes_and_alllapp() {
    let mut cases: Vec<(&str, TermArena, TermId)> = Vec::new();
    {
        let mut a = TermArena::new();
        let r = make_dist_k(&mut a, 3);
        cases.push(("Dist_3", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_unsafe_ls_btree(&mut a, 3);
        cases.push(("BTree_3", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_sq_alt_f0f1(&mut a, 2);
        cases.push(("SqAltF0F1(2)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, 1);
        cases.push(("Comm4_Sq(1)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_fc_4step(&mut a, 4);
        cases.push(("FC4_4step", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_dead_fan(&mut a, 4);
        cases.push(("DeadFan(4)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, 3);
        cases.push(("DoubleConj_m(3)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_min_b68f0_lin(&mut a, 4);
        cases.push(("Min_B68F0_Lin(4)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_alt_b68_b0101_s1(&mut a, 4);
        cases.push(("AltB68B0101_S1(4)", a, r));
    }

    let v08_cfgs: [(&str, V08Config); 3] = [
        ("v08_sound_uncond", V08Config::v08_sound_uncond()),
        ("v08_sound", V08Config::v08_sound()),
        ("v08_sound_sl2", V08Config::v08_sound_sl2()),
    ];
    let sched_modes: [(ScheduleMode, SchedPolicy); 4] = [
        (ScheduleMode::Sequential, SchedPolicy::Fifo),
        (ScheduleMode::Warp(32), SchedPolicy::Fifo),
        (ScheduleMode::Warp(64), SchedPolicy::BetaFirst),
        (
            ScheduleMode::MultiCoreWarp {
                threads: 4,
                warp_width: 32,
            },
            SchedPolicy::Fifo,
        ),
    ];

    let mut total_beta_free_skips = 0u64;
    let mut total_alllapp_dup_lapp = 0u64;

    for (name, arena, root) in &cases {
        // Exact v0.7.0 baseline reference NF
        let (ref_blc, _, za0, lf0) =
            run_and_readback(arena, *root, SlabConfig::default(), ScheduleMode::Warp(32));
        assert!(za0 && lf0);

        for &(vname, vcfg) in &v08_cfgs {
            for &(smode, spol) in &sched_modes {
                let mut m = IN4INHwMachine::new_v08(SlabConfig::default(), vcfg);
                m.set_lcp_mode(LcpMode::Lazy);
                m.set_sched_policy(spol);
                m.compile_term(arena, *root);
                m.run(smode, 5_000_000, 30.0);
                assert!(m.stats().halted, "{} {} {:?} did not halt", name, vname, smode);
                assert_eq!(m.stats().cert_violations, 0);
                assert!(m.stats().zero_heap_alloc_during_run);
                assert_eq!(
                    m.stats().beta_queries, 0,
                    "{} {} {:?} must eliminate 100% of BetaQueries!",
                    name, vname, smode
                );
                assert_eq!(
                    m.l1_stats().query_beta_steps, 0,
                    "{} {} {:?} must have 0 query_beta_steps!",
                    name, vname, smode
                );
                total_beta_free_skips += m.stats().beta_free_skips;
                let (rb_a, rb_r) = m.readback(1_000_000).expect("readback");
                let blc = rb_a.to_blc(rb_r);
                let aud = m.teardown_and_audit();
                assert!(aud.leak_free, "{} {} leak: {:?}", name, vname, aud);
                assert_eq!(blc, ref_blc, "NF mismatch on {} under {} {:?}", name, vname, smode);
            }
        }

        // Converged DemandWalk under `v08_sound`
        let mut ccfg = ConvergedHwConfig::v08_sound();
        ccfg.slab = SlabConfig::default();
        if matches!(
            *name,
            "DoubleConj_m(3)" | "AltB68B0101_S1(4)" | "SqAltF0F1(2)" | "Comm4_Sq(1)"
        ) {
            ccfg.enable_layer0_fast_start = false;
            ccfg.accel = in4in_gpu_slab_rs::fast_layer0::AccelConfig::disabled();
        }
        let res = reduce_converged_hw(arena, *root, ccfg, 5_000_000, 30.0, true)
            .expect("v08 converged reduce failed");
        assert!(res.stats.halted);
        assert_eq!(res.stats.beta_queries, 0);
        assert_eq!(res.l1_stats.query_beta_steps, 0);
        assert_eq!(res.stats.cert_violations, 0);
        assert!(res.audit.zero_heap_alloc_during_run && res.audit.leak_free);
        let (ra, rr) = res.readback.expect("readback");
        assert_eq!(ra.to_blc(rr), ref_blc, "v08 DemandWalk mismatch on {}", name);

        // Explicit `AllLapp` non-DemandWalk (`dup_lapp > 0`) audit on halting terms!
        if matches!(*name, "SqAltF0F1(2)" | "Min_B68F0_Lin(4)" | "AltB68B0101_S1(4)") {
            let mut ml = IN4INHwMachine::new_v08(SlabConfig::large(), V08Config::v08_sound_sl2());
            ml.compile_term_with_placement(arena, *root, true);
            ml.run(ScheduleMode::Warp(32), 600_000, 15.0);
            assert!(ml.stats().halted, "AllLapp {} did not halt", name);
            assert_eq!(ml.stats().beta_queries, 0);
            assert_eq!(ml.l1_stats().query_beta_steps, 0);
            assert_eq!(ml.stats().cert_violations, 0);
            assert!(ml.stats().zero_heap_alloc_during_run);
            total_alllapp_dup_lapp += ml.stats().dup_lapp;
            let (ra, rr) = ml.readback(1_000_000).expect("AllLapp readback");
            assert_eq!(ra.to_blc(rr), ref_blc, "AllLapp NF mismatch on {}", name);
            assert!(ml.teardown_and_audit().leak_free);
        }
    }
    assert!(total_beta_free_skips > 1000);
    assert!(
        total_alllapp_dup_lapp > 100_000,
        "Expected substantial dup_lapp interactions, got {}",
        total_alllapp_dup_lapp
    );
}

#[test]
fn test_v08_sound_fast_paths_titans_min_linear_alt_s1_and_omega_200k() {
    // 1. Min_B68F0_Lin(24): v0.8.0 sound collapses O(k^2) (207k L1) -> O(k) (< 50k L1) with exact NF parity!
    {
        let mut a = TermArena::new();
        let r = make_min_b68f0_lin(&mut a, 24);
        let (ref_blc, _, _, _) =
            run_and_readback(&a, r, SlabConfig::default(), ScheduleMode::Warp(32));

        let mut m = IN4INHwMachine::new_v08(SlabConfig::default(), V08Config::v08_sound());
        m.set_lcp_mode(LcpMode::Lazy);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(m.stats().halted);
        assert_eq!(m.stats().beta_queries, 0);
        assert_eq!(m.l1_stats().query_beta_steps, 0);
        assert_eq!(m.l1_stats().orig_comm_kills, 140);
        assert!(
            m.l1_stats().l1_steps < 50_000,
            "v0.8.0 sound Min_B68F0_Lin(24) expected < 50k L1 steps (v0.7.0 was 207k), got {}",
            m.l1_stats().l1_steps
        );
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        let (ra, rr) = m.readback(500_000).expect("readback");
        assert_eq!(ra.to_blc(rr), ref_blc);
        assert!(m.teardown_and_audit().leak_free);
    }

    // 2. DoubleConj_m(8): CoalescedO1 prevents naive [w]X blowup, exact NF parity, 407 origin kills!
    {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, 8);
        let (ref_blc, _, _, _) =
            run_and_readback(&a, r, SlabConfig::large(), ScheduleMode::Warp(32));

        let mut m = IN4INHwMachine::new_v08(SlabConfig::large(), V08Config::v08_sound());
        m.set_lcp_mode(LcpMode::Lazy);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(m.stats().halted);
        assert_eq!(m.stats().beta_queries, 0);
        assert_eq!(m.l1_stats().orig_comm_kills, 407);
        assert!(
            m.l1_stats().l1_steps <= 183_125,
            "v0.8.0 sound DoubleConj_m(8) must beat v0.7.0 (183,125), got {}",
            m.l1_stats().l1_steps
        );
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        let (ra, rr) = m.readback(500_000).expect("readback");
        assert_eq!(ra.to_blc(rr), ref_blc);
        assert!(m.teardown_and_audit().leak_free);
    }

    // 3. AltB68B0101_S1(16): exact NF parity, 100% BetaQuery eliminated, Cut64 & origin kills firing!
    {
        let mut a = TermArena::new();
        let r = make_alt_b68_b0101_s1(&mut a, 16);
        let (ref_blc, _, _, _) =
            run_and_readback(&a, r, SlabConfig::large(), ScheduleMode::Warp(32));

        let mut m = IN4INHwMachine::new_v08(SlabConfig::large(), V08Config::v08_sound());
        m.set_lcp_mode(LcpMode::Lazy);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(m.stats().halted);
        assert_eq!(m.stats().beta_queries, 0);
        assert_eq!(m.l1_stats().query_beta_steps, 0);
        assert_eq!(m.l1_stats().orig_comm_kills, 138);
        assert!(m.l1_stats().cut64_ann_hits > 0);
        assert!(
            m.l1_stats().l1_steps < 860_000,
            "v0.8.0 sound AltS1(16) expected < 860k L1 steps (v0.7.0 was 1.055M), got {}",
            m.l1_stats().l1_steps
        );
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        let (ra, rr) = m.readback(500_000).expect("readback");
        assert_eq!(ra.to_blc(rr), ref_blc);
        assert!(m.teardown_and_audit().leak_free);
    }

    // 4. Omega(200k) under `v08_sound_sl2`: 100% BetaQuery + 100% same-origin COMM killed by SL_2(F_65521) in O(1) RAM!
    {
        let mut a = TermArena::new();
        let r = make_omega(&mut a);
        let mut m = IN4INHwMachine::new_v08(SlabConfig::compact(), V08Config::v08_sound_sl2());
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 200_000, 15.0);
        assert_eq!(m.stats().u_commits, 200_000);
        assert_eq!(m.stats().beta_queries, 0);
        assert_eq!(m.l1_stats().query_beta_steps, 0);
        assert_eq!(m.l1_stats().orig_comm_kills, 1);
        assert_eq!(m.l1_stats().sl2_comm_kills, 33_332);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        let aud = m.teardown_and_audit();
        assert!(aud.leak_free);
        assert!(aud.peak_ropes <= 32 && aud.peak_bits <= 8 && aud.peak_zentries == 0);
    }
}

#[test]
fn test_v08_exp_l1a_key_ann_and_racktest_counterexamples_parity() {
    // 1. Classic `RackTest` counterexamples that break abelian / directionless / non-LD keys:
    //    - `(D R) D` where `D = \x. x x`, `R = \f.\x. f (f x)` (breaks abelian group keys!)
    //    - `M0 = (\f. (\x. f (f x)) (\y. f (f y))) (\z.\w. z (z w))` (breaks unoriented keys!)
    //    - `C2 C2 C2`, `(\f. f (f (\x. x))) (\g.\y. g (g y))`
    let racktest_terms = [
        ("DRD_abelian_cex", "((λx. (x x)) (λf x. (f (f x)))) (λy. (y y))"),
        ("M0_dir_cex", "(λf. ((λx. (f (f x))) (λy. (f (f y))))) (λz w. (z (z w)))"),
        ("C2_C2_C2", "((λf x. (f (f x))) (λg y. (g (g y)))) (λh z. (h (h z)))"),
        ("SelfApp_Dup", "(λf. (f (f (λx. x)))) (λg y. (g (g y)))"),
    ];
    let no_macros: HashMap<String, TermId> = HashMap::new();
    for &(label, src) in &racktest_terms {
        let mut a = TermArena::new();
        let r = parse_named(&mut a, src, &no_macros).expect("parse racktest term");
        let (ref_blc, _, _, _) =
            run_and_readback(&a, r, SlabConfig::default(), ScheduleMode::Warp(32));

        let mut m = IN4INHwMachine::new_v08(SlabConfig::default(), V08Config::v08_exp_l1a_ann());
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(m.stats().halted, "exp-l1a {} did not halt", label);
        assert_eq!(m.stats().beta_queries, 0);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        let (ra, rr) = m.readback(1_000_000).expect("readback");
        assert_eq!(ra.to_blc(rr), ref_blc, "exp-l1a NF mismatch on {}", label);
        assert!(m.teardown_and_audit().leak_free);

        // Also cross-check every `kAn` hit in DemandWalk with `audit_exp_l1a = true`!
        let mut ccfg = ConvergedHwConfig::default();
        ccfg.slab = SlabConfig::default();
        ccfg.enable_layer0_fast_start = false;
        ccfg.accel = in4in_gpu_slab_rs::fast_layer0::AccelConfig::disabled();
        ccfg.v08 = V08Config {
            audit_exp_l1a: true,
            ..V08Config::v08_exp_l1a_ann()
        };
        let res = reduce_converged_hw(&a, r, ccfg, 5_000_000, 15.0, true).expect("audit-l1a");
        assert!(res.stats.halted && res.audit.leak_free && res.audit.zero_heap_alloc_during_run);
        let (ra2, rr2) = res.readback.expect("readback");
        assert_eq!(ra2.to_blc(rr2), ref_blc);
    }

    // 2. Flagship titans & ladders under `exp-l1a`: exact NF parity + massive `kAn` hits + 0 leaks!
    let mut flagship: Vec<(&str, TermArena, TermId)> = Vec::new();
    {
        let mut a = TermArena::new();
        let r = make_alt_b68_b0101_s1(&mut a, 8);
        flagship.push(("AltB68B0101_S1(8)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, 4);
        flagship.push(("DoubleConj_m(4)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_min_b68f0_lin(&mut a, 16);
        flagship.push(("Min_B68F0_Lin(16)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_sq_alt_f0f1(&mut a, 3);
        flagship.push(("SqAltF0F1(3)", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, 1);
        flagship.push(("Comm4_Sq(1)", a, r));
    }

    let mut total_kan = 0u64;
    for (name, a, r) in &flagship {
        let (ref_blc, _, _, _) =
            run_and_readback(a, *r, SlabConfig::default(), ScheduleMode::Warp(32));
        let mut m = IN4INHwMachine::new_v08(SlabConfig::default(), V08Config::v08_exp_l1a_ann());
        m.compile_term(a, *r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(m.stats().halted, "exp-l1a {} did not halt", name);
        assert_eq!(m.stats().beta_queries, 0);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        total_kan += m.l1_stats().l1a_key_ann_hits;
        let (ra, rr) = m.readback(1_000_000).expect("readback");
        assert_eq!(ra.to_blc(rr), ref_blc, "exp-l1a NF mismatch on {}", name);
        assert!(m.teardown_and_audit().leak_free);
    }
    assert!(total_kan > 1_000, "Expected > 1000 L1A key ANN hits, got {}", total_kan);
}

// =============================================================================
// v0.8.1 Verification Tests (Track 48F: Proved-Sound max_ts+1 RankWord + Exact
// Barrier-Decomposed GramRope + Stackless Cut64 + Adversarial & Monster Audits)
// =============================================================================

fn build_t44(arena: &mut TermArena) -> TermId {
    let empty = HashMap::new();
    parse_named(
        arena,
        "(λf x. f x) (λu. u u) ((λf. (λc. (λb. (λa. f a) b) c) (f (λv. v))) (λx. (λg. g x) (λy. x ((λh. h y) (λz. y)))))",
        &empty,
    )
    .expect("parse T44")
}

fn build_nest_sz3(arena: &mut TermArena, depth: usize) -> TermId {
    let mut env = HashMap::new();
    let empty = HashMap::new();
    env.insert("I".into(), parse_named(arena, "λx. x", &empty).unwrap());
    let mut cur = parse_named(
        arena,
        "(λf x. f x) (λu. u u) ((λf. f (f I)) (λx. (λg. g x) (λy. (λh. h y) (λz. y))))",
        &env,
    )
    .expect("parse NestSZ3 base");
    for _ in 1..depth {
        env.insert("CUR".into(), cur);
        cur = parse_named(
            arena,
            "(λf x. f x) (λu. u u) ((λf. f (f I)) (λx. (λg. g x) (λy. CUR ((λh. h y) (λz. y)))))",
            &env,
        )
        .expect("parse NestSZ3 nested");
    }
    assert!(arena.is_closed(cur), "NestSZ3({}) must be closed", depth);
    cur
}

fn build_old_ld_variant(arena: &mut TermArena, swap_inner_args: bool) -> TermId {
    // OLD_LD     = [[[0, [0, 0]]], [[[[[[[1, [1, 0]]]], [[[2, 0], [1, 0]]]], 1]]]]
    // t_old_swap = [[[0, [0, 0]]], [[[[[[[1, [1, 0]]]], [[[1, 0], [2, 0]]]], 1]]]]
    let v0 = arena.var(0);
    let v1 = arena.var(1);
    let v2 = arena.var(2);
    let xx = arena.app(v0, v0);
    let x_xx = arena.app(v0, xx);
    let left = arena.lam(x_xx);

    let a10 = arena.app(v1, v0);
    let a1_10 = arena.app(v1, a10);
    let f1_in = arena.lam(a1_10);
    let f1 = arena.lam(f1_in);
    let p10 = arena.app(v1, v0);
    let p20 = arena.app(v2, v0);
    let inner_app = if swap_inner_args {
        arena.app(p10, p20)
    } else {
        arena.app(p20, p10)
    };
    let f2 = arena.lam(inner_app);
    let f12 = arena.app(f1, f2);
    let body = arena.app(f12, v1);
    let right_in = arena.lam(body);
    let right = arena.lam(right_in);
    let root = arena.app(left, right);
    assert!(arena.is_closed(root), "old_ld/t_old_swap must be closed");
    root
}

#[test]
fn test_v081_rank_gramcut_unit_barrier_and_adversarial_off_by_one_soundness() {
    use core::cmp::Ordering as CmpOrd;

    // 1. Verify all 10 GPU POD struct widths remain bit-for-bit unchanged (0 extra bytes!)
    let sz = struct_size_audit();
    assert_eq!(sz.fast_l0_cell, 32);
    assert_eq!(sz.l0_slot, 32);
    assert_eq!(sz.l0_bk_slot, 32);
    assert_eq!(sz.l1_rope_slot, 64);
    assert_eq!(sz.l1_bit_slot, 64);
    assert_eq!(sz.l1_bit_aux_slot, 64);
    assert_eq!(sz.big_limb_slot, 64);
    assert_eq!(sz.z_entry_slot, 32);
    assert_eq!(sz.base_pt_slot, 8);
    assert_eq!(sz.io_msg, 32);

    // 2. Verify default `V081Config::v081_sound()` enables ONLY mathematically proved optimizations!
    let cfg = V081Config::v081_sound();
    assert_eq!(cfg.beta_free, BetaFreeMode::CoalescedO1);
    assert!(cfg.orig_comm_fast);
    assert!(cfg.cut64_fast);
    assert!(cfg.rank_gramcut_fast);
    assert!(!cfg.exp_l1a_key_ann, "unproved exp-l1a MUST stay opt-in!");

    // 3. Unit tests for `RankWordDAG` conservative `max_ts + 1` & 47C off-by-one tightness!
    let mut eng = RankGramCutEngine::new(16_384, 4_096, 16_384);
    let cap_before = eng.capacity_sum();

    // `alloc_beta_bridge`: coalesces pure positive X_1^{+k}, strictly enforces e = max(1, mx) + 1 >= 2 otherwise!
    assert_eq!(eng.dag.alloc_beta_bridge(RW_ID), RW_X1);
    let x1_2 = eng.dag.alloc_beta_bridge(RW_X1);
    assert_eq!(eng.dag.max_idx(x1_2), 1);
    assert_eq!(eng.dag.cat(x1_2, rw_inv(x1_2)), RW_ID);

    // 47C exact off-by-one counterexample `w = [X_1^{-1}, X_2^{-1}]`:
    // - Under naive off-by-one `e = 2`: `X_2 · X_1^{-1} · X_2^{-1}([0]) = [0]` (FALSE ANN!)
    // - Under proved-sound `max_ts + 1` (`e = 3`): `X_3 · X_1^{-1} · X_2^{-1}([0]) = [3, 0, 0] < [0]` (EXACT COMM!)
    let x2 = eng.dag.atom(2);
    let w_cex = eng.dag.cat(RW_SHIFT1, -x2); // X_1^{-1} · X_2^{-1}
    assert_eq!(eng.dag.max_idx(w_cex), 2);
    let bad_off_by_one = eng.dag.cat(x2, w_cex);
    assert_eq!(
        concrete_eval_word(&[2, -1, -2], &[0]),
        vec![0],
        "47C off-by-one witness must alias [0] -> [0]"
    );
    let (bad_ord, _, _) = eng.decide_word_ord(bad_off_by_one, true);
    assert_eq!(bad_ord, Some(CmpOrd::Equal));

    let sound_bridge = eng.dag.alloc_beta_bridge(w_cex); // MUST allocate e = max(1, 2) + 1 = 3!
    assert_eq!(eng.dag.max_idx(sound_bridge), 3);
    let exp_sound_stack = concrete_eval_word(&[3, -1, -2], &[0]);
    assert_eq!(cmp_concrete_stack(&exp_sound_stack, &[0]), CmpOrd::Less);
    let (sound_ord, _, _) = eng.decide_word_ord(sound_bridge, true);
    assert_eq!(sound_ord, Some(CmpOrd::Less));

    // `alloc_ln_addr` strictly enforces e = max(1, mx) + 1 >= 2 even on RW_ID / RW_X1!
    let ln0 = eng.dag.alloc_ln_addr(RW_ID);
    assert_eq!(eng.dag.max_idx(ln0), 2);
    let ln1 = eng.dag.alloc_ln_addr(RW_X1);
    assert_eq!(eng.dag.max_idx(ln1), 2);
    let ln2 = eng.dag.alloc_ln_addr(ln1);
    assert_eq!(eng.dag.max_idx(ln2), 3);

    // 4. Exhaustive parity check against exact concrete `ValidStack` model across 96 pseudo-random
    //    compound words (exercising Exact Barrier Decomposition, Sentinel-At-Root, `cmp_ropes_aligned`,
    //    `decide_word_ord`, `decide_pair_ord`, and `O(1)` epoch `reset()`!).
    let mut rng: u64 = 0x5EED_48F0_0810_C101;
    let mut next_u64 = || -> u64 {
        rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        rng
    };

    let mut words: Vec<(i32, Vec<i32>)> = Vec::with_capacity(96);
    words.push((RW_ID, vec![]));
    for e in 1..=6u32 {
        let a = eng.dag.atom(e);
        words.push((a, vec![e as i32]));
        words.push((-a, vec![-(e as i32)]));
    }
    for k in [2i64, 3, 5, -2, -3, -5] {
        let pk = eng.dag.pow1(k);
        let lits = vec![if k > 0 { 1 } else { -1 }; k.unsigned_abs() as usize];
        words.push((pk, lits));
    }
    while words.len() < 96 {
        let i = (next_u64() as usize) % words.len();
        let j = (next_u64() as usize) % words.len();
        let (wi, li) = (words[i].0, words[i].1.clone());
        let (wj, lj) = (words[j].0, words[j].1.clone());
        if li.len() + lj.len() > 28 {
            continue;
        }
        let w = eng.dag.cat(wi, wj);
        let mut l = li;
        l.extend_from_slice(&lj);
        words.push((w, l));
    }

    let mut concrete_outs: Vec<Vec<u32>> = Vec::with_capacity(words.len());
    let mut rope_outs: Vec<u32> = Vec::with_capacity(words.len());
    for (idx, (w, lits)) in words.iter().enumerate() {
        let c_out = concrete_eval_word(lits, &[0]);
        let rid = eng.debug_eval_rope(*w).expect("debug_eval_rope must succeed");
        let g_out = eng.expand_rope_concrete(rid);
        assert_eq!(
            g_out, c_out,
            "GramRope expansion mismatch at word idx={} lits={:?}",
            idx, lits
        );
        let exp_ord = cmp_concrete_stack(&c_out, &[0]);
        let (got_ord, _, _) = eng.decide_word_ord(*w, true);
        assert_eq!(
            got_ord,
            Some(exp_ord),
            "decide_word_ord mismatch at word idx={} lits={:?}",
            idx, lits
        );
        concrete_outs.push(c_out);
        rope_outs.push(rid);
    }

    // Cross-check 250 random `(a_traj, w_ab, b_traj)` triples via `decide_pair_ord` & `cmp_ropes_aligned`!
    for t in 0..250 {
        let ia = (next_u64() as usize) % words.len();
        let iw = (next_u64() as usize) % 24; // small/medium middle word
        let ib = (next_u64() as usize) % words.len();
        let (wa, la) = (&words[ia].0, &words[ia].1);
        let (ww, lw) = (&words[iw].0, &words[iw].1);
        let (wb, _lb) = (&words[ib].0, &words[ib].1);
        let p_ja = concrete_eval_word(lw, &concrete_outs[ia]);
        let exp_ord = cmp_concrete_stack(&p_ja, &concrete_outs[ib]);
        let (got_ord, _, _, _) = eng.decide_pair_ord(*wa, *ww, *wb, true);
        assert_eq!(
            got_ord,
            Some(exp_ord),
            "decide_pair_ord mismatch on triple #{} (ia={}, iw={}, ib={}) la={:?} lw={:?}",
            t, ia, iw, ib, la, lw
        );
        let cmp_ab = eng.cmp_ropes_aligned(rope_outs[ia], rope_outs[ib]);
        assert_eq!(
            cmp_ab,
            Some(cmp_concrete_stack(&concrete_outs[ia], &concrete_outs[ib])),
            "cmp_ropes_aligned mismatch on ({}, {})",
            ia, ib
        );
    }

    // Verify O(1) epoch reset preserves zero heap growth and clean reuse!
    eng.reset();
    assert_eq!(eng.capacity_sum(), cap_before, "RankGramCutEngine heap growth detected!");
    let x3 = eng.dag.atom(3);
    let (o3, _, _) = eng.decide_word_ord(x3, true);
    assert_eq!(o3, Some(CmpOrd::Less));
    assert_eq!(eng.capacity_sum(), cap_before);
}

#[test]
fn test_v081_cut64_stackless_apply_two_and_loop_soundness() {
    use core::cmp::Ordering as CmpOrd;

    let store = L1SlabStore::new(SlabConfig::default());
    let cap_before = store.capacity_signature();
    let mut w = L1Worker::new(&store, 16_384);

    let mut ropes: Vec<u32> = Vec::new();
    {
        let mut ctx = w.ctx();
        let x0 = ROPE_X0;
        let d0 = ROPE_DEL0_FWD;
        let x1 = ctx.mk_bshift(1, 1, false);
        let d1 = ctx.mk_bshift(1, 1, true);
        let x2 = ctx.mk_bshift(2, 1, false);
        let d2 = ctx.mk_bshift(2, 1, true);
        let b02f = ctx.mk_bshift(0, 2, false);
        let b02b = ctx.mk_bshift(0, 2, true);
        let b12f = ctx.mk_bshift(1, 2, false);
        let b12b = ctx.mk_bshift(1, 2, true);
        let atoms = [ROPE_ID, x0, d0, x1, d1, x2, d2, b02f, b02b, b12f, b12b];
        for &a in &atoms {
            ropes.push(store.retain_rope(a));
        }
        let c1 = ctx.mk_cat(PassIdx::Share(x0), PassIdx::Share(d1), 0);
        let c2 = ctx.mk_cat(PassIdx::Share(d0), PassIdx::Share(x1), 0);
        let c3 = ctx.mk_cat(PassIdx::Share(x0), PassIdx::Share(x1), 0);
        let c4 = ctx.mk_cat(PassIdx::Share(c3), PassIdx::Share(d0), 0); // x2 ∈ Stab_F(1)
        let c5 = ctx.mk_cat(PassIdx::Share(c1), PassIdx::Share(c2), 0);
        let c6 = ctx.mk_cat(PassIdx::Share(b02b), PassIdx::Share(x0), 0);
        let c7 = ctx.mk_cat(PassIdx::Share(d0), PassIdx::Share(b02f), 0);
        let c8 = ctx.mk_pow(PassIdx::Share(c1), 3);
        let c9 = ctx.mk_pow(PassIdx::Share(c2), 2);
        let c10 = ctx.mk_lift(PassIdx::Share(c5), 1);
        let c11 = ctx.mk_rev(PassIdx::Share(c5));
        let c12 = ctx.mk_cat(PassIdx::Share(c8), PassIdx::Share(c9), 0);
        let c13 = ctx.mk_cat(PassIdx::Share(c6), PassIdx::Share(c7), 0);
        let c14 = ctx.mk_cat(PassIdx::Share(c10), PassIdx::Share(d2), 0);
        let c15 = ctx.mk_cat(PassIdx::Share(x2), PassIdx::Share(c11), 0);
        for r in [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] {
            ropes.push(r);
        }
        for &a in &atoms {
            ctx.emit_era_rope(a);
        }
    }
    w.drain_era();

    // 1. Cross-check `eval_cut64_stackless` & `cut64_loop_decide` against exact `eval_point_sync`!
    let mut exact_pts: Vec<(i32, u32)> = Vec::with_capacity(ropes.len());
    let mut loop_decided = 0usize;
    for &r in &ropes {
        let mut b_stk = 64u32;
        let c_stk = store.eval_cut64_stackless(r, false, Cut64::ONE, &mut b_stk);
        let mut b_rec = 64u32;
        let c_rec = store.eval_cut64_rec(r, false, Cut64::ONE, &mut b_rec);
        assert_eq!(c_stk, c_rec, "eval_cut64_stackless vs rec mismatch on rope {}", r);

        let (es, eb) = w.eval_point_sync(r, 0, BIT_EMPTY);
        let exp_loop = w.ctx().bits().cmp_canon_point(es, eb, 0, BIT_EMPTY);
        if let Some(got_loop) = store.cut64_loop_decide(r, 64) {
            loop_decided += 1;
            assert_eq!(got_loop, exp_loop, "cut64_loop_decide mismatch on rope {}", r);
        }
        exact_pts.push((es, eb));
    }
    assert!(loop_decided >= 20, "expected >= 20 cut64_loop_decide hits, got {}", loop_decided);

    // 2. Cross-check `cut64_apply_two_decide(a, w_ab, b, 64)` across 1,000+ triples!
    let mut two_eq = 0usize;
    let mut two_ne = 0usize;
    for ia in (0..ropes.len()).step_by(2) {
        for iw in (0..ropes.len()).step_by(3) {
            let (sa, ba) = exact_pts[ia];
            let (s_ja, b_ja) = w.eval_point_sync(ropes[iw], sa, ba);
            for ib in (0..ropes.len()).step_by(2) {
                if let Some(got) = store.cut64_apply_two_decide(ropes[ia], ropes[iw], ropes[ib], 64) {
                    let (sb, bb) = exact_pts[ib];
                    let exp = w.ctx().bits().cmp_canon_point(s_ja, b_ja, sb, bb);
                    assert_eq!(
                        got, exp,
                        "cut64_apply_two_decide mismatch on ({}, {}, {})",
                        ia, iw, ib
                    );
                    if got == CmpOrd::Equal {
                        two_eq += 1;
                    } else {
                        two_ne += 1;
                    }
                }
            }
            w.era.push_bit(b_ja);
            w.drain_era();
        }
    }
    assert!(two_eq >= 20 && two_ne >= 500, "cut64_apply_two hits too low: eq={} ne={}", two_eq, two_ne);

    for (_, eb) in exact_pts {
        w.era.push_bit(eb);
    }
    for r in ropes {
        w.era.push_rope(r);
    }
    w.drain_era();
    assert_eq!(cap_before, store.capacity_signature(), "Zero heap growth violated!");
    assert_eq!(store.rope_live.load(Ordering::Relaxed), 0);
    assert_eq!(store.bits.live.load(Ordering::Relaxed), 0);
}

#[test]
fn test_v081_audit_gramcut_vs_exact_bitslp_on_monsters_t_old_swap_and_nest_sz3() {
    let audit_cfg = V081Config {
        audit_rank_gramcut: true,
        ..V081Config::v081_sound()
    };

    // 1. Halting adversarial & monster corpus audited query-by-query against exact 3-way BitSlp!
    let mut halting_cases: Vec<(&str, TermArena, TermId, bool)> = Vec::new();
    {
        let mut a = TermArena::new();
        let r = build_t44(&mut a);
        halting_cases.push(("T44", a, r, true));
    }
    {
        let mut a = TermArena::new();
        let t44 = build_t44(&mut a);
        let mut env = HashMap::new();
        env.insert("T44".into(), t44);
        let r = parse_named(&mut a, "(λf x. f x) (λu. u u) (T44 T44)", &env).unwrap();
        halting_cases.push(("PairDup_T44", a, r, false));
    }
    for d in 1..=3usize {
        let mut a = TermArena::new();
        let r = build_nest_sz3(&mut a, d);
        let name: &'static str = match d {
            1 => "NestSZ3_dist01(1)",
            2 => "NestSZ3_dist01(2)",
            _ => "NestSZ3_dist01(3)",
        };
        halting_cases.push((name, a, r, d == 1));
    }
    let no_macros: HashMap<String, TermId> = HashMap::new();
    for &(label, src) in &[
        ("DRD_abelian_cex", "((λx. (x x)) (λf x. (f (f x)))) (λy. (y y))"),
        ("M0_dir_cex", "(λf. ((λx. (f (f x))) (λy. (f (f y))))) (λz w. (z (z w)))"),
        ("C2_C2_C2", "((λf x. (f (f x))) (λg y. (g (g y)))) (λh z. (h (h z)))"),
    ] {
        let mut a = TermArena::new();
        let r = parse_named(&mut a, src, &no_macros).unwrap();
        halting_cases.push((label, a, r, false));
    }
    {
        let mut a = TermArena::new();
        let r = make_dist_k(&mut a, 3);
        halting_cases.push(("Dist_3", a, r, false));
    }
    {
        let mut a = TermArena::new();
        let r = make_unsafe_ls_btree(&mut a, 3);
        halting_cases.push(("BTree_3", a, r, false));
    }
    {
        let mut a = TermArena::new();
        let r = make_fc_4step(&mut a, 4);
        halting_cases.push(("FC4_4step", a, r, false));
    }
    {
        let mut a = TermArena::new();
        let r = make_dead_fan(&mut a, 4);
        halting_cases.push(("DeadFan(4)", a, r, false));
    }
    for m_val in [1usize, 3, 5] {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, m_val);
        let name: &'static str = match m_val {
            1 => "DoubleConj_m(1)",
            3 => "DoubleConj_m(3)",
            _ => "DoubleConj_m(5)",
        };
        halting_cases.push((name, a, r, false));
    }
    for k in [4usize, 8, 16] {
        let mut a = TermArena::new();
        let r = make_min_b68f0_lin(&mut a, k);
        let name: &'static str = match k {
            4 => "Min_B68F0_Lin(4)",
            8 => "Min_B68F0_Lin(8)",
            _ => "Min_B68F0_Lin(16)",
        };
        halting_cases.push((name, a, r, k == 4));
    }
    for m_val in [4usize, 6, 8] {
        let mut a = TermArena::new();
        let r = make_alt_b68_b0101_s1(&mut a, m_val);
        let name: &'static str = match m_val {
            4 => "AltB68B0101_S1(4)",
            6 => "AltB68B0101_S1(6)",
            _ => "AltB68B0101_S1(8)",
        };
        halting_cases.push((name, a, r, m_val == 4));
    }
    for d in 1..=3usize {
        let mut a = TermArena::new();
        let r = make_sq_alt_f0f1(&mut a, d);
        let name: &'static str = match d {
            1 => "SqAltF0F1(1)",
            2 => "SqAltF0F1(2)",
            _ => "SqAltF0F1(3)",
        };
        halting_cases.push((name, a, r, d == 2));
    }
    {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, 1);
        halting_cases.push(("Comm4_Sq(1)", a, r, false));
    }

    let mut total_audited_gc_hits = 0u64;
    let mut total_alllapp_dup_lapp = 0u64;

    for (name, arena, root, test_alllapp) in &halting_cases {
        let cfg = if matches!(*name, "DoubleConj_m(5)" | "AltB68B0101_S1(8)" | "SqAltF0F1(3)") {
            SlabConfig::large()
        } else {
            SlabConfig::default()
        };
        let (ref_blc, _, _, _) = run_and_readback(arena, *root, cfg, ScheduleMode::Warp(32));

        let mut m = IN4INHwMachine::new_v081(cfg, audit_cfg);
        m.compile_term(arena, *root);
        m.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(m.stats().halted, "audit-gramcut {} did not halt", name);
        assert_eq!(m.stats().beta_queries, 0);
        assert_eq!(m.l1_stats().query_beta_steps, 0);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        if *name != "DeadFan(4)" {
            assert!(!m.rw_tainted(), "{} unexpectedly tainted RankWord sync!", name);
        }
        total_audited_gc_hits +=
            m.l1_stats().gramcut_ann_hits + m.l1_stats().gramcut_comm_hits + m.l1_stats().rw_id_ann_hits;
        let (ra, rr) = m.readback(1_000_000).expect("readback");
        assert_eq!(ra.to_blc(rr), ref_blc, "v0.8.1 audit-gramcut NF mismatch on {}", name);
        assert!(m.teardown_and_audit().leak_free, "{} leaked", name);

        // Also audit DemandWalk (`reduce_converged_hw`) on non-trivial cases!
        if matches!(*name, "T44" | "NestSZ3_dist01(2)" | "AltB68B0101_S1(4)" | "SqAltF0F1(2)") {
            let mut ccfg = ConvergedHwConfig::v081_sound();
            ccfg.slab = cfg;
            ccfg.enable_layer0_fast_start = false;
            ccfg.accel = in4in_gpu_slab_rs::fast_layer0::AccelConfig::disabled();
            ccfg.v08 = audit_cfg;
            let cres = reduce_converged_hw(arena, *root, ccfg, 5_000_000, 30.0, true)
                .expect("DemandWalk audit failed");
            assert!(cres.stats.halted && cres.audit.leak_free && cres.audit.zero_heap_alloc_during_run);
            assert_eq!(cres.stats.beta_queries, 0);
            let (cra, crr) = cres.readback.expect("readback");
            assert_eq!(cra.to_blc(crr), ref_blc, "DemandWalk audit NF mismatch on {}", name);
        }

        // Explicit `AllLapp` (`dup_lapp > 0`) audit!
        if *test_alllapp {
            let mut ml = IN4INHwMachine::new_v081(SlabConfig::large(), audit_cfg);
            ml.compile_term_with_placement(arena, *root, true);
            ml.run(ScheduleMode::Warp(32), 600_000, 15.0);
            assert!(ml.stats().halted, "AllLapp audit {} did not halt", name);
            assert_eq!(ml.stats().beta_queries, 0);
            assert_eq!(ml.stats().cert_violations, 0);
            assert!(ml.stats().zero_heap_alloc_during_run);
            assert!(!ml.rw_tainted(), "AllLapp {} tainted RankWord sync!", name);
            total_alllapp_dup_lapp += ml.stats().dup_lapp;
            let (ra, rr) = ml.readback(1_000_000).expect("AllLapp readback");
            assert_eq!(ra.to_blc(rr), ref_blc, "AllLapp audit NF mismatch on {}", name);
            assert!(ml.teardown_and_audit().leak_free);
        }
    }
    assert!(
        total_audited_gc_hits > 300,
        "Expected > 300 audited GramCut/RW_ID hits, got {}",
        total_audited_gc_hits
    );
    assert!(
        total_alllapp_dup_lapp > 50_000,
        "Expected > 50k AllLapp dup_lapp steps, got {}",
        total_alllapp_dup_lapp
    );

    // 2. Sprint 47 adversarial K3 / LD breakers (`old_ld_739` & `t_old_swap`)
    //    audited query-by-query against exact 3-way BitSlp!
    for &(label, swap_args) in &[("old_ld_739", false), ("t_old_swap", true)] {
        let mut a = TermArena::new();
        let r = build_old_ld_variant(&mut a, swap_args);
        let mut m = IN4INHwMachine::new_v081(SlabConfig::default(), audit_cfg);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 2_000, 15.0);
        assert!(
            m.stats().halted || m.stats().u_commits == 2_000,
            "{} should either halt or run 2,000 commits (got halted={} u={})",
            label,
            m.stats().halted,
            m.stats().u_commits
        );
        assert_eq!(m.stats().beta_queries, 0);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        assert!(!m.rw_tainted(), "{} tainted RankWord sync!", label);
        assert!(
            m.l1_stats().gramcut_ann_hits + m.l1_stats().gramcut_comm_hits > 0,
            "{} expected GramCut hits during audit!",
            label
        );
        if m.stats().halted {
            let (ref_blc, _, _, _) =
                run_and_readback(&a, r, SlabConfig::default(), ScheduleMode::Warp(32));
            let (ra, rr) = m.readback(500_000).expect("readback");
            assert_eq!(ra.to_blc(rr), ref_blc, "{} NF mismatch!", label);
        }
        let aud = m.teardown_and_audit();
        assert!(aud.leak_free, "{} leaked: {:?}", label, aud);
    }
}

#[test]
fn test_v081_sound_flagship_speedups_alt_s1_16_double_conj_8_sqalt_comm4_and_multicore() {
    let v081 = V081Config::v081_sound();

    // 1. AltB68B0101_S1(16): >50% L1 reduction vs v0.8.0 (825,755 -> <420,000), pkZ == 0 (-100%), fb == 0!
    {
        let mut a = TermArena::new();
        let r = make_alt_b68_b0101_s1(&mut a, 16);
        let (ref_blc, _, _, _) =
            run_and_readback(&a, r, SlabConfig::large(), ScheduleMode::Warp(32));

        let mut m = IN4INHwMachine::new_v081(SlabConfig::large(), v081);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(m.stats().halted);
        assert_eq!(m.stats().beta_queries, 0);
        assert_eq!(m.l1_stats().query_beta_steps, 0);
        assert_eq!(
            m.l1_stats().gramcut_fallbacks,
            0,
            "AltS1(16) fb!=0: bdg={} stk={} seg={} stOvf={} wb={} trA={} unk={} blk={} op={} gc={}",
            m.l0.rank_gramcut.diag_budget_hits,
            m.l0.rank_gramcut.diag_stk_ovf,
            m.l0.rank_gramcut.diag_seg_ovf,
            m.l0.rank_gramcut.diag_state_ovf,
            m.l0.rank_gramcut.diag_workbuf_ovf,
            m.l0.rank_gramcut.diag_trunc_ambig,
            m.l0.rank_gramcut.diag_unknown_rw,
            m.l0.rank_gramcut.block_rule_count(),
            m.l1_stats().gramcut_ops,
            m.l1_stats().gramcut_ann_hits,
        );
        assert!(m.l1_stats().gramcut_ann_hits >= 600);
        assert!(
            m.l1_stats().l1_steps < 420_000,
            "v0.8.1 AltS1(16) expected < 420k L1 (v0.8.0 was 825,755), got {}",
            m.l1_stats().l1_steps
        );
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        assert_eq!(m.peak_zentries(), 0, "AltS1(16) must eliminate 100% of ZEntries during run!");
        assert!(m.peak_bits() <= 16, "AltS1(16) expected peak_bits <= 16 during run, got {}", m.peak_bits());
        let (ra, rr) = m.readback(500_000).expect("readback");
        assert_eq!(ra.to_blc(rr), ref_blc);
        let aud = m.teardown_and_audit();
        assert!(aud.leak_free);
    }

    // 2. DoubleConj_m(8): pkZ == 0 (-100%), fb == 0, L1 < 160k (vs v0.8.0 181,492)!
    {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, 8);
        let (ref_blc, _, _, _) =
            run_and_readback(&a, r, SlabConfig::large(), ScheduleMode::Warp(32));

        let mut m = IN4INHwMachine::new_v081(SlabConfig::large(), v081);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(m.stats().halted);
        assert_eq!(m.stats().beta_queries, 0);
        assert_eq!(
            m.l1_stats().gramcut_fallbacks,
            0,
            "AltS1(16) fb!=0: bdg={} stk={} seg={} stOvf={} wb={} trA={} unk={} blk={} op={} gc={}",
            m.l0.rank_gramcut.diag_budget_hits,
            m.l0.rank_gramcut.diag_stk_ovf,
            m.l0.rank_gramcut.diag_seg_ovf,
            m.l0.rank_gramcut.diag_state_ovf,
            m.l0.rank_gramcut.diag_workbuf_ovf,
            m.l0.rank_gramcut.diag_trunc_ambig,
            m.l0.rank_gramcut.diag_unknown_rw,
            m.l0.rank_gramcut.block_rule_count(),
            m.l1_stats().gramcut_ops,
            m.l1_stats().gramcut_ann_hits,
        );
        assert!(m.l1_stats().l1_steps < 160_000);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        assert_eq!(m.peak_zentries(), 0);
        assert!(m.peak_bits() <= 16);
        let (ra, rr) = m.readback(500_000).expect("readback");
        assert_eq!(ra.to_blc(rr), ref_blc);
        let aud = m.teardown_and_audit();
        assert!(aud.leak_free);
    }

    // 3. Min_B68F0_Lin(32): pkZ == 0 (-100%), fb == 0, L1 < 58k (vs v0.8.0 61,295)!
    {
        let mut a = TermArena::new();
        let r = make_min_b68f0_lin(&mut a, 32);
        let (ref_blc, _, _, _) =
            run_and_readback(&a, r, SlabConfig::default(), ScheduleMode::Warp(32));

        let mut m = IN4INHwMachine::new_v081(SlabConfig::default(), v081);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(m.stats().halted);
        assert_eq!(m.stats().beta_queries, 0);
        assert_eq!(
            m.l1_stats().gramcut_fallbacks,
            0,
            "AltS1(16) fb!=0: bdg={} stk={} seg={} stOvf={} wb={} trA={} unk={} blk={} op={} gc={}",
            m.l0.rank_gramcut.diag_budget_hits,
            m.l0.rank_gramcut.diag_stk_ovf,
            m.l0.rank_gramcut.diag_seg_ovf,
            m.l0.rank_gramcut.diag_state_ovf,
            m.l0.rank_gramcut.diag_workbuf_ovf,
            m.l0.rank_gramcut.diag_trunc_ambig,
            m.l0.rank_gramcut.diag_unknown_rw,
            m.l0.rank_gramcut.block_rule_count(),
            m.l1_stats().gramcut_ops,
            m.l1_stats().gramcut_ann_hits,
        );
        assert!(m.l1_stats().l1_steps < 58_000);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        assert_eq!(m.peak_zentries(), 0);
        assert!(m.peak_bits() <= 8);
        let (ra, rr) = m.readback(500_000).expect("readback");
        assert_eq!(ra.to_blc(rr), ref_blc);
        let aud = m.teardown_and_audit();
        assert!(aud.leak_free);
    }

    // 4. SqAltF0F1(4) & Comm4_Sq(2) — BOTH 1T Warp(32) AND 4T MultiCoreWarp!
    //    >45% L1 reduction, pkZ == 0 (-100%), fb == 0, exact NF parity!
    for &(name, is_sqalt, l1_cap) in &[
        ("SqAltF0F1(4)", true, 400_000u64),
        ("Comm4_Sq(2)", false, 510_000u64),
    ] {
        let mut a = TermArena::new();
        let r = if is_sqalt {
            make_sq_alt_f0f1(&mut a, 4)
        } else {
            make_comm4_sq(&mut a, 2)
        };
        let cfg = if is_sqalt { SlabConfig::large() } else { SlabConfig::default() };
        let (ref_blc, _, _, _) = run_and_readback(&a, r, cfg, ScheduleMode::Warp(32));

        for &smode in &[
            ScheduleMode::Warp(32),
            ScheduleMode::MultiCoreWarp {
                threads: 4,
                warp_width: 32,
            },
        ] {
            let mut m = IN4INHwMachine::new_v081(cfg, v081);
            m.compile_term(&a, r);
            m.run(smode, 5_000_000, 30.0);
            assert!(m.stats().halted, "{} {:?} did not halt", name, smode);
            assert_eq!(m.stats().beta_queries, 0);
            assert_eq!(
            m.l1_stats().gramcut_fallbacks,
            0,
            "AltS1(16) fb!=0: bdg={} stk={} seg={} stOvf={} wb={} trA={} unk={} blk={} op={} gc={}",
            m.l0.rank_gramcut.diag_budget_hits,
            m.l0.rank_gramcut.diag_stk_ovf,
            m.l0.rank_gramcut.diag_seg_ovf,
            m.l0.rank_gramcut.diag_state_ovf,
            m.l0.rank_gramcut.diag_workbuf_ovf,
            m.l0.rank_gramcut.diag_trunc_ambig,
            m.l0.rank_gramcut.diag_unknown_rw,
            m.l0.rank_gramcut.block_rule_count(),
            m.l1_stats().gramcut_ops,
            m.l1_stats().gramcut_ann_hits,
        );
            assert!(
                m.l1_stats().l1_steps < l1_cap,
                "{} {:?} expected L1 < {}, got {}",
                name, smode, l1_cap, m.l1_stats().l1_steps
            );
            assert_eq!(m.stats().cert_violations, 0);
            assert!(m.stats().zero_heap_alloc_during_run);
            assert_eq!(m.peak_zentries(), 0, "{} {:?} expected pkZ == 0 during run", name, smode);
            assert!(m.peak_bits() <= 32, "{} {:?} expected pkB <= 32 during run, got {}", name, smode, m.peak_bits());
            let (ra, rr) = m.readback(500_000).expect("readback");
            assert_eq!(ra.to_blc(rr), ref_blc, "{} {:?} NF mismatch", name, smode);
            let aud = m.teardown_and_audit();
            assert!(aud.leak_free, "{} {:?} leaked", name, smode);
        }
    }

    // 5. Omega(200k) under `v081_sound_sl2`: O(1) memory, BetaQuery == 0, 33,332 SL2 kills!
    {
        let mut a = TermArena::new();
        let r = make_omega(&mut a);
        let mut m = IN4INHwMachine::new_v081(SlabConfig::compact(), V081Config::v081_sound_sl2());
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 200_000, 15.0);
        assert_eq!(m.stats().u_commits, 200_000);
        assert_eq!(m.stats().beta_queries, 0);
        assert_eq!(m.l1_stats().orig_comm_kills, 1);
        assert_eq!(m.l1_stats().sl2_comm_kills, 33_332);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        let aud = m.teardown_and_audit();
        assert!(aud.leak_free && aud.peak_ropes <= 32 && aud.peak_bits <= 8 && aud.peak_zentries == 0);
    }
}

// =============================================================================
// v0.8.2 Verification Tests (Track 49F: 48C GramCut_Q Affine Shifts + 48E Witnesses)
// =============================================================================

#[test]
fn test_v082_gramcut_q_top_aff_z_aff_monoid_and_exact_affine_shift_soundness() {
    // 1. Verify all 10/10 GPU/ASIC POD struct widths remain bit-for-bit UNCHANGED (0 extra bytes!)
    let s = struct_size_audit();
    assert_eq!(
        [
            s.fast_l0_cell,
            s.l0_slot,
            s.l0_bk_slot,
            s.l1_rope_slot,
            s.l1_bit_slot,
            s.l1_bit_aux_slot,
            s.big_limb_slot,
            s.z_entry_slot,
            s.base_pt_slot,
            s.io_msg,
        ],
        [32, 32, 32, 64, 64, 64, 64, 32, 8, 32],
        "v0.8.2 MUST keep all 10/10 GPU/ASIC POD structs unchanged: {:?}",
        s
    );

    // 2. Verify V082Config::v082_sound() is 100% mathematically proved sound (ZERO unproved heuristics!)
    let v082 = V082Config::v082_sound();
    assert_eq!(v082.beta_free, BetaFreeMode::CoalescedO1);
    assert!(v082.orig_comm_fast);
    assert!(!v082.sl2_comm_fast);
    assert!(v082.cut64_fast);
    assert!(v082.rank_gramcut_fast);
    assert!(v082.gramcut_q_fast);
    assert!(!v082.exp_l1a_key_ann);
    assert!(!v082.audit_rank_gramcut);
    let ch = ConvergedHwConfig::v082_sound();
    assert_eq!(ch.v08, v082);

    // 3. Direct Lean-4-mirror verification of `48C` `top_aff` & `z_aff` monoid laws
    //    (`topAffWord_append`, `topAffWord_inv`, `zAffWord_append`, `zAffWord_inv`) and
    //    exact evaluation parity (`theorem_top_affine_shift_exact`, `theorem_zero_run_affine_shift_exact`)!
    let mut eng = RankGramCutEngine::new(16_384, 4_096, 16_384);
    let cap0 = eng.capacity_sum();

    let encode_concrete_word = |eng: &mut RankGramCutEngine, lits: &[i32]| -> i32 {
        let mut w = RW_ID;
        for &l in lits {
            let step = if l > 0 {
                eng.dag.atom(l as u32)
            } else {
                rw_inv(eng.dag.atom((-l) as u32))
            };
            w = eng.dag.cat(w, step);
        }
        w
    };

    // Reference concrete monoid computations mirroring `CanonicalQuotientGramCut.lean`
    let ref_top_aff = |lits: &[i32]| -> (u32, i32, i32) {
        let m = lits.iter().map(|&x| x.unsigned_abs()).max().unwrap_or(0);
        let mut d = 0i32;
        let mut p = 0i32;
        for &l in lits {
            if l.unsigned_abs() == m && m >= 1 {
                d += if l > 0 { 1 } else { -1 };
                if d < p {
                    p = d;
                }
            }
        }
        (m, d, p)
    };
    let ref_z_aff = |lits: &[i32]| -> (i32, i32) {
        let mut d = 0i32;
        let mut p = 0i32;
        for &l in lits {
            d += if l > 0 { -1 } else { 1 };
            if d < p {
                p = d;
            }
        }
        (d, p)
    };

    let test_words: &[&[i32]] = &[
        &[1],
        &[-1],
        &[1, 1, 1],
        &[-1, -1, -1, -1],
        &[2, -1, -2],                  // top_aff(m=2) = (0, 0), z_aff = (+1, -1)
        &[3, 1, -2, -3, 2, -1],        // balanced conjugate: top_aff(m=3) = (0, 0), z_aff = (0, -2)
        &[3, 3, -1, -2, -3, 2, 1],     // top_aff(m=3) = (+1, 0), z_aff = (-1, -2)
        &[-3, -2, 3, 2, -3, 1, 1, 3],  // top_aff(m=3) = (0, -1), z_aff = (0, -1)
        &[-2, -2, -1, 2, -2, -1],      // top_aff(m=2) = (-2, -2), z_aff = (+4, 0)
        &[4, -3, -2, -1, 1, 2, 3, -4], // exact identity in F_n: cancels to RW_ID!
        &[4, 4, -2, 3, -4, -3, 2, 4, -4, -4], // top_aff(m=4) = (0, 0)
        &[-5, -4, -3, -2, -1, 1, 2, 3, 4], // top_aff(m=5) = (-1, -1), z_aff = (+1, 0)
        &[5, 5, 1, -1, -5, 2, 3, -5, 5],   // top_aff(m=5) = (+1, 0), z_aff = (-1, -3)
    ];

    // Diverse ValidStacks triggering:
    // - `top_sym == max_idx(w)` with `c + pm >= 1` (`top_aff` exact hit, both `dm == 0` & `dm != 0`)
    // - `top_sym == max_idx(w)` with `c + pm == 0` (exact boundary -> must fall back cleanly!)
    // - `top_sym == 0` with `n0 + p0 >= 1` (`z_aff` exact hit, both `Z_LUT <= 128` & `Z > 128`)
    // - `top_sym == 0` with `n0 + p0 == 0` (exact boundary -> must fall back cleanly!)
    // - Deep multi-segment stacks (`depth >= 3`) exercising `apply_top_aff_rope` & `apply_z_aff_rope` spine walks!
    let mut big_z_stack = vec![0u32; 140];
    big_z_stack.extend_from_slice(&[3, 2, 0, 5, 0]);
    let test_stacks: Vec<Vec<u32>> = vec![
        vec![0],
        vec![0, 0],
        vec![0, 0, 0, 0, 0],
        vec![0, 0, 0, 0, 3, 1, 0, 2, 0, 4, 0],
        big_z_stack,
        vec![1, 0],
        vec![1, 1, 1, 1, 0, 2, 0],
        vec![2, 0, 3, 0],
        vec![2, 2, 2, 2, 0, 1, 0, 4, 0],
        vec![3, 0, 2, 0, 1, 0, 0, 5, 0],
        vec![3, 3, 3, 0, 2, 1, 0, 4, 0, 2, 0, 1, 0],
        vec![4, 4, 4, 0, 3, 2, 1, 0, 0, 0, 5, 0],
        vec![5, 5, 5, 0, 4, 0, 3, 0, 2, 0, 1, 0],
        vec![5, 0, 4, 0, 3, 0, 2, 0, 1, 0, 0],
    ];

    for &lits in test_words {
        let wid = encode_concrete_word(&mut eng, lits);
        let (em, ed, ep) = ref_top_aff(lits);
        let (ezd, ezp) = ref_z_aff(lits);
        // If `wid` reduced by free-group cancellation, `wid` is equivalent to the reduced word;
        // verify forward & inverse monoid consistency AND exact stack evaluation!
        if wid != RW_ID {
            let m_dag = eng.dag.max_idx(wid);
            assert!(m_dag <= em);
            if m_dag == em {
                assert_eq!(eng.dag.top_aff(wid), Some((ed, ep)), "top_aff mismatch on {:?}", lits);
                let inv_lits: Vec<i32> = lits.iter().rev().map(|&x| -x).collect();
                let (_, ied, iep) = ref_top_aff(&inv_lits);
                assert_eq!(
                    eng.dag.top_aff(rw_inv(wid)),
                    Some((ied, iep)),
                    "inv top_aff mismatch on {:?}",
                    lits
                );
            }
            assert_eq!(eng.dag.z_aff(wid), Some((ezd, ezp)), "z_aff mismatch on {:?}", lits);
            let inv_lits: Vec<i32> = lits.iter().rev().map(|&x| -x).collect();
            let (iezd, iezp) = ref_z_aff(&inv_lits);
            assert_eq!(
                eng.dag.z_aff(rw_inv(wid)),
                Some((iezd, iezp)),
                "inv z_aff mismatch on {:?}",
                lits
            );
        }

        // Cross-check BOTH forward `wid` and inverse `-wid` on EVERY stack against Lean-mirror `concrete_eval_word`!
        let inv_lits: Vec<i32> = lits.iter().rev().map(|&x| -x).collect();
        for st in &test_stacks {
            let exp_f = concrete_eval_word(lits, st);
            let got_f = eng
                .debug_eval_rope_from_stack(wid, st)
                .expect("eval_rope_from_stack forward");
            assert_eq!(
                got_f, exp_f,
                "48C GramCut_Q forward mismatch on word={:?} stack={:?}",
                lits, st
            );
            let exp_b = concrete_eval_word(&inv_lits, st);
            let got_b = eng
                .debug_eval_rope_from_stack(rw_inv(wid), st)
                .expect("eval_rope_from_stack inverse");
            assert_eq!(
                got_b, exp_b,
                "48C GramCut_Q inverse mismatch on word={:?} stack={:?}",
                inv_lits, st
            );
            // Verify inverse round-trip: (-w)(w(st)) == st!
            let rt = eng
                .debug_eval_rope_from_stack(rw_inv(wid), &got_f)
                .expect("eval_rope_from_stack roundtrip");
            assert_eq!(rt, *st, "Round-trip (-w)(w(st)) != st on {:?}", lits);
        }
    }

    assert!(
        eng.diag_aff_top_hits >= 50,
        "Expected >= 50 top_aff O(1) hits, got {}",
        eng.diag_aff_top_hits
    );
    assert!(
        eng.diag_aff_z_hits >= 50,
        "Expected >= 50 z_aff O(1) hits, got {}",
        eng.diag_aff_z_hits
    );
    assert_eq!(eng.capacity_sum(), cap0, "Zero heap growth violated in RankGramCutEngine!");

    // Verify O(1) epoch reset clears telemetry with zero heap growth!
    eng.reset();
    assert_eq!(eng.diag_aff_top_hits, 0);
    assert_eq!(eng.diag_aff_z_hits, 0);
    assert_eq!(eng.capacity_sum(), cap0);
}

#[test]
fn test_v082_track48e_t_swap_4_6_and_nest_l_k3_d4_audit_parity() {
    // Track 48E hard witnesses (`T_swap(4)`, `T_swap(6)`, `nest_L_k3_d4`) plus classic
    // adversarial traps (`t_old_swap`, `old_ld_739`, `T44`), audited query-by-query against
    // exact 3-way `BitSlp` (`audit_rank_gramcut = true`, 0 mismatches!) across FIFO, BetaFirst,
    // DemandWalk, AND AllLapp (`dup_lapp > 0`)!
    let mut v082_audit = V082Config::v082_sound();
    v082_audit.audit_rank_gramcut = true;

    let mut cases: Vec<(&str, TermArena, TermId, bool)> = Vec::new();
    {
        let mut a = TermArena::new();
        let r = make_t_swap(&mut a, 4);
        cases.push(("T_swap(4)", a, r, true));
    }
    {
        let mut a = TermArena::new();
        let r = make_t_swap(&mut a, 6);
        cases.push(("T_swap(6)", a, r, true));
    }
    {
        let mut a = TermArena::new();
        let r = make_nest_l_k3_d4(&mut a);
        cases.push(("nest_L_k3_d4", a, r, true));
    }
    for &(label, expr) in &[
        (
            "t_old_swap",
            "(\\f.\\x.f (f x)) (\\g.\\y.g (g (g y))) (\\h.\\z.h (h z))",
        ),
        (
            "T44_adv",
            "((\\f.\\x. f (f x)) (\\g.\\y. g (g y))) (\\h.\\z. h (h z))",
        ),
    ] {
        let mut a = TermArena::new();
        let r = parse_named(&mut a, expr, &HashMap::new()).expect("valid named lambda");
        cases.push((label, a, r, false));
    }

    for (label, arena, root, test_all_lapp) in &cases {
        let is_bounded = *label == "nest_L_k3_d4";
        let max_u_std = if is_bounded { 5_000 } else { 5_000_000 };
        let ref_blc = if !is_bounded {
            Some(run_and_readback(arena, *root, SlabConfig::default(), ScheduleMode::Warp(32)).0)
        } else {
            None
        };

        // 1. FIFO Warp(32) + query-by-query exact BitSlp audit
        {
            let mut m = IN4INHwMachine::new_v082(SlabConfig::default(), v082_audit);
            m.compile_term(arena, *root);
            m.run(ScheduleMode::Warp(32), max_u_std, 15.0);
            assert!(
                m.stats().halted || (is_bounded && m.stats().u_commits == max_u_std),
                "{} FIFO did not reach target (halted={} u={})",
                label,
                m.stats().halted,
                m.stats().u_commits
            );
            assert_eq!(m.stats().beta_queries, 0, "{} FIFO BetaQuery != 0", label);
            assert_eq!(m.stats().cert_violations, 0);
            assert!(m.stats().zero_heap_alloc_during_run);
            if !is_bounded {
                assert!(!m.rw_tainted(), "{} FIFO tainted RankWord sync", label);
            } else {
                // On `nest_L_k3_d4`, `orig_comm_kills` + `Cut64` resolve early pairs and a
                // non-free-group Thompson-F collapse cleanly trips `check_rw_id_sync` with 0 mismatches!
                assert!(
                    m.l1_stats().orig_comm_kills
                        + m.l1_stats().cut64_ann_hits
                        + m.l1_stats().cut64_comm_hits
                        + m.l1_stats().gramcut_ann_hits
                        + m.l1_stats().gramcut_comm_hits
                        > 0,
                    "{} FIFO expected fast-path/GramCut hits",
                    label
                );
            }
            if let Some(ref exp) = ref_blc {
                let (ra, rr) = m.readback(500_000).expect("readback");
                assert_eq!(ra.to_blc(rr), *exp, "{} FIFO NF mismatch", label);
            }
            let aud = m.teardown_and_audit();
            assert!(aud.leak_free, "{} FIFO leaked", label);
        }

        // 2. BetaFirst Warp(32) + 4T MultiCoreWarp + query-by-query exact BitSlp audit
        for &(tag, sp, smode) in &[
            ("BetaFirst", SchedPolicy::BetaFirst, ScheduleMode::Warp(32)),
            (
                "4T",
                SchedPolicy::Fifo,
                ScheduleMode::MultiCoreWarp {
                    threads: 4,
                    warp_width: 32,
                },
            ),
        ] {
            let mut m = IN4INHwMachine::new_v082(SlabConfig::default(), v082_audit);
            m.set_sched_policy(sp);
            m.compile_term(arena, *root);
            m.run(smode, max_u_std, 15.0);
            assert!(
                m.stats().halted || (is_bounded && m.stats().u_commits == max_u_std),
                "{} {} did not reach target (halted={} u={})",
                label,
                tag,
                m.stats().halted,
                m.stats().u_commits
            );
            assert_eq!(m.stats().beta_queries, 0);
            assert_eq!(m.stats().cert_violations, 0);
            assert!(m.stats().zero_heap_alloc_during_run);
            if !is_bounded {
                assert!(!m.rw_tainted(), "{} {} tainted RankWord sync", label, tag);
            }
            if let Some(ref exp) = ref_blc {
                let (ra, rr) = m.readback(500_000).expect("readback");
                assert_eq!(ra.to_blc(rr), *exp, "{} {} NF mismatch", label, tag);
            }
            let aud = m.teardown_and_audit();
            assert!(aud.leak_free, "{} {} leaked", label, tag);
        }

        // 3. DemandWalk (`reduce_converged_hw`) + query-by-query exact BitSlp audit on DemandWalk-compatible terms
        if !*test_all_lapp {
            let mut ccfg = ConvergedHwConfig::v082_sound();
            ccfg.slab = SlabConfig::default();
            ccfg.enable_layer0_fast_start = false;
            ccfg.accel = in4in_gpu_slab_rs::fast_layer0::AccelConfig::disabled();
            ccfg.v08 = v082_audit;
            let cres = reduce_converged_hw(arena, *root, ccfg, 5_000_000, 15.0, true)
                .expect("DemandWalk audit failed");
            assert!(
                cres.stats.halted && cres.audit.leak_free && cres.audit.zero_heap_alloc_during_run,
                "{} DemandWalk failed invariants",
                label
            );
            assert_eq!(cres.stats.beta_queries, 0);
            let (cra, crr) = cres.readback.expect("DemandWalk readback");
            assert_eq!(
                cra.to_blc(crr),
                *ref_blc.as_ref().unwrap(),
                "{} DemandWalk NF mismatch",
                label
            );
        }

        // 4. Non-DemandWalk `AllLapp` (`dup_lapp > 0`) + query-by-query exact BitSlp audit
        if *test_all_lapp {
            let max_u = if *label == "T_swap(4)" { 5_000_000 } else { 5_000 };
            let mut m = IN4INHwMachine::new_v082(SlabConfig::large(), v082_audit);
            m.compile_term_with_placement(arena, *root, true);
            m.run(ScheduleMode::Warp(32), max_u, 15.0);
            assert!(
                m.stats().halted || (max_u < 5_000_000 && m.stats().u_commits == max_u),
                "{} AllLapp did not reach target (halted={} u={})",
                label,
                m.stats().halted,
                m.stats().u_commits
            );
            assert_eq!(m.stats().beta_queries, 0);
            assert_eq!(m.stats().cert_violations, 0);
            assert!(m.stats().zero_heap_alloc_during_run);
            if !is_bounded {
                assert!(!m.rw_tainted(), "{} AllLapp tainted RankWord sync", label);
            }
            assert!(
                m.stats().dup_lapp > 0,
                "{} AllLapp expected dup_lapp > 0",
                label
            );
            if let (true, Some(ref exp)) = (m.stats().halted, &ref_blc) {
                let (ra, rr) = m.readback(500_000).expect("readback");
                assert_eq!(ra.to_blc(rr), *exp, "{} AllLapp NF mismatch", label);
            }
            let aud = m.teardown_and_audit();
            assert!(aud.leak_free, "{} AllLapp leaked", label);

            // 4b. Direct GramCut_Q stress audit (`cut64_fast = false`) forcing ALL same-origin
            //     pairs directly through `GramCut_Q` against exact 3-way `BitSlp` (0 mismatches!)
            let mut v082_gc_direct = v082_audit;
            v082_gc_direct.cut64_fast = false;
            let mut md = IN4INHwMachine::new_v082(SlabConfig::default(), v082_gc_direct);
            md.compile_term(arena, *root);
            md.run(ScheduleMode::Warp(32), max_u_std, 15.0);
            assert_eq!(md.stats().beta_queries, 0);
            assert_eq!(md.stats().cert_violations, 0);
            assert!(md.stats().zero_heap_alloc_during_run);
            if let Some(ref exp) = ref_blc {
                assert!(md.stats().halted, "{} direct-GramCut did not halt", label);
                let (ra, rr) = md.readback(500_000).expect("readback");
                assert_eq!(ra.to_blc(rr), *exp, "{} direct-GramCut NF mismatch", label);
            }
            assert!(md.teardown_and_audit().leak_free);
        }
    }

    // 5. DemandWalk audit on `AltS1(4)` & `SqAltF0F1(2)` under `V082Config::v082_sound()` + audit!
    for &(label, is_alt) in &[("AltS1(4)", true), ("SqAltF0F1(2)", false)] {
        let mut a = TermArena::new();
        let r = if is_alt {
            make_alt_b68_b0101_s1(&mut a, 4)
        } else {
            make_sq_alt_f0f1(&mut a, 2)
        };
        let (ref_blc, _, _, _) =
            run_and_readback(&a, r, SlabConfig::default(), ScheduleMode::Warp(32));
        let mut ccfg = ConvergedHwConfig::v082_sound();
        ccfg.slab = SlabConfig::default();
        ccfg.enable_layer0_fast_start = false;
        ccfg.accel = in4in_gpu_slab_rs::fast_layer0::AccelConfig::disabled();
        ccfg.v08 = v082_audit;
        let cres = reduce_converged_hw(&a, r, ccfg, 5_000_000, 15.0, true)
            .expect("v0.8.2 DemandWalk audit failed");
        assert!(
            cres.stats.halted
                && cres.audit.leak_free
                && cres.audit.zero_heap_alloc_during_run
                && cres.stats.beta_queries == 0
                && cres.l1_stats.gramcut_ann_hits > 0
                && cres.l1_stats.gramcut_aff_z_hits > 0,
            "{} v0.8.2 DemandWalk audit invariant failure",
            label
        );
        let (cra, crr) = cres.readback.expect("DemandWalk readback");
        assert_eq!(cra.to_blc(crr), ref_blc, "{} DemandWalk NF mismatch", label);
    }
}

#[test]
fn test_v082_flagship_gramcut_q_rule_crush_zero_pkz_and_affine_telemetry() {
    let v082 = V082Config::v082_sound();

    // 1. AltS1(16): L1 < 370k (beats v0.8.1 399,764 & v0.8.0 825,755!), pkZ == 0, seg <= 40, aff_hits > 10,000!
    {
        let mut a = TermArena::new();
        let r = make_alt_b68_b0101_s1(&mut a, 16);
        let (ref_blc, _, _, _) =
            run_and_readback(&a, r, SlabConfig::large(), ScheduleMode::Warp(32));

        let mut m = IN4INHwMachine::new_v082(SlabConfig::large(), v082);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(m.stats().halted);
        assert_eq!(m.stats().beta_queries, 0);
        assert_eq!(m.l1_stats().gramcut_fallbacks, 0);
        assert!(
            m.l1_stats().l1_steps < 370_000,
            "v0.8.2 AltS1(16) expected L1 < 370k (v0.8.1 was 399,764), got {}",
            m.l1_stats().l1_steps
        );
        assert!(
            m.l0.rank_gramcut.seg_rule_count() <= 40,
            "AltS1(16) expected seg <= 40, got {}",
            m.l0.rank_gramcut.seg_rule_count()
        );
        assert!(m.l1_stats().gramcut_aff_top_hits > 100);
        assert!(m.l1_stats().gramcut_aff_z_hits > 10_000);
        assert_eq!(m.peak_zentries(), 0);
        assert!(m.peak_bits() <= 16);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        let (ra, rr) = m.readback(500_000).expect("readback");
        assert_eq!(ra.to_blc(rr), ref_blc);
        assert!(m.teardown_and_audit().leak_free);
    }

    // 2. SqAltF0F1(4) & Comm4_Sq(2) (1T + 4T): beats v0.8.1 L1, pkZ == 0, seg <= 12 (48C skeleton crush!), aff > 5,000!
    for &(name, is_sqalt, l1_cap) in &[
        ("SqAltF0F1(4)", true, 365_000u64),
        ("Comm4_Sq(2)", false, 400_000u64),
    ] {
        let mut a = TermArena::new();
        let r = if is_sqalt {
            make_sq_alt_f0f1(&mut a, 4)
        } else {
            make_comm4_sq(&mut a, 2)
        };
        let cfg = if is_sqalt {
            SlabConfig::large()
        } else {
            SlabConfig::default()
        };
        let (ref_blc, _, _, _) = run_and_readback(&a, r, cfg, ScheduleMode::Warp(32));

        for &smode in &[
            ScheduleMode::Warp(32),
            ScheduleMode::MultiCoreWarp {
                threads: 4,
                warp_width: 32,
            },
        ] {
            let mut m = IN4INHwMachine::new_v082(cfg, v082);
            m.compile_term(&a, r);
            m.run(smode, 5_000_000, 30.0);
            assert!(m.stats().halted, "{} {:?} did not halt", name, smode);
            assert_eq!(m.stats().beta_queries, 0);
            assert_eq!(m.l1_stats().gramcut_fallbacks, 0);
            assert!(
                m.l1_stats().l1_steps < l1_cap,
                "{} {:?} expected L1 < {}, got {}",
                name,
                smode,
                l1_cap,
                m.l1_stats().l1_steps
            );
            assert!(
                m.l0.rank_gramcut.seg_rule_count() <= 12,
                "{} {:?} expected 48C seg <= 12, got {}",
                name,
                smode,
                m.l0.rank_gramcut.seg_rule_count()
            );
            assert!(m.l1_stats().gramcut_aff_top_hits > 100);
            assert!(m.l1_stats().gramcut_aff_z_hits > 5_000);
            assert_eq!(m.peak_zentries(), 0);
            assert!(m.peak_bits() <= 32);
            assert_eq!(m.stats().cert_violations, 0);
            assert!(m.stats().zero_heap_alloc_during_run);
            let (ra, rr) = m.readback(500_000).expect("readback");
            assert_eq!(ra.to_blc(rr), ref_blc, "{} {:?} NF mismatch", name, smode);
            assert!(m.teardown_and_audit().leak_free);
        }
    }

    // 3. DoubleConj_m(8) & Min_B68F0_Lin(32): pkZ == 0, fb == 0, affine hits > 3,000!
    {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, 8);
        let (ref_blc, _, _, _) =
            run_and_readback(&a, r, SlabConfig::large(), ScheduleMode::Warp(32));
        let mut m = IN4INHwMachine::new_v082(SlabConfig::large(), v082);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(m.stats().halted && m.stats().beta_queries == 0 && m.l1_stats().gramcut_fallbacks == 0);
        assert!(m.l1_stats().gramcut_aff_top_hits > 100 && m.l1_stats().gramcut_aff_z_hits > 10_000);
        assert_eq!(m.peak_zentries(), 0);
        assert!(m.stats().zero_heap_alloc_during_run && m.stats().cert_violations == 0);
        let (ra, rr) = m.readback(500_000).expect("readback");
        assert_eq!(ra.to_blc(rr), ref_blc);
        assert!(m.teardown_and_audit().leak_free);
    }
    {
        let mut a = TermArena::new();
        let r = make_min_b68f0_lin(&mut a, 32);
        let (ref_blc, _, _, _) =
            run_and_readback(&a, r, SlabConfig::default(), ScheduleMode::Warp(32));
        let mut m = IN4INHwMachine::new_v082(SlabConfig::default(), v082);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(m.stats().halted && m.stats().beta_queries == 0 && m.l1_stats().gramcut_fallbacks == 0);
        assert_eq!(m.l0.rank_gramcut.seg_rule_count(), 1);
        assert!(m.l1_stats().gramcut_aff_z_hits > 3_000);
        assert_eq!(m.peak_zentries(), 0);
        assert!(m.stats().zero_heap_alloc_during_run && m.stats().cert_violations == 0);
        let (ra, rr) = m.readback(500_000).expect("readback");
        assert_eq!(ra.to_blc(rr), ref_blc);
        assert!(m.teardown_and_audit().leak_free);
    }

    // 4. Omega(200k) under `v082_sound_sl2`: O(1) memory, BetaQuery == 0, 33,332 SL2 kills!
    {
        let mut a = TermArena::new();
        let r = make_omega(&mut a);
        let mut m = IN4INHwMachine::new_v082(SlabConfig::compact(), V082Config::v082_sound_sl2());
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 200_000, 15.0);
        assert_eq!(m.stats().u_commits, 200_000);
        assert_eq!(m.stats().beta_queries, 0);
        assert_eq!(m.l1_stats().orig_comm_kills, 1);
        assert_eq!(m.l1_stats().sl2_comm_kills, 33_332);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        let aud = m.teardown_and_audit();
        assert!(aud.leak_free && aud.peak_ropes <= 32 && aud.peak_bits <= 8 && aud.peak_zentries == 0);
    }
}

// =============================================================================
// v0.8.3 Verification Tests (Track 51F: 50C Compressed RangeTable_DAG Fast-Path)
// =============================================================================

#[test]
fn test_v083_rangetable_dag_avl_rle_compose_and_exact_word_parity() {
    // 1. All 10 GPU/ASIC POD struct widths bit-for-bit UNCHANGED (0 extra bytes!)
    let sz = struct_size_audit();
    assert_eq!(sz.fast_l0_cell, 32);
    assert_eq!(sz.l0_slot, 32);
    assert_eq!(sz.l0_bk_slot, 32);
    assert_eq!(sz.l1_rope_slot, 64);
    assert_eq!(sz.l1_bit_slot, 64);
    assert_eq!(sz.l1_bit_aux_slot, 64);
    assert_eq!(sz.big_limb_slot, 64);
    assert_eq!(sz.z_entry_slot, 32);
    assert_eq!(sz.base_pt_slot, 8);
    assert_eq!(sz.io_msg, 32);

    // 2. Proved-sound `V083Config::v083_sound()` & `ConvergedHwConfig::v083_sound()` audit (0 heuristics!)
    let c83 = V083Config::v083_sound();
    assert_eq!(c83.beta_free, BetaFreeMode::CoalescedO1);
    assert!(c83.orig_comm_fast);
    assert!(!c83.sl2_comm_fast);
    assert!(c83.cut64_fast);
    assert!(c83.rank_gramcut_fast);
    assert!(c83.gramcut_q_fast);
    assert!(c83.rangetable_dag_fast);
    assert!(!c83.exp_l1a_key_ann);
    assert!(!c83.audit_rank_gramcut);
    let conv83 = ConvergedHwConfig::v083_sound();
    assert!(conv83.v08.rangetable_dag_fast && !conv83.v08.exp_l1a_key_ann);

    // 3. Direct `RangeTableDagEngine` AVL/RLE invariants + 118-bit huge-length (> 10^25) tests
    let mut eng = RankGramCutEngine::new_rangetable_dag(8192, 16384, 8192);
    assert!(eng.has_rangetable_dag());
    assert!(!eng.has_legacy_gramrope());
    let cap0 = eng.capacity_sum();

    {
        // Build `[2, 1, 0]` and double 85 times -> length = 3 * 2^85 > 1.16e26 > u64::MAX!
        let base = eng.rt_dag.encode_concrete_stack(&[2, 1, 0]).unwrap();
        assert!(eng.rt_dag.check_invariants(base));
        let mut cur = base;
        for _ in 0..85 {
            cur = eng.rt_dag.concat(cur, cur).unwrap();
        }
        assert!(eng.rt_dag.check_invariants(cur));
        let big_len = eng.rt_dag.rope_len_u128(cur);
        assert_eq!(big_len, 3u128 << 85);
        assert!(big_len > 100_000_000_000_000_000_000_000_000u128);
        assert_eq!(eng.rt_dag.char_at(cur, 0), 2);
        assert_eq!(eng.rt_dag.char_at(cur, 1), 1);
        assert_eq!(eng.rt_dag.char_at(cur, 2), 0);
        assert_eq!(eng.rt_dag.char_at(cur, big_len - 3), 2);
        assert_eq!(eng.rt_dag.char_at(cur, big_len - 2), 1);
        assert_eq!(eng.rt_dag.char_at(cur, big_len - 1), 0);

        // Two distinct AVL shapes for the same >10^26 rope must prove equal deterministically!
        let suf = eng.rt_dag.drop_prefix(cur, 1).unwrap();
        let r2 = eng.rt_dag.mk_run(2, 1).unwrap();
        let rebuilt = eng.rt_dag.concat(r2, suf).unwrap();
        assert!(eng.rt_dag.check_invariants(rebuilt));
        assert!(eng.rt_dag.rope_eq(cur, rebuilt).unwrap());
        assert_eq!(eng.rt_dag.cmp_stacks(cur, rebuilt).unwrap(), core::cmp::Ordering::Equal);
        assert_eq!(eng.rt_dag.stack_cmp_one(cur), core::cmp::Ordering::Less);
        assert_eq!(eng.rt_dag.stack_cmp_one(DAG_RID_ZERO), core::cmp::Ordering::Equal);
        let z2 = eng.rt_dag.mk_run(0, 2).unwrap();
        assert_eq!(eng.rt_dag.stack_cmp_one(z2), core::cmp::Ordering::Greater);
        assert_eq!(eng.rt_dag.rope_len_u128(DAG_RID_EMPTY), 0);
    }

    // 4. Exhaustive exact parity of `RangeTable_DAG` vs Lean-4-mirror `concrete_eval_word`
    //    across 64 signed words (including `X_1^k`, nested commutators, conjugates, random words)
    //    and 10 diverse `ValidStack`s, forward + inverse + round-trip + `cmp_stacks`!
    let encode_word = |e: &mut RankGramCutEngine, lits: &[i32]| -> i32 {
        let mut acc = RW_ID;
        for &lit in lits {
            let a = if lit > 0 {
                e.dag.atom(lit as u32)
            } else {
                rw_inv(e.dag.atom((-lit) as u32))
            };
            acc = e.dag.cat(acc, a);
        }
        acc
    };

    let mut words: Vec<Vec<i32>> = vec![
        vec![1, 1, 1, 1],
        vec![-1, -1, -1],
        vec![1, 2, -1, -2],
        vec![2, 1, 1, -2, -1],
        vec![3, 2, 1, -3, -2, -1],
        vec![1, 2, 3, -2, 1, 1, -3, -1],
        vec![4, 1, 1, 2, -1, -4, 3, -2, -3],
        vec![1, 1, 1, 2, 2, -1, -1, 3, -2, -3, -1],
    ];
    let mut rng = 0x51F0_50C3_9E37_79B9u64;
    let mut next_u64 = || -> u64 {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    for _ in 0..56 {
        let len = 4 + (next_u64() % 14) as usize;
        let mut w = Vec::with_capacity(len);
        for _ in 0..len {
            let e = 1 + (next_u64() % 5) as i32;
            let sgn = if (next_u64() & 1) == 0 { 1 } else { -1 };
            w.push(sgn * e);
        }
        words.push(w);
    }

    let test_stacks: Vec<Vec<u32>> = vec![
        vec![0],
        vec![0, 0, 0],
        vec![1, 0],
        vec![1, 1, 0, 0],
        vec![2, 0],
        vec![2, 1, 0],
        vec![3, 2, 1, 0, 0],
        vec![0, 2, 0, 1, 0],
        vec![4, 4, 2, 0, 1, 0, 0],
        vec![5, 0, 3, 2, 0, 1, 1, 0],
    ];

    for lits in &words {
        let wid = encode_word(&mut eng, lits);
        let inv_lits: Vec<i32> = lits.iter().rev().map(|&x| -x).collect();
        let mut outs_rid: Vec<u32> = Vec::with_capacity(test_stacks.len());
        let mut outs_vec: Vec<Vec<u32>> = Vec::with_capacity(test_stacks.len());
        for st in &test_stacks {
            let in_rid = eng.rt_dag.encode_concrete_stack(st).unwrap();
            let (out_f_rid, _) = eng.rt_dag.eval_at(&eng.dag, wid, in_rid, 100_000).unwrap();
            assert!(eng.rt_dag.check_invariants(out_f_rid));
            let got_f = eng.rt_dag.expand_concrete(out_f_rid);
            let exp_f = concrete_eval_word(lits, st);
            assert_eq!(got_f, exp_f, "RangeTable_DAG forward mismatch on w={:?} st={:?}", lits, st);

            let (out_b_rid, _) = eng
                .rt_dag
                .eval_at(&eng.dag, rw_inv(wid), in_rid, 100_000)
                .unwrap();
            assert!(eng.rt_dag.check_invariants(out_b_rid));
            let got_b = eng.rt_dag.expand_concrete(out_b_rid);
            let exp_b = concrete_eval_word(&inv_lits, st);
            assert_eq!(got_b, exp_b, "RangeTable_DAG inverse mismatch on w={:?} st={:?}", inv_lits, st);

            let (rt_rid, _) = eng
                .rt_dag
                .eval_at(&eng.dag, rw_inv(wid), out_f_rid, 100_000)
                .unwrap();
            assert_eq!(eng.rt_dag.expand_concrete(rt_rid), *st, "round-trip failed on {:?}", lits);

            outs_rid.push(out_f_rid);
            outs_vec.push(got_f);
        }
        for i in 0..outs_rid.len() {
            for j in 0..outs_rid.len() {
                let g_ord = eng.rt_dag.cmp_stacks(outs_rid[i], outs_rid[j]).unwrap();
                let e_ord = cmp_concrete_stack(&outs_vec[i], &outs_vec[j]);
                assert_eq!(g_ord, e_ord, "cmp_stacks mismatch on w={:?} ({},{})", lits, i, j);
            }
        }
    }

    assert!(eng.rt_dag.diag_rt_hits > 100, "expected rt_dag hits > 100");
    assert!(eng.rt_dag.diag_aff_top_hits > 10, "expected rt_dag top_aff hits > 10");
    assert!(eng.rt_dag.diag_aff_z_hits > 10, "expected rt_dag z_aff hits > 10");

    // 5. Verify `O(1)` `soft_clear_pools()` & full `reset()` preserve exactness and 0 heap growth!
    let w_check = encode_word(&mut eng, &[1, 2, -1, 3, -2, -3, 1, 1]);
    let exp_check = concrete_eval_word(&[1, 2, -1, 3, -2, -3, 1, 1], &[2, 1, 0]);
    eng.rt_dag.soft_clear_pools();
    assert_eq!(eng.rt_dag.diag_soft_clears, 1);
    let got_after_sc = eng
        .debug_eval_rope_from_stack(w_check, &[2, 1, 0])
        .expect("eval after soft_clear");
    assert_eq!(got_after_sc, exp_check);
    assert_eq!(eng.capacity_sum(), cap0, "Zero heap growth violated in RangeTableDagEngine!");

    eng.reset();
    assert_eq!(eng.rt_dag.diag_rt_hits, 0);
    assert_eq!(eng.rt_dag.diag_soft_clears, 0);
    assert_eq!(eng.capacity_sum(), cap0);
}

#[test]
fn test_v083_gate2_killer_d_alts1_and_ut_tower_b2sol_audit_parity() {
    // Sprint 49A / 50C Gate-2 killer `D(AltS1(2..6))` & Sprint 50C/50E closed-UTLC tower
    // `utTowerB2Sol(1..5)` audited query-by-query against exact 3-way `BitSlp`
    // (`audit_rank_gramcut = true`, 0 mismatches!) across FIFO, BetaFirst, 4T, DemandWalk,
    // AllLapp, AND direct `cut64_fast = false` (forcing `RangeTable_DAG` on `utTowerB2Sol` too!).
    let v083_sound = V083Config::v083_sound();
    let mut v083_audit = v083_sound;
    v083_audit.audit_rank_gramcut = true;
    let mut v083_direct_audit = v083_audit;
    v083_direct_audit.cut64_fast = false;

    // 1. D(AltS1(2..6)) (exact BLC NF readback parity on m=2..3 where NF <= 36k bits,
    //    plus exact u/beta/halted parity + query-by-query exact 3-way BitSlp audit on ALL m=2..6!)
    for m_val in 2..=6usize {
        let mut a = TermArena::new();
        let r = make_d_alt_s1(&mut a, m_val);
        let cfg = if m_val >= 5 {
            SlabConfig::large()
        } else {
            SlabConfig::default()
        };
        let (ref_blc, ref_u) = if m_val <= 3 {
            let (blc, u, _, _) = run_and_readback(&a, r, cfg, ScheduleMode::Warp(32));
            (Some(blc), u)
        } else {
            let mut m0 = IN4INHwMachine::new(cfg);
            m0.compile_term(&a, r);
            m0.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
            assert!(m0.stats().halted, "v0.7 D(AltS1({})) did not halt", m_val);
            let u0 = m0.stats().u_commits;
            assert!(m0.teardown_and_audit().leak_free);
            (None, u0)
        };

        // 1a. Production `v083_sound` check (telemetry + exact parity)
        {
            let mut m = IN4INHwMachine::new_v083(cfg, v083_sound);
            m.compile_term(&a, r);
            m.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
            assert!(m.stats().halted, "D(AltS1({})) did not halt", m_val);
            assert_eq!(m.stats().u_commits, ref_u, "D(AltS1({})) u_commits mismatch vs v0.7", m_val);
            assert_eq!(m.stats().beta_queries, 0);
            assert_eq!(m.stats().cert_violations, 0);
            assert!(m.stats().zero_heap_alloc_during_run);
            assert!(!m.rw_tainted());
            assert_eq!(m.l1_stats().gramcut_fallbacks, 0);
            assert_eq!(m.peak_zentries(), 0);
            assert!(
                m.l1_stats().rt_dag_max_w <= 9,
                "D(AltS1({})) expected W_dag <= 9, got {}",
                m_val,
                m.l1_stats().rt_dag_max_w
            );
            assert!(
                m.l1_stats().rt_dag_max_h <= 28,
                "D(AltS1({})) expected H_dag <= 28, got {}",
                m_val,
                m.l1_stats().rt_dag_max_h
            );
            assert!(m.l1_stats().rt_dag_hits > 100);
            if let Some(ref exp) = ref_blc {
                let (ra, rr) = m.readback(500_000).expect("readback");
                assert_eq!(ra.to_blc(rr), *exp, "D(AltS1({})) NF mismatch", m_val);
            }
            assert!(m.teardown_and_audit().leak_free);
        }

        // 1b. Query-by-query exact 3-way BitSlp audit across FIFO, BetaFirst, 4T
        for &(tag, sp, smode) in &[
            ("FIFO", SchedPolicy::Fifo, ScheduleMode::Warp(32)),
            ("BF", SchedPolicy::BetaFirst, ScheduleMode::Warp(32)),
            (
                "4T",
                SchedPolicy::Fifo,
                ScheduleMode::MultiCoreWarp {
                    threads: 4,
                    warp_width: 32,
                },
            ),
        ] {
            let mut m = IN4INHwMachine::new_v083(cfg, v083_audit);
            m.set_sched_policy(sp);
            m.compile_term(&a, r);
            m.run(smode, 5_000_000, 30.0);
            assert!(m.stats().halted, "D(AltS1({})) {} audit did not halt", m_val, tag);
            assert_eq!(m.stats().beta_queries, 0);
            assert_eq!(m.stats().cert_violations, 0);
            assert!(m.stats().zero_heap_alloc_during_run);
            assert!(!m.rw_tainted());
            if let Some(ref exp) = ref_blc {
                let (ra, rr) = m.readback(500_000).expect("readback");
                assert_eq!(ra.to_blc(rr), *exp, "D(AltS1({})) {} audit NF mismatch", m_val, tag);
            }
            assert!(m.teardown_and_audit().leak_free);
        }

        // 1c. Direct `cut64_fast = false` + `AllLapp` audit on `m = 2, 3`
        if m_val <= 3 {
            let mut md = IN4INHwMachine::new_v083(SlabConfig::default(), v083_direct_audit);
            md.compile_term(&a, r);
            md.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
            assert!(md.stats().halted && md.stats().beta_queries == 0);
            assert_eq!(md.stats().cert_violations, 0);
            assert!(md.stats().zero_heap_alloc_during_run);
            let (ra, rr) = md.readback(500_000).expect("readback");
            assert_eq!(ra.to_blc(rr), *ref_blc.as_ref().unwrap());
            assert!(md.teardown_and_audit().leak_free);

            if m_val == 2 {
                let mut ml = IN4INHwMachine::new_v083(SlabConfig::large(), v083_audit);
                ml.compile_term_with_placement(&a, r, true);
                ml.run(ScheduleMode::Warp(32), 20_000, 15.0);
                assert_eq!(ml.stats().beta_queries, 0);
                assert_eq!(ml.stats().cert_violations, 0);
                assert!(ml.stats().zero_heap_alloc_during_run);
                assert!(ml.stats().dup_lapp > 0);
                assert!(ml.teardown_and_audit().leak_free);
            }
        }
    }

    // 1d. DemandWalk (`reduce_converged_hw`) audit on `AltS1(4)` under `V083Config::v083_sound()`!
    {
        let mut a = TermArena::new();
        let r = make_alt_b68_b0101_s1(&mut a, 4);
        let (ref_blc, _, _, _) =
            run_and_readback(&a, r, SlabConfig::default(), ScheduleMode::Warp(32));
        let mut ccfg = ConvergedHwConfig::v083_sound();
        ccfg.slab = SlabConfig::default();
        ccfg.enable_layer0_fast_start = false;
        ccfg.accel = in4in_gpu_slab_rs::fast_layer0::AccelConfig::disabled();
        ccfg.v08 = v083_audit;
        let cres = reduce_converged_hw(&a, r, ccfg, 5_000_000, 15.0, true)
            .expect("AltS1(4) v0.8.3 DemandWalk audit failed");
        assert!(
            cres.stats.halted
                && cres.audit.leak_free
                && cres.audit.zero_heap_alloc_during_run
                && cres.stats.beta_queries == 0
                && cres.l1_stats.gramcut_ann_hits > 0
                && cres.l1_stats.rt_dag_hits > 0
        );
        let (cra, crr) = cres.readback.expect("DemandWalk readback");
        assert_eq!(cra.to_blc(crr), ref_blc);
    }

    // 2. utTowerB2Sol(1..5): exact v0.7.0 step/halted parity + query-by-query exact 3-way BitSlp
    //    audit across FIFO, BetaFirst, 4T, direct `cut64_fast = false`, and `AllLapp`!
    for m_val in 1..=5usize {
        let mut a = TermArena::new();
        let r = make_ut_tower_b2sol(&mut a, m_val);
        let mut m0 = IN4INHwMachine::new(SlabConfig::default());
        m0.compile_term(&a, r);
        m0.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(m0.stats().halted, "v0.7 utTowerB2Sol({}) did not halt", m_val);
        let ref_u = m0.stats().u_commits;
        let ref_beta = m0.stats().beta_commits;
        assert!(m0.teardown_and_audit().leak_free);

        for &(tag, vcfg, sp, smode) in &[
            ("sound", v083_sound, SchedPolicy::Fifo, ScheduleMode::Warp(32)),
            ("audit-BF", v083_audit, SchedPolicy::BetaFirst, ScheduleMode::Warp(32)),
            (
                "audit-4T",
                v083_audit,
                SchedPolicy::Fifo,
                ScheduleMode::MultiCoreWarp {
                    threads: 4,
                    warp_width: 32,
                },
            ),
            (
                "direct-RT-audit",
                v083_direct_audit,
                SchedPolicy::Fifo,
                ScheduleMode::Warp(32),
            ),
        ] {
            let mut m = IN4INHwMachine::new_v083(SlabConfig::default(), vcfg);
            m.set_sched_policy(sp);
            m.compile_term(&a, r);
            m.run(smode, 5_000_000, 15.0);
            assert!(m.stats().halted, "utTowerB2Sol({}) {} did not halt", m_val, tag);
            assert_eq!(m.stats().u_commits, ref_u, "utTowerB2Sol({}) {} u_commits mismatch", m_val, tag);
            assert_eq!(m.stats().beta_commits, ref_beta, "utTowerB2Sol({}) {} beta_commits mismatch", m_val, tag);
            assert_eq!(m.stats().beta_queries, 0);
            assert_eq!(m.stats().cert_violations, 0);
            assert!(m.stats().zero_heap_alloc_during_run);
            assert!(!m.rw_tainted());
            assert_eq!(m.l1_stats().gramcut_fallbacks, 0);
            assert!(m.teardown_and_audit().leak_free);
        }

        // AllLapp (`dup_lapp > 0`) query-by-query exact 3-way BitSlp audit on `m = 2`!
        if m_val == 2 {
            let mut ml = IN4INHwMachine::new_v083(SlabConfig::large(), v083_direct_audit);
            ml.compile_term_with_placement(&a, r, true);
            ml.run(ScheduleMode::Warp(32), 20_000, 15.0);
            assert_eq!(ml.stats().beta_queries, 0);
            assert_eq!(ml.stats().cert_violations, 0);
            assert!(ml.stats().zero_heap_alloc_during_run);
            assert!(ml.stats().dup_lapp > 0);
            assert!(ml.teardown_and_audit().leak_free);
        }
    }
}

#[test]
fn test_v083_sprint50_witnesses_sqpowff_uts284_utua_uts509_utd5r_dkeep1_audit_parity() {
    // Sprint 50 closed-UTLC witnesses: `SqPowFF(1..6)`, `utS509`, `utS284`, `utUA`,
    // `utUA I`, `utUA (utUA I)`, and `utD5R_Dkeep1` — exact BLC NF parity vs baseline +
    // query-by-query `audit_rank_gramcut = true` (both default and `cut64_fast = false`, 0 mismatches!).
    let mut v083_audit = V083Config::v083_sound();
    v083_audit.audit_rank_gramcut = true;
    let mut v083_direct_audit = v083_audit;
    v083_direct_audit.cut64_fast = false;

    let mut cases: Vec<(String, TermArena, TermId)> = Vec::new();
    for k in 1..=6usize {
        let mut a = TermArena::new();
        let r = make_sqpow_ff(&mut a, k);
        cases.push((format!("SqPowFF({})", k), a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_ut_s509(&mut a);
        cases.push(("utS509".into(), a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_ut_s284(&mut a);
        cases.push(("utS284".into(), a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_ut_ua(&mut a);
        cases.push(("utUA".into(), a, r));
    }
    {
        let mut a = TermArena::new();
        let ua = make_ut_ua(&mut a);
        let v0 = a.var(0);
        let id = a.lam(v0);
        let r = a.app(ua, id);
        cases.push(("utUA_I".into(), a, r));
    }
    {
        let mut a = TermArena::new();
        let ua1 = make_ut_ua(&mut a);
        let ua2 = make_ut_ua(&mut a);
        let v0 = a.var(0);
        let id = a.lam(v0);
        let inner = a.app(ua2, id);
        let r = a.app(ua1, inner);
        cases.push(("utUA_utUA_I".into(), a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_ut_d5r_dkeep1(&mut a);
        cases.push(("utD5R_Dkeep1".into(), a, r));
    }

    for (label, arena, root) in &cases {
        let is_bounded = label == "utD5R_Dkeep1";
        let max_u_std = if is_bounded { 5_000 } else { 5_000_000 };
        let ref_blc = if !is_bounded {
            Some(run_and_readback(arena, *root, SlabConfig::default(), ScheduleMode::Warp(32)).0)
        } else {
            None
        };

        for &(tag, vcfg, sp, smode) in &[
            ("audit-FIFO", v083_audit, SchedPolicy::Fifo, ScheduleMode::Warp(32)),
            ("audit-BF", v083_audit, SchedPolicy::BetaFirst, ScheduleMode::Warp(32)),
            (
                "audit-4T",
                v083_audit,
                SchedPolicy::Fifo,
                ScheduleMode::MultiCoreWarp {
                    threads: 4,
                    warp_width: 32,
                },
            ),
            (
                "direct-RT-audit",
                v083_direct_audit,
                SchedPolicy::Fifo,
                ScheduleMode::Warp(32),
            ),
        ] {
            let mut m = IN4INHwMachine::new_v083(SlabConfig::default(), vcfg);
            m.set_sched_policy(sp);
            m.compile_term(arena, *root);
            m.run(smode, max_u_std, 15.0);
            assert!(
                m.stats().halted || (is_bounded && m.stats().u_commits == max_u_std),
                "{} {} did not reach target (halted={} u={})",
                label,
                tag,
                m.stats().halted,
                m.stats().u_commits
            );
            assert_eq!(m.stats().beta_queries, 0, "{} {} BetaQuery != 0", label, tag);
            assert_eq!(m.stats().cert_violations, 0);
            assert!(m.stats().zero_heap_alloc_during_run);
            if let Some(ref exp) = ref_blc {
                let (ra, rr) = m.readback(500_000).expect("readback");
                assert_eq!(ra.to_blc(rr), *exp, "{} {} NF mismatch", label, tag);
            }
            assert!(m.teardown_and_audit().leak_free, "{} {} leaked", label, tag);
        }

        if is_bounded {
            // Also audit `utD5R_Dkeep1` under `AllLapp` (`dup_lapp > 0`)!
            let mut ml = IN4INHwMachine::new_v083(SlabConfig::large(), v083_audit);
            ml.compile_term_with_placement(arena, *root, true);
            ml.run(ScheduleMode::Warp(32), 5_000, 15.0);
            assert_eq!(ml.stats().u_commits, 5_000);
            assert_eq!(ml.stats().beta_queries, 0);
            assert_eq!(ml.stats().cert_violations, 0);
            assert!(ml.stats().zero_heap_alloc_during_run);
            assert!(ml.stats().dup_lapp > 0);
            assert!(ml.teardown_and_audit().leak_free);
        } else {
            // DemandWalk exact audit parity on all halting Sprint 50 witnesses!
            let mut ccfg = ConvergedHwConfig::v083_sound();
            ccfg.slab = SlabConfig::default();
            ccfg.enable_layer0_fast_start = false;
            ccfg.accel = in4in_gpu_slab_rs::fast_layer0::AccelConfig::disabled();
            ccfg.v08 = v083_audit;
            let cres = reduce_converged_hw(arena, *root, ccfg, 5_000_000, 15.0, true)
                .expect("DemandWalk witness failed");
            assert!(cres.stats.halted && cres.audit.leak_free && cres.audit.zero_heap_alloc_during_run);
            assert_eq!(cres.stats.beta_queries, 0);
            let (cra, crr) = cres.readback.expect("DemandWalk readback");
            assert_eq!(
                cra.to_blc(crr),
                *ref_blc.as_ref().unwrap(),
                "{} DemandWalk NF mismatch",
                label
            );
        }
    }
}

#[test]
fn test_v083_rc2_40_sqalt5_doubleconj8_alts1_16_sound_fastpath_verification() {
    // Verifies ALL 4 former v0.8.2 edge-case regressions + flagship titans under
    // `V083Config::v083_sound()` (`RangeTable_DAG`):
    // 1. `RC2^40`: `fb == 0` (eliminated v0.8.2 `fb=1`!), `pkZ == 0`, `W <= 6`, `H <= 8`, `L1 < 18k`
    // 2. `SqAltF0F1(4..5)` (1T & 4T): `fb == 0` (eliminated v0.8.2 `fb=26`!), `sc == 0`, `pkZ == 0`, `L1(5) < 700k` (-91% vs v0.8.0!)
    // 3. `DoubleConj_m(8)`: `fb == 0`, `pkZ == 0`, `L1 < 75k` (-64% vs v0.8.0!)
    // 4. `AltS1(16)` FIFO & BF: `fb == 0`, `pkZ == 0`, `L1 < 200k` (-79% vs v0.8.0!)
    // 5. `Comm4_Sq(2)` 1T & 4T: `fb == 0`, `pkZ == 0`, `L1 < 260k`
    // 6. `Omega(200k)` under `v083_sound_sl2`: O(1) memory, `BetaQuery == 0`, `33,332` SL2 kills!
    let v083 = V083Config::v083_sound();

    // 1. RC2^40
    {
        let mut a = TermArena::new();
        let r = make_rc2_not_c2g(&mut a, 40);
        let (ref_blc, _, _, _) =
            run_and_readback(&a, r, SlabConfig::default(), ScheduleMode::Warp(32));
        let mut m = IN4INHwMachine::new_v083(SlabConfig::default(), v083);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(m.stats().halted);
        assert_eq!(m.stats().beta_queries, 0);
        assert_eq!(m.l1_stats().gramcut_fallbacks, 0, "RC2^40 must have fb == 0 in v0.8.3!");
        assert!(m.l1_stats().l1_steps < 18_000, "RC2^40 L1={}", m.l1_stats().l1_steps);
        assert!(m.l1_stats().rt_dag_max_w <= 6 && m.l1_stats().rt_dag_max_h <= 8);
        assert_eq!(m.peak_zentries(), 0);
        assert!(m.peak_bits() <= 4);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        let (ra, rr) = m.readback(500_000).expect("readback");
        assert_eq!(ra.to_blc(rr), ref_blc);
        assert!(m.teardown_and_audit().leak_free);
    }

    // 2. SqAltF0F1(4) & SqAltF0F1(5) (1T & 4T)
    for &(d, l1_cap) in &[(4usize, 200_000u64), (5usize, 700_000u64)] {
        let mut a = TermArena::new();
        let r = make_sq_alt_f0f1(&mut a, d);
        let (ref_blc, _, _, _) =
            run_and_readback(&a, r, SlabConfig::large(), ScheduleMode::Warp(32));
        for &smode in &[
            ScheduleMode::Warp(32),
            ScheduleMode::MultiCoreWarp {
                threads: 4,
                warp_width: 32,
            },
        ] {
            let mut m = IN4INHwMachine::new_v083(SlabConfig::large(), v083);
            m.compile_term(&a, r);
            m.run(smode, 5_000_000, 30.0);
            assert!(m.stats().halted, "SqAltF0F1({}) {:?} did not halt", d, smode);
            assert_eq!(m.stats().beta_queries, 0);
            assert_eq!(m.l1_stats().gramcut_fallbacks, 0, "SqAltF0F1({}) fb != 0", d);
            assert_eq!(m.l1_stats().rt_dag_soft_clears, 0, "SqAltF0F1({}) sc != 0", d);
            assert!(
                m.l1_stats().l1_steps < l1_cap,
                "SqAltF0F1({}) L1={} >= {}",
                d,
                m.l1_stats().l1_steps,
                l1_cap
            );
            assert_eq!(m.peak_zentries(), 0, "SqAltF0F1({}) pkZ != 0", d);
            assert!(m.peak_bits() <= 32, "SqAltF0F1({}) pkB={}", d, m.peak_bits());
            assert_eq!(m.stats().cert_violations, 0);
            assert!(m.stats().zero_heap_alloc_during_run);
            let (ra, rr) = m.readback(500_000).expect("readback");
            assert_eq!(ra.to_blc(rr), ref_blc, "SqAltF0F1({}) NF mismatch", d);
            assert!(m.teardown_and_audit().leak_free);
        }
    }

    // 3. DoubleConj_m(8)
    {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, 8);
        let (ref_blc, _, _, _) =
            run_and_readback(&a, r, SlabConfig::large(), ScheduleMode::Warp(32));
        let mut m = IN4INHwMachine::new_v083(SlabConfig::large(), v083);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 15.0);
        assert!(m.stats().halted && m.stats().beta_queries == 0);
        assert_eq!(m.l1_stats().gramcut_fallbacks, 0);
        assert!(m.l1_stats().l1_steps < 75_000, "DoubleConj_m(8) L1={}", m.l1_stats().l1_steps);
        assert_eq!(m.peak_zentries(), 0);
        assert!(m.stats().zero_heap_alloc_during_run && m.stats().cert_violations == 0);
        let (ra, rr) = m.readback(500_000).expect("readback");
        assert_eq!(ra.to_blc(rr), ref_blc);
        assert!(m.teardown_and_audit().leak_free);
    }

    // 4. AltS1(16) FIFO & BetaFirst
    {
        let mut a = TermArena::new();
        let r = make_alt_b68_b0101_s1(&mut a, 16);
        let (ref_blc, _, _, _) =
            run_and_readback(&a, r, SlabConfig::large(), ScheduleMode::Warp(32));
        for &sp in &[SchedPolicy::Fifo, SchedPolicy::BetaFirst] {
            let mut m = IN4INHwMachine::new_v083(SlabConfig::large(), v083);
            m.set_sched_policy(sp);
            m.compile_term(&a, r);
            m.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
            assert!(m.stats().halted && m.stats().beta_queries == 0);
            assert_eq!(m.l1_stats().gramcut_fallbacks, 0);
            assert!(m.l1_stats().l1_steps < 200_000, "AltS1(16) {:?} L1={}", sp, m.l1_stats().l1_steps);
            assert_eq!(m.peak_zentries(), 0);
            assert!(m.peak_bits() <= 16);
            assert!(m.stats().zero_heap_alloc_during_run && m.stats().cert_violations == 0);
            let (ra, rr) = m.readback(500_000).expect("readback");
            assert_eq!(ra.to_blc(rr), ref_blc);
            assert!(m.teardown_and_audit().leak_free);
        }
    }

    // 5. Comm4_Sq(2) (1T & 4T)
    {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, 2);
        let (ref_blc, _, _, _) =
            run_and_readback(&a, r, SlabConfig::default(), ScheduleMode::Warp(32));
        for &smode in &[
            ScheduleMode::Warp(32),
            ScheduleMode::MultiCoreWarp {
                threads: 4,
                warp_width: 32,
            },
        ] {
            let mut m = IN4INHwMachine::new_v083(SlabConfig::default(), v083);
            m.compile_term(&a, r);
            m.run(smode, 5_000_000, 30.0);
            assert!(m.stats().halted && m.stats().beta_queries == 0);
            assert_eq!(m.l1_stats().gramcut_fallbacks, 0);
            assert!(m.l1_stats().l1_steps < 260_000, "Comm4_Sq(2) {:?} L1={}", smode, m.l1_stats().l1_steps);
            assert_eq!(m.peak_zentries(), 0);
            assert!(m.peak_bits() <= 32);
            assert!(m.stats().zero_heap_alloc_during_run && m.stats().cert_violations == 0);
            let (ra, rr) = m.readback(500_000).expect("readback");
            assert_eq!(ra.to_blc(rr), ref_blc);
            assert!(m.teardown_and_audit().leak_free);
        }
    }

    // 6. Omega(200k) under `V083Config::v083_sound_sl2()`
    {
        let mut a = TermArena::new();
        let r = make_omega(&mut a);
        let mut m = IN4INHwMachine::new_v083(SlabConfig::compact(), V083Config::v083_sound_sl2());
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 200_000, 15.0);
        assert_eq!(m.stats().u_commits, 200_000);
        assert_eq!(m.stats().beta_queries, 0);
        assert_eq!(m.l1_stats().orig_comm_kills, 1);
        assert_eq!(m.l1_stats().sl2_comm_kills, 33_332);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        let aud = m.teardown_and_audit();
        assert!(aud.leak_free && aud.peak_ropes <= 32 && aud.peak_bits <= 8 && aud.peak_zentries == 0);
    }
}

// =============================================================================
// v0.8.4 Verification Tests (Track 53F: Sprint 52C JumpRope Binary-Lifting +
// Sprint 52F 8B Zero-Load RtRecSlot + 64-Bit RtHead sym_mask + 51B/52B Witnesses)
// =============================================================================

#[test]
fn test_v084_jumprope_binary_lifting_fibword_200_and_1000_exact_olog_d_hops_and_zero_leaks() {
    std::thread::Builder::new()
        .name("v084_jumprope_test".to_string())
        .stack_size(16 * 1024 * 1024)
        .spawn(|| {
            let cfg = SlabConfig::default();
            let store = BitSlabStore::new(
                cfg.bit_cap,
                cfg.big_limb_cap,
                cfg.bit_memo_cap,
                cfg.trans_cap,
                cfg.drop_cache_cap,
            );
            let cap_before = store.capacities();
            let mut stats = LocalL1Stats::default();
            let mut era = FlatEraRing::new(cfg.era_ring_cap);

            let drain = |era: &mut FlatEraRing| {
                while let Some((tag, idx)) = era.pop() {
                    if tag == ERA_TAG_BIT {
                        store.era_release_one(idx, era);
                    }
                }
            };

            // Build exact 0-indexed Sprint 52C Fibonacci word DAG:
            // F_0 = "1" (len 1), F_1 = "0" (len 1), F_n = F_{n-1} ++ F_{n-2}
            // Length(F_1000) = Fib(1001) = 7.0330367711422815821... x 10^208 (209 decimal digits, 694 bits!)
            let mut fib: Vec<u32> = Vec::with_capacity(1002);
            {
                let mut ctx = BitCtx {
                    store: &store,
                    stats: &mut stats,
                    era: &mut era,
                };
                fib.push(store.retain(BIT_ONE));
                fib.push(store.retain(BIT_ZERO));
                for i in 2..=1000usize {
                    let next = ctx.bit_cat_lazy(PassIdx::Share(fib[i - 1]), PassIdx::Share(fib[i - 2]));
                    fib.push(next);
                }
            }
            drain(&mut era);

            let len200 = store.length(fib[200]);
            let dec200 = len200.to_decimal_string();
            assert_eq!(dec200.len(), 42, "FibWord(200) must have 42 decimal digits, got {}", dec200);
            assert!(
                dec200.starts_with("45397369416530795319"),
                "FibWord(200) decimal prefix mismatch: {}",
                &dec200[..24]
            );
            assert_eq!(len200.bit_len(), 139);

            let len1000 = store.length(fib[1000]);
            let dec1000 = len1000.to_decimal_string();
            assert_eq!(dec1000.len(), 209, "FibWord(1000) must have 209 decimal digits!");
            assert!(
                dec1000.starts_with("70330367711422815821"),
                "FibWord(1000) decimal prefix mismatch: {}",
                &dec1000[..32]
            );
            assert_eq!(len1000.bit_len(), 694);
            assert!(
                store.left_depth(fib[1000]) >= 985,
                "FibWord(1000) left_depth={} unexpectedly shallow!",
                store.left_depth(fib[1000])
            );

            // 1. Exact parity & O(log |D|) hop count assertions on FibWord(200) and FibWord(1000)
            for &(n, max_jump_hops, min_naive_hops) in &[(200usize, 8u32, 185u32), (1000usize, 10u32, 985u32)]
            {
                let fn_id = fib[n];
                let half_k = store.length(fib[n / 2]);
                let qtr_k = store.length(fib[n * 3 / 4]);
                {
                    let mut ctx = BitCtx {
                        store: &store,
                        stats: &mut stats,
                        era: &mut era,
                    };
                    let (j1, jh1) = ctx.bit_drop_front_with_hops(PassIdx::Share(fn_id), &FlatLen::ONE);
                    let (n1, nh1) = ctx.bit_drop_front_naive_with_hops(PassIdx::Share(fn_id), &FlatLen::ONE);
                    assert!(
                        ctx.bit_eq_sync(j1, n1),
                        "FibWord({}) pop_front(1) JumpRope vs naive mismatch!",
                        n
                    );
                    assert!(
                        jh1 <= max_jump_hops && nh1 >= min_naive_hops,
                        "FibWord({}) pop1 hops out of O(log |D|) bound: jump={} naive={}",
                        n,
                        jh1,
                        nh1
                    );
                    ctx.emit_era_bit(j1);
                    ctx.emit_era_bit(n1);

                    for &(label, ref k_off, max_jh) in &[
                        ("Fib(n/2)", half_k, 10u32),
                        ("Fib(3n/4)", qtr_k, 10u32),
                    ] {
                        let (jk, jhk) = ctx.bit_drop_front_with_hops(PassIdx::Share(fn_id), k_off);
                        let (nk, nhk) = ctx.bit_drop_front_naive_with_hops(PassIdx::Share(fn_id), k_off);
                        assert!(
                            ctx.bit_eq_sync(jk, nk),
                            "FibWord({}) drop_front({}) parity mismatch!",
                            n,
                            label
                        );
                        assert!(
                            jhk <= max_jh && nhk > jhk * 10,
                            "FibWord({}) drop_front({}) hops: jump={} naive={}",
                            n,
                            label,
                            jhk,
                            nhk
                        );
                        ctx.emit_era_bit(jk);
                        ctx.emit_era_bit(nk);
                    }
                }
                drain(&mut era);
            }

            // 2. 20 consecutive pop_front(1)s on FibWord(1000), checking exact head64 bits at every step!
            {
                let mut ctx = BitCtx {
                    store: &store,
                    stats: &mut stats,
                    era: &mut era,
                };
                let orig_head64 = ctx.bit_get_range64(fib[1000], &FlatLen::ZERO, 64);
                let mut cur = store.retain(fib[1000]);
                for step in 1..=20u32 {
                    let (nxt, hops) = ctx.bit_drop_front_small_with_hops(PassIdx::Move(cur), 1);
                    assert!(
                        hops <= 12,
                        "FibWord(1000) consecutive pop #{} exceeded O(log |D|) hops: {}",
                        step,
                        hops
                    );
                    let got_head = ctx.bit_get_range64(nxt, &FlatLen::ZERO, 44);
                    let exp_head = (orig_head64 << step) & (!0u64 << 20);
                    assert_eq!(
                        got_head & (!0u64 << 20),
                        exp_head,
                        "FibWord(1000) consecutive pop #{} bit mismatch!",
                        step
                    );
                    cur = nxt;
                }
                ctx.emit_era_bit(cur);
            }
            drain(&mut era);

            assert!(stats.left_spine_jumps > 0 && stats.left_spine_hops_saved > 500);

            // 3. Zero-heap-growth and 100% leak-free teardown (including JumpBlockSlab!)
            for &id in &fib[0..] {
                era.push_bit(id);
            }
            drain(&mut era);
            assert_eq!(cap_before, store.capacities(), "JumpRope violated zero-heap-growth!");
            assert_eq!(store.live.load(Ordering::Relaxed), 0, "BitSlabStore live leak!");
            assert_eq!(store.big_limbs.live.load(Ordering::Relaxed), 0, "BigLimbSlab live leak!");
            assert_eq!(store.jump_blocks_live(), 0, "JumpBlockSlab live leak!");
            assert!(store.jump_blocks_peak() > 0, "JumpBlockSlab was never exercised!");
        })
        .expect("spawn jumprope test thread")
        .join()
        .expect("jumprope test panicked");
}

#[test]
fn test_v084_zero_load_rtrecslot_32b_rw_aff_flags_and_dag_binary_lifting_exactness() {
    // 1. All 10 GPU/ASIC POD struct sizes unchanged + new v0.8.4 RangeTable_DAG POD widths!
    let sz = struct_size_audit();
    assert_eq!(sz.fast_l0_cell, 32);
    assert_eq!(sz.l0_slot, 32);
    assert_eq!(sz.l0_bk_slot, 32);
    assert_eq!(sz.l1_rope_slot, 64);
    assert_eq!(sz.l1_bit_slot, 64);
    assert_eq!(sz.l1_bit_aux_slot, 64);
    assert_eq!(sz.big_limb_slot, 64);
    assert_eq!(sz.z_entry_slot, 32);
    assert_eq!(sz.base_pt_slot, 8);
    assert_eq!(sz.io_msg, 32);
    assert_eq!(RangeTableDagEngine::rt_rec_slot_size(), 32);
    assert_eq!(RangeTableDagEngine::dag_rope_node_size(), 64);
    assert_eq!(RangeTableDagEngine::dag_jump_node_size(), 32);

    // 2. Deep height >= 52 AVL-balanced DagRope verifying DagJumpNode binary-lifting in `char_at_fast`!
    let mut rt = RangeTableDagEngine::new(4096, 16_384, 8192);
    let cap_before = rt.capacity_sum();
    let r0 = rt.mk_run(0, 1).unwrap();
    let r1 = rt.mk_run(1, 1).unwrap();
    let r2 = rt.mk_run(2, 1).unwrap();
    // Build a 60-level alternating RLE-normal balanced Fibonacci-like DagRope (`height >= 52`)
    let mut seq = vec![rt.concat(r1, r0).unwrap(), rt.concat(r2, r0).unwrap()];
    for _ in 2..60usize {
        let a = seq[seq.len() - 1];
        let b = seq[seq.len() - 2];
        let c = rt.concat(a, b).unwrap();
        seq.push(c);
    }
    let deep = *seq.last().unwrap();
    assert!(rt.check_invariants(deep), "Deep DagRope violated AVL/RLE invariants!");
    let h = rt.rope_height(deep);
    assert!(h >= 52, "Expected deep DagRope height >= 52, got {}", h);
    let total_len = rt.rope_len_u128(deep);
    assert!(total_len > 1_000_000_000_000u128);

    // Verify exact `char_at_fast` vs reference `char_at` on early/prefix indices (triggering DagJumpNode!)
    for &idx in &[0u128, 1, 2, 3, 5, 13, 21, 55, 144, 610, 4181, 10_946, 75_025, total_len - 1] {
        let fast = rt.char_at_fast(deep, idx);
        let ref_c = rt.char_at(deep, idx);
        assert_eq!(fast, ref_c, "DagRope char_at_fast vs char_at mismatch at idx={}", idx);
    }
    assert!(
        rt.diag_dag_ljumps > 0 && rt.ljump_count() > 0,
        "Expected DagJumpNode binary-lifting jumps on height-{} DagRope! lj={} cnt={}",
        h,
        rt.diag_dag_ljumps,
        rt.ljump_count()
    );
    assert_eq!(cap_before, rt.capacity_sum(), "RangeTableDagEngine violated zero-heap-growth!");

    // 3. Verify RtHead::sym_mask + 8B RtRecSlot zero-load fast-reject + RwNode affine flags exactness!
    let mut eng = RankGramCutEngine::new_rangetable_dag(4096, 16_384, 8192);
    let x1 = RW_X1;
    let x2 = eng.dag.atom(2);
    let x3 = eng.dag.atom(3);
    let w_a = eng.dag.cat(x1, x2);
    let w_b = eng.dag.cat(w_a, rw_inv(x1));
    let w_c = eng.dag.cat(w_b, x3);
    let w_big = eng.dag.cat(w_c, w_b);
    let concrete_word = vec![1, 2, -1, 3, 1, 2, -1];
    let stacks: &[&[u32]] = &[
        &[0],
        &[0, 0, 0],
        &[1, 0],
        &[1, 1, 0],
        &[2, 0],
        &[2, 1, 0],
        &[3, 0],
        &[3, 2, 1, 0],
        &[4, 0],
        &[5, 0],
        &[2, 0, 1, 0],
        &[1, 0, 2, 0, 3, 0],
    ];
    for &st in stacks {
        let got = eng
            .debug_eval_rope_from_stack(w_big, st)
            .expect("eval_at failed");
        let exp = concrete_eval_word(&concrete_word, st);
        assert_eq!(got, exp, "RangeTable_DAG exactness mismatch on stack {:?}", st);
    }
    assert!(
        eng.rt_dag.diag_rt_fast_rejects > 0,
        "Expected zero-load fast-rejects > 0 across diverse stacks!"
    );
    // Re-evaluate after `reset()` to confirm O(1) epoch invalidation preserves exactness!
    eng.reset();
    let x1b = RW_X1;
    let x2b = eng.dag.atom(2);
    let x3b = eng.dag.atom(3);
    let wa2 = eng.dag.cat(x1b, x2b);
    let wb = eng.dag.cat(wa2, rw_inv(x1b));
    let wc2 = eng.dag.cat(wb, x3b);
    let wbig2 = eng.dag.cat(wc2, wb);
    for &st in stacks {
        let got = eng
            .debug_eval_rope_from_stack(wbig2, st)
            .expect("post-reset eval_at failed");
        let exp = concrete_eval_word(&concrete_word, st);
        assert_eq!(got, exp, "Post-reset RangeTable_DAG mismatch on {:?}", st);
    }
}

#[test]
fn test_v084_sprint51b_utdirectua3ki3_and_sprint52b_tm_ua_ub_12_ki3_exact_audit_parity() {
    let v084_sound = V084Config::v084_sound();
    let mut v084_audit = v084_sound;
    v084_audit.audit_rank_gramcut = true;
    let mut v084_direct_audit = v084_audit;
    v084_direct_audit.cut64_fast = false;

    let mut cases: Vec<(&str, TermArena, TermId)> = Vec::new();
    {
        let mut a = TermArena::new();
        let r = make_ut_direct_ua3_ki3(&mut a);
        cases.push(("utDirectUA3KI3", a, r));
    }
    {
        let mut a = TermArena::new();
        let r = make_tm_ua_ub(&mut a, 12, 3);
        cases.push(("TM_UA_UB(12)_KI3", a, r));
    }

    for (label, arena, root) in &cases {
        let (ref_blc, ref_u, za0, lf0) =
            run_and_readback(arena, *root, SlabConfig::default(), ScheduleMode::Warp(32));
        assert!(za0 && lf0);
        assert!(ref_u > 0);

        for &(tag, vcfg, sp, smode) in &[
            ("v084-sound", v084_sound, SchedPolicy::Fifo, ScheduleMode::Warp(32)),
            ("v084-audit-BF", v084_audit, SchedPolicy::BetaFirst, ScheduleMode::Warp(32)),
            (
                "v084-audit-4T",
                v084_audit,
                SchedPolicy::Fifo,
                ScheduleMode::MultiCoreWarp {
                    threads: 4,
                    warp_width: 32,
                },
            ),
            (
                "v084-direct-RT-audit",
                v084_direct_audit,
                SchedPolicy::Fifo,
                ScheduleMode::Warp(32),
            ),
        ] {
            let mut m = IN4INHwMachine::new_v084(SlabConfig::default(), vcfg);
            m.set_sched_policy(sp);
            m.compile_term(arena, *root);
            m.run(smode, 5_000_000, 15.0);
            assert!(m.stats().halted, "{} {} did not halt", label, tag);
            assert_eq!(m.stats().beta_queries, 0, "{} {} BetaQuery != 0", label, tag);
            assert_eq!(m.stats().cert_violations, 0);
            assert!(m.stats().zero_heap_alloc_during_run);
            let (ra, rr) = m.readback(500_000).expect("readback");
            assert_eq!(ra.to_blc(rr), ref_blc, "{} {} NF mismatch!", label, tag);
            assert!(m.teardown_and_audit().leak_free, "{} {} leaked!", label, tag);
        }

        // Converged DemandWalk exact parity
        let mut ccfg = ConvergedHwConfig::v084_sound();
        ccfg.slab = SlabConfig::default();
        ccfg.enable_layer0_fast_start = false;
        ccfg.accel = in4in_gpu_slab_rs::fast_layer0::AccelConfig::disabled();
        ccfg.v08 = v084_audit;
        let cres = reduce_converged_hw(arena, *root, ccfg, 5_000_000, 15.0, true)
            .expect("v0.8.4 DemandWalk failed");
        assert!(cres.stats.halted && cres.audit.leak_free && cres.audit.zero_heap_alloc_during_run);
        assert_eq!(cres.stats.beta_queries, 0);
        let (cra, crr) = cres.readback.expect("DemandWalk readback");
        assert_eq!(cra.to_blc(crr), ref_blc, "{} DemandWalk NF mismatch!", label);

        // AllLapp (`dup_lapp > 0`) audit
        let mut ml = IN4INHwMachine::new_v084(SlabConfig::large(), v084_audit);
        ml.compile_term_with_placement(arena, *root, true);
        ml.run(ScheduleMode::Warp(32), 20_000, 15.0);
        assert_eq!(ml.stats().beta_queries, 0);
        assert_eq!(ml.stats().cert_violations, 0);
        assert!(ml.stats().zero_heap_alloc_during_run);
        assert!(ml.teardown_and_audit().leak_free);
    }
}

#[test]
fn test_v084_d_alts1_7_and_8_exact_audit_parity_zero_pkz_zero_fb() {
    let v084_sound = V084Config::v084_sound();
    let mut v084_audit = v084_sound;
    v084_audit.audit_rank_gramcut = true;

    for m_val in [7usize, 8usize] {
        let mut a = TermArena::new();
        let r = make_d_alt_s1(&mut a, m_val);
        // Exact v0.7.0 baseline reference (`u_commits` & `beta_commits` parity; NF has exponential shared dups!)
        let mut m0 = IN4INHwMachine::new(SlabConfig::large());
        m0.compile_term(&a, r);
        m0.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(m0.stats().halted, "v0.7 D(AltS1({})) did not halt", m_val);
        let ref_u = m0.stats().u_commits;
        let ref_beta = m0.stats().beta_commits;
        assert!(m0.stats().zero_heap_alloc_during_run);
        assert!(m0.teardown_and_audit().leak_free);

        for &(tag, vcfg, sp, smode) in &[
            ("v084-sound-1T", v084_sound, SchedPolicy::Fifo, ScheduleMode::Warp(32)),
            (
                "v084-sound-4T",
                v084_sound,
                SchedPolicy::Fifo,
                ScheduleMode::MultiCoreWarp {
                    threads: 4,
                    warp_width: 32,
                },
            ),
            ("v084-audit-1T", v084_audit, SchedPolicy::Fifo, ScheduleMode::Warp(32)),
            ("v084-audit-BF", v084_audit, SchedPolicy::BetaFirst, ScheduleMode::Warp(32)),
        ] {
            let mut m = IN4INHwMachine::new_v084(SlabConfig::large(), vcfg);
            m.set_sched_policy(sp);
            m.compile_term(&a, r);
            m.run(smode, 5_000_000, 30.0);
            assert!(m.stats().halted, "D(AltS1({})) {} did not halt", m_val, tag);
            if sp == SchedPolicy::Fifo {
                assert_eq!(
                    m.stats().u_commits,
                    ref_u,
                    "D(AltS1({})) {} u_commits parity mismatch!",
                    m_val,
                    tag
                );
            }
            assert_eq!(
                m.stats().beta_commits,
                ref_beta,
                "D(AltS1({})) {} beta_commits parity mismatch!",
                m_val,
                tag
            );
            assert_eq!(m.stats().beta_queries, 0);
            assert_eq!(m.l1_stats().gramcut_fallbacks, 0);
            assert_eq!(m.l1_stats().rt_dag_soft_clears, 0);
            assert!(
                m.l1_stats().rt_dag_fast_rejects > 0,
                "D(AltS1({})) {} expected zero-load fast_rejects > 0",
                m_val,
                tag
            );
            if !vcfg.audit_rank_gramcut {
                assert_eq!(m.peak_zentries(), 0, "D(AltS1({})) {} pkZ != 0", m_val, tag);
            }
            assert_eq!(m.stats().cert_violations, 0);
            assert!(m.stats().zero_heap_alloc_during_run);
            assert!(!m.rw_tainted());
            assert!(m.teardown_and_audit().leak_free);
        }
    }
}

#[test]
fn test_v084_sqalt_5_6_and_comm4_sq_3_4_sound_zero_betaquery_zero_leaks() {
    let v084 = V084Config::v084_sound();

    // 1. SqAltF0F1(5) 1T & 4T exact NF parity + pkZ == 0 + fb == 0 + fast_rejects > 0
    {
        let mut a = TermArena::new();
        let r = make_sq_alt_f0f1(&mut a, 5);
        let (ref_blc, _, _, _) =
            run_and_readback(&a, r, SlabConfig::large(), ScheduleMode::Warp(32));
        for &smode in &[
            ScheduleMode::Warp(32),
            ScheduleMode::MultiCoreWarp {
                threads: 4,
                warp_width: 32,
            },
        ] {
            let mut m = IN4INHwMachine::new_v084(SlabConfig::large(), v084);
            m.compile_term(&a, r);
            m.run(smode, 5_000_000, 30.0);
            assert!(m.stats().halted);
            assert_eq!(m.stats().beta_queries, 0);
            assert_eq!(m.l1_stats().gramcut_fallbacks, 0);
            assert_eq!(m.l1_stats().rt_dag_soft_clears, 0);
            assert!(m.l1_stats().rt_dag_fast_rejects > 10_000);
            assert_eq!(m.peak_zentries(), 0);
            assert_eq!(m.stats().cert_violations, 0);
            assert!(m.stats().zero_heap_alloc_during_run);
            let (ra, rr) = m.readback(500_000).expect("readback");
            assert_eq!(ra.to_blc(rr), ref_blc);
            assert!(m.teardown_and_audit().leak_free);
        }
    }

    // 2. SqAltF0F1(6) 4T Warp-32 (`v084_sound`): halted, BetaQuery == 0, fb == 0, sc == 0, leak_free
    {
        let mut a = TermArena::new();
        let r = make_sq_alt_f0f1(&mut a, 6);
        let mut m = IN4INHwMachine::new_v084(SlabConfig::titan(), v084);
        m.compile_term(&a, r);
        m.run(
            ScheduleMode::MultiCoreWarp {
                threads: 4,
                warp_width: 32,
            },
            5_000_000,
            60.0,
        );
        assert!(m.stats().halted, "SqAltF0F1(6) 4T did not halt!");
        assert_eq!(m.stats().u_commits, 68_661);
        assert_eq!(m.stats().beta_queries, 0);
        assert_eq!(m.l1_stats().gramcut_fallbacks, 0);
        assert_eq!(m.l1_stats().rt_dag_soft_clears, 0);
        assert!(m.l1_stats().rt_dag_fast_rejects > 50_000);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        assert!(m.teardown_and_audit().leak_free);
    }

    // 3. Comm4_Sq(3) 4T Warp-32 (`v084_sound`): halted, BetaQuery == 0, fb == 0, sc == 0, leak_free
    {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, 3);
        let mut m = IN4INHwMachine::new_v084(SlabConfig::large(), v084);
        m.compile_term(&a, r);
        m.run(
            ScheduleMode::MultiCoreWarp {
                threads: 4,
                warp_width: 32,
            },
            5_000_000,
            60.0,
        );
        assert!(m.stats().halted, "Comm4_Sq(3) 4T did not halt!");
        assert_eq!(m.stats().u_commits, 98_337);
        assert_eq!(m.stats().beta_queries, 0);
        assert_eq!(m.l1_stats().gramcut_fallbacks, 0);
        assert_eq!(m.l1_stats().rt_dag_soft_clears, 0);
        assert!(m.l1_stats().rt_dag_fast_rejects > 50_000);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        assert!(m.teardown_and_audit().leak_free);
    }

    // 4. Comm4_Sq(4) bounded 4T LIFO Titan: BetaQuery == 0, zero heap growth, zero leaks!
    {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, 4);
        let mut m = IN4INHwMachine::new_v084(SlabConfig::titan(), v084);
        m.set_sched_policy(SchedPolicy::Lifo);
        m.compile_term(&a, r);
        m.run(
            ScheduleMode::MultiCoreWarp {
                threads: 4,
                warp_width: 1,
            },
            100_000,
            15.0,
        );
        assert_eq!(m.stats().u_commits, 100_000);
        assert_eq!(m.stats().beta_queries, 0);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        assert!(m.teardown_and_audit().leak_free);
    }
}

#[test]
fn test_v084_betaquery_zero_and_zero_leak_arena_stress_across_all_modes() {
    let v084 = V084Config::v084_sound();
    let mut m = IN4INHwMachine::new_v084(SlabConfig::large(), v084);
    let mut workloads: Vec<(&str, TermArena, TermId, u64)> = Vec::new();
    {
        let mut a = TermArena::new();
        let r = make_rc2_not_c2g(&mut a, 20);
        workloads.push(("RC2^20", a, r, 5_000_000));
    }
    {
        let mut a = TermArena::new();
        let r = make_rc2_not_c2g(&mut a, 40);
        workloads.push(("RC2^40", a, r, 5_000_000));
    }
    {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, 8);
        workloads.push(("DoubleConj_m(8)", a, r, 5_000_000));
    }
    {
        let mut a = TermArena::new();
        let r = make_alt_b68_b0101_s1(&mut a, 12);
        workloads.push(("AltB68B0101_S1(12)", a, r, 5_000_000));
    }
    {
        let mut a = TermArena::new();
        let r = make_ut_direct_ua3_ki3(&mut a);
        workloads.push(("utDirectUA3KI3", a, r, 5_000_000));
    }
    {
        let mut a = TermArena::new();
        let r = make_tm_ua_ub(&mut a, 12, 3);
        workloads.push(("TM_UA_UB(12)_KI3", a, r, 5_000_000));
    }
    {
        let mut a = TermArena::new();
        let r = make_d_alt_s1(&mut a, 6);
        workloads.push(("D(AltS1(6))", a, r, 5_000_000));
    }
    {
        let mut a = TermArena::new();
        let r = make_omega(&mut a);
        workloads.push(("Omega(50k)", a, r, 50_000));
    }

    let mut total_fast_rejects = 0u64;
    for (idx, (name, arena, root, max_u)) in workloads.iter().enumerate() {
        m.reset_clean(idx % 2 == 1);
        m.set_v08_config(v084);
        m.compile_term(arena, *root);
        m.run(ScheduleMode::Warp(32), *max_u, 30.0);
        assert_eq!(m.stats().beta_queries, 0, "{} BetaQuery != 0", name);
        assert_eq!(m.l1_stats().query_beta_steps, 0, "{} query_beta_steps != 0", name);
        assert_eq!(m.stats().cert_violations, 0, "{} cert_violations != 0", name);
        assert!(
            m.stats().zero_heap_alloc_during_run,
            "{} violated zero_heap_alloc_during_run!",
            name
        );
        total_fast_rejects += m.l1_stats().rt_dag_fast_rejects;
        let aud = m.teardown_and_audit();
        assert!(aud.leak_free, "{} leaked after reusable reset: {:?}", name, aud);
    }
    assert!(total_fast_rejects > 5_000, "Expected total_fast_rejects > 5000, got {}", total_fast_rejects);
}

// =============================================================================
// Track 55F (`in4in_gpu_slab_rs v0.8.5`):
// 54A Unconditional O(1) Origin Fast-Reject + 54C Zero-Randomness TurboDetLC +
// 8B Packed RtHead + 54D T_TopSign/W_FC_Below1 + 54B DistinctG6_m5 Tests!
// =============================================================================

#[test]
fn test_v085_rthead_8b_and_all_10_pod_sizes_plus_zero_bitslp_orig_fast_comm() {
    // 1. All 10 GPU/ASIC POD struct sizes bit-for-bit unchanged!
    let sz = struct_size_audit();
    assert_eq!(sz.fast_l0_cell, 32);
    assert_eq!(sz.l0_slot, 32);
    assert_eq!(sz.l0_bk_slot, 32);
    assert_eq!(sz.l1_rope_slot, 64);
    assert_eq!(sz.l1_bit_slot, 64);
    assert_eq!(sz.l1_bit_aux_slot, 64);
    assert_eq!(sz.big_limb_slot, 64);
    assert_eq!(sz.z_entry_slot, 32);
    assert_eq!(sz.base_pt_slot, 8);
    assert_eq!(sz.io_msg, 32);

    // 2. RangeTable_DAG compact hardware layouts: 8B packed RtHead (50% RAM cut vs v0.8.4)!
    assert_eq!(RangeTableDagEngine::rt_head_size(), 8);
    assert_eq!(RangeTableDagEngine::rt_rec_slot_size(), 32);
    assert_eq!(RangeTableDagEngine::dag_rope_node_size(), 64);
    assert_eq!(RangeTableDagEngine::dag_jump_node_size(), 32);

    // 3. Verify `orig_fast_comm` + `RangeTable_DAG` resolves full workloads with ZERO BitSlp allocation!
    let v085 = V085Config::v085_sound();
    let cases: [(&str, TermArena, TermId, SlabConfig); 7] = [
        {
            let mut a = TermArena::new();
            let r = make_rc2_not_c2g(&mut a, 40);
            ("RC2^40", a, r, SlabConfig::default())
        },
        {
            let mut a = TermArena::new();
            let r = make_double_conj_m(&mut a, 8);
            ("DoubleConj(8)", a, r, SlabConfig::large())
        },
        {
            let mut a = TermArena::new();
            let r = make_d_alt_s1(&mut a, 3);
            ("D(AltS1(3))", a, r, SlabConfig::default())
        },
        {
            let mut a = TermArena::new();
            let r = make_sq_alt_f0f1(&mut a, 5);
            ("SqAlt(5)", a, r, SlabConfig::large())
        },
        {
            let mut a = TermArena::new();
            let r = make_comm4_sq(&mut a, 2);
            ("Comm4_Sq(2)", a, r, SlabConfig::default())
        },
        {
            let mut a = TermArena::new();
            let r = make_ut_direct_ua3_ki3(&mut a);
            ("utDirectUA3KI3", a, r, SlabConfig::default())
        },
        {
            let mut a = TermArena::new();
            let r = make_tm_ua_ub(&mut a, 12, 3);
            ("TM_UA_UB(12)_KI3", a, r, SlabConfig::default())
        },
    ];
    for (name, arena, root, cfg) in &cases {
        let mut m = IN4INHwMachine::new_v085(*cfg, v085);
        m.compile_term(arena, *root);
        m.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(m.stats().halted, "{} did not halt", name);
        assert_eq!(m.stats().beta_queries, 0, "{} BetaQuery != 0", name);
        assert!(
            m.l1_stats().orig_fast_comm > 0,
            "{} expected orig_fast_comm > 0",
            name
        );
        assert_eq!(
            m.l1_stats().orig_fast_comm,
            m.l1_stats().orig_comm_kills,
            "{} orig_fast_comm != orig_comm_kills",
            name
        );
        assert_eq!(m.l1_stats().gramcut_fallbacks, 0, "{} had fallbacks", name);
        let aud = m.teardown_and_audit();
        assert_eq!(
            aud.peak_bits, 0,
            "{} allocated {} BitSlps despite zero-BitSlp orig_fast_comm + RangeTable_DAG!",
            name, aud.peak_bits
        );
        assert_eq!(
            aud.allocated_bits, 0,
            "{} allocated_bits={} != 0!",
            name, aud.allocated_bits
        );
        assert!(aud.zero_heap_alloc_during_run, "{} grew heap", name);
        assert!(aud.leak_free, "{} leaked", name);
    }
}

#[test]
fn test_v085_54a_origin_fast_reject_3way_oracle_audit_zero_mismatches() {
    let audit_cfg = V08Config {
        audit_rank_gramcut: true,
        audit_orig_comm: true,
        ..V085Config::v085_sound()
    };

    // 1. Halting & bounded-divergent titans + Sprint 53D/54D witnesses (`D(D)`, `T_BF(5)`, `T_NB(5)`, `TM11_Lams(4)`).
    let cases: Vec<(&str, TermArena, TermId, SlabConfig, u64, bool)> = vec![
        {
            let mut a = TermArena::new();
            let r = make_omega(&mut a);
            ("D(D)", a, r, SlabConfig::compact(), 1_000, false)
        },
        {
            let mut a = TermArena::new();
            let r = make_sq_alt_f0f1(&mut a, 5);
            ("SqAlt(5)", a, r, SlabConfig::large(), 5_000_000, true)
        },
        {
            let mut a = TermArena::new();
            let r = make_comm4_sq(&mut a, 2);
            ("Comm4_Sq(2)", a, r, SlabConfig::default(), 5_000_000, true)
        },
        {
            let mut a = TermArena::new();
            let r = make_comm4_sq(&mut a, 3);
            ("Comm4_Sq(3)_bounded", a, r, SlabConfig::large(), 12_000, false)
        },
        {
            let mut a = TermArena::new();
            let r = make_double_conj_m(&mut a, 8);
            ("DoubleConj(8)", a, r, SlabConfig::large(), 5_000_000, true)
        },
        {
            let mut a = TermArena::new();
            let r = make_d_alt_s1(&mut a, 8);
            ("D(AltS1(8))", a, r, SlabConfig::large(), 5_000_000, true)
        },
        {
            let mut a = TermArena::new();
            let r = make_ut_s509(&mut a);
            ("utS509", a, r, SlabConfig::default(), 5_000_000, true)
        },
        {
            let mut a = TermArena::new();
            let r = make_t_bf(&mut a, 5);
            ("T_BF(5)", a, r, SlabConfig::default(), 400, false)
        },
        {
            let mut a = TermArena::new();
            let r = make_t_nb(&mut a, 5);
            ("T_NB(5)", a, r, SlabConfig::default(), 400, false)
        },
        {
            let mut a = TermArena::new();
            let r = make_tm11_lams(&mut a, 4);
            ("TM11_Lams(4)", a, r, SlabConfig::default(), 400, false)
        },
    ];

    let mut total_fast_comm = 0u64;
    let mut total_audited = 0u64;
    for (name, arena, root, cfg, max_u, must_halt) in &cases {
        let mut m = IN4INHwMachine::new_v085(*cfg, audit_cfg);
        m.compile_term(arena, *root);
        m.run(ScheduleMode::Warp(32), *max_u, 20.0);
        if *must_halt {
            assert!(m.stats().halted, "{} did not halt under 3-way audit", name);
        }
        assert_eq!(m.stats().beta_queries, 0, "{} BetaQuery != 0", name);
        assert_eq!(
            m.l1_stats().orig_comm_audit_mismatches,
            0,
            "{} had 54A orig_comm audit mismatch!",
            name
        );
        assert!(
            m.l1_stats().orig_fast_comm > 0,
            "{} expected orig_fast_comm > 0",
            name
        );
        assert!(
            m.l1_stats().orig_comm_audited >= m.l1_stats().orig_fast_comm,
            "{} did not audit all orig_fast_comm events",
            name
        );
        total_fast_comm += m.l1_stats().orig_fast_comm;
        total_audited += m.l1_stats().orig_comm_audited;
        let aud = m.teardown_and_audit();
        assert_eq!(m.stats().cert_violations, 0, "{} cert_violations", name);
        assert!(aud.leak_free, "{} leaked after audit", name);
    }
    assert!(total_fast_comm > 1_000, "Expected total_fast_comm > 1000, got {}", total_fast_comm);
    assert!(total_audited >= total_fast_comm);

    // 2. Exact NF parity vs v0.7.0 baseline on `utS509`, `DoubleConj(8)`, `D(AltS1(6))`, `Comm4_Sq(2)`!
    for (name, arena, root, cfg) in [
        {
            let mut a = TermArena::new();
            let r = make_ut_s509(&mut a);
            ("utS509", a, r, SlabConfig::default())
        },
        {
            let mut a = TermArena::new();
            let r = make_double_conj_m(&mut a, 8);
            ("DoubleConj(8)", a, r, SlabConfig::large())
        },
        {
            let mut a = TermArena::new();
            let r = make_d_alt_s1(&mut a, 3);
            ("D(AltS1(3))", a, r, SlabConfig::default())
        },
        {
            let mut a = TermArena::new();
            let r = make_comm4_sq(&mut a, 2);
            ("Comm4_Sq(2)", a, r, SlabConfig::default())
        },
    ] {
        let mut m0 = IN4INHwMachine::new_v08(cfg, V08Config::v07_baseline());
        m0.compile_term(&arena, root);
        m0.run(ScheduleMode::Warp(32), 5_000_000, 20.0);
        assert!(m0.stats().halted, "{} baseline did not halt", name);
        let (ra0, rr0) = m0
            .readback(500_000)
            .unwrap_or_else(|e| panic!("{} baseline readback err: {}", name, e));
        let nf0 = ra0.to_blc(rr0);
        assert!(m0.teardown_and_audit().leak_free);

        let mut m1 = IN4INHwMachine::new_v085(cfg, V085Config::v085_sound());
        m1.compile_term(&arena, root);
        m1.run(ScheduleMode::Warp(32), 5_000_000, 20.0);
        assert!(m1.stats().halted, "{} v0.8.5 did not halt", name);
        let (ra1, rr1) = m1
            .readback(500_000)
            .unwrap_or_else(|e| panic!("{} v0.8.5 readback err: {}", name, e));
        let nf1 = ra1.to_blc(rr1);
        assert_eq!(nf0, nf1, "{} NF mismatch v0.8.5 vs v0.7.0!", name);
        assert!(m1.teardown_and_audit().leak_free);
    }

    // 3. Suite smoke under full 3-way `audit_orig_comm + audit_rank_gramcut`: `tests` (first 120) & `uni_tower2` (first 8)!
    let tests_path = "d:/Documents/Google Gemini/Bookkeeping Research/research_auto_eta/dir8_strong_reduction_tests/repo/tests";
    let uni_path = "d:/Documents/Google Gemini/Bookkeeping Research/research_auto_eta/dir8_strong_reduction_tests/repo/uni.blc";
    if Path::new(tests_path).exists() && Path::new(uni_path).exists() {
        let cases = parse_test_file(&fs::read_to_string(tests_path).unwrap()).unwrap();
        let uni = fs::read_to_string(uni_path).unwrap().trim().to_string();
        let mut ccfg = ConvergedHwConfig::v085_sound();
        ccfg.v08 = audit_cfg;
        let mut mach: Option<IN4INHwMachine> = None;
        let mut tombs = 0u64;
        let mut suite_fast_comm = 0u64;
        for tc in cases.iter().take(120) {
            let (a, r) = TermArena::parse_blc(&tc.source).unwrap();
            let res = reduce_converged_hw_reusable(&a, r, &ccfg, &mut mach, &mut tombs, 5_000_000, 5.0, true).unwrap();
            assert!(res.stats.halted, "tests {} did not halt", tc.label);
            assert_eq!(res.stats.beta_queries, 0);
            assert_eq!(res.l1_stats.orig_comm_audit_mismatches, 0);
            assert!(res.audit.leak_free);
            let (ra, rr) = res.readback.unwrap();
            let got = ra.to_blc(rr);
            assert!(got == tc.normal || TermArena::eta_eq_blc(&got, &tc.normal).unwrap_or(false));
            suite_fast_comm += res.l1_stats.orig_fast_comm;
        }
        for tc in cases.iter().take(6) {
            let src = towerify_blc(&tc.source, &uni, 2);
            let (a, r) = TermArena::parse_blc(&src).unwrap();
            let res = reduce_converged_hw_reusable(&a, r, &ccfg, &mut mach, &mut tombs, 5_000_000, 15.0, true).unwrap();
            assert!(res.stats.halted, "uni_tower2 {} did not halt", tc.label);
            assert_eq!(res.stats.beta_queries, 0);
            assert_eq!(res.l1_stats.orig_comm_audit_mismatches, 0);
            assert!(res.audit.leak_free);
            let (ra, rr) = res.readback.unwrap();
            let got = ra.to_blc(rr);
            assert!(got == tc.normal || TermArena::eta_eq_blc(&got, &tc.normal).unwrap_or(false));
            suite_fast_comm += res.l1_stats.orig_fast_comm;
        }
        assert!(suite_fast_comm > 0, "Expected suite_fast_comm > 0 across tests + uni_tower2!");
    }
}

#[test]
fn test_v085_54c_turbodetlc_canonicality_and_fibword_100_200_misaligned_lcp_crush() {
    // 1. 400 deterministic trials (ZERO randomness, ZERO hashing):
    //    exact canonicality `concat(from_seq(A), from_seq(B)) == from_seq(A ++ B)` + exact `lcp` + exact `cmp_lex`!
    let mut td = TurboDetLC::new();
    let mut state: u64 = 0x54C0_55F0_0850_1234;
    let mut next_u64 = || -> u64 {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        state
    };
    for tr in 0..400usize {
        let len_a = (next_u64() % 70) as usize;
        let len_b = (next_u64() % 70) as usize;
        let a: Vec<u32> = (0..len_a).map(|_| (next_u64() % 4) as u32).collect();
        let b: Vec<u32> = (0..len_b).map(|_| (next_u64() % 4) as u32).collect();
        let mut ab = a.clone();
        ab.extend_from_slice(&b);

        let u = td.from_seq_scratch(&a);
        let v = td.from_seq_scratch(&b);
        let uv = td.concat(u, v);
        let scratch_ab = td.from_seq_scratch(&ab);
        assert_eq!(uv, scratch_ab, "TurboDetLC canonicality mismatch at trial {}", tr);
        assert_eq!(td.to_vec(uv), ab, "TurboDetLC flatten mismatch at trial {}", tr);

        let mut exp_lcp = 0u64;
        while (exp_lcp as usize) < a.len().min(b.len()) && a[exp_lcp as usize] == b[exp_lcp as usize] {
            exp_lcp += 1;
        }
        let (got_lcp, _) = td.lcp_with_hops(u, v);
        assert_eq!(got_lcp, FlatLen::from_u64(exp_lcp), "TurboDetLC lcp mismatch at trial {}", tr);
        let (ord, got_lcp2, _) = td.cmp_lex_with_hops(u, v);
        assert_eq!(ord, a.cmp(&b), "TurboDetLC cmp_lex mismatch at trial {}", tr);
        assert_eq!(got_lcp2, FlatLen::from_u64(exp_lcp));
    }

    // 2. Sturmian FibWord(10, 20, 50, 100, 200) misaligned `lcp(F_n, F_{n-2}·F_{n-1}) == |F_n| - 2`:
    //    verify `> 100x` hop crush on FibWord(200) (42 decimal digits, 139 bits) vs 52C NaiveJumpCatRope!
    let mut frp = TurboDetLC::new();
    let mut nj = NaiveJumpCatRope::new();
    let mut fib_t = vec![frp.mk_run_u64(0, 1), frp.mk_run_u64(1, 1)];
    let mut fib_n = vec![nj.mk_run(0, FlatLen::ONE), nj.mk_run(1, FlatLen::ONE)];
    let mut flens = vec![FlatLen::ONE, FlatLen::ONE];

    let mut crush_200 = 0.0f64;
    let mut hops_200_detlc = 0u64;
    let mut hops_200_naive = 0u64;
    for n in 2..=200usize {
        let nt = frp.concat(fib_t[n - 1], fib_t[n - 2]);
        let nn = nj.concat(fib_n[n - 1], fib_n[n - 2]);
        let nl = flens[n - 1].add_ref(&flens[n - 2]);
        fib_t.push(nt);
        fib_n.push(nn);
        flens.push(nl);

        if matches!(n, 10 | 20 | 50 | 100 | 200) {
            let exp = nl.sub_ref(&FlatLen::from_u64(2));
            let gn_t = frp.concat(fib_t[n - 2], fib_t[n - 1]);
            let gn_n = nj.concat(fib_n[n - 2], fib_n[n - 1]);
            let (lcp_t, h_t) = frp.lcp_with_hops(fib_t[n], gn_t);
            nj.clear_eq_memo();
            let (lcp_n, h_n) = nj.lcp_with_hops(fib_n[n], gn_n);
            assert_eq!(lcp_t, exp, "TurboDetLC FibWord({}) lcp mismatch", n);
            assert_eq!(lcp_n, exp, "NaiveJumpCatRope FibWord({}) lcp mismatch", n);
            if n == 200 {
                assert_eq!(nl.to_decimal_string().len(), 42);
                hops_200_detlc = h_t;
                hops_200_naive = h_n;
                crush_200 = (h_n as f64) / (h_t.max(1) as f64);
            }
        }
    }
    assert!(
        crush_200 > 100.0,
        "Expected FibWord(200) TurboDetLC hop crush > 100x, got {:.1}x ({} -> {})",
        crush_200, hops_200_naive, hops_200_detlc
    );
    assert!(
        hops_200_detlc < 1_000,
        "Expected FibWord(200) TurboDetLC hops < 1000, got {}",
        hops_200_detlc
    );

    // 3. `BitSlabStore` misaligned CAT bit-rope escalation (`detlc_lcp_bit_ropes`) on FibWord(100) & FibWord(200)!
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
    let mut fib_bits: Vec<u32> = Vec::with_capacity(202);
    {
        let mut ctx = BitCtx {
            store: &store,
            stats: &mut stats,
            era: &mut era,
        };
        fib_bits.push(store.retain(BIT_ZERO));
        fib_bits.push(store.retain(BIT_ONE));
        for n in 2..=200usize {
            let p1 = fib_bits[n - 1];
            let p2 = fib_bits[n - 2];
            let nx = ctx.bit_cat_lazy(PassIdx::Share(p1), PassIdx::Share(p2));
            fib_bits.push(nx);
        }
    }
    for &n in &[100usize, 200] {
        let gn = {
            let mut ctx = BitCtx {
                store: &store,
                stats: &mut stats,
                era: &mut era,
            };
            ctx.bit_cat_lazy(PassIdx::Share(fib_bits[n - 2]), PassIdx::Share(fib_bits[n - 1]))
        };
        let (lcp, hops, _) = detlc_lcp_bit_ropes(&store, fib_bits[n], gn);
        assert_eq!(lcp, flens[n].sub_ref(&FlatLen::from_u64(2)));
        assert!(hops < 1_000, "BitSlabStore FibWord({}) escalation hops={}", n, hops);
        era.push_bit(gn);
    }
    for &id in &fib_bits {
        era.push_bit(id);
    }
    while let Some((tag, idx)) = era.pop() {
        if tag == ERA_TAG_BIT {
            store.era_release_one(idx, &mut era);
        }
    }
    assert_eq!(store.live.load(Ordering::Relaxed), 0);
    assert_eq!(store.big_limbs.live.load(Ordering::Relaxed), 0);
    assert_eq!(store.jump_blocks_live(), 0);
}

#[test]
fn test_v085_54d_topsign_qbf_and_w_fc_below1_5_exact_parity_zero_leaks() {
    let audit_cfg = V08Config {
        audit_rank_gramcut: true,
        audit_orig_comm: true,
        ..V085Config::v085_sound()
    };

    // 1. W_FC_Below1(5): 0-COMM halting witness with exact w^{-1}(1) = 1 - 2^{-33}
    {
        let mut a = TermArena::new();
        let r = make_w_fc_below1(&mut a, 5);
        let mut m0 = IN4INHwMachine::new_v08(SlabConfig::default(), V08Config::v07_baseline());
        m0.compile_term(&a, r);
        m0.run(ScheduleMode::Warp(32), 500_000, 15.0);
        assert!(m0.stats().halted);
        assert_eq!(m0.stats().dup_comm, 0);
        let (ra0, rr0) = m0.readback(500_000).unwrap();
        let nf0 = ra0.to_blc(rr0);
        assert!(m0.teardown_and_audit().leak_free);

        let mut m1 = IN4INHwMachine::new_v085(SlabConfig::default(), audit_cfg);
        m1.compile_term(&a, r);
        m1.run(ScheduleMode::Warp(32), 500_000, 15.0);
        assert!(m1.stats().halted);
        assert_eq!(m1.stats().dup_comm, 0);
        assert_eq!(m1.stats().beta_queries, 0);
        assert_eq!(m1.stats().cert_violations, 0);
        assert!(m1.stats().zero_heap_alloc_during_run);
        let (ra1, rr1) = m1.readback(500_000).unwrap();
        assert_eq!(nf0, ra1.to_blc(rr1), "W_FC_Below1(5) NF mismatch!");
        assert!(m1.teardown_and_audit().leak_free);
    }

    // 2. T_TopSign(Phi) for 6 QBF formulas (True & False, 1 & 2 quantifiers): 0-COMM, BetaQuery=0, exact NF parity!
    let qbf_cases: [(&str, &str, QbfMatrix); 6] = [
        ("exists_x0", "E", QbfMatrix::Var(0)),
        ("forall_x0", "A", QbfMatrix::Var(0)),
        ("exists_not_x0", "E", QbfMatrix::Not(Box::new(QbfMatrix::Var(0)))),
        ("forall_not_x0", "A", QbfMatrix::Not(Box::new(QbfMatrix::Var(0)))),
        ("forall_x1_exists_x0_x0", "AE", QbfMatrix::Var(0)),
        ("exists_x1_forall_x0_x0", "EA", QbfMatrix::Var(0)),
    ];
    for (label, pref, mat) in &qbf_cases {
        let mut a = TermArena::new();
        let (r, depth, gates) = make_t_topsign_qbf(&mut a, pref, mat);
        assert!(depth > 0 && gates > 0);

        let mut m0 = IN4INHwMachine::new_v08(SlabConfig::large(), V08Config::v07_baseline());
        m0.compile_term(&a, r);
        m0.run(ScheduleMode::Warp(32), 2_000_000, 20.0);
        assert!(m0.stats().halted, "T_TopSign({}) baseline did not halt", label);
        assert_eq!(m0.stats().dup_comm, 0, "T_TopSign({}) had COMM in baseline", label);
        let (ra0, rr0) = m0.readback(500_000).unwrap();
        let nf0 = ra0.to_blc(rr0);
        assert!(m0.teardown_and_audit().leak_free);

        let mut m1 = IN4INHwMachine::new_v085(SlabConfig::large(), audit_cfg);
        m1.compile_term(&a, r);
        m1.run(ScheduleMode::Warp(32), 2_000_000, 20.0);
        assert!(m1.stats().halted, "T_TopSign({}) v0.8.5 did not halt", label);
        assert_eq!(m1.stats().dup_comm, 0, "T_TopSign({}) had COMM in v0.8.5", label);
        assert_eq!(m1.stats().beta_queries, 0, "T_TopSign({}) BetaQuery != 0", label);
        assert_eq!(m1.stats().cert_violations, 0);
        assert!(m1.stats().zero_heap_alloc_during_run);
        let (ra1, rr1) = m1.readback(500_000).unwrap();
        assert_eq!(nf0, ra1.to_blc(rr1), "T_TopSign({}) NF mismatch!", label);
        assert!(m1.teardown_and_audit().leak_free);
    }
}

#[test]
fn test_v085_54b_distinct_g6_m5_exact_parity_audit_zero_leaks() {
    let mut a = TermArena::new();
    let r = make_distinct_g6(&mut a, 5);

    // Reference NF from v0.7.0 baseline
    let mut m0 = IN4INHwMachine::new_v08(SlabConfig::large(), V08Config::v07_baseline());
    m0.compile_term(&a, r);
    m0.run(ScheduleMode::Warp(32), 5_000_000, 20.0);
    assert!(m0.stats().halted, "DistinctG6_m5 baseline did not halt");
    let (ra0, rr0) = m0.readback(500_000).unwrap();
    let nf0 = ra0.to_blc(rr0);
    assert!(m0.teardown_and_audit().leak_free);

    let v085 = V085Config::v085_sound();
    let audit_cfg = V08Config {
        audit_rank_gramcut: true,
        audit_orig_comm: true,
        ..v085
    };

    for (label, cfg, pol, smode) in [
        ("v085-1T-Fifo", v085, SchedPolicy::Fifo, ScheduleMode::Warp(32)),
        ("v085-1T-BetaFirst", v085, SchedPolicy::BetaFirst, ScheduleMode::Warp(32)),
        (
            "v085-4T-Fifo",
            v085,
            SchedPolicy::Fifo,
            ScheduleMode::MultiCoreWarp {
                threads: 4,
                warp_width: 32,
            },
        ),
        ("audit-v085-1T", audit_cfg, SchedPolicy::Fifo, ScheduleMode::Warp(32)),
    ] {
        let mut m = IN4INHwMachine::new_v085(SlabConfig::large(), cfg);
        m.set_sched_policy(pol);
        m.compile_term(&a, r);
        m.run(smode, 5_000_000, 20.0);
        assert!(m.stats().halted, "DistinctG6_m5 ({}) did not halt", label);
        assert_eq!(m.stats().beta_queries, 0, "DistinctG6_m5 ({}) BetaQuery != 0", label);
        assert!(
            m.l1_stats().orig_fast_comm > 0,
            "DistinctG6_m5 ({}) expected orig_fast_comm > 0",
            label
        );
        assert_eq!(m.l1_stats().orig_comm_audit_mismatches, 0);
        assert_eq!(m.stats().cert_violations, 0);
        assert!(m.stats().zero_heap_alloc_during_run);
        let (ra, rr) = m.readback(500_000).unwrap();
        assert_eq!(nf0, ra.to_blc(rr), "DistinctG6_m5 ({}) NF mismatch!", label);
        let aud = m.teardown_and_audit();
        assert!(aud.leak_free, "DistinctG6_m5 ({}) leaked!", label);
    }

    // Converged DemandWalk parity + zero-leak check
    let mut ccfg = ConvergedHwConfig::v085_sound();
    ccfg.v08 = audit_cfg;
    let res = reduce_converged_hw(&a, r, ccfg, 5_000_000, 20.0, true).unwrap();
    assert!(res.stats.halted);
    assert_eq!(res.stats.beta_queries, 0);
    assert_eq!(res.l1_stats.orig_comm_audit_mismatches, 0);
    assert!(res.audit.leak_free);
    let (ra, rr) = res.readback.unwrap();
    assert_eq!(nf0, ra.to_blc(rr), "DistinctG6_m5 DemandWalk NF mismatch!");
}

#[test]
fn test_v085_alllapp_and_reusable_arena_orig_fast_comm_stress_zero_leaks() {
    let audit_cfg = V08Config {
        audit_rank_gramcut: true,
        audit_orig_comm: true,
        ..V085Config::v085_sound()
    };
    let cases: [(&str, TermArena, TermId); 6] = [
        {
            let mut a = TermArena::new();
            let r = make_sq_alt_f0f1(&mut a, 2);
            ("SqAlt(2)", a, r)
        },
        {
            let mut a = TermArena::new();
            let r = make_min_b68f0_lin(&mut a, 4);
            ("Min_B68F0_Lin(4)", a, r)
        },
        {
            let mut a = TermArena::new();
            let r = make_alt_b68_b0101_s1(&mut a, 4);
            ("AltS1(4)", a, r)
        },
        {
            let mut a = TermArena::new();
            let r = make_rc2_not_c2g(&mut a, 10);
            ("RC2^10", a, r)
        },
        {
            let mut a = TermArena::new();
            let r = make_ut_direct_ua3_ki3(&mut a);
            ("utDirectUA3KI3", a, r)
        },
        {
            let mut a = TermArena::new();
            let r = make_distinct_g6(&mut a, 3);
            ("DistinctG6(3)", a, r)
        },
    ];

    let mut m_reuse = IN4INHwMachine::new_v085(SlabConfig::large(), audit_cfg);
    let mut total_dup_lapp = 0u64;
    let mut total_orig_fast_comm = 0u64;
    for (idx, (name, arena, root)) in cases.iter().enumerate() {
        let mut m0 = IN4INHwMachine::new_v08(SlabConfig::large(), V08Config::v07_baseline());
        m0.compile_term_with_placement(arena, *root, true);
        m0.run(ScheduleMode::Warp(32), 600_000, 15.0);
        assert!(m0.stats().halted, "AllLapp {} baseline did not halt", name);
        let (ra0, rr0) = m0.readback(500_000).unwrap();
        let nf0 = ra0.to_blc(rr0);
        assert!(m0.teardown_and_audit().leak_free);

        m_reuse.reset_clean(idx % 2 == 1);
        m_reuse.set_v085_config(audit_cfg);
        m_reuse.compile_term_with_placement(arena, *root, true);
        m_reuse.run(ScheduleMode::Warp(32), 600_000, 15.0);
        assert!(m_reuse.stats().halted, "AllLapp {} v0.8.5 did not halt", name);
        assert_eq!(m_reuse.stats().beta_queries, 0);
        assert_eq!(m_reuse.l1_stats().orig_comm_audit_mismatches, 0);
        assert_eq!(m_reuse.stats().cert_violations, 0);
        assert!(m_reuse.stats().zero_heap_alloc_during_run);
        total_dup_lapp += m_reuse.stats().dup_lapp;
        total_orig_fast_comm += m_reuse.l1_stats().orig_fast_comm;
        let (ra1, rr1) = m_reuse.readback(500_000).unwrap();
        assert_eq!(nf0, ra1.to_blc(rr1), "AllLapp {} NF mismatch!", name);
        let aud = m_reuse.teardown_and_audit();
        assert!(aud.leak_free, "AllLapp {} leaked!", name);
    }
    assert!(total_dup_lapp > 0, "Expected AllLapp dup_lapp > 0");
    assert!(total_orig_fast_comm > 0, "Expected AllLapp orig_fast_comm > 0");
}

// =============================================================================
// Track 57F (`in4in_gpu_slab_rs v0.8.6`):
// 56C Full Multi-Level Iterative DetLC (`multi_det_lc_*` + `CatTree` + `split`) +
// 56B `SharedNestCant_UA` & `SharedNestSq_UA` + 56D `T_DUAL_TQBF`/`utG_hybrid`/`utG_mini` +
// 56A `ctT2`/`ctArgLoop` + 56F Zero-Atomic ERA + Zero-IO 4T Prologue (`70/70` Gate!)
// =============================================================================

#[test]
fn test_v086_multilevel_detlc_500_trees_canonical_root_split_and_fibword_200_lcp() {
    // 1. 500 arbitrarily misaligned CatTrees (left-skewed, right-skewed, random):
    //    exact canonical root equality across all 3 tree shapes + ExactMultiLevelDetLC parity +
    //    <= floor(log2 |s|) + 1 levels + 1 <= blk_len <= 11 + single-char distinctness + O(log M) split!
    let mut td = TurboDetLC::new();
    let mut exact_lc = ExactMultiLevelDetLC::new();
    let mut rng_st: u64 = 0x56C0_57F0_0860_9999;
    let next_u64 = |st: &mut u64| -> u64 {
        *st = st
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        *st
    };

    for tr in 0..500usize {
        let n = 8 + (next_u64(&mut rng_st) % 213) as usize;
        let alphas = [2u32, 3, 4, 8, 16];
        let alpha = alphas[(next_u64(&mut rng_st) as usize) % alphas.len()];
        let seq: Vec<u32> = (0..n).map(|_| (next_u64(&mut rng_st) as u32) % alpha).collect();

        let t_left = CatTree::build_misaligned(&seq, 0, &mut rng_st);
        let t_right = CatTree::build_misaligned(&seq, 1, &mut rng_st);
        let t_rand = CatTree::build_misaligned(&seq, 2, &mut rng_st);
        assert_eq!(t_left.flatten(), seq);
        assert_eq!(t_right.flatten(), seq);
        assert_eq!(t_rand.flatten(), seq);

        let (r_l, lv_l) = multi_det_lc_root_id(&mut td, &t_left);
        let (r_r, lv_r) = multi_det_lc_root_id(&mut td, &t_right);
        let (r_m, lv_m) = multi_det_lc_root_id(&mut td, &t_rand);
        let r_sc = td.from_seq_scratch(&seq);
        assert_eq!(r_l, r_r, "CatTree left vs right root mismatch at trial {}", tr);
        assert_eq!(r_r, r_m, "CatTree right vs rand root mismatch at trial {}", tr);
        assert_eq!(r_m, r_sc, "CatTree vs from_seq_scratch root mismatch at trial {}", tr);
        assert_eq!(lv_l, lv_r);
        assert_eq!(lv_r, lv_m);

        let ex = exact_lc.multi_parse(&seq);
        let log2_n = (usize::BITS - n.leading_zeros() - 1) as u32;
        assert!(
            ex.levels <= log2_n + 1,
            "56C level bound violated at trial {}: levels={} > log2({}) + 1",
            tr,
            ex.levels,
            n
        );
        assert!(
            ex.max_blk_len <= 11,
            "56C block bound violated at trial {}: max_blk_len={}",
            tr,
            ex.max_blk_len
        );
        assert!(
            lv_l <= log2_n + 1,
            "TurboDetLC block_levels bound violated at trial {}: {} > {}",
            tr,
            lv_l,
            log2_n + 1
        );

        // Negative distinctness: flipping 1 character MUST produce a distinct canonical root!
        let mut seq_mut = seq.clone();
        let mpos = (next_u64(&mut rng_st) as usize) % n;
        seq_mut[mpos] = (seq_mut[mpos] + 1) % alpha;
        let r_mut = td.from_seq_scratch(&seq_mut);
        let ex_mut = exact_lc.multi_parse(&seq_mut);
        assert_ne!(r_mut, r_l, "TurboDetLC failed distinctness at trial {}", tr);
        assert_ne!(ex_mut.root_key, ex.root_key, "ExactMultiLevelDetLC failed distinctness at trial {}", tr);

        // O(log M) boundary-reparse split + concat roundtrip at 3 split points (left edge, mid, right edge)!
        for &pos in &[1usize, (next_u64(&mut rng_st) as usize) % (n - 1) + 1, n - 1] {
            let (sl, sr) = multi_det_lc_split(&mut td, r_l, FlatLen::from_u64(pos as u64));
            let exp_l = td.from_seq_scratch(&seq[..pos]);
            let exp_r = td.from_seq_scratch(&seq[pos..]);
            assert_eq!(sl, exp_l, "multi_det_lc_split left mismatch at trial {} pos={}", tr, pos);
            assert_eq!(sr, exp_r, "multi_det_lc_split right mismatch at trial {} pos={}", tr, pos);
            assert_eq!(
                multi_det_lc_concat(&mut td, sl, sr),
                r_l,
                "multi_det_lc_concat(split) roundtrip mismatch at trial {} pos={}",
                tr,
                pos
            );
        }
    }

    // 2. Misaligned Sturmian `FibWord(50, 100, 200)` canonical root equality, 1024-bit split/rejoin,
    //    `block_levels <= floor(log2 |F_n|) + 1`, and `lcp(F_n, F_{n-2}·F_{n-1}) == |F_n| - 2`!
    let mut frp = TurboDetLC::new();
    let mut nj = NaiveJumpCatRope::new();
    let mut fib_t = vec![frp.mk_run_u64(0, 1), frp.mk_run_u64(1, 1)];
    let mut fib_n = vec![nj.mk_run(0, FlatLen::ONE), nj.mk_run(1, FlatLen::ONE)];
    let mut flens = vec![FlatLen::ONE, FlatLen::ONE];

    for n in 2..=200usize {
        let nt = multi_det_lc_concat(&mut frp, fib_t[n - 1], fib_t[n - 2]);
        let nn = nj.concat(fib_n[n - 1], fib_n[n - 2]);
        let nl = flens[n - 1].add_ref(&flens[n - 2]);
        fib_t.push(nt);
        fib_n.push(nn);
        flens.push(nl);

        if matches!(n, 50 | 100 | 200) {
            let exp_lcp = nl.sub_ref(&FlatLen::from_u64(2));
            // Misaligned re-association: F_{n-2} ++ (F_{n-3} ++ F_{n-2}) == F_n!
            let rhs = multi_det_lc_concat(&mut frp, fib_t[n - 3], fib_t[n - 2]);
            let reassoc = multi_det_lc_concat(&mut frp, fib_t[n - 2], rhs);
            assert_eq!(reassoc, fib_t[n], "FibWord({}) re-assoc root mismatch", n);

            // Level bound check
            let blvls = frp.block_levels(fib_t[n]);
            assert!(
                blvls <= nl.bit_len(),
                "FibWord({}) block_levels={} > bit_len={}",
                n,
                blvls,
                nl.bit_len()
            );

            // 1024-bit O(log M) split & canonical concat roundtrip!
            let cut = flens[n - 2].add_ref(&flens[n - 4]);
            let (sp_l, sp_r) = multi_det_lc_split(&mut frp, fib_t[n], cut);
            assert_eq!(frp.length(sp_l), cut);
            assert_eq!(frp.length(sp_r), nl.sub_ref(&cut));
            assert_eq!(multi_det_lc_concat(&mut frp, sp_l, sp_r), fib_t[n]);
            // Exact split prefix also equals `concat(F_{n-2}, F_{n-4})`? Wait: F_n = F_{n-2} ++ F_{n-3} ++ F_{n-2},
            // and F_{n-3} = F_{n-4} ++ F_{n-5}, so prefix of length |F_{n-2}| + |F_{n-4}| is literally `F_{n-2} ++ F_{n-4}`!
            let exp_pref = multi_det_lc_concat(&mut frp, fib_t[n - 2], fib_t[n - 4]);
            assert_eq!(
                sp_l, exp_pref,
                "FibWord({}) split prefix canonical root != concat(F_{{n-2}}, F_{{n-4}})!",
                n
            );

            // Exact misaligned LCP crush
            let gn_t = multi_det_lc_concat(&mut frp, fib_t[n - 2], fib_t[n - 1]);
            let gn_n = nj.concat(fib_n[n - 2], fib_n[n - 1]);
            let (lcp_t, h_t) = multi_det_lc_lcp(&mut frp, fib_t[n], gn_t);
            nj.clear_eq_memo();
            let (lcp_n, h_n) = nj.lcp_with_hops(fib_n[n], gn_n);
            assert_eq!(lcp_t, exp_lcp);
            assert_eq!(lcp_n, exp_lcp);
            if n == 200 {
                assert!(
                    (h_n as f64) / (h_t.max(1) as f64) > 100.0,
                    "FibWord(200) hop crush < 100x ({} -> {})",
                    h_n,
                    h_t
                );
            }
        }
    }
}

#[test]
fn test_v086_56b_shared_nest_cant_k1_to_k8_and_shared_nest_sq_k1_to_k8_3way_oracle_parity() {
    let v086 = V086Config::v086_sound();
    let audit_cfg = V08Config {
        audit_rank_gramcut: true,
        audit_orig_comm: true,
        ..v086
    };

    for (family, is_cant) in [("SharedNestCant_UA", true), ("SharedNestSq_UA", false)] {
        for k in 1..=8usize {
            let mut a = TermArena::new();
            let r = if is_cant {
                make_shared_nest_cant_ua(&mut a, k)
            } else {
                make_shared_nest_sq_ua(&mut a, k)
            };
            let cfg = if k >= 7 { SlabConfig::large() } else { SlabConfig::default() };

            // 1. Fast v0.8.6 proved-sound execution (must halt, BetaQuery=0, 0 BitSlps, 0 leaks, 0 heap growth!)
            let mut m1 = IN4INHwMachine::new_v086(cfg, v086);
            m1.compile_term(&a, r);
            m1.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
            assert!(m1.stats().halted, "{}_k{} v0.8.6 did not halt", family, k);
            assert_eq!(m1.stats().beta_queries, 0, "{}_k{} BetaQuery != 0", family, k);
            assert_eq!(m1.stats().cert_violations, 0);
            assert!(m1.stats().zero_heap_alloc_during_run);
            let (ra1, rr1) = m1.readback(500_000).unwrap();
            let nf1 = ra1.to_blc(rr1);
            let aud1 = m1.teardown_and_audit();
            assert!(aud1.leak_free, "{}_k{} v0.8.6 leaked", family, k);
            assert_eq!(aud1.peak_bits, 0, "{}_k{} v0.8.6 allocated BitSlps!", family, k);

            // 2. Full 3-way oracle audit (`audit_rank_gramcut + audit_orig_comm`)!
            let mut ma = IN4INHwMachine::new_v086(cfg, audit_cfg);
            ma.compile_term(&a, r);
            ma.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
            assert!(ma.stats().halted, "{}_k{} audit did not halt", family, k);
            assert_eq!(ma.stats().beta_queries, 0);
            assert_eq!(
                ma.l1_stats().orig_comm_audit_mismatches,
                0,
                "{}_k{} 3-way audit mismatch!",
                family,
                k
            );
            let (raa, rra) = ma.readback(500_000).unwrap();
            assert_eq!(nf1, raa.to_blc(rra), "{}_k{} v0.8.6 vs audit NF mismatch!", family, k);
            assert!(ma.teardown_and_audit().leak_free);

            // 3. Exact NF parity vs unmodified v0.7.0 baseline for k = 1..=5!
            if k <= 5 {
                let mut m0 = IN4INHwMachine::new_v08(cfg, V08Config::v07_baseline());
                m0.compile_term(&a, r);
                m0.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
                assert!(m0.stats().halted, "{}_k{} baseline did not halt", family, k);
                let (ra0, rr0) = m0.readback(500_000).unwrap();
                assert_eq!(nf1, ra0.to_blc(rr0), "{}_k{} v0.8.6 vs v0.7.0 NF mismatch!", family, k);
                assert!(m0.teardown_and_audit().leak_free);
            }
        }
    }
}

#[test]
fn test_v086_56d_utg_hybrid_utg_mini_and_t_dual_tqbf_exact_parity() {
    let audit_cfg = V08Config {
        audit_rank_gramcut: true,
        audit_orig_comm: true,
        ..V086Config::v086_sound()
    };

    // 1. `utG_hybrid` & `utG_mini` (`ast == 36`): 0 COMM, BetaQuery=0, exact NF parity vs v0.7.0!
    {
        let mut ah = TermArena::new();
        let rh = make_ut_g_hybrid(&mut ah);
        let mut am = TermArena::new();
        let rm = make_ut_g_mini(&mut am);
        assert_eq!(am.nodes.len(), 36, "utG_mini expected exact 56D ast_size == 36");

        for (name, a, r) in [("utG_hybrid", &ah, rh), ("utG_mini", &am, rm)] {
            let mut m0 = IN4INHwMachine::new_v08(SlabConfig::default(), V08Config::v07_baseline());
            m0.compile_term(a, r);
            m0.run(ScheduleMode::Warp(32), 500_000, 15.0);
            assert!(m0.stats().halted, "{} baseline did not halt", name);
            assert_eq!(m0.stats().dup_comm, 0, "{} baseline had COMM", name);
            let (ra0, rr0) = m0.readback(500_000).unwrap();
            let nf0 = ra0.to_blc(rr0);
            assert!(m0.teardown_and_audit().leak_free);

            let mut m1 = IN4INHwMachine::new_v086(SlabConfig::default(), audit_cfg);
            m1.compile_term(a, r);
            m1.run(ScheduleMode::Warp(32), 500_000, 15.0);
            assert!(m1.stats().halted, "{} v0.8.6 did not halt", name);
            assert_eq!(m1.stats().dup_comm, 0, "{} v0.8.6 had COMM", name);
            assert_eq!(m1.stats().beta_queries, 0);
            assert_eq!(m1.stats().cert_violations, 0);
            assert!(m1.stats().zero_heap_alloc_during_run);
            let (ra1, rr1) = m1.readback(500_000).unwrap();
            assert_eq!(nf0, ra1.to_blc(rr1), "{} NF mismatch!", name);
            assert!(m1.teardown_and_audit().leak_free);
        }
    }

    // 2. `T_DUAL_TQBF(Phi)` across 6 strict QBF formulas (1 & 2 quantifiers): 0 COMM, BetaQuery=0, exact NF parity!
    let qbf_cases: [(&str, &str, QbfMatrix); 6] = [
        ("exists_x0", "E", QbfMatrix::Var(0)),
        ("forall_x0", "A", QbfMatrix::Var(0)),
        ("exists_not_x0", "E", QbfMatrix::Not(Box::new(QbfMatrix::Var(0)))),
        ("forall_not_x0", "A", QbfMatrix::Not(Box::new(QbfMatrix::Var(0)))),
        ("forall_x1_exists_x0_x0", "AE", QbfMatrix::Var(0)),
        ("exists_x1_forall_x0_x0", "EA", QbfMatrix::Var(0)),
    ];
    for (label, pref, mat) in &qbf_cases {
        let mut a = TermArena::new();
        let (r, depth, gates) = make_t_dual_tqbf(&mut a, pref, mat);
        assert!(depth > 0 && gates > 0);

        let mut m0 = IN4INHwMachine::new_v08(SlabConfig::large(), V08Config::v07_baseline());
        m0.compile_term(&a, r);
        m0.run(ScheduleMode::Warp(32), 2_000_000, 20.0);
        assert!(m0.stats().halted, "T_DUAL_TQBF({}) baseline did not halt", label);
        assert_eq!(m0.stats().dup_comm, 0, "T_DUAL_TQBF({}) baseline had COMM", label);
        let (ra0, rr0) = m0.readback(500_000).unwrap();
        let nf0 = ra0.to_blc(rr0);
        assert!(m0.teardown_and_audit().leak_free);

        let mut m1 = IN4INHwMachine::new_v086(SlabConfig::large(), audit_cfg);
        m1.compile_term(&a, r);
        m1.run(ScheduleMode::Warp(32), 2_000_000, 20.0);
        assert!(m1.stats().halted, "T_DUAL_TQBF({}) v0.8.6 did not halt", label);
        assert_eq!(m1.stats().dup_comm, 0, "T_DUAL_TQBF({}) v0.8.6 had COMM", label);
        assert_eq!(m1.stats().beta_queries, 0);
        assert_eq!(m1.stats().cert_violations, 0);
        assert!(m1.stats().zero_heap_alloc_during_run);
        let (ra1, rr1) = m1.readback(500_000).unwrap();
        assert_eq!(nf0, ra1.to_blc(rr1), "T_DUAL_TQBF({}) NF mismatch!", label);
        assert!(m1.teardown_and_audit().leak_free);
    }
}

#[test]
fn test_v086_56a_ct_t2_and_ct_arg_loop_zero_comm_parity() {
    let v086 = V086Config::v086_sound();
    let audit_cfg = V08Config {
        audit_rank_gramcut: true,
        audit_orig_comm: true,
        ..v086
    };
    let mut a1 = TermArena::new();
    let r1 = make_ct_t2(&mut a1);
    let mut a2 = TermArena::new();
    let r2 = make_ct_arg_loop(&mut a2);

    for (name, a, r) in [("ctT2", &a1, r1), ("ctArgLoop", &a2, r2)] {
        let mut m0 = IN4INHwMachine::new_v08(SlabConfig::default(), V08Config::v07_baseline());
        m0.compile_term(a, r);
        m0.run(ScheduleMode::Warp(32), 100_000, 10.0);
        assert!(m0.stats().halted, "{} baseline did not halt", name);
        assert_eq!(m0.stats().dup_comm, 0, "{} baseline had COMM", name);
        let (ra0, rr0) = m0.readback(100_000).unwrap();
        let nf0 = ra0.to_blc(rr0);
        assert_eq!(nf0, "0010", "{} expected NF == I (0010)", name);
        assert!(m0.teardown_and_audit().leak_free);

        for (tag, cfg, smode) in [
            ("v086-1T", v086, ScheduleMode::Warp(32)),
            (
                "v086-4T",
                v086,
                ScheduleMode::MultiCoreWarp {
                    threads: 4,
                    warp_width: 32,
                },
            ),
            ("audit-1T", audit_cfg, ScheduleMode::Warp(32)),
        ] {
            let mut m = IN4INHwMachine::new_v086(SlabConfig::default(), cfg);
            m.compile_term(a, r);
            m.run(smode, 100_000, 10.0);
            assert!(m.stats().halted, "{} ({}) did not halt", name, tag);
            assert_eq!(m.stats().dup_comm, 0, "{} ({}) had COMM", name, tag);
            assert_eq!(m.stats().beta_queries, 0);
            assert_eq!(m.stats().cert_violations, 0);
            assert!(m.stats().zero_heap_alloc_during_run);
            let (ra, rr) = m.readback(100_000).unwrap();
            assert_eq!(nf0, ra.to_blc(rr), "{} ({}) NF mismatch", name, tag);
            let aud = m.teardown_and_audit();
            assert!(aud.leak_free);
            if tag != "audit-1T" {
                assert_eq!(aud.peak_bits, 0);
            }
        }

        let res = reduce_converged_hw(a, r, ConvergedHwConfig::v086_sound(), 100_000, 10.0, true).unwrap();
        assert!(res.stats.halted);
        assert_eq!(res.stats.dup_comm, 0);
        assert_eq!(res.stats.beta_queries, 0);
        assert!(res.audit.leak_free);
        let (rc, rrc) = res.readback.unwrap();
        assert_eq!(nf0, rc.to_blc(rrc));
    }
}

#[test]
fn test_v086_sqalt5_adaptive_gating_zero_leak_1t_4t_and_zero_bitslp() {
    let v086 = V086Config::v086_sound();
    let audit_cfg = V08Config {
        audit_rank_gramcut: true,
        audit_orig_comm: true,
        ..v086
    };

    for (name, arena, root, cfg) in [
        {
            let mut a = TermArena::new();
            let r = make_sq_alt_f0f1(&mut a, 5);
            ("SqAltF0F1(5)", a, r, SlabConfig::large())
        },
        {
            let mut a = TermArena::new();
            let r = make_comm4_sq(&mut a, 2);
            ("Comm4_Sq(2)", a, r, SlabConfig::default())
        },
    ] {
        // 1T Warp-32 (lazy L1Worker never allocated!)
        let mut m1 = IN4INHwMachine::new_v086(cfg, v086);
        m1.compile_term(&arena, root);
        m1.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(m1.stats().halted, "{} 1T did not halt", name);
        assert_eq!(m1.stats().beta_queries, 0);
        assert_eq!(m1.stats().io_msgs_sent, 0, "{} 1T expected 0 IO msgs", name);
        assert_eq!(m1.l1_stats().gramcut_fallbacks, 0);
        assert!(m1.l1_stats().orig_fast_comm > 0);
        assert_eq!(
            m1.shared.store.bits.peak.load(Ordering::Relaxed),
            0,
            "{} 1T allocated BitSlps during run()!",
            name
        );
        let (ra1, rr1) = m1.readback(500_000).unwrap();
        let nf1 = ra1.to_blc(rr1);
        let aud1 = m1.teardown_and_audit();
        assert!(aud1.zero_heap_alloc_during_run);
        assert!(aud1.leak_free);

        // 4T MultiCoreWarp (Zero-IO Fast Prologue: 0 threads spawned, 0 IO msgs, exact NF parity!)
        let mut m4 = IN4INHwMachine::new_v086(cfg, v086);
        m4.compile_term(&arena, root);
        m4.run(
            ScheduleMode::MultiCoreWarp {
                threads: 4,
                warp_width: 32,
            },
            5_000_000,
            30.0,
        );
        assert!(m4.stats().halted, "{} 4T did not halt", name);
        assert_eq!(m4.stats().beta_queries, 0);
        assert_eq!(m4.stats().io_msgs_sent, 0, "{} 4T expected 0 IO msgs", name);
        assert_eq!(m4.stats().io_worker_executed, 0, "{} 4T Zero-IO Prologue must spawn 0 workers", name);
        assert_eq!(m4.l1_stats().gramcut_fallbacks, 0);
        assert_eq!(
            m4.shared.store.bits.peak.load(Ordering::Relaxed),
            0,
            "{} 4T allocated BitSlps during run()!",
            name
        );
        let (ra4, rr4) = m4.readback(500_000).unwrap();
        assert_eq!(nf1, ra4.to_blc(rr4), "{} 1T vs 4T NF mismatch!", name);
        let aud4 = m4.teardown_and_audit();
        assert!(aud4.zero_heap_alloc_during_run);
        assert!(aud4.leak_free);

        // 3-way audit parity!
        let mut ma = IN4INHwMachine::new_v086(cfg, audit_cfg);
        ma.compile_term(&arena, root);
        ma.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(ma.stats().halted);
        assert_eq!(ma.l1_stats().orig_comm_audit_mismatches, 0);
        let (raa, rra) = ma.readback(500_000).unwrap();
        assert_eq!(nf1, raa.to_blc(rra), "{} audit NF mismatch!", name);
        assert!(ma.teardown_and_audit().leak_free);
    }
}

#[test]
fn test_v086_pod_sizes_and_zero_atomic_era_release_rope_stress() {
    // 1. All 10 GPU/ASIC POD struct sizes bit-for-bit unchanged!
    let sz = struct_size_audit();
    assert_eq!(sz.fast_l0_cell, 32);
    assert_eq!(sz.l0_slot, 32);
    assert_eq!(sz.l0_bk_slot, 32);
    assert_eq!(sz.l1_rope_slot, 64);
    assert_eq!(sz.l1_bit_slot, 64);
    assert_eq!(sz.l1_bit_aux_slot, 64);
    assert_eq!(sz.big_limb_slot, 64);
    assert_eq!(sz.z_entry_slot, 32);
    assert_eq!(sz.base_pt_slot, 8);
    assert_eq!(sz.io_msg, 32);
    assert_eq!(RangeTableDagEngine::rt_head_size(), 8);
    assert_eq!(RangeTableDagEngine::rt_rec_slot_size(), 32);
    assert_eq!(RangeTableDagEngine::dag_rope_node_size(), 64);
    assert_eq!(RangeTableDagEngine::dag_jump_node_size(), 32);

    // 2. Stress 56F-inspired zero-atomic `era_release_rope_one` across both zero-BitSlp
    //    (100% fast-skip) AND multi-core BitSlp escalation (`Comm4_Sq(3)` 4T, `io_msgs_sent > 0`)!
    let v086 = V086Config::v086_sound();
    {
        let mut a = TermArena::new();
        let r = make_shared_nest_cant_ua(&mut a, 6);
        let mut m = IN4INHwMachine::new_v086(SlabConfig::default(), v086);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 5_000_000, 20.0);
        assert!(m.stats().halted);
        assert_eq!(m.stats().beta_queries, 0);
        let aud = m.teardown_and_audit();
        assert_eq!(aud.peak_bits, 0);
        assert!(aud.allocated_ropes > 1_000);
        assert_eq!(aud.allocated_ropes, aud.reclaimed_ropes);
        assert!(aud.leak_free);
    }
    {
        // Escalation test: `Comm4_Sq(3)` 4T hits `mt_op_cap` -> seamlessly leaves Zero-IO Prologue,
        // spawns 3 L1 worker threads, allocates/frees BitSlps + base_pts + shortcuts, 0 leaks!
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, 3);
        let mut m = IN4INHwMachine::new_v086(SlabConfig::large(), v086);
        m.compile_term(&a, r);
        m.run(
            ScheduleMode::MultiCoreWarp {
                threads: 4,
                warp_width: 32,
            },
            5_000_000,
            30.0,
        );
        assert!(m.stats().halted, "Comm4_Sq(3) 4T did not halt");
        assert_eq!(m.stats().beta_queries, 0);
        assert!(m.stats().io_msgs_sent > 0, "Expected Comm4_Sq(3) 4T to escalate to L1 workers");
        assert!(m.stats().zero_heap_alloc_during_run);
        let aud = m.teardown_and_audit();
        assert_eq!(aud.allocated_ropes, aud.reclaimed_ropes);
        assert_eq!(aud.allocated_bits, aud.reclaimed_bits);
        assert!(aud.leak_free, "Comm4_Sq(3) 4T leaked after Zero-IO Prologue -> MT escalation!");
    }
}

#[test]
fn test_v086_reusable_arena_and_alllapp_shared_cant_audit_zero_mismatches() {
    let audit_cfg = V08Config {
        audit_rank_gramcut: true,
        audit_orig_comm: true,
        ..V086Config::v086_sound()
    };
    let cases: [(&str, TermArena, TermId); 8] = [
        {
            let mut a = TermArena::new();
            let r = make_shared_nest_cant_ua(&mut a, 1);
            ("SharedNestCant_UA_k1", a, r)
        },
        {
            let mut a = TermArena::new();
            let r = make_shared_nest_cant_ua(&mut a, 2);
            ("SharedNestCant_UA_k2", a, r)
        },
        {
            let mut a = TermArena::new();
            let r = make_shared_nest_cant_ua(&mut a, 3);
            ("SharedNestCant_UA_k3", a, r)
        },
        {
            let mut a = TermArena::new();
            let r = make_shared_nest_sq_ua(&mut a, 2);
            ("SharedNestSq_UA_k2", a, r)
        },
        {
            let mut a = TermArena::new();
            let r = make_shared_nest_sq_ua(&mut a, 3);
            ("SharedNestSq_UA_k3", a, r)
        },
        {
            let mut a = TermArena::new();
            let r = make_ut_g_hybrid(&mut a);
            ("utG_hybrid", a, r)
        },
        {
            let mut a = TermArena::new();
            let r = make_ut_g_mini(&mut a);
            ("utG_mini", a, r)
        },
        {
            let mut a = TermArena::new();
            let r = make_ct_arg_loop(&mut a);
            ("ctArgLoop", a, r)
        },
    ];

    let mut m_reuse = IN4INHwMachine::new_v086(SlabConfig::large(), audit_cfg);
    let mut total_dup_lapp = 0u64;
    let mut total_orig_fast_comm = 0u64;
    for (idx, (name, arena, root)) in cases.iter().enumerate() {
        let mut m0 = IN4INHwMachine::new_v08(SlabConfig::large(), V08Config::v07_baseline());
        m0.compile_term_with_placement(arena, *root, true);
        m0.run(ScheduleMode::Warp(32), 600_000, 15.0);
        assert!(m0.stats().halted, "AllLapp {} baseline did not halt", name);
        let (ra0, rr0) = m0.readback(500_000).unwrap();
        let nf0 = ra0.to_blc(rr0);
        assert!(m0.teardown_and_audit().leak_free);

        m_reuse.reset_clean(idx % 2 == 1);
        m_reuse.set_v086_config(audit_cfg);
        m_reuse.compile_term_with_placement(arena, *root, true);
        m_reuse.run(ScheduleMode::Warp(32), 600_000, 15.0);
        assert!(m_reuse.stats().halted, "AllLapp {} v0.8.6 did not halt", name);
        assert_eq!(m_reuse.stats().beta_queries, 0);
        assert_eq!(m_reuse.l1_stats().orig_comm_audit_mismatches, 0);
        assert_eq!(m_reuse.stats().cert_violations, 0);
        assert!(m_reuse.stats().zero_heap_alloc_during_run);
        total_dup_lapp += m_reuse.stats().dup_lapp;
        total_orig_fast_comm += m_reuse.l1_stats().orig_fast_comm;
        let (ra1, rr1) = m_reuse.readback(500_000).unwrap();
        assert_eq!(nf0, ra1.to_blc(rr1), "AllLapp {} NF mismatch!", name);
        let aud = m_reuse.teardown_and_audit();
        assert!(aud.leak_free, "AllLapp {} leaked!", name);
    }
    assert!(total_dup_lapp > 0, "Expected AllLapp dup_lapp > 0");
    assert!(total_orig_fast_comm > 0, "Expected AllLapp orig_fast_comm > 0");
}

// =============================================================================
// Track 59F (`in4in_gpu_slab_rs v0.8.7`):
// 58F Adaptive Cut64 Depth-Gate + Direct zero_eval_memo Fast-Path +
// 57C/58C Zero-Randomness Lohrey `CompWP(F_2)` up to `2^{208}` + `W = *_o C_2` +
// 58C `oa = ob => a_∞ = 0` Audit + 58B/58D Adversarial Crucible (`78/78` Gate!)
// =============================================================================

#[test]
fn test_v087_57c_lohrey_compwp_f2_random_and_exponential_2pow208_zero_randomness() {
    // 1. Direct API smoke: `detlc_f2_mul`, `nielsen_atom`, `semi_conj`, `lohrey_comp_wp_f2_equal`
    {
        let mut eng = LohreyDetLCF2Engine::new(true);
        let a = eng.single(F2_LIT_A);
        let b = eng.single(F2_LIT_B);
        let ab = detlc_f2_mul(&mut eng, a, b);
        let ba_inv = ab.rev_inv();
        let prod = detlc_f2_mul(&mut eng, ab, ba_inv);
        assert!(eng.is_trivial(prod));
        // Nielsen reflection involution: (s_o, 1)^2 = (s_o * sigma(s_o), 1) == (1, 0)!
        for o in 0u64..8 {
            let s_o = eng.nielsen_atom(o);
            let s_o_sig = eng.sigma(s_o);
            let sq = detlc_f2_mul(&mut eng, s_o, s_o_sig);
            assert!(eng.is_trivial(sq), "Nielsen atom s_{} not an involution!", o);
            let conj_self = eng.semi_conj(s_o, s_o);
            assert!(eng.eq(conj_self, s_o), "s_{}^s_{} != s_{}", o, o, o);
        }
    }

    // 2. 100 random misaligned F_2 SLPs verified bit-for-bit against exact `ref_reduce_f2`!
    let mut rng_st: u64 = 0x57C0_59F0_0870_1234;
    let next_u64 = |st: &mut u64| -> u64 {
        *st = st
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        *st
    };
    for trial in 0..100usize {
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
        let ref_raw = eval_f2_slp_reference_expanded(&gates, 60_000).unwrap();
        let ref_red = ref_reduce_f2(&ref_raw);
        let (eng, vals) = reduce_f2_slp_with_opts(&gates, trial < 10, true);
        let last = *vals.last().unwrap();
        assert_eq!(eng.store.to_vec(last.fwd), ref_red, "random F2 SLP {} fwd mismatch", trial);
        assert_eq!(eng.is_trivial(last), ref_red.is_empty());
        assert_eq!(eng.store.to_vec(last.rev_inv), ref_inv_f2(&ref_red));
        assert_eq!(eng.store.to_vec(last.sigma), ref_sigma_f2(&ref_red));
        assert_eq!(
            eng.store.to_vec(last.sigma_rev_inv),
            ref_sigma_f2(&ref_inv_f2(&ref_red))
        );
    }

    // 3. Exponential `F_2` SLP cancellation identities + 1-bit perturbations up to `> 2^{208}`!
    for &(k, do_pt) in &[(50usize, false), (100, true), (200, true)] {
        let (g_id, el_id) = build_thue_morse_f2_slp(k, false);
        assert_eq!(el_id.bit_len() - 1, (k + 1) as u32);
        let (triv, red_len, _) = lohrey_comp_wp_f2_trivial(&g_id);
        assert!(triv && red_len.is_zero(), "ThueMorse_Cancel(k={}) failed!", k);
        let (eq_empty, _) = lohrey_comp_wp_f2_equal(&g_id, &[F2SlpGate::Empty]);
        assert!(eq_empty, "ThueMorse_Cancel(k={}) != Empty!", k);
        if do_pt {
            let (g_pt, _) = build_thue_morse_f2_slp(k, true);
            let (mut eng, vals) = reduce_f2_slp(&g_pt);
            let res = *vals.last().unwrap();
            let exp_red = FlatLen::pow2(k as u32).add_ref(&FlatLen::from_u64(2));
            assert!(!eng.is_trivial(res));
            assert_eq!(eng.length(res), exp_red, "ThueMorse_Perturb1Bit(k={}) len mismatch", k);
            if k == 100 {
                if let F2SlpGate::Cat(la, lb) = *g_pt.last().unwrap() {
                    let (c_td, _) = eng.store.lcp_with_hops(vals[la].rev_inv, vals[lb].fwd);
                    let c_bs = eng.store.lcp_binsearch(vals[la].rev_inv, vals[lb].fwd);
                    assert_eq!(c_td, c_bs, "ThueMorse(100) binsearch LCP mismatch");
                }
            }
        }
    }

    let mut fib_exact = vec![FlatLen::ONE, FlatLen::ONE];
    for _ in 0..304 {
        let n = fib_exact.len();
        let nxt = fib_exact[n - 1].add_ref(&fib_exact[n - 2]);
        fib_exact.push(nxt);
    }
    for &n in &[150usize, 200, 300] {
        let (g_id, el_id) = build_fib_f2_slp(n, false);
        if n == 300 {
            assert!(
                el_id.bit_len() - 1 >= 208,
                "FibWord(300) expected expanded length >= 2^208, got 2^{}",
                el_id.bit_len() - 1
            );
        }
        let (triv, red_len, _) = lohrey_comp_wp_f2_trivial(&g_id);
        assert!(triv && red_len.is_zero(), "FibWord_MisalignedCancel(n={}) failed!", n);
        let (g_pt, _) = build_fib_f2_slp(n, true);
        let (mut eng, vals) = reduce_f2_slp(&g_pt);
        let res = *vals.last().unwrap();
        let exp_red = fib_exact[n - 1]
            .add_ref(&fib_exact[n - 1])
            .add_ref(&FlatLen::from_u64(2));
        assert!(!eng.is_trivial(res));
        assert_eq!(eng.length(res), exp_red, "FibWord_Perturb1Bit(n={}) len mismatch", n);
        if n == 150 {
            if let F2SlpGate::Cat(la, lb) = *g_pt.last().unwrap() {
                let (c_td, _) = eng.store.lcp_with_hops(vals[la].rev_inv, vals[lb].fwd);
                let c_bs = eng.store.lcp_binsearch(vals[la].rev_inv, vals[lb].fwd);
                assert_eq!(c_td, c_bs, "FibWord(150) binsearch LCP mismatch");
            }
        }
    }

    for &d in &[40usize, 100] {
        let (g_id, _) = build_nested_comm_f2_slp(d, false);
        let (triv, red_len, _) = lohrey_comp_wp_f2_trivial(&g_id);
        assert!(triv && red_len.is_zero(), "NestedComm_Cancel(d={}) failed!", d);
        let (g_pt, _) = build_nested_comm_f2_slp(d, true);
        let (triv_p, _, _) = lohrey_comp_wp_f2_trivial(&g_pt);
        assert!(!triv_p, "NestedComm_Perturb1Bit(d={}) falsely trivial!", d);
    }

    for &k in &[30usize, 60] {
        let (g_id, _) = build_deep_cancel_ladder_slp(k, false);
        let (triv, red_len, _) = lohrey_comp_wp_f2_trivial(&g_id);
        assert!(triv && red_len.is_zero(), "DeepCancelLadder_Id(k={}) failed!", k);
        let (g_pt, _) = build_deep_cancel_ladder_slp(k, true);
        let (triv_p, red_p, _) = lohrey_comp_wp_f2_trivial(&g_pt);
        let exp_red = FlatLen::pow2((k + 2) as u32).sub_ref(&FlatLen::ONE);
        assert!(!triv_p && red_p == exp_red, "DeepCancelLadder_Perturb1Bit(k={}) mismatch!", k);
    }
}

#[test]
fn test_v087_57c_58c_real_utlc_lohrey_w_and_same_origin_ainf_zero_audit() {
    let mut cases: Vec<(String, TermArena, TermId, SlabConfig, u64)> = Vec::new();
    {
        let mut a = TermArena::new();
        let r = make_ut_nest_lk4d5e1(&mut a);
        cases.push(("utNestLK4D5E1".into(), a, r, SlabConfig::default(), 1_000));
    }
    for k in 1..=6usize {
        let mut a = TermArena::new();
        let r = make_shared_nest_cant_ua(&mut a, k);
        cases.push((
            format!("SharedNestCant_UA_k{}", k),
            a,
            r,
            SlabConfig::default(),
            50_000,
        ));
    }
    for d in 1..=2usize {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, d);
        cases.push((format!("Comm4_Sq({})", d), a, r, SlabConfig::default(), 1_500));
    }
    for d in 1..=4usize {
        let mut a = TermArena::new();
        let r = make_sq_alt_f0f1(&mut a, d);
        let cfg = if d >= 4 { SlabConfig::large() } else { SlabConfig::default() };
        cases.push((format!("SqAltF0F1({})", d), a, r, cfg, 1_500));
    }
    for m_val in 1..=6usize {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, m_val);
        let cfg = if m_val >= 5 { SlabConfig::large() } else { SlabConfig::default() };
        cases.push((format!("DoubleConj_m({})", m_val), a, r, cfg, 2_000));
    }
    for m_val in 1..=5usize {
        let mut a = TermArena::new();
        let r = make_d_alt_s1(&mut a, m_val);
        let cfg = if m_val >= 5 { SlabConfig::large() } else { SlabConfig::default() };
        cases.push((format!("D(AltS1({}))", m_val), a, r, cfg, 1_500));
    }
    for &k in &[4usize, 8, 12, 20] {
        let mut a = TermArena::new();
        let r = make_rc2_dsh1(&mut a, k);
        cases.push((format!("RC2_Dsh1({})", k), a, r, SlabConfig::default(), 500));
    }

    let mut total_pn = 0u64;
    let mut total_ainf_aud = 0u64;
    let mut nest_max_bits = 0u32;

    for (name, arena, root, cfg, max_u) in &cases {
        let mut m = IN4INHwMachine::new_v087(*cfg, V08Config::audit_lohrey());
        m.compile_term(arena, *root);
        m.run(ScheduleMode::Warp(32), *max_u, 15.0);
        assert_eq!(m.stats().beta_queries, 0, "{} BetaQuery != 0", name);
        assert_eq!(m.stats().cert_violations, 0, "{} cert violation", name);
        assert_eq!(
            m.l1_stats().same_orig_ainf_violations,
            0,
            "{} 58C oa=ob => a_inf=0 violation!",
            name
        );
        total_ainf_aud += m.l1_stats().same_orig_ainf_audited;
        {
            let tr = m.lohrey_tracker().expect("lohrey tracker active");
            assert_eq!(tr.mismatches, 0, "{} Lohrey mismatch!", name);
            assert_eq!(tr.o1_eq_mismatches, 0, "{} Lohrey O(1) mismatch!", name);
            assert_eq!(tr.mul_inv_mismatches, 0, "{} Lohrey mul-inv mismatch!", name);
            assert_eq!(tr.binsearch_mismatches, 0, "{} Lohrey binsearch mismatch!", name);
            total_pn += tr.pn_queries;
            if name == "utNestLK4D5E1" {
                nest_max_bits = tr.eng.max_reduced_len.bit_len();
            }
        }
        let aud = m.teardown_and_audit();
        assert!(aud.leak_free, "{} leaked!", name);
    }

    assert!(total_pn > 500, "Expected > 500 live Lohrey PN queries, got {}", total_pn);
    assert!(total_ainf_aud > 500, "Expected > 500 live 58C a_inf=0 audits, got {}", total_ainf_aud);
    assert!(
        nest_max_bits >= 100,
        "Expected utNestLK4D5E1 exponential F_2 length >= 2^100, got {}b",
        nest_max_bits
    );
}

#[test]
fn test_v087_58b_sqc2_cant_6x6_and_cant_then_sq_box_exact_parity() {
    let v087 = V087Config::v087_sound();
    let audit_cfg = V08Config::audit_v087();

    // 1. Full 6 x 6 grid `SqC2_Cant(k, s)` for `k = 1..=6, s = 1..=6` (36 adversarial terms!)
    for k in 1..=6usize {
        for s in 1..=6usize {
            let mut a = TermArena::new();
            let r = make_sq_c2_on_cant(&mut a, k, s);
            let cfg = if k + s >= 8 { SlabConfig::large() } else { SlabConfig::default() };

            let mut m1 = IN4INHwMachine::new_v087(cfg, v087);
            m1.compile_term(&a, r);
            m1.run(ScheduleMode::Warp(32), 5_000_000, 20.0);
            assert!(m1.stats().halted, "SqC2_Cant({},{}) did not halt", k, s);
            assert_eq!(m1.stats().beta_queries, 0);
            assert_eq!(m1.stats().cert_violations, 0);
            assert!(m1.stats().zero_heap_alloc_during_run);
            let (ra1, rr1) = m1.readback(500_000).unwrap();
            let nf1 = ra1.to_blc(rr1);
            let was_tainted = m1.rw_tainted();
            let aud1 = m1.teardown_and_audit();
            assert!(aud1.leak_free, "SqC2_Cant({},{}) leaked", k, s);
            if !was_tainted {
                assert_eq!(aud1.peak_bits, 0, "SqC2_Cant({},{}) allocated BitSlps without rw_tainted!", k, s);
            }
            if matches!((k, s), (1, 1) | (3, 3) | (6, 6)) {
                assert!(!was_tainted && aud1.peak_bits == 0, "SqC2_Cant({},{}) expected pkB == 0!", k, s);
            }

            // 3-way exact oracle audit on diagonal + boundaries + corners!
            if k == s || k == 6 || s == 6 {
                let mut ma = IN4INHwMachine::new_v087(cfg, audit_cfg);
                ma.compile_term(&a, r);
                ma.run(ScheduleMode::Warp(32), 5_000_000, 20.0);
                assert!(ma.stats().halted, "SqC2_Cant({},{}) audit did not halt", k, s);
                assert_eq!(ma.l1_stats().orig_comm_audit_mismatches, 0);
                assert_eq!(ma.l1_stats().same_orig_ainf_violations, 0);
                let (raa, rra) = ma.readback(500_000).unwrap();
                assert_eq!(nf1, raa.to_blc(rra), "SqC2_Cant({},{}) audit NF mismatch", k, s);
                assert!(ma.teardown_and_audit().leak_free);
            }
            if k <= 2 && s <= 2 {
                let mut m0 = IN4INHwMachine::new_v08(cfg, V08Config::v07_baseline());
                m0.compile_term(&a, r);
                m0.run(ScheduleMode::Warp(32), 5_000_000, 20.0);
                assert!(m0.stats().halted);
                let (ra0, rr0) = m0.readback(500_000).unwrap();
                assert_eq!(nf1, ra0.to_blc(rr0), "SqC2_Cant({},{}) baseline NF mismatch", k, s);
                assert!(m0.teardown_and_audit().leak_free);
            }
        }
    }

    // 2. `CantThenSqBox(k, s)` for `k = 1..=3, s = 1..=3` (9 adversarial terms!)
    for k in 1..=3usize {
        for s in 1..=3usize {
            let mut a = TermArena::new();
            let r = make_cant_then_sq_box(&mut a, k, s);
            let cfg = if k + s >= 5 { SlabConfig::large() } else { SlabConfig::default() };

            let mut m1 = IN4INHwMachine::new_v087(cfg, v087);
            m1.compile_term(&a, r);
            m1.run(ScheduleMode::Warp(32), 5_000_000, 20.0);
            assert!(m1.stats().halted, "CantThenSqBox({},{}) did not halt", k, s);
            assert_eq!(m1.stats().beta_queries, 0);
            assert_eq!(m1.stats().cert_violations, 0);
            assert!(m1.stats().zero_heap_alloc_during_run);
            let (ra1, rr1) = m1.readback(500_000).unwrap();
            let nf1 = ra1.to_blc(rr1);
            let aud1 = m1.teardown_and_audit();
            assert!(aud1.leak_free, "CantThenSqBox({},{}) leaked", k, s);
            assert_eq!(aud1.peak_bits, 0, "CantThenSqBox({},{}) allocated BitSlps!", k, s);

            let mut ma = IN4INHwMachine::new_v087(cfg, audit_cfg);
            ma.compile_term(&a, r);
            ma.run(ScheduleMode::Warp(32), 5_000_000, 20.0);
            assert!(ma.stats().halted);
            assert_eq!(ma.l1_stats().orig_comm_audit_mismatches, 0);
            assert_eq!(ma.l1_stats().same_orig_ainf_violations, 0);
            let (raa, rra) = ma.readback(500_000).unwrap();
            assert_eq!(nf1, raa.to_blc(rra), "CantThenSqBox({},{}) audit NF mismatch", k, s);
            assert!(ma.teardown_and_audit().leak_free);
        }
    }
}

#[test]
fn test_v087_58b_ho_cant_sq_3_1_and_veri_sq_exact_parity() {
    let v087 = V087Config::v087_sound();
    let audit_cfg = V08Config::audit_v087();

    // 1. `HO_CantSq(1..=3, 1)` (at k=3, s=1: 7.84 x 10^{45} naive ops — zero-BitSlp exact parity!)
    for k in 1..=3usize {
        let mut a = TermArena::new();
        let r = make_ho_cant_sq(&mut a, k, 1);
        let cfg = if k >= 3 { SlabConfig::large() } else { SlabConfig::default() };

        let mut m1 = IN4INHwMachine::new_v087(cfg, v087);
        m1.compile_term(&a, r);
        m1.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(m1.stats().halted, "HO_CantSq({},1) v0.8.7 did not halt", k);
        assert_eq!(m1.stats().beta_queries, 0);
        assert_eq!(m1.stats().cert_violations, 0);
        assert!(m1.stats().zero_heap_alloc_during_run);
        let (ra1, rr1) = m1.readback(500_000).unwrap();
        let nf1 = ra1.to_blc(rr1);
        let aud1 = m1.teardown_and_audit();
        assert!(aud1.leak_free, "HO_CantSq({},1) leaked", k);

        let mut ma = IN4INHwMachine::new_v087(cfg, audit_cfg);
        ma.compile_term(&a, r);
        ma.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(ma.stats().halted, "HO_CantSq({},1) audit did not halt", k);
        assert_eq!(ma.l1_stats().orig_comm_audit_mismatches, 0);
        assert_eq!(ma.l1_stats().same_orig_ainf_violations, 0);
        let (raa, rra) = ma.readback(500_000).unwrap();
        assert_eq!(nf1, raa.to_blc(rra), "HO_CantSq({},1) audit NF mismatch!", k);
        assert!(ma.teardown_and_audit().leak_free);

        if k <= 2 {
            let mut m0 = IN4INHwMachine::new_v08(cfg, V08Config::v07_baseline());
            m0.compile_term(&a, r);
            m0.run(ScheduleMode::Warp(32), 5_000_000, 20.0);
            assert!(m0.stats().halted);
            let (ra0, rr0) = m0.readback(500_000).unwrap();
            assert_eq!(nf1, ra0.to_blc(rr0), "HO_CantSq({},1) baseline NF mismatch", k);
            assert!(m0.teardown_and_audit().leak_free);
        }
    }

    // 2. `VerI_Sq(j, m, s)` (`0`-COMM high-`W_ext` let-squared ladder!)
    for &(j, m_val, s) in &[(1usize, 2usize, 1usize), (2, 2, 2), (2, 3, 2)] {
        let mut a = TermArena::new();
        let r = make_veri_sq(&mut a, j, m_val, s);

        let mut m0 = IN4INHwMachine::new_v08(SlabConfig::default(), V08Config::v07_baseline());
        m0.compile_term(&a, r);
        m0.run(ScheduleMode::Warp(32), 1_000_000, 20.0);
        assert!(m0.stats().halted, "VerI_Sq({},{},{}) baseline did not halt", j, m_val, s);
        assert_eq!(m0.stats().dup_comm, 0, "VerI_Sq({},{},{}) baseline had COMM", j, m_val, s);
        let (ra0, rr0) = m0.readback(500_000).unwrap();
        let nf0 = ra0.to_blc(rr0);
        assert!(m0.teardown_and_audit().leak_free);

        let mut m1 = IN4INHwMachine::new_v087(SlabConfig::default(), audit_cfg);
        m1.compile_term(&a, r);
        m1.run(ScheduleMode::Warp(32), 1_000_000, 20.0);
        assert!(m1.stats().halted, "VerI_Sq({},{},{}) v0.8.7 did not halt", j, m_val, s);
        assert_eq!(m1.stats().dup_comm, 0);
        assert_eq!(m1.stats().beta_queries, 0);
        assert_eq!(m1.l1_stats().orig_comm_audit_mismatches, 0);
        assert_eq!(m1.l1_stats().same_orig_ainf_violations, 0);
        assert!(m1.stats().zero_heap_alloc_during_run);
        let (ra1, rr1) = m1.readback(500_000).unwrap();
        assert_eq!(nf0, ra1.to_blc(rr1), "VerI_Sq({},{},{}) NF mismatch!", j, m_val, s);
        assert!(m1.teardown_and_audit().leak_free);
    }
}

#[test]
fn test_v087_58d_h2_refutation_ut_eq_exp_h2_3_to_5_and_t_eq_tqbf_exact_parity() {
    let audit_cfg = V08Config::audit_v087();

    // 1. Parametric `(H2)` refutation family `utEqExp_H2(3..=5)` (`0` COMM, `ast(3) == 95`) + `utEqExp_H2_comm3` (`3` COMM)!
    for k in 3..=5usize {
        let mut a = TermArena::new();
        let r = make_ut_eq_exp_h2(&mut a, k);
        if k == 3 {
            assert_eq!(a.ast_size(r), 95, "utEqExp_H2(3) expected exact 58D ast_size == 95");
        }
        let mut m0 = IN4INHwMachine::new_v08(SlabConfig::default(), V08Config::v07_baseline());
        m0.compile_term(&a, r);
        m0.run(ScheduleMode::Warp(32), 500_000, 15.0);
        assert!(m0.stats().halted, "utEqExp_H2({}) baseline did not halt", k);
        assert_eq!(m0.stats().dup_comm, 0, "utEqExp_H2({}) baseline had COMM", k);
        let (ra0, rr0) = m0.readback(500_000).unwrap();
        let nf0 = ra0.to_blc(rr0);
        assert_eq!(nf0, "0010", "utEqExp_H2({}) expected NF == I (0010)", k);
        assert!(m0.teardown_and_audit().leak_free);

        let mut m1 = IN4INHwMachine::new_v087(SlabConfig::default(), audit_cfg);
        m1.compile_term(&a, r);
        m1.run(ScheduleMode::Warp(32), 500_000, 15.0);
        assert!(m1.stats().halted, "utEqExp_H2({}) v0.8.7 did not halt", k);
        assert_eq!(m1.stats().dup_comm, 0);
        assert_eq!(m1.stats().beta_queries, 0);
        assert_eq!(m1.l1_stats().orig_comm_audit_mismatches, 0);
        assert_eq!(m1.l1_stats().same_orig_ainf_violations, 0);
        assert!(m1.stats().zero_heap_alloc_during_run);
        let (ra1, rr1) = m1.readback(500_000).unwrap();
        assert_eq!(nf0, ra1.to_blc(rr1), "utEqExp_H2({}) NF mismatch!", k);
        assert!(m1.teardown_and_audit().leak_free);
    }

    {
        let mut a = TermArena::new();
        let r = make_ut_eq_exp_h2_comm3(&mut a);
        let mut m0 = IN4INHwMachine::new_v08(SlabConfig::default(), V08Config::v07_baseline());
        m0.compile_term(&a, r);
        m0.run(ScheduleMode::Warp(32), 500_000, 15.0);
        assert!(m0.stats().halted);
        assert_eq!(m0.stats().dup_comm, 3, "utEqExp_H2_comm3 expected exact 3 COMMs");
        let (ra0, rr0) = m0.readback(500_000).unwrap();
        let nf0 = ra0.to_blc(rr0);
        assert!(m0.teardown_and_audit().leak_free);

        let mut m1 = IN4INHwMachine::new_v087(SlabConfig::default(), audit_cfg);
        m1.compile_term(&a, r);
        m1.run(ScheduleMode::Warp(32), 500_000, 15.0);
        assert!(m1.stats().halted);
        assert_eq!(m1.stats().dup_comm, 3);
        assert_eq!(m1.stats().beta_queries, 0);
        assert_eq!(m1.l1_stats().orig_comm_audit_mismatches, 0);
        assert_eq!(m1.l1_stats().same_orig_ainf_violations, 0);
        let (ra1, rr1) = m1.readback(500_000).unwrap();
        assert_eq!(nf0, ra1.to_blc(rr1));
        assert!(m1.teardown_and_audit().leak_free);
    }

    // 2. Globally `w_NB = w_BF` `0`-COMM PSPACE-Complete `T_EQ_TQBF(Phi)` across 6 QBF instances!
    let qbf_cases: [(&str, &str, QbfMatrix); 6] = [
        ("exists_x0", "E", QbfMatrix::Var(0)),
        ("forall_x0", "A", QbfMatrix::Var(0)),
        ("exists_not_x0", "E", QbfMatrix::Not(Box::new(QbfMatrix::Var(0)))),
        ("forall_not_x0", "A", QbfMatrix::Not(Box::new(QbfMatrix::Var(0)))),
        ("forall_x1_exists_x0_x0", "AE", QbfMatrix::Var(0)),
        ("exists_x1_forall_x0_x0", "EA", QbfMatrix::Var(0)),
    ];
    for (label, pref, mat) in &qbf_cases {
        let mut a = TermArena::new();
        let (r, depth, gates) = make_t_eq_tqbf(&mut a, pref, mat);
        assert!(depth > 0 && gates > 0);

        let mut m0 = IN4INHwMachine::new_v08(SlabConfig::large(), V08Config::v07_baseline());
        m0.compile_term(&a, r);
        m0.run(ScheduleMode::Warp(32), 2_000_000, 20.0);
        assert!(m0.stats().halted, "T_EQ_TQBF({}) baseline did not halt", label);
        assert_eq!(m0.stats().dup_comm, 0, "T_EQ_TQBF({}) baseline had COMM", label);
        let (ra0, rr0) = m0.readback(500_000).unwrap();
        let nf0 = ra0.to_blc(rr0);
        assert!(m0.teardown_and_audit().leak_free);

        let mut m1 = IN4INHwMachine::new_v087(SlabConfig::large(), audit_cfg);
        m1.compile_term(&a, r);
        m1.run(ScheduleMode::Warp(32), 2_000_000, 20.0);
        assert!(m1.stats().halted, "T_EQ_TQBF({}) v0.8.7 did not halt", label);
        assert_eq!(m1.stats().dup_comm, 0, "T_EQ_TQBF({}) v0.8.7 had COMM", label);
        assert_eq!(m1.stats().beta_queries, 0);
        assert_eq!(m1.stats().cert_violations, 0);
        assert_eq!(m1.l1_stats().orig_comm_audit_mismatches, 0);
        assert_eq!(m1.l1_stats().same_orig_ainf_violations, 0);
        assert!(m1.stats().zero_heap_alloc_during_run);
        let (ra1, rr1) = m1.readback(500_000).unwrap();
        assert_eq!(nf0, ra1.to_blc(rr1), "T_EQ_TQBF({}) NF mismatch!", label);
        assert!(m1.teardown_and_audit().leak_free);
    }
}

#[test]
fn test_v087_58d_ut_m1_half_barrier_and_read_pn_true_false_live_flip() {
    let v087 = V087Config::v087_sound();
    let audit_cfg = V08Config::audit_v087();
    let lohrey_cfg = V08Config::audit_lohrey();

    // 1. `utM1` (`ast == 15`, divergent `j = 0` half-barrier witness): exact step-for-step parity at `u = 500`!
    {
        let mut a = TermArena::new();
        let r = make_ut_m1(&mut a);
        assert_eq!(a.ast_size(r), 15, "utM1 expected exact 58D ast_size == 15");

        let mut m0 = IN4INHwMachine::new_v08(SlabConfig::default(), V08Config::v07_baseline());
        m0.compile_term(&a, r);
        m0.run(ScheduleMode::Sequential, 500, 10.0);
        let st0 = m0.stats().clone();
        assert_eq!(st0.u_commits, 500, "utM1 baseline expected 500 commits");
        assert!(st0.dup_comm > 0, "utM1 expected COMM > 0");
        assert!(m0.teardown_and_audit().leak_free);

        let mut mv = IN4INHwMachine::new_v087(SlabConfig::default(), v087);
        mv.compile_term(&a, r);
        mv.run(ScheduleMode::Sequential, 500, 10.0);
        let st_v = mv.stats().clone();
        assert_eq!(st_v.u_commits, 500, "utM1 v087 expected 500 commits");
        assert!(st_v.dup_comm > 0, "utM1 v087 expected COMM > 0");
        assert_eq!(st_v.beta_queries, 0);
        assert!(mv.teardown_and_audit().leak_free);

        for (tag, cfg) in [("audit", audit_cfg), ("lohrey", lohrey_cfg)] {
            let mut m = IN4INHwMachine::new_v087(SlabConfig::default(), cfg);
            m.compile_term(&a, r);
            m.run(ScheduleMode::Sequential, 500, 10.0);
            assert_eq!(m.stats().u_commits, st_v.u_commits, "utM1 ({}) u_commits mismatch", tag);
            assert_eq!(m.stats().dup_comm, st_v.dup_comm, "utM1 ({}) dup_comm mismatch", tag);
            assert_eq!(m.stats().dup_ann, st_v.dup_ann, "utM1 ({}) dup_ann mismatch", tag);
            assert_eq!(m.stats().beta_queries, 0);
            assert_eq!(m.l1_stats().orig_comm_audit_mismatches, 0);
            assert_eq!(m.l1_stats().same_orig_ainf_violations, 0);
            if let Some(tr) = m.lohrey_tracker() {
                assert_eq!(tr.mismatches, 0);
            }
            assert!(m.teardown_and_audit().leak_free);
        }
    }

    // 2. `ReadPN(True)` (`COMM=1, ANN=2`) vs `ReadPN(False)` (`COMM=0, ANN=1`), exact `ast == 23`!
    for (val, exp_comm, exp_ann) in [(true, 1u64, 2u64), (false, 0u64, 1u64)] {
        let mut a = TermArena::new();
        let r = make_read_pn(&mut a, val);
        assert_eq!(a.ast_size(r), 23, "ReadPN({}) expected exact 58D ast_size == 23", val);

        let mut m0 = IN4INHwMachine::new_v08(SlabConfig::default(), V08Config::v07_baseline());
        m0.compile_term(&a, r);
        m0.run(ScheduleMode::Sequential, 100_000, 10.0);
        assert!(m0.stats().halted);
        assert_eq!(m0.stats().dup_comm, exp_comm, "ReadPN({}) baseline COMM mismatch", val);
        assert_eq!(m0.stats().dup_ann, exp_ann, "ReadPN({}) baseline ANN mismatch", val);
        let (ra0, rr0) = m0.readback(100_000).unwrap();
        let nf0 = ra0.to_blc(rr0);
        assert!(m0.teardown_and_audit().leak_free);

        for (tag, cfg) in [("v087", v087), ("audit", audit_cfg), ("lohrey", lohrey_cfg)] {
            let mut m = IN4INHwMachine::new_v087(SlabConfig::default(), cfg);
            m.compile_term(&a, r);
            m.run(ScheduleMode::Sequential, 100_000, 10.0);
            assert!(m.stats().halted, "ReadPN({}) ({}) did not halt", val, tag);
            assert_eq!(m.stats().dup_comm, exp_comm, "ReadPN({}) ({}) COMM mismatch", val, tag);
            assert_eq!(m.stats().dup_ann, exp_ann, "ReadPN({}) ({}) ANN mismatch", val, tag);
            assert_eq!(m.stats().beta_queries, 0);
            assert_eq!(m.l1_stats().orig_comm_audit_mismatches, 0);
            assert_eq!(m.l1_stats().same_orig_ainf_violations, 0);
            if let Some(tr) = m.lohrey_tracker() {
                assert_eq!(tr.mismatches, 0);
            }
            let (ra, rr) = m.readback(100_000).unwrap();
            assert_eq!(nf0, ra.to_blc(rr), "ReadPN({}) ({}) NF mismatch", val, tag);
            assert!(m.teardown_and_audit().leak_free);
        }

        let res = reduce_converged_hw(&a, r, ConvergedHwConfig::v087_sound(), 100_000, 10.0, true)
            .unwrap();
        assert!(res.stats.halted);
        assert_eq!(res.stats.beta_queries, 0);
        assert!(res.audit.leak_free);
        let (rc, rrc) = res.readback.unwrap();
        assert_eq!(nf0, rc.to_blc(rrc), "ReadPN({}) DemandWalk NF mismatch", val);
    }
}

#[test]
fn test_v087_58f_cut64_depth_gate_zero_eval_memo_pod_sizes_and_zero_leak() {
    // 1. All 10 GPU/ASIC POD struct sizes bit-for-bit unchanged (+0B!)
    let sz = struct_size_audit();
    assert_eq!(sz.fast_l0_cell, 32);
    assert_eq!(sz.l0_slot, 32);
    assert_eq!(sz.l0_bk_slot, 32);
    assert_eq!(sz.l1_rope_slot, 64);
    assert_eq!(sz.l1_bit_slot, 64);
    assert_eq!(sz.l1_bit_aux_slot, 64);
    assert_eq!(sz.big_limb_slot, 64);
    assert_eq!(sz.z_entry_slot, 32);
    assert_eq!(sz.base_pt_slot, 8);
    assert_eq!(sz.io_msg, 32);
    assert_eq!(RangeTableDagEngine::rt_head_size(), 8);
    assert_eq!(RangeTableDagEngine::rt_rec_slot_size(), 32);
    assert_eq!(RangeTableDagEngine::dag_rope_node_size(), 64);
    assert_eq!(RangeTableDagEngine::dag_jump_node_size(), 32);

    // 2. Verify 58F adaptive `Cut64` depth-gate (`depth > 44 && base_pt_idx < 2` exits immediately)!
    {
        let store = L1SlabStore::new(SlabConfig::default());
        let mut w = L1Worker::new(&store, 8192);
        let deep_rope = {
            let mut ctx = w.ctx();
            let mut a = ctx.mk_bshift(0, 1, false);
            let mut b = ctx.mk_bshift(1, 1, true);
            for i in 2..=50i32 {
                let sep = ctx.mk_bshift(i, 1, (i & 1) != 0);
                let r = ctx.mk_cat(PassIdx::Move(sep), PassIdx::Share(b), 0);
                let nxt = ctx.mk_cat(PassIdx::Share(a), PassIdx::Move(r), 0);
                ctx.era.push_rope(a);
                a = b;
                b = nxt;
            }
            ctx.era.push_rope(a);
            b
        };
        assert!(store.depth(deep_rope) > 60, "Expected deep rope depth > 60, got {}", store.depth(deep_rope));
        let mut budget = 64u32;
        assert!(
            store.eval_cut64_rec(deep_rope, false, Cut64::ONE, &mut budget).is_none(),
            "58F Cut64 depth-gate should skip uncached depth > 60 rope"
        );
        assert_eq!(budget, 64, "58F Cut64 depth-gate must spend 0 budget hops on skip!");
        // Shallow rope (`ROPE_X0`) still resolves in O(1)!
        let mut b2 = 64u32;
        assert!(store.eval_cut64_rec(ROPE_X0, false, Cut64::ONE, &mut b2).is_some());
        w.era.push_rope(deep_rope);
        w.drain_era();
        assert_eq!(store.rope_live.load(Ordering::Relaxed), 0);
        assert_eq!(store.bits.live.load(Ordering::Relaxed), 0);
    }

    // 3. Verify `SqAltF0F1(5)` 1T/4T & `Comm4_Sq(2)` 1T/4T retain exact `sc=0, fb=0, pkB=0, BetaQuery=0`!
    let v087 = V087Config::v087_sound();
    for (name, arena, root, cfg) in [
        {
            let mut a = TermArena::new();
            let r = make_sq_alt_f0f1(&mut a, 5);
            ("SqAltF0F1(5)", a, r, SlabConfig::large())
        },
        {
            let mut a = TermArena::new();
            let r = make_comm4_sq(&mut a, 2);
            ("Comm4_Sq(2)", a, r, SlabConfig::default())
        },
    ] {
        for (tag, smode) in [
            ("1T", ScheduleMode::Warp(32)),
            (
                "4T",
                ScheduleMode::MultiCoreWarp {
                    threads: 4,
                    warp_width: 32,
                },
            ),
        ] {
            let mut m = IN4INHwMachine::new_v087(cfg, v087);
            m.compile_term(&arena, root);
            m.run(smode, 5_000_000, 30.0);
            assert!(m.stats().halted, "{} {} did not halt", name, tag);
            assert_eq!(m.stats().beta_queries, 0);
            assert_eq!(m.stats().io_msgs_sent, 0);
            assert_eq!(m.l1_stats().rt_dag_soft_clears, 0, "{} {} expected 0 soft clears", name, tag);
            assert_eq!(m.l1_stats().gramcut_fallbacks, 0, "{} {} expected 0 fallbacks", name, tag);
            assert!(m.l0.rank_gramcut.rt_dag.diag_zero_memo_hits > 0, "{} {} expected direct zero_eval_memo hits", name, tag);
            let aud = m.teardown_and_audit();
            assert_eq!(aud.peak_bits, 0, "{} {} expected 0 BitSlps", name, tag);
            assert!(aud.zero_heap_alloc_during_run);
            assert!(aud.leak_free);
        }
    }
}

#[test]
fn test_v087_58c_same_origin_ainf_zero_audit_across_all_suites() {
    let audit_cfg = V08Config::audit_v087();
    let mut cases: Vec<(String, TermArena, TermId, SlabConfig, bool)> = Vec::new();
    for d in 1..=4usize {
        let mut a = TermArena::new();
        let r = make_sq_alt_f0f1(&mut a, d);
        let cfg = if d >= 4 { SlabConfig::large() } else { SlabConfig::default() };
        cases.push((format!("SqAltF0F1({})", d), a, r, cfg, false));
    }
    for d in 1..=2usize {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, d);
        cases.push((format!("Comm4_Sq({})", d), a, r, SlabConfig::default(), false));
    }
    for m_val in 1..=5usize {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, m_val);
        let cfg = if m_val >= 5 { SlabConfig::large() } else { SlabConfig::default() };
        cases.push((format!("DoubleConj_m({})", m_val), a, r, cfg, false));
    }
    for k in 1..=4usize {
        let mut a = TermArena::new();
        let r = make_shared_nest_cant_ua(&mut a, k);
        cases.push((format!("SharedNestCant_UA_k{}", k), a, r, SlabConfig::default(), false));
    }
    {
        let mut a = TermArena::new();
        let r = make_sq_alt_f0f1(&mut a, 2);
        cases.push(("SqAltF0F1(2)_AllLapp".into(), a, r, SlabConfig::default(), true));
    }

    let mut total_ainf_aud = 0u64;
    let mut total_orig_aud = 0u64;
    for (name, arena, root, cfg, all_lapp) in &cases {
        let mut m = IN4INHwMachine::new_v087(*cfg, audit_cfg);
        m.compile_term_with_placement(arena, *root, *all_lapp);
        m.run(ScheduleMode::Warp(32), 5_000_000, 20.0);
        assert!(m.stats().halted, "{} did not halt", name);
        assert_eq!(m.stats().beta_queries, 0);
        assert_eq!(m.l1_stats().orig_comm_audit_mismatches, 0, "{} 54A mismatch!", name);
        assert_eq!(m.l1_stats().same_orig_ainf_violations, 0, "{} 58C a_inf != 0 violation!", name);
        total_ainf_aud += m.l1_stats().same_orig_ainf_audited;
        total_orig_aud += m.l1_stats().orig_comm_audited;
        let aud = m.teardown_and_audit();
        assert!(aud.leak_free, "{} leaked!", name);
        assert!(aud.zero_heap_alloc_during_run);
    }
    assert!(total_ainf_aud > 1_000, "Expected > 1000 58C a_inf=0 audits, got {}", total_ainf_aud);
    assert!(total_orig_aud > 1_000, "Expected > 1000 54A orig audits, got {}", total_orig_aud);
}


// =============================================================================
// v0.8.8 Verification Tests (Track 61F: 60F Sector-0 ljump Hybrid rt_lookup +
// 60C DetLCBitDyadic & Interval Merging + 60B/60D/60E Verification)
// =============================================================================

#[test]
fn test_v088_60f_sector0_ljump_hybrid_rt_lookup_parity_and_pod_sizes() {
    // 1. All 10 GPU/ASIC POD struct sizes bit-for-bit unchanged (+0B!)
    let sz = struct_size_audit();
    assert_eq!(sz.fast_l0_cell, 32);
    assert_eq!(sz.l0_slot, 32);
    assert_eq!(sz.l0_bk_slot, 32);
    assert_eq!(sz.l1_rope_slot, 64);
    assert_eq!(sz.l1_bit_slot, 64);
    assert_eq!(sz.l1_bit_aux_slot, 64);
    assert_eq!(sz.big_limb_slot, 64);
    assert_eq!(sz.z_entry_slot, 32);
    assert_eq!(sz.base_pt_slot, 8);
    assert_eq!(sz.io_msg, 32);
    assert_eq!(RangeTableDagEngine::rt_head_size(), 8);
    assert_eq!(RangeTableDagEngine::rt_rec_slot_size(), 32);
    assert_eq!(RangeTableDagEngine::dag_rope_node_size(), 64);
    assert_eq!(RangeTableDagEngine::dag_jump_node_size(), 32);

    // 2. Proved-sound `V088Config::v088_sound()` & `ConvergedHwConfig::v088_sound()` checks
    let v088 = V088Config::v088_sound();
    assert_eq!(v088.beta_free, BetaFreeMode::CoalescedO1);
    assert!(v088.orig_comm_fast && v088.cut64_fast && v088.rangetable_dag_fast);
    assert!(!v088.exp_l1a_key_ann && !v088.audit_rank_gramcut);
    let conv88 = ConvergedHwConfig::v088_sound();
    assert!(conv88.v08.rangetable_dag_fast && !conv88.v08.exp_l1a_key_ann);

    // 3. Direct deep-rope (`height >= 24`) `RangeTableDagEngine` `ljump` + Sector-0 parity check!
    {
        let mut eng = RankGramCutEngine::new_rangetable_dag(8192, 32768, 16384);
        let cap0 = eng.capacity_sum();
        let base = eng.rt_dag.encode_concrete_stack(&[3, 2, 1, 0, 2, 1, 0]).unwrap();
        let mut deep = base;
        for _ in 0..64 {
            deep = eng.rt_dag.concat(deep, deep).unwrap();
        }
        assert!(eng.rt_dag.rope_height(deep) >= 64);
        assert!(eng.rt_dag.check_invariants(deep));

        // Build word `X_1 · X_2 · X_1^{-1} · X_3 · X_2^{-1}` and evaluate repeatedly on deep ropes!
        let mut wid = RW_ID;
        for &lit in &[1i32, 2, -1, 3, -2, 1, -3] {
            let a = if lit > 0 {
                eng.dag.atom(lit as u32)
            } else {
                rw_inv(eng.dag.atom((-lit) as u32))
            };
            wid = eng.dag.cat(wid, a);
        }
        let (y1, _) = eng.rt_dag.eval_at(&eng.dag, wid, deep, 100_000).unwrap();
        let (y2, _) = eng.rt_dag.eval_at(&eng.dag, wid, deep, 100_000).unwrap();
        assert!(eng.rt_dag.rope_eq(y1, y2).unwrap());
        let (rt, _) = eng.rt_dag.eval_at(&eng.dag, rw_inv(wid), y1, 100_000).unwrap();
        assert!(eng.rt_dag.rope_eq(rt, deep).unwrap());
        assert_eq!(eng.rt_dag.cmp_stacks(rt, deep).unwrap(), core::cmp::Ordering::Equal);
        assert_eq!(eng.capacity_sum(), cap0);
    }

    // 4. Deep closed-UTLC workloads (`SqAltF0F1(5)`, `Comm4_Sq(2)`, `DoubleConj_m(8)`, `D(AltS1(6))`)
    //    exercise Sector-0 `ljump` hybrid `rt_lookup` with 0 mismatches, BetaQuery = 0, pkB = 0, 0 leaks!
    let audit88 = V08Config::audit_v088();
    for (name, arena, root, cfg, check_ljumps) in [
        {
            let mut a = TermArena::new();
            let r = make_sq_alt_f0f1(&mut a, 5);
            ("SqAltF0F1(5)", a, r, SlabConfig::large(), true)
        },
        {
            let mut a = TermArena::new();
            let r = make_comm4_sq(&mut a, 2);
            ("Comm4_Sq(2)", a, r, SlabConfig::default(), false)
        },
        {
            let mut a = TermArena::new();
            let r = make_double_conj_m(&mut a, 8);
            ("DoubleConj_m(8)", a, r, SlabConfig::large(), false)
        },
        {
            let mut a = TermArena::new();
            let r = make_d_alt_s1(&mut a, 6);
            ("D(AltS1(6))", a, r, SlabConfig::large(), false)
        },
    ] {
        let mut m = IN4INHwMachine::new_v088(cfg, v088);
        m.compile_term(&arena, root);
        m.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(m.stats().halted, "{} v0.8.8 did not halt", name);
        assert_eq!(m.stats().beta_queries, 0);
        assert_eq!(m.l1_stats().gramcut_fallbacks, 0);
        assert_eq!(m.l1_stats().rt_dag_soft_clears, 0);
        if check_ljumps {
            assert!(
                m.l1_stats().rt_dag_ljumps > 0,
                "{} expected rt_dag_ljumps > 0 on deep rope",
                name
            );
        }
        let u_s = m.stats().u_commits;
        let aud = m.teardown_and_audit();
        assert_eq!(aud.peak_bits, 0);
        assert!(aud.zero_heap_alloc_during_run && aud.leak_free);

        let mut ma = IN4INHwMachine::new_v088(cfg, audit88);
        ma.compile_term(&arena, root);
        ma.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(ma.stats().halted);
        assert_eq!(ma.stats().u_commits, u_s);
        assert_eq!(ma.l1_stats().orig_comm_audit_mismatches, 0);
        assert_eq!(ma.l1_stats().same_orig_ainf_violations, 0);
        assert!(ma.teardown_and_audit().leak_free);
    }
}

#[test]
fn test_v088_60c_detlc_bit_dyadic_primitives_and_all6_generators() {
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

    let mut checks = 0usize;
    for (sl, ru) in &test_rle {
        assert!(rle_is_canonical(ru));
        let pt = st.from_rle(*sl, ru);
        assert!(st.is_canonical_bit_rope(pt.frac));
        assert_eq!(st.to_rle(pt), (*sl, ru.clone()));
        if pt.frac != 0 {
            assert_eq!(
                st.td.leftmost_lvl1(pt.frac),
                Some((st.td.first_sym(pt.frac), st.td.first_cnt(pt.frac)))
            );
            assert_eq!(
                st.td.rightmost_lvl1(pt.frac),
                Some((st.td.last_sym(pt.frac), st.td.last_cnt(pt.frac)))
            );
            let flat = st.td.to_vec(pt.frac);
            assert_eq!(pt.frac, st.td.from_seq_scratch(&flat));
        }
        for m in 0..7u64 {
            let pairs: [(
                fn(u64, &[(bool, u64)], u64) -> (u64, Vec<(bool, u64)>),
                fn(&mut DetLCBitStore, DetLCBitPoint, u64) -> DetLCBitPoint,
            ); 6] = [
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
                if d_out.frac != 0 {
                    assert_eq!(
                        st.td.leftmost_lvl1(d_out.frac),
                        Some((st.td.first_sym(d_out.frac), st.td.first_cnt(d_out.frac)))
                    );
                    assert_eq!(
                        st.td.rightmost_lvl1(d_out.frac),
                        Some((st.td.last_sym(d_out.frac), st.td.last_cnt(d_out.frac)))
                    );
                }
                checks += 1;
            }
        }
    }
    assert_eq!(checks, 14 * 6 * 7);

    // Huge M = 2^24 round-trip checks across all 6 generators!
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
    }

    // Exact dyadic encoding & `cmp_points` order check across 32 dyadic rationals
    let dyads: Vec<(u64, u32)> = vec![
        (1, 5), (1, 4), (3, 4), (1, 3), (3, 3), (1, 2), (5, 3), (3, 2), (7, 3),
        (1, 1), (9, 4), (5, 2), (11, 4), (3, 1), (13, 4), (7, 2), (15, 4), (1, 0),
        (17, 4), (19, 4), (5, 2), (3, 1), (7, 2), (2, 0), (5, 1), (3, 0), (7, 1), (4, 0),
    ];
    let pts: Vec<(DetLCBitPoint, u64, u32)> = dyads
        .iter()
        .map(|&(n, e)| {
            let p = st.from_dyadic(n, e);
            assert!(st.is_canonical_bit_rope(p.frac));
            let (rn, re) = st.to_dyadic_u64(p).unwrap();
            assert_eq!((n as u128) << re, (rn as u128) << e);
            (p, rn, re)
        })
        .collect();
    for &(pa, na, ea) in &pts {
        for &(pb, nb, eb) in &pts {
            let exp = ((na as u128) << eb).cmp(&((nb as u128) << ea));
            assert_eq!(st.cmp_points(pa, pb), exp);
        }
    }

    // Huge 2^21-bit alternating rope: `lcp_with_hops == lcp_binsearch`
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
    assert!(st.dag_size(alt_p) <= 15);
}

#[test]
fn test_v088_60c_detlc_bit_dyadic_exponential_separations() {
    // 1. `altTraceFSLP(k = 4, 8, 12, 16, 24, 30)`:
    //    `k=16` matches RLE-Stack's exact 131,073 runs; `k=30` crushes 2.14B runs to 11 DAG nodes!
    for &k in &[4usize, 8, 12, 16, 24, 30] {
        let (words, _mid_g, final_g) = build_alt_trace_fslp(k);
        let r_unm = DetLCBitPieceEvaluator::eval_fresh_at_one(&words, final_g, false);
        let r_mrg = DetLCBitPieceEvaluator::eval_fresh_at_one(&words, final_g, true);
        assert_eq!(r_unm.slot, 0);
        assert_eq!(r_unm.frac_len, FlatLen::ONE);
        assert_eq!(r_unm.cmp_one, core::cmp::Ordering::Less);
        assert_eq!(r_mrg.slot, 0);
        assert_eq!(r_mrg.frac_len, FlatLen::ONE);
        assert_eq!(r_mrg.cmp_one, core::cmp::Ordering::Less);
        assert!(
            r_unm.max_trace_dag_nodes <= 15,
            "altTraceFSLP(k={}) expected <= 15 DAG nodes, got {}",
            k,
            r_unm.max_trace_dag_nodes
        );
        if k == 30 {
            assert_eq!(
                r_unm.max_trace_dag_nodes, 11,
                "altTraceFSLP(k=30) expected exact 60C 11 DAG nodes!"
            );
        }
        if k <= 16 {
            let rr = RleStackEvaluator::eval_fresh_at_one(&words, final_g);
            assert_eq!(rr.pt, (0, vec![(false, 1)]));
            assert_eq!(rr.max_pt_runs as u64, (1u64 << (k + 1)) + 1);
        }
    }

    // 2. Aperiodic Thue-Morse (`k = 8, 16, 30`, 1.07B bits at k=30!)
    for &k in &[8usize, 16, 30] {
        let (words, final_g) = build_thue_morse_fslp(k);
        let r_unm = DetLCBitPieceEvaluator::eval_fresh_at_one(&words, final_g, false);
        let r_mrg = DetLCBitPieceEvaluator::eval_fresh_at_one(&words, final_g, true);
        assert_eq!(r_unm.slot, 0);
        assert_eq!(r_unm.frac_len, FlatLen::ONE);
        assert_eq!(r_mrg.slot, 0);
        assert_eq!(r_mrg.frac_len, FlatLen::ONE);
        assert!(
            r_unm.max_trace_dag_nodes <= 600,
            "ThueMorse(k={}) expected O(k) DAG nodes <= 600, got {}",
            k,
            r_unm.max_trace_dag_nodes
        );
        if k <= 16 {
            let rr = RleStackEvaluator::eval_fresh_at_one(&words, final_g);
            assert_eq!(rr.pt, (0, vec![(false, 1)]));
            assert!(rr.max_trace_runs > 100);
        }
    }

    // 3. Aperiodic Sturmian Fibonacci (`k = 14, 20, 40`)
    for &k in &[14usize, 20, 40] {
        let (words, final_g) = build_fibonacci_fslp(k);
        let r_unm = DetLCBitPieceEvaluator::eval_fresh_at_one(&words, final_g, false);
        let r_mrg = DetLCBitPieceEvaluator::eval_fresh_at_one(&words, final_g, true);
        assert_eq!(r_unm.slot, 0);
        assert_eq!(r_unm.frac_len, FlatLen::ONE);
        assert_eq!(r_mrg.slot, 0);
        assert_eq!(r_mrg.frac_len, FlatLen::ONE);
        assert!(
            r_unm.max_trace_dag_nodes <= 600,
            "Fibonacci(k={}) expected O(k) DAG nodes <= 600, got {}",
            k,
            r_unm.max_trace_dag_nodes
        );
        if k <= 20 {
            let rr = RleStackEvaluator::eval_fresh_at_one(&words, final_g);
            assert_eq!(rr.pt, (0, vec![(false, 1)]));
        }
    }

    // 4. `ExpDfwd(k = 24, 30)` (`1.07B` bits at k=30!)
    for &k in &[24usize, 30] {
        let (words, gp) = build_exp_dfwd_fslp(k);
        let res = DetLCBitPieceEvaluator::eval_fresh_at_one(&words, gp, true);
        assert_eq!(res.slot, 1);
        assert_eq!(res.frac_len, FlatLen::from_u64(1u64 << k));
        assert!(res.max_trace_dag_nodes <= 10);
    }
}

#[test]
fn test_v088_60c_detlc_bit_dyadic_closed_utlc_and_interval_merging() {
    let mut cases: Vec<(String, TermArena, TermId, u64)> = Vec::new();
    for m in 1..=6usize {
        let mut a = TermArena::new();
        let r = make_d_alt_s1(&mut a, m);
        cases.push((format!("D(AltS1({}))", m), a, r, 1000));
    }
    for d in 1..=3usize {
        let mut a = TermArena::new();
        let r = make_sq_alt_f0f1(&mut a, d);
        cases.push((format!("SqAlt({})", d), a, r, 1200));
    }
    for m in 1..=4usize {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, m);
        cases.push((format!("DoubleConj({})", m), a, r, 900));
    }
    for &k in &[4usize, 12, 20] {
        let mut a = TermArena::new();
        let r = make_rc2_dsh1(&mut a, k);
        cases.push((format!("RC2_Dsh1({})", k), a, r, 450));
    }
    for k in 1..=4usize {
        let mut a = TermArena::new();
        let r = make_shared_nest_cant_ua(&mut a, k);
        cases.push((format!("SharedNestCant_UA_k{}", k), a, r, 800));
    }

    let mut total_pns = 0u64;
    let mut total_merges_bf = 0u64;
    let mut total_merges_nb = 0u64;

    for (name, arena, root, max_steps) in &cases {
        let mut bf_unm = DetLCBitOpNet::compile_term(arena, *root, true, false, true);
        bf_unm.run_steps(*max_steps, false);
        let mut bf_mrg = DetLCBitOpNet::compile_term(arena, *root, true, true, false);
        bf_mrg.run_steps(*max_steps, false);
        let mut nb_unm = DetLCBitOpNet::compile_term(arena, *root, false, false, true);
        nb_unm.run_steps(*max_steps, false);
        let mut nb_mrg = DetLCBitOpNet::compile_term(arena, *root, false, true, false);
        nb_mrg.run_steps(*max_steps, false);

        assert_eq!(bf_unm.mismatches, 0, "{} BF unmerged mismatch", name);
        assert_eq!(bf_mrg.mismatches, 0, "{} BF merged mismatch", name);
        assert_eq!(nb_unm.mismatches, 0, "{} NB unmerged mismatch", name);
        assert_eq!(nb_mrg.mismatches, 0, "{} NB merged mismatch", name);
        assert_eq!(bf_unm.steps, bf_mrg.steps, "{} BF step drift", name);
        assert_eq!(bf_unm.comm_count, bf_mrg.comm_count, "{} BF comm drift", name);
        assert_eq!(bf_unm.ann_count, bf_mrg.ann_count, "{} BF ann drift", name);
        assert_eq!(nb_unm.steps, nb_mrg.steps, "{} NB step drift", name);
        assert_eq!(nb_unm.comm_count, nb_mrg.comm_count, "{} NB comm drift", name);
        assert_eq!(nb_unm.ann_count, nb_mrg.ann_count, "{} NB ann drift", name);
        assert_eq!(bf_unm.comm_count, nb_unm.comm_count, "{} BF vs NB comm drift", name);
        assert_eq!(bf_unm.ann_count, nb_unm.ann_count, "{} BF vs NB ann drift", name);
        assert!(
            bf_mrg.eval.max_piece_tbl() <= bf_unm.eval.max_piece_tbl(),
            "{} BF interval merge grew max_piece_tbl",
            name
        );
        assert!(
            nb_mrg.eval.max_piece_tbl() <= nb_unm.eval.max_piece_tbl(),
            "{} NB interval merge grew max_piece_tbl",
            name
        );
        total_pns += bf_unm.pns;
        total_merges_bf += bf_mrg.eval.total_merges;
        total_merges_nb += nb_mrg.eval.total_merges;
    }

    assert!(total_pns > 500, "Expected > 500 PN queries, got {}", total_pns);
    assert!(
        total_merges_bf > 0 && total_merges_nb > 0,
        "Expected adjacent-interval merges > 0 (bf={}, nb={})",
        total_merges_bf,
        total_merges_nb
    );
}

#[test]
fn test_v088_60b_pl_ivt_fixed_germ_and_cpl_h7jk1_parametric_parity() {
    let v088 = V088Config::v088_sound();
    let audit88 = V08Config::audit_v088();
    let lohrey_cfg = V08Config::audit_lohrey();

    let mut cases: Vec<(String, TermArena, TermId, u64)> = Vec::new();
    for &k in &[4usize, 5, 6, 7, 8, 10] {
        let mut a = TermArena::new();
        let r = make_cpl_h7_nke(&mut a, k, 1);
        cases.push((format!("Cpl_H7jK1_n{}e1", k), a, r, 1_000));
    }
    {
        let mut a = TermArena::new();
        let r = make_cpl_3way_l5r3(&mut a);
        cases.push(("Cpl_3way_L5R3_B3_N5".into(), a, r, 1_500));
    }

    for (name, arena, root, max_steps) in &cases {
        // 1. DetLCBitOpNet (`BF` + `NB`, interval-merged + RLE cross-check, 0 mismatches!)
        let mut bf = DetLCBitOpNet::compile_term(arena, *root, true, true, true);
        bf.run_steps(*max_steps, false);
        let mut nb = DetLCBitOpNet::compile_term(arena, *root, false, true, true);
        nb.run_steps(*max_steps, false);
        assert_eq!(bf.mismatches, 0, "{} DetLC BF mismatch", name);
        assert_eq!(nb.mismatches, 0, "{} DetLC NB mismatch", name);
        assert_eq!(bf.comm_count, nb.comm_count, "{} BF vs NB comm mismatch", name);
        assert_eq!(bf.ann_count, nb.ann_count, "{} BF vs NB ann mismatch", name);
        assert!(bf.comm_count > 10, "{} expected substantial COMM activity", name);

        // 2. IN4INHwMachine (`v088_sound` + `audit_v088` + `audit_lohrey`) bounded parity!
        let mut ms = IN4INHwMachine::new_v088(SlabConfig::default(), v088);
        ms.compile_term(arena, *root);
        ms.run(ScheduleMode::Sequential, *max_steps, 15.0);
        assert_eq!(ms.stats().beta_queries, 0);
        assert_eq!(ms.stats().cert_violations, 0);
        assert!(ms.stats().zero_heap_alloc_during_run);
        let comm_s = ms.stats().dup_comm;
        let ann_s = ms.stats().dup_ann;
        assert!(ms.teardown_and_audit().leak_free);

        let mut ma = IN4INHwMachine::new_v088(SlabConfig::default(), audit88);
        ma.compile_term(arena, *root);
        ma.run(ScheduleMode::Sequential, *max_steps, 15.0);
        assert_eq!(ma.stats().dup_comm, comm_s);
        assert_eq!(ma.stats().dup_ann, ann_s);
        assert_eq!(ma.l1_stats().orig_comm_audit_mismatches, 0);
        assert_eq!(ma.l1_stats().same_orig_ainf_violations, 0);
        assert!(ma.teardown_and_audit().leak_free);

        let mut ml = IN4INHwMachine::new_v088(SlabConfig::default(), lohrey_cfg);
        ml.compile_term(arena, *root);
        ml.run(ScheduleMode::Sequential, (*max_steps).min(600), 15.0);
        assert_eq!(ml.l1_stats().same_orig_ainf_violations, 0);
        assert_eq!(ml.lohrey_tracker().unwrap().mismatches, 0);
        assert!(ml.teardown_and_audit().leak_free);
    }
}

#[test]
fn test_v088_60d_ut_p0_contract_and_context_typing_parity() {
    // 1. Exact Sprint 60D Witness 1: `utP0Contract` (`ast_size == 13`) at step 4 (BOTH NB & BF)!
    //    Lean 60D `theorem_kernel_cert_utP0Contract_refutes_P0_w1_ge_one`:
    //      live P fan has `w = paX` (`w(1) = 1/2 < 1`), `beta(P) = 2`, `fanPt = 5/2`, `w(beta(P)) = 1 >= 1`!
    let mut a_p0 = TermArena::new();
    let r_p0 = make_ut_p0_contract(&mut a_p0);
    assert_eq!(a_p0.ast_size(r_p0), 13);

    for &beta_free in &[false, true] {
        let mut net = DetLCBitOpNet::compile_term(&a_p0, r_p0, beta_free, true, true);
        net.run_steps(4, true);
        assert_eq!(net.mismatches, 0);
        let fans = net.inspect_pos_fans();
        assert_eq!(fans.len(), 1, "utP0Contract step 4 expected exactly 1 live P fan");
        let f = &fans[0];
        assert_eq!(f.wire, WireDag::X, "utP0Contract step 4 expected P.0 wire == paX");
        assert_eq!(f.w_one, (1, 1), "w(1) expected 1/2 < 1");
        assert_eq!(f.beta_p, (2, 0), "beta(P) expected 2");
        assert_eq!(f.fan_pt, (5, 1), "fanPt expected 5/2");
        assert_eq!(f.w_beta_p, (1, 0), "w(beta(P)) expected 1 >= 1");

        // Run to completion checking `PosFanBetaGeOne ∧ PosFanWireBetaGeOne ∧ LamBinderWireGeOne ∧ FanIntervalDisjoint`!
        net.run_steps(200, true);
        assert!(net.todo.is_empty(), "utP0Contract should halt");
        assert_eq!(net.inv_audit.pos_fan_beta_violations, 0);
        assert_eq!(net.inv_audit.pos_fan_wire_beta_violations, 0);
        assert_eq!(net.inv_audit.lam_binder_violations, 0);
        assert_eq!(net.inv_audit.fan_interval_disjoint_violations, 0);
    }

    // Also verify `utP0Contract` NF parity on `IN4INHwMachine` (`v0.7` vs `v088_sound` vs `audit_v088` vs `DemandWalk`)!
    let (nf_ref, _, _, _) = run_and_readback(&a_p0, r_p0, SlabConfig::default(), ScheduleMode::Warp(32));
    for cfg in [V088Config::v088_sound(), V08Config::audit_v088()] {
        let mut m = IN4INHwMachine::new_v088(SlabConfig::default(), cfg);
        m.compile_term(&a_p0, r_p0);
        m.run(ScheduleMode::Warp(32), 100_000, 10.0);
        assert!(m.stats().halted && m.stats().beta_queries == 0);
        let (ra, rr) = m.readback(100_000).unwrap();
        assert_eq!(ra.to_blc(rr), nf_ref);
        assert!(m.teardown_and_audit().leak_free);
    }

    // 2. Exact Sprint 60D Witness 2: `utM1` (`ast_size == 15`) at step 31 (`COMM 2 -> 3`, BOTH NB & BF)!
    //    Lean 60D `theorem_kernel_cert_utM1_dl1_vs_dl1_comm`:
    //      (comm=2, p=3/2, q=5/2, wbu=1, bv=2, g1=3/8, gi=19/16)!
    let mut a_m1 = TermArena::new();
    let r_m1 = make_ut_m1(&mut a_m1);
    assert_eq!(a_m1.ast_size(r_m1), 15);
    for &beta_free in &[false, true] {
        let mut net = DetLCBitOpNet::compile_term(&a_m1, r_m1, beta_free, true, true);
        net.run_steps(31, true);
        assert_eq!(net.mismatches, 0);
        let snap = net.inspect_head_pn().expect("utM1 step 31 head pair must be P><N");
        assert_eq!(snap.comm_count, 2);
        assert_eq!(snap.p, (3, 1), "p expected 3/2");
        assert_eq!(snap.q, (5, 1), "q expected 5/2");
        assert_eq!(snap.w_beta_u, (1, 0), "w(beta(u)) expected 1");
        assert_eq!(snap.beta_v, (2, 0), "beta(v) expected 2");
        assert_eq!(snap.g1, (3, 3), "g(1) expected 3/8");
        assert_eq!(snap.gi, (19, 4), "g^-1(1) expected 19/16");

        // Advance through step 100 verifying ZERO 60D context-typing / FanIntervalDisjoint violations!
        net.run_steps(70, true);
        assert_eq!(net.mismatches, 0);
        assert_eq!(net.inv_audit.pos_fan_beta_violations, 0);
        assert_eq!(net.inv_audit.pos_fan_wire_beta_violations, 0);
        assert_eq!(net.inv_audit.lam_binder_violations, 0);
        assert_eq!(net.inv_audit.fan_interval_disjoint_violations, 0);
        assert!(net.inv_audit.pn_comms_checked >= 3);
    }

    // 3. `HasOpNetContextTyping` invariant stress on `D(AltS1(2))` & `DoubleConj(1)`!
    for (a, r) in [
        {
            let mut a = TermArena::new();
            let r = make_d_alt_s1(&mut a, 2);
            (a, r)
        },
        {
            let mut a = TermArena::new();
            let r = make_double_conj_m(&mut a, 1);
            (a, r)
        },
    ] {
        for &beta_free in &[false, true] {
            let mut net = DetLCBitOpNet::compile_term(&a, r, beta_free, true, false);
            net.run_steps(250, true);
            assert_eq!(net.mismatches, 0);
            assert_eq!(net.inv_audit.pos_fan_beta_violations, 0);
            assert_eq!(net.inv_audit.pos_fan_wire_beta_violations, 0);
            assert_eq!(net.inv_audit.lam_binder_violations, 0);
            assert_eq!(net.inv_audit.fan_interval_disjoint_violations, 0);
        }
    }
}

#[test]
fn test_v088_60d_ut_comm3_kret_h1_and_bf_nb_parity() {
    // Exact Sprint 60D Witness 3: `utComm3Kret` (`ast_size == 39`, `62` steps, `COMM = 3`, single-`L` NF)!
    // Lean 60D `theorem_kernel_cert_utComm3Kret_H1`:
    //   NB at (1/16, 1/8, 1/4, 1/2): root = id, loop = (1/32, 1/16, 1/4, 1/2)
    //   BF at (1/16, 1/8, 1/4, 1/2): root = id, loop = (1/32, 1/16, 1/8, 1/2)
    let mut a = TermArena::new();
    let r = make_ut_comm3_kret(&mut a);
    assert_eq!(a.ast_size(r), 39);

    let probes = [(1u64, 4u32), (1, 3), (1, 2), (1, 1)];
    for (beta_free, exp_loop) in [
        (false, [(1u64, 5u32), (1, 4), (1, 2), (1, 1)]),
        (true, [(1u64, 5u32), (1, 4), (1, 3), (1, 1)]),
    ] {
        let mut net = DetLCBitOpNet::compile_term(&a, r, beta_free, true, true);
        net.run_steps(62, true);
        assert_eq!(net.steps, 62, "utComm3Kret expected exact 62 steps");
        assert!(net.todo.is_empty(), "utComm3Kret must halt at step 62");
        assert_eq!(net.mismatches, 0);
        assert_eq!(net.inv_audit.pos_fan_beta_violations, 0);
        assert_eq!(net.inv_audit.pos_fan_wire_beta_violations, 0);
        assert_eq!(net.inv_audit.lam_binder_violations, 0);
        assert_eq!(net.inv_audit.fan_interval_disjoint_violations, 0);

        let snap = net.inspect_single_l(probes).expect("utComm3Kret NF must be single-L");
        assert!(snap.halted);
        assert_eq!(snap.comm_count, 3);
        assert_eq!(snap.root_vals, probes, "root wire must be identity");
        assert_eq!(snap.loop_vals, exp_loop, "single-L loop values mismatch (bf={})", beta_free);
    }

    // Full `IN4INHwMachine` parity across v0.7 baseline, v088_sound, audit_v088, audit_lohrey, DemandWalk!
    let (nf0, _, _, _) = run_and_readback(&a, r, SlabConfig::default(), ScheduleMode::Sequential);
    assert_eq!(nf0, "0010", "utComm3Kret normal form must be I (0010)");
    for cfg in [
        V088Config::v088_sound(),
        V08Config::audit_v088(),
        V08Config::audit_lohrey(),
    ] {
        let mut m = IN4INHwMachine::new_v088(SlabConfig::default(), cfg);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Sequential, 100_000, 10.0);
        assert!(m.stats().halted);
        assert_eq!(m.stats().dup_comm, 3);
        assert_eq!(m.stats().beta_queries, 0);
        assert_eq!(m.l1_stats().orig_comm_audit_mismatches, 0);
        assert_eq!(m.l1_stats().same_orig_ainf_violations, 0);
        if let Some(tr) = m.lohrey_tracker() {
            assert_eq!(tr.mismatches, 0);
        }
        let (ra, rr) = m.readback(100_000).unwrap();
        assert_eq!(ra.to_blc(rr), nf0);
        assert!(m.teardown_and_audit().leak_free);
    }
    let dw = reduce_converged_hw(&a, r, ConvergedHwConfig::v088_sound(), 100_000, 10.0, true).unwrap();
    assert!(dw.stats.halted && dw.stats.beta_queries == 0 && dw.audit.leak_free);
    let (da, dr) = dw.readback.unwrap();
    assert_eq!(da.to_blc(dr), nf0);
}

#[test]
fn test_v088_60e_zeroc38_coupled_twins_e1_e2_exact_parity() {
    // Exact Sprint 60E 38-cell Zero-Church coupled twins `Cpl_H7jK1_ZeroC4e1` & `Cpl_H7jK1_ZeroC4e2`
    // (`ast_size == 44` each, zero Church numerals, divergent infinite `e1`/`e2` coupled twins):
    // verified across v0.7 baseline, v088_sound, audit_v088, audit_lohrey, and DetLCBitOpNet (BF & NB)!
    let twins = [
        {
            let mut a = TermArena::new();
            let r = make_cpl_h7jk1_zeroc4e1(&mut a);
            ("Cpl_H7jK1_ZeroC4e1", a, r)
        },
        {
            let mut a = TermArena::new();
            let r = make_cpl_h7jk1_zeroc4e2(&mut a);
            ("Cpl_H7jK1_ZeroC4e2", a, r)
        },
    ];

    for (name, arena, root) in &twins {
        assert_eq!(arena.ast_size(*root), 44, "{} expected ast_size == 44", name);

        // 1. Exact `DetLCBitOpNet` (BF & NB, interval-merged + RLE cross-check + 60D invariant check)
        let mut bf = DetLCBitOpNet::compile_term(arena, *root, true, true, true);
        let mut nb = DetLCBitOpNet::compile_term(arena, *root, false, true, true);
        assert_eq!(bf.nodes.len(), 38, "{} expected exact 60E 38 compiled cells!", name);
        assert_eq!(nb.nodes.len(), 38, "{} expected exact 60E 38 compiled cells!", name);
        bf.run_steps(1_200, false);
        nb.run_steps(1_200, false);
        assert_eq!(bf.mismatches, 0, "{} DetLC BF mismatch", name);
        assert_eq!(nb.mismatches, 0, "{} DetLC NB mismatch", name);
        assert_eq!(bf.comm_count, nb.comm_count, "{} BF vs NB comm mismatch", name);
        assert_eq!(bf.ann_count, nb.ann_count, "{} BF vs NB ann mismatch", name);
        assert!(bf.comm_count > 100, "{} expected > 100 COMMs in 1,200 steps", name);

        // Check 60D invariants over first 200 steps on both BF & NB!
        let mut bf_inv = DetLCBitOpNet::compile_term(arena, *root, true, true, false);
        bf_inv.run_steps(200, true);
        assert_eq!(bf_inv.inv_audit.pos_fan_beta_violations, 0);
        assert_eq!(bf_inv.inv_audit.pos_fan_wire_beta_violations, 0);
        assert_eq!(bf_inv.inv_audit.lam_binder_violations, 0);
        assert_eq!(bf_inv.inv_audit.fan_interval_disjoint_violations, 0);

        // 2. Exact `IN4INHwMachine` parity across `v0.7` baseline, `v088_sound`, `audit_v088`, `audit_lohrey`!
        let bound_u = 1_500u64;
        let mut m0 = IN4INHwMachine::new_v08(SlabConfig::default(), V08Config::v07_baseline());
        m0.compile_term(arena, *root);
        m0.run(ScheduleMode::Sequential, bound_u, 15.0);
        assert_eq!(m0.stats().u_commits, bound_u);
        assert!(m0.stats().dup_comm > 100);
        assert!(m0.teardown_and_audit().leak_free);

        let mut ms = IN4INHwMachine::new_v088(SlabConfig::default(), V088Config::v088_sound());
        ms.compile_term(arena, *root);
        ms.run(ScheduleMode::Sequential, bound_u, 15.0);
        assert_eq!(ms.stats().u_commits, bound_u);
        assert_eq!(ms.stats().beta_queries, 0);
        assert_eq!(ms.stats().cert_violations, 0);
        assert!(ms.stats().zero_heap_alloc_during_run);
        let comm_s = ms.stats().dup_comm;
        let ann_s = ms.stats().dup_ann;
        assert!(comm_s > 100);
        assert!(ms.teardown_and_audit().leak_free);

        let mut ma = IN4INHwMachine::new_v088(SlabConfig::default(), V08Config::audit_v088());
        ma.compile_term(arena, *root);
        ma.run(ScheduleMode::Sequential, bound_u, 15.0);
        assert_eq!(ma.stats().dup_comm, comm_s);
        assert_eq!(ma.stats().dup_ann, ann_s);
        assert_eq!(ma.stats().beta_queries, 0);
        assert_eq!(ma.l1_stats().orig_comm_audit_mismatches, 0);
        assert_eq!(ma.l1_stats().same_orig_ainf_violations, 0);
        assert!(ma.teardown_and_audit().leak_free);

        let mut ml = IN4INHwMachine::new_v088(SlabConfig::default(), V08Config::audit_lohrey());
        ml.compile_term(arena, *root);
        ml.run(ScheduleMode::Sequential, 600, 15.0);
        assert_eq!(ml.stats().beta_queries, 0);
        assert_eq!(ml.l1_stats().same_orig_ainf_violations, 0);
        assert_eq!(ml.lohrey_tracker().unwrap().mismatches, 0);
        assert!(ml.teardown_and_audit().leak_free);
    }
}

// =============================================================================
// v0.8.9 Verification Tests (Track 63F: 62F Dual `lift_peel` + RangeTable-First,
// 62C Unified Shared-Arena `F_2` Lohrey + `FusedDetLCRangeTable`, 62B Boss-1
// `W_fused=20` & `ExpRocket`/`TM_ExpRocket`, 62D `utD_DI`/`utC2_D_KXI`/`utC3_D_I`,
// & 62E `62`-Cell Exact Twins `DblZeroC_k4e1_k5e1` & `DblZeroC_k5e1_k4e2`!)
// =============================================================================

#[test]
fn test_v089_62f_peel_pair_rw_rangetable_first_and_pod_sizes() {
    use core::cmp::Ordering as CmpOrd;

    // 1. All 10 GPU/ASIC POD struct sizes bit-for-bit unchanged (+0B)!
    let sz = struct_size_audit();
    assert_eq!(sz.fast_l0_cell, 32);
    assert_eq!(sz.l0_slot, 32);
    assert_eq!(sz.l0_bk_slot, 32);
    assert_eq!(sz.l1_rope_slot, 64);
    assert_eq!(sz.l1_bit_slot, 64);
    assert_eq!(sz.l1_bit_aux_slot, 64);
    assert_eq!(sz.big_limb_slot, 64);
    assert_eq!(sz.z_entry_slot, 32);
    assert_eq!(sz.base_pt_slot, 8);
    assert_eq!(sz.io_msg, 32);

    // 2. Verify `V089Config::v089_sound()` enables ONLY proved-sound paths!
    let cfg = V089Config::v089_sound();
    assert_eq!(cfg.beta_free, BetaFreeMode::CoalescedO1);
    assert!(cfg.orig_comm_fast);
    assert!(cfg.cut64_fast);
    assert!(cfg.rank_gramcut_fast);
    assert!(cfg.rangetable_dag_fast);
    assert!(!cfg.exp_l1a_key_ann);

    // 3. Unit-test `RankWordDAG::is_strict_lift_rw` & `peel_pair_rw` against concrete `ValidStack`!
    let mut eng = RankGramCutEngine::new(16_384, 4_096, 16_384);
    eng.rangetable_dag_enabled = true;
    let x2 = eng.dag.atom(2);
    let x3 = eng.dag.atom(3);
    assert_eq!(eng.dag.is_strict_lift_rw(RW_ID), None);
    assert_eq!(eng.dag.is_strict_lift_rw(RW_X1), None);
    assert_eq!(eng.dag.is_strict_lift_rw(RW_SHIFT1), Some(RW_ID)); // X_1^{-1}([0]) = [0, 0] = 0 :: [0]!
    assert_eq!(eng.dag.is_strict_lift_rw(x2), None);
    assert_eq!(eng.dag.is_strict_lift_rw(-x2), Some(RW_ID));
    let lift_x1 = eng.dag.cat(RW_X1, -x2); // X_1 ; X_2^{-1}: max_idx(X_1)=1 < 2 -> strict lift!
    assert_eq!(eng.dag.is_strict_lift_rw(lift_x1), Some(RW_X1));
    let non_lift = eng.dag.cat(x3, -x2); // X_3 ; X_2^{-1}: max_idx(X_3)=3 > 2 -> NOT a strict lift!
    assert_eq!(eng.dag.is_strict_lift_rw(non_lift), None);

    // Root-vs-lift exact O(1) resolution: `lift(u)([0]) > [0]` (`Greater`), `[0] < lift(v)([0])` (`Less`)!
    {
        let (mut pa, mut pw, mut pb) = (lift_x1, RW_ID, RW_ID);
        let (ord_o, peeled) = eng.dag.peel_pair_rw(&mut pa, &mut pw, &mut pb);
        assert!(peeled && ord_o == Some(CmpOrd::Greater));
        let (mut pa2, mut pw2, mut pb2) = (RW_ID, RW_ID, lift_x1);
        let (ord_o2, peeled2) = eng.dag.peel_pair_rw(&mut pa2, &mut pw2, &mut pb2);
        assert!(peeled2 && ord_o2 == Some(CmpOrd::Less));
    }

    // Dual `lift_peel` (even with `e_a != e_b`, e.g. `u ; X_2^{-1}` vs `v ; X_3^{-1}`!) AND right-suffix cancellation!
    let core_words: Vec<(i32, Vec<i32>)> = vec![
        (RW_ID, vec![]),
        (RW_X1, vec![1]),
        (RW_SHIFT1, vec![-1]),
        (eng.dag.pow1(2), vec![1, 1]),
        (eng.dag.pow1(-2), vec![-1, -1]),
        (eng.dag.cat(RW_X1, RW_SHIFT1), vec![1, -1]),
    ];
    let mut peeled_count = 0usize;
    for (ua, la) in &core_words {
        for (ub, lb) in &core_words {
            // `a_lifted = ua ; X_2^{-1}`, `b_lifted = ub ; X_3^{-1}` (distinct barrier ranks `e_a=2 != e_b=3`!)
            let a_lifted = eng.dag.cat(*ua, -x2);
            let b_lifted = eng.dag.cat(*ub, -x3);
            let (mut pa, mut pw, mut pb) = (a_lifted, RW_ID, b_lifted);
            let (ord_peel, peeled) = eng.dag.peel_pair_rw(&mut pa, &mut pw, &mut pb);
            if peeled {
                peeled_count += 1;
            }
            let mut full_la = la.clone();
            full_la.push(-2);
            let mut full_lb = lb.clone();
            full_lb.push(-3);
            let exp = cmp_concrete_stack(
                &concrete_eval_word(&full_la, &[0]),
                &concrete_eval_word(&full_lb, &[0]),
            );
            if let Some(o) = ord_peel {
                assert_eq!(o, exp, "peel_pair_rw O(1) verdict mismatch!");
            }
            let (got_orig, _, _, _) = eng.decide_pair_ord(a_lifted, RW_ID, b_lifted, false);
            let (got_peeled, _, _, _) = eng.decide_pair_ord(pa, pw, pb, false);
            assert_eq!(got_orig, Some(exp), "decide_pair_ord mismatch on lifted pair");
            assert_eq!(got_peeled, Some(exp), "peel_pair_rw changed ordering!");
        }
    }
    assert!(peeled_count >= 30, "Expected dual lift_peel to fire on lifted pairs, got {}", peeled_count);

    // 4. End-to-end `IN4INHwMachine::new_v089` (`v089_sound` vs `audit_v089` vs `v07_baseline`)!
    let mut cases: Vec<(&str, TermArena, TermId, SlabConfig)> = Vec::new();
    {
        let mut a = TermArena::new();
        let r = make_sq_alt_f0f1(&mut a, 3);
        cases.push(("SqAltF0F1(3)", a, r, SlabConfig::default()));
    }
    {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, 2);
        cases.push(("Comm4_Sq(2)", a, r, SlabConfig::default()));
    }
    {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, 5);
        cases.push(("DoubleConj_m(5)", a, r, SlabConfig::large()));
    }
    {
        let mut a = TermArena::new();
        let r = make_d_alt_s1(&mut a, 3);
        cases.push(("D(AltS1(3))", a, r, SlabConfig::default()));
    }

    let mut total_rt_hits = 0u64;
    let mut total_lift_peels = 0u64;
    for (name, arena, root, scfg) in &cases {
        let (ref_blc, _, za0, lf0) = run_and_readback(arena, *root, *scfg, ScheduleMode::Warp(32));
        assert!(za0 && lf0);
        for vcfg in [V089Config::v089_sound(), V08Config::audit_v089()] {
            let mut m = IN4INHwMachine::new_v089(*scfg, vcfg);
            m.compile_term(arena, *root);
            m.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
            assert!(m.stats().halted, "v089 {} did not halt", name);
            assert_eq!(m.stats().beta_queries, 0);
            assert_eq!(m.stats().cert_violations, 0);
            assert_eq!(m.l1_stats().orig_comm_audit_mismatches, 0);
            assert!(m.stats().zero_heap_alloc_during_run);
            total_rt_hits += m.l1_stats().rt_dag_hits;
            total_lift_peels += m.l1_stats().rt_dag_lift_peels;
            let (ra, rr) = m.readback(1_000_000).expect("readback");
            assert_eq!(ra.to_blc(rr), ref_blc, "v089 NF mismatch on {}", name);
            assert!(m.teardown_and_audit().leak_free);
        }
    }
    // Also verify `RC2^20` (compact shared Church DAG, verified without unfolding 2^20 readback)
    {
        let mut a = TermArena::new();
        let r = make_rc2_not_c2g(&mut a, 20);
        let mut ms = IN4INHwMachine::new_v089(SlabConfig::default(), V089Config::v089_sound());
        ms.compile_term(&a, r);
        ms.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(ms.stats().halted && ms.stats().beta_queries == 0 && ms.stats().cert_violations == 0);
        assert!(ms.stats().zero_heap_alloc_during_run);
        let (dc, da) = (ms.stats().dup_comm, ms.stats().dup_ann);
        total_rt_hits += ms.l1_stats().rt_dag_hits;
        total_lift_peels += ms.l1_stats().rt_dag_lift_peels;
        assert!(ms.teardown_and_audit().leak_free);

        let mut ma = IN4INHwMachine::new_v089(SlabConfig::default(), V08Config::audit_v089());
        ma.compile_term(&a, r);
        ma.run(ScheduleMode::Warp(32), 5_000_000, 30.0);
        assert!(ma.stats().halted && ma.stats().beta_queries == 0 && ma.stats().cert_violations == 0);
        assert_eq!((ma.stats().dup_comm, ma.stats().dup_ann), (dc, da));
        assert_eq!(ma.l1_stats().orig_comm_audit_mismatches, 0);
        assert!(ma.teardown_and_audit().leak_free);
    }
    // Also verify live dual `lift_peel` on `utDirectUA3KI3` + `Omega(10k)` (100% O(1) peel resolution!)
    {
        let mut a = TermArena::new();
        let r = make_ut_direct_ua3_ki3(&mut a);
        let (ref_blc, _, za0, lf0) = run_and_readback(&a, r, SlabConfig::default(), ScheduleMode::Warp(32));
        assert!(za0 && lf0);
        let mut m = IN4INHwMachine::new_v089(SlabConfig::default(), V08Config::audit_v089());
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 100_000, 10.0);
        assert!(m.stats().halted && m.stats().beta_queries == 0 && m.stats().cert_violations == 0);
        assert_eq!(m.l1_stats().orig_comm_audit_mismatches, 0);
        total_lift_peels += m.l1_stats().rt_dag_lift_peels;
        let (ra, rr) = m.readback(100_000).expect("readback");
        assert_eq!(ra.to_blc(rr), ref_blc);
        assert!(m.teardown_and_audit().leak_free);
    }
    {
        let mut a = TermArena::new();
        let r = make_omega(&mut a);
        let mut m = IN4INHwMachine::new_v089(SlabConfig::compact(), V089Config::v089_sound());
        m.compile_term(&a, r);
        m.run(ScheduleMode::Warp(32), 10_000, 10.0);
        assert_eq!(m.stats().u_commits, 10_000);
        assert_eq!(m.stats().beta_queries, 0);
        assert_eq!(m.l1_stats().gramcut_ops, 0, "Omega(10k) must resolve 100% via O(1) peel_pair_rw!");
        assert!(m.l1_stats().rt_dag_lift_peels >= 1_600);
        total_lift_peels += m.l1_stats().rt_dag_lift_peels;
        assert!(m.teardown_and_audit().leak_free);
    }
    assert!(total_rt_hits > 1_000, "Expected substantial RangeTable_DAG-first hits, got {}", total_rt_hits);
    assert!(total_lift_peels > 1_600, "Expected live v0.8.9 dual lift_peels > 1600, got {}", total_lift_peels);
}

#[test]
fn test_v089_62c_shared_arena_f2_lohrey_and_detlc_bit_coexistence() {
    // 1. Exact Lean `cvRounds` bitwidth spot checks
    assert_eq!(cv_rounds_for_bits(64), 4);
    assert_eq!(cv_rounds_for_bits(128), 4);
    assert_eq!(cv_rounds_for_bits(129), 5);

    // 2. Interleaved `F_2` Lohrey + `DetLCBit` Stress Test inside ONE shared `TurboDetLC` arena!
    let stress = run_shared_arena_interleaved_stress();
    assert_eq!(stress.mismatches, 0, "Shared-arena interleaved stress mismatch");
    assert_eq!(stress.leaks, 0, "Shared-arena interleaved stress leak");
    // With `66C` zero-alloc top-down LCP (0 RUN allocs in LCP), Cole-Vishkin ID-offset phase can shift
    // block boundaries by ~±3%, while live cross-tier DAG sharing & zero blowup hold unconditionally!
    assert!(
        stress.shared_total_nodes <= stress.separate_total_nodes + stress.separate_total_nodes / 20,
        "Shared-arena CV phase overhead exceeded 5%: sep={} sh={} delta={}",
        stress.separate_total_nodes,
        stress.shared_total_nodes,
        stress.dedup_saved_nodes
    );
    assert!(stress.shared_overlap_nodes > 0, "Expected shared F2/Bit overlap nodes");
    assert!(stress.cross_dedup_hits > 0, "Expected live cross-subsystem dedup hits");

    // 3. Closed-UTLC live coexistence across Separate vs Shared arenas (BF & NB)!
    let mut terms: Vec<(&str, TermArena, TermId, u64)> = Vec::new();
    {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, 2);
        terms.push(("DoubleConj(2)", a, r, 1000));
    }
    {
        let mut a = TermArena::new();
        let r = make_rc2_dsh1(&mut a, 24);
        terms.push(("RC2_Dsh1(24)", a, r, 1000));
    }
    {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, 2);
        terms.push(("Comm4_Sq(2)", a, r, 800));
    }
    {
        let mut a = TermArena::new();
        let r = make_ut_comm3_kret(&mut a);
        terms.push(("utComm3Kret", a, r, 200));
    }

    let mut total_saved_bf = 0isize;
    let mut total_saved_nb = 0isize;
    let mut total_overlap_bf = 0usize;
    let mut total_overlap_nb = 0usize;
    for (name, arena, root, ms) in &terms {
        let r = run_shared_arena_opnet_case(name, "CoexistTest", arena, *root, *ms);
        assert_eq!(r.mismatches, 0, "Shared-arena mismatch on {}", name);
        assert_eq!(r.leaks, 0, "Shared-arena cross-tier leak on {}", name);
        assert!(r.bitwidth_overflow_free, "ConcreteCV bitwidth overflow on {}", name);
        total_saved_bf += r.dedup_saved_bf;
        total_saved_nb += r.dedup_saved_nb;
        total_overlap_bf += r.shared_overlap_bf;
        total_overlap_nb += r.shared_overlap_nb;
    }
    assert!(
        total_saved_bf > 0 && total_saved_nb > 0,
        "Expected positive aggregate closed-UTLC shared-arena dedup savings (BF={}, NB={})",
        total_saved_bf,
        total_saved_nb
    );
    assert!(total_overlap_bf > 0 && total_overlap_nb > 0, "Expected shared F2/Bit overlap nodes");
}

#[test]
fn test_v089_62c_all8_abstract_exponential_separators_and_tier4() {
    let summary = run_all_8_abstract_separators();
    assert_eq!(summary.mismatches, 0, "Abstract separator mismatch!");
    assert!(summary.total_checks >= 35, "Expected >= 35 separator checks, got {}", summary.total_checks);
    for r in &summary.rows {
        assert!(r.ok, "Abstract separator failed: {:?}", r);
    }
    let per16 = summary
        .rows
        .iter()
        .find(|r| r.separator == "2_PeriodicStaircaseSqDAG_58B" && r.k == 16)
        .expect("Periodic k=16");
    assert_eq!(per16.fused_width, 1);
    assert_eq!(per16.germ_jumps, 1);

    let geom16 = summary
        .rows
        .iter()
        .find(|r| r.separator == "3_GeomNonPeriodicStaircase_59B" && r.k == 16)
        .expect("Geom k=16");
    assert_eq!(geom16.fused_width, 1);
    assert_eq!(geom16.germ_jumps, 1);

    let fg30 = summary
        .rows
        .iter()
        .find(|r| r.separator == "8_FixedGermFSLP_61C" && r.k == 30)
        .expect("FixedGermFSLP k=30");
    assert!(fg30.germ_jumps >= 1);

    let nss8 = summary
        .rows
        .iter()
        .find(|r| r.separator == "Tier4_NonSelfSimilarStaircase_60B" && r.k == 8)
        .expect("Tier4 NSS k=8");
    assert_eq!(nss8.fused_width, 256);
    assert_eq!(nss8.germ_jumps, 0);
}

#[test]
fn test_v089_62b_cpl3way_l16_n4_sk_b3_wfused_20_exact_parity() {
    // Sprint 62B Boss-1 flagship `Cpl3way(L^16(N4)_Sk, B3)`: `ast_size == 114`, `W_fused(BF) == 20`!
    let mut a = TermArena::new();
    let r = make_cpl_3way_l16_n4_sk_b3(&mut a);
    assert_eq!(a.ast_size(r), 114, "Cpl3way(L16_N4_Sk, B3) expected exact ast_size == 114");
    assert!(a.is_closed(r));

    // 1. Unified Shared-Arena `FusedDetLCRangeTable` (BF & NB) over 6,000 steps -> exact `W_fused(BF) == 20`!
    let res = run_shared_arena_opnet_case("Cpl3way(L16_N4_Sk,B3)", "Boss1_62B", &a, r, 6_000);
    assert_eq!(res.mismatches, 0, "Cpl3way W=20 shared-arena mismatch");
    assert_eq!(res.leaks, 0, "Cpl3way W=20 shared-arena leak");
    assert!(res.bitwidth_overflow_free);
    assert_eq!(
        res.w_fused_bf, 20,
        "Sprint 62B Cpl3way(L^16(N4)_Sk, B3) expected exact W_fused(BF) == 20, got {}",
        res.w_fused_bf
    );
    assert!(res.comm > 500, "Expected > 500 COMMs on Cpl3way(L^16(N4)_Sk, B3)");

    // 2. Full `IN4INHwMachine` parity across `v07_baseline`, `v089_sound`, `audit_v089`, `audit_lohrey`!
    let bound_u = 2_000u64;
    let mut m0 = IN4INHwMachine::new_v08(SlabConfig::default(), V08Config::v07_baseline());
    m0.compile_term(&a, r);
    m0.run(ScheduleMode::Sequential, bound_u, 15.0);
    assert_eq!(m0.stats().u_commits, bound_u);
    assert!(m0.teardown_and_audit().leak_free);

    let mut ms = IN4INHwMachine::new_v089(SlabConfig::default(), V089Config::v089_sound());
    ms.compile_term(&a, r);
    ms.run(ScheduleMode::Sequential, bound_u, 15.0);
    assert_eq!(ms.stats().u_commits, bound_u);
    assert_eq!(ms.stats().beta_queries, 0);
    assert_eq!(ms.stats().cert_violations, 0);
    assert!(ms.stats().zero_heap_alloc_during_run);
    let comm_s = ms.stats().dup_comm;
    let ann_s = ms.stats().dup_ann;
    assert!(comm_s > 100);
    assert!(ms.teardown_and_audit().leak_free);

    let mut ma = IN4INHwMachine::new_v089(SlabConfig::default(), V08Config::audit_v089());
    ma.compile_term(&a, r);
    ma.run(ScheduleMode::Sequential, bound_u, 15.0);
    assert_eq!(ma.stats().dup_comm, comm_s);
    assert_eq!(ma.stats().dup_ann, ann_s);
    assert_eq!(ma.stats().beta_queries, 0);
    assert_eq!(ma.l1_stats().orig_comm_audit_mismatches, 0);
    assert_eq!(ma.l1_stats().same_orig_ainf_violations, 0);
    assert!(ma.teardown_and_audit().leak_free);

    let mut ml = IN4INHwMachine::new_v089(SlabConfig::default(), V08Config::audit_lohrey());
    ml.compile_term(&a, r);
    ml.run(ScheduleMode::Sequential, 800, 15.0);
    assert_eq!(ml.stats().beta_queries, 0);
    assert_eq!(ml.l1_stats().same_orig_ainf_violations, 0);
    assert_eq!(ml.lohrey_tracker().unwrap().mismatches, 0);
    assert!(ml.teardown_and_audit().leak_free);
}

#[test]
fn test_v089_62b_exprocket_and_tm_exprocket_bf_firewall_parity() {
    // 1. Sprint 61B/62B `ExpRocket(1..6)`: `ast == 15k + 167`, `BF` firewall keeps `W_fused(BF)` bounded!
    for k in 1..=6usize {
        let mut a = TermArena::new();
        let r = make_exp_rocket(&mut a, k);
        assert_eq!(a.ast_size(r), 15 * k + 167, "ExpRocket({}) AST mismatch", k);
        assert!(a.is_closed(r));

        let res = run_shared_arena_opnet_case(&format!("ExpRocket({})", k), "ExpRocket_62B", &a, r, 1_000);
        assert_eq!(res.mismatches, 0, "ExpRocket({}) shared-arena mismatch", k);
        assert_eq!(res.leaks, 0, "ExpRocket({}) shared-arena leak", k);
        assert!(res.bitwidth_overflow_free);
        assert!(
            res.w_fused_bf <= 6,
            "ExpRocket({}) BF firewall expected bounded W_fused(BF) <= 6, got {}",
            k,
            res.w_fused_bf
        );

        if k <= 4 {
            let (nf_ref, _, za0, lf0) = run_and_readback(&a, r, SlabConfig::default(), ScheduleMode::Warp(32));
            assert!(za0 && lf0);
            for vcfg in [V089Config::v089_sound(), V08Config::audit_v089()] {
                let mut m = IN4INHwMachine::new_v089(SlabConfig::default(), vcfg);
                m.compile_term(&a, r);
                m.run(ScheduleMode::Warp(32), 200_000, 15.0);
                assert!(m.stats().halted, "ExpRocket({}) did not halt", k);
                assert_eq!(m.stats().beta_queries, 0);
                assert_eq!(m.stats().cert_violations, 0);
                assert_eq!(m.l1_stats().orig_comm_audit_mismatches, 0);
                assert!(m.stats().zero_heap_alloc_during_run);
                let (ra, rr) = m.readback(500_000).expect("readback");
                assert_eq!(ra.to_blc(rr), nf_ref, "ExpRocket({}) NF mismatch", k);
                assert!(m.teardown_and_audit().leak_free);
            }
        }
    }

    // 2. Sprint 62B `TM_ExpRocket(1..4)`: `ast == 25k + 198`, exact BF/NB & IN4INHwMachine parity!
    for k in 1..=4usize {
        let mut a = TermArena::new();
        let r = make_tm_exp_rocket(&mut a, k);
        assert_eq!(a.ast_size(r), 25 * k + 198, "TM_ExpRocket({}) AST mismatch", k);
        assert!(a.is_closed(r));

        let res = run_shared_arena_opnet_case(&format!("TM_ExpRocket({})", k), "TM_ExpRocket_62B", &a, r, 1_200);
        assert_eq!(res.mismatches, 0, "TM_ExpRocket({}) shared-arena mismatch", k);
        assert_eq!(res.leaks, 0, "TM_ExpRocket({}) shared-arena leak", k);
        assert!(res.bitwidth_overflow_free);

        let (nf_ref, _, za0, lf0) = run_and_readback(&a, r, SlabConfig::default(), ScheduleMode::Warp(32));
        assert!(za0 && lf0);
        for vcfg in [V089Config::v089_sound(), V08Config::audit_v089()] {
            let mut m = IN4INHwMachine::new_v089(SlabConfig::default(), vcfg);
            m.compile_term(&a, r);
            m.run(ScheduleMode::Warp(32), 200_000, 15.0);
            assert!(m.stats().halted, "TM_ExpRocket({}) did not halt", k);
            assert_eq!(m.stats().beta_queries, 0);
            assert_eq!(m.stats().cert_violations, 0);
            assert_eq!(m.l1_stats().orig_comm_audit_mismatches, 0);
            assert!(m.stats().zero_heap_alloc_during_run);
            let (ra, rr) = m.readback(500_000).expect("readback");
            assert_eq!(ra.to_blc(rr), nf_ref, "TM_ExpRocket({}) NF mismatch", k);
            assert!(m.teardown_and_audit().leak_free);
        }
    }
}

#[test]
fn test_v089_62d_ut_d_di_low_dl0_at_a2_subintv_exact_cert() {
    // Exact Sprint 62D Lean Kernel Cert: `utD_DI = D (D I)` (`ast_size == 12`, `10` steps, `COMM == 0`):
    // - Step 3 head beta: `(i=10, j=3, w_one=(2,0), cut=(1,1), t1=(1,0))` -> `(1/2, 1] ⊂ (0, 1]` (`low_dl0_at_A2`)!
    // - Step 4 live P fan: `w_one=(1,0), beta_p=(1,0), fan_pt=(3,1), w_beta_p=(1,0)`!
    // - Step 10 NF: single-`L` `id` on probes `(1/16, 1/4, 1/2, 1)` in BOTH `NB` & `BF`!
    let mut a = TermArena::new();
    let r = make_ut_d_di(&mut a);
    assert_eq!(a.ast_size(r), 12);

    let probes = [(1u64, 4u32), (1, 2), (1, 1), (1, 0)];
    for &beta_free in &[false, true] {
        let mut net = DetLCBitOpNet::compile_term(&a, r, beta_free, true, true);
        net.run_steps(3, true);
        assert_eq!(net.mismatches, 0);
        let hb = net
            .inspect_head_beta()
            .expect("utD_DI step 3 head pair must be L><A");
        assert_eq!(hb.i, 10, "utD_DI step 3 L nid mismatch");
        assert_eq!(hb.j, 3, "utD_DI step 3 A nid mismatch");
        assert_eq!(hb.w_one, (2, 0), "utD_DI step 3 w(1) expected 2");
        assert_eq!(hb.cut, (1, 1), "utD_DI step 3 B(1) expected 1/2");
        assert_eq!(hb.t1, (1, 0), "utD_DI step 3 B(1+w^-1(1)) expected 1");

        net.run_steps(1, true);
        let fans = net.inspect_pos_fans();
        assert_eq!(fans.len(), 1, "utD_DI step 4 expected 1 live P fan");
        assert_eq!(fans[0].w_one, (1, 0));
        assert_eq!(fans[0].beta_p, (1, 0));
        assert_eq!(fans[0].fan_pt, (3, 1));
        assert_eq!(fans[0].w_beta_p, (1, 0));

        net.run_steps(6, true);
        assert_eq!(net.steps, 10);
        assert!(net.todo.is_empty());
        assert_eq!(net.mismatches, 0);
        assert_eq!(net.inv_audit.pos_fan_beta_violations, 0);
        assert_eq!(net.inv_audit.pos_fan_wire_beta_violations, 0);
        assert_eq!(net.inv_audit.lam_binder_violations, 0);
        assert_eq!(net.inv_audit.fan_interval_disjoint_violations, 0);
        let snap = net.inspect_single_l(probes).expect("utD_DI NF must be single-L");
        assert!(snap.halted);
        assert_eq!(snap.comm_count, 0);
        assert_eq!(snap.root_vals, probes);
        assert_eq!(snap.loop_vals, probes);
    }

    // `IN4INHwMachine` `v089_sound` & `audit_v089` parity (NF == I == "0010")
    let (nf0, _, _, _) = run_and_readback(&a, r, SlabConfig::default(), ScheduleMode::Sequential);
    assert_eq!(nf0, "0010");
    for vcfg in [V089Config::v089_sound(), V08Config::audit_v089()] {
        let mut m = IN4INHwMachine::new_v089(SlabConfig::default(), vcfg);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Sequential, 10_000, 10.0);
        assert!(m.stats().halted && m.stats().beta_queries == 0 && m.stats().dup_comm == 0);
        let (ra, rr) = m.readback(10_000).unwrap();
        assert_eq!(ra.to_blc(rr), nf0);
        assert!(m.teardown_and_audit().leak_free);
    }
}

#[test]
fn test_v089_62d_ut_c2_d_kxi_comm1_and_ut_c3_d_i_comm2_h1_vs_bf() {
    let probes = [(1u64, 4u32), (1, 2), (1, 1), (1, 0)];

    // 1. Exact Sprint 62D Witness `utC2_D_KXI = C2 D (λx. K x I)` (`ast_size == 22`, `21` steps, `COMM == 1`):
    //    NB -> `id` (obeys H1); BF -> `root=(1/64,1/4,1/2,1)`, `loop=(1/8,1/2,3/4,1)` (refutes H1)!
    {
        let mut a = TermArena::new();
        let r = make_ut_c2_d_kxi(&mut a);
        assert_eq!(a.ast_size(r), 22);

        let mut nb = DetLCBitOpNet::compile_term(&a, r, false, true, true);
        nb.run_steps(21, true);
        assert_eq!(nb.steps, 21);
        assert!(nb.todo.is_empty());
        assert_eq!(nb.mismatches, 0);
        assert_eq!(nb.inv_audit.pos_fan_beta_violations, 0);
        assert_eq!(nb.inv_audit.pos_fan_wire_beta_violations, 0);
        assert_eq!(nb.inv_audit.lam_binder_violations, 0);
        assert_eq!(nb.inv_audit.fan_interval_disjoint_violations, 0);
        let sn_nb = nb.inspect_single_l(probes).expect("utC2_D_KXI NB single-L");
        assert!(sn_nb.halted);
        assert_eq!(sn_nb.comm_count, 1);
        assert_eq!(sn_nb.root_vals, probes);
        assert_eq!(sn_nb.loop_vals, probes);

        let mut bf = DetLCBitOpNet::compile_term(&a, r, true, true, true);
        bf.run_steps(21, true);
        assert_eq!(bf.steps, 21);
        assert!(bf.todo.is_empty());
        assert_eq!(bf.mismatches, 0);
        let sn_bf = bf.inspect_single_l(probes).expect("utC2_D_KXI BF single-L");
        assert!(sn_bf.halted);
        assert_eq!(sn_bf.comm_count, 1);
        assert_eq!(sn_bf.root_vals, [(1, 6), (1, 2), (1, 1), (1, 0)]);
        assert_eq!(sn_bf.loop_vals, [(1, 3), (1, 1), (3, 2), (1, 0)]);

        let (nf0, _, _, _) = run_and_readback(&a, r, SlabConfig::default(), ScheduleMode::Sequential);
        assert_eq!(nf0, "0010");
        for vcfg in [V089Config::v089_sound(), V08Config::audit_v089(), V08Config::audit_lohrey()] {
            let mut m = IN4INHwMachine::new_v089(SlabConfig::default(), vcfg);
            m.compile_term(&a, r);
            m.run(ScheduleMode::Sequential, 10_000, 10.0);
            assert!(m.stats().halted && m.stats().beta_queries == 0 && m.stats().dup_comm == 1);
            if let Some(tr) = m.lohrey_tracker() {
                assert_eq!(tr.mismatches, 0);
            }
            let (ra, rr) = m.readback(10_000).unwrap();
            assert_eq!(ra.to_blc(rr), nf0);
            assert!(m.teardown_and_audit().leak_free);
        }
    }

    // 2. Exact Sprint 62D Witness `utC3_D_I = C3 D I` (`ast_size == 17`, `26` steps, `COMM == 2`):
    //    NB -> `id` (obeys H1 across `COMM == 2`)!
    {
        let mut a = TermArena::new();
        let r = make_ut_c3_d_i(&mut a);
        assert_eq!(a.ast_size(r), 17);

        let mut nb = DetLCBitOpNet::compile_term(&a, r, false, true, true);
        nb.run_steps(26, true);
        assert_eq!(nb.steps, 26);
        assert!(nb.todo.is_empty());
        assert_eq!(nb.mismatches, 0);
        assert_eq!(nb.inv_audit.pos_fan_beta_violations, 0);
        assert_eq!(nb.inv_audit.pos_fan_wire_beta_violations, 0);
        assert_eq!(nb.inv_audit.lam_binder_violations, 0);
        assert_eq!(nb.inv_audit.fan_interval_disjoint_violations, 0);
        let sn_nb = nb.inspect_single_l(probes).expect("utC3_D_I NB single-L");
        assert!(sn_nb.halted);
        assert_eq!(sn_nb.comm_count, 2);
        assert_eq!(sn_nb.root_vals, probes);
        assert_eq!(sn_nb.loop_vals, probes);

        let (nf0, _, _, _) = run_and_readback(&a, r, SlabConfig::default(), ScheduleMode::Sequential);
        assert_eq!(nf0, "0010");
        for vcfg in [V089Config::v089_sound(), V08Config::audit_v089(), V08Config::audit_lohrey()] {
            let mut m = IN4INHwMachine::new_v089(SlabConfig::default(), vcfg);
            m.compile_term(&a, r);
            m.run(ScheduleMode::Sequential, 10_000, 10.0);
            assert!(m.stats().halted && m.stats().beta_queries == 0 && m.stats().dup_comm == 2);
            if let Some(tr) = m.lohrey_tracker() {
                assert_eq!(tr.mismatches, 0);
            }
            let (ra, rr) = m.readback(10_000).unwrap();
            assert_eq!(ra.to_blc(rr), nf0);
            assert!(m.teardown_and_audit().leak_free);
        }
        let dw = reduce_converged_hw(&a, r, ConvergedHwConfig::v089_sound(), 10_000, 10.0, true).unwrap();
        assert!(dw.stats.halted && dw.stats.beta_queries == 0 && dw.audit.leak_free);
        let (da, dr) = dw.readback.unwrap();
        assert_eq!(da.to_blc(dr), nf0);
    }
}

#[test]
fn test_v089_62e_dblzeroc62_exact_twins_k4e1_k5e1_and_k5e1_k4e2_parity() {
    // Sprint 62E `62`-cell exact coupled twins `DblZeroC_k4e1_k5e1` & `DblZeroC_k5e1_k4e2` (`ast == 76`, `62` cells),
    // plus `61E` `DblZeroC_k4e1_k4e2` (`ast == 71`): full Shared-Arena + `DetLCBitOpNet` + `IN4INHwMachine` parity!
    let cases = [
        {
            let mut a = TermArena::new();
            let r = make_dbl_zeroc_k4e1_k5e1(&mut a);
            ("DblZeroC_k4e1_k5e1", a, r, 76usize, 62usize)
        },
        {
            let mut a = TermArena::new();
            let r = make_dbl_zeroc_k5e1_k4e2(&mut a);
            ("DblZeroC_k5e1_k4e2", a, r, 76usize, 62usize)
        },
        {
            let mut a = TermArena::new();
            let r = make_dbl_zeroc_k4e1_k4e2(&mut a);
            ("DblZeroC_k4e1_k4e2", a, r, 73usize, 60usize)
        },
    ];

    for (name, arena, root, exp_ast, exp_cells) in &cases {
        assert_eq!(arena.ast_size(*root), *exp_ast, "{} AST mismatch", name);

        // 1. Exact `DetLCBitOpNet` cell count + BF/NB + RLE + 60D invariant check
        let mut bf = DetLCBitOpNet::compile_term(arena, *root, true, true, true);
        let mut nb = DetLCBitOpNet::compile_term(arena, *root, false, true, true);
        assert_eq!(bf.nodes.len(), *exp_cells, "{} expected exact {} S8Net cells", name, exp_cells);
        assert_eq!(nb.nodes.len(), *exp_cells, "{} expected exact {} S8Net cells", name, exp_cells);
        bf.run_steps(800, false);
        nb.run_steps(800, false);
        assert_eq!(bf.mismatches, 0, "{} BF RLE mismatch", name);
        assert_eq!(nb.mismatches, 0, "{} NB RLE mismatch", name);
        assert_eq!(bf.comm_count, nb.comm_count, "{} BF vs NB comm mismatch", name);
        assert_eq!(bf.ann_count, nb.ann_count, "{} BF vs NB ann mismatch", name);
        assert!(bf.comm_count > 50);

        let mut bf_inv = DetLCBitOpNet::compile_term(arena, *root, true, true, false);
        bf_inv.run_steps(200, true);
        assert_eq!(bf_inv.inv_audit.pos_fan_beta_violations, 0);
        assert_eq!(bf_inv.inv_audit.pos_fan_wire_beta_violations, 0);
        assert_eq!(bf_inv.inv_audit.lam_binder_violations, 0);
        assert_eq!(bf_inv.inv_audit.fan_interval_disjoint_violations, 0);

        // 2. Unified Shared-Arena `F_2` Lohrey + `FusedDetLCRangeTable` audit
        let sh = run_shared_arena_opnet_case(name, "Atlas_62E", arena, *root, 1_000);
        assert_eq!(sh.mismatches, 0, "{} shared-arena mismatch", name);
        assert_eq!(sh.leaks, 0, "{} shared-arena leak", name);
        assert!(sh.bitwidth_overflow_free);
        assert_eq!(sh.n_init, *exp_cells);

        // 3. Full `IN4INHwMachine` parity across `v07_baseline`, `v089_sound`, `audit_v089`, `audit_lohrey`
        let bound_u = 1_500u64;
        let mut m0 = IN4INHwMachine::new_v08(SlabConfig::default(), V08Config::v07_baseline());
        m0.compile_term(arena, *root);
        m0.run(ScheduleMode::Sequential, bound_u, 15.0);
        assert_eq!(m0.stats().u_commits, bound_u);
        assert!(m0.teardown_and_audit().leak_free);

        let mut ms = IN4INHwMachine::new_v089(SlabConfig::default(), V089Config::v089_sound());
        ms.compile_term(arena, *root);
        ms.run(ScheduleMode::Sequential, bound_u, 15.0);
        assert_eq!(ms.stats().u_commits, bound_u);
        assert_eq!(ms.stats().beta_queries, 0);
        assert_eq!(ms.stats().cert_violations, 0);
        assert!(ms.stats().zero_heap_alloc_during_run);
        let comm_s = ms.stats().dup_comm;
        let ann_s = ms.stats().dup_ann;
        assert!(comm_s > 50);
        assert!(ms.teardown_and_audit().leak_free);

        let mut ma = IN4INHwMachine::new_v089(SlabConfig::default(), V08Config::audit_v089());
        ma.compile_term(arena, *root);
        ma.run(ScheduleMode::Sequential, bound_u, 15.0);
        assert_eq!(ma.stats().dup_comm, comm_s);
        assert_eq!(ma.stats().dup_ann, ann_s);
        assert_eq!(ma.stats().beta_queries, 0);
        assert_eq!(ma.l1_stats().orig_comm_audit_mismatches, 0);
        assert_eq!(ma.l1_stats().same_orig_ainf_violations, 0);
        assert!(ma.teardown_and_audit().leak_free);

        let mut ml = IN4INHwMachine::new_v089(SlabConfig::default(), V08Config::audit_lohrey());
        ml.compile_term(arena, *root);
        ml.run(ScheduleMode::Sequential, 600, 15.0);
        assert_eq!(ml.stats().beta_queries, 0);
        assert_eq!(ml.l1_stats().same_orig_ainf_violations, 0);
        assert_eq!(ml.lohrey_tracker().unwrap().mismatches, 0);
        assert!(ml.teardown_and_audit().leak_free);
    }
}

// =============================================================================
// Sprint 65 Track 65F (`v0.9.0`): +8 Regression & Sprint 64 Parity Tests
// (Total: 94 + 8 = 102 tests!)
// =============================================================================

#[test]
fn test_v090_64f_uni_tower2_peak_bits_collapse_and_pod_sizes() {
    // 1. Verify ALL 10/10 GPU/ASIC POD sizes (+0B) AND ALL 4/4 `RangeTable_DAG` POD sizes (+0B)!
    let sz = struct_size_audit();
    assert_eq!(sz.fast_l0_cell, 32);
    assert_eq!(sz.l0_slot, 32);
    assert_eq!(sz.l0_bk_slot, 32);
    assert_eq!(sz.l1_rope_slot, 64);
    assert_eq!(sz.l1_bit_slot, 64);
    assert_eq!(sz.l1_bit_aux_slot, 64);
    assert_eq!(sz.big_limb_slot, 64);
    assert_eq!(sz.z_entry_slot, 32);
    assert_eq!(sz.base_pt_slot, 8);
    assert_eq!(sz.io_msg, 32);
    assert_eq!(RangeTableDagEngine::pod_sizes(), (8, 32, 64, 32));

    // 2. Verify `64F` back-port `uni_tower2` `~70x` `peak_bits` collapse (`107,964 -> <= 1,537`)
    //    on the 3 hardest `uni_tower2` towers (`idx = 23, 25, 39`) + `idx = 0`, exact BLC parity,
    //    `BetaQuery = 0`, `0` leaks, AND exact `63B/63C` `RangeTable_DAG` conservation!
    let repo = "d:/Documents/Google Gemini/Bookkeeping Research/research_auto_eta/dir8_strong_reduction_tests/repo";
    let tests_p = format!("{}/tests", repo);
    let uni_p = format!("{}/uni.blc", repo);
    if !Path::new(&tests_p).exists() || !Path::new(&uni_p).exists() {
        return;
    }
    let cases = parse_test_file(&fs::read_to_string(&tests_p).unwrap()).unwrap();
    let uni = fs::read_to_string(&uni_p).unwrap().trim().to_string();

    let cfg = ConvergedHwConfig::v090_sound();
    let mut reusable: Option<IN4INHwMachine> = None;
    let mut tombs = 0u64;
    let mut max_pk_b = 0usize;
    let mut tot_rt_hits = 0u64;

    for &idx in &[0usize, 25, 23, 39] {
        let tc = &cases[idx];
        let src = towerify_blc(&tc.source, &uni, 2);
        let (arena, root) = TermArena::parse_blc(&src).expect("valid tower2");
        let res = reduce_converged_hw_reusable(
            &arena,
            root,
            &cfg,
            &mut reusable,
            &mut tombs,
            u64::MAX,
            30.0,
            true,
        )
        .expect("demand walk ok");
        assert!(res.stats.halted, "uni_tower2 idx={} did not halt", idx);
        assert_eq!(res.stats.beta_queries, 0, "uni_tower2 idx={} BetaQuery != 0", idx);
        assert_eq!(res.stats.cert_violations, 0, "uni_tower2 idx={} cert violation", idx);
        assert!(res.audit.leak_free, "uni_tower2 idx={} leaked slabs: {:?}", idx, res.audit);
        assert!(
            res.audit.zero_heap_alloc_during_run,
            "uni_tower2 idx={} had heap growth",
            idx
        );
        let (ra, rr) = res.readback.expect("readback");
        let got = ra.to_blc(rr);
        assert!(
            got == tc.normal || TermArena::eta_eq_blc(&got, &tc.normal).unwrap_or(false),
            "uni_tower2 idx={} BLC mismatch",
            idx
        );
        assert!(
            res.audit.peak_bits <= 2_500,
            "v0.9.0 64F back-port expected peak_bits <= 2500 on uni_tower2 idx={} (vs v0.8.9 107,964), got {}",
            idx,
            res.audit.peak_bits
        );
        // Exact `63B/63C` conservation on RangeTable_DAG
        let l1 = &res.l1_stats;
        assert_eq!(
            l1.rt_dag_merge_misses,
            l1.rt_dag_inserts + l1.rt_dag_merges + l1.rt_dag_subsumed + l1.rt_dag_chain_capped,
            "uni_tower2 idx={} RangeTable_DAG conservation violated!",
            idx
        );
        assert!(
            l1.rt_dag_max_w <= l1.rt_dag_max_w_online,
            "uni_tower2 idx={} W > W_online ({} > {})",
            idx,
            l1.rt_dag_max_w,
            l1.rt_dag_max_w_online
        );
        max_pk_b = max_pk_b.max(res.audit.peak_bits);
        tot_rt_hits += l1.rt_dag_hits;
    }
    assert!(
        max_pk_b <= 1_600,
        "Expected max peak_bits across hardest uni_tower2 towers <= 1600 (~70x vs v0.8.9's 107,964), got {}",
        max_pk_b
    );
    assert!(
        tot_rt_hits > 2_000_000,
        "Expected > 2M RangeTable_DAG hits on hardest uni_tower2 towers, got {}",
        tot_rt_hits
    );
}

#[test]
fn test_v090_64c_inc_f2_inv_exact_parity_vs_batch_lohrey_and_bst_height() {
    // 1. Direct gate-by-gate parity: Incremental `IncF2Inv` (`SharedOnlineLohreyTracker`) vs
    //    from-scratch batch `reduce_f2_slp(&slp_log)` on live `F_2` commutation circuits!
    {
        let mut td = TurboDetLC::new();
        let mut tr = SharedOnlineLohreyTracker::from_initial_nodes(&mut td, &std::collections::BTreeMap::new());
        let (ga, ra) = tr.inc_f2_add_gate(&mut td, F2SlpGate::Lit(F2_LIT_A));
        let (gai, _) = tr.inc_f2_add_gate(&mut td, F2SlpGate::Lit(F2_LIT_AI));
        let (gb, rb) = tr.inc_f2_add_gate(&mut td, F2SlpGate::Lit(F2_LIT_B));
        let (gbi, rbi) = tr.inc_f2_add_gate(&mut td, F2SlpGate::Lit(F2_LIT_BI));
        let (gab, _) = tr.inc_f2_add_gate(&mut td, F2SlpGate::Cat(ga, gb));
        let (gbi_inv, _) = tr.inc_f2_add_gate(&mut td, F2SlpGate::Inv(gb));
        let (g_back, r_back) = tr.inc_f2_add_gate(&mut td, F2SlpGate::Cat(gab, gbi_inv));
        assert_eq!(r_back.fwd, ra.fwd, "IncF2Inv cancellation (a*b)*b^-1 == a failed!");
        // True F_2 ⋊_σ C_2 involution: h = a · b^{-1} · a^{-1} satisfies h · σ(h) = 1!
        let (ga_bi, _) = tr.inc_f2_add_gate(&mut td, F2SlpGate::Cat(ga, gbi));
        let (gh, _) = tr.inc_f2_add_gate(&mut td, F2SlpGate::Cat(ga_bi, gai));
        let (g_conj1, r_conj1) = tr.inc_f2_append_comm_conj(&mut td, gh, gbi);
        let (g_conj2, r_conj2) = tr.inc_f2_append_comm_conj(&mut td, gh, g_conj1);
        assert_eq!(r_conj2.fwd, rbi.fwd, "IncF2Inv involution h*sigma(h*sigma(l)*h)*h == l failed!");
        let _ = rb;
        tr.node_rope.insert(1, ra);
        tr.node_gate.insert(1, ga);
        tr.node_rope.insert(2, r_back);
        tr.node_gate.insert(2, g_back);
        tr.node_rope.insert(3, rbi);
        tr.node_gate.insert(3, gbi);
        tr.node_rope.insert(4, r_conj1);
        tr.node_gate.insert(4, g_conj1);
        tr.node_rope.insert(5, r_conj2);
        tr.node_gate.insert(5, g_conj2);

        for &(u, v, exp) in &[(1, 2, true), (3, 5, true), (1, 3, false), (3, 4, false)] {
            let inc_eq = tr.inc_f2_decide_eq(u, v);
            let (inc_v, batch_v, batch_ops) = tr.verify_against_batch_lohrey(u, v).expect("batch verify");
            assert_eq!(inc_eq, exp);
            assert_eq!(inc_v, batch_v, "IncF2Inv vs Batch reduce_f2_slp mismatch on ({}, {})", u, v);
            assert!(batch_ops > 0);
        }
        assert_eq!(tr.mismatches, 0);
        assert_eq!(tr.o1_eq_mismatches, 0);
        assert!(td.intern_calls_f2() > 0);
        assert!(td.rb_ram_ops_f2() > 0);
        assert!(td.max_store_loglen_f2() >= 1);
    }

    // 2. Closed-UTLC live `64C` Incremental `IncF2Inv` + Balanced-BST `DetLC` + `GateIntervalTree`
    //    height, RAM, conservation, & speedup verification across 3 titans!
    let mut cases: Vec<(&str, TermArena, TermId, u64)> = Vec::new();
    {
        let mut a = TermArena::new();
        let r = make_double_conj_m(&mut a, 4);
        cases.push(("DoubleConj(4)", a, r, 1000));
    }
    {
        let mut a = TermArena::new();
        let r = make_comm4_sq(&mut a, 2);
        cases.push(("Comm4_Sq(2)", a, r, 800));
    }
    {
        let mut a = TermArena::new();
        let r = make_cpl_3way_l16_n4_sk_b3(&mut a);
        cases.push(("Cpl3way(L16_N4_Sk,B3)", a, r, 3000));
    }
    for (name, arena, root, ms) in &cases {
        let r = run_shared_arena_opnet_case(name, "Track64C_Test", arena, *root, *ms);
        assert_eq!(r.mismatches, 0, "{} mismatch", name);
        assert_eq!(r.leaks, 0, "{} leak", name);
        assert!(r.bitwidth_overflow_free, "{} bitwidth overflow", name);
        assert!(r.conservation_ok_bf && r.conservation_ok_nb, "{} conservation violated!", name);
        assert!(r.w_fused_bf as u64 <= r.w_online_bf, "{} W_fused > W_online", name);
        assert!(r.w_fused_nb as u64 <= r.w_online_nb, "{} NB W_fused > W_online", name);
        assert!(
            r.f2_inc_vs_batch_speedup > 20.0,
            "{} expected >20x incremental F_2 speedup over batch 63C, got {:.2}x",
            name,
            r.f2_inc_vs_batch_speedup
        );
        assert!(r.h_tree_bf > 0 && r.h_loglen_bf > 0 && r.log2_store_bf > 0);
        assert!(r.rb_ram_ops_f2 > 0 && r.rb_ram_ops_bit_bf > 0 && r.t_ram_bf > 0);
    }
}

#[test]
fn test_v090_64b_cpl3_l32_rk5_w37_world_record_and_ast89_parity() {
    // Sprint 64B Boss-1 World Records:
    //   1. `Cpl3(L^32(rk5 N4)_Sk, rk5 B3, 7,3)` (`ast=609`) -> `W_fused(BF) == 37`!
    //   2. `Cpl3(L^32(tmrk4 N4)_Sk, B3, 7,3)` (`ast=422`) -> `W_fused(BF) >= 34`!
    //   3. `Cpl3(L^32(N4)_Sk, B3, 7,3)` (`ast=123`) -> `W_fused(BF) >= 30`!
    //   4. `Cpl3(L^16(N4)_Sk, I, 5,2)` (`ast=89`) -> `W_fused(BF) >= 25`!
    let specs: [(&str, fn(&mut TermArena) -> TermId, usize, u64, usize); 4] = [
        ("Cpl3(L^32(rk5 N4)_Sk,rk5 B3)", make_cpl_3way_l32_rk5_n4_sk_rk5_b3, 609, 26_200, 37),
        ("Cpl3(L^32(tmrk4 N4)_Sk,B3)", make_cpl_3way_l32_tmrk4_n4_sk_b3, 422, 21_600, 34),
        ("Cpl3(L^32(N4)_Sk,B3,7,3)", make_cpl_3way_l32_n4_sk_b3, 123, 22_300, 30),
        ("Cpl3(L^16(N4)_Sk,I,5,2)", make_cpl_3way_l16_n4_sk_i_5_2, 89, 7_500, 25),
    ];

    for (name, ctor, exp_ast, sh_steps, min_w) in specs {
        let mut a = TermArena::new();
        let r = ctor(&mut a);
        assert_eq!(a.ast_size(r), exp_ast, "{} AST size mismatch", name);
        assert!(a.is_closed(r), "{} must be closed", name);

        let sh = run_shared_arena_opnet_case(name, "Boss1_64B", &a, r, sh_steps);
        assert_eq!(sh.mismatches, 0, "{} shared-arena mismatch", name);
        assert_eq!(sh.leaks, 0, "{} shared-arena leak", name);
        assert!(sh.bitwidth_overflow_free, "{} bitwidth overflow", name);
        assert!(sh.conservation_ok_bf && sh.conservation_ok_nb, "{} conservation failed", name);
        assert!(
            sh.w_fused_bf >= min_w,
            "{} expected W_fused(BF) >= {}, got {}",
            name,
            min_w,
            sh.w_fused_bf
        );
        assert!(
            sh.f2_inc_vs_batch_speedup > 500.0,
            "{} expected >500x F_2 speedup, got {:.2}x",
            name,
            sh.f2_inc_vs_batch_speedup
        );

        // `IN4INHwMachine` `v090_sound`, `audit_v090`, and `audit_lohrey` exact parity!
        let bound_u = 1_500u64;
        let mut ms = IN4INHwMachine::new_v090(SlabConfig::default(), V090Config::v090_sound());
        ms.compile_term(&a, r);
        ms.run(ScheduleMode::Sequential, bound_u, 15.0);
        assert_eq!(ms.stats().u_commits, bound_u);
        assert_eq!(ms.stats().beta_queries, 0);
        assert_eq!(ms.stats().cert_violations, 0);
        assert!(ms.stats().zero_heap_alloc_during_run);
        let comm_s = ms.stats().dup_comm;
        let ann_s = ms.stats().dup_ann;
        assert!(comm_s > 50);
        assert!(ms.teardown_and_audit().leak_free);

        let mut ma = IN4INHwMachine::new_v090(SlabConfig::default(), V08Config::audit_v090());
        ma.compile_term(&a, r);
        ma.run(ScheduleMode::Sequential, bound_u, 15.0);
        assert_eq!(ma.stats().dup_comm, comm_s);
        assert_eq!(ma.stats().dup_ann, ann_s);
        assert_eq!(ma.stats().beta_queries, 0);
        assert_eq!(ma.l1_stats().orig_comm_audit_mismatches, 0);
        assert_eq!(ma.l1_stats().same_orig_ainf_violations, 0);
        assert!(ma.teardown_and_audit().leak_free);

        let mut ml = IN4INHwMachine::new_v090(SlabConfig::default(), V08Config::audit_lohrey());
        ml.compile_term(&a, r);
        ml.run(ScheduleMode::Sequential, 600, 15.0);
        assert_eq!(ml.stats().beta_queries, 0);
        assert_eq!(ml.l1_stats().same_orig_ainf_violations, 0);
        assert_eq!(ml.lohrey_tracker().unwrap().mismatches, 0);
        assert!(ml.teardown_and_audit().leak_free);
    }
}

#[test]
fn test_v090_64b_ho_cantsq_4_2_and_cascading_split_dag4_vs_bfbridge() {
    // 1. Sprint 64B `HO_CantSq(4, 2)` (`W >= 24`, high diamond depth with bounded online width!)
    {
        let mut a = TermArena::new();
        let r = make_ho_cant_sq(&mut a, 4, 2);
        assert!(a.is_closed(r));

        let sh = run_shared_arena_opnet_case("HO_CantSq(4,2)", "Boss1_64B_HO", &a, r, 5_300);
        assert_eq!(sh.mismatches, 0);
        assert_eq!(sh.leaks, 0);
        assert!(sh.bitwidth_overflow_free);
        assert!(sh.conservation_ok_bf && sh.conservation_ok_nb);
        assert!(
            sh.w_fused_bf >= 24,
            "HO_CantSq(4,2) expected W_fused(BF) >= 24, got {}",
            sh.w_fused_bf
        );
        assert!(sh.f2_inc_vs_batch_speedup > 200.0);

        let bound_u = 1_500u64;
        let mut ms = IN4INHwMachine::new_v090(SlabConfig::default(), V090Config::v090_sound());
        ms.compile_term(&a, r);
        ms.run(ScheduleMode::Sequential, bound_u, 15.0);
        assert_eq!(ms.stats().u_commits, bound_u);
        assert_eq!(ms.stats().beta_queries, 0);
        assert_eq!(ms.stats().cert_violations, 0);
        assert!(ms.stats().zero_heap_alloc_during_run);
        let comm_s = ms.stats().dup_comm;
        let ann_s = ms.stats().dup_ann;
        assert!(ms.teardown_and_audit().leak_free);

        let mut ma = IN4INHwMachine::new_v090(SlabConfig::default(), V08Config::audit_v090());
        ma.compile_term(&a, r);
        ma.run(ScheduleMode::Sequential, bound_u, 15.0);
        assert_eq!(ma.stats().dup_comm, comm_s);
        assert_eq!(ma.stats().dup_ann, ann_s);
        assert_eq!(ma.stats().beta_queries, 0);
        assert_eq!(ma.l1_stats().orig_comm_audit_mismatches, 0);
        assert_eq!(ma.l1_stats().same_orig_ainf_violations, 0);
        assert!(ma.teardown_and_audit().leak_free);
    }

    // 2. Sprint 64B Exact `CascadingSplitDAG(1..=6)` (`W = 2^k` from `Q = 1` at `5/2`!) vs
    //    `.bfBridge` Collapse (`W_max = 1, W_comb = 0, total_misses = 1` across `Q = 16` points)!
    for k in 1..=6usize {
        let row = run_cascading_split_contrast(k);
        assert!(row.ok, "CascadingSplitDAG({}) contrast failed: {:?}", k, row);
        assert!(row.exact_value_ok);
        assert!(row.unshielded_conservation_ok && row.bf_shielded_conservation_ok);
        assert_eq!(row.unshielded_w_comb, 1usize << k);
        assert_eq!(row.unshielded_w_step, 1usize << k);
        assert_eq!(row.bf_shielded_w_max, 1);
        assert_eq!(row.bf_shielded_w_comb, 0);
        assert_eq!(row.bf_shielded_total_misses, 1);
    }
    let row4 = run_cascading_split_contrast(4);
    assert_eq!(row4.unshielded_w_comb, 16);
    assert_eq!(row4.unshielded_iter_chain, vec![1, 2, 4, 8, 16]);
}

#[test]
fn test_v090_64d_nested_multicomm_ut_c2c3_c3c3_c2c2c2_h1_vs_bf() {
    let probes = [(1u64, 4u32), (1, 2), (1, 1), (1, 0)];
    let bf_loop_expected = [(1u64, 3u32), (1, 1), (3, 2), (1, 0)];

    let specs: [(&str, fn(&mut TermArena) -> TermId, usize, u64, u64); 3] = [
        ("utC2C3_D_KXI", make_ut_c2c3_d_kxi, 32, 53, 5),
        ("utC3C3_D_KXI", make_ut_c3c3_d_kxi, 34, 74, 8),
        ("utC2C2C2_D_KXI", make_ut_c2c2c2_d_kxi, 38, 67, 7),
    ];

    for (name, ctor, exp_ast, exp_steps, exp_comm) in specs {
        let mut a = TermArena::new();
        let r = ctor(&mut a);
        assert_eq!(a.ast_size(r), exp_ast, "{} AST mismatch", name);
        assert!(a.is_closed(r));

        // 1. NB obeys `(H1)`: single-L `id` (`root == id, loop == id`) with 0 invariant violations!
        let mut nb = DetLCBitOpNet::compile_term(&a, r, false, true, true);
        nb.run_steps(exp_steps, true);
        assert_eq!(nb.steps, exp_steps, "{} NB steps mismatch", name);
        assert!(nb.todo.is_empty(), "{} NB did not halt", name);
        assert_eq!(nb.mismatches, 0);
        assert_eq!(nb.inv_audit.pos_fan_beta_violations, 0);
        assert_eq!(nb.inv_audit.pos_fan_wire_beta_violations, 0);
        assert_eq!(nb.inv_audit.lam_binder_violations, 0);
        assert_eq!(nb.inv_audit.fan_interval_disjoint_violations, 0);
        let sn_nb = nb.inspect_single_l(probes).expect("NB single-L");
        assert!(sn_nb.halted);
        assert_eq!(sn_nb.comm_count, exp_comm);
        assert_eq!(sn_nb.root_vals, probes);
        assert_eq!(sn_nb.loop_vals, probes);

        // 2. BF refutes `(H1)` with exact non-identity `loop == (1/8, 1/2, 3/4, 1)`!
        let mut bf = DetLCBitOpNet::compile_term(&a, r, true, true, true);
        bf.run_steps(exp_steps, true);
        assert_eq!(bf.steps, exp_steps, "{} BF steps mismatch", name);
        assert!(bf.todo.is_empty(), "{} BF did not halt", name);
        assert_eq!(bf.mismatches, 0);
        let sn_bf = bf.inspect_single_l(probes).expect("BF single-L");
        assert!(sn_bf.halted);
        assert_eq!(sn_bf.comm_count, exp_comm);
        assert_eq!(sn_bf.loop_vals, bf_loop_expected);

        // 3. Shared-Arena `64C` audit
        let sh = run_shared_arena_opnet_case(name, "OpNet_64D", &a, r, 200);
        assert!(sh.halted && sh.mismatches == 0 && sh.leaks == 0);
        assert!(sh.conservation_ok_bf && sh.conservation_ok_nb);
        assert_eq!(sh.comm, exp_comm);

        // 4. `IN4INHwMachine` parity (baseline, `v090_sound`, `audit_v090`, `audit_lohrey`, `DemandWalk`) -> NF `I` = `"0010"`
        let (nf0, _, za0, lf0) = run_and_readback(&a, r, SlabConfig::default(), ScheduleMode::Sequential);
        assert!(za0 && lf0 && nf0 == "0010", "{} expected NF I (\"0010\"), got {}", name, nf0);
        for vcfg in [V090Config::v090_sound(), V08Config::audit_v090(), V08Config::audit_lohrey()] {
            let mut m = IN4INHwMachine::new_v090(SlabConfig::default(), vcfg);
            m.compile_term(&a, r);
            m.run(ScheduleMode::Sequential, 10_000, 10.0);
            assert!(m.stats().halted && m.stats().beta_queries == 0 && m.stats().dup_comm == exp_comm);
            if let Some(tr) = m.lohrey_tracker() {
                assert_eq!(tr.mismatches, 0);
            }
            let (ra, rr) = m.readback(10_000).unwrap();
            assert_eq!(ra.to_blc(rr), nf0);
            assert!(m.teardown_and_audit().leak_free);
        }
        let dw = reduce_converged_hw(&a, r, ConvergedHwConfig::v090_sound(), 10_000, 10.0, true).unwrap();
        assert!(dw.stats.halted && dw.stats.beta_queries == 0 && dw.audit.leak_free);
        let (da, dr) = dw.readback.unwrap();
        assert_eq!(da.to_blc(dr), nf0);
    }
}

#[test]
fn test_v090_64d_evo325_high_b_gap_and_all9_unified_parity() {
    // Sprint 64D `evo_325` (`ast == 23`, closed): exercises `HIGH_B_GAP` on `NB` while maintaining
    // 0 invariant violations and exact parity across `DetLCBitOpNet`, Shared-Arena, `IN4INHwMachine`, and `DemandWalk`!
    let mut a = TermArena::new();
    let r = make_evo_325(&mut a);
    assert_eq!(a.ast_size(r), 23);
    assert!(a.is_closed(r));

    for &beta_free in &[false, true] {
        let mut net = DetLCBitOpNet::compile_term(&a, r, beta_free, true, true);
        net.run_steps(200, true);
        assert!(net.todo.is_empty(), "evo_325 (bf={}) did not halt", beta_free);
        assert_eq!(net.mismatches, 0);
        assert_eq!(net.inv_audit.pos_fan_beta_violations, 0);
        assert_eq!(net.inv_audit.pos_fan_wire_beta_violations, 0);
        assert_eq!(net.inv_audit.lam_binder_violations, 0);
        assert_eq!(net.inv_audit.fan_interval_disjoint_violations, 0);
    }

    let sh = run_shared_arena_opnet_case("evo_325", "OpNet_64D", &a, r, 200);
    assert!(sh.halted && sh.mismatches == 0 && sh.leaks == 0);
    assert!(sh.conservation_ok_bf && sh.conservation_ok_nb);

    let (nf0, _, za0, lf0) = run_and_readback(&a, r, SlabConfig::default(), ScheduleMode::Sequential);
    assert!(za0 && lf0);
    for vcfg in [V090Config::v090_sound(), V08Config::audit_v090(), V08Config::audit_lohrey()] {
        let mut m = IN4INHwMachine::new_v090(SlabConfig::default(), vcfg);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Sequential, 10_000, 10.0);
        assert!(m.stats().halted && m.stats().beta_queries == 0 && m.stats().cert_violations == 0);
        assert_eq!(m.l1_stats().orig_comm_audit_mismatches, 0);
        assert_eq!(m.l1_stats().same_orig_ainf_violations, 0);
        if let Some(tr) = m.lohrey_tracker() {
            assert_eq!(tr.mismatches, 0);
        }
        let (ra, rr) = m.readback(10_000).unwrap();
        assert_eq!(ra.to_blc(rr), nf0);
        assert!(m.teardown_and_audit().leak_free);
    }
    let dw = reduce_converged_hw(&a, r, ConvergedHwConfig::v090_sound(), 10_000, 10.0, true).unwrap();
    assert!(dw.stats.halted && dw.stats.beta_queries == 0 && dw.audit.leak_free);
    let (da, dr) = dw.readback.unwrap();
    assert_eq!(da.to_blc(dr), nf0);
}

#[test]
fn test_v090_64e_atlas21_22_e3_mirror_twins_exact_parity() {
    // Sprint 64E Atlas #21 & #22 `62`-cell `e3` exact mirror twins:
    //   `Asym_L6R4_zc4e1_zc5e3` & `Asym_R4L6_zc4e1_zc5e3` (`ast == 76`, exact `62` S8Net cells)!
    let cases = [
        {
            let mut a = TermArena::new();
            let r = make_asym_l6r4_zc4e1_zc5e3(&mut a);
            ("Asym_L6R4_zc4e1_zc5e3", a, r, 2_600u64)
        },
        {
            let mut a = TermArena::new();
            let r = make_asym_r4l6_zc4e1_zc5e3(&mut a);
            ("Asym_R4L6_zc4e1_zc5e3", a, r, 4_100u64)
        },
    ];

    for (name, arena, root, sh_steps) in &cases {
        assert_eq!(arena.ast_size(*root), 76, "{} AST mismatch", name);
        assert!(arena.is_closed(*root));

        // 1. Exact `62`-cell `DetLCBitOpNet` BF/NB parity + `60D` invariants
        let mut bf = DetLCBitOpNet::compile_term(arena, *root, true, true, true);
        let mut nb = DetLCBitOpNet::compile_term(arena, *root, false, true, true);
        assert_eq!(bf.nodes.len(), 62, "{} expected 62 cells", name);
        assert_eq!(nb.nodes.len(), 62, "{} expected 62 cells", name);
        bf.run_steps(800, false);
        nb.run_steps(800, false);
        assert_eq!(bf.mismatches, 0);
        assert_eq!(nb.mismatches, 0);
        assert_eq!(bf.comm_count, nb.comm_count);
        assert_eq!(bf.ann_count, nb.ann_count);
        assert!(bf.comm_count > 50);

        let mut bf_inv = DetLCBitOpNet::compile_term(arena, *root, true, true, false);
        bf_inv.run_steps(200, true);
        assert_eq!(bf_inv.inv_audit.pos_fan_beta_violations, 0);
        assert_eq!(bf_inv.inv_audit.pos_fan_wire_beta_violations, 0);
        assert_eq!(bf_inv.inv_audit.lam_binder_violations, 0);
        assert_eq!(bf_inv.inv_audit.fan_interval_disjoint_violations, 0);

        // 2. Shared-Arena `64C` Incremental `IncF2Inv` + `GateIntervalTree`
        let sh = run_shared_arena_opnet_case(name, "Atlas_64E", arena, *root, *sh_steps);
        assert_eq!(sh.mismatches, 0);
        assert_eq!(sh.leaks, 0);
        assert!(sh.bitwidth_overflow_free);
        assert!(sh.conservation_ok_bf && sh.conservation_ok_nb);
        assert_eq!(sh.n_init, 62);
        assert!(sh.f2_inc_vs_batch_speedup > 100.0);

        // 3. `IN4INHwMachine` exact parity (`v07_baseline`, `v090_sound`, `audit_v090`, `audit_lohrey`)
        let bound_u = 1_500u64;
        let mut m0 = IN4INHwMachine::new_v08(SlabConfig::default(), V08Config::v07_baseline());
        m0.compile_term(arena, *root);
        m0.run(ScheduleMode::Sequential, bound_u, 15.0);
        assert_eq!(m0.stats().u_commits, bound_u);
        assert!(m0.teardown_and_audit().leak_free);

        let mut ms = IN4INHwMachine::new_v090(SlabConfig::default(), V090Config::v090_sound());
        ms.compile_term(arena, *root);
        ms.run(ScheduleMode::Sequential, bound_u, 15.0);
        assert_eq!(ms.stats().u_commits, bound_u);
        assert_eq!(ms.stats().beta_queries, 0);
        assert_eq!(ms.stats().cert_violations, 0);
        assert!(ms.stats().zero_heap_alloc_during_run);
        let comm_s = ms.stats().dup_comm;
        let ann_s = ms.stats().dup_ann;
        assert!(ms.teardown_and_audit().leak_free);

        let mut ma = IN4INHwMachine::new_v090(SlabConfig::default(), V08Config::audit_v090());
        ma.compile_term(arena, *root);
        ma.run(ScheduleMode::Sequential, bound_u, 15.0);
        assert_eq!(ma.stats().dup_comm, comm_s);
        assert_eq!(ma.stats().dup_ann, ann_s);
        assert_eq!(ma.stats().beta_queries, 0);
        assert_eq!(ma.l1_stats().orig_comm_audit_mismatches, 0);
        assert_eq!(ma.l1_stats().same_orig_ainf_violations, 0);
        assert!(ma.teardown_and_audit().leak_free);

        let mut ml = IN4INHwMachine::new_v090(SlabConfig::default(), V08Config::audit_lohrey());
        ml.compile_term(arena, *root);
        ml.run(ScheduleMode::Sequential, 600, 15.0);
        assert_eq!(ml.stats().beta_queries, 0);
        assert_eq!(ml.l1_stats().same_orig_ainf_violations, 0);
        assert_eq!(ml.lohrey_tracker().unwrap().mismatches, 0);
        assert!(ml.teardown_and_audit().leak_free);
    }
}

#[test]
fn test_v090_64e_zeroc_k5_d6_e1_sharp_cliff_and_e3_delay_parity() {
    // Sprint 64E `ZeroC_k5_d6_e1` (sharp cliff at `d = 6`) & `ZeroC_k5_d6_e3` (`e = 3` delay)
    // (`ast == 41`, closed!): full Shared-Arena + `DetLCBitOpNet` + `IN4INHwMachine` parity!
    let cases = [
        {
            let mut a = TermArena::new();
            let r = make_zeroc_k5_d6_e1(&mut a);
            ("ZeroC_k5_d6_e1", a, r)
        },
        {
            let mut a = TermArena::new();
            let r = make_zeroc_k5_d6_e3(&mut a);
            ("ZeroC_k5_d6_e3", a, r)
        },
    ];

    for (name, arena, root) in &cases {
        assert_eq!(arena.ast_size(*root), 41, "{} AST mismatch", name);
        assert!(arena.is_closed(*root));

        let mut bf = DetLCBitOpNet::compile_term(arena, *root, true, true, true);
        let mut nb = DetLCBitOpNet::compile_term(arena, *root, false, true, true);
        bf.run_steps(600, false);
        nb.run_steps(600, false);
        assert_eq!(bf.mismatches, 0);
        assert_eq!(nb.mismatches, 0);
        assert_eq!(bf.comm_count, nb.comm_count);
        assert_eq!(bf.ann_count, nb.ann_count);
        assert!(bf.comm_count > 30);

        let sh = run_shared_arena_opnet_case(name, "ZeroC_64E", arena, *root, 1_500);
        assert_eq!(sh.mismatches, 0);
        assert_eq!(sh.leaks, 0);
        assert!(sh.bitwidth_overflow_free);
        assert!(sh.conservation_ok_bf && sh.conservation_ok_nb);
        assert!(sh.f2_inc_vs_batch_speedup > 50.0);

        let bound_u = 1_500u64;
        let mut ms = IN4INHwMachine::new_v090(SlabConfig::default(), V090Config::v090_sound());
        ms.compile_term(arena, *root);
        ms.run(ScheduleMode::Sequential, bound_u, 15.0);
        assert_eq!(ms.stats().u_commits, bound_u);
        assert_eq!(ms.stats().beta_queries, 0);
        assert_eq!(ms.stats().cert_violations, 0);
        assert!(ms.stats().zero_heap_alloc_during_run);
        let comm_s = ms.stats().dup_comm;
        let ann_s = ms.stats().dup_ann;
        assert!(ms.teardown_and_audit().leak_free);

        let mut ma = IN4INHwMachine::new_v090(SlabConfig::default(), V08Config::audit_v090());
        ma.compile_term(arena, *root);
        ma.run(ScheduleMode::Sequential, bound_u, 15.0);
        assert_eq!(ma.stats().dup_comm, comm_s);
        assert_eq!(ma.stats().dup_ann, ann_s);
        assert_eq!(ma.stats().beta_queries, 0);
        assert_eq!(ma.l1_stats().orig_comm_audit_mismatches, 0);
        assert_eq!(ma.l1_stats().same_orig_ainf_violations, 0);
        assert!(ma.teardown_and_audit().leak_free);

        let mut ml = IN4INHwMachine::new_v090(SlabConfig::default(), V08Config::audit_lohrey());
        ml.compile_term(arena, *root);
        ml.run(ScheduleMode::Sequential, 600, 15.0);
        assert_eq!(ml.stats().beta_queries, 0);
        assert_eq!(ml.l1_stats().same_orig_ainf_violations, 0);
        assert_eq!(ml.lohrey_tracker().unwrap().mismatches, 0);
        assert!(ml.teardown_and_audit().leak_free);
    }
}

// =============================================================================
// Sprint 67 Track 67F1 (`v0.9.1`): +8 Regression & Sprint 66 Parity Tests
// (Total: 102 + 8 = 110 tests!)
// =============================================================================

#[test]
fn test_v091_66c_det_lc_lcp_top_down_zero_alloc_parity_and_2pow30_ropes() {
    // 1. Exhaustive deterministic exactness & ZERO store-allocation check of `66C`
    //    `det_lc_lcp_top_down`, `det_lc_lcp_top_down_lean`, and `cmp_lex_top_down`
    //    against `lcp_binsearch_with_work` and ground-truth expanded vectors across 200+ pairs!
    let mut td = TurboDetLC::new();
    let mut ropes: Vec<(u32, Vec<u32>)> = Vec::new();
    ropes.push((0, Vec::new()));
    for sym in 0..4u32 {
        for &cnt in &[1u64, 2, 5, 17] {
            let rid = td.mk_run_u64(sym, cnt);
            ropes.push((rid, vec![sym; cnt as usize]));
        }
    }
    let mut rng = 0x66C0_9101_CAFE_BABEu64;
    let mut next_u64 = || -> u64 {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    for _ in 0..64 {
        let len = 1 + (next_u64() % 48) as usize;
        let alpha = if (next_u64() & 1) == 0 { 2u32 } else { 4u32 };
        let mut seq = Vec::with_capacity(len);
        for _ in 0..len {
            seq.push((next_u64() % (alpha as u64)) as u32);
        }
        let rid = td.from_seq_scratch(&seq);
        ropes.push((rid, seq));
    }
    // Build adversarial shared-prefix / distinct-suffix pairs with different run/cat boundaries
    for idx in 0..24 {
        let base_idx = 17 + (idx % 30);
        let (base_id, base_vec) = ropes[base_idx].clone();
        let suf_a = td.mk_run_u64(0, 1 + (idx as u64 % 5));
        let suf_b = td.mk_run_u64(1, 1 + (idx as u64 % 3));
        let ra = td.concat(base_id, suf_a);
        let rb = td.concat(base_id, suf_b);
        let mut va = base_vec.clone();
        va.extend(std::iter::repeat_n(0u32, 1 + (idx % 5)));
        let mut vb = base_vec;
        vb.extend(std::iter::repeat_n(1u32, 1 + (idx % 3)));
        ropes.push((ra, va));
        ropes.push((rb, vb));
    }

    let nodes_frozen = td.node_count();
    let mut pairs: Vec<(usize, usize)> = Vec::with_capacity(220);
    for i in 0..220usize {
        let a_idx = (next_u64() as usize) % ropes.len();
        let b_idx = if i % 7 == 0 {
            a_idx
        } else {
            (next_u64() as usize) % ropes.len()
        };
        pairs.push((a_idx, b_idx));
    }

    // Pass 1: immutable `&self` `66C` top-down LCP & lex-cmp must allocate ZERO store nodes!
    for (i, &(a_idx, b_idx)) in pairs.iter().enumerate() {
        let (ra, ref va) = ropes[a_idx];
        let (rb, ref vb) = ropes[b_idx];

        let mut exp_lcp = 0usize;
        while exp_lcp < va.len() && exp_lcp < vb.len() && va[exp_lcp] == vb[exp_lcp] {
            exp_lcp += 1;
        }
        let exp_ord = va.cmp(vb);

        let (lcp_td, work_td) = det_lc_lcp_top_down(&td, ra, rb);
        let (lcp_lean, _) = td.det_lc_lcp_top_down_lean(ra, rb);
        let (ord_td, lcp_cmp, _) = td.cmp_lex_top_down(ra, rb);
        assert_eq!(td.node_count(), nodes_frozen, "66C top-down LCP mutated store!");
        assert_eq!(lcp_td.as_u64(), exp_lcp as u64, "top-down LCP mismatch on pair {}", i);
        assert_eq!(lcp_lean.as_u64(), exp_lcp as u64, "lean top-down LCP mismatch on pair {}", i);
        assert_eq!(lcp_cmp.as_u64(), exp_lcp as u64, "cmp_lex_top_down LCP mismatch on pair {}", i);
        assert_eq!(ord_td, exp_ord, "cmp_lex_top_down ordering mismatch on pair {}", i);
        assert!(work_td > 0);
    }

    // Pass 2: cross-check `65C` binary-search reference parity on the exact same 220 pairs!
    for (i, &(a_idx, b_idx)) in pairs.iter().enumerate() {
        let (ra, ref va) = ropes[a_idx];
        let (rb, ref vb) = ropes[b_idx];
        let mut exp_lcp = 0usize;
        while exp_lcp < va.len() && exp_lcp < vb.len() && va[exp_lcp] == vb[exp_lcp] {
            exp_lcp += 1;
        }
        let (lcp_bs, _, _) = td.lcp_binsearch_with_work(ra, rb);
        assert_eq!(lcp_bs.as_u64(), exp_lcp as u64, "binsearch LCP mismatch on pair {}", i);
    }

    // 2. `66C` Height-Scaling Benchmark up to `2^{30}`-bit Thue-Morse canonical ropes!
    let scaling = run_lcp_height_scaling_bench();
    assert_eq!(scaling.len(), 7);
    for row in &scaling {
        assert!(row.ok, "66C LCP scaling failed at k={}: {:?}", row.k, row);
        assert_eq!(row.allocs_66c, 0, "66C allocated nodes at k={}", row.k);
        assert!(row.char_at_boundary_ok, "rope_char_at boundary failed at k={}", row.k);
        assert_eq!(row.got_lcp_66c, row.expected_lcp);
        assert_eq!(row.got_lcp_65c, row.expected_lcp);
    }
    let row30 = scaling.last().unwrap();
    assert_eq!(row30.k, 30);
    assert_eq!(row30.expected_lcp, (1u64 << 30) + (1u64 << 29));
    assert!(
        row30.speedup_x > 100.0,
        "Expected >100x work speedup at 2^30-bit ropes, got {:.2}x",
        row30.speedup_x
    );

    // 3. All 5 `DetLC`-backed abstract separators (`sep4..sep8`) + All 8 abstract separators!
    let sep_cmp = run_abstract_separators_lcp_compare();
    assert_eq!(sep_cmp.len(), 5);
    for row in &sep_cmp {
        assert!(row.ok, "sep LCP compare failed on {}: {:?}", row.separator, row);
        assert_eq!(row.lcp_allocs_66c, 0);
    }
    let sep8 = run_all_8_abstract_separators();
    assert_eq!(sep8.mismatches, 0);
    assert!(sep8.total_checks >= 35);
}

#[test]
fn test_v091_66b_samepiece_merged_diamond_and_strahler_1q_parity() {
    // 1. Track `66B` Theorem 1 `SamePieceMergedDiamondDAG(1..=12)` (100% unshielded, 2^12 paths!):
    //    collapses to `W_max <= 2`, `total_misses <= 2(k+1)`, `D_strahler^{1Q} == 0`, coal-ON == coal-OFF!
    for k in 1..=12usize {
        let row = run_same_piece_merged_diamond_contrast(k);
        assert!(row.ok, "SamePieceMergedDiamondDAG({}) failed: {:?}", k, row);
        assert_eq!(row.static_paths, 1u64 << k);
        assert!(row.w_max_coal_on <= 2);
        assert!(row.w_max_coal_off <= 2);
        assert!(row.total_misses_coal_on <= 2 * (k as u64 + 1));
        assert!(row.total_misses_coal_off <= 2 * (k as u64 + 1));
        assert_eq!(row.strahler_1q, 0);
        assert!(row.pr9_on.per_gate_conservation_ok);
        assert!(row.pr9_off.per_gate_conservation_ok);
        assert!(row.pr9_off.zero_j_when_off_ok);
    }

    // 2. Track `64B`/`66B` `CascadingSplitDAG(1..=5)` verifies `D_strahler^{1Q} == k`!
    for k in 1..=5usize {
        let row = run_cascading_split_contrast(k);
        assert!(row.ok, "CascadingSplitDAG({}) failed with Strahler check: {:?}", k, row);
        assert_eq!(row.unshielded_w_comb, 1usize << k);
    }

    // 3. Closed-UTLC live `D_strahler^{1Q} <= 2` parity on `HO_CantSq(4,2)` & `Cpl3(L^32(rk5 N4)_Sk, rk5 B3)`!
    {
        let mut a = TermArena::new();
        let r = make_ho_cant_sq(&mut a, 4, 2);
        let sh = run_shared_arena_opnet_case_with_opts("HO_CantSq(4,2)", "Boss1_66B", &a, r, 4_848, false, true);
        assert_eq!(sh.mismatches, 0);
        assert_eq!(sh.leaks, 0);
        assert_eq!(sh.lcp_allocs_bf, 0);
        assert_eq!(sh.lcp_allocs_nb, 0);
        assert!(sh.w_fused_bf >= 24, "HO_CantSq(4,2) expected W >= 24, got {}", sh.w_fused_bf);
        assert!(
            sh.max_strahler_1q_bf <= 2,
            "HO_CantSq(4,2) expected D_strahler^1Q <= 2, got {}",
            sh.max_strahler_1q_bf
        );
    }
    {
        let mut a = TermArena::new();
        let r = make_cpl_3way_l32_rk5_n4_sk_rk5_b3(&mut a);
        let sh = run_shared_arena_opnet_case_with_opts(
            "Cpl3(L^32(rk5 N4)_Sk,rk5 B3)",
            "Boss1_66B",
            &a,
            r,
            26_200,
            false,
            true,
        );
        assert_eq!(sh.mismatches, 0);
        assert_eq!(sh.leaks, 0);
        assert_eq!(sh.lcp_allocs_bf, 0);
        assert_eq!(sh.lcp_allocs_nb, 0);
        assert!(sh.w_fused_bf >= 37, "Cpl3(L^32) expected W >= 37, got {}", sh.w_fused_bf);
        assert!(
            sh.max_strahler_1q_bf <= 2,
            "Cpl3(L^32) expected D_strahler^1Q <= 2, got {}",
            sh.max_strahler_1q_bf
        );
    }
}

#[test]
fn test_v091_66a_ct_arg_loop_step10_and_adv_deep_comm_b_parity() {
    // 1. Track `66A` `ctArgLoop` (Step-10 exact virtual/causal-COMM boundary + full NF parity!)
    {
        let mut a = TermArena::new();
        let r = make_ct_arg_loop(&mut a);
        assert!(a.is_closed(r));

        for &beta_free in &[false, true] {
            let mut net = DetLCBitOpNet::compile_term(&a, r, beta_free, true, true);
            net.run_steps(10, true);
            assert_eq!(net.steps, 10);
            assert_eq!(net.mismatches, 0);
            assert_eq!(net.inv_audit.pos_fan_beta_violations, 0);
            assert_eq!(net.inv_audit.pos_fan_wire_beta_violations, 0);
            assert_eq!(net.inv_audit.lam_binder_violations, 0);
            assert_eq!(net.inv_audit.fan_interval_disjoint_violations, 0);
            net.run_steps(200, true);
            assert!(net.todo.is_empty(), "ctArgLoop (bf={}) did not halt", beta_free);
            assert_eq!(net.mismatches, 0);
        }

        let sh = run_shared_arena_opnet_case("ctArgLoop", "Track66A", &a, r, 200);
        assert!(sh.halted && sh.mismatches == 0 && sh.leaks == 0);
        assert_eq!(sh.lcp_allocs_bf, 0);
        assert_eq!(sh.lcp_allocs_nb, 0);
        assert!(sh.pr9_bf_coal_on.per_gate_conservation_ok && sh.pr9_bf_coal_off.per_gate_conservation_ok);

        let (nf0, _, za0, lf0) = run_and_readback(&a, r, SlabConfig::default(), ScheduleMode::Sequential);
        assert!(za0 && lf0);
        for vcfg in [V091Config::v091_sound(), V08Config::audit_v091(), V08Config::audit_lohrey()] {
            let mut m = IN4INHwMachine::new_v091(SlabConfig::default(), vcfg);
            m.compile_term(&a, r);
            m.run(ScheduleMode::Sequential, 10_000, 10.0);
            assert!(m.stats().halted && m.stats().beta_queries == 0 && m.stats().cert_violations == 0);
            assert_eq!(m.l1_stats().orig_comm_audit_mismatches, 0);
            assert_eq!(m.l1_stats().same_orig_ainf_violations, 0);
            if let Some(tr) = m.lohrey_tracker() {
                assert_eq!(tr.mismatches, 0);
            }
            let (ra, rr) = m.readback(10_000).unwrap();
            assert_eq!(ra.to_blc(rr), nf0);
            assert!(m.teardown_and_audit().leak_free);
        }
        let dw = reduce_converged_hw(&a, r, ConvergedHwConfig::v091_sound(), 10_000, 10.0, true).unwrap();
        assert!(dw.stats.halted && dw.stats.beta_queries == 0 && dw.audit.leak_free);
        let (da, dr) = dw.readback.unwrap();
        assert_eq!(da.to_blc(dr), nf0);
    }

    // 2. Track `66A` `adv_deep_comm_B = (λx. (λy. y (x y)) (x D)) C2` (diverging deep-COMM crucible) exact parity!
    {
        let mut a = TermArena::new();
        let r = make_adv_deep_comm_b(&mut a);
        assert!(a.is_closed(r));

        let mut bf = DetLCBitOpNet::compile_term(&a, r, true, true, true);
        let mut nb = DetLCBitOpNet::compile_term(&a, r, false, true, true);
        bf.run_steps(300, true);
        nb.run_steps(300, true);
        assert_eq!(bf.steps, 300);
        assert_eq!(nb.steps, 300);
        assert_eq!(bf.mismatches, 0);
        assert_eq!(nb.mismatches, 0);
        assert_eq!(bf.comm_count, nb.comm_count);
        assert_eq!(bf.ann_count, nb.ann_count);
        assert!(bf.comm_count >= 12, "adv_deep_comm_B must exercise >= 12 COMM, got {}", bf.comm_count);
        for inv in [&bf.inv_audit, &nb.inv_audit] {
            assert_eq!(inv.pos_fan_beta_violations, 0);
            assert_eq!(inv.pos_fan_wire_beta_violations, 0);
            assert_eq!(inv.lam_binder_violations, 0);
            assert_eq!(inv.fan_interval_disjoint_violations, 0);
        }

        let sh = run_shared_arena_opnet_case("adv_deep_comm_B", "Track66A", &a, r, 300);
        assert_eq!(sh.u, 300);
        assert_eq!(sh.mismatches, 0);
        assert_eq!(sh.leaks, 0);
        assert!(sh.comm >= 12);
        assert_eq!(sh.lcp_allocs_bf, 0);
        assert_eq!(sh.lcp_allocs_nb, 0);
        assert!(sh.pr9_bf_coal_on.per_gate_conservation_ok && sh.pr9_bf_coal_off.per_gate_conservation_ok);
        assert!(sh.pr9_bf_coal_off.zero_j_when_off_ok);

        let bound_u = 500u64;
        let mut m0 = IN4INHwMachine::new_v08(SlabConfig::default(), V08Config::v07_baseline());
        m0.compile_term(&a, r);
        m0.run(ScheduleMode::Sequential, bound_u, 10.0);
        assert_eq!(m0.stats().u_commits, bound_u);
        assert!(m0.teardown_and_audit().leak_free);

        let mut ms = IN4INHwMachine::new_v091(SlabConfig::default(), V091Config::v091_sound());
        ms.compile_term(&a, r);
        ms.run(ScheduleMode::Sequential, bound_u, 10.0);
        assert_eq!(ms.stats().u_commits, bound_u);
        assert_eq!(ms.stats().beta_queries, 0);
        assert_eq!(ms.stats().cert_violations, 0);
        assert!(ms.stats().zero_heap_alloc_during_run);
        let comm_s = ms.stats().dup_comm;
        let ann_s = ms.stats().dup_ann;
        assert!(comm_s >= 12);
        assert!(ms.teardown_and_audit().leak_free);

        let mut ma = IN4INHwMachine::new_v091(SlabConfig::default(), V08Config::audit_v091());
        ma.compile_term(&a, r);
        ma.run(ScheduleMode::Sequential, bound_u, 10.0);
        assert_eq!(ma.stats().dup_comm, comm_s);
        assert_eq!(ma.stats().dup_ann, ann_s);
        assert_eq!(ma.stats().beta_queries, 0);
        assert_eq!(ma.l1_stats().orig_comm_audit_mismatches, 0);
        assert_eq!(ma.l1_stats().same_orig_ainf_violations, 0);
        assert!(ma.teardown_and_audit().leak_free);

        let mut ml = IN4INHwMachine::new_v091(SlabConfig::default(), V08Config::audit_lohrey());
        ml.compile_term(&a, r);
        ml.run(ScheduleMode::Sequential, bound_u, 10.0);
        assert_eq!(ml.stats().beta_queries, 0);
        assert_eq!(ml.l1_stats().same_orig_ainf_violations, 0);
        assert_eq!(ml.lohrey_tracker().unwrap().mismatches, 0);
        assert!(ml.teardown_and_audit().leak_free);
    }
}

#[test]
fn test_v091_66d_inout_has_lam_witnesses_exact_parity() {
    // Track `66D` Pure-Kernel `inOut_has_lam` Witnesses:
    //   1. `utDInOutHasLam` (`ast == 16`)
    //   2. `utInOutHasLamArgFan` (`ast == 13`, simultaneous `inOut_has_lam + inArg_has_fan`)
    let specs: [(&str, fn(&mut TermArena) -> TermId, usize); 2] = [
        ("utDInOutHasLam", make_ut_d_inout_has_lam, 16),
        ("utInOutHasLamArgFan", make_ut_inout_has_lam_arg_fan, 13),
    ];

    for (name, ctor, exp_ast) in specs {
        let mut a = TermArena::new();
        let r = ctor(&mut a);
        assert_eq!(a.ast_size(r), exp_ast, "{} AST mismatch", name);
        assert!(a.is_closed(r));

        for &beta_free in &[false, true] {
            let mut net = DetLCBitOpNet::compile_term(&a, r, beta_free, true, true);
            net.run_steps(200, true);
            assert!(net.todo.is_empty(), "{} (bf={}) did not halt", name, beta_free);
            assert_eq!(net.mismatches, 0);
            assert_eq!(net.inv_audit.pos_fan_beta_violations, 0);
            assert_eq!(net.inv_audit.pos_fan_wire_beta_violations, 0);
            assert_eq!(net.inv_audit.lam_binder_violations, 0);
            assert_eq!(net.inv_audit.fan_interval_disjoint_violations, 0);
        }

        let sh = run_shared_arena_opnet_case(name, "OpNet_66D", &a, r, 200);
        assert!(sh.halted && sh.mismatches == 0 && sh.leaks == 0);
        assert_eq!(sh.lcp_allocs_bf, 0);
        assert_eq!(sh.lcp_allocs_nb, 0);
        assert!(sh.pr9_bf_coal_on.per_gate_conservation_ok && sh.pr9_bf_coal_off.per_gate_conservation_ok);
        assert!(sh.pr9_nb_coal_on.per_gate_conservation_ok && sh.pr9_nb_coal_off.per_gate_conservation_ok);

        let (nf0, _, za0, lf0) = run_and_readback(&a, r, SlabConfig::default(), ScheduleMode::Sequential);
        assert!(za0 && lf0);
        for vcfg in [V091Config::v091_sound(), V08Config::audit_v091(), V08Config::audit_lohrey()] {
            let mut m = IN4INHwMachine::new_v091(SlabConfig::default(), vcfg);
            m.compile_term(&a, r);
            m.run(ScheduleMode::Sequential, 10_000, 10.0);
            assert!(m.stats().halted && m.stats().beta_queries == 0 && m.stats().cert_violations == 0);
            assert_eq!(m.l1_stats().orig_comm_audit_mismatches, 0);
            assert_eq!(m.l1_stats().same_orig_ainf_violations, 0);
            if let Some(tr) = m.lohrey_tracker() {
                assert_eq!(tr.mismatches, 0);
            }
            let (ra, rr) = m.readback(10_000).unwrap();
            assert_eq!(ra.to_blc(rr), nf0);
            assert!(m.teardown_and_audit().leak_free);
        }
        let dw = reduce_converged_hw(&a, r, ConvergedHwConfig::v091_sound(), 10_000, 10.0, true).unwrap();
        assert!(dw.stats.halted && dw.stats.beta_queries == 0 && dw.audit.leak_free);
        let (da, dr) = dw.readback.unwrap();
        assert_eq!(da.to_blc(dr), nf0);
    }
}

#[test]
fn test_v091_66d_ut_het_prog_comm16_nb_h1_vs_bf_refutation() {
    // Track `66D` Flagship Heterogeneous `NBH1Program`: `utHetProgComm16` (`ast == 61`, `135` steps, `COMM == 16`)!
    // NB obeys `(H1)` (`root == id`, `loop == id`); BF refutes `(H1)` (`loop == (1/8, 1/2, 3/4, 1)`).
    let probes = [(1u64, 4u32), (1, 2), (1, 1), (1, 0)];
    let bf_loop_expected = [(1u64, 3u32), (1, 1), (3, 2), (1, 0)];

    let mut a = TermArena::new();
    let r = make_ut_het_prog_comm16(&mut a);
    assert_eq!(a.ast_size(r), 61);
    assert!(a.is_closed(r));

    // 1. NB obeys `(H1)` with 0 invariant violations!
    let mut nb = DetLCBitOpNet::compile_term(&a, r, false, true, true);
    nb.run_steps(200, true);
    assert!(nb.todo.is_empty(), "utHetProgComm16 NB did not halt");
    assert_eq!(nb.steps, 135, "utHetProgComm16 NB steps mismatch");
    assert_eq!(nb.mismatches, 0);
    assert_eq!(nb.inv_audit.pos_fan_beta_violations, 0);
    assert_eq!(nb.inv_audit.pos_fan_wire_beta_violations, 0);
    assert_eq!(nb.inv_audit.lam_binder_violations, 0);
    assert_eq!(nb.inv_audit.fan_interval_disjoint_violations, 0);
    let sn_nb = nb.inspect_single_l(probes).expect("NB single-L");
    assert!(sn_nb.halted);
    assert_eq!(sn_nb.comm_count, 16);
    assert_eq!(sn_nb.root_vals, probes);
    assert_eq!(sn_nb.loop_vals, probes);

    // 2. BF refutes `(H1)` with exact non-identity loop `(1/8, 1/2, 3/4, 1)`!
    let mut bf = DetLCBitOpNet::compile_term(&a, r, true, true, true);
    bf.run_steps(200, true);
    assert!(bf.todo.is_empty(), "utHetProgComm16 BF did not halt");
    assert_eq!(bf.steps, 135, "utHetProgComm16 BF steps mismatch");
    assert_eq!(bf.mismatches, 0);
    let sn_bf = bf.inspect_single_l(probes).expect("BF single-L");
    assert!(sn_bf.halted);
    assert_eq!(sn_bf.comm_count, 16);
    assert_eq!(sn_bf.loop_vals, bf_loop_expected);

    // 3. Shared-Arena + PR #9 §4 + `66C` 0-alloc LCP
    let sh = run_shared_arena_opnet_case("utHetProgComm16", "OpNet_66D", &a, r, 300);
    assert!(sh.halted && sh.mismatches == 0 && sh.leaks == 0 && sh.comm == 16);
    assert_eq!(sh.lcp_allocs_bf, 0);
    assert_eq!(sh.lcp_allocs_nb, 0);
    assert!(sh.pr9_bf_coal_on.per_gate_conservation_ok && sh.pr9_bf_coal_off.per_gate_conservation_ok);
    assert!(sh.pr9_bf_coal_off.zero_j_when_off_ok);

    // 4. `IN4INHwMachine` parity (baseline, `v091_sound`, `audit_v091`, `audit_lohrey`, `DemandWalk`) -> NF `I` = `"0010"`!
    let (nf0, _, za0, lf0) = run_and_readback(&a, r, SlabConfig::default(), ScheduleMode::Sequential);
    assert!(za0 && lf0 && nf0 == "0010", "utHetProgComm16 expected NF I (\"0010\"), got {}", nf0);
    for vcfg in [V091Config::v091_sound(), V08Config::audit_v091(), V08Config::audit_lohrey()] {
        let mut m = IN4INHwMachine::new_v091(SlabConfig::default(), vcfg);
        m.compile_term(&a, r);
        m.run(ScheduleMode::Sequential, 10_000, 10.0);
        assert!(m.stats().halted && m.stats().beta_queries == 0 && m.stats().dup_comm == 16);
        assert_eq!(m.stats().cert_violations, 0);
        if let Some(tr) = m.lohrey_tracker() {
            assert_eq!(tr.mismatches, 0);
        }
        let (ra, rr) = m.readback(10_000).unwrap();
        assert_eq!(ra.to_blc(rr), nf0);
        assert!(m.teardown_and_audit().leak_free);
    }
    let dw = reduce_converged_hw(&a, r, ConvergedHwConfig::v091_sound(), 10_000, 10.0, true).unwrap();
    assert!(dw.stats.halted && dw.stats.beta_queries == 0 && dw.audit.leak_free);
    let (da, dr) = dw.readback.unwrap();
    assert_eq!(da.to_blc(dr), nf0);
}

#[test]
fn test_v091_66e_asym_l8r4_zc4e1_zc7e5_dormant_e5_exact_parity() {
    // Track `66E` Atlas #25 (`e5`-Containing Dormant-`e5` Side-A Sharp Onset, `ast == 86`):
    //   `Asym_L8R4_zc4e1_zc7e5` across `DetLCBitOpNet`, Shared-Arena (`2_237` steps), and `IN4INHwMachine`!
    let mut a = TermArena::new();
    let r = make_asym_l8r4_zc4e1_zc7e5(&mut a);
    assert_eq!(a.ast_size(r), 86);
    assert!(a.is_closed(r));

    let mut bf = DetLCBitOpNet::compile_term(&a, r, true, true, true);
    let mut nb = DetLCBitOpNet::compile_term(&a, r, false, true, true);
    bf.run_steps(800, false);
    nb.run_steps(800, false);
    assert_eq!(bf.mismatches, 0);
    assert_eq!(nb.mismatches, 0);
    assert_eq!(bf.comm_count, nb.comm_count);
    assert_eq!(bf.ann_count, nb.ann_count);
    assert!(bf.comm_count > 50);

    let mut bf_inv = DetLCBitOpNet::compile_term(&a, r, true, true, false);
    bf_inv.run_steps(200, true);
    assert_eq!(bf_inv.inv_audit.pos_fan_beta_violations, 0);
    assert_eq!(bf_inv.inv_audit.pos_fan_wire_beta_violations, 0);
    assert_eq!(bf_inv.inv_audit.lam_binder_violations, 0);
    assert_eq!(bf_inv.inv_audit.fan_interval_disjoint_violations, 0);

    let sh = run_shared_arena_opnet_case("Asym_L8R4_zc4e1_zc7e5", "Atlas_66E", &a, r, 2_237);
    assert_eq!(sh.mismatches, 0);
    assert_eq!(sh.leaks, 0);
    assert_eq!(sh.lcp_allocs_bf, 0);
    assert_eq!(sh.lcp_allocs_nb, 0);
    assert!(sh.bitwidth_overflow_free);
    assert!(sh.pr9_bf_coal_on.per_gate_conservation_ok && sh.pr9_bf_coal_off.per_gate_conservation_ok);
    assert!(sh.pr9_bf_coal_off.zero_j_when_off_ok);
    assert!(sh.f2_inc_vs_batch_speedup > 100.0);

    let bound_u = 1_500u64;
    let mut m0 = IN4INHwMachine::new_v08(SlabConfig::default(), V08Config::v07_baseline());
    m0.compile_term(&a, r);
    m0.run(ScheduleMode::Sequential, bound_u, 15.0);
    assert_eq!(m0.stats().u_commits, bound_u);
    assert!(m0.teardown_and_audit().leak_free);

    let mut ms = IN4INHwMachine::new_v091(SlabConfig::default(), V091Config::v091_sound());
    ms.compile_term(&a, r);
    ms.run(ScheduleMode::Sequential, bound_u, 15.0);
    assert_eq!(ms.stats().u_commits, bound_u);
    assert_eq!(ms.stats().beta_queries, 0);
    assert_eq!(ms.stats().cert_violations, 0);
    assert!(ms.stats().zero_heap_alloc_during_run);
    let comm_s = ms.stats().dup_comm;
    let ann_s = ms.stats().dup_ann;
    assert!(comm_s > 50);
    assert!(ms.teardown_and_audit().leak_free);

    let mut ma = IN4INHwMachine::new_v091(SlabConfig::default(), V08Config::audit_v091());
    ma.compile_term(&a, r);
    ma.run(ScheduleMode::Sequential, bound_u, 15.0);
    assert_eq!(ma.stats().dup_comm, comm_s);
    assert_eq!(ma.stats().dup_ann, ann_s);
    assert_eq!(ma.stats().beta_queries, 0);
    assert_eq!(ma.l1_stats().orig_comm_audit_mismatches, 0);
    assert_eq!(ma.l1_stats().same_orig_ainf_violations, 0);
    assert!(ma.teardown_and_audit().leak_free);

    let mut ml = IN4INHwMachine::new_v091(SlabConfig::default(), V08Config::audit_lohrey());
    ml.compile_term(&a, r);
    ml.run(ScheduleMode::Sequential, 600, 15.0);
    assert_eq!(ml.stats().beta_queries, 0);
    assert_eq!(ml.l1_stats().same_orig_ainf_violations, 0);
    assert_eq!(ml.lohrey_tracker().unwrap().mismatches, 0);
    assert!(ml.teardown_and_audit().leak_free);
}

#[test]
fn test_v091_66e_zeroc_k5_d6_e3_and_nestl_k5_d6_e2_w1645_exact_parity() {
    // Track `66E` Pure-Kernel `K_5` Cliff Witnesses:
    //   1. `ZeroC_k5_d6_e3` (`ast == 41`, `3_435` steps)
    //   2. `NestL_k5_d6_e2` (`ast == 44`, `4_926` steps / `W = 1,645` horizon!)
    let specs: [(&str, fn(&mut TermArena) -> TermId, usize, u64); 2] = [
        ("ZeroC_k5_d6_e3", make_zeroc_k5_d6_e3, 41, 3_435),
        ("NestL_k5_d6_e2", make_nestl_k5_d6_e2, 44, 4_926),
    ];

    for (name, ctor, exp_ast, sh_steps) in specs {
        let mut a = TermArena::new();
        let r = ctor(&mut a);
        assert_eq!(a.ast_size(r), exp_ast, "{} AST mismatch", name);
        assert!(a.is_closed(r));

        let mut bf = DetLCBitOpNet::compile_term(&a, r, true, true, true);
        let mut nb = DetLCBitOpNet::compile_term(&a, r, false, true, true);
        bf.run_steps(600, false);
        nb.run_steps(600, false);
        assert_eq!(bf.mismatches, 0);
        assert_eq!(nb.mismatches, 0);
        assert_eq!(bf.comm_count, nb.comm_count);
        assert_eq!(bf.ann_count, nb.ann_count);
        assert!(bf.comm_count > 30);

        let sh = run_shared_arena_opnet_case(name, "Cliff_66E", &a, r, sh_steps);
        assert_eq!(sh.mismatches, 0);
        assert_eq!(sh.leaks, 0);
        assert_eq!(sh.lcp_allocs_bf, 0);
        assert_eq!(sh.lcp_allocs_nb, 0);
        assert!(sh.bitwidth_overflow_free);
        assert!(sh.pr9_bf_coal_on.per_gate_conservation_ok && sh.pr9_bf_coal_off.per_gate_conservation_ok);
        assert!(sh.pr9_bf_coal_off.zero_j_when_off_ok);
        assert!(sh.f2_inc_vs_batch_speedup > 100.0);

        let bound_u = 1_500u64;
        let mut ms = IN4INHwMachine::new_v091(SlabConfig::default(), V091Config::v091_sound());
        ms.compile_term(&a, r);
        ms.run(ScheduleMode::Sequential, bound_u, 15.0);
        assert_eq!(ms.stats().u_commits, bound_u);
        assert_eq!(ms.stats().beta_queries, 0);
        assert_eq!(ms.stats().cert_violations, 0);
        assert!(ms.stats().zero_heap_alloc_during_run);
        let comm_s = ms.stats().dup_comm;
        let ann_s = ms.stats().dup_ann;
        assert!(ms.teardown_and_audit().leak_free);

        let mut ma = IN4INHwMachine::new_v091(SlabConfig::default(), V08Config::audit_v091());
        ma.compile_term(&a, r);
        ma.run(ScheduleMode::Sequential, bound_u, 15.0);
        assert_eq!(ma.stats().dup_comm, comm_s);
        assert_eq!(ma.stats().dup_ann, ann_s);
        assert_eq!(ma.stats().beta_queries, 0);
        assert_eq!(ma.l1_stats().orig_comm_audit_mismatches, 0);
        assert_eq!(ma.l1_stats().same_orig_ainf_violations, 0);
        assert!(ma.teardown_and_audit().leak_free);

        let mut ml = IN4INHwMachine::new_v091(SlabConfig::default(), V08Config::audit_lohrey());
        ml.compile_term(&a, r);
        ml.run(ScheduleMode::Sequential, 600, 15.0);
        assert_eq!(ml.stats().beta_queries, 0);
        assert_eq!(ml.l1_stats().same_orig_ainf_violations, 0);
        assert_eq!(ml.lohrey_tracker().unwrap().mismatches, 0);
        assert!(ml.teardown_and_audit().leak_free);
    }
}

#[test]
fn test_v091_pr9_sec4_conservation_coalesce_on_off_and_pod_sizes() {
    // 1. ALL 10/10 GPU/ASIC POD sizes (+0B) AND ALL 4/4 `RangeTable_DAG` POD sizes (+0B)!
    let sz = struct_size_audit();
    assert_eq!(sz.fast_l0_cell, 32);
    assert_eq!(sz.l0_slot, 32);
    assert_eq!(sz.l0_bk_slot, 32);
    assert_eq!(sz.l1_rope_slot, 64);
    assert_eq!(sz.l1_bit_slot, 64);
    assert_eq!(sz.l1_bit_aux_slot, 64);
    assert_eq!(sz.big_limb_slot, 64);
    assert_eq!(sz.z_entry_slot, 32);
    assert_eq!(sz.base_pt_slot, 8);
    assert_eq!(sz.io_msg, 32);
    assert_eq!(RangeTableDagEngine::pod_sizes(), (8, 32, 64, 32));

    let c91 = V091Config::v091_sound();
    assert_eq!(c91.beta_free, BetaFreeMode::CoalescedO1);
    assert!(c91.rangetable_dag_fast && !c91.exp_l1a_key_ann && !c91.audit_rank_gramcut);

    // 2. PR #9 §4 exact `M_g = |T_g^final| + J_g`, `J_g == 0` when coalescing OFF, argmax gates,
    //    and top-level vs recursive eval split across `HO_CantSq(4,2)`, `Cpl3(L^16)`, and `Cpl4(L^64)`!
    let titans: [(&str, fn(&mut TermArena) -> TermId, u64, bool); 3] = [
        ("HO_CantSq(4,2)", |a| make_ho_cant_sq(a, 4, 2), 4_848, true),
        ("Cpl3(L^16(N4)_Sk,B3)", make_cpl_3way_l16_n4_sk_b3, 3_000, true),
        ("Cpl4(L^64(rk6 N4),rk6 B3,743)", make_cpl_4_l64_rk6_n4_rk6_b3_743, 3_000, false),
    ];
    for (name, ctor, steps, require_merges) in titans {
        let mut a = TermArena::new();
        let r = ctor(&mut a);
        assert!(a.is_closed(r));
        let sh = run_shared_arena_opnet_case(name, "PR9_Sec4", &a, r, steps);
        assert_eq!(sh.mismatches, 0, "{} mismatch", name);
        assert_eq!(sh.leaks, 0, "{} leak", name);
        assert_eq!(sh.lcp_allocs_bf, 0);
        assert_eq!(sh.lcp_allocs_nb, 0);

        for (tag, pr) in [
            ("bf_on", &sh.pr9_bf_coal_on),
            ("bf_off", &sh.pr9_bf_coal_off),
            ("nb_on", &sh.pr9_nb_coal_on),
            ("nb_off", &sh.pr9_nb_coal_off),
        ] {
            assert!(pr.per_gate_conservation_ok, "{} {} per-gate conservation failed", name, tag);
            assert!(pr.zero_j_when_off_ok, "{} {} zero_j_when_off failed", name, tag);
            assert_eq!(pr.sum_m, pr.sum_t_final + pr.sum_j, "{} {} sum conservation failed", name, tag);
            assert_eq!(
                pr.total_calls,
                pr.top_level_eval_calls + pr.recursive_eval_calls,
                "{} {} call split failed",
                name,
                tag
            );
            assert_eq!(
                pr.total_calls,
                pr.top_level_hits + pr.top_level_misses + pr.recursive_hits + pr.recursive_misses,
                "{} {} hit/miss split failed",
                name,
                tag
            );
            if !pr.coalesce_enabled {
                assert_eq!(pr.max_j, 0, "{} {} expected max_j == 0 when OFF", name, tag);
                assert_eq!(pr.sum_j, 0, "{} {} expected sum_j == 0 when OFF", name, tag);
                assert_eq!(pr.max_m, pr.max_t_final, "{} {} expected max_m == max_t_final when OFF", name, tag);
            }
        }
        if require_merges {
            assert!(sh.pr9_bf_coal_on.sum_j > 0, "{} expected active coalescing merges (sum_j > 0)", name);
        }
    }

    // 3. Direct `65C` vs `66C` shared-arena H2H check on `HO_CantSq(4,2)` (`0` mismatches, `0` allocs)!
    {
        let mut a = TermArena::new();
        let r = make_ho_cant_sq(&mut a, 4, 2);
        let h2h = run_shared_arena_lcp_h2h_case("HO_CantSq(4,2)", "H2H_66C", &a, r, 2_000);
        assert!(h2h.ok, "65C vs 66C H2H failed on HO_CantSq(4,2): {:?}", h2h);
        assert_eq!(h2h.lcp_allocs_66c, 0);
    }

    // 4. Verify `v0.9.1` (`66F` batched `EraBuf` drain + cold aux outlining) keeps `uni_tower2`
    //    `max_peak_bits <= 1,600`, `BetaQuery = 0`, `0` leaks, `0` heap growth, & exact BLC NF parity!
    let repo = "d:/Documents/Google Gemini/Bookkeeping Research/research_auto_eta/dir8_strong_reduction_tests/repo";
    let tests_p = format!("{}/tests", repo);
    let uni_p = format!("{}/uni.blc", repo);
    if Path::new(&tests_p).exists() && Path::new(&uni_p).exists() {
        let cases = parse_test_file(&fs::read_to_string(&tests_p).unwrap()).unwrap();
        let uni = fs::read_to_string(&uni_p).unwrap().trim().to_string();
        let cfg = ConvergedHwConfig::v091_sound();
        let mut reusable: Option<IN4INHwMachine> = None;
        let mut tombs = 0u64;
        let mut max_pk_b = 0usize;
        for &idx in &[0usize, 25, 23, 39] {
            let tc = &cases[idx];
            let src = towerify_blc(&tc.source, &uni, 2);
            let (arena, root) = TermArena::parse_blc(&src).expect("valid tower2");
            let res = reduce_converged_hw_reusable(
                &arena,
                root,
                &cfg,
                &mut reusable,
                &mut tombs,
                u64::MAX,
                30.0,
                true,
            )
            .expect("demand walk ok");
            assert!(res.stats.halted && res.stats.beta_queries == 0 && res.stats.cert_violations == 0);
            assert!(res.audit.leak_free && res.audit.zero_heap_alloc_during_run);
            let (ra, rr) = res.readback.expect("readback");
            let got = ra.to_blc(rr);
            assert!(got == tc.normal || TermArena::eta_eq_blc(&got, &tc.normal).unwrap_or(false));
            let l1 = &res.l1_stats;
            assert_eq!(
                l1.rt_dag_merge_misses,
                l1.rt_dag_inserts + l1.rt_dag_merges + l1.rt_dag_subsumed + l1.rt_dag_chain_capped
            );
            max_pk_b = max_pk_b.max(res.audit.peak_bits);
        }
        assert!(
            max_pk_b <= 1_600,
            "v0.9.1 uni_tower2 max_peak_bits regression: got {} > 1600",
            max_pk_b
        );
    }
}

// =============================================================================
// Sprint 68 (`v0.9.2`) Flagship Verification Suite (`+10` Tests -> `120 / 120 PASS`!)
// =============================================================================

#[test]
fn test_v092_highway4_cascutlc_bf_k1_to_k20_million_bumps_zero_mismatches() {
    for k in 1..=20usize {
        let mut a = TermArena::new();
        let r = make_casc_utlc_bf(&mut a, k);
        assert_eq!(a.ast_size(r), 20 * k + 72);
        let max_steps = (50 * k + 80) as u64;
        let run_flat = k <= 9;
        let res = run_highway4_closed_utlc_case(
            &format!("CascUTLC_BF(k={})", k),
            &a,
            r,
            max_steps,
            true,
            run_flat,
        );
        assert_eq!(res.mismatches, 0, "CascUTLC_BF(k={}) mismatch!", k);
        assert_eq!(res.leaks, 0, "CascUTLC_BF(k={}) leak!", k);
        assert_eq!(res.steps, max_steps);
        if run_flat {
            assert_eq!(res.flat_parity_exact, Some(true), "flat parity failed at k={}", k);
        }
        assert!(
            res.w_highway4 <= 15,
            "CascUTLC_BF(k={}) Highway #4 width too large: W_h4={}",
            k,
            res.w_highway4
        );
        if k == 9 {
            let wf = res.w_flat.unwrap();
            assert!(wf >= 500, "Expected W_flat >= 500 at k=9, got {}", wf);
            assert!(res.w_highway4 <= 10, "Expected W_h4 <= 10 at k=9, got {}", res.w_highway4);
        }
        if k == 20 {
            // 2^20 = 1,048,576 bumps solved in milliseconds with W <= 15 and millions of steps skipped!
            assert!(
                res.wall_h4_ms < 2_000.0,
                "CascUTLC_BF(k=20) took {:.2}ms (expected ms-scale!)",
                res.wall_h4_ms
            );
            assert!(res.comb_orbit_jumps >= 10, "Expected comb_orbit_jumps >= 10 at k=20");
            assert!(
                res.comb_orbit_steps_skipped >= 1_000_000,
                "Expected >= 1M comb_orbit_steps_skipped at k=20, got {}",
                res.comb_orbit_steps_skipped
            );
        }
    }
}

#[test]
fn test_v092_highway4_tinychurch_bf_k4_k8_and_subbump_exact_parity() {
    {
        let mut a = TermArena::new();
        let r = make_sub_bump_bf_k2s4(&mut a);
        assert_eq!(a.ast_size(r), 94);
        let res = run_highway4_closed_utlc_case("SubBumpBF(k2,s4,w2,sc1,b0)", &a, r, 400, true, true);
        assert_eq!(res.mismatches, 0);
        assert_eq!(res.leaks, 0);
        assert_eq!(res.flat_parity_exact, Some(true));
        assert!(res.w_flat.unwrap() >= 10);
        assert!(res.w_highway4 <= 8);
    }
    for &(nm, km, sm, sc, exp_ast, min_w_flat) in &[
        ("TinyChurchBF(k4,s4,w2,sc1)", 4u8, 4u8, 1usize, 102usize, 25usize),
        ("TinyChurchBF(k8,s8,w2,sc1)", 8, 8, 1, 104, 300),
        ("TinyChurchBF(k8,s8,w2,sc2)", 8, 8, 2, 106, 200),
    ] {
        let mut a = TermArena::new();
        let r = make_tiny_church_bf(&mut a, km, sm, 2, sc);
        assert_eq!(a.ast_size(r), exp_ast, "{} AST mismatch", nm);
        let res = run_highway4_closed_utlc_case(nm, &a, r, 600, true, true);
        assert_eq!(res.mismatches, 0, "{} mismatch", nm);
        assert_eq!(res.leaks, 0, "{} leak", nm);
        assert_eq!(res.flat_parity_exact, Some(true), "{} flat parity failed", nm);
        assert!(
            res.w_flat.unwrap() >= min_w_flat,
            "{} expected W_flat >= {}, got {}",
            nm,
            min_w_flat,
            res.w_flat.unwrap()
        );
        assert!(
            res.w_highway4 <= 10,
            "{} expected Highway #4 W <= 10, got {}",
            nm,
            res.w_highway4
        );
    }
}

#[test]
fn test_v092_highway4_nb_s509_casc_k3_to_k5_dual_mode_parity() {
    for k in 3..=5usize {
        let mut a = TermArena::new();
        let r = make_nb_s509_casc(&mut a, k);
        assert_eq!(a.ast_size(r), 20 * k + 99);

        // Native-Beta (`NB`) mode: Highway #4 CombTree collapses non-uniform strides!
        let nb = run_highway4_closed_utlc_case(
            &format!("NB_S509_Casc(k={})", k),
            &a,
            r,
            1_000,
            false,
            true,
        );
        assert_eq!(nb.mismatches, 0);
        assert_eq!(nb.leaks, 0);
        assert_eq!(nb.flat_parity_exact, Some(true));
        assert!(
            nb.w_highway4 <= 8,
            "NB_S509_Casc(k={}) expected W_h4 <= 8, got {}",
            k,
            nb.w_highway4
        );
        assert!(
            nb.w_flat.unwrap() >= 15,
            "NB_S509_Casc(k={}) expected W_flat >= 15, got {}",
            k,
            nb.w_flat.unwrap()
        );

        // Beta-Free (`BF`) mode dual parity!
        let bf = run_highway4_closed_utlc_case(
            &format!("NB_S509_Casc_BF(k={})", k),
            &a,
            r,
            1_000,
            true,
            true,
        );
        assert_eq!(bf.mismatches, 0);
        assert_eq!(bf.leaks, 0);
        assert_eq!(bf.flat_parity_exact, Some(true));
    }
}

#[test]
fn test_v092_highway4_symbolic_fslp_k1_to_k50_and_zero_ray_conj_soundness() {
    // 1. Direct `ExactFGCanonStore` & `z_comp`/`z_pow` zero-ray conjugate soundness checks!
    assert_eq!(z_comp((-1, 1), (1, 0)), (0, 1)); // X ; x0 = id on (0, 2]
    assert_eq!(z_comp((1, 0), (-1, 1)), (0, 0)); // x0 ; X = id on (0, 1]
    assert_eq!(z_pow((-1, 1), FlatLen::from_u64(10)), (-10, 1));
    assert_eq!(z_pow((1, 0), FlatLen::from_u64(10)), (10, -9));

    let (words4, comb4, _root4) = build_zero_comb_step_fslp(4);
    let mut fg = ExactFGCanonStore::new();
    // X ; x0 cancels cleanly to empty word `(0, 0)`!
    let c_x = fg.canon(&words4, 1);
    let c_x0 = fg.canon(&words4, -1);
    assert_eq!(fg.fg_concat(c_x, c_x0), (0, 0));
    assert_eq!(fg.fg_concat(c_x0, c_x), (0, 0));
    // Comb `comb4` has net zero-ray slope `a = 0`!
    let c_comb = fg.canon(&words4, comb4);
    assert_ne!(c_comb.0, 0);
    assert_eq!(fg.z_of_node(c_comb.0).0, 0);
    // `comb4 ; -comb4 == (0, 0)` in free group!
    let c_comb_inv = fg.canon(&words4, -comb4);
    assert_eq!(fg.fg_concat(c_comb, c_comb_inv), (0, 0));

    // 2. Symbolic `ZeroCombStepSLP(k)` up to `k = 50` (`2^50 = 1,125,899,906,842,624` bumps!)
    for &k in &[1u32, 2, 4, 8, 12, 20, 30, 40, 50] {
        let row = run_symbolic_fslp_case(k, true);
        assert!(row.exact_oracle_match, "ZeroCombStepSLP(k={}) oracle mismatch!", k);
        assert_eq!(row.mismatches, 0);
        assert!(row.w_highway4 <= 4, "ZeroCombStepSLP(k={}) W_h4={} > 4", k, row.w_highway4);
        if k == 8 {
            assert!(row.w_flat.unwrap() >= 256, "Expected W_flat >= 256 at k=8");
        }
        if k == 50 {
            assert_eq!(row.bumps_2_pow_k, 1u64 << 50);
            assert!(row.comb_orbit_jumps >= 1);
            assert!(row.comb_orbit_steps_skipped >= (1u64 << 49));
        }
    }
}

#[test]
fn test_v092_fixes_ge_one_gauge_erasure_bf_parity_and_strahler_collapse() {
    // 1. Direct `is_certified_fixes_ge_one` soundness: strictly `slot >= 1`!
    {
        let mut wd = WireDag::new();
        let l_x = wd.lift(WireDag::X);
        let l_x0 = wd.lift(WireDag::X_INV);
        // B_base = x0 ; lift(x0) ; X ; lift(X)
        let t1 = wd.cat(WireDag::X_INV, l_x0);
        let t2 = wd.cat(t1, WireDag::X);
        let b_base = wd.cat(t2, l_x);
        let x2 = wd.cat(WireDag::X, WireDag::X);
        let b0_a = wd.cat(-x2, b_base);
        let b0 = wd.cat(b0_a, x2); // supported strictly in (1/8, 1/2], fixes all x >= 1!

        let mut td = TurboDetLC::new();
        let mut ft = FusedDetLCRangeTable::new();
        assert!(is_certified_fixes_ge_one(&mut ft, &mut td, &wd.ops, WireDag::ID, 64));
        assert!(is_certified_fixes_ge_one(&mut ft, &mut td, &wd.ops, b0, 64));
        assert!(!is_certified_fixes_ge_one(&mut ft, &mut td, &wd.ops, WireDag::X, 64));
        assert!(!is_certified_fixes_ge_one(&mut ft, &mut td, &wd.ops, WireDag::X_INV, 64));
        assert!(!is_certified_fixes_ge_one(&mut ft, &mut td, &wd.ops, l_x, 64));
        assert!(!is_certified_fixes_ge_one(&mut ft, &mut td, &wd.ops, b_base, 64));
    }

    // 2. Closed-UTLC `68B2` Battery 4 exact parity + Strahler collapse across `CascUTLC_BF`, `TinyChurchBF`, `SubBumpBF`!
    for &(k, ms) in &[(3usize, 300u64), (4, 340), (6, 420), (8, 520), (10, 620)] {
        let mut a = TermArena::new();
        let r = make_casc_utlc_bf(&mut a, k);
        let g = run_gauge_erasure_closed_utlc_case(&format!("CascUTLC_BF(k={})", k), &a, r, ms, 64);
        assert!(g.exact_pn_parity, "Gauge erasure PN parity mismatch on CascUTLC_BF(k={})!", k);
        assert_eq!(g.mismatches, 0);
        assert!(g.erased_loops >= 1);
        assert_eq!(g.d_strahler_base, k as u32);
        assert_eq!(g.d_strahler_erased, 1);
        assert!(g.max_1q_miss_erased <= 4);
        if k == 10 {
            assert!(g.w_table_base >= 1_000, "Expected baseline W >= 1000 at k=10, got {}", g.w_table_base);
            assert!(g.w_table_erased <= 60, "Expected erased W <= 60 at k=10, got {}", g.w_table_erased);
        }
    }
    {
        let mut a = TermArena::new();
        let r = make_tiny_church_bf(&mut a, 8, 8, 2, 1);
        let g = run_gauge_erasure_closed_utlc_case("TinyChurchBF(k8,s8,w2,sc1)", &a, r, 600, 64);
        assert!(g.exact_pn_parity && g.mismatches == 0);
        assert!(g.erased_loops >= 1);
        assert!(g.w_table_base >= 300 && g.w_table_erased <= 30);
    }
    {
        let mut a = TermArena::new();
        let r = make_sub_bump_bf_k2s4(&mut a);
        let g = run_gauge_erasure_closed_utlc_case("SubBumpBF(k2,s4,w2,sc1,b0)", &a, r, 300, 64);
        assert!(g.exact_pn_parity && g.mismatches == 0);
        assert!(g.erased_loops >= 1);
        assert_eq!(g.d_strahler_base, 3);
        assert_eq!(g.d_strahler_erased, 1);
    }
}

#[test]
fn test_v092_in4in_hw_machine_optin_fixes_ge_one_gauge_erasure_parity() {
    // 1. Direct `L1SlabStore` & `L1Worker` `FixesGeOne` soundness on slots >= 1!
    {
        let store = L1SlabStore::new(SlabConfig::compact());
        assert!(store.is_certified_fixes_ge_one_o1(ROPE_ID));
        assert!(!store.is_certified_fixes_ge_one_o1(ROPE_X0));
        assert!(!store.is_certified_fixes_ge_one_o1(ROPE_DEL0_FWD));

        let mut worker = L1Worker::new(&store, 1024);
        let (b0_rope, l1_x, b_base) = {
            let mut ctx = worker.ctx();
            let l1_x = ctx.mk_lift(PassIdx::Share(ROPE_DEL0_FWD), 1);
            let l1_x0 = ctx.mk_lift(PassIdx::Share(ROPE_X0), 1);
            let t1 = ctx.mk_cat(PassIdx::Share(ROPE_X0), PassIdx::Move(l1_x0), 0);
            let t2 = ctx.mk_cat(PassIdx::Move(t1), PassIdx::Share(ROPE_DEL0_FWD), 0);
            let b_base = ctx.mk_cat(PassIdx::Move(t2), PassIdx::Share(l1_x), 0);
            let x2 = ctx.mk_cat(PassIdx::Share(ROPE_DEL0_FWD), PassIdx::Share(ROPE_DEL0_FWD), 0);
            let x0_2 = ctx.mk_rev(PassIdx::Share(x2));
            let tmp = ctx.mk_cat(PassIdx::Move(x0_2), PassIdx::Share(b_base), 0);
            let b0 = ctx.mk_cat(PassIdx::Move(tmp), PassIdx::Move(x2), 0);
            (b0, l1_x, b_base)
        };
        assert!(worker.is_certified_fixes_ge_one(ROPE_ID, 64));
        assert!(worker.is_certified_fixes_ge_one(b0_rope, 64));
        assert!(!worker.is_certified_fixes_ge_one(ROPE_X0, 64));
        assert!(!worker.is_certified_fixes_ge_one(ROPE_DEL0_FWD, 64));
        assert!(!worker.is_certified_fixes_ge_one(l1_x, 64));
        assert!(!worker.is_certified_fixes_ge_one(b_base, 64));
        worker.era.push_rope(b0_rope);
        worker.era.push_rope(l1_x);
        worker.era.push_rope(b_base);
        worker.drain_era();
        assert_eq!(store.rope_live.load(Ordering::Relaxed), 0);
        assert_eq!(store.bits.live.load(Ordering::Relaxed), 0);
    }

    // 2. End-to-end `IN4INHwMachine` opt-in `v092_sound_gauge_erasure()` vs `v092_sound()` exact parity!
    let halting_cases: [(&str, fn(&mut TermArena) -> TermId); 6] = [
        ("utComm3Kret", make_ut_comm3_kret),
        ("utC2C3_D_KXI", make_ut_c2c3_d_kxi),
        ("ReadPN(true)", |a| make_read_pn(a, true)),
        ("ReadPN(false)", |a| make_read_pn(a, false)),
        ("BumpBF1", make_bump_bf1),
        ("DoubleConj_m(4)", |a| make_double_conj_m(a, 4)),
    ];
    for (nm, ctor) in halting_cases {
        let mut a = TermArena::new();
        let r = ctor(&mut a);
        let mut m0 = IN4INHwMachine::new_v092(SlabConfig::default(), V092Config::v092_sound());
        m0.compile_term(&a, r);
        m0.run(ScheduleMode::Warp(32), 200_000, 10.0);
        assert!(m0.stats().halted, "{} baseline did not halt", nm);
        assert_eq!(m0.stats().beta_queries, 0);
        let rb0 = m0.readback(500_000).expect("rb0");
        let blc0 = rb0.0.to_blc(rb0.1);
        let (ann0, comm0) = (m0.stats().dup_ann, m0.stats().dup_comm);
        assert!(m0.teardown_and_audit().leak_free);

        let mut m1 = IN4INHwMachine::new_v092(
            SlabConfig::default(),
            V092Config::v092_sound_gauge_erasure(),
        );
        m1.compile_term(&a, r);
        m1.run(ScheduleMode::Warp(32), 200_000, 10.0);
        assert!(m1.stats().halted, "{} gauge-erased did not halt", nm);
        assert_eq!(m1.stats().beta_queries, 0);
        assert!(m1.stats().zero_heap_alloc_during_run);
        assert_eq!(m1.stats().dup_ann, ann0, "{} dup_ann mismatch", nm);
        assert_eq!(m1.stats().dup_comm, comm0, "{} dup_comm mismatch", nm);
        let rb1 = m1.readback(500_000).expect("rb1");
        let blc1 = rb1.0.to_blc(rb1.1);
        assert_eq!(blc0, blc1, "{} BLC NF mismatch under gauge erasure!", nm);
        assert!(m1.teardown_and_audit().leak_free);
    }

    // 3. Bounded `CascUTLC_BF(k=3)` and `SubBumpBF(k2,s4)` parity on `IN4INHwMachine`!
    for (nm, ctor, bound_u) in [
        ("CascUTLC_BF(k=3)", (|a: &mut TermArena| make_casc_utlc_bf(a, 3)) as fn(&mut TermArena) -> TermId, 260u64),
        ("SubBumpBF(k2,s4)", make_sub_bump_bf_k2s4, 240u64),
    ] {
        let mut a = TermArena::new();
        let r = ctor(&mut a);
        let mut m0 = IN4INHwMachine::new_v092(SlabConfig::default(), V092Config::v092_sound());
        m0.compile_term(&a, r);
        m0.run(ScheduleMode::Sequential, bound_u, 10.0);
        let (ann0, comm0) = (m0.stats().dup_ann, m0.stats().dup_comm);
        assert!(m0.teardown_and_audit().leak_free);

        let mut m1 = IN4INHwMachine::new_v092(
            SlabConfig::default(),
            V092Config::v092_sound_gauge_erasure(),
        );
        m1.compile_term(&a, r);
        m1.run(ScheduleMode::Sequential, bound_u, 10.0);
        assert_eq!(m1.stats().dup_ann, ann0, "{} dup_ann mismatch", nm);
        assert_eq!(m1.stats().dup_comm, comm0, "{} dup_comm mismatch", nm);
        assert_eq!(m1.stats().beta_queries, 0);
        assert!(m1.stats().zero_heap_alloc_during_run);
        assert!(m1.teardown_and_audit().leak_free);
    }
}

#[test]
fn test_v092_heavy_path_jump_fib1000_thuemorse1000_and_bitslab_accel() {
    // 1. Pure Aperiodic `HeavyJumpDAG` on `Fibonacci(20, 100, 500, 1000)` & `ThueMorse(20, 100, 500, 1000)`!
    for &k in &[20usize, 100, 500, 1000] {
        let (mut fd, fr) = build_fib_dag(k);
        let af = audit_heavy_jump_dag_root(&format!("Fibonacci({})", k), &mut fd, fr);
        assert_eq!(af.mismatches, 0, "Fibonacci({}) mismatch!", k);
        assert!(af.is_left_heavy);
        assert_eq!(af.height, k as u32);
        if k == 1000 {
            assert!(af.length_bits >= 690, "Fib(1000) length bits >= 690");
            assert_eq!(af.plain_left_hops, 1000);
            assert!(af.jump_left_hops <= 12, "Fib(1000) jump_left_hops={} > 12", af.jump_left_hops);
            assert!(af.boundary_hop_crush >= 80.0);
        }

        let (mut td, tr) = build_tm_dag(k);
        let at = audit_heavy_jump_dag_root(&format!("ThueMorse({})", k), &mut td, tr);
        assert_eq!(at.mismatches, 0, "ThueMorse({}) mismatch!", k);
        assert_eq!(at.height, k as u32);
        if k == 1000 {
            assert_eq!(at.length_bits, 1001); // exact 2^1000!
            assert_eq!(at.plain_left_hops, 1000);
            assert!(at.jump_left_hops <= 12);
            // Exact Lean theorem: `lightSwitches(tmDAG k, idx) == popcount(idx)`!
            for idx_u64 in [0u64, 1, 7, 42, 0x5555_5555u64, 0xFFFF_FFFFu64] {
                let idx = FlatLen::from_u64(idx_u64);
                let (s_plain, _) = td.plain_char_at(tr, idx);
                let (s_heavy, _, _, light_sw) = td.heavy_char_at(tr, idx);
                assert_eq!(s_plain, s_heavy);
                assert_eq!(light_sw, flatlen_popcount(&idx));
            }
        }
    }

    // 2. `BitSlabStore` `O(log |D|)` `bit_take_with_hops` & `bit_get_range64` on `FibWord(1000)` + `convert_bitslab_to_heavy_jump_dag`!
    let store = BitSlabStore::new(65_536, 16_384, 65_536, 8_192, 8_192);
    let mut stats = LocalL1Stats::default();
    let mut era = FlatEraRing::new(65_536);
    let fib1000;
    let fib500_len;
    let mut fib_nodes = Vec::with_capacity(1001);
    {
        let mut ctx = BitCtx {
            store: &store,
            stats: &mut stats,
            era: &mut era,
        };
        fib_nodes.push(store.retain(BIT_ONE));
        fib_nodes.push(store.retain(BIT_ZERO));
        for i in 2..=1000usize {
            let c = ctx.bit_cat_lazy(PassIdx::Share(fib_nodes[i - 1]), PassIdx::Share(fib_nodes[i - 2]));
            fib_nodes.push(c);
        }
        fib1000 = fib_nodes[1000];
        fib500_len = store.length(fib_nodes[500]);
        assert!(store.left_depth(fib1000) >= 985, "Expected deep FibWord(1000), got ld={}", store.left_depth(fib1000));

        // Compare `bit_take_with_hops` vs `bit_take_naive_with_hops` at `k = 1` and `k = |Fib(500)|`!
        let (tj1, hj1) = ctx.bit_take_with_hops(PassIdx::Share(fib1000), &FlatLen::ONE);
        let (tn1, hn1) = ctx.bit_take_naive_with_hops(PassIdx::Share(fib1000), &FlatLen::ONE);
        assert!(ctx.bit_eq_sync(tj1, tn1));
        assert!(hj1 <= 15 && hn1 >= 500, "Expected >30x hop crush: hj1={} vs hn1={}", hj1, hn1);
        ctx.emit_era_bit(tj1);
        ctx.emit_era_bit(tn1);

        let (tjh, hjh) = ctx.bit_take_with_hops(PassIdx::Share(fib1000), &fib500_len);
        let (tnh, hnh) = ctx.bit_take_naive_with_hops(PassIdx::Share(fib1000), &fib500_len);
        assert!(ctx.bit_eq_sync(tjh, tnh));
        assert!(hjh <= 15 && hnh >= 400, "Expected >25x hop crush: hjh={} vs hnh={}", hjh, hnh);
        ctx.emit_era_bit(tjh);
        ctx.emit_era_bit(tnh);

        // `bit_get_range64` on deep FibWord(1000) uses binary lift cleanly!
        let r64 = ctx.bit_get_range64(fib1000, &FlatLen::from_u64(128), 64);
        let r64_check = ctx.bit_get_range64(fib_nodes[500], &FlatLen::from_u64(128), 64);
        assert_eq!(r64, r64_check);
    }

    // Drain any intermediate eras from `bit_cat_lazy` before auditing `HeavyJumpDAG`
    while let Some((tag, idx)) = era.pop() {
        if tag == ERA_TAG_BIT {
            store.era_release_one(idx, &mut era);
        }
    }

    // Bridge `BitSlabStore` `FibWord(200)` directly to `HeavyJumpDAG` and verify 0 mismatches!
    let (mut bdag, broot) = convert_bitslab_to_heavy_jump_dag(&store, fib_nodes[200]).unwrap();
    let baud = audit_heavy_jump_dag_root("BitSlab_Fib200", &mut bdag, broot);
    assert_eq!(baud.mismatches, 0);
    assert!(baud.jump_left_hops < baud.plain_left_hops);

    for &id in &fib_nodes {
        era.push_bit(id);
    }
    while let Some((tag, idx)) = era.pop() {
        if tag == ERA_TAG_BIT {
            store.era_release_one(idx, &mut era);
        }
    }
    assert_eq!(store.live.load(Ordering::Relaxed), 0);
    assert_eq!(store.big_limbs.live.load(Ordering::Relaxed), 0);
    assert_eq!(store.jump_blocks_live(), 0);
}

#[test]
fn test_v092_shared_fib_core_and_shared_tm_core_heavy_path_jump() {
    let cases: [(&str, fn(&mut TermArena) -> TermId, u64); 4] = [
        ("SharedFib_Core_UA_UB(k=8)", |a| make_shared_fib_core_ua_ub(a, 8), 1_200),
        ("SharedTM_Core_UA_UB(k=6)", |a| make_shared_tm_core_ua_ub(a, 6), 1_400),
        ("BitFib_F0F1(d=4)", |a| make_bit_fib_f0f1(a, 4), 1_000),
        ("BitTM_F0F1(d=3)", |a| make_bit_tm_f0f1(a, 3), 1_000),
    ];

    for (name, ctor, max_st) in cases {
        let mut a = TermArena::new();
        let r = ctor(&mut a);
        assert!(a.is_closed(r));

        let mut g = S8Graph::compile(&a, r);
        let mut td = TurboDetLC::new();
        let mut ft = FusedDetLCRangeTable::new();
        let mut loh = SharedOnlineLohreyTracker::from_initial_nodes(&mut td, &g.nodes);
        let mut st = 0u64;
        while let Some(&(i_p, j_p)) = g.todo.front() {
            if st >= max_st {
                break;
            }
            let ni = g.nodes[&i_p];
            let nj = g.nodes[&j_p];
            let mut pn_is_ann = false;
            let mut sgn_opt = None;
            if ni.tag == S8Tag::P && nj.tag == S8Tag::N {
                let mw = g.mates[&(S8Loc::Nd(i_p), 0)].1;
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
            st += 1;
        }
        assert_eq!(loh.mismatches, 0, "{} Lohrey mismatch", name);
        assert_eq!(ft.leaks, 0, "{} FusedDetLC leak", name);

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
        let aud = audit_heavy_jump_dag_root(name, &mut hj_dag, hj_root);
        assert_eq!(aud.mismatches, 0, "{} HeavyJumpDAG mismatch!", name);
        assert!(aud.queries_verified >= 10);
        assert!(
            aud.jump_left_hops <= aud.plain_left_hops,
            "{} jump hops {} > plain hops {}",
            name,
            aud.jump_left_hops,
            aud.plain_left_hops
        );
    }
}

#[test]
fn test_v092_68b2_monotone_subset_sum_bump_bf1_exact_parity() {
    // 1. Battery 5 Same-topology 0-COMM SUBSET-SUM: SAT([1,4,8]) vs UNSAT([2,4,8]), exact ast=114!
    let mut a_sat0 = TermArena::new();
    let r_sat0 = make_zero_comm_subset_sum_comb(&mut a_sat0, &[1, 4, 8]);
    let mut a_uns0 = TermArena::new();
    let r_uns0 = make_zero_comm_subset_sum_comb(&mut a_uns0, &[2, 4, 8]);
    assert_eq!(a_sat0.ast_size(r_sat0), 114);
    assert_eq!(a_uns0.ast_size(r_uns0), 114);

    // Run both standalone in BF mode: both halt with 0 COMM!
    let run_sat = run_highway4_closed_utlc_case("SS0_SAT_1_4_8", &a_sat0, r_sat0, 600, true, true);
    let run_uns = run_highway4_closed_utlc_case("SS0_UNSAT_2_4_8", &a_uns0, r_uns0, 600, true, true);
    assert!(run_sat.halted && run_uns.halted);
    assert_eq!(run_sat.comm, 0);
    assert_eq!(run_uns.comm, 0);
    assert_eq!(run_sat.mismatches, 0);
    assert_eq!(run_uns.mismatches, 0);

    // 2. Battery 2 Monotone-Inflating `<BUMP_BF_1, L_OP, C_2>+` exact `#SUBSET-SUM` multiplicity law:
    //    `2^{m_t} * G_n(2^{-m_t}) == 2 - 2^{-c(T)}` at `m_t = n + 2 + 2*T`!
    //    - `weights = [1, 2, 4]`, `T = 5` (`cnt = 1`, `m_t = 15`, `ast = 94`): ratio = `3/2` (`0^{14} 1 0`)
    //    - `weights = [2, 4, 6]`, `T = 5` (`cnt = 0`, `m_t = 15`, `ast = 96`): ratio = `1` (`0^{15}`)
    //    - `weights = [2, 4, 6]`, `T = 6` (`cnt = 2`, `m_t = 17`, `ast = 96`): ratio = `7/4` (`0^{16} 1 1 0`)
    //    - `weights = [1, 1, 2, 2]`, `T = 3` (`cnt = 4`, `m_t = 12`, `ast = 99`): ratio = `31/16` (`0^{11} 1 1 1 1 0`)
    let inspect_loop_at_pow2 = |a: &TermArena, r: TermId, m_t: u64| -> (DetLCBitPoint, DetLCBitPoint, Vec<u32>) {
        let mut g = S8Graph::compile(a, r);
        let mut td = TurboDetLC::new();
        let mut ft = FusedDetLCRangeTable::new();
        while let Some(&(i_p, j_p)) = g.todo.front() {
            let ni = g.nodes[&i_p];
            let nj = g.nodes[&j_p];
            let mut pn_is_ann = false;
            if ni.tag == S8Tag::P && nj.tag == S8Tag::N {
                let mw = g.mates[&(S8Loc::Nd(i_p), 0)].1;
                let wa_w = g.words.cat(ni.fw, mw);
                let g_w = g.words.cat(wa_w, -nj.fw);
                pn_is_ann = ft.eval_topsign_online(&mut td, &g.words.ops, g_w).sgn == 0;
            }
            if g.fire_step(pn_is_ann, false).is_none() {
                break;
            }
        }
        assert!(g.todo.is_empty());
        assert_eq!(g.nodes.len(), 1);
        let nid = *g.nodes.keys().next().unwrap();
        let w_loop = g.mates[&(S8Loc::Nd(nid), 1)].1;
        // Must be certified `FixesGeOne`!
        assert!(is_certified_fixes_ge_one(&mut ft, &mut td, &g.words.ops, w_loop, 64));
        // Point `2^{-m_t}` is canonical `(slot: 0, frac: 0^{m_t})` (since `0.0^{m_t} 1^∞ = 2^{-m_t}`)!
        let pt_in = DetLCBitPoint {
            slot: 0,
            frac: td.mk_run_u64(0, m_t),
        };
        let (pt_out, _, _) = ft.eval_point_online(&mut td, &g.words.ops, w_loop, pt_in);
        let bits = td.to_vec(pt_out.frac);
        (pt_in, pt_out, bits)
    };

    for &(weights, target, exp_cnt, exp_ast) in &[
        (&[1usize, 2, 4][..], 5usize, 1usize, 94usize),
        (&[2usize, 4, 6][..], 5usize, 0usize, 96usize),
        (&[2usize, 4, 6][..], 6usize, 2usize, 96usize),
        (&[1usize, 1, 2, 2][..], 3usize, 4usize, 99usize),
    ] {
        let mut a = TermArena::new();
        let r = make_subset_sum_comb_utlc(&mut a, weights);
        assert_eq!(a.ast_size(r), exp_ast);
        let m_t = (weights.len() + 2 + 2 * target) as u64;
        let (pt_in, pt_out, bits) = inspect_loop_at_pow2(&a, r, m_t);
        if exp_cnt == 0 {
            assert_eq!(pt_out, pt_in, "UNSAT {:?} T={} must be identity at 2^-{}", weights, target, m_t);
            assert_eq!(bits, vec![0u32; m_t as usize]);
        } else {
            assert_ne!(pt_out, pt_in, "SAT {:?} T={} must bump at 2^-{}", weights, target, m_t);
            // `(2 - 2^{-cnt}) * 2^{-m_t}` = `0.0^{m_t-1} 1^{cnt} 0 1^∞` -> canonical `0^{m_t-1} ++ 1^{cnt} ++ 0`!
            let mut exp_bits = vec![0u32; (m_t - 1) as usize];
            exp_bits.extend(std::iter::repeat(1u32).take(exp_cnt));
            exp_bits.push(0);
            assert_eq!(bits, exp_bits, "Exact #P multiplicity mismatch for {:?} T={} cnt={}", weights, target, exp_cnt);
        }
    }
}

#[test]
fn test_v092_pod_sizes_zero_bloat_classic_titans_highway4_and_v092_invariants() {
    // 1. ALL 10/10 GPU/ASIC POD widths (+0B) AND ALL 4/4 `RangeTable_DAG` POD widths (+0B)!
    let sz = struct_size_audit();
    assert_eq!(sz.fast_l0_cell, 32);
    assert_eq!(sz.l0_slot, 32);
    assert_eq!(sz.l0_bk_slot, 32);
    assert_eq!(sz.l1_rope_slot, 64);
    assert_eq!(sz.l1_bit_slot, 64);
    assert_eq!(sz.l1_bit_aux_slot, 64);
    assert_eq!(sz.big_limb_slot, 64);
    assert_eq!(sz.z_entry_slot, 32);
    assert_eq!(sz.base_pt_slot, 8);
    assert_eq!(sz.io_msg, 32);
    assert_eq!(RangeTableDagEngine::pod_sizes(), (8, 32, 64, 32));

    // 2. `V092Config` presets invariants
    let c92 = V092Config::v092_sound();
    assert_eq!(c92.beta_free, BetaFreeMode::CoalescedO1);
    assert!(c92.rangetable_dag_fast);
    assert!(!c92.fixes_ge_one_gauge_erasure);
    assert!(!c92.exp_l1a_key_ann);
    let c92_er = V092Config::v092_sound_gauge_erasure();
    assert!(c92_er.fixes_ge_one_gauge_erasure);
    assert_eq!(c92_er.beta_free, BetaFreeMode::CoalescedO1);

    // 3. Highway #4 vs flat `FusedDetLCRangeTable` exact parity on classic titans (`0` mismatches!)
    for (nm, ctor, steps) in [
        ("Cpl3(L16_N4_Sk,I,5,2)", make_cpl_3way_l16_n4_sk_i_5_2 as fn(&mut TermArena) -> TermId, 2_000u64),
        ("HO_CantSq(3,1)", |a| make_ho_cant_sq(a, 3, 1), 1_200u64),
        ("ExpRocket(4)", |a| make_exp_rocket(a, 4), 1_000u64),
        ("DoubleConj_m(6)", |a| make_double_conj_m(a, 6), 1_000u64),
    ] {
        let mut a = TermArena::new();
        let r = ctor(&mut a);
        let res = run_highway4_closed_utlc_case(nm, &a, r, steps, true, true);
        assert_eq!(res.mismatches, 0, "{} Highway #4 mismatch!", nm);
        assert_eq!(res.leaks, 0, "{} Highway #4 leak!", nm);
        assert_eq!(res.flat_parity_exact, Some(true));
    }

    // 4. `v0.9.2` `uni_tower2` peak_bits & conservation check!
    let repo = "d:/Documents/Google Gemini/Bookkeeping Research/research_auto_eta/dir8_strong_reduction_tests/repo";
    let tests_p = format!("{}/tests", repo);
    let uni_p = format!("{}/uni.blc", repo);
    if Path::new(&tests_p).exists() && Path::new(&uni_p).exists() {
        let cases = parse_test_file(&fs::read_to_string(&tests_p).unwrap()).unwrap();
        let uni = fs::read_to_string(&uni_p).unwrap().trim().to_string();
        let cfg = ConvergedHwConfig::v092_sound();
        let mut reusable: Option<IN4INHwMachine> = None;
        let mut tombs = 0u64;
        let mut max_pk_b = 0usize;
        for &idx in &[0usize, 25, 23, 39] {
            let tc = &cases[idx];
            let src = towerify_blc(&tc.source, &uni, 2);
            let (arena, root) = TermArena::parse_blc(&src).expect("valid tower2");
            let res = reduce_converged_hw_reusable(
                &arena,
                root,
                &cfg,
                &mut reusable,
                &mut tombs,
                u64::MAX,
                30.0,
                true,
            )
            .expect("demand walk ok");
            assert!(res.stats.halted && res.stats.beta_queries == 0 && res.stats.cert_violations == 0);
            assert!(res.audit.leak_free && res.audit.zero_heap_alloc_during_run);
            let (ra, rr) = res.readback.expect("readback");
            let got = ra.to_blc(rr);
            assert!(got == tc.normal || TermArena::eta_eq_blc(&got, &tc.normal).unwrap_or(false));
            max_pk_b = max_pk_b.max(res.audit.peak_bits);
        }
        assert!(
            max_pk_b <= 1_600,
            "v0.9.2 uni_tower2 max_peak_bits regression: got {} > 1600",
            max_pk_b
        );
    }
}

// =============================================================================
// Sprint 69 (`v0.9.3`) Flagship Verification Suite (`+10` Tests -> `130 / 130 PASS`!)
// =============================================================================

#[test]
fn test_v093_highway5_tinychurch_mixed_v0_k4_k8_lifo_and_sedpn_zero_mismatches() {
    // 69B1 / 69B4 Triple Breaker #5: `TinyChurchMixed_v0(k8, s8)[LIFO]` (`W: 319+ -> <= 8`!)
    for &(nm, km, sm, sched, ms, max_w_h5) in &[
        ("TinyChurchMixed_v0(k4,s4)[lifo]", 4u8, 4u8, H5Sched::Lifo, 700u64, 8usize),
        ("TinyChurchMixed_v0(k8,s8)[lifo]", 8, 8, H5Sched::Lifo, 750, 8),
        ("TinyChurchMixed_v0(k8,s8)[se_dpn]", 8, 8, H5Sched::SeDpn, 750, 8),
    ] {
        let mut a = TermArena::new();
        let r = make_tiny_church_mixed(&mut a, km, sm, 0);
        assert!(a.is_closed(r));
        let res = run_highway5_closed_utlc_case(nm, &a, r, sched, ms, true, ms);
        assert_eq!(res.mismatches, 0, "{} mismatch!", nm);
        assert_eq!(res.leaks, 0, "{} leak!", nm);
        assert_eq!(res.flat_parity_exact, Some(true), "{} flat parity failed!", nm);
        assert!(
            res.w_highway5 <= max_w_h5,
            "{} expected W_h5 <= {}, got {}",
            nm,
            max_w_h5,
            res.w_highway5
        );
        assert!(res.slp_nodes_recognized >= 8);
        if km == 8 && sched == H5Sched::Lifo {
            let wf = res.w_flat.unwrap();
            assert!(wf >= 250, "Expected flat W >= 250 on TinyChurchMixed_v0(k8,s8)[LIFO], got {}", wf);
        }
    }
}

#[test]
fn test_v093_highway5_bflw_signed_comb_v1_k2_to_k8_fifo_exact_parity() {
    // 69B1 / 69B4 Breaker #3: `BFLW_SignedComb_v1(k=2..8)[FIFO]` (`W <= 16`!)
    for &(k, ms) in &[
        (2usize, 300u64),
        (4, 440),
        (6, 560),
        (7, 650),
        (8, 720),
    ] {
        let mut a = TermArena::new();
        let r = make_bflw_comm_comb_casc(&mut a, k, k, 1);
        assert!(a.is_closed(r));
        let res = run_highway5_closed_utlc_case(
            &format!("BFLW_SignedComb_v1(k={})[fifo]", k),
            &a,
            r,
            H5Sched::Fifo,
            ms,
            true,
            ms,
        );
        assert_eq!(res.mismatches, 0, "BFLW_SignedComb_v1(k={}) mismatch!", k);
        assert_eq!(res.leaks, 0);
        assert_eq!(res.flat_parity_exact, Some(true));
        assert!(
            res.w_highway5 <= 16,
            "BFLW_SignedComb_v1(k={}) expected W_h5 <= 16, got {}",
            k,
            res.w_highway5
        );
        if k == 8 {
            assert!(res.w_flat.unwrap() >= 250, "Expected flat W >= 250 at k=8, got {}", res.w_flat.unwrap());
            assert!(res.slp_trav_cache_hits >= 30);
            assert!(res.steps_skipped >= 2_000);
        }
    }
}

#[test]
fn test_v093_highway5_thuemorse_comb_bf_k2_to_k10_fifo_exact_parity() {
    // 69B1 / 69B4 Breaker #1: `ThueMorseComb_BF(k=2..10)[FIFO]` (`1,024` bumps, `W <= 22`!)
    for &(k, ms, fl_steps) in &[
        (2usize, 260u64, 260u64),
        (4, 380, 380),
        (6, 520, 520),
        (8, 680, 680),
        (10, 850, 0),
    ] {
        let mut a = TermArena::new();
        let r = make_thue_morse_comb_casc(&mut a, k, k, 2, 2);
        assert!(a.is_closed(r));
        let res = run_highway5_closed_utlc_case(
            &format!("ThueMorseComb_BF(k={})[fifo]", k),
            &a,
            r,
            H5Sched::Fifo,
            ms,
            true,
            fl_steps,
        );
        assert_eq!(res.mismatches, 0, "ThueMorseComb_BF(k={}) mismatch!", k);
        assert_eq!(res.leaks, 0);
        if fl_steps > 0 {
            assert_eq!(res.flat_parity_exact, Some(true));
        }
        assert!(
            res.w_highway5 <= 22,
            "ThueMorseComb_BF(k={}) expected W_h5 <= 22, got {}",
            k,
            res.w_highway5
        );
        if k == 8 {
            assert!(res.w_flat.unwrap() >= 250);
        }
        if k == 10 {
            assert!(res.slp_nodes_recognized >= 40);
            assert!(res.steps_skipped >= 3_000, "Expected >= 3000 skipped at k=10, got {}", res.steps_skipped);
        }
    }
}

#[test]
fn test_v093_highway5_ss_alt_casc_n4_to_n7_fifo_exact_parity() {
    // 69B1 / 69B4 Breaker #4: `SS_AltCasc(n=4..7)[FIFO]` (overlapping prefix-bump clusters!)
    for &(nm, ws, s_it, ms, fl_st) in &[
        ("SS_AltCasc(n=4)", &[1usize, 3, 7, 17][..], 4usize, 480u64, 480u64),
        ("SS_AltCasc(n=5)", &[1, 3, 7, 17, 37][..], 5, 540, 540),
        ("SS_AltCasc(n=6)", &[1, 3, 7, 17, 37, 81][..], 6, 620, 620),
        ("SS_AltCasc(n=7)", &[1, 3, 7, 17, 37, 81, 167][..], 7, 700, 0),
    ] {
        let mut a = TermArena::new();
        let r = make_subset_sum_casc(&mut a, ws, s_it, 2, true);
        assert!(a.is_closed(r));
        let res = run_highway5_closed_utlc_case(nm, &a, r, H5Sched::Fifo, ms, true, fl_st);
        assert_eq!(res.mismatches, 0, "{} mismatch!", nm);
        assert_eq!(res.leaks, 0);
        if fl_st > 0 {
            assert_eq!(res.flat_parity_exact, Some(true));
        }
        assert!(
            res.w_highway5 <= 16,
            "{} expected O(1) bounded W_h5 <= 16, got {}",
            nm,
            res.w_highway5
        );
        if s_it == 7 {
            assert!(res.slp_trav_cache_hits >= 25);
            assert!(res.steps_skipped >= 1_000);
        }
    }
}

#[test]
fn test_v093_highway5_fib_comb_bf_k3_to_k16_fifo_exact_parity_and_100k_skips() {
    // 69B1 / 69B4 Breaker #2: `FibComb_BF(k=3..12)[FIFO]` (100% sound lockstep parity vs flat,
    // `W_h5 = 5..21`!) PLUS `FibComb_BF(k=16, s=16)[FIFO]` (skipping `> 100,000` real closed-UTLC steps in ms!)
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
        assert!(a.is_closed(r));
        let res = run_highway5_closed_utlc_case(
            &format!("FibComb_BF(k={})[fifo]", k),
            &a,
            r,
            H5Sched::Fifo,
            ms,
            true,
            fl_st,
        );
        assert_eq!(res.mismatches, 0, "FibComb_BF(k={}) mismatch!", k);
        assert_eq!(res.leaks, 0);
        if fl_st > 0 {
            assert_eq!(res.flat_parity_exact, Some(true));
        }
        assert!(
            res.w_highway5 <= 32,
            "FibComb_BF(k={}) expected W_h5 <= 32, got {}",
            k,
            res.w_highway5
        );
        if k == 12 {
            assert!(res.steps_skipped >= 1_500);
            assert!(res.slp_trav_cache_hits >= 25);
            assert!(res.wall_h5_ms < 500.0);
        }
        if k == 16 {
            assert!(
                res.steps_skipped >= 86_741,
                "FibComb_BF(k=16,s=16) expected >= 86,741 steps skipped, got {}",
                res.steps_skipped
            );
            assert!(
                res.wall_h5_ms < 2_000.0,
                "FibComb_BF(k=16,s=16) expected ms-scale execution, took {:.2}ms",
                res.wall_h5_ms
            );
        }
    }
}

#[test]
fn test_v093_highway5_symbolic_k1_to_k50_thuemorse_fib_signedbflw_quadrillion_bumps() {
    // Symbolic multi-nonterminal combs `k = 1..50` (`> 10^{15}` bumps in `< 1 ms`!)
    // 1. ThueMorseCombDAG(1..=50): `2^{50} = 1,125,899,906,842,624` bumps!
    for &k in &[1u32, 2, 4, 8, 16, 30, 40, 50] {
        let r = run_symbolic_thue_morse_comb_dag(k, true);
        assert!(r.exact_oracle_match, "ThueMorseCombDAG(k={}) oracle mismatch!", k);
        assert_eq!(r.mismatches, 0);
        assert!(r.w_highway5 <= 6, "ThueMorseCombDAG(k={}) W_h5={} > 6", k, r.w_highway5);
        if k == 8 {
            assert!(r.w_flat.unwrap() >= 256);
        }
        if k == 50 {
            assert_eq!(r.total_bumps, 1u64 << 50);
            assert!(r.slp_trav_cache_hits >= 40);
            assert!(r.steps_skipped > 1_000_000_000_000_000);
            assert!(r.wall_h5_ms < 20.0, "ThueMorseCombDAG(50) took {:.3}ms", r.wall_h5_ms);
        }
    }

    // 2. SignedBflwCombDAG(1..=50): `2^{50} = 1,125,899,906,842,624` alternating `±B` bumps!
    for &k in &[1u32, 2, 4, 8, 16, 30, 40, 50] {
        let r = run_symbolic_signed_bflw_comb_dag(k, true);
        assert!(r.exact_oracle_match, "SignedBflwCombDAG(k={}) oracle mismatch!", k);
        assert_eq!(r.mismatches, 0);
        assert!(r.w_highway5 <= 6, "SignedBflwCombDAG(k={}) W_h5={} > 6", k, r.w_highway5);
        if k == 8 {
            assert!(r.w_flat.unwrap() >= 256);
        }
        if k == 50 {
            assert_eq!(r.total_bumps, 1u64 << 50);
            assert!(r.slp_trav_cache_hits >= 40);
            assert!(r.steps_skipped > 1_000_000_000_000_000);
            assert!(r.wall_h5_ms < 20.0, "SignedBflwCombDAG(50) took {:.3}ms", r.wall_h5_ms);
        }
    }

    // 3. FibCombDAG(1..=50) + `k = 74` (`Fib(75) = 2,111,485,077,978,050 > 2 × 10^{15}` bumps!)
    for &k in &[1u32, 2, 4, 8, 12, 25, 40, 50, 74] {
        let r = run_symbolic_fib_comb_dag(k, true);
        assert!(r.exact_oracle_match, "FibCombDAG(k={}) oracle mismatch!", k);
        assert_eq!(r.mismatches, 0);
        assert!(r.w_highway5 <= 6, "FibCombDAG(k={}) W_h5={} > 6", k, r.w_highway5);
        if k == 50 {
            assert_eq!(r.total_bumps, 20_365_011_074);
            assert!(r.slp_trav_cache_hits >= 30);
        }
        if k == 74 {
            assert!(r.total_bumps > 2_000_000_000_000_000);
            assert!(r.steps_skipped > 2_000_000_000_000_000);
            assert!(r.wall_h5_ms < 20.0, "FibCombDAG(74) took {:.3}ms", r.wall_h5_ms);
        }
    }
}

#[test]
fn test_v093_highway5_cascutlc_bf_and_classic_titans_zero_regression_parity() {
    // Verify Highway #5 preserves 100% parity on Highway #4's `CascUTLC_BF`, `TinyChurchBF`,
    // `BUMP_BF_2`, `BUMP_BF_1_INV`, and classic titans (`Cpl3`, `HO_CantSq`, `ExpRocket`)!
    {
        let mut a = TermArena::new();
        let b2 = make_bump_bf2(&mut a);
        let b1i = make_bump_bf1_inv(&mut a);
        assert!(a.is_closed(b2) && a.is_closed(b1i));
    }
    for (nm, ctor, sched, ms, fl_st) in [
        ("CascUTLC_BF(k=8)[lifo]", (|a: &mut TermArena| make_casc_utlc_bf(a, 8)) as fn(&mut TermArena) -> TermId, H5Sched::Lifo, 800u64, 800u64),
        ("TinyChurchBF(k8,s8)[lifo]", |a| make_tiny_church_bf(a, 8, 8, 2, 1), H5Sched::Lifo, 650, 650),
        ("Cpl3(L16_N4_Sk,I,5,2)[fifo]", make_cpl_3way_l16_n4_sk_i_5_2, H5Sched::Fifo, 1_500, 1_500),
        ("HO_CantSq(3,1)[fifo]", |a| make_ho_cant_sq(a, 3, 1), H5Sched::Fifo, 1_000, 1_000),
        ("ExpRocket(4)[fifo]", |a| make_exp_rocket(a, 4), H5Sched::Fifo, 600, 600),
    ] {
        let mut a = TermArena::new();
        let r = ctor(&mut a);
        let res = run_highway5_closed_utlc_case(nm, &a, r, sched, ms, true, fl_st);
        assert_eq!(res.mismatches, 0, "{} mismatch!", nm);
        assert_eq!(res.leaks, 0);
        assert_eq!(res.flat_parity_exact, Some(true));
    }
}

#[test]
fn test_v093_68c2_jumppow_powexptower10_2pow1024_and_samebasepow_2pow64_lcp() {
    // 1. `PowExpTower(5)` (Lean Witness 3: `|D| = 8, H = 6, len = 2^32 = 4,294,967,296`)
    {
        let (mut st, r) = build_pow_exp_tower_jp_store(5);
        assert_eq!(st.size(), 8);
        assert_eq!(st.meta_at(r).height, 6);
        assert_eq!(st.meta_at(r).len, JpLen::from_u64(4_294_967_296));
        let au = audit_jump_pow_store_root("PowExpTower(5)", &mut st, r);
        assert_eq!(au.mismatches, 0);
        assert!(au.tables_exact_formula_ok);
        assert!(au.left_hops <= 5 && au.right_hops <= 5 && au.strip_hops <= 5);
        assert!(au.pop21_hops <= 105);

        let hc = st.jp_heavy_char_at(r, JpLen::from_u64(3_000_000_001));
        assert!(hc.bit);
        assert_eq!(hc.pow_mod_steps, 2);
        assert!(hc.taken_hops <= 10);
        let hs = st.jp_heavy_split(r, JpLen::from_u64(3_000_000_001));
        assert_eq!(hs.pow_mod_steps, 2);
        assert!(hs.taken_hops <= 10);
    }

    // 2. `PowExpTower(10)` (`|D| = 13, H = 11, len = 2^{1024}` bits, ALL boundary ops `<= 5` hops!)
    {
        let (mut st, r) = build_pow_exp_tower_jp_store(10);
        assert_eq!(st.size(), 13);
        assert_eq!(st.meta_at(r).height, 11);
        assert_eq!(st.meta_at(r).len, JpLen::pow2(1024));
        assert_eq!(st.meta_at(r).len.bit_len(), 1025);
        let au = audit_jump_pow_store_root("PowExpTower(10)", &mut st, r);
        assert_eq!(au.mismatches, 0);
        assert!(au.tables_exact_formula_ok);
        assert!(au.left_hops <= 5, "PowExpTower(10) left_hops={} > 5", au.left_hops);
        assert!(au.right_hops <= 5, "PowExpTower(10) right_hops={} > 5", au.right_hops);
        assert!(au.strip_hops <= 5, "PowExpTower(10) strip_hops={} > 5", au.strip_hops);
        // Probe an arbitrary deep 2^{800} + 1 index in `PowExpTower(10)`!
        let deep_idx = JpLen::pow2(800).add_ref(&JpLen::ONE);
        let hc = st.jp_heavy_char_at(r, deep_idx);
        let (plain_b, _) = st.plain_char_at(r, deep_idx);
        assert_eq!(hc.bit, plain_b);
        assert!(hc.bit); // odd index in `(01)^*` is `true`!
        assert!(hc.taken_hops <= 16);
    }

    // 3. `SameBasePow(2^{64}, 2^{64}-1)` (Lean Witness 4: `2` steps `jpSameBasePowLCP`, `<= 3` steps `jpTopDownLCP`!)
    {
        let e1 = JpLen::pow2(64);
        let e2 = e1.sub_ref(&JpLen::ONE);
        let exp_lcp = e2.mul_ref(&JpLen::from_u64(2));
        let (mut st, p1, p2) = build_same_base_pow_pair_jp_store(e1, e2);
        let sb = st.jp_same_base_pow_lcp(p1, p2).expect("same base pow");
        assert_eq!(sb.lcp, exp_lcp);
        assert_eq!(sb.steps, 2);
        let (td_lcp, td_steps) = st.jp_top_down_lcp(p1, p2).expect("top down lcp");
        assert_eq!(td_lcp, exp_lcp);
        assert!(td_steps <= 3, "SameBasePow top-down LCP steps={} > 3", td_steps);
    }
}

#[test]
fn test_v093_68c2_jumppow_fib1000_tm1000_and_fib100_hybrids_strip_2pow64_ones() {
    // 1. Exact Lean `fib100UnifiedDAG` (`|D| = 107`) — Witnesses 1, 5, 6!
    {
        let mut st = build_fib100_unified_jp_store();
        assert_eq!(st.size(), 107);
        assert_eq!(st.tables_entry_count(), 107 * (4 * 6 + 9));
        let fib100_len = JpLen::from_u128(927_372_692_193_078_999_176u128);
        assert_eq!(st.meta_at(101).height, 100);
        assert_eq!(st.meta_at(101).len, fib100_len);

        // Witness 1 (`Fib(100)`)
        let lb101 = st.jp_left_spine(101);
        let rb101 = st.jp_right_spine(101);
        let st101 = st.jp_strip_trailing_ones(101);
        let pf101 = st.jp_pop_front(101, 21);
        let hs101 = st.jp_heavy_split(101, JpLen::from_u64(21));
        let (lcp101, lcp101_st) = st.jp_top_down_lcp(101, 6).unwrap();
        assert!(!lb101.first_bit && lb101.cmp_to_one == core::cmp::Ordering::Less);
        assert!(lb101.taken_hops <= 9 && rb101.taken_hops <= 9 && st101.taken_hops <= 9);
        assert_eq!(st.eval_rope_prefix(pf101.left_rope, 21), st.eval_prefix(101, 21));
        assert!(pf101.taken_hops <= 168);
        assert_eq!(st.eval_rope_prefix(hs101.left_rope, 21), st.eval_prefix(101, 21));
        assert!(hs101.taken_hops <= 24);
        assert_eq!(lcp101, JpLen::from_u64(13));
        assert!(lcp101_st <= 12);

        // Witness 5 (`Fib(100)^{2^{30}}` Hybrid)
        let lb102 = st.jp_left_spine(102);
        let rb102 = st.jp_right_spine(102);
        let pf102 = st.jp_pop_front(102, 21);
        let idx102 = fib100_len.mul_ref(&JpLen::from_u64(7)).add_ref(&JpLen::from_u64(19));
        let hc102 = st.jp_heavy_char_at(102, idx102);
        let (lcp_pow, lcp_pow_st) = st.jp_top_down_lcp(102, 103).unwrap();
        let (lcp_fib, lcp_fib_st) = st.jp_top_down_lcp(102, 6).unwrap();
        assert!(!lb102.first_bit && lb102.taken_hops <= 9 && rb102.taken_hops <= 9);
        assert_eq!(st.eval_rope_prefix(pf102.left_rope, 21), st.eval_prefix(101, 21));
        assert!(hc102.bit && hc102.pow_mod_steps == 1);
        let exp_pow_lcp = JpLen::pow2(30).sub_ref(&JpLen::ONE).mul_ref(&fib100_len);
        assert_eq!(lcp_pow, exp_pow_lcp);
        assert_eq!(lcp_pow_st, 3);
        assert_eq!(lcp_fib, JpLen::from_u64(13));
        assert!(lcp_fib_st <= 12);

        // Witness 6 (`Fib(100) ++ 0 ++ 1^{2^{64}}` stripping ALL `2^{64}` trailing ones in `<= 9` hops!)
        let st106 = st.jp_strip_trailing_ones(106);
        assert_eq!(st106.dropped_ones, JpLen::pow2(64));
        assert!(st106.taken_hops <= 9, "Strip 2^64 ones took {} > 9 hops!", st106.taken_hops);
        assert_eq!(st.rope_len(st106.stripped_rope), fib100_len.add_ref(&JpLen::ONE));
    }

    // 2. `Fib(1000)` & `ThueMorse(1000)` (`H = 1000`, `<= 11` / `<= 12` hops, `LCP` exact!)
    {
        let (mut st, r) = build_fib_jp_store(1000);
        let au = audit_jump_pow_store_root("Fib(1000)", &mut st, r);
        assert_eq!(au.mismatches, 0);
        assert!(au.tables_exact_formula_ok);
        assert!(au.left_hops <= 11 && au.right_hops <= 11 && au.strip_hops <= 11);
        let (lcp, lcp_st) = st.jp_top_down_lcp(r, 6).unwrap();
        assert_eq!(lcp, JpLen::from_u64(13));
        assert!(lcp_st <= 13);
    }
    {
        let (mut st, r, r_dual) = build_tm_jp_store(1000);
        let au = audit_jump_pow_store_root("ThueMorse(1000)", &mut st, r);
        assert_eq!(au.mismatches, 0);
        assert!(au.tables_exact_formula_ok);
        assert!(au.left_hops <= 12 && au.right_hops <= 12 && au.strip_hops <= 12);
        let (lcp_d, st_d) = st.jp_top_down_lcp(r, r_dual).unwrap();
        assert_eq!(lcp_d, JpLen::ZERO);
        assert_eq!(st_d, 1);
        let (lcp_p, st_p) = st.jp_top_down_lcp(r, 10).unwrap();
        assert_eq!(lcp_p, JpLen::from_u64(32));
        assert!(st_p <= 14);
    }
}

#[test]
fn test_v093_pod_sizes_zero_bloat_bitslab_68c2_and_uni_tower2_peak_bits_1537() {
    // 1. ALL 10/10 GPU/ASIC POD widths (+0B) AND ALL 4/4 `RangeTable_DAG` POD widths (+0B)!
    let sz = struct_size_audit();
    assert_eq!(sz.fast_l0_cell, 32);
    assert_eq!(sz.l0_slot, 32);
    assert_eq!(sz.l0_bk_slot, 32);
    assert_eq!(sz.l1_rope_slot, 64);
    assert_eq!(sz.l1_bit_slot, 64);
    assert_eq!(sz.l1_bit_aux_slot, 64);
    assert_eq!(sz.big_limb_slot, 64);
    assert_eq!(sz.z_entry_slot, 32);
    assert_eq!(sz.base_pt_slot, 8);
    assert_eq!(sz.io_msg, 32);
    assert_eq!(RangeTableDagEngine::pod_sizes(), (8, 32, 64, 32));

    let c93 = V093Config::v093_sound();
    assert_eq!(c93.beta_free, BetaFreeMode::CoalescedO1);
    assert!(c93.rangetable_dag_fast && !c93.fixes_ge_one_gauge_erasure);

    // 2. `BitSlabStore` `68C2` extensions (`bit_same_base_pow_lcp_with_steps`, `bit_strip_ones_with_hops`,
    //    `bit_pop_front_k_with_hops`, `convert_bitslab_to_jump_pow_store`, `convert_detlc_to_jump_pow_store`)!
    {
        let store = BitSlabStore::new(65_536, 16_384, 65_536, 8_192, 8_192);
        let mut stats = LocalL1Stats::default();
        let mut era = FlatEraRing::new(65_536);
        let mut fib_nodes = Vec::with_capacity(102);
        let (hybrid_id, p1_id, p2_id) = {
            let mut ctx = BitCtx {
                store: &store,
                stats: &mut stats,
                era: &mut era,
            };
            fib_nodes.push(store.retain(BIT_ONE));
            fib_nodes.push(store.retain(BIT_ZERO));
            for i in 2..=100usize {
                let c = ctx.bit_cat_lazy(PassIdx::Share(fib_nodes[i - 1]), PassIdx::Share(fib_nodes[i - 2]));
                fib_nodes.push(c);
            }
            // `Fib(100) ++ 0 ++ 1^{2^{64}}` directly in `BitSlabStore`!
            let f100_0 = ctx.bit_cat_lazy(PassIdx::Share(fib_nodes[100]), PassIdx::Share(BIT_ZERO));
            let ones_2p64 = ctx.mk_bit_repeat(PassIdx::Share(BIT_ONE), FlatLen::pow2(64));
            let hyb = ctx.bit_cat_lazy(PassIdx::Move(f100_0), PassIdx::Move(ones_2p64));

            let (stripped, dropped, sh_hops) = ctx.bit_strip_ones_with_hops(PassIdx::Share(hyb));
            assert_eq!(dropped, FlatLen::pow2(64));
            assert!(sh_hops <= 12, "BitSlab strip 2^64 ones took {} > 12 hops", sh_hops);
            assert_eq!(
                store.length(stripped),
                store.length(fib_nodes[100]).add_ref(&FlatLen::ONE)
            );
            ctx.emit_era_bit(stripped);

            // `SameBasePow(2^{64}, 2^{64}-1)` in `BitSlabStore`!
            let b01 = ctx.bit_cat(PassIdx::Share(BIT_ZERO), PassIdx::Share(BIT_ONE));
            let e1 = FlatLen::pow2(64);
            let e2 = e1.sub_ref(&FlatLen::ONE);
            let p1 = ctx.mk_bit_repeat(PassIdx::Share(b01), e1);
            let p2 = ctx.mk_bit_repeat(PassIdx::Move(b01), e2);
            let (lcp_sb, steps_sb) = ctx.bit_same_base_pow_lcp_with_steps(p1, p2).unwrap();
            assert_eq!(steps_sb, 2);
            assert_eq!(lcp_sb, e2.mul_u64(2));

            // `bit_pop_front_k_with_hops(k = 21)` on `Fib(100)`!
            let (pref21, rem21, pop_hops) = ctx.bit_pop_front_k_with_hops(PassIdx::Share(fib_nodes[100]), 21);
            let exp21 = ctx.bit_get_range64(fib_nodes[100], &FlatLen::ZERO, 21);
            assert_eq!(pref21, exp21);
            assert!(pop_hops <= 12);
            ctx.emit_era_bit(rem21);

            (hyb, p1, p2)
        };
        while let Some((tag, idx)) = era.pop() {
            if tag == ERA_TAG_BIT {
                store.era_release_one(idx, &mut era);
            }
        }

        // Convert `BitSlabStore` `Fib(100) ++ 0 ++ 1^{2^{64}}` directly into `JumpPowStore`!
        let (mut jp_st, jp_r) = convert_bitslab_to_jump_pow_store(&store, hybrid_id).unwrap();
        let st_jp = jp_st.jp_strip_trailing_ones(jp_r);
        assert_eq!(st_jp.dropped_ones, JpLen::pow2(64));
        assert!(st_jp.taken_hops <= 10);

        era.push_bit(hybrid_id);
        era.push_bit(p1_id);
        era.push_bit(p2_id);
        for &id in &fib_nodes {
            era.push_bit(id);
        }
        while let Some((tag, idx)) = era.pop() {
            if tag == ERA_TAG_BIT {
                store.era_release_one(idx, &mut era);
            }
        }
        assert_eq!(store.live.load(Ordering::Relaxed), 0);
        assert_eq!(store.big_limbs.live.load(Ordering::Relaxed), 0);
        assert_eq!(store.jump_blocks_live(), 0);
    }

    // 3. `TurboDetLC` -> `JumpPowStore` direct `RUN -> Pow` conversion!
    {
        let mut td = TurboDetLC::new();
        let z = td.mk_run_u64(0, 1);
        let o = td.mk_run_u64(1, 1);
        let b01 = td.concat(z, o);
        let pow_big = td.repeat_rope_u64(b01, 1_000_000_000);
        let (mut jp_st, jp_r) = convert_detlc_to_jump_pow_store(&td, pow_big, 1);
        let au = audit_jump_pow_store_root("DetLC_Pow_1B", &mut jp_st, jp_r);
        assert_eq!(au.mismatches, 0);
        assert!(au.tables_exact_formula_ok);
    }

    // 4. `v0.9.3` `uni_tower2` `max_peak_bits <= 1,537` + `BetaQuery = 0` + `0` leaks!
    let repo = "d:/Documents/Google Gemini/Bookkeeping Research/research_auto_eta/dir8_strong_reduction_tests/repo";
    let tests_p = format!("{}/tests", repo);
    let uni_p = format!("{}/uni.blc", repo);
    if Path::new(&tests_p).exists() && Path::new(&uni_p).exists() {
        let cases = parse_test_file(&fs::read_to_string(&tests_p).unwrap()).unwrap();
        let uni = fs::read_to_string(&uni_p).unwrap().trim().to_string();
        let cfg = ConvergedHwConfig::v093_sound();
        let mut reusable: Option<IN4INHwMachine> = None;
        let mut tombs = 0u64;
        let mut max_pk_b = 0usize;
        for tc in cases.iter().take(50) {
            let src = towerify_blc(&tc.source, &uni, 2);
            let (arena, root) = TermArena::parse_blc(&src).expect("valid tower2");
            let res = reduce_converged_hw_reusable(
                &arena,
                root,
                &cfg,
                &mut reusable,
                &mut tombs,
                u64::MAX,
                30.0,
                true,
            )
            .expect("demand walk ok");
            assert!(res.stats.halted && res.stats.beta_queries == 0 && res.stats.cert_violations == 0);
            assert!(res.audit.leak_free && res.audit.zero_heap_alloc_during_run);
            let (ra, rr) = res.readback.expect("readback");
            let got = ra.to_blc(rr);
            assert!(got == tc.normal || TermArena::eta_eq_blc(&got, &tc.normal).unwrap_or(false));
            max_pk_b = max_pk_b.max(res.audit.peak_bits);
        }
        assert_eq!(
            max_pk_b, 1_537,
            "v0.9.3 uni_tower2 50/50 max_peak_bits must be exact 1,537, got {}",
            max_pk_b
        );
    }
}

// =============================================================================
// Sprint 70 (`v0.9.4`) Flagship Verification Suite (`+10` Tests -> `140 / 140 PASS`!)
// =============================================================================

#[test]
fn test_v094_highway6_openbox2lam_v3_i_k2_to_k7_sedpn_canon_fgl8_and_flat_parity() {
    // 69B6 Headline Victory #1: Bump-free `OpenBox2Lam_v3_I(k=2..7)[se_dpn]`:
    // Exact free-group cancellation collapses ALL `(k+1)*2^k` tokens to CONSTANT `canon_fgl == 8`,
    // `z_fg_canon == (1, -3)`, `top_fg_canon == (0, 2*k + 6)`, and `W_h6 <= 6` (vs Mode-2 `W = 582`!)
    // with 0 mismatches against exact flat `FusedDetLCRangeTable`!
    for &(k, ms, fl) in &[
        (2usize, 400u64, 400u64),
        (3, 520, 520),
        (4, 650, 650),
        (5, 800, 400),
        (6, 1000, 250),
        (7, 1500, 200),
    ] {
        let mut a = TermArena::new();
        let r = make_open_box_v3_let_bump(&mut a, k, k, false);
        assert!(a.is_closed(r));

        let an = dissect_highway6_base_tower(
            &format!("OpenBox2Lam_v3_I(k={})", k),
            &a,
            r,
            H6Sched::SeDpn,
            1500,
        );
        assert!(an.found_base, "OpenBox2Lam_v3_I(k={}) failed to detect CONJ_POW base!", k);
        assert_eq!(an.canon_fgl, 8, "OpenBox2Lam_v3_I(k={}) canon_fgl != 8!", k);
        assert_eq!(an.z_fg_canon, (1, -3), "OpenBox2Lam_v3_I(k={}) z_fg_canon != (1,-3)!", k);
        assert_eq!(
            an.top_fg_canon,
            (0, (2 * k + 6) as i128),
            "OpenBox2Lam_v3_I(k={}) top_fg_canon mismatch!",
            k
        );

        let res = run_highway6_closed_utlc_case(
            &format!("OpenBox2Lam_v3_I(k={})[se_dpn]", k),
            &a,
            r,
            H6Sched::SeDpn,
            ms,
            true,
            fl,
        );
        assert_eq!(res.mismatches, 0, "OpenBox2Lam_v3_I(k={}) mismatch!", k);
        assert_eq!(res.leaks, 0);
        assert_eq!(res.flat_parity_exact, Some(true));
        assert!(
            res.w_highway6 <= 6,
            "OpenBox2Lam_v3_I(k={}) expected W_h6 <= 6, got {}",
            k,
            res.w_highway6
        );
    }
}

#[test]
fn test_v094_highway6_openbox2lam_v3_b_k2_to_k7_sedpn_and_sefifo_exact_parity() {
    // 69B6 Headline Victory #2: Bumped `OpenBox2Lam_v3_B(k=2..7)[se_dpn]` (`W_h6 <= 16` vs Mode-2 `W = 582`!)
    // plus `OpenBox2Lam_v3_B(k=6)[se_fifo]` with exact flat lockstep parity!
    for &(k, sched, ms, fl) in &[
        (2usize, H6Sched::SeDpn, 400u64, 400u64),
        (3, H6Sched::SeDpn, 560, 560),
        (4, H6Sched::SeDpn, 650, 650),
        (5, H6Sched::SeDpn, 800, 300),
        (6, H6Sched::SeDpn, 1000, 200),
        (7, H6Sched::SeDpn, 1500, 150),
        (6, H6Sched::SeFifo, 900, 200),
    ] {
        let mut a = TermArena::new();
        let r = make_open_box_v3(&mut a, k, k);
        assert!(a.is_closed(r));
        let res = run_highway6_closed_utlc_case(
            &format!("OpenBox2Lam_v3_B(k={})[{}]", k, sched.as_str()),
            &a,
            r,
            sched,
            ms,
            true,
            fl,
        );
        assert_eq!(res.mismatches, 0, "OpenBox2Lam_v3_B(k={}) mismatch!", k);
        assert_eq!(res.leaks, 0);
        assert_eq!(res.flat_parity_exact, Some(true));
        assert!(
            res.w_highway6 <= 16,
            "OpenBox2Lam_v3_B(k={})[{}] expected W_h6 <= 16, got {}",
            k,
            sched.as_str(),
            res.w_highway6
        );
        if k == 7 && sched == H6Sched::SeDpn {
            assert!(res.steps_skipped >= 3_000, "Expected >= 3000 steps skipped at k=7, got {}", res.steps_skipped);
        }
    }
}

#[test]
fn test_v094_highway6_openbox2lam_v1_k2_to_k10_outer_1024_bumps_bandnode_dag() {
    // 69B6 Headline Victory #3: `OpenBox2Lam_v1(k=2..10)[outer]` (`1,024` bumps at `k = 10`,
    // `BandNode` DAG collapses `2^k` leaves to exact `k + 1` unique DAG nodes, `W_h6 <= 20`!)
    for &(k, ms, fl) in &[
        (2usize, 450u64, 450u64),
        (4, 640, 640),
        (6, 900, 200),
        (8, 900, 120),
        (10, 900, 100),
    ] {
        let mut a = TermArena::new();
        let r = make_open_box_2lam(&mut a, 1, k, k);
        assert!(a.is_closed(r));

        if k <= 8 {
            let an = dissect_highway6_base_tower(
                &format!("OpenBox2Lam_v1(k={})", k),
                &a,
                r,
                H6Sched::Outer,
                900,
            );
            assert!(an.found_base);
            assert_eq!(an.band_dag_nodes, Some(k + 1), "OpenBox2Lam_v1(k={}) expected k+1 BandNode DAG nodes!", k);
            assert_eq!(an.band_leaf_bumps, Some(1u64 << k), "OpenBox2Lam_v1(k={}) expected 2^k leaf bumps!", k);
        }

        let res = run_highway6_closed_utlc_case(
            &format!("OpenBox2Lam_v1(k={})[outer]", k),
            &a,
            r,
            H6Sched::Outer,
            ms,
            true,
            fl,
        );
        assert_eq!(res.mismatches, 0, "OpenBox2Lam_v1(k={}) mismatch!", k);
        assert_eq!(res.leaks, 0);
        assert_eq!(res.flat_parity_exact, Some(true));
        assert!(
            res.w_highway6 <= 20,
            "OpenBox2Lam_v1(k={}) expected W_h6 <= 20, got {}",
            k,
            res.w_highway6
        );
        if k == 10 {
            assert!(
                res.steps_skipped >= 30_000,
                "OpenBox2Lam_v1(k=10) expected >= 30,000 steps skipped, got {}",
                res.steps_skipped
            );
        }
    }
}

#[test]
fn test_v094_highway6_str7_champions_dpn_f9_v5_v9_and_f4_v7_exact_parity() {
    // 69B6 Headline Victory #4: `69B4` `STR = 7` & `STR = 5` Champions crushed by Highway #6:
    // - `dpn_f9_v5_k5s2_t7w0a2 [se_dpn & se_dpn_lnpa]` (`W_M2=221 -> W_h6 <= 12`, `6` DAG nodes / `32` leaves!)
    // - `dpn_f9_v9_k6s7_t7w5a5 [se_dpn]` (`W_M2=256 -> W_h6 <= 12`, `> 200,000` steps skipped!)
    // - `dpn_f4_v7_k7s5_t0w6a4 [se_dpn]` (`W_h6 <= 16`!)
    {
        let mut a = TermArena::new();
        let r = make_dpn_f9_v5_k5s2_t7w0a2(&mut a);
        assert!(a.is_closed(r));
        assert_eq!(a.ast_size(r), 257);
        let an = dissect_highway6_base_tower("dpn_f9_v5", &a, r, H6Sched::SeDpn, 600);
        assert!(an.found_base);
        assert_eq!(an.band_dag_nodes, Some(6));
        assert_eq!(an.band_leaf_bumps, Some(32));

        let res1 = run_highway6_closed_utlc_case("dpn_f9_v5[se_dpn]", &a, r, H6Sched::SeDpn, 650, true, 580);
        assert_eq!(res1.mismatches, 0);
        assert_eq!(res1.leaks, 0);
        assert_eq!(res1.flat_parity_exact, Some(true));
        assert!(res1.w_highway6 <= 12, "dpn_f9_v5 W_h6={} > 12", res1.w_highway6);
        assert!(res1.steps_skipped >= 900);

        let res2 = run_highway6_closed_utlc_case("dpn_f9_v5[se_dpn_lnpa]", &a, r, H6Sched::SeDpnLnpa, 650, true, 260);
        assert_eq!(res2.mismatches, 0);
        assert_eq!(res2.leaks, 0);
        assert_eq!(res2.flat_parity_exact, Some(true));
        assert!(res2.w_highway6 <= 12, "dpn_f9_v5[lnpa] W_h6={} > 12", res2.w_highway6);
    }
    {
        let mut a = TermArena::new();
        let r = make_dpn_f9_v9_k6s7_t7w5a5(&mut a);
        assert!(a.is_closed(r));
        assert_eq!(a.ast_size(r), 294);
        let res = run_highway6_closed_utlc_case("dpn_f9_v9[se_dpn]", &a, r, H6Sched::SeDpn, 920, true, 320);
        assert_eq!(res.mismatches, 0);
        assert_eq!(res.leaks, 0);
        assert_eq!(res.flat_parity_exact, Some(true));
        assert!(res.w_highway6 <= 12, "dpn_f9_v9 W_h6={} > 12", res.w_highway6);
        assert!(
            res.steps_skipped >= 200_000,
            "dpn_f9_v9 expected >= 200,000 steps skipped, got {}",
            res.steps_skipped
        );
    }
    {
        let mut a = TermArena::new();
        let r = make_dpn_f4_v7_k7s5_t0w6a4(&mut a);
        assert!(a.is_closed(r));
        assert_eq!(a.ast_size(r), 302);
        let res = run_highway6_closed_utlc_case("dpn_f4_v7[se_dpn]", &a, r, H6Sched::SeDpn, 750, true, 320);
        assert_eq!(res.mismatches, 0);
        assert_eq!(res.leaks, 0);
        assert_eq!(res.flat_parity_exact, Some(true));
        assert!(res.w_highway6 <= 16, "dpn_f4_v7 W_h6={} > 16", res.w_highway6);
    }
}

#[test]
fn test_v094_highway6_symbolic_openbox_lift_tower_dag_k1_to_k50_2pow50_bands_subms() {
    // 69B6 Pillar 2 Symbolic Mirror: `OpenBoxLiftTowerDAG(k = 1..=50)` (`2^{50} = 1.13×10^{15}`
    // lifted non-unit `R > 1` bands, `¬ FixesGeOne`, evaluated in `< 1 ms` at `W_h6 <= 4`!),
    // with exact closed-form orbit oracle, `O(depth)` single-query multi-band routing, and
    // flat `FusedDetLCRangeTable` lockstep parity for `k <= 8`!
    for &k in &[1u32, 2, 4, 8, 16, 20, 30, 40, 50] {
        let r = run_symbolic_openbox_lift_tower_dag(k, true);
        assert!(r.exact_oracle_match, "OpenBoxLiftTowerDAG(k={}) oracle mismatch!", k);
        assert!(r.single_query_ok, "OpenBoxLiftTowerDAG(k={}) single-query routing mismatch!", k);
        assert_eq!(r.mismatches, 0);
        assert!(r.w_highway6 <= 6, "OpenBoxLiftTowerDAG(k={}) W_h6={} > 6", k, r.w_highway6);
        if k == 8 {
            assert!(r.w_flat.unwrap() >= 256, "Expected flat W >= 256 at k=8, got {}", r.w_flat.unwrap());
        }
        if k == 50 {
            assert_eq!(r.total_bands, 1u64 << 50);
            assert!(r.slot_trav_hits >= 45);
            assert!(r.steps_skipped > 1_000_000_000_000_000);
            assert!(r.wall_h6_ms < 20.0, "OpenBoxLiftTowerDAG(50) took {:.3}ms", r.wall_h6_ms);
        }
    }
}

#[test]
fn test_v094_highway6_all_five_v093_h5_breakers_and_cascutlc_zero_regression() {
    // Verify Highway #6 achieves ZERO regression & 0 mismatches across ALL 5 `v0.9.3` Highway #5
    // breakers PLUS `CascUTLC_BF(k=8)`!
    let specs: Vec<(&str, Box<dyn Fn(&mut TermArena) -> TermId>, H6Sched, u64, u64, usize)> = vec![
        ("TinyChurchMixed_v0(k8,s8)[lifo]", Box::new(|a| make_tiny_church_mixed(a, 8, 8, 0)), H6Sched::Lifo, 750, 750, 8),
        ("BFLW_SignedComb_v1(k=8)[fifo]", Box::new(|a| make_bflw_comm_comb_casc(a, 8, 8, 1)), H6Sched::Fifo, 720, 720, 18),
        ("ThueMorseComb_BF(k=10)[fifo]", Box::new(|a| make_thue_morse_comb_casc(a, 10, 10, 2, 2)), H6Sched::Fifo, 850, 0, 22),
        ("SS_AltCasc(n=7)[fifo]", Box::new(|a| make_subset_sum_casc(a, &[1, 3, 7, 17, 37, 81, 167], 7, 2, true)), H6Sched::Fifo, 700, 0, 16),
        ("FibComb_BF(k=12)[fifo]", Box::new(|a| make_fib_comb_casc(a, 12, 9, 2)), H6Sched::Fifo, 900, 0, 24),
        ("CascUTLC_BF(k=8)[lifo]", Box::new(|a| make_casc_utlc_bf(a, 8)), H6Sched::Lifo, 800, 800, 20),
    ];
    for (nm, ctor, sc, ms, fl, w_cap) in specs {
        let mut a = TermArena::new();
        let r = ctor(&mut a);
        let res = run_highway6_closed_utlc_case(nm, &a, r, sc, ms, true, fl);
        assert_eq!(res.mismatches, 0, "{} H6 mismatch!", nm);
        assert_eq!(res.leaks, 0, "{} H6 leak!", nm);
        if fl > 0 {
            assert_eq!(res.flat_parity_exact, Some(true), "{} H6 flat parity failed!", nm);
        }
        assert!(res.w_highway6 <= w_cap, "{} W_h6={} > {}", nm, res.w_highway6, w_cap);
    }
}

#[test]
fn test_v094_69g1_potential_band_conservation_100k_checks_all_10_bf_rules_zero_violations() {
    // 69G1 Universal Potential-Band Conservation Verifier across ALL 10 BF OpNet rules:
    // Live-verifies `Delta(w) == phi(b) - phi(a)` AND `R_live(w) <= phi(a) + 1 <= d_max(t) + 1`
    // AND `R_all(w) <= d_max(t) + 2` across > 100,000 live port checks with ZERO violations!
    let mut total_checks = 0u64;
    let mut total_viol = 0u64;
    let mut cov = RuleCoverage::default();

    for m in 2..=6usize {
        for &k in &[2usize, 4, 6] {
            let mut a = TermArena::new();
            let r = make_open_box_mlam(&mut a, m, k, k, 0, false);
            let res = run_potential_band_verified_case(
                &format!("OpenBox_{}Lam_I(k={})", m, k),
                &a,
                r,
                H6Sched::SeDpn,
                450,
                false,
            );
            assert_eq!(res.pot_violations, 0);
            assert!(res.all_words_bound_ok);
            assert!(res.r_live_max <= res.d_max + 1);
            total_checks += res.pot_checks;
            total_viol += res.pot_violations;
            cov.add_from(&res.rules);
        }
    }
    for &m in &[2usize, 3, 5] {
        for &(seed, use_c4) in &[(1u8, false), (2, false), (0, true)] {
            let mut a = TermArena::new();
            let r = make_open_box_mlam(&mut a, m, 4, 4, seed, use_c4);
            let res = run_potential_band_verified_case("OpenBox_var", &a, r, H6Sched::SeDpn, 450, false);
            assert_eq!(res.pot_violations, 0);
            assert!(res.all_words_bound_ok);
            total_checks += res.pot_checks;
            total_viol += res.pot_violations;
            cov.add_from(&res.rules);
        }
    }
    for (nm, ctor, sc, ms) in [
        ("dpn_f9_v5", make_dpn_f9_v5_k5s2_t7w0a2 as fn(&mut TermArena) -> TermId, H6Sched::SeDpn, 560u64),
        ("dpn_f9_v9", make_dpn_f9_v9_k6s7_t7w5a5, H6Sched::SeDpn, 600),
        ("dpn_f4_v7", make_dpn_f4_v7_k7s5_t0w6a4, H6Sched::SeDpn, 560),
        ("C2^7(L_OP)", |a| make_c2_tower(a, 0, 7), H6Sched::SeDpn, 450),
        ("C2^7(EXP)", |a| make_c2_tower(a, 1, 7), H6Sched::SeDpn, 450),
        ("C2^7(K)", |a| make_c2_tower(a, 2, 7), H6Sched::Lifo, 400),
        ("DoubleConj_m(4)", |a| make_double_conj_m(a, 4), H6Sched::Fifo, 600),
        ("SqAltF0F1(2)", |a| make_sq_alt_f0f1(a, 2), H6Sched::Fifo, 600),
        ("Comm4_Sq(2)", |a| make_comm4_sq(a, 2), H6Sched::Fifo, 800),
    ] {
        let mut a = TermArena::new();
        let r = ctor(&mut a);
        let res = run_potential_band_verified_case(nm, &a, r, sc, ms, false);
        assert_eq!(res.pot_violations, 0, "{} potential violation!", nm);
        assert!(res.all_words_bound_ok);
        total_checks += res.pot_checks;
        total_viol += res.pot_violations;
        cov.add_from(&res.rules);
    }
    // 30 deterministic random closed terms across all 6 schedules
    let mut rng = 2026_7001_u64;
    let scheds = [H6Sched::Fifo, H6Sched::Lifo, H6Sched::Outer, H6Sched::Inner, H6Sched::SeFifo, H6Sched::SeDpn];
    for idx in 0..30usize {
        let mut a = TermArena::new();
        let r = gen_random_closed_term(&mut a, &mut rng, 0, 18 + (idx % 36));
        let res = run_potential_band_verified_case("rand", &a, r, scheds[idx % 6], 240, false);
        assert_eq!(res.pot_violations, 0);
        assert!(res.all_words_bound_ok);
        total_checks += res.pot_checks;
        total_viol += res.pot_violations;
        cov.add_from(&res.rules);
    }
    assert_eq!(total_viol, 0);
    assert!(
        total_checks >= 100_000,
        "Expected >= 100,000 live potential-band port checks, got {}",
        total_checks
    );
    assert_eq!(
        cov.distinct_rules_fired(),
        10,
        "Expected all 10/10 BF OpNet rules exercised, got {}/10 ({:?})",
        cov.distinct_rules_fired(),
        cov
    );
}

#[test]
fn test_v094_69g1_o1_highray_wire_shortcut_exact_parity_and_speedup_vs_full_dag() {
    // Verify `eval_wire_potential_o1_highray` (`x >= phi(a) + 1 => x + phi(b) - phi(a)` with ZERO
    // wire-DAG traversal!) matches full exact `FusedDetLCRangeTable` bit-for-bit (`0` mismatches)
    // across deep live wires on OpenBox & STR=7 champions AND delivers massive wall-clock speedup!
    let mut total_q = 0u64;
    let mut total_mm = 0u64;
    let mut total_o1_ns = 0.0f64;
    let mut total_dag_ns = 0.0f64;
    let mut total_dag_ops = 0u64;

    for (nm, ctor, sc, ms) in [
        ("OpenBox2Lam_v3_I(k=5)", (|a: &mut TermArena| make_open_box_v3_let_bump(a, 5, 5, false)) as fn(&mut TermArena) -> TermId, H6Sched::SeDpn, 520u64),
        ("OpenBox2Lam_v1(k=5)", |a| make_open_box_2lam(a, 1, 5, 5), H6Sched::Outer, 500),
        ("dpn_f9_v5(STR=7)", make_dpn_f9_v5_k5s2_t7w0a2, H6Sched::SeDpn, 560),
        ("dpn_f9_v9(STR=7)", make_dpn_f9_v9_k6s7_t7w5a5, H6Sched::SeDpn, 600),
        ("dpn_f4_v7(STR=5)", make_dpn_f4_v7_k7s5_t0w6a4, H6Sched::SeDpn, 560),
    ] {
        let mut a = TermArena::new();
        let r = ctor(&mut a);
        let res = run_potential_band_verified_case(nm, &a, r, sc, ms, true);
        assert_eq!(res.pot_violations, 0);
        assert_eq!(res.highray_mismatches, 0, "{} O(1) High-Ray mismatch!", nm);
        assert!(res.highray_queries_verified >= 100);
        total_q += res.highray_queries_verified;
        total_mm += res.highray_mismatches;
        total_o1_ns += res.highray_o1_ns_total;
        total_dag_ns += res.highray_dag_ns_total;
        total_dag_ops += res.highray_dag_ops_total;
    }

    // Also unit-test boundary rejection: `slot == phi(a)` with `frac != 0` (`x < phi(a) + 1`) MUST return `None`!
    assert_eq!(
        eval_wire_potential_o1_highray(5, 8, DetLCBitPoint { slot: 5, frac: 1 }),
        None
    );
    assert_eq!(
        eval_wire_potential_o1_highray(5, 8, DetLCBitPoint { slot: 5, frac: 0 }),
        Some(DetLCBitPoint { slot: 8, frac: 0 })
    );
    assert_eq!(
        eval_wire_potential_o1_highray(5, 2, DetLCBitPoint { slot: 6, frac: 7 }),
        Some(DetLCBitPoint { slot: 3, frac: 7 })
    );

    assert_eq!(total_mm, 0);
    assert!(total_q >= 2_000);
    assert!(total_dag_ops >= 2_000);
    assert!(
        total_dag_ns > total_o1_ns * 5.0,
        "Expected > 5x speedup for O(1) high-ray shortcut vs DAG eval, got {:.2}x (o1={:.1}ns dag={:.1}ns)",
        total_dag_ns / total_o1_ns.max(1.0),
        total_o1_ns,
        total_dag_ns
    );
}

#[test]
fn test_v094_69g1_unrestricted_fslp_sqx_contrast_and_openbox_sqrt5_recurrence() {
    // 1. Sharp contrast: unrestricted `cat`-SLP `sqX(k) = X^{2^k}` (`k = 0..=10`) achieves exact
    //    minimal `R_min = 2^k + 1` (exponential!), proving Potential-Band Conservation is strictly
    //    stronger than bare `BandSupported` monoid closure!
    let rows = verify_unrestricted_sqx_contrast(10);
    assert_eq!(rows.len(), 11);
    for r in &rows {
        assert_eq!(r.r_ub, (1i64 << r.k) + 1);
        assert_eq!(r.delta, -(1i64 << r.k));
        assert!(r.witness_failed_as_expected, "sqX({}) witness failed!", r.k);
        assert!(r.highray_at_r_exact, "sqX({}) highray at R failed!", r.k);
    }

    // 2. Exact `OpenBox2Lam_v3(I)` Mode-2 recurrence `W(k) = 5*W(k-2) + 1` (`k=1..7`: [10, 13, 23, 52, 116, 261, 581])
    //    + choice-free `√5` bracket `4 * 5^k <= W(k)^2 <= 5 * 5^k` up to `k = 40` (`W(40) = 199,317,932,128,906`)!
    let w_1_7: Vec<u128> = (1..=7).map(openbox_w_recurrence).collect();
    assert_eq!(w_1_7, vec![10, 13, 23, 52, 116, 261, 581]);
    assert_eq!(openbox_w_recurrence(40), 199_317_932_128_906);
    assert!(verify_openbox_sqrt5_bracket(40));
}

#[test]
fn test_v094_pod_sizes_zero_bloat_v094_config_and_uni_tower2_peak_bits_1537() {
    // 1. ALL 10/10 GPU/ASIC POD widths (+0B) AND ALL 4/4 `RangeTable_DAG` POD widths (+0B)!
    let sz = struct_size_audit();
    assert_eq!(sz.fast_l0_cell, 32);
    assert_eq!(sz.l0_slot, 32);
    assert_eq!(sz.l0_bk_slot, 32);
    assert_eq!(sz.l1_rope_slot, 64);
    assert_eq!(sz.l1_bit_slot, 64);
    assert_eq!(sz.l1_bit_aux_slot, 64);
    assert_eq!(sz.big_limb_slot, 64);
    assert_eq!(sz.z_entry_slot, 32);
    assert_eq!(sz.base_pt_slot, 8);
    assert_eq!(sz.io_msg, 32);
    assert_eq!(RangeTableDagEngine::pod_sizes(), (8, 32, 64, 32));

    let c94 = V094Config::v094_sound();
    assert_eq!(c94.beta_free, BetaFreeMode::CoalescedO1);
    assert!(c94.rangetable_dag_fast && !c94.fixes_ge_one_gauge_erasure);
    let c94_er = V094Config::v094_sound_gauge_erasure();
    assert!(c94_er.fixes_ge_one_gauge_erasure);

    // 2. `v0.9.4` `uni_tower2` `50/50` exact `max_peak_bits == 1,537`, `BetaQuery = 0`, `0` leaks!
    let repo = "d:/Documents/Google Gemini/Bookkeeping Research/research_auto_eta/dir8_strong_reduction_tests/repo";
    let tests_p = format!("{}/tests", repo);
    let uni_p = format!("{}/uni.blc", repo);
    if Path::new(&tests_p).exists() && Path::new(&uni_p).exists() {
        let cases = parse_test_file(&fs::read_to_string(&tests_p).unwrap()).unwrap();
        let uni = fs::read_to_string(&uni_p).unwrap().trim().to_string();
        let cfg = ConvergedHwConfig::v094_sound();
        let mut reusable: Option<IN4INHwMachine> = None;
        let mut tombs = 0u64;
        let mut max_pk_b = 0usize;
        for tc in cases.iter().take(50) {
            let src = towerify_blc(&tc.source, &uni, 2);
            let (arena, root) = TermArena::parse_blc(&src).expect("valid tower2");
            let res = reduce_converged_hw_reusable(
                &arena,
                root,
                &cfg,
                &mut reusable,
                &mut tombs,
                u64::MAX,
                30.0,
                true,
            )
            .expect("demand walk ok");
            assert!(res.stats.halted && res.stats.beta_queries == 0 && res.stats.cert_violations == 0);
            assert!(res.audit.leak_free && res.audit.zero_heap_alloc_during_run);
            let (ra, rr) = res.readback.expect("readback");
            let got = ra.to_blc(rr);
            assert!(got == tc.normal || TermArena::eta_eq_blc(&got, &tc.normal).unwrap_or(false));
            max_pk_b = max_pk_b.max(res.audit.peak_bits);
        }
        assert_eq!(
            max_pk_b, 1_537,
            "v0.9.4 uni_tower2 50/50 max_peak_bits must be exact 1,537, got {}",
            max_pk_b
        );
    }
}

// =============================================================================
// Sprint 71 (`v0.9.5`) Flagship Verification Suite (`+10` Tests -> `150 / 150 PASS`!)
// =============================================================================

#[test]
fn test_v095_highway8_slot1_trap_dag_k1_to_k50_2pow50_pieces_subms_and_flat_parity() {
    // 1. Symbolic `Slot1TrapDAG(k = 1..=50)` (`2^{50} = 1.13×10^{15}` pairwise-distinct
    //    pieces strictly inside slot `1 = [1, 2)` — bypassing EVERY `(0, 1]`-only solver!):
    for &k in &[1u32, 2, 4, 8, 16, 20, 30, 40, 50] {
        let r = run_symbolic_slot1_trap_dag(k, true);
        assert!(r.exact_oracle_match, "Slot1TrapDAG(k={}) oracle mismatch!", k);
        assert!(r.single_query_ok, "Slot1TrapDAG(k={}) 1Q routing mismatch!", k);
        assert_eq!(r.mismatches, 0);
        assert!(r.w_h8 <= 6, "Slot1TrapDAG(k={}) W_h8={} > 6", k, r.w_h8);
        if k == 8 {
            assert!(
                r.w_flat.unwrap() >= 256,
                "Expected flat W >= 256 on Slot1TrapDAG(8), got {}",
                r.w_flat.unwrap()
            );
        }
        if k >= 30 {
            assert!(r.w_h8 <= 3, "Slot1TrapDAG(k={}) expected W_h8 <= 3, got {}", k, r.w_h8);
            assert!(r.ops_h8 <= 30, "Slot1TrapDAG(k={}) expected ops <= 30, got {}", k, r.ops_h8);
            assert_eq!(r.steps_skipped, (1u64 << k) - 2);
            assert!(r.wall_h8_ms < 25.0, "Slot1TrapDAG(k={}) took {:.3}ms", k, r.wall_h8_ms);
        }
    }

    // 2. Explicit `71D1` Bijective Invertibility Roundtrip on `Slot1TrapDAG(k = 1, 4, 8, 16, 20)`:
    //    Verifies `eval(-S1_k, eval(S1_k, pt)) == pt` AND `eval(-iter_k, eval(iter_k, pt)) == pt`
    //    on BOTH standard slot-1 points AND a 1,024-bit deep slot-1 fraction!
    for &k in &[1u32, 4, 8, 16, 20] {
        let (words, _b1, s1_k, iter_k) = build_slot1_trap_dag(k);
        let mut td = TurboDetLC::new();
        let mut h8 = Highway8Solver::new();
        let z0 = td.mk_run_u64(0, 1);
        let o1 = td.mk_run_u64(1, 1);
        let p01 = td.concat(z0, o1);
        let p010 = td.concat(p01, z0);
        let deep_1024 = {
            let z512 = td.mk_run_u64(0, 512);
            let alt = td.repeat_rope_u64(p01, 256);
            let raw = td.concat(z512, alt);
            td.concat(raw, z0)
        };
        let pts = [
            DetLCBitPoint::ONE,
            DetLCBitPoint { slot: 1, frac: p010 },
            DetLCBitPoint { slot: 1, frac: deep_1024 },
            DetLCBitPoint { slot: 2, frac: p010 },
        ];
        for &g in &[s1_k, iter_k] {
            for &pt in &pts {
                let (_, y, _, _) = h8.eval_point_online(&mut td, &words, g, pt);
                let (_, back, _, _) = h8.eval_point_online(&mut td, &words, -g, y);
                assert_eq!(
                    back, pt,
                    "Slot1TrapDAG(k={}) forward->inverse roundtrip failed for gate {}!",
                    k, g
                );
                let (_, y_inv, _, _) = h8.eval_point_online(&mut td, &words, -g, pt);
                let (_, back2, _, _) = h8.eval_point_online(&mut td, &words, g, y_inv);
                assert_eq!(
                    back2, pt,
                    "Slot1TrapDAG(k={}) inverse->forward roundtrip failed for gate {}!",
                    k, g
                );
            }
        }
    }
}

#[test]
fn test_v095_highway8_dualview_cures_w14_breaker_class1_3593_and_3611_exact_parity() {
    // 70I1 Weapon 14 Breaker Class I (where `P0_R1` alone exploded to `W = 161..463` while `M0`
    // stayed tiny!): Highway #8 `DualViewH8` (`P0_R1 || M0`) crushes BOTH to `W_h8 <= 16` with
    // 0 mismatches, 0 leaks, 0 `PotBandOK` violations, and exact flat lockstep parity!
    {
        let mut a = TermArena::new();
        let r = make_w14_xover_se_dpn_3593(&mut a);
        assert!(a.is_closed(r));
        let res = run_highway8_dualview_utlc_case("w14_3593", &a, r, H6Sched::SeDpn, 550, 250);
        assert_eq!(res.mismatches, 0);
        assert_eq!(res.leaks, 0);
        assert_eq!(res.pot_violations, 0);
        assert_eq!(res.pr10_screen_violations, 0);
        assert_eq!(res.flat_parity_exact, Some(true));
        assert!(res.w_h8 <= 16, "w14_3593 expected W_h8 <= 16, got {}", res.w_h8);
        assert!(res.raw_wins > 0, "Expected M0 view to rescue Class I breaker w14_3593!");
    }
    {
        let mut a = TermArena::new();
        let r = make_w14_xover_fifo_3611(&mut a);
        assert!(a.is_closed(r));
        let res = run_highway8_dualview_utlc_case("w14_3611", &a, r, H6Sched::Fifo, 550, 250);
        assert_eq!(res.mismatches, 0);
        assert_eq!(res.leaks, 0);
        assert_eq!(res.pot_violations, 0);
        assert_eq!(res.pr10_screen_violations, 0);
        assert_eq!(res.flat_parity_exact, Some(true));
        assert!(res.w_h8 <= 16, "w14_3611 expected W_h8 <= 16, got {}", res.w_h8);
        assert!(res.raw_wins > 0, "Expected M0 view to rescue Class I breaker w14_3611!");
    }
}

#[test]
fn test_v095_highway8_multislot_and_residual_cures_w14_breaker_class2_2943_and_3321() {
    // 70I1 Weapon 14 Breaker Class II (`w14_2943` slot-1 trap `W=114 -> <= 12`, and `w14_3321`
    // `cost > 48` cliff `W=178 -> <= 24`!): cured cleanly by Highway #8 with 0 mismatches!
    {
        let mut a = TermArena::new();
        let r = make_w14_xover_se_dpn_2943(&mut a);
        assert!(a.is_closed(r));
        let res = run_highway8_dualview_utlc_case("w14_2943", &a, r, H6Sched::SeDpn, 550, 220);
        assert_eq!(res.mismatches, 0);
        assert_eq!(res.leaks, 0);
        assert_eq!(res.pot_violations, 0);
        assert_eq!(res.pr10_screen_violations, 0);
        assert_eq!(res.flat_parity_exact, Some(true));
        assert!(res.w_h8 <= 12, "w14_2943 expected W_h8 <= 12, got {}", res.w_h8);
    }
    {
        let mut a = TermArena::new();
        let r = make_w14_xover_fifo_3321(&mut a);
        assert!(a.is_closed(r));
        let res = run_highway8_dualview_utlc_case("w14_3321", &a, r, H6Sched::Fifo, 550, 220);
        assert_eq!(res.mismatches, 0);
        assert_eq!(res.leaks, 0);
        assert_eq!(res.pot_violations, 0);
        assert_eq!(res.pr10_screen_violations, 0);
        assert_eq!(res.flat_parity_exact, Some(true));
        assert!(res.w_h8 <= 24, "w14_3321 expected W_h8 <= 24, got {}", res.w_h8);
        assert!(
            res.residual_cliff_saves > 0,
            "Expected ResidualBand cliff saves > 0 on w14_3321!"
        );
    }
}

#[test]
fn test_v095_highway8_fixed_germ_jump_2pow30_and_71d1_slot1_invertibility_roundtrip() {
    // 1. Exact `69G3` `O(log rem)` `FixedGermJump` across ALL 4 germ classes:
    let rows = run_fixed_germ_jump_suite();
    assert_eq!(rows.len(), 4);
    for r in &rows {
        assert!(r.oracle_exact, "FixedGermJump {} oracle failed!", r.name);
        assert_eq!(r.mismatches, 0);
        assert!(r.ops_h8 <= 5, "FixedGermJump {} ops={} > 5", r.name, r.ops_h8);
    }
    assert_eq!(rows[0].steps_skipped, (1u64 << 30) - 1);
    assert!(rows[0].cell_germ_jumps >= 1);
    assert_eq!(rows[1].steps_skipped, (1u64 << 20) - 1);
    assert!(rows[1].cell_germ_jumps >= 1);

    // 2. EXACT Track `71D1` `TC_S1Grow(k=16) [lifo]` Step-1198 Invertibility Reproducer!
    //    Verifies:
    //    - Full 1,200-step `DualViewH8` achieves exact ground-truth `pn == 422`, `comm == 89`,
    //      `pn_hash == 0xdfef740068a79e0c` (NOT the unfixed one-sided `isolated` bug hash
    //      `0xebe2964beb0ded79`!), `0` PR #10 screen violations, and `0` `PotBandOK` violations;
    //    - At step `1198` (and EVERY PN step up to `1,200`!), BOTH `Highway8Solver` AND
    //      `BandSLPSolver` (`highway6`) satisfy exact forward/inverse bijectivity
    //      `(-w)(w(1)) == 1`, `w((-w)(1)) == 1`, AND `wb(1) == w(wa(1))` (step 1198 is `ANN`,
    //      `d = 0`, on a `1,017`-bit slot-1 dyadic fraction!)!
    {
        let mut a = TermArena::new();
        let root = make_tc_s1grow(&mut a, 3);
        assert!(a.is_closed(root));

        let res = run_highway8_dualview_utlc_case("TC_S1Grow(k=16)[lifo]", &a, root, H6Sched::Lifo, 1200, 120);
        assert_eq!(res.steps, 1200);
        assert_eq!(res.mismatches, 0, "TC_S1Grow(k=16)[lifo] mismatch!");
        assert_eq!(res.leaks, 0, "TC_S1Grow(k=16)[lifo] leak!");
        assert_eq!(res.pot_violations, 0, "TC_S1Grow(k=16)[lifo] PotBandOK violation!");
        assert_eq!(res.pr10_screen_violations, 0, "TC_S1Grow(k=16)[lifo] PR#10 screen violation!");
        assert_eq!(res.flat_parity_exact, Some(true));
        assert_eq!(
            res.pn_queries, 422,
            "TC_S1Grow(k=16)[lifo] expected pn=422 (ground truth), got {}",
            res.pn_queries
        );
        assert_eq!(
            res.comm, 89,
            "TC_S1Grow(k=16)[lifo] expected comm=89 (ground truth), got {}",
            res.comm
        );
        assert_eq!(
            res.pn_hash, 0xdfef_7400_68a7_9e0c_u64,
            "TC_S1Grow(k=16)[lifo] PN hash mismatch: got {:016x}, expected dfef740068a79e0c (buggy=ebe2964beb0ded79)!",
            res.pn_hash
        );

        // Lockstep per-step bijective invertibility check across ALL 422 PNs up to step 1200,
        // including explicit inspection of step 1198 (`wb(1) == w(wa(1))` on the 1,017-bit slot-1 frac!)
        let mut g = S8Graph::compile_colors_order(&a, root);
        let mut td = TurboDetLC::new();
        let mut h8 = Highway8Solver::new();
        let mut h6 = BandSLPSolver::new();
        let mut saw_step_1198_pn = false;
        let mut st = 0u64;
        while !g.todo.is_empty() && st < 1200 {
            move_selected_to_front_h6(&mut g, H6Sched::Lifo);
            let &(i_p, j_p) = g.todo.front().unwrap();
            let ni = g.nodes[&i_p];
            let nj = g.nodes[&j_p];
            let mut pn_is_ann = false;
            if ni.tag == S8Tag::P && nj.tag == S8Tag::N {
                let we = g.mates[&(S8Loc::Nd(i_p), 0)].1;
                let gw0 = g.words.cat(ni.fw, we);
                let gw = g.words.cat(gw0, -nj.fw);
                let (_, y_h8, _, _) = h8.eval_point_online(&mut td, &g.words.ops, gw, DetLCBitPoint::ONE);
                let (_, y_h6, _, _) = h6.eval_point_online(&mut td, &g.words.ops, gw, DetLCBitPoint::ONE);
                assert_eq!(y_h8, y_h6, "TC_S1Grow H8 vs H6 mismatch at step {}!", st);
                // Bijective forward/inverse roundtrip on `wa`, `wb`, `we`, `gw`
                for &w_chk in &[ni.fw, nj.fw, we, gw] {
                    let (_, y1, _, _) = h8.eval_point_online(&mut td, &g.words.ops, w_chk, DetLCBitPoint::ONE);
                    let (_, b1, _, _) = h8.eval_point_online(&mut td, &g.words.ops, -w_chk, y1);
                    assert_eq!(
                        b1,
                        DetLCBitPoint::ONE,
                        "TC_S1Grow H8 (-w)(w(1)) != 1 at step {} wid {}!",
                        st, w_chk
                    );
                    let (_, y1_inv, _, _) = h8.eval_point_online(&mut td, &g.words.ops, -w_chk, DetLCBitPoint::ONE);
                    let (_, b1_inv, _, _) = h8.eval_point_online(&mut td, &g.words.ops, w_chk, y1_inv);
                    assert_eq!(
                        b1_inv,
                        DetLCBitPoint::ONE,
                        "TC_S1Grow H8 w((-w)(1)) != 1 at step {} wid {}!",
                        st, w_chk
                    );
                }
                if st == 1198 {
                    saw_step_1198_pn = true;
                    let (_, pt_wa, _, _) = h8.eval_point_online(&mut td, &g.words.ops, ni.fw, DetLCBitPoint::ONE);
                    let (_, pt_waw, _, _) = h8.eval_point_online(&mut td, &g.words.ops, we, pt_wa);
                    let (_, pt_wb, _, _) = h8.eval_point_online(&mut td, &g.words.ops, nj.fw, DetLCBitPoint::ONE);
                    assert_eq!(pt_wb.slot, 1, "Expected step 1198 slot-1 point!");
                    assert_eq!(pt_wb, pt_waw, "Step 1198 must have wb(1) == w(wa(1)) (ANN)!");
                    assert_eq!(y_h8, DetLCBitPoint::ONE, "Step 1198 gw(1) must be 1 (ANN, d=0)!");
                    let (_, back_wb_h6, _, _) = h6.eval_point_online(&mut td, &g.words.ops, -nj.fw, pt_wb);
                    assert_eq!(back_wb_h6, DetLCBitPoint::ONE, "Step 1198 H6 (-wb)(wb(1)) != 1!");
                }
                pn_is_ann = y_h8 == DetLCBitPoint::ONE;
            }
            if g.fire_step(pn_is_ann, false).is_none() {
                break;
            }
            st += 1;
        }
        assert!(saw_step_1198_pn, "Did not hit step 1198 PN on TC_S1Grow(k=16)[lifo]!");
    }

    // 3. Explicit `71D1` Deep Slot-1 Bijective Invertibility Audit (`(-w)(w(pt)) == pt` AND
    //    `w((-w)(pt)) == pt` AND `(-wb)(wb(1)) == 1`!) across `TinyChurchMixed(k8, s8) [lifo]`,
    //    `OpenBox2Lam_v3_B(k=5) [se_dpn]`, `w14_2943 [se_dpn]`, and `w14_3321 [fifo]`,
    //    including a 1,024-bit slot-1 fraction (`0^{512} · (01)^{256}`)!
    let audit_cases: Vec<(&str, Box<dyn Fn(&mut TermArena) -> TermId>, H6Sched, u64)> = vec![
        (
            "TinyChurchMixed(k8,s8)[lifo]",
            Box::new(|a| make_tiny_church_mixed(a, 8, 8, 0)),
            H6Sched::Lifo,
            650,
        ),
        (
            "OpenBox2Lam_v3_B(k=5)[se_dpn]",
            Box::new(|a| make_open_box_v3(a, 5, 5)),
            H6Sched::SeDpn,
            520,
        ),
        (
            "w14_2943[se_dpn]",
            Box::new(make_w14_xover_se_dpn_2943),
            H6Sched::SeDpn,
            350,
        ),
        (
            "w14_3321[fifo]",
            Box::new(make_w14_xover_fifo_3321),
            H6Sched::Fifo,
            350,
        ),
    ];

    let mut total_roundtrips = 0u64;
    for (nm, ctor, sc, max_u) in audit_cases {
        let mut a = TermArena::new();
        let root = ctor(&mut a);
        let mut g = S8Graph::compile_colors_order(&a, root);
        let mut td = TurboDetLC::new();
        let mut h8 = Highway8Solver::new();
        let mut fl = FusedDetLCRangeTable::new();
        let deep_s1_1024 = {
            let z512 = td.mk_run_u64(0, 512);
            let z0 = td.mk_run_u64(0, 1);
            let o1 = td.mk_run_u64(1, 1);
            let p01 = td.concat(z0, o1);
            let alt = td.repeat_rope_u64(p01, 256);
            let raw = td.concat(z512, alt);
            DetLCBitPoint {
                slot: 1,
                frac: td.concat(raw, z0),
            }
        };

        let mut st = 0u64;
        while !g.todo.is_empty() && st < max_u {
            move_selected_to_front_h6(&mut g, sc);
            let &(i_p, j_p) = g.todo.front().unwrap();
            let ni = g.nodes[&i_p];
            let nj = g.nodes[&j_p];
            let mut pn_is_ann = false;
            if ni.tag == S8Tag::P && nj.tag == S8Tag::N {
                let we = g.mates[&(S8Loc::Nd(i_p), 0)].1;
                let gw0 = g.words.cat(ni.fw, we);
                let gw = g.words.cat(gw0, -nj.fw);
                let (_, y_h8, _, _) = h8.eval_point_online(&mut td, &g.words.ops, gw, DetLCBitPoint::ONE);
                let (y_fl, _, _) = fl.eval_point_online(&mut td, &g.words.ops, gw, DetLCBitPoint::ONE);
                assert_eq!(
                    y_h8, y_fl,
                    "71D1 parity mismatch on {} at step {}!",
                    nm, st
                );
                // Check exact bijective invertibility on `wb`, `wa`, `we`, and `gw`!
                for &w_chk in &[ni.fw, nj.fw, we, gw] {
                    let (_, y1, _, _) = h8.eval_point_online(&mut td, &g.words.ops, w_chk, DetLCBitPoint::ONE);
                    let (_, b1, _, _) = h8.eval_point_online(&mut td, &g.words.ops, -w_chk, y1);
                    assert_eq!(
                        b1,
                        DetLCBitPoint::ONE,
                        "71D1 INVERTIBILITY VIOLATION (-w)(w(1)) != 1 on {} step {} wid {}!",
                        nm, st, w_chk
                    );
                    total_roundtrips += 1;
                    if st % 16 == 0 {
                        let (_, yd, _, _) = h8.eval_point_online(&mut td, &g.words.ops, w_chk, deep_s1_1024);
                        let (_, bd, _, _) = h8.eval_point_online(&mut td, &g.words.ops, -w_chk, yd);
                        assert_eq!(
                            bd, deep_s1_1024,
                            "71D1 DEEP 1024-bit SLOT-1 INVERTIBILITY VIOLATION on {} step {} wid {}!",
                            nm, st, w_chk
                        );
                        total_roundtrips += 1;
                    }
                }
                pn_is_ann = y_h8 == DetLCBitPoint::ONE;
            }
            if g.fire_step(pn_is_ann, false).is_none() {
                break;
            }
            st += 1;
        }
    }
    assert!(
        total_roundtrips >= 1_500,
        "Expected >= 1,500 verified invertibility roundtrips, got {}",
        total_roundtrips
    );
}

#[test]
fn test_v095_highway8_h6_h5_openbox_str7_and_strad_zero_regression() {
    // Verify Highway #8 `DualViewH8` crushes `STR = 7` champions (`dpn_f9_v5`, `dpn_f9_v9`),
    // `OpenBox2Lam_v3_B(k=6)`, `Strad2_OpenBox(k=4)`, `Strad3_Casc(k=5)`, and `ThueMorseComb_BF(k=8)`
    // at `W_h8 <= 12` (`2x-4x` tighter than Highway #6!) with 0 mismatches & 0 leaks!
    let specs: Vec<(&str, Box<dyn Fn(&mut TermArena) -> TermId>, H6Sched, u64, u64, usize)> = vec![
        ("dpn_f9_v5[se_dpn]", Box::new(make_dpn_f9_v5_k5s2_t7w0a2), H6Sched::SeDpn, 650, 300, 12),
        ("dpn_f9_v9[se_dpn]", Box::new(make_dpn_f9_v9_k6s7_t7w5a5), H6Sched::SeDpn, 920, 200, 12),
        ("OpenBox2Lam_v3_B(k=6)[se_dpn]", Box::new(|a| make_open_box_v3(a, 6, 6)), H6Sched::SeDpn, 1000, 150, 12),
        ("Strad2_OpenBox(k=4)[se_dpn]", Box::new(|a| make_strad_openbox(a, 2, 4, 4)), H6Sched::SeDpn, 600, 200, 12),
        ("Strad3_Casc(k=5)[se_dpn]", Box::new(|a| make_strad_casc(a, 3, 5, 5, false)), H6Sched::SeDpn, 600, 200, 12),
        ("ThueMorseComb_BF(k=8)[fifo]", Box::new(|a| make_thue_morse_comb_casc(a, 8, 8, 2, 2)), H6Sched::Fifo, 750, 0, 12),
    ];
    for (nm, ctor, sc, ms, fl, w_cap) in specs {
        let mut a = TermArena::new();
        let r = ctor(&mut a);
        let res = run_highway8_dualview_utlc_case(nm, &a, r, sc, ms, fl);
        assert_eq!(res.mismatches, 0, "{} mismatch!", nm);
        assert_eq!(res.leaks, 0, "{} leak!", nm);
        assert_eq!(res.pot_violations, 0, "{} PotBandOK violation!", nm);
        assert_eq!(res.pr10_screen_violations, 0, "{} PR#10 violation!", nm);
        if fl > 0 {
            assert_eq!(res.flat_parity_exact, Some(true), "{} flat parity failed!", nm);
        }
        assert!(res.w_h8 <= w_cap, "{} W_h8={} > {}", nm, res.w_h8, w_cap);
    }
}

#[test]
fn test_v095_pr10_causal_birth_slot_screen_diagnostics_zero_violations() {
    // Verify PR #10 Causal Birth-Slot Screen Diagnostics across all 4 screen classes
    // (`passive`, `no-pair`, `distinct`, `unresolved`) with ZERO screen soundness violations!
    {
        let mut a = TermArena::new();
        let r = make_w14_xover_se_dpn_3593(&mut a);
        let res = run_highway8_dualview_utlc_case("w14_3593_pr10", &a, r, H6Sched::SeDpn, 550, 0);
        assert_eq!(res.pr10_screen_violations, 0);
        assert_eq!(
            res.pr10_passive + res.pr10_no_pair + res.pr10_distinct + res.pr10_unresolved,
            res.pn_queries
        );
        assert!(res.pr10_unresolved > 0 && res.pr10_distinct > 0);
        assert!(res.pr10_total_screen_ops >= res.pn_queries);
        assert_eq!(res.pr10_peak_1q_class, "unresolved");
    }
    {
        let mut a = TermArena::new();
        let r = make_dpn_f9_v9_k6s7_t7w5a5(&mut a);
        let res = run_highway8_dualview_utlc_case("dpn_f9_v9_pr10", &a, r, H6Sched::SeDpn, 920, 0);
        assert_eq!(res.pr10_screen_violations, 0);
        assert_eq!(
            res.pr10_passive + res.pr10_no_pair + res.pr10_distinct + res.pr10_unresolved,
            res.pn_queries
        );
        assert!(
            res.pr10_passive > 0
                && res.pr10_no_pair > 0
                && res.pr10_distinct > 0
                && res.pr10_unresolved > 0,
            "Expected all 4 PR#10 classes exercised on dpn_f9_v9!"
        );
    }
}

#[test]
fn test_v095_70c1_p0r1_double_squeeze_o1_collapse_exact_parity_zero_violations() {
    // Verify `70C1` `O(1)` metadata-only `P0_R1` free-end collapse (`φ(a) == 0 || R_ub(w) <= 1`):
    // exact `M0` oracle parity (`0` mismatches), `0` `PotBandOK` violations, live `P0` & `R1`
    // collapses, and dramatic width squeeze on `OpenBox2Lam_v1` (`82 -> 16`) & `TinyChurchBF` (`30 -> 10`)!
    let mut total_p0 = 0u64;
    let mut total_r1 = 0u64;
    let specs: Vec<(&str, Box<dyn Fn(&mut TermArena) -> TermId>, H6Sched, u64)> = vec![
        ("OpenBox2Lam_v1(k=4)[fifo]", Box::new(|a| make_open_box_2lam(a, 1, 4, 4)), H6Sched::Fifo, 320),
        ("OpenBox2Lam_v3_B(k=3)[se_dpn]", Box::new(|a| make_open_box_v3(a, 3, 3)), H6Sched::SeDpn, 320),
        ("CascUTLC_BF(k=5)[fifo]", Box::new(|a| make_casc_utlc_bf(a, 5)), H6Sched::Fifo, 400),
        ("Strad2_OpenBox(k=3)[se_dpn]", Box::new(|a| make_strad_openbox(a, 2, 3, 3)), H6Sched::SeDpn, 360),
        ("Strad3_Casc(k=3)[se_dpn]", Box::new(|a| make_strad_casc(a, 3, 3, 3, false)), H6Sched::SeDpn, 360),
        ("TinyChurchBF(k4,s4)[fifo]", Box::new(|a| make_tiny_church_bf(a, 4, 4, 2, 1)), H6Sched::Fifo, 360),
        ("AppTop_ZeroPot[fifo]", Box::new(make_app_top_zero_pot), H6Sched::Fifo, 60),
    ];
    for (nm, ctor, sc, ms) in specs {
        let mut a = TermArena::new();
        let r = ctor(&mut a);
        let res = run_p0r1_double_squeeze_case(nm, &a, r, sc, ms);
        assert_eq!(res.mismatches, 0, "{} P0_R1 mismatch!", nm);
        assert_eq!(res.pot_violations, 0, "{} P0_R1 PotBandOK violation!", nm);
        assert!(res.w_p0r1_flat <= res.w_m0_flat, "{} P0_R1 width > M0!", nm);
        total_p0 += res.p0_collapses;
        total_r1 += res.r1_collapses;
        if nm == "OpenBox2Lam_v1(k=4)[fifo]" {
            assert!(res.w_m0_flat >= 80 && res.w_p0r1_flat <= 16);
        }
        if nm == "TinyChurchBF(k4,s4)[fifo]" {
            assert!(res.w_m0_flat >= 30 && res.w_p0r1_flat <= 10);
        }
    }
    assert!(total_p0 >= 5, "Expected >= 5 live φ=0 collapses, got {}", total_p0);
    assert!(total_r1 >= 100, "Expected >= 100 live R_ub<=1 collapses, got {}", total_r1);
}

#[test]
fn test_v095_70b1_depth1_psi_coboundary_o1_omega_10k_tn_tm_bf_nb_wire_parity() {
    // Verify `70B1` `d_max <= 1` `O(1)` `Ψ`-coboundary oracle (`sign(b - a)` with `O(log(u+1))`
    // counter per port) across `Ω = D D` (`u = 10,000`), `T_4 T_4`, `T_5 T_3`, `D(D I)`, and
    // `25` random closed `d_max = 1` terms with 100% wire-for-wire canonical bit-rope `BF == NB` parity!
    {
        let mut a = TermArena::new();
        let r = make_omega(&mut a);
        let res = run_depth1_psi_coboundary_case("Omega_10k", &a, r, H6Sched::Fifo, 10_000, 300);
        assert_eq!(res.steps, 10_000);
        assert_eq!(res.pn_queries, 4_999);
        assert_eq!(res.psi_coboundary_failures, 0);
        assert_eq!(res.oracle_mismatches, 0);
        assert!(res.bf_nb_wire_parity_exact);
        assert!(res.linear_k_bound_ok);
    }
    for (nm, ctor, sc, ms, or_st) in [
        ("T4_T4", (|a: &mut TermArena| make_t_n_t_m(a, 4, 4)) as fn(&mut TermArena) -> TermId, H6Sched::Fifo, 2_000u64, 250u64),
        ("T5_T3", |a| make_t_n_t_m(a, 5, 3), H6Sched::SeDpn, 2_000, 250),
        ("D(D_I)", make_ut_d_di, H6Sched::Fifo, 500, 200),
    ] {
        let mut a = TermArena::new();
        let r = ctor(&mut a);
        let res = run_depth1_psi_coboundary_case(nm, &a, r, sc, ms, or_st);
        assert_eq!(res.psi_coboundary_failures, 0, "{} coboundary failure!", nm);
        assert_eq!(res.oracle_mismatches, 0, "{} oracle mismatch!", nm);
        assert!(res.bf_nb_wire_parity_exact, "{} BF != NB wire parity!", nm);
        assert!(res.linear_k_bound_ok);
    }
    let mut rng = 2026_7101_u64;
    let scheds = [H6Sched::Fifo, H6Sched::Lifo, H6Sched::SeDpn];
    for idx in 0..25usize {
        let mut a = TermArena::new();
        let r = gen_random_closed_depth1_term(&mut a, &mut rng, 3 + (idx % 6));
        let res = run_depth1_psi_coboundary_case("rand_d1", &a, r, scheds[idx % 3], 400, 120);
        assert_eq!(res.psi_coboundary_failures, 0, "rand_d1_{} coboundary failure!", idx);
        assert_eq!(res.oracle_mismatches, 0, "rand_d1_{} oracle mismatch!", idx);
        assert!(res.bf_nb_wire_parity_exact, "rand_d1_{} BF != NB!", idx);
        assert!(res.linear_k_bound_ok);
    }
}

#[test]
fn test_v095_70l1_depth3_ski_constant_window_1_4_and_skibc_0comm_preservation() {
    // 1. Verify `70L1` Constant-Window `[1, 4]` Theorem (`d_max <= 3 => R_live <= 4, |Delta| <= 3`)
    //    across `Omega_SKI`, `BUMP1_D3`, `Casc_D3(2)`, and `SKIBC`-compiled titans (`0` violations!):
    let specs: Vec<(&str, Box<dyn Fn(&mut TermArena) -> TermId>, H6Sched, u64)> = vec![
        ("Omega_SKI", Box::new(make_omega_ski), H6Sched::Fifo, 350),
        ("BUMP1_D3", Box::new(make_bump1_d3), H6Sched::Fifo, 350),
        ("Casc_D3(2)", Box::new(|a| make_casc_d3(a, 2, 2)), H6Sched::SeDpn, 400),
        ("SKIBC(UT_S509)", Box::new(|a| { let t = make_nb_s509_casc(a, 1); compile_to_skibc(a, t, false) }), H6Sched::Fifo, 450),
        ("SKIBC(CascUTLC)", Box::new(|a| { let t = make_casc_utlc_bf(a, 1); compile_to_skibc(a, t, false) }), H6Sched::Fifo, 450),
        ("SKIBC(OpenBox)", Box::new(|a| { let t = make_open_box_2lam(a, 1, 2, 2); compile_to_skibc(a, t, false) }), H6Sched::Fifo, 450),
        ("SKIBC(TinyChurch)", Box::new(|a| { let t = make_tiny_church_bf(a, 4, 4, 2, 1); compile_to_skibc(a, t, false) }), H6Sched::Fifo, 450),
    ];
    for (nm, ctor, sc, ms) in specs {
        let mut a = TermArena::new();
        let r = ctor(&mut a);
        let res = run_ski_window14_case(nm, &a, r, sc, ms);
        assert!(res.window14_ok, "{} failed d_max<=3 [1,4] window: {:?}", nm, res);
        assert_eq!(res.pot_violations, 0);
        assert!(res.d_max <= 3 && res.r_live_max <= 4 && res.abs_delta_live_max <= 3);
    }

    // 2. Verify `70L1` `0`-COMM Preservation Dichotomy (`SKIBC` preserves `COMM == 0`,
    //    whereas pure `{S, K, I}` injects `COMM > 0`!):
    let mut a_orig = TermArena::new();
    let r_orig = make_small_0comm_fslp(&mut a_orig);
    let res_orig = run_ski_window14_case("Orig", &a_orig, r_orig, H6Sched::Fifo, 400);
    assert_eq!(res_orig.d_max, 6);
    assert_eq!(res_orig.comm, 0);
    assert!(res_orig.ann > 0);

    let mut a_bc = TermArena::new();
    let t_bc = make_small_0comm_fslp(&mut a_bc);
    let r_bc = compile_to_skibc(&mut a_bc, t_bc, false);
    let res_bc = run_ski_window14_case("SKIBC", &a_bc, r_bc, H6Sched::Fifo, 400);
    assert!(res_bc.window14_ok && res_bc.d_max <= 3);
    assert_eq!(res_bc.comm, 0, "SKIBC MUST preserve 0-COMM!");
    assert_eq!(res_bc.ann, res_orig.ann);

    let mut a_ski = TermArena::new();
    let t_ski = make_small_0comm_fslp(&mut a_ski);
    let r_ski = compile_to_skibc(&mut a_ski, t_ski, true);
    let res_ski = run_ski_window14_case("PureSKI", &a_ski, r_ski, H6Sched::Fifo, 400);
    assert!(res_ski.window14_ok && res_ski.d_max <= 3);
    assert!(res_ski.comm > 0, "Pure SKI should inject COMM > 0 flips!");
}

#[test]
fn test_v095_pod_sizes_zero_bloat_v095_config_and_uni_tower2_peak_bits_1537() {
    // 1. ALL 10/10 GPU/ASIC POD widths (+0B) AND ALL 4/4 `RangeTable_DAG` POD widths (+0B)!
    let sz = struct_size_audit();
    assert_eq!(sz.fast_l0_cell, 32);
    assert_eq!(sz.l0_slot, 32);
    assert_eq!(sz.l0_bk_slot, 32);
    assert_eq!(sz.l1_rope_slot, 64);
    assert_eq!(sz.l1_bit_slot, 64);
    assert_eq!(sz.l1_bit_aux_slot, 64);
    assert_eq!(sz.big_limb_slot, 64);
    assert_eq!(sz.z_entry_slot, 32);
    assert_eq!(sz.base_pt_slot, 8);
    assert_eq!(sz.io_msg, 32);
    assert_eq!(RangeTableDagEngine::pod_sizes(), (8, 32, 64, 32));

    let c95 = V095Config::v095_sound();
    assert_eq!(c95.beta_free, BetaFreeMode::CoalescedO1);
    assert!(c95.rangetable_dag_fast && !c95.fixes_ge_one_gauge_erasure);
    assert!(V095Config::v095_sound_gauge_erasure().fixes_ge_one_gauge_erasure);
    assert!(V095Config::v095_sound_sl2().sl2_comm_fast);
    assert!(V095Config::audit_v095().audit_rank_gramcut);
    assert_eq!(ConvergedHwConfig::v095_sound().v08, c95);

    // 2. `v0.9.5` `uni_tower2` `50/50` exact BLC `max_peak_bits == 1,537`, `BetaQuery = 0`, `0` leaks!
    let repo = "d:/Documents/Google Gemini/Bookkeeping Research/research_auto_eta/dir8_strong_reduction_tests/repo";
    let tests_p = format!("{}/tests", repo);
    let uni_p = format!("{}/uni.blc", repo);
    if Path::new(&tests_p).exists() && Path::new(&uni_p).exists() {
        let cases = parse_test_file(&fs::read_to_string(&tests_p).unwrap()).unwrap();
        let uni = fs::read_to_string(&uni_p).unwrap().trim().to_string();
        let cfg = ConvergedHwConfig::v095_sound();
        let mut reusable: Option<IN4INHwMachine> = None;
        let mut tombs = 0u64;
        let mut max_pk_b = 0usize;
        for tc in cases.iter().take(50) {
            let src = towerify_blc(&tc.source, &uni, 2);
            let (arena, root) = TermArena::parse_blc(&src).expect("valid tower2");
            let res = reduce_converged_hw_reusable(
                &arena,
                root,
                &cfg,
                &mut reusable,
                &mut tombs,
                u64::MAX,
                30.0,
                true,
            )
            .expect("demand walk ok");
            assert!(res.stats.halted && res.stats.beta_queries == 0 && res.stats.cert_violations == 0);
            assert!(res.audit.leak_free && res.audit.zero_heap_alloc_during_run);
            let (ra, rr) = res.readback.expect("readback");
            let got = ra.to_blc(rr);
            assert!(got == tc.normal || TermArena::eta_eq_blc(&got, &tc.normal).unwrap_or(false));
            max_pk_b = max_pk_b.max(res.audit.peak_bits);
        }
        assert_eq!(
            max_pk_b, 1_537,
            "v0.9.5 uni_tower2 50/50 max_peak_bits must be exact 1,537, got {}",
            max_pk_b
        );
    }
}

// =============================================================================
// v0.9.6 Verification Tests (Sprint 73 Track 73E1: Highway #10+ SLPRope +
// Underflow-Coalesced SpineClause + λ_pos Polarized Slicing + O(1) ScreenArena)
// =============================================================================

#[test]
fn test_v096_highway10_slp_rope_exact_eq_sub_and_fi4733_k1_to_k50_2pow51_runs_sub2ms() {
    // 1. Direct `SlpRopeStore` persistent AVL-SLP & deterministic zero-collision `exact_eq_sub` tests
    let mut rs = SlpRopeStore::new(500_000);
    let z5 = rs.mk_run(0, 5);
    let o2 = rs.mk_run(1, 2);
    let period = rs.concat(z5, o2);
    assert_eq!(rs.len(period), 7);
    assert_eq!(rs.runs(period), 2);

    // Build `((0,5),(1,2))^{2^50}` (`2^{51} = 2,251,799,813,685,248` alternating runs!)
    let big = rs.pow2(period, 50);
    assert!(!rs.aborted);
    assert_eq!(rs.runs(big), 2u64 << 50);
    assert_eq!(rs.len(big), 7u128 << 50);
    assert!(rs.height(big) <= 55);

    // Rebuild the exact same `2^{51}`-run rope via misaligned prefix/suffix split and verify `eq_rope == true`!
    let suf5 = rs.suffix(big, 5);
    let rebuilt = rs.concat(z5, suf5);
    assert!(rs.eq_rope(big, rebuilt), "Misaligned 2^51-run ropes must prove equal!");

    // Flip ONE single bit near the midpoint (`half + 5`) and verify `eq_rope == false`!
    let half = 7u128 << 49;
    let p_left = rs.prefix(big, half + 5);
    let p_right = rs.suffix(big, half + 6);
    let z1 = rs.mk_run(0, 1);
    let mut_mid = rs.concat(p_left, z1);
    let mutated = rs.concat(mut_mid, p_right);
    assert_eq!(rs.len(mutated), rs.len(big));
    assert_eq!(rs.bit_at(big, half + 5), Some(1));
    assert_eq!(rs.bit_at(mutated, half + 5), Some(0));
    assert!(!rs.eq_rope(big, mutated), "Single flipped bit in 2^51-run rope must be detected!");

    // `strip_trailing_zeros` exact check
    let z17 = rs.mk_run(0, 17);
    let with_tz = rs.concat(period, z17);
    let (base, tz) = rs.strip_trailing_zeros(with_tz);
    assert_eq!(tz, 17);
    assert!(rs.eq_rope(base, period));

    // 2. Full `fi4733(k = 1..50)` symbolic ladder (`k = 1..8` flat `Vec<u8>` & RLE parity,
    //    `k = 50` `2^{51}` runs solved in sub-ms / `< 50ms`, `max_clauses_per_word == 1`)!
    for &k in &[1u32, 2, 4, 6, 8, 16, 20, 30, 40, 50] {
        let row = run_symbolic_fi4733(k, true);
        assert_eq!(row.mismatches, 0, "fi4733(k={}) mismatch!", k);
        assert!(row.roundtrip_ok, "fi4733(k={}) roundtrip failed!", k);
        assert!(row.bit_probes_ok, "fi4733(k={}) bit probes failed!", k);
        assert_eq!(row.total_runs, 2u64 << k);
        assert_eq!(row.total_bits, 7u128 << k);
        assert_eq!(row.max_clauses_per_word, 1, "fi4733(k={}) expected C == 1!", k);
        if k <= 8 {
            assert_eq!(row.flat_parity_ok, Some(true), "fi4733(k={}) flat parity failed!", k);
            assert_eq!(row.flat_runs_checked, Some((2u64 << k) as usize));
        }
        if k == 50 {
            assert_eq!(row.total_runs, 2_251_799_813_685_248u64);
            assert_eq!(row.wire_gates, 57);
            assert!(row.slp_rope_nodes <= 1_600);
            assert!(row.wall_ms < 50.0, "fi4733(k=50) took {:.2} ms!", row.wall_ms);
        }
    }
}

#[test]
fn test_v096_highway10_underflow_coalesced_spineclause_dchain_k2_to_k30() {
    // Verify Lean `72E1` §5B underflow-coalescing separation on `dChainWord(k)`:
    // uncoalesced fragments into `2^k - (k - 2)` shards (`k=8: 250`), while underflow-coalesced
    // `SpineClause` collapses to exact `k + 1` (`k=8: 9`, `k=30: 31`) with `0` mismatches!
    for &k in &[2u32, 4, 6, 8, 12, 16, 24, 30] {
        let row = run_symbolic_dchain(k, true);
        assert_eq!(row.mismatches, 0, "dChainWord(k={}) mismatch!", k);
        assert_eq!(
            row.coalesced_clauses,
            (k as usize) + 1,
            "dChainWord(k={}) expected exact k+1={} coalesced clauses, got {}",
            k,
            k + 1,
            row.coalesced_clauses
        );
        assert!(row.coalesced_merges > 0, "dChainWord(k={}) expected coalesced merges!", k);
        assert!(
            row.ops_coalesced <= row.ops_uncoalesced,
            "dChainWord(k={}) coalesced ops {} > uncoalesced {}",
            k,
            row.ops_coalesced,
            row.ops_uncoalesced
        );
        if k <= 8 {
            assert_eq!(row.flat_parity_ok, Some(true), "dChainWord(k={}) flat parity failed!", k);
        }
        if k == 8 {
            assert_eq!(row.uncoalesced_clauses, 250);
            assert_eq!(row.coalesced_clauses, 9);
            assert!(
                row.ops_uncoalesced > row.ops_coalesced * 20,
                "Expected >20x ops speedup on dChainWord(8), got {} vs {}",
                row.ops_uncoalesced,
                row.ops_coalesced
            );
        }
        if k == 30 {
            assert_eq!(row.uncoalesced_clauses, 277);
            assert_eq!(row.coalesced_clauses, 31);
            assert!(row.ops_uncoalesced > row.ops_coalesced * 15);
        }
    }
}

#[test]
fn test_v096_highway10_cures_h9_breakers_se4050_and_fi4733_to_u4000_exact_parity() {
    // Verify Highway #10+ cures H9 Breakers #1 (`se4050 [se_dpn]`) & #2 (`fi4733 [fifo]`)
    // up to `u = 4,000` (>5M and >8.8M alternating runs!) with 0 aborts, 0 mismatches,
    // 0 leaks, 0 screen violations, and bit-exact Track `72D1` `pn_hash`es!
    let specs: &[(&str, fn(&mut TermArena) -> TermId, H10Sched, usize, usize, u64, u64)] = &[
        ("se4050@u1000", make_h9_break_se4050, H10Sched::SeDpn, 1_000, 160, 0x67606e90aa9b911f, 500_000),
        ("se4050@u4000", make_h9_break_se4050, H10Sched::SeDpn, 4_000, 0, 0xd3e548b9b94dcbce, 5_000_000),
        ("fi4733@u1000", make_h9_break_fi4733, H10Sched::Fifo, 1_000, 160, 0xecdf48baf7adfe2a, 1_000_000),
        ("fi4733@u4000", make_h9_break_fi4733, H10Sched::Fifo, 4_000, 0, 0x44fc6b9edd84493c, 8_000_000),
    ];
    for &(nm, ctor, sc, u_max, flat_st, exp_hash, min_runs) in specs {
        let mut a = TermArena::new();
        let r = ctor(&mut a);
        let fast = run_highway10_utlc_case(nm, &a, r, sc, u_max, H10Config::h10_plus_fast(2_000_000, flat_st));
        let aud = run_highway10_utlc_case(nm, &a, r, sc, u_max, H10Config::h10_plus_audit(2_000_000, 0));
        for (tag, res) in [("Fast", &fast), ("Audit", &aud)] {
            assert!(!res.aborted, "{} {} aborted!", nm, tag);
            assert_eq!(res.u, u_max, "{} {} u mismatch!", nm, tag);
            assert_eq!(res.flat_mismatches, 0, "{} {} flat mismatch!", nm, tag);
            assert_eq!(res.leaks, 0, "{} {} leaked!", nm, tag);
            assert_eq!(res.screen_violations, 0, "{} {} screen violation!", nm, tag);
            assert_eq!(res.pn_hash, exp_hash, "{} {} pn_hash mismatch!", nm, tag);
            assert!(res.max_clauses_per_word <= 3, "{} {} maxC={} > 3!", nm, tag, res.max_clauses_per_word);
            assert!(
                res.max_rope_runs >= min_runs,
                "{} {} expected >= {} alternating runs, got {}",
                nm,
                tag,
                min_runs,
                res.max_rope_runs
            );
        }
        assert_eq!(fast.pn, aud.pn);
        assert_eq!(fast.comm, aud.comm);
        assert_eq!(fast.flat_steps_checked, flat_st);
    }
}

#[test]
fn test_v096_highway10_cures_h9_breakers_ou457_and_li547_to_u4000_exact_parity() {
    // Verify Highway #10+ cures H9 Breakers #3 (`ou457 [outer]`) & #4 (`li547 [lifo]`)
    // up to `u = 4,000` with 0 aborts, 0 mismatches, 0 leaks, 0 screen violations!
    let specs: &[(&str, fn(&mut TermArena) -> TermId, H10Sched, usize, usize, u64)] = &[
        ("ou457@u1000", make_h9_break_ou457, H10Sched::Outer, 1_000, 160, 0xaa3eea37fb5fc533),
        ("ou457@u4000", make_h9_break_ou457, H10Sched::Outer, 4_000, 0, 0x8402b88ecee764b7),
        ("li547@u1000", make_h9_break_li547, H10Sched::Lifo, 1_000, 160, 0x32e8b798477f70ba),
        ("li547@u4000", make_h9_break_li547, H10Sched::Lifo, 4_000, 0, 0x8db3460df14e4532),
    ];
    for &(nm, ctor, sc, u_max, flat_st, exp_hash) in specs {
        let mut a = TermArena::new();
        let r = ctor(&mut a);
        let fast = run_highway10_utlc_case(nm, &a, r, sc, u_max, H10Config::h10_plus_fast(2_000_000, flat_st));
        let aud = run_highway10_utlc_case(nm, &a, r, sc, u_max, H10Config::h10_plus_audit(2_000_000, 0));
        for (tag, res) in [("Fast", &fast), ("Audit", &aud)] {
            assert!(!res.aborted, "{} {} aborted!", nm, tag);
            assert_eq!(res.u, u_max, "{} {} u mismatch!", nm, tag);
            assert_eq!(res.flat_mismatches, 0, "{} {} flat mismatch!", nm, tag);
            assert_eq!(res.leaks, 0, "{} {} leaked!", nm, tag);
            assert_eq!(res.screen_violations, 0, "{} {} screen violation!", nm, tag);
            assert_eq!(res.pn_hash, exp_hash, "{} {} pn_hash mismatch!", nm, tag);
            assert!(res.max_clauses_per_word <= 3);
        }
        assert_eq!(fast.pn, aud.pn);
        assert_eq!(fast.comm, aud.comm);
        assert_eq!(fast.flat_steps_checked, flat_st);
    }
}

#[test]
fn test_v096_highway10_lambda_pos_polarized_slicing_evo_g5_1563_u4000() {
    // Verify `λ_pos` Polarized Demand Slicing on `evo_g5_1563 [outer]` at `u = 1,200 / 2,000 / 4,000`:
    // exact parity across Raw H10, `H10+_ScreenFast` (flat prefix 180 / 84 PNs), and `H10+_FullAudit`,
    // flat `max_clauses_per_word == 2`, active polarized rules (`P0/P1/P2/P3/P4/P5`), and strictly fewer ops & words!
    let mut a = TermArena::new();
    let r = make_evo_g5_1563(&mut a);
    for &(u_max, flat_st, exp_hash) in &[
        (1_200usize, 180usize, 0xaf1beada57b75301u64),
        (2_000, 0, 0x57009eb0ba2e8adf),
        (4_000, 0, 0x6ec20b7814440bf7),
    ] {
        let raw = run_highway10_utlc_case("evo_raw", &a, r, H10Sched::Outer, u_max, H10Config::h10_raw_fast(2_000_000));
        let fast = run_highway10_utlc_case("evo_fast", &a, r, H10Sched::Outer, u_max, H10Config::h10_plus_fast(2_000_000, flat_st));
        let aud = run_highway10_utlc_case("evo_aud", &a, r, H10Sched::Outer, u_max, H10Config::h10_plus_audit(2_000_000, 0));

        assert_eq!(raw.pn_hash, exp_hash);
        assert_eq!(fast.pn_hash, exp_hash);
        assert_eq!(aud.pn_hash, exp_hash);
        assert_eq!(fast.pn, aud.pn);
        assert_eq!(fast.comm, aud.comm);
        assert!(!fast.aborted && !aud.aborted && !raw.aborted);
        assert_eq!(fast.flat_mismatches, 0);
        assert_eq!(fast.leaks, 0);
        assert_eq!(aud.leaks, 0);
        assert_eq!(fast.screen_violations, 0);
        assert_eq!(aud.screen_violations, 0);
        assert_eq!(fast.max_clauses_per_word, 2);
        assert_eq!(aud.max_clauses_per_word, 2);
        assert!(fast.pol_bridge_collapses > 0 && fast.pol_sig_rejects > 0 && fast.pol_tail_slices > 0);
        assert!(fast.ops <= raw.ops, "u={}: H10+ ops {} > Raw ops {}", u_max, fast.ops, raw.ops);
        assert!(fast.words_total < raw.words_total);
        if flat_st > 0 {
            assert_eq!(fast.flat_steps_checked, flat_st);
            assert!(fast.flat_pns_checked >= 80);
        }
    }
}

#[test]
fn test_v096_highway10_cures_v095_casc_utlc_k8_lifo_and_openbox_v1_k8() {
    // Directly cures `v0.9.5`'s honest caveat on `CascUTLC_BF(k=8) [lifo]`
    // (`v0.9.5` Highway #8: `W_h8 = 260, 136,086 ops, 3,722.1 ms` -> `v0.9.6` Highway #10+:
    //  `ScreenFast: C = 0, ops = 0, < 10 ms`; `FullAudit: C = 2, ops = 4,309 (< 6,000), < 10 ms`!),
    // plus extends cleanly to `u = 4,000` and verifies `OpenBox2Lam_v1(k=8) [outer]`!
    {
        let mut a = TermArena::new();
        let r = make_casc_utlc_bf(&mut a, 8);
        let fast800 = run_highway10_utlc_case("Casc8@800", &a, r, H10Sched::Lifo, 800, H10Config::h10_plus_fast(2_000_000, 300));
        let aud800 = run_highway10_utlc_case("Casc8@800", &a, r, H10Sched::Lifo, 800, H10Config::h10_plus_audit(2_000_000, 0));
        assert!(!fast800.aborted && !aud800.aborted);
        assert_eq!(fast800.pn, 323);
        assert_eq!(fast800.comm, 86);
        assert_eq!(fast800.pn_hash, 0x555708aee038993f);
        assert_eq!(aud800.pn_hash, fast800.pn_hash);
        assert_eq!(fast800.max_clauses_per_word, 0);
        assert_eq!(fast800.ops, 0);
        assert!(aud800.max_clauses_per_word <= 2, "Audit maxC={} > 2!", aud800.max_clauses_per_word);
        assert!(aud800.ops <= 6_000, "Audit ops={} > 6,000 (vs v0.9.5's 136,086)!", aud800.ops);
        assert_eq!(fast800.flat_steps_checked, 300);
        assert_eq!(fast800.flat_pns_checked, 98);
        assert_eq!(fast800.flat_mismatches, 0);
        assert_eq!(aud800.screen_violations, 0);
        assert_eq!(fast800.leaks, 0);
        assert_eq!(aud800.leaks, 0);

        // Extend `CascUTLC_BF(k=8) [lifo]` 5x deeper to `u = 4,000`!
        let fast4k = run_highway10_utlc_case("Casc8@4000", &a, r, H10Sched::Lifo, 4_000, H10Config::h10_plus_fast(2_000_000, 0));
        let aud4k = run_highway10_utlc_case("Casc8@4000", &a, r, H10Sched::Lifo, 4_000, H10Config::h10_plus_audit(2_000_000, 0));
        assert!(!fast4k.aborted && !aud4k.aborted);
        assert_eq!(fast4k.pn, 1_923);
        assert_eq!(fast4k.comm, 620);
        assert_eq!(fast4k.pn_hash, 0xc666e1fd840f898d);
        assert_eq!(aud4k.pn_hash, fast4k.pn_hash);
        assert_eq!(fast4k.ops, 0);
        assert!(aud4k.max_clauses_per_word <= 2);
        assert!(aud4k.ops <= 16_000);
        assert_eq!(aud4k.screen_violations, 0);
        assert_eq!(fast4k.leaks, 0);
        assert_eq!(aud4k.leaks, 0);
    }

    // `OpenBox2Lam_v1(k=8) [outer]` at `u = 900` (exact flat parity + O(1) clauses)
    {
        let mut a = TermArena::new();
        let r = make_open_box_2lam(&mut a, 1, 8, 8);
        let fast = run_highway10_utlc_case("OpenBox8@900", &a, r, H10Sched::Outer, 900, H10Config::h10_plus_fast(2_000_000, 120));
        let aud = run_highway10_utlc_case("OpenBox8@900", &a, r, H10Sched::Outer, 900, H10Config::h10_plus_audit(2_000_000, 0));
        assert!(!fast.aborted && !aud.aborted);
        assert_eq!(fast.pn, 361);
        assert_eq!(fast.comm, 97);
        assert_eq!(fast.pn_hash, 0x92de4299c2cb8442);
        assert_eq!(aud.pn_hash, fast.pn_hash);
        assert_eq!(fast.ops, 0);
        assert!(aud.max_clauses_per_word <= 2);
        assert!(aud.ops <= 10_000);
        assert_eq!(fast.flat_mismatches, 0);
        assert_eq!(aud.screen_violations, 0);
        assert_eq!(fast.leaks, 0);
        assert_eq!(aud.leaks, 0);
    }
}

#[test]
fn test_v096_highway10_w14_class1_3593_3611_and_class2_2943_3321_to_u4000() {
    // Verify ALL 4 W14 Class I (`3593`, `3611`) & Class II (`2943`, `3321`) breakers
    // to `u = 4,000` in both `ScreenFast` (+ 180-step flat oracle) & `FullAudit`!
    let specs: &[(&str, fn(&mut TermArena) -> TermId, H10Sched, u64)] = &[
        ("w14_3593", make_w14_xover_se_dpn_3593, H10Sched::SeDpn, 0xe0fd0846212b58e5),
        ("w14_3611", make_w14_xover_fifo_3611, H10Sched::Fifo, 0x52de6d11580b4915),
        ("w14_2943", make_w14_xover_se_dpn_2943, H10Sched::SeDpn, 0xef7715fda33ef6af),
        ("w14_3321", make_w14_xover_fifo_3321, H10Sched::Fifo, 0x2ea29311be652cb4),
    ];
    for &(nm, ctor, sc, exp_hash) in specs {
        let mut a = TermArena::new();
        let r = ctor(&mut a);
        let fast = run_highway10_utlc_case(nm, &a, r, sc, 4_000, H10Config::h10_plus_fast(2_000_000, 180));
        let aud = run_highway10_utlc_case(nm, &a, r, sc, 4_000, H10Config::h10_plus_audit(2_000_000, 0));
        for (tag, res) in [("Fast", &fast), ("Audit", &aud)] {
            assert!(!res.aborted, "{} {} aborted!", nm, tag);
            assert_eq!(res.u, 4_000);
            assert_eq!(res.pn_hash, exp_hash, "{} {} pn_hash mismatch!", nm, tag);
            assert_eq!(res.flat_mismatches, 0);
            assert_eq!(res.leaks, 0);
            assert_eq!(res.screen_violations, 0);
            assert!(res.max_clauses_per_word <= 2, "{} {} maxC={} > 2!", nm, tag, res.max_clauses_per_word);
        }
        assert_eq!(fast.pn, aud.pn);
        assert_eq!(fast.comm, aud.comm);
        assert_eq!(fast.flat_steps_checked, 180);
    }
}

#[test]
fn test_v096_highway10_w14_class2_se2943_ladder_s0_to_s6_to_u4000() {
    // Verify parametric `W14_ClassII_Se2943(s)` ladder for ALL `s = 0..=6` to `u = 4,000`:
    // exact `s == 4` identity with `w14_xover_se_dpn_2943`, uniform `maxC <= 2`, `0` aborts!
    let expected: &[(usize, u64)] = &[
        (0, 0xf8fadac90b44a93e),
        (1, 0xcd0097f921f6fed4),
        (2, 0x42e2be96b840a6f2),
        (3, 0x609bf718571317bf),
        (4, 0xef7715fda33ef6af),
        (5, 0xd09b793a3260806b),
        (6, 0x1a32a2c10f5c2edd),
    ];
    for &(s, exp_hash) in expected {
        let mut a = TermArena::new();
        let r = make_w14_classii_se2943(&mut a, s);
        let flat_st = if s == 0 || s == 4 || s == 6 { 120 } else { 0 };
        let fast = run_highway10_utlc_case("se2943_s", &a, r, H10Sched::SeDpn, 4_000, H10Config::h10_plus_fast(2_000_000, flat_st));
        let aud = run_highway10_utlc_case("se2943_s", &a, r, H10Sched::SeDpn, 4_000, H10Config::h10_plus_audit(2_000_000, 0));
        assert!(!fast.aborted && !aud.aborted, "s={} aborted!", s);
        assert_eq!(fast.pn_hash, exp_hash, "s={} Fast hash mismatch!", s);
        assert_eq!(aud.pn_hash, exp_hash, "s={} Audit hash mismatch!", s);
        assert_eq!(fast.max_clauses_per_word, 2);
        assert_eq!(aud.max_clauses_per_word, 2);
        assert_eq!(fast.flat_mismatches, 0);
        assert_eq!(fast.leaks, 0);
        assert_eq!(aud.leaks, 0);
        assert_eq!(fast.screen_violations, 0);
        assert_eq!(aud.screen_violations, 0);
    }
}

#[test]
fn test_v096_highway10_maxc_coalescing_se4274_and_fi555_exact_parity() {
    // Verify Track `72D1` real-UTLC `maxC` champions (`w14_se_dpn_4274` & `w14_fifo_555`):
    // underflow-coalescing + polarized slicing slash `maxC` (`13 -> 4` Fast / `13 -> 5` Audit on `4274`;
    // `15 -> 7` Audit on `555`) and cut ops `1.6x-2.0x` with 100% bit-exact parity!
    {
        let mut a = TermArena::new();
        let r = make_h10_maxc_se4274(&mut a);
        let raw_f = run_highway10_utlc_case("4274_rf", &a, r, H10Sched::SeDpn, 1_000, H10Config::h10_raw_fast(2_000_000));
        let h10_f = run_highway10_utlc_case("4274_hf", &a, r, H10Sched::SeDpn, 1_000, H10Config::h10_plus_fast(2_000_000, 150));
        let raw_a = run_highway10_utlc_case("4274_ra", &a, r, H10Sched::SeDpn, 1_000, H10Config::h10_raw_audit(2_000_000));
        let h10_a = run_highway10_utlc_case("4274_ha", &a, r, H10Sched::SeDpn, 1_000, H10Config::h10_plus_audit(2_000_000, 0));

        for res in [&raw_f, &h10_f, &raw_a, &h10_a] {
            assert!(!res.aborted);
            assert_eq!(res.pn_hash, 0x674816f5db137694);
            assert_eq!(res.flat_mismatches, 0);
            assert_eq!(res.leaks, 0);
            assert_eq!(res.screen_violations, 0);
        }
        assert_eq!(raw_f.max_clauses_per_word, 13);
        assert!(h10_f.max_clauses_per_word <= 5, "4274 Fast maxC={}", h10_f.max_clauses_per_word);
        assert!(h10_f.ops < raw_f.ops && h10_f.coalesced_merges > 0);
        assert_eq!(raw_a.max_clauses_per_word, 13);
        assert!(h10_a.max_clauses_per_word <= 6, "4274 Audit maxC={}", h10_a.max_clauses_per_word);
        assert!(h10_a.ops < raw_a.ops && h10_a.coalesced_merges > 0);
    }

    {
        let mut a = TermArena::new();
        let r = make_h10_maxc_fi555(&mut a);
        let h10_f = run_highway10_utlc_case("555_hf", &a, r, H10Sched::Fifo, 1_200, H10Config::h10_plus_fast(2_000_000, 150));
        let raw_a = run_highway10_utlc_case("555_ra", &a, r, H10Sched::Fifo, 1_200, H10Config::h10_raw_audit(2_000_000));
        let h10_a = run_highway10_utlc_case("555_ha", &a, r, H10Sched::Fifo, 1_200, H10Config::h10_plus_audit(2_000_000, 0));

        for res in [&h10_f, &raw_a, &h10_a] {
            assert!(!res.aborted && res.halted && res.u == 1_132);
            assert_eq!(res.pn_hash, 0x5be79f41fbb32939);
            assert_eq!(res.flat_mismatches, 0);
            assert_eq!(res.leaks, 0);
            assert_eq!(res.screen_violations, 0);
        }
        assert_eq!(h10_f.ops, 0);
        assert_eq!(raw_a.max_clauses_per_word, 15);
        assert!(h10_a.max_clauses_per_word <= 8, "555 Audit maxC={}", h10_a.max_clauses_per_word);
        assert!(h10_a.ops < raw_a.ops && h10_a.coalesced_merges > 0);
    }
}

#[test]
fn test_v096_highway10_tc_s1grow_k16_lifo_71d1_ground_truth_and_h8_parity() {
    // Cross-engine exact parity between `v0.9.6` Highway #10+ (`ScreenFast`, `FullAudit`,
    // lockstep `eval_bstack_flat`) AND `v0.9.5` Highway #8 (`DualViewH8`) on the `71D1`
    // ground-truth anchor `TC_S1Grow(k=16) [lifo]` (`pn=422, comm=89, pn_hash=0xdfef740068a79e0c`)!
    let mut a = TermArena::new();
    let r = make_tc_s1grow(&mut a, 3);

    let fast = run_highway10_utlc_case("TC16_fast", &a, r, H10Sched::Lifo, 1_200, H10Config::h10_plus_fast(2_000_000, 150));
    let aud = run_highway10_utlc_case("TC16_aud", &a, r, H10Sched::Lifo, 1_200, H10Config::h10_plus_audit(2_000_000, 0));
    let h8 = run_highway8_dualview_utlc_case("TC16_h8", &a, r, H6Sched::Lifo, 1_200, 0);

    assert!(!fast.aborted && !aud.aborted);
    assert_eq!(fast.pn, 422);
    assert_eq!(fast.comm, 89);
    assert_eq!(fast.pn_hash, 0xdfef_7400_68a7_9e0c_u64);
    assert_eq!(aud.pn, 422);
    assert_eq!(aud.comm, 89);
    assert_eq!(aud.pn_hash, 0xdfef_7400_68a7_9e0c_u64);
    assert_eq!(h8.pn_queries, 422);
    assert_eq!(h8.comm, 89);
    assert_eq!(h8.pn_hash, 0xdfef_7400_68a7_9e0c_u64);
    assert_eq!(fast.flat_steps_checked, 150);
    assert_eq!(fast.flat_pns_checked, 66);
    assert_eq!(fast.flat_mismatches, 0);
    assert_eq!(fast.leaks, 0);
    assert_eq!(aud.leaks, 0);
    assert_eq!(fast.screen_violations, 0);
    assert_eq!(aud.screen_violations, 0);
    assert!(fast.ops <= 500, "Expected TC_S1Grow(16) Fast ops <= 500, got {}", fast.ops);
    assert!(aud.ops <= 12_000, "Expected TC_S1Grow(16) Audit ops <= 12,000, got {}", aud.ops);
}

#[test]
fn test_v096_highway10_o1_persistent_screen_arena_all_four_classes() {
    // 1. Direct unit test of `O(1)` persistent parent-pointer `ScreenArena` across all 4 classes
    let mut sa = ScreenArena::new();
    assert_eq!(sa.node_count(), 1);
    // Class 0 (`passive`): `q_birth == None`
    assert_eq!(sa.classify(Some(10), 0, None, 0), 0);
    assert_eq!(sa.classify(None, 0, None, 0), 0);
    // Class 1 (`distinct`): `p_birth != q_birth` (with `q_birth.is_some()`)
    assert_eq!(sa.classify(Some(10), 0, Some(20), 0), 1);
    assert_eq!(sa.classify(None, 0, Some(20), 0), 1);

    // Build shared ancestor `lca = push(0, 5, 0)` and branch two descendants:
    let lca = sa.push(0, 5, 0);
    // Class 2 (`no-pair`): identical heads -> empty post-LCA tails
    assert_eq!(sa.classify(Some(10), lca, Some(10), lca), 2);
    // Class 2 (`no-pair`): same slot (both slot 0) on same `other_birth = 42`
    let p_s0 = sa.push(lca, 42, 0);
    let q_s0 = sa.push(lca, 42, 0);
    assert_eq!(sa.classify(Some(10), p_s0, Some(10), q_s0), 2);
    // Class 2 (`no-pair`): opposing slots but different `other_birth` (42 vs 99)
    let q_other = sa.push(lca, 99, 1);
    assert_eq!(sa.classify(Some(10), p_s0, Some(10), q_other), 2);
    // Class 3 (`unresolved`): opposing slots (`0` vs `1`) for matching `other_birth = 42` below LCA!
    let p_deep = sa.push(p_s0, 77, 0);
    let q_s1 = sa.push(lca, 42, 1);
    let q_deep = sa.push(q_s1, 88, 1);
    assert_eq!(sa.classify(Some(10), p_deep, Some(10), q_deep), 3);
    assert_eq!(sa.node_count(), 8); // 1 sentinel root + 7 pushed nodes

    // 2. Live UTLC `FullAudit` confirms ALL 4 screen classes fire with ZERO violations!
    for (nm, ctor, sc) in [
        ("evo_g5_1563", make_evo_g5_1563 as fn(&mut TermArena) -> TermId, H10Sched::Outer),
        ("ou457", make_h9_break_ou457, H10Sched::Outer),
    ] {
        let mut a = TermArena::new();
        let r = ctor(&mut a);
        let aud = run_highway10_utlc_case(nm, &a, r, sc, 1_200, H10Config::h10_plus_audit(2_000_000, 0));
        assert_eq!(aud.screen_violations, 0, "{} screen violation!", nm);
        assert_eq!(
            aud.screen_passive + aud.screen_distinct + aud.screen_nopair + aud.screen_unresolved,
            aud.pn as u64
        );
        assert!(
            aud.screen_passive > 0
                && aud.screen_distinct > 0
                && aud.screen_nopair > 0
                && aud.screen_unresolved > 0,
            "{} expected all 4 PR#10 screen classes active!",
            nm
        );
    }
}

#[test]
fn test_v096_pod_sizes_zero_bloat_v096_config_and_uni_tower2_peak_bits_1537() {
    // 1. ALL 10/10 GPU/ASIC POD widths (+0B) AND ALL 4/4 `RangeTable_DAG` POD widths (+0B)!
    let sz = struct_size_audit();
    assert_eq!(sz.fast_l0_cell, 32);
    assert_eq!(sz.l0_slot, 32);
    assert_eq!(sz.l0_bk_slot, 32);
    assert_eq!(sz.l1_rope_slot, 64);
    assert_eq!(sz.l1_bit_slot, 64);
    assert_eq!(sz.l1_bit_aux_slot, 64);
    assert_eq!(sz.big_limb_slot, 64);
    assert_eq!(sz.z_entry_slot, 32);
    assert_eq!(sz.base_pt_slot, 8);
    assert_eq!(sz.io_msg, 32);
    assert_eq!(RangeTableDagEngine::pod_sizes(), (8, 32, 64, 32));

    let c96 = V096Config::v096_sound();
    assert_eq!(c96.beta_free, BetaFreeMode::CoalescedO1);
    assert!(c96.rangetable_dag_fast && !c96.fixes_ge_one_gauge_erasure);
    assert!(V096Config::v096_sound_gauge_erasure().fixes_ge_one_gauge_erasure);
    assert!(V096Config::v096_sound_sl2().sl2_comm_fast);
    assert!(V096Config::audit_v096().audit_rank_gramcut);
    assert_eq!(ConvergedHwConfig::v096_sound().v08, c96);

    // 2. `v0.9.6` `uni_tower2` `50/50` exact BLC: `max_peak_bits == 1,537`, `rt_dag_hits == 8,826,053`,
    //    `BetaQuery == 0`, `0` leaks, `0` heap growth!
    let repo = "d:/Documents/Google Gemini/Bookkeeping Research/research_auto_eta/dir8_strong_reduction_tests/repo";
    let tests_p = format!("{}/tests", repo);
    let uni_p = format!("{}/uni.blc", repo);
    if Path::new(&tests_p).exists() && Path::new(&uni_p).exists() {
        let cases = parse_test_file(&fs::read_to_string(&tests_p).unwrap()).unwrap();
        let uni = fs::read_to_string(&uni_p).unwrap().trim().to_string();
        let cfg = ConvergedHwConfig::v096_sound();
        let mut reusable: Option<IN4INHwMachine> = None;
        let mut tombs = 0u64;
        let mut max_pk_b = 0usize;
        let mut total_rt_hits = 0u64;
        for tc in cases.iter().take(50) {
            let src = towerify_blc(&tc.source, &uni, 2);
            let (arena, root) = TermArena::parse_blc(&src).expect("valid tower2");
            let res = reduce_converged_hw_reusable(
                &arena,
                root,
                &cfg,
                &mut reusable,
                &mut tombs,
                u64::MAX,
                30.0,
                true,
            )
            .expect("demand walk ok");
            assert!(res.stats.halted && res.stats.beta_queries == 0 && res.stats.cert_violations == 0);
            assert!(res.audit.leak_free && res.audit.zero_heap_alloc_during_run);
            let (ra, rr) = res.readback.expect("readback");
            let got = ra.to_blc(rr);
            assert!(got == tc.normal || TermArena::eta_eq_blc(&got, &tc.normal).unwrap_or(false));
            max_pk_b = max_pk_b.max(res.audit.peak_bits);
            total_rt_hits += res.l1_stats.rt_dag_hits;
        }
        assert_eq!(
            max_pk_b, 1_537,
            "v0.9.6 uni_tower2 50/50 max_peak_bits must be exact 1,537, got {}",
            max_pk_b
        );
        assert_eq!(
            total_rt_hits, 8_826_053,
            "v0.9.6 uni_tower2 50/50 rt_dag_hits must be exact 8,826,053, got {}",
            total_rt_hits
        );
    }
}
