// =============================================================================
// Candidate 101 (`s8s10-cdd101`) -- Sprint 71 Track 71G1 (`in4in_cuda_v17`)
// `in4in_highway8_device.cuh`:
//   1. On-GPU Highway #8 Multi-Slot Compact-Window `[s_lo, s_hi]` `BandSLP` Engine
//      (`SlotBandNode` across ALL 7 constructors: `AtomicSlot`, `LiftSlot`,
//       `ShiftSlot`, `PowSlot`, `CompSlot`, `ConjSlot`, `ResidualBand` with
//       ZERO `cost <= 48` cliff, `O(1)` Disjoint-Slot Dispatch, `Slot1TrapDAG(k=1..64)`
//       up to `2^{64}` distinct affine pieces inside slot `1 = [1, 2)`,
//       SKI 4-Slot `[0, 4]` commutation & dispatch, and `DualViewH8` `<= 2*min` verifier)
//      -> Kernel `k_test_highway8_multislot_gpu` (`LOCAL: 0`, `+0 B` ABI PODs!)
//   2. PR #10 Shadow-Audited Causal Birth-Slot `screen(p, q)` Engine (`Group N3`)
//      (`Pr10CausalPolicy`, `CausalAuditWorkspace`, `k_in4in_causal_shadow_audit_gpu`):
//      Strictly audit-only shadow layer (ZERO production shortcuts!), comparing
//      EVERY `PN` (`passive` / `no-pair` / `distinct` / `unresolved`) against the
//      exact GPU `BitSlp` oracle `eval_query_pair_post_stab_ord`, measuring exact
//      separate peak query costs among `unresolved` two-active queries AND exact
//      tracking + screening overhead! (`LOCAL: 0`, `+0 B` ABI PODs!)
//
// ZERO recursion, ZERO stack arrays (`LOCAL: 0` guaranteed!), ZERO leaks!
// =============================================================================
#pragma once

#include "in4in_highway6_device.cuh"

namespace in4in {

// =============================================================================
// PART 1: Highway #8 Multi-Slot Compact-Window `[s_lo, s_hi]` `BandSLP` (`Group N1`)
// =============================================================================

static constexpr uint32_t H8_MAX_GATES        = 1024u;
static constexpr uint32_t H8_EVAL_STK_CAP     = 256u;
static constexpr uint32_t N1_S1TRAP_ROWS      = 15u;
static constexpr uint32_t N1_RESIDUAL_ROWS    = 5u;

// 7 Composable `SlotBandNode` Constructors (exact parity with `71B1` Lean module!)
static constexpr uint32_t H8_NODE_ATOMIC      = 0u; // Primitive compact-band gate on [s_lo, s_hi]
static constexpr uint32_t H8_NODE_LIFT        = 1u; // LiftSlot(shift, ch0): [s_lo+sh, s_hi+sh]
static constexpr uint32_t H8_NODE_SHIFT       = 2u; // ShiftSlot(signed_delta, ch0): [s_lo+d, s_hi+d]
static constexpr uint32_t H8_NODE_POW         = 3u; // PowSlot(exp, ch0)
static constexpr uint32_t H8_NODE_COMP        = 4u; // CompSlot(ch0, ch1) with O(1) disjoint-slot dispatch
static constexpr uint32_t H8_NODE_CONJ        = 5u; // ConjSlot(x_0^{conj_pow}, ch0) inside [0, 1]
static constexpr uint32_t H8_NODE_RESIDUAL    = 6u; // ResidualBand(ch0=R_L, ch1=core, ch2=R_R), NO cost<=48 cliff!

static constexpr uint32_t H8_DISJ_NONE        = 0u;
static constexpr uint32_t H8_DISJ_INT_LR      = 1u; // ch0.s_hi <= ch1.s_lo
static constexpr uint32_t H8_DISJ_INT_RL      = 2u; // ch1.s_hi <= ch0.s_lo
static constexpr uint32_t H8_DISJ_SUB_LR      = 3u; // same int slot; ch0 higher (lz < ch0.sub_lo <= ch1.sub_hi <= lz)

static constexpr uint32_t H8_FRM_EVAL         = 0u;
static constexpr uint32_t H8_FRM_POST_ADD_S   = 1u; // add shift (or signed delta) back to s
static constexpr uint32_t H8_FRM_POST_CONJ    = 2u; // prepend `param` leading zeros back to bit
static constexpr uint32_t H8_FRM_POW_LOOP     = 3u; // execute `ch0` remaining `param` times

__host__ __device__ __forceinline__ H6U128 h8_u128_from_flatlen(const FlatLen& fl) {
    uint64_t lo = (fl.len >= 1u) ? fl.limbs[0] : 0ULL;
    uint64_t hi = (fl.len >= 2u) ? fl.limbs[1] : 0ULL;
    return H6U128{lo, hi};
}

__host__ __device__ __forceinline__ H6U128 h8_u128_min(const H6U128& a, const H6U128& b) {
    return (a < b) ? a : b;
}

__host__ __device__ __forceinline__ H6U128 h8_u128_max(const H6U128& a, const H6U128& b) {
    return (a < b) ? b : a;
}

struct H8SlotGate {
    uint32_t kind;
    uint32_t ch0;
    uint32_t ch1;
    uint32_t ch2;         // R_R for H8_NODE_RESIDUAL
    uint32_t rope_id;     // valid for H8_NODE_ATOMIC
    uint32_t disj_kind;   // H8_DISJ_*
    uint32_t has_sub;     // 1 => sub-slot bounds `(2^{-sub_lo_exp}, 2^{-sub_hi_exp})` inside `[s_lo, s_lo+1]`
    uint32_t res_can_inv; // 1 => `R_R ; R_L == id` (enables unbounded PowSlot unwinding!)
    uint32_t node_size;   // exact AST nodeSize (proves ZERO cost<=48 cliff!)
    int32_t  signed_delta;// valid for H8_NODE_SHIFT
    H6U128   param;       // Lift shift / Pow exp / Conj x_0^{param}
    H6U128   s_lo;        // integer lower bound
    H6U128   s_hi;        // integer upper bound (`s_lo < s_hi`)
    H6U128   sub_hi_exp;  // upper dyadic boundary exponent `2^{-sub_hi_exp}` (smaller exp = larger value)
    H6U128   sub_lo_exp;  // lower dyadic boundary exponent `2^{-sub_lo_exp}` (larger exp = smaller value)
    H6U128   piece_cnt;   // exact piece count represented by this node
};

struct H8EvalFrame {
    uint32_t kind;
    uint32_t gate_id;
    int32_t  signed_val;
    uint32_t _pad;
    H6U128   param;
};

struct H8MultiSlotWorkspace {
    uint32_t    num_gates;
    uint32_t    _pad0;
    uint64_t    h8_ops;
    uint64_t    h8_disjoint_skips;
    uint64_t    h8_bypass_hits;
    uint64_t    h8_atomic_leaves;
    uint64_t    h8_conj_o1_hits;
    uint64_t    h8_res_unwinds;

    H8SlotGate  gates[H8_MAX_GATES];
    H8EvalFrame eval_stk[H8_EVAL_STK_CAP];

    // Flat L1Rope & harness scratch buffers in VRAM (`LOCAL: 0` guaranteed!)
    uint32_t    inv_map[H8_MAX_GATES];
    uint32_t    flat_s1[12];
    uint32_t    flat_c0[12];
    uint32_t    tmp_p2[12];
    uint32_t    sample_bits[8];
    H6U128      probes[4];
};

struct Slot1TrapRow {
    uint32_t k;
    uint32_t gates;
    uint32_t flat_ran;
    uint32_t flat_pieces_checked;
    uint32_t oracle_ok;
    uint32_t flat_match;
    uint32_t slot2_ok;
    uint32_t not_fixes_ge_one;
    uint64_t pieces_lo;
    uint64_t pieces_hi;
    uint64_t h8_ops_per_query;
    uint64_t h8_cycles_total;
    uint64_t flat_cycles_total;
    uint64_t h8_single_cycles;
    uint64_t flat_single_cycles;
};

struct Ski4SlotSummary {
    uint32_t pts_checked;
    uint32_t comm_mismatches;
    uint32_t flat_mismatches;
    uint32_t max_leaves_per_query;
    uint64_t total_disjoint_skips;
    uint64_t h8_fwd_cycles;
    uint64_t h8_rev_cycles;
    uint64_t flat_fwd_cycles;
    uint64_t flat_rev_cycles;
    uint32_t all_ok;
    uint32_t _pad;
};

struct ResidualCliffRow {
    uint32_t residual_cost;      // exact nodeSize(R_L) = 65, 97, 129, 193, 257 (> 48!)
    uint32_t legacy_h7_dropped;  // 1 (always > 48!)
    uint32_t direct_ok;
    uint32_t cancel_comp_ok;
    uint32_t pow16_unwind_ok;
    uint32_t flat_parity_ok;
    uint64_t h8_cancel_cycles;
    uint64_t unfused_comp_cycles;
    uint64_t h8_pow16_cycles;
    uint64_t naive_pow16_cycles;
};

struct DualViewUnitSummary {
    uint32_t cases_checked;
    uint32_t mismatches;
    uint32_t bound_violations;
    uint32_t class1_winner_raw;     // 1 => rawView (M0) won on Class I trap
    uint32_t openbox_winner_clamped;// 1 => clampedView (P0_R1) won on OpenBox
    uint32_t class1_dual_ops;
    uint32_t openbox_dual_ops;
    uint32_t all_ok;
};

struct InvRoundtripSummary {
    uint32_t s1_trap_checks;
    uint32_t s1_trap_mismatches;
    uint32_t deep_1024b_checks;
    uint32_t deep_1024b_mismatches;
    uint32_t ski4_checks;
    uint32_t ski4_mismatches;
    uint32_t res_cliff_checks;
    uint32_t res_cliff_mismatches;
    uint32_t all_ok;
    uint32_t _pad;
};

struct H8MultiSlotSummary {
    uint32_t            num_s1_rows;
    uint32_t            s1_all_ok;
    uint64_t            s1_sym_all15_cycles;
    uint64_t            total_n1_cycles;
    Slot1TrapRow        s1_rows[N1_S1TRAP_ROWS];
    Ski4SlotSummary     ski4;
    uint32_t            num_res_rows;
    uint32_t            res_all_ok;
    ResidualCliffRow    res_rows[N1_RESIDUAL_ROWS];
    DualViewUnitSummary dual_unit;
    InvRoundtripSummary inv_rt;
    uint32_t            live_ropes_after;
    uint32_t            live_bits_after;
    uint32_t            live_biglimbs_after;
    uint32_t            all_ok;
};

// =============================================================================
// PART 2: PR #10 Shadow-Audited Causal Birth-Slot `screen(p, q)` (`Group N3`)
// =============================================================================

static constexpr uint32_t CAUSAL_TAG_PASSIVE    = 0u;
static constexpr uint32_t CAUSAL_TAG_NOPAIR     = 1u;
static constexpr uint32_t CAUSAL_TAG_DISTINCT   = 2u;
static constexpr uint32_t CAUSAL_TAG_UNRESOLVED = 3u;

static constexpr uint32_t CAUSAL_L0_CAP         = 131072u;
static constexpr uint32_t CAUSAL_REC_POOL_CAP   = 524288u;
static constexpr uint32_t CAUSAL_REC_BUF_CAP    = 2048u;
static constexpr uint32_t CAUSAL_SLOT_HASH_CAP  = 4096u;

struct CausalNodeState {
    uint32_t birth_id;   // 0 = passive (never crossed LN), >= 1 = step_id of first LN
    uint32_t rec_head;   // 0 = empty, >= 1 = index into rec_pool
    uint32_t rec_len;    // length of COMM records sequence
    uint32_t _pad;
};

struct CausalRecNode {
    uint32_t parent;
    uint32_t step_id;
    uint32_t other_birth;
    uint32_t slot;
};

struct CausalWaitSaved {
    CausalNodeState a_cs;
    CausalNodeState b_cs;
    uint32_t        step_id;
    uint32_t        screen_tag;
    uint64_t        t0;
    uint64_t        rt0;
};

struct CausalAuditStats {
    uint32_t enable_mode;        // 0=baseline, 1=track+screen only, 2=track+screen+exact BitSlp oracle
    uint32_t causal_step_seq;
    uint32_t rec_pool_used;
    uint32_t rec_overflow;
    uint32_t max_rec_len;
    uint32_t _pad0;

    uint64_t pn_total;
    uint64_t pn_ann_total;
    uint64_t pn_comm_total;
    uint64_t pn_hash;

    uint64_t class_count[4];
    uint64_t class_ann[4];
    uint64_t class_comm_pos[4];
    uint64_t class_comm_neg[4];
    uint64_t class_max_rt_ops[4];
    uint64_t class_sum_rt_ops[4];
    uint64_t class_max_rt_cyc[4];
    uint64_t class_max_oracle_l1[4];
    uint64_t class_max_oracle_cyc[4];
    uint64_t class_sum_screen_ops[4];
    uint64_t class_max_screen_ops[4];

    uint64_t false_passive;
    uint64_t false_nopair;
    uint64_t false_distinct;
    uint64_t prod_vs_oracle_mm;

    uint64_t total_screen_ops;
    uint64_t total_track_cycles;
    uint64_t total_screen_cycles;
    uint64_t total_prod_pn_cycles;
    uint64_t total_oracle_cycles;
    uint64_t total_kernel_cycles;
};

struct CausalAuditWorkspace {
    CausalAuditStats stats;
    uint32_t         screen_epoch;
    uint32_t         _pad_ep;
    CausalNodeState  node_states[CAUSAL_L0_CAP];
    CausalRecNode    rec_pool[CAUSAL_REC_POOL_CAP];
    CausalRecNode    rec_a[CAUSAL_REC_BUF_CAP];
    CausalRecNode    rec_b[CAUSAL_REC_BUF_CAP];
    uint32_t         slot_hash_ep[CAUSAL_SLOT_HASH_CAP];
    uint64_t         slot_hash_key[CAUSAL_SLOT_HASH_CAP];
    CausalWaitSaved  wait_saved[256];
};

#ifdef __CUDACC__

// =============================================================================
// Highway #8 `SlotBandNode` Device Builders & Evaluator (`LOCAL: 0`, VRAM-Backed)
// =============================================================================

__device__ static IN4IN_NOINLINE void h8_ws_reset(H8MultiSlotWorkspace* ws) {
    ws->num_gates        = 0u;
    ws->h8_ops           = 0ULL;
    ws->h8_disjoint_skips = 0ULL;
    ws->h8_bypass_hits   = 0ULL;
    ws->h8_atomic_leaves = 0ULL;
    ws->h8_conj_o1_hits  = 0ULL;
    ws->h8_res_unwinds   = 0ULL;
}

__device__ static IN4IN_NOINLINE uint32_t h8_mk_atomic(
    H8MultiSlotWorkspace* ws, uint32_t rope_id,
    H6U128 s_lo, H6U128 s_hi,
    uint32_t has_sub = 0u, H6U128 sub_hi_exp = H6U128::zero(), H6U128 sub_lo_exp = H6U128::zero()
) {
    uint32_t id = ws->num_gates++;
    ws->gates[id] = H8SlotGate{
        H8_NODE_ATOMIC, 0u, 0u, 0u, rope_id, H8_DISJ_NONE, has_sub, 0u, 1u, 0,
        H6U128::zero(), s_lo, s_hi, sub_hi_exp, sub_lo_exp, H6U128::one()
    };
    return id;
}

__device__ static IN4IN_NOINLINE uint32_t h8_mk_lift(
    H8MultiSlotWorkspace* ws, uint32_t ch0, H6U128 shift
) {
    const H8SlotGate& c = ws->gates[ch0];
    uint32_t id = ws->num_gates++;
    ws->gates[id] = H8SlotGate{
        H8_NODE_LIFT, ch0, 0u, 0u, ROPE_ID, H8_DISJ_NONE, c.has_sub, 0u,
        1u + c.node_size, 0, shift,
        c.s_lo.add(shift), c.s_hi.add(shift), c.sub_hi_exp, c.sub_lo_exp, c.piece_cnt
    };
    return id;
}

__device__ static IN4IN_NOINLINE uint32_t h8_mk_shift(
    H8MultiSlotWorkspace* ws, uint32_t ch0, int32_t delta
) {
    const H8SlotGate& c = ws->gates[ch0];
    H6U128 nlo = (delta >= 0) ? c.s_lo.add(H6U128::from_u64(static_cast<uint64_t>(delta)))
                              : c.s_lo.sub(H6U128::from_u64(static_cast<uint64_t>(-delta)));
    H6U128 nhi = (delta >= 0) ? c.s_hi.add(H6U128::from_u64(static_cast<uint64_t>(delta)))
                              : c.s_hi.sub(H6U128::from_u64(static_cast<uint64_t>(-delta)));
    uint32_t id = ws->num_gates++;
    ws->gates[id] = H8SlotGate{
        H8_NODE_SHIFT, ch0, 0u, 0u, ROPE_ID, H8_DISJ_NONE, c.has_sub, 0u,
        1u + c.node_size, delta, H6U128::zero(),
        nlo, nhi, c.sub_hi_exp, c.sub_lo_exp, c.piece_cnt
    };
    return id;
}

__device__ static IN4IN_NOINLINE uint32_t h8_mk_pow(
    H8MultiSlotWorkspace* ws, uint32_t ch0, H6U128 exp
) {
    const H8SlotGate& c = ws->gates[ch0];
    uint32_t id = ws->num_gates++;
    ws->gates[id] = H8SlotGate{
        H8_NODE_POW, ch0, 0u, 0u, ROPE_ID, H8_DISJ_NONE, c.has_sub, 0u,
        1u + c.node_size, 0, exp,
        c.s_lo, c.s_hi, c.sub_hi_exp, c.sub_lo_exp, c.piece_cnt
    };
    return id;
}

__device__ static IN4IN_NOINLINE uint32_t h8_mk_conj(
    H8MultiSlotWorkspace* ws, uint32_t ch0, H6U128 conj_pow
) {
    const H8SlotGate& c = ws->gates[ch0];
    uint32_t id = ws->num_gates++;
    ws->gates[id] = H8SlotGate{
        H8_NODE_CONJ, ch0, 0u, 0u, ROPE_ID, H8_DISJ_NONE, 1u, 0u,
        1u + c.node_size, 0, conj_pow,
        c.s_lo, c.s_hi, c.sub_hi_exp.add(conj_pow), c.sub_lo_exp.add(conj_pow), c.piece_cnt
    };
    return id;
}

__device__ static IN4IN_NOINLINE uint32_t h8_mk_comp(
    H8MultiSlotWorkspace* ws, uint32_t ch0, uint32_t ch1
) {
    const H8SlotGate& a = ws->gates[ch0];
    const H8SlotGate& b = ws->gates[ch1];
    uint32_t dk = H8_DISJ_NONE;
    uint32_t has_sub = 0u;
    H6U128 sh_e = H6U128::zero(), sl_e = H6U128::zero();
    if (a.s_hi <= b.s_lo) {
        dk = H8_DISJ_INT_LR;
    } else if (b.s_hi <= a.s_lo) {
        dk = H8_DISJ_INT_RL;
    } else if (a.has_sub != 0u && b.has_sub != 0u && a.s_lo == b.s_lo && a.s_hi == b.s_hi) {
        has_sub = 1u;
        sh_e = h8_u128_min(a.sub_hi_exp, b.sub_hi_exp);
        sl_e = h8_u128_max(a.sub_lo_exp, b.sub_lo_exp);
        if (a.sub_lo_exp <= b.sub_hi_exp || b.sub_lo_exp <= a.sub_hi_exp) {
            dk = H8_DISJ_SUB_LR;
        }
    }
    uint32_t id = ws->num_gates++;
    ws->gates[id] = H8SlotGate{
        H8_NODE_COMP, ch0, ch1, 0u, ROPE_ID, dk, has_sub, 0u,
        1u + a.node_size + b.node_size, 0, H6U128::zero(),
        h8_u128_min(a.s_lo, b.s_lo), h8_u128_max(a.s_hi, b.s_hi),
        sh_e, sl_e, a.piece_cnt.add(b.piece_cnt)
    };
    return id;
}

__device__ static IN4IN_NOINLINE uint32_t h8_mk_residual(
    H8MultiSlotWorkspace* ws, uint32_t rL, uint32_t core, uint32_t rR, uint32_t can_inv
) {
    const H8SlotGate& gl = ws->gates[rL];
    const H8SlotGate& gc = ws->gates[core];
    const H8SlotGate& gr = ws->gates[rR];
    uint32_t id = ws->num_gates++;
    ws->gates[id] = H8SlotGate{
        H8_NODE_RESIDUAL, rL, core, rR, ROPE_ID, H8_DISJ_NONE, 0u, can_inv,
        1u + gl.node_size + gc.node_size + gr.node_size, 0, H6U128::zero(),
        h8_u128_min(gl.s_lo, h8_u128_min(gc.s_lo, gr.s_lo)),
        h8_u128_max(gl.s_hi, h8_u128_max(gc.s_hi, gr.s_hi)),
        H6U128::zero(), H6U128::zero(), gc.piece_cnt
    };
    return id;
}

// Check strict membership `x = (s, b) in (g.s_lo, g.s_hi)` (and sub-band if `g.has_sub == 1`)!
__device__ static __forceinline__ bool h8_point_in_gate(
    const H8SlotGate& g, H6U128 cur_s, uint32_t cur_b,
    bool has_lz, H6U128 cur_lz, bool all_z
) {
    if (cur_b == BIT_EMPTY) {
        // Exact integer `x = cur_s + 1` -> strictly inside `(s_lo, s_hi)` iff `s_lo <= cur_s && cur_s + 1 < s_hi`
        if (g.has_sub != 0u) return false;
        return (cur_s >= g.s_lo) && (cur_s.add(H6U128::one()) < g.s_hi);
    }
    if (cur_s < g.s_lo || cur_s >= g.s_hi) return false;
    if (g.has_sub == 0u) return true;
    if (!has_lz) return true;
    if (all_z) {
        return (g.sub_hi_exp < cur_lz) && (cur_lz < g.sub_lo_exp);
    }
    return (g.sub_hi_exp <= cur_lz) && (cur_lz < g.sub_lo_exp);
}

// Stackless VRAM-Backed Highway #8 Multi-Slot `SlotBandNode` Evaluator (`LOCAL: 0`, `0` leaks)!
// Evaluates ANY 7-constructor `SlotBandNode` on `(s_in, b_in)` (consumes `b_in` +1 RC, outputs `(out_s, out_b)` +1 RC).
// Performs:
//   - `O(1)` Disjoint-Slot Dispatch (integer slots `[0, 4]` AND sub-slots inside `[1, 2)`)
//   - `O(1)` Coalesced `ConjSlot(x_0^{2^i})` zero-run projection (handles `k = 64`, `2^{64}` pieces in `O(k)` ops!)
//   - Unbounded `ResidualBand(R_L, core, R_R)` (ZERO `cost <= 48` cliff!) & `PowSlot` unwinding!
__device__ static IN4IN_NOINLINE bool h8_eval_slotband_gpu(
    L1StoreView& l1, H8MultiSlotWorkspace* ws, uint32_t root_gate,
    H6U128 s_in, uint32_t b_in,
    H6U128& out_s, uint32_t& out_b,
    L1Stats& st, FlatEraBuf& era, EvalFrame* estk
) {
    BitSlabView& bits = l1.bits;
    uint32_t sp = 0u;
    ws->eval_stk[sp++] = H8EvalFrame{H8_FRM_EVAL, root_gate, 0, 0u, H6U128::zero()};

    H6U128   cur_s = s_in;
    uint32_t cur_b = b_in;
    H6U128   acc_lz_drop = H6U128::zero();

    auto flush_lz_drop_in = [&]() {
        if (!acc_lz_drop.is_zero()) {
            cur_b = bits.bit_drop_move(cur_b, acc_lz_drop.to_flatlen(), st, era);
            acc_lz_drop = H6U128::zero();
            l1.drain_era(era);
        }
    };

    while (sp > 0u) {
        H8EvalFrame fr = ws->eval_stk[--sp];
        if (fr.kind == H8_FRM_POST_ADD_S) {
            if (fr.signed_val > 0) {
                cur_s = cur_s.add(H6U128::from_u64(static_cast<uint64_t>(fr.signed_val)));
            } else if (fr.signed_val < 0) {
                cur_s = cur_s.sub(H6U128::from_u64(static_cast<uint64_t>(-fr.signed_val)));
            } else {
                cur_s = cur_s.add(fr.param);
            }
            continue;
        }
        if (fr.kind == H8_FRM_POST_CONJ) {
            // Undo any unapplied virtual drop, or prepend remaining leading zeros!
            if (acc_lz_drop >= fr.param) {
                acc_lz_drop = acc_lz_drop.sub(fr.param);
            } else {
                H6U128 need = fr.param.sub(acc_lz_drop);
                acc_lz_drop = H6U128::zero();
                if (!need.is_zero()) {
                    uint32_t zs = bits.mk_zeros(need.to_flatlen(), st, era);
                    uint32_t cat = (cur_b == BIT_EMPTY) ? zs : bits.bit_cat_move(zs, cur_b, st, era);
                    cur_b = bits.bit_strip_ones_move(cat, st, era);
                    l1.drain_era(era);
                }
            }
            continue;
        }
        if (fr.kind == H8_FRM_POW_LOOP) {
            if (fr.param.is_zero()) continue;
            if (sp + 2u >= H8_EVAL_STK_CAP) { era.push_bit(cur_b); l1.drain_era(era); return false; }
            H6U128 rem = fr.param.sub(H6U128::one());
            if (!rem.is_zero()) {
                ws->eval_stk[sp++] = H8EvalFrame{H8_FRM_POW_LOOP, fr.gate_id, 0, 0u, rem};
            }
            ws->eval_stk[sp++] = H8EvalFrame{H8_FRM_EVAL, fr.gate_id, 0, 0u, H6U128::zero()};
            continue;
        }

        // H8_FRM_EVAL
        ws->h8_ops += 1ULL;
        const H8SlotGate& g = ws->gates[fr.gate_id];

        bool has_lz = false;
        H6U128 eff_lz = H6U128::zero();
        bool all_z = false;
        if (g.has_sub != 0u && cur_b != BIT_EMPTY) {
            has_lz = true;
            H6U128 raw_lz = h8_u128_from_flatlen(bits.lead_zeros(cur_b));
            eff_lz = (raw_lz >= acc_lz_drop) ? raw_lz.sub(acc_lz_drop) : H6U128::zero();
            all_z  = bits.is_all_zeros(cur_b);
        }

        if (!h8_point_in_gate(g, cur_s, cur_b, has_lz, eff_lz, all_z)) {
            ws->h8_bypass_hits += 1ULL;
            continue;
        }

        if (g.kind == H8_NODE_ATOMIC) {
            ws->h8_atomic_leaves += 1ULL;
            flush_lz_drop_in();
            int32_t local_s = static_cast<int32_t>(cur_s.lo);
            int32_t res_s   = 0;
            uint32_t res_b  = BIT_EMPTY;
            l1.eval_point_sync(g.rope_id, local_s, cur_b, res_s, res_b, st, era, estk);
            era.push_bit(cur_b);
            l1.drain_era(era);
            cur_s = H6U128::from_u64(static_cast<uint64_t>(res_s));
            cur_b = res_b;
            continue;
        }

        if (g.kind == H8_NODE_LIFT) {
            if (sp + 2u >= H8_EVAL_STK_CAP) { era.push_bit(cur_b); l1.drain_era(era); return false; }
            cur_s = cur_s.sub(g.param);
            ws->eval_stk[sp++] = H8EvalFrame{H8_FRM_POST_ADD_S, 0u, 0, 0u, g.param};
            ws->eval_stk[sp++] = H8EvalFrame{H8_FRM_EVAL, g.ch0, 0, 0u, H6U128::zero()};
            continue;
        }

        if (g.kind == H8_NODE_SHIFT) {
            if (sp + 2u >= H8_EVAL_STK_CAP) { era.push_bit(cur_b); l1.drain_era(era); return false; }
            if (g.signed_delta >= 0) cur_s = cur_s.sub(H6U128::from_u64(static_cast<uint64_t>(g.signed_delta)));
            else                     cur_s = cur_s.add(H6U128::from_u64(static_cast<uint64_t>(-g.signed_delta)));
            ws->eval_stk[sp++] = H8EvalFrame{H8_FRM_POST_ADD_S, 0u, g.signed_delta, 0u, H6U128::zero()};
            ws->eval_stk[sp++] = H8EvalFrame{H8_FRM_EVAL, g.ch0, 0, 0u, H6U128::zero()};
            continue;
        }

        if (g.kind == H8_NODE_CONJ) {
            // O(1) coalesced `ConjSlot(x_0^{conj_pow}, ch0)`: virtual leading-zero shift!
            ws->h8_conj_o1_hits += 1ULL;
            acc_lz_drop = acc_lz_drop.add(g.param);
            if (sp > 0u && ws->eval_stk[sp - 1u].kind == H8_FRM_POST_CONJ) {
                ws->eval_stk[sp - 1u].param = ws->eval_stk[sp - 1u].param.add(g.param);
            } else {
                if (sp + 2u >= H8_EVAL_STK_CAP) { era.push_bit(cur_b); l1.drain_era(era); return false; }
                ws->eval_stk[sp++] = H8EvalFrame{H8_FRM_POST_CONJ, 0u, 0, 0u, g.param};
            }
            if (sp >= H8_EVAL_STK_CAP) { era.push_bit(cur_b); l1.drain_era(era); return false; }
            ws->eval_stk[sp++] = H8EvalFrame{H8_FRM_EVAL, g.ch0, 0, 0u, H6U128::zero()};
            continue;
        }

        if (g.kind == H8_NODE_POW) {
            if (g.param.is_zero()) continue;
            const H8SlotGate& ch = ws->gates[g.ch0];
            // Unbounded-residual `PowSlot(e, ResidualBand(R_L, core, R_R))` unwinding when `R_R ; R_L == id`!
            if (ch.kind == H8_NODE_RESIDUAL && ch.res_can_inv != 0u && g.param > H6U128::one()) {
                if (sp + 3u >= H8_EVAL_STK_CAP) { era.push_bit(cur_b); l1.drain_era(era); return false; }
                ws->h8_res_unwinds += 1ULL;
                ws->eval_stk[sp++] = H8EvalFrame{H8_FRM_EVAL,     ch.ch2, 0, 0u, H6U128::zero()}; // R_R last
                ws->eval_stk[sp++] = H8EvalFrame{H8_FRM_POW_LOOP, ch.ch1, 0, 0u, g.param};        // core^e middle
                ws->eval_stk[sp++] = H8EvalFrame{H8_FRM_EVAL,     ch.ch0, 0, 0u, H6U128::zero()}; // R_L first
                continue;
            }
            if (sp >= H8_EVAL_STK_CAP) { era.push_bit(cur_b); l1.drain_era(era); return false; }
            ws->eval_stk[sp++] = H8EvalFrame{H8_FRM_POW_LOOP, g.ch0, 0, 0u, g.param};
            continue;
        }

        if (g.kind == H8_NODE_COMP) {
            const H8SlotGate& a = ws->gates[g.ch0];
            const H8SlotGate& b = ws->gates[g.ch1];
            if (g.disj_kind == H8_DISJ_INT_LR || g.disj_kind == H8_DISJ_INT_RL) {
                // O(1) Disjoint-Slot Dispatch: evaluates AT MOST ONE child, skipping the disjoint slot!
                if (h8_point_in_gate(a, cur_s, cur_b, false, H6U128::zero(), false)) {
                    ws->h8_disjoint_skips += 1ULL;
                    ws->eval_stk[sp++] = H8EvalFrame{H8_FRM_EVAL, g.ch0, 0, 0u, H6U128::zero()};
                } else if (h8_point_in_gate(b, cur_s, cur_b, false, H6U128::zero(), false)) {
                    ws->h8_disjoint_skips += 1ULL;
                    ws->eval_stk[sp++] = H8EvalFrame{H8_FRM_EVAL, g.ch1, 0, 0u, H6U128::zero()};
                } else {
                    ws->h8_bypass_hits += 1ULL;
                }
                continue;
            }
            if (g.disj_kind == H8_DISJ_SUB_LR) {
                // O(1) Disjoint Sub-Slot Dispatch inside `[s_lo, s_lo+1)` (`Slot1TrapDAG(k)`!)
                if (h8_point_in_gate(a, cur_s, cur_b, has_lz, eff_lz, all_z)) {
                    ws->h8_disjoint_skips += 1ULL;
                    ws->eval_stk[sp++] = H8EvalFrame{H8_FRM_EVAL, g.ch0, 0, 0u, H6U128::zero()};
                } else if (h8_point_in_gate(b, cur_s, cur_b, has_lz, eff_lz, all_z)) {
                    ws->h8_disjoint_skips += 1ULL;
                    ws->eval_stk[sp++] = H8EvalFrame{H8_FRM_EVAL, g.ch1, 0, 0u, H6U128::zero()};
                } else {
                    ws->h8_bypass_hits += 1ULL;
                }
                continue;
            }
            // General overlapping CompSlot(a, b): push b then a (executes a first, then b)
            if (sp + 2u >= H8_EVAL_STK_CAP) { era.push_bit(cur_b); l1.drain_era(era); return false; }
            ws->eval_stk[sp++] = H8EvalFrame{H8_FRM_EVAL, g.ch1, 0, 0u, H6U128::zero()};
            ws->eval_stk[sp++] = H8EvalFrame{H8_FRM_EVAL, g.ch0, 0, 0u, H6U128::zero()};
            continue;
        }

        // H8_NODE_RESIDUAL: executes R_L (ch0), then core (ch1), then R_R (ch2) -- ZERO cost<=48 cliff!
        if (sp + 3u >= H8_EVAL_STK_CAP) { era.push_bit(cur_b); l1.drain_era(era); return false; }
        ws->eval_stk[sp++] = H8EvalFrame{H8_FRM_EVAL, g.ch2, 0, 0u, H6U128::zero()};
        ws->eval_stk[sp++] = H8EvalFrame{H8_FRM_EVAL, g.ch1, 0, 0u, H6U128::zero()};
        ws->eval_stk[sp++] = H8EvalFrame{H8_FRM_EVAL, g.ch0, 0, 0u, H6U128::zero()};
    }

    out_s = cur_s;
    out_b = cur_b;
    return true;
}

// Build exact structural inverse `SlotBandNode` over topologically sorted slice `[start_id .. end_id]`
// (`LOCAL: 0`, iterative, ZERO recursion!): reverses `CompSlot` and `ResidualBand` and swaps atomic ropes!
__device__ static IN4IN_NOINLINE uint32_t h8_build_inv_slotband(
    H8MultiSlotWorkspace* ws, uint32_t start_id, uint32_t end_id,
    uint32_t slot0_hb, uint32_t slot0_hb_inv,
    uint32_t bump_02, uint32_t bump_02_inv,
    uint32_t unit_bump0, uint32_t unit_bump0_inv
) {
    for (uint32_t id = start_id; id <= end_id; ++id) {
        H8SlotGate g = ws->gates[id];
        uint32_t nid = 0u;
        if (g.kind == H8_NODE_ATOMIC) {
            uint32_t ir = g.rope_id;
            if (ir == slot0_hb)          ir = slot0_hb_inv;
            else if (ir == slot0_hb_inv) ir = slot0_hb;
            else if (ir == bump_02)      ir = bump_02_inv;
            else if (ir == bump_02_inv)  ir = bump_02;
            else if (ir == unit_bump0)   ir = unit_bump0_inv;
            else if (ir == unit_bump0_inv) ir = unit_bump0;
            nid = h8_mk_atomic(ws, ir, g.s_lo, g.s_hi, g.has_sub, g.sub_hi_exp, g.sub_lo_exp);
        } else if (g.kind == H8_NODE_LIFT) {
            nid = h8_mk_lift(ws, ws->inv_map[g.ch0], g.param);
        } else if (g.kind == H8_NODE_SHIFT) {
            nid = h8_mk_shift(ws, ws->inv_map[g.ch0], g.signed_delta);
        } else if (g.kind == H8_NODE_POW) {
            nid = h8_mk_pow(ws, ws->inv_map[g.ch0], g.param);
        } else if (g.kind == H8_NODE_CONJ) {
            nid = h8_mk_conj(ws, ws->inv_map[g.ch0], g.param);
        } else if (g.kind == H8_NODE_COMP) {
            nid = h8_mk_comp(ws, ws->inv_map[g.ch1], ws->inv_map[g.ch0]);
        } else {
            nid = h8_mk_residual(ws, ws->inv_map[g.ch2], ws->inv_map[g.ch1], ws->inv_map[g.ch0], g.res_can_inv);
        }
        ws->inv_map[id] = nid;
    }
    return ws->inv_map[end_id];
}

// Build `Slot1TrapDAG(k)` (`2*k + 2` `SlotBandNode` gates representing `2^k` disjoint affine pieces
// strictly trapped inside `[target_slot, target_slot + 1)` -- `target_slot = 1` for `[1, 2)` trap!).
__device__ static IN4IN_NOINLINE uint32_t h8_build_slot1_trap_slp(
    H8MultiSlotWorkspace* ws, uint32_t k, uint32_t slot0_half_bump_rope, uint64_t target_slot = 1ULL
) {
    uint32_t cur = h8_mk_atomic(
        ws, slot0_half_bump_rope,
        H6U128::zero(), H6U128::one(),
        1u, H6U128::zero(), H6U128::one() // (1/2, 1] inside slot 0
    );
    for (uint32_t i = 0u; i < k; ++i) {
        H6U128 pow2_i = H6U128::pow2(i);
        uint32_t conj = h8_mk_conj(ws, cur, pow2_i);
        cur = h8_mk_comp(ws, cur, conj);
    }
    if (target_slot == 0ULL) return cur;
    return h8_mk_lift(ws, cur, H6U128::from_u64(target_slot));
}

// Build balanced `heavyResidualChain` of `n_leaves` copies of `leaf_rope` on `[0, 2]` (`nodeSize = 2*n_leaves - 1`)!
__device__ static IN4IN_NOINLINE uint32_t h8_build_balanced_chain(
    H8MultiSlotWorkspace* ws, uint32_t leaf_rope, H6U128 s_lo, H6U128 s_hi, uint32_t n_leaves
) {
    // Iterative power-of-two doubling decomposition backed in VRAM (`LOCAL: 0`, zero recursion!)
    ws->tmp_p2[0] = h8_mk_atomic(ws, leaf_rope, s_lo, s_hi);
    for (uint32_t b = 1u; b < 8u; ++b) {
        if ((1u << b) > n_leaves) break;
        ws->tmp_p2[b] = h8_mk_comp(ws, ws->tmp_p2[b - 1u], ws->tmp_p2[b - 1u]);
    }
    uint32_t acc = NULL_IDX;
    for (uint32_t b = 0u; b < 8u; ++b) {
        if (((n_leaves >> b) & 1u) != 0u) {
            acc = (acc == NULL_IDX) ? ws->tmp_p2[b] : h8_mk_comp(ws, acc, ws->tmp_p2[b]);
        }
    }
    return acc;
}

// =============================================================================
// KERNEL N1: `k_test_highway8_multislot_gpu` (`LOCAL: 0`, `0` Leaks!)
//   - N1a: `Slot1TrapDAG(k = 1..64)` (`2^{64}` slot-1 pieces in O(k) GPU ops!) + `[2, 3)` trap
//   - N1b: SKI 4-Slot `[0, 4]` Disjoint-Slot Commutation (`a;b == b;a`) & O(1) Dispatch
//   - N1c: Unbounded `ResidualBand(R_L, core, R_R)` Above Legacy `cost = 48` Cliff (`65..257`)
//   - N1d: `DualViewH8` (`P0_R1 || M0`) Lockstep Dovetail `<= 2*min(cost)` Unit Verifier
// =============================================================================

__device__ __constant__ static const uint32_t D_H8_S1TRAP_KS[N1_S1TRAP_ROWS] = {
    1u, 2u, 3u, 4u, 5u, 6u, 8u, 10u, 16u, 24u, 32u, 40u, 50u, 60u, 64u
};

__device__ __constant__ static const uint32_t D_H8_RES_LEAVES[N1_RESIDUAL_ROWS] = {
    33u, 49u, 65u, 97u, 129u // exact nodeSize = 2*m - 1 = 65, 97, 129, 193, 257 (ALL > 48!)
};

__global__ void k_test_highway8_multislot_gpu(
    L0NetView net,
    L1WorkerScratch* __restrict__ scratches,
    H8MultiSlotWorkspace* __restrict__ ws,
    H8MultiSlotSummary* __restrict__ out_sum
) {
    if (blockIdx.x != 0u || threadIdx.x != 0u) return;
    uint64_t t_n1_start = static_cast<uint64_t>(clock64());
    L1WorkerScratch& sc = scratches[0];
    net.l1.bits.r64_stk  = sc.r64_stk;
    net.l1.bits.lrun_stk = sc.lrun_stk;
    net.l1.bits.sh_stk   = sc.sh_stk;
    net.l1.bits.ver_stk  = sc.ver_stk;
    net.l1.bits.win_stk  = sc.win_stk;
    net.l1.bits.sib_stk  = sc.sib_stk;
    sc.lcp.in_use        = 0u;
    net.l1.lcp_scratch   = &sc.lcp;

    L1StoreView& l1   = net.l1;
    BitSlabView& bits = l1.bits;
    L1Stats st{};
    FlatEraBuf era{sc.era_ring, ERA_RING_MASK, 0u, 0u};

    // Build exact Thompson-`F` base bumps (`71B1` Section 1):
    //   `unitBump0     = x_0^2 ; lift(X_0, 1) ; X_0`         (strictly supported on (0, 1])
    //   `unitBump0Inv  = rev(unitBump0)`                      (exact inverse on (0, 1])
    //   `slot0HalfBump = x_0 ; lift(unitBump0, 1) ; X_0`      (strictly supported on (1/2, 1])
    //   `bump_02       = X_0 ; unitBump0 ; x_0`               (seam-straddling on (0, 2]!)
    //   `bump_02_inv   = rev(bump_02)`                        (exact inverse on (0, 2])
    uint32_t x0_sq         = l1.mk_bshift(0, 2, false, st, era);
    uint32_t l_X           = l1.mk_lift_move(ROPE_DEL0_FWD, 1, st, era);
    uint32_t ub0_a         = l1.mk_cat_raw_move(l1.retain_rope(x0_sq), l1.retain_rope(l_X), st, era);
    uint32_t unit_bump0    = l1.mk_cat_raw_move(ub0_a, ROPE_DEL0_FWD, st, era);
    uint32_t unit_bump0_i  = l1.mk_rev_move(l1.retain_rope(unit_bump0), st, era);
    uint32_t l_ub0         = l1.mk_lift_move(l1.retain_rope(unit_bump0), 1, st, era);
    uint32_t s0hb_a        = l1.mk_cat_raw_move(ROPE_X0, l1.retain_rope(l_ub0), st, era);
    uint32_t slot0_hb      = l1.mk_cat_raw_move(s0hb_a, ROPE_DEL0_FWD, st, era);
    uint32_t slot0_hb_inv  = l1.mk_rev_move(l1.retain_rope(slot0_hb), st, era);
    uint32_t b02_a         = l1.mk_cat_raw_move(ROPE_DEL0_FWD, l1.retain_rope(unit_bump0), st, era);
    uint32_t bump_02       = l1.mk_cat_raw_move(b02_a, ROPE_X0, st, era);
    uint32_t bump_02_inv   = l1.mk_rev_move(l1.retain_rope(bump_02), st, era);

    // Canonical test bitstrings inside (1/2, 1):
    //   `b_1000` = "1000" (u = 9/16), `b_100` = "100" (u = 5/8), `b_10` = "10" (u = 3/4), `b_110` = "110" (u = 7/8)
    uint32_t b_00   = bits.bit_cat_move(BIT_ZERO, BIT_ZERO, st, era);
    uint32_t b_000  = bits.bit_cat_move(bits.retain(b_00), BIT_ZERO, st, era);
    uint32_t b_10   = bits.bit_cat_move(BIT_ONE, BIT_ZERO, st, era);
    uint32_t b_100  = bits.bit_cat_move(BIT_ONE, bits.retain(b_00), st, era);
    uint32_t b_1000 = bits.bit_cat_move(BIT_ONE, bits.retain(b_000), st, era);
    uint32_t b_110  = bits.bit_cat_move(BIT_ONE, bits.retain(b_10), st, era);
    uint32_t b_010  = bits.bit_cat_move(BIT_ZERO, bits.retain(b_10), st, era);
    // Dense non-unary mixed-bit 1,024-bit & 2,048-bit payloads (Track 71D1 1,017-bit slot-1 sanity check!)
    uint32_t pat16      = bits.mk_lit_msb(0xB2D4000000000000ULL, 16u, st, era);
    uint32_t dense_1024 = bits.mk_repeat_move(bits.retain(pat16), FlatLen::from_u64(64ULL), st, era);
    uint32_t dense_2048 = bits.mk_repeat_move(bits.retain(pat16), FlatLen::from_u64(128ULL), st, era);

    auto mk_sub_pt = [&](H6U128 j, uint32_t suffix_b) -> uint32_t {
        if (j.is_zero()) return bits.retain(suffix_b);
        uint32_t zs = bits.mk_zeros(j.to_flatlen(), st, era);
        return bits.bit_cat_move(zs, bits.retain(suffix_b), st, era);
    };

    // Exact bidirectional roundtrip verifier: `eval_inv(eval_fwd(pt)) == pt` AND `eval_fwd(eval_inv(pt)) == pt`!
    auto check_inv_rt = [&](uint32_t fwd_g, uint32_t inv_g, H6U128 s_q, uint32_t b_q,
                            uint32_t& chk_cnt, uint32_t& mm_cnt) {
        chk_cnt += 2u;
        // 1) inv(fwd(pt)) == pt
        H6U128 s1{}, s2{}; uint32_t b1 = BIT_EMPTY, b2 = BIT_EMPTY;
        bool ok1 = h8_eval_slotband_gpu(l1, ws, fwd_g, s_q, bits.retain(b_q), s1, b1, st, era, sc.eval_stk);
        bool ok2 = ok1 && h8_eval_slotband_gpu(l1, ws, inv_g, s1, b1, s2, b2, st, era, sc.eval_stk);
        if (!ok1) era.push_bit(b1);
        if (!ok2 || s2 != s_q || !bits.bit_eq_sync(b2, b_q, st)) mm_cnt += 1u;
        era.push_bit(b2);
        l1.drain_era(era);
        // 2) fwd(inv(pt)) == pt
        H6U128 s3{}, s4{}; uint32_t b3 = BIT_EMPTY, b4 = BIT_EMPTY;
        bool ok3 = h8_eval_slotband_gpu(l1, ws, inv_g, s_q, bits.retain(b_q), s3, b3, st, era, sc.eval_stk);
        bool ok4 = ok3 && h8_eval_slotband_gpu(l1, ws, fwd_g, s3, b3, s4, b4, st, era, sc.eval_stk);
        if (!ok3) era.push_bit(b3);
        if (!ok4 || s4 != s_q || !bits.bit_eq_sync(b4, b_q, st)) mm_cnt += 1u;
        era.push_bit(b4);
        l1.drain_era(era);
    };
    InvRoundtripSummary inv_rt{};

    // Prebuild exact flat `L1Rope` `C_0..C_8` and `S1_0..S1_8 = lift(C_i, 1)` for `k <= 8` (`256` flat pieces!)
    ws->flat_c0[0] = l1.retain_rope(slot0_hb);
    ws->flat_s1[0] = l1.mk_lift_move(l1.retain_rope(ws->flat_c0[0]), 1, st, era);
    for (uint32_t i = 0u; i < 8u; ++i) {
        int32_t p2i = static_cast<int32_t>(1u << i);
        uint32_t xpow = l1.mk_bshift(0, p2i, false, st, era);
        uint32_t Xpow = l1.mk_bshift(0, p2i, true,  st, era);
        uint32_t c_a  = l1.mk_cat_raw_move(xpow, l1.retain_rope(ws->flat_c0[i]), st, era);
        uint32_t conj = l1.mk_cat_raw_move(c_a, Xpow, st, era);
        ws->flat_c0[i + 1u] = l1.mk_cat_raw_move(l1.retain_rope(ws->flat_c0[i]), conj, st, era);
        ws->flat_s1[i + 1u] = l1.mk_lift_move(l1.retain_rope(ws->flat_c0[i + 1u]), 1, st, era);
    }

    // -------------------------------------------------------------------------
    // N1a: `Slot1TrapDAG(k = 1..64)` (`2^{64}` slot-1 pieces in `O(k)` GPU ops!)
    // -------------------------------------------------------------------------
    bool s1_all_ok = true;
    uint64_t s1_sym_all15_cyc = 0ULL;
    for (uint32_t r = 0u; r < N1_S1TRAP_ROWS; ++r) {
        uint32_t k = D_H8_S1TRAP_KS[r];
        h8_ws_reset(ws);
        uint32_t s1_start = ws->num_gates;
        uint32_t s1_root  = h8_build_slot1_trap_slp(ws, k, slot0_hb, 1ULL);
        uint32_t s1_inv   = h8_build_inv_slotband(ws, s1_start, s1_root, slot0_hb, slot0_hb_inv, bump_02, bump_02_inv, unit_bump0, unit_bump0_i);
        uint32_t s2_start = ws->num_gates;
        uint32_t s2_root  = h8_build_slot1_trap_slp(ws, k, slot0_hb, 2ULL); // also test `[2, 3)` slot!
        uint32_t s2_inv   = h8_build_inv_slotband(ws, s2_start, s2_root, slot0_hb, slot0_hb_inv, bump_02, bump_02_inv, unit_bump0, unit_bump0_i);
        uint32_t s1_gates = 2u * k + 2u;

        H6U128 pieces = H6U128::pow2(k);                    // 2^k
        H6U128 half_p = H6U128::pow2(k - 1u);               // 2^{k-1}
        H6U128 j_last = pieces.sub(H6U128::one());          // 2^k - 1

        bool oracle_ok = true;
        bool flat_ok   = true;
        bool slot2_ok  = true;
        bool not_fge1  = false;
        uint32_t flat_ran = 0u;
        uint32_t flat_checked = 0u;
        uint64_t h8_cyc_tot = 0ULL, fl_cyc_tot = 0ULL;
        uint64_t h8_one_cyc = 0ULL, fl_one_cyc = 0ULL;
        uint64_t ops_sample = 0ULL;

        // 1) Verify `NOT  FixesGeOne`: `S1_k(1 + 9/16) = 1 + 5/8 != 1 + 9/16`!
        {
            uint64_t ops0 = ws->h8_ops;
            H6U128 os{}; uint32_t ob = BIT_EMPTY;
            uint64_t t0 = static_cast<uint64_t>(clock64());
            bool ok0 = h8_eval_slotband_gpu(l1, ws, s1_root, H6U128::one(), bits.retain(b_1000), os, ob, st, era, sc.eval_stk);
            h8_one_cyc = static_cast<uint64_t>(clock64()) - t0;
            ops_sample = ws->h8_ops - ops0;
            if (ok0 && os == H6U128::one() && bits.bit_eq_sync(ob, b_100, st) && !bits.bit_eq_sync(ob, b_1000, st)) {
                not_fge1 = true;
            } else {
                oracle_ok = false;
            }
            era.push_bit(ob);
            l1.drain_era(era);
        }

        // 2) Exhaustive ALL-`2^k` Flat `L1Rope` Parity for `k <= 8` (`256` pieces = `512` point checks at k=8!)
        if (k <= 8u) {
            flat_ran = 1u;
            uint32_t n_pcs = static_cast<uint32_t>(pieces.lo);
            uint32_t flat_r = ws->flat_s1[k];
            for (uint32_t j = 0u; j < n_pcs; ++j) {
                H6U128 j128 = H6U128::from_u64(j);
                uint32_t ptA = mk_sub_pt(j128, b_1000);
                uint32_t ptB = mk_sub_pt(j128, b_100);
                uint32_t ptC = mk_sub_pt(j128, b_10);

                // Check `s1PtA(j) -> s1PtB(j)`
                H6U128 h8s{}; uint32_t h8b = BIT_EMPTY;
                uint64_t th0 = static_cast<uint64_t>(clock64());
                bool hok = h8_eval_slotband_gpu(l1, ws, s1_root, H6U128::one(), bits.retain(ptA), h8s, h8b, st, era, sc.eval_stk);
                uint64_t dt_h = static_cast<uint64_t>(clock64()) - th0;
                h8_cyc_tot += dt_h;

                int32_t fls = -1; uint32_t flb = BIT_EMPTY;
                uint64_t tf0 = static_cast<uint64_t>(clock64());
                l1.eval_point_sync(flat_r, 1, ptA, fls, flb, st, era, sc.eval_stk);
                uint64_t dt_f = static_cast<uint64_t>(clock64()) - tf0;
                fl_cyc_tot += dt_f;
                if (j == n_pcs - 1u) {
                    h8_one_cyc = dt_h;
                    fl_one_cyc = dt_f;
                }

                if (!hok || h8s != H6U128::one() || fls != 1 ||
                    !bits.bit_eq_sync(h8b, ptB, st) || !bits.bit_eq_sync(flb, ptB, st)) {
                    flat_ok = false;
                    oracle_ok = false;
                }
                era.push_bit(h8b); era.push_bit(flb);

                // Check `s1PtB(j) -> s1PtC(j)`
                hok = h8_eval_slotband_gpu(l1, ws, s1_root, H6U128::one(), bits.retain(ptB), h8s, h8b, st, era, sc.eval_stk);
                l1.eval_point_sync(flat_r, 1, ptB, fls, flb, st, era, sc.eval_stk);
                if (!hok || h8s != H6U128::one() || fls != 1 ||
                    !bits.bit_eq_sync(h8b, ptC, st) || !bits.bit_eq_sync(flb, ptC, st)) {
                    flat_ok = false;
                    oracle_ok = false;
                }
                era.push_bit(h8b); era.push_bit(flb);
                era.push_bit(ptA); era.push_bit(ptB); era.push_bit(ptC);
                l1.drain_era(era);
                flat_checked += 1u;
            }
        }

        // 3) Symbolic Oracle Parity up to `k = 64` (`j in {0, 2^{k-1}-1, 2^{k-1}, 2^k-1}` + 3 boundary/bypass points!)
        {
            uint64_t t_sym0 = static_cast<uint64_t>(clock64());
            ws->probes[0] = H6U128::zero();
            ws->probes[1] = half_p.sub(H6U128::one());
            ws->probes[2] = half_p;
            ws->probes[3] = j_last;
            for (uint32_t pi = 0u; pi < 4u; ++pi) {
                uint32_t ptA = mk_sub_pt(ws->probes[pi], b_1000);
                uint32_t ptB = mk_sub_pt(ws->probes[pi], b_100);
                uint32_t ptC = mk_sub_pt(ws->probes[pi], b_10);

                uint64_t ops_before = ws->h8_ops;
                H6U128 os{}; uint32_t ob = BIT_EMPTY;
                uint64_t t0 = static_cast<uint64_t>(clock64());
                bool ok1 = h8_eval_slotband_gpu(l1, ws, s1_root, H6U128::one(), bits.retain(ptA), os, ob, st, era, sc.eval_stk);
                uint64_t dt1 = static_cast<uint64_t>(clock64()) - t0;
                uint64_t qops = ws->h8_ops - ops_before;
                if (pi == 3u) {
                    ops_sample = qops;
                    if (k > 8u) {
                        h8_one_cyc = dt1;
                        h8_cyc_tot += dt1;
                    }
                }
                if (!ok1 || os != H6U128::one() || !bits.bit_eq_sync(ob, ptB, st) || qops > static_cast<uint64_t>(2u * k + 4u)) {
                    oracle_ok = false;
                }
                era.push_bit(ob);

                bool ok2 = h8_eval_slotband_gpu(l1, ws, s1_root, H6U128::one(), bits.retain(ptB), os, ob, st, era, sc.eval_stk);
                if (!ok2 || os != H6U128::one() || !bits.bit_eq_sync(ob, ptC, st)) {
                    oracle_ok = false;
                }
                era.push_bit(ob);

                // Exact forward-inverse roundtrip (`S1_k^{-1}(S1_k(pt)) == pt` & `S1_k(S1_k^{-1}(pt)) == pt`)!
                check_inv_rt(s1_root, s1_inv, H6U128::one(), ptA, inv_rt.s1_trap_checks, inv_rt.s1_trap_mismatches);

                // Also verify `[2, 3)`-slot trap + exact inverse roundtrip on `j_last`!
                if (pi == 3u) {
                    bool ok_s2 = h8_eval_slotband_gpu(l1, ws, s2_root, H6U128::from_u64(2ULL), bits.retain(ptA), os, ob, st, era, sc.eval_stk);
                    if (!ok_s2 || os != H6U128::from_u64(2ULL) || !bits.bit_eq_sync(ob, ptB, st)) slot2_ok = false;
                    era.push_bit(ob);
                    // `[2, 3)` trap MUST fix slot 1!
                    bool ok_s2_fix = h8_eval_slotband_gpu(l1, ws, s2_root, H6U128::one(), bits.retain(ptA), os, ob, st, era, sc.eval_stk);
                    if (!ok_s2_fix || os != H6U128::one() || !bits.bit_eq_sync(ob, ptA, st)) slot2_ok = false;
                    era.push_bit(ob);
                    check_inv_rt(s2_root, s2_inv, H6U128::from_u64(2ULL), ptA, inv_rt.s1_trap_checks, inv_rt.s1_trap_mismatches);
                }
                era.push_bit(ptA); era.push_bit(ptB); era.push_bit(ptC);
                l1.drain_era(era);
            }

            // Track 71D1 Urgent Sanity Check: 1,017+ bit dense mixed-bit slot-1 fractions (`1,024b` & `2,048b`!)
            if (k == 16u || k == 64u) {
                ws->sample_bits[0] = mk_sub_pt(H6U128::zero(),             dense_1024);
                ws->sample_bits[1] = mk_sub_pt(H6U128::from_u64(7ULL),     dense_1024);
                ws->sample_bits[2] = mk_sub_pt(H6U128::from_u64(1017ULL),  pat16);
                ws->sample_bits[3] = mk_sub_pt(H6U128::from_u64(1017ULL),  dense_1024);
                ws->sample_bits[4] = mk_sub_pt(H6U128::from_u64(65535ULL), dense_1024);
                ws->sample_bits[5] = mk_sub_pt(j_last,                     dense_2048);
                for (uint32_t di = 0u; di < 6u; ++di) {
                    check_inv_rt(s1_root, s1_inv, H6U128::one(), ws->sample_bits[di], inv_rt.deep_1024b_checks, inv_rt.deep_1024b_mismatches);
                    era.push_bit(ws->sample_bits[di]);
                }
                l1.drain_era(era);
            }

            // Boundary / Bypass checks:
            // (a) Strictly below lower sub-band bound `j = 2^k` (works even at `2^{64}` via 128-bit FlatLen!) -> FIXED!
            uint32_t pt_below = mk_sub_pt(pieces, b_1000);
            H6U128 os{}; uint32_t ob = BIT_EMPTY;
            bool ok_b = h8_eval_slotband_gpu(l1, ws, s1_root, H6U128::one(), bits.retain(pt_below), os, ob, st, era, sc.eval_stk);
            if (!ok_b || os != H6U128::one() || !bits.bit_eq_sync(ob, pt_below, st)) oracle_ok = false;
            era.push_bit(ob); era.push_bit(pt_below);

            // (b) Slot 0 `(0, "1000")` -> FIXED in O(1)!
            bool ok_s0 = h8_eval_slotband_gpu(l1, ws, s1_root, H6U128::zero(), bits.retain(b_1000), os, ob, st, era, sc.eval_stk);
            if (!ok_s0 || !os.is_zero() || !bits.bit_eq_sync(ob, b_1000, st)) oracle_ok = false;
            era.push_bit(ob);

            // (c) Slot 2 `(2, "1000")` -> FIXED in O(1)!
            bool ok_s2b = h8_eval_slotband_gpu(l1, ws, s1_root, H6U128::from_u64(2ULL), bits.retain(b_1000), os, ob, st, era, sc.eval_stk);
            if (!ok_s2b || os != H6U128::from_u64(2ULL) || !bits.bit_eq_sync(ob, b_1000, st)) oracle_ok = false;
            era.push_bit(ob);
            l1.drain_era(era);
            s1_sym_all15_cyc += (static_cast<uint64_t>(clock64()) - t_sym0);
        }

        if (!oracle_ok || !flat_ok || !slot2_ok || !not_fge1) s1_all_ok = false;
        out_sum->s1_rows[r] = Slot1TrapRow{
            k, s1_gates, flat_ran, flat_checked,
            oracle_ok ? 1u : 0u, flat_ok ? 1u : 0u, slot2_ok ? 1u : 0u, not_fge1 ? 1u : 0u,
            pieces.lo, pieces.hi, ops_sample, h8_cyc_tot, fl_cyc_tot, h8_one_cyc, fl_one_cyc
        };
    }

    // -------------------------------------------------------------------------
    // N1b: SKI 4-Slot `[0, 4]` Disjoint-Slot Commutation & `O(1)` Dispatch
    //   All 4 slots `[0,1), [1,2), [2,3), [3,4)` carry 64-piece multi-slot traps
    //   (256 total pieces across `[0,4]`!) exercising Atomic, Conj, Comp, Lift, Shift!
    //   Symmetric cold-cache A/B split (even points time FWD cold, odd points time REV cold)
    //   while verifying 4-way exact parity `H8_fwd == H8_rev == Flat_fwd == Flat_rev` on ALL 32 pts!
    // -------------------------------------------------------------------------
    bool ski4_ok = true;
    {
        h8_ws_reset(ws);
        uint32_t g_s0  = h8_build_slot1_trap_slp(ws, 6u, slot0_hb, 0ULL);                               // [0, 1] (64 pcs)
        uint32_t g_s1  = h8_build_slot1_trap_slp(ws, 6u, slot0_hb, 1ULL);                               // [1, 2] (64 pcs)
        uint32_t g_s2  = h8_build_slot1_trap_slp(ws, 6u, slot0_hb, 2ULL);                               // [2, 3] (64 pcs, LiftSlot)
        uint32_t g_s3b = h8_build_slot1_trap_slp(ws, 6u, slot0_hb, 0ULL);
        uint32_t g_s3  = h8_mk_shift(ws, g_s3b, 3);                                                     // [3, 4] (64 pcs, ShiftSlot!)

        uint32_t g_fwd = h8_mk_comp(ws, h8_mk_comp(ws, g_s0, g_s1), h8_mk_comp(ws, g_s2, g_s3));
        uint32_t g_fwd_inv = h8_build_inv_slotband(ws, 0u, g_fwd, slot0_hb, slot0_hb_inv, bump_02, bump_02_inv, unit_bump0, unit_bump0_i);
        uint32_t g_rev = h8_mk_comp(ws, h8_mk_comp(ws, g_s3, g_s2), h8_mk_comp(ws, g_s1, g_s0));

        // Build exact flat `L1Rope` equivalents (`flat_fwd` and `flat_rev`, 256 total pieces!)
        uint32_t r_s0 = l1.retain_rope(ws->flat_c0[6]);
        uint32_t r_s1 = l1.retain_rope(ws->flat_s1[6]);
        uint32_t r_s2 = l1.mk_lift_move(l1.retain_rope(ws->flat_c0[6]), 2, st, era);
        uint32_t r_s3 = l1.mk_lift_move(l1.retain_rope(ws->flat_c0[6]), 3, st, era);
        uint32_t r_fwd = l1.mk_cat_raw_move(
            l1.mk_cat_raw_move(l1.retain_rope(r_s0), l1.retain_rope(r_s1), st, era),
            l1.mk_cat_raw_move(l1.retain_rope(r_s2), l1.retain_rope(r_s3), st, era),
            st, era
        );
        uint32_t r_rev = l1.mk_cat_raw_move(
            l1.mk_cat_raw_move(r_s3, r_s2, st, era),
            l1.mk_cat_raw_move(r_s1, r_s0, st, era),
            st, era
        );

        // 6 distinct interior probes across the 64 sub-bands (`j = 1, 9, 17, 33, 49, 63`) -> 100% cold in ZMemo!
        ws->sample_bits[0] = mk_sub_pt(H6U128::from_u64(1ULL),  b_1000);
        ws->sample_bits[1] = mk_sub_pt(H6U128::from_u64(9ULL),  b_1000);
        ws->sample_bits[2] = mk_sub_pt(H6U128::from_u64(17ULL), b_1000);
        ws->sample_bits[3] = mk_sub_pt(H6U128::from_u64(33ULL), b_1000);
        ws->sample_bits[4] = mk_sub_pt(H6U128::from_u64(49ULL), b_1000);
        ws->sample_bits[5] = mk_sub_pt(H6U128::from_u64(63ULL), b_1000);

        uint32_t pts_chk = 0u, comm_mm = 0u, flat_mm = 0u, max_leaves = 0u;
        uint64_t cyc_h8_f = 0ULL, cyc_h8_r = 0ULL, cyc_fl_f = 0ULL, cyc_fl_r = 0ULL;

        // 4 slots x 6 interior points (24) + 5 integer boundaries (x=1..5) + 3 high-ray points = 32 points!
        for (uint32_t idx = 0u; idx < 32u; ++idx) {
            int32_t  s_q = 0;
            uint32_t b_q = BIT_EMPTY;
            if (idx < 24u) {
                s_q = static_cast<int32_t>(idx / 6u);
                b_q = ws->sample_bits[idx % 6u];
            } else if (idx < 29u) {
                s_q = static_cast<int32_t>(idx - 24u); // x = 1, 2, 3, 4, 5
                b_q = BIT_EMPTY;
            } else {
                s_q = 4 + static_cast<int32_t>(idx - 29u);
                b_q = b_10;
            }
            pts_chk += 1u;

            H6U128 s_hf{}, s_hr{};
            uint32_t b_hf = BIT_EMPTY, b_hr = BIT_EMPTY;
            int32_t s_ff = -1, s_fr = -1;
            uint32_t b_ff = BIT_EMPTY, b_fr = BIT_EMPTY;
            bool okf = false, okr = false;

            if ((idx & 1u) == 0u) {
                // Even points: measure FWD cold (zero ZMemo bias!), then verify REV parity
                uint64_t lv0 = ws->h8_atomic_leaves;
                uint64_t t0 = static_cast<uint64_t>(clock64());
                okf = h8_eval_slotband_gpu(l1, ws, g_fwd, H6U128::from_u64(static_cast<uint64_t>(s_q)), bits.retain(b_q), s_hf, b_hf, st, era, sc.eval_stk);
                cyc_h8_f += static_cast<uint64_t>(clock64()) - t0;
                uint32_t lv_used = static_cast<uint32_t>(ws->h8_atomic_leaves - lv0);
                if (lv_used > max_leaves) max_leaves = lv_used;

                uint64_t t2 = static_cast<uint64_t>(clock64());
                l1.eval_point_sync(r_fwd, s_q, b_q, s_ff, b_ff, st, era, sc.eval_stk);
                cyc_fl_f += static_cast<uint64_t>(clock64()) - t2;

                okr = h8_eval_slotband_gpu(l1, ws, g_rev, H6U128::from_u64(static_cast<uint64_t>(s_q)), bits.retain(b_q), s_hr, b_hr, st, era, sc.eval_stk);
                l1.eval_point_sync(r_rev, s_q, b_q, s_fr, b_fr, st, era, sc.eval_stk);
            } else {
                // Odd points: measure REV cold (zero ZMemo bias!), then verify FWD parity
                uint64_t lv0 = ws->h8_atomic_leaves;
                uint64_t t1 = static_cast<uint64_t>(clock64());
                okr = h8_eval_slotband_gpu(l1, ws, g_rev, H6U128::from_u64(static_cast<uint64_t>(s_q)), bits.retain(b_q), s_hr, b_hr, st, era, sc.eval_stk);
                cyc_h8_r += static_cast<uint64_t>(clock64()) - t1;
                uint32_t lv_used = static_cast<uint32_t>(ws->h8_atomic_leaves - lv0);
                if (lv_used > max_leaves) max_leaves = lv_used;

                uint64_t t3 = static_cast<uint64_t>(clock64());
                l1.eval_point_sync(r_rev, s_q, b_q, s_fr, b_fr, st, era, sc.eval_stk);
                cyc_fl_r += static_cast<uint64_t>(clock64()) - t3;

                okf = h8_eval_slotband_gpu(l1, ws, g_fwd, H6U128::from_u64(static_cast<uint64_t>(s_q)), bits.retain(b_q), s_hf, b_hf, st, era, sc.eval_stk);
                l1.eval_point_sync(r_fwd, s_q, b_q, s_ff, b_ff, st, era, sc.eval_stk);
            }

            if (!okf || !okr || s_hf != s_hr || !bits.bit_eq_sync(b_hf, b_hr, st)) comm_mm += 1u;
            if (s_hf != H6U128::from_u64(static_cast<uint64_t>(s_ff)) || s_ff != s_fr ||
                !bits.bit_eq_sync(b_hf, b_ff, st) || !bits.bit_eq_sync(b_ff, b_fr, st)) flat_mm += 1u;

            era.push_bit(b_hf); era.push_bit(b_hr); era.push_bit(b_ff); era.push_bit(b_fr);
            l1.drain_era(era);
            // Exact SKI4 `[0,4]` bidirectional forward-inverse roundtrip!
            check_inv_rt(g_fwd, g_fwd_inv, H6U128::from_u64(static_cast<uint64_t>(s_q)), b_q,
                         inv_rt.ski4_checks, inv_rt.ski4_mismatches);
        }
        if (comm_mm != 0u || flat_mm != 0u || max_leaves > 1u || ws->h8_disjoint_skips == 0ULL) ski4_ok = false;

        out_sum->ski4 = Ski4SlotSummary{
            pts_chk, comm_mm, flat_mm, max_leaves, ws->h8_disjoint_skips,
            cyc_h8_f, cyc_h8_r, cyc_fl_f, cyc_fl_r, ski4_ok ? 1u : 0u, 0u
        };
        for (uint32_t i = 0u; i < 6u; ++i) era.push_bit(ws->sample_bits[i]);
        era.push_rope(r_fwd);
        era.push_rope(r_rev);
        l1.drain_era(era);
    }

    // -------------------------------------------------------------------------
    // N1c: Unbounded-Residual `ResidualBand(R_L, core, R_R)` Above Legacy `cost = 48` Cliff!
    //   Tests `nodeSize(R_L) = 65, 97, 129, 193, 257` (ALL > 48!) with seam-straddling `bump_02`
    //   residual chains around slot-1 `core = LiftSlot(1, C_4)`:
    //     1) Direct unbounded `ResidualBand` eval vs flat `L1Rope` (`0` mismatches!)
    //     2) Cancellation-fused `R_L ; core^2 ; R_R` vs un-fused `Comp(rb, rb)` AND flat `fl_rb2` (`~2x` speedup!)
    //     3) Unbounded `PowSlot(16, ResidualBand)` unwinding (`R_L ; core^16 ; R_R`) vs
    //        un-unwound `(R_L ; core ; R_R)^16` (`can_inv = 0`) AND flat `fl_p16` (`~15x` speedup!)
    // -------------------------------------------------------------------------
    bool res_all_ok = true;
    for (uint32_t r = 0u; r < N1_RESIDUAL_ROWS; ++r) {
        uint32_t m_leaves = D_H8_RES_LEAVES[r];
        uint32_t res_cost = 2u * m_leaves - 1u; // 65, 97, 129, 193, 257 > 48!

        h8_ws_reset(ws);
        uint32_t g_rL   = h8_build_balanced_chain(ws, bump_02,     H6U128::zero(), H6U128::from_u64(2ULL), m_leaves);
        uint32_t g_rR   = h8_build_balanced_chain(ws, bump_02_inv, H6U128::zero(), H6U128::from_u64(2ULL), m_leaves);
        uint32_t g_core = h8_build_slot1_trap_slp(ws, 4u, slot0_hb, 1ULL); // 16-piece slot-1 core!
        uint32_t g_rb          = h8_mk_residual(ws, g_rL, g_core, g_rR, 1u);
        uint32_t g_rb_inv      = h8_build_inv_slotband(ws, 0u, g_rb, slot0_hb, slot0_hb_inv, bump_02, bump_02_inv, unit_bump0, unit_bump0_i);
        uint32_t g_rb_noinv    = h8_mk_residual(ws, g_rL, g_core, g_rR, 0u);
        uint32_t g_rb_cancel   = h8_mk_residual(ws, g_rL, h8_mk_comp(ws, g_core, g_core), g_rR, 1u);
        uint32_t g_rb_unfused  = h8_mk_comp(ws, g_rb_noinv, g_rb_noinv);
        uint32_t g_rb_pow16    = h8_mk_pow(ws, g_rb,       H6U128::from_u64(16ULL));
        uint32_t g_rb_p16_inv  = h8_mk_pow(ws, g_rb_inv,   H6U128::from_u64(16ULL));
        uint32_t g_rb_p16_naiv = h8_mk_pow(ws, g_rb_noinv, H6U128::from_u64(16ULL));

        // Exact flat `L1Rope` references (`flat_rb = bump_02^m ; flat_s1[4] ; bump_02_inv^m`)!
        uint32_t fl_rL  = l1.mk_pow_raw_move(l1.retain_rope(bump_02),     static_cast<uint64_t>(m_leaves), st, era);
        uint32_t fl_rR  = l1.mk_pow_raw_move(l1.retain_rope(bump_02_inv), static_cast<uint64_t>(m_leaves), st, era);
        uint32_t fl_rb  = l1.mk_cat_raw_move(l1.mk_cat_raw_move(fl_rL, l1.retain_rope(ws->flat_s1[4]), st, era), fl_rR, st, era);
        uint32_t fl_rb2 = l1.mk_cat_raw_move(l1.retain_rope(fl_rb), l1.retain_rope(fl_rb), st, era);
        uint32_t fl_p16 = l1.mk_pow_raw_move(l1.retain_rope(fl_rb), 16ULL, st, era);

        // Probe at seam-crossing point `(0, "10") = 3/4` AND slot-1 `(1, "1000") = 25/16`!
        bool dir_ok = true, can_ok = true, p16_ok = true, fl_par_ok = true;
        uint64_t cyc_h8_can = 0ULL, cyc_unf_can = 0ULL, cyc_h8_p16 = 0ULL, cyc_naiv_p16 = 0ULL;

        for (uint32_t pt = 0u; pt < 2u; ++pt) {
            int32_t  s_q = (pt == 0u) ? 0 : 1;
            uint32_t b_q = (pt == 0u) ? b_10 : b_1000;

            // 1) Direct unbounded `ResidualBand` vs flat `L1Rope`
            H6U128 hs{}; uint32_t hb = BIT_EMPTY;
            int32_t fs = -1; uint32_t fb = BIT_EMPTY;
            bool ok1 = h8_eval_slotband_gpu(l1, ws, g_rb, H6U128::from_u64(static_cast<uint64_t>(s_q)), bits.retain(b_q), hs, hb, st, era, sc.eval_stk);
            l1.eval_point_sync(fl_rb, s_q, b_q, fs, fb, st, era, sc.eval_stk);
            if (!ok1 || hs != H6U128::from_u64(static_cast<uint64_t>(fs)) || !bits.bit_eq_sync(hb, fb, st)) { dir_ok = false; fl_par_ok = false; }
            era.push_bit(hb); era.push_bit(fb); l1.drain_era(era);

            // 2) Cancellation-fused `ResidualBand` (`R_R ; R_L == id`) vs un-fused `Comp(rb, rb)` + flat `fl_rb2`
            uint64_t t0 = static_cast<uint64_t>(clock64());
            bool ok2 = h8_eval_slotband_gpu(l1, ws, g_rb_cancel, H6U128::from_u64(static_cast<uint64_t>(s_q)), bits.retain(b_q), hs, hb, st, era, sc.eval_stk);
            cyc_h8_can += static_cast<uint64_t>(clock64()) - t0;

            H6U128 us{}; uint32_t ub = BIT_EMPTY;
            uint64_t t1 = static_cast<uint64_t>(clock64());
            bool oku = h8_eval_slotband_gpu(l1, ws, g_rb_unfused, H6U128::from_u64(static_cast<uint64_t>(s_q)), bits.retain(b_q), us, ub, st, era, sc.eval_stk);
            cyc_unf_can += static_cast<uint64_t>(clock64()) - t1;

            l1.eval_point_sync(fl_rb2, s_q, b_q, fs, fb, st, era, sc.eval_stk);
            if (!ok2 || !oku || hs != us || !bits.bit_eq_sync(hb, ub, st)) can_ok = false;
            if (hs != H6U128::from_u64(static_cast<uint64_t>(fs)) || !bits.bit_eq_sync(hb, fb, st)) { can_ok = false; fl_par_ok = false; }
            era.push_bit(hb); era.push_bit(ub); era.push_bit(fb); l1.drain_era(era);

            // 3) Unbounded `PowSlot(16, ResidualBand)` unwinding vs un-unwound `PowSlot(16)` + flat `fl_p16`!
            uint64_t unw0 = ws->h8_res_unwinds;
            uint64_t t2 = static_cast<uint64_t>(clock64());
            bool ok3 = h8_eval_slotband_gpu(l1, ws, g_rb_pow16, H6U128::from_u64(static_cast<uint64_t>(s_q)), bits.retain(b_q), hs, hb, st, era, sc.eval_stk);
            uint64_t dt_p16 = static_cast<uint64_t>(clock64()) - t2;

            l1.eval_point_sync(fl_p16, s_q, b_q, fs, fb, st, era, sc.eval_stk);
            if (!ok3 || (ws->h8_res_unwinds == unw0) ||
                hs != H6U128::from_u64(static_cast<uint64_t>(fs)) || !bits.bit_eq_sync(hb, fb, st)) { p16_ok = false; fl_par_ok = false; }

            // Measure live head-to-head `Pow16` unwound vs naive un-unwound (`can_inv = 0`) on `(1, "1000")`!
            if (pt == 1u) {
                cyc_h8_p16 = dt_p16;
                H6U128 ns{}; uint32_t nb = BIT_EMPTY;
                uint64_t t3 = static_cast<uint64_t>(clock64());
                bool okn = h8_eval_slotband_gpu(l1, ws, g_rb_p16_naiv, H6U128::from_u64(static_cast<uint64_t>(s_q)), bits.retain(b_q), ns, nb, st, era, sc.eval_stk);
                cyc_naiv_p16 = static_cast<uint64_t>(clock64()) - t3;
                if (!okn || ns != hs || !bits.bit_eq_sync(nb, hb, st)) p16_ok = false;
                era.push_bit(nb);
            }
            era.push_bit(hb); era.push_bit(fb); l1.drain_era(era);
            // Exact ResidualBand direct & Pow16 bidirectional forward-inverse roundtrip!
            check_inv_rt(g_rb,       g_rb_inv,     H6U128::from_u64(static_cast<uint64_t>(s_q)), b_q,
                         inv_rt.res_cliff_checks, inv_rt.res_cliff_mismatches);
            check_inv_rt(g_rb_pow16, g_rb_p16_inv, H6U128::from_u64(static_cast<uint64_t>(s_q)), b_q,
                         inv_rt.res_cliff_checks, inv_rt.res_cliff_mismatches);
        }

        if (ws->gates[g_rL].node_size != res_cost || !dir_ok || !can_ok || !p16_ok || !fl_par_ok) res_all_ok = false;
        out_sum->res_rows[r] = ResidualCliffRow{
            res_cost, (res_cost > 48u) ? 1u : 0u,
            dir_ok ? 1u : 0u, can_ok ? 1u : 0u, p16_ok ? 1u : 0u, fl_par_ok ? 1u : 0u,
            cyc_h8_can, cyc_unf_can, cyc_h8_p16, cyc_naiv_p16
        };
        era.push_rope(fl_p16); era.push_rope(fl_rb2); era.push_rope(fl_rb);
        l1.drain_era(era);
    }

    // -------------------------------------------------------------------------
    // N1d: `DualViewH8` (`P0_R1 || M0`) Lockstep Dovetail `<= 2*min(cost)` Unit Verifier
    //   Exact GPU mirror of `71B1` Section 3 (`theorem_dualViewH8_pn_exact_sound`):
    //   Alternates 1 op on `clampedView` (`P0_R1`) and 1 op on `rawView` (`M0`), returning the
    //   first deciding view's exact `PN` verdict in `<= 2 * min(cl_ops, raw_ops)`!
    // -------------------------------------------------------------------------
    bool dual_ok = true;
    {
        auto run_dovetail = [](uint32_t cl_cost, int8_t cl_dec, uint32_t raw_cost, int8_t raw_dec,
                               int8_t& out_dec, uint32_t& out_ops, uint32_t& out_winner) {
            uint32_t ops = 0u;
            uint32_t c_rem = cl_cost, r_rem = raw_cost;
            while (true) {
                ops += 1u;
                if (c_rem <= 1u) { out_dec = cl_dec; out_ops = ops; out_winner = 0u; return; }
                c_rem -= 1u;
                ops += 1u;
                if (r_rem <= 1u) { out_dec = raw_dec; out_ops = ops; out_winner = 1u; return; }
                r_rem -= 1u;
            }
        };
        uint32_t checked = 0u, mm = 0u, bviol = 0u;
        uint32_t c1_win_raw = 0u, ob_win_cl = 0u, c1_ops = 0u, ob_ops = 0u;

        // 1) Class I Asymmetric-Clamp Trap (`P0_R1 = 2^k + 4`, `M0 = 4`): `M0` wins in 8 ops (`== 2 * 4`)!
        for (uint32_t k = 2u; k <= 16u; k += 2u) {
            uint32_t cl_c = (1u << k) + 4u;
            uint32_t rw_c = 4u;
            int8_t dec = 0; uint32_t dops = 0u, win = 0u;
            run_dovetail(cl_c, 0, rw_c, 0, dec, dops, win);
            checked += 1u;
            uint32_t mn = (cl_c < rw_c) ? cl_c : rw_c;
            if (dec != 0 || win != 1u) mm += 1u;
            if (dops > 2u * mn) bviol += 1u;
            if (k == 16u) { c1_win_raw = (win == 1u) ? 1u : 0u; c1_ops = dops; }
        }
        // 2) OpenBox / CascUTLC (`P0_R1 = 4`, `M0 = 2^k`): `P0_R1` wins in 7 ops (`<= 2 * 4`)!
        for (uint32_t k = 2u; k <= 16u; k += 2u) {
            uint32_t cl_c = 4u;
            uint32_t rw_c = (1u << k);
            int8_t dec = 0; uint32_t dops = 0u, win = 0u;
            run_dovetail(cl_c, 1, rw_c, 1, dec, dops, win);
            checked += 1u;
            uint32_t mn = (cl_c < rw_c) ? cl_c : rw_c;
            if (dec != 1 || win != 0u) mm += 1u;
            if (dops > 2u * mn) bviol += 1u;
            if (k == 16u) { ob_win_cl = (win == 0u) ? 1u : 0u; ob_ops = dops; }
        }
        if (mm != 0u || bviol != 0u || c1_win_raw == 0u || ob_win_cl == 0u) dual_ok = false;
        out_sum->dual_unit = DualViewUnitSummary{
            checked, mm, bviol, c1_win_raw, ob_win_cl, c1_ops, ob_ops, dual_ok ? 1u : 0u
        };
    }

    // Complete Teardown & Exact Zero-Leak Verification!
    for (uint32_t i = 0u; i <= 8u; ++i) {
        era.push_rope(ws->flat_c0[i]);
        era.push_rope(ws->flat_s1[i]);
    }
    era.push_bit(dense_2048);
    era.push_bit(dense_1024);
    era.push_bit(pat16);
    era.push_bit(b_010);
    era.push_bit(b_110);
    era.push_bit(b_1000);
    era.push_bit(b_100);
    era.push_bit(b_10);
    era.push_bit(b_000);
    era.push_bit(b_00);
    era.push_rope(bump_02_inv);
    era.push_rope(bump_02);
    era.push_rope(slot0_hb_inv);
    era.push_rope(slot0_hb);
    era.push_rope(l_ub0);
    era.push_rope(unit_bump0_i);
    era.push_rope(unit_bump0);
    era.push_rope(l_X);
    era.push_rope(x0_sq);
    l1.drain_era(era);

    inv_rt.all_ok = (inv_rt.s1_trap_mismatches == 0u && inv_rt.deep_1024b_mismatches == 0u &&
                     inv_rt.ski4_mismatches == 0u && inv_rt.res_cliff_mismatches == 0u &&
                     inv_rt.s1_trap_checks > 0u && inv_rt.deep_1024b_checks > 0u) ? 1u : 0u;

    uint32_t lr = l1.rope_ctrl->live;
    uint32_t lb = bits.ctrl->live;
    uint32_t lg = bits.big_ctrl->live;
    bool all_ok = s1_all_ok && ski4_ok && res_all_ok && dual_ok && (inv_rt.all_ok == 1u) && (lr == 0u) && (lb == 0u) && (lg == 0u);

    out_sum->num_s1_rows         = N1_S1TRAP_ROWS;
    out_sum->s1_all_ok           = s1_all_ok ? 1u : 0u;
    out_sum->s1_sym_all15_cycles = s1_sym_all15_cyc;
    out_sum->total_n1_cycles     = static_cast<uint64_t>(clock64()) - t_n1_start;
    out_sum->num_res_rows        = N1_RESIDUAL_ROWS;
    out_sum->res_all_ok          = res_all_ok ? 1u : 0u;
    out_sum->inv_rt              = inv_rt;
    out_sum->live_ropes_after    = lr;
    out_sum->live_bits_after     = lb;
    out_sum->live_biglimbs_after = lg;
    out_sum->all_ok              = all_ok ? 1u : 0u;
}

// =============================================================================
// PR #10 Shadow-Audited Causal Birth-Slot Policy (`Pr10CausalPolicy`, `LOCAL: 0`)
//   CRITICAL SCIENTIFIC INTEGRITY RULE:
//     NEVER shortcuts, alters, or bypasses ANY production `PN` decision!
//     Strictly observes, classifies (`passive`/`no-pair`/`distinct`/`unresolved`),
//     audits every `PN` against exact GPU `BitSlp` oracle, and measures exact overhead!
// =============================================================================

struct Pr10CausalPolicy {
    static constexpr bool ENABLED = true;
    using State = CausalNodeState;

    CausalAuditWorkspace* ws;

    __device__ __forceinline__ uint64_t now_cyc() const {
        return static_cast<uint64_t>(clock64());
    }

    __device__ __forceinline__ uint32_t next_step_id() const {
        return ++ws->stats.causal_step_seq;
    }

    __device__ __forceinline__ void fetch_pair(
        uint32_t pos_id, uint32_t neg_id, CausalNodeState& a_cs, CausalNodeState& b_cs
    ) const {
        if (ws->stats.enable_mode == 0u) return;
        a_cs = (pos_id < CAUSAL_L0_CAP) ? ws->node_states[pos_id] : CausalNodeState{0u, 0u, 0u, 0u};
        b_cs = (neg_id < CAUSAL_L0_CAP) ? ws->node_states[neg_id] : CausalNodeState{0u, 0u, 0u, 0u};
    }

    __device__ IN4IN_NOINLINE void on_copy1(uint32_t dst, const CausalNodeState& src) const {
        if (ws->stats.enable_mode == 0u || dst >= CAUSAL_L0_CAP) return;
        uint64_t t0 = static_cast<uint64_t>(clock64());
        ws->node_states[dst] = src;
        ws->stats.total_track_cycles += (static_cast<uint64_t>(clock64()) - t0);
    }

    __device__ IN4IN_NOINLINE void on_copy2(uint32_t dst0, uint32_t dst1, const CausalNodeState& src) const {
        if (ws->stats.enable_mode == 0u) return;
        uint64_t t0 = static_cast<uint64_t>(clock64());
        if (dst0 < CAUSAL_L0_CAP) ws->node_states[dst0] = src;
        if (dst1 < CAUSAL_L0_CAP) ws->node_states[dst1] = src;
        ws->stats.total_track_cycles += (static_cast<uint64_t>(clock64()) - t0);
    }

    __device__ IN4IN_NOINLINE void on_ln(
        uint32_t f0, uint32_t f1, const CausalNodeState& q_cs, uint32_t step_id
    ) const {
        if (ws->stats.enable_mode == 0u) return;
        uint64_t t0 = static_cast<uint64_t>(clock64());
        CausalNodeState ns = q_cs;
        if (ns.birth_id == 0u) ns.birth_id = step_id;
        if (f0 < CAUSAL_L0_CAP) ws->node_states[f0] = ns;
        if (f1 < CAUSAL_L0_CAP) ws->node_states[f1] = ns;
        ws->stats.total_track_cycles += (static_cast<uint64_t>(clock64()) - t0);
    }

    __device__ IN4IN_NOINLINE CausalNodeState append_comm_rec(
        const CausalNodeState& self_cs, const CausalNodeState& other_cs,
        uint32_t step_id, uint32_t slot
    ) const {
        if (self_cs.birth_id == 0u || other_cs.birth_id == 0u) return self_cs;
        uint32_t idx = ws->stats.rec_pool_used + 1u;
        if (idx >= CAUSAL_REC_POOL_CAP) {
            ws->stats.rec_overflow = 1u;
            return self_cs;
        }
        ws->stats.rec_pool_used = idx;
        ws->rec_pool[idx] = CausalRecNode{self_cs.rec_head, step_id, other_cs.birth_id, slot};
        uint32_t nlen = self_cs.rec_len + 1u;
        if (nlen > ws->stats.max_rec_len) ws->stats.max_rec_len = nlen;
        return CausalNodeState{self_cs.birth_id, idx, nlen, 0u};
    }

    __device__ IN4IN_NOINLINE void on_comm(
        uint32_t c0, uint32_t c1, uint32_t f0, uint32_t f1,
        const CausalNodeState& a_cs, const CausalNodeState& b_cs, uint32_t step_id
    ) const {
        if (ws->stats.enable_mode == 0u) return;
        uint64_t t0 = static_cast<uint64_t>(clock64());
        CausalNodeState nc0 = append_comm_rec(b_cs, a_cs, step_id, 0u);
        CausalNodeState nc1 = append_comm_rec(b_cs, a_cs, step_id, 1u);
        CausalNodeState nf0 = append_comm_rec(a_cs, b_cs, step_id, 0u);
        CausalNodeState nf1 = append_comm_rec(a_cs, b_cs, step_id, 1u);
        if (c0 < CAUSAL_L0_CAP) ws->node_states[c0] = nc0;
        if (c1 < CAUSAL_L0_CAP) ws->node_states[c1] = nc1;
        if (f0 < CAUSAL_L0_CAP) ws->node_states[f0] = nf0;
        if (f1 < CAUSAL_L0_CAP) ws->node_states[f1] = nf1;
        ws->stats.total_track_cycles += (static_cast<uint64_t>(clock64()) - t0);
    }

    __device__ IN4IN_NOINLINE void save_wait(
        uint32_t wid, const CausalNodeState& a_cs, const CausalNodeState& b_cs,
        uint32_t step_id, uint32_t screen_tag, uint64_t t0, uint64_t rt0
    ) const {
        if (ws->stats.enable_mode == 0u) return;
        ws->wait_saved[wid & 255u] = CausalWaitSaved{a_cs, b_cs, step_id, screen_tag, t0, rt0};
    }

    __device__ IN4IN_NOINLINE void pop_wait(
        uint32_t wid, CausalNodeState& a_cs, CausalNodeState& b_cs,
        uint32_t& step_id, uint32_t& screen_tag, uint64_t& t0, uint64_t& rt0
    ) const {
        if (ws->stats.enable_mode == 0u) return;
        const CausalWaitSaved& s = ws->wait_saved[wid & 255u];
        a_cs = s.a_cs; b_cs = s.b_cs; step_id = s.step_id;
        screen_tag = s.screen_tag; t0 = s.t0; rt0 = s.rt0;
    }

    // Exact PR #10 `screen(p, q)` classification (strictly shadow -- NEVER alters `dup_dec`!)
    __device__ IN4IN_NOINLINE uint32_t shadow_screen_pn(
        const CausalNodeState& p, const CausalNodeState& q
    ) const {
        if (ws->stats.enable_mode == 0u) return CAUSAL_TAG_UNRESOLVED;
        uint64_t t0 = static_cast<uint64_t>(clock64());
        uint64_t ops = 1ULL;
        uint32_t tag = CAUSAL_TAG_NOPAIR;

        if (q.birth_id == 0u || p.birth_id == 0u) {
            tag = CAUSAL_TAG_PASSIVE;
        } else {
            ops += 1ULL;
            if (p.birth_id != q.birth_id) {
                tag = CAUSAL_TAG_DISTINCT;
            } else {
                uint32_t len_a = p.rec_len;
                uint32_t len_b = q.rec_len;
                if (len_a > CAUSAL_REC_BUF_CAP || len_b > CAUSAL_REC_BUF_CAP) {
                    ws->stats.rec_overflow = 1u;
                    tag = CAUSAL_TAG_UNRESOLVED;
                } else {
                    uint32_t cur = p.rec_head;
                    for (uint32_t i = len_a; i > 0u; --i) {
                        ws->rec_a[i - 1u] = ws->rec_pool[cur];
                        cur = ws->rec_pool[cur].parent;
                    }
                    cur = q.rec_head;
                    for (uint32_t i = len_b; i > 0u; --i) {
                        ws->rec_b[i - 1u] = ws->rec_pool[cur];
                        cur = ws->rec_pool[cur].parent;
                    }
                    uint32_t lim = (len_a < len_b) ? len_a : len_b;
                    uint32_t k = 0u;
                    while (k < lim &&
                           ws->rec_a[k].step_id     == ws->rec_b[k].step_id &&
                           ws->rec_a[k].other_birth == ws->rec_b[k].other_birth &&
                           ws->rec_a[k].slot        == ws->rec_b[k].slot) {
                        ++k;
                        ops += 1ULL;
                    }
                    ops += 1ULL;

                    uint32_t ep = ++ws->screen_epoch;
                    if (ep == 0u) {
                        for (uint32_t i = 0u; i < CAUSAL_SLOT_HASH_CAP; ++i) ws->slot_hash_ep[i] = 0u;
                        ep = ++ws->screen_epoch;
                    }
                    for (uint32_t i = k; i < len_a; ++i) {
                        uint64_t key = (static_cast<uint64_t>(ws->rec_a[i].other_birth) << 1) |
                                       static_cast<uint64_t>(ws->rec_a[i].slot & 1u);
                        uint32_t h = static_cast<uint32_t>(mix64(key)) & (CAUSAL_SLOT_HASH_CAP - 1u);
                        for (uint32_t pr = 0u; pr < CAUSAL_SLOT_HASH_CAP; ++pr) {
                            uint32_t idx = (h + pr) & (CAUSAL_SLOT_HASH_CAP - 1u);
                            if (ws->slot_hash_ep[idx] != ep) {
                                ws->slot_hash_ep[idx]  = ep;
                                ws->slot_hash_key[idx] = key;
                                break;
                            }
                            if (ws->slot_hash_key[idx] == key) break;
                        }
                        ops += 1ULL;
                    }
                    tag = CAUSAL_TAG_NOPAIR;
                    for (uint32_t i = k; i < len_b; ++i) {
                        ops += 1ULL;
                        uint64_t want = (static_cast<uint64_t>(ws->rec_b[i].other_birth) << 1) |
                                        static_cast<uint64_t>((1u - (ws->rec_b[i].slot & 1u)) & 1u);
                        uint32_t h = static_cast<uint32_t>(mix64(want)) & (CAUSAL_SLOT_HASH_CAP - 1u);
                        bool hit = false;
                        for (uint32_t pr = 0u; pr < CAUSAL_SLOT_HASH_CAP; ++pr) {
                            uint32_t idx = (h + pr) & (CAUSAL_SLOT_HASH_CAP - 1u);
                            if (ws->slot_hash_ep[idx] != ep) break;
                            if (ws->slot_hash_key[idx] == want) { hit = true; break; }
                        }
                        if (hit) {
                            tag = CAUSAL_TAG_UNRESOLVED;
                            break;
                        }
                    }
                }
            }
        }

        uint64_t dt = static_cast<uint64_t>(clock64()) - t0;
        ws->stats.total_screen_cycles += dt;
        ws->stats.total_screen_ops    += ops;
        ws->stats.class_sum_screen_ops[tag] += ops;
        if (ops > ws->stats.class_max_screen_ops[tag]) ws->stats.class_max_screen_ops[tag] = ops;
        return tag;
    }

    // Shadow-audit EVERY classified `PN` against the exact GPU `BitSlp` oracle (`enable_mode == 2`)!
    __device__ IN4IN_NOINLINE void on_pn_commit(
        const L1StoreView& l1, uint32_t a_traj, uint32_t w_ab, uint32_t b_traj,
        bool prod_is_ann, uint32_t tag, uint64_t t_prod0, uint64_t rt_ops0,
        const L1Stats& l1_st, FlatEraBuf& era, CatOp* cops, uint32_t* cvals, EvalFrame* estk
    ) const {
        if (ws->stats.enable_mode == 0u) return;
        uint64_t prod_cyc = static_cast<uint64_t>(clock64()) - t_prod0;
        uint64_t rt_ops   = l1_st.gramcut_ops - rt_ops0;

        ws->stats.pn_total += 1ULL;
        if (prod_is_ann) ws->stats.pn_ann_total  += 1ULL;
        else             ws->stats.pn_comm_total += 1ULL;

        ws->stats.class_count[tag]      += 1ULL;
        ws->stats.class_sum_rt_ops[tag] += rt_ops;
        ws->stats.total_prod_pn_cycles  += prod_cyc;
        if (rt_ops   > ws->stats.class_max_rt_ops[tag]) ws->stats.class_max_rt_ops[tag] = rt_ops;
        if (prod_cyc > ws->stats.class_max_rt_cyc[tag]) ws->stats.class_max_rt_cyc[tag] = prod_cyc;

        if (ws->stats.enable_mode < 2u || estk == nullptr) return;

        // Exact GPU `BitSlp` oracle: `eval_query_pair_post_stab_ord(a_traj ; w_ab, b_traj)` -> {-1, 0, +1}!
        L1Stats ost{};
        uint64_t to0 = static_cast<uint64_t>(clock64());
        uint32_t p_ja = l1.mk_cat_move(l1.retain_rope(a_traj), l1.retain_rope(w_ab), ost, era, cops, cvals);
        uint32_t pb   = l1.retain_rope(b_traj);
        int8_t exact_d = l1.eval_query_pair_post_stab_ord(p_ja, pb, ost, era, estk);
        uint64_t o_cyc = static_cast<uint64_t>(clock64()) - to0;
        uint64_t o_l1  = ost.l1_steps;

        ws->stats.total_oracle_cycles += o_cyc;
        if (o_l1  > ws->stats.class_max_oracle_l1[tag])  ws->stats.class_max_oracle_l1[tag]  = o_l1;
        if (o_cyc > ws->stats.class_max_oracle_cyc[tag]) ws->stats.class_max_oracle_cyc[tag] = o_cyc;

        if (exact_d == 0)      ws->stats.class_ann[tag]      += 1ULL;
        else if (exact_d > 0)  ws->stats.class_comm_pos[tag] += 1ULL;
        else                   ws->stats.class_comm_neg[tag] += 1ULL;

        // FNV-1a 64-bit hash over exact `d` stream
        ws->stats.pn_hash = (ws->stats.pn_hash ^ static_cast<uint64_t>(static_cast<int32_t>(exact_d) + 2)) * 0x100000001B3ULL;

        // Zero-tolerance soundness audit checks!
        if (prod_is_ann != (exact_d == 0)) ws->stats.prod_vs_oracle_mm += 1ULL;
        if (tag == CAUSAL_TAG_PASSIVE  && exact_d != 1)  ws->stats.false_passive  += 1ULL;
        if (tag == CAUSAL_TAG_NOPAIR   && exact_d != 0)  ws->stats.false_nopair   += 1ULL;
        if (tag == CAUSAL_TAG_DISTINCT && exact_d == 0)  ws->stats.false_distinct += 1ULL;
    }
};

// =============================================================================
// KERNEL N3: `k_in4in_causal_shadow_audit_gpu` (`<<<1, 1>>>`, `LOCAL: 0`)
//   Deterministic sequential FIFO execution of `L0NetView::step_pair<Pr10CausalPolicy>`
//   with exact PR #10 causal birth-slot tracking, shadow `screen(p, q)` classification,
//   exact GPU `BitSlp` oracle cross-checking, and exact `clock64()` overhead telemetry!
// =============================================================================

__global__ void k_in4in_causal_shadow_audit_gpu(
    L0NetView net,
    L1WorkerScratch* __restrict__ scratches,
    L1Stats* __restrict__ out_l1_stats,
    CausalAuditWorkspace* __restrict__ cws,
    uint64_t max_commits,
    uint32_t enable_mode
) {
    if (blockIdx.x != 0u || threadIdx.x != 0u) return;

    __shared__ RtDagView    s_gc_view;
    __shared__ RtDagCtrl    s_gc_ctrl;
    __shared__ RtFastStacks s_rt_fast;
    __shared__ WarpArena    s_warp_arena;

    uint64_t t_cyc0 = static_cast<uint64_t>(clock64());

    L1WorkerScratch& sc = scratches[0];
    net.l1.bits.r64_stk  = sc.r64_stk;
    net.l1.bits.lrun_stk = sc.lrun_stk;
    net.l1.bits.sh_stk   = sc.sh_stk;
    net.l1.bits.ver_stk  = sc.ver_stk;
    net.l1.bits.win_stk  = sc.win_stk;
    net.l1.bits.sib_stk  = sc.sib_stk;
    sc.lcp.in_use        = 0u;
    net.l1.lcp_scratch   = &sc.lcp;

    bool use_gc = (net.gc != nullptr) && ((net.ctrl->v04_flags & V05_FLAG_RANK_GRAMCUT) != 0u);
    RtDagCtrl* orig_gc_ctrl = nullptr;
    if (use_gc) {
        s_gc_view = *net.gc;
        orig_gc_ctrl = s_gc_view.ctrl;
        s_gc_ctrl = *orig_gc_ctrl;
        s_gc_view.ctrl = &s_gc_ctrl;
        s_gc_view.fast = &s_rt_fast;
        s_gc_view.seed_dag_intern_prefix();
        net.gc = &s_gc_view;
    } else {
        net.gc = nullptr;
    }
    s_warp_arena = WarpArena::empty();

    // Reset causal audit stats (node_states & slot_hash_ep zeroed via cudaMemset before launch!)
    cws->stats = CausalAuditStats{};
    cws->stats.enable_mode = enable_mode;
    cws->stats.pn_hash     = 0xCBF29CE484222325ULL;
    cws->screen_epoch      = 0u;

    Pr10CausalPolicy policy{cws};
    L1Stats l1_st{};
    FlatEraBuf era{sc.era_ring, ERA_RING_MASK, 0u, 0u};

    while (true) {
        uint32_t avail = net.ctrl->active_tail - net.ctrl->active_head;
        bool slab_low =
            (net.sb_ctrl->sb_live + 16u >= net.sb_ctrl->sb_cap) ||
            (net.ctrl->bk_live + 256u >= net.ctrl->bk_cap) ||
            (net.l1.rope_ctrl->live + 256u >= net.l1.rope_ctrl->cap) ||
            (net.l1.bits.ctrl->live + 256u >= net.l1.bits.ctrl->cap) ||
            (net.l1.ze_ctrl->live + 512u >= net.l1.ze_ctrl->cap) ||
            (avail + 256u >= net.ctrl->active_mask);
        if (slab_low) {
            net.ctrl->error_code = 0xDEAD0002u;
            net.ctrl->halted = 0u;
            break;
        }
        if ((avail == 0u && net.ctrl->in_flight == 0u) ||
            net.ctrl->u_commits >= max_commits ||
            net.ctrl->error_code != 0u) {
            net.ctrl->halted = (avail == 0u && net.ctrl->in_flight == 0u && net.ctrl->error_code == 0u) ? 1u : 0u;
            break;
        }
        if (avail > 0u) {
            ActivePair pr = net.active_ring[(net.ctrl->active_head++) & net.ctrl->active_mask];
            if (net.l0_slots[pr.pos_id].is_live() && net.l0_slots[pr.neg_id].is_live()) {
                net.step_pair<Pr10CausalPolicy>(
                    s_warp_arena, pr.pos_id, pr.neg_id, 0u,
                    l1_st, era, sc.cat_ops, sc.cat_vals, sc.eval_stk, &policy
                );
            }
            if (era.len() >= 1024u) net.l1.drain_era(era);
        }
        while (net.ctrl->in_flight > 0u) {
            IOMsg req{};
            if (net.ring_try_pop_single(net.req_cells, net.req_rc, req)) {
                bool ans = false;
                if (req.op_flags == IO_OP_BETA_REQ) {
                    ans = net.l1.eval_query_beta(req.arg0_rope, l1_st, era, sc.eval_stk);
                } else if (req.op_flags == IO_OP_PAIR_REQ) {
                    ans = net.l1.eval_query_pair_post_stab(req.arg0_rope, req.arg1_rope, l1_st, era, sc.eval_stk);
                }
                IOMsg ack{ans ? IO_OP_ACK_TRUE : IO_OP_ACK_FALSE, req.wait_slot, 0u, 0u, req.epoch_seq, 0u, 0u, 0u};
                net.ring_push_single(net.ack_cells, net.ack_rc, ack);
            }
            IOMsg ack{};
            while (net.ring_try_pop_single(net.ack_cells, net.ack_rc, ack)) {
                net.ctrl->in_flight -= 1u;
                net.step_wait_wake<Pr10CausalPolicy>(
                    s_warp_arena, ack.wait_slot, ack.op_flags == IO_OP_ACK_TRUE,
                    l1_st, era, sc.cat_ops, sc.cat_vals, sc.eval_stk, &policy
                );
                if (era.len() >= 1024u) net.l1.drain_era(era);
            }
        }
    }

    net.l1.drain_era(era);
    sb_retire_arena_cta(s_warp_arena, net.sb_meta, net.sb_ctrl);
    uint64_t total_cyc = static_cast<uint64_t>(clock64()) - t_cyc0;
    net.ctrl->gpu_cycles = total_cyc;
    cws->stats.total_kernel_cycles = total_cyc;
    if (use_gc) *orig_gc_ctrl = s_gc_ctrl;
    out_l1_stats[0] = l1_st;
}

#endif // __CUDACC__

} // namespace in4in
