// =============================================================================
// Candidate 101 (`s8s10-cdd101`) -- Sprint 70 Track 70J1 (`in4in_cuda_v16`)
// `in4in_highway6_device.cuh`: On-GPU Highway #6 Multi-Band `BandSLP` Engine,
//                              `69G3` `DetLC` `FixedGermJump` Power-65K Verifier,
//                              & `70B1` `O(1)` High-Ray + `d_max = 1` `Psi`-Coboundary
//                              Verification Kernels (`LOCAL: 0`, `+0 B` ABI PODs!)
//
// Two dedicated RTX 4080 (`sm_89`) verification & benchmarking kernels:
//   1. `k_test_highray_and_depth1_gpu` (Group M2):
//      - Part 2A: `70B1` `O(1)` Potential-Band High-Ray Wire Oracle (`try_highray_o1_pt`)
//                 24 multi-depth wires x 4 boundary/high-ray points (`96` checks, exact parity
//                 vs `eval_bbox_stackless`, GPU cycle speedup, `0` leaks)
//      - Part 2B: `70B1` `d_max = 1` Complete `Psi`-Coboundary (`psi[0..7]` via proved
//                 `psi(n+1) = psi(n) ; x_0 ; lift(psi(n)^{-1}, 1)`), verifying the exact
//                 `8 x 8` `O(1)` `sign(b - a)` `PN` sign-collapse matrix + `bfBridge` & `lnWeight`
//                 algebraic closure identities against `eval_query_pair_post_stab_ord` (`0` leaks!)
//   2. `k_test_highway6_bandslp_gpu` (Group M3):
//      - Part 3A: `69G3` `DetLC` Contracting/Expanding Cell & Negative-Ray/Zero-Ray
//                 `FixedGermJump` suite (`rem = 65,536` & `rem = 2^{30}`), measuring exact
//                 GPU cycle speedup vs naive `O(rem)` loop (`0` mismatches, `0` leaks)
//      - Part 3B: Highway #6 `BandSLP` `OpenBoxLiftTower(k)` multi-band lift-grammar solver
//                 using exact 128-bit `FlatLen` coordinates for `k = 1..64` (up to `2^{64}` lifted
//                 non-unit `R > 1` bands, `¬ FixesGeOne`!), verifying closed-form oracle
//                 `(3 + 2*2^k, 1^{2^k} ++ "0")`, `3` `O(k)` single-query checks per level
//                 (mid-band / low / high-ray), AND bit-exact parity + exponential cycle speedup
//                 vs flat `L1Rope` `eval_point_sync` (`v15`) for `k = 1..8` (`0` leaks!)
//
// ZERO recursion, ZERO stack arrays (`LOCAL: 0` guaranteed!), ZERO leaks!
// =============================================================================
#pragma once

#include "in4in_l0_kernel.cuh"

namespace in4in {

// =============================================================================
// Group M2 Telemetry Structs (`70B1` High-Ray Oracle + `d_max = 1` `Psi`-Coboundary)
// =============================================================================

static constexpr uint32_t M2_HR_NUM_WIRES = 24u;
static constexpr uint32_t M2_PSI_N        = 8u;

struct HighRayTestRow {
    uint32_t wire_idx;
    int32_t  r_ub;
    int32_t  delta;
    uint32_t depth;
    uint32_t o1_hits;
    uint32_t mismatches;
    uint64_t o1_cycles;
    uint64_t full_cycles;
};

struct HighRayDepth1Summary {
    uint32_t wires_checked;
    uint32_t pts_checked;
    uint32_t o1_hits;
    uint32_t hr_mismatches;
    uint64_t tot_o1_cycles;
    uint64_t tot_full_cycles;
    HighRayTestRow rows[M2_HR_NUM_WIRES];

    uint32_t psi_matrix_checked;
    uint32_t psi_matrix_mismatches;
    uint32_t psi_bf_closure_checked;
    uint32_t psi_bf_closure_mismatches;
    uint32_t psi_ln_closure_checked;
    uint32_t psi_ln_closure_mismatches;
    uint64_t psi_o1_cycles;
    uint64_t psi_l1_cycles;

    uint32_t live_ropes_after;
    uint32_t live_bits_after;
    uint32_t live_biglimbs_after;
    uint32_t all_ok;
};

// =============================================================================
// Group M3 Structs (`69G3` `FixedGermJump` + Highway #6 `BandSLP` `OpenBoxLiftTower`)
// =============================================================================

static constexpr uint32_t H6_MAX_GATES   = 256u;
static constexpr uint32_t H6_TRAV_CAP    = 256u;
static constexpr uint32_t H6_STK_CAP     = 192u;
static constexpr uint32_t M3_FGJ_ROWS    = 5u;
static constexpr uint32_t M3_H6_ROWS     = 15u;

static constexpr uint32_t H6_GATE_BASE   = 0u; // primitive R-band gate (openBoxGate: (2, 4])
static constexpr uint32_t H6_GATE_LIFT   = 1u; // iterLift(shift, child)
static constexpr uint32_t H6_GATE_COMP   = 2u; // disjointBandComp(ch0, ch1)

// Compact 16-byte register-resident 128-bit unsigned integer (`LOCAL: 0` guaranteed; covers `2^{64}`+ bands!)
struct H6U128 {
    uint64_t lo;
    uint64_t hi;

    __host__ __device__ __forceinline__ static H6U128 zero() { return H6U128{0ULL, 0ULL}; }
    __host__ __device__ __forceinline__ static H6U128 one()  { return H6U128{1ULL, 0ULL}; }
    __host__ __device__ __forceinline__ static H6U128 from_u64(uint64_t v) { return H6U128{v, 0ULL}; }
    __host__ __device__ __forceinline__ static H6U128 pow2(uint32_t k) {
        if (k < 64u) return H6U128{1ULL << k, 0ULL};
        return H6U128{0ULL, 1ULL << (k - 64u)};
    }
    __host__ __device__ __forceinline__ bool is_zero() const { return lo == 0ULL && hi == 0ULL; }
    __host__ __device__ __forceinline__ bool operator==(const H6U128& o) const { return lo == o.lo && hi == o.hi; }
    __host__ __device__ __forceinline__ bool operator!=(const H6U128& o) const { return !(*this == o); }
    __host__ __device__ __forceinline__ bool operator<(const H6U128& o) const {
        return (hi != o.hi) ? (hi < o.hi) : (lo < o.lo);
    }
    __host__ __device__ __forceinline__ bool operator<=(const H6U128& o) const { return !(o < *this); }
    __host__ __device__ __forceinline__ bool operator>(const H6U128& o) const { return o < *this; }
    __host__ __device__ __forceinline__ bool operator>=(const H6U128& o) const { return !(*this < o); }
    __host__ __device__ __forceinline__ H6U128 add(const H6U128& o) const {
        uint64_t nlo = lo + o.lo;
        uint64_t c   = (nlo < lo) ? 1ULL : 0ULL;
        return H6U128{nlo, hi + o.hi + c};
    }
    __host__ __device__ __forceinline__ H6U128 sub(const H6U128& o) const {
        uint64_t b = (lo < o.lo) ? 1ULL : 0ULL;
        return H6U128{lo - o.lo, hi - o.hi - b};
    }
    __host__ __device__ __forceinline__ FlatLen to_flatlen() const {
        FlatLen r{};
        if (hi != 0ULL) {
            r.len = 2u;
            r.limbs[0] = lo;
            r.limbs[1] = hi;
        } else if (lo != 0ULL) {
            r.len = 1u;
            r.limbs[0] = lo;
        } else {
            r.len = 0u;
        }
        return r;
    }
};

struct BandSlpGate {
    uint32_t kind;
    uint32_t ch0;
    uint32_t ch1;
    uint32_t rope_id;     // valid for H6_GATE_BASE
    uint32_t height;
    uint32_t is_disjoint;
    H6U128   shift;       // valid for H6_GATE_LIFT
    H6U128   s_lo;        // active band lower integer boundary (inclusive-open `(s_lo, s_hi]`)
    H6U128   s_hi;        // active band upper integer boundary (`R`)
    H6U128   band_cnt;    // number of lifted primitive bands (`2^i`)
};

struct H6TravEntry {
    uint32_t occupied;
    uint32_t gate_id;
    uint32_t rel_slot;    // relative slot offset inside gate's active range (`s - s_lo`)
    uint32_t step_stride; // orbit stride (`2`)
    H6U128   steps_done;  // total steps traversed through this nonterminal (`2^i`)
    H6U128   slot_delta;  // total slot advance (`2 * 2^i`)
    uint32_t push_bit;    // exact `BitSlp` prefix pushed (`1^{2^i}`), retained +1 RC
};

struct H6TravFrame {
    uint32_t gate_id;
    uint32_t phase;       // 0=enter, 1=after_ch0, 2=after_ch1
    uint32_t rel_slot;
    uint32_t _pad;
    H6U128   base_off;
    H6U128   rem_steps;
    H6U128   acc_steps;
    H6U128   acc_delta;
    uint32_t acc_push;
    uint32_t _pad2;
};

struct BandSlpWorkspace {
    uint32_t     num_gates;
    uint32_t     _pad0;
    uint64_t     h6_ops;
    uint64_t     h6_route_hits;
    uint64_t     h6_bypass_hits;
    uint64_t     h6_trav_hits;
    H6U128       h6_steps_skipped;

    BandSlpGate  gates[H6_MAX_GATES];
    H6TravEntry  trav_memo[H6_TRAV_CAP];
    H6TravFrame  trav_stk[H6_STK_CAP];

    // Harness rope buffers (in VRAM -> strictly `LOCAL: 0`!)
    uint32_t     hr_wires[M2_HR_NUM_WIRES];
    int32_t      hr_r_ub[M2_HR_NUM_WIRES];
    int32_t      hr_delta[M2_HR_NUM_WIRES];
    uint32_t     psi_ropes[M2_PSI_N];
    uint32_t     psi_inv_ropes[M2_PSI_N];
    uint32_t     flat_c[16];
};

struct FixedGermRow {
    uint32_t kind;        // 0=ContractCell_65K, 1=ContractCell_1G, 2=ExpandCell_65K, 3=NegRay_65K, 4=ZeroRay_65K
    uint32_t naive_ran;
    uint32_t oracle_ok;
    uint32_t naive_match;
    uint64_t rem;
    uint64_t jumps;
    uint64_t steps_skipped;
    uint64_t fgj_cycles;
    uint64_t naive_cycles;
};

struct BandSlpRow {
    uint32_t k;
    uint32_t gates;
    uint32_t flat_ran;
    uint32_t oracle_ok;
    uint32_t flat_match;
    uint32_t single_query_ok;
    uint64_t bands_lo;
    uint64_t bands_hi;
    uint64_t h6_ops;
    uint64_t h6_trav_hits;
    uint64_t h6_steps_skipped_lo;
    uint64_t h6_steps_skipped_hi;
    uint64_t h6_cycles;
    uint64_t flat_l1_steps;
    uint64_t flat_cycles;
};

struct H6BandSlpSummary {
    FixedGermRow fgj_rows[M3_FGJ_ROWS];
    uint32_t     fgj_all_ok;
    uint32_t     num_h6_rows;
    BandSlpRow   h6_rows[M3_H6_ROWS];
    uint32_t     h6_all_ok;
    uint32_t     live_ropes_after;
    uint32_t     live_bits_after;
    uint32_t     live_biglimbs_after;
    uint32_t     all_ok;
    uint32_t     _pad;
};

#ifdef __CUDACC__

// =============================================================================
// Highway #6 `BandSLP` Device Helpers (All `IN4IN_NOINLINE`, VRAM-Backed, `LOCAL: 0`)
// =============================================================================

__device__ static IN4IN_NOINLINE void h6_ws_reset(
    BandSlpWorkspace* ws, L1StoreView& l1, FlatEraBuf& era, bool release_bits
) {
    if (release_bits) {
        for (uint32_t i = 0u; i < H6_TRAV_CAP; ++i) {
            if (ws->trav_memo[i].occupied != 0u) {
                era.push_bit(ws->trav_memo[i].push_bit);
                ws->trav_memo[i].occupied = 0u;
                ws->trav_memo[i].push_bit = BIT_EMPTY;
                if (era.len() >= 1024u) l1.drain_era(era);
            }
        }
        l1.drain_era(era);
    } else {
        for (uint32_t i = 0u; i < H6_TRAV_CAP; ++i) {
            ws->trav_memo[i].occupied = 0u;
            ws->trav_memo[i].push_bit = BIT_EMPTY;
        }
    }
    ws->num_gates        = 0u;
    ws->h6_ops           = 0ULL;
    ws->h6_route_hits    = 0ULL;
    ws->h6_bypass_hits   = 0ULL;
    ws->h6_trav_hits     = 0ULL;
    ws->h6_steps_skipped = H6U128::zero();
}

// Build `openBoxLiftTowerSLP(k)` (`2*k + 1` gates, `2^k` lifted non-unit `R > 1` bands on `(2, 2 + 2*2^k]`):
//   Gate 0:        base `openBoxGate` (`(2, 4]`, `band_cnt = 1`)
//   Gate 2*i + 1:  `iterLift(2 * 2^i, Gate 2*i)` (`(2 + 2*2^i, 2 + 2*2^{i+1}]`)
//   Gate 2*i + 2:  `disjBandComp(Gate 2*i, Gate 2*i + 1)` (`(2, 2 + 2*2^{i+1}]`)
__device__ static IN4IN_NOINLINE uint32_t h6_build_openbox_lift_tower_slp(
    BandSlpWorkspace* ws, uint32_t k, uint32_t openbox_gate_rope
) {
    ws->num_gates = 0u;
    ws->gates[0] = BandSlpGate{
        H6_GATE_BASE, 0u, 0u, openbox_gate_rope, 0u, 1u,
        H6U128::zero(), H6U128::from_u64(2ULL), H6U128::from_u64(4ULL), H6U128::one()
    };
    ws->num_gates = 1u;
    for (uint32_t i = 0u; i < k; ++i) {
        uint32_t prev_id = 2u * i;
        H6U128 pow2_i    = H6U128::pow2(i);
        H6U128 sh_i      = pow2_i.add(pow2_i); // 2 * 2^i
        H6U128 pow2_ip1  = sh_i;               // 2^{i+1}
        const BandSlpGate& prev = ws->gates[prev_id];

        uint32_t lift_id = ws->num_gates++;
        ws->gates[lift_id] = BandSlpGate{
            H6_GATE_LIFT, prev_id, 0u, ROPE_ID, prev.height + 1u, 1u,
            sh_i, prev.s_lo.add(sh_i), prev.s_hi.add(sh_i), prev.band_cnt
        };

        uint32_t comp_id = ws->num_gates++;
        ws->gates[comp_id] = BandSlpGate{
            H6_GATE_COMP, prev_id, lift_id, ROPE_ID, prev.height + 2u, 1u,
            H6U128::zero(), prev.s_lo, ws->gates[lift_id].s_hi, pow2_ip1
        };
    }
    return 2u * k; // top gate ID
}

// Single-query `O(k)` stackless multi-band router (`evalBandSLP` on 128-bit `H6U128` slot coordinates!).
// Consumes `b_in` (+1 RC), outputs `(out_s, out_bit)` (+1 RC).
__device__ static IN4IN_NOINLINE void h6_eval_bandslp_single_query(
    L1StoreView& l1, BandSlpWorkspace* ws, uint32_t root_gate,
    H6U128 s_in, uint32_t b_in,
    H6U128& out_s, uint32_t& out_bit,
    L1Stats& st, FlatEraBuf& era, EvalFrame* estk
) {
    uint32_t cur_g = root_gate;
    H6U128   rel_s = s_in;
    H6U128   acc_shift = H6U128::zero();

    while (true) {
        ws->h6_ops += 1ULL;
        const BandSlpGate& g = ws->gates[cur_g];
        bool in_band = (rel_s >= g.s_lo) && (rel_s < g.s_hi) &&
                       !(b_in == BIT_EMPTY && rel_s.add(H6U128::one()) == g.s_hi);
        if (!in_band) {
            ws->h6_bypass_hits += 1ULL;
            out_s   = s_in;
            out_bit = b_in;
            return;
        }
        if (g.kind == H6_GATE_BASE) {
            ws->h6_route_hits += 1ULL;
            int32_t local_s = static_cast<int32_t>(rel_s.lo);
            int32_t res_s   = 0;
            uint32_t res_b  = BIT_EMPTY;
            l1.eval_point_sync(g.rope_id, local_s, b_in, res_s, res_b, st, era, estk);
            era.push_bit(b_in);
            l1.drain_era(era);
            out_s   = acc_shift.add(H6U128::from_u64(static_cast<uint64_t>(res_s)));
            out_bit = res_b;
            return;
        }
        if (g.kind == H6_GATE_LIFT) {
            ws->h6_route_hits += 1ULL;
            acc_shift = acc_shift.add(g.shift);
            rel_s     = rel_s.sub(g.shift);
            cur_g     = g.ch0;
            continue;
        }
        ws->h6_route_hits += 1ULL;
        const BandSlpGate& c0 = ws->gates[g.ch0];
        if (rel_s < c0.s_hi) {
            cur_g = g.ch0;
        } else {
            cur_g = g.ch1;
        }
    }
}

// Highway #6 `BandSLP` Hierarchical DAG-Memoized Orbit Automaton (`LOCAL: 0`, strict `O(k)` ops!):
// Evaluates `(C_k ; x_0^2)^{T}` on `(s_start, b_in)` for ANY `T <= 2^{64}` (`H6U128` 128-bit)!
// Consumes `b_in` (+1 RC), outputs `(out_s, out_bit)` (+1 RC).
__device__ static IN4IN_NOINLINE bool h6_eval_bandslp_orbit_gpu(
    L1StoreView& l1, BandSlpWorkspace* ws, uint32_t root_gate,
    H6U128 total_steps, H6U128 s_start, uint32_t b_in,
    H6U128& out_s, uint32_t& out_bit,
    L1Stats& st, FlatEraBuf& era, EvalFrame* estk
) {
    BitSlabView& bits = l1.bits;
    uint32_t sp = 0u;
    const BandSlpGate& rg = ws->gates[root_gate];
    if (s_start < rg.s_lo || s_start >= rg.s_hi) {
        out_s   = s_start.add(total_steps.add(total_steps));
        out_bit = b_in;
        return true;
    }
    uint32_t init_rel = static_cast<uint32_t>(s_start.sub(rg.s_lo).lo);
    ws->trav_stk[sp++] = H6TravFrame{
        root_gate, 0u, init_rel, 0u,
        H6U128::zero(), total_steps, H6U128::zero(), H6U128::zero(), BIT_EMPTY, 0u
    };

    H6U128   ret_steps = H6U128::zero();
    H6U128   ret_delta = H6U128::zero();
    uint32_t ret_push  = BIT_EMPTY;

    while (sp > 0u) {
        H6TravFrame fr = ws->trav_stk[--sp];
        const BandSlpGate& g = ws->gates[fr.gate_id];

        if (fr.phase == 0u) {
            ws->h6_ops += 1ULL;
            if (fr.rem_steps.is_zero()) {
                ret_steps = H6U128::zero();
                ret_delta = H6U128::zero();
                ret_push  = BIT_EMPTY;
                continue;
            }
            if (fr.gate_id < H6_TRAV_CAP) {
                const H6TravEntry& me = ws->trav_memo[fr.gate_id];
                if (me.occupied != 0u && me.rel_slot == fr.rel_slot && me.steps_done <= fr.rem_steps) {
                    ws->h6_trav_hits += 1ULL;
                    if (me.steps_done > H6U128::one()) {
                        ws->h6_steps_skipped = ws->h6_steps_skipped.add(me.steps_done.sub(H6U128::one()));
                    }
                    ret_steps = me.steps_done;
                    ret_delta = me.slot_delta;
                    ret_push  = bits.retain(me.push_bit);
                    continue;
                }
            }
            if (g.kind == H6_GATE_BASE) {
                int32_t probe_s = static_cast<int32_t>(g.s_lo.lo + static_cast<uint64_t>(fr.rel_slot));
                BBoxRes pr = l1.eval_bbox_stackless(g.rope_id, false, probe_s, bits.retain(b_in), st, era, estk);
                uint32_t delta_push = BIT_EMPTY;
                bool germ_ok = false;
                if (pr.s_out == probe_s) {
                    FlatLen pop_l  = bits.length(pr.pop);
                    FlatLen push_l = bits.length(pr.push);
                    if (pop_l.is_zero()) {
                        delta_push = bits.retain(pr.push);
                        germ_ok = true;
                    } else if (pop_l <= push_l && bits.bit_is_prefix_sync(pr.pop, pr.push, st)) {
                        delta_push = bits.bit_drop_move(bits.retain(pr.push), pop_l, st, era);
                        germ_ok = true;
                    }
                }
                era.push_bit(pr.push);
                era.push_bit(pr.pop);
                era.push_bit(pr.rem);
                l1.drain_era(era);
                if (!germ_ok) {
                    era.push_bit(delta_push);
                    era.push_bit(b_in);
                    l1.drain_era(era);
                    return false;
                }
                ret_steps = H6U128::one();
                ret_delta = H6U128::from_u64(2ULL);
                ret_push  = delta_push;
                if (fr.gate_id < H6_TRAV_CAP && ws->trav_memo[fr.gate_id].occupied == 0u) {
                    ws->trav_memo[fr.gate_id] = H6TravEntry{
                        1u, fr.gate_id, fr.rel_slot, 2u,
                        ret_steps, ret_delta, bits.retain(ret_push)
                    };
                }
                continue;
            }
            if (g.kind == H6_GATE_LIFT) {
                if (sp + 2u >= H6_STK_CAP) { era.push_bit(b_in); l1.drain_era(era); return false; }
                ws->trav_stk[sp++] = H6TravFrame{
                    fr.gate_id, 2u, fr.rel_slot, 0u,
                    fr.base_off, fr.rem_steps, H6U128::zero(), H6U128::zero(), BIT_EMPTY, 0u
                };
                ws->trav_stk[sp++] = H6TravFrame{
                    g.ch0, 0u, fr.rel_slot, 0u,
                    fr.base_off, fr.rem_steps, H6U128::zero(), H6U128::zero(), BIT_EMPTY, 0u
                };
                continue;
            }
            if (sp + 2u >= H6_STK_CAP) { era.push_bit(b_in); l1.drain_era(era); return false; }
            ws->trav_stk[sp++] = H6TravFrame{
                fr.gate_id, 1u, fr.rel_slot, 0u,
                fr.base_off, fr.rem_steps, H6U128::zero(), H6U128::zero(), BIT_EMPTY, 0u
            };
            ws->trav_stk[sp++] = H6TravFrame{
                g.ch0, 0u, fr.rel_slot, 0u,
                fr.base_off, fr.rem_steps, H6U128::zero(), H6U128::zero(), BIT_EMPTY, 0u
            };
            continue;
        }

        if (fr.phase == 1u) {
            H6U128 rem2 = fr.rem_steps.sub(ret_steps);
            if (rem2.is_zero()) {
                continue;
            }
            if (sp + 2u >= H6_STK_CAP) { era.push_bit(ret_push); era.push_bit(b_in); l1.drain_era(era); return false; }
            ws->trav_stk[sp++] = H6TravFrame{
                fr.gate_id, 2u, fr.rel_slot, 0u,
                fr.base_off, fr.rem_steps, ret_steps, ret_delta, ret_push, 0u
            };
            ws->trav_stk[sp++] = H6TravFrame{
                g.ch1, 0u, fr.rel_slot, 0u,
                fr.base_off.add(ret_delta), rem2, H6U128::zero(), H6U128::zero(), BIT_EMPTY, 0u
            };
            continue;
        }

        H6U128   tot_steps = fr.acc_steps.add(ret_steps);
        H6U128   tot_delta = fr.acc_delta.add(ret_delta);
        uint32_t tot_push  = BIT_EMPTY;
        if (fr.acc_push == BIT_EMPTY) {
            tot_push = ret_push;
        } else if (ret_push == BIT_EMPTY) {
            tot_push = fr.acc_push;
        } else {
            tot_push = bits.bit_cat_move(ret_push, fr.acc_push, st, era);
        }
        ret_steps = tot_steps;
        ret_delta = tot_delta;
        ret_push  = tot_push;

        if (fr.gate_id < H6_TRAV_CAP && ws->trav_memo[fr.gate_id].occupied == 0u &&
            tot_steps == g.band_cnt) {
            ws->trav_memo[fr.gate_id] = H6TravEntry{
                1u, fr.gate_id, fr.rel_slot, 2u,
                tot_steps, tot_delta, bits.retain(tot_push)
            };
        }
    }

    // Apply accumulated prefix push onto `b_in` and strip trailing 1s if any!
    uint32_t final_b = (ret_push == BIT_EMPTY) ? b_in : bits.bit_cat_move(ret_push, b_in, st, era);
    out_bit = bits.bit_strip_ones_move(final_b, st, era);
    out_s   = s_start.add(ret_delta);
    l1.drain_era(era);
    return (ret_steps == total_steps);
}

// =============================================================================
// KERNEL 1 (Group M2): `70B1` `O(1)` High-Ray Wire Oracle + `d_max = 1` `Psi`-Coboundary
// =============================================================================

__global__ void k_test_highray_and_depth1_gpu(
    L0NetView net,
    L1WorkerScratch* __restrict__ scratches,
    BandSlpWorkspace* __restrict__ ws,
    HighRayDepth1Summary* __restrict__ out_sum
) {
    if (blockIdx.x != 0u || threadIdx.x != 0u) return;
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
    bool all_ok = true;

    // -------------------------------------------------------------------------
    // PART 2A: `70B1` `O(1)` Potential-Band High-Ray Wire Oracle (`24` Multi-Depth Wires)
    // -------------------------------------------------------------------------
    uint32_t l_x0    = l1.mk_lift_move(ROPE_X0, 1, st, era);
    uint32_t l_X     = l1.mk_lift_move(ROPE_DEL0_FWD, 1, st, era);
    uint32_t bump1_a = l1.mk_cat_raw_move(ROPE_X0, l1.retain_rope(l_x0), st, era);
    uint32_t bump1_b = l1.mk_cat_raw_move(bump1_a, ROPE_DEL0_FWD, st, era);
    uint32_t bump1   = l1.mk_cat_raw_move(bump1_b, l1.retain_rope(l_X), st, era); // R_ub=2, Delta=0
    uint32_t ob_in   = l1.mk_cat_raw_move(ROPE_X0, l1.retain_rope(l_X), st, era);
    uint32_t ob_gate = l1.mk_lift_move(ob_in, 2, st, era);                        // R_ub=4, Delta=0

    // Populate 24 diverse wires spanning R_ub in [0..32], Delta in [-8..+8], depth up to 24!
    ws->hr_wires[0]  = ROPE_ID;
    ws->hr_wires[1]  = ROPE_X0;
    ws->hr_wires[2]  = ROPE_DEL0_FWD;
    ws->hr_wires[3]  = l1.mk_bshift(0, 3, false, st, era);                        // x_0^3 (R=1, D=+3)
    ws->hr_wires[4]  = l1.mk_bshift(0, 4, true,  st, era);                        // X^4   (R=5, D=-4)
    ws->hr_wires[5]  = l1.retain_rope(bump1);                                     // bump1 (R=2, D=0)
    ws->hr_wires[6]  = l1.retain_rope(ob_gate);                                   // openBoxGate (R=4, D=0)
    ws->hr_wires[7]  = l1.mk_rev_move(l1.retain_rope(bump1), st, era);
    ws->hr_wires[8]  = l1.mk_lift_move(l1.retain_rope(bump1), 3, st, era);
    ws->hr_wires[9]  = l1.mk_lift_move(l1.retain_rope(ob_gate), 5, st, era);
    ws->hr_wires[10] = l1.mk_cat_raw_move(l1.retain_rope(ws->hr_wires[3]), l1.retain_rope(ws->hr_wires[9]), st, era);
    ws->hr_wires[11] = l1.mk_cat_raw_move(l1.retain_rope(ws->hr_wires[9]), l1.retain_rope(ws->hr_wires[4]), st, era);
    // Deep multi-layer chain wires (depth 6..24!)
    ws->hr_wires[12] = l1.mk_cat_raw_move(l1.retain_rope(bump1), l1.retain_rope(ob_gate), st, era);
    for (uint32_t i = 13u; i < M2_HR_NUM_WIRES; ++i) {
        uint32_t prev = ws->hr_wires[i - 1u];
        if ((i % 3u) == 1u) {
            uint32_t lf = l1.mk_lift_move(l1.retain_rope(prev), 1, st, era);
            ws->hr_wires[i] = l1.mk_cat_raw_move(lf, ROPE_DEL0_FWD, st, era); // bfBridge step!
        } else if ((i % 3u) == 2u) {
            uint32_t rv = l1.mk_rev_move(l1.retain_rope(prev), st, era);
            ws->hr_wires[i] = l1.mk_cat_raw_move(ROPE_X0, rv, st, era);
        } else {
            uint32_t sh = l1.mk_bshift(0, 2, false, st, era);
            uint32_t c1 = l1.mk_cat_raw_move(l1.retain_rope(prev), sh, st, era);
            ws->hr_wires[i] = l1.mk_cat_raw_move(c1, l1.retain_rope(bump1), st, era);
        }
    }

    uint32_t b_half = BIT_ZERO; // "0" -> +1/2
    uint32_t b_3_8  = bits.bit_cat_move(BIT_ZERO, bits.bit_cat_move(BIT_ONE, BIT_ZERO, st, era), st, era); // "010"

    uint32_t hr_pts_checked = 0u;
    uint32_t hr_o1_hits     = 0u;
    uint32_t hr_mismatches  = 0u;
    uint64_t tot_o1_cyc     = 0ULL;
    uint64_t tot_full_cyc   = 0ULL;

    for (uint32_t i = 0u; i < M2_HR_NUM_WIRES; ++i) {
        uint32_t w = ws->hr_wires[i];
        int32_t  r_ub = l1.ts(w);
        int32_t  shv  = 0;
        bool has_sh   = l1.sh_exact(w, shv);
        if (!has_sh || r_ub < 0 || r_ub >= (INF_I32 / 2)) {
            hr_mismatches += 1u;
            all_ok = false;
            continue;
        }
        uint32_t w_hits = 0u;
        uint32_t w_mm   = 0u;
        uint64_t w_o1_c = 0ULL;
        uint64_t w_fl_c = 0ULL;

        // Test 4 points per wire:
        //   p=0: exact boundary integer `x = R_ub` (`s = max(0, R_ub - 1)`, `bit = ""`) -> O(1) HIT!
        //   p=1: high-ray interior `x = R_ub + 1/2` (`s = R_ub`, `bit = "0"`) -> O(1) HIT!
        //   p=2: far high-ray `x = R_ub + 5 + 3/8` (`s = R_ub + 5`, `bit = "010"`) -> O(1) HIT!
        //   p=3: window interior `x = max(0, R_ub - 1) + 1/2` (`s = max(0, R_ub - 1)`, `bit = "0"`) -> exact check!
        for (uint32_t p = 0u; p < 4u; ++p) {
            int32_t  s_in = 0;
            uint32_t b_in = BIT_EMPTY;
            if (p == 0u)      { s_in = (r_ub > 0) ? (r_ub - 1) : 0; b_in = BIT_EMPTY; }
            else if (p == 1u) { s_in = r_ub;                        b_in = b_half;    }
            else if (p == 2u) { s_in = r_ub + 5;                    b_in = b_3_8;     }
            else              { s_in = (r_ub > 0) ? (r_ub - 1) : 0; b_in = b_half;    }

            hr_pts_checked += 1u;
            int32_t hr_s = 0;
            uint64_t t0 = static_cast<uint64_t>(clock64());
            bool hit = l1.try_highray_o1_pt(w, false, s_in, b_in == BIT_EMPTY, hr_s);
            uint64_t c_o1 = static_cast<uint64_t>(clock64()) - t0;

            // Ground-truth full DAG evaluation bypassing `try_highray_o1_pt` (using `eval_bbox_stackless`!)
            uint64_t t1 = static_cast<uint64_t>(clock64());
            BBoxRes ref = l1.eval_bbox_stackless(w, false, s_in, bits.retain(b_in), st, era, sc.eval_stk);
            uint32_t ref_cat = (ref.rem == BIT_EMPTY) ? ref.push :
                               ((ref.push == BIT_EMPTY) ? ref.rem : bits.bit_cat_move(ref.push, ref.rem, st, era));
            uint32_t ref_b = bits.bit_strip_ones_move(ref_cat, st, era);
            uint64_t c_fl = static_cast<uint64_t>(clock64()) - t1;
            era.push_bit(ref.pop);

            if (hit) {
                w_hits += 1u;
                hr_o1_hits += 1u;
                w_o1_c += c_o1;
                w_fl_c += c_fl;
                if (hr_s != ref.s_out || !bits.bit_eq_sync(b_in, ref_b, st)) {
                    w_mm += 1u;
                    hr_mismatches += 1u;
                    all_ok = false;
                }
            } else if (p <= 2u) {
                // p = 0, 1, 2 MUST hit O(1) high-ray oracle!
                w_mm += 1u;
                hr_mismatches += 1u;
                all_ok = false;
            }
            era.push_bit(ref_b);
            l1.drain_era(era);
        }
        tot_o1_cyc   += w_o1_c;
        tot_full_cyc += w_fl_c;
        out_sum->rows[i] = HighRayTestRow{i, r_ub, shv, l1.depth(w), w_hits, w_mm, w_o1_c, w_fl_c};
    }

    // -------------------------------------------------------------------------
    // PART 2B: `70B1` `d_max = 1` Complete `Psi`-Coboundary (`8 x 8` `PN` Sign Collapse!)
    //   Recurrence (proved in `PotentialBandWindowOracle.lean::theorem_bfBridge_psi`):
    //     psi[0] = x_0 (`ROPE_X0`),
    //     psi[n + 1] = psi[n] ; x_0 ; lift(psi[n]^{-1}, 1)
    //   Exact `O(1)` `PN` sign law (`theorem_psi_pn_o1_sign_collapse`):
    //     sign((psi[a]^{-1} ; psi[b])(1) - 1) == sign(b - a)!
    // -------------------------------------------------------------------------
    ws->psi_ropes[0]     = ROPE_X0;
    ws->psi_inv_ropes[0] = ROPE_DEL0_FWD;
    for (uint32_t n = 0u; n + 1u < M2_PSI_N; ++n) {
        uint32_t pn     = ws->psi_ropes[n];
        uint32_t pn_inv = ws->psi_inv_ropes[n];
        uint32_t lf_inv = l1.mk_lift_move(l1.retain_rope(pn_inv), 1, st, era);
        uint32_t c1     = l1.mk_cat_raw_move(l1.retain_rope(pn), ROPE_X0, st, era);
        uint32_t p_next = l1.mk_cat_raw_move(c1, lf_inv, st, era);
        ws->psi_ropes[n + 1u]     = p_next;
        ws->psi_inv_ropes[n + 1u] = l1.mk_rev_move(l1.retain_rope(p_next), st, era);
    }

    uint32_t psi_mat_chk = 0u, psi_mat_mm = 0u;
    uint32_t psi_bf_chk  = 0u, psi_bf_mm  = 0u;
    uint32_t psi_ln_chk  = 0u, psi_ln_mm  = 0u;
    uint64_t psi_o1_cyc  = 0ULL;
    uint64_t psi_l1_cyc  = 0ULL;

    // 1. Exact `8 x 8` `PN` sign-collapse matrix verification (`64` pairs)
    for (uint32_t a = 0u; a < M2_PSI_N; ++a) {
        for (uint32_t b = 0u; b < M2_PSI_N; ++b) {
            psi_mat_chk += 1u;
            // O(1) depth-1 coboundary sign oracle: `compare(b, a)`
            uint64_t t0 = static_cast<uint64_t>(clock64());
            int8_t o1_sgn = (a == b) ? static_cast<int8_t>(0)
                          : ((b < a) ? static_cast<int8_t>(-1) : static_cast<int8_t>(1));
            uint64_t dt0 = static_cast<uint64_t>(clock64()) - t0;
            psi_o1_cyc += dt0;

            // Exact `L1StoreView` `eval_query_pair_post_stab_ord(psi[a]^{-1} ; psi[b], ID)`
            uint32_t g_ab = l1.mk_cat_raw_move(
                l1.retain_rope(ws->psi_inv_ropes[a]),
                l1.retain_rope(ws->psi_ropes[b]),
                st, era
            );
            uint64_t t1 = static_cast<uint64_t>(clock64());
            int8_t l1_sgn = l1.eval_query_pair_post_stab_ord(g_ab, ROPE_ID, st, era, sc.eval_stk);
            psi_l1_cyc += (static_cast<uint64_t>(clock64()) - t1);

            if (o1_sgn != l1_sgn) {
                psi_mat_mm += 1u;
                all_ok = false;
            }
        }
    }

    // 2. Verify `theorem_bfBridge_psi(n)`: `lift(psi[n], 1) ; X == psi[n+1]^{-1} ; psi[n]` at 3 test points (`n = 0..6`)
    for (uint32_t n = 0u; n + 1u < M2_PSI_N; ++n) {
        psi_bf_chk += 1u;
        uint32_t lhs = l1.mk_cat_raw_move(l1.mk_lift_move(l1.retain_rope(ws->psi_ropes[n]), 1, st, era), ROPE_DEL0_FWD, st, era);
        uint32_t rhs = l1.mk_cat_raw_move(l1.retain_rope(ws->psi_inv_ropes[n + 1u]), l1.retain_rope(ws->psi_ropes[n]), st, era);
        bool eq = true;
        for (uint32_t tp = 0u; tp < 3u; ++tp) {
            int32_t ts_in = (tp == 0u) ? 0 : ((tp == 1u) ? 1 : 2);
            uint32_t tb_in = (tp == 0u) ? BIT_EMPTY : ((tp == 1u) ? b_half : b_3_8);
            int32_t sl = 0, sr = 0;
            uint32_t bl = BIT_EMPTY, br = BIT_EMPTY;
            l1.eval_point_sync(lhs, ts_in, tb_in, sl, bl, st, era, sc.eval_stk);
            l1.eval_point_sync(rhs, ts_in, tb_in, sr, br, st, era, sc.eval_stk);
            if (sl != sr || !bits.bit_eq_sync(bl, br, st)) eq = false;
            era.push_bit(bl); era.push_bit(br);
            l1.drain_era(era);
        }
        if (!eq) { psi_bf_mm += 1u; all_ok = false; }
        era.push_rope(lhs); era.push_rope(rhs);
        l1.drain_era(era);
    }

    // 3. Verify `theorem_lnWeight_psi(s, k)`: `x_0 ; lift((psi[s]^{-1};psi[k]) ; psi[k]^{-1}, 1) == psi[s]^{-1} ; psi[s+1]`
    for (uint32_t s = 0u; s < 4u; ++s) {
        for (uint32_t k = 0u; k < 4u; ++k) {
            psi_ln_chk += 1u;
            uint32_t fk  = l1.mk_cat_raw_move(l1.retain_rope(ws->psi_inv_ropes[s]), l1.retain_rope(ws->psi_ropes[k]), st, era);
            uint32_t fk2 = l1.mk_cat_raw_move(fk, l1.retain_rope(ws->psi_inv_ropes[k]), st, era);
            uint32_t lhs = l1.mk_cat_raw_move(ROPE_X0, l1.mk_lift_move(fk2, 1, st, era), st, era);
            uint32_t rhs = l1.mk_cat_raw_move(l1.retain_rope(ws->psi_inv_ropes[s]), l1.retain_rope(ws->psi_ropes[s + 1u]), st, era);
            int32_t sl = 0, sr = 0;
            uint32_t bl = BIT_EMPTY, br = BIT_EMPTY;
            l1.eval_point_sync(lhs, 0, b_half, sl, bl, st, era, sc.eval_stk);
            l1.eval_point_sync(rhs, 0, b_half, sr, br, st, era, sc.eval_stk);
            if (sl != sr || !bits.bit_eq_sync(bl, br, st)) {
                psi_ln_mm += 1u;
                all_ok = false;
            }
            era.push_bit(bl); era.push_bit(br);
            era.push_rope(lhs); era.push_rope(rhs);
            l1.drain_era(era);
        }
    }

    // Teardown all ropes & bits cleanly -> assert 0 leaks!
    for (uint32_t i = 0u; i < M2_HR_NUM_WIRES; ++i) era.push_rope(ws->hr_wires[i]);
    for (uint32_t n = 0u; n < M2_PSI_N; ++n) {
        era.push_rope(ws->psi_ropes[n]);
        era.push_rope(ws->psi_inv_ropes[n]);
    }
    era.push_rope(ob_gate);
    era.push_rope(bump1);
    era.push_rope(l_X);
    era.push_rope(l_x0);
    era.push_bit(b_3_8);
    l1.drain_era(era);

    uint32_t lr = l1.rope_ctrl->live;
    uint32_t lb = bits.ctrl->live;
    uint32_t lg = bits.big_ctrl->live;
    if (lr != 0u || lb != 0u || lg != 0u) all_ok = false;

    out_sum->wires_checked             = M2_HR_NUM_WIRES;
    out_sum->pts_checked               = hr_pts_checked;
    out_sum->o1_hits                   = hr_o1_hits;
    out_sum->hr_mismatches             = hr_mismatches;
    out_sum->tot_o1_cycles             = tot_o1_cyc;
    out_sum->tot_full_cycles           = tot_full_cyc;
    out_sum->psi_matrix_checked        = psi_mat_chk;
    out_sum->psi_matrix_mismatches     = psi_mat_mm;
    out_sum->psi_bf_closure_checked    = psi_bf_chk;
    out_sum->psi_bf_closure_mismatches = psi_bf_mm;
    out_sum->psi_ln_closure_checked    = psi_ln_chk;
    out_sum->psi_ln_closure_mismatches = psi_ln_mm;
    out_sum->psi_o1_cycles             = psi_o1_cyc;
    out_sum->psi_l1_cycles             = psi_l1_cyc;
    out_sum->live_ropes_after          = lr;
    out_sum->live_bits_after           = lb;
    out_sum->live_biglimbs_after       = lg;
    out_sum->all_ok                    = all_ok ? 1u : 0u;
}

// =============================================================================
// KERNEL 2 (Group M3): `69G3` `FixedGermJump` + Highway #6 `BandSLP` Lift-Tower
// =============================================================================

__device__ __constant__ static const uint32_t D_H6_TOWER_KS[M3_H6_ROWS] = {
    1u, 2u, 3u, 4u, 5u, 6u, 8u, 10u, 16u, 24u, 32u, 40u, 50u, 60u, 64u
};

__global__ void k_test_highway6_bandslp_gpu(
    L0NetView net,
    L1WorkerScratch* __restrict__ scratches,
    BandSlpWorkspace* __restrict__ ws,
    H6BandSlpSummary* __restrict__ out_sum
) {
    if (blockIdx.x != 0u || threadIdx.x != 0u) return;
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

    h6_ws_reset(ws, l1, era, false);

    // -------------------------------------------------------------------------
    // PART 3A: `69G3` `DetLC` `FixedGermJump` Power-65536 / 2^{30} GPU Verifier
    // -------------------------------------------------------------------------
    bool fgj_all_ok = true;

    // Contracting cell generator: `g = x_0 ; lift(X, 1) ; X`
    // On `(0, "10") = 3/4`: `x_0 -> (1, "0")`, `lift(X, 1) -> (1, "00")`, `X -> (0, "100")`!
    // Hence `g^T(0, "10") == (0, "1" ++ "0"^{T+1})`!
    uint32_t l_X      = l1.mk_lift_move(ROPE_DEL0_FWD, 1, st, era);
    uint32_t l_x0     = l1.mk_lift_move(ROPE_X0, 1, st, era);
    uint32_t g_a      = l1.mk_cat_raw_move(ROPE_X0, l1.retain_rope(l_X), st, era);
    uint32_t g_cont   = l1.mk_cat_raw_move(g_a, ROPE_DEL0_FWD, st, era);
    uint32_t g_exp    = l1.mk_rev_move(l1.retain_rope(g_cont), st, era); // Expanding cell inverse!
    // Composite `ROPE_KIND_CAT` witnesses (NOT single BSHIFT!) so `mk_pow_raw_move` preserves `ROPE_KIND_POW`
    // and genuinely exercises `EF_ORB` negative-ray (`d = -3`) & `try_orb_lead0_jump_cold` zero-ray (`dz = +2`)!
    uint32_t g_neg3   = l1.mk_cat_raw_move(l1.retain_rope(l_X), l1.mk_bshift(0, 2, true, st, era), st, era); // lift(X,1) ; X^2: ts=4, sh=-3
    uint32_t g_zero2  = l1.mk_cat_raw_move(l1.mk_bshift(0, 2, true, st, era), l1.retain_rope(l_x0), st, era); // X^2 ; lift(x_0,1): lead0=(0,2)

    uint32_t b_10     = bits.bit_cat_move(BIT_ONE, BIT_ZERO, st, era);   // "10"
    uint32_t b_00     = bits.bit_cat_move(BIT_ZERO, BIT_ZERO, st, era);  // "00"
    uint32_t b_100    = bits.bit_cat_move(BIT_ONE, bits.retain(b_00), st, era); // "100"
    uint32_t b_110    = bits.bit_cat_move(BIT_ONE, bits.retain(b_10), st, era); // "110"

    auto run_fgj_case = [&](uint32_t idx, uint32_t base_r, uint64_t rem,
                            int32_t s_in, uint32_t b_in,
                            int32_t exp_s, uint32_t exp_b, bool do_naive) {
        uint32_t p_r = l1.mk_pow_raw_move(l1.retain_rope(base_r), rem, st, era);
        uint64_t j0  = st.fixed_germ_jumps;
        uint64_t sk0 = st.fixed_germ_steps_skipped;

        int32_t got_s = -1;
        uint32_t got_b = BIT_EMPTY;
        uint64_t t0 = static_cast<uint64_t>(clock64());
        // Call `eval_bbox_stackless` directly so outer `POW` enters `EF_ORB` / `EF_ORB_AFTER1`!
        BBoxRes rr = l1.eval_bbox_stackless(p_r, false, s_in, bits.retain(b_in), st, era, sc.eval_stk);
        uint32_t cat_b = (rr.rem == BIT_EMPTY) ? rr.push :
                         ((rr.push == BIT_EMPTY) ? rr.rem : bits.bit_cat_move(rr.push, rr.rem, st, era));
        got_b = bits.bit_strip_ones_move(cat_b, st, era);
        got_s = rr.s_out;
        uint64_t fgj_cyc = static_cast<uint64_t>(clock64()) - t0;
        era.push_bit(rr.pop);
        l1.drain_era(era);

        uint64_t jumps_used = st.fixed_germ_jumps - j0;
        uint64_t skipped    = st.fixed_germ_steps_skipped - sk0;
        bool ok_or = (got_s == exp_s) && bits.bit_eq_sync(got_b, exp_b, st) && (jumps_used >= 1ULL);

        uint32_t naive_ran = 0u, naive_ok = 1u;
        uint64_t naive_cyc = 0ULL;
        if (do_naive) {
            naive_ran = 1u;
            int32_t cur_s = s_in;
            uint32_t cur_b = bits.retain(b_in);
            uint64_t nt0 = static_cast<uint64_t>(clock64());
            for (uint64_t step = 0ULL; step < rem; ++step) {
                int32_t ns = 0;
                uint32_t nb = BIT_EMPTY;
                l1.eval_point_sync(base_r, cur_s, cur_b, ns, nb, st, era, sc.eval_stk);
                era.push_bit(cur_b);
                cur_s = ns;
                cur_b = nb;
                if (era.len() >= 1024u) l1.drain_era(era);
            }
            naive_cyc = static_cast<uint64_t>(clock64()) - nt0;
            l1.drain_era(era);
            naive_ok = (cur_s == exp_s && bits.bit_eq_sync(cur_b, exp_b, st)) ? 1u : 0u;
            era.push_bit(cur_b);
            l1.drain_era(era);
        }
        if (!ok_or || naive_ok == 0u) fgj_all_ok = false;

        out_sum->fgj_rows[idx] = FixedGermRow{
            idx, naive_ran, ok_or ? 1u : 0u, naive_ok, rem, jumps_used, skipped, fgj_cyc, naive_cyc
        };
        era.push_bit(got_b);
        era.push_rope(p_r);
        l1.drain_era(era);
    };

    // Row 0: Contracting cell `rem = 65,536` (`g^{65536}(0, "10") = (0, "1" ++ "0"^{65537})`)
    {
        uint32_t exp0 = bits.bit_cat_move(BIT_ONE, bits.mk_zeros(FlatLen::from_u64(65537ULL), st, era), st, era);
        run_fgj_case(0u, g_cont, 65536ULL, 0, b_10, 0, exp0, true);
        era.push_bit(exp0); l1.drain_era(era);
    }
    // Row 1: Contracting cell `rem = 2^{30} = 1,073,741,824` (exponentially unreachable by naive loop!)
    {
        uint64_t r1g = 1ULL << 30;
        uint32_t exp1 = bits.bit_cat_move(BIT_ONE, bits.mk_zeros(FlatLen::from_u64(r1g + 1ULL), st, era), st, era);
        run_fgj_case(1u, g_cont, r1g, 0, b_10, 0, exp1, false);
        era.push_bit(exp1); l1.drain_era(era);
    }
    // Row 2: Expanding cell `rem = 65,536` (`g_inv^{65536}(0, "1" ++ "0"^{65536} ++ "10") = (0, "110")`)
    {
        uint32_t in2 = bits.bit_cat_move(
            BIT_ONE,
            bits.bit_cat_move(bits.mk_zeros(FlatLen::from_u64(65536ULL), st, era), bits.retain(b_10), st, era),
            st, era
        );
        run_fgj_case(2u, g_exp, 65536ULL, 0, in2, 0, b_110, true);
        era.push_bit(in2); l1.drain_era(era);
    }
    // Row 3: Negative-ray composite `rem = 65,536`, `d = -3` (`(lift(X,1);X^2)^{65536}(196608, "00") = (0, "100")`, jumps 65,535!)
    {
        run_fgj_case(3u, g_neg3, 65536ULL, 196608, b_00, 0, b_100, true);
    }
    // Row 4: Zero-ray composite `rem = 65,536`, `dz = +2` (`(X^2;lift(x_0,1))^{65536}(0, "00") = (0, "0"^{131074})`, jumps 65,535!)
    {
        uint32_t exp4 = bits.mk_zeros(FlatLen::from_u64(131074ULL), st, era);
        run_fgj_case(4u, g_zero2, 65536ULL, 0, b_00, 0, exp4, true);
        era.push_bit(exp4); l1.drain_era(era);
    }

    era.push_bit(b_110);
    era.push_bit(b_100);
    era.push_bit(b_00);
    era.push_bit(b_10);
    era.push_rope(g_zero2);
    era.push_rope(g_neg3);
    era.push_rope(g_exp);
    era.push_rope(g_cont);
    era.push_rope(l_x0);

    // -------------------------------------------------------------------------
    // PART 3B: Highway #6 `BandSLP` `OpenBoxLiftTower(k)` (`k = 1..64`, up to `2^{64}` bands!)
    // -------------------------------------------------------------------------
    bool h6_all_ok = true;
    uint32_t ob_inner   = l1.mk_cat_raw_move(ROPE_X0, l1.retain_rope(l_X), st, era);
    uint32_t ob_gate    = l1.mk_lift_move(ob_inner, 2, st, era); // `openBoxGate`: `(2, 4]`, ¬FixesGeOne
    uint32_t x0_sq      = l1.mk_bshift(0, 2, false, st, era);    // `x_0^2`

    // Prebuild exact flat `L1Rope` `C_0..C_8` (`C_{i+1} = C_i ; lift(C_i, 2 * 2^i)`) for `v15` comparison!
    ws->flat_c[0] = l1.retain_rope(ob_gate);
    for (uint32_t i = 0u; i < 8u; ++i) {
        int32_t sh_i = static_cast<int32_t>(2u << i);
        uint32_t lf  = l1.mk_lift_move(l1.retain_rope(ws->flat_c[i]), sh_i, st, era);
        ws->flat_c[i + 1u] = l1.mk_cat_raw_move(l1.retain_rope(ws->flat_c[i]), lf, st, era);
    }

    uint32_t b_10_sq = bits.bit_cat_move(BIT_ONE, BIT_ZERO, st, era); // "10" for mid-band single-query check

    for (uint32_t r = 0u; r < M3_H6_ROWS; ++r) {
        uint32_t k = D_H6_TOWER_KS[r];
        h6_ws_reset(ws, l1, era, true);

        uint32_t root_g = h6_build_openbox_lift_tower_slp(ws, k, ob_gate);
        H6U128   bands  = H6U128::pow2(k);                    // 2^k (exact 128-bit even for k=64!)
        H6U128   exp_s  = H6U128::from_u64(3ULL).add(bands.add(bands)); // 3 + 2 * 2^k
        uint32_t exp_b  = bits.bit_cat_move(bits.mk_repeat_move(BIT_ONE, bands.to_flatlen(), st, era), BIT_ZERO, st, era);

        // 1. Highway #6 `BandSLP` Orbit Evaluation of `(C_k ; x_0^2)^{2^k}(3, "0")` in `O(k)` time!
        H6U128   h6_s = H6U128::zero();
        uint32_t h6_b = BIT_EMPTY;
        uint64_t t0 = static_cast<uint64_t>(clock64());
        bool orb_ok = h6_eval_bandslp_orbit_gpu(
            l1, ws, root_g, bands, H6U128::from_u64(3ULL), BIT_ZERO, h6_s, h6_b, st, era, sc.eval_stk
        );
        uint64_t h6_cyc = static_cast<uint64_t>(clock64()) - t0;
        bool oracle_ok = orb_ok && (h6_s == exp_s) && bits.bit_eq_sync(h6_b, exp_b, st);

        // 2. Three `O(k)` Single-Query Checks on `C_k` (mid-band, low x=3/2, high-ray x=R+1/2)!
        bool sq_ok = true;
        {
            H6U128 s_mid = H6U128::from_u64(3ULL).add(bands);
            H6U128 q_s{}; uint32_t q_b = BIT_EMPTY;
            h6_eval_bandslp_single_query(l1, ws, root_g, s_mid, BIT_ZERO, q_s, q_b, st, era, sc.eval_stk);
            if (q_s != s_mid || !bits.bit_eq_sync(q_b, b_10_sq, st)) sq_ok = false;
            era.push_bit(q_b);

            H6U128 s_lo_q = H6U128::one();
            h6_eval_bandslp_single_query(l1, ws, root_g, s_lo_q, BIT_ZERO, q_s, q_b, st, era, sc.eval_stk);
            if (q_s != s_lo_q || !bits.bit_eq_sync(q_b, BIT_ZERO, st)) sq_ok = false;
            era.push_bit(q_b);

            H6U128 s_hi_q = H6U128::from_u64(2ULL).add(bands.add(bands));
            h6_eval_bandslp_single_query(l1, ws, root_g, s_hi_q, BIT_ZERO, q_s, q_b, st, era, sc.eval_stk);
            if (q_s != s_hi_q || !bits.bit_eq_sync(q_b, BIT_ZERO, st)) sq_ok = false;
            era.push_bit(q_b);
            l1.drain_era(era);
        }

        // 3. Flat `v15` `L1Rope` `eval_point_sync` Parity & Cycle Speedup Comparison for `k <= 8`!
        uint32_t flat_ran = 0u, flat_match = 1u;
        uint64_t flat_cyc = 0ULL, flat_steps = 0ULL;
        if (k <= 8u) {
            flat_ran = 1u;
            uint32_t step_r = l1.mk_cat_raw_move(l1.retain_rope(ws->flat_c[k]), l1.retain_rope(x0_sq), st, era);
            uint32_t iter_r = l1.mk_pow_raw_move(step_r, bands.lo, st, era);
            int32_t  fl_s   = -1;
            uint32_t fl_b   = BIT_EMPTY;
            uint64_t s0     = st.l1_steps;
            uint64_t ft0    = static_cast<uint64_t>(clock64());
            l1.eval_point_sync(iter_r, 3, BIT_ZERO, fl_s, fl_b, st, era, sc.eval_stk);
            flat_cyc   = static_cast<uint64_t>(clock64()) - ft0;
            flat_steps = st.l1_steps - s0;
            flat_match = (H6U128::from_u64(static_cast<uint64_t>(fl_s)) == exp_s &&
                          bits.bit_eq_sync(fl_b, exp_b, st)) ? 1u : 0u;
            era.push_bit(fl_b);
            era.push_rope(iter_r);
            l1.drain_era(era);
        }

        if (!oracle_ok || !sq_ok || flat_match == 0u) h6_all_ok = false;

        out_sum->h6_rows[r] = BandSlpRow{
            k, ws->num_gates, flat_ran, oracle_ok ? 1u : 0u, flat_match, sq_ok ? 1u : 0u,
            bands.lo, bands.hi, ws->h6_ops, ws->h6_trav_hits,
            ws->h6_steps_skipped.lo, ws->h6_steps_skipped.hi, h6_cyc, flat_steps, flat_cyc
        };

        era.push_bit(h6_b);
        era.push_bit(exp_b);
        h6_ws_reset(ws, l1, era, true);
    }

    // Teardown all ropes & bits -> assert exact 0 leaks!
    era.push_bit(b_10_sq);
    for (uint32_t i = 0u; i <= 8u; ++i) era.push_rope(ws->flat_c[i]);
    era.push_rope(x0_sq);
    era.push_rope(ob_gate);
    era.push_rope(l_X);
    l1.drain_era(era);

    uint32_t lr = l1.rope_ctrl->live;
    uint32_t lb = bits.ctrl->live;
    uint32_t lg = bits.big_ctrl->live;
    bool all_ok = fgj_all_ok && h6_all_ok && (lr == 0u) && (lb == 0u) && (lg == 0u);

    out_sum->fgj_all_ok          = fgj_all_ok ? 1u : 0u;
    out_sum->num_h6_rows         = M3_H6_ROWS;
    out_sum->h6_all_ok           = h6_all_ok ? 1u : 0u;
    out_sum->live_ropes_after    = lr;
    out_sum->live_bits_after     = lb;
    out_sum->live_biglimbs_after = lg;
    out_sum->all_ok              = all_ok ? 1u : 0u;
}

#endif // __CUDACC__

} // namespace in4in
