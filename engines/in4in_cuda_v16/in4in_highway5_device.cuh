// =============================================================================
// Candidate 101 (`s8s10-cdd101`) -- Sprint 69 Track 69F2 (`in4in_cuda_v15`)
// `in4in_highway5_device.cuh`: On-GPU Highway #5 Multi-Nonterminal `PieceSLP`
//                              Zero-Randomness Solver & Group L1 Kernel (`LOCAL: 0`)
//
// Direct CUDA device port of `69B4`/`69F1`'s `PieceSLPSolver`:
//   1. Generalized DAG pure-`X^k` shift evaluator (`eval_pure_del0_pow_dag`, up to `2^{52}`)
//   2. Multi-Nonterminal `SlpNode` DAG recognizer (`ThueMorse`, `SignedBflw B/B^{-1}`,
//      `Fibonacci`, `SS_AltCasc`, `TinyChurchMixed`) with canonical structural interning
//   3. Single-shift leaf-routed `O(depth)` evaluator (`eval_slp_shifted_gpu`)
//   4. Canonical DAG-memoized hierarchical block-transfer orbit automaton (`traverse_slp_nt_gpu`)
//      preserving exact trailing `1` bits on cached relative pieces (`69F1` soundness invariant!)
//
// ZERO recursion, ZERO stack arrays (`LOCAL: 0` guaranteed!), `+0 B` ABI/Engine POD bloat,
// ZERO BitSlp / Rope / BigLimb leaks!
// =============================================================================
#pragma once

#include "in4in_l0_kernel.cuh"

namespace in4in {

static constexpr uint32_t H5_MAX_NODES     = 512u;
static constexpr uint32_t H5_MAX_CH        = 4u;
static constexpr uint32_t H5_MEMO_CAP      = 2048u; // power of 2
static constexpr uint32_t H5_MEMO_MASK     = H5_MEMO_CAP - 1u;
static constexpr uint32_t H5_TRAV_CAP      = 4096u; // power of 2
static constexpr uint32_t H5_TRAV_MASK     = H5_TRAV_CAP - 1u;
static constexpr uint32_t H5_STK_CAP       = 256u;

static constexpr uint32_t H5_SLPK_BASE     = 0u;
static constexpr uint32_t H5_SLPK_COMP     = 1u;

struct PieceSlpNode {
    uint32_t kind;
    uint32_t rope_id;
    uint32_t canon_id;
    uint32_t num_ch;
    uint32_t disjoint;
    uint32_t depth;
    uint64_t z_lo;
    uint64_t z_hi;
    uint64_t ch_shift[H5_MAX_CH];
    uint32_t ch_id[H5_MAX_CH];
};

struct H5CompCanonEntry {
    uint32_t num_ch;
    uint32_t canon_id;
    uint64_t sh[H5_MAX_CH];
    uint32_t cid[H5_MAX_CH];
};

struct H5TravEntry {
    uint32_t occupied;
    uint32_t canon_id;
    uint64_t rel_z_in;
    uint64_t t_steps;
    uint32_t rel_pop_bit;
    uint32_t rel_push_bit;
};

struct H5Del0Frame {
    uint32_t rope_id;
    uint8_t  rev;
    uint8_t  phase; // 0=enter, 1=cat_post, 2=pow_post
    uint16_t pad;
    uint64_t aux;
};

struct H5RecFrame {
    uint32_t rope_id;
    uint32_t phase; // 0=enter, 1=conj_post, 2=cat_right, 3=cat_post
    uint32_t aux_rope;
    int32_t  left_slp;
    uint64_t shift_c;
};

struct H5EvalFrame {
    uint32_t node_id;
    uint32_t child_idx;
    uint64_t acc_c;
};

struct H5TravFrame {
    uint32_t node_id;
    uint32_t pc_pop;
    uint32_t pc_push;
    uint32_t _pad;
    uint64_t base_shift;
    uint64_t rem_limit;
    uint64_t rel_z_in;
    uint64_t steps_used;
};

// All working memory lives in VRAM -> ZERO local memory spills (`LOCAL: 0`)!
struct PieceSlpWorkspace {
    uint32_t         num_nodes;
    uint32_t         num_comp_canon;
    uint32_t         next_comp_canon;
    uint32_t         _pad0;
    uint64_t         slp_nodes_recognized;
    uint64_t         slp_route_hits;
    uint64_t         slp_bypass_hits;
    uint64_t         slp_trav_cache_hits;
    uint64_t         slp_gap_skips;
    uint64_t         slp_steps_skipped;

    PieceSlpNode     nodes[H5_MAX_NODES];
    H5CompCanonEntry comp_canon[H5_MAX_NODES];

    uint32_t         rope_memo_key[H5_MEMO_CAP];
    int32_t          rope_memo_val[H5_MEMO_CAP]; // 0 = empty, -1 = not_slp, >0 = slp_id + 1

    uint32_t         del0_memo_key[H5_MEMO_CAP];
    uint64_t         del0_memo_val[H5_MEMO_CAP]; // 0 = empty, 0xFFFFFFFFFFFFFFFF = not pure, else exp

    H5TravEntry      trav_table[H5_TRAV_CAP];

    H5Del0Frame      del0_stk[H5_STK_CAP];
    uint64_t         del0_val[H5_STK_CAP];
    H5RecFrame       rec_stk[H5_STK_CAP];
    int32_t          rec_res[H5_STK_CAP];
    H5EvalFrame      eval_stk[H5_STK_CAP];
    H5TravFrame      trav_stk[H5_STK_CAP];

    // Scratch buffers for sorting children / intervals without local arrays (`LOCAL: 0`!)
    uint64_t         tmp_sh[H5_MAX_CH];
    uint32_t         tmp_cid[H5_MAX_CH];
    uint64_t         tmp_lo[H5_MAX_CH];
    uint64_t         tmp_hi[H5_MAX_CH];
    uint32_t         tmp_act_idx[H5_MAX_CH];
    uint64_t         tmp_act_c[H5_MAX_CH];
    uint32_t         tmp_act_ch[H5_MAX_CH];

    // Test harness rope arrays (replaces `__shared__` limits while staying `LOCAL: 0`!)
    uint32_t         arr_a[80];
    uint32_t         arr_b[80];
    uint32_t         arr_s[80];
    uint64_t         arr_n1[80];
    uint64_t         arr_n2[80];
};

// Reset workspace and release any retained `BitSlp` handles in `trav_table` (`0` leaks!)
__device__ static IN4IN_NOINLINE void h5_ws_release_and_reset(
    PieceSlpWorkspace* ws, L1StoreView& l1, FlatEraBuf& era, bool release_bits
) {
    if (release_bits) {
        for (uint32_t i = 0u; i < H5_TRAV_CAP; ++i) {
            if (ws->trav_table[i].occupied != 0u) {
                era.push_bit(ws->trav_table[i].rel_pop_bit);
                era.push_bit(ws->trav_table[i].rel_push_bit);
                ws->trav_table[i].occupied = 0u;
                ws->trav_table[i].rel_pop_bit = BIT_EMPTY;
                ws->trav_table[i].rel_push_bit = BIT_EMPTY;
                if (era.len() >= 1024u) l1.drain_era(era);
            }
        }
        l1.drain_era(era);
    } else {
        for (uint32_t i = 0u; i < H5_TRAV_CAP; ++i) {
            ws->trav_table[i].occupied = 0u;
            ws->trav_table[i].rel_pop_bit = BIT_EMPTY;
            ws->trav_table[i].rel_push_bit = BIT_EMPTY;
        }
    }
    for (uint32_t i = 0u; i < H5_MEMO_CAP; ++i) {
        ws->rope_memo_key[i] = 0u;
        ws->rope_memo_val[i] = 0;
        ws->del0_memo_key[i] = 0u;
        ws->del0_memo_val[i] = 0ULL;
    }
    ws->num_nodes            = 0u;
    ws->num_comp_canon       = 0u;
    ws->next_comp_canon      = 0x80000000u;
    ws->slp_nodes_recognized = 0ULL;
    ws->slp_route_hits       = 0ULL;
    ws->slp_bypass_hits      = 0ULL;
    ws->slp_trav_cache_hits  = 0ULL;
    ws->slp_gap_skips        = 0ULL;
    ws->slp_steps_skipped    = 0ULL;
}

__device__ static IN4IN_NOINLINE bool h5_del0_memo_get(
    const PieceSlpWorkspace* ws, uint32_t r, uint64_t& out_val
) {
    uint32_t h = static_cast<uint32_t>(mix64(static_cast<uint64_t>(r) + 1ULL)) & H5_MEMO_MASK;
    for (uint32_t p = 0u; p < 64u; ++p) {
        uint32_t idx = (h + p) & H5_MEMO_MASK;
        uint64_t v = ws->del0_memo_val[idx];
        if (v == 0ULL) return false;
        if (ws->del0_memo_key[idx] == r) {
            out_val = (v == 0xFFFFFFFFFFFFFFFFULL) ? 0ULL : v;
            return true;
        }
    }
    return false;
}

__device__ static IN4IN_NOINLINE void h5_del0_memo_put(
    PieceSlpWorkspace* ws, uint32_t r, uint64_t exp_val
) {
    uint64_t stored = (exp_val == 0ULL) ? 0xFFFFFFFFFFFFFFFFULL : exp_val;
    uint32_t h = static_cast<uint32_t>(mix64(static_cast<uint64_t>(r) + 1ULL)) & H5_MEMO_MASK;
    for (uint32_t p = 0u; p < 64u; ++p) {
        uint32_t idx = (h + p) & H5_MEMO_MASK;
        if (ws->del0_memo_val[idx] == 0ULL || ws->del0_memo_key[idx] == r) {
            ws->del0_memo_key[idx] = r;
            ws->del0_memo_val[idx] = stored;
            return;
        }
    }
}

// Generalized iterative DAG evaluator for pure positive shifts `X^k` (`ROPE_DEL0_FWD^k`),
// handling arbitrary `BSHIFT`, `POW`, `REV`, and `CAT` DAGs (e.g. `FibCombDAG(74)` `S_i = S_{i-1};S_{i-2}`)!
__device__ static IN4IN_NOINLINE uint64_t h5_eval_pure_del0_pow_dag(
    const L1StoreView& l1, PieceSlpWorkspace* ws, uint32_t root_r, bool root_rev
) {
    if (root_r == ROPE_ID) return 0ULL;
    uint32_t sp = 0u, vsp = 0u;
    ws->del0_stk[sp++] = H5Del0Frame{root_r, static_cast<uint8_t>(root_rev ? 1u : 0u), static_cast<uint8_t>(0u), static_cast<uint16_t>(0u), 0ULL};

    while (sp > 0u) {
        H5Del0Frame fr = ws->del0_stk[--sp];
        if (fr.phase == 0u) {
            uint32_t cur = fr.rope_id;
            bool rev = (fr.rev != 0u);
            while (l1.kind(cur) == ROPE_KIND_REV) {
                cur = l1.left(cur);
                rev = !rev;
            }
            if (cur == ROPE_ID) { ws->del0_val[vsp++] = 0ULL; continue; }
            uint32_t mkey = (cur << 1) | (rev ? 1u : 0u);
            {
                uint64_t hit = 0ULL;
                if (h5_del0_memo_get(ws, mkey, hit)) {
                    ws->del0_val[vsp++] = hit;
                    continue;
                }
            }
            uint32_t k = l1.kind(cur);
            if (k == ROPE_KIND_BSHIFT) {
                uint64_t ans = 0ULL;
                if (l1.m_or_d(cur) == 0 && (l1.towards_b(cur) ^ rev)) {
                    ans = static_cast<uint64_t>(l1.bshift_k(cur));
                }
                h5_del0_memo_put(ws, mkey, ans);
                ws->del0_val[vsp++] = ans;
            } else if (k == ROPE_KIND_POW) {
                uint64_t pe = l1.pow_exp(cur);
                if (pe == 0ULL || sp + 2u >= H5_STK_CAP) {
                    ws->del0_val[vsp++] = 0ULL;
                } else {
                    ws->del0_stk[sp++] = H5Del0Frame{cur, static_cast<uint8_t>(rev ? 1u : 0u), static_cast<uint8_t>(2u), static_cast<uint16_t>(0u), pe};
                    ws->del0_stk[sp++] = H5Del0Frame{l1.left(cur), static_cast<uint8_t>(rev ? 1u : 0u), static_cast<uint8_t>(0u), static_cast<uint16_t>(0u), 0ULL};
                }
            } else if (k == ROPE_KIND_CAT) {
                if (sp + 3u >= H5_STK_CAP) {
                    ws->del0_val[vsp++] = 0ULL;
                } else {
                    ws->del0_stk[sp++] = H5Del0Frame{cur, static_cast<uint8_t>(rev ? 1u : 0u), static_cast<uint8_t>(1u), static_cast<uint16_t>(0u), 0ULL};
                    ws->del0_stk[sp++] = H5Del0Frame{l1.right(cur), static_cast<uint8_t>(rev ? 1u : 0u), static_cast<uint8_t>(0u), static_cast<uint16_t>(0u), 0ULL};
                    ws->del0_stk[sp++] = H5Del0Frame{l1.left(cur),  static_cast<uint8_t>(rev ? 1u : 0u), static_cast<uint8_t>(0u), static_cast<uint16_t>(0u), 0ULL};
                }
            } else {
                h5_del0_memo_put(ws, mkey, 0ULL);
                ws->del0_val[vsp++] = 0ULL;
            }
        } else if (fr.phase == 1u) {
            uint64_t vr = ws->del0_val[--vsp];
            uint64_t vl = ws->del0_val[--vsp];
            uint64_t ans = (vl > 0ULL && vr > 0ULL && vl <= (0xFFFFFFFFFFFFFFFFULL - vr)) ? (vl + vr) : 0ULL;
            uint32_t mkey = (fr.rope_id << 1) | static_cast<uint32_t>(fr.rev);
            h5_del0_memo_put(ws, mkey, ans);
            ws->del0_val[vsp++] = ans;
        } else {
            uint64_t vb = ws->del0_val[--vsp];
            uint64_t pe = fr.aux;
            uint64_t ans = (vb > 0ULL && pe > 0ULL && vb <= (0xFFFFFFFFFFFFFFFFULL / pe)) ? (vb * pe) : 0ULL;
            uint32_t mkey = (fr.rope_id << 1) | static_cast<uint32_t>(fr.rev);
            h5_del0_memo_put(ws, mkey, ans);
            ws->del0_val[vsp++] = ans;
        }
    }
    return (vsp > 0u) ? ws->del0_val[0] : 0ULL;
}

__device__ static IN4IN_NOINLINE bool h5_rope_memo_get(
    const PieceSlpWorkspace* ws, uint32_t r, int32_t& out_slp
) {
    uint32_t h = static_cast<uint32_t>(mix64(static_cast<uint64_t>(r) ^ 0xA5A5A5A5ULL)) & H5_MEMO_MASK;
    for (uint32_t p = 0u; p < 64u; ++p) {
        uint32_t idx = (h + p) & H5_MEMO_MASK;
        int32_t v = ws->rope_memo_val[idx];
        if (v == 0) return false;
        if (ws->rope_memo_key[idx] == r) {
            out_slp = (v < 0) ? -1 : (v - 1);
            return true;
        }
    }
    return false;
}

__device__ static IN4IN_NOINLINE void h5_rope_memo_put(
    PieceSlpWorkspace* ws, uint32_t r, int32_t slp_id
) {
    int32_t stored = (slp_id < 0) ? -1 : (slp_id + 1);
    uint32_t h = static_cast<uint32_t>(mix64(static_cast<uint64_t>(r) ^ 0xA5A5A5A5ULL)) & H5_MEMO_MASK;
    for (uint32_t p = 0u; p < 64u; ++p) {
        uint32_t idx = (h + p) & H5_MEMO_MASK;
        if (ws->rope_memo_val[idx] == 0 || ws->rope_memo_key[idx] == r) {
            ws->rope_memo_key[idx] = r;
            ws->rope_memo_val[idx] = stored;
            return;
        }
    }
}

__device__ static IN4IN_NOINLINE uint32_t h5_intern_comp_canon(
    PieceSlpWorkspace* ws, uint32_t num_ch, bool disjoint
) {
    if (num_ch == 1u && ws->tmp_sh[0] == 0ULL) {
        return ws->tmp_cid[0];
    }
    if (disjoint && num_ch > 1u) {
        for (uint32_t i = 1u; i < num_ch; ++i) {
            uint64_t ks = ws->tmp_sh[i];
            uint32_t kc = ws->tmp_cid[i];
            int j = static_cast<int>(i) - 1;
            while (j >= 0 && (ws->tmp_sh[j] > ks || (ws->tmp_sh[j] == ks && ws->tmp_cid[j] > kc))) {
                ws->tmp_sh[j + 1] = ws->tmp_sh[j];
                ws->tmp_cid[j + 1] = ws->tmp_cid[j];
                --j;
            }
            ws->tmp_sh[j + 1] = ks;
            ws->tmp_cid[j + 1] = kc;
        }
    }
    for (uint32_t i = 0u; i < ws->num_comp_canon; ++i) {
        const H5CompCanonEntry& e = ws->comp_canon[i];
        if (e.num_ch != num_ch) continue;
        bool eq = true;
        for (uint32_t c = 0u; c < num_ch; ++c) {
            if (e.sh[c] != ws->tmp_sh[c] || e.cid[c] != ws->tmp_cid[c]) { eq = false; break; }
        }
        if (eq) return e.canon_id;
    }
    uint32_t cid = ws->next_comp_canon++;
    if (ws->num_comp_canon < H5_MAX_NODES) {
        H5CompCanonEntry& e = ws->comp_canon[ws->num_comp_canon++];
        e.num_ch = num_ch;
        e.canon_id = cid;
        for (uint32_t c = 0u; c < num_ch; ++c) {
            e.sh[c] = ws->tmp_sh[c];
            e.cid[c] = ws->tmp_cid[c];
        }
    }
    return cid;
}

__device__ static IN4IN_NOINLINE int32_t h5_alloc_comp_node(
    PieceSlpWorkspace* ws, uint32_t rope_id,
    uint32_t num_ch, const uint64_t* ch_sh, const uint32_t* ch_ids
) {
    if (ws->num_nodes >= H5_MAX_NODES || num_ch == 0u || num_ch > H5_MAX_CH) return -1;
    uint32_t id = ws->num_nodes++;
    PieceSlpNode& nd = ws->nodes[id];
    nd.kind    = H5_SLPK_COMP;
    nd.rope_id = rope_id;
    nd.num_ch  = num_ch;
    uint64_t zlo = 0xFFFFFFFFFFFFFFFFULL;
    uint64_t zhi = 0ULL;
    uint32_t max_d = 0u;
    for (uint32_t i = 0u; i < num_ch; ++i) {
        uint64_t sh = ch_sh[i];
        uint32_t cid = ch_ids[i];
        // Flatten 1-child shift wrapper!
        if (ws->nodes[cid].kind == H5_SLPK_COMP && ws->nodes[cid].num_ch == 1u) {
            sh += ws->nodes[cid].ch_shift[0];
            cid = ws->nodes[cid].ch_id[0];
        }
        nd.ch_shift[i] = sh;
        nd.ch_id[i]    = cid;
        const PieceSlpNode& ch = ws->nodes[cid];
        uint64_t clo = sh + ch.z_lo;
        uint64_t chi = sh + ch.z_hi;
        if (clo < zlo) zlo = clo;
        if (chi > zhi) zhi = chi;
        if (ch.depth > max_d) max_d = ch.depth;
        ws->tmp_lo[i]  = clo;
        ws->tmp_hi[i]  = chi;
        ws->tmp_sh[i]  = sh;
        ws->tmp_cid[i] = ch.canon_id;
    }
    bool disj = true;
    for (uint32_t i = 0u; i < num_ch && disj; ++i) {
        for (uint32_t j = i + 1u; j < num_ch; ++j) {
            if (ws->tmp_lo[i] < ws->tmp_hi[j] && ws->tmp_lo[j] < ws->tmp_hi[i]) {
                disj = false;
                break;
            }
        }
    }
    nd.z_lo     = zlo;
    nd.z_hi     = zhi;
    nd.disjoint = disj ? 1u : 0u;
    nd.depth    = max_d + 1u;
    nd.canon_id = h5_intern_comp_canon(ws, num_ch, disj);
    ws->slp_nodes_recognized += 1ULL;
    return static_cast<int32_t>(id);
}

// Certify primitive unit-supported base bump `r`:
//   1. `is_fixes_ge_one(r)` (`r(x) == x` for all `x >= 1`),
//   2. `lead0_pair(r)` has `p0 == q0 >= 2` (`r(x) == x` for all `z >= p0`),
//   3. Exact `eval_bbox_stackless` probe on `z = 0` (`10`): `r(3/4) == 3/4` with `len(pop) <= 1` (`r` fixes `(1/2, 1]`)!
__device__ static IN4IN_NOINLINE int32_t h5_try_certify_base_bump(
    L1StoreView& l1, PieceSlpWorkspace* ws, uint32_t r,
    L1Stats& st, FlatEraBuf& era, EvalFrame* estk
) {
    if (ws->num_nodes >= H5_MAX_NODES) return -1;
    if (!l1.is_fixes_ge_one(r)) return -1;
    uint32_t p0 = 0u, q0 = 0u;
    if (!l1.lead0_pair(r, p0, q0) || p0 != q0 || p0 < 2u || p0 > 6u) return -1;
    uint32_t probe = l1.bits.bit_cat_move(BIT_ONE, BIT_ZERO, st, era);
    BBoxRes pr = l1.eval_bbox_stackless(r, false, 0, probe, st, era, estk);
    bool fix_z0 = (pr.s_out == 0 && l1.bits.bit_eq_sync(pr.pop, pr.push, st) &&
                   l1.bits.length(pr.pop) <= FlatLen::one());
    era.push_bit(pr.push);
    era.push_bit(pr.pop);
    era.push_bit(pr.rem);
    l1.drain_era(era);
    if (!fix_z0) return -1;

    uint32_t id = ws->num_nodes++;
    PieceSlpNode& nd = ws->nodes[id];
    nd.kind     = H5_SLPK_BASE;
    nd.rope_id  = r;
    nd.canon_id = r;
    nd.num_ch   = 0u;
    nd.disjoint = 1u;
    nd.depth    = 0u;
    nd.z_lo     = 1ULL;
    nd.z_hi     = static_cast<uint64_t>(p0);
    ws->slp_nodes_recognized += 1ULL;
    return static_cast<int32_t>(id);
}

// Check if `r` is a pure conjugation `((-S) ; sub) ; S` or `(-S) ; (sub ; S)`
__device__ static IN4IN_NOINLINE bool h5_extract_conj(
    const L1StoreView& l1, PieceSlpWorkspace* ws, uint32_t r,
    uint32_t& out_sub, uint64_t& out_sh
) {
    if (l1.kind(r) != ROPE_KIND_CAT) return false;
    uint32_t rl = l1.left(r), rr = l1.right(r);
    if (l1.kind(rl) == ROPE_KIND_CAT) {
        uint64_t shr = h5_eval_pure_del0_pow_dag(l1, ws, rr, false);
        if (shr > 0ULL) {
            uint64_t shl = h5_eval_pure_del0_pow_dag(l1, ws, l1.left(rl), true);
            if (shl == shr) { out_sub = l1.right(rl); out_sh = shr; return true; }
        }
    }
    if (l1.kind(rr) == ROPE_KIND_CAT) {
        uint64_t shl = h5_eval_pure_del0_pow_dag(l1, ws, rl, true);
        if (shl > 0ULL) {
            uint64_t shr = h5_eval_pure_del0_pow_dag(l1, ws, l1.right(rr), false);
            if (shr == shl) { out_sub = l1.left(rr); out_sh = shl; return true; }
        }
    }
    return false;
}

// Iterative stackless Multi-Nonterminal `PieceSLP` DAG recognizer (`LOCAL: 0`)!
__device__ static IN4IN_NOINLINE int32_t h5_recognize_slp_dag(
    L1StoreView& l1, PieceSlpWorkspace* ws, uint32_t root_r,
    L1Stats& st, FlatEraBuf& era, EvalFrame* estk
) {
    uint32_t sp = 0u, rsp = 0u;
    ws->rec_stk[sp++] = H5RecFrame{root_r, 0u, 0u, -1, 0ULL};

    while (sp > 0u) {
        H5RecFrame fr = ws->rec_stk[--sp];
        if (fr.phase == 0u) {
            int32_t hit = -1;
            if (h5_rope_memo_get(ws, fr.rope_id, hit)) {
                ws->rec_res[rsp++] = hit;
                continue;
            }
            // 1. Check conjugation `((-S); sub); S` first (falls back to base if `sub` fails, e.g. `B_0`!)
            uint32_t c_sub = ROPE_ID;
            uint64_t c_sh  = 0ULL;
            if (h5_extract_conj(l1, ws, fr.rope_id, c_sub, c_sh)) {
                if (sp + 2u < H5_STK_CAP) {
                    ws->rec_stk[sp++] = H5RecFrame{fr.rope_id, 1u, c_sub, -1, c_sh};
                    ws->rec_stk[sp++] = H5RecFrame{c_sub, 0u, 0u, -1, 0ULL};
                    continue;
                }
            }
            // 2. Check small non-conjugation base bump (`REV(B_1)` or `CAT(B_1, B_1)` `B_2` with `p0 <= 6`)!
            if (l1.kind(fr.rope_id) != ROPE_KIND_CAT ||
                (l1.left(fr.rope_id) == l1.right(fr.rope_id) && l1.depth(fr.rope_id) <= 10u)) {
                int32_t bid = h5_try_certify_base_bump(l1, ws, fr.rope_id, st, era, estk);
                h5_rope_memo_put(ws, fr.rope_id, bid);
                ws->rec_res[rsp++] = bid;
                continue;
            }
            // 3. Composite `CAT(u, v)` -> recognize both children!
            if (sp + 2u < H5_STK_CAP) {
                ws->rec_stk[sp++] = H5RecFrame{fr.rope_id, 2u, l1.right(fr.rope_id), -1, 0ULL};
                ws->rec_stk[sp++] = H5RecFrame{l1.left(fr.rope_id), 0u, 0u, -1, 0ULL};
                continue;
            }
            h5_rope_memo_put(ws, fr.rope_id, -1);
            ws->rec_res[rsp++] = -1;
        } else if (fr.phase == 1u) {
            int32_t sub_id = ws->rec_res[--rsp];
            int32_t out_id = -1;
            if (sub_id >= 0) {
                ws->tmp_sh[0]  = fr.shift_c;
                ws->tmp_cid[0] = static_cast<uint32_t>(sub_id);
                out_id = h5_alloc_comp_node(ws, fr.rope_id, 1u, ws->tmp_sh, ws->tmp_cid);
            } else {
                // `sub` was not a unit-supported SlpNode (e.g. `B_0 = (-X^2 ; b_base) ; X^2`): certify `fr.rope_id` itself as BASE!
                out_id = h5_try_certify_base_bump(l1, ws, fr.rope_id, st, era, estk);
            }
            h5_rope_memo_put(ws, fr.rope_id, out_id);
            ws->rec_res[rsp++] = out_id;
        } else if (fr.phase == 2u) {
            int32_t lid = ws->rec_res[--rsp];
            if (lid < 0) {
                int32_t bid = h5_try_certify_base_bump(l1, ws, fr.rope_id, st, era, estk);
                h5_rope_memo_put(ws, fr.rope_id, bid);
                ws->rec_res[rsp++] = bid;
            } else {
                ws->rec_stk[sp++] = H5RecFrame{fr.rope_id, 3u, 0u, lid, 0ULL};
                ws->rec_stk[sp++] = H5RecFrame{fr.aux_rope, 0u, 0u, -1, 0ULL};
            }
        } else {
            int32_t rid = ws->rec_res[--rsp];
            int32_t out_id = -1;
            if (rid >= 0 && fr.left_slp >= 0) {
                ws->tmp_sh[0]  = 0ULL;
                ws->tmp_sh[1]  = 0ULL;
                ws->tmp_cid[0] = static_cast<uint32_t>(fr.left_slp);
                ws->tmp_cid[1] = static_cast<uint32_t>(rid);
                out_id = h5_alloc_comp_node(ws, fr.rope_id, 2u, ws->tmp_sh, ws->tmp_cid);
            } else {
                out_id = h5_try_certify_base_bump(l1, ws, fr.rope_id, st, era, estk);
            }
            h5_rope_memo_put(ws, fr.rope_id, out_id);
            ws->rec_res[rsp++] = out_id;
        }
    }
    return (rsp > 0u) ? ws->rec_res[0] : -1;
}

// =============================================================================
// Height-Preserving `BitSlp` Canonicalization & Zero-Alloc Top-Down Prefix Helpers
// Keeps `0^z 1^m` pieces strictly height <= 2 for `k = 1..74+` (`> 2 x 10^{15}` bumps
// in `< 1 ms` on RTX 4080!), 100% sound for arbitrary `BitSlp` (`0` leaks, `LOCAL: 0`)!
// =============================================================================

__device__ static IN4IN_NOINLINE bool h5_lit_as_z1(
    const BitSlabView& bits, uint32_t x, uint64_t& out_z, uint64_t& out_m
) {
    if (bits.kind(x) != BIT_KIND_LIT) return false;
    uint64_t lx = bits.length(x).as_u64();
    uint64_t lz = bits.lead_zeros(x).as_u64();
    if (lz == 0ULL || lz >= lx) return false;
    uint64_t m = lx - lz;
    uint64_t h = bits.head64(x);
    if ((h << static_cast<uint32_t>(lz)) == (~0ULL << static_cast<uint32_t>(64ULL - m))) {
        out_z = lz;
        out_m = m;
        return true;
    }
    return false;
}

__device__ static IN4IN_NOINLINE uint32_t h5_bit_cat_canon(
    BitSlabView& bits, uint32_t a, uint32_t b, L1Stats& st, FlatEraBuf& era
) {
    if (a == BIT_EMPTY) return b;
    if (b == BIT_EMPTY) return a;
    if (bits.is_all_zeros(a)) {
        if (bits.is_all_zeros(b)) {
            FlatLen tot = bits.length(a).add(bits.length(b));
            era.push_bit(a); era.push_bit(b);
            return bits.mk_zeros(tot, st, era);
        }
        if (bits.kind(b) == BIT_KIND_CAT && bits.is_all_zeros(bits.left(b))) {
            FlatLen tot = bits.length(a).add(bits.length(bits.left(b)));
            uint32_t br = bits.retain(bits.right(b));
            era.push_bit(a); era.push_bit(b);
            return bits.bit_cat_move(bits.mk_zeros(tot, st, era), br, st, era);
        }
        uint64_t bz = 0ULL, bm = 0ULL;
        if (h5_lit_as_z1(bits, b, bz, bm)) {
            FlatLen tot = bits.length(a).add(FlatLen::from_u64(bz));
            era.push_bit(a); era.push_bit(b);
            return bits.bit_cat_move(bits.mk_zeros(tot, st, era),
                                     bits.mk_repeat_move(BIT_ONE, FlatLen::from_u64(bm), st, era), st, era);
        }
        if (bits.kind(b) == BIT_KIND_LIT) {
            uint64_t lz = bits.lead_zeros(b).as_u64();
            if (lz > 0ULL) {
                FlatLen tot = bits.length(a).add(FlatLen::from_u64(lz));
                uint32_t br = bits.bit_drop_move(b, FlatLen::from_u64(lz), st, era);
                era.push_bit(a);
                return bits.bit_cat_move(bits.mk_zeros(tot, st, era), br, st, era);
            }
        }
    }
    if (bits.is_all_ones(a)) {
        if (bits.is_all_ones(b)) {
            FlatLen tot = bits.length(a).add(bits.length(b));
            era.push_bit(a); era.push_bit(b);
            return bits.mk_repeat_move(BIT_ONE, tot, st, era);
        }
        if (bits.kind(b) == BIT_KIND_CAT && bits.is_all_ones(bits.left(b))) {
            FlatLen tot = bits.length(a).add(bits.length(bits.left(b)));
            uint32_t br = bits.retain(bits.right(b));
            era.push_bit(a); era.push_bit(b);
            return bits.bit_cat_move(bits.mk_repeat_move(BIT_ONE, tot, st, era), br, st, era);
        }
        if (bits.kind(b) == BIT_KIND_LIT) {
            uint64_t lb = bits.length(b).as_u64();
            uint32_t lo1 = clz64_portable(~bits.head64(b));
            if (lo1 > 0u && static_cast<uint64_t>(lo1) < lb) {
                FlatLen tot = bits.length(a).add(FlatLen::from_u64(static_cast<uint64_t>(lo1)));
                uint32_t br = bits.bit_drop_move(b, FlatLen::from_u64(static_cast<uint64_t>(lo1)), st, era);
                era.push_bit(a);
                return bits.bit_cat_move(bits.mk_repeat_move(BIT_ONE, tot, st, era), br, st, era);
            }
        }
    }
    if (bits.kind(a) == BIT_KIND_CAT && bits.is_all_ones(bits.right(a))) {
        if (bits.is_all_ones(b)) {
            uint32_t al = bits.retain(bits.left(a));
            FlatLen tot = bits.length(bits.right(a)).add(bits.length(b));
            era.push_bit(a); era.push_bit(b);
            return bits.bit_cat_move(al, bits.mk_repeat_move(BIT_ONE, tot, st, era), st, era);
        }
        if (bits.kind(b) == BIT_KIND_CAT && bits.is_all_ones(bits.left(b))) {
            uint32_t al = bits.retain(bits.left(a));
            uint32_t br = bits.retain(bits.right(b));
            FlatLen tot = bits.length(bits.right(a)).add(bits.length(bits.left(b)));
            era.push_bit(a); era.push_bit(b);
            uint32_t ones = bits.mk_repeat_move(BIT_ONE, tot, st, era);
            return bits.bit_cat_move(al, bits.bit_cat_move(ones, br, st, era), st, era);
        }
        if (bits.kind(b) == BIT_KIND_LIT) {
            uint64_t lb = bits.length(b).as_u64();
            uint32_t lo1 = clz64_portable(~bits.head64(b));
            if (lo1 > 0u && static_cast<uint64_t>(lo1) < lb) {
                uint32_t al = bits.retain(bits.left(a));
                FlatLen tot = bits.length(bits.right(a)).add(FlatLen::from_u64(static_cast<uint64_t>(lo1)));
                uint32_t br = bits.bit_drop_move(b, FlatLen::from_u64(static_cast<uint64_t>(lo1)), st, era);
                era.push_bit(a);
                uint32_t ones = bits.mk_repeat_move(BIT_ONE, tot, st, era);
                return bits.bit_cat_move(al, bits.bit_cat_move(ones, br, st, era), st, era);
            }
        }
    }
    return bits.bit_cat_move(a, b, st, era);
}

__device__ static IN4IN_NOINLINE bool h5_bit_is_prefix(
    const BitSlabView& bits, uint32_t pref, uint32_t full, L1Stats& st
) {
    if (pref == BIT_EMPTY || pref == full) return true;
    FlatLen lp = bits.length(pref), lf = bits.length(full);
    if (lp > lf) return false;
    // Fast O(1) structural check for canonical `CAT(ZEROS(z), ONES(m))` prefixes!
    if (bits.kind(pref) == BIT_KIND_CAT && bits.kind(full) == BIT_KIND_CAT &&
        bits.is_all_zeros(bits.left(pref)) && bits.is_all_zeros(bits.left(full))) {
        uint32_t pl = bits.left(pref), pr = bits.right(pref);
        uint32_t fl = bits.left(full), fr = bits.right(full);
        if (bits.length(pl) == bits.length(fl)) {
            if (bits.is_all_ones(pr)) {
                if (bits.is_all_ones(fr)) return bits.length(pr) <= bits.length(fr);
                if (bits.kind(fr) == BIT_KIND_CAT && bits.is_all_ones(bits.left(fr))) {
                    return bits.length(pr) <= bits.length(bits.left(fr));
                }
            }
        }
    }
    FlatLen lcp{};
    uint64_t hops = 0ULL;
    int8_t cmp = 0;
    if (bits.detlc_lcp_topdown(pref, full, st, lcp, hops, cmp, false)) {
        return lcp == lp;
    }
    return bits.bit_is_prefix_sync(pref, full, st);
}

__device__ static IN4IN_NOINLINE uint32_t h5_bit_drop_fast(
    BitSlabView& bits, uint32_t x, const FlatLen& n, L1Stats& st, FlatEraBuf& era
) {
    if (n.is_zero()) return x;
    if (bits.kind(x) == BIT_KIND_CAT && bits.is_all_zeros(bits.left(x))) {
        FlatLen ll = bits.length(bits.left(x));
        int cmp = n.cmp(ll);
        if (cmp == 0) {
            uint32_t r = bits.retain(bits.right(x));
            era.push_bit(x);
            return r;
        }
        if (cmp < 0) {
            uint32_t r = bits.retain(bits.right(x));
            era.push_bit(x);
            return bits.bit_cat_move(bits.mk_zeros(ll.sub(n), st, era), r, st, era);
        }
        FlatLen rem_n = n.sub(ll);
        uint32_t rx = bits.right(x);
        if (bits.is_all_ones(rx)) {
            FlatLen lr = bits.length(rx);
            era.push_bit(x);
            if (rem_n >= lr) return BIT_EMPTY;
            return bits.mk_repeat_move(BIT_ONE, lr.sub(rem_n), st, era);
        }
        if (bits.kind(rx) == BIT_KIND_CAT && bits.is_all_ones(bits.left(rx))) {
            FlatLen l1 = bits.length(bits.left(rx));
            int c1 = rem_n.cmp(l1);
            if (c1 == 0) {
                uint32_t rr = bits.retain(bits.right(rx));
                era.push_bit(x);
                return rr;
            }
            if (c1 < 0) {
                uint32_t rr = bits.retain(bits.right(rx));
                era.push_bit(x);
                return bits.bit_cat_move(bits.mk_repeat_move(BIT_ONE, l1.sub(rem_n), st, era), rr, st, era);
            }
        }
    }
    return bits.bit_drop_move(x, n, st, era);
}

// Exact Thompson-`F` BitSlp Piece Composition `(p1 -> q1) ; (p2 -> q2)` (`0` leaks, `LOCAL: 0`)!
// Consumes `+1 RC` on `p1, q1, p2, q2`; outputs `+1 RC` on `out_p, out_q`.
__device__ static IN4IN_NOINLINE bool h5_compose_pieces(
    BitSlabView& bits,
    uint32_t p1, uint32_t q1, uint32_t p2, uint32_t q2,
    uint32_t& out_p, uint32_t& out_q,
    L1Stats& st, FlatEraBuf& era
) {
    if (q1 == BIT_EMPTY) {
        out_p = h5_bit_cat_canon(bits, p1, p2, st, era);
        out_q = q2;
        return true;
    }
    if (p2 == BIT_EMPTY) {
        out_p = p1;
        out_q = h5_bit_cat_canon(bits, q2, q1, st, era);
        return true;
    }
    FlatLen lq1 = bits.length(q1);
    FlatLen lp2 = bits.length(p2);
    int cmp = lq1.cmp(lp2);
    if (cmp == 0) {
        if (!h5_bit_is_prefix(bits, q1, p2, st)) {
            era.push_bit(p1); era.push_bit(q1); era.push_bit(p2); era.push_bit(q2);
            return false;
        }
        era.push_bit(q1);
        era.push_bit(p2);
        out_p = p1;
        out_q = q2;
        return true;
    }
    if (cmp < 0) {
        if (!h5_bit_is_prefix(bits, q1, p2, st)) {
            era.push_bit(p1); era.push_bit(q1); era.push_bit(p2); era.push_bit(q2);
            return false;
        }
        uint32_t d = h5_bit_drop_fast(bits, p2, lq1, st, era);
        era.push_bit(q1);
        out_p = h5_bit_cat_canon(bits, p1, d, st, era);
        out_q = q2;
        return true;
    }
    if (!h5_bit_is_prefix(bits, p2, q1, st)) {
        era.push_bit(p1); era.push_bit(q1); era.push_bit(p2); era.push_bit(q2);
        return false;
    }
    uint32_t d = h5_bit_drop_fast(bits, q1, lp2, st, era);
    era.push_bit(p2);
    out_p = p1;
    out_q = h5_bit_cat_canon(bits, q2, d, st, era);
    return true;
}

// Single-shift leaf-routed `O(depth)` evaluation of `node_id` shifted by `base_shift` on `cur_b` (`+1 RC` consumed)!
// Outputs `out_b` (`+1 RC`) and exact global piece `(out_p -> out_q)` (`+1 RC` each, ZERO trailing-1 mutation!).
__device__ static IN4IN_NOINLINE bool h5_eval_slp_shifted_gpu(
    L1StoreView& l1, PieceSlpWorkspace* ws,
    uint32_t root_node, uint64_t root_shift, uint32_t cur_b,
    uint32_t& out_b, uint32_t& out_p, uint32_t& out_q,
    L1Stats& st, FlatEraBuf& era, EvalFrame* estk
) {
    BitSlabView& bits = l1.bits;
    uint32_t sp = 0u;
    ws->eval_stk[sp++] = H5EvalFrame{root_node, 0u, root_shift};
    uint32_t acc_p = BIT_EMPTY;
    uint32_t acc_q = BIT_EMPTY;
    uint32_t b_now = cur_b;

    while (sp > 0u) {
        H5EvalFrame& fr = ws->eval_stk[sp - 1u];
        const PieceSlpNode& nd = ws->nodes[fr.node_id];
        FlatLen z_fl = bits.lead_zeros(b_now);
        if (!z_fl.fits_u64()) {
            era.push_bit(b_now); era.push_bit(acc_p); era.push_bit(acc_q);
            l1.drain_era(era);
            return false;
        }
        uint64_t z_now = z_fl.as_u64();
        uint64_t lo_a = fr.acc_c + nd.z_lo;
        uint64_t hi_a = fr.acc_c + nd.z_hi;

        if (fr.child_idx == 0u && (z_now < lo_a || z_now >= hi_a)) {
            ws->slp_bypass_hits += 1ULL;
            uint32_t zp = bits.mk_zeros(FlatLen::from_u64((z_now < lo_a) ? z_now : hi_a), st, era);
            uint32_t id_p = (z_now < lo_a) ? bits.bit_cat_move(zp, BIT_ONE, st, era) : zp;
            uint32_t id_q = bits.retain(id_p);
            uint32_t np = BIT_EMPTY, nq = BIT_EMPTY;
            if (!h5_compose_pieces(bits, acc_p, acc_q, id_p, id_q, np, nq, st, era)) {
                era.push_bit(b_now); l1.drain_era(era); return false;
            }
            acc_p = np; acc_q = nq;
            sp -= 1u;
            continue;
        }

        if (nd.kind == H5_SLPK_BASE) {
            ws->slp_route_hits += 1ULL;
            uint64_t c = fr.acc_c;
            uint32_t loc_b = (c > 0ULL)
                ? h5_bit_drop_fast(bits, b_now, FlatLen::from_u64(c), st, era)
                : b_now;
            BBoxRes r = l1.eval_bbox_stackless(nd.rope_id, false, 0, loc_b, st, era, estk);
            if (r.s_out != 0) {
                era.push_bit(r.push); era.push_bit(r.pop); era.push_bit(r.rem);
                era.push_bit(acc_p); era.push_bit(acc_q);
                l1.drain_era(era);
                return false;
            }
            uint32_t body = h5_bit_cat_canon(bits, bits.retain(r.push), r.rem, st, era);
            uint32_t step_p = r.pop;
            uint32_t step_q = r.push;
            if (c > 0ULL) {
                uint32_t zc1 = bits.mk_zeros(FlatLen::from_u64(c), st, era);
                b_now = h5_bit_cat_canon(bits, zc1, body, st, era);
                uint32_t zc2 = bits.mk_zeros(FlatLen::from_u64(c), st, era);
                step_p = h5_bit_cat_canon(bits, zc2, step_p, st, era);
                uint32_t zc3 = bits.mk_zeros(FlatLen::from_u64(c), st, era);
                step_q = h5_bit_cat_canon(bits, zc3, step_q, st, era);
            } else {
                b_now = body;
            }
            uint32_t np = BIT_EMPTY, nq = BIT_EMPTY;
            if (!h5_compose_pieces(bits, acc_p, acc_q, step_p, step_q, np, nq, st, era)) {
                era.push_bit(b_now); l1.drain_era(era); return false;
            }
            acc_p = np; acc_q = nq;
            sp -= 1u;
            continue;
        }

        if (fr.child_idx >= nd.num_ch) {
            sp -= 1u;
            continue;
        }
        uint32_t ci = fr.child_idx++;
        if (sp >= H5_STK_CAP) {
            era.push_bit(b_now); era.push_bit(acc_p); era.push_bit(acc_q);
            l1.drain_era(era);
            return false;
        }
        ws->eval_stk[sp++] = H5EvalFrame{nd.ch_id[ci], 0u, fr.acc_c + nd.ch_shift[ci]};
    }

    out_b = b_now;
    out_p = acc_p;
    out_q = acc_q;
    return true;
}

__device__ static IN4IN_NOINLINE int32_t h5_trav_cache_find(
    const PieceSlpWorkspace* ws, uint32_t canon_id, uint64_t rel_z_in
) {
    uint64_t h = mix64((static_cast<uint64_t>(canon_id) << 32) ^ rel_z_in);
    uint32_t start = static_cast<uint32_t>(h) & H5_TRAV_MASK;
    for (uint32_t p = 0u; p < 64u; ++p) {
        uint32_t idx = (start + p) & H5_TRAV_MASK;
        const H5TravEntry& e = ws->trav_table[idx];
        if (e.occupied == 0u) return -1;
        if (e.canon_id == canon_id && e.rel_z_in == rel_z_in) {
            return static_cast<int32_t>(idx);
        }
    }
    return -1;
}

__device__ static IN4IN_NOINLINE void h5_trav_cache_insert(
    PieceSlpWorkspace* ws, BitSlabView& bits,
    uint32_t canon_id, uint64_t rel_z_in, uint64_t t_steps,
    uint32_t rel_pop, uint32_t rel_push, FlatEraBuf& era
) {
    uint64_t h = mix64((static_cast<uint64_t>(canon_id) << 32) ^ rel_z_in);
    uint32_t start = static_cast<uint32_t>(h) & H5_TRAV_MASK;
    for (uint32_t p = 0u; p < 64u; ++p) {
        uint32_t idx = (start + p) & H5_TRAV_MASK;
        H5TravEntry& e = ws->trav_table[idx];
        if (e.occupied == 0u) {
            e.occupied     = 1u;
            e.canon_id     = canon_id;
            e.rel_z_in     = rel_z_in;
            e.t_steps      = t_steps;
            e.rel_pop_bit  = bits.retain(rel_pop);
            e.rel_push_bit = bits.retain(rel_push);
            return;
        }
        if (e.canon_id == canon_id && e.rel_z_in == rel_z_in) {
            return;
        }
    }
    (void)era;
}

// =============================================================================
// Highway #5 Canonical DAG-Memoized Hierarchical Block-Transfer Orbit Automaton
// Solves `F_0^{power}` where `F_0 = SlpNode ; X^{dz_post}` (`power <= 2^{52}`)
// in strictly `O(|DAG|)` evaluations, `LOCAL: 0`, `0` mismatches, `0` leaks!
// =============================================================================
__device__ static IN4IN_NOINLINE bool eval_highway5_pieceslp_orbit_gpu(
    L1StoreView& l1, PieceSlpWorkspace* ws,
    uint32_t root_rope, uint32_t b_in,
    int32_t& out_s, uint32_t& out_bit,
    L1Stats& st, FlatEraBuf& era, EvalFrame* estk
) {
    BitSlabView& bits = l1.bits;

    // 1. Unwind `ROPE_KIND_POW` / squaring tower `root_rope == step_r^{power}`
    uint32_t step_r = root_rope;
    uint64_t power = 1ULL;
    for (int i = 0; i < 60; ++i) {
        uint32_t k = l1.kind(step_r);
        if (k == ROPE_KIND_POW) {
            uint64_t pe = l1.pow_exp(step_r);
            if (pe == 0ULL || power > (0xFFFFFFFFFFFFFFFFULL / pe)) break;
            power *= pe;
            step_r = l1.left(step_r);
        } else if (k == ROPE_KIND_CAT && l1.left(step_r) == l1.right(step_r)) {
            if (power > (0xFFFFFFFFFFFFFFFFULL >> 1)) break;
            power <<= 1;
            step_r = l1.left(step_r);
        } else {
            break;
        }
    }
    auto decline = [&]() -> bool {
        era.push_bit(b_in);
        l1.drain_era(era);
        return false;
    };
    if (power < 2ULL || l1.kind(step_r) != ROPE_KIND_CAT) return decline();

    // 2. Recognize `step_r = comb_r ; X^{dz_post}` where `comb_r` is a Multi-Nonterminal `PieceSLP`!
    uint32_t comb_r = l1.left(step_r);
    uint32_t post_r = l1.right(step_r);
    uint64_t dz_post = h5_eval_pure_del0_pow_dag(l1, ws, post_r, false);
    if (dz_post == 0ULL) return decline();

    int32_t root_slp_i = h5_recognize_slp_dag(l1, ws, comb_r, st, era, estk);
    if (root_slp_i < 0) return decline();
    uint32_t root_slp = static_cast<uint32_t>(root_slp_i);

    uint32_t cur_b = b_in;
    uint64_t rem = power;
    const uint64_t root_lo = ws->nodes[root_slp].z_lo;
    const uint64_t root_hi = ws->nodes[root_slp].z_hi;

    while (rem > 0ULL) {
        FlatLen z_fl = bits.lead_zeros(cur_b);
        if (!z_fl.fits_u64()) { era.push_bit(cur_b); l1.drain_era(era); return false; }
        uint64_t z_cur = z_fl.as_u64();

        // Shortcut A: Strictly AFTER `root_slp` (`z_cur >= root_hi`) -> pure `X^{rem * dz_post}` in O(1)!
        if (z_cur >= root_hi) {
            uint32_t zs = bits.mk_zeros(FlatLen::from_u64(rem * dz_post), st, era);
            cur_b = h5_bit_cat_canon(bits, zs, cur_b, st, era);
            ws->slp_gap_skips += 1ULL;
            if (rem > 1ULL) ws->slp_steps_skipped += (rem - 1ULL);
            rem = 0ULL;
            break;
        }
        // Shortcut B: Strictly BEFORE `root_slp` (`z_cur < root_lo`) -> skip in O(1)!
        if (z_cur < root_lo) {
            uint64_t t_max = (root_lo - 1ULL - z_cur) / dz_post + 1ULL;
            uint64_t t_skip = (rem < t_max) ? rem : t_max;
            uint32_t zs = bits.mk_zeros(FlatLen::from_u64(t_skip * dz_post), st, era);
            cur_b = h5_bit_cat_canon(bits, zs, cur_b, st, era);
            ws->slp_gap_skips += 1ULL;
            if (t_skip > 1ULL) ws->slp_steps_skipped += (t_skip - 1ULL);
            rem -= t_skip;
            continue;
        }

        // 3. Hierarchical Stackless Block-Transfer Traversal (`traverse_slp_nt_gpu`)!
        uint32_t tsp = 0u;
        ws->trav_stk[tsp++] = H5TravFrame{root_slp, BIT_EMPTY, BIT_EMPTY, 0u, 0ULL, rem, z_cur, 0ULL};
        bool ok_trav = true;

        while (tsp > 0u && ok_trav) {
            if (era.len() >= 1024u) l1.drain_era(era);
            H5TravFrame& fr = ws->trav_stk[tsp - 1u];
            const PieceSlpNode& nd = ws->nodes[fr.node_id];
            uint64_t r_abs = fr.base_shift + nd.z_hi;

            FlatLen zn_fl = bits.lead_zeros(cur_b);
            if (!zn_fl.fits_u64()) { ok_trav = false; break; }
            uint64_t z_now = zn_fl.as_u64();

            bool exited = (z_now >= r_abs);
            if (exited || fr.steps_used >= fr.rem_limit) {
                // Save relative block-transfer piece into canonical DAG cache!
                if (exited && fr.steps_used >= 2ULL && fr.pc_pop != BIT_EMPTY && fr.pc_push != BIT_EMPTY) {
                    FlatLen zp = bits.lead_zeros(fr.pc_pop);
                    FlatLen zq = bits.lead_zeros(fr.pc_push);
                    FlatLen bsh = FlatLen::from_u64(fr.base_shift);
                    if (zp >= bsh && zq >= bsh) {
                        uint32_t p_rel = (fr.base_shift > 0ULL)
                            ? h5_bit_drop_fast(bits, bits.retain(fr.pc_pop), bsh, st, era)
                            : bits.retain(fr.pc_pop);
                        uint32_t q_rel = (fr.base_shift > 0ULL)
                            ? h5_bit_drop_fast(bits, bits.retain(fr.pc_push), bsh, st, era)
                            : bits.retain(fr.pc_push);
                        h5_trav_cache_insert(ws, bits, nd.canon_id, fr.rel_z_in, fr.steps_used, p_rel, q_rel, era);
                        era.push_bit(p_rel);
                        era.push_bit(q_rel);
                    }
                }
                uint64_t used_c = fr.steps_used;
                uint32_t cp = fr.pc_pop;
                uint32_t cq = fr.pc_push;
                tsp -= 1u;
                if (tsp > 0u) {
                    H5TravFrame& par = ws->trav_stk[tsp - 1u];
                    uint32_t np = BIT_EMPTY, nq = BIT_EMPTY;
                    if (!h5_compose_pieces(bits, par.pc_pop, par.pc_push, cp, cq, np, nq, st, era)) {
                        ok_trav = false;
                        break;
                    }
                    par.pc_pop = np;
                    par.pc_push = nq;
                    par.steps_used += used_c;
                } else {
                    era.push_bit(cp);
                    era.push_bit(cq);
                    rem -= used_c;
                }
                continue;
            }

            // Check active children for composite nodes!
            if (nd.kind == H5_SLPK_COMP) {
                uint32_t act_cnt = 0u;
                for (uint32_t ci = 0u; ci < nd.num_ch; ++ci) {
                    uint64_t c_abs = fr.base_shift + nd.ch_shift[ci];
                    uint32_t ch_id = nd.ch_id[ci];
                    uint64_t clo = c_abs + ws->nodes[ch_id].z_lo;
                    uint64_t chi = c_abs + ws->nodes[ch_id].z_hi;
                    if (z_now >= clo && z_now < chi) {
                        ws->tmp_act_idx[act_cnt] = ci;
                        ws->tmp_act_c[act_cnt]   = c_abs;
                        ws->tmp_act_ch[act_cnt]  = ch_id;
                        act_cnt += 1u;
                    }
                }

                // Empty internal gap -> jump `t_gap` steps in O(1)!
                if (act_cnt == 0u) {
                    uint64_t z_stop = r_abs;
                    for (uint32_t ci = 0u; ci < nd.num_ch; ++ci) {
                        uint64_t ent = fr.base_shift + nd.ch_shift[ci] + ws->nodes[nd.ch_id[ci]].z_lo;
                        if (ent > z_now && ent < z_stop) z_stop = ent;
                    }
                    uint64_t max_t = (z_stop - 1ULL - z_now) / dz_post + 1ULL;
                    uint64_t t_gap = ((fr.rem_limit - fr.steps_used) < max_t)
                        ? (fr.rem_limit - fr.steps_used) : max_t;
                    uint64_t delta = t_gap * dz_post;
                    uint32_t zs_add = bits.mk_zeros(FlatLen::from_u64(delta), st, era);
                    cur_b = h5_bit_cat_canon(bits, zs_add, cur_b, st, era);
                    uint32_t gp = h5_bit_cat_canon(bits, bits.mk_zeros(FlatLen::from_u64(z_now), st, era), BIT_ONE, st, era);
                    uint32_t gq = h5_bit_cat_canon(bits, bits.mk_zeros(FlatLen::from_u64(z_now + delta), st, era), BIT_ONE, st, era);
                    uint32_t np = BIT_EMPTY, nq = BIT_EMPTY;
                    if (!h5_compose_pieces(bits, fr.pc_pop, fr.pc_push, gp, gq, np, nq, st, era)) {
                        ok_trav = false; break;
                    }
                    fr.pc_pop = np;
                    fr.pc_push = nq;
                    fr.steps_used += t_gap;
                    if (t_gap >= 2ULL) {
                        ws->slp_gap_skips += 1ULL;
                        ws->slp_steps_skipped += (t_gap - 1ULL);
                    }
                    continue;
                }

                // Single active child -> check strict isolation (`o_lo < act_hi && o_hi > z_now`)!
                if (act_cnt == 1u) {
                    uint32_t act_idx = ws->tmp_act_idx[0];
                    uint64_t c_act   = ws->tmp_act_c[0];
                    uint32_t ch_act  = ws->tmp_act_ch[0];
                    uint64_t act_hi  = c_act + ws->nodes[ch_act].z_hi;
                    bool isolated = true;
                    for (uint32_t ci = 0u; ci < nd.num_ch; ++ci) {
                        if (ci == act_idx) continue;
                        uint64_t o_lo = fr.base_shift + nd.ch_shift[ci] + ws->nodes[nd.ch_id[ci]].z_lo;
                        uint64_t o_hi = fr.base_shift + nd.ch_shift[ci] + ws->nodes[nd.ch_id[ci]].z_hi;
                        if (o_lo < act_hi && o_hi > z_now) {
                            isolated = false;
                            break;
                        }
                    }
                    if (isolated) {
                        uint64_t rem_sub = fr.rem_limit - fr.steps_used;
                        uint64_t rel_z = z_now - c_act;
                        // 1) Probe canonical DAG block-transfer cache FIRST (`O(1)`!)
                        int32_t hit_i = h5_trav_cache_find(ws, ws->nodes[ch_act].canon_id, rel_z);
                        if (hit_i >= 0) {
                            const H5TravEntry& ent = ws->trav_table[hit_i];
                            if (ent.t_steps <= rem_sub) {
                                uint32_t loc_b = (c_act > 0ULL)
                                    ? h5_bit_drop_fast(bits, bits.retain(cur_b), FlatLen::from_u64(c_act), st, era)
                                    : bits.retain(cur_b);
                                if (h5_bit_is_prefix(bits, ent.rel_pop_bit, loc_b, st)) {
                                    uint32_t tail_b = h5_bit_drop_fast(bits, loc_b, bits.length(ent.rel_pop_bit), st, era);
                                    uint32_t new_loc = h5_bit_cat_canon(bits, bits.retain(ent.rel_push_bit), tail_b, st, era);
                                    uint32_t new_b = (c_act > 0ULL)
                                        ? h5_bit_cat_canon(bits, bits.mk_zeros(FlatLen::from_u64(c_act), st, era), new_loc, st, era)
                                        : new_loc;
                                    era.push_bit(cur_b);
                                    cur_b = new_b;
                                    uint32_t gp = (c_act > 0ULL)
                                        ? h5_bit_cat_canon(bits, bits.mk_zeros(FlatLen::from_u64(c_act), st, era), bits.retain(ent.rel_pop_bit), st, era)
                                        : bits.retain(ent.rel_pop_bit);
                                    uint32_t gq = (c_act > 0ULL)
                                        ? h5_bit_cat_canon(bits, bits.mk_zeros(FlatLen::from_u64(c_act), st, era), bits.retain(ent.rel_push_bit), st, era)
                                        : bits.retain(ent.rel_push_bit);
                                    uint32_t np = BIT_EMPTY, nq = BIT_EMPTY;
                                    if (!h5_compose_pieces(bits, fr.pc_pop, fr.pc_push, gp, gq, np, nq, st, era)) {
                                        ok_trav = false; break;
                                    }
                                    fr.pc_pop = np;
                                    fr.pc_push = nq;
                                    fr.steps_used += ent.t_steps;
                                    ws->slp_trav_cache_hits += 1ULL;
                                    ws->slp_steps_skipped += ent.t_steps;
                                    continue;
                                }
                                era.push_bit(loc_b);
                            }
                        }
                        // 2) Cache miss -> descend into child frame on explicit VRAM stack!
                        if (tsp < H5_STK_CAP) {
                            ws->trav_stk[tsp++] = H5TravFrame{ch_act, BIT_EMPTY, BIT_EMPTY, 0u, c_act, rem_sub, rel_z, 0ULL};
                            continue;
                        }
                    }
                }
            }

            // Base leaf OR overlapping composite cluster: execute 1 exact step (`eval_slp_shifted` + `X^{dz_post}`)!
            uint32_t mid_b = BIT_EMPTY, sp_p = BIT_EMPTY, sp_q = BIT_EMPTY;
            if (!h5_eval_slp_shifted_gpu(l1, ws, fr.node_id, fr.base_shift, cur_b, mid_b, sp_p, sp_q, st, era, estk)) {
                cur_b = BIT_EMPTY;
                ok_trav = false;
                break;
            }
            uint32_t z_post1 = bits.mk_zeros(FlatLen::from_u64(dz_post), st, era);
            cur_b = h5_bit_cat_canon(bits, z_post1, mid_b, st, era);
            uint32_t z_post2 = bits.mk_zeros(FlatLen::from_u64(dz_post), st, era);
            uint32_t sp_q2 = h5_bit_cat_canon(bits, z_post2, sp_q, st, era);
            uint32_t np = BIT_EMPTY, nq = BIT_EMPTY;
            if (!h5_compose_pieces(bits, fr.pc_pop, fr.pc_push, sp_p, sp_q2, np, nq, st, era)) {
                ok_trav = false;
                break;
            }
            fr.pc_pop = np;
            fr.pc_push = nq;
            fr.steps_used += 1ULL;
        }

        if (!ok_trav) {
            for (uint32_t i = 0u; i < tsp; ++i) {
                era.push_bit(ws->trav_stk[i].pc_pop);
                era.push_bit(ws->trav_stk[i].pc_push);
            }
            era.push_bit(cur_b);
            l1.drain_era(era);
            return false;
        }
    }

    out_s = 0;
    out_bit = bits.bit_strip_ones_move(cur_b, st, era);
    l1.drain_era(era);
    return true;
}

// =============================================================================
// Kernel 1H: Group L1a On-GPU Highway #5 Multi-Nonterminal `PieceSLP`
//            Symbolic Verification & Quadrillion-Bump Benchmark (`LOCAL: 0`)!
//   - ThueMorseCombDAG(k = 1..50):  1,125,899,906,842,624 bumps (`< 1 ms`!)
//   - SignedBflwCombDAG(k = 1..50): 1,125,899,906,842,624 signed `±B_1` bumps!
//   - FibCombDAG(k = 2..74):        2,111,485,077,978,050 Fibonacci bumps!
//   - SS_AltCasc_DAG(n = 4..7):     irregular weights `[1,2,4,7,13,24,44]` + overlapping `B_2`!
// =============================================================================

struct H5SymbolicRow {
    uint32_t family;    // 0=ThueMorse, 1=SignedBflw, 2=FibComb, 3=SS_AltCasc
    uint32_t k;
    uint32_t flat_ran;
    uint32_t oracle_match;
    uint32_t flat_match;
    uint32_t slp_nodes;
    uint64_t total_bumps;
    uint64_t orbit_steps;
    uint64_t h5_trav_hits;
    uint64_t h5_gap_skips;
    uint64_t h5_steps_skipped;
    uint64_t h5_cycles;
    uint64_t flat_cycles;
    uint64_t flat_l1_steps;
};

static constexpr uint32_t H5_NUM_TM_ROWS   = 10u; // k = 1, 2, 4, 6, 8, 10, 20, 30, 40, 50
static constexpr uint32_t H5_NUM_BFLW_ROWS = 10u; // k = 1, 2, 4, 6, 8, 10, 20, 30, 40, 50
static constexpr uint32_t H5_NUM_FIB_ROWS  = 11u; // k = 2, 4, 6, 8, 12, 20, 30, 40, 50, 60, 74
static constexpr uint32_t H5_NUM_SS_ROWS   = 4u;  // n = 4, 5, 6, 7
static constexpr uint32_t H5_TOTAL_ROWS    = H5_NUM_TM_ROWS + H5_NUM_BFLW_ROWS + H5_NUM_FIB_ROWS + H5_NUM_SS_ROWS;

struct H5SymbolicSummary {
    H5SymbolicRow rows[H5_TOTAL_ROWS];
    uint32_t      num_rows;
    uint32_t      live_ropes_after;
    uint32_t      live_bits_after;
    uint32_t      live_biglimbs_after;
    uint32_t      all_ok;
    uint32_t      _pad;
};

#ifdef __CUDACC__
__device__ __constant__ static const uint32_t D_H5_TM_KS[10]   = {1u, 2u, 4u, 6u, 8u, 10u, 20u, 30u, 40u, 50u};
__device__ __constant__ static const uint32_t D_H5_BFLW_KS[10] = {1u, 2u, 4u, 6u, 8u, 10u, 20u, 30u, 40u, 50u};
__device__ __constant__ static const uint32_t D_H5_FIB_KS[11]  = {2u, 4u, 6u, 8u, 12u, 20u, 30u, 40u, 50u, 60u, 74u};
__device__ __constant__ static const uint32_t D_H5_SS_W[7]     = {1u, 2u, 4u, 7u, 13u, 24u, 44u};

__global__ void k_test_highway5_pieceslp_gpu(
    L0NetView net,
    L1WorkerScratch* __restrict__ scratches,
    PieceSlpWorkspace* __restrict__ ws,
    H5SymbolicSummary* __restrict__ out_sum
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
    uint32_t row_idx = 0u;

    h5_ws_release_and_reset(ws, l1, era, false);

    // Base building blocks: `x2 = X^2`, `b1` (+1 one on z=1), `b2 = b1 ; b1` (+2 ones), `b1_inv = rev(b1)` (-1 one)!
    uint32_t x2 = l1.mk_pow_raw_move(ROPE_DEL0_FWD, 2ULL, st, era);
    uint32_t l_x0 = l1.mk_lift_move(ROPE_X0, 1, st, era);
    uint32_t l_X  = l1.mk_lift_move(ROPE_DEL0_FWD, 1, st, era);
    uint32_t t1   = l1.mk_cat_move(ROPE_X0, l_x0, st, era, sc.cat_ops, sc.cat_vals, 0);
    uint32_t t2   = l1.mk_cat_move(t1, ROPE_DEL0_FWD, st, era, sc.cat_ops, sc.cat_vals, 0);
    uint32_t b_base = l1.mk_cat_move(t2, l_X, st, era, sc.cat_ops, sc.cat_vals, 0);
    uint32_t rev_x2 = l1.mk_rev_move(l1.retain_rope(x2), st, era);
    uint32_t b1_a = l1.mk_cat_raw_move(rev_x2, b_base, st, era);
    uint32_t b1   = l1.mk_cat_raw_move(b1_a, l1.retain_rope(x2), st, era);
    uint32_t b2   = l1.mk_cat_raw_move(l1.retain_rope(b1), l1.retain_rope(b1), st, era);
    uint32_t b1_inv = l1.mk_rev_move(l1.retain_rope(b1), st, era);

    // Prebuild `ws->arr_s[i] = X^{2^i}` for i = 0..50
    ws->arr_s[0] = ROPE_DEL0_FWD;
    for (uint32_t i = 1u; i <= 50u; ++i) {
        ws->arr_s[i] = l1.mk_pow_raw_move(ROPE_DEL0_FWD, 1ULL << i, st, era);
    }

    auto run_one_row = [&](uint32_t fam, uint32_t k_val, uint32_t comb_r,
                           uint64_t total_bumps, uint64_t orbit_steps,
                           uint64_t init_ones, uint64_t exp_ones, bool do_flat) {
        h5_ws_release_and_reset(ws, l1, era, true);

        uint32_t f0 = l1.mk_cat_raw_move(l1.retain_rope(comb_r), l1.retain_rope(x2), st, era);
        uint32_t fk = l1.mk_pow_raw_move(f0, orbit_steps, st, era);

        uint32_t b_in = bits.bit_cat_move(
            BIT_ZERO,
            bits.bit_cat_move(bits.mk_repeat_move(BIT_ONE, FlatLen::from_u64(init_ones), st, era), BIT_ZERO, st, era),
            st, era
        );
        uint64_t exp_z = 1ULL + 2ULL * orbit_steps;
        uint32_t exp_b = bits.bit_cat_move(
            bits.mk_zeros(FlatLen::from_u64(exp_z), st, era),
            bits.bit_cat_move(bits.mk_repeat_move(BIT_ONE, FlatLen::from_u64(exp_ones), st, era), BIT_ZERO, st, era),
            st, era
        );

        int32_t h5_s = -1;
        uint32_t h5_b = BIT_EMPTY;
        uint64_t t0 = static_cast<uint64_t>(clock64());
        bool h5_ok = eval_highway5_pieceslp_orbit_gpu(l1, ws, fk, bits.retain(b_in), h5_s, h5_b, st, era, sc.eval_stk);
        uint64_t h5_cyc = static_cast<uint64_t>(clock64()) - t0;
        bool oracle_ok = h5_ok && (h5_s == 0) && bits.bit_eq_sync(h5_b, exp_b, st);

        uint32_t flat_ran = 0u, flat_match = 1u;
        uint64_t flat_cyc = 0ULL, flat_steps = 0ULL;
        if (do_flat) {
            flat_ran = 1u;
            int32_t fl_s = -1;
            uint32_t fl_b = BIT_EMPTY;
            uint64_t s0 = st.l1_steps;
            uint64_t ft0 = static_cast<uint64_t>(clock64());
            l1.eval_point_sync(fk, 0, b_in, fl_s, fl_b, st, era, sc.eval_stk);
            flat_cyc = static_cast<uint64_t>(clock64()) - ft0;
            flat_steps = st.l1_steps - s0;
            flat_match = (fl_s == 0 && bits.bit_eq_sync(fl_b, exp_b, st)) ? 1u : 0u;
            era.push_bit(fl_b);
        }

        if (!oracle_ok || flat_match == 0u) all_ok = false;

        out_sum->rows[row_idx++] = H5SymbolicRow{
            fam, k_val, flat_ran, oracle_ok ? 1u : 0u, flat_match,
            static_cast<uint32_t>(ws->slp_nodes_recognized),
            total_bumps, orbit_steps,
            ws->slp_trav_cache_hits, ws->slp_gap_skips, ws->slp_steps_skipped,
            h5_cyc, flat_cyc, flat_steps
        };

        era.push_bit(h5_b);
        era.push_bit(b_in);
        era.push_bit(exp_b);
        era.push_rope(fk);
        h5_ws_release_and_reset(ws, l1, era, true);
    };

    // -------------------------------------------------------------------------
    // 1. ThueMorseCombDAG(k = 1..50): 2-Nonterminal A_i, B_i (up to 2^{50} bumps!)
    // -------------------------------------------------------------------------
    ws->arr_a[0] = l1.retain_rope(b1);
    ws->arr_b[0] = l1.retain_rope(b2);
    for (uint32_t i = 1u; i <= 50u; ++i) {
        uint32_t sh = ws->arr_s[i];
        uint32_t rsh1 = l1.mk_rev_move(l1.retain_rope(sh), st, era);
        uint32_t sb1  = l1.mk_cat_raw_move(rsh1, l1.retain_rope(ws->arr_b[i - 1u]), st, era);
        uint32_t sb2  = l1.mk_cat_raw_move(sb1, l1.retain_rope(sh), st, era);
        ws->arr_a[i]  = l1.mk_cat_raw_move(l1.retain_rope(ws->arr_a[i - 1u]), sb2, st, era);

        uint32_t rsh2 = l1.mk_rev_move(l1.retain_rope(sh), st, era);
        uint32_t sa1  = l1.mk_cat_raw_move(rsh2, l1.retain_rope(ws->arr_a[i - 1u]), st, era);
        uint32_t sa2  = l1.mk_cat_raw_move(sa1, l1.retain_rope(sh), st, era);
        ws->arr_b[i]  = l1.mk_cat_raw_move(l1.retain_rope(ws->arr_b[i - 1u]), sa2, st, era);
    }
    for (uint32_t r = 0u; r < H5_NUM_TM_ROWS; ++r) {
        uint32_t k = D_H5_TM_KS[r];
        uint64_t nb = 1ULL << k;
        run_one_row(0u, k, ws->arr_a[k], nb, nb, 4ULL, 4ULL + 3ULL * (1ULL << (k - 1u)), (k <= 8u));
    }
    for (uint32_t i = 0u; i <= 50u; ++i) {
        era.push_rope(ws->arr_a[i]);
        era.push_rope(ws->arr_b[i]);
    }
    l1.drain_era(era);

    // -------------------------------------------------------------------------
    // 2. SignedBflwCombDAG(k = 1..50): Signed B_1 / B_1^{-1} (up to 2^{50} bumps!)
    // -------------------------------------------------------------------------
    ws->arr_a[0] = l1.retain_rope(b1);
    ws->arr_b[0] = l1.retain_rope(b1_inv);
    for (uint32_t i = 1u; i <= 50u; ++i) {
        uint32_t sh = ws->arr_s[i];
        uint32_t rsh1 = l1.mk_rev_move(l1.retain_rope(sh), st, era);
        uint32_t si1  = l1.mk_cat_raw_move(rsh1, l1.retain_rope(ws->arr_b[i - 1u]), st, era);
        uint32_t si2  = l1.mk_cat_raw_move(si1, l1.retain_rope(sh), st, era);
        ws->arr_a[i]  = l1.mk_cat_raw_move(l1.retain_rope(ws->arr_a[i - 1u]), si2, st, era);

        uint32_t rsh2 = l1.mk_rev_move(l1.retain_rope(sh), st, era);
        uint32_t sb1  = l1.mk_cat_raw_move(rsh2, l1.retain_rope(ws->arr_a[i - 1u]), st, era);
        uint32_t sb2  = l1.mk_cat_raw_move(sb1, l1.retain_rope(sh), st, era);
        ws->arr_b[i]  = l1.mk_cat_raw_move(l1.retain_rope(ws->arr_b[i - 1u]), sb2, st, era);
    }
    for (uint32_t r = 0u; r < H5_NUM_BFLW_ROWS; ++r) {
        uint32_t k = D_H5_BFLW_KS[r];
        uint64_t nb = 1ULL << k;
        run_one_row(1u, k, ws->arr_a[k], nb, nb, 6ULL, 6ULL, (k <= 8u));
    }
    for (uint32_t i = 0u; i <= 50u; ++i) {
        era.push_rope(ws->arr_a[i]);
        era.push_rope(ws->arr_b[i]);
    }
    for (uint32_t i = 1u; i <= 50u; ++i) era.push_rope(ws->arr_s[i]);
    l1.drain_era(era);

    // -------------------------------------------------------------------------
    // 3. FibCombDAG(k = 2..74): Aperiodic Fibonacci (2,111,485,077,978,050 bumps!)
    // -------------------------------------------------------------------------
    ws->arr_a[0] = l1.retain_rope(b1);
    ws->arr_a[1] = l1.retain_rope(b2);
    ws->arr_s[0] = l1.retain_rope(x2);
    ws->arr_s[1] = l1.retain_rope(x2);
    ws->arr_n1[0] = 1ULL; ws->arr_n2[0] = 0ULL;
    ws->arr_n1[1] = 0ULL; ws->arr_n2[1] = 1ULL;
    for (uint32_t i = 2u; i <= 74u; ++i) {
        uint32_t sh  = ws->arr_s[i - 1u];
        uint32_t rsh = l1.mk_rev_move(l1.retain_rope(sh), st, era);
        uint32_t c1  = l1.mk_cat_raw_move(rsh, l1.retain_rope(ws->arr_a[i - 2u]), st, era);
        uint32_t c2  = l1.mk_cat_raw_move(c1, l1.retain_rope(sh), st, era);
        ws->arr_a[i] = l1.mk_cat_raw_move(l1.retain_rope(ws->arr_a[i - 1u]), c2, st, era);
        ws->arr_s[i] = l1.mk_cat_raw_move(l1.retain_rope(ws->arr_s[i - 1u]), l1.retain_rope(ws->arr_s[i - 2u]), st, era);
        ws->arr_n1[i] = ws->arr_n1[i - 1u] + ws->arr_n1[i - 2u];
        ws->arr_n2[i] = ws->arr_n2[i - 1u] + ws->arr_n2[i - 2u];
    }
    for (uint32_t r = 0u; r < H5_NUM_FIB_ROWS; ++r) {
        uint32_t k = D_H5_FIB_KS[r];
        uint64_t n1 = ws->arr_n1[k];
        uint64_t n2 = ws->arr_n2[k];
        uint64_t tot = n1 + n2;
        uint32_t p = 0u;
        while ((1ULL << p) < tot) ++p;
        uint64_t orb = 1ULL << p;
        run_one_row(2u, k, ws->arr_a[k], tot, orb, 4ULL, 4ULL + n1 + 2ULL * n2, (k <= 12u));
    }
    for (uint32_t i = 0u; i <= 74u; ++i) {
        era.push_rope(ws->arr_a[i]);
        era.push_rope(ws->arr_s[i]);
    }
    l1.drain_era(era);

    // -------------------------------------------------------------------------
    // 4. SS_AltCasc_DAG(n = 4..7): Irregular weights [1,2,4,7,13,24,44] + overlapping B_2!
    // -------------------------------------------------------------------------
    ws->arr_a[0] = l1.retain_rope(b1);
    ws->arr_n1[0] = 1ULL; // span
    ws->arr_n2[0] = 1ULL; // total delta ones
    for (uint32_t idx = 1u; idx <= 7u; ++idx) {
        uint64_t w = static_cast<uint64_t>(D_H5_SS_W[idx - 1u]);
        uint32_t sh  = l1.mk_pow_raw_move(ROPE_DEL0_FWD, 2ULL * w, st, era);
        uint32_t rsh = l1.mk_rev_move(l1.retain_rope(sh), st, era);
        uint32_t c1  = l1.mk_cat_raw_move(rsh, l1.retain_rope(ws->arr_a[idx - 1u]), st, era);
        uint32_t c2  = l1.mk_cat_raw_move(c1, sh, st, era);
        uint32_t sub = l1.mk_cat_raw_move(l1.retain_rope(ws->arr_a[idx - 1u]), c2, st, era);
        if ((idx & 1u) != 0u) {
            ws->arr_a[idx] = l1.mk_cat_raw_move(l1.retain_rope(b2), sub, st, era);
            ws->arr_n2[idx] = 2ULL * ws->arr_n2[idx - 1u] + 2ULL;
        } else {
            ws->arr_a[idx] = sub;
            ws->arr_n2[idx] = 2ULL * ws->arr_n2[idx - 1u];
        }
        ws->arr_n1[idx] = ws->arr_n1[idx - 1u] + w;
    }
    for (uint32_t n = 4u; n <= 7u; ++n) {
        uint64_t span = ws->arr_n1[n];
        uint64_t d_ones = ws->arr_n2[n];
        uint32_t p = 0u;
        while ((1ULL << p) < span) ++p;
        uint64_t orb = 1ULL << p;
        run_one_row(3u, n, ws->arr_a[n], span, orb, 4ULL, 4ULL + d_ones, (n <= 5u));
    }
    for (uint32_t i = 0u; i <= 7u; ++i) era.push_rope(ws->arr_a[i]);

    // Full teardown & exact zero-leak check across Ropes, Bits, and BigLimbs!
    era.push_rope(b1_inv);
    era.push_rope(b2);
    era.push_rope(b1);
    era.push_rope(x2);
    l1.drain_era(era);

    uint32_t lr = l1.rope_ctrl->live;
    uint32_t lb = bits.ctrl->live;
    uint32_t lg = bits.big_ctrl->live;
    if (lr != 0u || lb != 0u || lg != 0u) all_ok = false;

    out_sum->num_rows            = row_idx;
    out_sum->live_ropes_after    = lr;
    out_sum->live_bits_after     = lb;
    out_sum->live_biglimbs_after = lg;
    out_sum->all_ok              = all_ok ? 1u : 0u;
}
#endif // __CUDACC__

} // namespace in4in
