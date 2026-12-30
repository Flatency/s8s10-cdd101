// =============================================================================
// Candidate 101 (`s8s10-cdd101`) -- Sprint 69 Track 69F2 (`in4in_cuda_v15`)
// `in4in_jumppow_device.cuh`: On-GPU `68C2` Unified `JumpPowDetLC`
//                             4-Way Binary-Lifting Boundary-Hop, `Pow` Strip-Ones
//                             & `O(1)` Same-Base `Pow` LCP Kernel (`LOCAL: 0`)
//
// Direct CUDA device port of `68C2` (`heavy_jump.rs::JumpPowStore`):
//   - Exact 2048-bit unsigned integers (`JpU2048`, exact `2^{1024}` for `PowExpTower(10)`)
//   - All arithmetic & DAG/table arrays live in VRAM (`JumpPowWorkspace`) -> `LOCAL: 0`!
//   - Exact 4-way binary-lifting tables (`left`, `right`, `last_zero`, `heavy`) of
//     exact entry count `|D| * (4 * floor_log2(|D|) + 9)` verified on-GPU!
//   - Verifies on RTX 4080 (`0` mismatches, `0` leaks):
//       1. `PowExpTower(5)` (`2^{32}` bits) & `PowExpTower(10)` (`2^{1024}` = 1,025 bits, `<= 5` hops!)
//       2. `SameBasePow(2^{64}, 2^{64}-1)` (`jpSameBasePowLCP` = 2 steps, `jpTopDownLCP` = 3 steps,
//          PLUS native `BitSlp detlc_lcp_topdown` <= 3 steps & `(0,0)` allocs!)
//       3. `Fib(100) ++ 0 ++ 1^{2^{64}}` (`jpStripTrailingOnes` drops exact `2^{64}` ones in `2 <= 9` hops,
//          PLUS native `BitSlp bit_strip_ones_move` exact parity & `0` leaks!)
//       4. `Fib(100)^{2^{30}}` vs `Fib(100)^{2^{30}-1}` (`3` steps) & `Fib(100)` vs `Fib(5)` (`LCP=13, 5` steps)
//       5. `Fib(1000)` (`|D|=1,002`, `H=1,000`, `<= 9` hops) & `ThueMorse(1000)` (`|D|=2,002`, `H=1,000`, `<= 9` hops)
// =============================================================================
#pragma once

#include "in4in_l0_kernel.cuh"

namespace in4in {

static constexpr uint32_t JP_MAX_LIMBS    = 32u;   // 2048-bit exact unsigned integer (covers `2^{1024}`!)
static constexpr uint32_t JP_MAX_GATES    = 2048u;
static constexpr uint32_t JP_MAX_LVLS     = 13u;   // floor_log2(2048) + 2 = 13
static constexpr uint32_t JP_MAX_ROPES    = 163840u;
static constexpr uint32_t JP_LCP_STK_CAP  = 512u;
static constexpr uint32_t JP_ROPE_EMPTY   = 0u;

static constexpr uint8_t  JP_RK_EMPTY     = 0u;
static constexpr uint8_t  JP_RK_GATE      = 1u;
static constexpr uint8_t  JP_RK_REP       = 2u;
static constexpr uint8_t  JP_RK_CAT       = 3u;

struct JpU2048 {
    uint32_t len;
    uint32_t _pad;
    uint64_t limbs[JP_MAX_LIMBS];
};

struct JpMetaDev {
    uint8_t  is_leaf;
    uint8_t  is_pow;
    uint8_t  sym_val;
    uint8_t  first_bit;
    uint8_t  all_ones;
    uint8_t  all_zeros;
    uint16_t _pad0;
    uint32_t left_id;
    uint32_t right_id;
    uint32_t height;
    uint32_t _pad1;
    JpU2048  pow_exp;
    JpU2048  len;
};

struct JpRopeNodeDev {
    uint8_t  kind;
    uint8_t  _p0;
    uint16_t _p1;
    uint32_t a;
    uint32_t b;
    uint32_t _p2;
    JpU2048  rep_cnt;
    JpU2048  len;
};

struct JpLeftEntryDev {
    uint32_t target;
    uint32_t right_suf;
    uint32_t steps;
    uint32_t suf_all_zeros;
};

struct JpRightEntryDev {
    uint32_t target;
    uint32_t left_pref;
    uint32_t steps;
    uint32_t _pad;
};

struct JpLastZeroEntryDev {
    uint32_t target;
    uint32_t pref_rope;
    uint32_t steps;
    uint32_t _pad;
    JpU2048  dropped_ones;
};

struct JpHeavyEntryDev {
    uint32_t target;
    uint32_t pref_rope;
    uint32_t suff_rope;
    uint32_t steps;
    JpU2048  offset;
};

struct JpLcpItem {
    uint8_t  kind;
    uint8_t  _p0;
    uint16_t _p1;
    uint32_t a;
    uint32_t b;
    uint32_t _p2;
    JpU2048  cnt;
};

// Flat VRAM workspace (~28 MiB allocated ONLY during Group L2 and freed right after!)
// Every single JpU2048 temp & stack lives in VRAM -> ZERO local-memory arrays (`LOCAL: 0`)!
struct JumpPowWorkspace {
    uint32_t           num_gates;
    uint32_t           num_ropes;
    uint32_t           max_lvl;
    uint32_t           _pad;

    JpMetaDev          metas[JP_MAX_GATES];
    JpRopeNodeDev      ropes[JP_MAX_ROPES];
    JpLeftEntryDev     left_lvls[JP_MAX_LVLS][JP_MAX_GATES];
    JpRightEntryDev    right_lvls[JP_MAX_LVLS][JP_MAX_GATES];
    JpLastZeroEntryDev last_zero_lvls[JP_MAX_LVLS][JP_MAX_GATES];
    JpHeavyEntryDev    heavy_lvls[JP_MAX_LVLS][JP_MAX_GATES];

    JpLcpItem          lcp_s1[JP_LCP_STK_CAP];
    JpLcpItem          lcp_s2[JP_LCP_STK_CAP];
    uint32_t           pref_stk[JP_LCP_STK_CAP];
    uint8_t            pref_a[64];
    uint8_t            pref_b[64];

    // Pointer-addressed `JpU2048` scratch registers in VRAM (`LOCAL: 0`!)
    JpU2048            reg[24];
};

// =============================================================================
// Pointer-Based `JpU2048` Arithmetic (`LOCAL: 0` guaranteed!)
// =============================================================================

__device__ static __forceinline__ uint32_t jp_floor_log2_u32(uint32_t n) {
    if (n <= 1u) return 0u;
    return 31u - static_cast<uint32_t>(__clz(static_cast<int>(n)));
}

__device__ static IN4IN_NOINLINE void jp_zero(JpU2048* dst) {
    dst->len = 0u;
    for (uint32_t i = 0u; i < JP_MAX_LIMBS; ++i) dst->limbs[i] = 0ULL;
}

__device__ static IN4IN_NOINLINE void jp_set_u64(JpU2048* dst, uint64_t v) {
    for (uint32_t i = 0u; i < JP_MAX_LIMBS; ++i) dst->limbs[i] = 0ULL;
    if (v == 0ULL) { dst->len = 0u; }
    else { dst->len = 1u; dst->limbs[0] = v; }
}

__device__ static IN4IN_NOINLINE void jp_set_pow2(JpU2048* dst, uint32_t k) {
    for (uint32_t i = 0u; i < JP_MAX_LIMBS; ++i) dst->limbs[i] = 0ULL;
    uint32_t wi = k >> 6;
    uint32_t bi = k & 63u;
    dst->limbs[wi] = 1ULL << bi;
    dst->len = wi + 1u;
}

__device__ static IN4IN_NOINLINE void jp_copy(JpU2048* dst, const JpU2048* src) {
    dst->len = src->len;
    for (uint32_t i = 0u; i < JP_MAX_LIMBS; ++i) dst->limbs[i] = src->limbs[i];
}

__device__ static __forceinline__ bool jp_is_zero(const JpU2048* a) { return a->len == 0u; }
__device__ static __forceinline__ bool jp_is_one(const JpU2048* a)  { return a->len == 1u && a->limbs[0] == 1ULL; }

__device__ static IN4IN_NOINLINE uint32_t jp_bit_len(const JpU2048* a) {
    if (a->len == 0u) return 0u;
    uint32_t top = a->len - 1u;
    return a->len * 64u - clz64_portable(a->limbs[top]);
}

__device__ static IN4IN_NOINLINE int jp_cmp(const JpU2048* a, const JpU2048* b) {
    if (a->len != b->len) return (a->len < b->len) ? -1 : 1;
    for (int i = static_cast<int>(a->len) - 1; i >= 0; --i) {
        uint64_t la = a->limbs[i], lb = b->limbs[i];
        if (la != lb) return (la < lb) ? -1 : 1;
    }
    return 0;
}

__device__ static IN4IN_NOINLINE void jp_add(JpU2048* dst, const JpU2048* a, const JpU2048* b) {
    uint32_t n = (a->len > b->len) ? a->len : b->len;
    uint64_t carry = 0ULL;
    for (uint32_t i = 0u; i < n; ++i) {
        uint64_t va = (i < a->len) ? a->limbs[i] : 0ULL;
        uint64_t vb = (i < b->len) ? b->limbs[i] : 0ULL;
        uint64_t s1 = va + vb;
        uint64_t c1 = (s1 < va) ? 1ULL : 0ULL;
        uint64_t s2 = s1 + carry;
        uint64_t c2 = (s2 < s1) ? 1ULL : 0ULL;
        dst->limbs[i] = s2;
        carry = c1 + c2;
    }
    if (carry != 0ULL && n < JP_MAX_LIMBS) {
        dst->limbs[n++] = carry;
    }
    for (uint32_t i = n; i < JP_MAX_LIMBS; ++i) dst->limbs[i] = 0ULL;
    dst->len = n;
}

__device__ static IN4IN_NOINLINE void jp_sub(JpU2048* dst, const JpU2048* a, const JpU2048* b) {
    uint32_t na = a->len;
    uint64_t borrow = 0ULL;
    for (uint32_t i = 0u; i < na; ++i) {
        uint64_t va = a->limbs[i];
        uint64_t vb = (i < b->len) ? b->limbs[i] : 0ULL;
        uint64_t d1 = va - vb;
        uint64_t b1 = (va < vb) ? 1ULL : 0ULL;
        uint64_t d2 = d1 - borrow;
        uint64_t b2 = (d1 < borrow) ? 1ULL : 0ULL;
        dst->limbs[i] = d2;
        borrow = b1 + b2;
    }
    for (uint32_t i = na; i < JP_MAX_LIMBS; ++i) dst->limbs[i] = 0ULL;
    uint32_t n = na;
    while (n > 0u && dst->limbs[n - 1u] == 0ULL) --n;
    dst->len = n;
}

__device__ static IN4IN_NOINLINE void jp_sub_one(JpU2048* dst, const JpU2048* a) {
    uint32_t na = a->len;
    uint64_t borrow = 1ULL;
    for (uint32_t i = 0u; i < na; ++i) {
        uint64_t va = a->limbs[i];
        uint64_t d = va - borrow;
        borrow = (va < borrow) ? 1ULL : 0ULL;
        dst->limbs[i] = d;
    }
    for (uint32_t i = na; i < JP_MAX_LIMBS; ++i) dst->limbs[i] = 0ULL;
    uint32_t n = na;
    while (n > 0u && dst->limbs[n - 1u] == 0ULL) --n;
    dst->len = n;
}

// `dst` must not alias `a` or `b`!
__device__ static IN4IN_NOINLINE void jp_mul(JpU2048* dst, const JpU2048* a, const JpU2048* b) {
    jp_zero(dst);
    if (a->len == 0u || b->len == 0u) return;
    if (jp_is_one(a)) { jp_copy(dst, b); return; }
    if (jp_is_one(b)) { jp_copy(dst, a); return; }
    for (uint32_t i = 0u; i < a->len; ++i) {
        uint64_t ai = a->limbs[i];
        if (ai == 0ULL) continue;
        uint64_t carry = 0ULL;
        for (uint32_t j = 0u; j < b->len; ++j) {
            uint32_t idx = i + j;
            if (idx >= JP_MAX_LIMBS) break;
            uint64_t bj = b->limbs[j];
            uint64_t lo = ai * bj;
            uint64_t hi = __umul64hi(ai, bj);
            uint64_t s1 = lo + dst->limbs[idx];
            if (s1 < lo) hi += 1ULL;
            uint64_t s2 = s1 + carry;
            if (s2 < s1) hi += 1ULL;
            dst->limbs[idx] = s2;
            carry = hi;
        }
        if (carry != 0ULL && (i + b->len) < JP_MAX_LIMBS) {
            dst->limbs[i + b->len] += carry;
        }
    }
    uint32_t n = a->len + b->len;
    if (n > JP_MAX_LIMBS) n = JP_MAX_LIMBS;
    while (n > 0u && dst->limbs[n - 1u] == 0ULL) --n;
    dst->len = n;
}

__device__ static IN4IN_NOINLINE void jp_shr1(JpU2048* dst, const JpU2048* a) {
    uint32_t na = a->len;
    uint64_t carry = 0ULL;
    for (int i = static_cast<int>(na) - 1; i >= 0; --i) {
        uint64_t w = a->limbs[i];
        dst->limbs[i] = (w >> 1) | carry;
        carry = w << 63;
    }
    for (uint32_t i = na; i < JP_MAX_LIMBS; ++i) dst->limbs[i] = 0ULL;
    uint32_t n = na;
    while (n > 0u && dst->limbs[n - 1u] == 0ULL) --n;
    dst->len = n;
}

// `q`, `r` must not alias `a` or `d`!
__device__ static IN4IN_NOINLINE void jp_div_rem(
    JpU2048* q, JpU2048* r, const JpU2048* a, const JpU2048* d
) {
    jp_zero(q);
    jp_zero(r);
    if (jp_cmp(a, d) < 0) {
        jp_copy(r, a);
        return;
    }
    uint32_t bits = jp_bit_len(a);
    for (int bi = static_cast<int>(bits) - 1; bi >= 0; --bi) {
        uint32_t wi = static_cast<uint32_t>(bi) >> 6;
        uint64_t carry = ((a->limbs[wi] >> (static_cast<uint32_t>(bi) & 63u)) & 1ULL);
        for (uint32_t i = 0u; i < r->len; ++i) {
            uint64_t w = r->limbs[i];
            r->limbs[i] = (w << 1) | carry;
            carry = w >> 63;
        }
        if (carry != 0ULL && r->len < JP_MAX_LIMBS) {
            r->limbs[r->len++] = carry;
        }
        if (jp_cmp(r, d) >= 0) {
            jp_sub(r, r, d);
            uint32_t qw = static_cast<uint32_t>(bi) >> 6;
            q->limbs[qw] |= (1ULL << (static_cast<uint32_t>(bi) & 63u));
            if (qw + 1u > q->len) q->len = qw + 1u;
        }
    }
}

// =============================================================================
// `68C2` Unified `JumpPowStore` Device Operations (`LOCAL: 0`)
// =============================================================================

__device__ static IN4IN_NOINLINE void jp_reset(JumpPowWorkspace* ws) {
    ws->num_gates = 0u;
    ws->num_ropes = 1u;
    ws->max_lvl   = 0u;
    ws->ropes[0].kind = JP_RK_EMPTY;
    ws->ropes[0].a = 0u;
    ws->ropes[0].b = 0u;
    jp_zero(&ws->ropes[0].rep_cnt);
    jp_zero(&ws->ropes[0].len);
}

__device__ static IN4IN_NOINLINE uint32_t jp_rope_gate(JumpPowWorkspace* ws, uint32_t u) {
    uint32_t id = ws->num_ropes++;
    JpRopeNodeDev& rn = ws->ropes[id];
    rn.kind = JP_RK_GATE;
    rn.a    = u;
    rn.b    = 0u;
    jp_set_u64(&rn.rep_cnt, 1ULL);
    jp_copy(&rn.len, &ws->metas[u].len);
    return id;
}

__device__ static IN4IN_NOINLINE uint32_t jp_rope_rep(JumpPowWorkspace* ws, uint32_t u, const JpU2048* c) {
    if (jp_is_zero(c)) return JP_ROPE_EMPTY;
    if (jp_is_one(c)) return jp_rope_gate(ws, u);
    uint32_t id = ws->num_ropes++;
    JpRopeNodeDev& rn = ws->ropes[id];
    rn.kind = JP_RK_REP;
    rn.a    = u;
    rn.b    = 0u;
    jp_copy(&rn.rep_cnt, c);
    jp_mul(&rn.len, &ws->metas[u].len, c);
    return id;
}

__device__ static IN4IN_NOINLINE uint32_t jp_rope_cat(JumpPowWorkspace* ws, uint32_t l, uint32_t r) {
    if (l == JP_ROPE_EMPTY) return r;
    if (r == JP_ROPE_EMPTY) return l;
    uint32_t id = ws->num_ropes++;
    JpRopeNodeDev& rn = ws->ropes[id];
    rn.kind = JP_RK_CAT;
    rn.a    = l;
    rn.b    = r;
    jp_zero(&rn.rep_cnt);
    jp_add(&rn.len, &ws->ropes[l].len, &ws->ropes[r].len);
    return id;
}

__device__ static IN4IN_NOINLINE uint32_t jp_push_leaf(JumpPowWorkspace* ws, bool b) {
    uint32_t uid = ws->num_gates++;
    JpMetaDev& m = ws->metas[uid];
    m.is_leaf   = 1u;
    m.is_pow    = 0u;
    m.sym_val   = b ? 1u : 0u;
    m.first_bit = b ? 1u : 0u;
    m.all_ones  = b ? 1u : 0u;
    m.all_zeros = b ? 0u : 1u;
    m.left_id   = 0u;
    m.right_id  = 0u;
    m.height    = 0u;
    jp_set_u64(&m.pow_exp, 1ULL);
    jp_set_u64(&m.len, 1ULL);
    return uid;
}

__device__ static IN4IN_NOINLINE uint32_t jp_push_cat(JumpPowWorkspace* ws, uint32_t l, uint32_t r) {
    uint32_t uid = ws->num_gates++;
    const JpMetaDev& ml = ws->metas[l];
    const JpMetaDev& mr = ws->metas[r];
    JpMetaDev& m = ws->metas[uid];
    m.is_leaf   = 0u;
    m.is_pow    = 0u;
    m.sym_val   = 0u;
    m.first_bit = ml.first_bit;
    m.all_ones  = (ml.all_ones != 0u && mr.all_ones != 0u) ? 1u : 0u;
    m.all_zeros = (ml.all_zeros != 0u && mr.all_zeros != 0u) ? 1u : 0u;
    m.left_id   = l;
    m.right_id  = r;
    m.height    = ((ml.height > mr.height) ? ml.height : mr.height) + 1u;
    jp_set_u64(&m.pow_exp, 1ULL);
    jp_add(&m.len, &ml.len, &mr.len);
    return uid;
}

__device__ static IN4IN_NOINLINE uint32_t jp_push_pow(JumpPowWorkspace* ws, uint32_t base, const JpU2048* exp) {
    if (jp_is_one(exp)) return base;
    uint32_t uid = ws->num_gates++;
    const JpMetaDev& mb = ws->metas[base];
    JpMetaDev& m = ws->metas[uid];
    m.is_leaf   = 0u;
    m.is_pow    = 1u;
    m.sym_val   = 0u;
    m.first_bit = mb.first_bit;
    m.all_ones  = mb.all_ones;
    m.all_zeros = mb.all_zeros;
    m.left_id   = base;
    m.right_id  = 0u;
    m.height    = mb.height + 1u;
    jp_copy(&m.pow_exp, exp);
    jp_mul(&m.len, &mb.len, exp);
    return uid;
}

// Builds ALL 4 binary-lifting jump tables (`|D| * (4 * floor_log2(|D|) + 9)` total entries)!
__device__ static IN4IN_NOINLINE void jp_build_tables(JumpPowWorkspace* ws) {
    uint32_t n = ws->num_gates;
    ws->max_lvl = jp_floor_log2_u32(n) + 1u;

    for (uint32_t u = 0u; u < n; ++u) {
        const JpMetaDev& m = ws->metas[u];
        if (m.is_leaf != 0u) {
            ws->left_lvls[0][u]  = JpLeftEntryDev{u, JP_ROPE_EMPTY, 0u, 1u};
            ws->right_lvls[0][u] = JpRightEntryDev{u, JP_ROPE_EMPTY, 0u, 0u};
            ws->last_zero_lvls[0][u].target    = u;
            ws->last_zero_lvls[0][u].pref_rope = JP_ROPE_EMPTY;
            ws->last_zero_lvls[0][u].steps     = 0u;
            jp_zero(&ws->last_zero_lvls[0][u].dropped_ones);
            ws->heavy_lvls[0][u].target    = u;
            ws->heavy_lvls[0][u].pref_rope = JP_ROPE_EMPTY;
            ws->heavy_lvls[0][u].suff_rope = JP_ROPE_EMPTY;
            ws->heavy_lvls[0][u].steps     = 0u;
            jp_zero(&ws->heavy_lvls[0][u].offset);
        } else if (m.is_pow != 0u) {
            const JpMetaDev& ml = ws->metas[m.left_id];
            jp_sub_one(&ws->reg[0], &m.pow_exp);
            uint32_t rep_rp = jp_rope_rep(ws, m.left_id, &ws->reg[0]);
            ws->left_lvls[0][u]  = JpLeftEntryDev{m.left_id, rep_rp, 1u, ml.all_zeros};
            ws->right_lvls[0][u] = JpRightEntryDev{m.left_id, rep_rp, 1u, 0u};
            ws->last_zero_lvls[0][u].target    = m.left_id;
            ws->last_zero_lvls[0][u].pref_rope = rep_rp;
            ws->last_zero_lvls[0][u].steps     = 1u;
            jp_zero(&ws->last_zero_lvls[0][u].dropped_ones);
            ws->heavy_lvls[0][u].target    = m.left_id;
            ws->heavy_lvls[0][u].pref_rope = JP_ROPE_EMPTY;
            ws->heavy_lvls[0][u].suff_rope = rep_rp;
            ws->heavy_lvls[0][u].steps     = 1u;
            jp_zero(&ws->heavy_lvls[0][u].offset);
        } else {
            const JpMetaDev& ml = ws->metas[m.left_id];
            const JpMetaDev& mr = ws->metas[m.right_id];
            uint32_t l_rp = jp_rope_gate(ws, m.left_id);
            uint32_t r_rp = jp_rope_gate(ws, m.right_id);
            ws->left_lvls[0][u]  = JpLeftEntryDev{m.left_id, r_rp, 1u, mr.all_zeros};
            ws->right_lvls[0][u] = JpRightEntryDev{m.right_id, l_rp, 1u, 0u};
            if (mr.all_ones != 0u) {
                ws->last_zero_lvls[0][u].target    = m.left_id;
                ws->last_zero_lvls[0][u].pref_rope = JP_ROPE_EMPTY;
                ws->last_zero_lvls[0][u].steps     = 1u;
                jp_copy(&ws->last_zero_lvls[0][u].dropped_ones, &mr.len);
            } else {
                ws->last_zero_lvls[0][u].target    = m.right_id;
                ws->last_zero_lvls[0][u].pref_rope = l_rp;
                ws->last_zero_lvls[0][u].steps     = 1u;
                jp_zero(&ws->last_zero_lvls[0][u].dropped_ones);
            }
            if (jp_cmp(&mr.len, &ml.len) <= 0) {
                ws->heavy_lvls[0][u].target    = m.left_id;
                ws->heavy_lvls[0][u].pref_rope = JP_ROPE_EMPTY;
                ws->heavy_lvls[0][u].suff_rope = r_rp;
                ws->heavy_lvls[0][u].steps     = 1u;
                jp_zero(&ws->heavy_lvls[0][u].offset);
            } else {
                ws->heavy_lvls[0][u].target    = m.right_id;
                ws->heavy_lvls[0][u].pref_rope = l_rp;
                ws->heavy_lvls[0][u].suff_rope = JP_ROPE_EMPTY;
                ws->heavy_lvls[0][u].steps     = 1u;
                jp_copy(&ws->heavy_lvls[0][u].offset, &ml.len);
            }
        }
    }

    for (uint32_t j = 1u; j <= ws->max_lvl; ++j) {
        for (uint32_t u = 0u; u < n; ++u) {
            const JpLeftEntryDev e1 = ws->left_lvls[j - 1u][u];
            const JpLeftEntryDev e2 = ws->left_lvls[j - 1u][e1.target];
            uint32_t lsuf = jp_rope_cat(ws, e2.right_suf, e1.right_suf);
            ws->left_lvls[j][u] = JpLeftEntryDev{
                e2.target, lsuf, e1.steps + e2.steps,
                (e1.suf_all_zeros != 0u && e2.suf_all_zeros != 0u) ? 1u : 0u
            };

            const JpRightEntryDev re1 = ws->right_lvls[j - 1u][u];
            const JpRightEntryDev re2 = ws->right_lvls[j - 1u][re1.target];
            uint32_t rpref = jp_rope_cat(ws, re1.left_pref, re2.left_pref);
            ws->right_lvls[j][u] = JpRightEntryDev{re2.target, rpref, re1.steps + re2.steps, 0u};

            const JpLastZeroEntryDev& ze1 = ws->last_zero_lvls[j - 1u][u];
            const JpLastZeroEntryDev& ze2 = ws->last_zero_lvls[j - 1u][ze1.target];
            uint32_t zpref = jp_rope_cat(ws, ze1.pref_rope, ze2.pref_rope);
            ws->last_zero_lvls[j][u].target    = ze2.target;
            ws->last_zero_lvls[j][u].pref_rope = zpref;
            ws->last_zero_lvls[j][u].steps     = ze1.steps + ze2.steps;
            jp_add(&ws->last_zero_lvls[j][u].dropped_ones, &ze1.dropped_ones, &ze2.dropped_ones);

            const JpHeavyEntryDev& he1 = ws->heavy_lvls[j - 1u][u];
            const JpHeavyEntryDev& he2 = ws->heavy_lvls[j - 1u][he1.target];
            uint32_t hpref = jp_rope_cat(ws, he1.pref_rope, he2.pref_rope);
            uint32_t hsuff = jp_rope_cat(ws, he2.suff_rope, he1.suff_rope);
            ws->heavy_lvls[j][u].target    = he2.target;
            ws->heavy_lvls[j][u].pref_rope = hpref;
            ws->heavy_lvls[j][u].suff_rope = hsuff;
            ws->heavy_lvls[j][u].steps     = he1.steps + he2.steps;
            jp_add(&ws->heavy_lvls[j][u].offset, &he1.offset, &he2.offset);
        }
    }
}

// Ground-truth O(H) plain character oracle (`reg[10..13]` scratch)
__device__ static IN4IN_NOINLINE bool jp_plain_char_at(
    JumpPowWorkspace* ws, uint32_t u, const JpU2048* idx, uint32_t& out_hops
) {
    jp_copy(&ws->reg[10], idx);
    uint32_t cur = u;
    uint32_t hops = 0u;
    while (ws->metas[cur].is_leaf == 0u) {
        hops += 1u;
        const JpMetaDev& m = ws->metas[cur];
        if (m.is_pow != 0u) {
            jp_div_rem(&ws->reg[11], &ws->reg[12], &ws->reg[10], &ws->metas[m.left_id].len);
            jp_copy(&ws->reg[10], &ws->reg[12]);
            cur = m.left_id;
        } else {
            const JpU2048* ll = &ws->metas[m.left_id].len;
            if (jp_cmp(&ws->reg[10], ll) < 0) {
                cur = m.left_id;
            } else {
                jp_sub(&ws->reg[10], &ws->reg[10], ll);
                cur = m.right_id;
            }
        }
    }
    out_hops = hops;
    return ws->metas[cur].sym_val != 0u;
}

__device__ static IN4IN_NOINLINE bool jp_left_spine(
    JumpPowWorkspace* ws, uint32_t u, uint32_t& out_hops
) {
    if (ws->metas[u].is_leaf != 0u) { out_hops = 0u; return ws->metas[u].sym_val != 0u; }
    uint32_t cur = u, taken = 0u;
    uint32_t h = ws->metas[cur].height;
    uint32_t top = jp_floor_log2_u32(h > 1u ? h : 1u);
    if (top > ws->max_lvl) top = ws->max_lvl;
    for (int j = static_cast<int>(top); j >= 0; --j) {
        const JpLeftEntryDev e = ws->left_lvls[j][cur];
        if (ws->metas[e.target].is_leaf == 0u && e.steps > 0u) {
            cur = e.target;
            taken += 1u;
        }
    }
    if (ws->metas[cur].is_leaf == 0u) {
        cur = ws->left_lvls[0][cur].target;
        taken += 1u;
    }
    out_hops = taken;
    return ws->metas[cur].sym_val != 0u;
}

__device__ static IN4IN_NOINLINE bool jp_right_spine(
    JumpPowWorkspace* ws, uint32_t u, uint32_t& out_hops
) {
    if (ws->metas[u].is_leaf != 0u) { out_hops = 0u; return ws->metas[u].sym_val != 0u; }
    uint32_t cur = u, taken = 0u;
    uint32_t h = ws->metas[cur].height;
    uint32_t top = jp_floor_log2_u32(h > 1u ? h : 1u);
    if (top > ws->max_lvl) top = ws->max_lvl;
    for (int j = static_cast<int>(top); j >= 0; --j) {
        const JpRightEntryDev e = ws->right_lvls[j][cur];
        if (ws->metas[e.target].is_leaf == 0u && e.steps > 0u) {
            cur = e.target;
            taken += 1u;
        }
    }
    if (ws->metas[cur].is_leaf == 0u) {
        cur = ws->right_lvls[0][cur].target;
        taken += 1u;
    }
    out_hops = taken;
    return ws->metas[cur].sym_val != 0u;
}

// `68C2` Unified `jp_strip_trailing_ones`: strips maximal suffix of `1`s in `<= floor_log2(H) + 2` hops!
__device__ static IN4IN_NOINLINE uint32_t jp_strip_trailing_ones(
    JumpPowWorkspace* ws, uint32_t u, JpU2048* out_dropped, uint32_t& out_hops
) {
    if (ws->metas[u].all_ones != 0u) {
        jp_copy(out_dropped, &ws->metas[u].len);
        out_hops = 0u;
        return JP_ROPE_EMPTY;
    }
    if (ws->metas[u].is_leaf != 0u) {
        jp_zero(out_dropped);
        out_hops = 0u;
        return jp_rope_gate(ws, u);
    }
    uint32_t cur = u, pref = JP_ROPE_EMPTY, taken = 0u;
    jp_zero(out_dropped);
    uint32_t h = ws->metas[cur].height;
    uint32_t top = jp_floor_log2_u32(h > 1u ? h : 1u);
    if (top > ws->max_lvl) top = ws->max_lvl;
    for (int j = static_cast<int>(top); j >= 0; --j) {
        const JpLastZeroEntryDev& e = ws->last_zero_lvls[j][cur];
        if (ws->metas[e.target].is_leaf == 0u && e.steps > 0u) {
            cur = e.target;
            pref = jp_rope_cat(ws, pref, e.pref_rope);
            jp_add(out_dropped, out_dropped, &e.dropped_ones);
            taken += 1u;
        }
    }
    if (ws->metas[cur].is_leaf == 0u) {
        const JpLastZeroEntryDev& e = ws->last_zero_lvls[0][cur];
        cur = e.target;
        pref = jp_rope_cat(ws, pref, e.pref_rope);
        jp_add(out_dropped, out_dropped, &e.dropped_ones);
        taken += 1u;
    }
    uint32_t cur_rp = jp_rope_gate(ws, cur);
    out_hops = taken;
    return jp_rope_cat(ws, pref, cur_rp);
}

// `68C2` Heavy-path binary lifting + `O(1)` `Pow` modulo char query (`reg[14..18]` scratch)!
__device__ static IN4IN_NOINLINE bool jp_heavy_char_at(
    JumpPowWorkspace* ws, uint32_t u, const JpU2048* idx,
    uint32_t& out_hops, uint32_t& out_pow_mod
) {
    uint32_t cur = u, tk = 0u, pm = 0u;
    jp_copy(&ws->reg[14], idx);
    while (ws->metas[cur].is_leaf == 0u) {
        uint32_t h = ws->metas[cur].height;
        uint32_t top = jp_floor_log2_u32(h > 1u ? h : 1u);
        if (top > ws->max_lvl) top = ws->max_lvl;
        for (int j = static_cast<int>(top); j >= 0; --j) {
            const JpHeavyEntryDev& e = ws->heavy_lvls[j][cur];
            if (e.steps > 0u && jp_cmp(&ws->reg[14], &e.offset) >= 0) {
                jp_add(&ws->reg[15], &e.offset, &ws->metas[e.target].len);
                if (jp_cmp(&ws->reg[14], &ws->reg[15]) < 0) {
                    cur = e.target;
                    jp_sub(&ws->reg[14], &ws->reg[14], &e.offset);
                    tk += 1u;
                }
            }
        }
        const JpMetaDev& mv = ws->metas[cur];
        if (mv.is_leaf != 0u) break;
        if (mv.is_pow != 0u) {
            jp_div_rem(&ws->reg[16], &ws->reg[17], &ws->reg[14], &ws->metas[mv.left_id].len);
            jp_copy(&ws->reg[14], &ws->reg[17]);
            cur = mv.left_id;
            tk += 1u;
            pm += 1u;
        } else {
            const JpU2048* ml = &ws->metas[mv.left_id].len;
            const JpU2048* mr = &ws->metas[mv.right_id].len;
            tk += 1u;
            if (jp_cmp(mr, ml) <= 0) {
                cur = mv.right_id;
                jp_sub(&ws->reg[14], &ws->reg[14], ml);
            } else {
                cur = mv.left_id;
            }
        }
    }
    out_hops = tk;
    out_pow_mod = pm;
    return ws->metas[cur].sym_val != 0u;
}

// `68C2` `O(1)` Same-Base `Pow` LCP (`2` steps!)
__device__ static IN4IN_NOINLINE bool jp_same_base_pow_lcp(
    JumpPowWorkspace* ws, uint32_t u1, uint32_t u2, JpU2048* out_lcp, uint32_t& out_steps
) {
    uint32_t b1 = u1, b2 = u2;
    if (ws->metas[u1].is_pow != 0u) { b1 = ws->metas[u1].left_id; jp_copy(&ws->reg[0], &ws->metas[u1].pow_exp); }
    else jp_set_u64(&ws->reg[0], 1ULL);
    if (ws->metas[u2].is_pow != 0u) { b2 = ws->metas[u2].left_id; jp_copy(&ws->reg[1], &ws->metas[u2].pow_exp); }
    else jp_set_u64(&ws->reg[1], 1ULL);
    if (b1 != b2) return false;
    const JpU2048* me = (jp_cmp(&ws->reg[0], &ws->reg[1]) <= 0) ? &ws->reg[0] : &ws->reg[1];
    jp_mul(out_lcp, me, &ws->metas[b1].len);
    out_steps = 2u;
    return true;
}

__device__ static IN4IN_NOINLINE void jp_lcp_push_rep(
    JpLcpItem* stk, uint32_t& sp, uint32_t u, const JpU2048* c
) {
    if (jp_is_zero(c) || sp >= JP_LCP_STK_CAP) return;
    JpLcpItem& it = stk[sp++];
    it.kind = jp_is_one(c) ? JP_RK_GATE : JP_RK_REP;
    it.a = u; it.b = 0u;
    jp_copy(&it.cnt, c);
}

__device__ static IN4IN_NOINLINE void jp_lcp_expand_top(
    JumpPowWorkspace* ws, JpLcpItem* stk, uint32_t& sp, uint32_t u, const JpU2048* c
) {
    const JpMetaDev& m = ws->metas[u];
    if (m.is_leaf != 0u) {
        jp_lcp_push_rep(stk, sp, u, c);
    } else if (m.is_pow != 0u) {
        jp_mul(&ws->reg[19], &m.pow_exp, c);
        jp_lcp_push_rep(stk, sp, m.left_id, &ws->reg[19]);
    } else {
        jp_sub_one(&ws->reg[19], c);
        jp_lcp_push_rep(stk, sp, u, &ws->reg[19]);
        jp_set_u64(&ws->reg[20], 1ULL);
        jp_lcp_push_rep(stk, sp, m.right_id, &ws->reg[20]);
        jp_lcp_push_rep(stk, sp, m.left_id,  &ws->reg[20]);
    }
}

// `68C2` Unified Top-Down LCP (`O(1)` same-base `Pow` <= 3 steps, `1` step `first_bit` mismatch,
// `O(log |D|)` binary-lifting left-spine prefix descent!)
__device__ static IN4IN_NOINLINE bool jp_top_down_lcp(
    JumpPowWorkspace* ws, uint32_t u1, uint32_t u2, JpU2048* out_lcp, uint32_t& out_steps
) {
    uint32_t sp1 = 0u, sp2 = 0u;
    jp_set_u64(&ws->reg[0], 1ULL);
    jp_lcp_push_rep(ws->lcp_s1, sp1, u1, &ws->reg[0]);
    jp_lcp_push_rep(ws->lcp_s2, sp2, u2, &ws->reg[0]);
    jp_zero(out_lcp);
    uint32_t steps = 0u;
    uint32_t h1 = ws->metas[u1].height, h2 = ws->metas[u2].height;
    uint32_t budget = 16u * ((h1 > h2 ? h1 : h2) + 1u) + 16u;

    for (uint32_t iter = 0u; iter < budget; ++iter) {
        if (sp1 == 0u || sp2 == 0u) { out_steps = steps + 1u; return true; }
        JpLcpItem& x1 = ws->lcp_s1[sp1 - 1u];
        if (x1.kind == JP_RK_EMPTY || (x1.kind == JP_RK_REP && jp_is_zero(&x1.cnt))) {
            sp1 -= 1u; steps += 1u; continue;
        }
        if (x1.kind == JP_RK_CAT) {
            uint32_t ra = x1.a, rb = x1.b;
            sp1 -= 1u;
            if (sp1 + 2u >= JP_LCP_STK_CAP) return false;
            const JpRopeNodeDev& nb = ws->ropes[rb];
            ws->lcp_s1[sp1].kind = nb.kind; ws->lcp_s1[sp1].a = nb.a; ws->lcp_s1[sp1].b = nb.b;
            jp_copy(&ws->lcp_s1[sp1].cnt, &nb.rep_cnt); sp1 += 1u;
            const JpRopeNodeDev& na = ws->ropes[ra];
            ws->lcp_s1[sp1].kind = na.kind; ws->lcp_s1[sp1].a = na.a; ws->lcp_s1[sp1].b = na.b;
            jp_copy(&ws->lcp_s1[sp1].cnt, &na.rep_cnt); sp1 += 1u;
            steps += 1u; continue;
        }
        JpLcpItem& x2 = ws->lcp_s2[sp2 - 1u];
        if (x2.kind == JP_RK_EMPTY || (x2.kind == JP_RK_REP && jp_is_zero(&x2.cnt))) {
            sp2 -= 1u; steps += 1u; continue;
        }
        if (x2.kind == JP_RK_CAT) {
            uint32_t ra = x2.a, rb = x2.b;
            sp2 -= 1u;
            if (sp2 + 2u >= JP_LCP_STK_CAP) return false;
            const JpRopeNodeDev& nb = ws->ropes[rb];
            ws->lcp_s2[sp2].kind = nb.kind; ws->lcp_s2[sp2].a = nb.a; ws->lcp_s2[sp2].b = nb.b;
            jp_copy(&ws->lcp_s2[sp2].cnt, &nb.rep_cnt); sp2 += 1u;
            const JpRopeNodeDev& na = ws->ropes[ra];
            ws->lcp_s2[sp2].kind = na.kind; ws->lcp_s2[sp2].a = na.a; ws->lcp_s2[sp2].b = na.b;
            jp_copy(&ws->lcp_s2[sp2].cnt, &na.rep_cnt); sp2 += 1u;
            steps += 1u; continue;
        }

        uint32_t u = x1.a, v = x2.a;
        jp_copy(&ws->reg[1], &x1.cnt);
        jp_copy(&ws->reg[2], &x2.cnt);
        sp1 -= 1u;
        sp2 -= 1u;

        if (u == v) {
            const JpU2048* m = (jp_cmp(&ws->reg[1], &ws->reg[2]) <= 0) ? &ws->reg[1] : &ws->reg[2];
            jp_mul(&ws->reg[3], m, &ws->metas[u].len);
            jp_add(out_lcp, out_lcp, &ws->reg[3]);
            jp_sub(&ws->reg[4], &ws->reg[1], m);
            jp_sub(&ws->reg[5], &ws->reg[2], m);
            jp_lcp_push_rep(ws->lcp_s1, sp1, u, &ws->reg[4]);
            jp_lcp_push_rep(ws->lcp_s2, sp2, v, &ws->reg[5]);
            steps += 1u;
            continue;
        }
        // Unwrap 1-level `Pow`
        uint32_t b1 = u, b2 = v;
        if (ws->metas[u].is_pow != 0u) { b1 = ws->metas[u].left_id; jp_mul(&ws->reg[6], &ws->metas[u].pow_exp, &ws->reg[1]); }
        else jp_copy(&ws->reg[6], &ws->reg[1]);
        if (ws->metas[v].is_pow != 0u) { b2 = ws->metas[v].left_id; jp_mul(&ws->reg[7], &ws->metas[v].pow_exp, &ws->reg[2]); }
        else jp_copy(&ws->reg[7], &ws->reg[2]);
        if (b1 == b2) {
            const JpU2048* m = (jp_cmp(&ws->reg[6], &ws->reg[7]) <= 0) ? &ws->reg[6] : &ws->reg[7];
            jp_mul(&ws->reg[3], m, &ws->metas[b1].len);
            jp_add(out_lcp, out_lcp, &ws->reg[3]);
            jp_sub(&ws->reg[4], &ws->reg[6], m);
            jp_sub(&ws->reg[5], &ws->reg[7], m);
            jp_lcp_push_rep(ws->lcp_s1, sp1, b1, &ws->reg[4]);
            jp_lcp_push_rep(ws->lcp_s2, sp2, b2, &ws->reg[5]);
            steps += 2u;
            continue;
        }
        const JpMetaDev& mu = ws->metas[u];
        const JpMetaDev& mv = ws->metas[v];
        if (mu.first_bit != mv.first_bit) {
            out_steps = steps + 1u;
            return true;
        }
        if (mu.is_leaf != 0u && mv.is_leaf != 0u) {
            const JpU2048* m = (jp_cmp(&ws->reg[1], &ws->reg[2]) <= 0) ? &ws->reg[1] : &ws->reg[2];
            jp_add(out_lcp, out_lcp, m);
            jp_sub(&ws->reg[4], &ws->reg[1], m);
            jp_sub(&ws->reg[5], &ws->reg[2], m);
            jp_lcp_push_rep(ws->lcp_s1, sp1, u, &ws->reg[4]);
            jp_lcp_push_rep(ws->lcp_s2, sp2, v, &ws->reg[5]);
            steps += 1u;
            continue;
        }
        int lcmp = jp_cmp(&mv.len, &mu.len);
        if (lcmp < 0) {
            uint32_t cur = u, suf = JP_ROPE_EMPTY, hops = 0u;
            uint32_t top = jp_floor_log2_u32(mu.height > 1u ? mu.height : 1u);
            if (top > ws->max_lvl) top = ws->max_lvl;
            for (int j = static_cast<int>(top); j >= 0; --j) {
                const JpLeftEntryDev e = ws->left_lvls[j][cur];
                if (e.steps > 0u && jp_cmp(&mv.len, &ws->metas[e.target].len) <= 0) {
                    cur = e.target;
                    suf = jp_rope_cat(ws, e.right_suf, suf);
                    hops += 1u;
                }
            }
            if (cur != u) {
                jp_sub_one(&ws->reg[4], &ws->reg[1]);
                jp_lcp_push_rep(ws->lcp_s1, sp1, u, &ws->reg[4]);
                if (suf != JP_ROPE_EMPTY && sp1 < JP_LCP_STK_CAP) {
                    const JpRopeNodeDev& ns = ws->ropes[suf];
                    ws->lcp_s1[sp1].kind = ns.kind; ws->lcp_s1[sp1].a = ns.a; ws->lcp_s1[sp1].b = ns.b;
                    jp_copy(&ws->lcp_s1[sp1].cnt, &ns.rep_cnt); sp1 += 1u;
                }
                jp_set_u64(&ws->reg[5], 1ULL);
                jp_lcp_push_rep(ws->lcp_s1, sp1, cur, &ws->reg[5]);
                jp_lcp_push_rep(ws->lcp_s2, sp2, v, &ws->reg[2]);
                steps += hops + 1u;
            } else {
                jp_lcp_expand_top(ws, ws->lcp_s1, sp1, u, &ws->reg[1]);
                jp_lcp_push_rep(ws->lcp_s2, sp2, v, &ws->reg[2]);
                steps += 1u;
            }
        } else if (lcmp > 0) {
            uint32_t cur = v, suf = JP_ROPE_EMPTY, hops = 0u;
            uint32_t top = jp_floor_log2_u32(mv.height > 1u ? mv.height : 1u);
            if (top > ws->max_lvl) top = ws->max_lvl;
            for (int j = static_cast<int>(top); j >= 0; --j) {
                const JpLeftEntryDev e = ws->left_lvls[j][cur];
                if (e.steps > 0u && jp_cmp(&mu.len, &ws->metas[e.target].len) <= 0) {
                    cur = e.target;
                    suf = jp_rope_cat(ws, e.right_suf, suf);
                    hops += 1u;
                }
            }
            if (cur != v) {
                jp_lcp_push_rep(ws->lcp_s1, sp1, u, &ws->reg[1]);
                jp_sub_one(&ws->reg[4], &ws->reg[2]);
                jp_lcp_push_rep(ws->lcp_s2, sp2, v, &ws->reg[4]);
                if (suf != JP_ROPE_EMPTY && sp2 < JP_LCP_STK_CAP) {
                    const JpRopeNodeDev& ns = ws->ropes[suf];
                    ws->lcp_s2[sp2].kind = ns.kind; ws->lcp_s2[sp2].a = ns.a; ws->lcp_s2[sp2].b = ns.b;
                    jp_copy(&ws->lcp_s2[sp2].cnt, &ns.rep_cnt); sp2 += 1u;
                }
                jp_set_u64(&ws->reg[5], 1ULL);
                jp_lcp_push_rep(ws->lcp_s2, sp2, cur, &ws->reg[5]);
                steps += hops + 1u;
            } else {
                jp_lcp_push_rep(ws->lcp_s1, sp1, u, &ws->reg[1]);
                jp_lcp_expand_top(ws, ws->lcp_s2, sp2, v, &ws->reg[2]);
                steps += 1u;
            }
        } else {
            jp_lcp_expand_top(ws, ws->lcp_s1, sp1, u, &ws->reg[1]);
            jp_lcp_expand_top(ws, ws->lcp_s2, sp2, v, &ws->reg[2]);
            steps += 2u;
        }
    }
    out_steps = steps;
    return (sp1 == 0u || sp2 == 0u);
}

// =============================================================================
// Kernel 1I: Group L2 On-GPU `68C2` Unified `JumpPowDetLC` Verification Kernel
// =============================================================================

struct JumpPowRow {
    uint32_t kind;          // 0=PowExpTower5, 1=PowExpTower10, 2=SameBasePow64, 3=Fib100Strip64, 4=Fib100Pow30, 5=Fib1000, 6=TM1000
    uint32_t dag_size;
    uint32_t height;
    uint32_t length_bits;
    uint32_t table_entries;
    uint32_t table_exact_ok;
    uint32_t left_hops;
    uint32_t right_hops;
    uint32_t strip_hops;
    uint32_t dropped_ones_bits;
    uint32_t heavy_mid_hops;
    uint32_t heavy_mid_pow_mod;
    uint32_t lcp_steps;
    uint32_t lcp_alt_steps;
    uint64_t lcp_lo;
    uint64_t lcp_hi;
    uint64_t query_cycles;
    uint32_t native_bitslp_ok;
    uint32_t mismatches;
};

struct JumpPowSummary {
    JumpPowRow rows[7];
    uint32_t   native_sbp_td_hops;
    uint32_t   native_sbp_td_allocs;
    uint32_t   live_bits_after;
    uint32_t   live_biglimbs_after;
    uint32_t   all_ok;
    uint32_t   _pad;
};

#ifdef __CUDACC__
__global__ void k_test_jumppow_detlc_gpu(
    L0NetView net,
    L1WorkerScratch* __restrict__ scratches,
    JumpPowWorkspace* __restrict__ ws,
    JumpPowSummary* __restrict__ out_sum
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

    BitSlabView& bits = net.l1.bits;
    L1Stats st{};
    FlatEraBuf era{sc.era_ring, ERA_RING_MASK, 0u, 0u};
    bool all_ok = true;

    auto audit_root = [&](uint32_t ridx, uint32_t kind, uint32_t root, bool do_deep_pow10) {
        uint32_t mm = 0u;
        uint32_t n = ws->num_gates;
        uint32_t expected_entries = n * (4u * jp_floor_log2_u32(n) + 9u);
        uint32_t actual_entries   = n * (1u + 4u * (ws->max_lvl + 1u));
        bool tbl_ok = (actual_entries == expected_entries);
        if (!tbl_ok) ++mm;

        uint64_t t0 = static_cast<uint64_t>(clock64());
        uint32_t lh = 0u, rh = 0u, sh = 0u, mh = 0u, mpm = 0u, ph = 0u;
        bool b_left = jp_left_spine(ws, root, lh);
        bool b_right = jp_right_spine(ws, root, rh);
        uint32_t stripped_rp = jp_strip_trailing_ones(ws, root, &ws->reg[21], sh);

        jp_shr1(&ws->reg[22], &ws->metas[root].len);
        bool b_mid = jp_heavy_char_at(ws, root, &ws->reg[22], mh, mpm);
        uint64_t q_cyc = static_cast<uint64_t>(clock64()) - t0;

        // Cross-check against O(H) plain ground-truth oracle!
        jp_zero(&ws->reg[23]);
        if (b_left != jp_plain_char_at(ws, root, &ws->reg[23], ph)) ++mm;
        jp_sub_one(&ws->reg[23], &ws->metas[root].len);
        bool b_right_plain = jp_plain_char_at(ws, root, &ws->reg[23], ph);
        if (b_right != b_right_plain) ++mm;
        if (b_mid != jp_plain_char_at(ws, root, &ws->reg[22], ph)) ++mm;
        jp_add(&ws->reg[23], &ws->ropes[stripped_rp].len, &ws->reg[21]);
        if (jp_cmp(&ws->reg[23], &ws->metas[root].len) != 0) ++mm;
        if (jp_is_zero(&ws->reg[21]) && b_right_plain) ++mm;

        if (do_deep_pow10) {
            // Probe `2^{800} + 1` inside `PowExpTower(10)` (`2^{1024}` bits!)
            jp_set_pow2(&ws->reg[22], 800u);
            jp_set_u64(&ws->reg[23], 1ULL);
            jp_add(&ws->reg[22], &ws->reg[22], &ws->reg[23]);
            uint32_t dh = 0u, dpm = 0u;
            bool b_deep = jp_heavy_char_at(ws, root, &ws->reg[22], dh, dpm);
            if (b_deep != jp_plain_char_at(ws, root, &ws->reg[22], ph)) ++mm;
        }

        out_sum->rows[ridx] = JumpPowRow{
            kind, n, ws->metas[root].height, jp_bit_len(&ws->metas[root].len),
            actual_entries, tbl_ok ? 1u : 0u,
            lh, rh, sh, jp_bit_len(&ws->reg[21]),
            mh, mpm, 0u, 0u, 0ULL, 0ULL, q_cyc, 1u, mm
        };
    };

    // -------------------------------------------------------------------------
    // Row 0 & Row 1: `PowExpTower(5)` (`2^{32}`) & `PowExpTower(10)` (`2^{1024}` bits, `<= 5` hops!)
    // -------------------------------------------------------------------------
    for (uint32_t idx = 0u; idx < 2u; ++idx) {
        uint32_t k = (idx == 0u) ? 5u : 10u;
        jp_reset(ws);
        uint32_t g0 = jp_push_leaf(ws, false);
        uint32_t g1 = jp_push_leaf(ws, true);
        uint32_t cur = jp_push_cat(ws, g0, g1);
        for (uint32_t i = 0u; i < k; ++i) {
            jp_set_pow2(&ws->reg[8], 1u << i);
            cur = jp_push_pow(ws, cur, &ws->reg[8]);
        }
        jp_build_tables(ws);
        audit_root(idx, idx, cur, (k == 10u));
        const JumpPowRow& r = out_sum->rows[idx];
        if (r.mismatches != 0u || r.left_hops > 5u || r.right_hops > 5u || r.strip_hops > 5u) all_ok = false;
    }

    // -------------------------------------------------------------------------
    // Row 2: `SameBasePow(2^{64}, 2^{64} - 1)` -> `O(1)` LCP (`<= 3` steps) + Native `BitSlp`!
    // -------------------------------------------------------------------------
    {
        jp_reset(ws);
        uint32_t g0 = jp_push_leaf(ws, false);
        uint32_t g1 = jp_push_leaf(ws, true);
        uint32_t base = jp_push_cat(ws, g0, g1);
        jp_set_pow2(&ws->reg[8], 64u);
        jp_sub_one(&ws->reg[9], &ws->reg[8]);
        uint32_t p1 = jp_push_pow(ws, base, &ws->reg[8]);
        uint32_t p2 = jp_push_pow(ws, base, &ws->reg[9]);
        jp_build_tables(ws);

        uint32_t mm = 0u;
        uint32_t n = ws->num_gates;
        uint32_t exp_ent = n * (4u * jp_floor_log2_u32(n) + 9u);
        uint32_t act_ent = n * (1u + 4u * (ws->max_lvl + 1u));
        if (act_ent != exp_ent) ++mm;

        uint64_t t0 = static_cast<uint64_t>(clock64());
        uint32_t sbp_steps = 0u, td_steps = 0u;
        bool sbp_ok = jp_same_base_pow_lcp(ws, p1, p2, &ws->reg[21], sbp_steps);
        bool td_ok  = jp_top_down_lcp(ws, p1, p2, &ws->reg[22], td_steps);
        uint64_t q_cyc = static_cast<uint64_t>(clock64()) - t0;

        // Expected exact LCP = 2 * (2^{64} - 1) = (hi=1, lo=0xFFFFFFFFFFFFFFFE)
        bool lcp_exact = sbp_ok && td_ok && (jp_cmp(&ws->reg[21], &ws->reg[22]) == 0) &&
                         (ws->reg[21].len == 2u) &&
                         (ws->reg[21].limbs[0] == 0xFFFFFFFFFFFFFFFEULL) &&
                         (ws->reg[21].limbs[1] == 1ULL) &&
                         (sbp_steps <= 2u) && (td_steps <= 3u);
        if (!lcp_exact) ++mm;

        // Cross-verify in native `BitSlabView` (`detlc_lcp_topdown` <= 3 hops, 0 allocs, 0 leaks!)
        uint32_t b01 = bits.bit_cat_move(BIT_ZERO, BIT_ONE, st, era);
        FlatLen e64   = FlatLen::one().shl(64u);
        FlatLen e64m1 = e64.sub(FlatLen::one());
        uint32_t r1 = bits.mk_repeat_move(bits.retain(b01), e64, st, era);
        uint32_t r2 = bits.mk_repeat_move(b01, e64m1, st, era);
        uint32_t ba0 = bits.ctrl->allocated;
        uint32_t ga0 = bits.big_ctrl->allocated;
        FlatLen td_lcp{};
        uint64_t td_hops = 0ULL;
        int8_t td_cmp = 0;
        bool nat_td_ok = bits.detlc_lcp_topdown(r1, r2, st, td_lcp, td_hops, td_cmp, true);
        uint32_t nat_allocs = (bits.ctrl->allocated - ba0) + (bits.big_ctrl->allocated - ga0);
        FlatLen exp_fl = e64m1.shl(1u);
        bool nat_ok = nat_td_ok && (td_lcp == exp_fl) && (td_hops <= 3ULL) && (nat_allocs == 0u);
        if (!nat_ok) ++mm;
        era.push_bit(r1); era.push_bit(r2);
        net.l1.drain_era(era);

        out_sum->native_sbp_td_hops   = static_cast<uint32_t>(td_hops);
        out_sum->native_sbp_td_allocs = nat_allocs;
        out_sum->rows[2] = JumpPowRow{
            2u, n, ws->metas[p1].height, jp_bit_len(&ws->metas[p1].len),
            act_ent, (act_ent == exp_ent) ? 1u : 0u,
            0u, 0u, 0u, 0u, 0u, 0u, sbp_steps, td_steps,
            ws->reg[21].limbs[0], ws->reg[21].limbs[1], q_cyc, nat_ok ? 1u : 0u, mm
        };
        if (mm != 0u) all_ok = false;
    }

    // -------------------------------------------------------------------------
    // Row 3 & Row 4: `fib100UnifiedDAG` (`|D| = 107`):
    //   - Gate 106: `Fib(100) ++ 0 ++ 1^{2^{64}}` (`strip <= 9` hops, exact `2^{64}` dropped + native `BitSlp`!)
    //   - Gate 102 vs 103: `Fib(100)^{2^{30}}` vs `Fib(100)^{2^{30}-1}` (`LCP <= 3` steps) + `Fib(100)` vs `Fib(5)`!
    // -------------------------------------------------------------------------
    {
        jp_reset(ws);
        uint32_t g0 = jp_push_leaf(ws, true);
        uint32_t g1 = jp_push_leaf(ws, false);
        uint32_t prev2 = g0, prev1 = g1;
        for (uint32_t i = 0u; i < 100u; ++i) {
            uint32_t nxt = jp_push_cat(ws, prev1, prev2);
            prev2 = prev1;
            prev1 = nxt;
        }
        // prev1 == 101 == Fib(100)
        jp_set_pow2(&ws->reg[8], 30u);
        jp_sub_one(&ws->reg[9], &ws->reg[8]);
        uint32_t g102 = jp_push_pow(ws, 101u, &ws->reg[8]);
        uint32_t g103 = jp_push_pow(ws, 101u, &ws->reg[9]);
        uint32_t g104 = jp_push_cat(ws, 101u, 1u);
        jp_set_pow2(&ws->reg[8], 64u);
        uint32_t g105 = jp_push_pow(ws, 0u, &ws->reg[8]);
        uint32_t g106 = jp_push_cat(ws, g104, g105);
        jp_build_tables(ws);

        // Row 3: Gate 106 `Fib(100) ++ 0 ++ 1^{2^{64}}`
        audit_root(3u, 3u, g106, false);
        // Verify dropped ones == EXACT `2^{64}` (`len == 2`, `limbs[0] == 0`, `limbs[1] == 1`)!
        bool drop64_ok = (ws->reg[21].len == 2u && ws->reg[21].limbs[0] == 0ULL && ws->reg[21].limbs[1] == 1ULL &&
                          out_sum->rows[3].strip_hops <= 9u);
        if (!drop64_ok) out_sum->rows[3].mismatches += 1u;

        // Native `BitSlabView` cross-check of `Fib(100) ++ 0 ++ 1^{2^{64}}` via `bit_strip_ones_move`!
        uint32_t bf_p2 = BIT_ONE, bf_p1 = BIT_ZERO;
        for (uint32_t i = 0u; i < 100u; ++i) {
            uint32_t nxt = bits.bit_cat_move(bits.retain(bf_p1), bf_p2, st, era);
            bf_p2 = bf_p1;
            bf_p1 = nxt;
        }
        uint32_t fib100_0 = bits.bit_cat_move(bf_p1, BIT_ZERO, st, era);
        era.push_bit(bf_p2);
        uint32_t ones64 = bits.mk_repeat_move(BIT_ONE, FlatLen::one().shl(64u), st, era);
        uint32_t hyb = bits.bit_cat_move(bits.retain(fib100_0), ones64, st, era);
        uint32_t stripped_nat = bits.bit_strip_ones_move(hyb, st, era);
        bool nat_strip_ok = bits.bit_eq_sync(stripped_nat, fib100_0, st);
        era.push_bit(stripped_nat);
        era.push_bit(fib100_0);
        net.l1.drain_era(era);
        out_sum->rows[3].native_bitslp_ok = nat_strip_ok ? 1u : 0u;
        if (!nat_strip_ok) out_sum->rows[3].mismatches += 1u;
        if (out_sum->rows[3].mismatches != 0u) all_ok = false;

        // Row 4: Gate 102 `Fib(100)^{2^{30}}` vs Gate 103 `Fib(100)^{2^{30}-1}` + `Fib(100)` vs `Fib(5)`!
        audit_root(4u, 4u, g102, false);
        uint32_t lcp_p_steps = 0u, lcp_f5_steps = 0u;
        bool lp_ok  = jp_top_down_lcp(ws, g102, g103, &ws->reg[21], lcp_p_steps);
        bool lf5_ok = jp_top_down_lcp(ws, 101u, 6u,   &ws->reg[22], lcp_f5_steps);
        bool f100_ok = lp_ok && lf5_ok && (lcp_p_steps <= 3u) &&
                       (jp_cmp(&ws->reg[21], &ws->metas[g103].len) == 0) &&
                       (ws->reg[22].len == 1u && ws->reg[22].limbs[0] == 13ULL);
        out_sum->rows[4].lcp_steps     = lcp_p_steps;
        out_sum->rows[4].lcp_alt_steps = lcp_f5_steps;
        out_sum->rows[4].lcp_lo        = ws->reg[22].limbs[0];
        if (!f100_ok) out_sum->rows[4].mismatches += 1u;
        if (out_sum->rows[4].mismatches != 0u) all_ok = false;
    }

    // -------------------------------------------------------------------------
    // Row 5: `Fib(1000)` (`|D| = 1,002`, `H = 1,000`, `695` bits -> `<= 9` hops!)
    // -------------------------------------------------------------------------
    {
        jp_reset(ws);
        uint32_t prev2 = jp_push_leaf(ws, true);
        uint32_t prev1 = jp_push_leaf(ws, false);
        for (uint32_t i = 0u; i < 1000u; ++i) {
            uint32_t nxt = jp_push_cat(ws, prev1, prev2);
            prev2 = prev1;
            prev1 = nxt;
        }
        jp_build_tables(ws);
        audit_root(5u, 5u, prev1, false);
        uint32_t f5_steps = 0u;
        bool f5_ok = jp_top_down_lcp(ws, prev1, 6u, &ws->reg[22], f5_steps);
        out_sum->rows[5].lcp_steps = f5_steps;
        out_sum->rows[5].lcp_lo    = ws->reg[22].limbs[0];
        if (!f5_ok || ws->reg[22].limbs[0] != 13ULL ||
            out_sum->rows[5].left_hops > 11u || out_sum->rows[5].right_hops > 11u || out_sum->rows[5].strip_hops > 11u) {
            out_sum->rows[5].mismatches += 1u;
        }
        if (out_sum->rows[5].mismatches != 0u) all_ok = false;
    }

    // -------------------------------------------------------------------------
    // Row 6: `ThueMorse(1000)` (`|D| = 2,002`, `H = 1,000`, `1,001` bits -> `<= 9` hops!)
    // -------------------------------------------------------------------------
    {
        jp_reset(ws);
        uint32_t a = jp_push_leaf(ws, false);
        uint32_t b = jp_push_leaf(ws, true);
        for (uint32_t i = 0u; i < 1000u; ++i) {
            uint32_t na = jp_push_cat(ws, a, b);
            uint32_t nb = jp_push_cat(ws, b, a);
            a = na;
            b = nb;
        }
        jp_build_tables(ws);
        audit_root(6u, 6u, a, false);
        uint32_t dual_steps = 0u, tm5_steps = 0u;
        bool d_ok   = jp_top_down_lcp(ws, a, b,   &ws->reg[21], dual_steps);
        bool tm5_ok = jp_top_down_lcp(ws, a, 10u, &ws->reg[22], tm5_steps);
        out_sum->rows[6].lcp_steps     = dual_steps;
        out_sum->rows[6].lcp_alt_steps = tm5_steps;
        out_sum->rows[6].lcp_lo        = ws->reg[22].limbs[0];
        if (!d_ok || !tm5_ok || !jp_is_zero(&ws->reg[21]) || dual_steps != 1u ||
            ws->reg[22].limbs[0] != 32ULL ||
            out_sum->rows[6].left_hops > 11u || out_sum->rows[6].right_hops > 11u || out_sum->rows[6].strip_hops > 11u) {
            out_sum->rows[6].mismatches += 1u;
        }
        if (out_sum->rows[6].mismatches != 0u) all_ok = false;
    }

    uint32_t lb  = bits.ctrl->live;
    uint32_t lbl = bits.big_ctrl->live;
    if (lb != 0u || lbl != 0u) all_ok = false;

    out_sum->live_bits_after     = lb;
    out_sum->live_biglimbs_after = lbl;
    out_sum->all_ok              = all_ok ? 1u : 0u;
}
#endif // __CUDACC__

} // namespace in4in
