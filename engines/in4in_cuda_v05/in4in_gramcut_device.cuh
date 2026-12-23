// =============================================================================
// Candidate 101 (`s8s10-cdd101`) -- Sprint 50 Track 50F
// `in4in_gramcut_device.cuh`: Stackless Fixed-Slab CUDA Device + Host
//                             `RankWordDAG` (`max_ts + 1` + `RwAff` `O(1)`
//                             `top_aff`/`z_aff` Affine Shifts) & `GramCut_Q`
//                             (`ROPE_TAG_N1` + `SENT_BIT` + Exact Barrier Split
//                              + Iterative `cmp_slices` + `k=1` Fallback) (v0.5)
//
// Mathematical Soundness Grounding (100% Machine-Checked Lean 4.24.0):
//   - Track 47C (`LocalRankSoundnessAndGramCut.lean`):
//     `theorem_maxTs_beta_high_ray_exact`, `theorem_maxTs_ln_high_ray_exact`,
//     `onlineRankReuse_preserves_all_PN_trichotomies`, `theorem_hier_gramCut_trichotomy_sound`.
//   - Track 48C (`CanonicalQuotientGramCut.lean`):
//     `topAffWord_append`, `topAffWord_inv`, `zAffWord_append`, `zAffWord_inv`,
//     `theorem_top_affine_shift_exact`, `theorem_zero_run_affine_shift_exact`,
//     `theorem_quotient_gramCut_trichotomy_exact`.
//
// GPU Engineering Invariants:
//   - 0 bytes added to ANY of the 11 existing GPU POD structs!
//   - Compact power-of-2 fixed-slab POD structs (`static_assert` verified!):
//     `RwNodeSlot=16B`, `RwAffSlot=16B`, `GramRopeSlot=32B`, `GramSegSlot=32B`,
//     `GcEpochSlot=8B`, `GramMemoSlot=16B`, `GcEqMemoSlot=64B`, `GcK1MemoSlot=32B`,
//     `GcWordOrdSlot=16B`, `L0RwSlot=8B`, `L0BkRwSlot=32B`.
//   - ZERO dynamic device `malloc`, ZERO recursion (all stacks preallocated in VRAM),
//     strict O(1) epoch reset, SM 8.9 CTA-scoped lock-free DAG reads + L1-cached (`__ldca`)
//     single-owner `GramCut_Q` tables + TTAS backoff locks!
// =============================================================================
#pragma once

#include <cstring>
#include "in4in_abi.cuh"

namespace in4in {

// =============================================================================
// SM 8.9 (Ada) CTA-Scoped Synchronization & L1-Cached (`__ldca`) Load Helpers
// `k_in4in_full_device_reduce` executes strictly in 1 CTA (`<<<1, 32>>>`) on 1 SM:
//   - CTA-scoped acquire/release + `__threadfence_block()` stay inside the 128 KB SM L1!
//   - Explicit `__ldca` overrides `-Xptxas -dlcm=cg` ONLY for single-owner `GramCut_Q`
//     & write-once `RankWordDAG` tables, keeping hot ropes/memos/stacks in L1 (~30 cyc)!
// =============================================================================

__host__ __device__ __forceinline__ void gc_fence_cta() {
#ifdef __CUDA_ARCH__
    __threadfence_block();
#endif
}

__host__ __device__ __forceinline__ uint32_t gc_ld_rlx_cta_u32(const uint32_t* p) {
#ifdef __CUDA_ARCH__
    uint32_t v;
    asm volatile("ld.relaxed.cta.u32 %0, [%1];" : "=r"(v) : "l"(p));
    return v;
#else
    return *p;
#endif
}

__host__ __device__ __forceinline__ void gc_st_rel_cta_u32(uint32_t* p, uint32_t v) {
#ifdef __CUDA_ARCH__
    asm volatile("st.release.cta.u32 [%0], %1;" :: "l"(p), "r"(v) : "memory");
#else
    *p = v;
#endif
}

__host__ __device__ __forceinline__ uint32_t gc_cas_cta_u32(uint32_t* p, uint32_t cmp, uint32_t val) {
#ifdef __CUDA_ARCH__
    return atomicCAS_block(p, cmp, val);
#else
    uint32_t old = *p;
    if (old == cmp) *p = val;
    return old;
#endif
}

__host__ __device__ __forceinline__ uint32_t gc_exch_cta_u32(uint32_t* p, uint32_t val) {
#ifdef __CUDA_ARCH__
    return atomicExch_block(p, val);
#else
    uint32_t old = *p;
    *p = val;
    return old;
#endif
}

__host__ __device__ __forceinline__ uint64_t gc_ld_acq_cta_u64(const uint64_t* p) {
#ifdef __CUDA_ARCH__
    unsigned long long v;
    asm volatile("ld.acquire.cta.u64 %0, [%1];" : "=l"(v) : "l"(p) : "memory");
    return static_cast<uint64_t>(v);
#else
    return *p;
#endif
}

__host__ __device__ __forceinline__ void gc_st_rel_cta_u64(uint64_t* p, uint64_t v) {
#ifdef __CUDA_ARCH__
    unsigned long long vv = static_cast<unsigned long long>(v);
    asm volatile("st.release.cta.u64 [%0], %1;" :: "l"(p), "l"(vv) : "memory");
#else
    *p = v;
#endif
}

__host__ __device__ __forceinline__ uint16_t gc_ld_ca_u16(const uint16_t* p) {
#ifdef __CUDA_ARCH__
    return __ldca(p);
#else
    return *p;
#endif
}

__host__ __device__ __forceinline__ uint32_t gc_ld_ca_u32(const uint32_t* p) {
#ifdef __CUDA_ARCH__
    return __ldca(p);
#else
    return *p;
#endif
}

__host__ __device__ __forceinline__ uint64_t gc_ld_ca_u64(const uint64_t* p) {
#ifdef __CUDA_ARCH__
    return static_cast<uint64_t>(__ldca(reinterpret_cast<const unsigned long long*>(p)));
#else
    return *p;
#endif
}

template <typename T>
__host__ __device__ __forceinline__ T gc_ld_ca_8(const T* p) {
#ifdef __CUDA_ARCH__
    unsigned long long v = __ldca(reinterpret_cast<const unsigned long long*>(p));
    T out;
    memcpy(&out, &v, 8);
    return out;
#else
    return *p;
#endif
}

template <typename T>
__host__ __device__ __forceinline__ T gc_ld_ca_16(const T* p) {
#ifdef __CUDA_ARCH__
    uint4 v = __ldca(reinterpret_cast<const uint4*>(p));
    T out;
    memcpy(&out, &v, 16);
    return out;
#else
    return *p;
#endif
}

template <typename T>
__host__ __device__ __forceinline__ T gc_ld_ca_32(const T* p) {
#ifdef __CUDA_ARCH__
    const uint4* q = reinterpret_cast<const uint4*>(p);
    uint4 v0 = __ldca(q);
    uint4 v1 = __ldca(q + 1);
    T out;
    memcpy(reinterpret_cast<char*>(&out),      &v0, 16);
    memcpy(reinterpret_cast<char*>(&out) + 16, &v1, 16);
    return out;
#else
    return *p;
#endif
}

template <typename T>
__host__ __device__ __forceinline__ T gc_ld_ca_48(const T* p) {
#ifdef __CUDA_ARCH__
    const uint4* q = reinterpret_cast<const uint4*>(p);
    uint4 v0 = __ldca(q);
    uint4 v1 = __ldca(q + 1);
    uint4 v2 = __ldca(q + 2);
    T out;
    memcpy(reinterpret_cast<char*>(&out),      &v0, 16);
    memcpy(reinterpret_cast<char*>(&out) + 16, &v1, 16);
    memcpy(reinterpret_cast<char*>(&out) + 32, &v2, 16);
    return out;
#else
    return *p;
#endif
}

template <typename T>
__host__ __device__ __forceinline__ T gc_ld_ca_64(const T* p) {
#ifdef __CUDA_ARCH__
    const uint4* q = reinterpret_cast<const uint4*>(p);
    uint4 v0 = __ldca(q);
    uint4 v1 = __ldca(q + 1);
    uint4 v2 = __ldca(q + 2);
    uint4 v3 = __ldca(q + 3);
    T out;
    memcpy(reinterpret_cast<char*>(&out),      &v0, 16);
    memcpy(reinterpret_cast<char*>(&out) + 16, &v1, 16);
    memcpy(reinterpret_cast<char*>(&out) + 32, &v2, 16);
    memcpy(reinterpret_cast<char*>(&out) + 48, &v3, 16);
    return out;
#else
    return *p;
#endif
}

// =============================================================================
// Constants
// =============================================================================

static constexpr int32_t  RW_ID      = 0;
static constexpr int32_t  RW_X1      = 1;
static constexpr int32_t  RW_SHIFT1  = -1;
static constexpr int32_t  RW_UNKNOWN = (-2147483647 - 1);

static constexpr int32_t  GC_AFF_OVF   = (-2147483647 - 1);
static constexpr int64_t  GC_AFF_LIMIT = 1000000000LL;

static constexpr uint8_t  RW_KIND_ID   = 0u;
static constexpr uint8_t  RW_KIND_ATOM = 1u;
static constexpr uint8_t  RW_KIND_POW1 = 2u;
static constexpr uint8_t  RW_KIND_CAT  = 3u;

static constexpr uint8_t  GC_ROPE_TAG_EMPTY = 0u;
static constexpr uint8_t  GC_ROPE_TAG_Z     = 1u;
static constexpr uint8_t  GC_ROPE_TAG_N     = 2u;
static constexpr uint8_t  GC_ROPE_TAG_CAT   = 3u;
static constexpr uint8_t  GC_ROPE_TAG_N1    = 5u;

static constexpr uint32_t GC_SENT_BIT          = 1u << 31;
static constexpr uint32_t GC_ITEM_ID_MASK      = (1u << 30) - 1u;
static constexpr uint32_t GC_RID_EMPTY         = 0u;
static constexpr uint32_t GC_RID_ONE           = 1u;
static constexpr uint64_t GC_Z_LUT_MAX         = 128ULL;
static constexpr uint32_t GC_RID_SENTINEL      = GC_RID_EMPTY | GC_SENT_BIT;
static constexpr uint32_t GC_ROPE_BASE_LEN     = static_cast<uint32_t>(GC_Z_LUT_MAX) + 1u;
static constexpr uint32_t GC_SINGLE_N1_LUT_LEN = 128u;
static constexpr uint32_t GC_MAX_ROPE_DEPTH    = 128u;
static constexpr uint64_t GC_TOP_CNT_MASK      = (1ULL << 20) - 1ULL;
static constexpr uint32_t GC_HASH_MAX_PROBE    = 16u;
static constexpr uint64_t GC_DEFAULT_BUDGET    = 65536ULL;
static constexpr uint32_t GC_MAX_BUDGET_FAILS  = 3u;

static constexpr uint32_t GC_EVAL_STK_CAP = 16384u;
static constexpr uint32_t GC_K1_STK_CAP   = 4096u;
static constexpr uint32_t GC_CMP_STK_CAP  = 1024u;

static constexpr int8_t GC_ORD_LESS    = -1;
static constexpr int8_t GC_ORD_EQUAL   = 0;
static constexpr int8_t GC_ORD_GREATER = 1;
static constexpr int8_t GC_ORD_UNKNOWN = 127;

static constexpr int32_t GC_ERR_OK       = 0;
static constexpr int32_t GC_ERR_OVERFLOW = 1;
static constexpr int32_t GC_ERR_BUDGET   = 2;
static constexpr int32_t GC_ERR_NEEDMORE = 3;

// =============================================================================
// Compact Power-of-2 Fixed-Slab POD Structs (`static_assert` Enforced!)
// =============================================================================

struct __align__(16) RwNodeSlot {
    uint8_t  kind;
    uint8_t  _pad;
    uint16_t w_len;
    uint32_t max_idx;
    uint64_t uv_or_exp;

    __host__ __device__ __forceinline__ static uint64_t pack_cat(int32_t u, int32_t v) {
        return static_cast<uint64_t>(static_cast<uint32_t>(u)) |
               (static_cast<uint64_t>(static_cast<uint32_t>(v)) << 32);
    }
    __host__ __device__ __forceinline__ uint32_t atom_e() const { return static_cast<uint32_t>(uv_or_exp); }
    __host__ __device__ __forceinline__ uint64_t exp() const { return uv_or_exp; }
    __host__ __device__ __forceinline__ int32_t  u() const { return static_cast<int32_t>(static_cast<uint32_t>(uv_or_exp)); }
    __host__ __device__ __forceinline__ int32_t  v() const { return static_cast<int32_t>(static_cast<uint32_t>(uv_or_exp >> 32)); }

    __host__ __device__ __forceinline__ bool as_pow1_signed(bool neg, int64_t& out) const {
        int64_t k = 0;
        if (kind == RW_KIND_ATOM && atom_e() == 1u) {
            k = 1LL;
        } else if (kind == RW_KIND_POW1) {
            if (uv_or_exp <= 9223372036854775807ULL) {
                k = static_cast<int64_t>(uv_or_exp);
            } else {
                return false;
            }
        } else {
            return false;
        }
        out = neg ? -k : k;
        return true;
    }
};

struct __align__(16) RwAffSlot {
    int32_t top_delta;
    int32_t top_min;
    int32_t z_delta;
    int32_t z_min;

    __host__ __device__ __forceinline__ static void aff_comp(
        int32_t du, int32_t pu, int32_t dv, int32_t pv, int32_t& out_d, int32_t& out_p
    ) {
        if (pu == GC_AFF_OVF || pv == GC_AFF_OVF) {
            out_d = GC_AFF_OVF; out_p = GC_AFF_OVF; return;
        }
        int64_t d = static_cast<int64_t>(du) + static_cast<int64_t>(dv);
        int64_t p2 = static_cast<int64_t>(du) + static_cast<int64_t>(pv);
        int64_t pu64 = static_cast<int64_t>(pu);
        int64_t p = (pu64 <= p2) ? pu64 : p2;
        if (d >= -GC_AFF_LIMIT && d <= GC_AFF_LIMIT && p >= -GC_AFF_LIMIT && p <= GC_AFF_LIMIT) {
            out_d = static_cast<int32_t>(d);
            out_p = static_cast<int32_t>(p);
        } else {
            out_d = GC_AFF_OVF; out_p = GC_AFF_OVF;
        }
    }

    __host__ __device__ __forceinline__ static void aff_inv(
        int32_t d, int32_t p, int32_t& out_d, int32_t& out_p
    ) {
        if (p == GC_AFF_OVF) {
            out_d = GC_AFF_OVF; out_p = GC_AFF_OVF; return;
        }
        int64_t id = -static_cast<int64_t>(d);
        int64_t ip = static_cast<int64_t>(p) - static_cast<int64_t>(d);
        if (id >= -GC_AFF_LIMIT && id <= GC_AFF_LIMIT && ip >= -GC_AFF_LIMIT && ip <= GC_AFF_LIMIT) {
            out_d = static_cast<int32_t>(id);
            out_p = static_cast<int32_t>(ip);
        } else {
            out_d = GC_AFF_OVF; out_p = GC_AFF_OVF;
        }
    }

    __host__ __device__ __forceinline__ void top_aff_dir(bool neg, int32_t& d, int32_t& p) const {
        if (neg) aff_inv(top_delta, top_min, d, p);
        else { d = top_delta; p = top_min; }
    }

    __host__ __device__ __forceinline__ void z_aff_dir(bool neg, int32_t& d, int32_t& p) const {
        if (neg) aff_inv(z_delta, z_min, d, p);
        else { d = z_delta; p = z_min; }
    }
};

struct __align__(16) GramRopeSlot {
    uint32_t meta;
    uint32_t top_sym;
    uint32_t max_top;
    uint32_t a;
    uint64_t b_or_cnt;
    uint64_t sym_len;

    __host__ __device__ __forceinline__ static uint32_t pack_meta(
        uint8_t tag, uint8_t has_sent, uint16_t depth, uint32_t top_cnt_lb
    ) {
        return (static_cast<uint32_t>(tag) & 7u) |
               ((static_cast<uint32_t>(has_sent) & 1u) << 3) |
               ((static_cast<uint32_t>(depth) & 0xFFu) << 4) |
               ((top_cnt_lb & static_cast<uint32_t>(GC_TOP_CNT_MASK)) << 12);
    }
    __host__ __device__ __forceinline__ uint8_t  tag() const { return static_cast<uint8_t>(meta & 7u); }
    __host__ __device__ __forceinline__ uint16_t depth() const { return static_cast<uint16_t>((meta >> 4) & 0xFFu); }
    __host__ __device__ __forceinline__ uint32_t top_cnt_lb() const { return meta >> 12; }
    __host__ __device__ __forceinline__ uint32_t right() const { return static_cast<uint32_t>(b_or_cnt); }
    __host__ __device__ __forceinline__ uint64_t cnt() const { return b_or_cnt; }
};

struct __align__(16) GramSegSlot {
    uint32_t sym;
    uint32_t nxt;
    uint64_t cnt;
    uint64_t sym_len;
    uint64_t _pad;
};

struct __align__(8) GcEpochSlot {
    uint64_t raw; // bits 0..15 = epoch, 16..31 = fp16, 32..63 = val

    __host__ __device__ __forceinline__ static uint64_t pack(uint16_t ep, uint16_t fp, uint32_t val) {
        return static_cast<uint64_t>(ep) |
               (static_cast<uint64_t>(fp) << 16) |
               (static_cast<uint64_t>(val) << 32);
    }
    __host__ __device__ __forceinline__ static uint16_t unpack_ep(uint64_t r) { return static_cast<uint16_t>(r & 0xFFFFULL); }
    __host__ __device__ __forceinline__ static uint16_t unpack_fp(uint64_t r) { return static_cast<uint16_t>((r >> 16) & 0xFFFFULL); }
    __host__ __device__ __forceinline__ static uint32_t unpack_val(uint64_t r) { return static_cast<uint32_t>(r >> 32); }
};

struct __align__(16) GramMemoSlot {
    uint32_t epoch;
    int32_t  w;
    uint32_t in_rid;
    uint32_t out_rid;
};

struct __align__(16) GcEqMemoSlot {
    uint32_t epoch;
    uint32_t a;
    uint32_t b;
    uint32_t _pad0;
    uint64_t off_a;
    uint64_t off_b;
    uint64_t len;
    uint64_t _pad1[3];
};

struct __align__(16) GcK1MemoSlot {
    uint32_t epoch;
    int32_t  w;
    uint32_t in_c;
    uint32_t in_h;
    uint32_t out_c;
    uint32_t out_h;
    uint64_t _pad;
};

struct __align__(16) GcWordOrdSlot {
    uint32_t epoch;
    uint32_t node_id;
    int32_t  ord;
    uint32_t _pad;
};

struct __align__(8) L0RwSlot {
    int32_t rw[2];
};

struct __align__(16) L0BkRwSlot {
    int32_t rw[8];
};

// Compile-Time Power-of-2 Fixed-Slab POD Width Assertions!
static_assert(sizeof(RwNodeSlot)    == 16, "RwNodeSlot must be 16B");
static_assert(sizeof(RwAffSlot)     == 16, "RwAffSlot must be 16B");
static_assert(sizeof(GramRopeSlot)  == 32, "GramRopeSlot must be 32B");
static_assert(sizeof(GramSegSlot)   == 32, "GramSegSlot must be 32B");
static_assert(sizeof(GcEpochSlot)   ==  8, "GcEpochSlot must be 8B");
static_assert(sizeof(GramMemoSlot)  == 16, "GramMemoSlot must be 16B");
static_assert(sizeof(GcEqMemoSlot)  == 64, "GcEqMemoSlot must be 64B");
static_assert(sizeof(GcK1MemoSlot)  == 32, "GcK1MemoSlot must be 32B");
static_assert(sizeof(GcWordOrdSlot) == 16, "GcWordOrdSlot must be 16B");
static_assert(sizeof(L0RwSlot)      ==  8, "L0RwSlot must be 8B");
static_assert(sizeof(L0BkRwSlot)    == 32, "L0BkRwSlot must be 32B");

// =============================================================================
// Stackless Iterative Frame Structs (Preallocated in VRAM Scratch!)
// =============================================================================

static constexpr uint8_t RFRAME_EVAL        = 0u;
static constexpr uint8_t RFRAME_SECOND      = 1u;
static constexpr uint8_t RFRAME_STORE       = 2u;
static constexpr uint8_t RFRAME_REATTACH    = 3u;
static constexpr uint8_t RFRAME_DEMAND_TAIL = 4u;

struct __align__(16) RopeEvalFrame {
    uint8_t  kind;
    uint8_t  flags; // bit0=allow_strip/had_sent, bit1=skip_memo
    uint16_t _pad;
    int32_t  w;
    uint32_t a;     // rid / in_rid / orig_rid
    uint32_t b;     // prefix / stripped
    uint32_t c;     // tail
    uint32_t _pad2[3];
};

static constexpr uint8_t K1FRAME_EVAL   = 0u;
static constexpr uint8_t K1FRAME_SECOND = 1u;
static constexpr uint8_t K1FRAME_STORE  = 2u;

struct __align__(16) K1EvalFrame {
    uint8_t  kind;
    uint8_t  _pad[3];
    int32_t  w;
    uint32_t c;
    uint32_t h;
};

struct __align__(16) CmpSliceFrame {
    uint8_t  kind; // 0 = CMP_SLICE, 1 = STORE_EQ
    uint8_t  _pad[3];
    uint32_t a;
    uint32_t b;
    uint32_t _pad2;
    uint64_t off_a;
    uint64_t off_b;
    uint64_t len;
    uint64_t _pad3;
};

struct __align__(8) GcJoinFrame {
    uint8_t  side; // 0 = left sibling saved, 1 = right sibling saved
    uint8_t  _pad[3];
    uint32_t other;
};

struct __align__(8) GcSplitFrame {
    uint8_t  side; // 0 = append sibling to tail, 1 = prepend sibling to pref
    uint8_t  _pad[3];
    uint32_t sibling;
};

static_assert(sizeof(RopeEvalFrame) == 32, "RopeEvalFrame must be 32B");
static_assert(sizeof(K1EvalFrame)   == 16, "K1EvalFrame must be 16B");
static_assert(sizeof(CmpSliceFrame) == 48, "CmpSliceFrame must be 48B");
static_assert(sizeof(GcJoinFrame)   ==  8, "GcJoinFrame must be 8B");
static_assert(sizeof(GcSplitFrame)  ==  8, "GcSplitFrame must be 8B");

struct GcUnpackedLeaf {
    uint32_t sym;      // 0 => Z(cnt), >0 => S1(sym, cnt, tail_seg)
    uint32_t tail_seg; // 0 for Z or trailing [0]
    uint64_t cnt;

    __host__ __device__ __forceinline__ static GcUnpackedLeaf mk_z(uint64_t c) {
        return GcUnpackedLeaf{0u, 0u, c};
    }
    __host__ __device__ __forceinline__ static GcUnpackedLeaf mk_s1(uint32_t s, uint64_t c, uint32_t ts) {
        return GcUnpackedLeaf{s, ts, c};
    }
    __host__ __device__ __forceinline__ bool is_z() const { return sym == 0u; }
};

struct GramCutScratch {
    RopeEvalFrame eval_stk[GC_EVAL_STK_CAP];
    K1EvalFrame   k1_stk[GC_K1_STK_CAP];
    CmpSliceFrame cmp_stk[GC_CMP_STK_CAP];
    GcJoinFrame   join_stk[GC_MAX_ROPE_DEPTH];
    GcSplitFrame  split_stk[GC_MAX_ROPE_DEPTH];
    uint32_t      spine_buf[GC_MAX_ROPE_DEPTH];
    uint32_t      cur_a_stk[GC_MAX_ROPE_DEPTH];
    uint32_t      cur_b_stk[GC_MAX_ROPE_DEPTH];
};

struct GramCutCtrl {
    uint32_t dag_lock;
    uint32_t gc_lock;

    uint32_t dag_len;
    uint32_t dag_cap;
    uint32_t dag_mask;

    uint32_t seg_len;
    uint32_t seg_cap;
    uint32_t seg_mask;

    uint32_t rope_len;
    uint32_t rope_cap;
    uint32_t rope_mask;

    uint32_t gram_memo_mask;
    uint32_t k1_memo_mask;
    uint32_t word_ord_mask;
    uint32_t eq_memo_mask;

    uint16_t dag_epoch;
    uint16_t intern_epoch;
    uint32_t memo_epoch;

    uint32_t max_sym_used;
    uint32_t rw_active;
    uint32_t rw_tainted;
    uint32_t dag_overflowed;
    uint32_t saturated;
    uint32_t gramcut_q_enabled;
    uint32_t budget_fails;
    uint32_t _pad0;

    uint64_t total_ops;
    uint64_t max_total_ops;

    uint32_t single_n1_lut[GC_SINGLE_N1_LUT_LEN];

    // Telemetry counters
    uint64_t diag_budget_hits;
    uint64_t diag_stk_ovf;
    uint64_t diag_seg_ovf;
    uint64_t diag_state_ovf;
    uint64_t diag_workbuf_ovf;
    uint64_t diag_trunc_ambig;
    uint64_t diag_unknown_rw;
    uint64_t diag_memo_hits;
    uint64_t diag_memo_misses;
    uint64_t diag_aff_top_hits;
    uint64_t diag_aff_z_hits;
    uint64_t diag_rope_hits;
    uint64_t audit_checked;
    uint64_t audit_mismatches;
};

// =============================================================================
// Inline Safe Math & Handle Helpers
// =============================================================================

__host__ __device__ __forceinline__ int32_t rw_inv(int32_t w) {
    return (w == RW_UNKNOWN) ? RW_UNKNOWN : -w;
}

__host__ __device__ __forceinline__ uint32_t rw_abs_u32(int32_t w) {
    return (w < 0) ? static_cast<uint32_t>(-static_cast<int64_t>(w)) : static_cast<uint32_t>(w);
}

__host__ __device__ __forceinline__ bool gc_is_sent(uint32_t rid) { return (rid & GC_SENT_BIT) != 0u; }
__host__ __device__ __forceinline__ uint32_t gc_pure_rid(uint32_t rid) { return rid & ~GC_SENT_BIT; }
__host__ __device__ __forceinline__ uint32_t gc_with_sent(uint32_t rid) { return rid | GC_SENT_BIT; }

__host__ __device__ __forceinline__ uint64_t gc_sat_add_u64(uint64_t a, uint64_t b) {
    uint64_t s = a + b;
    return (s < a) ? ~0ULL : s;
}

__host__ __device__ __forceinline__ uint64_t gc_sat_mul_u64(uint64_t a, uint64_t b) {
    if (a == 0ULL || b == 0ULL) return 0ULL;
    if (a > (~0ULL) / b) return ~0ULL;
    return a * b;
}

__host__ __device__ __forceinline__ bool gc_chk_add_u64(uint64_t a, uint64_t b, uint64_t& out) {
    uint64_t s = a + b;
    if (s < a) return false;
    out = s;
    return true;
}

__host__ __device__ __forceinline__ bool gc_chk_add_i64(int64_t a, int64_t b, int64_t& out) {
    if ((b > 0LL && a > (9223372036854775807LL - b)) ||
        (b < 0LL && a < ((-9223372036854775807LL - 1LL) - b))) {
        return false;
    }
    out = a + b;
    return true;
}

__host__ __device__ __forceinline__ uint32_t gc_rotl32(uint32_t x, uint32_t r) {
    return (x << r) | (x >> (32u - r));
}

__host__ __device__ __forceinline__ int8_t gc_cmp_u32(uint32_t a, uint32_t b) {
    return (a < b) ? GC_ORD_LESS : ((a > b) ? GC_ORD_GREATER : GC_ORD_EQUAL);
}

__host__ __device__ __forceinline__ int8_t gc_cmp_u64(uint64_t a, uint64_t b) {
    return (a < b) ? GC_ORD_LESS : ((a > b) ? GC_ORD_GREATER : GC_ORD_EQUAL);
}

// =============================================================================
// Full Unified Device + Host `GramCutView` (`RankWordDAG` + `GramCut_Q`)
// =============================================================================

struct GramCutView {
    RwNodeSlot*     dag_nodes;
    RwAffSlot*      dag_affs;
    uint64_t*       dag_intern; // GcEpochSlot raw words (lock-free atomicCAS/load/store)
    GramSegSlot*    seg_nodes;
    uint64_t*       seg_intern;
    GramRopeSlot*   ropes;
    uint64_t*       rope_intern;
    GramMemoSlot*   gram_memo;
    GcK1MemoSlot*   k1_memo;
    GcWordOrdSlot*  word_ord_cache;
    GcEqMemoSlot*   eq_memo;
    GramCutCtrl*    ctrl;
    GramCutScratch* scratch;

    // -------------------------------------------------------------------------
    // Base Constant Initialization (call once on allocation; read-only forever)
    // -------------------------------------------------------------------------
    __host__ __device__ static void init_static_base_tables(
        GramSegSlot* seg_nodes_p, GramRopeSlot* ropes_p
    ) {
        seg_nodes_p[0] = GramSegSlot{0u, 0xFFFFFFFFu, 1ULL, 1ULL, 0ULL};
        ropes_p[GC_RID_EMPTY] = GramRopeSlot{
            GramRopeSlot::pack_meta(GC_ROPE_TAG_EMPTY, 0u, 0u, 0u),
            0u, 0u, 0u, 0ULL, 0ULL
        };
        for (uint64_t c = 1ULL; c <= GC_Z_LUT_MAX; ++c) {
            ropes_p[c] = GramRopeSlot{
                GramRopeSlot::pack_meta(GC_ROPE_TAG_Z, 0u, 0u, static_cast<uint32_t>(c)),
                0u, 0u, 0u, c, c
            };
        }
    }

    __host__ __device__ static void init_dag_base_nodes(
        RwNodeSlot* nodes_p, RwAffSlot* affs_p
    ) {
        nodes_p[0] = RwNodeSlot{RW_KIND_ID, 0u, 0u, 0u, 0ULL};
        affs_p[0]  = RwAffSlot{0, 0, 0, 0};
        nodes_p[1] = RwNodeSlot{RW_KIND_ATOM, 0u, 1u, 1u, 1ULL};
        affs_p[1]  = RwAffSlot{1, 0, -1, -1};
    }

    __host__ __device__ __forceinline__ static uint64_t hash_dag_node(uint8_t kind, uint64_t uv_or_exp) {
        return mix64((static_cast<uint64_t>(kind) << 56) ^ (uv_or_exp * 0x9e3779b97f4a7c15ULL));
    }

    __host__ __device__ __forceinline__ RwNodeSlot    ld_dag(uint32_t i) const { return gc_ld_ca_16(&dag_nodes[i]); }
    __host__ __device__ __forceinline__ RwAffSlot     ld_aff(uint32_t i) const { return gc_ld_ca_16(&dag_affs[i]); }
    __host__ __device__ __forceinline__ GramSegSlot   ld_seg(uint32_t i) const { return gc_ld_ca_32(&seg_nodes[i]); }
    __host__ __device__ __forceinline__ GramRopeSlot  ld_rope(uint32_t i) const { return gc_ld_ca_32(&ropes[i]); }
    __host__ __device__ __forceinline__ GramMemoSlot  ld_memo(uint32_t i) const { return gc_ld_ca_16(&gram_memo[i]); }
    __host__ __device__ __forceinline__ GcK1MemoSlot  ld_k1(uint32_t i) const { return gc_ld_ca_32(&k1_memo[i]); }
    __host__ __device__ __forceinline__ GcEqMemoSlot  ld_eq(uint32_t i) const { return gc_ld_ca_64(&eq_memo[i]); }
    __host__ __device__ __forceinline__ RopeEvalFrame ld_eframe(uint32_t i) const { return gc_ld_ca_32(&scratch->eval_stk[i]); }
    __host__ __device__ __forceinline__ K1EvalFrame   ld_k1frame(uint32_t i) const { return gc_ld_ca_16(&scratch->k1_stk[i]); }
    __host__ __device__ __forceinline__ CmpSliceFrame ld_cmpframe(uint32_t i) const { return gc_ld_ca_48(&scratch->cmp_stk[i]); }
    __host__ __device__ __forceinline__ GcJoinFrame   ld_jframe(uint32_t i) const { return gc_ld_ca_8(&scratch->join_stk[i]); }
    __host__ __device__ __forceinline__ GcSplitFrame  ld_sframe(uint32_t i) const { return gc_ld_ca_8(&scratch->split_stk[i]); }

    // Re-seed `dag_intern` for nodes `1 .. dag_len` on GPU kernel entry (O(compiled_dag_len), ~2..30 nodes!)
    __host__ __device__ void seed_dag_intern_prefix() const {
        if (ctrl == nullptr || dag_nodes == nullptr || dag_intern == nullptr) return;
        uint16_t ep = ctrl->dag_epoch;
        uint32_t mask = ctrl->dag_mask;
        uint32_t n = ctrl->dag_len;
        for (uint32_t idx = 1u; idx < n; ++idx) {
            RwNodeSlot nd = ld_dag(idx);
            uint64_t h = hash_dag_node(nd.kind, nd.uv_or_exp);
            uint16_t fp = static_cast<uint16_t>(h >> 48);
            uint32_t start = static_cast<uint32_t>(h) & mask;
            for (uint32_t step = 0u; step < GC_HASH_MAX_PROBE; ++step) {
                uint32_t bi = (start + step) & mask;
                if (GcEpochSlot::unpack_ep(dag_intern[bi]) != ep) {
                    dag_intern[bi] = GcEpochSlot::pack(ep, fp, idx);
                    break;
                }
            }
        }
        gc_fence_cta();
    }

    __host__ __device__ __forceinline__ bool is_rw_active() const {
        return (ctrl != nullptr) && (gc_ld_ca_u32(&ctrl->rw_active) != 0u);
    }

    __host__ __device__ __forceinline__ void taint_rw() const {
        if (ctrl == nullptr) return;
        if (gc_exch_cta_u32(&ctrl->rw_tainted, 1u) == 0u) {
            gc_st_rel_cta_u32(&ctrl->rw_active, 0u);
        }
    }

    __host__ __device__ __forceinline__ void mark_saturated() const {
        if (ctrl == nullptr) return;
        gc_st_rel_cta_u32(&ctrl->saturated, 1u);
        gc_st_rel_cta_u32(&ctrl->rw_active, 0u);
    }

    // -------------------------------------------------------------------------
    // 1. Lock-Free Read / Warp-Safe Canonical Write `RankWordDAG` (`max_ts + 1`)
    // -------------------------------------------------------------------------

    __host__ __device__ IN4IN_NOINLINE int32_t dag_intern_or_alloc_leaf(
        uint8_t kind, uint16_t w_len, uint32_t max_idx, uint64_t uv_or_exp, RwAffSlot aff
    ) const {
        if (ctrl == nullptr || dag_nodes == nullptr) return RW_UNKNOWN;
        uint64_t h = hash_dag_node(kind, uv_or_exp);
        uint16_t ep = gc_ld_ca_u16(&ctrl->dag_epoch);
        uint16_t fp = static_cast<uint16_t>(h >> 48);
        uint32_t mask = gc_ld_ca_u32(&ctrl->dag_mask);
        uint32_t start = static_cast<uint32_t>(h) & mask;

        // 1. 100% Lock-Free Fast CTA-Scoped Read Pass across all 32 warp lanes!
        for (uint32_t step = 0u; step < GC_HASH_MAX_PROBE; ++step) {
            uint32_t bi = (start + step) & mask;
            uint64_t raw = gc_ld_acq_cta_u64(&dag_intern[bi]);
            if (GcEpochSlot::unpack_ep(raw) != ep) break;
            if (GcEpochSlot::unpack_fp(raw) != fp) continue;
            uint32_t val = GcEpochSlot::unpack_val(raw);
            RwNodeSlot n = ld_dag(val);
            if (n.kind == kind && n.uv_or_exp == uv_or_exp) {
                return static_cast<int32_t>(val);
            }
        }

        // 2. Cache Miss: Deadlock-Free CTA-Scoped TTAS Critical Section (SM 8.9 ITS safe!)
        int32_t out_id = RW_UNKNOWN;
        bool done = false;
#ifdef __CUDA_ARCH__
        uint32_t ns = 32u;
#endif
        while (!done) {
            if (gc_ld_rlx_cta_u32(&ctrl->dag_lock) == 0u &&
                gc_cas_cta_u32(&ctrl->dag_lock, 0u, 1u) == 0u) {
                gc_fence_cta();
                uint32_t free_bi = NULL_IDX;
                int32_t found = 0;
                for (uint32_t step = 0u; step < GC_HASH_MAX_PROBE; ++step) {
                    uint32_t bi = (start + step) & mask;
                    uint64_t raw = gc_ld_ca_u64(&dag_intern[bi]);
                    if (GcEpochSlot::unpack_ep(raw) != ep) {
                        free_bi = bi;
                        break;
                    }
                    if (GcEpochSlot::unpack_fp(raw) != fp) continue;
                    uint32_t val = GcEpochSlot::unpack_val(raw);
                    RwNodeSlot n = ld_dag(val);
                    if (n.kind == kind && n.uv_or_exp == uv_or_exp) {
                        found = static_cast<int32_t>(val);
                        break;
                    }
                }
                if (found != 0) {
                    out_id = found;
                } else {
                    uint32_t len = ctrl->dag_len;
                    if (len >= ctrl->dag_cap || len >= 0x7FFFFFFFu) {
                        ctrl->dag_overflowed = 1u;
                        ctrl->saturated = 1u;
                        gc_st_rel_cta_u32(&ctrl->rw_active, 0u);
                        out_id = RW_UNKNOWN;
                    } else {
                        dag_nodes[len] = RwNodeSlot{kind, 0u, w_len, max_idx, uv_or_exp};
                        dag_affs[len]  = aff;
                        ctrl->dag_len  = len + 1u;
                        if (max_idx > ctrl->max_sym_used) ctrl->max_sym_used = max_idx;
                        gc_fence_cta();
                        if (free_bi != NULL_IDX) {
                            gc_st_rel_cta_u64(&dag_intern[free_bi], GcEpochSlot::pack(ep, fp, len));
                        }
                        out_id = static_cast<int32_t>(len);
                    }
                }
                gc_fence_cta();
                gc_st_rel_cta_u32(&ctrl->dag_lock, 0u);
                done = true;
            } else {
#ifdef __CUDA_ARCH__
                __nanosleep(ns);
                if (ns < 512u) ns <<= 1;
#endif
            }
        }
        return out_id;
    }

    __host__ __device__ __forceinline__ uint32_t dag_max_idx(int32_t w) const {
        if (w == RW_ID || w == RW_UNKNOWN) return 0u;
        return ld_dag(rw_abs_u32(w)).max_idx;
    }

    __host__ __device__ __forceinline__ bool dag_as_pow1_signed(int32_t w, int64_t& out) const {
        if (w == RW_ID) { out = 0LL; return true; }
        if (w == RW_UNKNOWN) return false;
        return ld_dag(rw_abs_u32(w)).as_pow1_signed(w < 0, out);
    }

    __host__ __device__ __forceinline__ int32_t dag_atom(uint32_t e) const {
        if (e == 1u) return RW_X1;
        if (e > 0x7FFFFFFFu) {
            ctrl->dag_overflowed = 1u;
            mark_saturated();
            return RW_UNKNOWN;
        }
        return dag_intern_or_alloc_leaf(
            RW_KIND_ATOM, 1u, e, static_cast<uint64_t>(e),
            RwAffSlot{1, 0, -1, -1}
        );
    }

    __host__ __device__ IN4IN_NOINLINE int32_t dag_pow1(int64_t k) const {
        if (k == 0LL) return RW_ID;
        if (k == 1LL) return RW_X1;
        if (k == -1LL) return RW_SHIFT1;
        if (k == (-9223372036854775807LL - 1LL)) {
            ctrl->dag_overflowed = 1u;
            mark_saturated();
            return RW_UNKNOWN;
        }
        uint64_t ak = (k < 0LL) ? static_cast<uint64_t>(-k) : static_cast<uint64_t>(k);
        RwAffSlot aff{};
        if (ak <= static_cast<uint64_t>(GC_AFF_LIMIT)) {
            int32_t ai = static_cast<int32_t>(ak);
            aff = RwAffSlot{ai, 0, -ai, -ai};
        } else {
            aff = RwAffSlot{GC_AFF_OVF, GC_AFF_OVF, GC_AFF_OVF, GC_AFF_OVF};
        }
        uint16_t wl = (ak > 65535ULL) ? 65535u : static_cast<uint16_t>(ak);
        int32_t wid = dag_intern_or_alloc_leaf(RW_KIND_POW1, wl, 1u, ak, aff);
        if (wid == RW_UNKNOWN) return RW_UNKNOWN;
        return (k < 0LL) ? -wid : wid;
    }

    __host__ __device__ __forceinline__ int32_t dag_shift(int32_t k) const {
        return dag_pow1(-static_cast<int64_t>(k));
    }

    __host__ __device__ IN4IN_NOINLINE int32_t dag_cat_raw_loaded(
        int32_t u, RwNodeSlot nu, int32_t v, RwNodeSlot nv
    ) const {
        if (ctrl == nullptr || dag_nodes == nullptr) return RW_UNKNOWN;
        int32_t neg_v = -v;
        int32_t neg_u = -u;
        bool use_fwd = (u < neg_v) || (u == neg_v && v <= neg_u);
        int32_t cu  = use_fwd ? u : neg_v;
        int32_t cv  = use_fwd ? v : neg_u;
        bool flip   = !use_fwd;
        uint32_t mcu = use_fwd ? nu.max_idx : nv.max_idx;
        uint32_t mcv = use_fwd ? nv.max_idx : nu.max_idx;

        uint64_t packed = RwNodeSlot::pack_cat(cu, cv);
        uint64_t h = hash_dag_node(RW_KIND_CAT, packed);
        uint16_t ep = gc_ld_ca_u16(&ctrl->dag_epoch);
        uint16_t fp = static_cast<uint16_t>(h >> 48);
        uint32_t mask = gc_ld_ca_u32(&ctrl->dag_mask);
        uint32_t start = static_cast<uint32_t>(h) & mask;

        // 1. Lock-Free CTA-Scoped Read Pass!
        for (uint32_t step = 0u; step < GC_HASH_MAX_PROBE; ++step) {
            uint32_t bi = (start + step) & mask;
            uint64_t raw = gc_ld_acq_cta_u64(&dag_intern[bi]);
            if (GcEpochSlot::unpack_ep(raw) != ep) break;
            if (GcEpochSlot::unpack_fp(raw) != fp) continue;
            uint32_t val = GcEpochSlot::unpack_val(raw);
            RwNodeSlot n = ld_dag(val);
            if (n.kind == RW_KIND_CAT && n.uv_or_exp == packed) {
                int32_t wid = static_cast<int32_t>(val);
                return flip ? -wid : wid;
            }
        }

        // 2. Cache Miss: Compute RwAff lazily & insert under deadlock-free CTA-scoped TTAS lock!
        RwAffSlot acu = ld_aff(rw_abs_u32(cu));
        RwAffSlot acv = ld_aff(rw_abs_u32(cv));
        int32_t tdu = 0, tpu = 0, tdv = 0, tpv = 0, td = 0, tp = 0;
        acu.top_aff_dir(cu < 0, tdu, tpu);
        acv.top_aff_dir(cv < 0, tdv, tpv);
        if (mcu > mcv) {
            td = tdu; tp = tpu;
        } else if (mcu < mcv) {
            td = tdv; tp = tpv;
        } else {
            RwAffSlot::aff_comp(tdu, tpu, tdv, tpv, td, tp);
        }
        int32_t zdu = 0, zpu = 0, zdv = 0, zpv = 0, zd = 0, zp = 0;
        acu.z_aff_dir(cu < 0, zdu, zpu);
        acv.z_aff_dir(cv < 0, zdv, zpv);
        RwAffSlot::aff_comp(zdu, zpu, zdv, zpv, zd, zp);

        uint32_t mx = (mcu >= mcv) ? mcu : mcv;
        uint32_t wl32 = static_cast<uint32_t>(nu.w_len) + static_cast<uint32_t>(nv.w_len);
        uint16_t wl = (wl32 > 65535u) ? 65535u : static_cast<uint16_t>(wl32);

        int32_t out_wid = RW_UNKNOWN;
        bool done = false;
#ifdef __CUDA_ARCH__
        uint32_t ns = 32u;
#endif
        while (!done) {
            if (gc_ld_rlx_cta_u32(&ctrl->dag_lock) == 0u &&
                gc_cas_cta_u32(&ctrl->dag_lock, 0u, 1u) == 0u) {
                gc_fence_cta();
                uint32_t free_bi = NULL_IDX;
                int32_t found = 0;
                for (uint32_t step = 0u; step < GC_HASH_MAX_PROBE; ++step) {
                    uint32_t bi = (start + step) & mask;
                    uint64_t raw = gc_ld_ca_u64(&dag_intern[bi]);
                    if (GcEpochSlot::unpack_ep(raw) != ep) {
                        free_bi = bi;
                        break;
                    }
                    if (GcEpochSlot::unpack_fp(raw) != fp) continue;
                    uint32_t val = GcEpochSlot::unpack_val(raw);
                    RwNodeSlot n = ld_dag(val);
                    if (n.kind == RW_KIND_CAT && n.uv_or_exp == packed) {
                        found = static_cast<int32_t>(val);
                        break;
                    }
                }
                if (found != 0) {
                    out_wid = flip ? -found : found;
                } else {
                    uint32_t len = ctrl->dag_len;
                    if (len >= ctrl->dag_cap || len >= 0x7FFFFFFFu) {
                        ctrl->dag_overflowed = 1u;
                        ctrl->saturated = 1u;
                        gc_st_rel_cta_u32(&ctrl->rw_active, 0u);
                        out_wid = RW_UNKNOWN;
                    } else {
                        dag_nodes[len] = RwNodeSlot{RW_KIND_CAT, 0u, wl, mx, packed};
                        dag_affs[len]  = RwAffSlot{td, tp, zd, zp};
                        ctrl->dag_len  = len + 1u;
                        if (mx > ctrl->max_sym_used) ctrl->max_sym_used = mx;
                        gc_fence_cta();
                        if (free_bi != NULL_IDX) {
                            gc_st_rel_cta_u64(&dag_intern[free_bi], GcEpochSlot::pack(ep, fp, len));
                        }
                        int32_t wid = static_cast<int32_t>(len);
                        out_wid = flip ? -wid : wid;
                    }
                }
                gc_fence_cta();
                gc_st_rel_cta_u32(&ctrl->dag_lock, 0u);
                done = true;
            } else {
#ifdef __CUDA_ARCH__
                __nanosleep(ns);
                if (ns < 512u) ns <<= 1;
#endif
            }
        }
        return out_wid;
    }

    __host__ __device__ __forceinline__ int32_t dag_cat_raw(int32_t u, int32_t v) const {
        if (u == RW_UNKNOWN || v == RW_UNKNOWN) return RW_UNKNOWN;
        if (u == RW_ID) return v;
        if (v == RW_ID) return u;
        if (u == -v) return RW_ID;
        RwNodeSlot nu = ld_dag(rw_abs_u32(u));
        RwNodeSlot nv = ld_dag(rw_abs_u32(v));
        return dag_cat_raw_loaded(u, nu, v, nv);
    }

    __host__ __device__ IN4IN_NOINLINE int32_t dag_cat(int32_t u, int32_t v) const {
        if (u == RW_UNKNOWN || v == RW_UNKNOWN) return RW_UNKNOWN;
        for (int iter = 0; iter < 16; ++iter) {
            if (u == RW_ID) return v;
            if (v == RW_ID) return u;
            if (u == -v) return RW_ID;
            RwNodeSlot nu = ld_dag(rw_abs_u32(u));
            RwNodeSlot nv = ld_dag(rw_abs_u32(v));
            int64_t ku = 0, kv = 0;
            bool has_ku = nu.as_pow1_signed(u < 0, ku);
            bool has_kv = nv.as_pow1_signed(v < 0, kv);
            if (has_ku && has_kv) {
                int64_t sum = 0;
                if (gc_chk_add_i64(ku, kv, sum)) return dag_pow1(sum);
                ctrl->dag_overflowed = 1u;
                mark_saturated();
                return RW_UNKNOWN;
            }
            bool su = (nu.kind == RW_KIND_CAT);
            bool sv = (nv.kind == RW_KIND_CAT);
            int32_t ul = 0, ur = 0, vl = 0, vr = 0;
            if (su) {
                if (u > 0) { ul = nu.u(); ur = nu.v(); }
                else { ul = -nu.v(); ur = -nu.u(); }
            }
            if (sv) {
                if (v > 0) { vl = nv.u(); vr = nv.v(); }
                else { vl = -nv.v(); vr = -nv.u(); }
            }
            if (su && sv) {
                if (ur == -vl) { u = ul; v = vr; continue; }
                int64_t kur = 0, kvl = 0, sum = 0;
                if (dag_as_pow1_signed(ur, kur) && dag_as_pow1_signed(vl, kvl) &&
                    gc_chk_add_i64(kur, kvl, sum)) {
                    if (sum == 0LL) { u = ul; v = vr; continue; }
                    int32_t mid = dag_pow1(sum);
                    if (mid == RW_UNKNOWN) return RW_UNKNOWN;
                    u = dag_cat_raw(ul, mid);
                    v = vr;
                    if (u == RW_UNKNOWN) return RW_UNKNOWN;
                    continue;
                }
                return dag_cat_raw_loaded(u, nu, v, nv);
            } else if (su) {
                if (ur == -v) return ul;
                int64_t kur = 0, sum = 0;
                if (has_kv && dag_as_pow1_signed(ur, kur) && gc_chk_add_i64(kur, kv, sum)) {
                    int32_t merged = dag_pow1(sum);
                    if (merged == RW_UNKNOWN) return RW_UNKNOWN;
                    u = ul; v = merged; continue;
                }
                return dag_cat_raw_loaded(u, nu, v, nv);
            } else if (sv) {
                if (u == -vl) return vr;
                int64_t kvl = 0, sum = 0;
                if (has_ku && dag_as_pow1_signed(vl, kvl) && gc_chk_add_i64(ku, kvl, sum)) {
                    int32_t merged = dag_pow1(sum);
                    if (merged == RW_UNKNOWN) return RW_UNKNOWN;
                    u = merged; v = vr; continue;
                }
                return dag_cat_raw_loaded(u, nu, v, nv);
            } else {
                return dag_cat_raw_loaded(u, nu, v, nv);
            }
        }
        return dag_cat_raw(u, v);
    }

    // Conservative 46C/47C `max_ts + 1` Beta bridge (`X_e * w`, machine-proved sound!)
    __host__ __device__ IN4IN_NOINLINE int32_t dag_alloc_beta_bridge(int32_t w) const {
        if (w == RW_UNKNOWN) return RW_UNKNOWN;
        if (w == RW_ID) return RW_X1;
        int64_t k = 0;
        if (dag_as_pow1_signed(w, k) && k >= 0LL) {
            int64_t kp1 = 0;
            if (gc_chk_add_i64(k, 1LL, kp1)) return dag_pow1(kp1);
            ctrl->dag_overflowed = 1u;
            mark_saturated();
            return RW_UNKNOWN;
        }
        uint32_t mx = dag_max_idx(w);
        uint32_t base = (mx >= 1u) ? mx : 1u;
        if (base >= 0x7FFFFFFFu) {
            ctrl->dag_overflowed = 1u;
            mark_saturated();
            return RW_UNKNOWN;
        }
        int32_t a = dag_atom(base + 1u);
        return dag_cat(a, w);
    }

    // Conservative 46C/47C `max_ts + 1` `LN` fan address (`u * X_e^{-1}`, machine-proved sound!)
    __host__ __device__ IN4IN_NOINLINE int32_t dag_alloc_ln_addr(int32_t u) const {
        if (u == RW_UNKNOWN) return RW_UNKNOWN;
        uint32_t mx = dag_max_idx(u);
        uint32_t base = (mx >= 1u) ? mx : 1u;
        if (base >= 0x7FFFFFFFu) {
            ctrl->dag_overflowed = 1u;
            mark_saturated();
            return RW_UNKNOWN;
        }
        int32_t a = dag_atom(base + 1u);
        if (a == RW_UNKNOWN) return RW_UNKNOWN;
        return dag_cat(u, -a);
    }

    // -------------------------------------------------------------------------
    // 2. Exact Barrier-Decomposed `GramRope` + `48C` `top_aff` / `z_aff` / `N1`
    //    (All functions below execute exclusively under `ctrl->gc_lock`!)
    // -------------------------------------------------------------------------

    __host__ __device__ IN4IN_NOINLINE int32_t intern_seg(
        uint32_t sym, uint64_t cnt, uint32_t nxt, uint32_t& out_id
    ) const {
        uint64_t h = mix64(
            (static_cast<uint64_t>(sym) * 0x9e3779b97f4a7c15ULL) ^
            (cnt * 0xbf58476d1ce4e5b9ULL) ^
            rotl64(static_cast<uint64_t>(nxt), 19u)
        );
        uint16_t ep = gc_ld_ca_u16(&ctrl->intern_epoch);
        uint16_t fp = static_cast<uint16_t>(h >> 48);
        uint32_t mask = gc_ld_ca_u32(&ctrl->seg_mask);
        uint32_t start = static_cast<uint32_t>(h) & mask;
        uint32_t free_bi = NULL_IDX;
        for (uint32_t step = 0u; step < GC_HASH_MAX_PROBE; ++step) {
            uint32_t bi = (start + step) & mask;
            uint64_t raw = gc_ld_ca_u64(&seg_intern[bi]);
            if (GcEpochSlot::unpack_ep(raw) != ep) {
                free_bi = bi;
                break;
            }
            if (GcEpochSlot::unpack_fp(raw) != fp) continue;
            uint32_t val = GcEpochSlot::unpack_val(raw);
            GramSegSlot sn = ld_seg(val);
            if (sn.sym == sym && sn.cnt == cnt && sn.nxt == nxt) {
                out_id = val;
                return GC_ERR_OK;
            }
        }
        uint32_t slen = gc_ld_ca_u32(&ctrl->seg_len);
        if (slen >= gc_ld_ca_u32(&ctrl->seg_cap) || slen >= GC_ITEM_ID_MASK) {
            ctrl->diag_seg_ovf += 1ULL;
            mark_saturated();
            return GC_ERR_OVERFLOW;
        }
        uint64_t tail_len = (nxt == 0u) ? 1ULL : ld_seg(nxt).sym_len;
        uint64_t sym_len = gc_sat_add_u64(cnt, tail_len);
        seg_nodes[slen] = GramSegSlot{sym, nxt, cnt, sym_len, 0ULL};
        ctrl->seg_len = slen + 1u;
        if (free_bi != NULL_IDX) {
            seg_intern[free_bi] = GcEpochSlot::pack(ep, fp, slen);
        }
        out_id = slen;
        return GC_ERR_OK;
    }

    __host__ __device__ __forceinline__ static uint64_t hash_rope(
        uint8_t tag, uint32_t top_sym, uint32_t a, uint64_t b_or_cnt
    ) {
        uint64_t x = (static_cast<uint64_t>(tag) << 56) ^
                     (static_cast<uint64_t>(top_sym) * 0x94d049bb133111ebULL) ^
                     (static_cast<uint64_t>(a) * 0x9e3779b97f4a7c15ULL) ^
                     (b_or_cnt * 0xbf58476d1ce4e5b9ULL);
        x ^= x >> 31;
        x *= 0x94d049bb133111ebULL;
        return x ^ (x >> 29);
    }

    __host__ __device__ __forceinline__ static uint64_t hash_cat(uint32_t l, uint32_t r) {
        uint64_t x = (static_cast<uint64_t>(GC_ROPE_TAG_CAT) << 56) ^
                     (static_cast<uint64_t>(l) * 0x9e3779b97f4a7c15ULL) ^
                     (static_cast<uint64_t>(r) * 0xbf58476d1ce4e5b9ULL);
        x ^= x >> 31;
        x *= 0x94d049bb133111ebULL;
        return x ^ (x >> 29);
    }

    __host__ __device__ IN4IN_NOINLINE int32_t intern_rope(
        uint8_t tag, uint8_t has_sent, uint16_t depth, uint32_t top_cnt_lb,
        uint32_t top_sym, uint32_t max_top, uint32_t a, uint64_t b_or_cnt, uint64_t sym_len,
        uint32_t& out_id
    ) const {
        uint64_t h = hash_rope(tag, top_sym, a, b_or_cnt);
        uint16_t ep = gc_ld_ca_u16(&ctrl->intern_epoch);
        uint16_t fp = static_cast<uint16_t>(h >> 48);
        uint32_t mask = gc_ld_ca_u32(&ctrl->rope_mask);
        uint32_t start = static_cast<uint32_t>(h) & mask;
        uint32_t free_bi = NULL_IDX;
        for (uint32_t step = 0u; step < GC_HASH_MAX_PROBE; ++step) {
            uint32_t bi = (start + step) & mask;
            uint64_t raw = gc_ld_ca_u64(&rope_intern[bi]);
            if (GcEpochSlot::unpack_ep(raw) != ep) {
                free_bi = bi;
                break;
            }
            if (GcEpochSlot::unpack_fp(raw) != fp) continue;
            uint32_t val = GcEpochSlot::unpack_val(raw);
            GramRopeSlot rn = ld_rope(val);
            if (rn.tag() == tag && rn.top_sym == top_sym && rn.a == a && rn.b_or_cnt == b_or_cnt) {
                out_id = val;
                return GC_ERR_OK;
            }
        }
        uint32_t rlen = gc_ld_ca_u32(&ctrl->rope_len);
        if (rlen >= gc_ld_ca_u32(&ctrl->rope_cap)) {
            ctrl->diag_state_ovf += 1ULL;
            mark_saturated();
            return GC_ERR_OVERFLOW;
        }
        ropes[rlen] = GramRopeSlot{
            GramRopeSlot::pack_meta(tag, has_sent, depth, top_cnt_lb),
            top_sym, max_top, a, b_or_cnt, sym_len
        };
        ctrl->rope_len = rlen + 1u;
        if (free_bi != NULL_IDX) {
            rope_intern[free_bi] = GcEpochSlot::pack(ep, fp, rlen);
        }
        out_id = rlen;
        return GC_ERR_OK;
    }

    __host__ __device__ __forceinline__ int32_t mk_z(uint64_t cnt, uint32_t& out_id) const {
        if (cnt <= GC_Z_LUT_MAX) {
            out_id = static_cast<uint32_t>(cnt);
            return GC_ERR_OK;
        }
        uint32_t lb = static_cast<uint32_t>((cnt < GC_TOP_CNT_MASK) ? cnt : GC_TOP_CNT_MASK);
        return intern_rope(GC_ROPE_TAG_Z, 0u, 0u, lb, 0u, 0u, 0u, cnt, cnt, out_id);
    }

    __host__ __device__ __forceinline__ int32_t mk_n1(
        uint32_t sym, uint64_t top_cnt, uint32_t tail_seg, uint32_t& out_id
    ) const {
        if (tail_seg == 0u && top_cnt == 1ULL && sym < GC_SINGLE_N1_LUT_LEN) {
            uint32_t cached = gc_ld_ca_u32(&ctrl->single_n1_lut[sym]);
            if (cached != 0u) {
                out_id = cached;
                return GC_ERR_OK;
            }
            int32_t err = intern_rope(GC_ROPE_TAG_N1, 0u, 0u, 1u, sym, sym, 0u, 1ULL, 2ULL, out_id);
            if (err != GC_ERR_OK) return err;
            ctrl->single_n1_lut[sym] = out_id;
            return GC_ERR_OK;
        }
        uint64_t tail_len = (tail_seg == 0u) ? 1ULL : ld_seg(tail_seg).sym_len;
        uint64_t sl = gc_sat_add_u64(top_cnt, tail_len);
        uint32_t lb = static_cast<uint32_t>((top_cnt < GC_TOP_CNT_MASK) ? top_cnt : GC_TOP_CNT_MASK);
        return intern_rope(GC_ROPE_TAG_N1, 0u, 0u, lb, sym, sym, tail_seg, top_cnt, sl, out_id);
    }

    __host__ __device__ __forceinline__ int32_t mk_n(uint32_t seg_id, uint64_t rep, uint32_t& out_id) const {
        GramSegSlot sn = ld_seg(seg_id);
        if (rep == 1ULL) return mk_n1(sn.sym, sn.cnt, sn.nxt, out_id);
        uint64_t sl = gc_sat_mul_u64(rep, sn.sym_len);
        uint32_t lb = static_cast<uint32_t>((sn.cnt < GC_TOP_CNT_MASK) ? sn.cnt : GC_TOP_CNT_MASK);
        return intern_rope(GC_ROPE_TAG_N, 0u, 0u, lb, sn.sym, sn.sym, seg_id, rep, sl, out_id);
    }

    __host__ __device__ IN4IN_NOINLINE int32_t mk_cat_raw(uint32_t l, uint32_t r, uint32_t& out_id) const {
        uint64_t h = hash_cat(l, r);
        uint16_t ep = gc_ld_ca_u16(&ctrl->intern_epoch);
        uint16_t fp = static_cast<uint16_t>(h >> 48);
        uint32_t mask = gc_ld_ca_u32(&ctrl->rope_mask);
        uint32_t start = static_cast<uint32_t>(h) & mask;
        uint32_t free_bi = NULL_IDX;
        uint64_t r64 = static_cast<uint64_t>(r);
        for (uint32_t step = 0u; step < GC_HASH_MAX_PROBE; ++step) {
            uint32_t bi = (start + step) & mask;
            uint64_t raw = gc_ld_ca_u64(&rope_intern[bi]);
            if (GcEpochSlot::unpack_ep(raw) != ep) {
                free_bi = bi;
                break;
            }
            if (GcEpochSlot::unpack_fp(raw) != fp) continue;
            uint32_t val = GcEpochSlot::unpack_val(raw);
            GramRopeSlot rn = ld_rope(val);
            if (rn.tag() == GC_ROPE_TAG_CAT && rn.a == l && rn.b_or_cnt == r64) {
                out_id = val;
                return GC_ERR_OK;
            }
        }
        uint32_t rlen = gc_ld_ca_u32(&ctrl->rope_len);
        if (rlen >= gc_ld_ca_u32(&ctrl->rope_cap)) {
            ctrl->diag_state_ovf += 1ULL;
            mark_saturated();
            return GC_ERR_OVERFLOW;
        }
        GramRopeSlot nl = ld_rope(l);
        GramRopeSlot nr = ld_rope(r);
        uint16_t dl = nl.depth(), dr = nr.depth();
        uint16_t depth = static_cast<uint16_t>(1u + ((dl >= dr) ? dl : dr));
        if (depth >= GC_MAX_ROPE_DEPTH) {
            ctrl->diag_workbuf_ovf += 1ULL;
            return GC_ERR_OVERFLOW;
        }
        uint32_t max_top = (nl.max_top >= nr.max_top) ? nl.max_top : nr.max_top;
        uint64_t sl = gc_sat_add_u64(nl.sym_len, nr.sym_len);
        ropes[rlen] = GramRopeSlot{
            GramRopeSlot::pack_meta(GC_ROPE_TAG_CAT, 0u, depth, nl.top_cnt_lb()),
            nl.top_sym, max_top, l, r64, sl
        };
        ctrl->rope_len = rlen + 1u;
        if (free_bi != NULL_IDX) {
            rope_intern[free_bi] = GcEpochSlot::pack(ep, fp, rlen);
        }
        out_id = rlen;
        return GC_ERR_OK;
    }

    // 100% Iterative Stackless AVL-Balanced Rope Join (ZERO recursion!)
    __host__ __device__ IN4IN_NOINLINE int32_t join_balanced_pure(
        uint32_t l, uint32_t r, uint32_t& out_id
    ) const {
        GcJoinFrame* jstk = scratch->join_stk;
        uint32_t sp = 0u;
        uint32_t res = GC_RID_EMPTY;
        int32_t err = GC_ERR_OK;

        // Descent phase
        while (true) {
            GramRopeSlot nl = ld_rope(l);
            GramRopeSlot nr = ld_rope(r);
            uint8_t tl = nl.tag();
            uint8_t tr = nr.tag();
            if (tl != GC_ROPE_TAG_CAT && tr != GC_ROPE_TAG_CAT) {
                if (tl == GC_ROPE_TAG_Z && tr == GC_ROPE_TAG_Z) {
                    uint64_t sum = 0ULL;
                    if (!gc_chk_add_u64(nl.cnt(), nr.cnt(), sum)) return GC_ERR_OVERFLOW;
                    err = mk_z(sum, res);
                } else if (tl == GC_ROPE_TAG_N1 && tr == GC_ROPE_TAG_N1 &&
                           nl.top_sym == nr.top_sym && nl.a == nr.a && nl.cnt() == nr.cnt()) {
                    uint32_t sid = 0u;
                    err = intern_seg(nl.top_sym, nl.cnt(), nl.a, sid);
                    if (err == GC_ERR_OK) err = mk_n(sid, 2ULL, res);
                } else if (tl == GC_ROPE_TAG_N1 && tr == GC_ROPE_TAG_N && nl.top_sym == nr.top_sym) {
                    GramSegSlot sn = ld_seg(nr.a);
                    if (sn.cnt == nl.cnt() && sn.nxt == nl.a) {
                        uint64_t sum = 0ULL;
                        if (!gc_chk_add_u64(nr.cnt(), 1ULL, sum)) return GC_ERR_OVERFLOW;
                        err = mk_n(nr.a, sum, res);
                    } else {
                        err = mk_cat_raw(l, r, res);
                    }
                } else if (tl == GC_ROPE_TAG_N && tr == GC_ROPE_TAG_N1 && nl.top_sym == nr.top_sym) {
                    GramSegSlot sn = ld_seg(nl.a);
                    if (sn.cnt == nr.cnt() && sn.nxt == nr.a) {
                        uint64_t sum = 0ULL;
                        if (!gc_chk_add_u64(nl.cnt(), 1ULL, sum)) return GC_ERR_OVERFLOW;
                        err = mk_n(nl.a, sum, res);
                    } else {
                        err = mk_cat_raw(l, r, res);
                    }
                } else if (tl == GC_ROPE_TAG_N && tr == GC_ROPE_TAG_N && nl.a == nr.a) {
                    uint64_t sum = 0ULL;
                    if (!gc_chk_add_u64(nl.cnt(), nr.cnt(), sum)) return GC_ERR_OVERFLOW;
                    err = mk_n(nl.a, sum, res);
                } else {
                    err = mk_cat_raw(l, r, res);
                }
                if (err != GC_ERR_OK) return err;
                break;
            }
            uint16_t dl = nl.depth();
            uint16_t dr = nr.depth();
            if (dl > dr + 1u) {
                if (sp >= GC_MAX_ROPE_DEPTH) {
                    ctrl->diag_workbuf_ovf += 1ULL;
                    return GC_ERR_OVERFLOW;
                }
                jstk[sp++] = GcJoinFrame{0u, {0u, 0u, 0u}, nl.a};
                l = nl.right();
            } else if (dr > dl + 1u) {
                if (sp >= GC_MAX_ROPE_DEPTH) {
                    ctrl->diag_workbuf_ovf += 1ULL;
                    return GC_ERR_OVERFLOW;
                }
                jstk[sp++] = GcJoinFrame{1u, {0u, 0u, 0u}, nr.right()};
                r = nr.a;
            } else {
                err = mk_cat_raw(l, r, res);
                if (err != GC_ERR_OK) return err;
                break;
            }
        }

        // Unwind & AVL rebalance phase
        while (sp > 0u) {
            GcJoinFrame fr = ld_jframe(--sp);
            if (fr.side == 0u) {
                uint32_t ll = fr.other;
                uint32_t new_r = res;
                uint16_t dll = ld_rope(ll).depth();
                uint16_t dnr = ld_rope(new_r).depth();
                if (dnr > dll + 1u) {
                    GramRopeSlot nrr_node = ld_rope(new_r);
                    uint32_t nrl = nrr_node.a;
                    uint32_t nrr = nrr_node.right();
                    if (ld_rope(nrr).depth() >= ld_rope(nrl).depth()) {
                        uint32_t left = 0u;
                        err = mk_cat_raw(ll, nrl, left);
                        if (err != GC_ERR_OK) return err;
                        err = mk_cat_raw(left, nrr, res);
                        if (err != GC_ERR_OK) return err;
                    } else {
                        GramRopeSlot mid = ld_rope(nrl);
                        uint32_t left = 0u, right = 0u;
                        err = mk_cat_raw(ll, mid.a, left);
                        if (err != GC_ERR_OK) return err;
                        err = mk_cat_raw(mid.right(), nrr, right);
                        if (err != GC_ERR_OK) return err;
                        err = mk_cat_raw(left, right, res);
                        if (err != GC_ERR_OK) return err;
                    }
                } else {
                    err = mk_cat_raw(ll, new_r, res);
                    if (err != GC_ERR_OK) return err;
                }
            } else {
                uint32_t new_l = res;
                uint32_t rr = fr.other;
                uint16_t dnl = ld_rope(new_l).depth();
                uint16_t drr = ld_rope(rr).depth();
                if (dnl > drr + 1u) {
                    GramRopeSlot nll_node = ld_rope(new_l);
                    uint32_t nll = nll_node.a;
                    uint32_t nlr = nll_node.right();
                    if (ld_rope(nll).depth() >= ld_rope(nlr).depth()) {
                        uint32_t right = 0u;
                        err = mk_cat_raw(nlr, rr, right);
                        if (err != GC_ERR_OK) return err;
                        err = mk_cat_raw(nll, right, res);
                        if (err != GC_ERR_OK) return err;
                    } else {
                        GramRopeSlot mid = ld_rope(nlr);
                        uint32_t left = 0u, right = 0u;
                        err = mk_cat_raw(nll, mid.a, left);
                        if (err != GC_ERR_OK) return err;
                        err = mk_cat_raw(mid.right(), rr, right);
                        if (err != GC_ERR_OK) return err;
                        err = mk_cat_raw(left, right, res);
                        if (err != GC_ERR_OK) return err;
                    }
                } else {
                    err = mk_cat_raw(new_l, rr, res);
                    if (err != GC_ERR_OK) return err;
                }
            }
        }
        out_id = res;
        return GC_ERR_OK;
    }

    __host__ __device__ __forceinline__ int32_t join_balanced(
        uint32_t l, uint32_t r, uint32_t& out_id
    ) const {
        if (l == GC_RID_EMPTY) { out_id = r; return GC_ERR_OK; }
        bool had_sent = gc_is_sent(r);
        uint32_t rp = gc_pure_rid(r);
        if (rp == GC_RID_EMPTY) {
            out_id = had_sent ? gc_with_sent(l) : l;
            return GC_ERR_OK;
        }
        uint32_t res = GC_RID_EMPTY;
        int32_t err = join_balanced_pure(l, rp, res);
        if (err != GC_ERR_OK) return err;
        out_id = had_sent ? gc_with_sent(res) : res;
        return GC_ERR_OK;
    }

    __host__ __device__ IN4IN_NOINLINE int32_t unpack_front_single(
        uint32_t rid, GcUnpackedLeaf& out_leaf, uint32_t& out_rest
    ) const {
        bool had_sent = gc_is_sent(rid);
        uint32_t cur = gc_pure_rid(rid);
        if (cur == GC_RID_EMPTY) {
            return had_sent ? GC_ERR_NEEDMORE : GC_ERR_OVERFLOW;
        }
        uint32_t* sbuf = scratch->spine_buf;
        uint32_t rlen = 0u;
        while (true) {
            GramRopeSlot rn = ld_rope(cur);
            uint8_t tag = rn.tag();
            if (tag == GC_ROPE_TAG_CAT) {
                if (rlen >= GC_MAX_ROPE_DEPTH) {
                    ctrl->diag_workbuf_ovf += 1ULL;
                    return GC_ERR_OVERFLOW;
                }
                sbuf[rlen++] = rn.right();
                cur = rn.a;
            } else if (tag == GC_ROPE_TAG_Z) {
                uint32_t rest = GC_RID_EMPTY;
                while (rlen > 0u) {
                    int32_t err = join_balanced(rest, gc_ld_ca_u32(&sbuf[--rlen]), rest);
                    if (err != GC_ERR_OK) return err;
                }
                out_leaf = GcUnpackedLeaf::mk_z(rn.cnt());
                out_rest = had_sent ? gc_with_sent(rest) : rest;
                return GC_ERR_OK;
            } else if (tag == GC_ROPE_TAG_N1) {
                uint32_t rest = GC_RID_EMPTY;
                while (rlen > 0u) {
                    int32_t err = join_balanced(rest, gc_ld_ca_u32(&sbuf[--rlen]), rest);
                    if (err != GC_ERR_OK) return err;
                }
                out_leaf = GcUnpackedLeaf::mk_s1(rn.top_sym, rn.cnt(), rn.a);
                out_rest = had_sent ? gc_with_sent(rest) : rest;
                return GC_ERR_OK;
            } else if (tag == GC_ROPE_TAG_N) {
                GramSegSlot sn = ld_seg(rn.a);
                uint32_t rest = GC_RID_EMPTY;
                if (rn.cnt() > 1ULL) {
                    int32_t err = mk_n(rn.a, rn.cnt() - 1ULL, rest);
                    if (err != GC_ERR_OK) return err;
                }
                while (rlen > 0u) {
                    int32_t err = join_balanced(rest, gc_ld_ca_u32(&sbuf[--rlen]), rest);
                    if (err != GC_ERR_OK) return err;
                }
                out_leaf = GcUnpackedLeaf::mk_s1(sn.sym, sn.cnt, sn.nxt);
                out_rest = had_sent ? gc_with_sent(rest) : rest;
                return GC_ERR_OK;
            } else {
                return GC_ERR_OVERFLOW;
            }
        }
    }

    __host__ __device__ __forceinline__ int32_t unpack_front(
        uint32_t rid, GcUnpackedLeaf& out_leaf, uint32_t& out_rest
    ) const {
        int32_t err = unpack_front_single(rid, out_leaf, out_rest);
        if (err != GC_ERR_OK) return err;
        if (out_leaf.is_z()) {
            while (gc_pure_rid(out_rest) != GC_RID_EMPTY &&
                   ld_rope(gc_pure_rid(out_rest)).top_sym == 0u) {
                GcUnpackedLeaf next_z{};
                uint32_t next_rest = GC_RID_EMPTY;
                err = unpack_front_single(out_rest, next_z, next_rest);
                if (err != GC_ERR_OK) return err;
                uint64_t sum = 0ULL;
                if (!gc_chk_add_u64(out_leaf.cnt, next_z.cnt, sum)) return GC_ERR_OVERFLOW;
                out_leaf.cnt = sum;
                out_rest = next_rest;
            }
        }
        return GC_ERR_OK;
    }

    __host__ __device__ __forceinline__ int32_t prepend_z(
        uint64_t cnt, uint32_t rest, uint32_t& out_id
    ) const {
        bool had_sent = gc_is_sent(rest);
        uint32_t rp = gc_pure_rid(rest);
        if (rp == GC_RID_EMPTY) {
            uint32_t z = 0u;
            int32_t err = mk_z(cnt, z);
            if (err != GC_ERR_OK) return err;
            out_id = had_sent ? gc_with_sent(z) : z;
            return GC_ERR_OK;
        }
        GramRopeSlot nr = ld_rope(rp);
        if (nr.tag() == GC_ROPE_TAG_Z) {
            uint64_t sum = 0ULL;
            if (!gc_chk_add_u64(cnt, nr.cnt(), sum)) return GC_ERR_OVERFLOW;
            uint32_t z = 0u;
            int32_t err = mk_z(sum, z);
            if (err != GC_ERR_OK) return err;
            out_id = had_sent ? gc_with_sent(z) : z;
            return GC_ERR_OK;
        }
        if (nr.top_sym == 0u) {
            GcUnpackedLeaf first{};
            uint32_t tail = GC_RID_EMPTY;
            int32_t err = unpack_front(rest, first, tail);
            if (err != GC_ERR_OK) return err;
            uint64_t sum = 0ULL;
            if (!gc_chk_add_u64(cnt, first.cnt, sum)) return GC_ERR_OVERFLOW;
            uint32_t z = 0u;
            err = mk_z(sum, z);
            if (err != GC_ERR_OK) return err;
            return join_balanced(z, tail, out_id);
        }
        uint32_t z = 0u;
        int32_t err = mk_z(cnt, z);
        if (err != GC_ERR_OK) return err;
        return join_balanced(z, rest, out_id);
    }

    __host__ __device__ __forceinline__ int32_t prepend_n1(
        uint32_t sym, uint64_t top_cnt, uint32_t tail_seg, uint32_t rest, uint32_t& out_id
    ) const {
        uint32_t rp = gc_pure_rid(rest);
        uint32_t n = 0u;
        int32_t err = mk_n1(sym, top_cnt, tail_seg, n);
        if (err != GC_ERR_OK) return err;
        if (rp == GC_RID_EMPTY) {
            out_id = gc_is_sent(rest) ? gc_with_sent(n) : n;
            return GC_ERR_OK;
        }
        return join_balanced(n, rest, out_id);
    }

    // 100% Iterative Stackless Exact Barrier Decomposition (ZERO recursion!)
    __host__ __device__ IN4IN_NOINLINE int32_t split_barrier(
        uint32_t rid, uint32_t mx, uint32_t& out_pref, uint32_t& out_tail
    ) const {
        bool had_sent = gc_is_sent(rid);
        uint32_t cur = gc_pure_rid(rid);
        GcSplitFrame* sstk = scratch->split_stk;
        uint32_t sp = 0u;
        uint32_t pref = GC_RID_EMPTY;
        uint32_t tail = GC_RID_EMPTY;

        while (true) {
            GramRopeSlot rn = ld_rope(cur);
            if (rn.top_sym > mx) {
                pref = GC_RID_EMPTY;
                tail = cur;
                break;
            }
            if (rn.max_top <= mx) {
                pref = cur;
                tail = GC_RID_EMPTY;
                break;
            }
            uint32_t l = rn.a;
            uint32_t r = rn.right();
            if (ld_rope(l).max_top > mx) {
                if (sp >= GC_MAX_ROPE_DEPTH) {
                    ctrl->diag_workbuf_ovf += 1ULL;
                    return GC_ERR_OVERFLOW;
                }
                sstk[sp++] = GcSplitFrame{0u, {0u, 0u, 0u}, r};
                cur = l;
            } else if (ld_rope(r).top_sym > mx) {
                pref = l;
                tail = r;
                break;
            } else {
                if (sp >= GC_MAX_ROPE_DEPTH) {
                    ctrl->diag_workbuf_ovf += 1ULL;
                    return GC_ERR_OVERFLOW;
                }
                sstk[sp++] = GcSplitFrame{1u, {0u, 0u, 0u}, l};
                cur = r;
            }
        }

        while (sp > 0u) {
            GcSplitFrame fr = ld_sframe(--sp);
            int32_t err = GC_ERR_OK;
            if (fr.side == 0u) {
                err = join_balanced(tail, fr.sibling, tail);
            } else {
                err = join_balanced(fr.sibling, pref, pref);
            }
            if (err != GC_ERR_OK) return err;
        }
        out_pref = pref;
        out_tail = had_sent ? gc_with_sent(tail) : tail;
        return GC_ERR_OK;
    }

    __host__ __device__ __forceinline__ int32_t rebuild_left_spine_buf(
        uint32_t acc, uint32_t rlen, bool had_sent, uint32_t& out_id
    ) const {
        uint32_t* sbuf = scratch->spine_buf;
        while (rlen > 0u) {
            uint32_t r = gc_ld_ca_u32(&sbuf[--rlen]);
            int32_t err = mk_cat_raw(acc, r, acc);
            if (err != GC_ERR_OK) return err;
        }
        out_id = had_sent ? gc_with_sent(acc) : acc;
        return GC_ERR_OK;
    }

    // 48C Exact `top_aff` shift `c -> c + dm` (`c + dm >= 1`)
    __host__ __device__ IN4IN_NOINLINE int32_t apply_top_aff_rope(
        uint32_t rid, uint32_t mx, int32_t dm, uint32_t& out_id
    ) const {
        if (dm == 0) { out_id = rid; return GC_ERR_OK; }
        bool had_sent = gc_is_sent(rid);
        uint32_t cur = gc_pure_rid(rid);
        GramRopeSlot rn0 = ld_rope(cur);
        if (rn0.tag() == GC_ROPE_TAG_N1) {
            int64_t nc64 = 0;
            if (rn0.cnt() > 9223372036854775807ULL ||
                !gc_chk_add_i64(static_cast<int64_t>(rn0.cnt()), static_cast<int64_t>(dm), nc64) ||
                nc64 < 1LL) {
                return GC_ERR_OVERFLOW;
            }
            uint32_t nl = 0u;
            int32_t err = mk_n1(mx, static_cast<uint64_t>(nc64), rn0.a, nl);
            if (err != GC_ERR_OK) return err;
            out_id = had_sent ? gc_with_sent(nl) : nl;
            return GC_ERR_OK;
        }
        uint32_t* sbuf = scratch->spine_buf;
        uint32_t rlen = 0u;
        while (true) {
            GramRopeSlot rn = ld_rope(cur);
            uint8_t tag = rn.tag();
            if (tag == GC_ROPE_TAG_CAT) {
                if (rlen >= GC_MAX_ROPE_DEPTH) return GC_ERR_OVERFLOW;
                sbuf[rlen++] = rn.right();
                cur = rn.a;
            } else if (tag == GC_ROPE_TAG_N1) {
                int64_t nc64 = 0;
                if (rn.cnt() > 9223372036854775807ULL ||
                    !gc_chk_add_i64(static_cast<int64_t>(rn.cnt()), static_cast<int64_t>(dm), nc64) ||
                    nc64 < 1LL) {
                    return GC_ERR_OVERFLOW;
                }
                uint32_t nl = 0u;
                int32_t err = mk_n1(mx, static_cast<uint64_t>(nc64), rn.a, nl);
                if (err != GC_ERR_OK) return err;
                return rebuild_left_spine_buf(nl, rlen, had_sent, out_id);
            } else if (tag == GC_ROPE_TAG_N) {
                GramSegSlot sn = ld_seg(rn.a);
                int64_t nc64 = 0;
                if (sn.cnt > 9223372036854775807ULL ||
                    !gc_chk_add_i64(static_cast<int64_t>(sn.cnt), static_cast<int64_t>(dm), nc64) ||
                    nc64 < 1LL) {
                    return GC_ERR_OVERFLOW;
                }
                uint32_t nl1 = 0u, rest = 0u, merged = 0u;
                int32_t err = mk_n1(mx, static_cast<uint64_t>(nc64), sn.nxt, nl1);
                if (err != GC_ERR_OK) return err;
                err = mk_n(rn.a, rn.cnt() - 1ULL, rest);
                if (err != GC_ERR_OK) return err;
                while (rlen > 0u) {
                    err = join_balanced(rest, gc_ld_ca_u32(&sbuf[--rlen]), rest);
                    if (err != GC_ERR_OK) return err;
                }
                err = join_balanced(nl1, rest, merged);
                if (err != GC_ERR_OK) return err;
                out_id = had_sent ? gc_with_sent(merged) : merged;
                return GC_ERR_OK;
            } else {
                return GC_ERR_OVERFLOW;
            }
        }
    }

    // 48C Exact `z_aff` shift `n0 -> n0 + d0` (`n0 + d0 >= 1`)
    __host__ __device__ IN4IN_NOINLINE int32_t apply_z_aff_rope(
        uint32_t rid, int32_t d0, uint32_t& out_id
    ) const {
        if (d0 == 0) { out_id = rid; return GC_ERR_OK; }
        bool had_sent = gc_is_sent(rid);
        uint32_t cur = gc_pure_rid(rid);
        GramRopeSlot rn0 = ld_rope(cur);
        if (rn0.tag() == GC_ROPE_TAG_Z) {
            int64_t nc64 = 0;
            if (rn0.cnt() > 9223372036854775807ULL ||
                !gc_chk_add_i64(static_cast<int64_t>(rn0.cnt()), static_cast<int64_t>(d0), nc64) ||
                nc64 < 1LL) {
                return GC_ERR_OVERFLOW;
            }
            uint32_t nl = 0u;
            int32_t err = mk_z(static_cast<uint64_t>(nc64), nl);
            if (err != GC_ERR_OK) return err;
            out_id = had_sent ? gc_with_sent(nl) : nl;
            return GC_ERR_OK;
        }
        uint32_t* sbuf = scratch->spine_buf;
        uint32_t rlen = 0u;
        while (true) {
            GramRopeSlot rn = ld_rope(cur);
            uint8_t tag = rn.tag();
            if (tag == GC_ROPE_TAG_CAT) {
                if (rlen >= GC_MAX_ROPE_DEPTH) return GC_ERR_OVERFLOW;
                sbuf[rlen++] = rn.right();
                cur = rn.a;
            } else if (tag == GC_ROPE_TAG_Z) {
                int64_t nc64 = 0;
                if (rn.cnt() > 9223372036854775807ULL ||
                    !gc_chk_add_i64(static_cast<int64_t>(rn.cnt()), static_cast<int64_t>(d0), nc64) ||
                    nc64 < 1LL) {
                    return GC_ERR_OVERFLOW;
                }
                uint32_t nl = 0u;
                int32_t err = mk_z(static_cast<uint64_t>(nc64), nl);
                if (err != GC_ERR_OK) return err;
                return rebuild_left_spine_buf(nl, rlen, had_sent, out_id);
            } else {
                return GC_ERR_OVERFLOW;
            }
        }
    }

    __host__ __device__ IN4IN_NOINLINE int32_t step_pos_rope(
        uint32_t rid, uint32_t i, uint32_t& out_id
    ) const {
        if (rid == GC_RID_SENTINEL) return GC_ERR_NEEDMORE;
        bool had_sent = gc_is_sent(rid);
        uint32_t cur = gc_pure_rid(rid);
        if (ld_rope(cur).top_sym > i) { out_id = rid; return GC_ERR_OK; }
        {
            uint32_t* sbuf = scratch->spine_buf;
            uint32_t rlen = 0u;
            while (true) {
                GramRopeSlot rn = ld_rope(cur);
                uint8_t tag = rn.tag();
                if (tag == GC_ROPE_TAG_CAT) {
                    if (rlen >= GC_MAX_ROPE_DEPTH) break;
                    sbuf[rlen++] = rn.right();
                    cur = rn.a;
                } else if (tag == GC_ROPE_TAG_N1) {
                    if (rn.top_sym > i) { out_id = rid; return GC_ERR_OK; }
                    uint32_t nl = 0u;
                    int32_t err = GC_ERR_OK;
                    if (rn.top_sym == i) {
                        uint64_t nc = 0ULL;
                        if (!gc_chk_add_u64(rn.cnt(), 1ULL, nc)) return GC_ERR_OVERFLOW;
                        err = mk_n1(i, nc, rn.a, nl);
                    } else {
                        uint32_t sid = 0u;
                        err = intern_seg(rn.top_sym, rn.cnt(), rn.a, sid);
                        if (err == GC_ERR_OK) err = mk_n1(i, 1ULL, sid, nl);
                    }
                    if (err != GC_ERR_OK) return err;
                    return rebuild_left_spine_buf(nl, rlen, had_sent, out_id);
                } else if (tag == GC_ROPE_TAG_Z && rn.cnt() >= 2ULL) {
                    uint32_t nl = 0u;
                    int32_t err = mk_z(rn.cnt() - 1ULL, nl);
                    if (err != GC_ERR_OK) return err;
                    return rebuild_left_spine_buf(nl, rlen, had_sent, out_id);
                } else {
                    break;
                }
            }
        }
        GcUnpackedLeaf top{};
        uint32_t rest = GC_RID_EMPTY;
        int32_t err = unpack_front(rid, top, rest);
        if (err != GC_ERR_OK) return err;
        if (!top.is_z()) {
            if (top.sym > i) { out_id = rid; return GC_ERR_OK; }
            if (top.sym == i) {
                uint64_t nc = 0ULL;
                if (!gc_chk_add_u64(top.cnt, 1ULL, nc)) return GC_ERR_OVERFLOW;
                return prepend_n1(i, nc, top.tail_seg, rest, out_id);
            } else {
                uint32_t sid = 0u;
                err = intern_seg(top.sym, top.cnt, top.tail_seg, sid);
                if (err != GC_ERR_OK) return err;
                return prepend_n1(i, 1ULL, sid, rest, out_id);
            }
        }
        uint64_t n0 = top.cnt;
        if (n0 >= 2ULL) return prepend_z(n0 - 1ULL, rest, out_id);
        if (rest == GC_RID_EMPTY) return mk_n1(i, 1ULL, 0u, out_id);
        GcUnpackedLeaf second{};
        uint32_t rest2 = GC_RID_EMPTY;
        err = unpack_front(rest, second, rest2);
        if (err != GC_ERR_OK) return err;
        if (second.is_z() || second.sym < i) {
            out_id = rest;
            return GC_ERR_OK;
        }
        if (second.sym == i) {
            uint32_t tail = GC_RID_EMPTY;
            if (second.cnt >= 2ULL) {
                err = prepend_n1(i, second.cnt - 1ULL, second.tail_seg, rest2, tail);
            } else if (second.tail_seg == 0u) {
                err = prepend_z(1ULL, rest2, tail);
            } else {
                GramSegSlot tn = ld_seg(second.tail_seg);
                err = prepend_n1(tn.sym, tn.cnt, tn.nxt, rest2, tail);
            }
            if (err != GC_ERR_OK) return err;
            return prepend_n1(i, 1ULL, 0u, tail, out_id);
        }
        return prepend_n1(i, 1ULL, 0u, rest, out_id);
    }

    __host__ __device__ IN4IN_NOINLINE int32_t step_neg_rope(
        uint32_t rid, uint32_t i, uint32_t& out_id
    ) const {
        if (rid == GC_RID_SENTINEL) return GC_ERR_NEEDMORE;
        bool had_sent = gc_is_sent(rid);
        uint32_t cur = gc_pure_rid(rid);
        if (ld_rope(cur).top_sym > i) { out_id = rid; return GC_ERR_OK; }
        {
            uint32_t* sbuf = scratch->spine_buf;
            uint32_t rlen = 0u;
            while (true) {
                GramRopeSlot rn = ld_rope(cur);
                uint8_t tag = rn.tag();
                if (tag == GC_ROPE_TAG_CAT) {
                    if (rlen >= GC_MAX_ROPE_DEPTH) break;
                    sbuf[rlen++] = rn.right();
                    cur = rn.a;
                } else if (tag == GC_ROPE_TAG_Z) {
                    uint64_t nc = 0ULL;
                    if (!gc_chk_add_u64(rn.cnt(), 1ULL, nc)) return GC_ERR_OVERFLOW;
                    uint32_t nl = 0u;
                    int32_t err = mk_z(nc, nl);
                    if (err != GC_ERR_OK) return err;
                    return rebuild_left_spine_buf(nl, rlen, had_sent, out_id);
                } else if (tag == GC_ROPE_TAG_N1) {
                    if (rn.top_sym > i) { out_id = rid; return GC_ERR_OK; }
                    if (rn.top_sym < i) return join_balanced(GC_RID_ONE, rid, out_id);
                    if (rn.cnt() >= 2ULL) {
                        uint32_t nl = 0u;
                        int32_t err = mk_n1(i, rn.cnt() - 1ULL, rn.a, nl);
                        if (err != GC_ERR_OK) return err;
                        return rebuild_left_spine_buf(nl, rlen, had_sent, out_id);
                    }
                    if (rn.a != 0u) {
                        GramSegSlot tn = ld_seg(rn.a);
                        uint32_t nl = 0u;
                        int32_t err = mk_n1(tn.sym, tn.cnt, tn.nxt, nl);
                        if (err != GC_ERR_OK) return err;
                        return rebuild_left_spine_buf(nl, rlen, had_sent, out_id);
                    }
                    break;
                } else {
                    break;
                }
            }
        }
        GcUnpackedLeaf top{};
        uint32_t rest = GC_RID_EMPTY;
        int32_t err = unpack_front(rid, top, rest);
        if (err != GC_ERR_OK) return err;
        if (top.is_z()) {
            uint64_t nc = 0ULL;
            if (!gc_chk_add_u64(top.cnt, 1ULL, nc)) return GC_ERR_OVERFLOW;
            return prepend_z(nc, rest, out_id);
        }
        if (top.sym > i) { out_id = rid; return GC_ERR_OK; }
        if (top.sym < i) return prepend_z(1ULL, rid, out_id);
        if (top.cnt >= 2ULL) return prepend_n1(i, top.cnt - 1ULL, top.tail_seg, rest, out_id);
        if (top.tail_seg != 0u) {
            GramSegSlot tn = ld_seg(top.tail_seg);
            return prepend_n1(tn.sym, tn.cnt, tn.nxt, rest, out_id);
        }
        if (rest == GC_RID_EMPTY) { out_id = GC_RID_ONE; return GC_ERR_OK; }
        GcUnpackedLeaf second{};
        uint32_t rest2 = GC_RID_EMPTY;
        err = unpack_front(rest, second, rest2);
        if (err != GC_ERR_OK) return err;
        if (second.is_z()) {
            uint32_t tail = rest2;
            if (second.cnt > 1ULL) {
                err = prepend_z(second.cnt - 1ULL, rest2, tail);
                if (err != GC_ERR_OK) return err;
            }
            uint32_t mid = 0u;
            err = prepend_n1(i, 1ULL, 0u, tail, mid);
            if (err != GC_ERR_OK) return err;
            return prepend_z(1ULL, mid, out_id);
        }
        if (second.sym > i) return prepend_z(1ULL, rest, out_id);
        uint32_t mid = 0u;
        if (second.sym == i) {
            uint64_t nc = 0ULL;
            if (!gc_chk_add_u64(second.cnt, 1ULL, nc)) return GC_ERR_OVERFLOW;
            err = prepend_n1(i, nc, second.tail_seg, rest2, mid);
        } else {
            uint32_t sid2 = 0u;
            err = intern_seg(second.sym, second.cnt, second.tail_seg, sid2);
            if (err == GC_ERR_OK) err = prepend_n1(i, 1ULL, sid2, rest2, mid);
        }
        if (err != GC_ERR_OK) return err;
        return prepend_z(1ULL, mid, out_id);
    }

    __host__ __device__ IN4IN_NOINLINE int32_t step_pow1_rope(
        uint32_t rid, int64_t k, uint32_t& out_id
    ) const {
        if (k == 0LL) { out_id = rid; return GC_ERR_OK; }
        if (rid == GC_RID_SENTINEL) return GC_ERR_NEEDMORE;
        if (ld_rope(gc_pure_rid(rid)).top_sym > 1u) { out_id = rid; return GC_ERR_OK; }
        GcUnpackedLeaf top{};
        uint32_t rest = GC_RID_EMPTY;
        int32_t err = unpack_front(rid, top, rest);
        if (err != GC_ERR_OK) return err;
        if (k < 0LL) {
            uint64_t m = static_cast<uint64_t>(-k);
            if (top.is_z()) {
                uint64_t nc = 0ULL;
                if (!gc_chk_add_u64(top.cnt, m, nc)) return GC_ERR_OVERFLOW;
                return prepend_z(nc, rest, out_id);
            }
            if (top.sym > 1u) { out_id = rid; return GC_ERR_OK; }
            if (m < top.cnt) return prepend_n1(1u, top.cnt - m, 0u, rest, out_id);
            uint64_t rem = m - top.cnt;
            uint32_t pre = 0u, cur = 0u;
            err = prepend_n1(1u, 1ULL, 0u, rest, pre);
            if (err != GC_ERR_OK) return err;
            err = step_neg_rope(pre, 1u, cur);
            if (err != GC_ERR_OK) return err;
            if (rem > 0ULL) {
                GcUnpackedLeaf ct{};
                uint32_t cr = 0u;
                err = unpack_front(cur, ct, cr);
                if (err != GC_ERR_OK) return err;
                uint64_t nc = 0ULL;
                if (!gc_chk_add_u64(ct.cnt, rem, nc)) return GC_ERR_OVERFLOW;
                err = prepend_z(nc, cr, cur);
                if (err != GC_ERR_OK) return err;
            }
            out_id = cur;
            return GC_ERR_OK;
        } else {
            uint64_t m = static_cast<uint64_t>(k);
            if (!top.is_z()) {
                if (top.sym > 1u) { out_id = rid; return GC_ERR_OK; }
                uint64_t nc = 0ULL;
                if (!gc_chk_add_u64(top.cnt, m, nc)) return GC_ERR_OVERFLOW;
                return prepend_n1(1u, nc, 0u, rest, out_id);
            }
            uint64_t n0 = top.cnt;
            if (m < n0) return prepend_z(n0 - m, rest, out_id);
            uint64_t rem = m - n0;
            uint32_t pre = 0u, cur = 0u;
            err = prepend_z(1ULL, rest, pre);
            if (err != GC_ERR_OK) return err;
            err = step_pos_rope(pre, 1u, cur);
            if (err != GC_ERR_OK) return err;
            if (rem > 0ULL) {
                GcUnpackedLeaf ct{};
                uint32_t cr = 0u;
                err = unpack_front(cur, ct, cr);
                if (err != GC_ERR_OK) return err;
                uint64_t nc = 0ULL;
                if (!gc_chk_add_u64(ct.cnt, rem, nc)) return GC_ERR_OVERFLOW;
                err = prepend_n1(1u, nc, 0u, cr, cur);
                if (err != GC_ERR_OK) return err;
            }
            out_id = cur;
            return GC_ERR_OK;
        }
    }

    // -------------------------------------------------------------------------
    // Memo Tables (4-Way Cache-Aligned `gram_memo`, `eq_memo`, `word_ord`)
    // -------------------------------------------------------------------------

    __host__ __device__ __forceinline__ static uint32_t memo_bucket(
        int32_t w, uint32_t in_rid, uint32_t mask
    ) {
        uint64_t x = (static_cast<uint64_t>(static_cast<uint32_t>(w)) * 0x9e3779b97f4a7c15ULL) ^
                     (static_cast<uint64_t>(in_rid) * 0xbf58476d1ce4e5b9ULL);
        x ^= x >> 31;
        x *= 0x94d049bb133111ebULL;
        return (static_cast<uint32_t>(x ^ (x >> 29)) & ~3u) & mask;
    }

    __host__ __device__ __forceinline__ bool memo_get(int32_t w, uint32_t in_rid, uint32_t& out_rid) const {
        uint32_t base = memo_bucket(w, in_rid, gc_ld_ca_u32(&ctrl->gram_memo_mask));
        uint32_t ep = gc_ld_ca_u32(&ctrl->memo_epoch);
        for (uint32_t way = 0u; way < 4u; ++way) {
            GramMemoSlot sl = ld_memo(base + way);
            if (sl.epoch == ep && sl.w == w && sl.in_rid == in_rid) {
                out_rid = sl.out_rid;
                return true;
            }
        }
        return false;
    }

    __host__ __device__ __forceinline__ void memo_put(int32_t w, uint32_t in_rid, uint32_t out_rid) const {
        uint32_t base = memo_bucket(w, in_rid, gc_ld_ca_u32(&ctrl->gram_memo_mask));
        uint32_t ep = gc_ld_ca_u32(&ctrl->memo_epoch);
        for (uint32_t way = 0u; way < 4u; ++way) {
            GramMemoSlot sl = ld_memo(base + way);
            if (sl.epoch != ep || (sl.w == w && sl.in_rid == in_rid)) {
                gram_memo[base + way] = GramMemoSlot{ep, w, in_rid, out_rid};
                return;
            }
        }
        uint32_t vic = (static_cast<uint32_t>(w) ^ gc_rotl32(in_rid, 7u)) & 3u;
        gram_memo[base + vic] = GramMemoSlot{ep, w, in_rid, out_rid};
    }

    __host__ __device__ __forceinline__ void seed_from_zero(int32_t w, uint32_t out_rid) const {
        if (gc_ld_ca_u32(&ctrl->saturated) == 0u && w != RW_ID && w != RW_UNKNOWN && out_rid != GC_RID_EMPTY) {
            memo_put(w, GC_RID_ONE, out_rid);
        }
    }

    __host__ __device__ __forceinline__ static void eq_slice_key(
        uint32_t a, uint64_t off_a, uint32_t b, uint64_t off_b,
        uint32_t& x, uint64_t& ox, uint32_t& y, uint64_t& oy
    ) {
        if (a < b || (a == b && off_a <= off_b)) {
            x = a; ox = off_a; y = b; oy = off_b;
        } else {
            x = b; ox = off_b; y = a; oy = off_a;
        }
    }

    __host__ __device__ __forceinline__ uint32_t eq_slice_bucket(
        uint32_t x, uint64_t ox, uint32_t y, uint64_t oy, uint64_t len
    ) const {
        uint64_t h = (static_cast<uint64_t>(x) * 0x9e3779b97f4a7c15ULL) ^
                     (static_cast<uint64_t>(y) * 0xbf58476d1ce4e5b9ULL) ^
                     rotl64(ox, 13u) ^ rotl64(oy, 29u) ^
                     (len * 0x94d049bb133111ebULL);
        h ^= h >> 31;
        h *= 0x94d049bb133111ebULL;
        return (static_cast<uint32_t>(h ^ (h >> 29)) & ~3u) & gc_ld_ca_u32(&ctrl->eq_memo_mask);
    }

    __host__ __device__ __forceinline__ bool eq_memo_has(
        uint32_t a, uint64_t off_a, uint32_t b, uint64_t off_b, uint64_t len
    ) const {
        if (eq_memo == nullptr) return false;
        uint32_t x = 0u, y = 0u;
        uint64_t ox = 0ULL, oy = 0ULL;
        eq_slice_key(a, off_a, b, off_b, x, ox, y, oy);
        uint32_t base = eq_slice_bucket(x, ox, y, oy, len);
        uint32_t ep = gc_ld_ca_u32(&ctrl->memo_epoch);
        for (uint32_t way = 0u; way < 4u; ++way) {
            GcEqMemoSlot sl = ld_eq(base + way);
            if (sl.epoch == ep && sl.a == x && sl.b == y &&
                sl.off_a == ox && sl.off_b == oy && sl.len == len) {
                return true;
            }
        }
        return false;
    }

    __host__ __device__ __forceinline__ void eq_memo_put(
        uint32_t a, uint64_t off_a, uint32_t b, uint64_t off_b, uint64_t len
    ) const {
        if (eq_memo == nullptr || (a == b && off_a == off_b)) return;
        uint32_t x = 0u, y = 0u;
        uint64_t ox = 0ULL, oy = 0ULL;
        eq_slice_key(a, off_a, b, off_b, x, ox, y, oy);
        uint32_t base = eq_slice_bucket(x, ox, y, oy, len);
        uint32_t ep = gc_ld_ca_u32(&ctrl->memo_epoch);
        for (uint32_t way = 0u; way < 4u; ++way) {
            GcEqMemoSlot sl = ld_eq(base + way);
            if (sl.epoch != ep || (sl.a == x && sl.b == y &&
                sl.off_a == ox && sl.off_b == oy && sl.len == len)) {
                eq_memo[base + way] = GcEqMemoSlot{ep, x, y, 0u, ox, oy, len, {0ULL, 0ULL, 0ULL}};
                return;
            }
        }
        uint32_t vic = (x ^ gc_rotl32(y, 5u) ^ static_cast<uint32_t>(ox)) & 3u;
        eq_memo[base + vic] = GcEqMemoSlot{ep, x, y, 0u, ox, oy, len, {0ULL, 0ULL, 0ULL}};
    }

    // -------------------------------------------------------------------------
    // 100% Iterative Stackless Rope Comparator (`cmp_slices_iter` + `cmp_exact_ropes`)
    // -------------------------------------------------------------------------

    struct LeafCur {
        bool     is_z;
        uint32_t seg_root;
        uint32_t cur_seg;
        uint32_t cur_sym;
        uint64_t cur_cnt;

        __host__ __device__ static LeafCur init(const GramSegSlot* segs, GramRopeSlot rn, uint64_t off) {
            if (rn.tag() == GC_ROPE_TAG_Z) {
                return LeafCur{true, 0u, 0xFFFFFFFFu, 0u, ~0ULL};
            }
            if (rn.tag() == GC_ROPE_TAG_N1) {
                uint64_t skip = off;
                if (skip < rn.cnt()) {
                    return LeafCur{false, 0xFFFFFFFFu, rn.a, rn.top_sym, rn.cnt() - skip};
                }
                skip -= rn.cnt();
                uint32_t s = rn.a;
                while (true) {
                    if (s == 0u) return LeafCur{false, 0xFFFFFFFFu, 0xFFFFFFFFu, 0u, 1ULL};
                    GramSegSlot sn = gc_ld_ca_32(&segs[s]);
                    if (skip < sn.cnt) return LeafCur{false, 0xFFFFFFFFu, sn.nxt, sn.sym, sn.cnt - skip};
                    skip -= sn.cnt;
                    s = sn.nxt;
                }
            }
            uint32_t root = rn.a;
            uint64_t sl = gc_ld_ca_32(&segs[root]).sym_len;
            uint64_t skip = (sl > 0ULL) ? (off % sl) : 0ULL;
            uint32_t s = root;
            while (true) {
                if (s == 0u) return LeafCur{false, root, 0xFFFFFFFFu, 0u, 1ULL};
                GramSegSlot sn = gc_ld_ca_32(&segs[s]);
                if (skip < sn.cnt) return LeafCur{false, root, sn.nxt, sn.sym, sn.cnt - skip};
                skip -= sn.cnt;
                s = sn.nxt;
            }
        }

        __host__ __device__ __forceinline__ void refill(const GramSegSlot* segs) {
            if (cur_cnt > 0ULL || is_z) return;
            uint32_t s = (cur_seg == 0xFFFFFFFFu) ? seg_root : cur_seg;
            if (s == 0u) {
                cur_sym = 0u; cur_cnt = 1ULL; cur_seg = 0xFFFFFFFFu;
            } else {
                GramSegSlot sn = gc_ld_ca_32(&segs[s]);
                cur_sym = sn.sym; cur_cnt = sn.cnt; cur_seg = sn.nxt;
            }
        }
    };

    __host__ __device__ IN4IN_NOINLINE int8_t cmp_leaf_slices(
        GramRopeSlot na, uint64_t off_a, GramRopeSlot nb, uint64_t off_b, uint64_t rem
    ) const {
        if (na.tag() == GC_ROPE_TAG_Z && nb.tag() == GC_ROPE_TAG_Z) return GC_ORD_EQUAL;
        if (na.tag() == GC_ROPE_TAG_N && nb.tag() == GC_ROPE_TAG_N && na.a == nb.a) {
            uint64_t sl = ld_seg(na.a).sym_len;
            if (sl > 0ULL && (off_a % sl) == (off_b % sl)) return GC_ORD_EQUAL;
        }
        if (na.tag() == GC_ROPE_TAG_N1 && nb.tag() == GC_ROPE_TAG_N1 &&
            na.top_sym == nb.top_sym && na.a == nb.a && na.cnt() == nb.cnt() && off_a == off_b) {
            return GC_ORD_EQUAL;
        }
        LeafCur ca = LeafCur::init(seg_nodes, na, off_a);
        LeafCur cb = LeafCur::init(seg_nodes, nb, off_b);
        for (uint32_t it = 0u; it < 4096u; ++it) {
            if (rem == 0ULL) return GC_ORD_EQUAL;
            ca.refill(seg_nodes);
            cb.refill(seg_nodes);
            if (ca.cur_sym != cb.cur_sym) return gc_cmp_u32(cb.cur_sym, ca.cur_sym);
            uint64_t m = (ca.cur_cnt < cb.cur_cnt) ? ca.cur_cnt : cb.cur_cnt;
            if (rem < m) m = rem;
            if (!ca.is_z) ca.cur_cnt -= m;
            if (!cb.is_z) cb.cur_cnt -= m;
            rem -= m;
        }
        return GC_ORD_UNKNOWN;
    }

    __host__ __device__ IN4IN_NOINLINE int8_t cmp_slices_iter(
        uint32_t rid_a, uint32_t rid_b, uint64_t min_len
    ) const {
        CmpSliceFrame* cstk = scratch->cmp_stk;
        uint32_t sp = 0u;
        cstk[sp++] = CmpSliceFrame{0u, {0u, 0u, 0u}, rid_a, rid_b, 0u, 0ULL, 0ULL, min_len, 0ULL};
        uint32_t steps = 0u;

        while (sp > 0u) {
            CmpSliceFrame f = ld_cmpframe(--sp);
            if (f.kind == 1u) {
                eq_memo_put(f.a, f.off_a, f.b, f.off_b, f.len);
                continue;
            }
            uint32_t a = f.a, b = f.b;
            uint64_t off_a = f.off_a, off_b = f.off_b, len = f.len;
            if (a == b && off_a == off_b) continue;

            while (true) {
                GramRopeSlot na = ld_rope(a);
                if (na.tag() != GC_ROPE_TAG_CAT) break;
                uint64_t ll = ld_rope(na.a).sym_len;
                if (off_a + len <= ll) { a = na.a; }
                else if (off_a >= ll) { a = na.right(); off_a -= ll; }
                else break;
            }
            while (true) {
                GramRopeSlot nb = ld_rope(b);
                if (nb.tag() != GC_ROPE_TAG_CAT) break;
                uint64_t ll = ld_rope(nb.a).sym_len;
                if (off_b + len <= ll) { b = nb.a; }
                else if (off_b >= ll) { b = nb.right(); off_b -= ll; }
                else break;
            }
            if (a == b && off_a == off_b) continue;

            GramRopeSlot na = ld_rope(a);
            GramRopeSlot nb = ld_rope(b);
            if (off_a == 0ULL && off_b == 0ULL && na.top_sym != nb.top_sym) {
                return gc_cmp_u32(nb.top_sym, na.top_sym);
            }
            bool a_cat = (na.tag() == GC_ROPE_TAG_CAT);
            bool b_cat = (nb.tag() == GC_ROPE_TAG_CAT);
            if ((a_cat || b_cat) && eq_memo_has(a, off_a, b, off_b, len)) continue;

            if (++steps > 65536u) return GC_ORD_UNKNOWN;

            if (a_cat && b_cat) {
                if (sp + 3u > GC_CMP_STK_CAP) return GC_ORD_UNKNOWN;
                uint32_t al = na.a, bl = nb.a;
                uint64_t mid_a = ld_rope(al).sym_len - off_a;
                uint64_t mid_b = ld_rope(bl).sym_len - off_b;
                cstk[sp++] = CmpSliceFrame{1u, {0u, 0u, 0u}, a, b, 0u, off_a, off_b, len, 0ULL};
                if (mid_a == mid_b) {
                    cstk[sp++] = CmpSliceFrame{0u, {0u, 0u, 0u}, na.right(), nb.right(), 0u, 0ULL, 0ULL, len - mid_a, 0ULL};
                    cstk[sp++] = CmpSliceFrame{0u, {0u, 0u, 0u}, al, bl, 0u, off_a, off_b, mid_a, 0ULL};
                } else if (mid_a < mid_b) {
                    cstk[sp++] = CmpSliceFrame{0u, {0u, 0u, 0u}, na.right(), b, 0u, 0ULL, off_b + mid_a, len - mid_a, 0ULL};
                    cstk[sp++] = CmpSliceFrame{0u, {0u, 0u, 0u}, al, bl, 0u, off_a, off_b, mid_a, 0ULL};
                } else {
                    cstk[sp++] = CmpSliceFrame{0u, {0u, 0u, 0u}, a, nb.right(), 0u, off_a + mid_b, 0ULL, len - mid_b, 0ULL};
                    cstk[sp++] = CmpSliceFrame{0u, {0u, 0u, 0u}, al, bl, 0u, off_a, off_b, mid_b, 0ULL};
                }
            } else if (a_cat) {
                if (sp + 3u > GC_CMP_STK_CAP) return GC_ORD_UNKNOWN;
                uint32_t al = na.a;
                uint64_t mid = ld_rope(al).sym_len - off_a;
                cstk[sp++] = CmpSliceFrame{1u, {0u, 0u, 0u}, a, b, 0u, off_a, off_b, len, 0ULL};
                cstk[sp++] = CmpSliceFrame{0u, {0u, 0u, 0u}, na.right(), b, 0u, 0ULL, off_b + mid, len - mid, 0ULL};
                cstk[sp++] = CmpSliceFrame{0u, {0u, 0u, 0u}, al, b, 0u, off_a, off_b, mid, 0ULL};
            } else if (b_cat) {
                if (sp + 3u > GC_CMP_STK_CAP) return GC_ORD_UNKNOWN;
                uint32_t bl = nb.a;
                uint64_t mid = ld_rope(bl).sym_len - off_b;
                cstk[sp++] = CmpSliceFrame{1u, {0u, 0u, 0u}, a, b, 0u, off_a, off_b, len, 0ULL};
                cstk[sp++] = CmpSliceFrame{0u, {0u, 0u, 0u}, a, nb.right(), 0u, off_a + mid, 0ULL, len - mid, 0ULL};
                cstk[sp++] = CmpSliceFrame{0u, {0u, 0u, 0u}, a, bl, 0u, off_a, off_b, mid, 0ULL};
            } else {
                int8_t lo = cmp_leaf_slices(na, off_a, nb, off_b, len);
                if (lo != GC_ORD_EQUAL) return lo;
            }
        }
        return GC_ORD_EQUAL;
    }

    struct ExactCursor {
        uint32_t* stk;
        uint32_t  len;
        uint32_t  cur_seg;
        uint32_t  cur_n_seg;
        uint64_t  cur_n_rem;
        uint32_t  cur_sym;
        uint64_t  cur_cnt;

        __host__ __device__ __forceinline__ void init(uint32_t* buf, uint32_t rid) {
            stk = buf; len = 0u; cur_seg = 0xFFFFFFFFu;
            cur_n_seg = 0u; cur_n_rem = 0ULL; cur_sym = 0u; cur_cnt = 0ULL;
            if (rid != GC_RID_EMPTY) { stk[0] = rid; len = 1u; }
        }
        __host__ __device__ __forceinline__ bool at_node_boundary() const {
            return cur_cnt == 0ULL && cur_seg == 0xFFFFFFFFu && cur_n_rem == 0ULL;
        }
        // Returns: 1 = has symbol, 0 = EOF, -1 = stack overflow
        __host__ __device__ int refill(const GramRopeSlot* ropes_p, const GramSegSlot* segs_p) {
            while (cur_cnt == 0ULL) {
                if (cur_seg != 0xFFFFFFFFu) {
                    if (cur_seg == 0u) {
                        cur_sym = 0u; cur_cnt = 1ULL; cur_seg = 0xFFFFFFFFu;
                        return 1;
                    }
                    GramSegSlot sn = gc_ld_ca_32(&segs_p[cur_seg]);
                    cur_sym = sn.sym; cur_cnt = sn.cnt; cur_seg = sn.nxt;
                    return 1;
                }
                if (cur_n_rem > 0ULL) {
                    cur_n_rem -= 1ULL;
                    cur_seg = cur_n_seg;
                    continue;
                }
                if (len == 0u) return 0;
                uint32_t rid = gc_ld_ca_u32(&stk[--len]);
                GramRopeSlot rn = gc_ld_ca_32(&ropes_p[rid]);
                uint8_t tag = rn.tag();
                if (tag == GC_ROPE_TAG_Z) {
                    cur_sym = 0u; cur_cnt = rn.cnt(); return 1;
                } else if (tag == GC_ROPE_TAG_N1) {
                    cur_sym = rn.top_sym; cur_cnt = rn.cnt(); cur_seg = rn.a; return 1;
                } else if (tag == GC_ROPE_TAG_N) {
                    cur_n_seg = rn.a; cur_n_rem = rn.cnt() - 1ULL; cur_seg = rn.a;
                } else if (tag == GC_ROPE_TAG_CAT) {
                    if (len + 2u > GC_MAX_ROPE_DEPTH) return -1;
                    stk[len++] = rn.right();
                    stk[len++] = rn.a;
                }
            }
            return 1;
        }
    };

    __host__ __device__ IN4IN_NOINLINE int8_t cmp_exact_ropes(uint32_t rid_a, uint32_t rid_b) const {
        if (rid_a == rid_b) return GC_ORD_EQUAL;
        ExactCursor ca{}, cb{};
        ca.init(scratch->cur_a_stk, rid_a);
        cb.init(scratch->cur_b_stk, rid_b);
        for (uint32_t it = 0u; it < 4096u; ++it) {
            if (ca.at_node_boundary() && cb.at_node_boundary()) {
                if (ca.len == 0u && cb.len == 0u) return GC_ORD_EQUAL;
                if (ca.len == 0u) return GC_ORD_LESS;
                if (cb.len == 0u) return GC_ORD_GREATER;
                uint32_t ra = gc_ld_ca_u32(&ca.stk[ca.len - 1u]);
                uint32_t rb = gc_ld_ca_u32(&cb.stk[cb.len - 1u]);
                if (ra == rb) { ca.len -= 1u; cb.len -= 1u; continue; }
                GramRopeSlot na = ld_rope(ra);
                GramRopeSlot nb = ld_rope(rb);
                if (na.top_sym != nb.top_sym) return gc_cmp_u32(nb.top_sym, na.top_sym);
            }
            int ha = ca.refill(ropes, seg_nodes);
            int hb = cb.refill(ropes, seg_nodes);
            if (ha < 0 || hb < 0) return GC_ORD_UNKNOWN;
            if (ha == 0 && hb == 0) return GC_ORD_EQUAL;
            if (ha == 0) return GC_ORD_LESS;
            if (hb == 0) return GC_ORD_GREATER;
            if (ca.cur_sym != cb.cur_sym) return gc_cmp_u32(cb.cur_sym, ca.cur_sym);
            uint64_t m = (ca.cur_cnt < cb.cur_cnt) ? ca.cur_cnt : cb.cur_cnt;
            ca.cur_cnt -= m;
            cb.cur_cnt -= m;
        }
        return GC_ORD_UNKNOWN;
    }

    __host__ __device__ IN4IN_NOINLINE int8_t cmp_ropes_aligned(uint32_t rid_a, uint32_t rid_b) const {
        if (rid_a == rid_b) return GC_ORD_EQUAL;
        GramRopeSlot na = ld_rope(rid_a);
        GramRopeSlot nb = ld_rope(rid_b);
        if (na.top_sym != nb.top_sym) return gc_cmp_u32(nb.top_sym, na.top_sym);
        if (na.sym_len < ~0ULL && nb.sym_len < ~0ULL) {
            uint64_t min_len = (na.sym_len < nb.sym_len) ? na.sym_len : nb.sym_len;
            if (min_len == 0ULL) return gc_cmp_u64(na.sym_len, nb.sym_len);
            int8_t o = cmp_slices_iter(rid_a, rid_b, min_len);
            if (o != GC_ORD_UNKNOWN) {
                return (o == GC_ORD_EQUAL) ? gc_cmp_u64(na.sym_len, nb.sym_len) : o;
            }
        }
        return cmp_exact_ropes(rid_a, rid_b);
    }

    // -------------------------------------------------------------------------
    // Main Stackless `eval_rope_at` (`top_aff`/`z_aff` + Barrier + `SENT_BIT`!)
    // -------------------------------------------------------------------------

    __host__ __device__ IN4IN_NOINLINE int32_t eval_rope_at(
        int32_t wid, uint32_t in_rid, uint64_t work_budget,
        uint32_t& out_rid, uint64_t& out_ops
    ) const {
        if (wid == RW_ID) { out_rid = in_rid; out_ops = 0ULL; return GC_ERR_OK; }
        if (wid == RW_UNKNOWN) return GC_ERR_OVERFLOW;

        uint32_t gcq_en = gc_ld_ca_u32(&ctrl->gramcut_q_enabled);
        uint32_t aid0 = rw_abs_u32(wid);
        RwNodeSlot node0 = ld_dag(aid0);
        uint32_t mx0 = node0.max_idx;
        GramRopeSlot rn0 = ld_rope(in_rid);
        if (rn0.top_sym > mx0) { out_rid = in_rid; out_ops = 0ULL; return GC_ERR_OK; }

        bool has_entry_top = false, has_entry_z = false;
        int32_t entry_dm = 0, entry_d0 = 0;
        if (gcq_en != 0u) {
            if (rn0.top_sym == mx0 && mx0 >= 1u) {
                int32_t dm = 0, pm = 0;
                ld_aff(aid0).top_aff_dir(wid < 0, dm, pm);
                if (pm != GC_AFF_OVF && static_cast<int64_t>(rn0.top_cnt_lb()) + static_cast<int64_t>(pm) >= 1LL) {
                    if (dm == 0) {
                        ctrl->diag_aff_top_hits += 1ULL;
                        out_rid = in_rid; out_ops = 0ULL; return GC_ERR_OK;
                    }
                    has_entry_top = true; entry_dm = dm;
                }
            } else if (rn0.top_sym == 0u) {
                int32_t d0 = 0, p0 = 0;
                ld_aff(aid0).z_aff_dir(wid < 0, d0, p0);
                if (p0 != GC_AFF_OVF && static_cast<int64_t>(rn0.top_cnt_lb()) + static_cast<int64_t>(p0) >= 1LL) {
                    if (d0 == 0) {
                        ctrl->diag_aff_z_hits += 1ULL;
                        out_rid = in_rid; out_ops = 0ULL; return GC_ERR_OK;
                    }
                    if (rn0.tag() == GC_ROPE_TAG_Z) {
                        int64_t nc = static_cast<int64_t>(rn0.cnt()) + static_cast<int64_t>(d0);
                        if (nc >= 1LL && static_cast<uint64_t>(nc) <= GC_Z_LUT_MAX) {
                            ctrl->diag_aff_z_hits += 1ULL;
                            out_rid = static_cast<uint32_t>(nc); out_ops = 0ULL; return GC_ERR_OK;
                        }
                    }
                    has_entry_z = true; entry_d0 = d0;
                }
            }
        }

        uint32_t hit0 = GC_RID_EMPTY;
        if (memo_get(wid, in_rid, hit0) && hit0 != GC_RID_EMPTY) {
            ctrl->diag_memo_hits += 1ULL;
            out_rid = hit0; out_ops = 1ULL; return GC_ERR_OK;
        }
        if (has_entry_top) {
            ctrl->diag_aff_top_hits += 1ULL;
            uint32_t out = 0u;
            int32_t err = apply_top_aff_rope(in_rid, mx0, entry_dm, out);
            if (err != GC_ERR_OK) return err;
            memo_put(wid, in_rid, out);
            out_rid = out; out_ops = 1ULL; return GC_ERR_OK;
        }
        if (has_entry_z) {
            ctrl->diag_aff_z_hits += 1ULL;
            uint32_t out = 0u;
            int32_t err = apply_z_aff_rope(in_rid, entry_d0, out);
            if (err != GC_ERR_OK) return err;
            memo_put(wid, in_rid, out);
            out_rid = out; out_ops = 1ULL; return GC_ERR_OK;
        }

        RopeEvalFrame* estk = scratch->eval_stk;
        uint32_t sp = 0u;
        estk[sp++] = RopeEvalFrame{RFRAME_EVAL, 3u, 0u, wid, in_rid, 0u, 0u, {0u, 0u, 0u}}; // allow_strip=1, skip_memo=1
        uint32_t res_rid = in_rid;
        uint64_t ops = 0ULL;
        uint64_t loc_aff_top = 0ULL, loc_aff_z = 0ULL, loc_mhit = 0ULL, loc_mmiss = 0ULL;
        auto flush_diags = [&]() {
            if (loc_aff_top != 0ULL) ctrl->diag_aff_top_hits += loc_aff_top;
            if (loc_aff_z   != 0ULL) ctrl->diag_aff_z_hits   += loc_aff_z;
            if (loc_mhit    != 0ULL) ctrl->diag_memo_hits    += loc_mhit;
            if (loc_mmiss   != 0ULL) ctrl->diag_memo_misses  += loc_mmiss;
        };

        while (sp > 0u) {
            RopeEvalFrame fr = ld_eframe(--sp);
            bool need_more = false;

            if (fr.kind == RFRAME_EVAL) {
                int32_t w = fr.w;
                uint32_t rid = fr.a;
                bool allow_strip = (fr.flags & 1u) != 0u;
                bool skip_memo   = (fr.flags & 2u) != 0u;
                if (w == RW_ID) { res_rid = rid; continue; }
                uint32_t p = gc_pure_rid(rid);
                if (p == GC_RID_EMPTY) {
                    need_more = true;
                } else {
                    GramRopeSlot rn = ld_rope(p);
                    uint32_t aid = rw_abs_u32(w);
                    RwNodeSlot node = ld_dag(aid);
                    uint32_t mx = node.max_idx;

                    if (rn.top_sym > mx) { res_rid = rid; continue; }

                    bool aff_hit = false;
                    bool has_aff_top = false, has_aff_z = false;
                    int32_t aff_dm = 0, aff_d0 = 0;
                    if (gcq_en != 0u) {
                        if (rn.top_sym == mx && mx >= 1u) {
                            int32_t dm = 0, pm = 0;
                            ld_aff(aid).top_aff_dir(w < 0, dm, pm);
                            if (pm != GC_AFF_OVF && static_cast<int64_t>(rn.top_cnt_lb()) + static_cast<int64_t>(pm) >= 1LL) {
                                if (dm == 0) {
                                    loc_aff_top += 1ULL;
                                    res_rid = rid;
                                    aff_hit = true;
                                } else {
                                    has_aff_top = true; aff_dm = dm;
                                }
                            }
                        } else if (rn.top_sym == 0u) {
                            int32_t d0 = 0, p0 = 0;
                            ld_aff(aid).z_aff_dir(w < 0, d0, p0);
                            if (p0 != GC_AFF_OVF && static_cast<int64_t>(rn.top_cnt_lb()) + static_cast<int64_t>(p0) >= 1LL) {
                                if (d0 == 0) {
                                    loc_aff_z += 1ULL;
                                    res_rid = rid;
                                    aff_hit = true;
                                } else if (rn.tag() == GC_ROPE_TAG_Z) {
                                    int64_t nc = static_cast<int64_t>(rn.cnt()) + static_cast<int64_t>(d0);
                                    if (nc >= 1LL && static_cast<uint64_t>(nc) <= GC_Z_LUT_MAX) {
                                        loc_aff_z += 1ULL;
                                        res_rid = gc_is_sent(rid) ? gc_with_sent(static_cast<uint32_t>(nc)) : static_cast<uint32_t>(nc);
                                        aff_hit = true;
                                    } else {
                                        has_aff_z = true; aff_d0 = d0;
                                    }
                                } else {
                                    has_aff_z = true; aff_d0 = d0;
                                }
                            }
                        }
                    }
                    if (aff_hit) continue;

                    if (!skip_memo) {
                        uint32_t hit = GC_RID_EMPTY;
                        if (memo_get(w, rid, hit)) {
                            loc_mhit += 1ULL;
                            if (hit == GC_RID_EMPTY) {
                                need_more = true;
                            } else {
                                res_rid = hit;
                                continue;
                            }
                        }
                    }
                    if (!need_more) {
                        if (has_aff_top) {
                            loc_aff_top += 1ULL;
                            uint32_t out_r = 0u;
                            int32_t err = apply_top_aff_rope(rid, mx, aff_dm, out_r);
                            if (err != GC_ERR_OK) { flush_diags(); return err; }
                            memo_put(w, rid, out_r);
                            res_rid = out_r;
                            continue;
                        } else if (has_aff_z) {
                            loc_aff_z += 1ULL;
                            uint32_t out_r = 0u;
                            int32_t err = apply_z_aff_rope(rid, aff_d0, out_r);
                            if (err != GC_ERR_OK) { flush_diags(); return err; }
                            memo_put(w, rid, out_r);
                            res_rid = out_r;
                            continue;
                        } else if (rn.max_top > mx) {
                            uint32_t prefix = 0u, tail = 0u;
                            int32_t err = split_barrier(rid, mx, prefix, tail);
                            if (err != GC_ERR_OK) { flush_diags(); return err; }
                            if (sp + 2u > GC_EVAL_STK_CAP) {
                                ctrl->diag_stk_ovf += 1ULL;
                                flush_diags();
                                return GC_ERR_OVERFLOW;
                            }
                            estk[sp++] = RopeEvalFrame{RFRAME_REATTACH, 0u, 0u, w, rid, prefix, tail, {0u, 0u, 0u}};
                            estk[sp++] = RopeEvalFrame{RFRAME_EVAL, 1u, 0u, w, prefix, 0u, 0u, {0u, 0u, 0u}};
                            continue;
                        } else {
                            bool did_strip = false;
                            if (allow_strip && node.kind == RW_KIND_CAT &&
                                rn.tag() == GC_ROPE_TAG_CAT && rn.depth() >= 3u) {
                                bool had_sent = gc_is_sent(rid);
                                uint32_t stripped = gc_with_sent(rn.a);
                                uint32_t tail = rn.right();
                                uint32_t hit_s = GC_RID_EMPTY;
                                bool has_s = memo_get(w, stripped, hit_s);
                                if (has_s) {
                                    if (hit_s != GC_RID_EMPTY) {
                                        loc_mhit += 1ULL;
                                        uint32_t full_out = rid;
                                        if (hit_s != stripped) {
                                            uint32_t merged = 0u;
                                            int32_t err = join_balanced(gc_pure_rid(hit_s), tail, merged);
                                            if (err != GC_ERR_OK) { flush_diags(); return err; }
                                            full_out = had_sent ? gc_with_sent(merged) : merged;
                                        }
                                        memo_put(w, rid, full_out);
                                        res_rid = full_out;
                                        did_strip = true;
                                    }
                                } else {
                                    if (sp + 2u > GC_EVAL_STK_CAP) {
                                        ctrl->diag_stk_ovf += 1ULL;
                                        flush_diags();
                                        return GC_ERR_OVERFLOW;
                                    }
                                    estk[sp++] = RopeEvalFrame{RFRAME_DEMAND_TAIL, static_cast<uint8_t>(had_sent ? 1u : 0u), 0u, w, rid, stripped, tail, {0u, 0u, 0u}};
                                    estk[sp++] = RopeEvalFrame{RFRAME_EVAL, 3u, 0u, w, stripped, 0u, 0u, {0u, 0u, 0u}};
                                    did_strip = true;
                                }
                            }
                            if (did_strip) continue;

                            loc_mmiss += 1ULL;
                            ops += 1ULL;
                            if (ops > work_budget) {
                                ctrl->diag_budget_hits += 1ULL;
                                flush_diags();
                                return GC_ERR_BUDGET;
                            }
                            bool inv = (w < 0);
                            if (node.kind == RW_KIND_ATOM) {
                                uint32_t e = node.atom_e();
                                uint32_t out_r = 0u;
                                int32_t err = inv ? step_neg_rope(rid, e, out_r) : step_pos_rope(rid, e, out_r);
                                if (err == GC_ERR_OK) {
                                    memo_put(w, rid, out_r);
                                    res_rid = out_r;
                                } else if (err == GC_ERR_NEEDMORE) {
                                    memo_put(w, rid, GC_RID_EMPTY);
                                    need_more = true;
                                } else {
                                    flush_diags();
                                    return err;
                                }
                            } else if (node.kind == RW_KIND_POW1) {
                                if (node.exp() > 9223372036854775807ULL) { flush_diags(); return GC_ERR_OVERFLOW; }
                                int64_t ks = static_cast<int64_t>(node.exp());
                                int64_t k = inv ? -ks : ks;
                                uint32_t out_r = 0u;
                                int32_t err = step_pow1_rope(rid, k, out_r);
                                if (err == GC_ERR_OK) {
                                    memo_put(w, rid, out_r);
                                    res_rid = out_r;
                                } else if (err == GC_ERR_NEEDMORE) {
                                    memo_put(w, rid, GC_RID_EMPTY);
                                    need_more = true;
                                } else {
                                    flush_diags();
                                    return err;
                                }
                            } else if (node.kind == RW_KIND_CAT) {
                                int32_t u = inv ? -node.v() : node.u();
                                int32_t v = inv ? -node.u() : node.v();
                                if (sp + 3u > GC_EVAL_STK_CAP) {
                                    ctrl->diag_stk_ovf += 1ULL;
                                    flush_diags();
                                    return GC_ERR_OVERFLOW;
                                }
                                estk[sp++] = RopeEvalFrame{RFRAME_STORE, 0u, 0u, w, rid, 0u, 0u, {0u, 0u, 0u}};
                                estk[sp++] = RopeEvalFrame{RFRAME_SECOND, 0u, 0u, v, 0u, 0u, 0u, {0u, 0u, 0u}};
                                estk[sp++] = RopeEvalFrame{RFRAME_EVAL, 1u, 0u, u, rid, 0u, 0u, {0u, 0u, 0u}};
                            } else {
                                res_rid = rid;
                            }
                        }
                    }
                }
            } else if (fr.kind == RFRAME_SECOND) {
                if (sp + 1u > GC_EVAL_STK_CAP) {
                    ctrl->diag_stk_ovf += 1ULL;
                    flush_diags();
                    return GC_ERR_OVERFLOW;
                }
                estk[sp++] = RopeEvalFrame{RFRAME_EVAL, 1u, 0u, fr.w, res_rid, 0u, 0u, {0u, 0u, 0u}};
            } else if (fr.kind == RFRAME_STORE) {
                memo_put(fr.w, fr.a, res_rid);
            } else if (fr.kind == RFRAME_REATTACH) {
                uint32_t full_out = fr.a;
                if (res_rid != fr.b) {
                    int32_t err = join_balanced(res_rid, fr.c, full_out);
                    if (err != GC_ERR_OK) { flush_diags(); return err; }
                }
                memo_put(fr.w, fr.a, full_out);
                res_rid = full_out;
            } else if (fr.kind == RFRAME_DEMAND_TAIL) {
                uint32_t full_out = fr.a;
                if (res_rid != fr.b) {
                    uint32_t merged = 0u;
                    int32_t err = join_balanced(gc_pure_rid(res_rid), fr.c, merged);
                    if (err != GC_ERR_OK) { flush_diags(); return err; }
                    full_out = ((fr.flags & 1u) != 0u) ? gc_with_sent(merged) : merged;
                }
                memo_put(fr.w, fr.a, full_out);
                res_rid = full_out;
            }

            if (need_more) {
                bool recovered = false;
                while (sp > 0u) {
                    RopeEvalFrame ufr = ld_eframe(--sp);
                    if (ufr.kind == RFRAME_STORE) {
                        memo_put(ufr.w, ufr.a, GC_RID_EMPTY);
                    } else if (ufr.kind == RFRAME_DEMAND_TAIL) {
                        memo_put(ufr.w, ufr.b, GC_RID_EMPTY);
                        estk[sp++] = RopeEvalFrame{RFRAME_EVAL, 2u, 0u, ufr.w, ufr.a, 0u, 0u, {0u, 0u, 0u}}; // allow_strip=0, skip_memo=1
                        recovered = true;
                        break;
                    }
                }
                if (!recovered) { flush_diags(); return GC_ERR_OVERFLOW; }
            }
        }
        flush_diags();
        out_rid = res_rid;
        out_ops = ops;
        return GC_ERR_OK;
    }

    // -------------------------------------------------------------------------
    // Fast `L1B k=1` Blind Cut Fallback
    // -------------------------------------------------------------------------

    __host__ __device__ __forceinline__ static void step_k1_pos(uint32_t c, uint32_t h, uint32_t i, uint32_t& oc, uint32_t& oh) {
        if (c >= 2u) { oc = c - 1u; oh = h; }
        else if (c == 1u) { oc = 0u; oh = (h < i) ? h : i; }
        else { oc = 0u; oh = (h > i) ? h : i; }
    }

    __host__ __device__ __forceinline__ static void step_k1_neg(uint32_t c, uint32_t h, uint32_t i, uint32_t& oc, uint32_t& oh) {
        if (c >= 1u) { oc = (c == 0xFFFFFFFFu) ? 0xFFFFFFFFu : (c + 1u); oh = h; }
        else if (h < i) { oc = 1u; oh = h; }
        else { oc = 0u; oh = h; }
    }

    __host__ __device__ __forceinline__ static void step_k1_pow1(uint32_t c, uint32_t h, int64_t k, uint32_t& oc, uint32_t& oh) {
        if (k == 0LL) { oc = c; oh = h; return; }
        if (k < 0LL) {
            if (c >= 1u) {
                uint64_t ak = static_cast<uint64_t>(-k);
                uint64_t s = static_cast<uint64_t>(c) + ak;
                oc = (s > 0xFFFFFFFFULL) ? 0xFFFFFFFFu : static_cast<uint32_t>(s);
                oh = h;
            } else { oc = 0u; oh = h; }
        } else {
            uint64_t m64 = static_cast<uint64_t>(k);
            uint32_t m = (m64 > 0xFFFFFFFFULL) ? 0xFFFFFFFFu : static_cast<uint32_t>(m64);
            if (c > m) { oc = c - m; oh = h; }
            else if (c >= 1u) { oc = 0u; oh = 1u; }
            else { oc = 0u; oh = (h > 1u) ? h : 1u; }
        }
    }

    __host__ __device__ IN4IN_NOINLINE int32_t eval_k1(
        int32_t wid, uint64_t work_budget, uint32_t& out_c, uint32_t& out_h, uint64_t& out_ops
    ) const {
        if (wid == RW_ID) { out_c = 1u; out_h = 0xFFFFFFFFu; out_ops = 0ULL; return GC_ERR_OK; }
        if (wid == RW_UNKNOWN || k1_memo == nullptr) return GC_ERR_OVERFLOW;
        K1EvalFrame* kstk = scratch->k1_stk;
        uint32_t sp = 0u;
        kstk[sp++] = K1EvalFrame{K1FRAME_EVAL, {0u, 0u, 0u}, wid, 1u, 0xFFFFFFFFu};
        uint32_t rc = 1u, rh = 0xFFFFFFFFu;
        uint64_t ops = 0ULL;
        uint32_t ep = gc_ld_ca_u32(&ctrl->memo_epoch);
        uint32_t kmask = gc_ld_ca_u32(&ctrl->k1_memo_mask);

        while (sp > 0u) {
            K1EvalFrame fr = ld_k1frame(--sp);
            if (fr.kind == K1FRAME_EVAL) {
                int32_t w = fr.w;
                uint32_t c = fr.c, h = fr.h;
                if (w == RW_ID) { rc = c; rh = h; continue; }
                RwNodeSlot node = ld_dag(rw_abs_u32(w));
                if (c == 0u && h > node.max_idx) { rc = 0u; rh = h; continue; }
                uint32_t bi = static_cast<uint32_t>(mix64(
                    (static_cast<uint64_t>(static_cast<uint32_t>(w)) * 0x9e3779b97f4a7c15ULL) ^
                    (static_cast<uint64_t>(c) << 32) ^ static_cast<uint64_t>(h)
                )) & kmask;
                GcK1MemoSlot sl = ld_k1(bi);
                if (sl.epoch == ep && sl.w == w && sl.in_c == c && sl.in_h == h) {
                    rc = sl.out_c; rh = sl.out_h; continue;
                }
                if (++ops > work_budget) return GC_ERR_BUDGET;
                bool inv = (w < 0);
                if (node.kind == RW_KIND_ATOM) {
                    uint32_t oc = 0u, oh = 0u;
                    if (inv) step_k1_neg(c, h, node.atom_e(), oc, oh);
                    else     step_k1_pos(c, h, node.atom_e(), oc, oh);
                    k1_memo[bi] = GcK1MemoSlot{ep, w, c, h, oc, oh, 0ULL};
                    rc = oc; rh = oh;
                } else if (node.kind == RW_KIND_POW1) {
                    if (node.exp() > 9223372036854775807ULL) return GC_ERR_OVERFLOW;
                    int64_t ks = static_cast<int64_t>(node.exp());
                    uint32_t oc = 0u, oh = 0u;
                    step_k1_pow1(c, h, inv ? -ks : ks, oc, oh);
                    k1_memo[bi] = GcK1MemoSlot{ep, w, c, h, oc, oh, 0ULL};
                    rc = oc; rh = oh;
                } else if (node.kind == RW_KIND_CAT) {
                    int32_t u = inv ? -node.v() : node.u();
                    int32_t v = inv ? -node.u() : node.v();
                    if (sp + 3u > GC_K1_STK_CAP) return GC_ERR_OVERFLOW;
                    kstk[sp++] = K1EvalFrame{K1FRAME_STORE, {0u, 0u, 0u}, w, c, h};
                    kstk[sp++] = K1EvalFrame{K1FRAME_SECOND, {0u, 0u, 0u}, v, 0u, 0u};
                    kstk[sp++] = K1EvalFrame{K1FRAME_EVAL, {0u, 0u, 0u}, u, c, h};
                } else {
                    rc = c; rh = h;
                }
            } else if (fr.kind == K1FRAME_SECOND) {
                kstk[sp++] = K1EvalFrame{K1FRAME_EVAL, {0u, 0u, 0u}, fr.w, rc, rh};
            } else if (fr.kind == K1FRAME_STORE) {
                uint32_t bi = static_cast<uint32_t>(mix64(
                    (static_cast<uint64_t>(static_cast<uint32_t>(fr.w)) * 0x9e3779b97f4a7c15ULL) ^
                    (static_cast<uint64_t>(fr.c) << 32) ^ static_cast<uint64_t>(fr.h)
                )) & kmask;
                k1_memo[bi] = GcK1MemoSlot{ep, fr.w, fr.c, fr.h, rc, rh, 0ULL};
            }
        }
        out_c = rc; out_h = rh; out_ops = ops;
        return GC_ERR_OK;
    }

    // -------------------------------------------------------------------------
    // Flagship `v0.5` Proved-Sound `GramCut_Q` Pair Decider!
    // Must be called under `ctrl->gc_lock` (or single-threaded on host)!
    // -------------------------------------------------------------------------
    __host__ __device__ IN4IN_NOINLINE int8_t decide_pair_ord(
        int32_t a_traj, int32_t w_ab, int32_t b_traj, bool verify_both_sides,
        uint64_t& out_ops, uint32_t& out_g, int32_t& out_p_ja_rw_seed
    ) const {
        out_ops = 0ULL;
        out_g = 0u;
        out_p_ja_rw_seed = RW_UNKNOWN;

        if (a_traj == RW_UNKNOWN || w_ab == RW_UNKNOWN || b_traj == RW_UNKNOWN || ctrl == nullptr) {
            if (ctrl != nullptr) ctrl->diag_unknown_rw += 1ULL;
            return GC_ORD_UNKNOWN;
        }
        if (w_ab == RW_ID && a_traj == b_traj) {
            out_g = 1u;
            return GC_ORD_EQUAL;
        }
        if (ctrl->saturated != 0u) return GC_ORD_UNKNOWN;

        uint64_t total_ops = 0ULL;
        bool has_ja = false;
        uint32_t rid_ja = GC_RID_EMPTY;
        {
            uint32_t rid_a = GC_RID_EMPTY;
            uint64_t op1 = 0ULL;
            int32_t e1 = eval_rope_at(a_traj, GC_RID_ONE, GC_DEFAULT_BUDGET, rid_a, op1);
            if (e1 == GC_ERR_OK) {
                total_ops += op1;
                if (w_ab == RW_ID) {
                    rid_ja = rid_a; has_ja = true;
                } else {
                    uint64_t op2 = 0ULL;
                    int32_t e2 = eval_rope_at(w_ab, rid_a, GC_DEFAULT_BUDGET, rid_ja, op2);
                    if (e2 == GC_ERR_OK) {
                        total_ops += op2;
                        has_ja = true;
                    } else if (e2 == GC_ERR_BUDGET) {
                        total_ops += GC_DEFAULT_BUDGET;
                        ctrl->budget_fails += 1u;
                        if (ctrl->budget_fails >= GC_MAX_BUDGET_FAILS) mark_saturated();
                    }
                }
            } else if (e1 == GC_ERR_BUDGET) {
                total_ops += GC_DEFAULT_BUDGET;
                ctrl->budget_fails += 1u;
                if (ctrl->budget_fails >= GC_MAX_BUDGET_FAILS) mark_saturated();
            }
        }

        bool has_b = false;
        uint32_t rid_b = GC_RID_EMPTY;
        if (ctrl->saturated == 0u) {
            uint64_t op3 = 0ULL;
            int32_t e3 = eval_rope_at(b_traj, GC_RID_ONE, GC_DEFAULT_BUDGET, rid_b, op3);
            if (e3 == GC_ERR_OK) {
                total_ops += op3;
                has_b = true;
            } else if (e3 == GC_ERR_BUDGET) {
                total_ops += GC_DEFAULT_BUDGET;
                ctrl->budget_fails += 1u;
                if (ctrl->budget_fails >= GC_MAX_BUDGET_FAILS) mark_saturated();
            }
        }

        ctrl->total_ops += total_ops;
        if (ctrl->max_total_ops > 0ULL && ctrl->total_ops >= ctrl->max_total_ops) {
            mark_saturated();
        }

        if (has_ja && has_b) {
            uint16_t d1 = ld_rope(rid_ja).depth();
            uint16_t d2 = ld_rope(rid_b).depth();
            uint32_t peak_d = (d1 >= d2) ? d1 : d2;
            int8_t ord = cmp_ropes_aligned(rid_ja, rid_b);
            if (ord != GC_ORD_UNKNOWN) {
                if (verify_both_sides) {
                    int8_t rev = cmp_ropes_aligned(rid_b, rid_ja);
                    if (rev != -ord) {
                        ctrl->audit_mismatches += 1ULL;
                    }
                }
                ctrl->diag_rope_hits += 1ULL;
                if (ord != GC_ORD_EQUAL) {
                    int32_t p_ja_seed = dag_cat(a_traj, w_ab);
                    out_p_ja_rw_seed = p_ja_seed;
                    seed_from_zero(p_ja_seed, rid_ja);
                }
                out_ops = total_ops;
                out_g = (peak_d >= 1u) ? peak_d : 1u;
                return ord;
            }
        }

        // Fast L1B k=1 blind cut fallback (512-op budget)
        ctrl->diag_trunc_ambig += 1ULL;
        out_ops = total_ops;
        if (ctrl->saturated != 0u) return GC_ORD_UNKNOWN;

        int32_t t1 = dag_cat(a_traj, w_ab);
        if (has_ja) {
            out_p_ja_rw_seed = t1;
            seed_from_zero(t1, rid_ja);
        }
        int32_t z = dag_cat(t1, rw_inv(b_traj));
        uint32_t cf = 0u, hf = 0u, cb = 0u, hb = 0u;
        uint64_t opf = 0ULL, opb = 0ULL;
        bool okf = (eval_k1(z, 512ULL, cf, hf, opf) == GC_ERR_OK);
        bool okb = (eval_k1(rw_inv(z), 512ULL, cb, hb, opb) == GC_ERR_OK);
        if (okf) {
            total_ops += opf;
            if (cf >= 2u || (cf == 1u && hf < 0xFFFFFFFFu)) {
                out_ops = total_ops; out_g = 1u; return GC_ORD_GREATER;
            }
        }
        if (okb) {
            total_ops += opb;
            if (cb >= 2u || (cb == 1u && hb < 0xFFFFFFFFu)) {
                out_ops = total_ops; out_g = 1u; return GC_ORD_LESS;
            }
        }
        if (okf && okb && cf >= 1u && cb >= 1u) {
            out_ops = total_ops; out_g = 1u; return GC_ORD_EQUAL;
        }
        out_ops = total_ops;
        return GC_ORD_UNKNOWN;
    }

    // -------------------------------------------------------------------------
    // Warp-Safe Entry Point for `decide_pair_ord` from Parallel Phase-B Lanes!
    // -------------------------------------------------------------------------
    __host__ __device__ IN4IN_NOINLINE int8_t decide_pair_ord_locked(
        int32_t a_traj, int32_t w_ab, int32_t b_traj, bool verify_both_sides,
        uint64_t& out_ops, uint32_t& out_g, int32_t& out_p_ja_rw_seed
    ) const {
        if (ctrl == nullptr) {
            out_ops = 0ULL; out_g = 0u; out_p_ja_rw_seed = RW_UNKNOWN;
            return GC_ORD_UNKNOWN;
        }
        int8_t ord = GC_ORD_UNKNOWN;
        bool done = false;
#ifdef __CUDA_ARCH__
        uint32_t ns = 128u;
#endif
        while (!done) {
            if (gc_ld_rlx_cta_u32(&ctrl->gc_lock) == 0u &&
                gc_cas_cta_u32(&ctrl->gc_lock, 0u, 1u) == 0u) {
                gc_fence_cta();
                ord = decide_pair_ord(a_traj, w_ab, b_traj, verify_both_sides,
                                      out_ops, out_g, out_p_ja_rw_seed);
                gc_fence_cta();
                gc_st_rel_cta_u32(&ctrl->gc_lock, 0u);
                done = true;
            } else {
#ifdef __CUDA_ARCH__
                __nanosleep(ns);
                if (ns < 4096u) ns <<= 1;
#endif
            }
        }
        return ord;
    }
};

} // namespace in4in
