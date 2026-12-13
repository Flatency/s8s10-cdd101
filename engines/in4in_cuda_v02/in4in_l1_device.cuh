// =============================================================================
// Candidate 101 (`s8s10-cdd101`) -- Sprint 29 Track 29J
// `in4in_l1_device.cuh`: Stackless Device + Host Layer-1 `Pure-F+` Rope Engine
//
// Features:
//   - Fixed-width 64B `L1RopeSlot`, 32B `ZEntrySlot`, 8B `BasePtSlot`
//   - Lock-free 64-bit `atomicCAS` `CTL_MEMO` structural rope interning
//   - Lock-free O(1) open-addressed seqlock `CTL_ZMEMO` 1-level Z-Trie
//   - Lock-free spin-coalesced `BasePtSlot` cache
//   - Lock-free ABA-tagged 64-bit Treiber free-lists + iterative `CTL_ERA`
//   - 100% Stackless Iterative `mk_cat` (mirror cancel, BShift merge, Universal
//     Thompson T1/T2, Lift*BShift, Lift*Lift, signed Pow folding, seam cancel,
//     AVL balance) and `eval_bbox` + `eval_orb_jump` + `eval_orb_binsplit`
//   - ZERO recursion, ZERO dynamic device `malloc`, ZERO host roundtrips!
// =============================================================================
#pragma once

#include "in4in_bits_device.cuh"

namespace in4in {

static constexpr uint32_t ZMEMO_TOMBSTONE = 0xFFFFFFFFu;
static constexpr uint32_t ZENTRY_MAX_KEY_CHAIN = 4096u;
static constexpr uint32_t EVAL_STACK_CAP = 2048u;

// =============================================================================
// Lock-Free Seqlock `CTL_ZMEMO` Open-Addressed 1-Level Z-Trie
// =============================================================================

struct ZMemoSlot {
    uint32_t seq;
    uint32_t rope_idx;
    uint32_t s_in_rev;
    uint32_t lz_bucket;
    uint32_t zidx;
};

struct CtlZMemoView {
    ZMemoSlot* slots;
    uint32_t   mask;

    __host__ __device__ __forceinline__ uint32_t base_idx(uint32_t rope_idx, int32_t want_key, uint32_t lz_b) const {
        uint64_t h = mix64(
            (static_cast<uint64_t>(rope_idx) * 0x9e3779b97f4a7c15ULL) ^
            (static_cast<uint64_t>(static_cast<uint32_t>(want_key)) * 0xbf58476d1ce4e5b9ULL) ^
            static_cast<uint64_t>(lz_b)
        );
        return static_cast<uint32_t>(h) & mask;
    }

    __host__ __device__ __forceinline__ uint32_t get_head(uint32_t rope_idx, int32_t want_key, uint32_t lz_b) const {
        if (slots == nullptr) return 0u;
        uint32_t wk = static_cast<uint32_t>(want_key);
        uint32_t base = base_idx(rope_idx, want_key, lz_b);
        uint32_t max_probe = (mask + 1u < 256u) ? (mask + 1u) : 256u;
        uint32_t step = 0u;
        uint32_t spins = 0u;
        while (step < max_probe && spins < 4096u) {
            const ZMemoSlot& sl = slots[(base + step) & mask];
            uint32_t s1 = hd_atomic_load_u32(&sl.seq);
            if (s1 == 0u) return 0u;
            if ((s1 & 1u) != 0u) { ++spins; continue; }
            uint32_t r = sl.rope_idx;
            uint32_t k = sl.s_in_rev;
            uint32_t lb = sl.lz_bucket;
            uint32_t z = sl.zidx;
            hd_fence();
            uint32_t s2 = hd_atomic_load_u32(&sl.seq);
            if (s1 != s2) { ++spins; continue; }
            if (r == rope_idx && k == wk && lb == lz_b && z != 0u) return z;
            ++step;
        }
        return 0u;
    }

    __host__ __device__ bool prepend_head(
        uint32_t rope_idx, int32_t want_key, uint32_t lz_b, uint32_t zidx,
        ZEntrySlot* zentries
    ) const {
        if (slots == nullptr) return false;
        uint32_t wk = static_cast<uint32_t>(want_key);
        uint32_t base = base_idx(rope_idx, want_key, lz_b);
        uint32_t max_probe = (mask + 1u < 256u) ? (mask + 1u) : 256u;
        uint32_t first_tomb = NULL_IDX;
        uint32_t target = NULL_IDX;
        uint32_t step = 0u;
        uint32_t spins = 0u;
        while (step < max_probe && spins < 4096u) {
            uint32_t idx = (base + step) & mask;
            const ZMemoSlot& sl = slots[idx];
            uint32_t s1 = hd_atomic_load_u32(&sl.seq);
            if (s1 == 0u) {
                target = (first_tomb != NULL_IDX) ? first_tomb : idx;
                break;
            }
            if ((s1 & 1u) != 0u) { ++spins; continue; }
            uint32_t r = sl.rope_idx;
            if (r == ZMEMO_TOMBSTONE) {
                if (first_tomb == NULL_IDX) first_tomb = idx;
                ++step;
                continue;
            }
            if (r == rope_idx && sl.s_in_rev == wk && sl.lz_bucket == lz_b) {
                target = idx;
                break;
            }
            ++step;
        }
        if (target == NULL_IDX) target = first_tomb;
        if (target == NULL_IDX) return false;

        ZMemoSlot& sl = slots[target];
        for (int tries = 0; tries < 64; ++tries) {
            uint32_t s = hd_atomic_load_u32(&sl.seq);
            if ((s & 1u) != 0u) continue;
            if (hd_atomic_cas_u32(&sl.seq, s, s + 1u) == s) {
                uint32_t old_r = sl.rope_idx;
                uint32_t old_k = sl.s_in_rev;
                uint32_t old_lb = sl.lz_bucket;
                if (old_r != 0u && old_r != ZMEMO_TOMBSTONE &&
                    !(old_r == rope_idx && old_k == wk && old_lb == lz_b)) {
                    hd_fence();
                    hd_atomic_store_u32(&sl.seq, s + 2u);
                    return false;
                }
                uint32_t old_z = (old_r == rope_idx && old_k == wk && old_lb == lz_b) ? sl.zidx : 0u;
                zentries[zidx].key_next_idx = old_z;
                sl.rope_idx = rope_idx;
                sl.s_in_rev = wk;
                sl.lz_bucket = lz_b;
                sl.zidx = zidx;
                hd_fence();
                hd_atomic_store_u32(&sl.seq, s + 2u);
                return true;
            }
        }
        return false;
    }

    __host__ __device__ void clear_rope_key(uint32_t rope_idx, int32_t want_key, uint32_t lz_b) const {
        if (slots == nullptr) return;
        uint32_t wk = static_cast<uint32_t>(want_key);
        uint32_t base = base_idx(rope_idx, want_key, lz_b);
        uint32_t max_probe = (mask + 1u < 256u) ? (mask + 1u) : 256u;
        uint32_t step = 0u;
        uint32_t spins = 0u;
        while (step < max_probe && spins < 4096u) {
            ZMemoSlot& sl = slots[(base + step) & mask];
            uint32_t s = hd_atomic_load_u32(&sl.seq);
            if (s == 0u) break;
            if ((s & 1u) != 0u) { ++spins; continue; }
            if (sl.rope_idx == rope_idx && sl.s_in_rev == wk && sl.lz_bucket == lz_b) {
                if (hd_atomic_cas_u32(&sl.seq, s, s + 1u) == s) {
                    if (sl.rope_idx == rope_idx && sl.s_in_rev == wk && sl.lz_bucket == lz_b) {
                        sl.rope_idx = ZMEMO_TOMBSTONE;
                        sl.zidx = 0u;
                    }
                    hd_fence();
                    hd_atomic_store_u32(&sl.seq, s + 2u);
                    ++step;
                } else {
                    ++spins;
                }
                continue;
            }
            ++step;
        }
    }
};

// =============================================================================
// Slab Control Blocks for Ropes, BasePts, ZEntries
// =============================================================================

struct SimpleSlabCtrl {
    uint64_t free_head;
    uint32_t bump;
    uint32_t cap;
    uint32_t live;
    uint32_t peak;
    uint32_t allocated;
    uint32_t reclaimed;
};

// =============================================================================
// Explicit Stackless Evaluation Frames (ZERO Recursion!)
// =============================================================================

struct BBoxRes {
    int32_t  s_out;
    uint32_t push;
    uint32_t pop;
    uint32_t rem;
};

enum EvalOpKind : uint32_t {
    EF_BBOX         = 0u,
    EF_ADD_LIFT     = 1u,
    EF_ZINSERT      = 2u,
    EF_CAT_MID      = 3u,
    EF_CAT_END      = 4u,
    EF_ORB          = 5u,
    EF_ORB_AFTER1   = 6u,
    EF_BINSPLIT     = 7u,
    EF_BINSPLIT_MID = 8u,
    EF_COMPOSE      = 9u
};

struct EvalFrame {
    uint32_t kind;
    uint32_t rope;    // or base
    uint32_t u2;      // or stk
    int32_t  s;       // or dm
    uint64_t exp;
    uint32_t flags;   // bit 0: rev, bit 1: r2
    BBoxRes  t1;
};

// Stackless `mk_cat` opcodes
enum CatOpKind : uint32_t {
    COP_CAT       = 0u,
    COP_RAW       = 1u,
    COP_LIFT      = 2u,
    COP_REV       = 3u,
    COP_PUSH_VAL  = 4u
};

struct CatOp {
    uint32_t kind;
    int32_t  arg;   // depth for COP_CAT, d for COP_LIFT, rope idx for COP_PUSH_VAL
};

// Per-worker preallocated VRAM/RAM scratch arena (ZERO dynamic malloc!)
struct L1WorkerScratch {
    Range64Frame r64_stk[4096];
    LeadRunFrame lrun_stk[4096];
    SubHashFrame sh_stk[4096];
    VerifyFrame  ver_stk[4096];
    WinEqFrame   win_stk[4096];
    uint32_t     sib_stk[4096];
    EvalFrame    eval_stk[EVAL_STACK_CAP];
    CatOp        cat_ops[128];
    uint32_t     cat_vals[128];
    EraItem      era_ring[ERA_RING_CAP];
};

// =============================================================================
// Full Unified Layer-1 Store View (Runs Identically on RTX 4080 GPU & CPU!)
// =============================================================================

struct L1StoreView {
    L1RopeSlot*     ropes;
    SimpleSlabCtrl* rope_ctrl;
    uint64_t*       rope_memo;
    uint32_t        rope_memo_mask;
    CtlZMemoView    zmemo;
    BasePtSlot*     base_pts;
    SimpleSlabCtrl* bp_ctrl;
    ZEntrySlot*     zentries;
    SimpleSlabCtrl* ze_ctrl;
    BitSlabView     bits;

    __host__ __device__ __forceinline__ static uint64_t hash_bshift(int32_t m, int32_t k, bool tb) {
        return mix64(
            (static_cast<uint64_t>(ROPE_KIND_BSHIFT) << 56) ^
            (static_cast<uint64_t>(static_cast<uint32_t>(m)) << 24) ^
            (static_cast<uint64_t>(static_cast<uint32_t>(k)) << 1) ^
            (tb ? 1ULL : 0ULL)
        );
    }
    __host__ __device__ __forceinline__ static uint64_t hash_lift(uint32_t inner, int32_t d) {
        return mix64(
            (static_cast<uint64_t>(ROPE_KIND_LIFT) << 56) ^
            (static_cast<uint64_t>(inner) << 24) ^
            static_cast<uint64_t>(static_cast<uint32_t>(d))
        );
    }
    __host__ __device__ __forceinline__ static uint64_t hash_rev(uint32_t inner) {
        return mix64((static_cast<uint64_t>(ROPE_KIND_REV) << 56) ^ static_cast<uint64_t>(inner));
    }
    __host__ __device__ __forceinline__ static uint64_t hash_cat(uint32_t a, uint32_t b) {
        return mix64(
            (static_cast<uint64_t>(ROPE_KIND_CAT) << 56) ^
            (static_cast<uint64_t>(a) * 0x9e3779b97f4a7c15ULL) ^
            static_cast<uint64_t>(b)
        );
    }
    __host__ __device__ __forceinline__ static uint64_t hash_pow(uint32_t base, uint64_t exp) {
        return mix64(
            (static_cast<uint64_t>(ROPE_KIND_POW) << 56) ^
            (static_cast<uint64_t>(base) * 0x9e3779b97f4a7c15ULL) ^
            exp
        );
    }

    __host__ __device__ __forceinline__ static void init_constants(L1RopeSlot* ropes) {
        ropes[ROPE_ID] = L1RopeSlot{};
        ropes[ROPE_ID].lo = INF_I32;
        ropes[ROPE_ID].rc = 0x3FFFFFFFu;
        ropes[ROPE_ID].memo_bucket = MEMO_UNINTERNED;

        ropes[ROPE_X0] = L1RopeSlot{};
        ropes[ROPE_X0].kind_depth = ROPE_KIND_BSHIFT | (1u << 8);
        ropes[ROPE_X0].m_or_d = 0;
        ropes[ROPE_X0].k_or_exp_lo = 1u;
        ropes[ROPE_X0].exp_hi_or_unf = 1u;
        ropes[ROPE_X0].lo = 0;
        ropes[ROPE_X0].ts = 1;
        ropes[ROPE_X0].sh = 1;
        ropes[ROPE_X0].rc = 0x3FFFFFFFu;
        ropes[ROPE_X0].memo_bucket = MEMO_UNINTERNED;
        ropes[ROPE_X0].hash = hash_bshift(0, 1, false);

        ropes[ROPE_DEL0_FWD] = L1RopeSlot{};
        ropes[ROPE_DEL0_FWD].kind_depth = ROPE_KIND_BSHIFT | ROPE_FLAG_TOWARDS_B | (1u << 8);
        ropes[ROPE_DEL0_FWD].m_or_d = 0;
        ropes[ROPE_DEL0_FWD].k_or_exp_lo = 1u;
        ropes[ROPE_DEL0_FWD].exp_hi_or_unf = 1u;
        ropes[ROPE_DEL0_FWD].lo = 0;
        ropes[ROPE_DEL0_FWD].ts = 2;
        ropes[ROPE_DEL0_FWD].sh = -1;
        ropes[ROPE_DEL0_FWD].rc = 0x3FFFFFFFu;
        ropes[ROPE_DEL0_FWD].memo_bucket = MEMO_UNINTERNED;
        ropes[ROPE_DEL0_FWD].hash = hash_bshift(0, 1, true);
    }

    __host__ __device__ __forceinline__ uint32_t kind(uint32_t r) const { return ropes[r].kind_depth & 0xFu; }
    __host__ __device__ __forceinline__ bool towards_b(uint32_t r) const { return (ropes[r].kind_depth & ROPE_FLAG_TOWARDS_B) != 0u; }
    __host__ __device__ __forceinline__ uint32_t depth(uint32_t r) const { return ropes[r].kind_depth >> 8; }
    __host__ __device__ __forceinline__ uint32_t left(uint32_t r) const { return ropes[r].left_idx; }
    __host__ __device__ __forceinline__ uint32_t right(uint32_t r) const { return ropes[r].right_idx; }
    __host__ __device__ __forceinline__ int32_t  m_or_d(uint32_t r) const { return ropes[r].m_or_d; }
    __host__ __device__ __forceinline__ int32_t  bshift_k(uint32_t r) const { return static_cast<int32_t>(ropes[r].k_or_exp_lo); }
    __host__ __device__ __forceinline__ uint64_t pow_exp(uint32_t r) const {
        return (static_cast<uint64_t>(ropes[r].exp_hi_or_unf) << 32) | static_cast<uint64_t>(ropes[r].k_or_exp_lo);
    }
    __host__ __device__ __forceinline__ uint32_t unfolded_len(uint32_t r) const {
        return (kind(r) == ROPE_KIND_POW) ? UNF_CAP_U32 : ropes[r].exp_hi_or_unf;
    }
    __host__ __device__ __forceinline__ int32_t lo(uint32_t r) const { return ropes[r].lo; }
    __host__ __device__ __forceinline__ int32_t ts(uint32_t r) const { return ropes[r].ts; }
    __host__ __device__ __forceinline__ int32_t sh(uint32_t r) const { return ropes[r].sh; }

    __host__ __device__ __forceinline__ uint32_t retain_rope(uint32_t idx) const {
        if (idx >= 3u) hd_atomic_add_u32(&ropes[idx].rc, 1u);
        return idx;
    }

    __host__ __device__ __forceinline__ bool try_retain_rope(uint32_t idx) const {
        if (idx < 3u) return true;
        uint32_t cur = hd_atomic_load_u32(&ropes[idx].rc);
        for (int i = 0; i < 64 && cur != 0u; ++i) {
            uint32_t prev = hd_atomic_cas_u32(&ropes[idx].rc, cur, cur + 1u);
            if (prev == cur) return true;
            cur = prev;
        }
        return false;
    }

    __host__ __device__ __forceinline__ uint32_t alloc_rope_raw() const {
        for (int i = 0; i < 64; ++i) {
            uint64_t head = hd_atomic_load_u64(&rope_ctrl->free_head);
            uint32_t idx = static_cast<uint32_t>(head & 0xFFFFFFFFULL);
            if (idx == 0u) {
                uint32_t fresh = hd_atomic_add_u32(&rope_ctrl->bump, 1u);
                if (fresh >= rope_ctrl->cap) return 0u;
                hd_atomic_add_u32(&rope_ctrl->allocated, 1u);
                uint32_t lv = hd_atomic_add_u32(&rope_ctrl->live, 1u) + 1u;
                hd_max_u32(&rope_ctrl->peak, lv);
                return fresh;
            }
            uint32_t tag = static_cast<uint32_t>(head >> 32);
            uint32_t next = hd_atomic_load_u32(&ropes[idx].left_idx);
            uint64_t nh = (static_cast<uint64_t>(tag + 1u) << 32) | static_cast<uint64_t>(next);
            if (hd_atomic_cas_u64(&rope_ctrl->free_head, head, nh) == head) {
                hd_fence();
                hd_atomic_add_u32(&rope_ctrl->allocated, 1u);
                uint32_t lv = hd_atomic_add_u32(&rope_ctrl->live, 1u) + 1u;
                hd_max_u32(&rope_ctrl->peak, lv);
                return idx;
            }
        }
        uint32_t fresh = hd_atomic_add_u32(&rope_ctrl->bump, 1u);
        if (fresh >= rope_ctrl->cap) return 0u;
        hd_atomic_add_u32(&rope_ctrl->allocated, 1u);
        uint32_t lv = hd_atomic_add_u32(&rope_ctrl->live, 1u) + 1u;
        hd_max_u32(&rope_ctrl->peak, lv);
        return fresh;
    }

    __host__ __device__ __forceinline__ void free_rope_raw(uint32_t idx) const {
        if (idx < 3u) return;
        hd_atomic_add_u32(&rope_ctrl->reclaimed, 1u);
        hd_atomic_sub_u32(&rope_ctrl->live, 1u);
        for (int i = 0; i < 1024; ++i) {
            uint64_t head = hd_atomic_load_u64(&rope_ctrl->free_head);
            uint32_t old_idx = static_cast<uint32_t>(head & 0xFFFFFFFFULL);
            uint32_t tag = static_cast<uint32_t>(head >> 32);
            ropes[idx].left_idx = old_idx;
            hd_fence();
            uint64_t nh = (static_cast<uint64_t>(tag + 1u) << 32) | static_cast<uint64_t>(idx);
            if (hd_atomic_cas_u64(&rope_ctrl->free_head, head, nh) == head) return;
        }
    }

    __host__ __device__ __forceinline__ uint32_t alloc_base_pt(int32_t s_out, uint32_t bit_idx) const {
        uint32_t idx = 0u;
        for (int i = 0; i < 64; ++i) {
            uint64_t head = hd_atomic_load_u64(&bp_ctrl->free_head);
            uint32_t cur = static_cast<uint32_t>(head & 0xFFFFFFFFULL);
            if (cur == 0u) {
                idx = hd_atomic_add_u32(&bp_ctrl->bump, 1u);
                break;
            }
            uint32_t tag = static_cast<uint32_t>(head >> 32);
            uint32_t next = hd_atomic_load_u32(&base_pts[cur].bit_idx);
            uint64_t nh = (static_cast<uint64_t>(tag + 1u) << 32) | static_cast<uint64_t>(next);
            if (hd_atomic_cas_u64(&bp_ctrl->free_head, head, nh) == head) {
                hd_fence();
                idx = cur;
                break;
            }
        }
        if (idx == 0u) idx = hd_atomic_add_u32(&bp_ctrl->bump, 1u);
        if (idx >= bp_ctrl->cap) return 0u;
        base_pts[idx].s_out = s_out;
        base_pts[idx].bit_idx = bit_idx;
        hd_fence();
        hd_atomic_add_u32(&bp_ctrl->allocated, 1u);
        uint32_t lv = hd_atomic_add_u32(&bp_ctrl->live, 1u) + 1u;
        hd_max_u32(&bp_ctrl->peak, lv);
        return idx;
    }

    __host__ __device__ __forceinline__ void free_base_pt(uint32_t idx) const {
        if (idx == 0u) return;
        hd_atomic_add_u32(&bp_ctrl->reclaimed, 1u);
        hd_atomic_sub_u32(&bp_ctrl->live, 1u);
        for (int i = 0; i < 1024; ++i) {
            uint64_t head = hd_atomic_load_u64(&bp_ctrl->free_head);
            uint32_t old = static_cast<uint32_t>(head & 0xFFFFFFFFULL);
            uint32_t tag = static_cast<uint32_t>(head >> 32);
            base_pts[idx].bit_idx = old;
            hd_fence();
            uint64_t nh = (static_cast<uint64_t>(tag + 1u) << 32) | static_cast<uint64_t>(idx);
            if (hd_atomic_cas_u64(&bp_ctrl->free_head, head, nh) == head) return;
        }
    }

    __host__ __device__ __forceinline__ uint32_t alloc_zentry() const {
        uint32_t idx = 0u;
        for (int i = 0; i < 64; ++i) {
            uint64_t head = hd_atomic_load_u64(&ze_ctrl->free_head);
            uint32_t cur = static_cast<uint32_t>(head & 0xFFFFFFFFULL);
            if (cur == 0u) {
                idx = hd_atomic_add_u32(&ze_ctrl->bump, 1u);
                if (idx >= ze_ctrl->cap) {
                    hd_atomic_sub_u32(&ze_ctrl->bump, 1u);
                    return 0u;
                }
                break;
            }
            uint32_t tag = static_cast<uint32_t>(head >> 32);
            uint32_t next = hd_atomic_load_u32(&zentries[cur].next_idx);
            uint64_t nh = (static_cast<uint64_t>(tag + 1u) << 32) | static_cast<uint64_t>(next);
            if (hd_atomic_cas_u64(&ze_ctrl->free_head, head, nh) == head) {
                hd_fence();
                idx = cur;
                break;
            }
        }
        if (idx == 0u || idx >= ze_ctrl->cap) return 0u;
        hd_atomic_add_u32(&ze_ctrl->allocated, 1u);
        uint32_t lv = hd_atomic_add_u32(&ze_ctrl->live, 1u) + 1u;
        hd_max_u32(&ze_ctrl->peak, lv);
        return idx;
    }

    __host__ __device__ __forceinline__ void free_zentry(uint32_t idx) const {
        if (idx == 0u) return;
        hd_atomic_add_u32(&ze_ctrl->reclaimed, 1u);
        hd_atomic_sub_u32(&ze_ctrl->live, 1u);
        for (int i = 0; i < 1024; ++i) {
            uint64_t head = hd_atomic_load_u64(&ze_ctrl->free_head);
            uint32_t old = static_cast<uint32_t>(head & 0xFFFFFFFFULL);
            uint32_t tag = static_cast<uint32_t>(head >> 32);
            zentries[idx].next_idx = old;
            hd_fence();
            uint64_t nh = (static_cast<uint64_t>(tag + 1u) << 32) | static_cast<uint64_t>(idx);
            if (hd_atomic_cas_u64(&ze_ctrl->free_head, head, nh) == head) return;
        }
    }

    __host__ __device__ __forceinline__ uint32_t zentry_lz_bucket(uint32_t full_pop) const {
        if (bits.is_all_zeros(full_pop)) return ZLEAF_LZ_BUCKET;
        FlatLen lz = bits.lead_zeros(full_pop);
        if (lz.fits_u64() && lz.as_u64() < static_cast<uint64_t>(ZLEAF_LZ_BUCKET)) {
            return static_cast<uint32_t>(lz.as_u64());
        }
        return ZLEAF_LZ_BUCKET - 1u;
    }

    // =========================================================================
    // Iterative `CTL_ERA` Drain (100% Leak-Free Across All 5 L1 Slabs!)
    // =========================================================================

    __host__ __device__ IN4IN_NOINLINE void era_release_rope_one(uint32_t idx, FlatEraBuf& era) const {
        if (idx < 3u) return;
        uint32_t prev = hd_atomic_sub_u32(&ropes[idx].rc, 1u);
        if (prev != 1u) return;

        // 1. Clear CTL_MEMO bucket
        uint32_t bidx = hd_atomic_load_u32(&ropes[idx].memo_bucket);
        if (bidx != MEMO_UNINTERNED && rope_memo != nullptr) {
            uint64_t expected = pack_memo_entry(ropes[idx].hash, idx);
            hd_atomic_cas_u64(&rope_memo[bidx], expected, MEMO_TOMB);
        }

        // 2. Release shortcut
        uint32_t sc = hd_atomic_load_u32(&ropes[idx].shortcut_idx);
        if (sc >= 2u) {
            era.push_rope(sc - 2u);
        }
        ropes[idx].shortcut_idx = 0u;

        // 3. Release coalesced BasePt
        uint32_t bp = hd_atomic_load_u32(&ropes[idx].base_pt_idx);
        if (bp >= 2u) {
            uint32_t bp_idx = bp - 2u;
            era.push_bit(base_pts[bp_idx].bit_idx);
            free_base_pt(bp_idx);
        }
        ropes[idx].base_pt_idx = 0u;

        // 4. Release ZEntry chain & tombstone CTL_ZMEMO
        uint32_t zcur = hd_atomic_load_u32(&ropes[idx].memo_head);
        ropes[idx].memo_head = 0u;
        uint32_t zlim = 0u;
        while (zcur != 0u && zlim < 65536u) {
            ++zlim;
            uint32_t znxt = zentries[zcur].next_idx;
            int32_t wk = zentries[zcur].s_in_rev;
            uint32_t fp = zentries[zcur].full_pop_bit;
            uint32_t pu = zentries[zcur].push_bit;
            uint32_t lzb = zentry_lz_bucket(fp);
            zmemo.clear_rope_key(idx, wk, lzb);
            era.push_bit(fp);
            era.push_bit(pu);
            free_zentry(zcur);
            zcur = znxt;
        }

        // 5. Enqueue children
        uint32_t k = kind(idx);
        if (k == ROPE_KIND_CAT) {
            era.push_rope(ropes[idx].left_idx);
            era.push_rope(ropes[idx].right_idx);
        } else if (k == ROPE_KIND_REV || k == ROPE_KIND_LIFT || k == ROPE_KIND_POW) {
            era.push_rope(ropes[idx].left_idx);
        }
        free_rope_raw(idx);
    }

    __host__ __device__ IN4IN_NOINLINE void drain_era(FlatEraBuf& era) const {
        while (!era.empty()) {
            EraItem it = era.pop();
            if (it.tag == ERA_TAG_ROPE) {
                era_release_rope_one(it.idx, era);
            } else if (it.tag == ERA_TAG_BIT) {
                bits.era_release_one(it.idx, era);
            } else if (it.tag == ERA_TAG_BIGLIMB) {
                biglimb_release(bits.big_limbs, bits.big_ctrl, it.idx);
            }
        }
    }

    // =========================================================================
    // Lock-Free `CTL_MEMO` Rope Interning & Constructors
    // =========================================================================

    __host__ __device__ __forceinline__ bool rope_slot_matches(
        uint32_t sidx, uint64_t hash, uint32_t kd, uint32_t l_idx, uint32_t r_idx,
        int32_t md, uint32_t klo, uint32_t ehi
    ) const {
        const L1RopeSlot& s = ropes[sidx];
        return s.hash == hash && (s.kind_depth & 0x1Fu) == (kd & 0x1Fu) &&
               s.left_idx == l_idx && s.right_idx == r_idx &&
               s.m_or_d == md && s.k_or_exp_lo == klo &&
               ((kd & 0xFu) != ROPE_KIND_POW || s.exp_hi_or_unf == ehi);
    }

    __host__ __device__ IN4IN_NOINLINE uint32_t alloc_rope_interned(
        uint64_t hash, uint32_t k, bool tb, uint32_t dep,
        uint32_t l_idx, uint32_t r_idx, int32_t md, uint32_t klo, uint32_t ehi,
        int32_t lov, int32_t tsv, int32_t shv, L1Stats& st, FlatEraBuf& era
    ) const {
        uint32_t kd = k | (tb ? ROPE_FLAG_TOWARDS_B : 0u) | ((dep & 0xFFFFFFu) << 8);
        if (rope_memo != nullptr) {
            uint32_t fp = memo_entry_fp(hash);
            uint32_t start = static_cast<uint32_t>(hash) & rope_memo_mask;
            for (uint32_t step = 0u; step < MEMO_MAX_PROBE; ++step) {
                uint32_t bidx = (start + step) & rope_memo_mask;
                uint64_t raw = hd_atomic_load_u64(&rope_memo[bidx]);
                if (raw == MEMO_EMPTY) break;
                if (raw == MEMO_TOMB) continue;
                if (static_cast<uint32_t>(raw >> 32) != fp) continue;
                uint32_t sidx = static_cast<uint32_t>(raw & 0xFFFFFFFFULL);
                if (try_retain_rope(sidx)) {
                    if (rope_slot_matches(sidx, hash, kd, l_idx, r_idx, md, klo, ehi)) {
                        st.rope_memo_hits += 1ULL;
                        // Release owned children we were about to store!
                        if (k == ROPE_KIND_CAT) { era.push_rope(l_idx); era.push_rope(r_idx); }
                        else if (k == ROPE_KIND_REV || k == ROPE_KIND_LIFT || k == ROPE_KIND_POW) { era.push_rope(l_idx); }
                        return sidx;
                    }
                    era.push_rope(sidx);
                } else {
                    hd_atomic_cas_u64(&rope_memo[bidx], raw, MEMO_TOMB);
                }
            }
        }

        uint32_t nidx = alloc_rope_raw();
        if (nidx == 0u) return ROPE_ID;
        L1RopeSlot& s = ropes[nidx];
        s.kind_depth = kd;
        s.left_idx = l_idx;
        s.right_idx = r_idx;
        s.m_or_d = md;
        s.k_or_exp_lo = klo;
        s.exp_hi_or_unf = ehi;
        s.lo = lov;
        s.ts = tsv;
        s.sh = shv;
        s.shortcut_idx = 0u;
        s.base_pt_idx = 0u;
        s.memo_head = 0u;
        s.memo_bucket = MEMO_UNINTERNED;
        s.hash = hash;
        hd_fence();
        hd_atomic_store_u32(&s.rc, 1u);

        if (rope_memo == nullptr) return nidx;

        uint32_t fp = memo_entry_fp(hash);
        uint32_t start = static_cast<uint32_t>(hash) & rope_memo_mask;
        uint64_t packed = pack_memo_entry(hash, nidx);

        for (uint32_t retry = 0u; retry < 4u; ++retry) {
            uint32_t first_free = NULL_IDX;
            uint64_t first_old = MEMO_EMPTY;
            bool restarted = false;
            for (uint32_t step = 0u; step < MEMO_MAX_PROBE; ++step) {
                uint32_t bidx = (start + step) & rope_memo_mask;
                uint64_t raw = hd_atomic_load_u64(&rope_memo[bidx]);
                if (raw == MEMO_EMPTY) {
                    uint32_t tidx = (first_free != NULL_IDX) ? first_free : bidx;
                    uint64_t oldv = (first_free != NULL_IDX) ? first_old : MEMO_EMPTY;
                    if (hd_atomic_cas_u64(&rope_memo[tidx], oldv, packed) == oldv) {
                        hd_atomic_store_u32(&s.memo_bucket, tidx);
                        return nidx;
                    }
                    restarted = true;
                    break;
                }
                if (raw == MEMO_TOMB) {
                    if (first_free == NULL_IDX) { first_free = bidx; first_old = MEMO_TOMB; }
                    continue;
                }
                if (static_cast<uint32_t>(raw >> 32) == fp) {
                    uint32_t sidx = static_cast<uint32_t>(raw & 0xFFFFFFFFULL);
                    if (try_retain_rope(sidx)) {
                        if (rope_slot_matches(sidx, hash, kd, l_idx, r_idx, md, klo, ehi)) {
                            st.rope_memo_hits += 1ULL;
                            era.push_rope(nidx);
                            return sidx;
                        }
                        era.push_rope(sidx);
                    }
                }
            }
            if (!restarted && first_free != NULL_IDX) {
                if (hd_atomic_cas_u64(&rope_memo[first_free], first_old, packed) == first_old) {
                    hd_atomic_store_u32(&s.memo_bucket, first_free);
                    return nidx;
                }
            } else if (!restarted) {
                return nidx;
            }
        }
        return nidx;
    }

    __host__ __device__ IN4IN_NOINLINE uint32_t mk_bshift(int32_t m, int32_t k, bool tb, L1Stats& st, FlatEraBuf& era) const {
        st.l1_steps += 1ULL;
        st.ctor_steps += 1ULL;
        if (k <= 0) return ROPE_ID;
        if (m == 0 && k == 1) return tb ? ROPE_DEL0_FWD : ROPE_X0;
        int32_t lov = m;
        int32_t tsv = tb ? (m + k + 1) : (m + 1);
        int32_t shv = tb ? -k : k;
        uint64_t h = hash_bshift(m, k, tb);
        return alloc_rope_interned(
            h, ROPE_KIND_BSHIFT, tb, 1u, 0u, 0u, m, static_cast<uint32_t>(k), 1u,
            lov, tsv, shv, st, era
        );
    }

    __host__ __device__ IN4IN_NOINLINE uint32_t mk_cat_raw_move(uint32_t a, uint32_t b, L1Stats& st, FlatEraBuf& era) const {
        st.l1_steps += 1ULL;
        st.ctor_steps += 1ULL;
        if (a == ROPE_ID) return b;
        if (b == ROPE_ID) return a;
        uint32_t da = depth(a), db = depth(b);
        uint32_t dep = ((da > db) ? da : db) + 1u;
        uint32_t ua = unfolded_len(a), ub = unfolded_len(b);
        uint32_t unf = (ua + ub > UNF_CAP_U32 || ua + ub < ua) ? UNF_CAP_U32 : (ua + ub);
        int32_t lov = (lo(a) < lo(b)) ? lo(a) : lo(b);
        int32_t tsb = ts(b) - sh(a);
        int32_t tsv = (ts(a) > tsb) ? ts(a) : tsb;
        int32_t shv = sh(a) + sh(b);
        uint64_t h = hash_cat(a, b);
        return alloc_rope_interned(
            h, ROPE_KIND_CAT, false, dep, a, b, 0, 0u, unf,
            lov, tsv, shv, st, era
        );
    }

    __host__ __device__ IN4IN_NOINLINE uint32_t mk_pow_move(uint32_t base, uint64_t exp, L1Stats& st, FlatEraBuf& era) const {
        while (true) {
            st.l1_steps += 1ULL;
            st.ctor_steps += 1ULL;
            if (exp == 0ULL || base == ROPE_ID) {
                era.push_rope(base);
                return ROPE_ID;
            }
            if (exp == 1ULL) return base;
            uint32_t bk = kind(base);
            if (bk == ROPE_KIND_BSHIFT) {
                int32_t m = m_or_d(base);
                int32_t k = bshift_k(base);
                bool tb = towards_b(base);
                uint64_t prod = static_cast<uint64_t>(k) * exp;
                if (prod <= 1000000000ULL) {
                    era.push_rope(base);
                    return mk_bshift(m, static_cast<int32_t>(prod), tb, st, era);
                }
            }
            if (bk == ROPE_KIND_POW) {
                uint64_t inner_e = pow_exp(base);
                if (inner_e > 0ULL && exp <= (0xFFFFFFFFFFFFFFFFULL / inner_e)) {
                    uint32_t ib = retain_rope(left(base));
                    era.push_rope(base);
                    base = ib;
                    exp = inner_e * exp;
                    continue;
                }
            }
            int32_t b_lo = lo(base), b_ts = ts(base), b_sh = sh(base);
            int64_t exp_i64 = (exp > 1000000000ULL) ? 1000000000LL : static_cast<int64_t>(exp);
            int64_t sh64 = exp_i64 * static_cast<int64_t>(b_sh);
            int32_t shv = (sh64 > INF_I32) ? INF_I32 : ((sh64 < -INF_I32) ? -INF_I32 : static_cast<int32_t>(sh64));
            int32_t tsv = b_ts;
            if (b_sh < 0) {
                int64_t t64 = static_cast<int64_t>(b_ts) + (exp_i64 - 1LL) * static_cast<int64_t>(-b_sh);
                tsv = (t64 > INF_I32) ? INF_I32 : static_cast<int32_t>(t64);
            }
            uint32_t dep = depth(base) + 1u;
            uint64_t h = hash_pow(base, exp);
            return alloc_rope_interned(
                h, ROPE_KIND_POW, false, dep, base, 0u, 0,
                static_cast<uint32_t>(exp & 0xFFFFFFFFULL),
                static_cast<uint32_t>(exp >> 32),
                b_lo, tsv, shv, st, era
            );
        }
    }

    __host__ __device__ IN4IN_NOINLINE uint32_t mk_lift_move(uint32_t r, int32_t d, L1Stats& st, FlatEraBuf& era) const {
        while (true) {
            if (r == ROPE_ID || d <= 0) return r;
            st.l1_steps += 1ULL;
            st.ctor_steps += 1ULL;
            uint32_t k = kind(r);
            if (k == ROPE_KIND_BSHIFT) {
                int32_t m = m_or_d(r) + d;
                int32_t bk = bshift_k(r);
                bool tb = towards_b(r);
                era.push_rope(r);
                return mk_bshift(m, bk, tb, st, era);
            }
            if (k == ROPE_KIND_LIFT) {
                uint32_t ch = retain_rope(left(r));
                d += m_or_d(r);
                era.push_rope(r);
                r = ch;
                continue;
            }
            int32_t lov = lo(r) + d;
            int32_t tsv = ts(r) + d;
            int32_t shv = sh(r);
            uint32_t dep = depth(r) + 1u;
            uint32_t unf = unfolded_len(r);
            uint64_t h = hash_lift(r, d);
            return alloc_rope_interned(
                h, ROPE_KIND_LIFT, false, dep, r, 0u, d, 0u, unf,
                lov, tsv, shv, st, era
            );
        }
    }

    __host__ __device__ IN4IN_NOINLINE uint32_t mk_rev_move(uint32_t r, L1Stats& st, FlatEraBuf& era) const {
        int32_t lift_acc = 0;
        while (true) {
            if (r == ROPE_ID) return ROPE_ID;
            st.l1_steps += 1ULL;
            st.ctor_steps += 1ULL;
            uint32_t k = kind(r);
            if (k == ROPE_KIND_REV) {
                uint32_t inn = retain_rope(left(r));
                era.push_rope(r);
                return (lift_acc > 0) ? mk_lift_move(inn, lift_acc, st, era) : inn;
            }
            if (k == ROPE_KIND_BSHIFT) {
                int32_t m = m_or_d(r) + lift_acc;
                int32_t bk = bshift_k(r);
                bool tb = !towards_b(r);
                era.push_rope(r);
                return mk_bshift(m, bk, tb, st, era);
            }
            if (k == ROPE_KIND_LIFT) {
                uint32_t inn = retain_rope(left(r));
                lift_acc += m_or_d(r);
                era.push_rope(r);
                r = inn;
                continue;
            }
            int32_t lov = lo(r);
            int32_t tsv = ts(r) + sh(r);
            int32_t shv = -sh(r);
            uint32_t dep = depth(r) + 1u;
            uint32_t unf = unfolded_len(r);
            uint64_t h = hash_rev(r);
            uint32_t rev_r = alloc_rope_interned(
                h, ROPE_KIND_REV, false, dep, r, 0u, 0, 0u, unf,
                lov, tsv, shv, st, era
            );
            return (lift_acc > 0) ? mk_lift_move(rev_r, lift_acc, st, era) : rev_r;
        }
    }

    __host__ __device__ __forceinline__ bool is_mirror(uint32_t a, uint32_t b) const {
        for (int iter = 0; iter < 16; ++iter) {
            if (a == ROPE_ID || b == ROPE_ID) return false;
            while (kind(a) == ROPE_KIND_LIFT && kind(b) == ROPE_KIND_LIFT) {
                if (m_or_d(a) != m_or_d(b)) break;
                a = left(a);
                b = left(b);
            }
            if (kind(a) == ROPE_KIND_REV && left(a) == b) return true;
            if (kind(b) == ROPE_KIND_REV && left(b) == a) return true;
            if (kind(a) == ROPE_KIND_BSHIFT && kind(b) == ROPE_KIND_BSHIFT) {
                return (towards_b(a) != towards_b(b)) &&
                       (m_or_d(a) == m_or_d(b)) &&
                       (bshift_k(a) == bshift_k(b));
            }
            if (kind(a) == ROPE_KIND_POW && kind(b) == ROPE_KIND_POW) {
                if (pow_exp(a) == pow_exp(b)) {
                    a = left(a);
                    b = left(b);
                    continue;
                }
            }
            return false;
        }
        return false;
    }

    __host__ __device__ __forceinline__ bool match_universal_thompson(
        uint32_t a, uint32_t b, bool& is_t1, uint32_t& inner_out, int32_t& new_d, int32_t& k_out
    ) const {
        if (kind(a) == ROPE_KIND_LIFT && kind(b) == ROPE_KIND_BSHIFT) {
            int32_t bm = m_or_d(b), bk = bshift_k(b), da = m_or_d(a);
            if (bm == 0 && towards_b(b) && bk >= 1 && da >= bk) {
                uint32_t inn = left(a);
                if (lo(inn) >= 1) {
                    is_t1 = true; inner_out = retain_rope(inn); new_d = da - bk; k_out = bk;
                    return true;
                }
            }
        }
        if (kind(a) == ROPE_KIND_BSHIFT && kind(b) == ROPE_KIND_LIFT) {
            int32_t am = m_or_d(a), ak = bshift_k(a), db = m_or_d(b);
            if (am == 0 && !towards_b(a) && ak >= 1 && db >= ak) {
                uint32_t inn = left(b);
                if (lo(inn) >= 1) {
                    is_t1 = false; inner_out = retain_rope(inn); new_d = db - ak; k_out = ak;
                    return true;
                }
            }
        }
        return false;
    }

    __host__ __device__ __forceinline__ uint32_t eff_depth(uint32_t r) const {
        while (kind(r) == ROPE_KIND_REV || kind(r) == ROPE_KIND_LIFT) r = left(r);
        return depth(r);
    }

    __host__ __device__ bool peel_cat(uint32_t r, uint32_t& out_l, uint32_t& out_r, L1Stats& st, FlatEraBuf& era) const {
        uint32_t k = kind(r);
        if (k == ROPE_KIND_CAT) {
            out_l = retain_rope(left(r));
            out_r = retain_rope(right(r));
            return true;
        }
        if (k == ROPE_KIND_REV) {
            uint32_t inn = left(r);
            if (kind(inn) == ROPE_KIND_CAT) {
                out_l = mk_rev_move(retain_rope(right(inn)), st, era);
                out_r = mk_rev_move(retain_rope(left(inn)), st, era);
                return true;
            }
            return false;
        }
        if (k == ROPE_KIND_LIFT) {
            int32_t dm = m_or_d(r);
            uint32_t inn = left(r);
            if (kind(inn) == ROPE_KIND_CAT) {
                out_l = mk_lift_move(retain_rope(left(inn)), dm, st, era);
                out_r = mk_lift_move(retain_rope(right(inn)), dm, st, era);
                return true;
            }
            if (kind(inn) == ROPE_KIND_REV) {
                uint32_t inn2 = left(inn);
                if (kind(inn2) == ROPE_KIND_CAT) {
                    uint32_t rr = mk_rev_move(retain_rope(right(inn2)), st, era);
                    uint32_t rl = mk_rev_move(retain_rope(left(inn2)), st, era);
                    out_l = mk_lift_move(rr, dm, st, era);
                    out_r = mk_lift_move(rl, dm, st, era);
                    return true;
                }
            }
        }
        return false;
    }

    __host__ __device__ __forceinline__ void decompose_pow(uint32_t r, uint32_t& base, uint64_t& exp, bool& rev) const {
        uint32_t k = kind(r);
        if (k == ROPE_KIND_POW) {
            base = left(r); exp = pow_exp(r); rev = false;
        } else if (k == ROPE_KIND_REV) {
            uint32_t inn = left(r);
            if (kind(inn) == ROPE_KIND_POW) {
                base = left(inn); exp = pow_exp(inn); rev = true;
            } else {
                base = inn; exp = 1ULL; rev = true;
            }
        } else {
            base = r; exp = 1ULL; rev = false;
        }
    }

    __host__ __device__ uint32_t mk_pow_signed_share(uint32_t base, uint64_t exp, bool rev, L1Stats& st, FlatEraBuf& era) const {
        uint32_t p = mk_pow_move(retain_rope(base), exp, st, era);
        return rev ? mk_rev_move(p, st, era) : p;
    }

    __host__ __device__ bool try_fold_pow_pair(uint32_t a, uint32_t b, uint32_t& out, L1Stats& st, FlatEraBuf& era) const {
        uint32_t ba, bb;
        uint64_t ea, eb;
        bool ra, rb;
        decompose_pow(a, ba, ea, ra);
        decompose_pow(b, bb, eb, rb);
        if (ba == bb) {
            if (ra == rb) {
                if (ea <= (0xFFFFFFFFFFFFFFFFULL - eb)) {
                    st.pow_coalesces += 1ULL;
                    out = mk_pow_signed_share(ba, ea + eb, ra, st, era);
                    return true;
                }
            } else {
                st.pow_coalesces += 1ULL;
                if (ea == eb) { out = ROPE_ID; return true; }
                if (ea > eb) { out = mk_pow_signed_share(ba, ea - eb, ra, st, era); return true; }
                out = mk_pow_signed_share(bb, eb - ea, rb, st, era);
                return true;
            }
        } else if (!ra && !rb && is_mirror(ba, bb)) {
            st.pow_coalesces += 1ULL;
            if (ea == eb) { out = ROPE_ID; return true; }
            if (ea > eb) { out = mk_pow_move(retain_rope(ba), ea - eb, st, era); return true; }
            out = mk_pow_move(retain_rope(bb), eb - ea, st, era);
            return true;
        }
        return false;
    }

    // =========================================================================
    // 100% Stackless Iterative `mk_cat_move` (ZERO Recursion!)
    // Consumes owned `a_in` and `b_in` (+1 RC each), returns owned (+1 RC).
    // =========================================================================

    __host__ __device__ IN4IN_NOINLINE uint32_t mk_cat_move(
        uint32_t a_in, uint32_t b_in, L1Stats& st, FlatEraBuf& era,
        CatOp* ops, uint32_t* vals
    ) const {
        uint32_t vsp = 0u;
        uint32_t osp = 0u;
        vals[vsp++] = a_in;
        vals[vsp++] = b_in;
        ops[osp++] = CatOp{COP_CAT, 0};

        while (osp > 0u) {
            CatOp op = ops[--osp];
            if (op.kind == COP_PUSH_VAL) {
                vals[vsp++] = static_cast<uint32_t>(op.arg);
                continue;
            }
            if (op.kind == COP_LIFT) {
                uint32_t x = vals[--vsp];
                vals[vsp++] = mk_lift_move(x, op.arg, st, era);
                continue;
            }
            if (op.kind == COP_REV) {
                uint32_t x = vals[--vsp];
                vals[vsp++] = mk_rev_move(x, st, era);
                continue;
            }
            if (op.kind == COP_RAW) {
                uint32_t b = vals[--vsp];
                uint32_t a = vals[--vsp];
                vals[vsp++] = mk_cat_raw_move(a, b, st, era);
                continue;
            }

            // COP_CAT(cancel_depth)
            int32_t cdepth = op.arg;
            uint32_t b = vals[--vsp];
            uint32_t a = vals[--vsp];
            if (a == ROPE_ID) { vals[vsp++] = b; continue; }
            if (b == ROPE_ID) { vals[vsp++] = a; continue; }
            st.l1_steps += 1ULL;
            st.ctor_steps += 1ULL;

            if (is_mirror(a, b)) {
                era.push_rope(a); era.push_rope(b);
                vals[vsp++] = ROPE_ID;
                continue;
            }

            // Direct BShift * BShift merge, cancel, Thompson forward shifts
            if (kind(a) == ROPE_KIND_BSHIFT && kind(b) == ROPE_KIND_BSHIFT) {
                int32_t m1 = m_or_d(a), k1 = bshift_k(a); bool tb1 = towards_b(a);
                int32_t m2 = m_or_d(b), k2 = bshift_k(b); bool tb2 = towards_b(b);
                if (m1 == m2) {
                    era.push_rope(a); era.push_rope(b);
                    if (tb1 == tb2) vals[vsp++] = mk_bshift(m1, k1 + k2, tb1, st, era);
                    else if (k1 > k2) vals[vsp++] = mk_bshift(m1, k1 - k2, tb1, st, era);
                    else if (k2 > k1) vals[vsp++] = mk_bshift(m2, k2 - k1, tb2, st, era);
                    else vals[vsp++] = ROPE_ID;
                    continue;
                }
                if (!tb1 && !tb2 && m1 > m2) {
                    era.push_rope(a);
                    uint32_t br = mk_bshift(m1 + k2, k1, false, st, era);
                    vals[vsp++] = mk_cat_raw_move(b, br, st, era);
                    continue;
                }
                if (tb1 && tb2 && m1 >= m2 + k2 + 1) {
                    era.push_rope(a);
                    uint32_t br = mk_bshift(m1 - k2, k1, true, st, era);
                    vals[vsp++] = mk_cat_raw_move(b, br, st, era);
                    continue;
                }
                if (!tb1 && tb2 && m1 >= m2 + k2 + 1) {
                    era.push_rope(a);
                    uint32_t br = mk_bshift(m1 - k2, k1, false, st, era);
                    vals[vsp++] = mk_cat_raw_move(b, br, st, era);
                    continue;
                }
                if (tb1 && !tb2 && m1 >= m2 + 1) {
                    era.push_rope(a);
                    uint32_t br = mk_bshift(m1 + k2, k1, true, st, era);
                    vals[vsp++] = mk_cat_raw_move(b, br, st, era);
                    continue;
                }
            }

            // Universal Thompson T1/T2
            if (cdepth < 8 && osp + 4u < 120u && vsp + 4u < 120u) {
                bool is_t1 = false; uint32_t inn = 0u; int32_t new_d = 0, bk = 0;
                if (match_universal_thompson(a, b, is_t1, inn, new_d, bk)) {
                    era.push_rope(a); era.push_rope(b);
                    uint32_t shifted = mk_lift_move(inn, new_d, st, era);
                    uint32_t x0 = mk_bshift(0, bk, is_t1, st, era);
                    if (is_t1) { vals[vsp++] = x0; vals[vsp++] = shifted; }
                    else       { vals[vsp++] = shifted; vals[vsp++] = x0; }
                    ops[osp++] = CatOp{COP_CAT, cdepth + 1};
                    continue;
                }
            }

            // General Lift * BShift -> BShift * Lift (avoiding T2 ping-pong)
            if (kind(a) == ROPE_KIND_LIFT && kind(b) == ROPE_KIND_BSHIFT && cdepth < 8 && osp + 4u < 120u) {
                int32_t d1 = m_or_d(a);
                int32_t m2 = m_or_d(b), k2 = bshift_k(b); bool tb2 = towards_b(b);
                uint32_t al_raw = left(a);
                bool t2_conflict = (m2 == 0) && !tb2 && (lo(al_raw) >= 1);
                int32_t new_d = -1;
                if (!t2_conflict) {
                    if (!tb2 && d1 >= m2 + 1) new_d = d1 + k2;
                    else if (tb2 && d1 >= m2 + k2 + 1) new_d = d1 - k2;
                }
                if (new_d >= 0) {
                    uint32_t al = retain_rope(al_raw);
                    st.pow_coalesces += 1ULL;
                    era.push_rope(a);
                    uint32_t lifted = mk_lift_move(al, new_d, st, era);
                    vals[vsp++] = b;
                    vals[vsp++] = lifted;
                    ops[osp++] = CatOp{COP_CAT, cdepth + 1};
                    continue;
                }
            }

            // Lift * Lift fusion (small OR same-d Pow/mirror coalescing)
            if (kind(a) == ROPE_KIND_LIFT && kind(b) == ROPE_KIND_LIFT && cdepth < 8 && osp + 4u < 120u) {
                int32_t d1 = m_or_d(a), d2 = m_or_d(b);
                uint32_t al_raw = left(a), bl_raw = left(b);
                bool small = (unfolded_len(a) <= 4u && unfolded_len(b) <= 4u);
                bool same_d_coal = false;
                if (d1 == d2) {
                    if (is_mirror(al_raw, bl_raw)) same_d_coal = true;
                    else {
                        uint32_t ba, bb; uint64_t ea, eb; bool ra, rb;
                        decompose_pow(al_raw, ba, ea, ra);
                        decompose_pow(bl_raw, bb, eb, rb);
                        if (ba == bb || is_mirror(ba, bb)) same_d_coal = true;
                    }
                }
                if (small || same_d_coal) {
                    uint32_t al = retain_rope(al_raw);
                    uint32_t bl = retain_rope(bl_raw);
                    if (same_d_coal) st.pow_coalesces += 1ULL;
                    era.push_rope(a); era.push_rope(b);
                    if (d1 == d2) {
                        vals[vsp++] = al; vals[vsp++] = bl;
                        ops[osp++] = CatOp{COP_LIFT, d1};
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1};
                    } else if (d1 > d2) {
                        uint32_t la = mk_lift_move(al, d1 - d2, st, era);
                        vals[vsp++] = la; vals[vsp++] = bl;
                        ops[osp++] = CatOp{COP_LIFT, d2};
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1};
                    } else {
                        uint32_t lb = mk_lift_move(bl, d2 - d1, st, era);
                        vals[vsp++] = al; vals[vsp++] = lb;
                        ops[osp++] = CatOp{COP_LIFT, d1};
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1};
                    }
                    continue;
                }
            }

            // Pow folding & mirror cancel
            {
                uint32_t folded = ROPE_ID;
                if (try_fold_pow_pair(a, b, folded, st, era)) {
                    era.push_rope(a); era.push_rope(b);
                    vals[vsp++] = folded;
                    continue;
                }
            }

            // Boundary seam cancellation + Universal Thompson boundary peeling
            if (cdepth < 8 && osp + 8u < 120u && vsp + 6u < 120u) {
                uint32_t al = 0u, ar = 0u, bl = 0u, br = 0u;
                bool has_pa = peel_cat(a, al, ar, st, era);
                bool has_pb = peel_cat(b, bl, br, st, era);
                bool handled = false;

                if (has_pa) {
                    uint32_t pf = ROPE_ID;
                    bool is_t1 = false; uint32_t inn = 0u; int32_t new_d = 0, bk = 0;
                    if (is_mirror(ar, b)) {
                        vals[vsp++] = retain_rope(al);
                        handled = true;
                    } else if (match_universal_thompson(ar, b, is_t1, inn, new_d, bk)) {
                        uint32_t shifted = mk_lift_move(inn, new_d, st, era);
                        uint32_t x0 = mk_bshift(0, bk, is_t1, st, era);
                        vals[vsp++] = retain_rope(al);
                        vals[vsp++] = is_t1 ? x0 : shifted;
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1};
                        ops[osp++] = CatOp{COP_PUSH_VAL, static_cast<int32_t>(is_t1 ? shifted : x0)};
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1};
                        handled = true;
                    } else if (kind(ar) == ROPE_KIND_BSHIFT && kind(b) == ROPE_KIND_BSHIFT && m_or_d(ar) == m_or_d(b)) {
                        vals[vsp++] = retain_rope(al);
                        vals[vsp++] = retain_rope(ar);
                        vals[vsp++] = retain_rope(b);
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1};
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1};
                        handled = true;
                    } else if (try_fold_pow_pair(ar, b, pf, st, era)) {
                        vals[vsp++] = retain_rope(al);
                        vals[vsp++] = pf;
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1};
                        handled = true;
                    }
                }

                if (!handled && has_pb) {
                    uint32_t pf = ROPE_ID;
                    bool is_t1 = false; uint32_t inn = 0u; int32_t new_d = 0, bk = 0;
                    if (is_mirror(a, bl)) {
                        vals[vsp++] = retain_rope(br);
                        handled = true;
                    } else if (match_universal_thompson(a, bl, is_t1, inn, new_d, bk)) {
                        uint32_t shifted = mk_lift_move(inn, new_d, st, era);
                        uint32_t x0 = mk_bshift(0, bk, is_t1, st, era);
                        vals[vsp++] = is_t1 ? x0 : shifted;
                        vals[vsp++] = is_t1 ? shifted : x0;
                        vals[vsp++] = retain_rope(br);
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1};
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1};
                        handled = true;
                    } else if (kind(a) == ROPE_KIND_BSHIFT && kind(bl) == ROPE_KIND_BSHIFT && m_or_d(a) == m_or_d(bl)) {
                        vals[vsp++] = retain_rope(a);
                        vals[vsp++] = retain_rope(bl);
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1};
                        ops[osp++] = CatOp{COP_PUSH_VAL, static_cast<int32_t>(retain_rope(br))};
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1};
                        handled = true;
                    } else if (try_fold_pow_pair(a, bl, pf, st, era)) {
                        vals[vsp++] = pf;
                        vals[vsp++] = retain_rope(br);
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1};
                        handled = true;
                    }
                }

                if (!handled && has_pa && has_pb) {
                    uint32_t pf = ROPE_ID;
                    if (is_mirror(ar, bl)) {
                        vals[vsp++] = retain_rope(al);
                        vals[vsp++] = retain_rope(br);
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1};
                        handled = true;
                    } else if (kind(ar) == ROPE_KIND_BSHIFT && kind(bl) == ROPE_KIND_BSHIFT && m_or_d(ar) == m_or_d(bl)) {
                        vals[vsp++] = retain_rope(al);
                        vals[vsp++] = retain_rope(ar);
                        vals[vsp++] = retain_rope(bl);
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1};
                        ops[osp++] = CatOp{COP_PUSH_VAL, static_cast<int32_t>(retain_rope(br))};
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1};
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1};
                        handled = true;
                    } else if (try_fold_pow_pair(ar, bl, pf, st, era)) {
                        vals[vsp++] = retain_rope(al);
                        vals[vsp++] = pf;
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1};
                        ops[osp++] = CatOp{COP_PUSH_VAL, static_cast<int32_t>(retain_rope(br))};
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1};
                        handled = true;
                    }
                }

                if (has_pa) { era.push_rope(al); era.push_rope(ar); }
                if (has_pb) { era.push_rope(bl); era.push_rope(br); }
                if (handled) {
                    era.push_rope(a); era.push_rope(b);
                    continue;
                }
            }

            // DAG-safe AVL balancing at top level
            if (cdepth == 0 && osp + 4u < 120u && vsp + 4u < 120u) {
                uint32_t da = eff_depth(a), db = eff_depth(b);
                if (da > db + 1u && unfolded_len(a) <= 4u * (da > 0u ? da : 1u)) {
                    uint32_t al = 0u, ar = 0u;
                    if (peel_cat(a, al, ar, st, era)) {
                        era.push_rope(a);
                        vals[vsp++] = al;
                        vals[vsp++] = ar;
                        vals[vsp++] = b;
                        ops[osp++] = CatOp{COP_RAW, 0};
                        ops[osp++] = CatOp{COP_CAT, 1};
                        continue;
                    }
                }
                if (db > da + 1u && unfolded_len(b) <= 4u * (db > 0u ? db : 1u)) {
                    uint32_t bl = 0u, br = 0u;
                    if (peel_cat(b, bl, br, st, era)) {
                        era.push_rope(b);
                        vals[vsp++] = a;
                        vals[vsp++] = bl;
                        ops[osp++] = CatOp{COP_RAW, 0};
                        ops[osp++] = CatOp{COP_PUSH_VAL, static_cast<int32_t>(br)};
                        ops[osp++] = CatOp{COP_CAT, 1};
                        continue;
                    }
                }
            }

            vals[vsp++] = mk_cat_raw_move(a, b, st, era);
        }
        return vals[0];
    }

    // =========================================================================
    // Lock-Free `ZEntrySlot` Lookup & Insert (`CTL_ZMEMO`)
    // =========================================================================

    __host__ __device__ IN4IN_NOINLINE bool try_match_zentry(
        uint32_t zidx, int32_t want_key, uint32_t stk,
        const FlatLen& stk_len, uint64_t stk_head64,
        int32_t& out_s, uint32_t& out_push, uint32_t& out_pop, FlatLen& out_drop,
        L1Stats& st
    ) const {
        const ZEntrySlot& zs = zentries[zidx];
        if (zs.s_in_rev != want_key) return false;
        uint32_t fp = zs.full_pop_bit;
        FlatLen fp_len = bits.length(fp);
        bool matched = false;
        FlatLen drop_pos = FlatLen::zero();

        if (fp == BIT_EMPTY) {
            matched = true;
            drop_pos = FlatLen::zero();
        } else if (stk_len >= fp_len) {
            uint64_t ph64 = zs.pop_head64;
            if (fp_len.fits_u64() && fp_len.as_u64() <= 64ULL) {
                uint32_t l8 = static_cast<uint32_t>(fp_len.as_u64());
                if (((stk_head64 ^ ph64) & mask_high_bits(l8)) == 0ULL) {
                    matched = true;
                    drop_pos = fp_len;
                }
            } else if (stk_head64 == ph64 &&
                       bits.transport_range_sync(fp, FlatLen::zero(), stk, FlatLen::zero(), fp_len, st)) {
                matched = true;
                drop_pos = fp_len;
            }
        } else {
            FlatLen missing = fp_len.sub(stk_len);
            if (bits.trail_ones(fp) >= missing &&
                (stk_len.is_zero() ||
                 bits.transport_range_sync(fp, FlatLen::zero(), stk, FlatLen::zero(), stk_len, st))) {
                matched = true;
                drop_pos = stk_len;
            }
        }

        if (matched) {
            out_s = zs.s_out;
            out_push = bits.retain(zs.push_bit);
            out_pop = bits.retain(fp);
            out_drop = drop_pos;
            return true;
        }
        return false;
    }

    __host__ __device__ IN4IN_NOINLINE bool zentry_lookup(
        uint32_t rope_idx, bool rev, int32_t s, uint32_t stk,
        int32_t& out_s, uint32_t& out_push, uint32_t& out_pop, FlatLen& out_drop,
        L1Stats& st
    ) const {
        st.l1_steps += 1ULL;
        if (hd_atomic_load_u32(&ropes[rope_idx].memo_head) == 0u) return false;
        int32_t want_key = (s << 1) | (rev ? 1 : 0);
        uint32_t zleaf_h = zmemo.get_head(rope_idx, want_key, ZLEAF_LZ_BUCKET);
        FlatLen stk_lz = bits.lead_zeros(stk);
        uint32_t stk_lz_b = (stk_lz.fits_u64() && stk_lz.as_u64() < static_cast<uint64_t>(ZLEAF_LZ_BUCKET))
            ? static_cast<uint32_t>(stk_lz.as_u64()) : (ZLEAF_LZ_BUCKET - 1u);
        uint32_t lz_h = zmemo.get_head(rope_idx, want_key, stk_lz_b);
        if (zleaf_h == 0u && lz_h == 0u) return false;

        FlatLen stk_len = bits.length(stk);
        uint64_t stk_h64 = bits.head64(stk);

        uint32_t clim = 0u;
        for (uint32_t cur = zleaf_h; cur != 0u && clim < ZENTRY_MAX_KEY_CHAIN; cur = zentries[cur].key_next_idx, ++clim) {
            if (try_match_zentry(cur, want_key, stk, stk_len, stk_h64, out_s, out_push, out_pop, out_drop, st)) {
                st.zmemo_hits += 1ULL;
                return true;
            }
        }
        clim = 0u;
        for (uint32_t cur = lz_h; cur != 0u && clim < ZENTRY_MAX_KEY_CHAIN; cur = zentries[cur].key_next_idx, ++clim) {
            if (try_match_zentry(cur, want_key, stk, stk_len, stk_h64, out_s, out_push, out_pop, out_drop, st)) {
                st.zmemo_hits += 1ULL;
                return true;
            }
        }
        return false;
    }

    __host__ __device__ IN4IN_NOINLINE void zentry_insert(
        uint32_t rope_idx, bool rev, int32_t s, uint32_t full_pop, int32_t s_out, uint32_t push,
        L1Stats& st, FlatEraBuf& era
    ) const {
        if (rope_idx < 3u) return;
        st.l1_steps += 1ULL;
        int32_t want_key = (s << 1) | (rev ? 1 : 0);
        uint32_t lz_b = zentry_lz_bucket(full_pop);

        uint32_t cur = zmemo.get_head(rope_idx, want_key, lz_b);
        uint32_t count = 0u;
        while (cur != 0u) {
            if (zentries[cur].full_pop_bit == full_pop) return;
            ++count;
            if (count >= ZENTRY_MAX_KEY_CHAIN) return;
            cur = zentries[cur].key_next_idx;
        }

        uint32_t zidx = alloc_zentry();
        if (zidx == 0u) return;
        uint32_t fp_ret = bits.retain(full_pop);
        uint32_t pu_ret = bits.retain(push);
        ZEntrySlot& zs = zentries[zidx];
        zs.s_in_rev = want_key;
        zs.s_out = s_out;
        zs.full_pop_bit = fp_ret;
        zs.push_bit = pu_ret;
        zs.key_next_idx = 0u;
        zs.pop_head64 = bits.head64(fp_ret);
        hd_fence();

        if (!zmemo.prepend_head(rope_idx, want_key, lz_b, zidx, zentries)) {
            era.push_bit(fp_ret);
            era.push_bit(pu_ret);
            free_zentry(zidx);
            return;
        }

        // Prepend to rope's ownership chain `memo_head` for 100% leak-free teardown
        for (int tries = 0; tries < 1024; ++tries) {
            uint32_t old = hd_atomic_load_u32(&ropes[rope_idx].memo_head);
            zs.next_idx = old;
            hd_fence();
            if (hd_atomic_cas_u32(&ropes[rope_idx].memo_head, old, zidx) == old) break;
        }
    }

    __host__ __device__ IN4IN_NOINLINE BBoxRes compose_tuples(
        const BBoxRes& t1, const BBoxRes& t2, L1Stats& st, FlatEraBuf& era
    ) const {
        FlatLen l1 = bits.length(t1.push);
        FlatLen l2 = bits.length(t2.pop);
        if (l2 <= l1) {
            uint32_t tot_push = BIT_EMPTY;
            if (l2.is_zero()) {
                if (t2.push == BIT_EMPTY) tot_push = t1.push;
                else if (t1.push == BIT_EMPTY) tot_push = t2.push;
                else tot_push = bits.bit_cat_move(t2.push, t1.push, st, era);
            } else if (l2 == l1) {
                era.push_bit(t1.push);
                tot_push = t2.push;
            } else {
                uint32_t dp = bits.bit_drop_move(t1.push, l2, st, era);
                tot_push = (t2.push == BIT_EMPTY) ? dp : bits.bit_cat_move(t2.push, dp, st, era);
            }
            era.push_bit(t2.pop);
            era.push_bit(t2.rem);
            return BBoxRes{t2.s_out, tot_push, t1.pop, t1.rem};
        } else {
            uint32_t tot_pop = BIT_EMPTY;
            if (l1.is_zero()) {
                tot_pop = (t1.pop == BIT_EMPTY) ? t2.pop : bits.bit_cat_move(t1.pop, t2.pop, st, era);
            } else {
                uint32_t dp = bits.bit_drop_move(t2.pop, l1, st, era);
                tot_pop = (t1.pop == BIT_EMPTY) ? dp : bits.bit_cat_move(t1.pop, dp, st, era);
            }
            era.push_bit(t1.push);
            era.push_bit(t1.rem);
            return BBoxRes{t2.s_out, t2.push, tot_pop, t2.rem};
        }
    }

    // Iterative lock-free write-once interior shortcut on deep imbalanced Cat!
    __host__ __device__ IN4IN_NOINLINE void try_install_shortcut(uint32_t rope_idx, L1Stats& st, FlatEraBuf& era) const {
        if (rope_idx < 3u || kind(rope_idx) != ROPE_KIND_CAT) return;
        uint32_t c_depth = depth(rope_idx);
        if (c_depth < SHORTCUT_MIN_DEPTH) return;
        if (hd_atomic_load_u32(&ropes[rope_idx].shortcut_idx) != 0u) return;
        uint32_t dl0 = depth(left(rope_idx)), dr0 = depth(right(rope_idx));
        if (!(dl0 > dr0 + 1u || dr0 > dl0 + 1u)) {
            hd_atomic_cas_u32(&ropes[rope_idx].shortcut_idx, 0u, 1u);
            return;
        }
        uint32_t left_buf[36];
        uint32_t right_buf[36];
        uint32_t left_len = 0u, right_len = 0u;
        uint32_t cur = retain_rope(rope_idx);
        while ((left_len + right_len) < 32u) {
            if (kind(cur) != ROPE_KIND_CAT) break;
            if (cur != rope_idx) {
                uint32_t sc = hd_atomic_load_u32(&ropes[cur].shortcut_idx);
                if (sc >= 2u) {
                    uint32_t nc = retain_rope(sc - 2u);
                    era.push_rope(cur);
                    cur = nc;
                    continue;
                }
            }
            uint32_t l = left(cur), r = right(cur);
            uint32_t dl = depth(l), dr = depth(r);
            if (dl > dr + 1u) {
                uint32_t lc = retain_rope(l), rc = retain_rope(r);
                era.push_rope(cur);
                right_buf[right_len++] = rc;
                cur = lc;
            } else if (dr > dl + 1u) {
                uint32_t lc = retain_rope(l), rc = retain_rope(r);
                era.push_rope(cur);
                left_buf[left_len++] = lc;
                cur = rc;
            } else {
                break;
            }
        }
        left_buf[left_len++] = cur;
        while (right_len > 0u) left_buf[left_len++] = right_buf[--right_len];
        if (left_len < 2u) {
            for (uint32_t i = 0u; i < left_len; ++i) era.push_rope(left_buf[i]);
            hd_atomic_cas_u32(&ropes[rope_idx].shortcut_idx, 0u, 1u);
            return;
        }
        // Bottom-up iterative pairwise balanced fold (ZERO recursion!)
        uint32_t n = left_len;
        while (n > 1u) {
            uint32_t out_n = 0u;
            for (uint32_t i = 0u; i < n; i += 2u) {
                if (i + 1u < n) {
                    left_buf[out_n++] = mk_cat_raw_move(left_buf[i], left_buf[i + 1u], st, era);
                } else {
                    left_buf[out_n++] = left_buf[i];
                }
            }
            n = out_n;
        }
        uint32_t cand = left_buf[0];
        if (depth(cand) < c_depth && cand != rope_idx) {
            hd_fence();
            if (hd_atomic_cas_u32(&ropes[rope_idx].shortcut_idx, 0u, cand + 2u) != 0u) {
                era.push_rope(cand);
            }
        } else {
            era.push_rope(cand);
            hd_atomic_cas_u32(&ropes[rope_idx].shortcut_idx, 0u, 1u);
        }
    }

    // =========================================================================
    // 100% Stackless Unified `eval_bbox` + `eval_orb_jump` + `eval_orb_binsplit`
    // Consumes `stk_in` ownership (+1 RC), returns `BBoxRes` (all handles +1 RC).
    // ZERO recursion, ZERO dynamic device `malloc`!
    // =========================================================================

    __host__ __device__ IN4IN_NOINLINE BBoxRes eval_bbox_stackless(
        uint32_t root_rope, bool root_rev, int32_t root_s, uint32_t stk_in,
        L1Stats& st, FlatEraBuf& era, EvalFrame* estk
    ) const {
        uint32_t sp = 0u;
        estk[sp++] = EvalFrame{EF_BBOX, root_rope, stk_in, root_s, 0ULL, root_rev ? 1u : 0u, BBoxRes{}};
        BBoxRes cur_res{0, BIT_EMPTY, BIT_EMPTY, BIT_EMPTY};

        while (sp > 0u) {
            if (era.len() >= 1024u) drain_era(era);
            EvalFrame f = estk[--sp];

            if (f.kind == EF_ADD_LIFT) {
                cur_res.s_out += f.s;
                st.l1_steps += 1ULL;
                st.bbox_steps += 1ULL;
                continue;
            }
            if (f.kind == EF_ZINSERT) {
                zentry_insert(f.rope, (f.flags & 1u) != 0u, f.s, cur_res.pop, cur_res.s_out, cur_res.push, st, era);
                continue;
            }
            if (f.kind == EF_COMPOSE) {
                st.l1_steps += 1ULL;
                cur_res = compose_tuples(f.t1, cur_res, st, era);
                continue;
            }
            if (f.kind == EF_CAT_MID) {
                BBoxRes t1 = cur_res;
                st.l1_steps += 1ULL;
                uint32_t stk1 = BIT_EMPTY;
                if (t1.push == BIT_EMPTY) stk1 = bits.retain(t1.rem);
                else if (t1.rem == BIT_EMPTY) stk1 = bits.retain(t1.push);
                else stk1 = bits.bit_cat_move(bits.retain(t1.push), bits.retain(t1.rem), st, era);

                estk[sp++] = EvalFrame{EF_CAT_END, f.rope, 0u, f.s, 0ULL, f.flags & 1u, t1};
                estk[sp++] = EvalFrame{EF_BBOX, f.u2, stk1, t1.s_out, 0ULL, (f.flags >> 1) & 1u, BBoxRes{}};
                continue;
            }
            if (f.kind == EF_CAT_END) {
                st.l1_steps += 1ULL;
                cur_res = compose_tuples(f.t1, cur_res, st, era);
                zentry_insert(f.rope, (f.flags & 1u) != 0u, f.s, cur_res.pop, cur_res.s_out, cur_res.push, st, era);
                continue;
            }
            if (f.kind == EF_BINSPLIT) {
                uint64_t exp = f.exp;
                if (exp <= 1ULL) {
                    estk[sp++] = EvalFrame{EF_BBOX, f.rope, f.u2, f.s, 0ULL, f.flags & 1u, BBoxRes{}};
                } else {
                    uint64_t half = exp >> 1;
                    estk[sp++] = EvalFrame{EF_BINSPLIT_MID, f.rope, 0u, 0, exp - half, f.flags & 1u, BBoxRes{}};
                    estk[sp++] = EvalFrame{EF_ORB, f.rope, f.u2, f.s, half, f.flags & 1u, BBoxRes{}};
                }
                continue;
            }
            if (f.kind == EF_BINSPLIT_MID) {
                BBoxRes t1 = cur_res;
                st.l1_steps += 1ULL;
                uint32_t stk1 = bits.bit_cat_move(bits.retain(t1.push), bits.retain(t1.rem), st, era);
                estk[sp++] = EvalFrame{EF_COMPOSE, 0u, 0u, 0, 0ULL, 0u, t1};
                estk[sp++] = EvalFrame{EF_ORB, f.rope, stk1, t1.s_out, f.exp, f.flags & 1u, BBoxRes{}};
                continue;
            }
            if (f.kind == EF_ORB_AFTER1) {
                BBoxRes t1 = cur_res;
                uint32_t base = f.rope;
                bool rev = (f.flags & 1u) != 0u;
                uint64_t exp = f.exp;
                int32_t s_in = f.s;
                st.l1_steps += 1ULL;
                st.orb_jumps += 1ULL;

                if (t1.s_out == s_in) {
                    FlatLen p1_len = bits.length(t1.push);
                    FlatLen pop1_len = bits.length(t1.pop);
                    if (p1_len == pop1_len && bits.bit_eq_sync(t1.push, t1.pop, st)) {
                        era.push_bit(t1.push);
                        cur_res = BBoxRes{s_in, bits.retain(t1.pop), t1.pop, t1.rem};
                        continue;
                    }
                    if (pop1_len < p1_len && bits.bit_is_prefix_sync(t1.pop, t1.push, st)) {
                        uint32_t u = bits.bit_drop_move(t1.push, pop1_len, st, era);
                        uint32_t rep_u = bits.mk_repeat_move(u, FlatLen::from_u64(exp), st, era);
                        uint32_t tot_push = bits.bit_cat_move(bits.retain(t1.pop), rep_u, st, era);
                        cur_res = BBoxRes{s_in, tot_push, t1.pop, t1.rem};
                        continue;
                    }
                    if (p1_len < pop1_len && bits.bit_is_prefix_sync(t1.push, t1.pop, st)) {
                        uint32_t u = bits.bit_drop_move(bits.retain(t1.pop), p1_len, st, era);
                        FlatLen ul = bits.length(u);
                        if (bits.is_all_ones(u) && bits.is_all_ones(t1.rem)) {
                            uint32_t rep_u = bits.mk_repeat_move(u, FlatLen::from_u64(exp), st, era);
                            uint32_t tot_pop = bits.bit_cat_move(bits.retain(t1.push), rep_u, st, era);
                            era.push_bit(t1.pop);
                            era.push_bit(t1.rem);
                            cur_res = BBoxRes{s_in, t1.push, tot_pop, BIT_EMPTY};
                            continue;
                        }
                        FlatLen max_m = FlatLen::from_u64(exp - 1ULL);
                        FlatLen m = bits.count_prefix_repeats_sync(t1.rem, u, max_m, st, era);
                        if (!m.is_zero()) {
                            FlatLen t_jumped = FlatLen::one().add(m);
                            uint32_t rep_u = bits.mk_repeat_move(u, t_jumped, st, era);
                            uint32_t pop_t = bits.bit_cat_move(bits.retain(t1.push), rep_u, st, era);
                            uint32_t rem_t = bits.bit_drop_move(t1.rem, m.mul(ul), st, era);
                            era.push_bit(t1.pop);
                            FlatLen exp_len = FlatLen::from_u64(exp);
                            if (t_jumped == exp_len) {
                                cur_res = BBoxRes{s_in, t1.push, pop_t, rem_t};
                                continue;
                            }
                            uint32_t stk_next = bits.bit_cat_move(bits.retain(t1.push), bits.retain(rem_t), st, era);
                            BBoxRes t_jump_res{s_in, t1.push, pop_t, rem_t};
                            estk[sp++] = EvalFrame{EF_COMPOSE, 0u, 0u, 0, 0ULL, 0u, t_jump_res};
                            estk[sp++] = EvalFrame{EF_ORB, base, stk_next, s_in, exp - t_jumped.as_u64(), rev ? 1u : 0u, BBoxRes{}};
                            continue;
                        }
                        era.push_bit(u);
                    }
                }

                uint32_t stk1 = bits.bit_cat_move(bits.retain(t1.push), bits.retain(t1.rem), st, era);
                estk[sp++] = EvalFrame{EF_COMPOSE, 0u, 0u, 0, 0ULL, 0u, t1};
                if (exp == 2ULL) {
                    estk[sp++] = EvalFrame{EF_BBOX, base, stk1, t1.s_out, 0ULL, rev ? 1u : 0u, BBoxRes{}};
                } else if (exp <= 4ULL) {
                    estk[sp++] = EvalFrame{EF_ORB, base, stk1, t1.s_out, exp - 1ULL, rev ? 1u : 0u, BBoxRes{}};
                } else {
                    estk[sp++] = EvalFrame{EF_BINSPLIT, base, stk1, t1.s_out, exp - 1ULL, rev ? 1u : 0u, BBoxRes{}};
                }
                continue;
            }
            if (f.kind == EF_ORB) {
                uint32_t base = f.rope;
                bool rev = (f.flags & 1u) != 0u;
                uint64_t exp = f.exp;
                int32_t s = f.s;
                uint32_t stk = f.u2;
                while (true) {
                    st.l1_steps += 1ULL;
                    st.orb_jumps += 1ULL;
                    if (exp == 0ULL || base == ROPE_ID) {
                        cur_res = BBoxRes{s, BIT_EMPTY, BIT_EMPTY, stk};
                        break;
                    }
                    if (exp == 1ULL) {
                        estk[sp++] = EvalFrame{EF_BBOX, base, stk, s, 0ULL, rev ? 1u : 0u, BBoxRes{}};
                        break;
                    }
                    int32_t b_lo = lo(base);
                    int32_t b_ts = rev ? (ts(base) + sh(base)) : ts(base);
                    int32_t b_sh = rev ? -sh(base) : sh(base);
                    if (s < b_lo) {
                        cur_res = BBoxRes{s, BIT_EMPTY, BIT_EMPTY, stk};
                        break;
                    }
                    if (s >= b_ts) {
                        if (b_sh >= 0) {
                            int32_t s_out = static_cast<int32_t>(static_cast<int64_t>(s) + static_cast<int64_t>(exp) * static_cast<int64_t>(b_sh));
                            cur_res = BBoxRes{s_out, BIT_EMPTY, BIT_EMPTY, stk};
                            break;
                        }
                        uint64_t steps_in_zone = static_cast<uint64_t>((s - b_ts) / (-b_sh) + 1);
                        uint64_t t = (exp < steps_in_zone) ? exp : steps_in_zone;
                        s += static_cast<int32_t>(t) * b_sh;
                        if (t == exp) {
                            cur_res = BBoxRes{s, BIT_EMPTY, BIT_EMPTY, stk};
                            break;
                        }
                        exp -= t;
                        continue;
                    }
                    estk[sp++] = EvalFrame{EF_ORB_AFTER1, base, 0u, s, exp, rev ? 1u : 0u, BBoxRes{}};
                    estk[sp++] = EvalFrame{EF_BBOX, base, stk, s, 0ULL, rev ? 1u : 0u, BBoxRes{}};
                    break;
                }
                continue;
            }

            // EF_BBOX(rope, rev, s, stk)
            uint32_t rope = f.rope;
            bool rev = (f.flags & 1u) != 0u;
            int32_t s = f.s;
            uint32_t stk = f.u2;

            while (true) {
                st.l1_steps += 1ULL;
                st.bbox_steps += 1ULL;
                uint32_t k = kind(rope);
                if (k == ROPE_KIND_ID) {
                    cur_res = BBoxRes{s, BIT_EMPTY, BIT_EMPTY, stk};
                    break;
                }
                if (k == ROPE_KIND_REV) {
                    rope = left(rope);
                    rev = !rev;
                    continue;
                }
                int32_t r_lo = lo(rope);
                int32_t r_ts = rev ? (ts(rope) + sh(rope)) : ts(rope);
                int32_t r_sh = rev ? -sh(rope) : sh(rope);
                if (s < r_lo || s >= r_ts) {
                    st.bbox_skips += 1ULL;
                    int32_t s_out = (s < r_lo) ? s : (s + r_sh);
                    cur_res = BBoxRes{s_out, BIT_EMPTY, BIT_EMPTY, stk};
                    break;
                }
                if (k == ROPE_KIND_LIFT) {
                    int32_t dm = m_or_d(rope);
                    estk[sp++] = EvalFrame{EF_ADD_LIFT, 0u, 0u, dm, 0ULL, 0u, BBoxRes{}};
                    rope = left(rope);
                    s -= dm;
                    continue;
                }
                if (k == ROPE_KIND_BSHIFT) {
                    int32_t m = m_or_d(rope);
                    int32_t bk = bshift_k(rope);
                    bool eff_bwd = rev ? !towards_b(rope) : towards_b(rope);
                    int32_t r = s - m;
                    st.dpda_steps += 1ULL;
                    if (eff_bwd && r > 0) {
                        uint32_t zs = bits.mk_zeros(FlatLen::from_u64(static_cast<uint64_t>(bk - r)), st, era);
                        uint32_t push = bits.bit_cat_move(zs, BIT_ONE, st, era);
                        cur_res = BBoxRes{m, push, BIT_EMPTY, stk};
                        break;
                    }
                    if (eff_bwd) {
                        uint32_t push = bits.mk_zeros(FlatLen::from_u64(static_cast<uint64_t>(bk)), st, era);
                        cur_res = BBoxRes{m, push, BIT_EMPTY, stk};
                        break;
                    }
                    FlatLen lz = bits.lead_zeros(stk);
                    FlatLen bk_u = FlatLen::from_u64(static_cast<uint64_t>(bk));
                    if (lz >= bk_u) {
                        uint32_t pop = bits.mk_zeros(bk_u, st, era);
                        uint32_t rem = bits.bit_drop_move(stk, bk_u, st, era);
                        cur_res = BBoxRes{m, BIT_EMPTY, pop, rem};
                        break;
                    }
                    int32_t lz_i32 = static_cast<int32_t>(lz.as_u64());
                    FlatLen stk_len = bits.length(stk);
                    uint32_t zs = bits.mk_zeros(lz, st, era);
                    uint32_t pop = bits.bit_cat_move(zs, BIT_ONE, st, era);
                    uint32_t rem = BIT_EMPTY;
                    if (lz == stk_len) {
                        era.push_bit(stk);
                    } else {
                        rem = bits.bit_drop_move(stk, lz.add(FlatLen::one()), st, era);
                    }
                    cur_res = BBoxRes{m + bk - lz_i32, BIT_EMPTY, pop, rem};
                    break;
                }

                // Lock-free write-once interior shortcut on deep imbalanced Cat!
                if (k == ROPE_KIND_CAT && depth(rope) >= SHORTCUT_MIN_DEPTH) {
                    uint32_t sc = hd_atomic_load_u32(&ropes[rope].shortcut_idx);
                    if (sc == 0u) {
                        try_install_shortcut(rope, st, era);
                        sc = hd_atomic_load_u32(&ropes[rope].shortcut_idx);
                    }
                    if (sc >= 2u) {
                        hd_fence();
                        rope = sc - 2u;
                        continue;
                    }
                }

                // Lock-free ZEntry lookup via `CTL_ZMEMO`!
                {
                    int32_t zs_out = 0;
                    uint32_t zpush = BIT_EMPTY, zpop = BIT_EMPTY;
                    FlatLen zdrop = FlatLen::zero();
                    if (zentry_lookup(rope, rev, s, stk, zs_out, zpush, zpop, zdrop, st)) {
                        uint32_t rem = bits.bit_drop_move(stk, zdrop, st, era);
                        cur_res = BBoxRes{zs_out, zpush, zpop, rem};
                        break;
                    }
                }

                if (k == ROPE_KIND_POW) {
                    estk[sp++] = EvalFrame{EF_ZINSERT, rope, 0u, s, 0ULL, rev ? 1u : 0u, BBoxRes{}};
                    estk[sp++] = EvalFrame{EF_ORB, left(rope), stk, s, pow_exp(rope), rev ? 1u : 0u, BBoxRes{}};
                    break;
                }

                // ROPE_KIND_CAT
                uint32_t u1 = rev ? right(rope) : left(rope);
                uint32_t u2 = rev ? left(rope) : right(rope);
                uint32_t rflags = (rev ? 1u : 0u) | (rev ? 2u : 0u);
                estk[sp++] = EvalFrame{EF_CAT_MID, rope, u2, s, 0ULL, rflags, BBoxRes{}};
                rope = u1;
            }
        }
        return cur_res;
    }

    // =========================================================================
    // Top-Level Layer-1 Oracle Queries (Zero-Host-Roundtrip on GPU!)
    // =========================================================================

    __host__ __device__ void eval_point_sync(
        uint32_t rope, int32_t s, uint32_t b_in,
        int32_t& out_s, uint32_t& out_bit,
        L1Stats& st, FlatEraBuf& era, EvalFrame* estk
    ) const {
        uint32_t stk = bits.retain(b_in);
        BBoxRes r = eval_bbox_stackless(rope, false, s, stk, st, era, estk);
        uint32_t cat_b = BIT_EMPTY;
        if (r.rem == BIT_EMPTY) cat_b = r.push;
        else if (r.push == BIT_EMPTY) cat_b = r.rem;
        else cat_b = bits.bit_cat_move(r.push, r.rem, st, era);
        uint32_t stripped = bits.bit_strip_ones_move(cat_b, st, era);
        era.push_bit(r.pop);
        drain_era(era);
        out_s = r.s_out;
        out_bit = stripped;
    }

    __host__ __device__ IN4IN_NOINLINE void eval_base_mt(
        uint32_t rope, int32_t& out_s, uint32_t& out_bit,
        L1Stats& st, FlatEraBuf& era, EvalFrame* estk
    ) const {
        st.l1_steps += 1ULL;
        if (rope == ROPE_ID)       { out_s = 0; out_bit = BIT_EMPTY; return; }
        if (rope == ROPE_X0)       { out_s = 1; out_bit = BIT_EMPTY; return; }
        if (rope == ROPE_DEL0_FWD) { out_s = 0; out_bit = BIT_ZERO;  return; }

        L1RopeSlot& sl = ropes[rope];
        uint32_t cur = hd_atomic_load_u32(&sl.base_pt_idx);
        bool claimed = false;
        for (int tries = 0; tries < 2048; ++tries) {
            if (cur >= 2u) {
                hd_fence();
                st.base_pt_hits += 1ULL;
                const BasePtSlot& bp = base_pts[cur - 2u];
                out_s = bp.s_out;
                out_bit = bits.retain(bp.bit_idx);
                return;
            }
            if (cur == 0u) {
                uint32_t prev = hd_atomic_cas_u32(&sl.base_pt_idx, 0u, 1u);
                if (prev == 0u) { claimed = true; break; }
                cur = prev;
            } else {
                // Another thread is computing: compute redundantly only if spin bound reached
#ifdef __CUDA_ARCH__
                __nanosleep(32);
#endif
                cur = hd_atomic_load_u32(&sl.base_pt_idx);
            }
        }

        BBoxRes r = eval_bbox_stackless(rope, false, 0, BIT_EMPTY, st, era, estk);
        uint32_t cat_b = BIT_EMPTY;
        if (r.rem == BIT_EMPTY) cat_b = r.push;
        else if (r.push == BIT_EMPTY) cat_b = r.rem;
        else cat_b = bits.bit_cat_move(r.push, r.rem, st, era);
        uint32_t stripped = bits.bit_strip_ones_move(cat_b, st, era);
        era.push_bit(r.pop);

        FlatLen slen = bits.length(stripped);
        uint32_t bl = slen.bit_len();
        if (bl > st.max_bit_len_bits) st.max_bit_len_bits = bl;
        if (r.s_out > 0 && static_cast<uint32_t>(r.s_out) > st.max_slot) {
            st.max_slot = static_cast<uint32_t>(r.s_out);
        }

        if (claimed) {
            uint32_t b_cached = bits.retain(stripped);
            uint32_t bp_idx = alloc_base_pt(r.s_out, b_cached);
            if (bp_idx != 0u) {
                hd_fence();
                hd_atomic_store_u32(&sl.base_pt_idx, bp_idx + 2u);
            } else {
                era.push_bit(b_cached);
                hd_atomic_store_u32(&sl.base_pt_idx, 0u);
            }
        }
        out_s = r.s_out;
        out_bit = stripped;
    }

    // Consumes `w_ab` (+1 RC).
    __host__ __device__ IN4IN_NOINLINE bool eval_query_beta(
        uint32_t w_ab, L1Stats& st, FlatEraBuf& era, EvalFrame* estk
    ) const {
        st.l1_steps += 1ULL;
        if (w_ab == ROPE_ID || w_ab == ROPE_DEL0_FWD || lo(w_ab) > 0) {
            era.push_rope(w_ab);
            drain_era(era);
            return true;
        }
        if (w_ab == ROPE_X0) return false;
        if (ts(w_ab) == 0) {
            bool ans = (sh(w_ab) == 0);
            era.push_rope(w_ab);
            drain_era(era);
            return ans;
        }
        int32_t s_out = 0;
        uint32_t b_out = BIT_EMPTY;
        eval_base_mt(w_ab, s_out, b_out, st, era, estk);
        era.push_rope(w_ab);
        era.push_bit(b_out);
        drain_era(era);
        return (s_out == 0);
    }

    // Consumes `p_ja` and `p_b` (+1 RC each).
    __host__ __device__ IN4IN_NOINLINE bool eval_query_pair_post_stab(
        uint32_t p_ja, uint32_t p_b, L1Stats& st, FlatEraBuf& era, EvalFrame* estk
    ) const {
        int32_t sa = 0, sb = 0;
        uint32_t ba = BIT_EMPTY, bb = BIT_EMPTY;
        eval_base_mt(p_ja, sa, ba, st, era, estk);
        eval_base_mt(p_b, sb, bb, st, era, estk);
        era.push_rope(p_ja);
        era.push_rope(p_b);

        bool eq = false;
        if (sa == sb && bits.length(ba) == bits.length(bb)) {
            if (ba == bb) {
                eq = true;
            } else if (bits.h1(ba) == bits.h1(bb) && bits.h2(ba) == bits.h2(bb) &&
                       bits.head64(ba) == bits.head64(bb) &&
                       bits.lead_zeros(ba) == bits.lead_zeros(bb) &&
                       bits.trail_ones(ba) == bits.trail_ones(bb)) {
                FlatLen lim = bits.length(ba);
                eq = bits.transport_range_sync(ba, FlatLen::zero(), bb, FlatLen::zero(), lim, st);
            } else {
                st.transport_hash_rejects += 1ULL;
                eq = false;
            }
        }
        era.push_bit(ba);
        era.push_bit(bb);
        drain_era(era);
        return eq;
    }
};

} // namespace in4in
