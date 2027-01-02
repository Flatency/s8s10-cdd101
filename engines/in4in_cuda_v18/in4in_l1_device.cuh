// =============================================================================
// Candidate 101 (`s8s10-cdd101`) -- Sprint 47 Track 47F
// `in4in_l1_device.cuh`: Stackless Device + Host Layer-1 `Pure-F+` Engine (v0.4)
//
// Builds on v0.3 (`32J`) with Sprint 46 Track 46F proved-sound upgrades:
//   1. Zero-byte-growth `lead0` affine skip + `ROPE_FLAG_SH_CLAMPED` in 64B `L1RopeSlot`
//   2. Non-recursive `DyadEnd`/`DyadBound` O(1) Thompson-`F` image-interval bounds
//      (for `CoalescedO1` Beta-Free `[w]X` + O(1) `Pair` exits)
//   3. Stackless zero-allocation 64-bit register `Cut64` (`L1B`) exact + monotone
//      interval evaluator (ZERO recursion, ZERO dynamic device `malloc`, ZERO leaks!)
// =============================================================================
#pragma once

#include "in4in_bits_device.cuh"

namespace in4in {

static constexpr uint32_t ZMEMO_TOMBSTONE      = 0xFFFFFFFFu;
static constexpr uint32_t ZENTRY_MAX_KEY_CHAIN = 4096u;
static constexpr uint32_t EVAL_STACK_CAP       = 2048u;
static constexpr uint32_t CAT_OP_STACK_CAP     = 256u;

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
            uint32_t s1 = cta_atomic_load_u32(&sl.seq);
            if (s1 == 0u) return 0u;
            if ((s1 & 1u) != 0u) { ++spins; continue; }
            uint32_t r = sl.rope_idx;
            uint32_t k = sl.s_in_rev;
            uint32_t lb = sl.lz_bucket;
            uint32_t z = sl.zidx;
            cta_fence();
            uint32_t s2 = cta_atomic_load_u32(&sl.seq);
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
            uint32_t s1 = cta_atomic_load_u32(&sl.seq);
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
            uint32_t s = cta_atomic_load_u32(&sl.seq);
            if ((s & 1u) != 0u) continue;
            if (cta_atomic_cas_u32(&sl.seq, s, s + 1u) == s) {
                uint32_t old_r = sl.rope_idx;
                uint32_t old_k = sl.s_in_rev;
                uint32_t old_lb = sl.lz_bucket;
                if (old_r != 0u && old_r != ZMEMO_TOMBSTONE &&
                    !(old_r == rope_idx && old_k == wk && old_lb == lz_b)) {
                    cta_fence();
                    cta_atomic_store_u32(&sl.seq, s + 2u);
                    return false;
                }
                uint32_t old_z = (old_r == rope_idx && old_k == wk && old_lb == lz_b) ? sl.zidx : 0u;
                zentries[zidx].key_next_idx = old_z;
                sl.rope_idx = rope_idx;
                sl.s_in_rev = wk;
                sl.lz_bucket = lz_b;
                sl.zidx = zidx;
                cta_fence();
                cta_atomic_store_u32(&sl.seq, s + 2u);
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
            uint32_t s = cta_atomic_load_u32(&sl.seq);
            if (s == 0u) break;
            if ((s & 1u) != 0u) { ++spins; continue; }
            if (sl.rope_idx == rope_idx && sl.s_in_rev == wk && sl.lz_bucket == lz_b) {
                if (cta_atomic_cas_u32(&sl.seq, s, s + 1u) == s) {
                    if (sl.rope_idx == rope_idx && sl.s_in_rev == wk && sl.lz_bucket == lz_b) {
                        sl.rope_idx = ZMEMO_TOMBSTONE;
                        sl.zidx = 0u;
                    }
                    cta_fence();
                    cta_atomic_store_u32(&sl.seq, s + 2u);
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
// Breakthrough 3: Lock-Free 2-Way Seqlock `CtlCancelTable` (64B/slot, ABA-Free!)
// =============================================================================

static constexpr uint32_t CANCEL_RES_NONE   = 0u;
static constexpr uint32_t CANCEL_RES_ID     = 1u;
static constexpr uint32_t CANCEL_RES_BSHIFT = 2u;
static constexpr uint32_t CANCEL_RES_NODE   = 3u;

struct CancelMemoVal {
    uint32_t kind;
    uint32_t idx;
    int32_t  m_or_ld;
    int32_t  k;
    uint64_t uid;
    uint64_t rep;
    bool     flag;
    bool     from_right;
};

struct __align__(16) CancelSlot {
    uint32_t seq;
    uint32_t flags;   // bit0=ra, bit1=rb, bits2..3=rkind, bit4=rflag, bit5=from_right
    uint32_t rel_d;   // static_cast<uint32_t>(da - db)
    uint32_t res_a;   // rel_m (BShift) or idx (Node)
    uint32_t res_b;   // k (BShift) or rel_ld (Node)
    uint32_t pad0;
    uint64_t ua;
    uint64_t ub;
    uint64_t res_uid;
    uint64_t res_rep;
    uint64_t pad1;
};

static_assert(sizeof(CancelSlot) == 64, "CancelSlot must be 64B cache line");

struct CtlCancelView {
    CancelSlot* slots;
    uint32_t    mask;

    __host__ __device__ __forceinline__ uint32_t base_idx(
        uint64_t ua, bool ra, uint64_t ub, bool rb, int32_t rel_d
    ) const {
        uint64_t rb_bits = (ra ? 1ULL : 0ULL) | (rb ? 2ULL : 0ULL);
        uint64_t h = mix64(
            (ua * 0x9e3779b97f4a7c15ULL) ^
            (ub * 0xbf58476d1ce4e5b9ULL) ^
            (static_cast<uint64_t>(static_cast<uint32_t>(rel_d)) * 0x94d049bb133111ebULL) ^
            (rb_bits << 60)
        );
        return static_cast<uint32_t>(h) & mask;
    }

    __host__ __device__ __forceinline__ bool get(
        uint64_t ua, bool ra, int32_t da,
        uint64_t ub, bool rb, int32_t db,
        CancelMemoVal& out
    ) const {
        if (slots == nullptr || ua == 0ULL || ub == 0ULL) return false;
        int32_t rel_d = static_cast<int32_t>(static_cast<uint32_t>(da) - static_cast<uint32_t>(db));
        int32_t base_d = (da < db) ? da : db;
        uint32_t want_dir = (ra ? 1u : 0u) | (rb ? 2u : 0u);
        uint32_t base = base_idx(ua, ra, ub, rb, rel_d);
        for (uint32_t way = 0u; way < 2u; ++way) {
            const CancelSlot& s = slots[(base + way) & mask];
            uint32_t s1 = cta_atomic_load_u32(&s.seq);
            if (s1 == 0u || (s1 & 1u) != 0u) continue;
            uint64_t sua = s.ua;
            uint64_t sub = s.ub;
            uint32_t fl  = s.flags;
            int32_t  srd = static_cast<int32_t>(s.rel_d);
            if (sua != ua || sub != ub || (fl & 3u) != want_dir || srd != rel_d) continue;
            uint32_t rkind = (fl >> 2) & 3u;
            bool rflag = ((fl >> 4) & 1u) != 0u;
            bool from_r = ((fl >> 5) & 1u) != 0u;
            uint32_t ra_v = s.res_a;
            uint32_t rb_v = s.res_b;
            uint64_t ruid = s.res_uid;
            uint64_t rrep = s.res_rep;
            cta_fence();
            uint32_t s2 = cta_atomic_load_u32(&s.seq);
            if (s1 != s2) continue;
            if (rkind == CANCEL_RES_ID) {
                out = CancelMemoVal{CANCEL_RES_ID, 0u, 0, 0, 0ULL, 0ULL, false, false};
                return true;
            }
            if (rkind == CANCEL_RES_BSHIFT) {
                int64_t m64 = static_cast<int64_t>(static_cast<int32_t>(ra_v)) + static_cast<int64_t>(base_d);
                if (m64 < 0LL || m64 > static_cast<int64_t>(INF_I32)) return false;
                out = CancelMemoVal{CANCEL_RES_BSHIFT, 0u, static_cast<int32_t>(m64),
                                    static_cast<int32_t>(rb_v), 0ULL, 0ULL, rflag, from_r};
                return true;
            }
            if (rkind == CANCEL_RES_NODE) {
                int64_t ld64 = static_cast<int64_t>(static_cast<int32_t>(rb_v)) + static_cast<int64_t>(base_d);
                if (ld64 < 0LL || ld64 > static_cast<int64_t>(INF_I32)) return false;
                out = CancelMemoVal{CANCEL_RES_NODE, ra_v, static_cast<int32_t>(ld64),
                                    0, ruid, rrep, rflag, from_r};
                return true;
            }
        }
        return false;
    }

    __host__ __device__ __forceinline__ bool contains_id(
        uint64_t ua, bool ra, int32_t da, uint64_t ub, bool rb, int32_t db
    ) const {
        CancelMemoVal v{};
        return get(ua, ra, da, ub, rb, db, v) && v.kind == CANCEL_RES_ID;
    }

    __host__ __device__ void insert_one(
        uint64_t ua, bool ra, int32_t da,
        uint64_t ub, bool rb, int32_t db,
        const CancelMemoVal& val
    ) const {
        if (slots == nullptr || ua == 0ULL || ub == 0ULL) return;
        int32_t rel_d = static_cast<int32_t>(static_cast<uint32_t>(da) - static_cast<uint32_t>(db));
        int32_t base_d = (da < db) ? da : db;
        uint32_t rkind = val.kind;
        bool rflag = val.flag;
        bool from_r = val.from_right;
        uint32_t res_a = 0u, res_b = 0u;
        uint64_t res_uid = 0ULL, res_rep = 0ULL;

        if (rkind == CANCEL_RES_ID) {
            rflag = false; from_r = false;
        } else if (rkind == CANCEL_RES_BSHIFT) {
            int64_t rel_m = static_cast<int64_t>(val.m_or_ld) - static_cast<int64_t>(base_d);
            if (rel_m < 0LL || rel_m > static_cast<int64_t>(INF_I32)) return;
            res_a = static_cast<uint32_t>(static_cast<int32_t>(rel_m));
            res_b = static_cast<uint32_t>(val.k);
        } else if (rkind == CANCEL_RES_NODE) {
            int64_t rel_ld = static_cast<int64_t>(val.m_or_ld) - static_cast<int64_t>(base_d);
            if (rel_ld < 0LL || rel_ld > static_cast<int64_t>(INF_I32)) return;
            res_a = val.idx;
            res_b = static_cast<uint32_t>(static_cast<int32_t>(rel_ld));
            res_uid = val.uid;
            res_rep = val.rep;
        } else {
            return;
        }

        uint32_t fl = (ra ? 1u : 0u) | (rb ? 2u : 0u) | (rkind << 2) |
                      (rflag ? (1u << 4) : 0u) | (from_r ? (1u << 5) : 0u);
        uint32_t base = base_idx(ua, ra, ub, rb, rel_d);
        uint32_t way = 0u;
        if (cta_atomic_load_u32(&slots[base].seq) != 0u) {
            if (cta_atomic_load_u32(&slots[(base + 1u) & mask].seq) == 0u) {
                way = 1u;
            } else {
                way = static_cast<uint32_t>((ua ^ ub ^ static_cast<uint64_t>(fl)) & 1ULL);
            }
        }
        CancelSlot& sl = slots[(base + way) & mask];
        uint32_t cur = cta_atomic_load_u32(&sl.seq);
        if ((cur & 1u) != 0u) return;
        if (cta_atomic_cas_u32(&sl.seq, cur, cur + 1u) == cur) {
            sl.ua = ua;
            sl.ub = ub;
            sl.flags = fl;
            sl.rel_d = static_cast<uint32_t>(rel_d);
            sl.res_a = res_a;
            sl.res_b = res_b;
            sl.res_uid = res_uid;
            sl.res_rep = res_rep;
            cta_fence();
            cta_atomic_store_u32(&sl.seq, cur + 2u);
        }
    }

    __host__ __device__ void insert_pair(
        uint64_t ua, bool ra, int32_t da,
        uint64_t ub, bool rb, int32_t db,
        const CancelMemoVal& val
    ) const {
        insert_one(ua, ra, da, ub, rb, db, val);
        CancelMemoVal inv = val;
        if (inv.kind != CANCEL_RES_ID) {
            inv.flag = !inv.flag;
            inv.from_right = !inv.from_right;
        }
        insert_one(ub, !rb, db, ua, !ra, da, inv);
        if (val.kind == CANCEL_RES_ID) {
            insert_one(ub, rb, db, ua, ra, da, val);
            insert_one(ua, !ra, da, ub, !rb, db, val);
        }
    }
};

// =============================================================================
// Breakthrough 2: Lock-Free 2-Way Seqlock `CtlOrbitTable` (64B/slot, ABA-Free!)
// =============================================================================

struct __align__(16) OrbitSlot {
    uint32_t seq;
    uint32_t s_in_rev;
    int32_t  s_out;
    uint32_t push_idx;
    uint32_t pop_idx;
    uint32_t rem_idx;
    uint64_t rope_uid;
    uint64_t stk_uid;
    uint64_t push_uid;
    uint64_t pop_uid;
    uint64_t rem_uid;
};

static_assert(sizeof(OrbitSlot) == 64, "OrbitSlot must be 64B cache line");

struct CtlOrbitView {
    OrbitSlot* slots;
    uint32_t   mask;

    __host__ __device__ __forceinline__ uint32_t base_idx(
        uint64_t rope_uid, uint32_t want_key, uint64_t stk_uid
    ) const {
        uint64_t h = mix64(
            (rope_uid * 0x9e3779b97f4a7c15ULL) ^
            (stk_uid  * 0xbf58476d1ce4e5b9ULL) ^
            (static_cast<uint64_t>(want_key) * 0x94d049bb133111ebULL)
        );
        return static_cast<uint32_t>(h) & mask;
    }

    __host__ __device__ __forceinline__ bool get(
        uint64_t rope_uid, bool rev, int32_t s, uint64_t stk_uid,
        int32_t& out_s,
        uint32_t& pu_i, uint64_t& pu_u,
        uint32_t& po_i, uint64_t& po_u,
        uint32_t& rm_i, uint64_t& rm_u
    ) const {
        if (slots == nullptr || rope_uid == 0ULL) return false;
        uint32_t want_key = static_cast<uint32_t>((s << 1) | (rev ? 1 : 0));
        uint32_t base = base_idx(rope_uid, want_key, stk_uid);
        for (uint32_t way = 0u; way < 2u; ++way) {
            const OrbitSlot& sl = slots[(base + way) & mask];
            uint32_t s1 = cta_atomic_load_u32(&sl.seq);
            if (s1 == 0u || (s1 & 1u) != 0u) continue;
            if (sl.rope_uid != rope_uid || sl.s_in_rev != want_key || sl.stk_uid != stk_uid) continue;
            int32_t  so = sl.s_out;
            uint32_t pui = sl.push_idx, poi = sl.pop_idx, rmi = sl.rem_idx;
            uint64_t puu = sl.push_uid, pou = sl.pop_uid, rmu = sl.rem_uid;
            cta_fence();
            uint32_t s2 = cta_atomic_load_u32(&sl.seq);
            if (s1 == s2) {
                out_s = so;
                pu_i = pui; pu_u = puu;
                po_i = poi; po_u = pou;
                rm_i = rmi; rm_u = rmu;
                return true;
            }
        }
        return false;
    }

    __host__ __device__ __forceinline__ void insert(
        uint64_t rope_uid, bool rev, int32_t s, uint64_t stk_uid,
        int32_t s_out,
        uint32_t pu_i, uint64_t pu_u,
        uint32_t po_i, uint64_t po_u,
        uint32_t rm_i, uint64_t rm_u
    ) const {
        if (slots == nullptr || rope_uid == 0ULL) return;
        uint32_t want_key = static_cast<uint32_t>((s << 1) | (rev ? 1 : 0));
        uint32_t base = base_idx(rope_uid, want_key, stk_uid);
        uint32_t way = 0u;
        if (cta_atomic_load_u32(&slots[base].seq) != 0u) {
            if (cta_atomic_load_u32(&slots[(base + 1u) & mask].seq) == 0u) {
                way = 1u;
            } else {
                way = static_cast<uint32_t>((rope_uid ^ stk_uid ^ static_cast<uint64_t>(want_key)) & 1ULL);
            }
        }
        OrbitSlot& sl = slots[(base + way) & mask];
        uint32_t cur = cta_atomic_load_u32(&sl.seq);
        if ((cur & 1u) != 0u) return;
        if (cta_atomic_cas_u32(&sl.seq, cur, cur + 1u) == cur) {
            sl.rope_uid = rope_uid;
            sl.s_in_rev = want_key;
            sl.stk_uid  = stk_uid;
            sl.s_out    = s_out;
            sl.push_idx = pu_i;
            sl.pop_idx  = po_i;
            sl.rem_idx  = rm_i;
            sl.push_uid = pu_u;
            sl.pop_uid  = po_u;
            sl.rem_uid  = rm_u;
            cta_fence();
            cta_atomic_store_u32(&sl.seq, cur + 2u);
        }
    }
};

// =============================================================================
// Slab Control Blocks, Mode Control & Stackless Evaluation / LCP Frames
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

struct L1ModeCtrl {
    uint64_t next_rope_uid;
    uint32_t lcp_mode;        // LCP_MODE_OFF / LAZY / ALWAYS
    uint32_t deep_lcp_active; // 0 or 1
    uint32_t exp_bit_regime;  // 0 or 1
    uint32_t pad0;
};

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
    uint32_t rope;    // rope or base
    uint32_t u2;      // stk, u2, or chain_len (for EF_CAT_END / EF_ZINSERT)
    int32_t  s;       // s or dm
    uint64_t exp;     // pow exp, or stk_uid (for EF_CAT_END / EF_ZINSERT)
    uint32_t flags;   // bit0: rev, bit1: r2, bit2: has_orbit_key
    BBoxRes  t1;
};

// Stackless `mk_cat` + `mk_pow` opcodes (ZERO mutual recursion!)
enum CatOpKind : uint32_t {
    COP_CAT        = 0u,
    COP_RAW        = 1u,
    COP_LIFT       = 2u,
    COP_REV        = 3u,
    COP_PUSH_VAL   = 4u,
    COP_POW        = 5u,
    COP_AVL_JOIN_R = 6u,
    COP_AVL_JOIN_L = 7u
};

struct CatOp {
    uint32_t kind;
    int32_t  arg;   // depth for COP_CAT, d for COP_LIFT, rope idx for COP_PUSH_VAL
    uint64_t arg64; // exp for COP_POW
};

// Fixed-width stackless LCP item & preallocated per-lane scratch (ZERO malloc!)
struct LcpItem {
    uint32_t is_bshift; // 0 = Node, 1 = BShift
    uint32_t idx;       // Node: rope idx; BShift: tb (0/1)
    int32_t  d_or_m;    // Node: lift_d;   BShift: m
    int32_t  k_or_rev;  // Node: rev(0/1); BShift: k
    uint64_t rep;       // Node: rep;      BShift: 0
};

struct FoldFrame {
    uint32_t lo;
    uint32_t hi;
    uint32_t phase; // 0 = split, 1 = combine
};

struct LcpScratchBuf {
    LcpItem   ls[LCP_SCRATCH_CAP];
    LcpItem   rs[LCP_SCRATCH_CAP];
    LcpItem   out_l[LCP_SCRATCH_CAP];
    LcpItem   out_r[LCP_SCRATCH_CAP];
    LcpItem   conj_u[LCP_SCRATCH_CAP];
    FoldFrame fold_stk[256];
    uint32_t  fold_vals[256];
    uint32_t  in_use;
};

struct O1Task {
    uint32_t kind;  // 0 = APPLY, 1 = ADD_LIFT
    uint32_t rope;
    int32_t  arg;   // rev (0/1) for APPLY, dm for ADD_LIFT
};

// =============================================================================
// v0.4 `DyadEnd` / `DyadBound` (Track 35I O(1) Exact Sound Image Bounds)
// =============================================================================

static constexpr uint32_t DYAD_ZERO    = 0u;
static constexpr uint32_t DYAD_SUBUNIT = 1u; // 2^{-val}, val >= 1
static constexpr uint32_t DYAD_INT     = 2u; // integer val >= 1
static constexpr uint32_t DYAD_POSINF  = 3u;

struct DyadEnd {
    uint32_t kind;
    int64_t  val; // SubUnit: q >= 1; Int: n >= 1

    __host__ __device__ __forceinline__ static DyadEnd zero() { return DyadEnd{DYAD_ZERO, 0LL}; }
    __host__ __device__ __forceinline__ static DyadEnd sub_unit(uint32_t q) { return DyadEnd{DYAD_SUBUNIT, static_cast<int64_t>(q)}; }
    __host__ __device__ __forceinline__ static DyadEnd from_int(int64_t n) { return DyadEnd{DYAD_INT, n}; }
    __host__ __device__ __forceinline__ static DyadEnd pos_inf() { return DyadEnd{DYAD_POSINF, 0LL}; }

    __host__ __device__ __forceinline__ int cmp(const DyadEnd& o) const {
        if (kind == DYAD_ZERO && o.kind == DYAD_ZERO) return 0;
        if (kind == DYAD_ZERO) return -1;
        if (o.kind == DYAD_ZERO) return 1;
        if (kind == DYAD_POSINF && o.kind == DYAD_POSINF) return 0;
        if (kind == DYAD_POSINF) return 1;
        if (o.kind == DYAD_POSINF) return -1;
        if (kind == DYAD_SUBUNIT && o.kind == DYAD_SUBUNIT) {
            if (val == o.val) return 0;
            return (o.val < val) ? -1 : 1; // larger q => smaller 2^{-q}
        }
        if (kind == DYAD_SUBUNIT) return -1;
        if (o.kind == DYAD_SUBUNIT) return 1;
        if (val == o.val) return 0;
        return (val < o.val) ? -1 : 1;
    }

    __host__ __device__ __forceinline__ bool operator==(const DyadEnd& o) const { return cmp(o) == 0; }
    __host__ __device__ __forceinline__ bool operator!=(const DyadEnd& o) const { return cmp(o) != 0; }
    __host__ __device__ __forceinline__ bool operator<(const DyadEnd& o) const { return cmp(o) < 0; }
    __host__ __device__ __forceinline__ bool operator<=(const DyadEnd& o) const { return cmp(o) <= 0; }
    __host__ __device__ __forceinline__ bool operator>(const DyadEnd& o) const { return cmp(o) > 0; }
    __host__ __device__ __forceinline__ bool operator>=(const DyadEnd& o) const { return cmp(o) >= 0; }
};

struct DyadBound {
    DyadEnd lo;
    bool    lo_open;
    DyadEnd hi;
    bool    hi_open;

    __host__ __device__ __forceinline__ static DyadBound point(DyadEnd e) {
        return DyadBound{e, false, e, false};
    }
    __host__ __device__ __forceinline__ static DyadBound all_pos() {
        return DyadBound{DyadEnd::zero(), true, DyadEnd::pos_inf(), true};
    }
    __host__ __device__ __forceinline__ bool is_exact() const {
        return !lo_open && !hi_open && (lo == hi);
    }
    // Returns: 1 => <= 1 (beta true), 0 => > 1 (beta false), -1 => unknown
    __host__ __device__ __forceinline__ int beta_decision() const {
        DyadEnd one = DyadEnd::from_int(1LL);
        if (hi <= one) return 1;
        if (lo > one || (lo == one && lo_open)) return 0;
        return -1;
    }
    // Returns: -1 (Less), 0 (Equal), +1 (Greater), 2 (Unknown)
    __host__ __device__ __forceinline__ int cmp_disjoint(const DyadBound& o) const {
        if (hi < o.lo || (hi == o.lo && (hi_open || o.lo_open))) return -1;
        if (o.hi < lo || (o.hi == lo && (o.hi_open || lo_open))) return 1;
        if (is_exact() && o.is_exact()) return lo.cmp(o.lo);
        return 2;
    }
    __host__ __device__ __forceinline__ int cmp_one() const {
        return cmp_disjoint(DyadBound::point(DyadEnd::from_int(1LL)));
    }
    __host__ __device__ __forceinline__ DyadBound intersect(const DyadBound& o) const {
        int lc = lo.cmp(o.lo);
        DyadEnd nlo = (lc > 0) ? lo : ((lc < 0) ? o.lo : lo);
        bool nlo_o = (lc > 0) ? lo_open : ((lc < 0) ? o.lo_open : (lo_open || o.lo_open));
        int hc = hi.cmp(o.hi);
        DyadEnd nhi = (hc < 0) ? hi : ((hc > 0) ? o.hi : hi);
        bool nhi_o = (hc < 0) ? hi_open : ((hc > 0) ? o.hi_open : (hi_open || o.hi_open));
        if (nlo > nhi || (nlo == nhi && (nlo_o || nhi_o))) return *this;
        return DyadBound{nlo, nlo_o, nhi, nhi_o};
    }
};

// =============================================================================
// v0.4 `Cut64` (`L1B`): Zero-Allocation 64-Bit Register Exact + Interval Cut
// =============================================================================

struct Cut64 {
    int32_t  lo_s;
    uint64_t lo_b;
    int32_t  hi_s;
    uint64_t hi_b;

    __host__ __device__ __forceinline__ static Cut64 one() {
        return Cut64{1, 0ULL, 0, ~0ULL};
    }
    __host__ __device__ __forceinline__ static Cut64 exact_int(int32_t n) {
        return Cut64{n, 0ULL, n - 1, ~0ULL};
    }
    __host__ __device__ __forceinline__ bool operator==(const Cut64& o) const {
        return lo_s == o.lo_s && lo_b == o.lo_b && hi_s == o.hi_s && hi_b == o.hi_b;
    }
    __host__ __device__ __forceinline__ void hi_next(int32_t& ns, uint64_t& nb) const {
        if (hi_b == ~0ULL) {
            ns = saturating_add_i32(hi_s, 1);
            nb = 0ULL;
        } else {
            ns = hi_s;
            nb = hi_b + 1ULL;
        }
    }
    __host__ __device__ __forceinline__ static int cmp_pair(int32_t s1, uint64_t b1, int32_t s2, uint64_t b2) {
        if (s1 != s2) return (s1 < s2) ? -1 : 1;
        if (b1 != b2) return (b1 < b2) ? -1 : 1;
        return 0;
    }
    // Returns: -1 (Less), 0 (Equal), +1 (Greater), 2 (Unknown / overlapping)
    __host__ __device__ __forceinline__ int cmp_disjoint(const Cut64& o) const {
        int32_t has = 0, hbs = 0;
        uint64_t hab = 0ULL, hbb = 0ULL;
        hi_next(has, hab);
        o.hi_next(hbs, hbb);
        bool a_ex = (lo_s == has && lo_b == hab);
        bool b_ex = (o.lo_s == hbs && o.lo_b == hbb);
        if (a_ex && b_ex) return cmp_pair(lo_s, lo_b, o.lo_s, o.lo_b);
        if (cmp_pair(lo_s, lo_b, hbs, hbb) > 0) return 1;
        if (cmp_pair(o.lo_s, o.lo_b, has, hab) > 0) return -1;
        return 2;
    }
    __host__ __device__ __forceinline__ int cmp_one() const {
        return cmp_disjoint(Cut64::one());
    }
    __host__ __device__ __forceinline__ bool shift_slots(int32_t delta, Cut64& out) const {
        int32_t nls = 0, nhs = 0;
        if (!checked_add_i32(lo_s, delta, nls) || !checked_add_i32(hi_s, delta, nhs)) return false;
        if (nls < 0 || nhs < 0) return false;
        out = Cut64{nls, lo_b, nhs, hi_b};
        return true;
    }
    __host__ __device__ __forceinline__ static bool apply_bshift_lo(
        int32_t s, uint64_t b, int32_t m, int32_t k, bool tb, int32_t& os, uint64_t& ob
    ) {
        if (s < m || k <= 0) { os = s; ob = b; return true; }
        if (!tb) {
            if (s > m) {
                if (!checked_add_i32(s, k, os)) return false;
                ob = b;
                return true;
            }
            if (b == 0ULL) { os = m; ob = 0ULL; return true; }
            int32_t lz = static_cast<int32_t>(clz64_portable(b)); // 0..63
            if (k <= lz) {
                os = m;
                ob = b << static_cast<uint32_t>(k);
                return true;
            }
            if (!checked_add_i32(m, k - lz, os)) return false;
            ob = (lz == 63) ? 0ULL : (b << static_cast<uint32_t>(lz + 1));
            return true;
        } else {
            int32_t mk = 0;
            if (!checked_add_i32(m, k, mk)) return false;
            if (s > mk) { os = s - k; ob = b; return true; }
            if (s == m) {
                os = m;
                ob = (k >= 64) ? 0ULL : (b >> static_cast<uint32_t>(k));
                return true;
            }
            uint64_t v = (1ULL << 63) | (b >> 1);
            uint32_t r = static_cast<uint32_t>(mk - s);
            os = m;
            ob = (r >= 64u) ? 0ULL : (v >> r);
            return true;
        }
    }
    __host__ __device__ __forceinline__ static bool apply_bshift_hi(
        int32_t s, uint64_t b, int32_t m, int32_t k, bool tb, int32_t& os, uint64_t& ob
    ) {
        if (s < m || k <= 0) { os = s; ob = b; return true; }
        if (!tb) {
            if (s > m) {
                if (!checked_add_i32(s, k, os)) return false;
                ob = b;
                return true;
            }
            if (b == 0ULL) {
                if (k < 64) {
                    os = m;
                    ob = (1ULL << static_cast<uint32_t>(k)) - 1ULL;
                    return true;
                }
                if (!checked_add_i32(m, k - 64, os)) return false;
                ob = ~0ULL;
                return true;
            }
            int32_t lz = static_cast<int32_t>(clz64_portable(b)); // 0..63
            if (k <= lz) {
                uint32_t sh = static_cast<uint32_t>(k);
                os = m;
                ob = (b << sh) | ((1ULL << sh) - 1ULL);
                return true;
            }
            uint32_t sh = static_cast<uint32_t>(lz);
            uint64_t v = (sh == 0u) ? b : ((b << sh) | ((1ULL << sh) - 1ULL));
            if (!checked_add_i32(m, k - lz, os)) return false;
            ob = (v << 1) | 1ULL;
            return true;
        } else {
            int32_t mk = 0;
            if (!checked_add_i32(m, k, mk)) return false;
            if (s > mk) { os = s - k; ob = b; return true; }
            if (s == m) {
                os = m;
                ob = (k >= 64) ? 0ULL : (b >> static_cast<uint32_t>(k));
                return true;
            }
            uint64_t v = (1ULL << 63) | (b >> 1);
            uint32_t r = static_cast<uint32_t>(mk - s);
            os = m;
            ob = (r >= 64u) ? 0ULL : (v >> r);
            return true;
        }
    }
    __host__ __device__ __forceinline__ bool apply_bshift(int32_t m, int32_t k, bool tb, Cut64& out) const {
        int32_t nls = 0, nhs = 0;
        uint64_t nlb = 0ULL, nhb = 0ULL;
        if (!apply_bshift_lo(lo_s, lo_b, m, k, tb, nls, nlb)) return false;
        if (!apply_bshift_hi(hi_s, hi_b, m, k, tb, nhs, nhb)) return false;
        out = Cut64{nls, nlb, nhs, nhb};
        return true;
    }
};

enum Cut64OpKind : uint32_t {
    C64_EVAL         = 0u,
    C64_SHIFT_SLOTS  = 1u,
    C64_STRADDLE_END = 2u,
    C64_POW_REM      = 3u
};

struct Cut64Task {
    uint32_t kind;
    uint32_t rope;
    int32_t  arg;
    int32_t  save_lo_s;
    uint64_t save_lo_b;
};

// Per-worker preallocated VRAM/RAM scratch arena (ZERO dynamic malloc!)
struct L1WorkerScratch {
    Range64Frame  r64_stk[4096];
    LeadRunFrame  lrun_stk[4096];
    SubHashFrame  sh_stk[4096];
    VerifyFrame   ver_stk[4096];
    WinEqFrame    win_stk[4096];
    uint32_t      sib_stk[4096];
    EvalFrame     eval_stk[EVAL_STACK_CAP];
    CatOp         cat_ops[CAT_OP_STACK_CAP];
    uint32_t      cat_vals[CAT_OP_STACK_CAP];
    LcpScratchBuf lcp;
    EraItem       era_ring[ERA_RING_CAP];
};

// =============================================================================
// Full Unified Layer-1 Store View (Runs Identically on RTX 4080 GPU & CPU!)
// =============================================================================

template <bool SL = false>
struct L1StoreViewT {
    L1RopeSlot*      ropes;
    uint64_t*        rope_uids;
    SimpleSlabCtrl*  rope_ctrl;
    L1ModeCtrl*      mode_ctrl;
    uint64_t*        rope_memo;
    uint32_t         rope_memo_mask;
    CtlZMemoView     zmemo;
    CtlCancelView    cancel_memo;
    CtlOrbitView     orbit_memo;
    BasePtSlot*      base_pts;
    SimpleSlabCtrl*  bp_ctrl;
    ZEntrySlot*      zentries;
    SimpleSlabCtrl*  ze_ctrl;
    BitSlabViewT<SL> bits;
    LcpScratchBuf*   lcp_scratch;

    template <bool NewSL>
    __host__ __device__ __forceinline__ L1StoreViewT<NewSL> to_mode() const {
        return L1StoreViewT<NewSL>{
            ropes, rope_uids, rope_ctrl, mode_ctrl, rope_memo, rope_memo_mask,
            zmemo, cancel_memo, orbit_memo, base_pts, bp_ctrl, zentries, ze_ctrl,
            bits.template to_mode<NewSL>(), lcp_scratch
        };
    }

    __host__ __device__ __forceinline__ static uint64_t hash_bshift(int32_t m, int32_t k, bool tb) {
        return mix64(
            0xB5010000ULL ^
            static_cast<uint64_t>(static_cast<uint32_t>(m)) ^
            (static_cast<uint64_t>(static_cast<uint32_t>(k)) << 24) ^
            (tb ? 1ULL : 0ULL)
        );
    }
    __host__ __device__ __forceinline__ static uint64_t hash_lift(uint32_t inner, int32_t d) {
        return mix64(
            0x11F70000ULL ^
            (static_cast<uint64_t>(inner) * 0x9e3779b97f4a7c15ULL) ^
            static_cast<uint64_t>(static_cast<uint32_t>(d))
        );
    }
    __host__ __device__ __forceinline__ static uint64_t hash_rev(uint32_t inner) {
        return mix64(0x2E000000ULL ^ (static_cast<uint64_t>(inner) * 0x55aa55aa55aa55aaULL));
    }
    __host__ __device__ __forceinline__ static uint64_t hash_cat(uint32_t a, uint32_t b) {
        return mix64(
            0xCA700000ULL ^
            (static_cast<uint64_t>(a) * 0x9e3779b97f4a7c15ULL) ^
            static_cast<uint64_t>(b)
        );
    }
    __host__ __device__ __forceinline__ static uint64_t hash_pow(uint32_t base, uint64_t exp) {
        return mix64(
            0x90000000ULL ^
            (static_cast<uint64_t>(base) * 0x9e3779b97f4a7c15ULL) ^
            exp
        );
    }

    __host__ __device__ __forceinline__ static void init_constants(L1RopeSlot* ropes, uint64_t* rope_uids) {
        ropes[ROPE_ID] = L1RopeSlot{};
        ropes[ROPE_ID].lo = INF_I32;
        ropes[ROPE_ID].rc = 0x3FFFFFFFu;
        ropes[ROPE_ID].memo_bucket = MEMO_UNINTERNED;
        rope_uids[ROPE_ID] = 0ULL;

        ropes[ROPE_X0] = L1RopeSlot{};
        ropes[ROPE_X0].kind_depth = ROPE_KIND_BSHIFT | ROPE_FLAG_HAS_POS | (1u << 8);
        ropes[ROPE_X0].m_or_d = 0;
        ropes[ROPE_X0].k_or_exp_lo = 1u;
        ropes[ROPE_X0].exp_hi_or_unf = 1u;
        ropes[ROPE_X0].lo = 0;
        ropes[ROPE_X0].ts = 1;
        ropes[ROPE_X0].sh = 1;
        ropes[ROPE_X0].rc = 0x3FFFFFFFu;
        ropes[ROPE_X0].memo_bucket = MEMO_UNINTERNED;
        ropes[ROPE_X0].hash = hash_bshift(0, 1, false);
        rope_uids[ROPE_X0] = 1ULL;

        ropes[ROPE_DEL0_FWD] = L1RopeSlot{};
        ropes[ROPE_DEL0_FWD].kind_depth = ROPE_KIND_BSHIFT | ROPE_FLAG_TOWARDS_B | ROPE_FLAG_HAS_NEG | (1u << 8);
        ropes[ROPE_DEL0_FWD].m_or_d = 0;
        ropes[ROPE_DEL0_FWD].k_or_exp_lo = 1u;
        ropes[ROPE_DEL0_FWD].exp_hi_or_unf = 1u;
        ropes[ROPE_DEL0_FWD].lo = 0;
        ropes[ROPE_DEL0_FWD].ts = 2;
        ropes[ROPE_DEL0_FWD].sh = -1;
        ropes[ROPE_DEL0_FWD].rc = 0x3FFFFFFFu;
        ropes[ROPE_DEL0_FWD].memo_bucket = MEMO_UNINTERNED;
        ropes[ROPE_DEL0_FWD].hash = hash_bshift(0, 1, true);
        rope_uids[ROPE_DEL0_FWD] = 2ULL;
    }

    __host__ __device__ __forceinline__ uint32_t kind(uint32_t r) const { return (r == ROPE_ID) ? ROPE_KIND_ID : (cta_ld_ca_u32(&ropes[r].kind_depth) & 0xFu); }
    __host__ __device__ __forceinline__ bool towards_b(uint32_t r) const { return (cta_ld_ca_u32(&ropes[r].kind_depth) & ROPE_FLAG_TOWARDS_B) != 0u; }
    __host__ __device__ __forceinline__ uint32_t pol_bits(uint32_t r) const { return (r == ROPE_ID) ? 0u : (cta_ld_ca_u32(&ropes[r].kind_depth) & ROPE_POL_MASK); }
    __host__ __device__ __forceinline__ static uint32_t flip_pol_bits(uint32_t pol) {
        return ((pol & ROPE_FLAG_HAS_POS) << 1) | ((pol & ROPE_FLAG_HAS_NEG) >> 1);
    }
    __host__ __device__ __forceinline__ uint32_t depth(uint32_t r) const { return (r == ROPE_ID) ? 0u : ((cta_ld_ca_u32(&ropes[r].kind_depth) >> 8) & ROPE_DEPTH_MASK); }
    __host__ __device__ __forceinline__ bool sh_is_clamped(uint32_t r) const { return (r != ROPE_ID) && ((cta_ld_ca_u32(&ropes[r].kind_depth) & ROPE_FLAG_SH_CLAMPED) != 0u); }
    __host__ __device__ __forceinline__ bool sh_exact(uint32_t r, int32_t& out_sh) const {
        if (r == ROPE_ID) { out_sh = 0; return true; }
        if (sh_is_clamped(r)) return false;
        out_sh = cta_ld_ca_i32(&ropes[r].sh);
        return true;
    }
    // Track 67D / 68F1 Certified `FixesGeOne` Predicate:
    // Sound & exact: `ts(r) <= 1 && sh(r) == 0` implies `r(x) = x` for all `x > 1`, and by continuity
    // of Thompson's `F` at `1+`, `r(1) = 1` as well (`FixesGeOne(r)`!).
    __host__ __device__ __forceinline__ bool is_fixes_ge_one(uint32_t r) const {
        if (r == ROPE_ID) return true;
        int32_t shv = 0;
        return (ts(r) <= 1) && sh_exact(r, shv) && (shv == 0);
    }
    // Track 70B1 / 70J1 (`v16`) O(1) Potential-Band High-Ray Wire Oracle:
    // For canonical point `(s, bit)`:
    //   - `is_exact_int == true`  (`bit == BIT_EMPTY`): point is exact integer `x = s + 1`.
    //     High-ray condition `x >= R_ub` holds iff `s + 1 >= eff_ts` (`s >= eff_ts - 1`)!
    //   - `is_exact_int == false` (`bit != BIT_EMPTY`): point is `x in (s, s + 1)`.
    //     High-ray condition `x >= R_ub` holds iff `s >= eff_ts`!
    // When satisfied, returns `true` and `out_s = s + eff_sh` in 1 register addition (0 DAG/VRAM probes!).
    __host__ __device__ __forceinline__ bool try_highray_o1_pt(
        uint32_t r, bool rev, int32_t s, bool is_exact_int, int32_t& out_s
    ) const {
        if (r == ROPE_ID) { out_s = s; return true; }
        int32_t shv = 0;
        if (!sh_exact(r, shv)) return false;
        int32_t raw_ts = ts(r);
        if (raw_ts >= (INF_I32 / 2)) return false;
        int32_t eff_ts = rev ? saturating_add_i32(raw_ts, shv) : raw_ts;
        int32_t eff_sh = rev ? -shv : shv;
        if (eff_ts < 0 || eff_ts >= (INF_I32 / 2)) return false;
        int32_t thresh = is_exact_int ? (eff_ts - 1) : eff_ts;
        if (s < thresh) return false;
        int32_t ns = 0;
        if (!checked_add_i32(s, eff_sh, ns) || ns < 0) return false;
        out_s = ns;
        return true;
    }
    // Sprint 58C (`oa = ob => a_inf = 0`) conservation-law audit helper:
    // returns true iff all three `sh_exact` values are finite and `sh(a_traj) + sh(w_ab) != sh(b_traj)`.
    __host__ __device__ __forceinline__ bool sh_inf_pair_nonzero(
        uint32_t a_traj, uint32_t w_ab, uint32_t b_traj
    ) const {
        int32_t sa = 0, sw = 0, sb = 0;
        if (!sh_exact(a_traj, sa) || !sh_exact(w_ab, sw) || !sh_exact(b_traj, sb)) return false;
        return (static_cast<int64_t>(sa) + static_cast<int64_t>(sw)) != static_cast<int64_t>(sb);
    }
    __host__ __device__ __forceinline__ bool lead0_pair(uint32_t r, uint32_t& pop0, uint32_t& push0) const {
        if (r == ROPE_ID)       { pop0 = 0u; push0 = 0u; return true; }
        if (r == ROPE_X0)       { pop0 = 1u; push0 = 0u; return true; }
        if (r == ROPE_DEL0_FWD) { pop0 = 0u; push0 = 1u; return true; }
        uint32_t k = kind(r);
        if (k == ROPE_KIND_ID) { pop0 = 0u; push0 = 0u; return true; }
        if (k == ROPE_KIND_BSHIFT) {
            uint32_t bk = static_cast<uint32_t>(bshift_k(r));
            if (towards_b(r)) { pop0 = 0u; push0 = bk; }
            else              { pop0 = bk; push0 = 0u; }
            return true;
        }
        if (k == ROPE_KIND_LIFT) {
            return unpack_lead0(cta_ld_ca_u32(&ropes[r].k_or_exp_lo), pop0, push0);
        }
        return unpack_lead0(static_cast<uint32_t>(cta_ld_ca_i32(&ropes[r].m_or_d)), pop0, push0);
    }
    __host__ __device__ __forceinline__ bool lead0_pair_dir(uint32_t r, bool rev, uint32_t& pop0, uint32_t& push0) const {
        uint32_t p = 0u, q = 0u;
        if (!lead0_pair(r, p, q)) return false;
        if (rev) { pop0 = q; push0 = p; }
        else     { pop0 = p; push0 = q; }
        return true;
    }
    __host__ __device__ __forceinline__ uint32_t left(uint32_t r) const { return cta_ld_ca_u32(&ropes[r].left_idx); }
    __host__ __device__ __forceinline__ uint32_t right(uint32_t r) const { return cta_ld_ca_u32(&ropes[r].right_idx); }
    __host__ __device__ __forceinline__ int32_t  m_or_d(uint32_t r) const { return cta_ld_ca_i32(&ropes[r].m_or_d); }
    __host__ __device__ __forceinline__ int32_t  bshift_k(uint32_t r) const { return static_cast<int32_t>(cta_ld_ca_u32(&ropes[r].k_or_exp_lo)); }
    __host__ __device__ __forceinline__ uint64_t pow_exp(uint32_t r) const {
        return (static_cast<uint64_t>(cta_ld_ca_u32(&ropes[r].exp_hi_or_unf)) << 32) | static_cast<uint64_t>(cta_ld_ca_u32(&ropes[r].k_or_exp_lo));
    }
    __host__ __device__ __forceinline__ uint32_t unfolded_len(uint32_t r) const {
        if (r == ROPE_ID) return 0u;
        return (kind(r) == ROPE_KIND_POW) ? UNF_CAP_U32 : cta_ld_ca_u32(&ropes[r].exp_hi_or_unf);
    }
    __host__ __device__ __forceinline__ int32_t lo(uint32_t r) const { return (r == ROPE_ID) ? INF_I32 : cta_ld_ca_i32(&ropes[r].lo); }
    __host__ __device__ __forceinline__ int32_t ts(uint32_t r) const { return (r == ROPE_ID) ? 0 : cta_ld_ca_i32(&ropes[r].ts); }
    __host__ __device__ __forceinline__ int32_t sh(uint32_t r) const { return (r == ROPE_ID) ? 0 : cta_ld_ca_i32(&ropes[r].sh); }
    __host__ __device__ __forceinline__ uint64_t rope_uid(uint32_t r) const {
        if constexpr (SL) return rope_uids[r];
        else return cta_atomic_load_u64(&rope_uids[r]);
    }

    __host__ __device__ __forceinline__ bool is_sym_mode() const {
        if (mode_ctrl == nullptr) return false;
        if constexpr (SL) {
            uint32_t m = mode_ctrl->lcp_mode;
            if (m == LCP_MODE_ALWAYS) return true;
            return (m == LCP_MODE_LAZY) && (mode_ctrl->deep_lcp_active != 0u);
        } else {
            uint32_t m = cta_atomic_load_u32(&mode_ctrl->lcp_mode);
            if (m == LCP_MODE_ALWAYS) return true;
            return (m == LCP_MODE_LAZY) && (cta_atomic_load_u32(&mode_ctrl->deep_lcp_active) != 0u);
        }
    }

    __host__ __device__ __forceinline__ void note_bit_len(uint32_t bit_len_bits) const {
        if (mode_ctrl == nullptr) return;
        if (bit_len_bits > LCP_EXP_BIT_DISENGAGE_BITS &&
            cta_atomic_load_u32(&mode_ctrl->exp_bit_regime) == 0u) {
            cta_atomic_store_u32(&mode_ctrl->exp_bit_regime, 1u);
            if (cta_atomic_load_u32(&mode_ctrl->lcp_mode) == LCP_MODE_LAZY) {
                cta_atomic_store_u32(&mode_ctrl->deep_lcp_active, 0u);
            }
        }
    }

    __host__ __device__ __forceinline__ uint32_t retain_rope(uint32_t idx) const {
        if (idx >= 3u) {
            if constexpr (SL) ropes[idx].rc += 1u;
            else cta_atomic_add_u32(&ropes[idx].rc, 1u);
        }
        return idx;
    }

    __host__ __device__ __forceinline__ bool try_retain_rope(uint32_t idx) const {
        if (idx < 3u) return true;
        if constexpr (SL) {
            uint32_t cur = ropes[idx].rc;
            if (cur == 0u) return false;
            ropes[idx].rc = cur + 1u;
            return true;
        } else {
            uint32_t cur = cta_atomic_load_rlx_u32(&ropes[idx].rc);
            for (int i = 0; i < 64 && cur != 0u; ++i) {
                uint32_t prev = cta_atomic_cas_u32(&ropes[idx].rc, cur, cur + 1u);
                if (prev == cur) return true;
                cur = prev;
            }
            return false;
        }
    }

    __host__ __device__ __forceinline__ uint32_t alloc_rope_raw() const {
        if constexpr (SL) {
            uint32_t chosen = static_cast<uint32_t>(rope_ctrl->free_head & 0xFFFFFFFFULL);
            if (chosen != 0u) {
                rope_ctrl->free_head = static_cast<uint64_t>(ropes[chosen].left_idx);
            } else {
                chosen = rope_ctrl->bump;
                if (chosen >= rope_ctrl->cap) return 0u;
                rope_ctrl->bump = chosen + 1u;
            }
            rope_ctrl->allocated += 1u;
            uint32_t lv = ++rope_ctrl->live;
            if (lv == 16385u && mode_ctrl != nullptr && mode_ctrl->lcp_mode == LCP_MODE_LAZY) {
                mode_ctrl->deep_lcp_active = 0u;
            }
            if (mode_ctrl != nullptr && rope_uids != nullptr) {
                uint64_t uid = mode_ctrl->next_rope_uid;
                mode_ctrl->next_rope_uid = uid + 1ULL;
                rope_uids[chosen] = uid;
            }
            if (lv > rope_ctrl->peak) rope_ctrl->peak = lv;
            return chosen;
        } else {
            uint32_t chosen = 0u;
            for (int i = 0; i < 64; ++i) {
                uint64_t head = cta_atomic_load_u64(&rope_ctrl->free_head);
                uint32_t idx = static_cast<uint32_t>(head & 0xFFFFFFFFULL);
                if (idx == 0u) {
                    uint32_t fresh = cta_atomic_add_u32(&rope_ctrl->bump, 1u);
                    if (fresh >= rope_ctrl->cap) {
                        cta_atomic_sub_u32(&rope_ctrl->bump, 1u);
                        return 0u;
                    }
                    chosen = fresh;
                    break;
                }
                uint32_t tag = static_cast<uint32_t>(head >> 32);
                uint32_t next = cta_atomic_load_rlx_u32(&ropes[idx].left_idx);
                uint64_t nh = (static_cast<uint64_t>(tag + 1u) << 32) | static_cast<uint64_t>(next);
                if (cta_atomic_cas_u64(&rope_ctrl->free_head, head, nh) == head) {
                    chosen = idx;
                    break;
                }
            }
            if (chosen == 0u) {
                uint32_t fresh = cta_atomic_add_u32(&rope_ctrl->bump, 1u);
                if (fresh >= rope_ctrl->cap) {
                    cta_atomic_sub_u32(&rope_ctrl->bump, 1u);
                    return 0u;
                }
                chosen = fresh;
            }
            cta_atomic_add_u32(&rope_ctrl->allocated, 1u);
            uint32_t lv = cta_atomic_add_u32(&rope_ctrl->live, 1u) + 1u;
            if (lv == 16385u && mode_ctrl != nullptr &&
                cta_atomic_load_u32(&mode_ctrl->lcp_mode) == LCP_MODE_LAZY) {
                cta_atomic_store_u32(&mode_ctrl->deep_lcp_active, 0u);
            }
            if (mode_ctrl != nullptr && rope_uids != nullptr) {
                uint64_t uid = cta_atomic_add_u64(&mode_ctrl->next_rope_uid, 1ULL);
                rope_uids[chosen] = uid; // Ordered by `st.release.cta` on `s.rc = 1u`!
            }
            cta_max_u32(&rope_ctrl->peak, lv);
            return chosen;
        }
    }

    __host__ __device__ __forceinline__ void free_rope_raw(uint32_t idx) const {
        if (idx < 3u) return;
        if constexpr (SL) {
            rope_ctrl->reclaimed += 1u;
            rope_ctrl->live -= 1u;
            ropes[idx].left_idx = static_cast<uint32_t>(rope_ctrl->free_head & 0xFFFFFFFFULL);
            rope_ctrl->free_head = static_cast<uint64_t>(idx);
            return;
        } else {
            cta_atomic_add_u32(&rope_ctrl->reclaimed, 1u);
            cta_atomic_sub_u32(&rope_ctrl->live, 1u);
            for (int i = 0; i < 1024; ++i) {
                uint64_t head = cta_atomic_load_u64(&rope_ctrl->free_head);
                uint32_t old_idx = static_cast<uint32_t>(head & 0xFFFFFFFFULL);
                uint32_t tag = static_cast<uint32_t>(head >> 32);
                ropes[idx].left_idx = old_idx;
                cta_fence();
                uint64_t nh = (static_cast<uint64_t>(tag + 1u) << 32) | static_cast<uint64_t>(idx);
                if (cta_atomic_cas_u64(&rope_ctrl->free_head, head, nh) == head) return;
            }
        }
    }

    __host__ __device__ __forceinline__ uint32_t alloc_base_pt(int32_t s_out, uint32_t bit_idx) const {
        if constexpr (SL) {
            uint32_t idx = static_cast<uint32_t>(bp_ctrl->free_head & 0xFFFFFFFFULL);
            if (idx != 0u) {
                bp_ctrl->free_head = static_cast<uint64_t>(base_pts[idx].bit_idx);
            } else {
                idx = bp_ctrl->bump;
                if (idx >= bp_ctrl->cap) return 0u;
                bp_ctrl->bump = idx + 1u;
            }
            base_pts[idx].s_out = s_out;
            base_pts[idx].bit_idx = bit_idx;
            bp_ctrl->allocated += 1u;
            uint32_t lv = ++bp_ctrl->live;
            if (lv > bp_ctrl->peak) bp_ctrl->peak = lv;
            return idx;
        } else {
            uint32_t idx = 0u;
            for (int i = 0; i < 64; ++i) {
                uint64_t head = cta_atomic_load_u64(&bp_ctrl->free_head);
                uint32_t cur = static_cast<uint32_t>(head & 0xFFFFFFFFULL);
                if (cur == 0u) {
                    idx = cta_atomic_add_u32(&bp_ctrl->bump, 1u);
                    if (idx >= bp_ctrl->cap) {
                        cta_atomic_sub_u32(&bp_ctrl->bump, 1u);
                        return 0u;
                    }
                    break;
                }
                uint32_t tag = static_cast<uint32_t>(head >> 32);
                uint32_t next = cta_atomic_load_rlx_u32(&base_pts[cur].bit_idx);
                uint64_t nh = (static_cast<uint64_t>(tag + 1u) << 32) | static_cast<uint64_t>(next);
                if (cta_atomic_cas_u64(&bp_ctrl->free_head, head, nh) == head) {
                    idx = cur;
                    break;
                }
            }
            if (idx == 0u) {
                idx = cta_atomic_add_u32(&bp_ctrl->bump, 1u);
                if (idx >= bp_ctrl->cap) {
                    cta_atomic_sub_u32(&bp_ctrl->bump, 1u);
                    return 0u;
                }
            }
            base_pts[idx].s_out = s_out;
            base_pts[idx].bit_idx = bit_idx;
            cta_fence();
            cta_atomic_add_u32(&bp_ctrl->allocated, 1u);
            uint32_t lv = cta_atomic_add_u32(&bp_ctrl->live, 1u) + 1u;
            cta_max_u32(&bp_ctrl->peak, lv);
            return idx;
        }
    }

    __host__ __device__ __forceinline__ void free_base_pt(uint32_t idx) const {
        if (idx == 0u) return;
        if constexpr (SL) {
            bp_ctrl->reclaimed += 1u;
            bp_ctrl->live -= 1u;
            base_pts[idx].bit_idx = static_cast<uint32_t>(bp_ctrl->free_head & 0xFFFFFFFFULL);
            bp_ctrl->free_head = static_cast<uint64_t>(idx);
            return;
        } else {
            cta_atomic_add_u32(&bp_ctrl->reclaimed, 1u);
            cta_atomic_sub_u32(&bp_ctrl->live, 1u);
            for (int i = 0; i < 1024; ++i) {
                uint64_t head = cta_atomic_load_u64(&bp_ctrl->free_head);
                uint32_t old = static_cast<uint32_t>(head & 0xFFFFFFFFULL);
                uint32_t tag = static_cast<uint32_t>(head >> 32);
                base_pts[idx].bit_idx = old;
                cta_fence();
                uint64_t nh = (static_cast<uint64_t>(tag + 1u) << 32) | static_cast<uint64_t>(idx);
                if (cta_atomic_cas_u64(&bp_ctrl->free_head, head, nh) == head) return;
            }
        }
    }

    __host__ __device__ __forceinline__ uint32_t alloc_zentry() const {
        if constexpr (SL) {
            uint32_t idx = static_cast<uint32_t>(ze_ctrl->free_head & 0xFFFFFFFFULL);
            if (idx != 0u) {
                ze_ctrl->free_head = static_cast<uint64_t>(zentries[idx].next_idx);
            } else {
                idx = ze_ctrl->bump;
                if (idx >= ze_ctrl->cap) return 0u;
                ze_ctrl->bump = idx + 1u;
            }
            ze_ctrl->allocated += 1u;
            uint32_t lv = ++ze_ctrl->live;
            if (lv > ze_ctrl->peak) ze_ctrl->peak = lv;
            return idx;
        } else {
            uint32_t idx = 0u;
            for (int i = 0; i < 64; ++i) {
                uint64_t head = cta_atomic_load_u64(&ze_ctrl->free_head);
                uint32_t cur = static_cast<uint32_t>(head & 0xFFFFFFFFULL);
                if (cur == 0u) {
                    idx = cta_atomic_add_u32(&ze_ctrl->bump, 1u);
                    if (idx >= ze_ctrl->cap) {
                        cta_atomic_sub_u32(&ze_ctrl->bump, 1u);
                        return 0u;
                    }
                    break;
                }
                uint32_t tag = static_cast<uint32_t>(head >> 32);
                uint32_t next = cta_atomic_load_rlx_u32(&zentries[cur].next_idx);
                uint64_t nh = (static_cast<uint64_t>(tag + 1u) << 32) | static_cast<uint64_t>(next);
                if (cta_atomic_cas_u64(&ze_ctrl->free_head, head, nh) == head) {
                    idx = cur;
                    break;
                }
            }
            if (idx == 0u || idx >= ze_ctrl->cap) return 0u;
            cta_atomic_add_u32(&ze_ctrl->allocated, 1u);
            uint32_t lv = cta_atomic_add_u32(&ze_ctrl->live, 1u) + 1u;
            cta_max_u32(&ze_ctrl->peak, lv);
            return idx;
        }
    }

    __host__ __device__ __forceinline__ void free_zentry(uint32_t idx) const {
        if (idx == 0u) return;
        if constexpr (SL) {
            ze_ctrl->reclaimed += 1u;
            ze_ctrl->live -= 1u;
            zentries[idx].next_idx = static_cast<uint32_t>(ze_ctrl->free_head & 0xFFFFFFFFULL);
            ze_ctrl->free_head = static_cast<uint64_t>(idx);
            return;
        } else {
            cta_atomic_add_u32(&ze_ctrl->reclaimed, 1u);
            cta_atomic_sub_u32(&ze_ctrl->live, 1u);
            for (int i = 0; i < 1024; ++i) {
                uint64_t head = cta_atomic_load_u64(&ze_ctrl->free_head);
                uint32_t old = static_cast<uint32_t>(head & 0xFFFFFFFFULL);
                uint32_t tag = static_cast<uint32_t>(head >> 32);
                zentries[idx].next_idx = old;
                cta_fence();
                uint64_t nh = (static_cast<uint64_t>(tag + 1u) << 32) | static_cast<uint64_t>(idx);
                if (cta_atomic_cas_u64(&ze_ctrl->free_head, head, nh) == head) return;
            }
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
    // Breakthrough 1: O(1) `BasePt` Lookup, 1-Cycle `head64` Compare & Install
    // =========================================================================

    __host__ __device__ __forceinline__ bool get_base_pt_cached(
        uint32_t rope, uint32_t hint_bp, int32_t& out_s, uint32_t& out_bit, uint32_t& out_bp_val
    ) const {
        if (hint_bp >= 2u) {
            const BasePtSlot& bp = base_pts[hint_bp - 2u];
            out_s = bp.s_out;
            out_bit = bp.bit_idx;
            out_bp_val = hint_bp;
            return true;
        }
        if (rope == ROPE_ID)       { out_s = 0; out_bit = BIT_EMPTY; out_bp_val = 0u; return true; }
        if (rope == ROPE_X0)       { out_s = 1; out_bit = BIT_EMPTY; out_bp_val = 0u; return true; }
        if (rope == ROPE_DEL0_FWD) { out_s = 0; out_bit = BIT_ZERO;  out_bp_val = 0u; return true; }
        uint32_t bp_val = cta_atomic_load_u32(&ropes[rope].base_pt_idx);
        if (bp_val >= 2u) {
            cta_fence();
            const BasePtSlot& bp = base_pts[bp_val - 2u];
            out_s = bp.s_out;
            out_bit = bp.bit_idx;
            out_bp_val = bp_val;
            return true;
        }
        // Track 35I O(1) immortal-constant exact basepoints (ZERO BasePtSlab allocation!)
        int32_t lov = lo(rope);
        if (lov > 0) {
            out_s = 0; out_bit = BIT_EMPTY; out_bp_val = 0u;
            return true;
        }
        if (ts(rope) <= 1) {
            int32_t shv = 0;
            if (sh_exact(rope, shv) && shv >= 0) {
                out_s = shv; out_bit = BIT_EMPTY; out_bp_val = 0u;
                return true;
            }
        }
        if (lov == 0) {
            uint32_t p0 = 0u, q0 = 0u;
            if (lead0_pair(rope, p0, q0) && p0 == 0u && q0 <= 1u) {
                out_s = 0; out_bit = (q0 == 0u) ? BIT_EMPTY : BIT_ZERO; out_bp_val = 0u;
                return true;
            }
        }
        return false;
    }

    // =========================================================================
    // v0.4 O(1) Non-Recursive `DyadBound` & Stackless `Cut64` (`L1B`) Evaluators
    // =========================================================================

    __host__ __device__ __forceinline__ static void map_dyad_end(
        DyadEnd e, bool open, bool is_lower,
        int32_t eff_lo, int32_t eff_ts, int32_t eff_sh, bool finite_ts,
        bool has_l0, uint32_t p0, uint32_t q0,
        DyadEnd& out_e, bool& out_open
    ) {
        if (e.kind == DYAD_ZERO) { out_e = DyadEnd::zero(); out_open = true; return; }
        if (e.kind == DYAD_POSINF) { out_e = DyadEnd::pos_inf(); out_open = true; return; }
        if (e.kind == DYAD_SUBUNIT) {
            uint32_t q = static_cast<uint32_t>(e.val);
            if (eff_lo >= 1) { out_e = e; out_open = open; return; }
            if (has_l0) {
                if (q >= p0) {
                    uint64_t nq = static_cast<uint64_t>(q - p0) + static_cast<uint64_t>(q0);
                    if (nq == 0ULL) { out_e = DyadEnd::from_int(1LL); out_open = open; return; }
                    if (nq <= 0xFFFFFFFFULL) { out_e = DyadEnd::sub_unit(static_cast<uint32_t>(nq)); out_open = open; return; }
                    out_e = is_lower ? DyadEnd::zero() : DyadEnd::sub_unit(0xFFFFFFFFu);
                    out_open = true;
                    return;
                } else if (is_lower) {
                    out_e = (q0 == 0u) ? DyadEnd::from_int(1LL) : DyadEnd::sub_unit(q0);
                    out_open = true;
                    return;
                }
            }
            if (is_lower) { out_e = DyadEnd::zero(); out_open = true; return; }
            if (finite_ts && eff_ts >= 1) {
                int64_t end = static_cast<int64_t>(eff_ts) + static_cast<int64_t>(eff_sh);
                if (end >= 1LL) { out_e = DyadEnd::from_int(end); out_open = true; return; }
            }
            out_e = DyadEnd::pos_inf(); out_open = true; return;
        }
        // DYAD_INT
        int64_t n = e.val;
        if (n <= static_cast<int64_t>(eff_lo)) { out_e = e; out_open = open; return; }
        if (finite_ts && n >= static_cast<int64_t>(eff_ts)) {
            int64_t ov = n + static_cast<int64_t>(eff_sh);
            if (ov >= 1LL) { out_e = DyadEnd::from_int(ov); out_open = open; return; }
        }
        if (is_lower) {
            if (eff_lo == 0) {
                if (has_l0) {
                    out_e = (q0 == 0u) ? DyadEnd::from_int(1LL) : DyadEnd::sub_unit(q0);
                    out_open = (p0 == 0u && n == 1LL) ? open : true;
                    return;
                }
                out_e = DyadEnd::zero(); out_open = true; return;
            }
            out_e = DyadEnd::from_int(static_cast<int64_t>(eff_lo)); out_open = true; return;
        } else {
            if (eff_lo == 0 && n == 1LL && has_l0 && p0 == 0u) {
                out_e = (q0 == 0u) ? DyadEnd::from_int(1LL) : DyadEnd::sub_unit(q0);
                out_open = open;
                return;
            }
            if (finite_ts && eff_ts >= 1) {
                int64_t end = static_cast<int64_t>(eff_ts) + static_cast<int64_t>(eff_sh);
                if (end >= 1LL) { out_e = DyadEnd::from_int(end); out_open = true; return; }
            }
            out_e = DyadEnd::pos_inf(); out_open = true; return;
        }
    }

    __host__ __device__ __forceinline__ DyadBound apply_rope_to_dyad_bound(
        uint32_t rope, bool rev, DyadBound b
    ) const {
        if (rope == ROPE_ID) return b;
        int32_t raw_lo = lo(rope);
        int32_t raw_ts = ts(rope);
        int32_t shv = 0;
        int32_t eff_ts = INF_I32, eff_sh = 0;
        bool finite_ts = false;
        if (sh_exact(rope, shv) && raw_ts < (INF_I32 / 2)) {
            if (rev) {
                int32_t ts_r = saturating_add_i32(raw_ts, shv);
                eff_ts = ts_r;
                eff_sh = -shv;
                finite_ts = (ts_r >= 0 && ts_r < (INF_I32 / 2));
            } else {
                eff_ts = raw_ts;
                eff_sh = shv;
                finite_ts = (raw_ts >= 0);
            }
        }
        uint32_t p0 = 0u, q0 = 0u;
        bool has_l0 = (raw_lo == 0) && lead0_pair_dir(rope, rev, p0, q0);
        DyadEnd nlo{}, nhi{};
        bool nlo_o = false, nhi_o = false;
        map_dyad_end(b.lo, b.lo_open, true,  raw_lo, eff_ts, eff_sh, finite_ts, has_l0, p0, q0, nlo, nlo_o);
        map_dyad_end(b.hi, b.hi_open, false, raw_lo, eff_ts, eff_sh, finite_ts, has_l0, p0, q0, nhi, nhi_o);
        return DyadBound{nlo, nlo_o, nhi, nhi_o};
    }

    __host__ __device__ __forceinline__ DyadBound eval_dyad_bound_0(
        uint32_t rope, bool rev, DyadBound b
    ) const {
        for (int i = 0; i < 8; ++i) {
            if (rope == ROPE_ID) return b;
            if (kind(rope) == ROPE_KIND_REV) { rope = left(rope); rev = !rev; continue; }
            DyadBound cur = apply_rope_to_dyad_bound(rope, rev, b);
            if (!rev && b.is_exact() && b.lo.kind == DYAD_INT && b.lo.val == 1LL && rope >= 3u) {
                uint32_t bp_val = cta_atomic_load_u32(&ropes[rope].base_pt_idx);
                if (bp_val >= 2u) {
                    cta_fence();
                    const BasePtSlot& bp = base_pts[bp_val - 2u];
                    int32_t s_out = bp.s_out;
                    uint32_t bit_idx = bp.bit_idx;
                    DyadBound bp_b = (bit_idx == BIT_EMPTY)
                        ? DyadBound::point(DyadEnd::from_int(static_cast<int64_t>(s_out) + 1LL))
                        : DyadBound{(s_out == 0) ? DyadEnd::zero() : DyadEnd::from_int(static_cast<int64_t>(s_out)),
                                    true, DyadEnd::from_int(static_cast<int64_t>(s_out) + 1LL), true};
                    cur = cur.intersect(bp_b);
                }
            }
            return cur;
        }
        return apply_rope_to_dyad_bound(rope, rev, b);
    }

    __host__ __device__ __forceinline__ DyadBound eval_dyad_bound_1(
        uint32_t rope, bool rev, DyadBound b
    ) const {
        for (int i = 0; i < 8; ++i) {
            if (rope == ROPE_ID) return b;
            if (kind(rope) == ROPE_KIND_REV) { rope = left(rope); rev = !rev; continue; }
            DyadBound cur = eval_dyad_bound_0(rope, rev, b);
            if (cur.is_exact()) return cur;
            if (kind(rope) == ROPE_KIND_CAT) {
                uint32_t u1 = rev ? right(rope) : left(rope);
                uint32_t u2 = rev ? left(rope) : right(rope);
                DyadBound b1 = eval_dyad_bound_0(u1, rev, b);
                DyadBound b2 = eval_dyad_bound_0(u2, rev, b1);
                return cur.intersect(b2);
            }
            return cur;
        }
        return eval_dyad_bound_0(rope, rev, b);
    }

    __host__ __device__ __forceinline__ DyadBound base_dyad_bounds(uint32_t rope) const {
        if (rope == ROPE_ID)       return DyadBound::point(DyadEnd::from_int(1LL));
        if (rope == ROPE_X0)       return DyadBound::point(DyadEnd::from_int(2LL));
        if (rope == ROPE_DEL0_FWD) return DyadBound::point(DyadEnd::sub_unit(1u));
        return eval_dyad_bound_1(rope, false, DyadBound::point(DyadEnd::from_int(1LL)));
    }

    // Returns: 1 => w_ab(1) <= 1 (true), 0 => w_ab(1) > 1 (false), -1 => unknown
    __host__ __device__ __forceinline__ int dyad_beta_decide(uint32_t w_ab) const {
        return base_dyad_bounds(w_ab).beta_decision();
    }

    // Returns: 1 => equal (ANN), 0 => disjoint (COMM), -1 => unknown
    __host__ __device__ __forceinline__ int dyad_pair_decide(uint32_t p_ja, uint32_t p_b) const {
        int c = base_dyad_bounds(p_ja).cmp_disjoint(base_dyad_bounds(p_b));
        if (c == 0) return 1;
        if (c == -1 || c == 1) return 0;
        return -1;
    }

    __host__ __device__ __forceinline__ bool cut64_from_canon_pt(int32_t s, uint32_t b, Cut64& out) const {
        if (s < 0) return false;
        if (b == BIT_EMPTY) {
            int32_t sp1 = 0;
            if (!checked_add_i32(s, 1, sp1)) return false;
            out = Cut64::exact_int(sp1);
            return true;
        }
        FlatLen len = bits.length(b);
        uint64_t h = bits.head64(b);
        if (len.fits_u64() && len.as_u64() <= 64ULL) {
            uint32_t l = static_cast<uint32_t>(len.as_u64());
            uint64_t m = mask_high_bits(l);
            uint64_t hb = (h & m) | (~m);
            if (hb == ~0ULL) {
                int32_t sp1 = 0;
                if (!checked_add_i32(s, 1, sp1)) return false;
                out = Cut64{sp1, 0ULL, s, hb};
            } else {
                out = Cut64{s, hb + 1ULL, s, hb};
            }
            return true;
        }
        out = Cut64{s, h, s, h};
        return true;
    }

    // 100% Stackless Register-Only Thompson-F `Cut64` (`L1B`) Evaluator (ZERO Recursion, ZERO Alloc!)
    __host__ __device__ IN4IN_NOINLINE bool eval_cut64_stackless(
        uint32_t root_rope, bool root_rev, Cut64 c, uint32_t& budget, Cut64& out
    ) const {
        // v0.9 Adaptive Depth-Gate (zero register impact on `step_pair`!):
        // When `base_pt` is unpopulated (`RangeTable_DAG` zero-BitSlp mode), deep ropes (`depth > 44`)
        // exceed `Cut64Task stk[48]` / 64-step budget and would thrash VRAM before falling through anyway.
        // Shallow ropes (`depth <= 44`) and `v0.4` cached `base_pt_idx >= 2` retain 100% of `Cut64` hits!
        if (root_rope >= 3u && depth(root_rope) > 44u &&
            cta_atomic_load_rlx_u32(&ropes[root_rope].base_pt_idx) < 2u) {
            return false;
        }
        Cut64Task stk[48];
        uint32_t sp = 0u;
        stk[sp++] = Cut64Task{C64_EVAL, root_rope, root_rev ? 1 : 0, 0, 0ULL};

        while (sp > 0u) {
            Cut64Task t = stk[--sp];
            if (t.kind == C64_SHIFT_SLOTS) {
                if (!c.shift_slots(t.arg, c)) return false;
                continue;
            }
            if (t.kind == C64_STRADDLE_END) {
                int32_t nhs = 0;
                if (!checked_add_i32(c.hi_s, t.arg, nhs)) return false;
                c = Cut64{t.save_lo_s, t.save_lo_b, nhs, c.hi_b};
                continue;
            }
            if (t.kind == C64_POW_REM) {
                uint64_t rem = t.save_lo_b;
                if (rem == 0ULL) continue;
                if (rem > 1ULL) {
                    if (sp >= 46u) return false;
                    stk[sp++] = Cut64Task{C64_POW_REM, t.rope, t.arg, 0, rem - 1ULL};
                }
            }

            uint32_t rope = t.rope;
            bool rev = (t.arg != 0);

            while (true) {
                if (rope == ROPE_ID) break;
                if (budget == 0u) return false;
                --budget;

                uint32_t k = kind(rope);
                if (k == ROPE_KIND_ID) break;
                if (k == ROPE_KIND_REV) {
                    rope = left(rope);
                    rev = !rev;
                    continue;
                }

                // O(1) cached base_pt_idx shortcut when querying canonical origin `1` forward!
                if (!rev && c == Cut64::one() && rope >= 3u) {
                    uint32_t bp = cta_atomic_load_u32(&ropes[rope].base_pt_idx);
                    if (bp >= 2u) {
                        cta_fence();
                        const BasePtSlot& slot = base_pts[bp - 2u];
                        if (!cut64_from_canon_pt(slot.s_out, slot.bit_idx, c)) return false;
                        break;
                    }
                }

                // O(1) BBox region skips
                int32_t raw_lo = lo(rope);
                if (c.hi_s < raw_lo) break;
                int32_t shv = 0;
                if (sh_exact(rope, shv)) {
                    int32_t raw_ts = ts(rope);
                    if (raw_ts < (INF_I32 / 2)) {
                        int32_t eff_ts = rev ? saturating_add_i32(raw_ts, shv) : raw_ts;
                        int32_t eff_sh = rev ? -shv : shv;
                        if (eff_ts >= 0 && eff_ts < (INF_I32 / 2) && c.lo_s >= eff_ts) {
                            if (!c.shift_slots(eff_sh, c)) return false;
                            break;
                        }
                    }
                }

                if (k == ROPE_KIND_BSHIFT) {
                    int32_t m = m_or_d(rope);
                    int32_t bk = bshift_k(rope);
                    bool tb = towards_b(rope) ^ rev;
                    if (!c.apply_bshift(m, bk, tb, c)) return false;
                    break;
                }
                if (k == ROPE_KIND_LIFT) {
                    int32_t d = m_or_d(rope);
                    if (d <= 0) {
                        rope = left(rope);
                        continue;
                    }
                    if (c.hi_s < d) break;
                    if (c.lo_s >= d) {
                        if (sp >= 46u) return false;
                        if (!c.shift_slots(-d, c)) return false;
                        stk[sp++] = Cut64Task{C64_SHIFT_SLOTS, 0u, d, 0, 0ULL};
                        rope = left(rope);
                        continue;
                    }
                    if (sp >= 46u) return false;
                    stk[sp++] = Cut64Task{C64_STRADDLE_END, 0u, d, c.lo_s, c.lo_b};
                    c = Cut64{0, 0ULL, c.hi_s - d, c.hi_b};
                    rope = left(rope);
                    continue;
                }
                if (k == ROPE_KIND_CAT) {
                    if (sp >= 46u) return false;
                    uint32_t u1 = rev ? right(rope) : left(rope);
                    uint32_t u2 = rev ? left(rope) : right(rope);
                    stk[sp++] = Cut64Task{C64_EVAL, u2, rev ? 1 : 0, 0, 0ULL};
                    rope = u1;
                    continue;
                }
                if (k == ROPE_KIND_POW) {
                    uint64_t exp = pow_exp(rope);
                    uint32_t inner = left(rope);
                    if (exp == 0ULL) break;
                    if (exp <= 8ULL) {
                        if (exp > 1ULL) {
                            if (sp >= 46u) return false;
                            stk[sp++] = Cut64Task{C64_POW_REM, inner, rev ? 1 : 0, 0, exp - 1ULL};
                        }
                        rope = inner;
                        continue;
                    }
                    return false;
                }
                return false;
            }
        }
        out = c;
        return true;
    }

    // 61C O(1) Dual `lift_peel` Helper: detects `r(1) = 1 + q(1)` (`X0` or `CAT(X0, LIFT(1, q))`).
    __host__ __device__ __forceinline__ bool peel_l1_x0_lift1(uint32_t r, uint32_t& out_q) const {
        if (r == ROPE_X0) {
            out_q = ROPE_ID;
            return true;
        }
        if (r >= 3u && kind(r) == ROPE_KIND_CAT && left(r) == ROPE_X0) {
            uint32_t rr = right(r);
            if (rr >= 3u && kind(rr) == ROPE_KIND_LIFT && m_or_d(rr) == 1) {
                out_q = left(rr);
                return true;
            }
        }
        return false;
    }

    // Sprint 64F (`63F` v0.8.9 port): Out-of-line `Cut64` rescue peel -- runs ONLY when direct
    // `eval_cut64_stackless` fails or overlaps, returning `(1=ANN, 0=COMM, -1=unknown)` + `out_peeled`
    // so `eval_cut64_stackless` is NEVER repeated unless `out_peeled == true`!
    __host__ __device__ IN4IN_NOINLINE int peel_cut64_pair(
        uint32_t& a_traj, uint32_t& w_ab, uint32_t& b_traj, bool& out_peeled
    ) const {
        out_peeled = false;
        if (w_ab != ROPE_ID) {
            if (a_traj == ROPE_ID || lo(a_traj) >= 1) {
                a_traj = w_ab;
                w_ab = ROPE_ID;
                out_peeled = true;
            } else if (b_traj >= 3u && kind(b_traj) == ROPE_KIND_CAT && right(b_traj) == w_ab) {
                b_traj = left(b_traj);
                w_ab = ROPE_ID;
                out_peeled = true;
            }
        }
        if (w_ab == ROPE_ID) {
            for (int p = 0; p < 8; ++p) {
                if (a_traj == b_traj) return 1;
                bool a_fix1 = (a_traj == ROPE_ID || lo(a_traj) >= 1);
                bool b_fix1 = (b_traj == ROPE_ID || lo(b_traj) >= 1);
                if (a_fix1 && b_fix1) return 1;
                if (a_traj >= 3u && b_traj >= 3u &&
                    kind(a_traj) == ROPE_KIND_CAT && kind(b_traj) == ROPE_KIND_CAT &&
                    right(a_traj) == right(b_traj)) {
                    a_traj = left(a_traj);
                    b_traj = left(b_traj);
                    out_peeled = true;
                    continue;
                }
                uint32_t qa = ROPE_ID, qb = ROPE_ID;
                bool la = peel_l1_x0_lift1(a_traj, qa);
                bool lb = peel_l1_x0_lift1(b_traj, qb);
                if (la && lb) {
                    a_traj = qa;
                    b_traj = qb;
                    out_peeled = true;
                    continue;
                }
                if (la && b_fix1) return 0;
                if (lb && a_fix1) return 0;
                break;
            }
        }
        return -1;
    }

    // Returns: 1 => ANN (equal), 0 => COMM (unequal), -1 => unknown
    // Sprint 64F (`63F` v0.8.9): zero-cost direct `eval_cut64_stackless` FIRST; out-of-line
    // `peel_cut64_pair` rescue ONLY on failure/overlap, retrying strictly when `peeled == true`!
    __host__ __device__ IN4IN_NOINLINE int cut64_apply_two_decide(
        uint32_t a_traj, uint32_t w_ab, uint32_t b_traj, uint32_t budget_each = 64u
    ) const {
        auto try_direct = [&](uint32_t a, uint32_t w, uint32_t b) -> int {
            uint32_t b1 = budget_each;
            Cut64 ca{}, ca2{}, cb{};
            if (a == ROPE_ID || lo(a) >= 1) {
                ca = Cut64::one();
            } else if (!eval_cut64_stackless(a, false, Cut64::one(), b1, ca)) {
                return -1;
            }
            if (w == ROPE_ID) {
                ca2 = ca;
            } else if (!eval_cut64_stackless(w, false, ca, b1, ca2)) {
                return -1;
            }
            uint32_t b2 = budget_each;
            if (b == ROPE_ID || lo(b) >= 1) {
                cb = Cut64::one();
            } else if (!eval_cut64_stackless(b, false, Cut64::one(), b2, cb)) {
                return -1;
            }
            int c = ca2.cmp_disjoint(cb);
            if (c == 0) return 1;
            if (c == -1 || c == 1) return 0;
            return -1;
        };

        int ans = try_direct(a_traj, w_ab, b_traj);
        if (ans >= 0) return ans;
        bool peeled = false;
        int pans = peel_cut64_pair(a_traj, w_ab, b_traj, peeled);
        if (pans >= 0) return pans;
        if (!peeled) return -1;
        return try_direct(a_traj, w_ab, b_traj);
    }

    // Returns: 1 => ANN (w_loop(1) == 1), 0 => COMM (w_loop(1) != 1), -1 => unknown
    // Sprint 62F (61C `theorem_dual_lift_peel_topSign`): peels outer `lo >= 1` (`lift`) factors
    // from BOTH left (`(lift(v);u)(1) = u(1)`) and right (`TopSign(u;lift(v)) = TopSign(u)`)!
    __host__ __device__ IN4IN_NOINLINE int cut64_loop_decide(
        uint32_t w_loop, uint32_t budget = 64u
    ) const {
        for (int p = 0; p < 8; ++p) {
            if (w_loop == ROPE_ID || lo(w_loop) >= 1) return 1;
            if (w_loop >= 3u && kind(w_loop) == ROPE_KIND_CAT) {
                uint32_t wl = left(w_loop);
                uint32_t wr = right(w_loop);
                if (wl == ROPE_ID || lo(wl) >= 1) { w_loop = wr; continue; }
                if (wr == ROPE_ID || lo(wr) >= 1) { w_loop = wl; continue; }
            }
            break;
        }
        uint32_t b = budget;
        Cut64 cw{};
        if (!eval_cut64_stackless(w_loop, false, Cut64::one(), b, cw)) return -1;
        int c = cw.cmp_one();
        if (c == 0) return 1;
        if (c == -1 || c == 1) return 0;
        return -1;
    }

    // Returns: 1 = provably equal, 0 = provably unequal, -1 = deep bit equality needed
    __host__ __device__ __forceinline__ int compare_base_pts_fast(
        int32_t sa, uint32_t ba, int32_t sb, uint32_t bb
    ) const {
        if (sa != sb) return 0;
        if (ba == bb) return 1;
        FlatLen la = bits.length(ba);
        FlatLen lb = bits.length(bb);
        if (la != lb) return 0;
        if (la.fits_u64() && la.as_u64() <= 64ULL) {
            return (bits.head64(ba) == bits.head64(bb)) ? 1 : 0;
        }
        if (bits.h1(ba) != bits.h1(bb) ||
            bits.h2(ba) != bits.h2(bb) ||
            bits.head64(ba) != bits.head64(bb) ||
            bits.lead_zeros(ba) != bits.lead_zeros(bb)) {
            return 0;
        }
        return -1;
    }

    // Consumes `bit_owned` (+1 RC), returns installed `bp_idx + 2` (or 0).
    __host__ __device__ IN4IN_NOINLINE uint32_t try_install_base_pt(
        uint32_t rope, int32_t s_out, uint32_t bit_owned, L1Stats& st, FlatEraBuf& era
    ) const {
        if (rope < 3u) {
            era.push_bit(bit_owned);
            return 0u;
        }
        L1RopeSlot& sl = ropes[rope];
        uint32_t existing = cta_atomic_load_u32(&sl.base_pt_idx);
        if (existing >= 2u) {
            era.push_bit(bit_owned);
            return existing;
        }
        if (existing != 0u || cta_atomic_load_u32(&bp_ctrl->live) >= (bp_ctrl->cap >> 1)) {
            era.push_bit(bit_owned);
            return 0u;
        }
        if (cta_atomic_cas_u32(&sl.base_pt_idx, 0u, 1u) != 0u) {
            era.push_bit(bit_owned);
            uint32_t now = cta_atomic_load_u32(&sl.base_pt_idx);
            return (now >= 2u) ? now : 0u;
        }
        uint32_t stripped = bits.bit_strip_ones_move(bit_owned, st, era);
        FlatLen slen = bits.length(stripped);
        uint32_t bl = slen.bit_len();
        if (bl > LCP_EXP_BIT_DISENGAGE_BITS) note_bit_len(bl);
        if (bl > st.max_bit_len_bits) st.max_bit_len_bits = bl;
        if (s_out > 0 && static_cast<uint32_t>(s_out) > st.max_slot) {
            st.max_slot = static_cast<uint32_t>(s_out);
        }
        uint32_t bp_idx = alloc_base_pt(s_out, stripped);
        if (bp_idx != 0u) {
            uint32_t val = bp_idx + 2u;
            cta_fence();
            cta_atomic_store_u32(&sl.base_pt_idx, val);
            return val;
        }
        era.push_bit(stripped);
        cta_atomic_store_u32(&sl.base_pt_idx, 0u);
        return 0u;
    }

    // =========================================================================
    // Iterative `CTL_ERA` Drain (100% Leak-Free Across All L1 Slabs!)
    // =========================================================================

    __host__ __device__ IN4IN_NOINLINE void era_release_rope_one(uint32_t idx, FlatEraBuf& era) const {
        if (idx < 3u) return;
        if constexpr (SL) {
            uint32_t prev = ropes[idx].rc;
            ropes[idx].rc = prev - 1u;
            if (prev != 1u) return;
            uint32_t bidx = ropes[idx].memo_bucket;
            if (bidx != MEMO_UNINTERNED && rope_memo != nullptr) {
                uint64_t expected = pack_memo_entry(ropes[idx].hash, idx);
                if (rope_memo[bidx] == expected) rope_memo[bidx] = MEMO_TOMB;
            }
            uint32_t sc = ropes[idx].shortcut_idx;
            if (sc != 0u) {
                ropes[idx].shortcut_idx = 0u;
                if (sc >= 2u) era.push_rope(sc - 2u);
            }
            uint32_t bp = ropes[idx].base_pt_idx;
            if (bp != 0u) {
                ropes[idx].base_pt_idx = 0u;
                if (bp >= 2u) {
                    uint32_t bp_idx = bp - 2u;
                    era.push_bit(base_pts[bp_idx].bit_idx);
                    free_base_pt(bp_idx);
                }
            }
        } else {
            uint32_t prev = cta_atomic_sub_u32(&ropes[idx].rc, 1u);
            if (prev != 1u) return;

            // 1. Clear CTL_MEMO bucket
            uint32_t bidx = cta_atomic_load_u32(&ropes[idx].memo_bucket);
            if (bidx != MEMO_UNINTERNED && rope_memo != nullptr) {
                uint64_t expected = pack_memo_entry(ropes[idx].hash, idx);
                cta_atomic_cas_u64(&rope_memo[bidx], expected, MEMO_TOMB);
            }

            // 2. Release shortcut (zero-atomic relaxed fast-skip when unset -- 100% of RangeTable_DAG ropes!)
            uint32_t sc = cta_atomic_load_rlx_u32(&ropes[idx].shortcut_idx);
            if (sc != 0u) {
                sc = cta_atomic_exch_u32(&ropes[idx].shortcut_idx, 0u);
                if (sc >= 2u) {
                    era.push_rope(sc - 2u);
                }
            }

            // 3. Release coalesced BasePt (zero-atomic relaxed fast-skip when unset!)
            uint32_t bp = cta_atomic_load_rlx_u32(&ropes[idx].base_pt_idx);
            if (bp != 0u) {
                bp = cta_atomic_exch_u32(&ropes[idx].base_pt_idx, 0u);
                if (bp >= 2u) {
                    uint32_t bp_idx = bp - 2u;
                    era.push_bit(base_pts[bp_idx].bit_idx);
                    free_base_pt(bp_idx);
                }
            }
        }

        // 4. Release ZEntry chain & tombstone CTL_ZMEMO (zero-atomic relaxed fast-skip when unset!)
        uint32_t zcur;
        if constexpr (SL) zcur = ropes[idx].memo_head;
        else              zcur = cta_atomic_load_rlx_u32(&ropes[idx].memo_head);
        if (zcur != 0u) {
            if constexpr (SL) ropes[idx].memo_head = 0u;
            else              zcur = cta_atomic_exch_u32(&ropes[idx].memo_head, 0u);
        }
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
        ropes[idx].memo_bucket = MEMO_UNINTERNED;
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
        if (s.hash != hash) return false;
        uint32_t k = kd & 0xFu;
        if ((s.kind_depth & 0xFu) != k) return false;
        if (k == ROPE_KIND_BSHIFT) {
            return ((s.kind_depth & ROPE_FLAG_TOWARDS_B) == (kd & ROPE_FLAG_TOWARDS_B)) &&
                   s.m_or_d == md && s.k_or_exp_lo == klo;
        }
        if (k == ROPE_KIND_LIFT) return s.left_idx == l_idx && s.m_or_d == md;
        if (k == ROPE_KIND_REV)  return s.left_idx == l_idx;
        if (k == ROPE_KIND_CAT)  return s.left_idx == l_idx && s.right_idx == r_idx;
        if (k == ROPE_KIND_POW)  return s.left_idx == l_idx && s.k_or_exp_lo == klo && s.exp_hi_or_unf == ehi;
        return true;
    }

    __host__ __device__ IN4IN_NOINLINE uint32_t alloc_rope_interned(
        uint64_t hash, uint32_t k, bool tb, uint32_t pol, bool sh_clamped, uint32_t dep,
        uint32_t l_idx, uint32_t r_idx, int32_t md, uint32_t klo, uint32_t ehi,
        int32_t lov, int32_t tsv, int32_t shv, L1Stats& st, FlatEraBuf& era
    ) const {
        uint32_t dep_c = (dep > ROPE_DEPTH_MASK) ? ROPE_DEPTH_MASK : dep;
        uint32_t kd = k | (tb ? ROPE_FLAG_TOWARDS_B : 0u) | (pol & ROPE_POL_MASK) |
                      (sh_clamped ? ROPE_FLAG_SH_CLAMPED : 0u) | (dep_c << 8);
        uint32_t first_free_hint = NULL_IDX;
        [[maybe_unused]] uint64_t first_old_hint = MEMO_EMPTY;
        if (rope_memo != nullptr) {
            uint32_t fp = memo_entry_fp(hash);
            uint32_t start = static_cast<uint32_t>(hash) & rope_memo_mask;
            for (uint32_t step = 0u; step < MEMO_MAX_PROBE; ++step) {
                uint32_t bidx = (start + step) & rope_memo_mask;
                uint64_t raw;
                if constexpr (SL) raw = rope_memo[bidx];
                else              raw = cta_atomic_load_rlx_u64(&rope_memo[bidx]);
                if (raw == MEMO_EMPTY) {
                    if (first_free_hint == NULL_IDX) {
                        first_free_hint = bidx;
                        if constexpr (!SL) first_old_hint = MEMO_EMPTY;
                    }
                    break;
                }
                if (raw == MEMO_TOMB) {
                    if (first_free_hint == NULL_IDX) {
                        first_free_hint = bidx;
                        if constexpr (!SL) first_old_hint = MEMO_TOMB;
                    }
                    continue;
                }
                if (static_cast<uint32_t>(raw >> 32) != fp) continue;
                uint32_t sidx = static_cast<uint32_t>(raw & 0xFFFFFFFFULL);
                if (try_retain_rope(sidx)) {
                    if (rope_slot_matches(sidx, hash, kd, l_idx, r_idx, md, klo, ehi)) {
                        st.rope_memo_hits += 1ULL;
                        if (k == ROPE_KIND_CAT) { era.push_rope(l_idx); era.push_rope(r_idx); }
                        else if (k == ROPE_KIND_REV || k == ROPE_KIND_LIFT || k == ROPE_KIND_POW) { era.push_rope(l_idx); }
                        return sidx;
                    }
                    era.push_rope(sidx);
                } else {
                    if constexpr (SL) {
                        rope_memo[bidx] = MEMO_TOMB;
                        if (first_free_hint == NULL_IDX) first_free_hint = bidx;
                    } else {
                        if (cta_atomic_cas_u64(&rope_memo[bidx], raw, MEMO_TOMB) == raw &&
                            first_free_hint == NULL_IDX) {
                            first_free_hint = bidx; first_old_hint = MEMO_TOMB;
                        }
                    }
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
        if constexpr (SL) {
            (void)first_old_hint;
            s.rc = 1u;
            if (rope_memo != nullptr && first_free_hint != NULL_IDX) {
                rope_memo[first_free_hint] = pack_memo_entry(hash, nidx);
                s.memo_bucket = first_free_hint;
            }
            return nidx;
        } else {
        cta_atomic_store_u32(&s.rc, 1u); // `st.release.cta` orders all prior slot & uid writes before publication!

        if (rope_memo == nullptr) return nidx;

        uint64_t packed = pack_memo_entry(hash, nidx);
        // Sprint 66F (`v13`, ported from `65F` `v0.9.0`): single-pass optimistic CAS into
        // the free bucket already found in Pass 1 -> skips entire 2nd probe on >99.9% of misses!
        if (first_free_hint != NULL_IDX &&
            cta_atomic_cas_u64(&rope_memo[first_free_hint], first_old_hint, packed) == first_old_hint) {
            cta_atomic_store_u32(&s.memo_bucket, first_free_hint);
            return nidx;
        }

        uint32_t fp = memo_entry_fp(hash);
        uint32_t start = static_cast<uint32_t>(hash) & rope_memo_mask;

        for (uint32_t retry = 0u; retry < 4u; ++retry) {
            uint32_t first_free = NULL_IDX;
            uint64_t first_old = MEMO_EMPTY;
            bool restarted = false;
            for (uint32_t step = 0u; step < MEMO_MAX_PROBE; ++step) {
                uint32_t bidx = (start + step) & rope_memo_mask;
                uint64_t raw = cta_atomic_load_u64(&rope_memo[bidx]);
                if (raw == MEMO_EMPTY) {
                    uint32_t tidx = (first_free != NULL_IDX) ? first_free : bidx;
                    uint64_t oldv = (first_free != NULL_IDX) ? first_old : MEMO_EMPTY;
                    if (cta_atomic_cas_u64(&rope_memo[tidx], oldv, packed) == oldv) {
                        cta_atomic_store_u32(&s.memo_bucket, tidx);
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
                if (cta_atomic_cas_u64(&rope_memo[first_free], first_old, packed) == first_old) {
                    cta_atomic_store_u32(&s.memo_bucket, first_free);
                    return nidx;
                }
            } else if (!restarted) {
                return nidx;
            }
        }
        return nidx;
        }
    }

    __host__ __device__ IN4IN_NOINLINE uint32_t mk_bshift(int32_t m, int32_t k, bool tb, L1Stats& st, FlatEraBuf& era) const {
        st.l1_steps += 1ULL;
        st.ctor_steps += 1ULL;
        if (k <= 0) return ROPE_ID;
        if (m == 0 && k == 1) return tb ? ROPE_DEL0_FWD : ROPE_X0;
        int32_t lov = m;
        int32_t tsv = tb ? (m + k + 1) : (m + 1);
        int32_t shv = tb ? -k : k;
        uint32_t pol = tb ? ROPE_FLAG_HAS_NEG : ROPE_FLAG_HAS_POS;
        uint64_t h = hash_bshift(m, k, tb);
        return alloc_rope_interned(
            h, ROPE_KIND_BSHIFT, tb, pol, false, 1u, 0u, 0u, m, static_cast<uint32_t>(k), 1u,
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
        int32_t lo_a = lo(a), lo_b = lo(b);
        int32_t lov = (lo_a < lo_b) ? lo_a : lo_b;
        uint32_t l0_packed = LEAD0_NONE;
        {
            uint32_t a1 = 0u, b1 = 0u, a2 = 0u, b2 = 0u;
            bool ok1 = (lo_a == lov) ? lead0_pair(a, a1, b1) : true;
            bool ok2 = (lo_b == lov) ? lead0_pair(b, a2, b2) : true;
            if (ok1 && ok2) {
                uint32_t cp = 0u, cq = 0u;
                compose_lead0(a1, b1, a2, b2, cp, cq);
                l0_packed = pack_lead0(cp, cq);
            }
        }
        int32_t tsb = saturating_sub_i32(ts(b), sh(a));
        int32_t tsv = (ts(a) > tsb) ? ts(a) : tsb;
        int64_t sh64 = static_cast<int64_t>(sh(a)) + static_cast<int64_t>(sh(b));
        bool sh_clamped = sh_is_clamped(a) || sh_is_clamped(b) ||
                          sh64 >= static_cast<int64_t>(INF_I32 / 2) ||
                          sh64 <= -static_cast<int64_t>(INF_I32 / 2);
        int32_t shv = (sh64 > INF_I32) ? INF_I32 : ((sh64 < -INF_I32) ? -INF_I32 : static_cast<int32_t>(sh64));
        uint32_t pol = pol_bits(a) | pol_bits(b);
        uint64_t h = hash_cat(a, b);
        return alloc_rope_interned(
            h, ROPE_KIND_CAT, false, pol, sh_clamped, dep, a, b, static_cast<int32_t>(l0_packed), 0u, unf,
            lov, tsv, shv, st, era
        );
    }

    // Non-recursive direct BShift * BShift combine (used by mk_lift_move / mk_rev_move on Cat(BShift, BShift))
    __host__ __device__ IN4IN_NOINLINE uint32_t mk_bshift_pair_move(
        int32_t m1, int32_t k1, bool tb1, int32_t m2, int32_t k2, bool tb2,
        L1Stats& st, FlatEraBuf& era
    ) const {
        if (m1 == m2) {
            if (tb1 == tb2) return mk_bshift(m1, k1 + k2, tb1, st, era);
            if (k1 > k2)    return mk_bshift(m1, k1 - k2, tb1, st, era);
            if (k2 > k1)    return mk_bshift(m2, k2 - k1, tb2, st, era);
            return ROPE_ID;
        }
        if (!is_sym_mode()) {
            if (!tb1 && !tb2 && m1 > m2) {
                uint32_t bl = mk_bshift(m2, k2, false, st, era);
                uint32_t br = mk_bshift(m1 + k2, k1, false, st, era);
                return mk_cat_raw_move(bl, br, st, era);
            }
            if (tb1 && tb2 && m1 >= m2 + k2 + 1) {
                uint32_t bl = mk_bshift(m2, k2, true, st, era);
                uint32_t br = mk_bshift(m1 - k2, k1, true, st, era);
                return mk_cat_raw_move(bl, br, st, era);
            }
            if (!tb1 && tb2 && m1 >= m2 + k2 + 1) {
                uint32_t bl = mk_bshift(m2, k2, true, st, era);
                uint32_t br = mk_bshift(m1 - k2, k1, false, st, era);
                return mk_cat_raw_move(bl, br, st, era);
            }
            if (tb1 && !tb2 && m1 >= m2 + 1) {
                uint32_t bl = mk_bshift(m2, k2, false, st, era);
                uint32_t br = mk_bshift(m1 + k2, k1, true, st, era);
                return mk_cat_raw_move(bl, br, st, era);
            }
        }
        uint32_t b1 = mk_bshift(m1, k1, tb1, st, era);
        uint32_t b2 = mk_bshift(m2, k2, tb2, st, era);
        return mk_cat_raw_move(b1, b2, st, era);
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
            if (k == ROPE_KIND_CAT) {
                uint32_t lc = left(r), rc = right(r);
                if (kind(lc) == ROPE_KIND_BSHIFT && kind(rc) == ROPE_KIND_BSHIFT) {
                    int32_t m1 = m_or_d(lc) + d, k1 = bshift_k(lc); bool tb1 = towards_b(lc);
                    int32_t m2 = m_or_d(rc) + d, k2 = bshift_k(rc); bool tb2 = towards_b(rc);
                    era.push_rope(r);
                    return mk_bshift_pair_move(m1, k1, tb1, m2, k2, tb2, st, era);
                }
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
            bool sh_clamped = sh_is_clamped(r);
            uint32_t pol = pol_bits(r);
            uint32_t dep = depth(r) + 1u;
            uint32_t unf = unfolded_len(r);
            uint32_t p0 = 0u, q0 = 0u;
            uint32_t l0_packed = lead0_pair(r, p0, q0) ? pack_lead0(p0, q0) : LEAD0_NONE;
            uint64_t h = hash_lift(r, d);
            return alloc_rope_interned(
                h, ROPE_KIND_LIFT, false, pol, sh_clamped, dep, r, 0u, d, l0_packed, unf,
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
            if (k == ROPE_KIND_CAT) {
                uint32_t lc = left(r), rc = right(r);
                if (kind(lc) == ROPE_KIND_BSHIFT && kind(rc) == ROPE_KIND_BSHIFT) {
                    int32_t m1 = m_or_d(rc) + lift_acc, k1 = bshift_k(rc); bool tb1 = !towards_b(rc);
                    int32_t m2 = m_or_d(lc) + lift_acc, k2 = bshift_k(lc); bool tb2 = !towards_b(lc);
                    era.push_rope(r);
                    return mk_bshift_pair_move(m1, k1, tb1, m2, k2, tb2, st, era);
                }
            }
            if (k == ROPE_KIND_LIFT) {
                uint32_t inn = retain_rope(left(r));
                lift_acc += m_or_d(r);
                era.push_rope(r);
                r = inn;
                continue;
            }
            int32_t lov = lo(r);
            int32_t tsv = saturating_add_i32(ts(r), sh(r));
            int32_t shv = -sh(r);
            bool sh_clamped = sh_is_clamped(r);
            uint32_t pol = flip_pol_bits(pol_bits(r));
            uint32_t dep = depth(r) + 1u;
            uint32_t unf = unfolded_len(r);
            uint32_t p0 = 0u, q0 = 0u;
            uint32_t l0_packed = lead0_pair(r, p0, q0) ? pack_lead0(q0, p0) : LEAD0_NONE;
            uint64_t h = hash_rev(r);
            uint32_t rev_r = alloc_rope_interned(
                h, ROPE_KIND_REV, false, pol, sh_clamped, dep, r, 0u, static_cast<int32_t>(l0_packed), 0u, unf,
                lov, tsv, shv, st, era
            );
            return (lift_acc > 0) ? mk_lift_move(rev_r, lift_acc, st, era) : rev_r;
        }
    }

    // Raw non-recursive Pow constructor (does NOT invoke try_general_conj_pow!)
    __host__ __device__ IN4IN_NOINLINE uint32_t mk_pow_raw_move(
        uint32_t base, uint64_t exp, L1Stats& st, FlatEraBuf& era
    ) const {
        int32_t lift_acc = 0;
        while (true) {
            st.l1_steps += 1ULL;
            st.ctor_steps += 1ULL;
            if (exp == 0ULL || base == ROPE_ID) {
                era.push_rope(base);
                return ROPE_ID;
            }
            if (exp == 1ULL) {
                return (lift_acc > 0) ? mk_lift_move(base, lift_acc, st, era) : base;
            }
            uint32_t bk = kind(base);
            if (bk == ROPE_KIND_BSHIFT) {
                int32_t m = m_or_d(base) + lift_acc;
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
            if (bk == ROPE_KIND_LIFT) {
                uint32_t inn = retain_rope(left(base));
                lift_acc += m_or_d(base);
                era.push_rope(base);
                base = inn;
                continue;
            }
            int32_t b_lo = lo(base), b_ts = ts(base), b_sh = sh(base);
            bool b_clamped = sh_is_clamped(base);
            uint32_t pol = pol_bits(base);
            int64_t exp_i64 = (exp > 1000000000ULL) ? 1000000000LL : static_cast<int64_t>(exp);
            int32_t shv = 0;
            bool sh_clamped = false;
            if (b_sh == 0 && !b_clamped) {
                shv = 0; sh_clamped = false;
            } else if (b_clamped) {
                int64_t s64 = static_cast<int64_t>(b_sh) * exp_i64;
                shv = (s64 > INF_I32) ? INF_I32 : ((s64 < -INF_I32) ? -INF_I32 : static_cast<int32_t>(s64));
                sh_clamped = true;
            } else {
                uint64_t abs_bsh = (b_sh < 0) ? static_cast<uint64_t>(-static_cast<int64_t>(b_sh)) : static_cast<uint64_t>(b_sh);
                if (exp < static_cast<uint64_t>(INF_I32 / 2) && abs_bsh * exp < static_cast<uint64_t>(INF_I32 / 2)) {
                    shv = static_cast<int32_t>(static_cast<int64_t>(b_sh) * static_cast<int64_t>(exp));
                    sh_clamped = false;
                } else {
                    int64_t s64 = static_cast<int64_t>(b_sh) * exp_i64;
                    shv = (s64 > INF_I32) ? INF_I32 : ((s64 < -INF_I32) ? -INF_I32 : static_cast<int32_t>(s64));
                    sh_clamped = true;
                }
            }
            int32_t tsv = b_ts;
            if (b_sh < 0) {
                int64_t t64 = static_cast<int64_t>(b_ts) + (exp_i64 - 1LL) * static_cast<int64_t>(-b_sh);
                tsv = (t64 > INF_I32) ? INF_I32 : static_cast<int32_t>(t64);
            }
            uint32_t p0 = 0u, q0 = 0u, pp = 0u, pq = 0u;
            uint32_t l0_packed = LEAD0_NONE;
            if (lead0_pair(base, p0, q0) && pow_lead0(p0, q0, exp, pp, pq)) {
                l0_packed = pack_lead0(pp, pq);
            }
            uint32_t dep = depth(base) + 1u;
            uint64_t h = hash_pow(base, exp);
            uint32_t pw = alloc_rope_interned(
                h, ROPE_KIND_POW, false, pol, sh_clamped, dep, base, 0u, static_cast<int32_t>(l0_packed),
                static_cast<uint32_t>(exp & 0xFFFFFFFFULL),
                static_cast<uint32_t>(exp >> 32),
                b_lo, tsv, shv, st, era
            );
            return (lift_acc > 0) ? mk_lift_move(pw, lift_acc, st, era) : pw;
        }
    }

    // =========================================================================
    // Stackless Structural Equality, Mirror & Free-Group Boundary-LCP Helpers
    // =========================================================================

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

    __host__ __device__ bool struct_eq_ropes_stackless(uint32_t a0, uint32_t b0, uint32_t max_budget) const {
        struct EqPair { uint32_t a; uint32_t b; uint32_t bud; };
        EqPair stk[32];
        uint32_t sp = 0u;
        stk[sp++] = EqPair{a0, b0, max_budget};
        while (sp > 0u) {
            EqPair p = stk[--sp];
            if (p.a == p.b) continue;
            if (p.bud == 0u || p.a == ROPE_ID || p.b == ROPE_ID) return false;
            uint32_t ka = kind(p.a), kb = kind(p.b);
            if (ka != kb || lo(p.a) != lo(p.b) || ts(p.a) != ts(p.b) ||
                sh(p.a) != sh(p.b) || depth(p.a) != depth(p.b)) {
                return false;
            }
            if (ka == ROPE_KIND_ID) continue;
            if (ka == ROPE_KIND_BSHIFT) {
                if (towards_b(p.a) != towards_b(p.b) || m_or_d(p.a) != m_or_d(p.b) ||
                    bshift_k(p.a) != bshift_k(p.b)) return false;
                continue;
            }
            if (ka == ROPE_KIND_REV) {
                if (sp >= 32u) return false;
                stk[sp++] = EqPair{left(p.a), left(p.b), p.bud - 1u};
            } else if (ka == ROPE_KIND_LIFT) {
                if (m_or_d(p.a) != m_or_d(p.b) || sp >= 32u) return false;
                stk[sp++] = EqPair{left(p.a), left(p.b), p.bud - 1u};
            } else if (ka == ROPE_KIND_POW) {
                if (pow_exp(p.a) != pow_exp(p.b) || sp >= 32u) return false;
                stk[sp++] = EqPair{left(p.a), left(p.b), p.bud - 1u};
            } else { // ROPE_KIND_CAT
                if (sp + 2u > 32u) return false;
                stk[sp++] = EqPair{right(p.a), right(p.b), p.bud - 1u};
                stk[sp++] = EqPair{left(p.a),  left(p.b),  p.bud - 1u};
            }
        }
        return true;
    }

    __host__ __device__ __forceinline__ bool nodes_are_mirror(
        uint32_t ia, bool ra, int32_t da, uint32_t ib, bool rb, int32_t db
    ) const {
        if (da == db) {
            if (ra != rb) {
                if (ia == ib) return true;
                if (ropes[ia].hash == ropes[ib].hash && struct_eq_ropes_stackless(ia, ib, 4u)) return true;
            } else if (is_mirror(ia, ib)) {
                return true;
            }
        }
        return cancel_memo.contains_id(rope_uid(ia), ra, da, rope_uid(ib), rb, db);
    }

    __host__ __device__ __forceinline__ void unsigned_rope_key(uint32_t r, uint64_t& out_h, bool& out_neg) const {
        bool neg = false;
        uint64_t mix_acc = 0ULL;
        for (int i = 0; i < 8; ++i) {
            if (r == ROPE_ID) { out_h = 0ULL; out_neg = neg; return; }
            uint32_t k = kind(r);
            if (k == ROPE_KIND_ID) { out_h = 0ULL; out_neg = neg; return; }
            if (k == ROPE_KIND_REV) { neg = !neg; r = left(r); continue; }
            if (k == ROPE_KIND_BSHIFT) {
                uint64_t h = hash_bshift(m_or_d(r), bshift_k(r), false);
                out_h = (mix_acc == 0ULL) ? h : mix64(h ^ mix_acc);
                out_neg = neg ^ towards_b(r);
                return;
            }
            if (k == ROPE_KIND_LIFT) {
                mix_acc = mix64(mix_acc ^ 0x11F70000ULL ^ static_cast<uint64_t>(static_cast<uint32_t>(m_or_d(r))));
                r = left(r);
                continue;
            }
            if (k == ROPE_KIND_POW) {
                mix_acc = mix64(mix_acc ^ 0x90000000ULL ^ pow_exp(r));
                r = left(r);
                continue;
            }
            uint64_t h = ropes[r].hash;
            out_h = (mix_acc == 0ULL) ? h : mix64(h ^ mix_acc);
            out_neg = neg;
            return;
        }
        uint64_t h = ropes[r].hash;
        out_h = (mix_acc == 0ULL) ? h : mix64(h ^ mix_acc);
        out_neg = neg;
    }

    __host__ __device__ __forceinline__ static uint64_t seam_prio(uint64_t ha, uint64_t hb) {
        return mix64((ha + hb) ^ (ha * (hb | 1ULL)));
    }

    __host__ __device__ uint64_t edge_atom_sym_hash_lifted(uint32_t r, bool want_right, int32_t lift_acc) const {
        for (int i = 0; i < 64; ++i) {
            if (r == ROPE_ID) return 0ULL;
            uint32_t k = kind(r);
            if (k == ROPE_KIND_ID) return 0ULL;
            if (k == ROPE_KIND_BSHIFT) {
                int32_t eff_m = static_cast<int32_t>(static_cast<uint32_t>(m_or_d(r)) + static_cast<uint32_t>(lift_acc));
                return hash_bshift(eff_m, bshift_k(r), false);
            }
            if (k == ROPE_KIND_LIFT) {
                lift_acc = static_cast<int32_t>(static_cast<uint32_t>(lift_acc) + static_cast<uint32_t>(m_or_d(r)));
                r = left(r);
            } else if (k == ROPE_KIND_REV) {
                want_right = !want_right;
                r = left(r);
            } else if (k == ROPE_KIND_CAT) {
                r = want_right ? right(r) : left(r);
            } else { // ROPE_KIND_POW
                uint64_t bh = 0ULL; bool bneg = false;
                unsigned_rope_key(left(r), bh, bneg);
                uint64_t rep = pow_exp(r);
                return mix64(
                    bh ^
                    (static_cast<uint64_t>(static_cast<uint32_t>(lift_acc)) * 0x9e3779b97f4a7c15ULL) ^
                    (rep * 0xbf58476d1ce4e5b9ULL)
                );
            }
        }
        uint64_t bh = 0ULL; bool bneg = false;
        unsigned_rope_key(r, bh, bneg);
        return mix64(bh ^ static_cast<uint64_t>(static_cast<uint32_t>(lift_acc)));
    }

    __host__ __device__ __forceinline__ uint64_t lcp_item_edge_sym_hash(const LcpItem& it, bool want_right) const {
        if (it.is_bshift) {
            return hash_bshift(it.d_or_m, it.k_or_rev, false);
        }
        if (it.rep > 1ULL) {
            uint64_t bh = 0ULL; bool bneg = false;
            unsigned_rope_key(it.idx, bh, bneg);
            return mix64(
                bh ^
                (static_cast<uint64_t>(static_cast<uint32_t>(it.d_or_m)) * 0x9e3779b97f4a7c15ULL) ^
                (it.rep * 0xbf58476d1ce4e5b9ULL)
            );
        }
        return edge_atom_sym_hash_lifted(it.idx, want_right ^ (it.k_or_rev != 0), it.d_or_m);
    }

    __host__ __device__ bool norm_lcp_item(
        uint32_t idx, bool rev, int32_t lift_d, uint64_t rep, LcpItem& out
    ) const {
        while (true) {
            if (idx == ROPE_ID || rep == 0ULL) return false;
            uint32_t k = kind(idx);
            if (k == ROPE_KIND_ID) return false;
            if (k == ROPE_KIND_REV) {
                idx = left(idx);
                rev = !rev;
            } else if (k == ROPE_KIND_LIFT) {
                int64_t nd = static_cast<int64_t>(lift_d) + static_cast<int64_t>(m_or_d(idx));
                if (nd > static_cast<int64_t>(INF_I32) || nd < -static_cast<int64_t>(INF_I32)) return false;
                lift_d = static_cast<int32_t>(nd);
                idx = left(idx);
            } else if (k == ROPE_KIND_POW) {
                uint64_t e = pow_exp(idx);
                if (e > 0ULL && rep <= (0xFFFFFFFFFFFFFFFFULL / e)) {
                    idx = left(idx);
                    rep *= e;
                } else {
                    out = LcpItem{0u, idx, lift_d, rev ? 1 : 0, rep};
                    return true;
                }
            } else if (k == ROPE_KIND_BSHIFT) {
                int64_t em = static_cast<int64_t>(m_or_d(idx)) + static_cast<int64_t>(lift_d);
                if (em > static_cast<int64_t>(INF_I32) || em < 0LL) return false;
                uint64_t bk = static_cast<uint64_t>(bshift_k(idx));
                if (bk > 0ULL && rep <= (static_cast<uint64_t>(INF_I32) / bk)) {
                    uint32_t eff_tb = (towards_b(idx) ^ rev) ? 1u : 0u;
                    out = LcpItem{1u, eff_tb, static_cast<int32_t>(em), static_cast<int32_t>(bk * rep), 0ULL};
                    return true;
                }
                out = LcpItem{0u, idx, lift_d, rev ? 1 : 0, rep};
                return true;
            } else { // ROPE_KIND_CAT
                out = LcpItem{0u, idx, lift_d, rev ? 1 : 0, rep};
                return true;
            }
        }
    }

    // Returns: 1 = expanded, 0 = not expandable, -1 = bounded stack full
    __host__ __device__ int expand_right_lcp(LcpItem* buf, uint32_t& len) const {
        if (len == 0u) return 0;
        LcpItem top = buf[len - 1u];
        if (top.is_bshift || kind(top.idx) != ROPE_KIND_CAT || top.rep > LCP_POW_UNROLL_CAP) return 0;
        if (len + 2u > LCP_SCRATCH_CAP) return -1;
        --len;
        if (top.rep > 1ULL) {
            buf[len++] = LcpItem{0u, top.idx, top.d_or_m, top.k_or_rev, top.rep - 1ULL};
        }
        uint32_t cl = left(top.idx), cr = right(top.idx);
        LcpItem it{};
        if (top.k_or_rev == 0) {
            if (norm_lcp_item(cl, false, top.d_or_m, 1ULL, it)) buf[len++] = it;
            if (norm_lcp_item(cr, false, top.d_or_m, 1ULL, it)) buf[len++] = it;
        } else {
            if (norm_lcp_item(cr, true, top.d_or_m, 1ULL, it)) buf[len++] = it;
            if (norm_lcp_item(cl, true, top.d_or_m, 1ULL, it)) buf[len++] = it;
        }
        return 1;
    }

    __host__ __device__ int expand_left_lcp(LcpItem* buf, uint32_t& len) const {
        if (len == 0u) return 0;
        LcpItem top = buf[len - 1u];
        if (top.is_bshift || kind(top.idx) != ROPE_KIND_CAT || top.rep > LCP_POW_UNROLL_CAP) return 0;
        if (len + 2u > LCP_SCRATCH_CAP) return -1;
        --len;
        if (top.rep > 1ULL) {
            buf[len++] = LcpItem{0u, top.idx, top.d_or_m, top.k_or_rev, top.rep - 1ULL};
        }
        uint32_t cl = left(top.idx), cr = right(top.idx);
        LcpItem it{};
        if (top.k_or_rev == 0) {
            if (norm_lcp_item(cr, false, top.d_or_m, 1ULL, it)) buf[len++] = it;
            if (norm_lcp_item(cl, false, top.d_or_m, 1ULL, it)) buf[len++] = it;
        } else {
            if (norm_lcp_item(cl, true, top.d_or_m, 1ULL, it)) buf[len++] = it;
            if (norm_lcp_item(cr, true, top.d_or_m, 1ULL, it)) buf[len++] = it;
        }
        return 1;
    }

    __host__ __device__ uint32_t materialize_lcp_item(const LcpItem& it, L1Stats& st, FlatEraBuf& era) const {
        if (it.is_bshift) {
            return mk_bshift(it.d_or_m, it.k_or_rev, it.idx != 0u, st, era);
        }
        uint32_t base = (it.rep > 1ULL)
            ? mk_pow_raw_move(retain_rope(it.idx), it.rep, st, era)
            : retain_rope(it.idx);
        uint32_t r = (it.k_or_rev != 0) ? mk_rev_move(base, st, era) : base;
        return (it.d_or_m > 0) ? mk_lift_move(r, it.d_or_m, st, era) : r;
    }

    // 100% Stackless Mirror-Invariant Cartesian-Tree Folder (ZERO Recursion!)
    __host__ __device__ IN4IN_NOINLINE uint32_t fold_lcp_buf_stackless(
        const LcpItem* buf, uint32_t lo_in, uint32_t hi_in, L1Stats& st, FlatEraBuf& era
    ) const {
        uint32_t n0 = hi_in - lo_in;
        if (n0 == 0u) return ROPE_ID;
        if (n0 == 1u) return materialize_lcp_item(buf[lo_in], st, era);
        if (n0 == 2u) {
            uint32_t l = materialize_lcp_item(buf[lo_in], st, era);
            uint32_t r = materialize_lcp_item(buf[lo_in + 1u], st, era);
            return mk_cat_raw_move(l, r, st, era);
        }
        FoldFrame* fstk = lcp_scratch->fold_stk;
        uint32_t*  fval = lcp_scratch->fold_vals;
        uint32_t fsp = 0u, vsp = 0u;
        fstk[fsp++] = FoldFrame{lo_in, hi_in, 0u};

        while (fsp > 0u) {
            FoldFrame f = fstk[--fsp];
            if (f.phase == 1u) {
                uint32_t r = fval[--vsp];
                uint32_t l = fval[--vsp];
                fval[vsp++] = mk_cat_raw_move(l, r, st, era);
                continue;
            }
            uint32_t n = f.hi - f.lo;
            if (n == 0u) {
                fval[vsp++] = ROPE_ID;
                continue;
            }
            if (n == 1u) {
                fval[vsp++] = materialize_lcp_item(buf[f.lo], st, era);
                continue;
            }
            if (n == 2u) {
                uint32_t l = materialize_lcp_item(buf[f.lo], st, era);
                uint32_t r = materialize_lcp_item(buf[f.lo + 1u], st, era);
                fval[vsp++] = mk_cat_raw_move(l, r, st, era);
                continue;
            }
            uint32_t num_seams = n - 1u;
            uint32_t best_off = num_seams / 2u;
            if (fsp + 3u < 252u) {
                constexpr uint32_t HALF_W = 32u;
                uint32_t scan_lo = 0u, scan_hi = num_seams;
                if (num_seams > 2u * HALF_W) {
                    uint32_t trim = (num_seams - 2u * HALF_W) / 2u;
                    scan_lo = trim;
                    scan_hi = num_seams - trim;
                }
                uint64_t best_prio = 0xFFFFFFFFFFFFFFFFULL;
                uint32_t best_inv_cd = 0xFFFFFFFFu;
                for (uint32_t off = scan_lo; off < scan_hi; ++off) {
                    uint64_t ha = lcp_item_edge_sym_hash(buf[f.lo + off], true);
                    uint64_t hb = lcp_item_edge_sym_hash(buf[f.lo + off + 1u], false);
                    uint64_t prio = seam_prio(ha, hb);
                    uint32_t other = (num_seams - 1u) - off;
                    uint32_t cd = (off < other) ? off : other;
                    uint32_t inv_cd = 0xFFFFFFFFu - cd;
                    if (prio < best_prio || (prio == best_prio && inv_cd < best_inv_cd)) {
                        best_prio = prio;
                        best_inv_cd = inv_cd;
                        best_off = off;
                    }
                }
            }
            uint32_t mid = f.lo + best_off + 1u;
            fstk[fsp++] = FoldFrame{0u, 0u, 1u};
            fstk[fsp++] = FoldFrame{mid, f.hi, 0u};
            fstk[fsp++] = FoldFrame{f.lo, mid, 0u};
        }
        return fval[0];
    }

    __host__ __device__ __forceinline__ bool lcp_item_to_cancel_val(
        const LcpItem& it, bool from_right, CancelMemoVal& out
    ) const {
        if (it.is_bshift) {
            out = CancelMemoVal{CANCEL_RES_BSHIFT, 0u, it.d_or_m, it.k_or_rev, 0ULL, 0ULL, it.idx != 0u, from_right};
            return true;
        }
        uint64_t uid = rope_uid(it.idx);
        if (uid == 0ULL && it.idx != ROPE_ID) return false;
        out = CancelMemoVal{CANCEL_RES_NODE, it.idx, it.d_or_m, 0, uid, it.rep, it.k_or_rev != 0, from_right};
        return true;
    }

    // Stackless Generalized Conjugate-Power Fold: `(U * M * U^{-1})^e == U * M^e * U^{-1}`
    // Returns true if folded: sets `out_u`, `out_mid`, `out_u_inv` (all +1 RC; if `out_mid == ROPE_ID`, result is `ROPE_ID`!).
    __host__ __device__ IN4IN_NOINLINE bool try_general_conj_pow(
        uint32_t base, uint32_t& out_u, uint32_t& out_mid, uint32_t& out_u_inv,
        L1Stats& st, FlatEraBuf& era
    ) const {
        if (lcp_scratch == nullptr || lcp_scratch->in_use != 0u || kind(base) != ROPE_KIND_CAT) return false;
        lcp_scratch->in_use = 1u;
        LcpItem* ls     = lcp_scratch->ls;
        LcpItem* rs     = lcp_scratch->rs;
        LcpItem* conj_u = lcp_scratch->conj_u;
        LcpItem* out_l  = lcp_scratch->out_l;
        uint32_t ls_len = 0u, rs_len = 0u, conj_len = 0u, out_len = 0u;

        LcpItem it{};
        if (norm_lcp_item(left(base),  false, 0, 1ULL, it)) ls[ls_len++] = it;
        if (norm_lcp_item(right(base), false, 0, 1ULL, it)) rs[rs_len++] = it;

        uint32_t steps = 0u;
        bool aborted = false;

        while (ls_len > 0u && rs_len > 0u) {
            ++steps;
            uint32_t limit = (conj_len == 0u) ? 256u : 8192u;
            if (steps > limit) break;
            LcpItem tl = ls[ls_len - 1u];
            LcpItem tr = rs[rs_len - 1u];

            if (tl.is_bshift && tr.is_bshift) {
                if (tl.d_or_m == tr.d_or_m && tl.idx != tr.idx) {
                    int32_t c = (tl.k_or_rev < tr.k_or_rev) ? tl.k_or_rev : tr.k_or_rev;
                    if (conj_len >= LCP_SCRATCH_CAP) { aborted = true; break; }
                    conj_u[conj_len++] = LcpItem{1u, tl.idx, tl.d_or_m, c, 0ULL};
                    --ls_len; --rs_len;
                    if (tl.k_or_rev > c) ls[ls_len++] = LcpItem{1u, tl.idx, tl.d_or_m, tl.k_or_rev - c, 0ULL};
                    if (tr.k_or_rev > c) rs[rs_len++] = LcpItem{1u, tr.idx, tr.d_or_m, tr.k_or_rev - c, 0ULL};
                    continue;
                }
                break;
            } else if (!tl.is_bshift && !tr.is_bshift) {
                if (nodes_are_mirror(tl.idx, tl.k_or_rev != 0, tl.d_or_m,
                                     tr.idx, tr.k_or_rev != 0, tr.d_or_m)) {
                    uint64_t c = (tl.rep < tr.rep) ? tl.rep : tr.rep;
                    if (conj_len >= LCP_SCRATCH_CAP) { aborted = true; break; }
                    conj_u[conj_len++] = LcpItem{0u, tl.idx, tl.d_or_m, tl.k_or_rev, c};
                    --ls_len; --rs_len;
                    if (tl.rep > c) ls[ls_len++] = LcpItem{0u, tl.idx, tl.d_or_m, tl.k_or_rev, tl.rep - c};
                    if (tr.rep > c) rs[rs_len++] = LcpItem{0u, tr.idx, tr.d_or_m, tr.k_or_rev, tr.rep - c};
                    continue;
                }
                uint32_t ka = kind(tl.idx), kb = kind(tr.idx);
                if (ka == ROPE_KIND_CAT && (kb != ROPE_KIND_CAT || depth(tl.idx) >= depth(tr.idx))) {
                    int er = expand_left_lcp(ls, ls_len);
                    if (er == 1) continue;
                    if (er < 0) { aborted = true; break; }
                }
                if (kb == ROPE_KIND_CAT) {
                    int er = expand_right_lcp(rs, rs_len);
                    if (er == 1) continue;
                    if (er < 0) { aborted = true; break; }
                }
                break;
            } else if (!tl.is_bshift && tr.is_bshift) {
                int er = expand_left_lcp(ls, ls_len);
                if (er == 1) continue;
                if (er < 0) aborted = true;
                break;
            } else {
                int er = expand_right_lcp(rs, rs_len);
                if (er == 1) continue;
                if (er < 0) aborted = true;
                break;
            }
        }

        if (aborted || conj_len == 0u || (ls_len + rs_len) > LCP_SCRATCH_CAP) {
            lcp_scratch->in_use = 0u;
            return false;
        }
        for (uint32_t i = ls_len; i > 0u; --i) out_l[out_len++] = ls[i - 1u];
        for (uint32_t i = 0u; i < rs_len; ++i) out_l[out_len++] = rs[i];

        st.conj_pow_folds += 1ULL;
        if (mode_ctrl != nullptr &&
            cta_atomic_load_u32(&mode_ctrl->lcp_mode) == LCP_MODE_LAZY &&
            cta_atomic_load_u32(&mode_ctrl->exp_bit_regime) == 0u &&
            cta_atomic_load_u32(&rope_ctrl->live) < 4096u) {
            if (cta_atomic_exch_u32(&mode_ctrl->deep_lcp_active, 1u) == 0u) {
                st.lazy_lcp_triggers += 1ULL;
            }
        }
        uint32_t mid = fold_lcp_buf_stackless(out_l, 0u, out_len, st, era);
        if (mid == ROPE_ID) {
            lcp_scratch->in_use = 0u;
            out_u = ROPE_ID; out_mid = ROPE_ID; out_u_inv = ROPE_ID;
            return true;
        }
        uint32_t u_rope = fold_lcp_buf_stackless(conj_u, 0u, conj_len, st, era);
        lcp_scratch->in_use = 0u;
        out_u = u_rope;
        out_mid = mid;
        out_u_inv = mk_rev_move(retain_rope(u_rope), st, era);
        return true;
    }

    // Stackless Mirror-Aware Free-Group Boundary-LCP + `CtlCancelTable` (ZERO Recursion!)
    // Returns true if cancellation occurred; sets `out_left` and `out_right` (+1 RC each).
    __host__ __device__ IN4IN_NOINLINE bool try_boundary_lcp_cat(
        uint32_t ai, uint32_t bi, uint32_t probe_limit,
        uint32_t& out_left, uint32_t& out_right,
        L1Stats& st, FlatEraBuf& era
    ) const {
        if (lcp_scratch == nullptr || lcp_scratch->in_use != 0u) return false;
        lcp_scratch->in_use = 1u;
        st.lcp_calls += 1ULL;

        LcpItem* ls    = lcp_scratch->ls;
        LcpItem* rs    = lcp_scratch->rs;
        LcpItem* out_l = lcp_scratch->out_l;
        LcpItem* out_r = lcp_scratch->out_r;
        uint32_t ls_len = 0u, rs_len = 0u;

        LcpItem init_it{};
        if (norm_lcp_item(ai, false, 0, 1ULL, init_it)) ls[ls_len++] = init_it;
        if (norm_lcp_item(bi, false, 0, 1ULL, init_it)) rs[rs_len++] = init_it;

        struct CancelMark {
            uint64_t ua;
            uint64_t ub;
            int32_t  da;
            int32_t  db;
            uint32_t ls_below;
            uint32_t rs_below;
            uint32_t canc_at_push;
            uint32_t rflags; // bit0=ra, bit1=rb
        };
        CancelMark marks[128];
        uint32_t marks_len = 0u;
        uint32_t pinned_nodes[128];
        uint32_t pinned_len = 0u;

        uint32_t cancelled = 0u;
        uint32_t steps = 0u;
        bool aborted = false;

        auto flush_marks = [&]() {
            while (marks_len > 0u) {
                const CancelMark& mk = marks[marks_len - 1u];
                bool ra = (mk.rflags & 1u) != 0u;
                bool rb = (mk.rflags & 2u) != 0u;
                if (ls_len == mk.ls_below && rs_len == mk.rs_below) {
                    if (cancelled > mk.canc_at_push) {
                        CancelMemoVal v{CANCEL_RES_ID, 0u, 0, 0, 0ULL, 0ULL, false, false};
                        cancel_memo.insert_pair(mk.ua, ra, mk.da, mk.ub, rb, mk.db, v);
                    }
                    --marks_len;
                } else if (ls_len == mk.ls_below + 1u && rs_len == mk.rs_below) {
                    if (cancelled > mk.canc_at_push) {
                        CancelMemoVal v{};
                        if (lcp_item_to_cancel_val(ls[mk.ls_below], false, v)) {
                            cancel_memo.insert_pair(mk.ua, ra, mk.da, mk.ub, rb, mk.db, v);
                        }
                    }
                    --marks_len;
                } else if (ls_len == mk.ls_below && rs_len == mk.rs_below + 1u) {
                    if (cancelled > mk.canc_at_push) {
                        CancelMemoVal v{};
                        if (lcp_item_to_cancel_val(rs[mk.rs_below], true, v)) {
                            cancel_memo.insert_pair(mk.ua, ra, mk.da, mk.ub, rb, mk.db, v);
                        }
                    }
                    --marks_len;
                } else if (ls_len <= mk.ls_below || rs_len <= mk.rs_below) {
                    --marks_len;
                } else {
                    break;
                }
            }
        };

        while (ls_len > 0u && rs_len > 0u) {
            flush_marks();
            ++steps;
            uint32_t limit = (cancelled == 0u) ? probe_limit : LCP_CANCEL_MAX_STEPS;
            if (steps > limit) break;

            LcpItem tl = ls[ls_len - 1u];
            LcpItem tr = rs[rs_len - 1u];

            if (tl.is_bshift && tr.is_bshift) {
                int32_t ma = tl.d_or_m, ka = tl.k_or_rev; bool tba = (tl.idx != 0u);
                int32_t mb = tr.d_or_m, kb = tr.k_or_rev; bool tbb = (tr.idx != 0u);
                if (ma == mb && tba != tbb) {
                    int32_t c = (ka < kb) ? ka : kb;
                    --ls_len; --rs_len;
                    if (ka > c) ls[ls_len++] = LcpItem{1u, tl.idx, ma, ka - c, 0ULL};
                    if (kb > c) rs[rs_len++] = LcpItem{1u, tr.idx, mb, kb - c, 0ULL};
                    ++cancelled;
                    continue;
                }
                // 2-leaf Thompson-commuted inverse-pair cancellation
                if (tba != tbb) {
                    bool tc = false;
                    if (ls_len >= 2u && ls[ls_len - 2u].is_bshift) {
                        LcpItem lp = ls[ls_len - 2u];
                        int32_t mp = lp.d_or_m, kp = lp.k_or_rev; bool tbp = (lp.idx != 0u);
                        if (mp == mb && tbp != tbb) {
                            int32_t c = (kp < kb) ? kp : kb;
                            if ((!tba && tbb && ma >= mb + c + 1) || (tba && !tbb && ma >= mb + 1)) {
                                int32_t new_ma = (!tba) ? (ma - c) : (ma + c);
                                uint32_t touched = ls_len - 2u;
                                while (marks_len > 0u && marks[marks_len - 1u].ls_below > touched) --marks_len;
                                ls_len -= 2u;
                                --rs_len;
                                if (kp > c) ls[ls_len++] = LcpItem{1u, lp.idx, mp, kp - c, 0ULL};
                                ls[ls_len++] = LcpItem{1u, tl.idx, new_ma, ka, 0ULL};
                                if (kb > c) rs[rs_len++] = LcpItem{1u, tr.idx, mb, kb - c, 0ULL};
                                tc = true;
                            }
                        }
                    }
                    if (!tc && rs_len >= 2u && rs[rs_len - 2u].is_bshift) {
                        LcpItem rn = rs[rs_len - 2u];
                        int32_t mn = rn.d_or_m, kn = rn.k_or_rev; bool tbn = (rn.idx != 0u);
                        if (tbn != tba) {
                            int32_t c = (ka < kn) ? ka : kn;
                            bool ok_neg = !tba && tbb && (ma >= mb + kb + 1) && (mn == ma - kb);
                            bool ok_pos = tba && !tbb && (ma >= mb + 1) && (mn == ma + kb);
                            if (ok_neg || ok_pos) {
                                uint32_t touched = rs_len - 2u;
                                while (marks_len > 0u && marks[marks_len - 1u].rs_below > touched) --marks_len;
                                --ls_len;
                                rs_len -= 2u;
                                if (ka > c) ls[ls_len++] = LcpItem{1u, tl.idx, ma, ka - c, 0ULL};
                                if (kn > c) rs[rs_len++] = LcpItem{1u, rn.idx, mn, kn - c, 0ULL};
                                rs[rs_len++] = LcpItem{1u, tr.idx, mb, kb, 0ULL};
                                tc = true;
                            }
                        }
                    }
                    if (tc) { ++cancelled; continue; }
                }
                break;
            } else if (!tl.is_bshift && !tr.is_bshift) {
                uint32_t ia = tl.idx, ib = tr.idx;
                bool ra = (tl.k_or_rev != 0), rb = (tr.k_or_rev != 0);
                int32_t da = tl.d_or_m, db = tr.d_or_m;
                uint64_t ea = tl.rep, eb = tr.rep;
                uint32_t ka = kind(ia), kb = kind(ib);
                uint64_t ua = rope_uid(ia), ub = rope_uid(ib);

                bool mirrored = false;
                if (da == db && ra != rb) {
                    mirrored = (ia == ib) || (ropes[ia].hash == ropes[ib].hash && struct_eq_ropes_stackless(ia, ib, 4u));
                } else if (da == db) {
                    mirrored = (ka != ROPE_KIND_CAT && kb != ROPE_KIND_CAT && is_mirror(ia, ib));
                }
                if (mirrored) {
                    uint64_t c = (ea < eb) ? ea : eb;
                    --ls_len; --rs_len;
                    if (ea > c) ls[ls_len++] = LcpItem{0u, ia, da, tl.k_or_rev, ea - c};
                    if (eb > c) rs[rs_len++] = LcpItem{0u, ib, db, tr.k_or_rev, eb - c};
                    ++cancelled;
                    continue;
                }

                // O(1) sub-DAG reduction cache hit in `CtlCancelTable`!
                CancelMemoVal mval{};
                if (cancel_memo.get(ua, ra, da, ub, rb, db, mval)) {
                    if (mval.kind == CANCEL_RES_ID) {
                        uint64_t c = (ea < eb) ? ea : eb;
                        --ls_len; --rs_len;
                        if (ea > c) ls[ls_len++] = LcpItem{0u, ia, da, tl.k_or_rev, ea - c};
                        if (eb > c) rs[rs_len++] = LcpItem{0u, ib, db, tr.k_or_rev, eb - c};
                        ++cancelled;
                        st.sym_canon_folds += 1ULL;
                        continue;
                    }
                    if (mval.kind == CANCEL_RES_BSHIFT && ea == 1ULL && eb == 1ULL) {
                        --ls_len; --rs_len;
                        LcpItem item{1u, mval.flag ? 1u : 0u, mval.m_or_ld, mval.k, 0ULL};
                        if (mval.from_right) rs[rs_len++] = item;
                        else                 ls[ls_len++] = item;
                        ++cancelled;
                        st.sym_canon_folds += 1ULL;
                        continue;
                    }
                    if (mval.kind == CANCEL_RES_NODE && ea == 1ULL && eb == 1ULL && pinned_len < 128u) {
                        if (mval.idx < 3u) {
                            if (mval.idx != ROPE_ID) {
                                --ls_len; --rs_len;
                                LcpItem nit{};
                                if (norm_lcp_item(mval.idx, mval.flag, mval.m_or_ld, mval.rep, nit)) {
                                    if (mval.from_right) rs[rs_len++] = nit;
                                    else                 ls[ls_len++] = nit;
                                }
                                ++cancelled;
                                st.sym_canon_folds += 1ULL;
                                continue;
                            }
                        } else if (try_retain_rope(mval.idx)) {
                            if (rope_uid(mval.idx) == mval.uid) {
                                pinned_nodes[pinned_len++] = mval.idx;
                                --ls_len; --rs_len;
                                LcpItem nit{};
                                if (norm_lcp_item(mval.idx, mval.flag, mval.m_or_ld, mval.rep, nit)) {
                                    if (mval.from_right) rs[rs_len++] = nit;
                                    else                 ls[ls_len++] = nit;
                                }
                                ++cancelled;
                                st.sym_canon_folds += 1ULL;
                                continue;
                            } else {
                                era.push_rope(mval.idx);
                            }
                        }
                    }
                }

                if (ea == 1ULL && eb == 1ULL && (ka == ROPE_KIND_CAT || kb == ROPE_KIND_CAT) && marks_len < 128u) {
                    uint32_t lb = ls_len - 1u, rb_l = rs_len - 1u;
                    bool dup_m = (marks_len > 0u && marks[marks_len - 1u].ls_below == lb && marks[marks_len - 1u].rs_below == rb_l);
                    if (!dup_m) {
                        marks[marks_len++] = CancelMark{
                            ua, ub, da, db, lb, rb_l, cancelled,
                            (ra ? 1u : 0u) | (rb ? 2u : 0u)
                        };
                    }
                }

                if (ka == ROPE_KIND_CAT && (kb != ROPE_KIND_CAT || depth(ia) >= depth(ib))) {
                    int er = expand_right_lcp(ls, ls_len);
                    if (er == 1) continue;
                    if (er < 0) { aborted = true; break; }
                }
                if (kb == ROPE_KIND_CAT) {
                    int er = expand_left_lcp(rs, rs_len);
                    if (er == 1) continue;
                    if (er < 0) { aborted = true; break; }
                }
                break;
            } else if (!tl.is_bshift && tr.is_bshift) {
                int er = expand_right_lcp(ls, ls_len);
                if (er == 1) continue;
                if (er < 0) aborted = true;
                break;
            } else {
                int er = expand_left_lcp(rs, rs_len);
                if (er == 1) continue;
                if (er < 0) aborted = true;
                break;
            }
        }

        flush_marks();
        if (!aborted && cancelled > 0u) {
            uint64_t ua = rope_uid(ai), ub = rope_uid(bi);
            if (ls_len == 0u && rs_len == 0u) {
                CancelMemoVal v{CANCEL_RES_ID, 0u, 0, 0, 0ULL, 0ULL, false, false};
                cancel_memo.insert_pair(ua, false, 0, ub, false, 0, v);
            } else if (ls_len == 1u && rs_len == 0u) {
                CancelMemoVal v{};
                if (lcp_item_to_cancel_val(ls[0], false, v)) {
                    cancel_memo.insert_pair(ua, false, 0, ub, false, 0, v);
                }
            } else if (ls_len == 0u && rs_len == 1u) {
                CancelMemoVal v{};
                if (lcp_item_to_cancel_val(rs[0], true, v)) {
                    cancel_memo.insert_pair(ua, false, 0, ub, false, 0, v);
                }
            }
        }

        if (aborted || cancelled == 0u || ls_len > LCP_SCRATCH_CAP || rs_len > LCP_SCRATCH_CAP) {
            for (uint32_t i = 0u; i < pinned_len; ++i) era.push_rope(pinned_nodes[i]);
            lcp_scratch->in_use = 0u;
            return false;
        }

        st.lcp_cancels += static_cast<uint64_t>(cancelled);

        // Post-cancel same-base power / same-sign BShift merge right at the exposed seam
        while (ls_len > 0u && rs_len > 0u) {
            LcpItem tl = ls[ls_len - 1u];
            LcpItem tr = rs[rs_len - 1u];
            if (tl.is_bshift && tr.is_bshift && tl.d_or_m == tr.d_or_m && tl.idx == tr.idx) {
                int64_t nk = static_cast<int64_t>(tl.k_or_rev) + static_cast<int64_t>(tr.k_or_rev);
                if (nk <= static_cast<int64_t>(INF_I32)) {
                    --ls_len; --rs_len;
                    ls[ls_len++] = LcpItem{1u, tl.idx, tl.d_or_m, static_cast<int32_t>(nk), 0ULL};
                    continue;
                }
                break;
            }
            if (!tl.is_bshift && !tr.is_bshift && tl.k_or_rev == tr.k_or_rev && tl.d_or_m == tr.d_or_m &&
                (tl.idx == tr.idx ||
                 (ropes[tl.idx].hash == ropes[tr.idx].hash && depth(tl.idx) <= 6u &&
                  struct_eq_ropes_stackless(tl.idx, tr.idx, 4u)))) {
                if (tl.rep <= (0xFFFFFFFFFFFFFFFFULL - tr.rep)) {
                    --ls_len; --rs_len;
                    ls[ls_len++] = LcpItem{0u, tl.idx, tl.d_or_m, tl.k_or_rev, tl.rep + tr.rep};
                    st.pow_coalesces += 1ULL;
                    continue;
                }
                break;
            }
            break;
        }

        for (uint32_t i = 0u; i < ls_len; ++i) out_l[i] = ls[i];
        for (uint32_t i = 0u; i < rs_len; ++i) out_r[i] = rs[rs_len - 1u - i];
        out_left  = fold_lcp_buf_stackless(out_l, 0u, ls_len, st, era);
        out_right = fold_lcp_buf_stackless(out_r, 0u, rs_len, st, era);
        for (uint32_t i = 0u; i < pinned_len; ++i) era.push_rope(pinned_nodes[i]);
        lcp_scratch->in_use = 0u;
        return true;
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

    // Matches a foldable power pair without recursively calling mk_cat:
    // returns true and populates (base_owned, exp, rev) or sets base_owned = ROPE_ID when exact cancel.
    __host__ __device__ bool match_fold_pow_pair(
        uint32_t a, uint32_t b, bool allow_struct,
        uint32_t& out_base, uint64_t& out_exp, bool& out_rev, L1Stats& st
    ) const {
        uint32_t ba, bb;
        uint64_t ea, eb;
        bool ra, rb;
        decompose_pow(a, ba, ea, ra);
        decompose_pow(b, bb, eb, rb);
        bool same_base = (ba == bb) ||
            (allow_struct && ropes[ba].hash == ropes[bb].hash && depth(ba) <= 6u &&
             struct_eq_ropes_stackless(ba, bb, 4u));
        if (same_base) {
            if (ra == rb) {
                if (ea <= (0xFFFFFFFFFFFFFFFFULL - eb)) {
                    st.pow_coalesces += 1ULL;
                    out_base = retain_rope(ba); out_exp = ea + eb; out_rev = ra;
                    return true;
                }
            } else {
                st.pow_coalesces += 1ULL;
                if (ea == eb) { out_base = ROPE_ID; out_exp = 0ULL; out_rev = false; return true; }
                if (ea > eb)  { out_base = retain_rope(ba); out_exp = ea - eb; out_rev = ra; return true; }
                out_base = retain_rope(bb); out_exp = eb - ea; out_rev = rb;
                return true;
            }
        } else if (!ra && !rb && is_mirror(ba, bb)) {
            st.pow_coalesces += 1ULL;
            if (ea == eb) { out_base = ROPE_ID; out_exp = 0ULL; out_rev = false; return true; }
            if (ea > eb)  { out_base = retain_rope(ba); out_exp = ea - eb; out_rev = false; return true; }
            out_base = retain_rope(bb); out_exp = eb - ea; out_rev = false;
            return true;
        }
        return false;
    }

    __host__ __device__ __forceinline__ bool edge_bshift(
        uint32_t r, bool want_right, int32_t& out_m, int32_t& out_k, bool& out_tb
    ) const {
        int32_t lift_acc = 0;
        bool rev_acc = false;
        for (int i = 0; i < 5; ++i) {
            uint32_t k = kind(r);
            if (k == ROPE_KIND_BSHIFT) {
                out_m = m_or_d(r) + lift_acc;
                out_k = bshift_k(r);
                out_tb = rev_acc ? !towards_b(r) : towards_b(r);
                return true;
            }
            if (k == ROPE_KIND_LIFT) {
                lift_acc += m_or_d(r);
                r = left(r);
            } else if (k == ROPE_KIND_REV) {
                rev_acc = !rev_acc;
                want_right = !want_right;
                r = left(r);
            } else if (k == ROPE_KIND_CAT) {
                r = want_right ? right(r) : left(r);
            } else {
                return false;
            }
        }
        return false;
    }

    __host__ __device__ __forceinline__ static bool bshifts_interact(
        int32_t m1, bool tb1, int32_t m2, int32_t k2, bool tb2
    ) {
        if (m1 == m2) return true;
        if (!tb1 && !tb2 && m1 > m2) return true;
        if (tb1 && tb2 && m1 >= m2 + k2 + 1) return true;
        if (!tb1 && tb2 && m1 >= m2 + k2 + 1) return true;
        if (tb1 && !tb2 && m1 >= m2 + 1) return true;
        return false;
    }

    // =========================================================================
    // 100% Stackless Iterative `mk_cat_move` (with `CtlCancelTable`, LCP & `COP_POW`!)
    // Consumes owned `a_in` and `b_in` (+1 RC each), returns owned (+1 RC).
    // =========================================================================

    __host__ __device__ IN4IN_NOINLINE uint32_t mk_cat_move(
        uint32_t a_in, uint32_t b_in, L1Stats& st, FlatEraBuf& era,
        CatOp* ops, uint32_t* vals, int32_t init_cdepth = 0
    ) const {
        constexpr uint32_t OP_SAFE_LIM = CAT_OP_STACK_CAP - 12u;
        uint32_t vsp = 0u;
        uint32_t osp = 0u;
        vals[vsp++] = a_in;
        vals[vsp++] = b_in;
        ops[osp++] = CatOp{COP_CAT, init_cdepth, 0ULL};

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
            if (op.kind == COP_AVL_JOIN_R) {
                uint32_t nr = vals[--vsp];
                uint32_t al = vals[--vsp];
                uint32_t dnr = eff_depth(nr), dal = eff_depth(al);
                if (dnr > dal + 1u && unfolded_len(nr) <= 4u * (dnr > 0u ? dnr : 1u)) {
                    uint32_t nrl = 0u, nrr = 0u;
                    if (peel_cat(nr, nrl, nrr, st, era)) {
                        uint32_t t = mk_cat_raw_move(al, nrl, st, era);
                        uint32_t res = mk_cat_raw_move(t, nrr, st, era);
                        era.push_rope(nr);
                        vals[vsp++] = res;
                        continue;
                    }
                }
                vals[vsp++] = mk_cat_raw_move(al, nr, st, era);
                continue;
            }
            if (op.kind == COP_AVL_JOIN_L) {
                uint32_t br = vals[--vsp];
                uint32_t nl = vals[--vsp];
                uint32_t dnl = eff_depth(nl), dbr = eff_depth(br);
                if (dnl > dbr + 1u && unfolded_len(nl) <= 4u * (dnl > 0u ? dnl : 1u)) {
                    uint32_t nll = 0u, nlr = 0u;
                    if (peel_cat(nl, nll, nlr, st, era)) {
                        uint32_t t = mk_cat_raw_move(nlr, br, st, era);
                        uint32_t res = mk_cat_raw_move(nll, t, st, era);
                        era.push_rope(nl);
                        vals[vsp++] = res;
                        continue;
                    }
                }
                vals[vsp++] = mk_cat_raw_move(nl, br, st, era);
                continue;
            }
            if (op.kind == COP_POW) {
                uint32_t base = vals[--vsp];
                uint64_t exp = op.arg64;
                if (exp == 0ULL || base == ROPE_ID) {
                    era.push_rope(base);
                    vals[vsp++] = ROPE_ID;
                    continue;
                }
                if (exp == 1ULL) {
                    vals[vsp++] = base;
                    continue;
                }
                if (kind(base) == ROPE_KIND_CAT &&
                    mode_ctrl != nullptr &&
                    cta_atomic_load_u32(&mode_ctrl->lcp_mode) != LCP_MODE_OFF &&
                    pol_bits(base) == ROPE_POL_MASK &&
                    depth(base) >= 2u &&
                    osp + 5u < OP_SAFE_LIM && vsp + 3u < OP_SAFE_LIM) {
                    uint32_t u_r = ROPE_ID, mid_r = ROPE_ID, u_inv = ROPE_ID;
                    if (try_general_conj_pow(base, u_r, mid_r, u_inv, st, era)) {
                        era.push_rope(base);
                        if (mid_r == ROPE_ID) {
                            vals[vsp++] = ROPE_ID;
                        } else {
                            // Evaluate: mk_cat(mk_cat(u_r, mk_pow(mid_r, exp), 1), u_inv, 1)
                            vals[vsp++] = u_r;
                            vals[vsp++] = mid_r;
                            ops[osp++] = CatOp{COP_CAT, 1, 0ULL};
                            ops[osp++] = CatOp{COP_PUSH_VAL, static_cast<int32_t>(u_inv), 0ULL};
                            ops[osp++] = CatOp{COP_CAT, 1, 0ULL};
                            ops[osp++] = CatOp{COP_POW, 0, exp};
                        }
                        continue;
                    }
                }
                vals[vsp++] = mk_pow_raw_move(base, exp, st, era);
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

            bool sym_mode = is_sym_mode();

            // Breakthrough 3: O(1) `CtlCancelTable` fast-path at `mk_cat` entry!
            if (sym_mode) {
                CancelMemoVal mval{};
                if (cancel_memo.get(rope_uid(a), false, 0, rope_uid(b), false, 0, mval)) {
                    if (mval.kind == CANCEL_RES_ID) {
                        st.sym_canon_folds += 1ULL;
                        era.push_rope(a); era.push_rope(b);
                        vals[vsp++] = ROPE_ID;
                        continue;
                    }
                    if (mval.kind == CANCEL_RES_BSHIFT) {
                        st.sym_canon_folds += 1ULL;
                        era.push_rope(a); era.push_rope(b);
                        vals[vsp++] = mk_bshift(mval.m_or_ld, mval.k, mval.flag, st, era);
                        continue;
                    }
                    if (mval.kind == CANCEL_RES_NODE) {
                        if (mval.idx < 3u || try_retain_rope(mval.idx)) {
                            if (mval.idx < 3u || rope_uid(mval.idx) == mval.uid) {
                                st.sym_canon_folds += 1ULL;
                                era.push_rope(a); era.push_rope(b);
                                uint32_t base = (mval.rep > 1ULL)
                                    ? mk_pow_raw_move(mval.idx, mval.rep, st, era)
                                    : mval.idx;
                                uint32_t rr = mval.flag ? mk_rev_move(base, st, era) : base;
                                vals[vsp++] = (mval.m_or_ld > 0) ? mk_lift_move(rr, mval.m_or_ld, st, era) : rr;
                                continue;
                            } else {
                                era.push_rope(mval.idx);
                            }
                        }
                    }
                }
            }

            // Direct BShift * BShift merge, cancel, (and Thompson shifts when !sym_mode)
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
                if (!sym_mode) {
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
            }

            // Pow folding & mirror cancel (dispatches via COP_POW so conj-pow runs cleanly!)
            if (osp + 3u < OP_SAFE_LIM) {
                uint32_t pb = ROPE_ID; uint64_t pe = 0ULL; bool pr = false;
                if (match_fold_pow_pair(a, b, sym_mode, pb, pe, pr, st)) {
                    era.push_rope(a); era.push_rope(b);
                    if (pb == ROPE_ID || pe == 0ULL) {
                        vals[vsp++] = ROPE_ID;
                    } else {
                        vals[vsp++] = pb;
                        if (pr) ops[osp++] = CatOp{COP_REV, 0, 0ULL};
                        ops[osp++] = CatOp{COP_POW, 0, pe};
                    }
                    continue;
                }
            }

            // Breakthrough 3: Deep Free-Group Boundary-LCP BEFORE asymmetric Thompson rewrites!
            if (sym_mode && cdepth < 4 && osp + 3u < OP_SAFE_LIM && vsp + 3u < OP_SAFE_LIM &&
                ((pol_bits(a) | pol_bits(b)) == ROPE_POL_MASK) &&
                ((depth(a) >= 2u) || (depth(b) >= 2u))) {
                uint32_t lcp_l = ROPE_ID, lcp_r = ROPE_ID;
                if (try_boundary_lcp_cat(a, b, LCP_ACTIVE_PROBE_STEPS, lcp_l, lcp_r, st, era)) {
                    era.push_rope(a); era.push_rope(b);
                    if (lcp_l == ROPE_ID) {
                        vals[vsp++] = lcp_r;
                    } else if (lcp_r == ROPE_ID) {
                        vals[vsp++] = lcp_l;
                    } else {
                        vals[vsp++] = lcp_l;
                        vals[vsp++] = lcp_r;
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1, 0ULL};
                    }
                    continue;
                }
            }

            // Universal Thompson T1/T2
            if (cdepth < 8 && osp + 4u < OP_SAFE_LIM && vsp + 4u < OP_SAFE_LIM) {
                bool is_t1 = false; uint32_t inn = 0u; int32_t new_d = 0, bk = 0;
                if (match_universal_thompson(a, b, is_t1, inn, new_d, bk)) {
                    era.push_rope(a); era.push_rope(b);
                    uint32_t shifted = mk_lift_move(inn, new_d, st, era);
                    uint32_t x0 = mk_bshift(0, bk, is_t1, st, era);
                    if (is_t1) { vals[vsp++] = x0; vals[vsp++] = shifted; }
                    else       { vals[vsp++] = shifted; vals[vsp++] = x0; }
                    ops[osp++] = CatOp{COP_CAT, cdepth + 1, 0ULL};
                    continue;
                }
            }

            // General Lift * BShift -> BShift * Lift (only when !sym_mode)
            if (!sym_mode && kind(a) == ROPE_KIND_LIFT && kind(b) == ROPE_KIND_BSHIFT &&
                cdepth < 8 && osp + 4u < OP_SAFE_LIM) {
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
                    ops[osp++] = CatOp{COP_CAT, cdepth + 1, 0ULL};
                    continue;
                }
            }

            // Lift * Lift fusion (small OR same-d Pow/mirror coalescing)
            if (kind(a) == ROPE_KIND_LIFT && kind(b) == ROPE_KIND_LIFT &&
                cdepth < 8 && osp + 4u < OP_SAFE_LIM) {
                int32_t d1 = m_or_d(a), d2 = m_or_d(b);
                uint32_t al_raw = left(a), bl_raw = left(b);
                bool small = !sym_mode && (unfolded_len(a) <= 4u && unfolded_len(b) <= 4u);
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
                        ops[osp++] = CatOp{COP_LIFT, d1, 0ULL};
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1, 0ULL};
                    } else if (d1 > d2) {
                        uint32_t la = mk_lift_move(al, d1 - d2, st, era);
                        vals[vsp++] = la; vals[vsp++] = bl;
                        ops[osp++] = CatOp{COP_LIFT, d2, 0ULL};
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1, 0ULL};
                    } else {
                        uint32_t lb = mk_lift_move(bl, d2 - d1, st, era);
                        vals[vsp++] = al; vals[vsp++] = lb;
                        ops[osp++] = CatOp{COP_LIFT, d1, 0ULL};
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1, 0ULL};
                    }
                    continue;
                }
            }

            // Boundary seam cancellation + Universal Thompson boundary peeling
            if (cdepth < 8 && osp + 8u < OP_SAFE_LIM && vsp + 6u < OP_SAFE_LIM) {
                uint32_t al = 0u, ar = 0u, bl = 0u, br = 0u;
                bool has_pa = peel_cat(a, al, ar, st, era);
                bool has_pb = peel_cat(b, bl, br, st, era);
                bool small_seam = !sym_mode && (unfolded_len(a) <= 4u && unfolded_len(b) <= 4u);
                bool seam_interact = false;
                if (small_seam) {
                    int32_t m1 = 0, k1 = 0, m2 = 0, k2 = 0; bool tb1 = false, tb2 = false;
                    if (edge_bshift(a, true, m1, k1, tb1) && edge_bshift(b, false, m2, k2, tb2)) {
                        seam_interact = bshifts_interact(m1, tb1, m2, k2, tb2);
                    }
                }
                bool handled = false;

                if (has_pa) {
                    uint32_t pb = ROPE_ID; uint64_t pe = 0ULL; bool pr = false;
                    bool is_t1 = false; uint32_t inn = 0u; int32_t new_d = 0, bk = 0;
                    if (is_mirror(ar, b)) {
                        vals[vsp++] = retain_rope(al);
                        handled = true;
                    } else if (match_universal_thompson(ar, b, is_t1, inn, new_d, bk)) {
                        uint32_t shifted = mk_lift_move(inn, new_d, st, era);
                        uint32_t x0 = mk_bshift(0, bk, is_t1, st, era);
                        vals[vsp++] = retain_rope(al);
                        vals[vsp++] = is_t1 ? x0 : shifted;
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1, 0ULL};
                        ops[osp++] = CatOp{COP_PUSH_VAL, static_cast<int32_t>(is_t1 ? shifted : x0), 0ULL};
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1, 0ULL};
                        handled = true;
                    } else if ((kind(ar) == ROPE_KIND_BSHIFT && kind(b) == ROPE_KIND_BSHIFT && m_or_d(ar) == m_or_d(b)) ||
                               (seam_interact && kind(b) == ROPE_KIND_BSHIFT)) {
                        vals[vsp++] = retain_rope(al);
                        vals[vsp++] = retain_rope(ar);
                        vals[vsp++] = retain_rope(b);
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1, 0ULL};
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1, 0ULL};
                        handled = true;
                    } else if (match_fold_pow_pair(ar, b, sym_mode, pb, pe, pr, st)) {
                        vals[vsp++] = retain_rope(al);
                        if (pb != ROPE_ID && pe > 0ULL) {
                            vals[vsp++] = pb;
                            ops[osp++] = CatOp{COP_CAT, cdepth + 1, 0ULL};
                            if (pr) ops[osp++] = CatOp{COP_REV, 0, 0ULL};
                            ops[osp++] = CatOp{COP_POW, 0, pe};
                        }
                        handled = true;
                    }
                }

                if (!handled && has_pb) {
                    uint32_t pb = ROPE_ID; uint64_t pe = 0ULL; bool pr = false;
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
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1, 0ULL};
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1, 0ULL};
                        handled = true;
                    } else if ((kind(a) == ROPE_KIND_BSHIFT && kind(bl) == ROPE_KIND_BSHIFT && m_or_d(a) == m_or_d(bl)) ||
                               (seam_interact && kind(a) == ROPE_KIND_BSHIFT)) {
                        vals[vsp++] = retain_rope(a);
                        vals[vsp++] = retain_rope(bl);
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1, 0ULL};
                        ops[osp++] = CatOp{COP_PUSH_VAL, static_cast<int32_t>(retain_rope(br)), 0ULL};
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1, 0ULL};
                        handled = true;
                    } else if (match_fold_pow_pair(a, bl, sym_mode, pb, pe, pr, st)) {
                        if (pb == ROPE_ID || pe == 0ULL) {
                            vals[vsp++] = retain_rope(br);
                        } else {
                            vals[vsp++] = pb;
                            ops[osp++] = CatOp{COP_CAT, cdepth + 1, 0ULL};
                            ops[osp++] = CatOp{COP_PUSH_VAL, static_cast<int32_t>(retain_rope(br)), 0ULL};
                            if (pr) ops[osp++] = CatOp{COP_REV, 0, 0ULL};
                            ops[osp++] = CatOp{COP_POW, 0, pe};
                        }
                        handled = true;
                    }
                }

                if (!handled && has_pa && has_pb) {
                    uint32_t pb = ROPE_ID; uint64_t pe = 0ULL; bool pr = false;
                    bool is_t1 = false; uint32_t inn = 0u; int32_t new_d = 0, bk = 0;
                    if (is_mirror(ar, bl)) {
                        vals[vsp++] = retain_rope(al);
                        vals[vsp++] = retain_rope(br);
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1, 0ULL};
                        handled = true;
                    } else if (match_universal_thompson(ar, bl, is_t1, inn, new_d, bk)) {
                        uint32_t shifted = mk_lift_move(inn, new_d, st, era);
                        uint32_t x0 = mk_bshift(0, bk, is_t1, st, era);
                        vals[vsp++] = retain_rope(al);
                        vals[vsp++] = is_t1 ? x0 : shifted;
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1, 0ULL};
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1, 0ULL};
                        ops[osp++] = CatOp{COP_PUSH_VAL, static_cast<int32_t>(retain_rope(br)), 0ULL};
                        ops[osp++] = CatOp{COP_PUSH_VAL, static_cast<int32_t>(is_t1 ? shifted : x0), 0ULL};
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1, 0ULL};
                        handled = true;
                    } else if ((kind(ar) == ROPE_KIND_BSHIFT && kind(bl) == ROPE_KIND_BSHIFT && m_or_d(ar) == m_or_d(bl)) ||
                               seam_interact) {
                        vals[vsp++] = retain_rope(al);
                        vals[vsp++] = retain_rope(ar);
                        vals[vsp++] = retain_rope(bl);
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1, 0ULL};
                        ops[osp++] = CatOp{COP_PUSH_VAL, static_cast<int32_t>(retain_rope(br)), 0ULL};
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1, 0ULL};
                        ops[osp++] = CatOp{COP_CAT, cdepth + 1, 0ULL};
                        handled = true;
                    } else if (match_fold_pow_pair(ar, bl, sym_mode, pb, pe, pr, st)) {
                        vals[vsp++] = retain_rope(al);
                        if (pb == ROPE_ID || pe == 0ULL) {
                            vals[vsp++] = retain_rope(br);
                            ops[osp++] = CatOp{COP_CAT, cdepth + 1, 0ULL};
                        } else {
                            vals[vsp++] = pb;
                            ops[osp++] = CatOp{COP_CAT, cdepth + 1, 0ULL};
                            ops[osp++] = CatOp{COP_PUSH_VAL, static_cast<int32_t>(retain_rope(br)), 0ULL};
                            ops[osp++] = CatOp{COP_CAT, cdepth + 1, 0ULL};
                            if (pr) ops[osp++] = CatOp{COP_REV, 0, 0ULL};
                            ops[osp++] = CatOp{COP_POW, 0, pe};
                        }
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

            // DAG-safe AVL balancing at top level (exact double-rotation parity with `layer1.rs`)
            if (cdepth == 0 && osp + 4u < OP_SAFE_LIM && vsp + 4u < OP_SAFE_LIM) {
                uint32_t da = eff_depth(a), db = eff_depth(b);
                if (da > db + 1u && unfolded_len(a) <= 4u * (da > 0u ? da : 1u)) {
                    uint32_t al = 0u, ar = 0u;
                    if (peel_cat(a, al, ar, st, era)) {
                        era.push_rope(a);
                        vals[vsp++] = al;
                        vals[vsp++] = ar;
                        vals[vsp++] = b;
                        ops[osp++] = CatOp{COP_AVL_JOIN_R, 0, 0ULL};
                        ops[osp++] = CatOp{COP_CAT, 1, 0ULL};
                        continue;
                    }
                }
                if (db > da + 1u && unfolded_len(b) <= 4u * (db > 0u ? db : 1u)) {
                    uint32_t bl = 0u, br = 0u;
                    if (peel_cat(b, bl, br, st, era)) {
                        era.push_rope(b);
                        vals[vsp++] = a;
                        vals[vsp++] = bl;
                        ops[osp++] = CatOp{COP_AVL_JOIN_L, 0, 0ULL};
                        ops[osp++] = CatOp{COP_PUSH_VAL, static_cast<int32_t>(br), 0ULL};
                        ops[osp++] = CatOp{COP_CAT, 1, 0ULL};
                        continue;
                    }
                }
            }

            vals[vsp++] = mk_cat_raw_move(a, b, st, era);
        }
        return vals[0];
    }

    // =========================================================================
    // Lock-Free `ZEntrySlot` Lookup (1-Cycle `head64`) & Insert (`CTL_ZMEMO`)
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
        } else if (fp == stk) {
            matched = true;
            drop_pos = fp_len;
        } else if (stk >= 3u && bits.kind(stk) == BIT_KIND_CAT && bits.left(stk) == fp) {
            matched = true;
            drop_pos = fp_len;
        } else if (stk_len >= fp_len) {
            uint64_t ph64 = zs.pop_head64;
            if (fp_len.fits_u64() && fp_len.as_u64() <= 64ULL) {
                uint32_t l8 = static_cast<uint32_t>(fp_len.as_u64());
                if (((stk_head64 ^ ph64) & mask_high_bits(l8)) == 0ULL) {
                    matched = true;
                    drop_pos = fp_len;
                }
            } else if (stk_head64 == ph64) {
                FlatLen lo_fp = bits.lead_ones(fp);
                FlatLen lo_stk = bits.lead_ones(stk);
                bool lo_ok = (lo_fp < fp_len) ? (lo_stk == lo_fp) : (lo_stk >= fp_len);
                bool hash_ok = lo_ok;
                if (hash_ok && stk_len == fp_len) {
                    hash_ok = (bits.h1(fp) == bits.h1(stk)) &&
                              (bits.h2(fp) == bits.h2(stk)) &&
                              (bits.trail_ones(fp) == bits.trail_ones(stk));
                } else if (hash_ok && stk >= 3u && bits.kind(stk) == BIT_KIND_CAT &&
                           bits.length(bits.left(stk)) == fp_len) {
                    uint32_t sl = bits.left(stk);
                    hash_ok = (bits.h1(fp) == bits.h1(sl)) && (bits.h2(fp) == bits.h2(sl));
                }
                if (hash_ok &&
                    bits.transport_range_sync(fp, FlatLen::zero(), stk, FlatLen::zero(), fp_len, st)) {
                    matched = true;
                    drop_pos = fp_len;
                }
            }
        } else {
            FlatLen missing = fp_len.sub(stk_len);
            if (bits.trail_ones(fp) >= missing) {
                bool pref_ok = false;
                if (stk_len.is_zero()) {
                    pref_ok = true;
                } else if (stk_len.fits_u64() && stk_len.as_u64() <= 64ULL) {
                    uint32_t l8 = static_cast<uint32_t>(stk_len.as_u64());
                    pref_ok = (((stk_head64 ^ zs.pop_head64) & mask_high_bits(l8)) == 0ULL);
                } else {
                    pref_ok = bits.transport_range_sync(fp, FlatLen::zero(), stk, FlatLen::zero(), stk_len, st);
                }
                if (pref_ok) {
                    matched = true;
                    drop_pos = stk_len;
                }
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
        uint32_t& out_chain_len, L1Stats& st
    ) const {
        st.l1_steps += 1ULL;
        out_chain_len = 0u;
        if (cta_atomic_load_u32(&ropes[rope_idx].memo_head) == 0u) return false;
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
            out_chain_len += 1u;
            if (try_match_zentry(cur, want_key, stk, stk_len, stk_h64, out_s, out_push, out_pop, out_drop, st)) {
                st.zmemo_hits += 1ULL;
                return true;
            }
        }
        clim = 0u;
        for (uint32_t cur = lz_h; cur != 0u && clim < ZENTRY_MAX_KEY_CHAIN; cur = zentries[cur].key_next_idx, ++clim) {
            out_chain_len += 1u;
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
        cta_fence();

        if (!zmemo.prepend_head(rope_idx, want_key, lz_b, zidx, zentries)) {
            era.push_bit(fp_ret);
            era.push_bit(pu_ret);
            free_zentry(zidx);
            return;
        }

        for (int tries = 0; tries < 1024; ++tries) {
            uint32_t old = cta_atomic_load_u32(&ropes[rope_idx].memo_head);
            zs.next_idx = old;
            cta_fence();
            if (cta_atomic_cas_u32(&ropes[rope_idx].memo_head, old, zidx) == old) break;
        }
    }

    // =========================================================================
    // Breakthrough 1: Stackless Bounded O(1) Point Evaluator (`try_apply_o1`)
    // Takes borrowed `bit_borrowed`; on true returns owned stripped `out_bit` (+1 RC).
    // ZERO recursion, ZERO leaks!
    // =========================================================================

    __host__ __device__ IN4IN_NOINLINE bool try_apply_o1_stackless(
        uint32_t rope_in, bool rev_in, int32_t s_in, uint32_t bit_borrowed,
        int32_t& out_s, uint32_t& out_bit, L1Stats& st, FlatEraBuf& era
    ) const {
        O1Task stk[36];
        uint32_t sp = 0u;
        stk[sp++] = O1Task{0u, rope_in, rev_in ? 1 : 0};
        int32_t cur_s = s_in;
        uint32_t cur_bit = bits.retain(bit_borrowed);
        uint32_t budget = 32u;

        while (sp > 0u) {
            O1Task t = stk[--sp];
            if (t.kind == 1u) {
                cur_s += t.arg;
                continue;
            }
            uint32_t rope = t.rope;
            bool rev = (t.arg != 0);
            while (true) {
                if (budget == 0u) {
                    era.push_bit(cur_bit);
                    return false;
                }
                --budget;
                uint32_t k = kind(rope);
                if (k == ROPE_KIND_ID) break;
                if (k == ROPE_KIND_REV) {
                    rope = left(rope);
                    rev = !rev;
                    continue;
                }
                int32_t r_lo = lo(rope);
                if (cur_s < r_lo) break;
                int32_t hr_s = 0;
                if (try_highray_o1_pt(rope, rev, cur_s, cur_bit == BIT_EMPTY, hr_s)) {
                    cur_s = hr_s;
                    st.highray_o1_hits += 1ULL;
                    break;
                }
                if (k == ROPE_KIND_LIFT) {
                    if (sp >= 35u) { era.push_bit(cur_bit); return false; }
                    int32_t dm = m_or_d(rope);
                    stk[sp++] = O1Task{1u, 0u, dm};
                    cur_s -= dm;
                    rope = left(rope);
                    continue;
                }
                if (k == ROPE_KIND_BSHIFT) {
                    int32_t m = m_or_d(rope);
                    int32_t bk = bshift_k(rope);
                    bool eff_bwd = rev ? !towards_b(rope) : towards_b(rope);
                    if (eff_bwd) {
                        int32_t r = cur_s - m;
                        uint32_t pref = BIT_EMPTY;
                        if (r > 0) {
                            uint32_t zs = bits.mk_zeros(FlatLen::from_u64(static_cast<uint64_t>(bk - r)), st, era);
                            pref = bits.bit_cat_move(zs, BIT_ONE, st, era);
                        } else {
                            pref = bits.mk_zeros(FlatLen::from_u64(static_cast<uint64_t>(bk)), st, era);
                        }
                        uint32_t cat_b = (cur_bit == BIT_EMPTY) ? pref : bits.bit_cat_move(pref, cur_bit, st, era);
                        cur_bit = bits.bit_strip_ones_move(cat_b, st, era);
                        cur_s = m;
                    } else {
                        FlatLen lz = bits.lead_zeros(cur_bit);
                        FlatLen bk_u = FlatLen::from_u64(static_cast<uint64_t>(bk));
                        if (lz >= bk_u) {
                            uint32_t rem = bits.bit_drop_move(cur_bit, bk_u, st, era);
                            cur_bit = bits.bit_strip_ones_move(rem, st, era);
                            cur_s = m;
                        } else {
                            int32_t lz_i32 = static_cast<int32_t>(lz.as_u64());
                            FlatLen blen = bits.length(cur_bit);
                            if (lz == blen) {
                                era.push_bit(cur_bit);
                                cur_bit = BIT_EMPTY;
                            } else {
                                uint32_t rem = bits.bit_drop_move(cur_bit, lz.add(FlatLen::one()), st, era);
                                cur_bit = bits.bit_strip_ones_move(rem, st, era);
                            }
                            cur_s = m + bk - lz_i32;
                        }
                    }
                    break;
                }
                // ROPE_KIND_CAT or ROPE_KIND_POW: try ZEntry hit first!
                {
                    int32_t zs_out = 0;
                    uint32_t zpush = BIT_EMPTY, zpop = BIT_EMPTY, clen = 0u;
                    FlatLen zdrop = FlatLen::zero();
                    if (zentry_lookup(rope, rev, cur_s, cur_bit, zs_out, zpush, zpop, zdrop, clen, st)) {
                        era.push_bit(zpop);
                        FlatLen blen = bits.length(cur_bit);
                        uint32_t rem = BIT_EMPTY;
                        if (zdrop == blen) {
                            era.push_bit(cur_bit);
                            rem = BIT_EMPTY;
                        } else if (zdrop.is_zero()) {
                            rem = cur_bit;
                        } else {
                            rem = bits.bit_drop_move(cur_bit, zdrop, st, era);
                        }
                        uint32_t cat_b = (rem == BIT_EMPTY) ? zpush :
                                         ((zpush == BIT_EMPTY) ? rem : bits.bit_cat_move(zpush, rem, st, era));
                        cur_bit = bits.bit_strip_ones_move(cat_b, st, era);
                        cur_s = zs_out;
                        break;
                    }
                }
                if (k == ROPE_KIND_CAT && budget >= 2u && sp < 35u) {
                    uint32_t u1 = rev ? right(rope) : left(rope);
                    uint32_t u2 = rev ? left(rope) : right(rope);
                    stk[sp++] = O1Task{0u, u2, rev ? 1 : 0};
                    rope = u1;
                    continue;
                }
                era.push_bit(cur_bit);
                return false;
            }
        }
        out_s = cur_s;
        out_bit = cur_bit;
        return true;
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
        if (cta_atomic_load_u32(&ropes[rope_idx].shortcut_idx) != 0u) return;
        uint32_t dl0 = depth(left(rope_idx)), dr0 = depth(right(rope_idx));
        if (!(dl0 > dr0 + 1u || dr0 > dl0 + 1u)) {
            cta_atomic_cas_u32(&ropes[rope_idx].shortcut_idx, 0u, 1u);
            return;
        }
        uint32_t left_buf[36];
        uint32_t right_buf[36];
        uint32_t left_len = 0u, right_len = 0u;
        uint32_t cur = retain_rope(rope_idx);
        while ((left_len + right_len) < 32u) {
            if (kind(cur) != ROPE_KIND_CAT) break;
            if (cur != rope_idx) {
                uint32_t sc = cta_atomic_load_u32(&ropes[cur].shortcut_idx);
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
            cta_atomic_cas_u32(&ropes[rope_idx].shortcut_idx, 0u, 1u);
            return;
        }
        // Stackless weighted balanced fold (matches v0.4.0 `fold_weighted_balanced`, ZERO recursion!)
        struct WFrame { uint32_t lo; uint32_t hi; uint32_t phase; };
        WFrame wstk[80];
        uint32_t wval[80];
        uint32_t wsp = 0u, vsp = 0u;
        wstk[wsp++] = WFrame{0u, left_len, 0u};
        while (wsp > 0u) {
            WFrame wf = wstk[--wsp];
            if (wf.phase == 1u) {
                uint32_t rr = wval[--vsp];
                uint32_t ll = wval[--vsp];
                wval[vsp++] = mk_cat_raw_move(ll, rr, st, era);
                continue;
            }
            uint32_t wn = wf.hi - wf.lo;
            if (wn == 1u) {
                wval[vsp++] = left_buf[wf.lo];
            } else if (wn == 2u) {
                wval[vsp++] = mk_cat_raw_move(left_buf[wf.lo], left_buf[wf.lo + 1u], st, era);
            } else {
                uint64_t tot_w = 0ULL;
                for (uint32_t i = wf.lo; i < wf.hi; ++i) {
                    uint32_t dp = depth(left_buf[i]);
                    if (dp > 55u) dp = 55u;
                    tot_w += (1ULL << dp);
                }
                uint64_t half = tot_w >> 1;
                uint64_t acc = 0ULL;
                uint32_t split_i = wf.lo + 1u;
                for (uint32_t i = wf.lo; i < wf.hi; ++i) {
                    uint32_t dp = depth(left_buf[i]);
                    if (dp > 55u) dp = 55u;
                    acc += (1ULL << dp);
                    if (acc >= half) {
                        uint32_t cand_i = i + 1u;
                        if (cand_i >= wf.hi) cand_i = wf.hi - 1u;
                        if (cand_i <= wf.lo) cand_i = wf.lo + 1u;
                        split_i = cand_i;
                        break;
                    }
                }
                wstk[wsp++] = WFrame{0u, 0u, 1u};
                wstk[wsp++] = WFrame{split_i, wf.hi, 0u};
                wstk[wsp++] = WFrame{wf.lo, split_i, 0u};
            }
        }
        uint32_t cand = wval[0];
        if (depth(cand) < c_depth && cand != rope_idx) {
            cta_fence();
            if (cta_atomic_cas_u32(&ropes[rope_idx].shortcut_idx, 0u, cand + 2u) != 0u) {
                era.push_rope(cand);
            }
        } else {
            era.push_rope(cand);
            cta_atomic_cas_u32(&ropes[rope_idx].shortcut_idx, 0u, 1u);
        }
    }

    // Outlined `IN4IN_NOINLINE` O(1) shift-equivariant zero-ray periodic orbit jump (`v15` Pillar 3)
    // Removes 12 inline `FlatLen` locals from `eval_bbox_stackless` in BOTH `SL=false` and `SL=true`!
    __host__ __device__ IN4IN_NOINLINE int try_orb_lead0_jump_cold(
        uint32_t base, bool rev, uint64_t exp, const BBoxRes& t1,
        BBoxRes& cur_res, EvalFrame* estk, uint32_t& sp,
        L1Stats& st, FlatEraBuf& era
    ) const {
        uint32_t p0 = 0u, q0 = 0u;
        if (!lead0_pair_dir(base, rev, p0, q0) || (p0 == q0)) return 0;
        FlatLen lz_push = bits.lead_zeros(t1.push);
        FlatLen push_l  = bits.length(t1.push);
        FlatLen z_after1 = (lz_push == push_l) ? lz_push.add(bits.lead_zeros(t1.rem)) : lz_push;
        FlatLen p0_fl = FlatLen::from_u64(static_cast<uint64_t>(p0));
        if (z_after1 < p0_fl) return 0;
        uint64_t rem_exp = exp - 1ULL;
        if (q0 > p0) {
            uint64_t dz = static_cast<uint64_t>(q0 - p0);
            uint64_t add_z = rem_exp * dz;
            if (dz == 0ULL || add_z / dz != rem_exp) return 0;
            if (lz_push >= p0_fl) {
                uint32_t z_add = bits.mk_zeros(FlatLen::from_u64(add_z), st, era);
                uint32_t new_push = bits.bit_cat_move(z_add, t1.push, st, era);
                st.fixed_germ_jumps += 1ULL;
                st.fixed_germ_steps_skipped += rem_exp;
                cur_res = BBoxRes{0, new_push, t1.pop, t1.rem};
                return 1;
            }
            FlatLen need_rem = p0_fl.sub(push_l);
            uint32_t z_need = bits.mk_zeros(need_rem, st, era);
            uint32_t new_pop = bits.bit_cat_move(t1.pop, z_need, st, era);
            uint32_t new_rem = bits.bit_drop_move(t1.rem, need_rem, st, era);
            uint32_t new_push = bits.mk_zeros(p0_fl.add(FlatLen::from_u64(add_z)), st, era);
            era.push_bit(t1.push);
            st.fixed_germ_jumps += 1ULL;
            st.fixed_germ_steps_skipped += rem_exp;
            cur_res = BBoxRes{0, new_push, new_pop, new_rem};
            return 1;
        }
        uint64_t dz = static_cast<uint64_t>(p0 - q0);
        FlatLen steps_f{}, dummy_r{};
        z_after1.sub(p0_fl).div_rem(FlatLen::from_u64(dz), steps_f, dummy_r);
        steps_f = steps_f.add(FlatLen::one());
        uint64_t t_jmp = (steps_f.fits_u64() && steps_f.as_u64() < rem_exp)
            ? steps_f.as_u64() : rem_exp;
        if (t_jmp == 0ULL) return 0;
        uint64_t strip_z = t_jmp * dz;
        if (strip_z / dz != t_jmp) return 0;
        FlatLen sz_fl = FlatLen::from_u64(strip_z);
        FlatLen q0_fl = FlatLen::from_u64(static_cast<uint64_t>(q0));
        FlatLen wz_fl = sz_fl.add(q0_fl);
        uint32_t new_push = BIT_EMPTY;
        uint32_t new_pop  = BIT_EMPTY;
        uint32_t new_rem  = BIT_EMPTY;
        if (wz_fl <= lz_push) {
            new_push = bits.bit_drop_move(t1.push, sz_fl, st, era);
            new_pop  = t1.pop;
            new_rem  = t1.rem;
        } else {
            FlatLen need_rem = wz_fl.sub(push_l);
            uint32_t extra_z = bits.mk_zeros(need_rem, st, era);
            new_pop  = bits.bit_cat_move(t1.pop, extra_z, st, era);
            new_rem  = bits.bit_drop_move(t1.rem, need_rem, st, era);
            new_push = (q0 > 0u) ? bits.mk_zeros(q0_fl, st, era) : BIT_EMPTY;
            era.push_bit(t1.push);
        }
        st.fixed_germ_jumps += 1ULL;
        st.fixed_germ_steps_skipped += t_jmp;
        if (t_jmp == rem_exp) {
            cur_res = BBoxRes{0, new_push, new_pop, new_rem};
            return 1;
        }
        uint32_t stk_after = bits.bit_cat_move(bits.retain(new_push), bits.retain(new_rem), st, era);
        BBoxRes t_jump_res{0, new_push, new_pop, new_rem};
        estk[sp++] = EvalFrame{EF_COMPOSE, 0u, 0u, 0, 0ULL, 0u, t_jump_res};
        estk[sp++] = EvalFrame{EF_ORB, base, stk_after, 0, rem_exp - t_jmp, rev ? 1u : 0u, BBoxRes{}};
        return 1;
    }

    // =========================================================================
    // 100% Stackless Unified `eval_bbox` + `CtlOrbitTable` + Bidir `CTL_ZMEMO`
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
                bool rev = (f.flags & 1u) != 0u;
                zentry_insert(f.rope, rev, f.s, cur_res.pop, cur_res.s_out, cur_res.push, st, era);
                if ((f.flags & 4u) != 0u && cta_atomic_load_u32(&rope_ctrl->live) < 16384u) {
                    uint64_t ru = rope_uid(f.rope);
                    if (ru != 0ULL) {
                        orbit_memo.insert(
                            ru, rev, f.s, f.exp, cur_res.s_out,
                            cur_res.push, bits.uid(cur_res.push),
                            cur_res.pop,  bits.uid(cur_res.pop),
                            cur_res.rem,  bits.uid(cur_res.rem)
                        );
                    }
                }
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

                // Preserve orbit key (`f.exp`) and chain_len (`f.flags >> 8`) onto EF_CAT_END!
                uint32_t chain_len = f.flags >> 8;
                uint32_t end_flags = f.flags & 5u; // bit0=rev, bit2=has_orbit_key
                estk[sp++] = EvalFrame{EF_CAT_END, f.rope, chain_len, f.s, f.exp, end_flags, t1};
                estk[sp++] = EvalFrame{EF_BBOX, f.u2, stk1, t1.s_out, 0ULL, (f.flags >> 1) & 1u, BBoxRes{}};
                continue;
            }
            if (f.kind == EF_CAT_END) {
                st.l1_steps += 1ULL;
                cur_res = compose_tuples(f.t1, cur_res, st, era);
                bool rev = (f.flags & 1u) != 0u;
                uint32_t chain_len = f.u2;

                // Lazy hot-node LCP trigger (matches v0.4.0 exact heuristic!)
                if (chain_len >= 2u && mode_ctrl != nullptr &&
                    cta_atomic_load_u32(&mode_ctrl->lcp_mode) == LCP_MODE_LAZY &&
                    cta_atomic_load_u32(&mode_ctrl->deep_lcp_active) == 0u &&
                    cta_atomic_load_u32(&mode_ctrl->exp_bit_regime) == 0u &&
                    pol_bits(f.rope) == ROPE_POL_MASK) {
                    uint32_t z_live = cta_atomic_load_u32(&ze_ctrl->live);
                    uint32_t r_live = cta_atomic_load_u32(&rope_ctrl->live);
                    FlatLen pop_l  = bits.length(cur_res.pop);
                    FlatLen push_l = bits.length(cur_res.push);
                    FlatLen l16 = FlatLen::from_u64(16ULL);
                    FlatLen l32 = FlatLen::from_u64(32ULL);
                    uint32_t r32 = (r_live > 32u) ? r_live : 32u;
                    uint32_t r16 = (r_live > 16u) ? r_live : 16u;
                    bool hot_thrash = (chain_len >= 4u && r_live < 4096u && z_live >= 4u * r32) ||
                                      (chain_len >= 2u && r_live < 1024u && z_live >= 2u * r16 &&
                                       pop_l <= l16 && push_l <= l16);
                    if (hot_thrash && pop_l <= l32 && push_l <= l32) {
                        if (cta_atomic_exch_u32(&mode_ctrl->deep_lcp_active, 1u) == 0u) {
                            st.lazy_lcp_triggers += 1ULL;
                        }
                    }
                }

                zentry_insert(f.rope, rev, f.s, cur_res.pop, cur_res.s_out, cur_res.push, st, era);

                // Breakthrough 2B: Bidirectional inverse ZEntry insertion!
                if (depth(f.rope) >= 3u && pol_bits(f.rope) == ROPE_POL_MASK &&
                    cta_atomic_load_u32(&rope_ctrl->live) < 16384u &&
                    cta_atomic_load_u32(&ze_ctrl->live) < (ze_ctrl->cap >> 1)) {
                    zentry_insert(f.rope, !rev, cur_res.s_out, cur_res.push, f.s, cur_res.pop, st, era);
                    st.bidir_zmemo_inserts += 1ULL;
                }

                // Breakthrough 2A: Insert into flat-slab `CtlOrbitTable`!
                if ((f.flags & 4u) != 0u && cta_atomic_load_u32(&rope_ctrl->live) < 16384u &&
                    depth(f.rope) >= 3u) {
                    uint64_t ru = rope_uid(f.rope);
                    if (ru != 0ULL) {
                        orbit_memo.insert(
                            ru, rev, f.s, f.exp, cur_res.s_out,
                            cur_res.push, bits.uid(cur_res.push),
                            cur_res.pop,  bits.uid(cur_res.pop),
                            cur_res.rem,  bits.uid(cur_res.rem)
                        );
                    }
                }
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
                        st.fixed_germ_jumps += 1ULL;
                        st.fixed_germ_steps_skipped += (exp - 1ULL);
                        cur_res = BBoxRes{s_in, bits.retain(t1.pop), t1.pop, t1.rem};
                        continue;
                    }
                    if (pop1_len < p1_len && bits.bit_is_prefix_sync(t1.pop, t1.push, st)) {
                        uint32_t u = bits.bit_drop_move(t1.push, pop1_len, st, era);
                        uint32_t rep_u = bits.mk_repeat_move(u, FlatLen::from_u64(exp), st, era);
                        uint32_t tot_push = bits.bit_cat_move(bits.retain(t1.pop), rep_u, st, era);
                        st.fixed_germ_jumps += 1ULL;
                        st.fixed_germ_steps_skipped += (exp - 1ULL);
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
                            st.fixed_germ_jumps += 1ULL;
                            st.fixed_germ_steps_skipped += (exp - 1ULL);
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
                            st.fixed_germ_jumps += 1ULL;
                            st.fixed_germ_steps_skipped += m.as_u64();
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
                    // Track 68F1 / 69F2 (`v15` Pillar 3): Outlined `IN4IN_NOINLINE` O(1) shift-equivariant
                    // zero-ray periodic orbit jump (removes 12 inline `FlatLen`s from `eval_bbox_stackless`!)
                    if (s_in == 0 && lo(base) == 0) {
                        int jrc = try_orb_lead0_jump_cold(base, rev, exp, t1, cur_res, estk, sp, st, era);
                        if (jrc != 0) continue;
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
                    if (s < b_lo) {
                        cur_res = BBoxRes{s, BIT_EMPTY, BIT_EMPTY, stk};
                        break;
                    }
                    int32_t b_sh_raw = 0;
                    if (sh_exact(base, b_sh_raw)) {
                        int32_t raw_ts = ts(base);
                        int32_t b_ts = rev ? saturating_add_i32(raw_ts, b_sh_raw) : raw_ts;
                        int32_t b_sh = rev ? -b_sh_raw : b_sh_raw;
                        if (raw_ts < (INF_I32 / 2) && b_ts >= 0 && b_ts < (INF_I32 / 2) && s >= b_ts) {
                            st.highray_o1_hits += 1ULL;
                            if (b_sh >= 0) {
                                int32_t s_out = static_cast<int32_t>(static_cast<int64_t>(s) + static_cast<int64_t>(exp) * static_cast<int64_t>(b_sh));
                                st.fixed_germ_jumps += 1ULL;
                                st.fixed_germ_steps_skipped += (exp - 1ULL);
                                cur_res = BBoxRes{s_out, BIT_EMPTY, BIT_EMPTY, stk};
                                break;
                            }
                            uint64_t steps_in_zone = static_cast<uint64_t>((s - b_ts) / (-b_sh) + 1);
                            uint64_t t = (exp < steps_in_zone) ? exp : steps_in_zone;
                            s += static_cast<int32_t>(t) * b_sh;
                            st.fixed_germ_jumps += 1ULL;
                            if (t > 1ULL) st.fixed_germ_steps_skipped += (t - 1ULL);
                            if (t == exp) {
                                cur_res = BBoxRes{s, BIT_EMPTY, BIT_EMPTY, stk};
                                break;
                            }
                            exp -= t;
                            continue;
                        }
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
                if (s < r_lo) {
                    st.bbox_skips += 1ULL;
                    cur_res = BBoxRes{s, BIT_EMPTY, BIT_EMPTY, stk};
                    break;
                }
                int32_t shv = 0;
                if (sh_exact(rope, shv)) {
                    int32_t raw_ts = ts(rope);
                    int32_t r_ts = rev ? saturating_add_i32(raw_ts, shv) : raw_ts;
                    int32_t r_sh = rev ? -shv : shv;
                    if (raw_ts < (INF_I32 / 2) && r_ts >= 0 && r_ts < (INF_I32 / 2) && s >= r_ts) {
                        st.bbox_skips += 1ULL;
                        st.highray_o1_hits += 1ULL;
                        cur_res = BBoxRes{s + r_sh, BIT_EMPTY, BIT_EMPTY, stk};
                        break;
                    }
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

                // Breakthrough 2A: O(1) flat-slab `CtlOrbitTable` transition-memo probe!
                uint32_t r_live = cta_atomic_load_u32(&rope_ctrl->live);
                bool has_memo = (cta_atomic_load_u32(&ropes[rope].memo_head) != 0u);
                bool use_orbit = (r_live < 16384u);
                uint64_t r_uid = 0ULL, s_uid = 0ULL;
                bool has_orb_key = false;

                if (has_memo && use_orbit) {
                    r_uid = rope_uid(rope);
                    s_uid = bits.uid(stk);
                    has_orb_key = (r_uid != 0ULL);
                    int32_t os_out = 0;
                    uint32_t pu_i = 0u, po_i = 0u, rm_i = 0u;
                    uint64_t pu_u = 0ULL, po_u = 0ULL, rm_u = 0ULL;
                    if (has_orb_key && orbit_memo.get(r_uid, rev, s, s_uid, os_out, pu_i, pu_u, po_i, po_u, rm_i, rm_u)) {
                        if (bits.try_retain_uid(pu_i, pu_u, era)) {
                            if (bits.try_retain_uid(po_i, po_u, era)) {
                                if (bits.try_retain_uid(rm_i, rm_u, era)) {
                                    era.push_bit(stk);
                                    st.orbit_memo_hits += 1ULL;
                                    st.zmemo_hits += 1ULL;
                                    cur_res = BBoxRes{os_out, pu_i, po_i, rm_i};
                                    break;
                                }
                                era.push_bit(po_i);
                            }
                            era.push_bit(pu_i);
                        }
                    }
                }

                // Track 30C Mixed-Polarity DAG-Sharing Guard on Interior Shortcuts!
                if (k == ROPE_KIND_CAT && depth(rope) >= SHORTCUT_MIN_DEPTH &&
                    (depth(rope) >= 128u || !(pol_bits(rope) == ROPE_POL_MASK && r_live < 16384u))) {
                    uint32_t sc = cta_atomic_load_u32(&ropes[rope].shortcut_idx);
                    if (sc == 0u) {
                        try_install_shortcut(rope, st, era);
                        sc = cta_atomic_load_u32(&ropes[rope].shortcut_idx);
                    }
                    if (sc >= 2u) {
                        cta_fence();
                        st.shortcut_hits += 1ULL;
                        rope = sc - 2u;
                        continue;
                    }
                }

                // Lock-free ZEntry lookup via `CTL_ZMEMO`!
                uint32_t chain_len = 0u;
                if (has_memo) {
                    int32_t zs_out = 0;
                    uint32_t zpush = BIT_EMPTY, zpop = BIT_EMPTY;
                    FlatLen zdrop = FlatLen::zero();
                    if (zentry_lookup(rope, rev, s, stk, zs_out, zpush, zpop, zdrop, chain_len, st)) {
                        FlatLen stk_len = bits.length(stk);
                        uint32_t rem = BIT_EMPTY;
                        if (zdrop.is_zero()) {
                            rem = stk;
                        } else if (zdrop == stk_len) {
                            era.push_bit(stk);
                            rem = BIT_EMPTY;
                        } else if (stk >= 3u && bits.kind(stk) == BIT_KIND_CAT && bits.left(stk) == zpop) {
                            rem = bits.retain(bits.right(stk));
                            era.push_bit(stk);
                        } else {
                            rem = bits.bit_drop_move(stk, zdrop, st, era);
                        }
                        if (has_orb_key && use_orbit && (chain_len >= 2u || depth(rope) >= 4u)) {
                            orbit_memo.insert(
                                r_uid, rev, s, s_uid, zs_out,
                                zpush, bits.uid(zpush),
                                zpop,  bits.uid(zpop),
                                rem,   bits.uid(rem)
                            );
                        }
                        cur_res = BBoxRes{zs_out, zpush, zpop, rem};
                        break;
                    }
                }

                if (use_orbit && !has_orb_key && (depth(rope) >= 3u || k == ROPE_KIND_POW)) {
                    r_uid = rope_uid(rope);
                    s_uid = bits.uid(stk);
                    has_orb_key = (r_uid != 0ULL);
                }

                if (k == ROPE_KIND_POW) {
                    uint32_t zf = (rev ? 1u : 0u) | (has_orb_key ? 4u : 0u);
                    estk[sp++] = EvalFrame{EF_ZINSERT, rope, chain_len, s, s_uid, zf, BBoxRes{}};
                    estk[sp++] = EvalFrame{EF_ORB, left(rope), stk, s, pow_exp(rope), rev ? 1u : 0u, BBoxRes{}};
                    break;
                }

                // ROPE_KIND_CAT
                uint32_t u1 = rev ? right(rope) : left(rope);
                uint32_t u2 = rev ? left(rope) : right(rope);
                uint32_t cl_pack = (chain_len > 0xFFFFu) ? 0xFFFFu : chain_len;
                uint32_t rflags = (rev ? 1u : 0u) | (rev ? 2u : 0u) | (has_orb_key ? 4u : 0u) | (cl_pack << 8);
                estk[sp++] = EvalFrame{EF_CAT_MID, rope, u2, s, s_uid, rflags, BBoxRes{}};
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
        int32_t hr_s = 0;
        if (try_highray_o1_pt(rope, false, s, b_in == BIT_EMPTY, hr_s)) {
            st.l1_steps += 1ULL;
            st.highray_o1_hits += 1ULL;
            out_s = hr_s;
            out_bit = (b_in == BIT_EMPTY || bits.trail_ones(b_in).is_zero())
                ? bits.retain(b_in)
                : bits.bit_strip_ones_move(bits.retain(b_in), st, era);
            if (!era.empty()) drain_era(era);
            return;
        }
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
        // Track 70B1 / 70J1 O(1) High-Ray Oracle at x = 1 (0 CAS, 0 BasePt alloc, 0 DAG walk!)
        int32_t hr_s = 0;
        if (try_highray_o1_pt(rope, false, 0, true, hr_s)) {
            st.highray_o1_hits += 1ULL;
            out_s = hr_s;
            out_bit = BIT_EMPTY;
            return;
        }

        L1RopeSlot& sl = ropes[rope];
        uint32_t cur = cta_atomic_load_u32(&sl.base_pt_idx);
        bool claimed = false;
        for (int tries = 0; tries < 2048; ++tries) {
            if (cur >= 2u) {
                cta_fence();
                st.base_pt_hits += 1ULL;
                const BasePtSlot& bp = base_pts[cur - 2u];
                out_s = bp.s_out;
                out_bit = bits.retain(bp.bit_idx);
                return;
            }
            if (cur == 0u) {
                uint32_t prev = cta_atomic_cas_u32(&sl.base_pt_idx, 0u, 1u);
                if (prev == 0u) { claimed = true; break; }
                cur = prev;
            } else {
#ifdef __CUDA_ARCH__
                __nanosleep(32);
#endif
                cur = cta_atomic_load_u32(&sl.base_pt_idx);
            }
        }

        // Breakthrough 1: Non-recursive O(1) prefix-chaining in `eval_base_mt`!
        int32_t s_res = 0;
        uint32_t stripped = BIT_EMPTY;
        bool done_fast = false;
        if (kind(rope) == ROPE_KIND_CAT) {
            uint32_t l = left(rope);
            uint32_t r = right(rope);
            int32_t cs = 0; uint32_t cb = BIT_EMPTY, cbp = 0u;
            if (l == ROPE_X0 && kind(r) == ROPE_KIND_LIFT && m_or_d(r) == 1) {
                uint32_t q = left(r);
                if (get_base_pt_cached(q, 0u, cs, cb, cbp)) {
                    st.l0_bp_shortcut_hits += 1ULL;
                    s_res = cs + 1;
                    stripped = bits.retain(cb);
                    done_fast = true;
                } else {
                    BBoxRes qr = eval_bbox_stackless(q, false, 0, BIT_EMPTY, st, era, estk);
                    uint32_t cat_b = (qr.rem == BIT_EMPTY) ? qr.push :
                                     ((qr.push == BIT_EMPTY) ? qr.rem : bits.bit_cat_move(qr.push, qr.rem, st, era));
                    stripped = bits.bit_strip_ones_move(cat_b, st, era);
                    era.push_bit(qr.pop);
                    st.l0_bp_shortcut_hits += 1ULL;
                    s_res = qr.s_out + 1;
                    done_fast = true;
                }
            } else if (get_base_pt_cached(l, 0u, cs, cb, cbp)) {
                st.l0_bp_shortcut_hits += 1ULL;
                eval_point_sync(r, cs, cb, s_res, stripped, st, era, estk);
                done_fast = true;
            }
        }
        if (!done_fast) {
            BBoxRes r = eval_bbox_stackless(rope, false, 0, BIT_EMPTY, st, era, estk);
            uint32_t cat_b = BIT_EMPTY;
            if (r.rem == BIT_EMPTY) cat_b = r.push;
            else if (r.push == BIT_EMPTY) cat_b = r.rem;
            else cat_b = bits.bit_cat_move(r.push, r.rem, st, era);
            stripped = bits.bit_strip_ones_move(cat_b, st, era);
            era.push_bit(r.pop);
            s_res = r.s_out;
        }

        FlatLen slen = bits.length(stripped);
        uint32_t bl = slen.bit_len();
        if (bl > LCP_EXP_BIT_DISENGAGE_BITS) note_bit_len(bl);
        if (bl > st.max_bit_len_bits) st.max_bit_len_bits = bl;
        if (s_res > 0 && static_cast<uint32_t>(s_res) > st.max_slot) {
            st.max_slot = static_cast<uint32_t>(s_res);
        }

        if (claimed) {
            uint32_t b_cached = bits.retain(stripped);
            uint32_t bp_idx = alloc_base_pt(s_res, b_cached);
            if (bp_idx != 0u) {
                cta_fence();
                cta_atomic_store_u32(&sl.base_pt_idx, bp_idx + 2u);
            } else {
                era.push_bit(b_cached);
                cta_atomic_store_u32(&sl.base_pt_idx, 0u);
            }
        }
        out_s = s_res;
        out_bit = stripped;
    }

    // Consumes `w_ab` (+1 RC).
    __host__ __device__ IN4IN_NOINLINE bool eval_query_beta(
        uint32_t w_ab, L1Stats& st, FlatEraBuf& era, EvalFrame* estk
    ) const {
        st.l1_steps += 1ULL;
        if (w_ab == ROPE_ID || w_ab == ROPE_DEL0_FWD || lo(w_ab) > 0 || is_fixes_ge_one(w_ab)) {
            era.push_rope(w_ab);
            drain_era(era);
            return true;
        }
        if (w_ab == ROPE_X0) return false;
        int32_t hr_s = 0;
        if (try_highray_o1_pt(w_ab, false, 0, true, hr_s)) {
            st.highray_o1_hits += 1ULL;
            era.push_rope(w_ab);
            drain_era(era);
            return (hr_s == 0);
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
        int fast = compare_base_pts_fast(sa, ba, sb, bb);
        if (fast >= 0) {
            eq = (fast == 1);
            if (!eq && sa == sb && bits.length(ba) == bits.length(bb)) {
                st.transport_hash_rejects += 1ULL;
            }
        } else if (bits.trail_ones(ba) == bits.trail_ones(bb)) {
            FlatLen lim = bits.length(ba);
            eq = bits.transport_range_sync(ba, FlatLen::zero(), bb, FlatLen::zero(), lim, st);
        } else {
            st.transport_hash_rejects += 1ULL;
            eq = false;
        }
        era.push_bit(ba);
        era.push_bit(bb);
        drain_era(era);
        return eq;
    }

    // Exact 3-way BitSlp comparator for E5 on-GPU GramCut_Q query-by-query audit!
    // Consumes `p_ja` and `p_b` (+1 RC each). Returns -1 (Less), 0 (Equal), +1 (Greater).
    __host__ __device__ IN4IN_NOINLINE int8_t eval_query_pair_post_stab_ord(
        uint32_t p_ja, uint32_t p_b, L1Stats& st, FlatEraBuf& era, EvalFrame* estk
    ) const {
        int32_t sa = 0, sb = 0;
        uint32_t ba = BIT_EMPTY, bb = BIT_EMPTY;
        eval_base_mt(p_ja, sa, ba, st, era, estk);
        eval_base_mt(p_b, sb, bb, st, era, estk);
        era.push_rope(p_ja);
        era.push_rope(p_b);

        int8_t ord = 0;
        if (sa != sb) {
            ord = (sa < sb) ? -1 : 1;
        } else {
            ord = bits.cmp_canon_bits_sync(ba, bb, st);
        }
        era.push_bit(ba);
        era.push_bit(bb);
        drain_era(era);
        return ord;
    }

    // =========================================================================
    // Track 68F1 Highway #4 On-GPU Symbolic `ArithComb` + `CombOrbitJump`
    // Device Solver on Exact Thompson-`F` `L1Rope` + `BitSlp` (`LOCAL: 0`)!
    //
    // Recognizes shift-normalized arithmetic combs `B_i = (-X^{s_i}; B_{i-1}; X^{s_i}); B_{i-1}`
    // with localized base bump `B_0` supported in `z in [base_lo, base_hi)` (`FixesGeOne(B_0)`),
    // step `F_0 = B_k ; X^{dz_post}`, and power tower `F_k = F_0^{T}` (`T <= 2^{50}`),
    // executing `CombOrbitJump` in O(1) jumps with 0 mismatches & 0 leaks!
    // =========================================================================

    struct H4ArithCombDesc {
        uint32_t base_g;
        uint64_t off0;
        uint64_t stride;
        uint64_t count;
        uint64_t base_lo;
        uint64_t base_hi;
        uint64_t z_lo;
        uint64_t z_hi;
    };

    // Pure read-only check whether `r` is a pure positive power `X^{k}` (`ROPE_DEL0_FWD^k`)
    // returning exact `k >= 1` (`0` if not a pure `X^k`). Handles `BSHIFT`, `POW`, `CAT`, `REV(X0^k)`!
    __host__ __device__ IN4IN_NOINLINE uint64_t as_pure_del0_pow(uint32_t r, bool rev) const {
        if (r == ROPE_ID) return 0ULL;
        uint32_t cur = r;
        bool eff_rev = rev;
        uint64_t mult = 1ULL;
        for (int iter = 0; iter < 64; ++iter) {
            uint32_t k = kind(cur);
            if (k == ROPE_KIND_REV) {
                cur = left(cur);
                eff_rev = !eff_rev;
                continue;
            }
            if (k == ROPE_KIND_BSHIFT) {
                if (m_or_d(cur) != 0) return 0ULL;
                bool eff_tb = towards_b(cur) ^ eff_rev;
                if (!eff_tb) return 0ULL;
                uint64_t bk = static_cast<uint64_t>(bshift_k(cur));
                return (bk > 0ULL && mult <= (0xFFFFFFFFFFFFFFFFULL / bk)) ? (mult * bk) : 0ULL;
            }
            if (k == ROPE_KIND_POW) {
                uint64_t pe = pow_exp(cur);
                if (pe == 0ULL || mult > (0xFFFFFFFFFFFFFFFFULL / pe)) return 0ULL;
                mult *= pe;
                cur = left(cur);
                continue;
            }
            if (k == ROPE_KIND_CAT) {
                uint32_t a = left(cur), b = right(cur);
                if (a == b) {
                    if (mult > (0xFFFFFFFFFFFFFFFFULL >> 1)) return 0ULL;
                    mult <<= 1;
                    cur = a;
                    continue;
                }
                // Non-equal CAT of pure powers (shallow check via lead0 + ts/sh)
                uint32_t p0 = 0u, q0 = 0u;
                int32_t shv = 0;
                if (lo(cur) == 0 && sh_exact(cur, shv) && lead0_pair_dir(cur, eff_rev, p0, q0)) {
                    int32_t eff_sh = eff_rev ? -shv : shv;
                    if (p0 == 0u && q0 > 0u && eff_sh == -static_cast<int32_t>(q0)) {
                        uint64_t q64 = static_cast<uint64_t>(q0);
                        return (mult <= (0xFFFFFFFFFFFFFFFFULL / q64)) ? (mult * q64) : 0ULL;
                    }
                }
                return 0ULL;
            }
            return 0ULL;
        }
        return 0ULL;
    }

    // Read-only O(k) recognition of arithmetic comb `B_k` built via `B_i = (X^{-s_i} ; B_{i-1} ; X^{s_i}) ; B_{i-1}`
    // (or reversed child order). Certifies base bump support `[base_lo, base_hi)` via `lead0_pair` + `FixesGeOne`!
    __host__ __device__ IN4IN_NOINLINE bool detect_h4_arith_comb(
        uint32_t comb_rope, H4ArithCombDesc& out_desc
    ) const {
        uint32_t cur = comb_rope;
        uint64_t count = 1ULL;
        uint64_t stride = 0ULL;
        uint64_t expected_next_shift = 0ULL;
        uint32_t levels = 0u;

        while (levels < 52u && kind(cur) == ROPE_KIND_CAT) {
            uint32_t c_l = left(cur);
            uint32_t c_r = right(cur);
            // Match `(((-S) ; sub) ; S) ; sub`, `sub ; (((-S) ; sub) ; S)`, OR merged-base conjugation
            // `(((-S_c) ; base) ; S_c) ; (((-S_p) ; base) ; S_p)` where `sh = S_c - S_p`!
            uint32_t plain_part = ROPE_ID;
            bool ok_lvl = false;
            auto extract_conj = [&](uint32_t r, uint32_t& out_mid, uint64_t& out_sh) -> bool {
                if (kind(r) != ROPE_KIND_CAT) return false;
                uint32_t rl = left(r), rr = right(r);
                if (kind(rl) == ROPE_KIND_CAT) {
                    uint64_t shr = as_pure_del0_pow(rr, false);
                    uint64_t shl = as_pure_del0_pow(left(rl), true);
                    if (shr > 0ULL && shr == shl) { out_mid = right(rl); out_sh = shr; return true; }
                }
                if (kind(rr) == ROPE_KIND_CAT) {
                    uint64_t shr = as_pure_del0_pow(right(rr), false);
                    uint64_t shl = as_pure_del0_pow(rl, true);
                    if (shr > 0ULL && shr == shl) { out_mid = left(rr); out_sh = shr; return true; }
                }
                return false;
            };
            for (int side = 0; side < 2; ++side) {
                uint32_t cand_c = (side == 0) ? c_l : c_r;
                uint32_t cand_p = (side == 0) ? c_r : c_l;
                uint32_t mid_c = ROPE_ID;
                uint64_t sh_c = 0ULL;
                if (!extract_conj(cand_c, mid_c, sh_c)) continue;
                uint64_t eff_sh = 0ULL;
                if (mid_c == cand_p) {
                    eff_sh = sh_c;
                } else {
                    uint32_t mid_p = ROPE_ID;
                    uint64_t sh_p = 0ULL;
                    if (extract_conj(cand_p, mid_p, sh_p) && mid_p == mid_c && sh_c > sh_p) {
                        eff_sh = sh_c - sh_p;
                    }
                }
                if (eff_sh > 0ULL) {
                    if (levels == 0u) {
                        expected_next_shift = eff_sh;
                    } else {
                        if (eff_sh * 2ULL != expected_next_shift) continue;
                        expected_next_shift = eff_sh;
                    }
                    plain_part = cand_p;
                    ok_lvl = true;
                    break;
                }
            }
            if (!ok_lvl) break;
            stride = expected_next_shift;
            count <<= 1;
            cur = plain_part;
            levels += 1u;
        }
        if (levels == 0u || stride == 0ULL) return false;
        // Certify base bump `cur` fixes `>= 1` (`FixesGeOne`) AND has exact finite zero-ray support `[1, 1 + stride)`
        // via exact `lead0_pair(cur)` (`p0 == q0` => fixes all `z >= p0`!)
        if (!is_fixes_ge_one(cur)) return false;
        uint32_t p0 = 0u, q0 = 0u;
        if (!lead0_pair(cur, p0, q0) || p0 != q0) return false;
        // Also check `cur` fixes `(1/2, 1]` (`z == 0`) or starts at `base_lo = 1` when `p0 == 1 + stride`:
        uint64_t base_hi = static_cast<uint64_t>(p0);
        uint64_t base_lo = (base_hi > stride) ? (base_hi - stride) : 0ULL;
        if (base_hi - base_lo > stride) return false;
        out_desc = H4ArithCombDesc{
            cur, 0ULL, stride, count, base_lo, base_hi,
            base_lo, (count - 1ULL) * stride + base_hi
        };
        return true;
    }

    // Highway #4 `CombOrbitJump` Evaluator for `F_k = (B_k ; X^{dz_post})^{power}` on `(0, b_in)`!
    // Consumes `b_in` (+1 RC), returns exact canonical output `(out_s, out_bit)` (+1 RC) and telemetry!
    __host__ __device__ IN4IN_NOINLINE bool eval_highway4_comb_orbit_l1(
        uint32_t root_rope, uint32_t b_in,
        int32_t& out_s, uint32_t& out_bit,
        uint64_t& out_base_evals, uint64_t& out_orbit_jumps, uint64_t& out_steps_skipped,
        L1Stats& st, FlatEraBuf& era, EvalFrame* estk
    ) const {
        out_base_evals = 0ULL;
        out_orbit_jumps = 0ULL;
        out_steps_skipped = 0ULL;

        // 1. Unwind squaring / `ROPE_KIND_POW` tower `root_rope == base_step^{power}`
        uint32_t step_r = root_rope;
        uint64_t power = 1ULL;
        for (int i = 0; i < 60; ++i) {
            uint32_t k = kind(step_r);
            if (k == ROPE_KIND_POW) {
                uint64_t pe = pow_exp(step_r);
                if (pe == 0ULL || power > (0xFFFFFFFFFFFFFFFFULL / pe)) break;
                power *= pe;
                step_r = left(step_r);
            } else if (k == ROPE_KIND_CAT && left(step_r) == right(step_r)) {
                if (power > (0xFFFFFFFFFFFFFFFFULL >> 1)) break;
                power <<= 1;
                step_r = left(step_r);
            } else {
                break;
            }
        }
        auto decline = [&]() -> bool {
            era.push_bit(b_in);
            drain_era(era);
            return false;
        };
        if (power < 2ULL || kind(step_r) != ROPE_KIND_CAT) return decline();

        // 2. Recognize `step_r = comb_rope ; X^{dz_post}`
        uint32_t comb_r = left(step_r);
        uint32_t post_r = right(step_r);
        uint64_t dz_post = as_pure_del0_pow(post_r, false);
        if (dz_post == 0ULL) return decline();
        H4ArithCombDesc cd{};
        if (!detect_h4_arith_comb(comb_r, cd)) return decline();
        if (dz_post != cd.stride) return decline(); // exact period P = 1 shift-equivariant resonance!

        // Verify base bump fixes `z < cd.base_lo` via exact `eval_bbox_stackless` on `0^{z} 1` if `base_lo > 0`:
        // For `cd.base_lo == 1`: check `B_0` on `(0, 10)` (`3/4 in (1/2, 1]`): `B_0(3/4) == 3/4` with `pop == push == 1`!
        if (cd.base_lo == 1ULL) {
            uint32_t probe = bits.bit_cat_move(BIT_ONE, BIT_ZERO, st, era);
            BBoxRes pr = eval_bbox_stackless(cd.base_g, false, 0, probe, st, era, estk);
            bool fix_z0 = (pr.s_out == 0 && bits.bit_eq_sync(pr.pop, pr.push, st) &&
                           bits.length(pr.pop) <= FlatLen::one());
            era.push_bit(pr.push); era.push_bit(pr.pop); era.push_bit(pr.rem);
            drain_era(era);
            if (!fix_z0) return decline();
        }

        // 3. Evaluate `step_r^{power}(0, b_in)` via exact Shift-Normalized Comb + `CombOrbitJump`!
        uint32_t cur_b = b_in;
        uint64_t rem = power;

        while (rem > 0ULL) {
            FlatLen z_fl = bits.lead_zeros(cur_b);
            if (!z_fl.fits_u64()) { era.push_bit(cur_b); drain_era(era); return false; }
            uint64_t z_cur = z_fl.as_u64();

            // Shortcut A: Strictly AFTER comb (`z_cur >= cd.z_hi`) -> pure `X^{rem * dz_post}` in O(1)!
            if (z_cur >= cd.z_hi) {
                uint64_t add_z = rem * dz_post;
                uint32_t zs = bits.mk_zeros(FlatLen::from_u64(add_z), st, era);
                cur_b = bits.bit_cat_move(zs, cur_b, st, era);
                out_orbit_jumps += 1ULL;
                out_steps_skipped += rem;
                rem = 0ULL;
                break;
            }
            // Shortcut B: Strictly BEFORE comb (`z_cur < cd.z_lo`) -> skip until entering comb!
            if (z_cur < cd.z_lo) {
                uint64_t t_max = (cd.z_lo - 1ULL - z_cur) / dz_post + 1ULL;
                uint64_t t_skip = (rem < t_max) ? rem : t_max;
                uint32_t zs = bits.mk_zeros(FlatLen::from_u64(t_skip * dz_post), st, era);
                cur_b = bits.bit_cat_move(zs, cur_b, st, era);
                out_orbit_jumps += 1ULL;
                out_steps_skipped += t_skip;
                rem -= t_skip;
                continue;
            }

            // Inside comb band `[z_lo, z_hi)`: compute bump index `r = (z_cur - base_lo) / stride`!
            uint64_t r_idx = (z_cur - cd.base_lo) / cd.stride;
            uint64_t shift = r_idx * cd.stride;
            uint32_t loc_in = (shift > 0ULL)
                ? bits.bit_drop_move(bits.retain(cur_b), FlatLen::from_u64(shift), st, era)
                : bits.retain(cur_b);

            // Evaluate 1 normalized base bump `cd.base_g(0, loc_in)`!
            BBoxRes t1 = eval_bbox_stackless(cd.base_g, false, 0, loc_in, st, era, estk);
            out_base_evals += 1ULL;
            if (t1.s_out != 0) {
                era.push_bit(t1.push); era.push_bit(t1.pop); era.push_bit(t1.rem);
                era.push_bit(cur_b); drain_era(era);
                return false;
            }

            // Analyze local piece `t1.pop -> t1.push` relative to `z_loc = z_cur - shift`!
            FlatLen lz_pop  = bits.lead_zeros(t1.pop);
            FlatLen lz_push = bits.lead_zeros(t1.push);
            uint64_t t_band = cd.count - r_idx;
            if (rem < t_band) t_band = rem;

            bool jumped = false;
            if (t_band >= 2ULL && lz_pop == lz_push && lz_pop.fits_u64() &&
                lz_pop.as_u64() >= cd.base_lo && lz_pop.as_u64() < cd.base_hi) {
                uint32_t q1 = bits.bit_drop_move(bits.retain(t1.pop),  lz_pop,  st, era);
                uint32_t q2 = bits.bit_drop_move(bits.retain(t1.push), lz_push, st, era);
                FlatLen lq1 = bits.length(q1);
                FlatLen lq2 = bits.length(q2);

                // Case 1: `q1 == q2` (exact periodic shift across all `t_band` bumps!)
                if (lq1 == lq2 && bits.bit_eq_sync(q1, q2, st)) {
                    uint32_t zs = bits.mk_zeros(FlatLen::from_u64(t_band * dz_post), st, era);
                    cur_b = bits.bit_cat_move(zs, cur_b, st, era);
                    rem -= t_band;
                    out_orbit_jumps += 1ULL;
                    out_steps_skipped += (t_band - 1ULL);
                    jumped = true;
                }
                // Case 2: `q2 = q1 ++ d_str` (contracting local germ -- exact `ZeroCombStepSLP`!)
                else if (lq2 > lq1 && bits.bit_is_prefix_sync(q1, q2, st)) {
                    uint32_t d_str = bits.bit_drop_move(bits.retain(q2), lq1, st, era);
                    uint32_t d_pow = bits.mk_repeat_move(d_str, FlatLen::from_u64(t_band), st, era);
                    uint32_t z_tot = bits.mk_zeros(FlatLen::from_u64(shift + lz_pop.as_u64() + t_band * dz_post), st, era);
                    uint32_t out_q = bits.bit_cat_move(bits.retain(q1), d_pow, st, era);
                    uint32_t out_h = bits.bit_cat_move(z_tot, out_q, st, era);
                    uint32_t new_b = bits.bit_cat_move(out_h, bits.retain(t1.rem), st, era);
                    era.push_bit(cur_b);
                    cur_b = new_b;
                    rem -= t_band;
                    out_orbit_jumps += 1ULL;
                    out_steps_skipped += (t_band - 1ULL);
                    jumped = true;
                }
                // Case 3: `q1 = q2 ++ d_str` (expanding/stripping local germ -- `CascUTLC_BF`!)
                else if (lq1 > lq2 && bits.bit_is_prefix_sync(q2, q1, st)) {
                    uint32_t d_str = bits.bit_drop_move(bits.retain(q1), lq2, st, era);
                    FlatLen ld = bits.length(d_str);
                    FlatLen max_m = FlatLen::from_u64(t_band - 1ULL);
                    FlatLen m = (bits.is_all_ones(d_str) && bits.is_all_ones(t1.rem))
                        ? max_m
                        : bits.count_prefix_repeats_sync(t1.rem, d_str, max_m, st, era);
                    uint64_t t_j = 1ULL + m.as_u64();
                    if (t_j >= 2ULL) {
                        uint32_t z_tot = bits.mk_zeros(FlatLen::from_u64(shift + lz_pop.as_u64() + t_j * dz_post), st, era);
                        uint32_t out_h = bits.bit_cat_move(z_tot, bits.retain(q2), st, era);
                        uint32_t rem_after = (bits.is_all_ones(d_str) && bits.is_all_ones(t1.rem))
                            ? BIT_EMPTY
                            : bits.bit_drop_move(bits.retain(t1.rem), m.mul(ld), st, era);
                        uint32_t new_b = bits.bit_cat_move(out_h, rem_after, st, era);
                        era.push_bit(cur_b);
                        cur_b = new_b;
                        rem -= t_j;
                        out_orbit_jumps += 1ULL;
                        out_steps_skipped += (t_j - 1ULL);
                        jumped = true;
                    }
                    era.push_bit(d_str);
                }
                era.push_bit(q1);
                era.push_bit(q2);
            }

            if (!jumped) {
                // Commit single normalized step + post-shift `dz_post`!
                uint32_t z_pre = bits.mk_zeros(FlatLen::from_u64(shift + dz_post), st, era);
                uint32_t body1 = bits.bit_cat_move(bits.retain(t1.push), bits.retain(t1.rem), st, era);
                uint32_t new_b = bits.bit_cat_move(z_pre, body1, st, era);
                era.push_bit(cur_b);
                cur_b = new_b;
                rem -= 1ULL;
            }
            era.push_bit(t1.push);
            era.push_bit(t1.pop);
            era.push_bit(t1.rem);
            drain_era(era);
        }

        out_s = 0;
        out_bit = bits.bit_strip_ones_move(cur_b, st, era);
        drain_era(era);
        return true;
    }
};

using L1StoreView = L1StoreViewT<false>;

} // namespace in4in
