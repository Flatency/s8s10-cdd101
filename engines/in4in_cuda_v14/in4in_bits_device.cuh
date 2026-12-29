// =============================================================================
// Candidate 101 (`s8s10-cdd101`) -- Sprint 54 Track 54F
// `in4in_bits_device.cuh`: Stackless Device + Host Layer-1 `BitSlab` Engine (v0.7)
//
// Features:
//   - Fixed-width 64B `L1BitSlot` + 64B `L1BitAuxSlot` + 64B `BigLimbSlot` (0B delta!)
//   - Sprint 52C Persistent Power-of-2 Left-Spine Binary-Lifting `JumpRope`
//     (`LeftSpineJumpHeader=8B`, `JumpBlockSlot=128B`, `BL_MAX_LEVELS=15`,
//      `left_depth` packed into spare upper 16b of `L1BitAuxSlot::big_mask`!)
//   - Lock-free 64-bit `atomicCAS` `CTL_MEMO` structural interning
//   - Lock-free ABA-tagged 64-bit Treiber free-lists + iterative `CTL_ERA`
//   - Lock-free seqlock `CTL_TRANS` Transport cache (keyed by monotonic UIDs)
//   - 100% Iterative Stackless `bit_cat`, `bit_cat_lazy`, `bit_drop`,
//     `bit_drop_front_with_hops` (`O(log |D|)`), `bit_take`, `bit_get_range64`,
//     `bit_lead_zeros_at`, `bit_lead_ones_at`, `sub_hash_exact`,
//     `verify_overlap` (`RepMod` + Conjugate Power + Fine-Wilf), `transport_range_sync`
//   - ZERO recursion, ZERO dynamic device `malloc`, `LOCAL: 0`!
// =============================================================================
#pragma once

#include "in4in_biglimb.cuh"

namespace in4in {

static constexpr uint64_t BIT_LIT_MAX = 64ULL;
static constexpr uint32_t TRANS_MAX_LIMBS = 12u;
static constexpr uint32_t ERA_RING_CAP = 262144u;
static constexpr uint32_t ERA_RING_MASK = ERA_RING_CAP - 1u;

struct EraItem {
    uint32_t tag;
    uint32_t idx;
};

struct FlatEraBuf {
    EraItem* ring;
    uint32_t mask;
    uint32_t head;
    uint32_t tail;

    __host__ __device__ __forceinline__ void push(uint32_t tag, uint32_t idx) {
        if ((tag == ERA_TAG_ROPE || tag == ERA_TAG_BIT) && idx < 3u) return;
        if (tag == ERA_TAG_BIGLIMB && idx == 0u) return;
        uint32_t pos = tail & mask;
        ring[pos] = EraItem{tag, idx};
        tail += 1u;
    }
    __host__ __device__ __forceinline__ void push_rope(uint32_t idx) { push(ERA_TAG_ROPE, idx); }
    __host__ __device__ __forceinline__ void push_bit(uint32_t idx)  { push(ERA_TAG_BIT, idx); }
    __host__ __device__ __forceinline__ bool empty() const { return head == tail; }
    __host__ __device__ __forceinline__ uint32_t len() const { return tail - head; }
    __host__ __device__ __forceinline__ EraItem pop() {
        EraItem it = ring[head & mask];
        head += 1u;
        return it;
    }
};

// =============================================================================
// Lock-Free Seqlock `CTL_TRANS` Table (up to 768-bit offsets, ABA-free UIDs)
// =============================================================================

struct TransSlot {
    uint32_t seq;
    uint32_t meta; // bit 31 = neg, low 8b = len
    uint64_t ua_uid;
    uint64_t ub_uid;
    uint64_t limbs[TRANS_MAX_LIMBS];
};

struct CtlTransView {
    TransSlot* slots;
    uint32_t   mask;

    __host__ __device__ __forceinline__ static void canonical_key(
        uint64_t ua, uint64_t ub, const FlatOff& off,
        uint64_t& out_a, uint64_t& out_b, FlatOff& out_off
    ) {
        if (ua < ub) {
            out_a = ua; out_b = ub; out_off = off;
        } else if (ua > ub) {
            out_a = ub; out_b = ua; out_off = off.negate();
        } else {
            out_a = ua; out_b = ub; out_off = off.neg ? off.negate() : off;
        }
    }

    __host__ __device__ __forceinline__ uint32_t key_hash(uint64_t ua, uint64_t ub, const FlatOff& off) const {
        uint64_t h = mix64((ua * 0x9e3779b97f4a7c15ULL) ^ ub ^ off.hash64());
        return static_cast<uint32_t>(h) & mask;
    }

    __host__ __device__ __forceinline__ bool contains(uint64_t ua, uint64_t ub, const FlatOff& off) const {
        if (slots == nullptr || off.mag.len > TRANS_MAX_LIMBS) return false;
        uint32_t base = key_hash(ua, ub, off);
        uint32_t want_meta = (off.neg ? (1u << 31) : 0u) | off.mag.len;
        for (uint32_t way = 0u; way < 2u; ++way) {
            const TransSlot& s = slots[(base + way) & mask];
            uint32_t s1 = cta_atomic_load_u32(&s.seq);
            if (s1 == 0u || (s1 & 1u) != 0u) continue;
            if (s.ua_uid != ua || s.ub_uid != ub || s.meta != want_meta) continue;
            bool eq = true;
            for (uint32_t i = 0u; i < off.mag.len; ++i) {
                if (s.limbs[i] != off.mag.limbs[i]) { eq = false; break; }
            }
            cta_fence();
            uint32_t s2 = cta_atomic_load_u32(&s.seq);
            if (eq && s1 == s2) return true;
        }
        return false;
    }

    __host__ __device__ __forceinline__ void insert(uint64_t ua, uint64_t ub, const FlatOff& off) const {
        if (slots == nullptr || off.mag.len > TRANS_MAX_LIMBS) return;
        uint32_t base = key_hash(ua, ub, off);
        uint32_t want_meta = (off.neg ? (1u << 31) : 0u) | off.mag.len;
        uint32_t way = 0u;
        if (cta_atomic_load_u32(&slots[base].seq) != 0u) {
            if (cta_atomic_load_u32(&slots[(base + 1u) & mask].seq) == 0u) {
                way = 1u;
            } else {
                way = static_cast<uint32_t>((ua ^ ub) & 1ULL);
            }
        }
        TransSlot& s = slots[(base + way) & mask];
        uint32_t cur = cta_atomic_load_u32(&s.seq);
        if ((cur & 1u) != 0u) return;
        if (cta_atomic_cas_u32(&s.seq, cur, cur + 1u) == cur) {
            s.ua_uid = ua;
            s.ub_uid = ub;
            s.meta = want_meta;
            for (uint32_t i = 0u; i < off.mag.len; ++i) s.limbs[i] = off.mag.limbs[i];
            cta_fence();
            cta_atomic_store_u32(&s.seq, cur + 2u);
        }
    }
};

// =============================================================================
// BitSlab Control, Stats & Explicit Preallocated Scratch Stacks (ZERO Recursion!)
// =============================================================================

struct L1Stats {
    uint64_t l1_steps;
    uint64_t ctor_steps;
    uint64_t bbox_steps;
    uint64_t bbox_skips;
    uint64_t dpda_steps;
    uint64_t orb_jumps;
    uint64_t pow_coalesces;
    uint64_t rep_mod_hits;
    uint64_t transport_steps;
    uint64_t transport_cache_hits;
    uint64_t transport_conj_hits;
    uint64_t transport_hash_rejects;
    uint64_t transport_fallbacks;
    uint64_t zmemo_hits;
    uint64_t base_pt_hits;
    uint64_t bit_memo_hits;
    uint64_t rope_memo_hits;
    uint64_t lcp_calls;
    uint64_t lcp_cancels;
    uint64_t conj_pow_folds;
    uint64_t lazy_lcp_triggers;
    uint64_t l0_bp_shortcut_hits;
    uint64_t orbit_memo_hits;
    uint64_t sym_canon_folds;
    uint64_t shortcut_hits;
    uint64_t bidir_zmemo_inserts;
    uint64_t orig_comm_kills;
    uint64_t orig_fast_comm;
    uint64_t orig_comm_audited;
    uint64_t orig_comm_audit_mismatches;
    uint64_t same_orig_ainf_audited;
    uint64_t same_orig_ainf_violations;
    uint64_t cut64_ann_hits;
    uint64_t cut64_comm_hits;
    uint64_t dyad_beta_exits;
    uint64_t dyad_pair_exits;
    uint64_t lead0_beta_hits;
    uint64_t rw_id_ann_hits;
    uint64_t gramcut_ann_hits;
    uint64_t gramcut_comm_hits;
    uint64_t gramcut_fallbacks;
    uint64_t gramcut_ops;
    uint64_t left_spine_jumps;
    uint64_t left_spine_hops_saved;
    uint64_t lift_peel_hits;
    uint64_t lcp_topdown_calls;
    uint64_t lcp_topdown_hops;
    uint64_t fixes_ge_one_hits;
    uint32_t gramcut_max_g;
    uint32_t max_bit_len_bits;
    uint32_t max_slot;
};

// =============================================================================
// Sprint 52C Persistent Power-of-2 Left-Spine Binary-Lifting `JumpRope` Slabs
// (0 bytes added to `L1BitSlot=64B` or `L1BitAuxSlot=64B`!)
// =============================================================================

static constexpr uint32_t BL_MAX_LEVELS = 15u; // 2^1=2 .. 2^15=32,768 left-spine hops!
static constexpr uint32_t BIT_AUX_HAS_JUMP = 1u << 15; // spare bit in L1BitAuxSlot::big_mask (0B delta!)

struct __align__(8) LeftSpineJumpHeader {
    uint32_t state_levels; // low 8b: 0=unset, 1=installing, 2=trivial, 3=ready; bits 8..15: levels (1..15)
    uint32_t block_idx;    // 1-based index into JumpBlockSlot slab (0 = NULL)
};

struct __align__(16) JumpBlockSlot {
    uint64_t entries[BL_MAX_LEVELS]; // ((uint64_t)rs_idx << 32) | (uint64_t)tgt_idx
    uint32_t next_free;
    uint32_t _pad;
};

struct JumpBlockCtrl {
    uint64_t             free_head; // (epoch_tag32 << 32) | head_idx32
    uint32_t             bump;      // starts at 1 (0 = NULL)
    uint32_t             cap;
    uint32_t             live;
    uint32_t             peak;
    uint32_t             allocated;
    uint32_t             reclaimed;
    LeftSpineJumpHeader* spine_jumps; // nullable; capacity = bit_cap (stored here to keep L0NetView slim!)
    JumpBlockSlot*       jump_blocks; // nullable; capacity = jump_block_cap
};

static_assert(sizeof(LeftSpineJumpHeader) ==   8, "LeftSpineJumpHeader must be 8B");
static_assert(sizeof(JumpBlockSlot)       == 128, "JumpBlockSlot must be 128B");

struct BitCtrl {
    uint64_t free_head;
    uint64_t next_uid;
    uint32_t bump; // starts at 3 (0=Empty, 1=Zero, 2=One)
    uint32_t cap;
    uint32_t live;
    uint32_t peak;
    uint32_t allocated;
    uint32_t reclaimed;
};

// Explicit iterative frames (preallocated in VRAM per worker, ZERO call-stack recursion!)
struct Range64Frame {
    uint32_t nd;
    uint32_t len;
    uint32_t dst_shift;
    FlatLen  start;
};

struct LeadRunFrame {
    uint32_t nd;
    FlatLen  pos;
    FlatLen  lim;
};

struct SubHashFrame {
    uint32_t nd;
    FlatLen  start;
    FlatLen  len;
};

// Track 66C / 67F1 / 68F1 Zero-Alloc Top-Down Synchronized LCP Frame
// Exact layout parity with `LeadRunFrame` & `SubHashFrame` -> reuses preallocated VRAM
// `lrun_stk[4096]` & `sh_stk[4096]` with 0 additional VRAM and LOCAL: 0!
struct LcpTopDownFrame {
    uint32_t nd;
    FlatLen  mult;
    FlatLen  off;
};
static_assert(sizeof(LcpTopDownFrame) == sizeof(LeadRunFrame), "LcpTopDownFrame must match LeadRunFrame");
static_assert(sizeof(LcpTopDownFrame) == sizeof(SubHashFrame), "LcpTopDownFrame must match SubHashFrame");

struct VerifyFrame {
    uint32_t a;
    uint32_t b;
    uint32_t op; // 0 = verify, 1 = post-order CTL_TRANS cache insert
    FlatOff  off;
};

struct WinEqFrame {
    uint32_t a;
    uint32_t b;
    FlatLen  oa;
    FlatLen  ob;
    FlatLen  lim;
};

template <bool SL = false>
struct BitSlabViewT {
    L1BitSlot*           hot;
    L1BitAuxSlot*        aux;
    BigLimbSlot*         big_limbs;
    BigLimbCtrl*         big_ctrl;
    uint64_t*            bit_memo;
    uint32_t             bit_memo_mask;
    CtlTransView   trans;
    BitCtrl*       ctrl;
    JumpBlockCtrl* jump_ctrl; // nullable (holds spine_jumps & jump_blocks pointers out-of-line!)

    // Scratch buffers (per-worker preallocated in device VRAM or host RAM)
    Range64Frame* r64_stk;
    LeadRunFrame* lrun_stk;
    SubHashFrame* sh_stk;
    VerifyFrame*  ver_stk;
    WinEqFrame*   win_stk;
    uint32_t*     sib_stk; // size 4096 (0..2047 siblings, 2048..4095 bl_ring)

    template <bool NewSL>
    __host__ __device__ __forceinline__ BitSlabViewT<NewSL> to_mode() const {
        return BitSlabViewT<NewSL>{
            hot, aux, big_limbs, big_ctrl, bit_memo, bit_memo_mask,
            trans, ctrl, jump_ctrl,
            r64_stk, lrun_stk, sh_stk, ver_stk, win_stk, sib_stk
        };
    }

    __host__ __device__ __forceinline__ static void init_constants(
        L1BitSlot* hot, L1BitAuxSlot* aux
    ) {
        // BIT_EMPTY = 0
        hot[BIT_EMPTY] = L1BitSlot{};
        hot[BIT_EMPTY].kind_flags = BIT_KIND_EMPTY | BIT_FLAG_ALL_ZEROS | BIT_FLAG_ALL_ONES;
        hot[BIT_EMPTY].rc = 0x3FFFFFFFu;
        aux[BIT_EMPTY] = L1BitAuxSlot{};
        aux[BIT_EMPTY].p1 = 1ULL;
        aux[BIT_EMPTY].p2 = 1ULL;
        aux[BIT_EMPTY].memo_bucket = MEMO_UNINTERNED;
        aux[BIT_EMPTY].uid = 0ULL;

        // BIT_ZERO = 1 ('0' -> digit 1)
        hot[BIT_ZERO] = L1BitSlot{};
        hot[BIT_ZERO].kind_flags = BIT_KIND_LIT | (1u << 4) | BIT_FLAG_ALL_ZEROS | (1u << 16);
        hot[BIT_ZERO].rc = 0x3FFFFFFFu;
        hot[BIT_ZERO].len_lo = 1ULL;
        hot[BIT_ZERO].h1 = 1ULL;
        hot[BIT_ZERO].h2 = 1ULL;
        hot[BIT_ZERO].head64 = 0ULL;
        aux[BIT_ZERO] = L1BitAuxSlot{};
        aux[BIT_ZERO].p1 = KR_B1;
        aux[BIT_ZERO].p2 = KR_B2;
        aux[BIT_ZERO].lz = 1ULL;
        aux[BIT_ZERO].tz = 1ULL;
        aux[BIT_ZERO].memo_bucket = MEMO_UNINTERNED;
        aux[BIT_ZERO].uid = 1ULL;

        // BIT_ONE = 2 ('1' -> digit 2, MSB = 1ULL << 63)
        hot[BIT_ONE] = L1BitSlot{};
        hot[BIT_ONE].kind_flags = BIT_KIND_LIT | (1u << 4) | BIT_FLAG_ALL_ONES | (1u << 16);
        hot[BIT_ONE].rc = 0x3FFFFFFFu;
        hot[BIT_ONE].len_lo = 1ULL;
        hot[BIT_ONE].h1 = 2ULL;
        hot[BIT_ONE].h2 = 2ULL;
        hot[BIT_ONE].head64 = (1ULL << 63);
        aux[BIT_ONE] = L1BitAuxSlot{};
        aux[BIT_ONE].p1 = KR_B1;
        aux[BIT_ONE].p2 = KR_B2;
        aux[BIT_ONE].lo = 1ULL;
        aux[BIT_ONE].to = 1ULL;
        aux[BIT_ONE].memo_bucket = MEMO_UNINTERNED;
        aux[BIT_ONE].uid = 2ULL;
    }

    __host__ __device__ __forceinline__ uint32_t kind(uint32_t idx) const {
        return cta_ld_ca_u32(&hot[idx].kind_flags) & 0xFu;
    }
    __host__ __device__ __forceinline__ uint32_t height(uint32_t idx) const {
        return cta_ld_ca_u32(&hot[idx].kind_flags) >> 16;
    }
    // Consecutive BIT_KIND_CAT left-child edges below `idx` (packed in spare upper 16b of `L1BitAuxSlot.big_mask`!)
    __host__ __device__ __forceinline__ uint32_t left_depth(uint32_t idx) const {
        return (idx < 3u) ? 0u : (cta_ld_ca_u32(&aux[idx].big_mask) >> 16);
    }
    __host__ __device__ __forceinline__ uint32_t jump_block_alloc_raw() const {
        if (jump_ctrl == nullptr || jump_ctrl->jump_blocks == nullptr) return 0u;
        JumpBlockSlot* jb_arr = jump_ctrl->jump_blocks;
        for (int i = 0; i < 64; ++i) {
            uint64_t head = cta_atomic_load_u64(&jump_ctrl->free_head);
            uint32_t idx = static_cast<uint32_t>(head & 0xFFFFFFFFULL);
            if (idx == 0u) {
                uint32_t fresh = cta_atomic_add_u32(&jump_ctrl->bump, 1u);
                if (fresh >= jump_ctrl->cap) return 0u;
                cta_atomic_add_u32(&jump_ctrl->allocated, 1u);
                uint32_t lv = cta_atomic_add_u32(&jump_ctrl->live, 1u) + 1u;
                cta_max_u32(&jump_ctrl->peak, lv);
                return fresh;
            }
            uint32_t tag = static_cast<uint32_t>(head >> 32);
            uint32_t next = cta_atomic_load_u32(&jb_arr[idx].next_free);
            uint64_t nh = (static_cast<uint64_t>(tag + 1u) << 32) | static_cast<uint64_t>(next);
            if (cta_atomic_cas_u64(&jump_ctrl->free_head, head, nh) == head) {
                cta_fence();
                cta_atomic_add_u32(&jump_ctrl->allocated, 1u);
                uint32_t lv = cta_atomic_add_u32(&jump_ctrl->live, 1u) + 1u;
                cta_max_u32(&jump_ctrl->peak, lv);
                return idx;
            }
        }
        uint32_t fresh = cta_atomic_add_u32(&jump_ctrl->bump, 1u);
        if (fresh >= jump_ctrl->cap) return 0u;
        cta_atomic_add_u32(&jump_ctrl->allocated, 1u);
        uint32_t lv = cta_atomic_add_u32(&jump_ctrl->live, 1u) + 1u;
        cta_max_u32(&jump_ctrl->peak, lv);
        return fresh;
    }
    __host__ __device__ __forceinline__ void jump_block_free_raw(uint32_t idx) const {
        if (idx == 0u || jump_ctrl == nullptr || jump_ctrl->jump_blocks == nullptr) return;
        JumpBlockSlot* jb_arr = jump_ctrl->jump_blocks;
        cta_atomic_add_u32(&jump_ctrl->reclaimed, 1u);
        cta_atomic_sub_u32(&jump_ctrl->live, 1u);
        for (int i = 0; i < 1024; ++i) {
            uint64_t head = cta_atomic_load_u64(&jump_ctrl->free_head);
            uint32_t old_idx = static_cast<uint32_t>(head & 0xFFFFFFFFULL);
            uint32_t tag = static_cast<uint32_t>(head >> 32);
            jb_arr[idx].next_free = old_idx;
            cta_fence();
            uint64_t nh = (static_cast<uint64_t>(tag + 1u) << 32) | static_cast<uint64_t>(idx);
            if (cta_atomic_cas_u64(&jump_ctrl->free_head, head, nh) == head) return;
        }
    }
    __host__ __device__ __forceinline__ bool try_binary_lift_header(
        uint32_t idx, uint32_t& out_bidx, uint32_t& out_levels
    ) const {
        if (jump_ctrl == nullptr || jump_ctrl->spine_jumps == nullptr || idx < 3u) return false;
        LeftSpineJumpHeader* sj = jump_ctrl->spine_jumps;
        uint32_t st = cta_atomic_load_u32(&sj[idx].state_levels);
        if ((st & 0xFFu) == 3u) {
            uint32_t levels = (st >> 8) & 0xFFu;
            uint32_t bidx = sj[idx].block_idx;
            if (bidx != 0u && levels > 0u) {
                out_bidx = bidx;
                out_levels = levels;
                return true;
            }
        }
        return false;
    }
    __host__ __device__ __forceinline__ void binary_lift_entry(
        uint32_t bidx, uint32_t level_1based, uint32_t& out_tgt, uint32_t& out_rs
    ) const {
        uint64_t raw = jump_ctrl->jump_blocks[bidx].entries[level_1based - 1u];
        out_tgt = static_cast<uint32_t>(raw & 0xFFFFFFFFULL);
        out_rs  = static_cast<uint32_t>(raw >> 32);
    }
    __host__ __device__ __forceinline__ bool try_binary_lift_level(
        uint32_t idx, uint32_t level_1based, uint32_t& out_tgt, uint32_t& out_rs
    ) const {
        uint32_t bidx = 0u, levels = 0u;
        if (!try_binary_lift_header(idx, bidx, levels)) return false;
        if (level_1based >= 1u && level_1based <= levels) {
            binary_lift_entry(bidx, level_1based, out_tgt, out_rs);
            return true;
        }
        return false;
    }
    __host__ __device__ __forceinline__ bool is_all_zeros(uint32_t idx) const {
        return (cta_ld_ca_u32(&hot[idx].kind_flags) & BIT_FLAG_ALL_ZEROS) != 0u;
    }
    __host__ __device__ __forceinline__ bool is_all_ones(uint32_t idx) const {
        return (cta_ld_ca_u32(&hot[idx].kind_flags) & BIT_FLAG_ALL_ONES) != 0u;
    }
    __host__ __device__ __forceinline__ uint32_t left(uint32_t idx) const { return cta_ld_ca_u32(&hot[idx].left_idx); }
    __host__ __device__ __forceinline__ uint32_t right(uint32_t idx) const { return cta_ld_ca_u32(&hot[idx].right_idx); }
    __host__ __device__ __forceinline__ uint64_t h1(uint32_t idx) const { return cta_ld_ca_u64(&hot[idx].h1); }
    __host__ __device__ __forceinline__ uint64_t h2(uint32_t idx) const { return cta_ld_ca_u64(&hot[idx].h2); }
    __host__ __device__ __forceinline__ uint64_t p1(uint32_t idx) const { return cta_ld_ca_u64(&aux[idx].p1); }
    __host__ __device__ __forceinline__ uint64_t p2(uint32_t idx) const { return cta_ld_ca_u64(&aux[idx].p2); }
    __host__ __device__ __forceinline__ uint64_t head64(uint32_t idx) const { return cta_ld_ca_u64(&hot[idx].head64); }
    __host__ __device__ __forceinline__ uint64_t uid(uint32_t idx) const { return cta_ld_ca_u64(&aux[idx].uid); }

    __host__ __device__ __forceinline__ FlatLen length(uint32_t idx) const {
        if (idx == BIT_EMPTY) return FlatLen::zero();
        if (idx <= BIT_ONE) return FlatLen::one();
        const L1BitSlot& s = hot[idx];
        if ((s.kind_flags & BIT_FLAG_BIG_LEN) != 0u) {
            return biglimb_load_len(big_limbs, static_cast<uint32_t>(s.len_lo));
        }
        return FlatLen::from_u128_parts(s.len_lo, s.len_hi);
    }

    __host__ __device__ __forceinline__ FlatLen rep_count(uint32_t idx) const {
        const L1BitSlot& s = hot[idx];
        if ((s.kind_flags & BIT_FLAG_BIG_COUNT) != 0u) {
            return biglimb_load_len(big_limbs, static_cast<uint32_t>(s.val_or_cnt));
        }
        return FlatLen::from_u64(s.val_or_cnt);
    }

    __host__ __device__ __forceinline__ FlatLen load_aux_run(uint32_t idx, uint32_t bit_pos, uint64_t raw) const {
        if ((aux[idx].big_mask & (1u << bit_pos)) != 0u) {
            return biglimb_load_len(big_limbs, static_cast<uint32_t>(raw));
        }
        return FlatLen::from_u64(raw);
    }

    __host__ __device__ __forceinline__ FlatLen lead_zeros(uint32_t idx) const {
        return load_aux_run(idx, 0u, aux[idx].lz);
    }
    __host__ __device__ __forceinline__ FlatLen lead_ones(uint32_t idx) const {
        return load_aux_run(idx, 1u, aux[idx].lo);
    }
    __host__ __device__ __forceinline__ FlatLen trail_zeros(uint32_t idx) const {
        return load_aux_run(idx, 2u, aux[idx].tz);
    }
    __host__ __device__ __forceinline__ FlatLen trail_ones(uint32_t idx) const {
        return load_aux_run(idx, 3u, aux[idx].to);
    }

    __host__ __device__ __forceinline__ uint32_t retain(uint32_t idx) const {
        if (idx >= 3u) {
            if constexpr (SL) hot[idx].rc += 1u;
            else cta_atomic_add_u32(&hot[idx].rc, 1u);
        }
        return idx;
    }

    __host__ __device__ __forceinline__ bool try_retain(uint32_t idx) const {
        if (idx < 3u) return true;
        if constexpr (SL) {
            uint32_t cur = hot[idx].rc;
            if (cur == 0u) return false;
            hot[idx].rc = cur + 1u;
            return true;
        } else {
            uint32_t cur = cta_atomic_load_rlx_u32(&hot[idx].rc);
            for (int i = 0; i < 64 && cur != 0u; ++i) {
                uint32_t prev = cta_atomic_cas_u32(&hot[idx].rc, cur, cur + 1u);
                if (prev == cur) return true;
                cur = prev;
            }
            return false;
        }
    }

    __host__ __device__ __forceinline__ bool try_retain_uid(uint32_t idx, uint64_t want_uid, FlatEraBuf& era) const {
        if (idx < 3u) return static_cast<uint64_t>(idx) == want_uid;
        if (!try_retain(idx)) return false;
        if constexpr (!SL) cta_fence();
        if (aux[idx].uid == want_uid) return true;
        era.push_bit(idx);
        return false;
    }

    __host__ __device__ __forceinline__ uint32_t alloc_raw() const {
        if constexpr (SL) {
            uint32_t idx = static_cast<uint32_t>(ctrl->free_head & 0xFFFFFFFFULL);
            if (idx != 0u) {
                ctrl->free_head = static_cast<uint64_t>(hot[idx].left_idx);
            } else {
                idx = ctrl->bump;
                if (idx >= ctrl->cap) return 0u;
                ctrl->bump = idx + 1u;
            }
            ctrl->allocated += 1u;
            uint32_t lv = ++ctrl->live;
            if (lv > ctrl->peak) ctrl->peak = lv;
            return idx;
        } else {
            for (int i = 0; i < 64; ++i) {
                uint64_t head = cta_atomic_load_u64(&ctrl->free_head);
                uint32_t idx = static_cast<uint32_t>(head & 0xFFFFFFFFULL);
                if (idx == 0u) {
                    uint32_t fresh = cta_atomic_add_u32(&ctrl->bump, 1u);
                    if (fresh >= ctrl->cap) return 0u;
                    cta_atomic_add_u32(&ctrl->allocated, 1u);
                    uint32_t lv = cta_atomic_add_u32(&ctrl->live, 1u) + 1u;
                    cta_max_u32(&ctrl->peak, lv);
                    return fresh;
                }
                uint32_t tag = static_cast<uint32_t>(head >> 32);
                uint32_t next = cta_atomic_load_rlx_u32(&hot[idx].left_idx);
                uint64_t nh = (static_cast<uint64_t>(tag + 1u) << 32) | static_cast<uint64_t>(next);
                if (cta_atomic_cas_u64(&ctrl->free_head, head, nh) == head) {
                    cta_atomic_add_u32(&ctrl->allocated, 1u);
                    uint32_t lv = cta_atomic_add_u32(&ctrl->live, 1u) + 1u;
                    cta_max_u32(&ctrl->peak, lv);
                    return idx;
                }
            }
            uint32_t fresh = cta_atomic_add_u32(&ctrl->bump, 1u);
            if (fresh >= ctrl->cap) return 0u;
            cta_atomic_add_u32(&ctrl->allocated, 1u);
            uint32_t lv = cta_atomic_add_u32(&ctrl->live, 1u) + 1u;
            cta_max_u32(&ctrl->peak, lv);
            return fresh;
        }
    }

    __host__ __device__ __forceinline__ void free_raw(uint32_t idx) const {
        if (idx < 3u) return;
        if constexpr (SL) {
            ctrl->reclaimed += 1u;
            ctrl->live -= 1u;
            hot[idx].left_idx = static_cast<uint32_t>(ctrl->free_head & 0xFFFFFFFFULL);
            ctrl->free_head = static_cast<uint64_t>(idx);
            return;
        } else {
            cta_atomic_add_u32(&ctrl->reclaimed, 1u);
            cta_atomic_sub_u32(&ctrl->live, 1u);
            for (int i = 0; i < 1024; ++i) {
                uint64_t head = cta_atomic_load_u64(&ctrl->free_head);
                uint32_t old_idx = static_cast<uint32_t>(head & 0xFFFFFFFFULL);
                uint32_t tag = static_cast<uint32_t>(head >> 32);
                hot[idx].left_idx = old_idx;
                cta_fence();
                uint64_t nh = (static_cast<uint64_t>(tag + 1u) << 32) | static_cast<uint64_t>(idx);
                if (cta_atomic_cas_u64(&ctrl->free_head, head, nh) == head) return;
            }
        }
    }

    __host__ __device__ __forceinline__ void era_release_one(uint32_t idx, FlatEraBuf& era) const {
        if (idx < 3u) return;
        if constexpr (SL) {
            uint32_t prev = hot[idx].rc;
            hot[idx].rc = prev - 1u;
            if (prev != 1u) return;
            uint32_t bidx = aux[idx].memo_bucket;
            if (bidx != MEMO_UNINTERNED && bit_memo != nullptr) {
                uint64_t h = compute_slot_hash(idx);
                uint64_t expected = pack_memo_entry(h, idx);
                if (bit_memo[bidx] == expected) bit_memo[bidx] = MEMO_TOMB;
            }
        } else {
            uint32_t prev = cta_atomic_sub_u32(&hot[idx].rc, 1u);
            if (prev != 1u) return;
            // Clear CTL_MEMO bucket
            uint32_t bidx = cta_atomic_load_u32(&aux[idx].memo_bucket);
            if (bidx != MEMO_UNINTERNED && bit_memo != nullptr) {
                uint64_t h = compute_slot_hash(idx);
                uint64_t expected = pack_memo_entry(h, idx);
                cta_atomic_cas_u64(&bit_memo[bidx], expected, MEMO_TOMB);
            }
        }

        // Release BigLimb chains & (ONLY if BIT_AUX_HAS_JUMP is set!) attached JumpBlockSlot
        uint32_t kf = hot[idx].kind_flags;
        if ((kf & BIT_FLAG_BIG_LEN) != 0u) {
            biglimb_release(big_limbs, big_ctrl, static_cast<uint32_t>(hot[idx].len_lo));
        }
        if ((kf & BIT_FLAG_BIG_COUNT) != 0u) {
            biglimb_release(big_limbs, big_ctrl, static_cast<uint32_t>(hot[idx].val_or_cnt));
        }
        uint32_t bm = aux[idx].big_mask;
        if ((bm & BIT_AUX_HAS_JUMP) != 0u && jump_ctrl != nullptr) {
            LeftSpineJumpHeader* sj = jump_ctrl->spine_jumps;
            JumpBlockSlot* jb_arr = jump_ctrl->jump_blocks;
            if (sj != nullptr) {
                uint32_t jst = cta_atomic_exch_u32(&sj[idx].state_levels, 0u);
                if ((jst & 0xFFu) == 3u) {
                    uint32_t levels = (jst >> 8) & 0xFFu;
                    uint32_t jb = cta_atomic_exch_u32(&sj[idx].block_idx, 0u);
                    if (jb != 0u && jb_arr != nullptr) {
                        uint32_t lim = (levels < BL_MAX_LEVELS) ? levels : BL_MAX_LEVELS;
                        for (uint32_t lv = 0u; lv < lim; ++lv) {
                            uint64_t raw = jb_arr[jb].entries[lv];
                            uint32_t rs = static_cast<uint32_t>(raw >> 32);
                            if (rs >= 3u) era.push_bit(rs);
                        }
                        jump_block_free_raw(jb);
                    }
                }
            }
        }
        if (bm & 1u) biglimb_release(big_limbs, big_ctrl, static_cast<uint32_t>(aux[idx].lz));
        if (bm & 2u) biglimb_release(big_limbs, big_ctrl, static_cast<uint32_t>(aux[idx].lo));
        if (bm & 4u) biglimb_release(big_limbs, big_ctrl, static_cast<uint32_t>(aux[idx].tz));
        if (bm & 8u) biglimb_release(big_limbs, big_ctrl, static_cast<uint32_t>(aux[idx].to));

        // Enqueue child BitSlots
        uint32_t k = kf & 0xFu;
        if (k == BIT_KIND_REP) {
            era.push_bit(hot[idx].left_idx);
        } else if (k == BIT_KIND_CAT) {
            era.push_bit(hot[idx].left_idx);
            era.push_bit(hot[idx].right_idx);
        }
        free_raw(idx);
    }

    __host__ __device__ __forceinline__ static uint64_t key_hash(
        uint32_t k, uint32_t l_idx, uint32_t r_idx, uint64_t val, uint32_t blen, const FlatLen& extra
    ) {
        uint64_t h = static_cast<uint64_t>(k) * FX_K;
        h = (rotl64(h, 5u) ^ ((static_cast<uint64_t>(l_idx) << 32) | r_idx)) * FX_K;
        h = (rotl64(h, 5u) ^ val) * FX_K;
        h = (rotl64(h, 5u) ^ static_cast<uint64_t>(blen)) * FX_K;
        h = (rotl64(h, 5u) ^ extra.hash64()) * FX_K;
        return mix64(h);
    }

    __host__ __device__ __forceinline__ uint64_t compute_slot_hash(uint32_t idx) const {
        uint32_t k = kind(idx);
        if (k == BIT_KIND_LIT) {
            uint32_t bl = static_cast<uint32_t>(hot[idx].len_lo);
            return key_hash(BIT_KIND_LIT, 0u, 0u, hot[idx].head64, bl, FlatLen::zero());
        }
        if (k == BIT_KIND_ZEROS) {
            FlatLen ln = length(idx);
            return key_hash(BIT_KIND_ZEROS, 0u, 0u, 0ULL, 0u, ln);
        }
        if (k == BIT_KIND_REP) {
            FlatLen cnt = rep_count(idx);
            return key_hash(BIT_KIND_REP, hot[idx].left_idx, 0u, 0ULL, 0u, cnt);
        }
        return key_hash(BIT_KIND_CAT, hot[idx].left_idx, hot[idx].right_idx, 0ULL, 0u, FlatLen::zero());
    }

    __host__ __device__ __forceinline__ bool slot_matches(
        uint32_t sidx, uint32_t k, uint32_t l_idx, uint32_t r_idx,
        uint64_t val, uint32_t blen, const FlatLen& extra
    ) const {
        if (kind(sidx) != k) return false;
        if (k == BIT_KIND_LIT) {
            return (hot[sidx].len_lo == blen) && (hot[sidx].head64 == val);
        }
        if (k == BIT_KIND_ZEROS) {
            return length(sidx) == extra;
        }
        if (k == BIT_KIND_REP) {
            return (hot[sidx].left_idx == l_idx) && (rep_count(sidx) == extra);
        }
        return (hot[sidx].left_idx == l_idx) && (hot[sidx].right_idx == r_idx);
    }

    // Sprint 66F (`v13`, ported from `65F` `v0.9.0`): single-pass `lookup_or_free` records
    // the first free/tombstone bucket so `alloc_bit_interned` inserts in ONE pass!
    __host__ __device__ __forceinline__ uint32_t lookup_or_free(
        uint64_t hash, uint32_t k, uint32_t l_idx, uint32_t r_idx,
        uint64_t val, uint32_t blen, const FlatLen& extra, L1Stats& st, FlatEraBuf& era,
        uint32_t& out_first_free, uint64_t& out_first_old
    ) const {
        out_first_free = NULL_IDX;
        out_first_old  = MEMO_EMPTY;
        if (bit_memo == nullptr) return NULL_IDX;
        uint32_t fp = memo_entry_fp(hash);
        uint32_t start = static_cast<uint32_t>(hash) & bit_memo_mask;
        for (uint32_t step = 0u; step < MEMO_MAX_PROBE; ++step) {
            uint32_t bidx = (start + step) & bit_memo_mask;
            uint64_t raw;
            if constexpr (SL) raw = bit_memo[bidx];
            else              raw = cta_atomic_load_rlx_u64(&bit_memo[bidx]);
            if (raw == MEMO_EMPTY) {
                if (out_first_free == NULL_IDX) { out_first_free = bidx; out_first_old = MEMO_EMPTY; }
                return NULL_IDX;
            }
            if (raw == MEMO_TOMB) {
                if (out_first_free == NULL_IDX) { out_first_free = bidx; out_first_old = MEMO_TOMB; }
                continue;
            }
            if (static_cast<uint32_t>(raw >> 32) != fp) continue;
            uint32_t sidx = static_cast<uint32_t>(raw & 0xFFFFFFFFULL);
            if (try_retain(sidx)) {
                if (slot_matches(sidx, k, l_idx, r_idx, val, blen, extra)) {
                    st.bit_memo_hits += 1ULL;
                    return sidx;
                }
                era.push_bit(sidx);
            } else {
                if constexpr (SL) {
                    bit_memo[bidx] = MEMO_TOMB;
                    if (out_first_free == NULL_IDX) { out_first_free = bidx; out_first_old = MEMO_TOMB; }
                } else {
                    if (cta_atomic_cas_u64(&bit_memo[bidx], raw, MEMO_TOMB) == raw &&
                        out_first_free == NULL_IDX) {
                        out_first_free = bidx; out_first_old = MEMO_TOMB;
                    }
                }
            }
        }
        return NULL_IDX;
    }

    __host__ __device__ IN4IN_NOINLINE uint32_t alloc_bit_interned(
        uint64_t hash, uint32_t first_free_hint, uint64_t first_old_hint,
        uint32_t k, const FlatLen& tot_len, uint32_t h_val,
        const FlatLen& lz, const FlatLen& lo, const FlatLen& tz, const FlatLen& to,
        uint64_t h1v, uint64_t h2v, uint64_t p1v, uint64_t p2v,
        uint64_t head64v, const FlatLen& rep_cnt,
        uint32_t l_idx, uint32_t r_idx, uint64_t key_val, uint32_t key_blen,
        const FlatLen& key_extra, L1Stats& st, FlatEraBuf& era
    ) const {
        uint32_t nidx = alloc_raw();
        if (nidx == 0u) return BIT_EMPTY;

        uint32_t flags = k | ((key_blen & 0xFFu) << 4) | ((h_val & 0xFFFFu) << 16);
        if (lz == tot_len) flags |= BIT_FLAG_ALL_ZEROS;
        if (lo == tot_len) flags |= BIT_FLAG_ALL_ONES;

        L1BitSlot& hs = hot[nidx];
        L1BitAuxSlot& as = aux[nidx];
        hs.left_idx = l_idx;
        hs.right_idx = r_idx;
        if (tot_len.fits_u128()) {
            hs.len_lo = (tot_len.len >= 1u) ? tot_len.limbs[0] : 0ULL;
            hs.len_hi = (tot_len.len >= 2u) ? tot_len.limbs[1] : 0ULL;
        } else {
            flags |= BIT_FLAG_BIG_LEN;
            hs.len_lo = biglimb_store_len(big_limbs, big_ctrl, tot_len);
            hs.len_hi = 0ULL;
        }
        hs.h1 = h1v;
        hs.h2 = h2v;
        hs.head64 = head64v;
        if (k == BIT_KIND_REP) {
            if (rep_cnt.fits_u64()) {
                hs.val_or_cnt = rep_cnt.as_u64();
            } else {
                flags |= BIT_FLAG_BIG_COUNT;
                hs.val_or_cnt = biglimb_store_len(big_limbs, big_ctrl, rep_cnt);
            }
        } else {
            hs.val_or_cnt = 0ULL;
        }
        hs.kind_flags = flags;

        uint32_t bm = 0u;
        as.p1 = p1v;
        as.p2 = p2v;
        if (lz.fits_u64()) { as.lz = lz.as_u64(); } else { bm |= 1u; as.lz = biglimb_store_len(big_limbs, big_ctrl, lz); }
        if (lo.fits_u64()) { as.lo = lo.as_u64(); } else { bm |= 2u; as.lo = biglimb_store_len(big_limbs, big_ctrl, lo); }
        if (tz.fits_u64()) { as.tz = tz.as_u64(); } else { bm |= 4u; as.tz = biglimb_store_len(big_limbs, big_ctrl, tz); }
        if (to.fits_u64()) { as.to = to.as_u64(); } else { bm |= 8u; as.to = biglimb_store_len(big_limbs, big_ctrl, to); }
        uint32_t ldepth = 0u;
        if (k == BIT_KIND_CAT) {
            uint32_t lld = (l_idx >= 3u && kind(l_idx) == BIT_KIND_CAT) ? left_depth(l_idx) : 0u;
            ldepth = (lld < 0xFFFFu) ? (lld + 1u) : 0xFFFFu;
        }
        as.big_mask = bm | (ldepth << 16);
        as.memo_bucket = MEMO_UNINTERNED;
        if constexpr (SL) {
            (void)first_old_hint;
            (void)key_val;
            (void)key_extra;
            (void)st;
            (void)era;
            uint64_t u = ctrl->next_uid;
            ctrl->next_uid = u + 1ULL;
            as.uid = u;
            hs.rc = 1u;
            if (bit_memo != nullptr && first_free_hint != NULL_IDX) {
                bit_memo[first_free_hint] = pack_memo_entry(hash, nidx);
                as.memo_bucket = first_free_hint;
            }
            return nidx;
        } else {
        as.uid = cta_atomic_add_u64(&ctrl->next_uid, 1ULL);
        cta_atomic_store_u32(&hs.rc, 1u); // `st.release.cta` orders all prior slot writes before publication!

        if (bit_memo == nullptr) return nidx;

        uint64_t packed = pack_memo_entry(hash, nidx);
        if (first_free_hint != NULL_IDX &&
            cta_atomic_cas_u64(&bit_memo[first_free_hint], first_old_hint, packed) == first_old_hint) {
            cta_atomic_store_u32(&as.memo_bucket, first_free_hint);
            return nidx;
        }

        uint32_t fp = memo_entry_fp(hash);
        uint32_t start = static_cast<uint32_t>(hash) & bit_memo_mask;

        for (uint32_t retry = 0u; retry < 4u; ++retry) {
            uint32_t first_free = NULL_IDX;
            uint64_t first_old = MEMO_EMPTY;
            bool restarted = false;
            for (uint32_t step = 0u; step < MEMO_MAX_PROBE; ++step) {
                uint32_t bidx = (start + step) & bit_memo_mask;
                uint64_t raw = cta_atomic_load_u64(&bit_memo[bidx]);
                if (raw == MEMO_EMPTY) {
                    uint32_t tidx = (first_free != NULL_IDX) ? first_free : bidx;
                    uint64_t oldv = (first_free != NULL_IDX) ? first_old : MEMO_EMPTY;
                    if (cta_atomic_cas_u64(&bit_memo[tidx], oldv, packed) == oldv) {
                        cta_atomic_store_u32(&as.memo_bucket, tidx);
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
                    if (try_retain(sidx)) {
                        if (slot_matches(sidx, k, l_idx, r_idx, key_val, key_blen, key_extra)) {
                            st.bit_memo_hits += 1ULL;
                            // Lost race: release our newly allocated nidx cleanly
                            era.push_bit(nidx);
                            return sidx;
                        }
                        era.push_bit(sidx);
                    }
                }
            }
            if (!restarted && first_free != NULL_IDX) {
                if (cta_atomic_cas_u64(&bit_memo[first_free], first_old, packed) == first_old) {
                    cta_atomic_store_u32(&as.memo_bucket, first_free);
                    return nidx;
                }
            } else if (!restarted) {
                return nidx;
            }
        }
        return nidx;
        }
    }

    // =========================================================================
    // Constructors: Lit, Zeros, Ones, Repeat, Cat (AVL Balanced)
    // =========================================================================

    __host__ __device__ IN4IN_NOINLINE uint32_t mk_lit_msb(uint64_t bits, uint32_t len, L1Stats& st, FlatEraBuf& era) const {
        st.l1_steps += 1ULL;
        if (len == 0u) return BIT_EMPTY;
        uint64_t b = bits & mask_high_bits(len);
        if (len == 1u) return (b == 0ULL) ? BIT_ZERO : BIT_ONE;
        uint64_t hash = key_hash(BIT_KIND_LIT, 0u, 0u, b, len, FlatLen::zero());
        uint32_t ff = NULL_IDX; uint64_t fo = MEMO_EMPTY;
        uint32_t hit = lookup_or_free(hash, BIT_KIND_LIT, 0u, 0u, b, len, FlatLen::zero(), st, era, ff, fo);
        if (hit != NULL_IDX) return hit;

        uint64_t lz, lo, tz, to, h1v, h2v, p1v, p2v;
        lit_stats_msb(b, len, lz, lo, tz, to, h1v, h2v, p1v, p2v);
        return alloc_bit_interned(
            hash, ff, fo,
            BIT_KIND_LIT, FlatLen::from_u64(len), 1u,
            FlatLen::from_u64(lz), FlatLen::from_u64(lo),
            FlatLen::from_u64(tz), FlatLen::from_u64(to),
            h1v, h2v, p1v, p2v, b, FlatLen::zero(),
            0u, 0u, b, len, FlatLen::zero(), st, era
        );
    }

    __host__ __device__ IN4IN_NOINLINE uint32_t mk_zeros(const FlatLen& k, L1Stats& st, FlatEraBuf& era) const {
        st.l1_steps += 1ULL;
        if (k.is_zero()) return BIT_EMPTY;
        if (k.is_one()) return BIT_ZERO;
        if (k.fits_u64() && k.as_u64() <= BIT_LIT_MAX) {
            return mk_lit_msb(0ULL, static_cast<uint32_t>(k.as_u64()), st, era);
        }
        uint64_t hash = key_hash(BIT_KIND_ZEROS, 0u, 0u, 0ULL, 0u, k);
        uint32_t ff = NULL_IDX; uint64_t fo = MEMO_EMPTY;
        uint32_t hit = lookup_or_free(hash, BIT_KIND_ZEROS, 0u, 0u, 0ULL, 0u, k, st, era, ff, fo);
        if (hit != NULL_IDX) return hit;

        uint64_t h1v, h2v, p1v, p2v;
        zeros_hash_and_pow_len(k, h1v, h2v, p1v, p2v);
        return alloc_bit_interned(
            hash, ff, fo,
            BIT_KIND_ZEROS, k, 1u,
            k, FlatLen::zero(), k, FlatLen::zero(),
            h1v, h2v, p1v, p2v, 0ULL, FlatLen::zero(),
            0u, 0u, 0ULL, 0u, k, st, era
        );
    }

    __host__ __device__ IN4IN_NOINLINE uint32_t mk_ones(const FlatLen& k, L1Stats& st, FlatEraBuf& era) const {
        st.l1_steps += 1ULL;
        if (k.is_zero()) return BIT_EMPTY;
        if (k.is_one()) return BIT_ONE;
        if (k.fits_u64() && k.as_u64() <= BIT_LIT_MAX) {
            uint32_t l = static_cast<uint32_t>(k.as_u64());
            return mk_lit_msb(mask_high_bits(l), l, st, era);
        }
        uint64_t hash = key_hash(BIT_KIND_REP, BIT_ONE, 0u, 0ULL, 0u, k);
        uint32_t ff = NULL_IDX; uint64_t fo = MEMO_EMPTY;
        uint32_t hit = lookup_or_free(hash, BIT_KIND_REP, BIT_ONE, 0u, 0ULL, 0u, k, st, era, ff, fo);
        if (hit != NULL_IDX) return hit;

        uint64_t h1v, h2v, p1v, p2v;
        ones_hash_and_pow_len(k, h1v, h2v, p1v, p2v);
        return alloc_bit_interned(
            hash, ff, fo,
            BIT_KIND_REP, k, 1u,
            FlatLen::zero(), k, FlatLen::zero(), k,
            h1v, h2v, p1v, p2v, ~0ULL, k,
            BIT_ONE, 0u, 0ULL, 0u, k, st, era
        );
    }

    // Consumes `base` ownership (+1 RC).
    __host__ __device__ IN4IN_NOINLINE uint32_t mk_repeat_move(uint32_t base, FlatLen count, L1Stats& st, FlatEraBuf& era) const {
        while (true) {
            st.l1_steps += 1ULL;
            if (count.is_zero() || base == BIT_EMPTY) {
                era.push_bit(base);
                return BIT_EMPTY;
            }
            if (count.is_one()) return base;
            if (is_all_zeros(base)) {
                FlatLen tot = length(base).mul(count);
                era.push_bit(base);
                return mk_zeros(tot, st, era);
            }
            if (is_all_ones(base)) {
                FlatLen tot = length(base).mul(count);
                era.push_bit(base);
                return mk_ones(tot, st, era);
            }
            if (kind(base) == BIT_KIND_REP) {
                uint32_t inner = retain(left(base));
                FlatLen icnt = rep_count(base);
                era.push_bit(base);
                base = inner;
                count = icnt.mul(count);
                continue;
            }
            FlatLen bl = length(base);
            FlatLen tot = bl.mul(count);
            if (tot.fits_u64() && tot.as_u64() <= BIT_LIT_MAX) {
                uint32_t bl8 = static_cast<uint32_t>(bl.as_u64());
                uint64_t unit = bit_get_range64(base, FlatLen::zero(), bl8, st);
                uint64_t cnt_u = count.as_u64();
                uint64_t tiled = 0ULL;
                uint32_t filled = 0u;
                for (uint64_t i = 0ULL; i < cnt_u; ++i) {
                    tiled |= (unit >> filled);
                    filled += bl8;
                }
                era.push_bit(base);
                return mk_lit_msb(tiled, static_cast<uint32_t>(tot.as_u64()), st, era);
            }
            uint64_t hash = key_hash(BIT_KIND_REP, base, 0u, 0ULL, 0u, count);
            uint32_t ff = NULL_IDX; uint64_t fo = MEMO_EMPTY;
            uint32_t hit = lookup_or_free(hash, BIT_KIND_REP, base, 0u, 0ULL, 0u, count, st, era, ff, fo);
            if (hit != NULL_IDX) {
                era.push_bit(base);
                return hit;
            }
            FlatLen lz = lead_zeros(base);
            FlatLen lo = lead_ones(base);
            FlatLen tz = trail_zeros(base);
            FlatLen to = trail_ones(base);
            uint64_t r1 = p1(base);
            uint64_t r2 = p2(base);
            uint64_t h1v = mul_mod_p1(h1(base), geom_sum_mod_p1_len(r1, count));
            uint64_t h2v = mul_mod_p2(h2(base), geom_sum_mod_p2_len(r2, count));
            uint64_t p1v = pow_mod_p1_len(r1, count);
            uint64_t p2v = pow_mod_p2_len(r2, count);
            uint64_t h64 = 0ULL;
            if (bl >= FlatLen::from_u64(64ULL)) {
                h64 = head64(base);
            } else {
                uint32_t bl8 = static_cast<uint32_t>(bl.as_u64());
                uint64_t bh = head64(base);
                uint32_t filled = 0u;
                uint64_t rem_c = count.saturating_u64();
                while (filled < 64u && rem_c > 0ULL) {
                    h64 |= (bh >> filled);
                    filled += bl8;
                    rem_c -= 1ULL;
                }
            }
            return alloc_bit_interned(
                hash, ff, fo,
                BIT_KIND_REP, tot, 1u,
                lz, lo, tz, to,
                h1v, h2v, p1v, p2v, h64, count,
                base, 0u, 0ULL, 0u, count, st, era
            );
        }
    }

    // Raw cat node constructor (consumes `a` and `b` ownership).
    __host__ __device__ IN4IN_NOINLINE uint32_t mk_cat_raw_move(uint32_t a, uint32_t b, L1Stats& st, FlatEraBuf& era) const {
        if (a == BIT_EMPTY) return b;
        if (b == BIT_EMPTY) return a;
        if (is_all_zeros(a) && is_all_zeros(b)) {
            FlatLen tot = length(a).add(length(b));
            era.push_bit(a); era.push_bit(b);
            return mk_zeros(tot, st, era);
        }
        if (is_all_ones(a) && is_all_ones(b)) {
            FlatLen tot = length(a).add(length(b));
            era.push_bit(a); era.push_bit(b);
            return mk_ones(tot, st, era);
        }
        FlatLen la = length(a);
        FlatLen lb = length(b);
        FlatLen tot = la.add(lb);
        if (tot.fits_u64() && tot.as_u64() <= BIT_LIT_MAX) {
            uint32_t la8 = static_cast<uint32_t>(la.as_u64());
            uint32_t lb8 = static_cast<uint32_t>(lb.as_u64());
            uint64_t ba = head64(a);
            uint64_t bb = head64(b);
            era.push_bit(a); era.push_bit(b);
            return mk_lit_msb(ba | (bb >> la8), la8 + lb8, st, era);
        }
        uint64_t hash = key_hash(BIT_KIND_CAT, a, b, 0ULL, 0u, FlatLen::zero());
        uint32_t ff = NULL_IDX; uint64_t fo = MEMO_EMPTY;
        uint32_t hit = lookup_or_free(hash, BIT_KIND_CAT, a, b, 0ULL, 0u, FlatLen::zero(), st, era, ff, fo);
        if (hit != NULL_IDX) {
            era.push_bit(a); era.push_bit(b);
            return hit;
        }
        uint32_t ha = height(a);
        uint32_t hb = height(b);
        uint32_t nh = ((ha > hb) ? ha : hb) + 1u;

        FlatLen nlz = is_all_zeros(a) ? la.add(lead_zeros(b)) : lead_zeros(a);
        FlatLen nlo = is_all_ones(a)  ? la.add(lead_ones(b))  : lead_ones(a);
        FlatLen ntz = is_all_zeros(b) ? lb.add(trail_zeros(a)) : trail_zeros(b);
        FlatLen nto = is_all_ones(b)  ? lb.add(trail_ones(a))  : trail_ones(b);

        uint64_t bp1 = p1(b), bp2 = p2(b);
        uint64_t nh1 = add_mod_p1(mul_mod_p1(h1(a), bp1), h1(b));
        uint64_t nh2 = add_mod_p2(mul_mod_p2(h2(a), bp2), h2(b));
        uint64_t np1 = mul_mod_p1(p1(a), bp1);
        uint64_t np2 = mul_mod_p2(p2(a), bp2);
        uint64_t h64 = (la >= FlatLen::from_u64(64ULL))
            ? head64(a)
            : (head64(a) | (head64(b) >> static_cast<uint32_t>(la.as_u64())));

        return alloc_bit_interned(
            hash, ff, fo,
            BIT_KIND_CAT, tot, nh,
            nlz, nlo, ntz, nto,
            nh1, nh2, np1, np2, h64, FlatLen::zero(),
            a, b, 0ULL, 0u, FlatLen::zero(), st, era
        );
    }

    // O(1) DAG-preserving `bit_cat` with `Rep` coalescing (ZERO recursion, preserves CTL_MEMO & CTL_TRANS sharing!).
    __host__ __device__ IN4IN_NOINLINE uint32_t bit_cat_move(uint32_t a, uint32_t b, L1Stats& st, FlatEraBuf& era) const {
        st.l1_steps += 1ULL;
        if (a == BIT_EMPTY) return b;
        if (b == BIT_EMPTY) return a;
        if (is_all_zeros(a) && is_all_zeros(b)) {
            FlatLen tot = length(a).add(length(b));
            era.push_bit(a); era.push_bit(b);
            return mk_zeros(tot, st, era);
        }
        if (is_all_ones(a) && is_all_ones(b)) {
            FlatLen tot = length(a).add(length(b));
            era.push_bit(a); era.push_bit(b);
            return mk_ones(tot, st, era);
        }
        FlatLen la = length(a), lb = length(b);
        FlatLen tot = la.add(lb);
        if (tot.fits_u64() && tot.as_u64() <= BIT_LIT_MAX) {
            return mk_cat_raw_move(a, b, st, era);
        }
        // Coalesce identical adjacent runs / Rep nodes into compact Rep (enables RepMod + Conjugate Power!)
        if (a == b) {
            era.push_bit(b);
            return mk_repeat_move(a, FlatLen::from_u64(2ULL), st, era);
        }
        uint32_t ka = kind(a), kb = kind(b);
        if (ka == BIT_KIND_REP && kb == BIT_KIND_REP && left(a) == left(b)) {
            uint32_t base = retain(left(a));
            FlatLen cnt = rep_count(a).add(rep_count(b));
            era.push_bit(a); era.push_bit(b);
            return mk_repeat_move(base, cnt, st, era);
        }
        if (ka == BIT_KIND_REP && left(a) == b) {
            FlatLen cnt = rep_count(a).add(FlatLen::one());
            era.push_bit(a);
            return mk_repeat_move(b, cnt, st, era);
        }
        if (kb == BIT_KIND_REP && left(b) == a) {
            FlatLen cnt = rep_count(b).add(FlatLen::one());
            era.push_bit(b);
            return mk_repeat_move(a, cnt, st, era);
        }
        return mk_cat_raw_move(a, b, st, era);
    }

    // Raw lazy-cat `Cat(a, b)` preserving exact left-spine DAG structure (for Sprint 52C `JumpRope`
    // arbitrary-precision `FibWord(1..1000)` construction matching Rust `v0.8.4`!).
    __host__ __device__ __forceinline__ uint32_t bit_cat_lazy_move(uint32_t a, uint32_t b, L1Stats& st, FlatEraBuf& era) const {
        if (a == BIT_EMPTY) return b;
        if (b == BIT_EMPTY) return a;
        return mk_cat_raw_move(a, b, st, era);
    }

    // =========================================================================
    // Sprint 52C Persistent Power-of-2 Left-Spine Binary-Lifting `JumpRope`
    // (100% Iterative, ZERO dynamic malloc, ZERO thread-local arrays -> LOCAL: 0!)
    // =========================================================================

    __host__ __device__ IN4IN_NOINLINE void install_binary_lift_iter(
        uint32_t root, L1Stats& st, FlatEraBuf& era
    ) const {
        if (jump_ctrl == nullptr || jump_ctrl->spine_jumps == nullptr || jump_ctrl->jump_blocks == nullptr) return;
        LeftSpineJumpHeader* sj = jump_ctrl->spine_jumps;
        JumpBlockSlot* jb_arr = jump_ctrl->jump_blocks;
        if (cta_atomic_load_u32(&ctrl->live) * 4u >= ctrl->cap * 3u) return;
        uint32_t* ring = sib_stk + 2048u; // 256-slot circular buffer in VRAM scratch (LOCAL: 0!)
        for (uint32_t chunk = 0u; chunk < 256u; ++chunk) {
            if ((cta_atomic_load_u32(&sj[root].state_levels) & 0xFFu) != 0u) break;
            if (cta_atomic_load_u32(&ctrl->live) * 4u >= ctrl->cap * 3u) break;
            uint32_t cur = root;
            uint32_t ring_pos = 0u;
            uint32_t total_uninit = 0u;
            while (cur >= 3u && left_depth(cur) >= 2u &&
                   (cta_atomic_load_u32(&sj[cur].state_levels) & 0xFFu) == 0u) {
                ring[ring_pos] = cur;
                ring_pos = (ring_pos + 1u) & 255u;
                ++total_uninit;
                cur = left(cur);
            }
            if (total_uninit == 0u) break;
            uint32_t count = (total_uninit < 256u) ? total_uninit : 256u;
            for (uint32_t i = 0u; i < count; ++i) {
                uint32_t idx = (ring_pos + 256u - 1u - i) & 255u;
                uint32_t v = ring[idx];
                if ((cta_atomic_load_u32(&sj[v].state_levels) & 0xFFu) != 0u) continue;
                uint32_t l = left(v);
                if (l < 3u || kind(l) != BIT_KIND_CAT) {
                    if (cta_atomic_cas_u32(&sj[v].state_levels, 0u, 2u) == 0u) {
                        cta_atomic_or_u32(&aux[v].big_mask, BIT_AUX_HAS_JUMP);
                    }
                    continue;
                }
                if (cta_atomic_load_u32(&ctrl->live) * 4u >= ctrl->cap * 3u) {
                    if (cta_atomic_cas_u32(&sj[v].state_levels, 0u, 2u) == 0u) {
                        cta_atomic_or_u32(&aux[v].big_mask, BIT_AUX_HAS_JUMP);
                    }
                    continue;
                }
                if (cta_atomic_cas_u32(&sj[v].state_levels, 0u, 1u) != 0u) continue;
                cta_atomic_or_u32(&aux[v].big_mask, BIT_AUX_HAS_JUMP);
                uint32_t bidx = jump_block_alloc_raw();
                if (bidx == 0u) {
                    cta_atomic_store_u32(&sj[v].state_levels, 2u);
                    continue;
                }
                // Level 1 (2^1 = 2 hops): v = left(l) ++ (right(l) ++ right(v))
                uint32_t tgt1 = left(l);
                uint32_t rs1 = bit_cat_move(retain(right(l)), retain(right(v)), st, era);
                jb_arr[bidx].entries[0] = (static_cast<uint64_t>(rs1) << 32) | static_cast<uint64_t>(tgt1);
                uint32_t levels = 1u;
                uint32_t cur_tgt = tgt1;
                uint32_t cur_rs  = rs1;
                while (levels < BL_MAX_LEVELS) {
                    if (cta_atomic_load_u32(&ctrl->live) * 4u >= ctrl->cap * 3u) break;
                    uint32_t next_tgt = 0u, mid_rs = 0u;
                    if (!try_binary_lift_level(cur_tgt, levels, next_tgt, mid_rs)) break;
                    uint32_t next_rs = bit_cat_move(retain(mid_rs), retain(cur_rs), st, era);
                    jb_arr[bidx].entries[levels] =
                        (static_cast<uint64_t>(next_rs) << 32) | static_cast<uint64_t>(next_tgt);
                    cur_tgt = next_tgt;
                    cur_rs  = next_rs;
                    ++levels;
                }
                sj[v].block_idx = bidx;
                cta_fence();
                cta_atomic_store_u32(&sj[v].state_levels, 3u | (levels << 8));
            }
            if (total_uninit <= 256u) break;
        }
    }

    __host__ __device__ __forceinline__ bool get_or_install_binary_lift(
        uint32_t u, L1Stats& st, FlatEraBuf& era, uint32_t& out_bidx, uint32_t& out_levels
    ) const {
        if (jump_ctrl == nullptr || jump_ctrl->spine_jumps == nullptr || u < 3u || left_depth(u) < 2u) return false;
        LeftSpineJumpHeader* sj = jump_ctrl->spine_jumps;
        uint32_t s = cta_atomic_load_u32(&sj[u].state_levels);
        uint32_t code = s & 0xFFu;
        if (code == 3u) {
            uint32_t levels = (s >> 8) & 0xFFu;
            uint32_t bidx = sj[u].block_idx;
            if (bidx != 0u && levels > 0u) {
                out_bidx = bidx;
                out_levels = levels;
                return true;
            }
            return false;
        }
        if (code != 0u) return false;
        install_binary_lift_iter(u, st, era);
        return try_binary_lift_header(u, out_bidx, out_levels);
    }

    // =========================================================================
    // Iterative `bit_get_range64`, `bit_lead_zeros_at`, `bit_lead_ones_at`
    // =========================================================================

    __host__ __device__ static __forceinline__ bool within_trail(
        const FlatLen& pos, const FlatLen& total_len, const FlatLen& trail_len
    ) {
        if (trail_len.is_zero()) return false;
        return pos >= total_len.sub(trail_len);
    }

    __host__ __device__ IN4IN_NOINLINE uint64_t bit_get_range64(
        uint32_t root_nd, const FlatLen& root_start, uint32_t root_len, L1Stats& st
    ) const {
        if (root_len == 0u) return 0ULL;
        uint64_t out = 0ULL;
        uint32_t sp = 0u;
        r64_stk[sp++] = Range64Frame{root_nd, root_len, 0u, root_start};

        while (sp > 0u) {
            Range64Frame f = r64_stk[--sp];
            st.l1_steps += 1ULL;
            if (f.len == 0u) continue;
            if (f.start.fits_u64() && (f.start.as_u64() + f.len) <= 64ULL) {
                uint64_t v = (head64(f.nd) << static_cast<uint32_t>(f.start.as_u64())) & mask_high_bits(f.len);
                out |= (v >> f.dst_shift);
                continue;
            }
            FlatLen ln = length(f.nd);
            FlatLen end = f.start.add(FlatLen::from_u64(f.len));
            if (end <= lead_zeros(f.nd) || within_trail(f.start, ln, trail_zeros(f.nd))) {
                continue;
            }
            if (end <= lead_ones(f.nd) || within_trail(f.start, ln, trail_ones(f.nd))) {
                out |= (mask_high_bits(f.len) >> f.dst_shift);
                continue;
            }
            uint32_t k = kind(f.nd);
            if (k == BIT_KIND_EMPTY || k == BIT_KIND_ZEROS) continue;
            if (k == BIT_KIND_LIT) {
                uint64_t v = (head64(f.nd) << static_cast<uint32_t>(f.start.as_u64())) & mask_high_bits(f.len);
                out |= (v >> f.dst_shift);
                continue;
            }
            if (k == BIT_KIND_REP) {
                uint32_t base = left(f.nd);
                FlatLen bl = length(base);
                FlatLen q{}, cur_off{};
                f.start.div_rem(bl, q, cur_off);
                uint32_t rem_len = f.len;
                uint32_t cur_dst = f.dst_shift;
                while (rem_len > 0u) {
                    FlatLen rem_in_b = bl.sub(cur_off);
                    FlatLen want = FlatLen::from_u64(rem_len);
                    uint32_t take = (want <= rem_in_b) ? rem_len : static_cast<uint32_t>(rem_in_b.as_u64());
                    r64_stk[sp++] = Range64Frame{base, take, cur_dst, cur_off};
                    cur_dst += take;
                    rem_len -= take;
                    cur_off = FlatLen::zero();
                }
                continue;
            }
            // BIT_KIND_CAT
            uint32_t l = left(f.nd);
            uint32_t r = right(f.nd);
            FlatLen ll = length(l);
            if (end <= ll) {
                r64_stk[sp++] = Range64Frame{l, f.len, f.dst_shift, f.start};
            } else if (f.start >= ll) {
                r64_stk[sp++] = Range64Frame{r, f.len, f.dst_shift, f.start.sub(ll)};
            } else {
                uint32_t left_n = static_cast<uint32_t>(ll.sub(f.start).as_u64());
                uint32_t right_n = f.len - left_n;
                r64_stk[sp++] = Range64Frame{r, right_n, f.dst_shift + left_n, FlatLen::zero()};
                r64_stk[sp++] = Range64Frame{l, left_n, f.dst_shift, f.start};
            }
        }
        return out;
    }

    __host__ __device__ IN4IN_NOINLINE FlatLen bit_lead_run_at(
        uint32_t root_nd, const FlatLen& root_pos, const FlatLen& root_lim, bool want_ones, L1Stats& st
    ) const {
        FlatLen acc = FlatLen::zero();
        uint32_t sp = 0u;
        lrun_stk[sp++] = LeadRunFrame{root_nd, root_pos, root_lim};

        while (sp > 0u) {
            LeadRunFrame f = lrun_stk[--sp];
            st.l1_steps += 1ULL;
            FlatLen ln = length(f.nd);
            if (f.pos >= ln || f.lim.is_zero()) continue;
            FlatLen avail = ln.sub(f.pos);
            FlatLen rem = (avail <= f.lim) ? avail : f.lim;

            FlatLen nd_lead = want_ones ? lead_ones(f.nd) : lead_zeros(f.nd);
            FlatLen nd_trail = want_ones ? trail_ones(f.nd) : trail_zeros(f.nd);
            bool all_match = want_ones ? is_all_ones(f.nd) : is_all_zeros(f.nd);
            bool all_opp   = want_ones ? is_all_zeros(f.nd) : is_all_ones(f.nd);

            if (f.pos.is_zero()) {
                FlatLen take = (rem <= nd_lead) ? rem : nd_lead;
                acc = acc.add(take);
                if (take < rem) return acc;
                continue;
            }
            if (all_match || within_trail(f.pos, ln, nd_trail)) {
                acc = acc.add(rem);
                continue;
            }
            if (all_opp) return acc;
            if (f.pos < nd_lead) {
                FlatLen from_lead = nd_lead.sub(f.pos);
                FlatLen take = (rem <= from_lead) ? rem : from_lead;
                acc = acc.add(take);
                if (take < rem) return acc;
                continue;
            }

            uint32_t k = kind(f.nd);
            if (k == BIT_KIND_EMPTY) continue;
            if (k == BIT_KIND_ZEROS) {
                if (!want_ones) acc = acc.add(rem);
                else return acc;
                continue;
            }
            if (k == BIT_KIND_LIT) {
                uint32_t p8 = static_cast<uint32_t>(f.pos.as_u64());
                uint32_t r8 = static_cast<uint32_t>(rem.as_u64());
                uint64_t shifted = head64(f.nd) << p8;
                uint32_t run = want_ones ? clz64_portable(~shifted) : clz64_portable(shifted);
                if (run > r8) run = r8;
                acc = acc.add(FlatLen::from_u64(run));
                if (run < r8) return acc;
                continue;
            }
            if (k == BIT_KIND_REP) {
                uint32_t base = left(f.nd);
                FlatLen bl = length(base);
                FlatLen q{}, in_b{};
                f.pos.div_rem(bl, q, in_b);
                FlatLen first_lim = bl.sub(in_b);
                if (rem <= first_lim) {
                    lrun_stk[sp++] = LeadRunFrame{base, in_b, rem};
                } else {
                    // Since base is NOT all_match (checked above), run ends inside at most 2 copies!
                    FlatLen second_lim = rem.sub(first_lim);
                    if (second_lim > bl) second_lim = bl;
                    lrun_stk[sp++] = LeadRunFrame{base, FlatLen::zero(), second_lim};
                    lrun_stk[sp++] = LeadRunFrame{base, in_b, first_lim};
                }
                continue;
            }
            // BIT_KIND_CAT
            uint32_t l = left(f.nd);
            uint32_t r = right(f.nd);
            FlatLen ll = length(l);
            if (f.pos >= ll) {
                lrun_stk[sp++] = LeadRunFrame{r, f.pos.sub(ll), rem};
            } else {
                FlatLen l_avail = ll.sub(f.pos);
                if (rem <= l_avail) {
                    lrun_stk[sp++] = LeadRunFrame{l, f.pos, rem};
                } else {
                    lrun_stk[sp++] = LeadRunFrame{r, FlatLen::zero(), rem.sub(l_avail)};
                    lrun_stk[sp++] = LeadRunFrame{l, f.pos, l_avail};
                }
            }
        }
        return acc;
    }

    __host__ __device__ __forceinline__ FlatLen bit_lead_zeros_at(
        uint32_t nd, const FlatLen& pos, const FlatLen& lim, L1Stats& st
    ) const {
        return bit_lead_run_at(nd, pos, lim, false, st);
    }

    __host__ __device__ __forceinline__ FlatLen bit_lead_ones_at(
        uint32_t nd, const FlatLen& pos, const FlatLen& lim, L1Stats& st
    ) const {
        return bit_lead_run_at(nd, pos, lim, true, st);
    }

    // =========================================================================
    // Iterative `sub_hash_exact` (Exact Karp-Rabin Hash of Any 1024-bit Subrange!)
    // =========================================================================

    __host__ __device__ IN4IN_NOINLINE void sub_hash_exact(
        uint32_t root_nd, const FlatLen& root_start, const FlatLen& root_len,
        uint64_t& out_h1, uint64_t& out_h2, uint64_t& out_p1, uint64_t& out_p2, L1Stats& st
    ) const {
        out_h1 = 0ULL; out_h2 = 0ULL;
        out_p1 = 1ULL; out_p2 = 1ULL;
        if (root_len.is_zero()) return;

        uint32_t sp = 0u;
        sh_stk[sp++] = SubHashFrame{root_nd, root_start, root_len};

        while (sp > 0u) {
            SubHashFrame f = sh_stk[--sp];
            st.l1_steps += 1ULL;
            if (f.len.is_zero()) continue;
            FlatLen ln = length(f.nd);
            if (f.start.is_zero() && f.len == ln) {
                uint64_t np1 = p1(f.nd), np2 = p2(f.nd);
                out_h1 = add_mod_p1(mul_mod_p1(out_h1, np1), h1(f.nd));
                out_h2 = add_mod_p2(mul_mod_p2(out_h2, np2), h2(f.nd));
                out_p1 = mul_mod_p1(out_p1, np1);
                out_p2 = mul_mod_p2(out_p2, np2);
                continue;
            }
            FlatLen end = f.start.add(f.len);
            if (is_all_zeros(f.nd) || end <= lead_zeros(f.nd) || within_trail(f.start, ln, trail_zeros(f.nd))) {
                uint64_t zh1, zh2, zp1, zp2;
                zeros_hash_and_pow_len(f.len, zh1, zh2, zp1, zp2);
                out_h1 = add_mod_p1(mul_mod_p1(out_h1, zp1), zh1);
                out_h2 = add_mod_p2(mul_mod_p2(out_h2, zp2), zh2);
                out_p1 = mul_mod_p1(out_p1, zp1);
                out_p2 = mul_mod_p2(out_p2, zp2);
                continue;
            }
            if (is_all_ones(f.nd) || end <= lead_ones(f.nd) || within_trail(f.start, ln, trail_ones(f.nd))) {
                uint64_t oh1, oh2, op1, op2;
                ones_hash_and_pow_len(f.len, oh1, oh2, op1, op2);
                out_h1 = add_mod_p1(mul_mod_p1(out_h1, op1), oh1);
                out_h2 = add_mod_p2(mul_mod_p2(out_h2, op2), oh2);
                out_p1 = mul_mod_p1(out_p1, op1);
                out_p2 = mul_mod_p2(out_p2, op2);
                continue;
            }
            if (f.len.fits_u64() && f.len.as_u64() <= 64ULL) {
                uint32_t l8 = static_cast<uint32_t>(f.len.as_u64());
                uint64_t bits = bit_get_range64(f.nd, f.start, l8, st);
                uint64_t dlz, dlo, dtz, dto, lh1, lh2, lp1, lp2;
                lit_stats_msb(bits, l8, dlz, dlo, dtz, dto, lh1, lh2, lp1, lp2);
                out_h1 = add_mod_p1(mul_mod_p1(out_h1, lp1), lh1);
                out_h2 = add_mod_p2(mul_mod_p2(out_h2, lp2), lh2);
                out_p1 = mul_mod_p1(out_p1, lp1);
                out_p2 = mul_mod_p2(out_p2, lp2);
                continue;
            }
            uint32_t k = kind(f.nd);
            if (k == BIT_KIND_REP) {
                uint32_t base = left(f.nd);
                FlatLen bl = length(base);
                FlatLen q{}, in_b{};
                f.start.div_rem(bl, q, in_b);
                FlatLen first_avail = bl.sub(in_b);
                if (f.len <= first_avail) {
                    sh_stk[sp++] = SubHashFrame{base, in_b, f.len};
                } else {
                    FlatLen after_first = f.len.sub(first_avail);
                    FlatLen full_reps{}, tail_rem{};
                    after_first.div_rem(bl, full_reps, tail_rem);
                    // Push in reverse order (LIFO): tail_rem, full_reps, first_avail
                    if (!tail_rem.is_zero()) {
                        sh_stk[sp++] = SubHashFrame{base, FlatLen::zero(), tail_rem};
                    }
                    if (!full_reps.is_zero()) {
                        // Emit full_reps inline? No, push order matters! Compute first_avail first?
                        // Wait: if in_b == 0, we can handle full_reps cleanly right here!
                        if (in_b.is_zero()) {
                            // full_reps + 1 copies of base, then tail_rem
                            FlatLen tot_reps = full_reps.add(FlatLen::one());
                            uint64_t br1 = p1(base), br2 = p2(base);
                            uint64_t rh1 = mul_mod_p1(h1(base), geom_sum_mod_p1_len(br1, tot_reps));
                            uint64_t rh2 = mul_mod_p2(h2(base), geom_sum_mod_p2_len(br2, tot_reps));
                            uint64_t rp1 = pow_mod_p1_len(br1, tot_reps);
                            uint64_t rp2 = pow_mod_p2_len(br2, tot_reps);
                            out_h1 = add_mod_p1(mul_mod_p1(out_h1, rp1), rh1);
                            out_h2 = add_mod_p2(mul_mod_p2(out_h2, rp2), rh2);
                            out_p1 = mul_mod_p1(out_p1, rp1);
                            out_p2 = mul_mod_p2(out_p2, rp2);
                            continue;
                        }
                        // Otherwise: push (f.nd, start + first_avail, after_first) which has in_b == 0,
                        // then push (base, in_b, first_avail) on top so it executes FIRST!
                        if (!tail_rem.is_zero()) sp--; // undo tail_rem push
                        sh_stk[sp++] = SubHashFrame{f.nd, f.start.add(first_avail), after_first};
                        sh_stk[sp++] = SubHashFrame{base, in_b, first_avail};
                    } else {
                        sh_stk[sp++] = SubHashFrame{base, in_b, first_avail};
                    }
                }
                continue;
            }
            // BIT_KIND_CAT
            uint32_t l = left(f.nd);
            uint32_t r = right(f.nd);
            FlatLen ll = length(l);
            if (end <= ll) {
                sh_stk[sp++] = SubHashFrame{l, f.start, f.len};
            } else if (f.start >= ll) {
                sh_stk[sp++] = SubHashFrame{r, f.start.sub(ll), f.len};
            } else {
                FlatLen left_len = ll.sub(f.start);
                sh_stk[sp++] = SubHashFrame{r, FlatLen::zero(), f.len.sub(left_len)};
                sh_stk[sp++] = SubHashFrame{l, f.start, left_len};
            }
        }
    }

    // =========================================================================
    // Iterative `bit_drop`, `bit_take`, `bit_strip_ones` (ZERO recursion!)
    // =========================================================================

    // Consumes `s` ownership (+1 RC). Uses caller-supplied `tmp_sib` slice (alias-free!).
    __host__ __device__ IN4IN_NOINLINE uint32_t bit_drop_core_move(
        uint32_t s, FlatLen k, L1Stats& st, FlatEraBuf& era, uint32_t* tmp_sib
    ) const {
        st.l1_steps += 1ULL;
        if (k.is_zero()) return s;
        FlatLen ln = length(s);
        if (k >= ln) { era.push_bit(s); return BIT_EMPTY; }

        uint32_t sp = 0u;
        uint32_t cur = s;
        uint32_t bottom = BIT_EMPTY;

        while (true) {
            st.l1_steps += 1ULL;
            if (k.is_zero()) { bottom = cur; break; }
            FlatLen cl = length(cur);
            if (k >= cl) { era.push_bit(cur); bottom = BIT_EMPTY; break; }
            FlatLen rem = cl.sub(k);
            if (is_all_zeros(cur) || k >= cl.sub(trail_zeros(cur))) {
                era.push_bit(cur);
                bottom = mk_zeros(rem, st, era);
                break;
            }
            if (is_all_ones(cur) || k >= cl.sub(trail_ones(cur))) {
                era.push_bit(cur);
                bottom = mk_ones(rem, st, era);
                break;
            }
            if (rem.fits_u64() && rem.as_u64() <= BIT_LIT_MAX) {
                uint32_t r8 = static_cast<uint32_t>(rem.as_u64());
                uint64_t bits = bit_get_range64(cur, k, r8, st);
                era.push_bit(cur);
                bottom = mk_lit_msb(bits, r8, st, era);
                break;
            }
            uint32_t kd = kind(cur);
            if (kd == BIT_KIND_REP) {
                uint32_t base = retain(left(cur));
                FlatLen cnt = rep_count(cur);
                era.push_bit(cur);
                FlatLen bl = length(base);
                FlatLen full_drop{}, rem_drop{};
                k.div_rem(bl, full_drop, rem_drop);
                FlatLen rem_cnt = cnt.sub(full_drop);
                if (rem_drop.is_zero()) {
                    bottom = mk_repeat_move(base, rem_cnt, st, era);
                    break;
                }
                if (rem_cnt.is_one()) {
                    cur = base;
                    k = rem_drop;
                    continue;
                }
                // Push tail repeat onto sibling stack and continue dropping rem_drop from base!
                uint32_t tail_rep = mk_repeat_move(retain(base), rem_cnt.sub(FlatLen::one()), st, era);
                tmp_sib[sp++] = tail_rep;
                cur = base;
                k = rem_drop;
                continue;
            }
            // BIT_KIND_CAT
            uint32_t l = retain(left(cur));
            uint32_t r = retain(right(cur));
            era.push_bit(cur);
            FlatLen ll = length(l);
            if (k < ll) {
                tmp_sib[sp++] = r;
                cur = l;
            } else if (k == ll) {
                era.push_bit(l);
                bottom = r;
                break;
            } else {
                era.push_bit(l);
                k = k.sub(ll);
                cur = r;
            }
        }

        uint32_t acc = bottom;
        while (sp > 0u) {
            uint32_t r = tmp_sib[--sp];
            acc = bit_cat_move(acc, r, st, era);
        }
        return acc;
    }

    // Direct `O(log |D|)` arbitrary-precision `FlatLen` front-drop (`JumpRope` power-of-2 binary
    // lifting, Sprint 52C): consumes `s` (+1 RC), writes `out_hops`, uses `sib_stk[0..127]` (`LOCAL: 0`)!
    __host__ __device__ IN4IN_NOINLINE uint32_t bit_drop_front_with_hops_move(
        uint32_t s, const FlatLen& k_in, L1Stats& st, FlatEraBuf& era, uint32_t& out_hops
    ) const {
        if (k_in.is_zero()) { out_hops = 0u; return s; }
        FlatLen ln = length(s);
        if (k_in >= ln) { era.push_bit(s); out_hops = 1u; return BIT_EMPTY; }
        if (kind(s) != BIT_KIND_CAT || left_depth(s) < 2u) {
            out_hops = 1u;
            return bit_drop_core_move(s, k_in, st, era, sib_stk);
        }
        uint32_t cur = s;
        FlatLen skip = k_in;
        uint32_t sib_len = 0u;
        uint32_t hops = 0u;
        uint32_t bottom = BIT_EMPTY;

        while (true) {
            if (skip.is_zero()) { bottom = cur; break; }
            FlatLen c_len = length(cur);
            if (skip >= c_len) { era.push_bit(cur); bottom = BIT_EMPTY; break; }
            if (kind(cur) != BIT_KIND_CAT) {
                ++hops;
                bottom = bit_drop_core_move(cur, skip, st, era, sib_stk + sib_len);
                break;
            }
            uint32_t left_ch = left(cur);
            FlatLen ll = length(left_ch);
            if (skip <= ll) {
                if (left_depth(cur) >= 2u) {
                    uint32_t bidx = 0u, levels = 0u;
                    if (get_or_install_binary_lift(cur, st, era, bidx, levels)) {
                        uint32_t j = levels;
                        uint32_t exact_hit = BIT_EMPTY;
                        bool hit_exact = false;
                        while (j >= 1u) {
                            if (j <= levels) {
                                uint32_t tgt = 0u, rs = 0u;
                                binary_lift_entry(bidx, j, tgt, rs);
                                FlatLen tl = length(tgt);
                                if (skip < tl) {
                                    if (sib_len == 128u) {
                                        uint32_t acc = sib_stk[0];
                                        for (uint32_t i = 1u; i < 128u; ++i) {
                                            acc = bit_cat_move(sib_stk[i], acc, st, era);
                                        }
                                        sib_stk[0] = acc;
                                        sib_len = 1u;
                                    }
                                    sib_stk[sib_len++] = retain(rs);
                                    uint32_t nxt = retain(tgt);
                                    era.push_bit(cur);
                                    cur = nxt;
                                    ++hops;
                                    st.left_spine_jumps += 1ULL;
                                    st.left_spine_hops_saved += (1ULL << j) - 1ULL;
                                    if (kind(cur) != BIT_KIND_CAT) break;
                                    uint32_t nb = 0u, nl = 0u;
                                    if (try_binary_lift_header(cur, nb, nl)) {
                                        bidx = nb;
                                        levels = nl;
                                        if (j > levels + 1u) j = levels + 1u;
                                    } else {
                                        break;
                                    }
                                } else if (skip == tl) {
                                    exact_hit = retain(rs);
                                    era.push_bit(cur);
                                    ++hops;
                                    st.left_spine_jumps += 1ULL;
                                    st.left_spine_hops_saved += (1ULL << j) - 1ULL;
                                    hit_exact = true;
                                    break;
                                }
                            }
                            --j;
                        }
                        if (hit_exact) { bottom = exact_hit; break; }
                        if (kind(cur) != BIT_KIND_CAT) continue;
                    }
                }
                // Single left-child edge (2^0 = 1 hop) or right branch if skip > left_len(cur)
                uint32_t l = retain(left(cur));
                uint32_t r = retain(right(cur));
                era.push_bit(cur);
                FlatLen cur_ll = length(l);
                ++hops;
                if (skip < cur_ll) {
                    if (sib_len == 128u) {
                        uint32_t acc = sib_stk[0];
                        for (uint32_t i = 1u; i < 128u; ++i) {
                            acc = bit_cat_move(sib_stk[i], acc, st, era);
                        }
                        sib_stk[0] = acc;
                        sib_len = 1u;
                    }
                    sib_stk[sib_len++] = r;
                    cur = l;
                } else if (skip == cur_ll) {
                    era.push_bit(l);
                    bottom = r;
                    break;
                } else {
                    era.push_bit(l);
                    skip = skip.sub(cur_ll);
                    cur = r;
                }
            } else {
                uint32_t r = retain(right(cur));
                era.push_bit(cur);
                skip = skip.sub(ll);
                cur = r;
                ++hops;
            }
        }

        uint32_t res = bottom;
        if (sib_len > 0u) {
            uint32_t acc = sib_stk[0];
            for (uint32_t i = 1u; i < sib_len; ++i) {
                acc = bit_cat_move(sib_stk[i], acc, st, era);
            }
            res = (bottom == BIT_EMPTY) ? acc : bit_cat_move(bottom, acc, st, era);
        }
        out_hops = hops;
        return res;
    }

    // Naive un-jumped left/right spine descent `drop_front(k)` returning `(result, hops)`
    // (reference oracle for Group E6 GPU `JumpRope` vs naive walk microbenchmark, `LOCAL: 0`!)
    __host__ __device__ IN4IN_NOINLINE uint32_t bit_drop_front_naive_with_hops_move(
        uint32_t s, const FlatLen& k_in, L1Stats& st, FlatEraBuf& era, uint32_t& out_hops
    ) const {
        if (k_in.is_zero()) { out_hops = 0u; return s; }
        FlatLen ln = length(s);
        if (k_in >= ln) { era.push_bit(s); out_hops = 1u; return BIT_EMPTY; }

        uint32_t cur = s;
        FlatLen skip = k_in;
        uint32_t sib_len = 0u;
        uint32_t hops = 0u;
        uint32_t bottom = BIT_EMPTY;

        while (true) {
            if (skip.is_zero()) { bottom = cur; break; }
            FlatLen c_len = length(cur);
            if (skip >= c_len) { era.push_bit(cur); bottom = BIT_EMPTY; break; }
            if (kind(cur) != BIT_KIND_CAT) {
                ++hops;
                bottom = bit_drop_core_move(cur, skip, st, era, sib_stk + sib_len);
                break;
            }
            uint32_t l = retain(left(cur));
            uint32_t r = retain(right(cur));
            era.push_bit(cur);
            FlatLen ll = length(l);
            ++hops;
            if (skip < ll) {
                if (sib_len == 2000u) {
                    uint32_t acc = sib_stk[0];
                    for (uint32_t i = 1u; i < 2000u; ++i) {
                        acc = bit_cat_move(sib_stk[i], acc, st, era);
                    }
                    sib_stk[0] = acc;
                    sib_len = 1u;
                }
                sib_stk[sib_len++] = r;
                cur = l;
            } else if (skip == ll) {
                era.push_bit(l);
                bottom = r;
                break;
            } else {
                era.push_bit(l);
                skip = skip.sub(ll);
                cur = r;
            }
        }

        uint32_t res = bottom;
        if (sib_len > 0u) {
            uint32_t acc = sib_stk[0];
            for (uint32_t i = 1u; i < sib_len; ++i) {
                acc = bit_cat_move(sib_stk[i], acc, st, era);
            }
            res = (bottom == BIT_EMPTY) ? acc : bit_cat_move(bottom, acc, st, era);
        }
        out_hops = hops;
        return res;
    }

    // Consumes `s` ownership (+1 RC). Automatically binary-lifts deep left-spines (`left_depth >= 64`)!
    __host__ __device__ __forceinline__ uint32_t bit_drop_move(uint32_t s, FlatLen k, L1Stats& st, FlatEraBuf& era) const {
        if (jump_ctrl != nullptr && s >= 3u && kind(s) == BIT_KIND_CAT && left_depth(s) >= 64u) {
            uint32_t dummy_hops = 0u;
            return bit_drop_front_with_hops_move(s, k, st, era, dummy_hops);
        }
        return bit_drop_core_move(s, k, st, era, sib_stk);
    }

    // Consumes `s` ownership (+1 RC).
    __host__ __device__ IN4IN_NOINLINE uint32_t bit_take_move(uint32_t s, FlatLen k, L1Stats& st, FlatEraBuf& era) const {
        st.l1_steps += 1ULL;
        if (k.is_zero()) { era.push_bit(s); return BIT_EMPTY; }
        FlatLen ln = length(s);
        if (k >= ln) return s;

        uint32_t sp = 0u;
        uint32_t cur = s;
        uint32_t bottom = BIT_EMPTY;

        while (true) {
            st.l1_steps += 1ULL;
            if (k.is_zero()) { era.push_bit(cur); bottom = BIT_EMPTY; break; }
            FlatLen cl = length(cur);
            if (k >= cl) { bottom = cur; break; }
            if (k <= lead_zeros(cur)) {
                era.push_bit(cur);
                bottom = mk_zeros(k, st, era);
                break;
            }
            if (k <= lead_ones(cur)) {
                era.push_bit(cur);
                bottom = mk_ones(k, st, era);
                break;
            }
            if (k.fits_u64() && k.as_u64() <= BIT_LIT_MAX) {
                uint32_t k8 = static_cast<uint32_t>(k.as_u64());
                uint64_t bits = head64(cur) & mask_high_bits(k8);
                era.push_bit(cur);
                bottom = mk_lit_msb(bits, k8, st, era);
                break;
            }
            uint32_t kd = kind(cur);
            if (kd == BIT_KIND_REP) {
                uint32_t base = retain(left(cur));
                era.push_bit(cur);
                FlatLen bl = length(base);
                FlatLen full_take{}, rem_take{};
                k.div_rem(bl, full_take, rem_take);
                if (rem_take.is_zero()) {
                    bottom = mk_repeat_move(base, full_take, st, era);
                    break;
                }
                if (full_take.is_zero()) {
                    cur = base;
                    k = rem_take;
                    continue;
                }
                uint32_t head_rep = mk_repeat_move(retain(base), full_take, st, era);
                sib_stk[sp++] = head_rep;
                cur = base;
                k = rem_take;
                continue;
            }
            // BIT_KIND_CAT
            uint32_t l = retain(left(cur));
            uint32_t r = retain(right(cur));
            era.push_bit(cur);
            FlatLen ll = length(l);
            if (k < ll) {
                era.push_bit(r);
                cur = l;
            } else if (k == ll) {
                era.push_bit(r);
                bottom = l;
                break;
            } else {
                sib_stk[sp++] = l;
                k = k.sub(ll);
                cur = r;
            }
        }

        uint32_t acc = bottom;
        while (sp > 0u) {
            uint32_t l = sib_stk[--sp];
            acc = bit_cat_move(l, acc, st, era);
        }
        return acc;
    }

    __host__ __device__ __forceinline__ uint32_t bit_strip_ones_move(uint32_t s, L1Stats& st, FlatEraBuf& era) const {
        FlatLen to = trail_ones(s);
        if (to.is_zero()) return s;
        FlatLen target = length(s).sub(to);
        return bit_take_move(s, target, st, era);
    }

    // =========================================================================
    // Iterative Stackless `verify_overlap` (`RepMod` + Conjugate Power + Fine-Wilf)
    // and `transport_window_sync` / `transport_range_sync` (ZERO recursion!)
    // =========================================================================

    __host__ __device__ IN4IN_NOINLINE bool transport_window_sync(
        uint32_t root_a, const FlatLen& root_oa,
        uint32_t root_b, const FlatLen& root_ob,
        const FlatLen& root_lim, L1Stats& st
    ) const {
        uint32_t sp = 0u;
        win_stk[sp++] = WinEqFrame{root_a, root_b, root_oa, root_ob, root_lim};

        while (sp > 0u) {
            WinEqFrame f = win_stk[--sp];
            st.l1_steps += 1ULL;
            st.transport_steps += 1ULL;
            if (f.lim.is_zero() || (f.a == f.b && f.oa == f.ob)) continue;

            if (is_all_zeros(f.a) && is_all_zeros(f.b)) continue;
            if (is_all_ones(f.a)  && is_all_ones(f.b))  continue;
            if (is_all_zeros(f.a)) {
                if (bit_lead_zeros_at(f.b, f.ob, f.lim, st) != f.lim) return false;
                continue;
            }
            if (is_all_zeros(f.b)) {
                if (bit_lead_zeros_at(f.a, f.oa, f.lim, st) != f.lim) return false;
                continue;
            }
            if (is_all_ones(f.a)) {
                if (bit_lead_ones_at(f.b, f.ob, f.lim, st) != f.lim) return false;
                continue;
            }
            if (is_all_ones(f.b)) {
                if (bit_lead_ones_at(f.a, f.oa, f.lim, st) != f.lim) return false;
                continue;
            }
            if (f.lim.fits_u64() && f.lim.as_u64() <= 64ULL) {
                uint32_t l8 = static_cast<uint32_t>(f.lim.as_u64());
                if (bit_get_range64(f.a, f.oa, l8, st) != bit_get_range64(f.b, f.ob, l8, st)) return false;
                continue;
            }
            uint32_t ka = kind(f.a);
            uint32_t kb = kind(f.b);
            if (ka == BIT_KIND_CAT) {
                uint32_t al = left(f.a), ar = right(f.a);
                FlatLen ll = length(al);
                if (f.oa >= ll) {
                    win_stk[sp++] = WinEqFrame{ar, f.b, f.oa.sub(ll), f.ob, f.lim};
                    continue;
                }
                if (f.oa.add(f.lim) <= ll) {
                    win_stk[sp++] = WinEqFrame{al, f.b, f.oa, f.ob, f.lim};
                    continue;
                }
            }
            if (kb == BIT_KIND_CAT) {
                uint32_t bl = left(f.b), br = right(f.b);
                FlatLen ll = length(bl);
                if (f.ob >= ll) {
                    win_stk[sp++] = WinEqFrame{f.a, br, f.oa, f.ob.sub(ll), f.lim};
                    continue;
                }
                if (f.ob.add(f.lim) <= ll) {
                    win_stk[sp++] = WinEqFrame{f.a, bl, f.oa, f.ob, f.lim};
                    continue;
                }
            }
            if (ka == BIT_KIND_REP) {
                uint32_t ba = left(f.a);
                FlatLen pa = length(ba);
                FlatLen q{}, in_a{};
                f.oa.div_rem(pa, q, in_a);
                if (in_a.add(f.lim) <= pa) {
                    st.rep_mod_hits += 1ULL;
                    win_stk[sp++] = WinEqFrame{ba, f.b, in_a, f.ob, f.lim};
                    continue;
                }
            }
            if (kb == BIT_KIND_REP) {
                uint32_t bb = left(f.b);
                FlatLen pb = length(bb);
                FlatLen q{}, in_b{};
                f.ob.div_rem(pb, q, in_b);
                if (in_b.add(f.lim) <= pb) {
                    st.rep_mod_hits += 1ULL;
                    win_stk[sp++] = WinEqFrame{f.a, bb, f.oa, in_b, f.lim};
                    continue;
                }
            }
            if (ka == BIT_KIND_REP && kb == BIT_KIND_REP) {
                uint32_t ba = left(f.a), bb = left(f.b);
                FlatLen pa = length(ba), pb = length(bb);
                FlatLen qa{}, ra{}, qb{}, rb{};
                f.oa.div_rem(pa, qa, ra);
                f.ob.div_rem(pb, qb, rb);
                if (pa == pb && ra == rb && ba == bb) {
                    st.transport_conj_hits += 1ULL;
                    continue;
                }
                FlatLen fw = (pa == pb) ? pa : pa.add(pb).sub(FlatLen::gcd(pa, pb));
                FlatLen check = (f.lim <= fw) ? f.lim : fw;
                if (f.lim > fw) st.transport_conj_hits += 1ULL;
                // Split check by larger period into pieces on win_stk
                if (pb >= pa) {
                    FlatLen pos = FlatLen::zero();
                    while (pos < check && sp < 4000u) {
                        FlatLen q2{}, in_b{};
                        f.ob.add(pos).div_rem(pb, q2, in_b);
                        FlatLen avail_b = pb.sub(in_b);
                        FlatLen rem_c = check.sub(pos);
                        FlatLen take = (avail_b <= rem_c) ? avail_b : rem_c;
                        win_stk[sp++] = WinEqFrame{f.a, bb, f.oa.add(pos), in_b, take};
                        pos = pos.add(take);
                    }
                } else {
                    FlatLen pos = FlatLen::zero();
                    while (pos < check && sp < 4000u) {
                        FlatLen q2{}, in_a{};
                        f.oa.add(pos).div_rem(pa, q2, in_a);
                        FlatLen avail_a = pa.sub(in_a);
                        FlatLen rem_c = check.sub(pos);
                        FlatLen take = (avail_a <= rem_c) ? avail_a : rem_c;
                        win_stk[sp++] = WinEqFrame{ba, f.b, in_a, f.ob.add(pos), take};
                        pos = pos.add(take);
                    }
                }
                continue;
            }
            bool expand_a = (ka == BIT_KIND_CAT) && (kb != BIT_KIND_CAT || length(f.a) >= length(f.b));
            if (expand_a) {
                uint32_t al = left(f.a), ar = right(f.a);
                FlatLen left_lim = length(al).sub(f.oa);
                win_stk[sp++] = WinEqFrame{ar, f.b, FlatLen::zero(), f.ob.add(left_lim), f.lim.sub(left_lim)};
                win_stk[sp++] = WinEqFrame{al, f.b, f.oa, f.ob, left_lim};
                continue;
            }
            if (kb == BIT_KIND_CAT) {
                uint32_t bl = left(f.b), br = right(f.b);
                FlatLen left_lim = length(bl).sub(f.ob);
                win_stk[sp++] = WinEqFrame{f.a, br, f.oa.add(left_lim), FlatLen::zero(), f.lim.sub(left_lim)};
                win_stk[sp++] = WinEqFrame{f.a, bl, f.oa, f.ob, left_lim};
                continue;
            }
            // One side is Rep and the other is Lit/Zeros/Rep (handled above)
            if (ka == BIT_KIND_REP) {
                uint32_t ba = left(f.a);
                FlatLen pa = length(ba);
                FlatLen q{}, in_a{};
                f.oa.div_rem(pa, q, in_a);
                FlatLen first = pa.sub(in_a);
                win_stk[sp++] = WinEqFrame{f.a, f.b, f.oa.add(first), f.ob.add(first), f.lim.sub(first)};
                win_stk[sp++] = WinEqFrame{ba, f.b, in_a, f.ob, first};
                continue;
            }
            if (kb == BIT_KIND_REP) {
                uint32_t bb = left(f.b);
                FlatLen pb = length(bb);
                FlatLen q{}, in_b{};
                f.ob.div_rem(pb, q, in_b);
                FlatLen first = pb.sub(in_b);
                win_stk[sp++] = WinEqFrame{f.a, f.b, f.oa.add(first), f.ob.add(first), f.lim.sub(first)};
                win_stk[sp++] = WinEqFrame{f.a, bb, f.oa, in_b, first};
                continue;
            }
            return false;
        }
        return true;
    }

    // Iterative explicit-stack `verify_overlap` with `RepMod` + Conjugate Power + `CTL_TRANS`!
    // Returns: 1 = true, 0 = false, -1 = budget exceeded (fallback to transport_window_sync).
    __host__ __device__ IN4IN_NOINLINE int verify_overlap(
        uint32_t root_a, uint32_t root_b, const FlatOff& root_off, uint64_t& budget, L1Stats& st
    ) const {
        uint32_t sp = 0u;
        ver_stk[sp++] = VerifyFrame{root_a, root_b, 0u, root_off};

        while (sp > 0u) {
            VerifyFrame f = ver_stk[--sp];
            if (f.op == 1u) {
                uint64_t ua = uid(f.a), ub = uid(f.b);
                if (ua >= 3ULL && ub >= 3ULL) {
                    uint64_t ca = 0ULL, cb = 0ULL;
                    FlatOff coff = FlatOff::zero();
                    CtlTransView::canonical_key(ua, ub, f.off, ca, cb, coff);
                    trans.insert(ca, cb, coff);
                }
                continue;
            }
            if (budget == 0ULL) return -1;
            budget -= 1ULL;
            st.l1_steps += 1ULL;
            st.transport_steps += 1ULL;

            FlatLen la = length(f.a);
            FlatLen lb = length(f.b);
            FlatLen ov_lo{}, ov_len{}, b_start{};
            if (!f.off.overlap_bounds(la, lb, ov_lo, ov_len, b_start)) {
                continue; // empty overlap is trivially equal
            }
            FlatLen ov_hi = ov_lo.add(ov_len);
            FlatLen b_end = b_start.add(ov_len);

            // 1. Exact aligned pointer / full-length / prefix O(1) checks
            if (f.off.is_zero()) {
                if (f.a == f.b) {
                    st.transport_cache_hits += 1ULL;
                    continue;
                }
                if (la == lb) {
                    if (h1(f.a) != h1(f.b) || h2(f.a) != h2(f.b) || head64(f.a) != head64(f.b) ||
                        lead_zeros(f.a) != lead_zeros(f.b) || lead_ones(f.a) != lead_ones(f.b) ||
                        trail_zeros(f.a) != trail_zeros(f.b) || trail_ones(f.a) != trail_ones(f.b)) {
                        st.transport_hash_rejects += 1ULL;
                        return 0;
                    }
                } else {
                    FlatLen alz = lead_zeros(f.a), blz = lead_zeros(f.b);
                    FlatLen mlz = (alz <= blz) ? alz : blz;
                    if (ov_len > mlz && alz != blz) return 0;
                }
            }

            // 1b. O(1) head64 overlap pre-filter
            if (ov_lo.fits_u64() && b_start.fits_u64()) {
                uint64_t ao = ov_lo.as_u64();
                uint64_t bo = b_start.as_u64();
                if (ao < 64ULL && bo < 64ULL) {
                    uint64_t av = (64ULL - ao < 64ULL - bo) ? (64ULL - ao) : (64ULL - bo);
                    uint64_t ov_s = ov_len.saturating_u64();
                    if (ov_s < av) av = ov_s;
                    if (av > 0ULL) {
                        uint32_t av8 = static_cast<uint32_t>(av);
                        uint64_t mask = mask_high_bits(av8);
                        uint64_t va = (head64(f.a) << static_cast<uint32_t>(ao)) & mask;
                        uint64_t vb = (head64(f.b) << static_cast<uint32_t>(bo)) & mask;
                        if (va != vb) return 0;
                        if (ov_len.fits_u64() && ov_len.as_u64() == av) continue;
                    }
                }
            }

            // 2. O(1) unary-run overlap checks
            bool a_az = is_all_zeros(f.a) || ov_hi <= lead_zeros(f.a) || within_trail(ov_lo, la, trail_zeros(f.a));
            bool b_az = is_all_zeros(f.b) || b_end <= lead_zeros(f.b) || within_trail(b_start, lb, trail_zeros(f.b));
            if (a_az && b_az) continue;
            bool a_ao = is_all_ones(f.a) || ov_hi <= lead_ones(f.a) || within_trail(ov_lo, la, trail_ones(f.a));
            bool b_ao = is_all_ones(f.b) || b_end <= lead_ones(f.b) || within_trail(b_start, lb, trail_ones(f.b));
            if (a_ao && b_ao) continue;
            if ((a_az && b_ao) || (a_ao && b_az)) return 0;
            if (a_az) { if (bit_lead_zeros_at(f.b, b_start, ov_len, st) != ov_len) return 0; continue; }
            if (b_az) { if (bit_lead_zeros_at(f.a, ov_lo, ov_len, st) != ov_len) return 0; continue; }
            if (a_ao) { if (bit_lead_ones_at(f.b, b_start, ov_len, st) != ov_len) return 0; continue; }
            if (b_ao) { if (bit_lead_ones_at(f.a, ov_lo, ov_len, st) != ov_len) return 0; continue; }

            // 3. Exact small-overlap leaf check (ov_len <= 64)
            if (ov_len.fits_u64() && ov_len.as_u64() <= 64ULL) {
                uint32_t l8 = static_cast<uint32_t>(ov_len.as_u64());
                if (bit_get_range64(f.a, ov_lo, l8, st) != bit_get_range64(f.b, b_start, l8, st)) return 0;
                continue;
            }

            // 4. Lock-free flat `CTL_TRANS` cache lookup
            uint64_t ua = uid(f.a), ub = uid(f.b);
            if (ua >= 3ULL && ub >= 3ULL) {
                uint64_t ca = 0ULL, cb = 0ULL;
                FlatOff coff = FlatOff::zero();
                CtlTransView::canonical_key(ua, ub, f.off, ca, cb, coff);
                if (trans.contains(ca, cb, coff)) {
                    st.transport_cache_hits += 1ULL;
                    continue;
                }
            }

            uint32_t ka = kind(f.a), kb = kind(f.b);

            // 5. Aligned O(1) Head/Tail sharing skip
            if (f.off.is_zero() && ka == BIT_KIND_CAT && kb == BIT_KIND_CAT) {
                uint32_t al = left(f.a), ar = right(f.a);
                uint32_t bl = left(f.b), br = right(f.b);
                if (al == bl) {
                    if (sp + 2u >= 4000u) return -1;
                    if (ua >= 3ULL && ub >= 3ULL) ver_stk[sp++] = VerifyFrame{f.a, f.b, 1u, f.off};
                    ver_stk[sp++] = VerifyFrame{ar, br, 0u, FlatOff::zero()};
                    continue;
                }
                if (la == lb && ar == br) {
                    if (sp + 2u >= 4000u) return -1;
                    if (ua >= 3ULL && ub >= 3ULL) ver_stk[sp++] = VerifyFrame{f.a, f.b, 1u, f.off};
                    ver_stk[sp++] = VerifyFrame{al, bl, 0u, FlatOff::zero()};
                    continue;
                }
            }

            // 6. Algebraic Conjugate Power Rule & Fine-Wilf for `Rep` vs `Rep`
            if (ka == BIT_KIND_REP && kb == BIT_KIND_REP) {
                uint32_t ba = left(f.a), bb = left(f.b);
                FlatLen pa = length(ba), pb = length(bb);
                if (pa == pb && ov_len >= pa) {
                    FlatLen shift = f.off.euclid_rem(pa);
                    if (shift.is_zero() && ba == bb) {
                        st.transport_conj_hits += 1ULL;
                        if (ua >= 3ULL && ub >= 3ULL) {
                            uint64_t ca = 0ULL, cb = 0ULL; FlatOff coff = FlatOff::zero();
                            CtlTransView::canonical_key(ua, ub, f.off, ca, cb, coff);
                            trans.insert(ca, cb, coff);
                        }
                        continue;
                    }
                    if (sp + 3u >= 4000u) return -1;
                    st.transport_conj_hits += 1ULL;
                    if (ua >= 3ULL && ub >= 3ULL) ver_stk[sp++] = VerifyFrame{f.a, f.b, 1u, f.off};
                    ver_stk[sp++] = VerifyFrame{ba, bb, 0u, FlatOff::from_len(shift).sub_len(pa)};
                    ver_stk[sp++] = VerifyFrame{ba, bb, 0u, FlatOff::from_len(shift)};
                    continue;
                }
                FlatLen fw = (pa == pb) ? pa : pa.add(pb).sub(FlatLen::gcd(pa, pb));
                FlatLen check = (ov_len <= fw) ? ov_len : fw;
                if (!transport_window_sync(f.a, ov_lo, f.b, b_start, check, st)) return 0;
                if (ov_len > fw) st.transport_conj_hits += 1ULL;
                if (ua >= 3ULL && ub >= 3ULL) {
                    uint64_t ca = 0ULL, cb = 0ULL; FlatOff coff = FlatOff::zero();
                    CtlTransView::canonical_key(ua, ub, f.off, ca, cb, coff);
                    trans.insert(ca, cb, coff);
                }
                continue;
            }

            // 7. Single-Child Non-Branching Descent BEFORE 2-way split
            if (ka == BIT_KIND_CAT) {
                uint32_t al = left(f.a), ar = right(f.a);
                FlatLen ll = length(al);
                if (ov_hi <= ll) {
                    if (sp + 2u >= 4000u) return -1;
                    if (ua >= 3ULL && ub >= 3ULL) ver_stk[sp++] = VerifyFrame{f.a, f.b, 1u, f.off};
                    ver_stk[sp++] = VerifyFrame{al, f.b, 0u, f.off};
                    continue;
                }
                if (ov_lo >= ll) {
                    if (sp + 2u >= 4000u) return -1;
                    if (ua >= 3ULL && ub >= 3ULL) ver_stk[sp++] = VerifyFrame{f.a, f.b, 1u, f.off};
                    ver_stk[sp++] = VerifyFrame{ar, f.b, 0u, f.off.sub_len(ll)};
                    continue;
                }
            }
            if (kb == BIT_KIND_CAT) {
                uint32_t bl = left(f.b), br = right(f.b);
                FlatLen ll = length(bl);
                if (b_end <= ll) {
                    if (sp + 2u >= 4000u) return -1;
                    if (ua >= 3ULL && ub >= 3ULL) ver_stk[sp++] = VerifyFrame{f.a, f.b, 1u, f.off};
                    ver_stk[sp++] = VerifyFrame{f.a, bl, 0u, f.off};
                    continue;
                }
                if (b_start >= ll) {
                    if (sp + 2u >= 4000u) return -1;
                    if (ua >= 3ULL && ub >= 3ULL) ver_stk[sp++] = VerifyFrame{f.a, f.b, 1u, f.off};
                    ver_stk[sp++] = VerifyFrame{f.a, br, 0u, f.off.add_len(ll)};
                    continue;
                }
            }

            // 8. Period-Modulo `RepMod` canonicalization + 1-copy/2-copy reduction!
            if (ka == BIT_KIND_REP) {
                uint32_t ba = left(f.a);
                FlatLen pa = length(ba);
                FlatLen c0{}, in_a{};
                ov_lo.div_rem(pa, c0, in_a);
                if (in_a.add(ov_len) <= pa) {
                    if (sp + 2u >= 4000u) return -1;
                    st.rep_mod_hits += 1ULL;
                    if (ua >= 3ULL && ub >= 3ULL) ver_stk[sp++] = VerifyFrame{f.a, f.b, 1u, f.off};
                    ver_stk[sp++] = VerifyFrame{ba, f.b, 0u, f.off.sub_len(pa.mul(c0))};
                    continue;
                }
                if (ov_len <= pa) {
                    if (sp + 3u >= 4000u) return -1;
                    st.rep_mod_hits += 1ULL;
                    FlatOff off1 = FlatOff::from_diff(in_a, b_start);
                    if (ua >= 3ULL && ub >= 3ULL) ver_stk[sp++] = VerifyFrame{f.a, f.b, 1u, f.off};
                    ver_stk[sp++] = VerifyFrame{ba, f.b, 0u, off1.sub_len(pa)};
                    ver_stk[sp++] = VerifyFrame{ba, f.b, 0u, off1};
                    continue;
                }
                if (!c0.is_zero() && b_end == lb) {
                    if (sp + 2u >= 4000u) return -1;
                    st.rep_mod_hits += 1ULL;
                    if (ua >= 3ULL && ub >= 3ULL) ver_stk[sp++] = VerifyFrame{f.a, f.b, 1u, f.off};
                    ver_stk[sp++] = VerifyFrame{f.a, f.b, 0u, FlatOff::from_len(in_a)};
                    continue;
                }
            }
            if (kb == BIT_KIND_REP) {
                uint32_t bb = left(f.b);
                FlatLen pb = length(bb);
                FlatLen c0{}, in_b{};
                b_start.div_rem(pb, c0, in_b);
                if (in_b.add(ov_len) <= pb) {
                    if (sp + 2u >= 4000u) return -1;
                    st.rep_mod_hits += 1ULL;
                    if (ua >= 3ULL && ub >= 3ULL) ver_stk[sp++] = VerifyFrame{f.a, f.b, 1u, f.off};
                    ver_stk[sp++] = VerifyFrame{f.a, bb, 0u, f.off.add_len(pb.mul(c0))};
                    continue;
                }
                if (ov_len <= pb) {
                    if (sp + 3u >= 4000u) return -1;
                    st.rep_mod_hits += 1ULL;
                    FlatOff off1 = FlatOff::from_diff(ov_lo, in_b);
                    if (ua >= 3ULL && ub >= 3ULL) ver_stk[sp++] = VerifyFrame{f.a, f.b, 1u, f.off};
                    ver_stk[sp++] = VerifyFrame{f.a, bb, 0u, off1.add_len(pb)};
                    ver_stk[sp++] = VerifyFrame{f.a, bb, 0u, off1};
                    continue;
                }
                if (!c0.is_zero() && ov_hi == la) {
                    if (sp + 2u >= 4000u) return -1;
                    st.rep_mod_hits += 1ULL;
                    if (ua >= 3ULL && ub >= 3ULL) ver_stk[sp++] = VerifyFrame{f.a, f.b, 1u, f.off};
                    ver_stk[sp++] = VerifyFrame{f.a, f.b, 0u, FlatOff::from_neg_len(in_b)};
                    continue;
                }
            }

            // 9. 2-way split (larger length first)
            if (sp + 3u >= 4000u) return -1;
            bool expand_a = (ka == BIT_KIND_CAT) && (kb != BIT_KIND_CAT || la >= lb);
            if (expand_a) {
                uint32_t al = left(f.a), ar = right(f.a);
                if (ua >= 3ULL && ub >= 3ULL) ver_stk[sp++] = VerifyFrame{f.a, f.b, 1u, f.off};
                ver_stk[sp++] = VerifyFrame{ar, f.b, 0u, f.off.sub_len(length(al))};
                ver_stk[sp++] = VerifyFrame{al, f.b, 0u, f.off};
                continue;
            }
            if (kb == BIT_KIND_CAT) {
                uint32_t bl = left(f.b), br = right(f.b);
                if (ua >= 3ULL && ub >= 3ULL) ver_stk[sp++] = VerifyFrame{f.a, f.b, 1u, f.off};
                ver_stk[sp++] = VerifyFrame{f.a, br, 0u, f.off.add_len(length(bl))};
                ver_stk[sp++] = VerifyFrame{f.a, bl, 0u, f.off};
                continue;
            }
            return 0;
        }
        return 1;
    }

    __host__ __device__ IN4IN_NOINLINE bool transport_range_sync(
        uint32_t a, const FlatLen& oa,
        uint32_t b, const FlatLen& ob,
        const FlatLen& lim, L1Stats& st
    ) const {
        st.l1_steps += 1ULL;
        st.transport_steps += 1ULL;
        if (lim.is_zero()) return true;
        if (a == b && oa == ob) return true;
        FlatLen la = length(a), lb = length(b);
        if (!lim.fits_u64() || lim.as_u64() > 64ULL) {
            uint64_t ha1, ha2, pa1, pa2, hb1, hb2, pb1, pb2;
            sub_hash_exact(a, oa, lim, ha1, ha2, pa1, pa2, st);
            sub_hash_exact(b, ob, lim, hb1, hb2, pb1, pb2, st);
            if (ha1 != hb1 || ha2 != hb2) {
                st.transport_hash_rejects += 1ULL;
                return false;
            }
        }
        FlatOff off = FlatOff::from_diff(oa, ob);
        FlatLen ov_lo{}, ov_len{}, b_start{};
        if (off.overlap_bounds(la, lb, ov_lo, ov_len, b_start)) {
            if (ov_lo == oa && ov_len == lim) {
                uint64_t budget = 1000000ULL;
                int res = verify_overlap(a, b, off, budget, st);
                if (res >= 0) return (res == 1);
                st.transport_fallbacks += 1ULL;
            }
        }
        return transport_window_sync(a, oa, b, ob, lim, st);
    }

    __host__ __device__ __forceinline__ bool bit_eq_sync(uint32_t a, uint32_t b, L1Stats& st) const {
        if (a == b) return true;
        FlatLen la = length(a), lb = length(b);
        if (la != lb) return false;
        if (h1(a) != h1(b) || h2(a) != h2(b) || head64(a) != head64(b)) {
            st.transport_hash_rejects += 1ULL;
            return false;
        }
        return transport_range_sync(a, FlatLen::zero(), b, FlatLen::zero(), la, st);
    }

    // =========================================================================
    // Track 66C / 67F1 / 68F1 Zero-Allocation Top-Down Synchronized `O(H)` LCP
    // (`detlc_lcp_topdown`, const: 0 BitSlot allocs, 0 BigLimb allocs, LOCAL: 0!)
    //
    // Reuses preallocated VRAM `lrun_stk[4096]` + `sh_stk[4096]` as synchronized
    // `(node_id, multiplicity, bit_offset)` stacks.
    // Returns exact `FlatLen lcp`:
    //   - `out_cmp_bit = -1` if `u[lcp] == 0 < v[lcp] == 1`
    //   - `out_cmp_bit = +1` if `u[lcp] == 1 > v[lcp] == 0`
    //   - `out_cmp_bit =  0` if one is a prefix of the other (`lcp == min(len(u), len(v))`)
    //   - `out_hops`: exact loop/work count (returns `0` in `out_ok` only on stack overflow)
    // =========================================================================
    __host__ __device__ IN4IN_NOINLINE bool detlc_lcp_topdown(
        uint32_t u, uint32_t v, L1Stats& st,
        FlatLen& out_lcp, uint64_t& out_hops, int8_t& out_cmp_bit,
        bool skip_fast_prefix = false
    ) const {
        st.lcp_topdown_calls += 1ULL;
        out_cmp_bit = 0;
        if (u == BIT_EMPTY || v == BIT_EMPTY) {
            out_lcp = FlatLen::zero();
            out_hops = 1ULL;
            st.lcp_topdown_hops += 1ULL;
            return true;
        }
        if (u == v) {
            out_lcp = length(u);
            out_hops = 1ULL;
            st.lcp_topdown_hops += 1ULL;
            return true;
        }
        if (!skip_fast_prefix) {
            FlatLen lu = length(u);
            FlatLen lv = length(v);
            FlatLen lzu = lead_zeros(u);
            FlatLen lzv = lead_zeros(v);
            if (lzu != lzv) {
                if (lzu < lzv) {
                    out_lcp = lzu;
                    out_cmp_bit = (lzu == lu) ? 0 : 1;
                } else {
                    out_lcp = lzv;
                    out_cmp_bit = (lzv == lv) ? 0 : -1;
                }
                out_hops = 1ULL;
                st.lcp_topdown_hops += 1ULL;
                return true;
            }
            if (lzu.is_zero()) {
                FlatLen lou = lead_ones(u);
                FlatLen lov = lead_ones(v);
                if (lou != lov) {
                    if (lou < lov) {
                        out_lcp = lou;
                        out_cmp_bit = (lou == lu) ? 0 : -1;
                    } else {
                        out_lcp = lov;
                        out_cmp_bit = (lov == lv) ? 0 : 1;
                    }
                    out_hops = 1ULL;
                    st.lcp_topdown_hops += 1ULL;
                    return true;
                }
            }
            FlatLen min_l = (lu <= lv) ? lu : lv;
            uint32_t w64 = (min_l.fits_u64() && min_l.as_u64() <= 64ULL)
                ? static_cast<uint32_t>(min_l.as_u64()) : 64u;
            uint64_t hu = head64(u);
            uint64_t hv = head64(v);
            uint64_t diff64 = (hu ^ hv) & mask_high_bits(w64);
            if (diff64 != 0ULL) {
                uint32_t c = clz64_portable(diff64);
                out_lcp = FlatLen::from_u64(static_cast<uint64_t>(c));
                out_cmp_bit = (((hu >> (63u - c)) & 1ULL) != 0ULL) ? 1 : -1;
                out_hops = 1ULL;
                st.lcp_topdown_hops += 1ULL;
                return true;
            }
            if (min_l.fits_u64() && min_l.as_u64() <= 64ULL) {
                out_lcp = min_l;
                out_cmp_bit = 0;
                out_hops = 1ULL;
                st.lcp_topdown_hops += 1ULL;
                return true;
            }
        }

        if (lrun_stk == nullptr || sh_stk == nullptr) return false;
        LcpTopDownFrame* su = reinterpret_cast<LcpTopDownFrame*>(lrun_stk);
        LcpTopDownFrame* sv = reinterpret_cast<LcpTopDownFrame*>(sh_stk);
        uint32_t sp_u = 0u, sp_v = 0u;
        const FlatLen one = FlatLen::one();

        auto push_norm = [&](LcpTopDownFrame* stk, uint32_t& sp, uint32_t nd, const FlatLen& mult) {
            if (nd == BIT_EMPTY || mult.is_zero()) return;
            if (nd == BIT_ZERO || is_all_zeros(nd)) {
                FlatLen cnt = (nd == BIT_ZERO) ? mult : (mult.is_one() ? length(nd) : mult.mul(length(nd)));
                if (sp > 0u && stk[sp - 1u].nd == BIT_ZERO) {
                    stk[sp - 1u].mult = stk[sp - 1u].mult.add(cnt);
                } else {
                    stk[sp++] = LcpTopDownFrame{BIT_ZERO, cnt, FlatLen::zero()};
                }
                return;
            }
            if (nd == BIT_ONE || is_all_ones(nd)) {
                FlatLen cnt = (nd == BIT_ONE) ? mult : (mult.is_one() ? length(nd) : mult.mul(length(nd)));
                if (sp > 0u && stk[sp - 1u].nd == BIT_ONE) {
                    stk[sp - 1u].mult = stk[sp - 1u].mult.add(cnt);
                } else {
                    stk[sp++] = LcpTopDownFrame{BIT_ONE, cnt, FlatLen::zero()};
                }
                return;
            }
            stk[sp++] = LcpTopDownFrame{nd, mult, FlatLen::zero()};
        };

        push_norm(su, sp_u, u, one);
        push_norm(sv, sp_v, v, one);

        FlatLen acc = FlatLen::zero();
        uint64_t hops = 0ULL;

        while (sp_u > 0u && sp_v > 0u) {
            hops += 1ULL;
            if (hops > 262144ULL) return false;

            LcpTopDownFrame& fu = su[sp_u - 1u];
            LcpTopDownFrame& fv = sv[sp_v - 1u];
            uint32_t nu = fu.nd;
            uint32_t nv = fv.nd;

            // 1. Identical node & identical bit offset -> skip `min(mult_u, mult_v) * len` in O(1)!
            if (nu == nv && fu.off == fv.off) {
                if (fu.off.is_zero()) {
                    FlatLen m = (fu.mult <= fv.mult) ? fu.mult : fv.mult;
                    FlatLen nlen = length(nu);
                    acc = acc.add(m.is_one() ? nlen : m.mul(nlen));
                    if (fu.mult <= m) sp_u -= 1u;
                    else fu.mult = fu.mult.sub(m);
                    if (fv.mult <= m) sp_v -= 1u;
                    else fv.mult = fv.mult.sub(m);
                } else {
                    FlatLen rem = length(nu).sub(fu.off);
                    acc = acc.add(rem);
                    sp_u -= 1u;
                    sp_v -= 1u;
                }
                continue;
            }

            // 2. Opposite uniform runs (`BIT_ZERO` vs `BIT_ONE`) -> immediate terminal mismatch!
            if ((nu == BIT_ZERO && nv == BIT_ONE) || (nu == BIT_ONE && nv == BIT_ZERO)) {
                out_cmp_bit = (nu == BIT_ZERO) ? -1 : 1;
                break;
            }

            uint32_t ku = kind(nu);
            uint32_t kv = kind(nv);

            // 3. Unfold `BIT_KIND_REP` in O(1) (zero allocations!)
            if (ku == BIT_KIND_REP) {
                uint32_t base = left(nu);
                FlatLen tot_m = fu.mult.mul(rep_count(nu));
                sp_u -= 1u;
                push_norm(su, sp_u, base, tot_m);
                continue;
            }
            if (kv == BIT_KIND_REP) {
                uint32_t base = left(nv);
                FlatLen tot_m = fv.mult.mul(rep_count(nv));
                sp_v -= 1u;
                push_norm(sv, sp_v, base, tot_m);
                continue;
            }

            // 4. Leaf-vs-leaf (`BIT_ZERO` / `BIT_ONE` / `BIT_KIND_LIT`): compare up to 64 aligned bits!
            bool u_leaf = (nu == BIT_ZERO || nu == BIT_ONE || ku == BIT_KIND_LIT);
            bool v_leaf = (nv == BIT_ZERO || nv == BIT_ONE || kv == BIT_KIND_LIT);
            if (u_leaf && v_leaf) {
                if (nu >= 3u && ku == BIT_KIND_LIT && !fu.mult.is_one()) {
                    if (sp_u + 1u >= 4096u) return false;
                    fu.mult = fu.mult.sub(one);
                    su[sp_u++] = LcpTopDownFrame{nu, one, FlatLen::zero()};
                    continue;
                }
                if (nv >= 3u && kv == BIT_KIND_LIT && !fv.mult.is_one()) {
                    if (sp_v + 1u >= 4096u) return false;
                    fv.mult = fv.mult.sub(one);
                    sv[sp_v++] = LcpTopDownFrame{nv, one, FlatLen::zero()};
                    continue;
                }
                uint64_t wu = 0ULL, wv = 0ULL;
                uint32_t ru = 0u, rv = 0u;
                if (nu == BIT_ZERO) {
                    wu = 0ULL;
                    ru = (fu.mult.fits_u64() && fu.mult.as_u64() < 64ULL) ? static_cast<uint32_t>(fu.mult.as_u64()) : 64u;
                } else if (nu == BIT_ONE) {
                    wu = ~0ULL;
                    ru = (fu.mult.fits_u64() && fu.mult.as_u64() < 64ULL) ? static_cast<uint32_t>(fu.mult.as_u64()) : 64u;
                } else {
                    uint32_t ou = static_cast<uint32_t>(fu.off.as_u64());
                    uint32_t lu = static_cast<uint32_t>(length(nu).as_u64());
                    wu = head64(nu) << ou;
                    ru = lu - ou;
                }
                if (nv == BIT_ZERO) {
                    wv = 0ULL;
                    rv = (fv.mult.fits_u64() && fv.mult.as_u64() < 64ULL) ? static_cast<uint32_t>(fv.mult.as_u64()) : 64u;
                } else if (nv == BIT_ONE) {
                    wv = ~0ULL;
                    rv = (fv.mult.fits_u64() && fv.mult.as_u64() < 64ULL) ? static_cast<uint32_t>(fv.mult.as_u64()) : 64u;
                } else {
                    uint32_t ov = static_cast<uint32_t>(fv.off.as_u64());
                    uint32_t lv = static_cast<uint32_t>(length(nv).as_u64());
                    wv = head64(nv) << ov;
                    rv = lv - ov;
                }
                uint32_t k = (ru < rv) ? ru : rv;
                uint64_t diff = (wu ^ wv) & mask_high_bits(k);
                if (diff != 0ULL) {
                    uint32_t c = clz64_portable(diff);
                    acc = acc.add(FlatLen::from_u64(static_cast<uint64_t>(c)));
                    out_cmp_bit = (((wu >> (63u - c)) & 1ULL) != 0ULL) ? 1 : -1;
                    break;
                }
                FlatLen kf = FlatLen::from_u64(static_cast<uint64_t>(k));
                acc = acc.add(kf);
                if (nu == BIT_ZERO || nu == BIT_ONE) {
                    if (fu.mult <= kf) sp_u -= 1u;
                    else fu.mult = fu.mult.sub(kf);
                } else {
                    fu.off = fu.off.add(kf);
                    if (fu.off >= length(nu)) sp_u -= 1u;
                }
                if (nv == BIT_ZERO || nv == BIT_ONE) {
                    if (fv.mult <= kf) sp_v -= 1u;
                    else fv.mult = fv.mult.sub(kf);
                } else {
                    fv.off = fv.off.add(kf);
                    if (fv.off >= length(nv)) sp_v -= 1u;
                }
                continue;
            }

            // 5. At least one top is `BIT_KIND_CAT`: check `CTL_TRANS` zero-alloc equality cache on equal-len CATs,
            //    then expand larger-length (or both on equal-length) `CAT` top!
            bool u_cat = (ku == BIT_KIND_CAT);
            bool v_cat = (kv == BIT_KIND_CAT);
            bool exp_u = false, exp_v = false;
            if (u_cat && v_cat) {
                FlatLen lu = length(nu);
                FlatLen lv = length(nv);
                if (lu == lv) {
                    if (h1(nu) == h1(nv) && h2(nu) == h2(nv) && head64(nu) == head64(nv)) {
                        uint64_t u_id = uid(nu), v_id = uid(nv);
                        if (u_id >= 3ULL && v_id >= 3ULL) {
                            uint64_t ca = 0ULL, cb = 0ULL;
                            FlatOff coff = FlatOff::zero();
                            CtlTransView::canonical_key(u_id, v_id, FlatOff::zero(), ca, cb, coff);
                            if (trans.contains(ca, cb, coff)) {
                                FlatLen m = (fu.mult <= fv.mult) ? fu.mult : fv.mult;
                                acc = acc.add(m.is_one() ? lu : m.mul(lu));
                                if (fu.mult <= m) sp_u -= 1u;
                                else fu.mult = fu.mult.sub(m);
                                if (fv.mult <= m) sp_v -= 1u;
                                else fv.mult = fv.mult.sub(m);
                                continue;
                            }
                        }
                    }
                    exp_u = true;
                    exp_v = true;
                } else if (lu > lv) {
                    exp_u = true;
                } else {
                    exp_v = true;
                }
            } else if (u_cat) {
                exp_u = true;
            } else if (v_cat) {
                exp_v = true;
            } else {
                return false;
            }

            if (exp_u) {
                if (sp_u + 3u >= 4096u) return false;
                uint32_t ul = left(nu), ur = right(nu);
                if (fu.mult.is_one()) sp_u -= 1u;
                else fu.mult = fu.mult.sub(one);
                push_norm(su, sp_u, ur, one);
                push_norm(su, sp_u, ul, one);
            }
            if (exp_v) {
                if (sp_v + 3u >= 4096u) return false;
                uint32_t vl = left(nv), vr = right(nv);
                if (fv.mult.is_one()) sp_v -= 1u;
                else fv.mult = fv.mult.sub(one);
                push_norm(sv, sp_v, vr, one);
                push_norm(sv, sp_v, vl, one);
            }
        }

        out_lcp = acc;
        out_hops = (hops == 0ULL) ? 1ULL : hops;
        st.lcp_topdown_hops += out_hops;
        return true;
    }

    // Track 65C Reference Allocating Binary-Search LCP (`bit_take_move` prefix splits)
    // Strictly for on-GPU H2H comparison vs `detlc_lcp_topdown` (`k_test_detlc_lcp_topdown_gpu`)!
    __host__ __device__ IN4IN_NOINLINE FlatLen lcp_binsearch_alloc_ref(
        uint32_t u, uint32_t v, L1Stats& st, FlatEraBuf& era,
        uint64_t& out_work, uint32_t& out_bit_allocs, uint32_t& out_big_allocs
    ) const {
        uint32_t bit_before = (ctrl != nullptr) ? ctrl->allocated : 0u;
        uint32_t big_before = (big_ctrl != nullptr) ? big_ctrl->allocated : 0u;
        uint64_t tsteps_before = st.transport_steps;
        uint64_t l1_before = st.l1_steps;
        if (u == BIT_EMPTY || v == BIT_EMPTY) {
            out_work = 1ULL; out_bit_allocs = 0u; out_big_allocs = 0u;
            return FlatLen::zero();
        }
        if (u == v) {
            out_work = 1ULL; out_bit_allocs = 0u; out_big_allocs = 0u;
            return length(u);
        }
        FlatLen lu = length(u);
        FlatLen lv = length(v);
        FlatLen lo = FlatLen::zero();
        FlatLen hi = (lu <= lv) ? lu : lv;
        FlatLen one = FlatLen::one();
        uint64_t iter_steps = 0ULL;
        while (lo < hi) {
            iter_steps += 1ULL;
            FlatLen mid = lo.add(hi).add(one).shr(1u);
            uint32_t pu = bit_take_move(retain(u), mid, st, era);
            uint32_t pv = bit_take_move(retain(v), mid, st, era);
            bool eq = bit_eq_sync(pu, pv, st);
            era.push_bit(pu);
            era.push_bit(pv);
            while (!era.empty()) {
                EraItem it = era.pop();
                if (it.tag == ERA_TAG_BIT) era_release_one(it.idx, era);
                else if (it.tag == ERA_TAG_BIGLIMB) biglimb_release(big_limbs, big_ctrl, it.idx);
            }
            if (eq) lo = mid;
            else    hi = mid.sub(one);
        }
        out_bit_allocs = ((ctrl != nullptr) ? ctrl->allocated : 0u) - bit_before;
        out_big_allocs = ((big_ctrl != nullptr) ? big_ctrl->allocated : 0u) - big_before;
        out_work = (st.transport_steps - tsteps_before) + (st.l1_steps - l1_before) + iter_steps + 1ULL;
        return lo;
    }

    // Untouched v13 binary-search canonical comparator (fallback & reference oracle)
    __host__ __device__ IN4IN_NOINLINE int8_t cmp_canon_bits_binsearch(uint32_t a, uint32_t b, L1Stats& st) const {
        if (a == b) return 0;
        if (a == BIT_EMPTY) return 1;
        if (b == BIT_EMPTY) return -1;
        FlatLen lza = lead_zeros(a);
        FlatLen lzb = lead_zeros(b);
        if (lza != lzb) return (lza > lzb) ? -1 : 1;
        FlatLen la = length(a);
        FlatLen lb = length(b);
        FlatLen min_l = (la <= lb) ? la : lb;
        uint64_t ha = head64(a);
        uint64_t hb = head64(b);
        if (min_l.fits_u64() && min_l.as_u64() <= 64ULL) {
            uint64_t m = mask_high_bits(static_cast<uint32_t>(min_l.as_u64()));
            uint64_t ma = ha & m;
            uint64_t mb = hb & m;
            if (ma != mb) return (ma < mb) ? -1 : 1;
            int lc = lb.cmp(la);
            return (lc < 0) ? -1 : ((lc > 0) ? 1 : 0);
        }
        if (ha != hb) return (ha < hb) ? -1 : 1;
        if (la == lb && h1(a) == h1(b) && h2(a) == h2(b) &&
            transport_range_sync(a, FlatLen::zero(), b, FlatLen::zero(), la, st)) {
            return 0;
        }
        FlatLen lo = FlatLen::from_u64(64ULL);
        FlatLen hi = min_l;
        FlatLen one = FlatLen::one();
        while (lo < hi) {
            FlatLen diff = hi.sub(lo);
            FlatLen step = diff.add(one).shr(1u);
            FlatLen mid = lo.add(step);
            bool eq_seg = false;
            if (step.fits_u64() && step.as_u64() <= 64ULL) {
                uint32_t slen = static_cast<uint32_t>(step.as_u64());
                eq_seg = (bit_get_range64(a, lo, slen, st) == bit_get_range64(b, lo, slen, st));
            } else {
                eq_seg = transport_range_sync(a, lo, b, lo, step, st);
            }
            if (eq_seg) {
                lo = mid;
            } else {
                hi = mid.sub(one);
            }
        }
        if (lo == min_l) {
            int lc = lb.cmp(la);
            return (lc < 0) ? -1 : ((lc > 0) ? 1 : 0);
        }
        uint64_t bit_a = bit_get_range64(a, lo, 1u, st);
        return (bit_a == 0ULL) ? -1 : 1;
    }

    // Exact 3-way total order on trailing-1-stripped canonical bit-streams `a * 1^inf` vs `b * 1^inf`
    // Track 68F1 (`v14`): Powered by zero-allocation top-down `detlc_lcp_topdown` (`LOCAL: 0`)!
    __host__ __device__ IN4IN_NOINLINE int8_t cmp_canon_bits_sync(uint32_t a, uint32_t b, L1Stats& st) const {
        if (a == b) return 0;
        if (a == BIT_EMPTY) return 1;
        if (b == BIT_EMPTY) return -1;
        if constexpr (!SL) {
            FlatLen lcp{};
            uint64_t hops = 0ULL;
            int8_t cmp_bit = 0;
            if (detlc_lcp_topdown(a, b, st, lcp, hops, cmp_bit, false)) {
                if (cmp_bit != 0) return cmp_bit;
                FlatLen la = length(a);
                FlatLen lb = length(b);
                int lc = lb.cmp(la);
                return (lc < 0) ? -1 : ((lc > 0) ? 1 : 0);
            }
        }
        return cmp_canon_bits_binsearch(a, b, st);
    }

    __host__ __device__ __forceinline__ bool bit_is_prefix_sync(uint32_t pref, uint32_t full, L1Stats& st) const {
        if (pref == BIT_EMPTY) return true;
        FlatLen lp = length(pref), lf = length(full);
        if (lp > lf) return false;
        if (lp == lf) return bit_eq_sync(pref, full, st);
        return transport_range_sync(pref, FlatLen::zero(), full, FlatLen::zero(), lp, st);
    }

    // Count max m <= max_m such that `u^m` is a prefix of `rem` (100% iterative binary search!).
    __host__ __device__ IN4IN_NOINLINE FlatLen count_prefix_repeats_sync(
        uint32_t rem, uint32_t u, const FlatLen& max_m, L1Stats& st, FlatEraBuf& era
    ) const {
        if (max_m.is_zero() || rem == BIT_EMPTY || u == BIT_EMPTY) return FlatLen::zero();
        FlatLen ul = length(u);
        FlatLen rl = length(rem);
        FlatLen max_fit{}, dummy{};
        rl.div_rem(ul, max_fit, dummy);
        FlatLen cap = (max_m <= max_fit) ? max_m : max_fit;
        if (cap.is_zero()) return FlatLen::zero();
        if (!transport_range_sync(u, FlatLen::zero(), rem, FlatLen::zero(), ul, st)) {
            return FlatLen::zero();
        }
        if (cap.is_one()) return FlatLen::one();

        // Exponential search for upper bound hi, then binary search [lo, hi]
        FlatLen lo = FlatLen::one();
        FlatLen hi = FlatLen::from_u64(2ULL);
        while (hi < cap) {
            uint32_t rep = mk_repeat_move(retain(u), hi, st, era);
            FlatLen rlen = length(rep);
            bool ok = transport_range_sync(rep, FlatLen::zero(), rem, FlatLen::zero(), rlen, st);
            era.push_bit(rep);
            if (ok) {
                lo = hi;
                hi = hi.shl(1u);
            } else {
                break;
            }
        }
        if (hi > cap) hi = cap;
        if (hi > lo) {
            uint32_t rep_hi = mk_repeat_move(retain(u), hi, st, era);
            bool ok_hi = transport_range_sync(rep_hi, FlatLen::zero(), rem, FlatLen::zero(), length(rep_hi), st);
            era.push_bit(rep_hi);
            if (ok_hi) return hi;
        }
        while (lo.add(FlatLen::one()) < hi) {
            FlatLen mid = lo.add(hi).shr(1u);
            uint32_t rep_m = mk_repeat_move(retain(u), mid, st, era);
            bool ok_m = transport_range_sync(rep_m, FlatLen::zero(), rem, FlatLen::zero(), length(rep_m), st);
            era.push_bit(rep_m);
            if (ok_m) lo = mid;
            else hi = mid;
        }
        return lo;
    }
};

using BitSlabView = BitSlabViewT<false>;

} // namespace in4in
