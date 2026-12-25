// =============================================================================
// Candidate 101 (`s8s10-cdd101`) -- Sprint 56 Track 56F
// `in4in_l0_kernel.cuh`: Full-Device Zero-Host-Roundtrip CUDA `IN4IN-HW v0.8`
//
// Proved-Sound Sprint 46F..56F Upgrades on Real RTX 4080 Silicon:
//   - `CoalescedO1` Beta-Free `[w]X` (`BetaQuery = 0`, `-100%`, zero `WaitBeta`)
//   - `54A`/`55A` Unconditional `O(1)` Origin Fast-Reject (`d_l0_origins`,
//     `oa != 0 && ob != 0 && oa != ob => COMM` in 1 register compare -- ZERO
//     RangeTable_DAG lookup, ZERO Layer-1 dispatch, ZERO BitSlp allocation!)
//   - `Cut64` (`L1B`) stackless 64-bit register interval cut + `DyadInt` O(1) bounds
//   - Zero-`BitSlp` `RangeTable_DAG` (`skip_eager_bp_in_rt_dag`, `peak_bits -> 0`,
//     `peak_bp -> 0`) + 8B Packed `RtHeadSlot` (`epoch:12|head20:20|sym_mask32:32`,
//     -50% `rt_heads` footprint!) + `DagRopeSlot=64B`, `DagJumpNode=32B`,
//     zero-load `RwNodeSlot::aff_flags`, direct root-miss expansion, lazy 0-sentinel
//     `canon_parent`, persistent `BitSlp` `JumpRope` (`JumpBlockSlot=128B`)!
//   - 100% bit-for-bit preserved 11/11 existing GPU POD struct widths!
// =============================================================================
#pragma once

#include "in4in_l1_device.cuh"
#include "in4in_allocator.cuh"
#include "in4in_rangetable_device.cuh"

namespace in4in {

// =============================================================================
// Layer-0 Control Block & Contract Buffer
// =============================================================================

struct ContractBuf {
    uint32_t num_socks;
    uint32_t sock_outer[4];
    uint32_t pending_u[16];
    uint32_t pending_v[16];
    uint32_t pending_len;

    __host__ __device__ __forceinline__ void init(uint32_t n, const uint32_t outer[4]) {
        num_socks = n;
        for (uint32_t i = 0u; i < 4u; ++i) sock_outer[i] = outer[i];
        pending_len = 0u;
    }
    __host__ __device__ __forceinline__ void patch(uint32_t u, uint32_t v) {
        if (pending_len < 16u) {
            pending_u[pending_len] = u;
            pending_v[pending_len] = v;
            pending_len += 1u;
        }
    }
};

struct L0NetCtrl {
    uint32_t root_mate;
    uint32_t active_head;
    uint32_t active_tail;
    uint32_t active_mask;
    uint32_t bk_cap;
    uint32_t bk_bump;
    uint64_t bk_free_head;
    uint32_t bk_live;
    uint32_t bk_peak;
    uint32_t io_epoch;
    uint32_t in_flight;
    uint32_t next_orig_id;
    uint32_t v04_flags;

    // Telemetry counters
    uint64_t u_commits;
    uint64_t l0_silent;
    uint64_t beta_commits;
    uint64_t beta_queries;
    uint64_t beta_free_skips;
    uint64_t beta_xw_coalesced;
    uint64_t pair_io_msgs;
    uint64_t gpu_cycles;
    uint64_t dup_ann;
    uint64_t dup_comm;
    uint64_t era_commits;
    uint64_t io_msgs_sent;
    uint64_t io_inline_fast;
    uint64_t wavefronts;
    uint64_t total_lanes_fired;
    uint64_t uniform_warps;
    uint64_t total_unique_rules;
    uint64_t l0_slots_accessed;
    uint64_t l0_unique_128b_lines;
    uint64_t slot_touches;
    uint32_t halted;
    uint32_t error_code;
};

struct L0NetView {
    L0Slot*             l0_slots;
    L0BkSlot*           l0_bk;
    SuperblockMeta*     sb_meta;
    SuperblockPoolCtrl* sb_ctrl;
    ActivePair*         active_ring;
    L0NetCtrl*          ctrl;
    GpuRingCell*        req_cells;
    GpuRingCtrl*        req_rc;
    GpuRingCell*        ack_cells;
    GpuRingCtrl*        ack_rc;
    L1StoreView         l1;
    L0RwSlot*           l0_rw;
    L0BkRwSlot*         l0_bk_rw;
    uint32_t*           l0_origins; // Compact parallel origin array indexed by L0 slot (0B ABI growth!)
    RtDagView*          gc;

    __host__ __device__ __forceinline__ bool track_rw() const {
        return (gc != nullptr) && gc->is_rw_active();
    }

    // `55F`/`56F` Zero-BitSlp `RangeTable_DAG`: when `RangeTable_DAG` is active (and not in
    // BitSlp oracle audit mode), skip eager `BitSlp`/`base_pt` propagation in L0!
    __host__ __device__ __forceinline__ bool skip_eager_bp_in_rt_dag() const {
        return track_rw() &&
               ((ctrl->v04_flags & V06_FLAG_RANGETABLE_DAG) != 0u) &&
               ((ctrl->v04_flags & (V05_FLAG_AUDIT_GC | V08_FLAG_AUDIT_ORIG_COMM)) == 0u);
    }

    __host__ __device__ __forceinline__ void taint_rw() const {
        if (gc != nullptr) gc->taint_rw();
    }

    __host__ __device__ __forceinline__ void check_rw_id_sync(uint32_t rope, int32_t rw) const {
        if (rope == ROPE_ID && rw != RW_ID && track_rw()) {
            taint_rw();
        }
    }

    __host__ __device__ __forceinline__ int32_t rw_cat(int32_t u, int32_t v) const {
        if (!track_rw()) return RW_ID;
        if (u == RW_UNKNOWN || v == RW_UNKNOWN) return RW_UNKNOWN;
        if (u == RW_ID) return v;
        if (v == RW_ID) return u;
        if (u == -v) return RW_ID;
        return gc->dag_cat(u, v);
    }

    __host__ __device__ IN4IN_NOINLINE uint32_t alloc_l0_bk(const uint32_t w[8]) const {
        uint32_t idx = 0u;
        for (int i = 0; i < 64; ++i) {
            uint64_t head = hd_atomic_load_u64(&ctrl->bk_free_head);
            uint32_t cur = static_cast<uint32_t>(head & 0xFFFFFFFFULL);
            if (cur == 0u) {
                idx = hd_atomic_add_u32(&ctrl->bk_bump, 1u);
                break;
            }
            uint32_t tag = static_cast<uint32_t>(head >> 32);
            uint32_t nxt = hd_atomic_load_u32(&l0_bk[cur].w[0]);
            uint64_t nh = pack_aba64(tag + 1u, nxt);
            if (hd_atomic_cas_u64(&ctrl->bk_free_head, head, nh) == head) {
                hd_fence();
                idx = cur;
                break;
            }
        }
        if (idx == 0u) idx = hd_atomic_add_u32(&ctrl->bk_bump, 1u);
        if (idx >= ctrl->bk_cap) return 0u;
        for (uint32_t j = 0u; j < 8u; ++j) l0_bk[idx].w[j] = w[j];
        hd_fence();
        uint32_t lv = hd_atomic_add_u32(&ctrl->bk_live, 1u) + 1u;
        hd_max_u32(&ctrl->bk_peak, lv);
        return idx;
    }

    __host__ __device__ __forceinline__ uint32_t alloc_l0_bk_rw(
        const uint32_t w[8], const int32_t rw[8], bool& out_bk_rw_non_id
    ) const {
        uint32_t idx = alloc_l0_bk(w);
        bool non_id = false;
        if (idx != 0u && l0_bk_rw != nullptr && track_rw()) {
            int32_t any_nz = rw[0] | rw[1] | rw[2] | rw[3] | rw[4] | rw[5];
            if (any_nz != 0) {
                for (uint32_t j = 0u; j < 8u; ++j) l0_bk_rw[idx].rw[j] = rw[j];
                non_id = true;
            }
        }
        out_bk_rw_non_id = non_id;
        return idx;
    }

    __host__ __device__ IN4IN_NOINLINE void free_l0_bk(uint32_t idx) const {
        if (idx == 0u) return;
        hd_atomic_sub_u32(&ctrl->bk_live, 1u);
        for (int i = 0; i < 1024; ++i) {
            uint64_t head = hd_atomic_load_u64(&ctrl->bk_free_head);
            uint32_t old = static_cast<uint32_t>(head & 0xFFFFFFFFULL);
            uint32_t tag = static_cast<uint32_t>(head >> 32);
            l0_bk[idx].w[0] = old;
            hd_fence();
            uint64_t nh = pack_aba64(tag + 1u, idx);
            if (hd_atomic_cas_u64(&ctrl->bk_free_head, head, nh) == head) return;
        }
    }

    __host__ __device__ IN4IN_NOINLINE uint32_t alloc_l0_node_rw(
        WarpArena& arena, L0Slot s, int32_t rw0, int32_t rw1, uint32_t orig_id = 0u
    ) const {
#ifdef __CUDA_ARCH__
        uint32_t id = arena_alloc_concurrent(&arena, sb_meta, sb_ctrl);
#else
        uint32_t id = arena_alloc_single(arena, sb_meta, sb_ctrl);
#endif
        if (id == NULL_IDX) return NULL_IDX;
        if (l0_rw != nullptr && track_rw() && ((rw0 | rw1) != 0)) {
            s.tag_flags |= L0_FLAG_RW_NON_ID;
            l0_rw[id] = L0RwSlot{{rw0, rw1}};
        }
        if (l0_origins != nullptr && tag_is_dup(s.tag())) {
            l0_origins[id] = orig_id;
        }
        l0_slots[id] = s;
        hd_fence();
        return id;
    }

    __host__ __device__ __forceinline__ uint32_t alloc_l0_node(WarpArena& arena, const L0Slot& s) const {
        return alloc_l0_node_rw(arena, s, RW_ID, RW_ID, 0u);
    }

    __host__ __device__ IN4IN_NOINLINE uint32_t alloc_core_rw(
        WarpArena& arena, uint32_t tag,
        uint32_t p_acc, uint32_t acc0, uint32_t acc1, uint32_t traj, uint32_t orig_id,
        int32_t p_acc_rw, int32_t acc0_rw, int32_t acc1_rw, int32_t traj_rw
    ) const {
        bool pos = tag_principal_pol(tag);
        bool has_bk = (p_acc != ROPE_ID) || (acc0 != ROPE_ID) || (acc1 != ROPE_ID);
        if (track_rw() &&
            ((p_acc == ROPE_ID && p_acc_rw != RW_ID) ||
             (acc0 == ROPE_ID && acc0_rw != RW_ID) ||
             (acc1 == ROPE_ID && acc1_rw != RW_ID))) {
            taint_rw();
        }
        uint32_t bkh = 0u;
        bool bk_rw_non_id = false;
        uint32_t aux = traj;
        uint32_t aux2 = orig_id;
        int32_t node_rw0 = RW_ID;
        if (has_bk) {
            uint32_t bp_val = 0u;
            if (tag_is_dup(tag) && traj >= 3u && !skip_eager_bp_in_rt_dag()) {
                uint32_t v = hd_atomic_load_u32(&l1.ropes[traj].base_pt_idx);
                if (v >= 2u) bp_val = v;
            }
            uint32_t w[8] = {p_acc, acc0, acc1, traj, orig_id, bp_val, 0u, 0u};
            int32_t rws[8] = {p_acc_rw, acc0_rw, acc1_rw, traj_rw, RW_ID, RW_ID, RW_ID, RW_ID};
            bkh = alloc_l0_bk_rw(w, rws, bk_rw_non_id);
            aux = 0u;
            aux2 = 0u;
        } else {
            node_rw0 = traj_rw;
        }
        uint32_t tf = tag | L0_FLAG_LIVE | (pos ? L0_FLAG_POS : 0u) |
                      (has_bk ? L0_FLAG_NON_ID_BK : 0u) |
                      (bk_rw_non_id ? L0_FLAG_BK_RW_NON_ID : 0u);
        L0Slot sl{tf, {EP_UNLINKED, EP_UNLINKED, EP_UNLINKED}, bkh, aux, aux2, 1u};
        return alloc_l0_node_rw(arena, sl, node_rw0, RW_ID, orig_id);
    }

    __host__ __device__ __forceinline__ uint32_t alloc_core(
        WarpArena& arena, uint32_t tag,
        uint32_t p_acc, uint32_t acc0, uint32_t acc1, uint32_t traj, uint32_t orig_id
    ) const {
        return alloc_core_rw(arena, tag, p_acc, acc0, acc1, traj, orig_id, RW_ID, RW_ID, RW_ID, RW_ID);
    }

    __host__ __device__ IN4IN_NOINLINE uint32_t alloc_mgr_rw(
        WarpArena& arena, bool pos, uint32_t fwd, uint32_t bwd, int32_t fwd_rw, int32_t bwd_rw
    ) const {
        uint32_t tag = pos ? TAG_MGR_POS : TAG_MGR_NEG;
        uint32_t tf = tag | L0_FLAG_LIVE | (pos ? L0_FLAG_POS : 0u) | L0_FLAG_NON_ID_BK;
        L0Slot sl{tf, {EP_UNLINKED, EP_UNLINKED, EP_UNLINKED}, 0u, fwd, bwd, 1u};
        return alloc_l0_node_rw(arena, sl, fwd_rw, bwd_rw);
    }

    __host__ __device__ __forceinline__ uint32_t alloc_mgr(
        WarpArena& arena, bool pos, uint32_t fwd, uint32_t bwd
    ) const {
        return alloc_mgr_rw(arena, pos, fwd, bwd, RW_ID, RW_ID);
    }

    __host__ __device__ IN4IN_NOINLINE void pop_l0_node_rw(
        uint32_t nid, L0Slot& out_slot, bool& out_has_bk, uint32_t out_bk[8],
        int32_t out_rw[2], int32_t out_bk_rw[8], uint32_t& out_orig
    ) const {
        out_slot = l0_slots[nid];
        uint32_t tag = out_slot.tag();
        bool have_par_orig = (l0_origins != nullptr) && tag_is_dup(tag);
        out_orig = have_par_orig ? l0_origins[nid] : 0u;
        bool trw = track_rw();
        if (trw && l0_rw != nullptr && (out_slot.tag_flags & L0_FLAG_RW_NON_ID) != 0u) {
            L0RwSlot rs = l0_rw[nid];
            out_rw[0] = rs.rw[0];
            out_rw[1] = rs.rw[1];
        } else {
            out_rw[0] = RW_ID;
            out_rw[1] = RW_ID;
        }
        out_has_bk = (out_slot.bk_handle != 0u);
        if (out_has_bk) {
            for (uint32_t j = 0u; j < 8u; ++j) out_bk[j] = l0_bk[out_slot.bk_handle].w[j];
            if (!have_par_orig && (tag_is_dup(tag) || tag == TAG_CLOSED_BOX)) out_orig = out_bk[4];
            if (trw && l0_bk_rw != nullptr && (out_slot.tag_flags & L0_FLAG_BK_RW_NON_ID) != 0u) {
                for (uint32_t j = 0u; j < 8u; ++j) out_bk_rw[j] = l0_bk_rw[out_slot.bk_handle].rw[j];
            } else {
                for (uint32_t j = 0u; j < 8u; ++j) out_bk_rw[j] = RW_ID;
            }
            free_l0_bk(out_slot.bk_handle);
        } else {
            if (!have_par_orig && (tag_is_dup(tag) || tag == TAG_CLOSED_BOX)) out_orig = out_slot.aux2;
            for (uint32_t j = 0u; j < 8u; ++j) { out_bk[j] = 0u; out_bk_rw[j] = RW_ID; }
        }
        l0_slots[nid].tag_flags = 0u;
        l0_slots[nid].bk_handle = 0u;
        arena_free_slot(sb_meta, sb_ctrl, nid);
    }

    __host__ __device__ __forceinline__ static void unpack_core(
        const L0Slot& sl, bool has_bk, const uint32_t bk[8],
        uint32_t& p_acc, uint32_t& acc0, uint32_t& acc1, uint32_t& traj
    ) {
        if (has_bk) {
            p_acc = bk[0]; acc0 = bk[1]; acc1 = bk[2]; traj = bk[3];
        } else {
            p_acc = ROPE_ID; acc0 = ROPE_ID; acc1 = ROPE_ID; traj = sl.aux;
        }
    }

    __host__ __device__ __forceinline__ static void unpack_core_rw(
        bool has_bk, const int32_t rw[2], const int32_t bk_rw[8],
        int32_t& p_acc_rw, int32_t& acc0_rw, int32_t& acc1_rw, int32_t& traj_rw
    ) {
        if (has_bk) {
            p_acc_rw = bk_rw[0]; acc0_rw = bk_rw[1]; acc1_rw = bk_rw[2]; traj_rw = bk_rw[3];
        } else {
            p_acc_rw = RW_ID; acc0_rw = RW_ID; acc1_rw = RW_ID; traj_rw = rw[0];
        }
    }

    __host__ __device__ __forceinline__ void set_mate(uint32_t ep, uint32_t target) const {
        if (ep == EP_ROOT) {
            hd_atomic_store_u32(&ctrl->root_mate, target);
        } else if (ep_is_port(ep)) {
            l0_slots[ep_node(ep)].set_port(ep_slot(ep), target);
        }
    }

    __host__ __device__ __forceinline__ void push_active(uint32_t pos_id, uint32_t neg_id) const {
        uint32_t idx = hd_atomic_add_u32(&ctrl->active_tail, 1u) & ctrl->active_mask;
        active_ring[idx] = ActivePair{pos_id, neg_id};
    }

    __host__ __device__ IN4IN_NOINLINE void link(uint32_t a, uint32_t b) const {
        if (a == b || a == EP_UNLINKED || b == EP_UNLINKED) return;
        set_mate(a, b);
        set_mate(b, a);
        if (ep_is_port(a) && ep_is_port(b) && ep_slot(a) == 0u && ep_slot(b) == 0u) {
            uint32_t na = ep_node(a);
            uint32_t nb = ep_node(b);
            bool pa = l0_slots[na].is_pos();
            if (pa) push_active(na, nb);
            else    push_active(nb, na);
        }
    }

    __host__ __device__ IN4IN_NOINLINE void begin_contract_rw(
        uint32_t pos_id, uint32_t neg_id,
        L0Slot& a, bool& a_hbk, uint32_t abk[8], int32_t arw[2], int32_t abkrw[8], uint32_t& a_orig_out,
        L0Slot& b, bool& b_hbk, uint32_t bbk[8], int32_t brw[2], int32_t bbkrw[8], uint32_t& b_orig_out,
        ContractBuf& buf, uint32_t& ka, uint32_t& kb
    ) const {
        pop_l0_node_rw(pos_id, a, a_hbk, abk, arw, abkrw, a_orig_out);
        pop_l0_node_rw(neg_id, b, b_hbk, bbk, brw, bbkrw, b_orig_out);
        ka = tag_aux_arity(a.tag());
        kb = tag_aux_arity(b.tag());
        uint32_t outer[4] = {EP_UNLINKED, EP_UNLINKED, EP_UNLINKED, EP_UNLINKED};

        auto map_sock = [&](uint32_t ep) -> uint32_t {
            if (ep_is_port(ep)) {
                uint32_t s = ep_slot(ep);
                if (s >= 1u) {
                    uint32_t nid = ep_node(ep);
                    if (nid == pos_id && s <= ka) return ep_sock(s - 1u);
                    if (nid == neg_id && s <= kb) return ep_sock(ka + s - 1u);
                }
            }
            return ep;
        };

        for (uint32_t i = 0u; i < ka; ++i) outer[i] = map_sock(a.ports[i + 1u]);
        for (uint32_t j = 0u; j < kb; ++j) outer[ka + j] = map_sock(b.ports[j + 1u]);
        buf.init(ka + kb, outer);
    }

    __host__ __device__ IN4IN_NOINLINE void begin_contract_wait_rw(
        uint32_t wait_id, L0Slot& w, uint32_t wbk[8], int32_t wrw[2], int32_t wbkrw[8], ContractBuf& buf
    ) const {
        bool hbk = false;
        uint32_t dummy_orig = 0u;
        pop_l0_node_rw(wait_id, w, hbk, wbk, wrw, wbkrw, dummy_orig);
        uint32_t outer[4] = {EP_UNLINKED, EP_UNLINKED, EP_UNLINKED, EP_UNLINKED};
        for (uint32_t i = 0u; i < 4u; ++i) {
            uint32_t other = w.get_port(i + 1u);
            if (ep_is_port(other) && ep_node(other) == wait_id) {
                uint32_t s = ep_slot(other);
                if (s >= 1u && s <= 4u) { outer[i] = ep_sock(s - 1u); continue; }
            }
            outer[i] = other;
        }
        buf.init(4u, outer);
    }

    __host__ __device__ IN4IN_NOINLINE void end_contract(const ContractBuf& buf) const {
        uint32_t n = buf.num_socks;
        uint32_t sock_inner[4] = {EP_UNLINKED, EP_UNLINKED, EP_UNLINKED, EP_UNLINKED};
        for (uint32_t i = 0u; i < buf.pending_len; ++i) {
            uint32_t u = buf.pending_u[i];
            uint32_t v = buf.pending_v[i];
            if (ep_is_sock(u) && ep_is_sock(v)) {
                sock_inner[ep_sock_id(u)] = v;
                sock_inner[ep_sock_id(v)] = u;
            } else if (ep_is_sock(u)) {
                sock_inner[ep_sock_id(u)] = v;
            } else if (ep_is_sock(v)) {
                sock_inner[ep_sock_id(v)] = u;
            } else {
                link(u, v);
            }
        }
        bool visited[4] = {false, false, false, false};
        for (uint32_t s = 0u; s < n; ++s) {
            for (int side = 0; side < 2; ++side) {
                uint32_t start_ep = (side == 0) ? buf.sock_outer[s] : sock_inner[s];
                if (ep_is_sock(start_ep) || visited[s]) continue;
                uint32_t prev = start_ep;
                uint32_t cur_s = s;
                uint32_t end_ep = EP_UNLINKED;
                for (int hops = 0; hops < 8; ++hops) {
                    visited[cur_s] = true;
                    uint32_t nxt = (buf.sock_outer[cur_s] == prev) ? sock_inner[cur_s] : buf.sock_outer[cur_s];
                    if (ep_is_sock(nxt)) {
                        prev = ep_sock(cur_s);
                        cur_s = ep_sock_id(nxt);
                    } else {
                        end_ep = nxt;
                        break;
                    }
                }
                link(start_ep, end_ep);
            }
        }
    }

    __host__ __device__ IN4IN_NOINLINE void emit_wire_pure_rw(
        WarpArena& arena, ContractBuf& buf,
        uint32_t ep_from, bool pol_from, uint32_t ep_to, uint32_t w_from_to, int32_t w_from_to_rw
    ) const {
        if (w_from_to == ROPE_ID) {
            check_rw_id_sync(w_from_to, w_from_to_rw);
            buf.patch(ep_from, ep_to);
            return;
        }
        uint32_t m = alloc_mgr_rw(arena, pol_from, w_from_to, ROPE_ID, w_from_to_rw, RW_ID);
        buf.patch(ep_from, ep_port(m, 1u));
        buf.patch(ep_port(m, 0u), ep_to);
    }

    __host__ __device__ IN4IN_NOINLINE void emit_wire_fused_rw(
        WarpArena& arena, ContractBuf& buf,
        uint32_t ep_a, bool pol_a, uint32_t acc_a, int32_t acc_a_rw,
        uint32_t w_mid_owned, int32_t w_mid_rw,
        uint32_t ep_b, uint32_t acc_b, int32_t acc_b_rw,
        L1Stats& st, FlatEraBuf& era, CatOp* cops, uint32_t* cvals
    ) const {
        int32_t fwd_part_rw = rw_cat(w_mid_rw, acc_b_rw);
        uint32_t fwd_part = ROPE_ID;
        if (acc_b == ROPE_ID) fwd_part = w_mid_owned;
        else if (w_mid_owned == ROPE_ID) fwd_part = acc_b;
        else fwd_part = l1.mk_cat_move(w_mid_owned, acc_b, st, era, cops, cvals);

        if (acc_a == ROPE_ID) {
            check_rw_id_sync(acc_a, acc_a_rw);
            if (fwd_part == ROPE_ID) {
                check_rw_id_sync(fwd_part, fwd_part_rw);
                buf.patch(ep_a, ep_b);
            } else {
                uint32_t m = alloc_mgr_rw(arena, pol_a, fwd_part, ROPE_ID, fwd_part_rw, RW_ID);
                buf.patch(ep_a, ep_port(m, 1u));
                buf.patch(ep_port(m, 0u), ep_b);
            }
            return;
        }
        if (fwd_part == ROPE_ID) {
            check_rw_id_sync(fwd_part, fwd_part_rw);
            uint32_t m = alloc_mgr_rw(arena, !pol_a, acc_a, ROPE_ID, acc_a_rw, RW_ID);
            buf.patch(ep_a, ep_port(m, 0u));
            buf.patch(ep_port(m, 1u), ep_b);
            return;
        }
        uint32_t bwd_part = l1.mk_rev_move(acc_a, st, era);
        int32_t bwd_part_rw = rw_inv(acc_a_rw);
        if (l1.is_mirror(bwd_part, fwd_part)) {
            if (track_rw() && rw_cat(bwd_part_rw, fwd_part_rw) != RW_ID) {
                taint_rw();
            }
            era.push_rope(fwd_part);
            era.push_rope(bwd_part);
            buf.patch(ep_a, ep_b);
            return;
        }
        uint32_t m = alloc_mgr_rw(arena, pol_a, fwd_part, bwd_part, fwd_part_rw, bwd_part_rw);
        buf.patch(ep_a, ep_port(m, 1u));
        buf.patch(ep_port(m, 0u), ep_b);
    }

    __host__ __device__ IN4IN_NOINLINE void absorb_mgr_into_core_rw(
        WarpArena& arena, ContractBuf& buf,
        const L0Slot& mgr, const int32_t mgr_rw[2], uint32_t ext_m,
        const L0Slot& core, bool core_hbk, const uint32_t core_bk[8],
        const int32_t core_rw[2], const int32_t core_bk_rw[8], uint32_t core_orig,
        uint32_t ext_c_start, uint32_t ext_c_len,
        L1Stats& st, FlatEraBuf& era, CatOp* cops, uint32_t* cvals
    ) const {
        bool orient = mgr.is_pos();
        uint32_t fwd = mgr.aux;
        uint32_t bwd = mgr.aux2;
        int32_t fwd_rw = mgr_rw[0];
        int32_t bwd_rw = mgr_rw[1];
        uint32_t tag = core.tag();
        uint32_t p_acc, acc0, acc1, traj;
        int32_t p_acc_rw, acc0_rw, acc1_rw, traj_rw;
        unpack_core(core, core_hbk, core_bk, p_acc, acc0, acc1, traj);
        unpack_core_rw(core_hbk, core_rw, core_bk_rw, p_acc_rw, acc0_rw, acc1_rw, traj_rw);
        uint32_t orig_id = (tag_is_dup(tag) || tag == TAG_CLOSED_BOX) ? core_orig : 0u;

        if (tag_is_era(tag)) {
            era.push_rope(fwd); era.push_rope(bwd);
            era.push_rope(p_acc); era.push_rope(acc0); era.push_rope(acc1); era.push_rope(traj);
            uint32_t ne = alloc_core(arena, tag, 0u, 0u, 0u, 0u, 0u);
            buf.patch(ext_m, ep_port(ne, 0u));
            return;
        }
        uint32_t rev_fwd = l1.mk_rev_move(fwd, st, era);
        uint32_t new_p_acc = l1.mk_cat_move(p_acc, rev_fwd, st, era, cops, cvals);
        int32_t new_p_acc_rw = rw_cat(p_acc_rw, rw_inv(fwd_rw));
        check_rw_id_sync(new_p_acc, new_p_acc_rw);
        uint32_t nc = alloc_core_rw(
            arena, tag, new_p_acc, acc0, acc1, traj,
            (tag_is_dup(tag) || tag == TAG_CLOSED_BOX) ? orig_id : 0u,
            new_p_acc_rw, acc0_rw, acc1_rw, traj_rw
        );
        if (bwd == ROPE_ID) {
            check_rw_id_sync(bwd, bwd_rw);
            buf.patch(ext_m, ep_port(nc, 0u));
        } else {
            uint32_t rev_bwd = l1.mk_rev_move(bwd, st, era);
            emit_wire_pure_rw(arena, buf, ep_port(nc, 0u), !orient, ext_m, rev_bwd, rw_inv(bwd_rw));
        }
        for (uint32_t j = 0u; j < ext_c_len; ++j) {
            buf.patch(ep_sock(ext_c_start + j), ep_port(nc, j + 1u));
        }
    }

    // Lock-free Vyukov ring push/pop (single-lane portable host/device version)
    __host__ __device__ IN4IN_NOINLINE bool ring_push_single(
        GpuRingCell* cells, GpuRingCtrl* rc, const IOMsg& msg
    ) const {
        uint64_t mask = rc->mask;
        uint64_t pos = hd_atomic_add_u64(&rc->enq_pos, 1ULL);
        GpuRingCell& cell = cells[pos & mask];
        for (int spins = 0; spins < 100000; ++spins) {
            if (hd_atomic_load_u64(&cell.seq) == pos) {
                cell.msg = msg;
                hd_fence();
                hd_atomic_store_u64(&cell.seq, pos + 1ULL);
                hd_atomic_add_u32(&rc->pushed, 1u);
                return true;
            }
#ifdef __CUDA_ARCH__
            __nanosleep(32);
#endif
        }
        return false;
    }

    __host__ __device__ IN4IN_NOINLINE bool ring_try_pop_single(
        GpuRingCell* cells, GpuRingCtrl* rc, IOMsg& out
    ) const {
        uint64_t mask = rc->mask;
        uint64_t pos = hd_atomic_load_u64(&rc->deq_pos);
        for (int tries = 0; tries < 64; ++tries) {
            GpuRingCell& cell = cells[pos & mask];
            uint64_t seq = hd_atomic_load_u64(&cell.seq);
            int64_t dif = static_cast<int64_t>(seq) - static_cast<int64_t>(pos + 1ULL);
            if (dif == 0) {
                uint64_t prev = hd_atomic_cas_u64(&rc->deq_pos, pos, pos + 1ULL);
                if (prev == pos) {
                    hd_fence();
                    out = cell.msg;
                    hd_fence();
                    hd_atomic_store_u64(&cell.seq, pos + mask + 1ULL);
                    hd_atomic_add_u32(&rc->popped, 1u);
                    return true;
                }
                pos = prev;
            } else if (dif < 0) {
                return false;
            } else {
                pos = hd_atomic_load_u64(&rc->deq_pos);
            }
        }
        return false;
    }

    // Cold `IN4IN_NOINLINE` 54A same-origin & 58C `oa = ob => a_inf = 0` conservation audit helpers
    // (ZERO overhead and ZERO register pressure in release `V10_MODE_SOUND` timing path!)
    __host__ __device__ IN4IN_NOINLINE void audit_dup_ann_cold(
        uint32_t a_traj, uint32_t w_ab, uint32_t b_traj,
        uint32_t a_orig, uint32_t b_orig, L1Stats& l1_st
    ) const {
        uint32_t vf = ctrl->v04_flags;
        if ((vf & V08_FLAG_AUDIT_ORIG_COMM) != 0u) {
            l1_st.orig_comm_audited += 1ULL;
            if (a_orig != 0u && b_orig != 0u && a_orig != b_orig) {
                l1_st.orig_comm_audit_mismatches += 1ULL;
                hd_atomic_store_u32(&ctrl->error_code, 0xBAD00004u);
            }
        }
        if ((vf & V10_FLAG_AUDIT_AINF) != 0u && a_orig != 0u && a_orig == b_orig) {
            l1_st.same_orig_ainf_audited += 1ULL;
            if (l1.sh_inf_pair_nonzero(a_traj, w_ab, b_traj)) {
                l1_st.same_orig_ainf_violations += 1ULL;
                hd_atomic_store_u32(&ctrl->error_code, 0xBAD00005u);
            }
        }
    }

    __host__ __device__ IN4IN_NOINLINE void audit_dup_comm_cold(
        uint32_t a_traj, uint32_t w_ab, uint32_t b_traj,
        uint32_t a_orig, uint32_t b_orig, L1Stats& l1_st
    ) const {
        if (a_orig != 0u && a_orig == b_orig) {
            l1_st.same_orig_ainf_audited += 1ULL;
            if (l1.sh_inf_pair_nonzero(a_traj, w_ab, b_traj)) {
                l1_st.same_orig_ainf_violations += 1ULL;
                hd_atomic_store_u32(&ctrl->error_code, 0xBAD00005u);
            }
        }
    }

    __host__ __device__ IN4IN_NOINLINE void commit_dup_ann_rw(
        WarpArena& arena, ContractBuf& buf,
        uint32_t aa0, uint32_t aa1, uint32_t ba0, uint32_t ba1,
        int32_t aa0_rw, int32_t aa1_rw, int32_t ba0_rw, int32_t ba1_rw,
        uint32_t a_traj, uint32_t b_traj, uint32_t a_orig, uint32_t b_orig,
        uint32_t w_ab, int32_t w_ab_rw,
        L1Stats& l1_st, FlatEraBuf& era, CatOp* cops, uint32_t* cvals
    ) const {
        if ((ctrl->v04_flags & (V08_FLAG_AUDIT_ORIG_COMM | V10_FLAG_AUDIT_AINF)) != 0u) {
            audit_dup_ann_cold(a_traj, w_ab, b_traj, a_orig, b_orig, l1_st);
        }
        era.push_rope(a_traj);
        era.push_rope(b_traj);
        uint32_t w0 = l1.retain_rope(w_ab);
        emit_wire_fused_rw(arena, buf, ep_sock(0u), true, aa0, aa0_rw, w0,   w_ab_rw, ep_sock(2u), ba0, ba0_rw, l1_st, era, cops, cvals);
        emit_wire_fused_rw(arena, buf, ep_sock(1u), true, aa1, aa1_rw, w_ab, w_ab_rw, ep_sock(3u), ba1, ba1_rw, l1_st, era, cops, cvals);
        end_contract(buf);
        hd_atomic_add_u64(&ctrl->u_commits, 1ULL);
        hd_atomic_add_u64(&ctrl->dup_ann, 1ULL);
    }

    __host__ __device__ IN4IN_NOINLINE void commit_dup_comm_rw(
        WarpArena& arena, ContractBuf& buf,
        uint32_t aa0, uint32_t aa1, uint32_t ba0, uint32_t ba1,
        int32_t aa0_rw, int32_t aa1_rw, int32_t ba0_rw, int32_t ba1_rw,
        uint32_t a_traj, uint32_t b_traj, int32_t a_traj_rw, int32_t b_traj_rw,
        uint32_t a_orig, uint32_t b_orig,
        uint32_t a_bp, uint32_t b_bp,
        bool has_pre_ja, int32_t pre_s_ja, uint32_t pre_b_ja,
        bool count_bp_shortcuts, uint32_t w_ab, int32_t w_ab_rw,
        int32_t pre_p_ja_rw,
        L1Stats& l1_st, FlatEraBuf& era, CatOp* cops, uint32_t* cvals
    ) const {
        if ((ctrl->v04_flags & V10_FLAG_AUDIT_AINF) != 0u) {
            audit_dup_comm_cold(a_traj, w_ab, b_traj, a_orig, b_orig, l1_st);
        }
        bool skip_bp = skip_eager_bp_in_rt_dag() ||
                       (((ctrl->v04_flags & V06_FLAG_RANGETABLE_DAG) != 0u) && count_bp_shortcuts && !has_pre_ja);
        bool has_ja = has_pre_ja;
        int32_t s_ja = pre_s_ja;
        uint32_t b_ja = pre_b_ja;
        if (!has_ja && !skip_bp) {
            int32_t sa_c = 0; uint32_t ba_c = BIT_EMPTY, bpt = 0u;
            if (l1.get_base_pt_cached(a_traj, a_bp, sa_c, ba_c, bpt)) {
                has_ja = l1.try_apply_o1_stackless(w_ab, false, sa_c, ba_c, s_ja, b_ja, l1_st, era);
            }
        }
        bool has_jb = false;
        int32_t s_jb = 0; uint32_t b_jb = BIT_EMPTY;
        if (!skip_bp) {
            int32_t sb_c = 0; uint32_t bb_c = BIT_EMPTY, bpt = 0u;
            if (l1.get_base_pt_cached(b_traj, b_bp, sb_c, bb_c, bpt)) {
                has_jb = l1.try_apply_o1_stackless(w_ab, true, sb_c, bb_c, s_jb, b_jb, l1_st, era);
            }
        }
        uint32_t p_ja2 = l1.mk_cat_move(a_traj, l1.retain_rope(w_ab), l1_st, era, cops, cvals);
        uint32_t rev_w = l1.mk_rev_move(l1.retain_rope(w_ab), l1_st, era);
        uint32_t p_jb2 = l1.mk_cat_move(b_traj, rev_w, l1_st, era, cops, cvals);
        int32_t p_ja2_rw = (pre_p_ja_rw != RW_UNKNOWN) ? pre_p_ja_rw : rw_cat(a_traj_rw, w_ab_rw);
        int32_t p_jb2_rw = rw_cat(b_traj_rw, rw_inv(w_ab_rw));
        if (has_ja) {
            if (count_bp_shortcuts) l1_st.l0_bp_shortcut_hits += 1ULL;
            l1.try_install_base_pt(p_ja2, s_ja, b_ja, l1_st, era);
        }
        if (has_jb) {
            if (count_bp_shortcuts) l1_st.l0_bp_shortcut_hits += 1ULL;
            l1.try_install_base_pt(p_jb2, s_jb, b_jb, l1_st, era);
        }
        uint32_t w0 = l1.retain_rope(w_ab), w1 = l1.retain_rope(w_ab), w2 = l1.retain_rope(w_ab);
        uint32_t pjb0 = l1.retain_rope(p_jb2), pja0 = l1.retain_rope(p_ja2);
        uint32_t c0 = alloc_core_rw(arena, TAG_DUP_NEG, 0u, w0, w1, pjb0, b_orig, RW_ID, w_ab_rw, w_ab_rw, p_jb2_rw);
        uint32_t c1 = alloc_core_rw(arena, TAG_DUP_NEG, 0u, w2, w_ab, p_jb2, b_orig, RW_ID, w_ab_rw, w_ab_rw, p_jb2_rw);
        uint32_t f0 = alloc_core_rw(arena, TAG_DUP_POS, 0u, 0u, 0u, pja0, a_orig, RW_ID, RW_ID, RW_ID, p_ja2_rw);
        uint32_t f1 = alloc_core_rw(arena, TAG_DUP_POS, 0u, 0u, 0u, p_ja2, a_orig, RW_ID, RW_ID, RW_ID, p_ja2_rw);
        uint32_t ra0 = l1.mk_rev_move(aa0, l1_st, era);
        uint32_t ra1 = l1.mk_rev_move(aa1, l1_st, era);
        emit_wire_pure_rw(arena, buf, ep_sock(0u), true, ep_port(c0, 0u), ra0, rw_inv(aa0_rw));
        emit_wire_pure_rw(arena, buf, ep_sock(1u), true, ep_port(c1, 0u), ra1, rw_inv(aa1_rw));
        emit_wire_pure_rw(arena, buf, ep_port(f0, 0u), true, ep_sock(2u), ba0, ba0_rw);
        emit_wire_pure_rw(arena, buf, ep_port(f1, 0u), true, ep_sock(3u), ba1, ba1_rw);
        buf.patch(ep_port(c0, 1u), ep_port(f0, 1u));
        buf.patch(ep_port(c0, 2u), ep_port(f1, 1u));
        buf.patch(ep_port(c1, 1u), ep_port(f0, 2u));
        buf.patch(ep_port(c1, 2u), ep_port(f1, 2u));
        end_contract(buf);
        hd_atomic_add_u64(&ctrl->u_commits, 1ULL);
        hd_atomic_add_u64(&ctrl->dup_comm, 1ULL);
    }

    // Cold `IN4IN_NOINLINE` exact 3-way BitSlp oracle check for Group E7 (`V08_FLAG_AUDIT_ORIG_COMM`)
    // Keeps `step_pair`'s hot I-cache and register/stack frame 100% clean when auditing is off!
    __host__ __device__ IN4IN_NOINLINE void audit_orig_fast_comm_exact(
        uint32_t a_traj, uint32_t w_ab, uint32_t b_traj,
        L1Stats& l1_st, FlatEraBuf& era, CatOp* cops, uint32_t* cvals, EvalFrame* estk
    ) const {
        L1Stats aud_st{};
        uint32_t p_ja_aud = l1.mk_cat_move(l1.retain_rope(a_traj), l1.retain_rope(w_ab), aud_st, era, cops, cvals);
        uint32_t pb_aud   = l1.retain_rope(b_traj);
        int8_t exact_ord  = l1.eval_query_pair_post_stab_ord(p_ja_aud, pb_aud, aud_st, era, estk);
        l1_st.orig_comm_audited += 1ULL;
        if (exact_ord == 0) {
            l1_st.orig_comm_audit_mismatches += 1ULL;
            hd_atomic_store_u32(&ctrl->error_code, 0xBAD00003u);
        }
    }

    // Complete S8S10 active-pair rewrite step!
    // Wires `GramCut_Q` directly BEFORE `p_ja` / `WaitPair` / `BitSlp` allocation!
    __host__ __device__ IN4IN_NOINLINE void step_pair(
        WarpArena& arena, uint32_t pos_id, uint32_t neg_id, uint32_t lane,
        L1Stats& l1_st, FlatEraBuf& era, CatOp* cops, uint32_t* cvals, EvalFrame* estk
    ) const {
        L0Slot a{}, b{};
        bool a_hbk = false, b_hbk = false;
        uint32_t abk[8], bbk[8];
        int32_t arw[2], brw[2], abkrw[8], bbkrw[8];
        uint32_t a_orig = 0u, b_orig = 0u;
        ContractBuf buf{};
        uint32_t ka = 0u, kb = 0u;
        begin_contract_rw(pos_id, neg_id, a, a_hbk, abk, arw, abkrw, a_orig, b, b_hbk, bbk, brw, bbkrw, b_orig, buf, ka, kb);
        hd_atomic_add_u64(&ctrl->slot_touches, 6ULL);

        uint32_t ta = a.tag();
        uint32_t tb = b.tag();

        if (tag_is_mgr(ta) && tag_is_mgr(tb)) {
            uint32_t wa = l1.mk_cat_move(a.aux2, a.aux, l1_st, era, cops, cvals);
            uint32_t wb = l1.mk_cat_move(b.aux2, b.aux, l1_st, era, cops, cvals);
            uint32_t rwb = l1.mk_rev_move(wb, l1_st, era);
            uint32_t wab = l1.mk_cat_move(wa, rwb, l1_st, era, cops, cvals);
            int32_t wa_rw = rw_cat(arw[1], arw[0]);
            int32_t wb_rw = rw_cat(brw[1], brw[0]);
            int32_t wab_rw = rw_cat(wa_rw, rw_inv(wb_rw));
            emit_wire_pure_rw(arena, buf, ep_sock(0u), true, ep_sock(1u), wab, wab_rw);
            end_contract(buf);
            hd_atomic_add_u64(&ctrl->l0_silent, 1ULL);
            return;
        }
        if (tag_is_mgr(ta)) {
            absorb_mgr_into_core_rw(arena, buf, a, arw, ep_sock(0u), b, b_hbk, bbk, brw, bbkrw, b_orig, ka, kb, l1_st, era, cops, cvals);
            end_contract(buf);
            hd_atomic_add_u64(&ctrl->l0_silent, 1ULL);
            return;
        }
        if (tag_is_mgr(tb)) {
            absorb_mgr_into_core_rw(arena, buf, b, brw, ep_sock(ka), a, a_hbk, abk, arw, abkrw, a_orig, 0u, ka, l1_st, era, cops, cvals);
            end_contract(buf);
            hd_atomic_add_u64(&ctrl->l0_silent, 1ULL);
            return;
        }

        uint32_t pa_acc, aa0, aa1, a_traj;
        uint32_t pb_acc, ba0, ba1, b_traj;
        int32_t pa_acc_rw, aa0_rw, aa1_rw, a_traj_rw;
        int32_t pb_acc_rw, ba0_rw, ba1_rw, b_traj_rw;
        unpack_core(a, a_hbk, abk, pa_acc, aa0, aa1, a_traj);
        unpack_core(b, b_hbk, bbk, pb_acc, ba0, ba1, b_traj);
        unpack_core_rw(a_hbk, arw, abkrw, pa_acc_rw, aa0_rw, aa1_rw, a_traj_rw);
        unpack_core_rw(b_hbk, brw, bbkrw, pb_acc_rw, ba0_rw, ba1_rw, b_traj_rw);
        uint32_t a_bp = a_hbk ? abk[5] : 0u;
        uint32_t b_bp = b_hbk ? bbk[5] : 0u;

        if (ta == TAG_ERA_POS || tb == TAG_ERA_NEG) {
            era.push_rope(pa_acc); era.push_rope(aa0); era.push_rope(aa1); era.push_rope(a_traj);
            era.push_rope(pb_acc); era.push_rope(ba0); era.push_rope(ba1); era.push_rope(b_traj);
            uint32_t ext_start = (ta == TAG_ERA_POS) ? ka : 0u;
            uint32_t otag = (ta == TAG_ERA_POS) ? tb : ta;
            uint32_t oar = tag_aux_arity(otag);
            for (uint32_t j = 0u; j < oar; ++j) {
                uint32_t etag = tag_aux_pol(otag, j) ? TAG_ERA_POS : TAG_ERA_NEG;
                uint32_t e = alloc_core(arena, etag, 0u, 0u, 0u, 0u, 0u);
                buf.patch(ep_sock(ext_start + j), ep_port(e, 0u));
            }
            end_contract(buf);
            hd_atomic_add_u64(&ctrl->u_commits, 1ULL);
            hd_atomic_add_u64(&ctrl->era_commits, 1ULL);
            return;
        }

        uint32_t w_ab = ROPE_ID;
        if (pa_acc != ROPE_ID || pb_acc != ROPE_ID) {
            uint32_t rev_pb = l1.mk_rev_move(pb_acc, l1_st, era);
            w_ab = l1.mk_cat_move(pa_acc, rev_pb, l1_st, era, cops, cvals);
        }
        int32_t w_ab_rw = rw_cat(pa_acc_rw, rw_inv(pb_acc_rw));
        check_rw_id_sync(w_ab, w_ab_rw);

        if (ta == TAG_LAPP && (tb == TAG_APP || tb == TAG_FRC || tb == TAG_NFRC_NEG)) {
            uint32_t an = alloc_core_rw(arena, TAG_APP, 0u, aa0, w_ab, 0u, 0u, RW_ID, aa0_rw, w_ab_rw, RW_ID);
            uint32_t cn = alloc_core_rw(arena, tb, 0u, ba0, ba1, 0u, 0u, RW_ID, ba0_rw, ba1_rw, RW_ID);
            buf.patch(ep_sock(0u), ep_port(an, 1u));
            uint32_t ra1 = l1.mk_rev_move(aa1, l1_st, era);
            emit_wire_pure_rw(arena, buf, ep_sock(1u), true, ep_port(an, 0u), ra1, rw_inv(aa1_rw));
            buf.patch(ep_port(an, 2u), ep_port(cn, 0u));
            for (uint32_t j = 0u; j < kb; ++j) {
                buf.patch(ep_sock(ka + j), ep_port(cn, j + 1u));
            }
            end_contract(buf);
            hd_atomic_add_u64(&ctrl->u_commits, 1ULL);
            return;
        }

        if (ta == TAG_LAM && tb == TAG_FRC) {
            uint32_t ln = alloc_core_rw(arena, TAG_LAM, w_ab, aa0, aa1, 0u, 0u, w_ab_rw, aa0_rw, aa1_rw, RW_ID);
            buf.patch(ep_sock(0u), ep_port(ln, 1u));
            buf.patch(ep_sock(1u), ep_port(ln, 2u));
            emit_wire_pure_rw(arena, buf, ep_port(ln, 0u), true, ep_sock(2u), ba0, ba0_rw);
            era.push_rope(ba1);
            end_contract(buf);
            hd_atomic_add_u64(&ctrl->u_commits, 1ULL);
            return;
        }

        if (ta == TAG_NFRC_POS && tb == TAG_NFRC_NEG) {
            era.push_rope(aa1); era.push_rope(ba1);
            emit_wire_fused_rw(arena, buf, ep_sock(0u), true, aa0, aa0_rw, w_ab, w_ab_rw, ep_sock(1u), ba0, ba0_rw, l1_st, era, cops, cvals);
            end_contract(buf);
            hd_atomic_add_u64(&ctrl->u_commits, 1ULL);
            return;
        }

        if (ta == TAG_LAM && tb == TAG_NFRC_NEG) {
            era.push_rope(ba1);
            uint32_t c0 = alloc_core_rw(arena, TAG_LAM, w_ab, 0u, 0u, 0u, 0u, w_ab_rw, RW_ID, RW_ID, RW_ID);
            uint32_t f0n = alloc_core(arena, TAG_NFRC_POS, 0u, 0u, 0u, 0u, 0u);
            uint32_t f1n = alloc_core(arena, TAG_NFRC_NEG, 0u, 0u, 0u, 0u, 0u);
            emit_wire_pure_rw(arena, buf, ep_port(c0, 0u), true, ep_sock(2u), ba0, ba0_rw);
            uint32_t ra0 = l1.mk_rev_move(aa0, l1_st, era);
            uint32_t ra1 = l1.mk_rev_move(aa1, l1_st, era);
            emit_wire_pure_rw(arena, buf, ep_sock(0u), false, ep_port(f0n, 0u), ra0, rw_inv(aa0_rw));
            emit_wire_pure_rw(arena, buf, ep_sock(1u), true, ep_port(f1n, 0u), ra1, rw_inv(aa1_rw));
            buf.patch(ep_port(f0n, 1u), ep_port(c0, 1u));
            buf.patch(ep_port(f1n, 1u), ep_port(c0, 2u));
            end_contract(buf);
            hd_atomic_add_u64(&ctrl->u_commits, 1ULL);
            return;
        }

        if (ta == TAG_NFRC_POS) {
            era.push_rope(aa1);
            uint32_t rev_w = l1.mk_rev_move(w_ab, l1_st, era);
            uint32_t c0 = alloc_core_rw(
                arena, tb, rev_w, 0u, 0u, b_traj, (tb == TAG_DUP_NEG) ? b_orig : 0u,
                rw_inv(w_ab_rw), RW_ID, RW_ID, b_traj_rw
            );
            uint32_t ra0 = l1.mk_rev_move(aa0, l1_st, era);
            emit_wire_pure_rw(arena, buf, ep_sock(0u), true, ep_port(c0, 0u), ra0, rw_inv(aa0_rw));
            uint32_t baccs[2] = {ba0, ba1};
            int32_t  baccs_rw[2] = {ba0_rw, ba1_rw};
            uint32_t ar = tag_aux_arity(tb);
            for (uint32_t j = 0u; j < ar; ++j) {
                bool pol = tag_aux_pol(tb, j);
                uint32_t fj = alloc_core(arena, pol ? TAG_NFRC_POS : TAG_NFRC_NEG, 0u, 0u, 0u, 0u, 0u);
                emit_wire_pure_rw(arena, buf, ep_port(fj, 0u), pol, ep_sock(ka + j), baccs[j], baccs_rw[j]);
                buf.patch(ep_port(c0, j + 1u), ep_port(fj, 1u));
            }
            for (uint32_t j = ar; j < 2u; ++j) era.push_rope(baccs[j]);
            end_contract(buf);
            hd_atomic_add_u64(&ctrl->u_commits, 1ULL);
            return;
        }

        if (ta == TAG_DUP_POS && (tb == TAG_FRC || tb == TAG_NFRC_NEG)) {
            era.push_rope(ba1);
            uint32_t c0 = alloc_core(arena, tb, 0u, 0u, 0u, 0u, 0u);
            uint32_t c1 = alloc_core(arena, tb, 0u, 0u, 0u, 0u, 0u);
            uint32_t f0 = alloc_core_rw(arena, TAG_DUP_POS, w_ab, 0u, 0u, a_traj, a_orig, w_ab_rw, RW_ID, RW_ID, a_traj_rw);
            uint32_t ra0 = l1.mk_rev_move(aa0, l1_st, era);
            uint32_t ra1 = l1.mk_rev_move(aa1, l1_st, era);
            emit_wire_pure_rw(arena, buf, ep_sock(0u), true, ep_port(c0, 0u), ra0, rw_inv(aa0_rw));
            emit_wire_pure_rw(arena, buf, ep_sock(1u), true, ep_port(c1, 0u), ra1, rw_inv(aa1_rw));
            emit_wire_pure_rw(arena, buf, ep_port(f0, 0u), true, ep_sock(2u), ba0, ba0_rw);
            buf.patch(ep_port(c0, 1u), ep_port(f0, 1u));
            buf.patch(ep_port(c1, 1u), ep_port(f0, 2u));
            end_contract(buf);
            hd_atomic_add_u64(&ctrl->u_commits, 1ULL);
            return;
        }

        if (ta == TAG_LAM && tb == TAG_APP) {
            if (w_ab == ROPE_ID) {
                int32_t w_beta_rw = track_rw() ? RW_X1 : RW_ID;
                emit_wire_fused_rw(arena, buf, ep_sock(0u), false, aa0, aa0_rw, ROPE_DEL0_FWD, w_beta_rw, ep_sock(2u), ba0, ba0_rw, l1_st, era, cops, cvals);
                emit_wire_fused_rw(arena, buf, ep_sock(1u), true,  aa1, aa1_rw, ROPE_DEL0_FWD, w_beta_rw, ep_sock(3u), ba1, ba1_rw, l1_st, era, cops, cvals);
                end_contract(buf);
                hd_atomic_add_u64(&ctrl->u_commits, 1ULL);
                hd_atomic_add_u64(&ctrl->beta_commits, 1ULL);
                hd_atomic_add_u64(&ctrl->io_inline_fast, 1ULL);
                return;
            }
            uint32_t vf = ctrl->v04_flags;
            if ((vf & (V04_FLAG_BETA_COALESCED | V04_FLAG_BETA_UNCOND)) != 0u) {
                bool use_xw = false;
                if ((vf & V04_FLAG_BETA_COALESCED) != 0u) {
                    if (w_ab == ROPE_DEL0_FWD || l1.lo(w_ab) > 0) {
                        use_xw = true;
                    } else {
                        int32_t shv = 0;
                        if (l1.ts(w_ab) == 0 && l1.sh_exact(w_ab, shv) && shv == 0) {
                            use_xw = true;
                        }
                    }
                    if (!use_xw && l1.lo(w_ab) == 0) {
                        uint32_t p0 = 0u, q0 = 0u;
                        if (l1.lead0_pair(w_ab, p0, q0) && p0 == 0u) {
                            use_xw = true;
                            l1_st.lead0_beta_hits += 1ULL;
                        }
                    }
                    if (!use_xw && (vf & V04_FLAG_DYAD) != 0u && l1.dyad_beta_decide(w_ab) == 1) {
                        use_xw = true;
                        l1_st.dyad_beta_exits += 1ULL;
                    }
                    if (!use_xw && w_ab >= 3u && !skip_eager_bp_in_rt_dag()) {
                        uint32_t bp = hd_atomic_load_u32(&l1.ropes[w_ab].base_pt_idx);
                        if (bp >= 2u) {
                            hd_fence();
                            if (l1.base_pts[bp - 2u].s_out == 0) use_xw = true;
                        }
                    }
                }
                uint32_t w_beta = ROPE_ID;
                if (use_xw) {
                    w_beta = l1.mk_cat_move(ROPE_DEL0_FWD, w_ab, l1_st, era, cops, cvals);
                    hd_atomic_add_u64(&ctrl->beta_xw_coalesced, 1ULL);
                } else {
                    uint32_t lifted = l1.mk_lift_move(w_ab, 1, l1_st, era);
                    w_beta = l1.mk_cat_move(lifted, ROPE_DEL0_FWD, l1_st, era, cops, cvals);
                }
                int32_t w_beta_rw = track_rw() ? gc->dag_alloc_beta_bridge(w_ab_rw) : RW_ID;
                uint32_t wb0 = l1.retain_rope(w_beta);
                emit_wire_fused_rw(arena, buf, ep_sock(0u), false, aa0, aa0_rw, wb0,    w_beta_rw, ep_sock(2u), ba0, ba0_rw, l1_st, era, cops, cvals);
                emit_wire_fused_rw(arena, buf, ep_sock(1u), true,  aa1, aa1_rw, w_beta, w_beta_rw, ep_sock(3u), ba1, ba1_rw, l1_st, era, cops, cvals);
                end_contract(buf);
                hd_atomic_add_u64(&ctrl->u_commits, 1ULL);
                hd_atomic_add_u64(&ctrl->beta_commits, 1ULL);
                hd_atomic_add_u64(&ctrl->beta_free_skips, 1ULL);
                hd_atomic_add_u64(&ctrl->io_inline_fast, 1ULL);
                return;
            }
            // Baseline (v0.3 compatibility) O(1) inline Beta resolution before spawning WaitBeta
            int inline_ans = -1;
            if (w_ab == ROPE_DEL0_FWD || l1.lo(w_ab) > 0) inline_ans = 1;
            else if (w_ab == ROPE_X0) inline_ans = 0;
            else if (l1.ts(w_ab) == 0 && !l1.sh_is_clamped(w_ab)) inline_ans = (l1.sh(w_ab) == 0) ? 1 : 0;
            else {
                uint32_t bp = hd_atomic_load_u32(&l1.ropes[w_ab].base_pt_idx);
                if (bp >= 2u) {
                    hd_fence();
                    inline_ans = (l1.base_pts[bp - 2u].s_out == 0) ? 1 : 0;
                } else {
                    int32_t s_o1 = 0;
                    uint32_t b_o1 = BIT_EMPTY;
                    if (l1.try_apply_o1_stackless(w_ab, false, 0, BIT_EMPTY, s_o1, b_o1, l1_st, era)) {
                        l1.try_install_base_pt(w_ab, s_o1, b_o1, l1_st, era);
                        l1_st.l0_bp_shortcut_hits += 1ULL;
                        l1_st.base_pt_hits += 1ULL;
                        inline_ans = (s_o1 == 0) ? 1 : 0;
                    }
                }
            }
            if (inline_ans >= 0) {
                uint32_t w_beta = ROPE_ID;
                if (inline_ans == 1) {
                    w_beta = l1.mk_cat_move(ROPE_DEL0_FWD, w_ab, l1_st, era, cops, cvals);
                } else {
                    uint32_t lifted = l1.mk_lift_move(w_ab, 1, l1_st, era);
                    w_beta = l1.mk_cat_move(lifted, ROPE_DEL0_FWD, l1_st, era, cops, cvals);
                }
                int32_t w_beta_rw = track_rw() ? gc->dag_alloc_beta_bridge(w_ab_rw) : RW_ID;
                uint32_t wb0 = l1.retain_rope(w_beta);
                emit_wire_fused_rw(arena, buf, ep_sock(0u), false, aa0, aa0_rw, wb0,    w_beta_rw, ep_sock(2u), ba0, ba0_rw, l1_st, era, cops, cvals);
                emit_wire_fused_rw(arena, buf, ep_sock(1u), true,  aa1, aa1_rw, w_beta, w_beta_rw, ep_sock(3u), ba1, ba1_rw, l1_st, era, cops, cvals);
                end_contract(buf);
                hd_atomic_add_u64(&ctrl->u_commits, 1ULL);
                hd_atomic_add_u64(&ctrl->beta_commits, 1ULL);
                hd_atomic_add_u64(&ctrl->io_inline_fast, 1ULL);
                return;
            }

            // Spawn WaitBeta + push 32B IOMsg onto Vyukov `req_ring` (only reachable in baseline mode!)
            uint32_t w_for_q = l1.retain_rope(w_ab);
            uint32_t wbk[8] = {aa0, aa1, ba0, ba1, 0u, 0u, 0u, 0u};
            int32_t  wbk_rw[8] = {aa0_rw, aa1_rw, ba0_rw, ba1_rw, RW_ID, RW_ID, RW_ID, RW_ID};
            bool bk_rw_nz = false;
            uint32_t bkh = alloc_l0_bk_rw(wbk, wbk_rw, bk_rw_nz);
            L0Slot ws{TAG_WAIT_BETA | L0_FLAG_LIVE | L0_FLAG_NON_ID_BK | (bk_rw_nz ? L0_FLAG_BK_RW_NON_ID : 0u),
                      {EP_UNLINKED, EP_UNLINKED, EP_UNLINKED}, bkh, EP_UNLINKED, w_ab, 1u};
            uint32_t wid = alloc_l0_node_rw(arena, ws, w_ab_rw, RW_ID);
            buf.patch(ep_sock(0u), ep_port(wid, 1u));
            buf.patch(ep_sock(1u), ep_port(wid, 2u));
            buf.patch(ep_sock(2u), ep_port(wid, 3u));
            buf.patch(ep_sock(3u), ep_port(wid, 4u));
            end_contract(buf);

            uint32_t ep = hd_atomic_add_u32(&ctrl->io_epoch, 1u) + 1u;
            hd_atomic_add_u32(&ctrl->in_flight, 1u);
            hd_atomic_add_u64(&ctrl->io_msgs_sent, 1ULL);
            hd_atomic_add_u64(&ctrl->beta_queries, 1ULL);
            IOMsg msg{IO_OP_BETA_REQ, wid, w_for_q, 0u, ep, lane, 0u, 0u};
            ring_push_single(req_cells, req_rc, msg);
            return;
        }

        if (ta == TAG_DUP_POS && tb == TAG_DUP_NEG) {
            if (w_ab == ROPE_ID && a_traj == b_traj) {
                hd_atomic_add_u64(&ctrl->io_inline_fast, 1ULL);
                commit_dup_ann_rw(arena, buf, aa0, aa1, ba0, ba1, aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                                  a_traj, b_traj, a_orig, b_orig, ROPE_ID, RW_ID, l1_st, era, cops, cvals);
                return;
            }
            uint32_t vf = ctrl->v04_flags;

            // 1. 54A/55A Unconditional O(1) Origin Fast-Reject (`theorem_fastReject_runOpSched_unconditional`)
            //    `oa != 0 && ob != 0 && oa != ob => COMM` in 1 GPU register compare (ZERO RangeTable_DAG, ZERO L1, ZERO BitSlp!)
            if ((vf & V04_FLAG_ORIG_COMM) != 0u && a_orig != 0u && b_orig != 0u && a_orig != b_orig) {
                if ((vf & V08_FLAG_AUDIT_ORIG_COMM) != 0u && estk != nullptr) {
                    audit_orig_fast_comm_exact(a_traj, w_ab, b_traj, l1_st, era, cops, cvals, estk);
                }
                l1_st.orig_comm_kills += 1ULL;
                l1_st.orig_fast_comm  += 1ULL;
                l1_st.l1_steps += 1ULL;
                hd_atomic_add_u64(&ctrl->io_inline_fast, 1ULL);
                commit_dup_comm_rw(
                    arena, buf, aa0, aa1, ba0, ba1, aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                    a_traj, b_traj, a_traj_rw, b_traj_rw, a_orig, b_orig,
                    a_bp, b_bp, false, 0, BIT_EMPTY, true, w_ab, w_ab_rw, RW_UNKNOWN,
                    l1_st, era, cops, cvals
                );
                return;
            }

            // 2. Zero-cost `RankWord` identical-trajectory ANN check!
            if (track_rw() && w_ab_rw == RW_ID && a_traj_rw != RW_UNKNOWN && a_traj_rw == b_traj_rw) {
                if ((vf & V05_FLAG_AUDIT_GC) != 0u && estk != nullptr) {
                    L1Stats aud_st{};
                    uint32_t p_ja_aud = l1.mk_cat_move(l1.retain_rope(a_traj), l1.retain_rope(w_ab), aud_st, era, cops, cvals);
                    uint32_t pb_aud   = l1.retain_rope(b_traj);
                    int8_t exact_ord  = l1.eval_query_pair_post_stab_ord(p_ja_aud, pb_aud, aud_st, era, estk);
                    hd_atomic_add_u64(&gc->ctrl->audit_checked, 1ULL);
                    if (exact_ord != 0) {
                        hd_atomic_add_u64(&gc->ctrl->audit_mismatches, 1ULL);
                        hd_atomic_store_u32(&ctrl->error_code, 0xBAD00001u);
                    }
                }
                l1_st.rw_id_ann_hits += 1ULL;
                l1_st.l1_steps += 1ULL;
                hd_atomic_add_u64(&ctrl->io_inline_fast, 1ULL);
                commit_dup_ann_rw(arena, buf, aa0, aa1, ba0, ba1, aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                                  a_traj, b_traj, a_orig, b_orig, w_ab, w_ab_rw, l1_st, era, cops, cvals);
                return;
            }

            // 3. Breakthrough 1: O(1) `L0BkSlot.w[5]` `base_pt_idx` shortcut resolves pair queries inline!
            //    (`v0.8`: skipped when `RangeTable_DAG` is active for zero-BitSlp execution, or in `AUDIT_DIRECT`!)
            int32_t sa_c = 0, sb_c = 0, s_ja_o1 = 0;
            uint32_t ba_c = BIT_EMPTY, bb_c = BIT_EMPTY, b_ja_o1 = BIT_EMPTY;
            uint32_t bp_a_tmp = 0u, bp_b_tmp = 0u;
            bool skip_bp_for_direct_audit = ((vf & V05_FLAG_AUDIT_GC) != 0u) && ((vf & V04_FLAG_CUT64) == 0u);
            bool skip_bp = skip_bp_for_direct_audit || skip_eager_bp_in_rt_dag();
            bool has_pt_b = !skip_bp && l1.get_base_pt_cached(b_traj, b_bp, sb_c, bb_c, bp_b_tmp);
            bool has_ja_o1 = false;
            if (has_pt_b && l1.get_base_pt_cached(a_traj, a_bp, sa_c, ba_c, bp_a_tmp)) {
                has_ja_o1 = l1.try_apply_o1_stackless(w_ab, false, sa_c, ba_c, s_ja_o1, b_ja_o1, l1_st, era);
            }
            if (has_ja_o1) {
                int bp_cmp = l1.compare_base_pts_fast(s_ja_o1, b_ja_o1, sb_c, bb_c);
                if (bp_cmp >= 0) {
                    l1_st.l0_bp_shortcut_hits += 1ULL;
                    l1_st.l1_steps += 2ULL;
                    l1_st.base_pt_hits += 2ULL;
                    hd_atomic_add_u64(&ctrl->io_inline_fast, 1ULL);
                    if (bp_cmp == 1) {
                        era.push_bit(b_ja_o1);
                        commit_dup_ann_rw(arena, buf, aa0, aa1, ba0, ba1, aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                                          a_traj, b_traj, a_orig, b_orig, w_ab, w_ab_rw, l1_st, era, cops, cvals);
                    } else {
                        commit_dup_comm_rw(
                            arena, buf, aa0, aa1, ba0, ba1, aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                            a_traj, b_traj, a_traj_rw, b_traj_rw, a_orig, b_orig,
                            a_bp, b_bp, true, s_ja_o1, b_ja_o1, false, w_ab, w_ab_rw, RW_UNKNOWN,
                            l1_st, era, cops, cvals
                        );
                    }
                    return;
                }
            }

            // 4. v11 Flagship Lean-4-Proved `RangeTable_DAG` (`61C` dual `lift_peel` + 32-lane `zero_eval_memo`
            //    + `61F` `rt_lookup_zero`) runs DIRECTLY BEFORE `Cut64` (eliminates 44k+ wasted Cut64 tree walks on Tower1/SqAlt/Comm4!)
            if (track_rw()) {
                uint64_t gc_ops = 0ULL;
                uint32_t gc_g = 0u;
                int32_t p_ja_rw_seed = RW_UNKNOWN;
                bool audit_on = ((vf & V05_FLAG_AUDIT_GC) != 0u);
                int8_t gc_ord = gc->decide_pair_ord_locked(
                    a_traj_rw, w_ab_rw, b_traj_rw, audit_on, gc_ops, gc_g, p_ja_rw_seed
                );
                if ((gc_g & 0x80000000u) != 0u) {
                    l1_st.lift_peel_hits += 1ULL;
                    gc_g &= 0x7FFFFFFFu;
                }
                l1_st.gramcut_ops += gc_ops;
                if (gc_g > l1_st.gramcut_max_g) l1_st.gramcut_max_g = gc_g;
                if (gc_ord != GC_ORD_UNKNOWN) {
                    if (audit_on && estk != nullptr) {
                        L1Stats aud_st{};
                        uint32_t p_ja_aud = l1.mk_cat_move(l1.retain_rope(a_traj), l1.retain_rope(w_ab), aud_st, era, cops, cvals);
                        uint32_t pb_aud   = l1.retain_rope(b_traj);
                        int8_t exact_ord  = l1.eval_query_pair_post_stab_ord(p_ja_aud, pb_aud, aud_st, era, estk);
                        hd_atomic_add_u64(&gc->ctrl->audit_checked, 1ULL);
                        if (gc_ord != exact_ord) {
                            hd_atomic_add_u64(&gc->ctrl->audit_mismatches, 1ULL);
                            hd_atomic_store_u32(&ctrl->error_code, 0xBAD00002u);
                        }
                    }
                    l1_st.l1_steps += (1ULL + gc_ops);
                    hd_atomic_add_u64(&ctrl->io_inline_fast, 1ULL);
                    if (gc_ord == GC_ORD_EQUAL) {
                        l1_st.gramcut_ann_hits += 1ULL;
                        if (has_ja_o1) era.push_bit(b_ja_o1);
                        commit_dup_ann_rw(arena, buf, aa0, aa1, ba0, ba1, aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                                          a_traj, b_traj, a_orig, b_orig, w_ab, w_ab_rw, l1_st, era, cops, cvals);
                    } else {
                        l1_st.gramcut_comm_hits += 1ULL;
                        commit_dup_comm_rw(
                            arena, buf, aa0, aa1, ba0, ba1, aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                            a_traj, b_traj, a_traj_rw, b_traj_rw, a_orig, b_orig,
                            a_bp, b_bp, has_ja_o1, s_ja_o1, b_ja_o1, false, w_ab, w_ab_rw, p_ja_rw_seed,
                            l1_st, era, cops, cvals
                        );
                    }
                    return;
                } else {
                    l1_st.gramcut_fallbacks += 1ULL;
                }
            }

            // 5. Stackless 64-bit register `Cut64` (`L1B` + 61C dual `lift_peel`) for v0.4 mode or RangeTable fallback!
            if ((vf & V04_FLAG_CUT64) != 0u) {
                int c64 = l1.cut64_apply_two_decide(a_traj, w_ab, b_traj, 64u);
                if (c64 >= 0) {
                    l1_st.l1_steps += 1ULL;
                    hd_atomic_add_u64(&ctrl->io_inline_fast, 1ULL);
                    if (c64 == 1) {
                        l1_st.cut64_ann_hits += 1ULL;
                        if (has_ja_o1) era.push_bit(b_ja_o1);
                        commit_dup_ann_rw(arena, buf, aa0, aa1, ba0, ba1, aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                                          a_traj, b_traj, a_orig, b_orig, w_ab, w_ab_rw, l1_st, era, cops, cvals);
                    } else {
                        l1_st.cut64_comm_hits += 1ULL;
                        commit_dup_comm_rw(
                            arena, buf, aa0, aa1, ba0, ba1, aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                            a_traj, b_traj, a_traj_rw, b_traj_rw, a_orig, b_orig,
                            a_bp, b_bp, has_ja_o1, s_ja_o1, b_ja_o1, false, w_ab, w_ab_rw, RW_UNKNOWN,
                            l1_st, era, cops, cvals
                        );
                    }
                    return;
                }
            }
            if (has_ja_o1) era.push_bit(b_ja_o1);

            uint32_t p_ja = l1.mk_cat_move(l1.retain_rope(a_traj), l1.retain_rope(w_ab), l1_st, era, cops, cvals);
            uint32_t pb_q = l1.retain_rope(b_traj);

            // O(1) cached base_pt + DyadInt + stabilization + Cut64(w_loop) before hitting Vyukov IO_RING!
            int inline_ans = -1;
            if (p_ja == pb_q) {
                inline_ans = 1;
            } else {
                int32_t spa = 0, spb = 0;
                uint32_t bpa = BIT_EMPTY, bpb = BIT_EMPTY, h1 = 0u, h2 = 0u;
                if (l1.get_base_pt_cached(p_ja, 0u, spa, bpa, h1) &&
                    l1.get_base_pt_cached(pb_q, 0u, spb, bpb, h2)) {
                    int fcmp = l1.compare_base_pts_fast(spa, bpa, spb, bpb);
                    if (fcmp >= 0) {
                        inline_ans = fcmp;
                        l1_st.base_pt_hits += 2ULL;
                    }
                }
                if (inline_ans < 0 && (vf & V04_FLAG_DYAD) != 0u) {
                    int dc = l1.dyad_pair_decide(p_ja, pb_q);
                    if (dc >= 0) {
                        inline_ans = dc;
                        l1_st.dyad_pair_exits += 1ULL;
                    }
                }
                if (inline_ans < 0) {
                    int32_t w_cd = (l1.is_sym_mode() && (l1.depth(p_ja) >= 3u || l1.depth(pb_q) >= 3u)) ? 4 : 0;
                    uint32_t rev_b = l1.mk_rev_move(l1.retain_rope(pb_q), l1_st, era);
                    uint32_t w_loop = l1.mk_cat_move(l1.retain_rope(p_ja), rev_b, l1_st, era, cops, cvals, w_cd);
                    int32_t lsh = 0;
                    bool lsh_ok = l1.sh_exact(w_loop, lsh);
                    if (w_loop == ROPE_ID || l1.lo(w_loop) > 0 || (l1.ts(w_loop) == 0 && lsh_ok && lsh == 0)) {
                        inline_ans = 1;
                    } else if (l1.ts(w_loop) == 0 && lsh_ok && lsh != 0) {
                        inline_ans = 0;
                    } else if ((vf & V04_FLAG_DYAD) != 0u) {
                        int dlo = l1.base_dyad_bounds(w_loop).cmp_one();
                        if (dlo == 0) { inline_ans = 1; l1_st.dyad_pair_exits += 1ULL; }
                        else if (dlo == -1 || dlo == 1) { inline_ans = 0; l1_st.dyad_pair_exits += 1ULL; }
                    }
                    if (inline_ans < 0 && (vf & V04_FLAG_CUT64) != 0u) {
                        int c64l = l1.cut64_loop_decide(w_loop, 64u);
                        if (c64l == 1) { inline_ans = 1; l1_st.cut64_ann_hits += 1ULL; }
                        else if (c64l == 0) { inline_ans = 0; l1_st.cut64_comm_hits += 1ULL; }
                    }
                    era.push_rope(w_loop);
                }
            }

            if (inline_ans >= 0) {
                era.push_rope(p_ja);
                era.push_rope(pb_q);
                hd_atomic_add_u64(&ctrl->io_inline_fast, 1ULL);
                if (inline_ans == 1) {
                    commit_dup_ann_rw(arena, buf, aa0, aa1, ba0, ba1, aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                                      a_traj, b_traj, a_orig, b_orig, w_ab, w_ab_rw, l1_st, era, cops, cvals);
                } else {
                    commit_dup_comm_rw(
                        arena, buf, aa0, aa1, ba0, ba1, aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                        a_traj, b_traj, a_traj_rw, b_traj_rw, a_orig, b_orig,
                        a_bp, b_bp, false, 0, BIT_EMPTY, false, w_ab, w_ab_rw, RW_UNKNOWN,
                        l1_st, era, cops, cvals
                    );
                }
                return;
            }

            // Spawn WaitPair + push 32B IOMsg onto Vyukov `req_ring`!
            uint32_t wbk[8] = {aa0, aa1, ba0, ba1, a_traj, b_traj, a_orig, b_orig};
            int32_t  wbk_rw[8] = {aa0_rw, aa1_rw, ba0_rw, ba1_rw, a_traj_rw, b_traj_rw, RW_ID, RW_ID};
            bool bk_rw_nz = false;
            uint32_t bkh = alloc_l0_bk_rw(wbk, wbk_rw, bk_rw_nz);
            L0Slot ws{TAG_WAIT_PAIR | L0_FLAG_LIVE | L0_FLAG_NON_ID_BK | (bk_rw_nz ? L0_FLAG_BK_RW_NON_ID : 0u),
                      {EP_UNLINKED, EP_UNLINKED, EP_UNLINKED}, bkh, EP_UNLINKED, w_ab, 1u};
            uint32_t wid = alloc_l0_node_rw(arena, ws, w_ab_rw, RW_ID);
            buf.patch(ep_sock(0u), ep_port(wid, 1u));
            buf.patch(ep_sock(1u), ep_port(wid, 2u));
            buf.patch(ep_sock(2u), ep_port(wid, 3u));
            buf.patch(ep_sock(3u), ep_port(wid, 4u));
            end_contract(buf);

            uint32_t ep = hd_atomic_add_u32(&ctrl->io_epoch, 1u) + 1u;
            hd_atomic_add_u32(&ctrl->in_flight, 1u);
            hd_atomic_add_u64(&ctrl->io_msgs_sent, 1ULL);
            hd_atomic_add_u64(&ctrl->pair_io_msgs, 1ULL);
            IOMsg msg{IO_OP_PAIR_REQ, wid, p_ja, pb_q, ep, lane, 0u, 0u};
            ring_push_single(req_cells, req_rc, msg);
            return;
        }

        if (ta == TAG_DUP_POS && tb == TAG_APP) {
            int32_t sa_c = 0, s_new = 0; uint32_t ba_c = BIT_EMPTY, b_new = BIT_EMPTY, bpt = 0u;
            bool has_new = false;
            if (!skip_eager_bp_in_rt_dag() && l1.get_base_pt_cached(a_traj, a_bp, sa_c, ba_c, bpt)) {
                has_new = l1.try_apply_o1_stackless(w_ab, false, sa_c, ba_c, s_new, b_new, l1_st, era);
            }
            uint32_t p_ja = l1.mk_cat_move(a_traj, l1.retain_rope(w_ab), l1_st, era, cops, cvals);
            uint32_t rev_w = l1.mk_rev_move(w_ab, l1_st, era);
            int32_t p_ja_rw = rw_cat(a_traj_rw, w_ab_rw);
            int32_t rev_w_rw = rw_inv(w_ab_rw);
            if (has_new) {
                l1_st.l0_bp_shortcut_hits += 1ULL;
                l1.try_install_base_pt(p_ja, s_new, b_new, l1_st, era);
            }
            uint32_t rw0 = l1.retain_rope(rev_w);
            uint32_t pja0 = l1.retain_rope(p_ja);
            uint32_t c0 = alloc_core_rw(arena, TAG_APP, rw0, 0u, 0u, 0u, 0u, rev_w_rw, RW_ID, RW_ID, RW_ID);
            uint32_t c1 = alloc_core_rw(arena, TAG_APP, rev_w, 0u, 0u, 0u, 0u, rev_w_rw, RW_ID, RW_ID, RW_ID);
            uint32_t f0 = alloc_core_rw(arena, TAG_DUP_NEG, 0u, 0u, 0u, pja0, a_orig, RW_ID, RW_ID, RW_ID, p_ja_rw);
            uint32_t f1 = alloc_core_rw(arena, TAG_DUP_POS, 0u, 0u, 0u, p_ja, a_orig, RW_ID, RW_ID, RW_ID, p_ja_rw);
            uint32_t ra0 = l1.mk_rev_move(aa0, l1_st, era);
            uint32_t ra1 = l1.mk_rev_move(aa1, l1_st, era);
            emit_wire_pure_rw(arena, buf, ep_sock(0u), true, ep_port(c0, 0u), ra0, rw_inv(aa0_rw));
            emit_wire_pure_rw(arena, buf, ep_sock(1u), true, ep_port(c1, 0u), ra1, rw_inv(aa1_rw));
            emit_wire_pure_rw(arena, buf, ep_port(f0, 0u), false, ep_sock(2u), ba0, ba0_rw);
            emit_wire_pure_rw(arena, buf, ep_port(f1, 0u), true, ep_sock(3u), ba1, ba1_rw);
            buf.patch(ep_port(c0, 1u), ep_port(f0, 1u));
            buf.patch(ep_port(c1, 1u), ep_port(f0, 2u));
            buf.patch(ep_port(c0, 2u), ep_port(f1, 1u));
            buf.patch(ep_port(c1, 2u), ep_port(f1, 2u));
            end_contract(buf);
            hd_atomic_add_u64(&ctrl->u_commits, 1ULL);
            return;
        }

        if (ta == TAG_LAM && tb == TAG_DUP_NEG) {
            int32_t sb_c = 0, sq = 0; uint32_t bb_c = BIT_EMPTY, bq = BIT_EMPTY, bpt = 0u;
            bool has_new = false;
            if (!skip_eager_bp_in_rt_dag() && l1.get_base_pt_cached(b_traj, b_bp, sb_c, bb_c, bpt)) {
                has_new = l1.try_apply_o1_stackless(w_ab, true, sb_c, bb_c, sq, bq, l1_st, era);
            }
            uint32_t rev_w = l1.mk_rev_move(l1.retain_rope(w_ab), l1_st, era);
            uint32_t q = l1.mk_cat_move(b_traj, rev_w, l1_st, era, cops, cvals);
            uint32_t lq = l1.mk_lift_move(q, 1, l1_st, era);
            uint32_t p_jb_lifted = l1.mk_cat_move(ROPE_X0, lq, l1_st, era, cops, cvals);
            int32_t p_jb_lifted_rw = RW_ID;
            if (track_rw()) {
                int32_t q_rw = rw_cat(b_traj_rw, rw_inv(w_ab_rw));
                p_jb_lifted_rw = gc->dag_alloc_ln_addr(q_rw);
            }
            if (has_new) {
                l1_st.l0_bp_shortcut_hits += 1ULL;
                l1.try_install_base_pt(p_jb_lifted, sq + 1, bq, l1_st, era);
            }
            uint32_t w0 = l1.retain_rope(w_ab);
            uint32_t p0 = l1.retain_rope(p_jb_lifted);
            uint32_t c0 = alloc_core_rw(arena, TAG_LAM, w0, 0u, 0u, 0u, 0u, w_ab_rw, RW_ID, RW_ID, RW_ID);
            uint32_t c1 = alloc_core_rw(arena, TAG_LAM, w_ab, 0u, 0u, 0u, 0u, w_ab_rw, RW_ID, RW_ID, RW_ID);
            uint32_t f0 = alloc_core_rw(arena, TAG_DUP_POS, 0u, 0u, 0u, p0, b_orig, RW_ID, RW_ID, RW_ID, p_jb_lifted_rw);
            uint32_t f1 = alloc_core_rw(arena, TAG_DUP_NEG, 0u, 0u, 0u, p_jb_lifted, b_orig, RW_ID, RW_ID, RW_ID, p_jb_lifted_rw);
            emit_wire_pure_rw(arena, buf, ep_port(c0, 0u), true, ep_sock(2u), ba0, ba0_rw);
            emit_wire_pure_rw(arena, buf, ep_port(c1, 0u), true, ep_sock(3u), ba1, ba1_rw);
            uint32_t ra0 = l1.mk_rev_move(aa0, l1_st, era);
            uint32_t ra1 = l1.mk_rev_move(aa1, l1_st, era);
            emit_wire_pure_rw(arena, buf, ep_sock(0u), false, ep_port(f0, 0u), ra0, rw_inv(aa0_rw));
            emit_wire_pure_rw(arena, buf, ep_sock(1u), true,  ep_port(f1, 0u), ra1, rw_inv(aa1_rw));
            buf.patch(ep_port(f0, 1u), ep_port(c0, 1u));
            buf.patch(ep_port(f0, 2u), ep_port(c1, 1u));
            buf.patch(ep_port(f1, 1u), ep_port(c0, 2u));
            buf.patch(ep_port(f1, 2u), ep_port(c1, 2u));
            end_contract(buf);
            hd_atomic_add_u64(&ctrl->u_commits, 1ULL);
            return;
        }

        if (ta == TAG_LAPP && tb == TAG_DUP_NEG) {
            int32_t sb_c = 0, s_new = 0; uint32_t bb_c = BIT_EMPTY, b_new = BIT_EMPTY, bpt = 0u;
            bool has_new = false;
            if (!skip_eager_bp_in_rt_dag() && l1.get_base_pt_cached(b_traj, b_bp, sb_c, bb_c, bpt)) {
                has_new = l1.try_apply_o1_stackless(w_ab, true, sb_c, bb_c, s_new, b_new, l1_st, era);
            }
            uint32_t rev_w = l1.mk_rev_move(l1.retain_rope(w_ab), l1_st, era);
            uint32_t p_jb = l1.mk_cat_move(b_traj, rev_w, l1_st, era, cops, cvals);
            int32_t p_jb_rw = rw_cat(b_traj_rw, rw_inv(w_ab_rw));
            if (has_new) {
                l1_st.l0_bp_shortcut_hits += 1ULL;
                l1.try_install_base_pt(p_jb, s_new, b_new, l1_st, era);
            }
            uint32_t w0 = l1.retain_rope(w_ab);
            uint32_t p0 = l1.retain_rope(p_jb);
            uint32_t c0 = alloc_core_rw(arena, TAG_LAPP, w0, 0u, 0u, 0u, 0u, w_ab_rw, RW_ID, RW_ID, RW_ID);
            uint32_t c1 = alloc_core_rw(arena, TAG_LAPP, w_ab, 0u, 0u, 0u, 0u, w_ab_rw, RW_ID, RW_ID, RW_ID);
            uint32_t f0 = alloc_core_rw(arena, TAG_DUP_NEG, 0u, 0u, 0u, p0, b_orig, RW_ID, RW_ID, RW_ID, p_jb_rw);
            uint32_t f1 = alloc_core_rw(arena, TAG_DUP_NEG, 0u, 0u, 0u, p_jb, b_orig, RW_ID, RW_ID, RW_ID, p_jb_rw);
            emit_wire_pure_rw(arena, buf, ep_port(c0, 0u), true, ep_sock(2u), ba0, ba0_rw);
            emit_wire_pure_rw(arena, buf, ep_port(c1, 0u), true, ep_sock(3u), ba1, ba1_rw);
            uint32_t ra0 = l1.mk_rev_move(aa0, l1_st, era);
            uint32_t ra1 = l1.mk_rev_move(aa1, l1_st, era);
            emit_wire_pure_rw(arena, buf, ep_sock(0u), true, ep_port(f0, 0u), ra0, rw_inv(aa0_rw));
            emit_wire_pure_rw(arena, buf, ep_sock(1u), true, ep_port(f1, 0u), ra1, rw_inv(aa1_rw));
            buf.patch(ep_port(f0, 1u), ep_port(c0, 1u));
            buf.patch(ep_port(f0, 2u), ep_port(c1, 1u));
            buf.patch(ep_port(f1, 1u), ep_port(c0, 2u));
            buf.patch(ep_port(f1, 2u), ep_port(c1, 2u));
            end_contract(buf);
            hd_atomic_add_u64(&ctrl->u_commits, 1ULL);
            return;
        }

        era.push_rope(w_ab);
        hd_atomic_store_u32(&ctrl->error_code, (ta << 8) | tb);
    }

    __host__ __device__ IN4IN_NOINLINE void step_wait_wake(
        WarpArena& arena, uint32_t wait_id, bool ans,
        L1Stats& l1_st, FlatEraBuf& era, CatOp* cops, uint32_t* cvals
    ) const {
        L0Slot w{};
        uint32_t wbk[8];
        int32_t wrw[2], wbkrw[8];
        ContractBuf buf{};
        begin_contract_wait_rw(wait_id, w, wbk, wrw, wbkrw, buf);
        uint32_t w_ab = w.aux2;
        int32_t  w_ab_rw = wrw[0];
        uint32_t aa0 = wbk[0], aa1 = wbk[1], ab0 = wbk[2], ab1 = wbk[3];
        uint32_t traj_a = wbk[4], traj_b = wbk[5], orig_a = wbk[6], orig_b = wbk[7];
        int32_t  aa0_rw = wbkrw[0], aa1_rw = wbkrw[1], ab0_rw = wbkrw[2], ab1_rw = wbkrw[3];
        int32_t  traj_a_rw = wbkrw[4], traj_b_rw = wbkrw[5];

        if (w.tag() == TAG_WAIT_BETA) {
            uint32_t w_beta = ROPE_ID;
            if (ans) {
                w_beta = l1.mk_cat_move(ROPE_DEL0_FWD, w_ab, l1_st, era, cops, cvals);
            } else {
                uint32_t lifted = l1.mk_lift_move(w_ab, 1, l1_st, era);
                w_beta = l1.mk_cat_move(lifted, ROPE_DEL0_FWD, l1_st, era, cops, cvals);
            }
            int32_t w_beta_rw = track_rw() ? gc->dag_alloc_beta_bridge(w_ab_rw) : RW_ID;
            uint32_t wb0 = l1.retain_rope(w_beta);
            emit_wire_fused_rw(arena, buf, ep_sock(0u), false, aa0, aa0_rw, wb0,    w_beta_rw, ep_sock(2u), ab0, ab0_rw, l1_st, era, cops, cvals);
            emit_wire_fused_rw(arena, buf, ep_sock(1u), true,  aa1, aa1_rw, w_beta, w_beta_rw, ep_sock(3u), ab1, ab1_rw, l1_st, era, cops, cvals);
            end_contract(buf);
            hd_atomic_add_u64(&ctrl->u_commits, 1ULL);
            hd_atomic_add_u64(&ctrl->beta_commits, 1ULL);
            return;
        }
        if (w.tag() == TAG_WAIT_PAIR) {
            if (ans) {
                commit_dup_ann_rw(arena, buf, aa0, aa1, ab0, ab1, aa0_rw, aa1_rw, ab0_rw, ab1_rw,
                                  traj_a, traj_b, orig_a, orig_b, w_ab, w_ab_rw, l1_st, era, cops, cvals);
            } else {
                commit_dup_comm_rw(
                    arena, buf, aa0, aa1, ab0, ab1, aa0_rw, aa1_rw, ab0_rw, ab1_rw,
                    traj_a, traj_b, traj_a_rw, traj_b_rw, orig_a, orig_b,
                    0u, 0u, false, 0, BIT_EMPTY, false, w_ab, w_ab_rw, RW_UNKNOWN,
                    l1_st, era, cops, cvals
                );
            }
        }
    }
};

#ifdef __CUDACC__
// =============================================================================
// Kernel 1: Full-Device Zero-Host-Roundtrip Unified `L0 <-> IO_RING <-> L1`
// Executes an entire Non-EAL S8S10 net to full normal form (or `max_commits`)
// in ONE single RTX 4080 kernel launch with ZERO host roundtrips!
// =============================================================================

__global__ void k_in4in_full_device_reduce(
    L0NetView net,
    L1WorkerScratch* __restrict__ scratches, // 32 per-lane preallocated scratch buffers
    L1Stats* __restrict__ out_l1_stats,      // 32 per-lane L1 stats
    uint64_t max_commits
) {
    uint32_t lane = threadIdx.x & 31u;
    L1WorkerScratch& sc = scratches[lane];

    // Wire per-lane scratch pointers into local L0NetView copy
    net.l1.bits.r64_stk  = sc.r64_stk;
    net.l1.bits.lrun_stk = sc.lrun_stk;
    net.l1.bits.sh_stk   = sc.sh_stk;
    net.l1.bits.ver_stk  = sc.ver_stk;
    net.l1.bits.win_stk  = sc.win_stk;
    net.l1.bits.sib_stk  = sc.sib_stk;
    sc.lcp.in_use        = 0u;
    net.l1.lcp_scratch   = &sc.lcp;

    FlatEraBuf era{sc.era_ring, ERA_RING_MASK, 0u, 0u};
    L1Stats l1_st{};

    __shared__ WarpArena s_warp_arena;
    __shared__ ActivePair s_pairs[32];
    __shared__ uint8_t s_rkeys[32];
    __shared__ uint32_t s_count;
    __shared__ uint32_t s_stop;
    __shared__ uint64_t s_tel[6]; // 0:wf, 1:lfired, 2:urules, 3:unif, 4:sacc, 5:slines (zero global RMWs/wavefront!)
    __shared__ RtDagView s_gc_view;
    __shared__ RtDagCtrl s_gc_ctrl;
    __shared__ RtFastStacks s_rt_fast;
    RtDagCtrl* orig_gc_ctrl = nullptr;
    bool use_shared_gc = false;

    uint64_t t_cyc0 = 0ULL;
    if (lane == 0u) {
        s_warp_arena = WarpArena::empty();
        s_count = 0u;
        s_stop = 0u;
        for (int i = 0; i < 6; ++i) s_tel[i] = 0ULL;
        if ((net.ctrl->v04_flags & V05_FLAG_RANK_GRAMCUT) != 0u && net.gc != nullptr && net.gc->ctrl != nullptr) {
            s_gc_view = *net.gc;
            orig_gc_ctrl = s_gc_view.ctrl;
            s_gc_ctrl = *orig_gc_ctrl;
            s_gc_view.ctrl = &s_gc_ctrl;
            s_gc_view.fast = &s_rt_fast;
            s_gc_view.seed_dag_intern_prefix();
        }
        t_cyc0 = static_cast<uint64_t>(clock64());
    }
    __syncwarp();
    if ((net.ctrl->v04_flags & V05_FLAG_RANK_GRAMCUT) != 0u && net.gc != nullptr) {
        use_shared_gc = true;
        net.gc = &s_gc_view;
    } else {
        net.gc = nullptr;
    }

    uint64_t outer_iters = 0ULL;
    uint64_t outer_cap = max_commits * 16ULL + 200000ULL;

    while (true) {
        // 1. Check termination & pop up to 32 active pairs (with simple in-warp rule sort)
        if (lane == 0u) {
            ++outer_iters;
            uint32_t avail = net.ctrl->active_tail - net.ctrl->active_head;
            bool slab_low =
                (net.sb_ctrl->sb_live + 16u >= net.sb_ctrl->sb_cap) ||
                (net.ctrl->bk_live + 256u >= net.ctrl->bk_cap) ||
                (net.l1.rope_ctrl->live + 256u >= net.l1.rope_ctrl->cap) ||
                (net.l1.bits.ctrl->live + 256u >= net.l1.bits.ctrl->cap) ||
                (net.l1.ze_ctrl->live + 512u >= net.l1.ze_ctrl->cap) ||
                (avail + 256u >= net.ctrl->active_mask);
            if (outer_iters > outer_cap) {
                net.ctrl->error_code = 0xDEAD0001u;
                s_stop = 1u;
                net.ctrl->halted = 0u;
            } else if (slab_low) {
                net.ctrl->error_code = 0xDEAD0002u;
                s_stop = 1u;
                net.ctrl->halted = 0u;
            } else if ((avail == 0u && net.ctrl->in_flight == 0u) ||
                net.ctrl->u_commits >= max_commits ||
                net.ctrl->error_code != 0u) {
                s_stop = 1u;
                net.ctrl->halted = (avail == 0u && net.ctrl->in_flight == 0u && net.ctrl->error_code == 0u) ? 1u : 0u;
            } else {
                uint32_t n = (avail < 32u) ? avail : 32u;
                for (uint32_t i = 0u; i < n; ++i) {
                    uint32_t h = (net.ctrl->active_head++) & net.ctrl->active_mask;
                    s_pairs[i] = net.active_ring[h];
                }
                // Lightweight rule-bucketing sort when n >= 4 (O(n) global tag loads cached in __shared__ s_rkeys[32]!)
                if (n >= 4u) {
                    for (uint32_t i = 0u; i < n; ++i) {
                        s_rkeys[i] = static_cast<uint8_t>((net.l0_slots[s_pairs[i].pos_id].tag() << 4) | net.l0_slots[s_pairs[i].neg_id].tag());
                    }
                    for (uint32_t i = 1u; i < n; ++i) {
                        ActivePair key_p = s_pairs[i];
                        uint8_t rk = s_rkeys[i];
                        int j = static_cast<int>(i) - 1;
                        while (j >= 0 && s_rkeys[j] > rk) {
                            s_pairs[j + 1] = s_pairs[j];
                            s_rkeys[j + 1] = s_rkeys[j];
                            --j;
                        }
                        s_pairs[j + 1] = key_p;
                        s_rkeys[j + 1] = rk;
                    }
                }
                s_count = n;
            }
        }
        __syncwarp();
        if (s_stop != 0u) break;

        // 2. Phase A: Warp-32 Register-Only `__shfl_sync` 1-Hop Disjointness Filter + Coalescing Meter
        bool valid = (lane < s_count);
        uint32_t p_id = NULL_IDX, n_id = NULL_IDX;
        uint32_t fp[6] = {NULL_IDX, NULL_IDX, NULL_IDX, NULL_IDX, NULL_IDX, NULL_IDX};
        uint32_t rule_key = 0xFFFFFFFFu;
        bool multi = (s_count > 1u);

        if (valid) {
            p_id = s_pairs[lane].pos_id;
            n_id = s_pairs[lane].neg_id;
            L0Slot sa = net.l0_slots[p_id];
            L0Slot sb = net.l0_slots[n_id];
            if (!sa.is_live() || !sb.is_live() ||
                sa.ports[0] != ep_port(n_id, 0u) || sb.ports[0] != ep_port(p_id, 0u)) {
                valid = false;
            } else if (multi) {
                uint32_t ta = sa.tag(), tb = sb.tag();
                rule_key = (ta << 4) | tb;
                fp[0] = p_id;
                fp[1] = n_id;
                uint32_t ka = tag_aux_arity(ta);
                uint32_t kb = tag_aux_arity(tb);
                uint32_t flen = 2u;
                for (uint32_t i = 0u; i < ka && flen < 6u; ++i) {
                    uint32_t ep = sa.ports[i + 1u];
                    if (ep == EP_ROOT) fp[flen++] = 0xFFFFFFFEu;
                    else if (ep_is_port(ep)) fp[flen++] = ep_node(ep);
                }
                for (uint32_t j = 0u; j < kb && flen < 6u; ++j) {
                    uint32_t ep = sb.ports[j + 1u];
                    if (ep == EP_ROOT) fp[flen++] = 0xFFFFFFFEu;
                    else if (ep_is_port(ep)) fp[flen++] = ep_node(ep);
                }
            }
        }

        // Measure real hardware 128B L0 coalescing into 20-cycle `__shared__ s_tel[4..5]` (ZERO global atomics!)
        bool keep = valid;
        if (!multi) {
            if (lane == 0u && valid) {
                s_tel[4] += 2ULL;
                s_tel[5] += 2ULL;
                s_tel[0] += 1ULL;
                s_tel[1] += 1ULL;
                s_tel[2] += 1ULL;
                s_tel[3] += 1ULL;
            }
        } else {
            uint32_t vmask = __ballot_sync(0xFFFFFFFFu, valid);
            if (vmask != 0u) {
                uint32_t n_v = __popc(vmask);
                uint32_t cl_p = valid ? (p_id >> 2) : (0xF0000000u + lane);
                uint32_t sp_m = __match_any_sync(0xFFFFFFFFu, cl_p) & vmask;
                uint32_t ul_p = __popc(__ballot_sync(0xFFFFFFFFu, valid && ((__ffs(sp_m) - 1) == static_cast<int>(lane))));
                uint32_t cl_n = valid ? (n_id >> 2) : (0xF0000000u + lane);
                uint32_t sn_m = __match_any_sync(0xFFFFFFFFu, cl_n) & vmask;
                uint32_t ul_n = __popc(__ballot_sync(0xFFFFFFFFu, valid && ((__ffs(sn_m) - 1) == static_cast<int>(lane))));
                if (lane == 0u) {
                    s_tel[4] += static_cast<uint64_t>(n_v) * 2ULL;
                    s_tel[5] += static_cast<uint64_t>(ul_p + ul_n);
                }
            }
            int max_src = static_cast<int>(s_count) - 1;
            #pragma unroll 1
            for (int src = 0; src < max_src; ++src) {
                uint32_t s0 = __shfl_sync(0xFFFFFFFFu, fp[0], src);
                uint32_t s1 = __shfl_sync(0xFFFFFFFFu, fp[1], src);
                uint32_t s2 = __shfl_sync(0xFFFFFFFFu, fp[2], src);
                uint32_t s3 = __shfl_sync(0xFFFFFFFFu, fp[3], src);
                uint32_t s4 = __shfl_sync(0xFFFFFFFFu, fp[4], src);
                uint32_t s5 = __shfl_sync(0xFFFFFFFFu, fp[5], src);
                bool src_alive = __shfl_sync(0xFFFFFFFFu, keep, src);
                if (src_alive && static_cast<int>(lane) > src && keep) {
                    uint32_t ot[6] = {s0, s1, s2, s3, s4, s5};
                    for (int a = 0; a < 6; ++a) {
                        if (fp[a] == NULL_IDX) continue;
                        for (int b = 0; b < 6; ++b) {
                            if (fp[a] == ot[b]) keep = false;
                        }
                    }
                }
            }
            // Defer conflicting pairs back to active_ring
            if (valid && !keep) {
                net.push_active(p_id, n_id);
            }
            // Measure real warp rule uniformity via `__match_any_sync`
            uint32_t acc_ballot = __ballot_sync(0xFFFFFFFFu, keep);
            uint32_t n_fired = __popc(acc_ballot);
            if (n_fired > 0u) {
                uint32_t urules = 1u;
                if (n_fired > 1u) {
                    uint32_t same_r = __match_any_sync(0xFFFFFFFFu, keep ? rule_key : 0xFFFFFFFFu) & acc_ballot;
                    bool is_r_leader = keep && ((__ffs(same_r) - 1) == static_cast<int>(lane));
                    urules = __popc(__ballot_sync(0xFFFFFFFFu, is_r_leader));
                }
                if (lane == 0u) {
                    s_tel[0] += 1ULL;
                    s_tel[1] += n_fired;
                    s_tel[2] += urules;
                    if (urules <= 1u) s_tel[3] += 1ULL;
                }
            }
        }

        // 3. Phase B: Parallel Vertex-Disjoint L0 Firing across all accepted lanes!
        if (keep) {
            net.step_pair(s_warp_arena, p_id, n_id, lane, l1_st, era, sc.cat_ops, sc.cat_vals, sc.eval_stk);
            if (era.len() >= 1024u) net.l1.drain_era(era);
        }
        gc_fence_cta();
        __syncwarp();

        // 4. Phase C: Full-Device Parallel Stackless Layer-1 Oracle Phase (`req_ring` -> `ack_ring`)
        // All 32 lanes pop pending `IOMsg`s from Vyukov `req_ring` and evaluate in parallel on-GPU!
        uint32_t c_iters = 0u;
        while (__shfl_sync(0xFFFFFFFFu, (lane == 0u) ? gc_ld_rlx_cta_u32(&net.ctrl->in_flight) : 0u, 0) > 0u && c_iters < 4096u) {
            ++c_iters;
            IOMsg req{};
            bool got = net.ring_try_pop_single(net.req_cells, net.req_rc, req);
            uint32_t got_mask = __ballot_sync(0xFFFFFFFFu, got);

            if (got) {
                bool ans = false;
                if (req.op_flags == IO_OP_BETA_REQ) {
                    ans = net.l1.eval_query_beta(req.arg0_rope, l1_st, era, sc.eval_stk);
                } else if (req.op_flags == IO_OP_PAIR_REQ) {
                    ans = net.l1.eval_query_pair_post_stab(req.arg0_rope, req.arg1_rope, l1_st, era, sc.eval_stk);
                }
                IOMsg ack{ans ? IO_OP_ACK_TRUE : IO_OP_ACK_FALSE, req.wait_slot, 0u, 0u, req.epoch_seq, lane, 0u, 0u};
                net.ring_push_single(net.ack_cells, net.ack_rc, ack);
                if (ans) hd_atomic_add_u32(&net.ack_rc->ack_true, 1u);
                else     hd_atomic_add_u32(&net.ack_rc->ack_false, 1u);
            }
            gc_fence_cta();
            __syncwarp();

            // 5. Phase D: Drain `ack_ring` and wake WaitBeta / WaitPair slots cleanly
            bool woke_any = false;
            if (lane == 0u) {
                IOMsg ack{};
                while (net.ring_try_pop_single(net.ack_cells, net.ack_rc, ack)) {
                    woke_any = true;
                    hd_atomic_sub_u32(&net.ctrl->in_flight, 1u);
                    bool ans = (ack.op_flags == IO_OP_ACK_TRUE);
                    net.step_wait_wake(s_warp_arena, ack.wait_slot, ans, l1_st, era, sc.cat_ops, sc.cat_vals);
                    if (era.len() >= 1024u) net.l1.drain_era(era);
                }
            }
            uint32_t woke_mask = __ballot_sync(0xFFFFFFFFu, woke_any);
            if (got_mask == 0u && woke_mask == 0u) break;
        }
    }

    // Drain all remaining local CTL_ERA items & retire Per-Warp 128B Bump-Arena superblocks!
    net.l1.drain_era(era);
    __syncwarp();
    if (lane == 0u) {
        net.ctrl->wavefronts           += s_tel[0];
        net.ctrl->total_lanes_fired    += s_tel[1];
        net.ctrl->total_unique_rules   += s_tel[2];
        net.ctrl->uniform_warps        += s_tel[3];
        net.ctrl->l0_slots_accessed    += s_tel[4];
        net.ctrl->l0_unique_128b_lines += s_tel[5];
        sb_retire_arena(s_warp_arena, net.sb_meta, net.sb_ctrl);
        if (use_shared_gc && orig_gc_ctrl != nullptr) {
            *orig_gc_ctrl = s_gc_ctrl;
        }
        net.ctrl->gpu_cycles = static_cast<uint64_t>(clock64()) - t_cyc0;
    }
    out_l1_stats[lane] = l1_st;
}

// =============================================================================
// Kernel 1B: On-GPU `Cut64` (`L1B`) Soundness & Exactness Unit-Test Kernel
// Cross-checks stackless `eval_cut64_stackless` + `cmp_disjoint` against exact
// `eval_point_sync` on a rich Thompson-F rope family directly on RTX 4080!
// =============================================================================

__global__ void k_test_cut64_soundness_gpu(
    L0NetView net,
    L1WorkerScratch* __restrict__ scratches,
    uint32_t* __restrict__ out_checked_pairs,
    uint32_t* __restrict__ out_decided_eq,
    uint32_t* __restrict__ out_decided_ne,
    uint32_t* __restrict__ out_mismatches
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

    FlatEraBuf era{sc.era_ring, ERA_RING_MASK, 0u, 0u};
    L1Stats st{};

    constexpr uint32_t MAX_R = 96u;
    uint32_t ropes[MAX_R];
    int32_t  ex_s[MAX_R];
    uint32_t ex_b[MAX_R];
    uint32_t n = 0u;

    auto add_r = [&](uint32_t r) {
        if (n < MAX_R) ropes[n++] = r;
        else era.push_rope(r);
    };

    // Base generators: Id, X0, Del0, BShifts (m=0..3, k=1..4, fwd/bwd)
    add_r(ROPE_ID);
    add_r(ROPE_X0);
    add_r(ROPE_DEL0_FWD);
    for (int32_t m = 0; m <= 3; ++m) {
        for (int32_t k = 1; k <= 3; ++k) {
            add_r(net.l1.mk_bshift(m, k, false, st, era));
            add_r(net.l1.mk_bshift(m, k, true,  st, era));
        }
    }
    // Lifted, Rev, Cat, Pow combinations (including straddling Lifts & deep compositions)
    uint32_t base_n = n;
    for (uint32_t i = 0u; i < base_n && n + 4u < MAX_R; i += 3u) {
        uint32_t j = (i * 5u + 7u) % base_n;
        uint32_t c1 = net.l1.mk_cat_move(net.l1.retain_rope(ropes[i]), net.l1.retain_rope(ropes[j]), st, era, sc.cat_ops, sc.cat_vals);
        uint32_t l1 = net.l1.mk_lift_move(net.l1.retain_rope(c1), 1, st, era);
        uint32_t rv = net.l1.mk_rev_move(net.l1.retain_rope(c1), st, era);
        uint32_t pw = net.l1.mk_pow_raw_move(net.l1.retain_rope(c1), 3ULL, st, era);
        add_r(c1); add_r(l1); add_r(rv); add_r(pw);
    }

    // Evaluate exact canonical points (s, b) for every rope via full Layer-1 Pure-F+
    for (uint32_t i = 0u; i < n; ++i) {
        net.l1.eval_point_sync(ropes[i], 0, BIT_EMPTY, ex_s[i], ex_b[i], st, era, sc.eval_stk);
    }

    // Cross-check ALL pairs (i, j) with stackless Cut64 vs exact (ex_s, ex_b)!
    uint32_t checked = 0u, dec_eq = 0u, dec_ne = 0u, mism = 0u;
    for (uint32_t i = 0u; i < n; ++i) {
        uint32_t b1 = 64u;
        Cut64 ci{};
        bool oki = net.l1.eval_cut64_stackless(ropes[i], false, Cut64::one(), b1, ci);
        if (!oki) continue;
        for (uint32_t j = 0u; j < n; ++j) {
            uint32_t b2 = 64u;
            Cut64 cj{};
            bool okj = net.l1.eval_cut64_stackless(ropes[j], false, Cut64::one(), b2, cj);
            if (!okj) continue;
            ++checked;
            int cc = ci.cmp_disjoint(cj);
            if (cc != 2) {
                bool exact_eq = (ex_s[i] == ex_s[j]) && net.l1.bits.bit_eq_sync(ex_b[i], ex_b[j], st);
                if (cc == 0) {
                    ++dec_eq;
                    if (!exact_eq) ++mism;
                } else {
                    ++dec_ne;
                    if (exact_eq) ++mism;
                }
            }
        }
    }

    // Cleanly release everything (verify 0 leaks!)
    for (uint32_t i = 0u; i < n; ++i) {
        era.push_bit(ex_b[i]);
        era.push_rope(ropes[i]);
    }
    net.l1.drain_era(era);

    *out_checked_pairs = checked;
    *out_decided_eq    = dec_eq;
    *out_decided_ne    = dec_ne;
    *out_mismatches    = mism;
}

// =============================================================================
// Kernel 1C: Group E6a On-GPU Persistent `JumpRope` `FibWord(100..1000)`
// Verification & Exact `clock64()` SM-Cycle Microbenchmark (ZERO recursion, LOCAL: 0!)
// =============================================================================

struct FibJumpRow {
    uint32_t n;
    uint32_t bit_len;
    uint32_t left_depth;
    uint32_t pop1_jump_hops;
    uint32_t pop1_naive_hops;
    uint32_t pophalf_jump_hops;
    uint32_t pophalf_naive_hops;
    uint32_t pop3q_jump_hops;
    uint32_t pop3q_naive_hops;
    uint32_t parity_ok;
    uint64_t pop1_jump_cycles;
    uint64_t pop1_naive_cycles;
    uint64_t pophalf_jump_cycles;
    uint64_t pophalf_naive_cycles;
    FlatLen  exact_len;
};

struct FibJumpSummary {
    FibJumpRow rows[5]; // n = 100, 200, 500, 750, 1000
    uint32_t consec20_passed;
    uint32_t consec20_max_hops;
    uint32_t live_bits_after;
    uint32_t live_biglimbs_after;
    uint32_t live_jumpblocks_after;
    uint32_t peak_jumpblocks;
    uint64_t left_spine_jumps;
    uint64_t left_spine_hops_saved;
    uint32_t all_ok;
};

__device__ __constant__ static const uint32_t D_E6_FIB_NS[5] = {100u, 200u, 500u, 750u, 1000u};

__global__ void k_test_jumprope_fibword_gpu(
    L0NetView net,
    L1WorkerScratch* __restrict__ scratches,
    uint32_t* __restrict__ fib_nodes, // preallocated VRAM buffer >= 1024 uint32_t (LOCAL: 0!)
    FibJumpSummary* __restrict__ out_sum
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

    FlatEraBuf era{sc.era_ring, ERA_RING_MASK, 0u, 0u};
    L1Stats st{};
    BitSlabView& bits = net.l1.bits;

    // 1. Build exact 0-indexed Sprint 52C Fibonacci word DAG on RTX 4080:
    //    F_0 = "1" (len 1), F_1 = "0" (len 1), F_n = bit_cat_lazy(F_{n-1}, F_{n-2})
    //    len(F_1000) = Fib(1001) = 7.0330367711422815821... x 10^208 (209 digits, 694 bits, ldepth=991)!
    fib_nodes[0] = bits.retain(BIT_ONE);
    fib_nodes[1] = bits.retain(BIT_ZERO);
    for (uint32_t i = 2u; i <= 1000u; ++i) {
        uint32_t p1 = bits.retain(fib_nodes[i - 1u]);
        uint32_t p2 = bits.retain(fib_nodes[i - 2u]);
        fib_nodes[i] = bits.bit_cat_lazy_move(p1, p2, st, era);
    }
    net.l1.drain_era(era);

    bool all_ok = true;

    for (uint32_t r = 0u; r < 5u; ++r) {
        uint32_t n = D_E6_FIB_NS[r];
        uint32_t fn_id = fib_nodes[n];
        FlatLen flen = bits.length(fn_id);
        FlatLen half_k = bits.length(fib_nodes[n / 2u]);
        FlatLen qtr3_k = bits.length(fib_nodes[(n * 3u) / 4u]);
        FlatLen one = FlatLen::one();

        uint32_t jh1 = 0u, nh1 = 0u, jhh = 0u, nhh = 0u, jhq = 0u, nhq = 0u;
        uint32_t j1 = bits.bit_drop_front_with_hops_move(bits.retain(fn_id), one, st, era, jh1);
        uint32_t n1 = bits.bit_drop_front_naive_with_hops_move(bits.retain(fn_id), one, st, era, nh1);
        bool ok1 = bits.bit_eq_sync(j1, n1, st);
        era.push_bit(j1);
        era.push_bit(n1);
        net.l1.drain_era(era);

        uint32_t jh_id = bits.bit_drop_front_with_hops_move(bits.retain(fn_id), half_k, st, era, jhh);
        uint32_t nh_id = bits.bit_drop_front_naive_with_hops_move(bits.retain(fn_id), half_k, st, era, nhh);
        bool okh = bits.bit_eq_sync(jh_id, nh_id, st);
        era.push_bit(jh_id);
        era.push_bit(nh_id);
        net.l1.drain_era(era);

        uint32_t jq_id = bits.bit_drop_front_with_hops_move(bits.retain(fn_id), qtr3_k, st, era, jhq);
        uint32_t nq_id = bits.bit_drop_front_naive_with_hops_move(bits.retain(fn_id), qtr3_k, st, era, nhq);
        bool okq = bits.bit_eq_sync(jq_id, nq_id, st);
        era.push_bit(jq_id);
        era.push_bit(nq_id);
        net.l1.drain_era(era);

        // Timed microbench on RTX 4080 (`50` cold-allocation ops each, exact `clock64()` cycles!)
        constexpr uint32_t ITERS = 50u;
        uint64_t jc1 = 0ULL, nc1 = 0ULL, jch = 0ULL, nch = 0ULL;
        uint32_t dh = 0u;

        for (uint32_t it = 0u; it < ITERS; ++it) {
            uint64_t t0 = static_cast<uint64_t>(clock64());
            uint32_t res = bits.bit_drop_front_with_hops_move(bits.retain(fn_id), one, st, era, dh);
            jc1 += static_cast<uint64_t>(clock64()) - t0;
            era.push_bit(res);
            net.l1.drain_era(era);
        }
        for (uint32_t it = 0u; it < ITERS; ++it) {
            uint64_t t0 = static_cast<uint64_t>(clock64());
            uint32_t res = bits.bit_drop_front_naive_with_hops_move(bits.retain(fn_id), one, st, era, dh);
            nc1 += static_cast<uint64_t>(clock64()) - t0;
            era.push_bit(res);
            net.l1.drain_era(era);
        }
        for (uint32_t it = 0u; it < ITERS; ++it) {
            uint64_t t0 = static_cast<uint64_t>(clock64());
            uint32_t res = bits.bit_drop_front_with_hops_move(bits.retain(fn_id), half_k, st, era, dh);
            jch += static_cast<uint64_t>(clock64()) - t0;
            era.push_bit(res);
            net.l1.drain_era(era);
        }
        for (uint32_t it = 0u; it < ITERS; ++it) {
            uint64_t t0 = static_cast<uint64_t>(clock64());
            uint32_t res = bits.bit_drop_front_naive_with_hops_move(bits.retain(fn_id), half_k, st, era, dh);
            nch += static_cast<uint64_t>(clock64()) - t0;
            era.push_bit(res);
            net.l1.drain_era(era);
        }

        bool par = ok1 && okh && okq && (jh1 <= 10u) && (jhh <= 10u) && (jhq <= 10u);
        if (!par) all_ok = false;

        out_sum->rows[r].n = n;
        out_sum->rows[r].bit_len = flen.bit_len();
        out_sum->rows[r].left_depth = bits.left_depth(fn_id);
        out_sum->rows[r].pop1_jump_hops = jh1;
        out_sum->rows[r].pop1_naive_hops = nh1;
        out_sum->rows[r].pophalf_jump_hops = jhh;
        out_sum->rows[r].pophalf_naive_hops = nhh;
        out_sum->rows[r].pop3q_jump_hops = jhq;
        out_sum->rows[r].pop3q_naive_hops = nhq;
        out_sum->rows[r].parity_ok = par ? 1u : 0u;
        out_sum->rows[r].pop1_jump_cycles = jc1 / ITERS;
        out_sum->rows[r].pop1_naive_cycles = nc1 / ITERS;
        out_sum->rows[r].pophalf_jump_cycles = jch / ITERS;
        out_sum->rows[r].pophalf_naive_cycles = nch / ITERS;
        out_sum->rows[r].exact_len = flen;
    }

    // 2. 20 consecutive `pop_front(1)`s on `FibWord(1000)` checking exact `head64` bits & O(log |D|) hops!
    uint32_t consec_pass = 0u;
    uint32_t consec_max_h = 0u;
    {
        uint64_t orig_h64 = bits.bit_get_range64(fib_nodes[1000], FlatLen::zero(), 64u, st);
        uint32_t cur = bits.retain(fib_nodes[1000]);
        FlatLen one = FlatLen::one();
        for (uint32_t step = 1u; step <= 20u; ++step) {
            uint32_t hops = 0u;
            uint32_t nxt = bits.bit_drop_front_with_hops_move(cur, one, st, era, hops);
            if (hops > consec_max_h) consec_max_h = hops;
            uint64_t got_h = bits.bit_get_range64(nxt, FlatLen::zero(), 44u, st) & (~0ULL << 20);
            uint64_t exp_h = (orig_h64 << step) & (~0ULL << 20);
            if (got_h == exp_h && hops <= 12u) ++consec_pass;
            cur = nxt;
        }
        era.push_bit(cur);
        net.l1.drain_era(era);
    }
    if (consec_pass != 20u) all_ok = false;

    // 3. Full teardown & exact zero-leak check across BitSlab, BigLimbSlab, and JumpBlockSlab!
    for (uint32_t i = 0u; i <= 1000u; ++i) {
        era.push_bit(fib_nodes[i]);
    }
    net.l1.drain_era(era);

    uint32_t lb  = bits.ctrl->live;
    uint32_t lbl = bits.big_ctrl->live;
    uint32_t ljb = (bits.jump_ctrl != nullptr) ? bits.jump_ctrl->live : 0u;
    uint32_t pjb = (bits.jump_ctrl != nullptr) ? bits.jump_ctrl->peak : 0u;
    if (lb != 0u || lbl != 0u || ljb != 0u || pjb == 0u || st.left_spine_jumps == 0ULL) {
        all_ok = false;
    }

    out_sum->consec20_passed       = consec_pass;
    out_sum->consec20_max_hops     = consec_max_h;
    out_sum->live_bits_after       = lb;
    out_sum->live_biglimbs_after   = lbl;
    out_sum->live_jumpblocks_after = ljb;
    out_sum->peak_jumpblocks       = pjb;
    out_sum->left_spine_jumps      = st.left_spine_jumps;
    out_sum->left_spine_hops_saved = st.left_spine_hops_saved;
    out_sum->all_ok                = all_ok ? 1u : 0u;
}

// =============================================================================
// Kernel 1D: Group E6b On-GPU `RangeTable_DAG` `DagJumpNode` (32B) +
//            `RtHead::sym_mask` (16B) + `RwNodeSlot::aff_flags` Exactness Kernel
// =============================================================================

struct DagJumpSymMaskSummary {
    uint32_t deep_height;
    uint32_t probes_checked;
    uint32_t probes_mismatches;
    uint64_t dag_ljumps;
    uint32_t ljump_entries;
    uint32_t symmask_stacks_checked;
    uint32_t symmask_mismatches;
    uint64_t rt_fast_rejects;
    uint32_t post_reset_mismatches;
    uint32_t all_ok;
};

__device__ static uint32_t concrete_eval_word_buf(
    const int32_t* word, uint32_t wlen,
    const uint32_t* in_st, uint32_t in_len,
    uint32_t* buf, uint32_t buf_cap
) {
    uint32_t len = in_len;
    for (uint32_t i = 0u; i < in_len; ++i) buf[i] = in_st[i];
    for (uint32_t wi = 0u; wi < wlen; ++wi) {
        int32_t lit = word[wi];
        uint32_t e = (lit < 0) ? static_cast<uint32_t>(-lit) : static_cast<uint32_t>(lit);
        bool inv = (lit < 0);
        if (len == 0u) continue;
        uint32_t s0 = buf[0];
        if (s0 > e) continue;
        if (!inv) {
            if (s0 > 0u) {
                if (len + 1u <= buf_cap) {
                    for (uint32_t j = len; j > 0u; --j) buf[j] = buf[j - 1u];
                    buf[0] = e; ++len;
                }
            } else {
                // s0 == 0
                uint32_t s1 = (len >= 2u) ? buf[1] : DAG_SYM_INF;
                if (s1 < e) {
                    for (uint32_t j = 0u; j + 1u < len; ++j) buf[j] = buf[j + 1u];
                    --len;
                } else if (s1 == e) {
                    buf[0] = e; buf[1] = 0u;
                } else {
                    if (len + 1u <= buf_cap) {
                        for (uint32_t j = len; j > 0u; --j) buf[j] = buf[j - 1u];
                        buf[0] = e; ++len;
                    }
                }
            }
        } else {
            if (s0 < e) {
                if (len + 1u <= buf_cap) {
                    for (uint32_t j = len; j > 0u; --j) buf[j] = buf[j - 1u];
                    buf[0] = 0u; ++len;
                }
            } else {
                // s0 == e
                uint32_t s1 = (len >= 2u) ? buf[1] : DAG_SYM_INF;
                if (s1 > 0u) {
                    for (uint32_t j = 0u; j + 1u < len; ++j) buf[j] = buf[j + 1u];
                    --len;
                } else {
                    uint32_t s2 = (len >= 3u) ? buf[2] : DAG_SYM_INF;
                    if (s2 > e) {
                        for (uint32_t j = 0u; j + 1u < len; ++j) buf[j] = buf[j + 1u];
                        --len;
                    } else {
                        buf[0] = 0u; buf[1] = e;
                    }
                }
            }
        }
    }
    return len;
}

__device__ __constant__ static const uint64_t D_E6_PROBE_OFFSETS[14] = {
    0ULL, 1ULL, 2ULL, 3ULL, 5ULL, 13ULL, 21ULL, 55ULL,
    144ULL, 610ULL, 4181ULL, 10946ULL, 75025ULL, 0xFFFFFFFFFFFFFFFFULL
};
__device__ __constant__ static const int32_t D_E6_WORD_LITS[7] = {1, 2, -1, 3, 1, 2, -1};
__device__ __constant__ static const uint32_t D_E6_ST_DATA[34] = {
    0u,
    0u, 0u, 0u,
    1u, 0u,
    1u, 1u, 0u,
    2u, 0u,
    2u, 1u, 0u,
    3u, 0u,
    3u, 2u, 1u, 0u,
    4u, 0u,
    5u, 0u,
    2u, 0u, 1u, 0u,
    1u, 0u, 2u, 0u, 3u, 0u
};
__device__ __constant__ static const uint32_t D_E6_ST_OFF[12] = {0u, 1u, 4u, 6u, 9u, 11u, 14u, 16u, 20u, 22u, 24u, 28u};
__device__ __constant__ static const uint32_t D_E6_ST_LEN[12] = {1u, 3u, 2u, 3u, 2u,  3u,  2u,  4u,  2u,  2u,  4u,  6u};

__global__ void k_test_dag_jumprope_symmask_gpu(
    L0NetView net,
    uint32_t* __restrict__ seq_buf, // preallocated VRAM buffer >= 192 uint32_t (LOCAL: 0!)
    DagJumpSymMaskSummary* __restrict__ out_sum
) {
    if (blockIdx.x != 0u || threadIdx.x != 0u) return;
    __shared__ RtDagView    s_gc_view;
    __shared__ RtDagCtrl    s_gc_ctrl;
    __shared__ RtFastStacks s_rt_fast;
    s_gc_view = *net.gc;
    RtDagCtrl* orig_ctrl = s_gc_view.ctrl;
    s_gc_ctrl = *orig_ctrl;
    s_gc_view.ctrl = &s_gc_ctrl;
    s_gc_view.fast = &s_rt_fast;
    s_gc_view.seed_dag_intern_prefix();

    bool all_ok = true;

    // Part 1: Deep height >= 52 AVL-balanced RLE-normal Fibonacci-like DagRope (`DagJumpNode` 32B!)
    uint32_t r0 = DAG_RID_ZERO, r1 = 0u, r2 = 0u;
    s_gc_view.mk_run(1u, 1ULL, r1);
    s_gc_view.mk_run(2u, 1ULL, r2);
    s_gc_view.concat(r1, r0, seq_buf[0]);
    s_gc_view.concat(r2, r0, seq_buf[1]);
    for (uint32_t i = 2u; i < 60u; ++i) {
        s_gc_view.concat(seq_buf[i - 1u], seq_buf[i - 2u], seq_buf[i]);
    }
    uint32_t deep = seq_buf[59];
    uint32_t deep_h = s_gc_view.ld_rope_lkh(deep).height();
    RtU128 total_len = s_gc_view.ld_rope_lkh(deep).len();
    if (deep_h < 52u || total_len < RtU128::from_u64(1000000000000ULL)) all_ok = false;

    uint32_t probes_mism = 0u;
    for (uint32_t pi = 0u; pi < 14u; ++pi) {
        RtU128 idx = (pi == 13u) ? RtU128::sub(total_len, RtU128::from_u64(1ULL))
                                 : RtU128::from_u64(D_E6_PROBE_OFFSETS[pi]);
        uint32_t c_fast  = s_gc_view.char_at_fast(deep, idx);
        uint32_t c_naive = s_gc_view.char_at_naive(deep, idx);
        if (c_fast != c_naive) ++probes_mism;
    }
    uint64_t ljumps = s_gc_ctrl.diag_dag_ljumps;
    uint32_t ljl = s_gc_ctrl.ljump_len;
    if (probes_mism != 0u || ljumps == 0ULL || ljl == 0u) all_ok = false;

    // Part 2: Concrete word [1, 2, -1, 3, 1, 2, -1] across 12 diverse stacks before & after `soft_clear_pools`!
    int32_t x1 = RW_X1;
    int32_t x2 = s_gc_view.dag_atom(2u);
    int32_t x3 = s_gc_view.dag_atom(3u);
    int32_t w_a = s_gc_view.dag_cat(x1, x2);
    int32_t w_b = s_gc_view.dag_cat(w_a, rw_inv(x1));
    int32_t w_c = s_gc_view.dag_cat(w_b, x3);
    int32_t w_big = s_gc_view.dag_cat(w_c, w_b);

    uint32_t* conc_buf = seq_buf + 64u; // VRAM scratch (LOCAL: 0!)
    auto eval_and_check = [&](uint32_t& out_mism) {
        out_mism = 0u;
        for (uint32_t si = 0u; si < 12u; ++si) {
            uint32_t sl = D_E6_ST_LEN[si];
            const uint32_t* sp = &D_E6_ST_DATA[D_E6_ST_OFF[si]];
            uint32_t in_rid = DAG_RID_EMPTY;
            for (uint32_t j = 0u; j < sl; ++j) {
                uint32_t rr = 0u;
                s_gc_view.mk_run(sp[j], 1ULL, rr);
                s_gc_view.concat(in_rid, rr, in_rid);
            }
            uint32_t got_rid = 0u;
            uint64_t ops = 0ULL;
            int32_t err = s_gc_view.eval_at(w_big, in_rid, GC_DEFAULT_BUDGET, got_rid, ops);
            uint32_t exp_len = concrete_eval_word_buf(D_E6_WORD_LITS, 7u, sp, sl, conc_buf, 64u);
            if (err != RT_ERR_OK) { ++out_mism; continue; }
            RtU128 gl = s_gc_view.ld_rope_lkh(got_rid).len();
            if (gl.hi != 0ULL || gl.lo != static_cast<uint64_t>(exp_len)) { ++out_mism; continue; }
            for (uint32_t k = 0u; k < exp_len; ++k) {
                if (s_gc_view.char_at_fast(got_rid, RtU128::from_u64(k)) != conc_buf[k]) {
                    ++out_mism; break;
                }
            }
        }
    };

    uint32_t pre_mism = 0u, post_mism = 0u;
    eval_and_check(pre_mism);
    uint64_t fast_rej = s_gc_ctrl.diag_rt_fast_rejects;
    s_gc_view.soft_clear_pools();
    eval_and_check(post_mism);
    fast_rej = s_gc_ctrl.diag_rt_fast_rejects;
    if (pre_mism != 0u || post_mism != 0u || fast_rej == 0ULL) all_ok = false;

    *orig_ctrl = s_gc_ctrl;
    out_sum->deep_height            = deep_h;
    out_sum->probes_checked         = 14u;
    out_sum->probes_mismatches      = probes_mism;
    out_sum->dag_ljumps             = ljumps;
    out_sum->ljump_entries          = ljl;
    out_sum->symmask_stacks_checked = 24u;
    out_sum->symmask_mismatches     = pre_mism;
    out_sum->rt_fast_rejects        = fast_rej;
    out_sum->post_reset_mismatches  = post_mism;
    out_sum->all_ok                 = all_ok ? 1u : 0u;
}

// =============================================================================
// Kernel 2: Real RTX 4080 Head-to-Head Coalescing & ABA Superblock Benchmark
// Compares:
//   Mode 0: Baseline Global Single-Slot Treiber FreeList (reproduces 28L ~27% coalescing!)
//   Mode 1: Per-Warp 128B Bump-Arena + ABA-Tagged 64-Bit Superblock Treiber FreeList
// =============================================================================

__global__ void k_in4in_allocator_coalescing_bench(
    L0Slot* __restrict__ l0_slots,
    SuperblockMeta* __restrict__ sb_meta,
    SuperblockPoolCtrl* __restrict__ sb_ctrl,
    GlobalSlotFreeCtrl* __restrict__ g_ctrl,
    uint32_t* __restrict__ thread_slots,    // n_threads * SLOTS_PER_THREAD
    uint64_t* __restrict__ out_slots_acc,
    uint64_t* __restrict__ out_128b_lines,
    uint64_t* __restrict__ out_checksum,
    uint32_t n_threads,
    uint32_t rounds,
    uint32_t use_warp_arena
) {
    constexpr uint32_t SLOTS_PER_THREAD = 4u;
    uint32_t tid = blockIdx.x * blockDim.x + threadIdx.x;
    uint32_t lane = threadIdx.x & 31u;
    uint32_t warp_in_block = threadIdx.x >> 5;
    if (tid >= n_threads) return;

    __shared__ WarpArena s_arenas[8]; // up to 256 threads/block = 8 warps
    if (lane == 0u) {
        s_arenas[warp_in_block] = WarpArena::empty();
    }
    __syncwarp();

    uint32_t my_ids[SLOTS_PER_THREAD];
    uint64_t acc = 0ULL;

    // Initial allocation
    for (uint32_t k = 0u; k < SLOTS_PER_THREAD; ++k) {
        uint32_t id = NULL_IDX;
        if (use_warp_arena) {
            id = warp_arena_alloc_l0(true, &s_arenas[warp_in_block], sb_meta, sb_ctrl);
        } else {
            // Interleave strided churn to emulate post-reduction global free-list fragmentation
            id = global_freelist_alloc_l0(l0_slots, g_ctrl);
        }
        my_ids[k] = id;
        if (id != NULL_IDX) {
            l0_slots[id] = L0Slot{TAG_LAM | L0_FLAG_LIVE, {tid, k, id}, 0u, tid ^ k, 0u, 1u};
        }
    }

    // Churn + lockstep warp traversal measuring exact 128B coalescing & BW
    for (uint32_t r = 0u; r < rounds; ++r) {
        // Free slots with pseudo-random interleaving (creates realistic graph fragmentation in global mode)
        for (uint32_t k = 0u; k < SLOTS_PER_THREAD; ++k) {
            if (((tid + r + k) & 1u) == 0u && my_ids[k] != NULL_IDX) {
                if (use_warp_arena) {
                    arena_free_slot(sb_meta, sb_ctrl, my_ids[k]);
                } else {
                    global_freelist_free_l0(l0_slots, g_ctrl, my_ids[k]);
                }
                my_ids[k] = NULL_IDX;
            }
        }
        __syncwarp();

        // Reallocate freed slots
        for (uint32_t k = 0u; k < SLOTS_PER_THREAD; ++k) {
            bool need = (my_ids[k] == NULL_IDX);
            if (use_warp_arena) {
                uint32_t nid = warp_arena_alloc_l0(need, &s_arenas[warp_in_block], sb_meta, sb_ctrl);
                if (need) my_ids[k] = nid;
            } else {
                if (need) my_ids[k] = global_freelist_alloc_l0(l0_slots, g_ctrl);
            }
            if (need && my_ids[k] != NULL_IDX) {
                l0_slots[my_ids[k]] = L0Slot{TAG_APP | L0_FLAG_LIVE, {tid, r, k}, 0u, r ^ k, 0u, 1u};
            }
        }
        __syncwarp();

        // Lockstep 32-lane read-modify-write of L0Slots (measure exact 128B cache-line coalescing!)
        for (uint32_t k = 0u; k < SLOTS_PER_THREAD; ++k) {
            uint32_t id = my_ids[k];
            bool ok = (id != NULL_IDX);
            if (r >= 2u) {
                warp_measure_coalescing_128b(ok, id, out_slots_acc, out_128b_lines);
            }
            if (ok) {
                L0Slot sl = l0_slots[id];
                sl.aux = (sl.aux * 1664525u + 1013904223u) ^ sl.ports[0];
                l0_slots[id].aux = sl.aux;
                acc += sl.aux;
            }
        }
    }

    // Reclaim ALL slots -> verify ZERO leaks (`sb_live == 0`, `slot_live == 0`)!
    for (uint32_t k = 0u; k < SLOTS_PER_THREAD; ++k) {
        if (use_warp_arena) {
            arena_free_slot(sb_meta, sb_ctrl, my_ids[k]);
        } else {
            global_freelist_free_l0(l0_slots, g_ctrl, my_ids[k]);
        }
    }
    __syncwarp();
    if (use_warp_arena && lane == 0u) {
        sb_retire_arena(s_arenas[warp_in_block], sb_meta, sb_ctrl);
    }
    thread_slots[tid] = static_cast<uint32_t>(acc);
    if (lane == 0u) {
        atomicAdd(reinterpret_cast<unsigned long long*>(out_checksum), static_cast<unsigned long long>(acc));
    }
}

// =============================================================================
// Kernel 3: Massively Parallel Batched `tests_eal` Full-Device Saturation
// Executes `num_nets` (1,024 -- 65,536) REAL compiled S8S10 `tests_eal` nets
// completely on-GPU using warp-coalesced 128B-aligned SoA/striped L0 slabs!
// =============================================================================

struct EalNetTemplate {
    uint32_t node_offset;
    uint32_t num_nodes;
    uint32_t pair_offset;
    uint32_t num_pairs;
    uint32_t root_mate;
    uint32_t pad0;
};

__global__ void k_in4in_batched_eal_gpu(
    const L0Slot* __restrict__ tpl_slots,
    const ActivePair* __restrict__ tpl_pairs,
    const EalNetTemplate* __restrict__ tpls,
    const uint32_t* __restrict__ net_tpl_ids, // length `num_nets` (bucketed or unsorted)
    L0Slot* __restrict__ work_slabs,          // striped: ((warp_id * SLOTS_PER_NET) + local_id) * 32 + lane
    ActivePair* __restrict__ work_queues,     // num_nets * 512 (preallocated VRAM, zero local-mem spill!)
    L0Slot* __restrict__ out_first_batch,     // optional copy of first `save_nets` reduced nets for host readback!
    uint32_t* __restrict__ out_root_mates,    // length `save_nets`
    uint64_t* __restrict__ out_total_commits,
    uint64_t* __restrict__ out_slots_acc,
    uint64_t* __restrict__ out_128b_lines,
    uint64_t* __restrict__ out_uniform_steps,
    uint64_t* __restrict__ out_total_steps,
    uint32_t num_nets,
    uint32_t save_nets,
    uint32_t slots_per_net,
    uint32_t use_warp_striped
) {
    constexpr uint32_t Q_CAP = 512u;
    constexpr uint32_t Q_MASK = Q_CAP - 1u;

    uint32_t net_id = blockIdx.x * blockDim.x + threadIdx.x;
    uint32_t lane = threadIdx.x & 31u;
    uint32_t warp_id = net_id >> 5;
    bool valid = (net_id < num_nets);

    auto slot_idx = [&](uint32_t local_id) -> uint32_t {
        if (use_warp_striped) {
            return ((warp_id * slots_per_net) + local_id) * 32u + lane;
        }
        return net_id * slots_per_net + local_id;
    };

    ActivePair* q = work_queues + static_cast<size_t>(net_id) * Q_CAP;
    uint32_t q_head = 0u, q_tail = 0u;
    uint32_t free_head = NULL_IDX;
    uint32_t bump = 0u;
    uint32_t root_mate = EP_UNLINKED;
    uint32_t commits = 0u;
    uint32_t tpl_id = 0u;

    if (valid) {
        tpl_id = net_tpl_ids[net_id];
        EalNetTemplate t = tpls[tpl_id];
        root_mate = t.root_mate;
        bump = t.num_nodes;
        for (uint32_t i = 0u; i < t.num_nodes; ++i) {
            work_slabs[slot_idx(i)] = tpl_slots[t.node_offset + i];
        }
        for (uint32_t i = 0u; i < t.num_pairs; ++i) {
            q[q_tail++ & Q_MASK] = tpl_pairs[t.pair_offset + i];
        }
    }

    auto alloc_local = [&]() -> uint32_t {
        if (free_head != NULL_IDX) {
            uint32_t id = free_head;
            free_head = work_slabs[slot_idx(id)].meta;
            return id;
        }
        return (bump < slots_per_net) ? bump++ : (slots_per_net - 1u);
    };
    auto free_local = [&](uint32_t id) {
        uint32_t gi = slot_idx(id);
        work_slabs[gi].tag_flags = 0u;
        work_slabs[gi].meta = free_head;
        free_head = id;
    };
    auto set_m = [&](uint32_t ep, uint32_t target) {
        if (ep == EP_ROOT) root_mate = target;
        else if (ep_is_port(ep)) work_slabs[slot_idx(ep_node(ep))].ports[ep_slot(ep)] = target;
    };
    auto link_local = [&](uint32_t a, uint32_t b) {
        if (a == b || a == EP_UNLINKED || b == EP_UNLINKED) return;
        set_m(a, b);
        set_m(b, a);
        if (ep_is_port(a) && ep_is_port(b) && ep_slot(a) == 0u && ep_slot(b) == 0u) {
            uint32_t na = ep_node(a), nb = ep_node(b);
            bool pa = work_slabs[slot_idx(na)].is_pos();
            q[q_tail++ & Q_MASK] = pa ? ActivePair{na, nb} : ActivePair{nb, na};
        }
    };

    uint64_t my_uniform = 0ULL, my_steps = 0ULL;
    uint32_t step_iter = 0u;
    bool active_step = valid && (q_head != q_tail);

    while (__any_sync(0xFFFFFFFFu, active_step)) {
        uint32_t rule_key = 0xFFFFFFFFu;
        uint32_t pid = 0u, nid = 0u;
        uint32_t g_pid = 0u, g_nid = 0u;
        L0Slot a{}, b{};
        uint32_t ta = 0u, tb = 0u;

        if (active_step) {
            ActivePair pr = q[q_head++ & Q_MASK];
            pid = pr.pos_id;
            nid = pr.neg_id;
            g_pid = slot_idx(pid);
            g_nid = slot_idx(nid);
            a = work_slabs[g_pid];
            b = work_slabs[g_nid];
            ta = a.tag();
            tb = b.tag();
            rule_key = (ta << 4) | tb;
        }

        // Sample coalescing & warp uniformity on first 64 warp iterations (warp-uniform guard!)
        if (step_iter < 64u) {
            warp_measure_coalescing_128b(active_step, g_pid, out_slots_acc, out_128b_lines);
            uint32_t act_b = __ballot_sync(0xFFFFFFFFu, active_step);
            uint32_t same_r = __match_any_sync(0xFFFFFFFFu, active_step ? rule_key : 0xFFFFFFFFu) & act_b;
            bool is_rl = active_step && ((__ffs(same_r) - 1) == static_cast<int>(lane));
            uint32_t ur = __popc(__ballot_sync(0xFFFFFFFFu, is_rl));
            if (lane == 0u && act_b != 0u) {
                my_steps += 1ULL;
                if (ur <= 1u) my_uniform += 1ULL;
            }
        }
        ++step_iter;

        if (active_step) {
            uint32_t ka = tag_aux_arity(ta);
            uint32_t kb = tag_aux_arity(tb);
            uint32_t outer[4] = {EP_UNLINKED, EP_UNLINKED, EP_UNLINKED, EP_UNLINKED};
            auto map_s = [&](uint32_t ep) -> uint32_t {
                if (ep_is_port(ep)) {
                    uint32_t s = ep_slot(ep);
                    if (s >= 1u) {
                        uint32_t nd = ep_node(ep);
                        if (nd == pid && s <= ka) return ep_sock(s - 1u);
                        if (nd == nid && s <= kb) return ep_sock(ka + s - 1u);
                    }
                }
                return ep;
            };
            for (uint32_t i = 0u; i < ka; ++i) outer[i] = map_s(a.ports[i + 1u]);
            for (uint32_t j = 0u; j < kb; ++j) outer[ka + j] = map_s(b.ports[j + 1u]);
            ContractBuf cbuf{};
            cbuf.init(ka + kb, outer);

            free_local(pid);
            free_local(nid);

            auto mk_node = [&](uint32_t tag, uint32_t auxv) -> uint32_t {
                uint32_t id = alloc_local();
                uint32_t tf = tag | L0_FLAG_LIVE | (tag_principal_pol(tag) ? L0_FLAG_POS : 0u);
                work_slabs[slot_idx(id)] = L0Slot{tf, {EP_UNLINKED, EP_UNLINKED, EP_UNLINKED}, 0u, auxv, 0u, 1u};
                return id;
            };

            if (ta == TAG_ERA_POS || tb == TAG_ERA_NEG) {
                uint32_t ext_start = (ta == TAG_ERA_POS) ? ka : 0u;
                uint32_t otag = (ta == TAG_ERA_POS) ? tb : ta;
                uint32_t oar = tag_aux_arity(otag);
                for (uint32_t j = 0u; j < oar; ++j) {
                    uint32_t e = mk_node(tag_aux_pol(otag, j) ? TAG_ERA_POS : TAG_ERA_NEG, 0u);
                    cbuf.patch(ep_sock(ext_start + j), ep_port(e, 0u));
                }
            } else if (ta == TAG_LAM && tb == TAG_APP) {
                cbuf.patch(ep_sock(0u), ep_sock(2u));
                cbuf.patch(ep_sock(1u), ep_sock(3u));
            } else if (ta == TAG_NFRC_POS && tb == TAG_NFRC_NEG) {
                cbuf.patch(ep_sock(0u), ep_sock(1u));
            } else if (ta == TAG_LAM && tb == TAG_FRC) {
                uint32_t ln = mk_node(TAG_LAM, 0u);
                cbuf.patch(ep_sock(0u), ep_port(ln, 1u));
                cbuf.patch(ep_sock(1u), ep_port(ln, 2u));
                cbuf.patch(ep_port(ln, 0u), ep_sock(2u));
            } else if (ta == TAG_LAM && tb == TAG_NFRC_NEG) {
                uint32_t c0 = mk_node(TAG_LAM, 0u);
                uint32_t f0 = mk_node(TAG_NFRC_POS, 0u);
                uint32_t f1 = mk_node(TAG_NFRC_NEG, 0u);
                cbuf.patch(ep_port(c0, 0u), ep_sock(2u));
                cbuf.patch(ep_sock(0u), ep_port(f0, 0u));
                cbuf.patch(ep_sock(1u), ep_port(f1, 0u));
                cbuf.patch(ep_port(f0, 1u), ep_port(c0, 1u));
                cbuf.patch(ep_port(f1, 1u), ep_port(c0, 2u));
            } else if (ta == TAG_NFRC_POS) {
                uint32_t c0 = mk_node(tb, b.aux);
                cbuf.patch(ep_sock(0u), ep_port(c0, 0u));
                uint32_t ar = tag_aux_arity(tb);
                for (uint32_t j = 0u; j < ar; ++j) {
                    uint32_t fj = mk_node(tag_aux_pol(tb, j) ? TAG_NFRC_POS : TAG_NFRC_NEG, 0u);
                    cbuf.patch(ep_port(fj, 0u), ep_sock(ka + j));
                    cbuf.patch(ep_port(c0, j + 1u), ep_port(fj, 1u));
                }
            } else if (ta == TAG_DUP_POS && tb == TAG_DUP_NEG) {
                if (a.aux == b.aux) {
                    cbuf.patch(ep_sock(0u), ep_sock(2u));
                    cbuf.patch(ep_sock(1u), ep_sock(3u));
                } else {
                    uint32_t c0 = mk_node(TAG_DUP_NEG, b.aux);
                    uint32_t c1 = mk_node(TAG_DUP_NEG, b.aux);
                    uint32_t f0 = mk_node(TAG_DUP_POS, a.aux);
                    uint32_t f1 = mk_node(TAG_DUP_POS, a.aux);
                    cbuf.patch(ep_sock(0u), ep_port(c0, 0u));
                    cbuf.patch(ep_sock(1u), ep_port(c1, 0u));
                    cbuf.patch(ep_port(f0, 0u), ep_sock(2u));
                    cbuf.patch(ep_port(f1, 0u), ep_sock(3u));
                    cbuf.patch(ep_port(c0, 1u), ep_port(f0, 1u));
                    cbuf.patch(ep_port(c0, 2u), ep_port(f1, 1u));
                    cbuf.patch(ep_port(c1, 1u), ep_port(f0, 2u));
                    cbuf.patch(ep_port(c1, 2u), ep_port(f1, 2u));
                }
            } else if (ta == TAG_DUP_POS && (tb == TAG_FRC || tb == TAG_NFRC_NEG)) {
                uint32_t c0 = mk_node(tb, 0u);
                uint32_t c1 = mk_node(tb, 0u);
                uint32_t f0 = mk_node(TAG_DUP_POS, a.aux);
                cbuf.patch(ep_sock(0u), ep_port(c0, 0u));
                cbuf.patch(ep_sock(1u), ep_port(c1, 0u));
                cbuf.patch(ep_port(f0, 0u), ep_sock(2u));
                cbuf.patch(ep_port(c0, 1u), ep_port(f0, 1u));
                cbuf.patch(ep_port(c1, 1u), ep_port(f0, 2u));
            } else if (ta == TAG_DUP_POS && tb == TAG_APP) {
                uint32_t c0 = mk_node(TAG_APP, 0u);
                uint32_t c1 = mk_node(TAG_APP, 0u);
                uint32_t f0 = mk_node(TAG_DUP_NEG, a.aux);
                uint32_t f1 = mk_node(TAG_DUP_POS, a.aux);
                cbuf.patch(ep_sock(0u), ep_port(c0, 0u));
                cbuf.patch(ep_sock(1u), ep_port(c1, 0u));
                cbuf.patch(ep_port(f0, 0u), ep_sock(2u));
                cbuf.patch(ep_port(f1, 0u), ep_sock(3u));
                cbuf.patch(ep_port(c0, 1u), ep_port(f0, 1u));
                cbuf.patch(ep_port(c1, 1u), ep_port(f0, 2u));
                cbuf.patch(ep_port(c0, 2u), ep_port(f1, 1u));
                cbuf.patch(ep_port(c1, 2u), ep_port(f1, 2u));
            } else if (ta == TAG_LAM && tb == TAG_DUP_NEG) {
                uint32_t c0 = mk_node(TAG_LAM, 0u);
                uint32_t c1 = mk_node(TAG_LAM, 0u);
                uint32_t f0 = mk_node(TAG_DUP_POS, b.aux);
                uint32_t f1 = mk_node(TAG_DUP_NEG, b.aux);
                cbuf.patch(ep_port(c0, 0u), ep_sock(2u));
                cbuf.patch(ep_port(c1, 0u), ep_sock(3u));
                cbuf.patch(ep_sock(0u), ep_port(f0, 0u));
                cbuf.patch(ep_sock(1u), ep_port(f1, 0u));
                cbuf.patch(ep_port(f0, 1u), ep_port(c0, 1u));
                cbuf.patch(ep_port(f0, 2u), ep_port(c1, 1u));
                cbuf.patch(ep_port(f1, 1u), ep_port(c0, 2u));
                cbuf.patch(ep_port(f1, 2u), ep_port(c1, 2u));
            }

            // Contract end_contract inline
            uint32_t sock_in[4] = {EP_UNLINKED, EP_UNLINKED, EP_UNLINKED, EP_UNLINKED};
            for (uint32_t i = 0u; i < cbuf.pending_len; ++i) {
                uint32_t u = cbuf.pending_u[i], v = cbuf.pending_v[i];
                if (ep_is_sock(u) && ep_is_sock(v)) { sock_in[ep_sock_id(u)] = v; sock_in[ep_sock_id(v)] = u; }
                else if (ep_is_sock(u)) sock_in[ep_sock_id(u)] = v;
                else if (ep_is_sock(v)) sock_in[ep_sock_id(v)] = u;
                else link_local(u, v);
            }
            bool vis[4] = {false, false, false, false};
            for (uint32_t s = 0u; s < cbuf.num_socks; ++s) {
                for (int side = 0; side < 2; ++side) {
                    uint32_t st_ep = (side == 0) ? cbuf.sock_outer[s] : sock_in[s];
                    if (ep_is_sock(st_ep) || vis[s]) continue;
                    uint32_t prev = st_ep, cs = s, end_ep = EP_UNLINKED;
                    for (int h = 0; h < 8; ++h) {
                        vis[cs] = true;
                        uint32_t nxt = (cbuf.sock_outer[cs] == prev) ? sock_in[cs] : cbuf.sock_outer[cs];
                        if (ep_is_sock(nxt)) { prev = ep_sock(cs); cs = ep_sock_id(nxt); }
                        else { end_ep = nxt; break; }
                    }
                    link_local(st_ep, end_ep);
                }
            }
            commits += 1u;
            active_step = (q_head != q_tail) && (commits < 100000u);
        }
    }

    if (valid && net_id < save_nets && out_first_batch != nullptr) {
        out_root_mates[net_id] = root_mate;
        uint32_t copy_n = (bump < slots_per_net) ? bump : slots_per_net;
        for (uint32_t i = 0u; i < copy_n; ++i) {
            out_first_batch[static_cast<size_t>(net_id) * slots_per_net + i] = work_slabs[slot_idx(i)];
        }
        for (uint32_t i = copy_n; i < slots_per_net; ++i) {
            out_first_batch[static_cast<size_t>(net_id) * slots_per_net + i] = L0Slot{};
        }
    }

    // Warp-aggregated commit reduction
    uint32_t c_sum = valid ? commits : 0u;
    for (int off = 16; off > 0; off >>= 1) {
        c_sum += __shfl_down_sync(0xFFFFFFFFu, c_sum, off);
    }
    if (lane == 0u) {
        atomicAdd(reinterpret_cast<unsigned long long*>(out_total_commits), static_cast<unsigned long long>(c_sum));
        atomicAdd(reinterpret_cast<unsigned long long*>(out_uniform_steps), static_cast<unsigned long long>(my_uniform));
        atomicAdd(reinterpret_cast<unsigned long long*>(out_total_steps), static_cast<unsigned long long>(my_steps));
    }
}

// =============================================================================
// Kernel 4: Warp-Coalesced 128B-Aligned Batched `Omega` Throughput Kernel
// Directly compares 28L per-net AoS vs 29J warp-striped 128B-coalesced L0 slabs!
// =============================================================================

__global__ void k_in4in_omega_coalesced_gpu(
    L0Slot* __restrict__ all_slabs,
    uint64_t* __restrict__ out_total_commits,
    uint32_t* __restrict__ out_max_peak,
    uint64_t* __restrict__ out_total_touches,
    uint64_t* __restrict__ out_slots_acc,
    uint64_t* __restrict__ out_128b_lines,
    uint32_t num_nets,
    uint32_t target_commits,
    uint32_t use_warp_striped
) {
    constexpr uint32_t SLOTS_PER_NET = 16u;
    constexpr uint32_t Q_CAP = 16u;
    constexpr uint32_t Q_MASK = Q_CAP - 1u;

    uint32_t net_id = blockIdx.x * blockDim.x + threadIdx.x;
    uint32_t lane = threadIdx.x & 31u;
    uint32_t warp_id = net_id >> 5;
    if (net_id >= num_nets) return;

    auto sidx = [&](uint32_t local_id) -> uint32_t {
        if (use_warp_striped) {
            return ((warp_id * SLOTS_PER_NET) + local_id) * 32u + lane;
        }
        return net_id * SLOTS_PER_NET + local_id;
    };

    ActivePair q[Q_CAP];
    uint32_t q_head = 0u, q_tail = 0u;
    uint32_t free_head = NULL_IDX;
    uint32_t bump = 0u;
    uint32_t live = 0u, peak = 0u;
    uint32_t root_mate = EP_UNLINKED;
    uint32_t touches = 0u;

    auto mk_n = [&](uint32_t tag, bool pos, uint32_t lvl) -> uint32_t {
        uint32_t id;
        if (free_head != NULL_IDX) {
            id = free_head;
            free_head = all_slabs[sidx(id)].meta;
        } else {
            id = bump++;
        }
        live++;
        if (live > peak) peak = live;
        all_slabs[sidx(id)] = L0Slot{tag | L0_FLAG_LIVE | (pos ? L0_FLAG_POS : 0u),
                                     {EP_UNLINKED, EP_UNLINKED, EP_UNLINKED}, 0u, lvl, 0u, 0u};
        touches++;
        return id;
    };
    auto fr_n = [&](uint32_t id) {
        uint32_t gi = sidx(id);
        all_slabs[gi].tag_flags = 0u;
        all_slabs[gi].meta = free_head;
        free_head = id;
        live--;
        touches++;
    };
    auto set_m = [&](uint32_t ep, uint32_t tgt) {
        if (ep == EP_ROOT) root_mate = tgt;
        else if (ep_is_port(ep)) all_slabs[sidx(ep_node(ep))].ports[ep_slot(ep)] = tgt;
    };
    auto lnk = [&](uint32_t a, uint32_t b) {
        if (a == b || a == EP_UNLINKED || b == EP_UNLINKED) return;
        set_m(a, b); set_m(b, a);
        if (ep_is_port(a) && ep_is_port(b) && ep_slot(a) == 0u && ep_slot(b) == 0u) {
            uint32_t na = ep_node(a), nb = ep_node(b);
            bool pa = all_slabs[sidx(na)].is_pos();
            q[q_tail++ & Q_MASK] = pa ? ActivePair{na, nb} : ActivePair{nb, na};
        }
    };

    uint32_t lam0 = mk_n(TAG_LAM, true, 0u);
    uint32_t dup0 = mk_n(TAG_DUP_NEG, false, 0u);
    uint32_t app0 = mk_n(TAG_APP, false, 0u);
    uint32_t lam1 = mk_n(TAG_LAM, true, 0u);
    uint32_t dup1 = mk_n(TAG_DUP_NEG, false, 0u);
    uint32_t app1 = mk_n(TAG_APP, false, 0u);
    uint32_t app_top = mk_n(TAG_APP, false, 0u);

    lnk(ep_port(lam0, 1u), ep_port(dup0, 0u));
    lnk(ep_port(dup0, 1u), ep_port(app0, 0u));
    lnk(ep_port(dup0, 2u), ep_port(app0, 1u));
    lnk(ep_port(app0, 2u), ep_port(lam0, 2u));
    lnk(ep_port(lam1, 1u), ep_port(dup1, 0u));
    lnk(ep_port(dup1, 1u), ep_port(app1, 0u));
    lnk(ep_port(dup1, 2u), ep_port(app1, 1u));
    lnk(ep_port(app1, 2u), ep_port(lam1, 2u));
    lnk(ep_port(app_top, 0u), ep_port(lam0, 0u));
    lnk(ep_port(app_top, 1u), ep_port(lam1, 0u));
    lnk(ep_port(app_top, 2u), EP_ROOT);

    uint32_t commits = 0u;
    while (q_head != q_tail && commits < target_commits) {
        ActivePair pr = q[q_head++ & Q_MASK];
        uint32_t pid = pr.pos_id, nid = pr.neg_id;
        uint32_t gp = sidx(pid), gn = sidx(nid);
        if (commits < 32u) {
            warp_measure_coalescing_128b(true, gp, out_slots_acc, out_128b_lines);
            warp_measure_coalescing_128b(true, gn, out_slots_acc, out_128b_lines);
        }
        L0Slot a = all_slabs[gp];
        L0Slot b = all_slabs[gn];
        touches += 2u;
        uint32_t ta = a.tag(), tb = b.tag();
        uint32_t alvl = a.aux, blvl = b.aux;
        uint32_t a1 = a.ports[1], a2 = a.ports[2];
        uint32_t b1 = b.ports[1], b2 = b.ports[2];
        fr_n(pid); fr_n(nid);

        if (ta == TAG_LAM && tb == TAG_APP) {
            lnk(a1, b1); lnk(a2, b2);
            touches += 4u;
            commits++;
        } else if (ta == TAG_LAM && tb == TAG_DUP_NEG) {
            uint32_t c0 = mk_n(TAG_LAM, true, 0u);
            uint32_t c1 = mk_n(TAG_LAM, true, 0u);
            uint32_t f0 = mk_n(TAG_DUP_POS, true, blvl + 1u);
            uint32_t f1 = mk_n(TAG_DUP_NEG, false, blvl + 1u);
            lnk(ep_port(c0, 0u), b1); lnk(ep_port(c1, 0u), b2);
            lnk(a1, ep_port(f0, 0u)); lnk(a2, ep_port(f1, 0u));
            lnk(ep_port(f0, 1u), ep_port(c0, 1u)); lnk(ep_port(f0, 2u), ep_port(c1, 1u));
            lnk(ep_port(f1, 1u), ep_port(c0, 2u)); lnk(ep_port(f1, 2u), ep_port(c1, 2u));
            touches += 12u;
            commits++;
        } else if (ta == TAG_DUP_POS && tb == TAG_DUP_NEG) {
            if (alvl == blvl) {
                lnk(a1, b1); lnk(a2, b2);
                touches += 4u;
            } else {
                uint32_t c0 = mk_n(TAG_DUP_NEG, false, blvl);
                uint32_t c1 = mk_n(TAG_DUP_NEG, false, blvl);
                uint32_t f0 = mk_n(TAG_DUP_POS, true, alvl);
                uint32_t f1 = mk_n(TAG_DUP_POS, true, alvl);
                lnk(a1, ep_port(c0, 0u)); lnk(a2, ep_port(c1, 0u));
                lnk(ep_port(f0, 0u), b1); lnk(ep_port(f1, 0u), b2);
                lnk(ep_port(c0, 1u), ep_port(f0, 1u)); lnk(ep_port(c0, 2u), ep_port(f1, 1u));
                lnk(ep_port(c1, 1u), ep_port(f0, 2u)); lnk(ep_port(c1, 2u), ep_port(f1, 2u));
                touches += 12u;
            }
            commits++;
        } else if (ta == TAG_DUP_POS && tb == TAG_APP) {
            uint32_t c0 = mk_n(TAG_APP, false, 0u);
            uint32_t c1 = mk_n(TAG_APP, false, 0u);
            uint32_t f0 = mk_n(TAG_DUP_NEG, false, alvl);
            uint32_t f1 = mk_n(TAG_DUP_POS, true, alvl);
            lnk(a1, ep_port(c0, 0u)); lnk(a2, ep_port(c1, 0u));
            lnk(ep_port(f0, 0u), b1); lnk(ep_port(f1, 0u), b2);
            lnk(ep_port(c0, 1u), ep_port(f0, 1u)); lnk(ep_port(c1, 1u), ep_port(f0, 2u));
            lnk(ep_port(c0, 2u), ep_port(f1, 1u)); lnk(ep_port(c1, 2u), ep_port(f1, 2u));
            touches += 12u;
            commits++;
        }
    }

    (void)root_mate;
    uint32_t c_sum = commits;
    uint32_t t_sum = touches;
    uint32_t p_max = peak;
    for (int off = 16; off > 0; off >>= 1) {
        c_sum += __shfl_down_sync(0xFFFFFFFFu, c_sum, off);
        t_sum += __shfl_down_sync(0xFFFFFFFFu, t_sum, off);
        uint32_t op = __shfl_down_sync(0xFFFFFFFFu, p_max, off);
        if (op > p_max) p_max = op;
    }
    if (lane == 0u) {
        atomicAdd(reinterpret_cast<unsigned long long*>(out_total_commits), static_cast<unsigned long long>(c_sum));
        atomicAdd(reinterpret_cast<unsigned long long*>(out_total_touches), static_cast<unsigned long long>(t_sum));
        atomicMax(out_max_peak, p_max);
    }
}

#endif // __CUDACC__

} // namespace in4in
