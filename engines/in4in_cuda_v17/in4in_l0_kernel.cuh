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
    uint64_t fixes_ge_one_beta_hits;
    uint64_t fixes_ge_one_loop_hits;
    uint64_t fixes_ge_one_audited;
    uint64_t fixes_ge_one_audit_mismatches;
    uint64_t l1_comb_orbit_jumps;
    uint32_t d_max;
    uint32_t _v16_pad;
    uint64_t potband_checks;
    uint64_t potband_violations;
    uint64_t p0_phi0_collapses;
    uint64_t p0_r1_collapses;
    uint64_t nb_la_pot0_o1_hits;
    uint64_t nb_la_band_o1_hits;
    uint32_t halted;
    uint32_t error_code;
};

struct GpuTermNode {
    uint32_t kind_box; // bits 0..1: 0=Var, 1=Lam, 2=App; bit 2: boxable closed Lam
    uint32_t a;
    uint32_t b;
    uint32_t _pad;
};

template <bool SL = false>
struct L0NetViewT {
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
    L1StoreViewT<SL>    l1;
    L0RwSlot*           l0_rw;
    L0BkRwSlot*         l0_bk_rw;
    uint32_t*           l0_origins; // Compact parallel origin array indexed by L0 slot (0B ABI growth!)
    L0PotSlot*          l0_pots;    // Track 70J1 (`v16`): Compact 8B parallel port-potential array (+0B to L0Slot!)
    RtDagViewT<SL>*     gc;
    const GpuTermNode*  term_nodes; // Optional read-only AST table strictly for Demand-Walk ClosedBox
    L1WorkerScratch*    dw_scratch; // Optional idle scratch strictly for Demand-Walk ClosedBox emit

    template <bool NewSL>
    __host__ __device__ __forceinline__ L0NetViewT<NewSL> to_mode(RtDagViewT<NewSL>* new_gc) const {
        return L0NetViewT<NewSL>{
            l0_slots, l0_bk, sb_meta, sb_ctrl, active_ring, ctrl,
            req_cells, req_rc, ack_cells, ack_rc,
            l1.template to_mode<NewSL>(),
            l0_rw, l0_bk_rw, l0_origins, l0_pots, new_gc, term_nodes, dw_scratch
        };
    }

    // Track 70J1 (`v16`) Potential-Band Tracking, Audit & O(1) `P0_R1` Double-Squeeze Collapse Helpers
    // (Compile-time disabled for `SL=true` Demand-Walk; `IN4IN_NOINLINE` cold paths keep `LOCAL: 0`!)
    __host__ __device__ __forceinline__ bool pot_track_enabled() const {
        if constexpr (SL) return false;
        else return (l0_pots != nullptr) && ((ctrl->v04_flags & V16_FLAG_POT_TRACK) != 0u);
    }

    __host__ __device__ __forceinline__ void pot_set(
        uint32_t nid, uint16_t p0, uint16_t p1, uint16_t p2, uint16_t src = 0u
    ) const {
        if constexpr (!SL) {
            if (l0_pots != nullptr && ((ctrl->v04_flags & V16_FLAG_POT_TRACK) != 0u) && nid != NULL_IDX) {
                l0_pots[nid] = L0PotSlot{{p0, p1, p2}, src};
            }
        }
    }

    __host__ __device__ __forceinline__ L0PotSlot pot_get(uint32_t nid) const {
        if constexpr (!SL) {
            if (l0_pots != nullptr && ((ctrl->v04_flags & V16_FLAG_POT_TRACK) != 0u) && nid != NULL_IDX) {
                return l0_pots[nid];
            }
        }
        return L0PotSlot{{0u, 0u, 0u}, 0u};
    }

    __host__ __device__ __forceinline__ uint16_t pot_shift_u16(uint16_t base, uint32_t w) const {
        if (w == ROPE_ID) return base;
        int32_t shv = 0;
        if (l1.sh_exact(w, shv)) {
            int32_t v = static_cast<int32_t>(base) + shv;
            if (v >= 0 && v <= 65535) return static_cast<uint16_t>(v);
        }
        return base;
    }

    __host__ __device__ IN4IN_NOINLINE void pot_audit_wire_cold(
        uint16_t pa, uint16_t pb, uint32_t w
    ) const {
        if constexpr (!SL) {
            if ((ctrl->v04_flags & V16_FLAG_AUDIT_POTBAND) == 0u) return;
            ctr_add_u64(&ctrl->potband_checks, 1ULL);
            uint32_t dm = ctrl->d_max;
            int32_t shv = 0;
            bool ok = (static_cast<uint32_t>(pa) <= dm) &&
                      (static_cast<uint32_t>(pb) <= dm) &&
                      l1.sh_exact(w, shv) &&
                      (shv == static_cast<int32_t>(pb) - static_cast<int32_t>(pa)) &&
                      (l1.ts(w) <= static_cast<int32_t>(pa) + 1);
            if (!ok) {
                ctr_add_u64(&ctrl->potband_violations, 1ULL);
                cta_atomic_store_u32(&ctrl->error_code, 0xBAD00008u);
            }
        }
    }

    __host__ __device__ __forceinline__ bool pot_free_end_info(
        const ContractBuf& buf, uint32_t ep, uint16_t& out_pa_fe, uint16_t& out_p_mid, int32_t& out_r_budget
    ) const {
        if constexpr (SL) {
            (void)buf; (void)ep; (void)out_pa_fe; (void)out_p_mid; (void)out_r_budget;
            return false;
        } else {
            uint32_t real_ep = ep_is_sock(ep) ? buf.sock_outer[ep_sock_id(ep)] : ep;
            if (!ep_is_port(real_ep)) return false;
            uint32_t nid = ep_node(real_ep);
            uint32_t s   = ep_slot(real_ep);
            const L0Slot& sl = l0_slots[nid];
            if (!sl.is_live() || !tag_is_free_end(sl.tag(), s)) return false;
            uint16_t pa_fe = l0_pots[nid].p[s];
            uint32_t w_port = (sl.bk_handle != 0u) ? l0_bk[sl.bk_handle].w[s] : ROPE_ID;
            if (w_port == ROPE_ID) {
                out_pa_fe = pa_fe;
                out_p_mid = pa_fe;
                out_r_budget = 1;
                return true;
            }
            int32_t swp = 0;
            if (l1.ts(w_port) <= 1 && l1.sh_exact(w_port, swp) && swp >= 0) {
                int32_t pm = static_cast<int32_t>(pa_fe) + swp;
                if (pm >= 0 && pm <= 65535) {
                    out_pa_fe = pa_fe;
                    out_p_mid = static_cast<uint16_t>(pm);
                    out_r_budget = 1 + swp;
                    return true;
                }
            }
            return false;
        }
    }

    // O(1) Metadata-Only `P0_R1` collapse for wire `w` oriented FROM free-end (`pa`) TO `pb`:
    __host__ __device__ IN4IN_NOINLINE void try_p0_r1_collapse_from_fe_cold(
        uint16_t pa, uint16_t pb, uint32_t& w, int32_t& w_rw, L1Stats& l1_st, FlatEraBuf& era
    ) const {
        if constexpr (!SL) {
            if ((ctrl->v04_flags & V16_FLAG_AUDIT_POTBAND) != 0u) pot_audit_wire_cold(pa, pb, w);
            if ((ctrl->v04_flags & V16_FLAG_P0_R1_COLLAPSE) == 0u) return;
            int32_t shv = 0;
            bool ok_sh = l1.sh_exact(w, shv);
            bool by_p0 = (pa == 0u);
            bool by_r1 = (!by_p0 && ok_sh && l1.ts(w) <= 1 && shv >= 0);
            if (!by_p0 && !by_r1) return;
            int32_t d = by_p0 ? static_cast<int32_t>(pb) : shv;
            if (d < 0) return;
            bool already = (d == 0)
                ? (w == ROPE_ID)
                : (l1.kind(w) == ROPE_KIND_BSHIFT && !l1.towards_b(w) && l1.m_or_d(w) == 0 && l1.bshift_k(w) == d);
            if (!already) {
                uint32_t nw = (d == 0) ? ROPE_ID : ((d == 1) ? ROPE_X0 : l1.mk_bshift(0, d, false, l1_st, era));
                era.push_rope(w);
                w = nw;
                if (by_p0) ctr_add_u64(&ctrl->p0_phi0_collapses, 1ULL);
                else       ctr_add_u64(&ctrl->p0_r1_collapses, 1ULL);
            }
            if (track_rw()) w_rw = gc->dag_shift(d);
            if ((ctrl->v04_flags & V16_FLAG_AUDIT_POTBAND) != 0u) pot_audit_wire_cold(pa, pb, w);
        }
    }

    // O(1) Metadata-Only `P0_R1` collapse for wire `w` oriented FROM `pa` TO free-end (`pb`):
    __host__ __device__ IN4IN_NOINLINE void try_p0_r1_collapse_to_fe_cold(
        uint16_t pa, uint16_t pb, uint32_t& w, int32_t& w_rw, L1Stats& l1_st, FlatEraBuf& era
    ) const {
        if constexpr (!SL) {
            if ((ctrl->v04_flags & V16_FLAG_AUDIT_POTBAND) != 0u) pot_audit_wire_cold(pa, pb, w);
            if ((ctrl->v04_flags & V16_FLAG_P0_R1_COLLAPSE) == 0u) return;
            int32_t shv = 0;
            bool ok_sh = l1.sh_exact(w, shv);
            bool by_p0 = (pb == 0u);
            bool by_r1 = (!by_p0 && ok_sh && (l1.ts(w) + shv) <= 1 && (-shv) >= 0);
            if (!by_p0 && !by_r1) return;
            int32_t d_rev = by_p0 ? static_cast<int32_t>(pa) : (-shv);
            if (d_rev < 0) return;
            bool already = (d_rev == 0)
                ? (w == ROPE_ID)
                : (l1.kind(w) == ROPE_KIND_BSHIFT && l1.towards_b(w) && l1.m_or_d(w) == 0 && l1.bshift_k(w) == d_rev);
            if (!already) {
                uint32_t nw = (d_rev == 0) ? ROPE_ID : ((d_rev == 1) ? ROPE_DEL0_FWD : l1.mk_bshift(0, d_rev, true, l1_st, era));
                era.push_rope(w);
                w = nw;
                if (by_p0) ctr_add_u64(&ctrl->p0_phi0_collapses, 1ULL);
                else       ctr_add_u64(&ctrl->p0_r1_collapses, 1ULL);
            }
            if (track_rw()) w_rw = gc->dag_pow1(d_rev);
            if ((ctrl->v04_flags & V16_FLAG_AUDIT_POTBAND) != 0u) pot_audit_wire_cold(pa, pb, w);
        }
    }

    __host__ __device__ IN4IN_NOINLINE void try_p0_r1_collapse_wire_cold(
        const ContractBuf& buf, uint32_t ep_a, uint32_t ep_b,
        uint16_t pa, uint16_t pb, uint32_t& w, int32_t& w_rw,
        L1Stats& l1_st, FlatEraBuf& era
    ) const {
        if constexpr (!SL) {
            if ((ctrl->v04_flags & V16_FLAG_AUDIT_POTBAND) != 0u) pot_audit_wire_cold(pa, pb, w);
            if ((ctrl->v04_flags & V16_FLAG_P0_R1_COLLAPSE) == 0u) return;
            uint16_t pa_fe = 0u, p_mid = 0u;
            int32_t r_bud = 0;
            if (pot_free_end_info(buf, ep_a, pa_fe, p_mid, r_bud) && p_mid == pa) {
                int32_t shv = 0;
                bool ok_sh = l1.sh_exact(w, shv);
                bool by_p0 = (pa_fe == 0u);
                bool by_r1 = (!by_p0 && ok_sh && l1.ts(w) <= r_bud && static_cast<int32_t>(pb) >= static_cast<int32_t>(pa_fe));
                if (by_p0 || by_r1) {
                    int32_t d = static_cast<int32_t>(pb) - static_cast<int32_t>(pa);
                    bool already = (d == 0)
                        ? (w == ROPE_ID)
                        : ((d > 0)
                            ? (l1.kind(w) == ROPE_KIND_BSHIFT && !l1.towards_b(w) && l1.m_or_d(w) == 0 && l1.bshift_k(w) == d)
                            : (l1.kind(w) == ROPE_KIND_BSHIFT &&  l1.towards_b(w) && l1.m_or_d(w) == 0 && l1.bshift_k(w) == -d));
                    if (!already) {
                        uint32_t nw = (d == 0) ? ROPE_ID
                            : ((d > 0) ? ((d == 1) ? ROPE_X0 : l1.mk_bshift(0, d, false, l1_st, era))
                                       : ((d == -1) ? ROPE_DEL0_FWD : l1.mk_bshift(0, -d, true, l1_st, era)));
                        era.push_rope(w);
                        w = nw;
                        if (by_p0) ctr_add_u64(&ctrl->p0_phi0_collapses, 1ULL);
                        else       ctr_add_u64(&ctrl->p0_r1_collapses, 1ULL);
                    }
                    if (track_rw()) w_rw = (d >= 0) ? gc->dag_shift(d) : gc->dag_pow1(-d);
                    if ((ctrl->v04_flags & V16_FLAG_AUDIT_POTBAND) != 0u) pot_audit_wire_cold(pa, pb, w);
                    return;
                }
            }
            if (pot_free_end_info(buf, ep_b, pa_fe, p_mid, r_bud) && p_mid == pb) {
                int32_t shv = 0;
                bool ok_sh = l1.sh_exact(w, shv);
                bool by_p0 = (pa_fe == 0u);
                bool by_r1 = (!by_p0 && ok_sh && (l1.ts(w) + shv) <= r_bud && static_cast<int32_t>(pa) >= static_cast<int32_t>(pa_fe));
                if (by_p0 || by_r1) {
                    int32_t d = static_cast<int32_t>(pb) - static_cast<int32_t>(pa);
                    bool already = (d == 0)
                        ? (w == ROPE_ID)
                        : ((d > 0)
                            ? (l1.kind(w) == ROPE_KIND_BSHIFT && !l1.towards_b(w) && l1.m_or_d(w) == 0 && l1.bshift_k(w) == d)
                            : (l1.kind(w) == ROPE_KIND_BSHIFT &&  l1.towards_b(w) && l1.m_or_d(w) == 0 && l1.bshift_k(w) == -d));
                    if (!already) {
                        uint32_t nw = (d == 0) ? ROPE_ID
                            : ((d > 0) ? ((d == 1) ? ROPE_X0 : l1.mk_bshift(0, d, false, l1_st, era))
                                       : ((d == -1) ? ROPE_DEL0_FWD : l1.mk_bshift(0, -d, true, l1_st, era)));
                        era.push_rope(w);
                        w = nw;
                        if (by_p0) ctr_add_u64(&ctrl->p0_phi0_collapses, 1ULL);
                        else       ctr_add_u64(&ctrl->p0_r1_collapses, 1ULL);
                    }
                    if (track_rw()) w_rw = (d >= 0) ? gc->dag_shift(d) : gc->dag_pow1(-d);
                    if ((ctrl->v04_flags & V16_FLAG_AUDIT_POTBAND) != 0u) pot_audit_wire_cold(pa, pb, w);
                    return;
                }
            }
        }
    }

    __host__ __device__ __forceinline__ static uint32_t ctr_add_u32(uint32_t* p, uint32_t v) {
        if constexpr (SL) { uint32_t o = *p; *p = o + v; return o; }
        else return cta_atomic_add_u32(p, v);
    }
    __host__ __device__ __forceinline__ static uint32_t ctr_sub_u32(uint32_t* p, uint32_t v) {
        if constexpr (SL) { uint32_t o = *p; *p = o - v; return o; }
        else return cta_atomic_sub_u32(p, v);
    }
    __host__ __device__ __forceinline__ static uint64_t ctr_add_u64(uint64_t* p, uint64_t v) {
        if constexpr (SL) { uint64_t o = *p; *p = o + v; return o; }
        else return cta_atomic_add_u64(p, v);
    }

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
        if constexpr (SL) {
            uint32_t idx = static_cast<uint32_t>(ctrl->bk_free_head & 0xFFFFFFFFULL);
            if (idx != 0u) {
                ctrl->bk_free_head = static_cast<uint64_t>(l0_bk[idx].w[0]);
            } else {
                idx = ctrl->bk_bump++;
                if (idx >= ctrl->bk_cap) return 0u;
            }
            for (uint32_t j = 0u; j < 8u; ++j) l0_bk[idx].w[j] = w[j];
            uint32_t lv = ++ctrl->bk_live;
            if (lv > ctrl->bk_peak) ctrl->bk_peak = lv;
            return idx;
        } else {
            uint32_t idx = 0u;
            for (int i = 0; i < 64; ++i) {
                uint64_t head = cta_atomic_load_u64(&ctrl->bk_free_head);
                uint32_t cur = static_cast<uint32_t>(head & 0xFFFFFFFFULL);
                if (cur == 0u) {
                    idx = cta_atomic_add_u32(&ctrl->bk_bump, 1u);
                    break;
                }
                uint32_t tag = static_cast<uint32_t>(head >> 32);
                uint32_t nxt = cta_atomic_load_rlx_u32(&l0_bk[cur].w[0]);
                uint64_t nh = pack_aba64(tag + 1u, nxt);
                if (cta_atomic_cas_u64(&ctrl->bk_free_head, head, nh) == head) {
                    idx = cur;
                    break;
                }
            }
            if (idx == 0u) idx = cta_atomic_add_u32(&ctrl->bk_bump, 1u);
            if (idx >= ctrl->bk_cap) return 0u;
            for (uint32_t j = 0u; j < 8u; ++j) l0_bk[idx].w[j] = w[j];
            uint32_t lv = cta_atomic_add_u32(&ctrl->bk_live, 1u) + 1u;
            cta_max_u32(&ctrl->bk_peak, lv);
            return idx;
        }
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
        if constexpr (SL) {
            ctrl->bk_live -= 1u;
            l0_bk[idx].w[0] = static_cast<uint32_t>(ctrl->bk_free_head & 0xFFFFFFFFULL);
            ctrl->bk_free_head = static_cast<uint64_t>(idx);
            return;
        } else {
            cta_atomic_sub_u32(&ctrl->bk_live, 1u);
            for (int i = 0; i < 1024; ++i) {
                uint64_t head = cta_atomic_load_u64(&ctrl->bk_free_head);
                uint32_t old = static_cast<uint32_t>(head & 0xFFFFFFFFULL);
                uint32_t tag = static_cast<uint32_t>(head >> 32);
                l0_bk[idx].w[0] = old;
                cta_fence();
                uint64_t nh = pack_aba64(tag + 1u, idx);
                if (cta_atomic_cas_u64(&ctrl->bk_free_head, head, nh) == head) return;
            }
        }
    }

    __host__ __device__ IN4IN_NOINLINE uint32_t alloc_l0_node_rw(
        WarpArena& arena, L0Slot s, int32_t rw0, int32_t rw1, uint32_t orig_id = 0u
    ) const {
        uint32_t id = NULL_IDX;
        if constexpr (SL) {
            (void)arena;
            // Single-lane zero-fragmentation intrusive freelist (`l0_slots[id].meta` = next free;
            // upper 32 bits of `sb_free_head` = monotonic ABA-safe generation counter >= 1, +0B POD!)
            uint64_t fh = sb_ctrl->sb_free_head;
            uint32_t fhead = static_cast<uint32_t>(fh & 0xFFFFFFFFULL);
            uint32_t gen = static_cast<uint32_t>(fh >> 32) + 1u;
            if (gen == 0u) gen = 1u;
            if (fhead != NULL_IDX) {
                id = fhead;
                uint32_t nxt = l0_slots[id].meta;
                sb_ctrl->sb_free_head = (static_cast<uint64_t>(gen) << 32) | static_cast<uint64_t>(nxt);
            } else {
                uint32_t l0_cap = sb_ctrl->sb_cap << SB_SHIFT;
                if (sb_ctrl->sb_bump >= l0_cap) return NULL_IDX;
                id = sb_ctrl->sb_bump++;
                sb_ctrl->sb_free_head = (static_cast<uint64_t>(gen) << 32) | static_cast<uint64_t>(NULL_IDX);
            }
            uint32_t lv = ++sb_ctrl->slot_live;
            if (lv > sb_ctrl->slot_peak) sb_ctrl->slot_peak = lv;
            s.meta = gen;
        } else {
#ifdef __CUDA_ARCH__
            id = arena_alloc_concurrent_cta(&arena, sb_meta, sb_ctrl);
#else
            id = arena_alloc_single(arena, sb_meta, sb_ctrl);
#endif
            if (id == NULL_IDX) return NULL_IDX;
        }
        if (l0_rw != nullptr && track_rw() && ((rw0 | rw1) != 0)) {
            s.tag_flags |= L0_FLAG_RW_NON_ID;
            l0_rw[id] = L0RwSlot{{rw0, rw1}};
        }
        if (l0_origins != nullptr && tag_is_dup(s.tag())) {
            l0_origins[id] = orig_id;
        }
        l0_slots[id] = s;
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
                uint32_t v = cta_atomic_load_u32(&l1.ropes[traj].base_pt_idx);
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
        if constexpr (SL) {
            uint64_t fh = sb_ctrl->sb_free_head;
            uint32_t fhead = static_cast<uint32_t>(fh & 0xFFFFFFFFULL);
            l0_slots[nid].meta = fhead;
            sb_ctrl->sb_free_head = (fh & 0xFFFFFFFF00000000ULL) | static_cast<uint64_t>(nid);
            --sb_ctrl->slot_live;
        } else {
            arena_free_slot_cta(sb_meta, sb_ctrl, nid);
        }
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
            if constexpr (SL) ctrl->root_mate = target;
            else cta_atomic_store_u32(&ctrl->root_mate, target);
        } else if (ep_is_port(ep)) {
            if (ctrl->in_flight == 0u) {
                l0_slots[ep_node(ep)].ports[ep_slot(ep)] = target;
            } else {
                l0_slots[ep_node(ep)].set_port(ep_slot(ep), target);
            }
        }
    }

    __host__ __device__ __forceinline__ void push_active(uint32_t pos_id, uint32_t neg_id) const {
        uint32_t idx;
        if constexpr (SL) idx = (ctrl->active_tail++) & ctrl->active_mask;
        else              idx = cta_atomic_add_u32(&ctrl->active_tail, 1u) & ctrl->active_mask;
        active_ring[idx] = ActivePair{pos_id, neg_id};
    }

    __host__ __device__ IN4IN_NOINLINE void link(uint32_t a, uint32_t b) const {
        if (a == b || a == EP_UNLINKED || b == EP_UNLINKED) return;
        set_mate(a, b);
        set_mate(b, a);
        if (ep_is_port(a) && ep_is_port(b)) {
            uint32_t sa = ep_slot(a);
            uint32_t sb = ep_slot(b);
            if (sa == 0u && sb == 0u) {
                uint32_t na = ep_node(a);
                uint32_t nb = ep_node(b);
                uint32_t tfa = l0_slots[na].tag_flags;
                if constexpr (!SL) {
                    uint32_t pos = ((tfa & L0_FLAG_POS) != 0u) ? na : nb;
                    uint32_t neg = ((tfa & L0_FLAG_POS) != 0u) ? nb : na;
                    push_active(pos, neg);
                } else {
                    uint32_t ta = tfa & 0xFu;
                    uint32_t tb = l0_slots[nb].tag_flags & 0xFu;
                    if (tag_is_era(ta) || tag_is_era(tb)) {
                        uint32_t pos = ((tfa & L0_FLAG_POS) != 0u) ? na : nb;
                        uint32_t neg = ((tfa & L0_FLAG_POS) != 0u) ? nb : na;
                        push_active(pos, neg);
                    }
                }
            } else if constexpr (SL) {
                // Track 67F1 / 68F1 fast pre-guard: skip BOTH 32B `L0Slot` loads on aux-to-aux links
                // and skip loading the second node unless the port-0 side is an ERA node!
                if (sa == 0u) {
                    uint32_t na = ep_node(a);
                    uint32_t ta = l0_slots[na].tag();
                    if (tag_is_era(ta)) {
                        uint32_t nb = ep_node(b);
                        L0Slot slb = l0_slots[nb];
                        uint32_t tb = slb.tag();
                        if (sb == 1u && tag_is_mgr(tb)) {
                            push_active(0x80000000u | nb, na);
                        } else if (ta == TAG_ERA_NEG) {
                            if (sb == 2u && tb == TAG_APP) {
                                push_active(0x40000000u | nb, na);
                            } else if ((sb == 1u || sb == 2u) && tb == TAG_DUP_NEG && slb.is_solo()) {
                                push_active(((sb == 1u) ? 0x20000000u : 0x60000000u) | nb, na);
                            }
                        }
                    }
                } else if (sb == 0u) {
                    uint32_t nb = ep_node(b);
                    uint32_t tb = l0_slots[nb].tag();
                    if (tag_is_era(tb)) {
                        uint32_t na = ep_node(a);
                        L0Slot sla = l0_slots[na];
                        uint32_t ta = sla.tag();
                        if (sa == 1u && tag_is_mgr(ta)) {
                            push_active(0x80000000u | na, nb);
                        } else if (tb == TAG_ERA_NEG) {
                            if (sa == 2u && ta == TAG_APP) {
                                push_active(0x40000000u | na, nb);
                            } else if ((sa == 1u || sa == 2u) && ta == TAG_DUP_NEG && sla.is_solo()) {
                                push_active(((sa == 1u) ? 0x20000000u : 0x60000000u) | na, nb);
                            }
                        }
                    }
                }
            }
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
        bool has_sock_link = false;
        for (uint32_t i = 0u; i < buf.pending_len; ++i) {
            uint32_t u = buf.pending_u[i];
            uint32_t v = buf.pending_v[i];
            bool us = ep_is_sock(u);
            bool vs = ep_is_sock(v);
            if (us && vs) {
                has_sock_link = true;
                sock_inner[ep_sock_id(u)] = v;
                sock_inner[ep_sock_id(v)] = u;
            } else if (us) {
                sock_inner[ep_sock_id(u)] = v;
            } else if (vs) {
                sock_inner[ep_sock_id(v)] = u;
            } else {
                link(u, v);
            }
        }
        // Sprint 66F (`v13`, ported from `65F` `v0.9.0`): fast-path when no socket-to-socket
        // links exist on either side (>99% of commits!) -> direct 1-hop link, skip `visited[4]`!
        if (!has_sock_link) {
            bool outer_has_sock = false;
            for (uint32_t s = 0u; s < n; ++s) {
                if (ep_is_sock(buf.sock_outer[s])) { outer_has_sock = true; break; }
            }
            if (!outer_has_sock) {
                for (uint32_t s = 0u; s < n; ++s) {
                    link(buf.sock_outer[s], sock_inner[s]);
                }
                return;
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
        uint32_t ep_from, bool pol_from, uint32_t ep_to, uint32_t w_from_to, int32_t w_from_to_rw,
        uint16_t phi_from = 0u, uint16_t phi_to = 0u, L1Stats* opt_l1_st = nullptr, FlatEraBuf* opt_era = nullptr
    ) const {
        if constexpr (!SL) {
            if (pot_track_enabled() && opt_l1_st != nullptr && opt_era != nullptr) {
                try_p0_r1_collapse_wire_cold(buf, ep_from, ep_to, phi_from, phi_to, w_from_to, w_from_to_rw, *opt_l1_st, *opt_era);
            }
        }
        if (w_from_to == ROPE_ID) {
            check_rw_id_sync(w_from_to, w_from_to_rw);
            buf.patch(ep_from, ep_to);
            return;
        }
        uint32_t m = alloc_mgr_rw(arena, pol_from, w_from_to, ROPE_ID, w_from_to_rw, RW_ID);
        pot_set(m, phi_to, phi_from, 0u, phi_from);
        buf.patch(ep_from, ep_port(m, 1u));
        buf.patch(ep_port(m, 0u), ep_to);
    }

    __host__ __device__ IN4IN_NOINLINE void emit_wire_fused_rw(
        WarpArena& arena, ContractBuf& buf,
        uint32_t ep_a, bool pol_a, uint32_t acc_a, int32_t acc_a_rw,
        uint32_t w_mid_owned, int32_t w_mid_rw,
        uint32_t ep_b, uint32_t acc_b, int32_t acc_b_rw,
        L1Stats& st, FlatEraBuf& era, CatOp* cops, uint32_t* cvals,
        uint16_t phi_a_core = 0u, uint16_t phi_b_core = 0u
    ) const {
        bool do_pot = pot_track_enabled();
        uint16_t phi_a_mid = do_pot ? pot_shift_u16(phi_a_core, acc_a) : 0u;
        uint16_t phi_b_mid = do_pot ? pot_shift_u16(phi_b_core, acc_b) : 0u;

        int32_t fwd_part_rw = rw_cat(w_mid_rw, acc_b_rw);
        uint32_t fwd_part = ROPE_ID;
        if (acc_b == ROPE_ID) fwd_part = w_mid_owned;
        else if (w_mid_owned == ROPE_ID) fwd_part = acc_b;
        else fwd_part = l1.mk_cat_move(w_mid_owned, acc_b, st, era, cops, cvals);

        if (acc_a == ROPE_ID) {
            check_rw_id_sync(acc_a, acc_a_rw);
            if constexpr (!SL) {
                if (do_pot) {
                    try_p0_r1_collapse_wire_cold(buf, ep_a, ep_b, phi_a_core, phi_b_mid, fwd_part, fwd_part_rw, st, era);
                }
            }
            if (fwd_part == ROPE_ID) {
                check_rw_id_sync(fwd_part, fwd_part_rw);
                buf.patch(ep_a, ep_b);
            } else {
                uint32_t m = alloc_mgr_rw(arena, pol_a, fwd_part, ROPE_ID, fwd_part_rw, RW_ID);
                pot_set(m, phi_b_mid, phi_a_core, 0u, phi_a_core);
                buf.patch(ep_a, ep_port(m, 1u));
                buf.patch(ep_port(m, 0u), ep_b);
            }
            return;
        }
        if (fwd_part == ROPE_ID) {
            check_rw_id_sync(fwd_part, fwd_part_rw);
            if constexpr (!SL) {
                if (do_pot) {
                    try_p0_r1_collapse_wire_cold(buf, ep_b, ep_a, phi_b_mid, phi_a_mid, acc_a, acc_a_rw, st, era);
                }
            }
            if (acc_a == ROPE_ID) {
                check_rw_id_sync(acc_a, acc_a_rw);
                buf.patch(ep_a, ep_b);
                return;
            }
            uint32_t m = alloc_mgr_rw(arena, !pol_a, acc_a, ROPE_ID, acc_a_rw, RW_ID);
            pot_set(m, phi_a_mid, phi_b_mid, 0u, phi_b_mid);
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
        if constexpr (!SL) {
            if (do_pot) {
                if ((ctrl->v04_flags & V16_FLAG_AUDIT_POTBAND) != 0u) {
                    pot_audit_wire_cold(phi_a_mid, phi_a_core, bwd_part);
                    pot_audit_wire_cold(phi_a_core, phi_b_mid, fwd_part);
                }
                if ((ctrl->v04_flags & V16_FLAG_P0_R1_COLLAPSE) != 0u) {
                    int32_t sb = 0, sf = 0;
                    bool ok_s = l1.sh_exact(bwd_part, sb) && l1.sh_exact(fwd_part, sf);
                    int32_t r_full = ok_s ? ((l1.ts(bwd_part) > (l1.ts(fwd_part) - sb)) ? l1.ts(bwd_part) : (l1.ts(fwd_part) - sb)) : INF_I32;
                    uint16_t pa_fe = 0u, p_mid = 0u;
                    int32_t r_bud = 0;
                    if (pot_free_end_info(buf, ep_a, pa_fe, p_mid, r_bud) && p_mid == phi_a_mid) {
                        bool by_p0 = (pa_fe == 0u);
                        bool by_r1 = (!by_p0 && ok_s && r_full <= r_bud && static_cast<int32_t>(phi_b_mid) >= static_cast<int32_t>(pa_fe));
                        if (by_p0 || by_r1) {
                            int32_t d = static_cast<int32_t>(phi_b_mid) - static_cast<int32_t>(phi_a_mid);
                            era.push_rope(bwd_part);
                            era.push_rope(fwd_part);
                            if (by_p0) ctr_add_u64(&ctrl->p0_phi0_collapses, 1ULL);
                            else       ctr_add_u64(&ctrl->p0_r1_collapses, 1ULL);
                            if (d == 0) {
                                buf.patch(ep_a, ep_b);
                            } else {
                                uint32_t nw = (d > 0)
                                    ? ((d == 1) ? ROPE_X0 : l1.mk_bshift(0, d, false, st, era))
                                    : ((d == -1) ? ROPE_DEL0_FWD : l1.mk_bshift(0, -d, true, st, era));
                                int32_t nw_rw = track_rw() ? ((d > 0) ? gc->dag_shift(d) : gc->dag_pow1(-d)) : RW_ID;
                                uint32_t m = alloc_mgr_rw(arena, pol_a, nw, ROPE_ID, nw_rw, RW_ID);
                                pot_set(m, phi_b_mid, phi_a_mid, 0u, phi_a_mid);
                                buf.patch(ep_a, ep_port(m, 1u));
                                buf.patch(ep_port(m, 0u), ep_b);
                            }
                            return;
                        }
                    }
                    if (pot_free_end_info(buf, ep_b, pa_fe, p_mid, r_bud) && p_mid == phi_b_mid) {
                        int32_t r_rev = ok_s ? (r_full + sb + sf) : INF_I32;
                        bool by_p0 = (pa_fe == 0u);
                        bool by_r1 = (!by_p0 && ok_s && r_rev <= r_bud && static_cast<int32_t>(phi_a_mid) >= static_cast<int32_t>(pa_fe));
                        if (by_p0 || by_r1) {
                            int32_t d = static_cast<int32_t>(phi_b_mid) - static_cast<int32_t>(phi_a_mid);
                            era.push_rope(bwd_part);
                            era.push_rope(fwd_part);
                            if (by_p0) ctr_add_u64(&ctrl->p0_phi0_collapses, 1ULL);
                            else       ctr_add_u64(&ctrl->p0_r1_collapses, 1ULL);
                            if (d == 0) {
                                buf.patch(ep_a, ep_b);
                            } else {
                                uint32_t nw = (d > 0)
                                    ? ((d == 1) ? ROPE_X0 : l1.mk_bshift(0, d, false, st, era))
                                    : ((d == -1) ? ROPE_DEL0_FWD : l1.mk_bshift(0, -d, true, st, era));
                                int32_t nw_rw = track_rw() ? ((d > 0) ? gc->dag_shift(d) : gc->dag_pow1(-d)) : RW_ID;
                                uint32_t m = alloc_mgr_rw(arena, pol_a, nw, ROPE_ID, nw_rw, RW_ID);
                                pot_set(m, phi_b_mid, phi_a_mid, 0u, phi_a_mid);
                                buf.patch(ep_a, ep_port(m, 1u));
                                buf.patch(ep_port(m, 0u), ep_b);
                            }
                            return;
                        }
                    }
                }
            }
        }
        uint32_t m = alloc_mgr_rw(arena, pol_a, fwd_part, bwd_part, fwd_part_rw, bwd_part_rw);
        pot_set(m, phi_b_mid, phi_a_mid, 0u, phi_a_core);
        buf.patch(ep_a, ep_port(m, 1u));
        buf.patch(ep_port(m, 0u), ep_b);
    }

    template <typename CausalP = NullCausalPolicy>
    __host__ __device__ IN4IN_NOINLINE void absorb_mgr_into_core_rw(
        WarpArena& arena, ContractBuf& buf,
        const L0Slot& mgr, const int32_t mgr_rw[2], uint32_t ext_m, L0PotSlot mgr_pot,
        const L0Slot& core, bool core_hbk, const uint32_t core_bk[8],
        const int32_t core_rw[2], const int32_t core_bk_rw[8], uint32_t core_orig, L0PotSlot core_pot,
        uint32_t ext_c_start, uint32_t ext_c_len,
        L1Stats& st, FlatEraBuf& era, CatOp* cops, uint32_t* cvals,
        typename CausalP::State core_cs = {}, CausalP* cp = nullptr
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
            pot_set(ne, mgr_pot.p[1], 0u, 0u, 0u);
            buf.patch(ext_m, ep_port(ne, 0u));
            return;
        }
        uint32_t rev_fwd = l1.mk_rev_move(fwd, st, era);
        uint32_t new_p_acc = l1.mk_cat_move(p_acc, rev_fwd, st, era, cops, cvals);
        int32_t new_p_acc_rw = rw_cat(p_acc_rw, rw_inv(fwd_rw));
        if constexpr (!SL) {
            if (pot_track_enabled()) {
                if (tag == TAG_APP) {
                    try_p0_r1_collapse_from_fe_cold(core_pot.p[0], mgr_pot.src, new_p_acc, new_p_acc_rw, st, era);
                } else if ((ctrl->v04_flags & V16_FLAG_AUDIT_POTBAND) != 0u) {
                    pot_audit_wire_cold(core_pot.p[0], mgr_pot.src, new_p_acc);
                }
            }
        }
        check_rw_id_sync(new_p_acc, new_p_acc_rw);
        uint32_t nc = alloc_core_rw(
            arena, tag, new_p_acc, acc0, acc1, traj,
            (tag_is_dup(tag) || tag == TAG_CLOSED_BOX) ? orig_id : 0u,
            new_p_acc_rw, acc0_rw, acc1_rw, traj_rw
        );
        pot_set(nc, core_pot.p[0], core_pot.p[1], core_pot.p[2], core_pot.src);
        if constexpr (CausalP::ENABLED) {
            if (tag_is_dup(tag)) cp->on_copy1(nc, core_cs);
        } else {
            (void)core_cs; (void)cp;
        }
        if (core.is_solo()) l0_slots[nc].tag_flags |= L0_FLAG_DUP_SOLO;
        if (bwd == ROPE_ID) {
            check_rw_id_sync(bwd, bwd_rw);
            buf.patch(ext_m, ep_port(nc, 0u));
        } else {
            uint32_t rev_bwd = l1.mk_rev_move(bwd, st, era);
            emit_wire_pure_rw(arena, buf, ep_port(nc, 0u), !orient, ext_m, rev_bwd, rw_inv(bwd_rw),
                              mgr_pot.src, mgr_pot.p[1], &st, &era);
        }
        for (uint32_t j = 0u; j < ext_c_len; ++j) {
            buf.patch(ep_sock(ext_c_start + j), ep_port(nc, j + 1u));
        }
    }

    // Lock-free Vyukov ring push/pop (single-CTA portable host/device version)
    __host__ __device__ IN4IN_NOINLINE bool ring_push_single(
        GpuRingCell* cells, GpuRingCtrl* rc, const IOMsg& msg
    ) const {
        uint64_t mask = rc->mask;
        uint64_t pos = cta_atomic_add_u64(&rc->enq_pos, 1ULL);
        GpuRingCell& cell = cells[pos & mask];
        for (int spins = 0; spins < 100000; ++spins) {
            if (cta_atomic_load_u64(&cell.seq) == pos) {
                cell.msg = msg;
                cta_fence();
                cta_atomic_store_u64(&cell.seq, pos + 1ULL);
                cta_atomic_add_u32(&rc->pushed, 1u);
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
        uint64_t pos = cta_atomic_load_u64(&rc->deq_pos);
        for (int tries = 0; tries < 64; ++tries) {
            GpuRingCell& cell = cells[pos & mask];
            uint64_t seq = cta_atomic_load_u64(&cell.seq);
            int64_t dif = static_cast<int64_t>(seq) - static_cast<int64_t>(pos + 1ULL);
            if (dif == 0) {
                uint64_t prev = cta_atomic_cas_u64(&rc->deq_pos, pos, pos + 1ULL);
                if (prev == pos) {
                    cta_fence();
                    out = cell.msg;
                    cta_fence();
                    cta_atomic_store_u64(&cell.seq, pos + mask + 1ULL);
                    cta_atomic_add_u32(&rc->popped, 1u);
                    return true;
                }
                pos = prev;
            } else if (dif < 0) {
                return false;
            } else {
                pos = cta_atomic_load_u64(&rc->deq_pos);
            }
        }
        return false;
    }

    // Cold `IN4IN_NOINLINE` 54A same-origin & 58C `oa = ob => a_inf = 0` conservation audit helpers
    // (ZERO overhead and ZERO register pressure in release `V12_MODE_SOUND` timing path!)
    __host__ __device__ IN4IN_NOINLINE void audit_dup_ann_cold(
        uint32_t a_traj, uint32_t w_ab, uint32_t b_traj,
        uint32_t a_orig, uint32_t b_orig, L1Stats& l1_st
    ) const {
        uint32_t vf = ctrl->v04_flags;
        if ((vf & V08_FLAG_AUDIT_ORIG_COMM) != 0u) {
            l1_st.orig_comm_audited += 1ULL;
            if (a_orig != 0u && b_orig != 0u && a_orig != b_orig) {
                l1_st.orig_comm_audit_mismatches += 1ULL;
                cta_atomic_store_u32(&ctrl->error_code, 0xBAD00004u);
            }
        }
        if ((vf & V10_FLAG_AUDIT_AINF) != 0u && a_orig != 0u && a_orig == b_orig) {
            l1_st.same_orig_ainf_audited += 1ULL;
            if (l1.sh_inf_pair_nonzero(a_traj, w_ab, b_traj)) {
                l1_st.same_orig_ainf_violations += 1ULL;
                cta_atomic_store_u32(&ctrl->error_code, 0xBAD00005u);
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
                cta_atomic_store_u32(&ctrl->error_code, 0xBAD00005u);
            }
        }
    }

    template <typename CausalP = NullCausalPolicy>
    __host__ __device__ IN4IN_NOINLINE void commit_dup_ann_rw(
        WarpArena& arena, ContractBuf& buf,
        uint32_t aa0, uint32_t aa1, uint32_t ba0, uint32_t ba1,
        int32_t aa0_rw, int32_t aa1_rw, int32_t ba0_rw, int32_t ba1_rw,
        uint32_t a_traj, uint32_t b_traj, uint32_t a_orig, uint32_t b_orig,
        uint32_t w_ab, int32_t w_ab_rw,
        L1Stats& l1_st, FlatEraBuf& era, CatOp* cops, uint32_t* cvals,
        L0PotSlot a_pot = L0PotSlot{{0u, 0u, 0u}, 0u}, L0PotSlot b_pot = L0PotSlot{{0u, 0u, 0u}, 0u},
        uint32_t c_screen_tag = 0u, uint64_t c_t0 = 0ULL, uint64_t c_rt0 = 0ULL,
        EvalFrame* c_estk = nullptr, CausalP* cp = nullptr
    ) const {
        if constexpr (CausalP::ENABLED) {
            cp->on_pn_commit(l1, a_traj, w_ab, b_traj, true, c_screen_tag, c_t0, c_rt0, l1_st, era, cops, cvals, c_estk);
        } else {
            (void)c_screen_tag; (void)c_t0; (void)c_rt0; (void)c_estk; (void)cp;
        }
        if ((ctrl->v04_flags & (V08_FLAG_AUDIT_ORIG_COMM | V10_FLAG_AUDIT_AINF)) != 0u) {
            audit_dup_ann_cold(a_traj, w_ab, b_traj, a_orig, b_orig, l1_st);
        }
        era.push_rope(a_traj);
        era.push_rope(b_traj);
        uint32_t w0 = l1.retain_rope(w_ab);
        emit_wire_fused_rw(arena, buf, ep_sock(0u), true, aa0, aa0_rw, w0,   w_ab_rw, ep_sock(2u), ba0, ba0_rw, l1_st, era, cops, cvals, a_pot.p[1], b_pot.p[1]);
        emit_wire_fused_rw(arena, buf, ep_sock(1u), true, aa1, aa1_rw, w_ab, w_ab_rw, ep_sock(3u), ba1, ba1_rw, l1_st, era, cops, cvals, a_pot.p[2], b_pot.p[2]);
        end_contract(buf);
        ctr_add_u64(&ctrl->u_commits, 1ULL);
        ctr_add_u64(&ctrl->dup_ann, 1ULL);
    }

    template <typename CausalP = NullCausalPolicy>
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
        L1Stats& l1_st, FlatEraBuf& era, CatOp* cops, uint32_t* cvals,
        L0PotSlot a_pot = L0PotSlot{{0u, 0u, 0u}, 0u}, L0PotSlot b_pot = L0PotSlot{{0u, 0u, 0u}, 0u},
        typename CausalP::State a_cs = {}, typename CausalP::State b_cs = {},
        uint32_t c_step_id = 0u, uint32_t c_screen_tag = 0u, uint64_t c_t0 = 0ULL, uint64_t c_rt0 = 0ULL,
        EvalFrame* c_estk = nullptr, CausalP* cp = nullptr
    ) const {
        if constexpr (CausalP::ENABLED) {
            cp->on_pn_commit(l1, a_traj, w_ab, b_traj, false, c_screen_tag, c_t0, c_rt0, l1_st, era, cops, cvals, c_estk);
        } else {
            (void)c_screen_tag; (void)c_t0; (void)c_rt0; (void)c_estk;
        }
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
        if constexpr (!SL) {
            if (pot_track_enabled() && (ctrl->v04_flags & V16_FLAG_AUDIT_POTBAND) != 0u) {
                pot_audit_wire_cold(a_pot.src, b_pot.p[0], p_ja2);
                pot_audit_wire_cold(b_pot.src, a_pot.p[0], p_jb2);
            }
        }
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
        bool dp = pot_track_enabled();
        uint16_t pm0 = dp ? pot_shift_u16(a_pot.p[1], aa0) : 0u;
        uint16_t pm1 = dp ? pot_shift_u16(a_pot.p[2], aa1) : 0u;
        uint16_t pm2 = dp ? pot_shift_u16(b_pot.p[1], ba0) : 0u;
        uint16_t pm3 = dp ? pot_shift_u16(b_pot.p[2], ba1) : 0u;
        if (dp) {
            pot_set(c0, a_pot.p[0], a_pot.p[0], a_pot.p[0], b_pot.src);
            pot_set(c1, a_pot.p[0], a_pot.p[0], a_pot.p[0], b_pot.src);
            pot_set(f0, b_pot.p[0], b_pot.p[0], b_pot.p[0], a_pot.src);
            pot_set(f1, b_pot.p[0], b_pot.p[0], b_pot.p[0], a_pot.src);
        }
        if constexpr (CausalP::ENABLED) {
            cp->on_comm(c0, c1, f0, f1, a_cs, b_cs, c_step_id);
        } else {
            (void)a_cs; (void)b_cs; (void)c_step_id; (void)cp;
        }
        uint32_t ra0 = l1.mk_rev_move(aa0, l1_st, era);
        uint32_t ra1 = l1.mk_rev_move(aa1, l1_st, era);
        emit_wire_pure_rw(arena, buf, ep_sock(0u), true, ep_port(c0, 0u), ra0, rw_inv(aa0_rw), pm0, a_pot.p[0], &l1_st, &era);
        emit_wire_pure_rw(arena, buf, ep_sock(1u), true, ep_port(c1, 0u), ra1, rw_inv(aa1_rw), pm1, a_pot.p[0], &l1_st, &era);
        emit_wire_pure_rw(arena, buf, ep_port(f0, 0u), true, ep_sock(2u), ba0, ba0_rw, b_pot.p[0], pm2, &l1_st, &era);
        emit_wire_pure_rw(arena, buf, ep_port(f1, 0u), true, ep_sock(3u), ba1, ba1_rw, b_pot.p[0], pm3, &l1_st, &era);
        buf.patch(ep_port(c0, 1u), ep_port(f0, 1u));
        buf.patch(ep_port(c0, 2u), ep_port(f1, 1u));
        buf.patch(ep_port(c1, 1u), ep_port(f0, 2u));
        buf.patch(ep_port(c1, 2u), ep_port(f1, 2u));
        end_contract(buf);
        ctr_add_u64(&ctrl->u_commits, 1ULL);
        ctr_add_u64(&ctrl->dup_comm, 1ULL);
    }

    // Cold `IN4IN_NOINLINE` exact 3-way BitSlp oracle check for Group E7 (`V08_FLAG_AUDIT_ORIG_COMM`)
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
            cta_atomic_store_u32(&ctrl->error_code, 0xBAD00003u);
        }
    }

    // Cold `IN4IN_NOINLINE` exact 3-way BitSlp oracle check for `V05_FLAG_AUDIT_GC`
    // (Removes 2x 376B `L1Stats aud_st` stack frames from `step_pair`!)
    __host__ __device__ IN4IN_NOINLINE void audit_gc_pair_cold(
        uint32_t a_traj, uint32_t w_ab, uint32_t b_traj, int8_t expected_ord, uint32_t err_code,
        FlatEraBuf& era, CatOp* cops, uint32_t* cvals, EvalFrame* estk
    ) const {
        L1Stats aud_st{};
        uint32_t p_ja_aud = l1.mk_cat_move(l1.retain_rope(a_traj), l1.retain_rope(w_ab), aud_st, era, cops, cvals);
        uint32_t pb_aud   = l1.retain_rope(b_traj);
        int8_t exact_ord  = l1.eval_query_pair_post_stab_ord(p_ja_aud, pb_aud, aud_st, era, estk);
        cta_atomic_add_u64(&gc->ctrl->audit_checked, 1ULL);
        if (exact_ord != expected_ord) {
            cta_atomic_add_u64(&gc->ctrl->audit_mismatches, 1ULL);
            cta_atomic_store_u32(&ctrl->error_code, err_code);
        }
    }

    // Cold `IN4IN_NOINLINE` exact BitSlp oracle audit & check wrappers for `V14_FLAG_FIXES_GE_ONE` (`v15` Pillar 3)
    __host__ __device__ IN4IN_NOINLINE bool check_fixes_ge_one_beta_cold(
        uint32_t vf, uint32_t w_ab, int32_t w_ab_rw, bool sh_zero,
        L1Stats& l1_st, FlatEraBuf& era, EvalFrame* estk
    ) const {
        if (!((sh_zero && l1.ts(w_ab) <= 1) ||
              (sh_zero && track_rw() && gc->is_rw_fixes_ge_one(w_ab_rw)))) {
            return false;
        }
        if ((vf & V14_FLAG_AUDIT_FIXES_GE_ONE) != 0u && estk != nullptr) {
            L1Stats aud_st{};
            int32_t s_out = 0;
            uint32_t b_out = BIT_EMPTY;
            l1.eval_base_mt(w_ab, s_out, b_out, aud_st, era, estk);
            era.push_bit(b_out);
            l1.drain_era(era);
            ctr_add_u64(&ctrl->fixes_ge_one_audited, 1ULL);
            if (s_out != 0 || b_out != BIT_EMPTY) {
                ctr_add_u64(&ctrl->fixes_ge_one_audit_mismatches, 1ULL);
                cta_atomic_store_u32(&ctrl->error_code, 0xBAD00006u);
            }
        }
        l1_st.fixes_ge_one_hits += 1ULL;
        ctr_add_u64(&ctrl->fixes_ge_one_beta_hits, 1ULL);
        return true;
    }

    __host__ __device__ IN4IN_NOINLINE bool check_fixes_ge_one_pair_cold(
        uint32_t vf, uint32_t a_traj, uint32_t w_ab, uint32_t b_traj,
        L1Stats& l1_st, FlatEraBuf& era, CatOp* cops, uint32_t* cvals, EvalFrame* estk
    ) const {
        if (!l1.is_fixes_ge_one(w_ab) || !l1.is_fixes_ge_one(a_traj) || !l1.is_fixes_ge_one(b_traj)) {
            return false;
        }
        if ((vf & V14_FLAG_AUDIT_FIXES_GE_ONE) != 0u && estk != nullptr) {
            L1Stats aud_st{};
            uint32_t p_ja_aud = l1.mk_cat_move(l1.retain_rope(a_traj), l1.retain_rope(w_ab), aud_st, era, cops, cvals);
            uint32_t pb_aud   = l1.retain_rope(b_traj);
            int8_t exact_ord  = l1.eval_query_pair_post_stab_ord(p_ja_aud, pb_aud, aud_st, era, estk);
            ctr_add_u64(&ctrl->fixes_ge_one_audited, 1ULL);
            if (exact_ord != 0) {
                ctr_add_u64(&ctrl->fixes_ge_one_audit_mismatches, 1ULL);
                cta_atomic_store_u32(&ctrl->error_code, 0xBAD00007u);
            }
        }
        l1_st.fixes_ge_one_hits += 1ULL;
        ctr_add_u64(&ctrl->fixes_ge_one_loop_hits, 1ULL);
        l1_st.l1_steps += 1ULL;
        return true;
    }

    // Cold `IN4IN_NOINLINE` v0.3 Baseline `LAM-APP` + `WaitBeta` path + Track `70B1` `O(1)` High-Ray Oracle!
    __host__ __device__ IN4IN_NOINLINE void step_lam_app_baseline_rw(
        WarpArena& arena, ContractBuf& buf, uint32_t lane,
        uint32_t aa0, uint32_t aa1, uint32_t ba0, uint32_t ba1,
        int32_t aa0_rw, int32_t aa1_rw, int32_t ba0_rw, int32_t ba1_rw,
        uint32_t w_ab, int32_t w_ab_rw,
        L1Stats& l1_st, FlatEraBuf& era, CatOp* cops, uint32_t* cvals, EvalFrame* estk,
        L0PotSlot a_pot = L0PotSlot{{0u, 0u, 0u}, 0u}, L0PotSlot b_pot = L0PotSlot{{0u, 0u, 0u}, 0u}
    ) const {
        int inline_ans = -1;
        // Track 70B1 / 70J1 O(1) Potential-Band High-Ray Oracle for NB LA (`phi(L,0)=0` & `R_ub(w)<=1`)!
        if constexpr (!SL) {
            uint32_t vf = ctrl->v04_flags;
            if ((vf & V16_FLAG_HIGHRAY_ORACLE) != 0u) {
                if (pot_track_enabled() && a_pot.p[0] == 0u) {
                    inline_ans = (b_pot.p[0] == 0u) ? 1 : 0;
                    ctr_add_u64(&ctrl->nb_la_pot0_o1_hits, 1ULL);
                    l1_st.highray_o1_hits += 1ULL;
                } else {
                    int32_t hr_s = 0;
                    if (l1.try_highray_o1_pt(w_ab, false, 0, true, hr_s)) {
                        inline_ans = (hr_s == 0) ? 1 : 0;
                        ctr_add_u64(&ctrl->nb_la_band_o1_hits, 1ULL);
                        l1_st.highray_o1_hits += 1ULL;
                    }
                }
            }
        }
        if (inline_ans < 0) {
            if (w_ab == ROPE_DEL0_FWD || l1.lo(w_ab) > 0) inline_ans = 1;
            else if (w_ab == ROPE_X0) inline_ans = 0;
            else if (l1.ts(w_ab) == 0 && !l1.sh_is_clamped(w_ab)) inline_ans = (l1.sh(w_ab) == 0) ? 1 : 0;
            else {
                if constexpr (!SL) {
                    uint32_t vf = ctrl->v04_flags;
                    if ((vf & V14_FLAG_FIXES_GE_ONE) != 0u) {
                        int32_t shv_b = 0;
                        bool shz_b = l1.sh_exact(w_ab, shv_b) && shv_b == 0;
                        if (check_fixes_ge_one_beta_cold(vf, w_ab, w_ab_rw, shz_b, l1_st, era, estk)) {
                            inline_ans = 1;
                        }
                    }
                }
                if (inline_ans < 0) {
                    uint32_t bp = cta_atomic_load_u32(&l1.ropes[w_ab].base_pt_idx);
                    if (bp >= 2u) {
                        cta_fence();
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
            emit_wire_fused_rw(arena, buf, ep_sock(0u), false, aa0, aa0_rw, wb0,    w_beta_rw, ep_sock(2u), ba0, ba0_rw, l1_st, era, cops, cvals, a_pot.p[1], b_pot.p[1]);
            emit_wire_fused_rw(arena, buf, ep_sock(1u), true,  aa1, aa1_rw, w_beta, w_beta_rw, ep_sock(3u), ba1, ba1_rw, l1_st, era, cops, cvals, a_pot.p[2], b_pot.p[2]);
            end_contract(buf);
            ctr_add_u64(&ctrl->u_commits, 1ULL);
            ctr_add_u64(&ctrl->beta_commits, 1ULL);
            ctr_add_u64(&ctrl->io_inline_fast, 1ULL);
            return;
        }
        uint32_t w_for_q = l1.retain_rope(w_ab);
        uint32_t wbk[8] = {aa0, aa1, ba0, ba1, 0u, 0u, 0u, 0u};
        int32_t  wbk_rw[8] = {aa0_rw, aa1_rw, ba0_rw, ba1_rw, RW_ID, RW_ID, RW_ID, RW_ID};
        bool bk_rw_nz = false;
        uint32_t bkh = alloc_l0_bk_rw(wbk, wbk_rw, bk_rw_nz);
        L0Slot ws{TAG_WAIT_BETA | L0_FLAG_LIVE | L0_FLAG_NON_ID_BK | (bk_rw_nz ? L0_FLAG_BK_RW_NON_ID : 0u),
                  {EP_UNLINKED, EP_UNLINKED, EP_UNLINKED}, bkh, EP_UNLINKED, w_ab, 1u};
        uint32_t wid = alloc_l0_node_rw(arena, ws, w_ab_rw, RW_ID);
        pot_set(wid, a_pot.p[0], b_pot.p[0], 0u, 0u);
        // Increment `in_flight` BEFORE `end_contract` so `in_flight == 0` strictly implies 0 live Wait nodes!
        uint32_t ep = cta_atomic_add_u32(&ctrl->io_epoch, 1u) + 1u;
        cta_atomic_add_u32(&ctrl->in_flight, 1u);
        cta_atomic_add_u64(&ctrl->io_msgs_sent, 1ULL);
        cta_atomic_add_u64(&ctrl->beta_queries, 1ULL);
        buf.patch(ep_sock(0u), ep_port(wid, 1u));
        buf.patch(ep_sock(1u), ep_port(wid, 2u));
        buf.patch(ep_sock(2u), ep_port(wid, 3u));
        buf.patch(ep_sock(3u), ep_port(wid, 4u));
        end_contract(buf);

        IOMsg msg{IO_OP_BETA_REQ, wid, w_for_q, 0u, ep, lane, 0u, 0u};
        ring_push_single(req_cells, req_rc, msg);
    }

    // Cold `IN4IN_NOINLINE` O(1) `base_pt` shortcut (used in v0.4 / Audit modes when `!skip_eager_bp_in_rt_dag()`)
    __host__ __device__ IN4IN_NOINLINE int try_dup_bp_o1_shortcut(
        uint32_t a_traj, uint32_t a_bp, uint32_t w_ab, uint32_t b_traj, uint32_t b_bp,
        bool& out_has_ja, int32_t& out_s_ja, uint32_t& out_b_ja,
        L1Stats& l1_st, FlatEraBuf& era
    ) const {
        out_has_ja = false;
        out_s_ja = 0;
        out_b_ja = BIT_EMPTY;
        int32_t sa_c = 0, sb_c = 0;
        uint32_t ba_c = BIT_EMPTY, bb_c = BIT_EMPTY, bp_a_tmp = 0u, bp_b_tmp = 0u;
        if (!l1.get_base_pt_cached(b_traj, b_bp, sb_c, bb_c, bp_b_tmp)) return -1;
        if (!l1.get_base_pt_cached(a_traj, a_bp, sa_c, ba_c, bp_a_tmp)) return -1;
        if (!l1.try_apply_o1_stackless(w_ab, false, sa_c, ba_c, out_s_ja, out_b_ja, l1_st, era)) return -1;
        out_has_ja = true;
        int bp_cmp = l1.compare_base_pts_fast(out_s_ja, out_b_ja, sb_c, bb_c);
        if (bp_cmp >= 0) {
            l1_st.l0_bp_shortcut_hits += 1ULL;
            l1_st.l1_steps += 2ULL;
            l1_st.base_pt_hits += 2ULL;
            return bp_cmp;
        }
        return -1;
    }

    // Cold `IN4IN_NOINLINE` `Cut64` / `DyadInt` / `w_loop` / `WaitPair` fallback
    // (Executed only in v0.4 mode or after rare RangeTable fallback -> crushes `step_pair` spills!)
    template <typename CausalP = NullCausalPolicy>
    __host__ __device__ IN4IN_NOINLINE void step_dup_dup_fallback_rw(
        WarpArena& arena, ContractBuf& buf, uint32_t lane, uint32_t vf,
        uint32_t aa0, uint32_t aa1, uint32_t ba0, uint32_t ba1,
        int32_t aa0_rw, int32_t aa1_rw, int32_t ba0_rw, int32_t ba1_rw,
        uint32_t a_traj, uint32_t b_traj, int32_t a_traj_rw, int32_t b_traj_rw,
        uint32_t a_orig, uint32_t b_orig, uint32_t a_bp, uint32_t b_bp,
        bool has_ja_o1, int32_t s_ja_o1, uint32_t b_ja_o1,
        uint32_t w_ab, int32_t w_ab_rw,
        L1Stats& l1_st, FlatEraBuf& era, CatOp* cops, uint32_t* cvals,
        L0PotSlot a_pot = L0PotSlot{{0u, 0u, 0u}, 0u}, L0PotSlot b_pot = L0PotSlot{{0u, 0u, 0u}, 0u},
        typename CausalP::State a_cs = {}, typename CausalP::State b_cs = {},
        uint32_t c_step_id = 0u, uint32_t c_screen_tag = 0u, uint64_t c_t0 = 0ULL, uint64_t c_rt0 = 0ULL,
        EvalFrame* c_estk = nullptr, CausalP* cp = nullptr
    ) const {
        if ((vf & V04_FLAG_CUT64) != 0u) {
            int c64 = l1.cut64_apply_two_decide(a_traj, w_ab, b_traj, 64u);
            if (c64 >= 0) {
                l1_st.l1_steps += 1ULL;
                ctr_add_u64(&ctrl->io_inline_fast, 1ULL);
                if (c64 == 1) {
                    l1_st.cut64_ann_hits += 1ULL;
                    if (has_ja_o1) era.push_bit(b_ja_o1);
                    commit_dup_ann_rw<CausalP>(arena, buf, aa0, aa1, ba0, ba1, aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                                      a_traj, b_traj, a_orig, b_orig, w_ab, w_ab_rw, l1_st, era, cops, cvals, a_pot, b_pot,
                                      c_screen_tag, c_t0, c_rt0, c_estk, cp);
                } else {
                    l1_st.cut64_comm_hits += 1ULL;
                    commit_dup_comm_rw<CausalP>(
                        arena, buf, aa0, aa1, ba0, ba1, aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                        a_traj, b_traj, a_traj_rw, b_traj_rw, a_orig, b_orig,
                        a_bp, b_bp, has_ja_o1, s_ja_o1, b_ja_o1, false, w_ab, w_ab_rw, RW_UNKNOWN,
                        l1_st, era, cops, cvals, a_pot, b_pot,
                        a_cs, b_cs, c_step_id, c_screen_tag, c_t0, c_rt0, c_estk, cp
                    );
                }
                return;
            }
        }
        if (has_ja_o1) era.push_bit(b_ja_o1);

        uint32_t p_ja = l1.mk_cat_move(l1.retain_rope(a_traj), l1.retain_rope(w_ab), l1_st, era, cops, cvals);
        uint32_t pb_q = l1.retain_rope(b_traj);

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
                } else if ((vf & V14_FLAG_FIXES_GE_ONE) != 0u && l1.is_fixes_ge_one(w_loop)) {
                    l1_st.fixes_ge_one_hits += 1ULL;
                    ctr_add_u64(&ctrl->fixes_ge_one_loop_hits, 1ULL);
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
            ctr_add_u64(&ctrl->io_inline_fast, 1ULL);
            if (inline_ans == 1) {
                commit_dup_ann_rw<CausalP>(arena, buf, aa0, aa1, ba0, ba1, aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                                  a_traj, b_traj, a_orig, b_orig, w_ab, w_ab_rw, l1_st, era, cops, cvals, a_pot, b_pot,
                                  c_screen_tag, c_t0, c_rt0, c_estk, cp);
            } else {
                commit_dup_comm_rw<CausalP>(
                    arena, buf, aa0, aa1, ba0, ba1, aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                    a_traj, b_traj, a_traj_rw, b_traj_rw, a_orig, b_orig,
                    a_bp, b_bp, false, 0, BIT_EMPTY, false, w_ab, w_ab_rw, RW_UNKNOWN,
                    l1_st, era, cops, cvals, a_pot, b_pot,
                    a_cs, b_cs, c_step_id, c_screen_tag, c_t0, c_rt0, c_estk, cp
                );
            }
            return;
        }

        uint32_t wbk[8] = {aa0, aa1, ba0, ba1, a_traj, b_traj, a_orig, b_orig};
        int32_t  wbk_rw[8] = {aa0_rw, aa1_rw, ba0_rw, ba1_rw, a_traj_rw, b_traj_rw, RW_ID, RW_ID};
        bool bk_rw_nz = false;
        uint32_t bkh = alloc_l0_bk_rw(wbk, wbk_rw, bk_rw_nz);
        L0Slot ws{TAG_WAIT_PAIR | L0_FLAG_LIVE | L0_FLAG_NON_ID_BK | (bk_rw_nz ? L0_FLAG_BK_RW_NON_ID : 0u),
                  {EP_UNLINKED, EP_UNLINKED, EP_UNLINKED}, bkh, EP_UNLINKED, w_ab, 1u};
        uint32_t wid = alloc_l0_node_rw(arena, ws, w_ab_rw, RW_ID);
        pot_set(wid, a_pot.p[0], b_pot.p[0], a_pot.src, b_pot.src);
        if constexpr (CausalP::ENABLED) {
            cp->save_wait(wid, a_cs, b_cs, c_step_id, c_screen_tag, c_t0, c_rt0);
        } else {
            (void)a_cs; (void)b_cs; (void)c_step_id; (void)c_screen_tag; (void)c_t0; (void)c_rt0; (void)c_estk; (void)cp;
        }
        uint32_t ep = cta_atomic_add_u32(&ctrl->io_epoch, 1u) + 1u;
        cta_atomic_add_u32(&ctrl->in_flight, 1u);
        cta_atomic_add_u64(&ctrl->io_msgs_sent, 1ULL);
        cta_atomic_add_u64(&ctrl->pair_io_msgs, 1ULL);
        buf.patch(ep_sock(0u), ep_port(wid, 1u));
        buf.patch(ep_sock(1u), ep_port(wid, 2u));
        buf.patch(ep_sock(2u), ep_port(wid, 3u));
        buf.patch(ep_sock(3u), ep_port(wid, 4u));
        end_contract(buf);

        IOMsg msg{IO_OP_PAIR_REQ, wid, p_ja, pb_q, ep, lane, 0u, 0u};
        ring_push_single(req_cells, req_rc, msg);
    }

    // Sprint 66F (`v13`): Keep hot `LAPP-DUP` inline (`__forceinline__`) for `AllLapp` (`Tower1`/`uni_tower2`);
    // outline ONLY genuinely cold auxiliary rules (`step_pair_aux_rules_rw`)!
    template <typename CausalP = NullCausalPolicy>
    __host__ __device__ __forceinline__ void step_pair_lapp_dup_rw(
        WarpArena& arena, ContractBuf& buf, bool b_is_solo,
        uint32_t aa0, uint32_t aa1, uint32_t ba0, uint32_t ba1,
        int32_t aa0_rw, int32_t aa1_rw, int32_t ba0_rw, int32_t ba1_rw,
        uint32_t b_traj, int32_t b_traj_rw, uint32_t b_orig, uint32_t b_bp,
        uint32_t w_ab, int32_t w_ab_rw,
        L1Stats& l1_st, FlatEraBuf& era, CatOp* cops, uint32_t* cvals,
        L0PotSlot a_pot = L0PotSlot{{0u, 0u, 0u}, 0u}, L0PotSlot b_pot = L0PotSlot{{0u, 0u, 0u}, 0u},
        typename CausalP::State b_cs = {}, CausalP* cp = nullptr
    ) const {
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
        if (b_is_solo) {
            l0_slots[f0].tag_flags |= L0_FLAG_DUP_SOLO;
            l0_slots[f1].tag_flags |= L0_FLAG_DUP_SOLO;
        }
        bool dp = pot_track_enabled();
        uint16_t pm0 = dp ? pot_shift_u16(a_pot.p[1], aa0) : 0u;
        uint16_t pm1 = dp ? pot_shift_u16(a_pot.p[2], aa1) : 0u;
        uint16_t pm2 = dp ? pot_shift_u16(b_pot.p[1], ba0) : 0u;
        uint16_t pm3 = dp ? pot_shift_u16(b_pot.p[2], ba1) : 0u;
        if (dp) {
            pot_set(c0, a_pot.p[0], a_pot.p[1], a_pot.p[2], 0u);
            pot_set(c1, a_pot.p[0], a_pot.p[1], a_pot.p[2], 0u);
            pot_set(f0, a_pot.p[0], a_pot.p[0], a_pot.p[0], b_pot.src);
            pot_set(f1, a_pot.p[0], a_pot.p[0], a_pot.p[0], b_pot.src);
        }
        if constexpr (CausalP::ENABLED) {
            cp->on_copy2(f0, f1, b_cs);
        } else {
            (void)b_cs; (void)cp;
        }
        emit_wire_pure_rw(arena, buf, ep_port(c0, 0u), true, ep_sock(2u), ba0, ba0_rw, b_pot.p[0], pm2, &l1_st, &era);
        emit_wire_pure_rw(arena, buf, ep_port(c1, 0u), true, ep_sock(3u), ba1, ba1_rw, b_pot.p[0], pm3, &l1_st, &era);
        uint32_t ra0 = l1.mk_rev_move(aa0, l1_st, era);
        uint32_t ra1 = l1.mk_rev_move(aa1, l1_st, era);
        emit_wire_pure_rw(arena, buf, ep_sock(0u), true, ep_port(f0, 0u), ra0, rw_inv(aa0_rw), pm0, a_pot.p[0], &l1_st, &era);
        emit_wire_pure_rw(arena, buf, ep_sock(1u), true, ep_port(f1, 0u), ra1, rw_inv(aa1_rw), pm1, a_pot.p[0], &l1_st, &era);
        buf.patch(ep_port(f0, 1u), ep_port(c0, 1u));
        buf.patch(ep_port(f0, 2u), ep_port(c1, 1u));
        buf.patch(ep_port(f1, 1u), ep_port(c0, 2u));
        buf.patch(ep_port(f1, 2u), ep_port(c1, 2u));
        end_contract(buf);
        ctr_add_u64(&ctrl->u_commits, 1ULL);
    }

    template <typename CausalP = NullCausalPolicy>
    __host__ __device__ IN4IN_NOINLINE void step_pair_aux_rules_rw(
        WarpArena& arena, ContractBuf& buf,
        uint32_t ta, uint32_t tb, uint32_t ka, uint32_t kb,
        uint32_t aa0, uint32_t aa1, uint32_t ba0, uint32_t ba1,
        int32_t aa0_rw, int32_t aa1_rw, int32_t ba0_rw, int32_t ba1_rw,
        uint32_t a_traj, uint32_t b_traj, int32_t a_traj_rw, int32_t b_traj_rw,
        uint32_t a_orig, uint32_t b_orig, uint32_t w_ab, int32_t w_ab_rw,
        L1Stats& l1_st, FlatEraBuf& era, CatOp* cops, uint32_t* cvals,
        L0PotSlot a_pot = L0PotSlot{{0u, 0u, 0u}, 0u}, L0PotSlot b_pot = L0PotSlot{{0u, 0u, 0u}, 0u},
        typename CausalP::State a_cs = {}, typename CausalP::State b_cs = {}, CausalP* cp = nullptr
    ) const {
        if constexpr (!CausalP::ENABLED) { (void)a_cs; (void)b_cs; (void)cp; }
        bool dp = pot_track_enabled();
        if (ta == TAG_CLOSED_BOX && tb == TAG_DUP_NEG) {
            era.push_rope(aa0);
            era.push_rope(aa1);
            era.push_rope(b_traj);
            uint32_t w0 = l1.retain_rope(w_ab);
            uint32_t b0 = alloc_core_rw(arena, TAG_CLOSED_BOX, w0,   0u, 0u, 0u, a_orig, w_ab_rw, RW_ID, RW_ID, RW_ID);
            uint32_t b1 = alloc_core_rw(arena, TAG_CLOSED_BOX, w_ab, 0u, 0u, 0u, a_orig, w_ab_rw, RW_ID, RW_ID, RW_ID);
            uint16_t pm0 = dp ? pot_shift_u16(b_pot.p[1], ba0) : 0u;
            uint16_t pm1 = dp ? pot_shift_u16(b_pot.p[2], ba1) : 0u;
            if (dp) { pot_set(b0, a_pot.p[0], 0u, 0u, 0u); pot_set(b1, a_pot.p[0], 0u, 0u, 0u); }
            emit_wire_pure_rw(arena, buf, ep_port(b0, 0u), true, ep_sock(0u), ba0, ba0_rw, b_pot.p[0], pm0, &l1_st, &era);
            emit_wire_pure_rw(arena, buf, ep_port(b1, 0u), true, ep_sock(1u), ba1, ba1_rw, b_pot.p[0], pm1, &l1_st, &era);
            end_contract(buf);
            ctr_add_u64(&ctrl->u_commits, 1ULL);
            return;
        }
        if (ta == TAG_LAPP && (tb == TAG_APP || tb == TAG_FRC || tb == TAG_NFRC_NEG)) {
            uint32_t an = alloc_core_rw(arena, TAG_APP, 0u, aa0, w_ab, 0u, 0u, RW_ID, aa0_rw, w_ab_rw, RW_ID);
            uint32_t cn = alloc_core_rw(arena, tb, 0u, ba0, ba1, 0u, 0u, RW_ID, ba0_rw, ba1_rw, RW_ID);
            uint16_t pm1 = dp ? pot_shift_u16(a_pot.p[2], aa1) : 0u;
            if (dp) {
                pot_set(an, a_pot.p[0], a_pot.p[1], a_pot.p[2], 0u);
                pot_set(cn, b_pot.p[0], b_pot.p[1], b_pot.p[2], b_pot.src);
            }
            buf.patch(ep_sock(0u), ep_port(an, 1u));
            uint32_t ra1 = l1.mk_rev_move(aa1, l1_st, era);
            emit_wire_pure_rw(arena, buf, ep_sock(1u), true, ep_port(an, 0u), ra1, rw_inv(aa1_rw), pm1, a_pot.p[0], &l1_st, &era);
            buf.patch(ep_port(an, 2u), ep_port(cn, 0u));
            for (uint32_t j = 0u; j < kb; ++j) {
                buf.patch(ep_sock(ka + j), ep_port(cn, j + 1u));
            }
            end_contract(buf);
            ctr_add_u64(&ctrl->u_commits, 1ULL);
            return;
        }
        if (ta == TAG_LAM && tb == TAG_FRC) {
            uint32_t ln = alloc_core_rw(arena, TAG_LAM, w_ab, aa0, aa1, 0u, 0u, w_ab_rw, aa0_rw, aa1_rw, RW_ID);
            uint16_t pm2 = dp ? pot_shift_u16(b_pot.p[1], ba0) : 0u;
            if (dp) pot_set(ln, a_pot.p[0], a_pot.p[1], a_pot.p[2], 0u);
            buf.patch(ep_sock(0u), ep_port(ln, 1u));
            buf.patch(ep_sock(1u), ep_port(ln, 2u));
            emit_wire_pure_rw(arena, buf, ep_port(ln, 0u), true, ep_sock(2u), ba0, ba0_rw, b_pot.p[0], pm2, &l1_st, &era);
            era.push_rope(ba1);
            end_contract(buf);
            ctr_add_u64(&ctrl->u_commits, 1ULL);
            return;
        }
        if (ta == TAG_NFRC_POS && tb == TAG_NFRC_NEG) {
            era.push_rope(aa1); era.push_rope(ba1);
            emit_wire_fused_rw(arena, buf, ep_sock(0u), true, aa0, aa0_rw, w_ab, w_ab_rw, ep_sock(1u), ba0, ba0_rw, l1_st, era, cops, cvals, a_pot.p[1], b_pot.p[1]);
            end_contract(buf);
            ctr_add_u64(&ctrl->u_commits, 1ULL);
            return;
        }
        if (ta == TAG_LAM && tb == TAG_NFRC_NEG) {
            era.push_rope(ba1);
            uint32_t c0 = alloc_core_rw(arena, TAG_LAM, w_ab, 0u, 0u, 0u, 0u, w_ab_rw, RW_ID, RW_ID, RW_ID);
            uint32_t f0n = alloc_core(arena, TAG_NFRC_POS, 0u, 0u, 0u, 0u, 0u);
            uint32_t f1n = alloc_core(arena, TAG_NFRC_NEG, 0u, 0u, 0u, 0u, 0u);
            uint16_t pm0 = dp ? pot_shift_u16(a_pot.p[1], aa0) : 0u;
            uint16_t pm1 = dp ? pot_shift_u16(a_pot.p[2], aa1) : 0u;
            uint16_t pm2 = dp ? pot_shift_u16(b_pot.p[1], ba0) : 0u;
            if (dp) {
                pot_set(c0,  a_pot.p[0], a_pot.p[1], a_pot.p[2], 0u);
                pot_set(f0n, a_pot.p[1], a_pot.p[1], 0u, 0u);
                pot_set(f1n, a_pot.p[2], a_pot.p[2], 0u, 0u);
            }
            emit_wire_pure_rw(arena, buf, ep_port(c0, 0u), true, ep_sock(2u), ba0, ba0_rw, b_pot.p[0], pm2, &l1_st, &era);
            uint32_t ra0 = l1.mk_rev_move(aa0, l1_st, era);
            uint32_t ra1 = l1.mk_rev_move(aa1, l1_st, era);
            emit_wire_pure_rw(arena, buf, ep_sock(0u), false, ep_port(f0n, 0u), ra0, rw_inv(aa0_rw), pm0, a_pot.p[1], &l1_st, &era);
            emit_wire_pure_rw(arena, buf, ep_sock(1u), true, ep_port(f1n, 0u), ra1, rw_inv(aa1_rw), pm1, a_pot.p[2], &l1_st, &era);
            buf.patch(ep_port(f0n, 1u), ep_port(c0, 1u));
            buf.patch(ep_port(f1n, 1u), ep_port(c0, 2u));
            end_contract(buf);
            ctr_add_u64(&ctrl->u_commits, 1ULL);
            return;
        }
        if (ta == TAG_NFRC_POS) {
            era.push_rope(aa1);
            uint32_t rev_w = l1.mk_rev_move(w_ab, l1_st, era);
            uint32_t c0 = alloc_core_rw(
                arena, tb, rev_w, 0u, 0u, b_traj, (tb == TAG_DUP_NEG) ? b_orig : 0u,
                rw_inv(w_ab_rw), RW_ID, RW_ID, b_traj_rw
            );
            uint16_t pm0 = dp ? pot_shift_u16(a_pot.p[1], aa0) : 0u;
            if (dp) pot_set(c0, b_pot.p[0], b_pot.p[1], b_pot.p[2], b_pot.src);
            if constexpr (CausalP::ENABLED) {
                if (tb == TAG_DUP_NEG) cp->on_copy1(c0, b_cs);
            }
            uint32_t ra0 = l1.mk_rev_move(aa0, l1_st, era);
            emit_wire_pure_rw(arena, buf, ep_sock(0u), true, ep_port(c0, 0u), ra0, rw_inv(aa0_rw), pm0, a_pot.p[0], &l1_st, &era);
            uint32_t baccs[2] = {ba0, ba1};
            int32_t  baccs_rw[2] = {ba0_rw, ba1_rw};
            uint32_t ar = tag_aux_arity(tb);
            for (uint32_t j = 0u; j < ar; ++j) {
                bool pol = tag_aux_pol(tb, j);
                uint32_t fj = alloc_core(arena, pol ? TAG_NFRC_POS : TAG_NFRC_NEG, 0u, 0u, 0u, 0u, 0u);
                uint16_t bjp = b_pot.p[j + 1u];
                uint16_t pmj = dp ? pot_shift_u16(bjp, baccs[j]) : 0u;
                if (dp) pot_set(fj, bjp, bjp, 0u, 0u);
                emit_wire_pure_rw(arena, buf, ep_port(fj, 0u), pol, ep_sock(ka + j), baccs[j], baccs_rw[j], bjp, pmj, &l1_st, &era);
                buf.patch(ep_port(c0, j + 1u), ep_port(fj, 1u));
            }
            for (uint32_t j = ar; j < 2u; ++j) era.push_rope(baccs[j]);
            end_contract(buf);
            ctr_add_u64(&ctrl->u_commits, 1ULL);
            return;
        }
        if (ta == TAG_DUP_POS && (tb == TAG_FRC || tb == TAG_NFRC_NEG)) {
            era.push_rope(ba1);
            uint32_t c0 = alloc_core(arena, tb, 0u, 0u, 0u, 0u, 0u);
            uint32_t c1 = alloc_core(arena, tb, 0u, 0u, 0u, 0u, 0u);
            uint32_t f0 = alloc_core_rw(arena, TAG_DUP_POS, w_ab, 0u, 0u, a_traj, a_orig, w_ab_rw, RW_ID, RW_ID, a_traj_rw);
            uint16_t pm0 = dp ? pot_shift_u16(a_pot.p[1], aa0) : 0u;
            uint16_t pm1 = dp ? pot_shift_u16(a_pot.p[2], aa1) : 0u;
            uint16_t pm2 = dp ? pot_shift_u16(b_pot.p[1], ba0) : 0u;
            if (dp) {
                pot_set(c0, a_pot.p[1], a_pot.p[1], 0u, 0u);
                pot_set(c1, a_pot.p[2], a_pot.p[2], 0u, 0u);
                pot_set(f0, a_pot.p[0], a_pot.p[1], a_pot.p[2], a_pot.src);
            }
            if constexpr (CausalP::ENABLED) {
                cp->on_copy1(f0, a_cs);
            }
            uint32_t ra0 = l1.mk_rev_move(aa0, l1_st, era);
            uint32_t ra1 = l1.mk_rev_move(aa1, l1_st, era);
            emit_wire_pure_rw(arena, buf, ep_sock(0u), true, ep_port(c0, 0u), ra0, rw_inv(aa0_rw), pm0, a_pot.p[1], &l1_st, &era);
            emit_wire_pure_rw(arena, buf, ep_sock(1u), true, ep_port(c1, 0u), ra1, rw_inv(aa1_rw), pm1, a_pot.p[2], &l1_st, &era);
            emit_wire_pure_rw(arena, buf, ep_port(f0, 0u), true, ep_sock(2u), ba0, ba0_rw, b_pot.p[0], pm2, &l1_st, &era);
            buf.patch(ep_port(c0, 1u), ep_port(f0, 1u));
            buf.patch(ep_port(c1, 1u), ep_port(f0, 2u));
            end_contract(buf);
            ctr_add_u64(&ctrl->u_commits, 1ULL);
            return;
        }
        era.push_rope(w_ab);
        cta_atomic_store_u32(&ctrl->error_code, (ta << 8) | tb);
    }

    // Complete S8S10 active-pair rewrite step!
    // Sprint 66F (`v13`): hot-path `MGR/ERA/LAM-APP/DUP-DUP` inline + outlined `IN4IN_NOINLINE` secondary rules!
    template <typename CausalP = NullCausalPolicy>
    __host__ __device__ IN4IN_NOINLINE void step_pair(
        WarpArena& arena, uint32_t pos_id, uint32_t neg_id, uint32_t lane,
        L1Stats& l1_st, FlatEraBuf& era, CatOp* cops, uint32_t* cvals, EvalFrame* estk,
        CausalP* cp = nullptr
    ) const {
        L0PotSlot a_pot = pot_get(pos_id);
        L0PotSlot b_pot = pot_get(neg_id);
        typename CausalP::State a_cs{}, b_cs{};
        if constexpr (CausalP::ENABLED) {
            cp->fetch_pair(pos_id, neg_id, a_cs, b_cs);
        } else {
            (void)cp;
        }
        L0Slot a{}, b{};
        bool a_hbk = false, b_hbk = false;
        uint32_t abk[8], bbk[8];
        int32_t arw[2], brw[2], abkrw[8], bbkrw[8];
        uint32_t a_orig = 0u, b_orig = 0u;
        ContractBuf buf{};
        uint32_t ka = 0u, kb = 0u;
        begin_contract_rw(pos_id, neg_id, a, a_hbk, abk, arw, abkrw, a_orig, b, b_hbk, bbk, brw, bbkrw, b_orig, buf, ka, kb);
        ctr_add_u64(&ctrl->slot_touches, 6ULL);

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
            emit_wire_pure_rw(arena, buf, ep_sock(0u), true, ep_sock(1u), wab, wab_rw, a_pot.p[1], b_pot.p[1], &l1_st, &era);
            end_contract(buf);
            ctr_add_u64(&ctrl->l0_silent, 1ULL);
            return;
        }
        if (tag_is_mgr(ta)) {
            absorb_mgr_into_core_rw<CausalP>(arena, buf, a, arw, ep_sock(0u), a_pot, b, b_hbk, bbk, brw, bbkrw, b_orig, b_pot, ka, kb, l1_st, era, cops, cvals, b_cs, cp);
            end_contract(buf);
            ctr_add_u64(&ctrl->l0_silent, 1ULL);
            return;
        }
        if (tag_is_mgr(tb)) {
            absorb_mgr_into_core_rw<CausalP>(arena, buf, b, brw, ep_sock(ka), b_pot, a, a_hbk, abk, arw, abkrw, a_orig, a_pot, 0u, ka, l1_st, era, cops, cvals, a_cs, cp);
            end_contract(buf);
            ctr_add_u64(&ctrl->l0_silent, 1ULL);
            return;
        }
        uint32_t c_step_id = 0u;
        if constexpr (CausalP::ENABLED) {
            c_step_id = cp->next_step_id();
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
            bool dp = pot_track_enabled();
            uint32_t ext_start = (ta == TAG_ERA_POS) ? ka : 0u;
            uint32_t otag = (ta == TAG_ERA_POS) ? tb : ta;
            uint32_t oar = tag_aux_arity(otag);
            L0PotSlot opot = (ta == TAG_ERA_POS) ? b_pot : a_pot;
            uint32_t oaccs[2] = {(ta == TAG_ERA_POS) ? ba0 : aa0, (ta == TAG_ERA_POS) ? ba1 : aa1};
            for (uint32_t j = 0u; j < oar; ++j) {
                uint32_t etag = tag_aux_pol(otag, j) ? TAG_ERA_POS : TAG_ERA_NEG;
                uint32_t e = alloc_core(arena, etag, 0u, 0u, 0u, 0u, 0u);
                if (dp) pot_set(e, pot_shift_u16(opot.p[j + 1u], oaccs[j]), 0u, 0u, 0u);
                buf.patch(ep_sock(ext_start + j), ep_port(e, 0u));
            }
            era.push_rope(pa_acc); era.push_rope(aa0); era.push_rope(aa1); era.push_rope(a_traj);
            era.push_rope(pb_acc); era.push_rope(ba0); era.push_rope(ba1); era.push_rope(b_traj);
            end_contract(buf);
            ctr_add_u64(&ctrl->u_commits, 1ULL);
            ctr_add_u64(&ctrl->era_commits, 1ULL);
            return;
        }

        uint32_t w_ab = ROPE_ID;
        if (pa_acc != ROPE_ID || pb_acc != ROPE_ID) {
            uint32_t rev_pb = l1.mk_rev_move(pb_acc, l1_st, era);
            w_ab = l1.mk_cat_move(pa_acc, rev_pb, l1_st, era, cops, cvals);
        }
        int32_t w_ab_rw = rw_cat(pa_acc_rw, rw_inv(pb_acc_rw));
        if constexpr (!SL) {
            if (pot_track_enabled()) {
                if (ta == TAG_LAM && aa1 != ROPE_ID) {
                    try_p0_r1_collapse_from_fe_cold(a_pot.p[2], pot_shift_u16(a_pot.p[2], aa1), aa1, aa1_rw, l1_st, era);
                }
                if (tb == TAG_APP && ba0 != ROPE_ID) {
                    try_p0_r1_collapse_from_fe_cold(b_pot.p[1], pot_shift_u16(b_pot.p[1], ba0), ba0, ba0_rw, l1_st, era);
                }
                if (tb == TAG_APP) {
                    try_p0_r1_collapse_to_fe_cold(a_pot.p[0], b_pot.p[0], w_ab, w_ab_rw, l1_st, era);
                } else if ((ctrl->v04_flags & V16_FLAG_AUDIT_POTBAND) != 0u) {
                    pot_audit_wire_cold(a_pot.p[0], b_pot.p[0], w_ab);
                }
            }
        }
        check_rw_id_sync(w_ab, w_ab_rw);

        if (ta == TAG_LAM && tb == TAG_APP) {
            if (w_ab == ROPE_ID) {
                int32_t w_beta_rw = track_rw() ? RW_X1 : RW_ID;
                emit_wire_fused_rw(arena, buf, ep_sock(0u), false, aa0, aa0_rw, ROPE_DEL0_FWD, w_beta_rw, ep_sock(2u), ba0, ba0_rw, l1_st, era, cops, cvals, a_pot.p[1], b_pot.p[1]);
                emit_wire_fused_rw(arena, buf, ep_sock(1u), true,  aa1, aa1_rw, ROPE_DEL0_FWD, w_beta_rw, ep_sock(3u), ba1, ba1_rw, l1_st, era, cops, cvals, a_pot.p[2], b_pot.p[2]);
                end_contract(buf);
                ctr_add_u64(&ctrl->u_commits, 1ULL);
                ctr_add_u64(&ctrl->beta_commits, 1ULL);
                ctr_add_u64(&ctrl->io_inline_fast, 1ULL);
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
                        } else if constexpr (!SL) {
                            if ((vf & V14_FLAG_FIXES_GE_ONE) != 0u && l1.sh_exact(w_ab, shv) && shv == 0 &&
                                check_fixes_ge_one_beta_cold(vf, w_ab, w_ab_rw, true, l1_st, era, estk)) {
                                use_xw = true;
                            }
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
                        uint32_t bp = cta_atomic_load_u32(&l1.ropes[w_ab].base_pt_idx);
                        if (bp >= 2u) {
                            cta_fence();
                            if (l1.base_pts[bp - 2u].s_out == 0) use_xw = true;
                        }
                    }
                }
                uint32_t w_beta = ROPE_ID;
                if (use_xw) {
                    w_beta = l1.mk_cat_move(ROPE_DEL0_FWD, w_ab, l1_st, era, cops, cvals);
                    ctr_add_u64(&ctrl->beta_xw_coalesced, 1ULL);
                } else {
                    uint32_t lifted = l1.mk_lift_move(w_ab, 1, l1_st, era);
                    w_beta = l1.mk_cat_move(lifted, ROPE_DEL0_FWD, l1_st, era, cops, cvals);
                }
                int32_t w_beta_rw = track_rw() ? gc->dag_alloc_beta_bridge(w_ab_rw) : RW_ID;
                uint32_t wb0 = l1.retain_rope(w_beta);
                emit_wire_fused_rw(arena, buf, ep_sock(0u), false, aa0, aa0_rw, wb0,    w_beta_rw, ep_sock(2u), ba0, ba0_rw, l1_st, era, cops, cvals, a_pot.p[1], b_pot.p[1]);
                emit_wire_fused_rw(arena, buf, ep_sock(1u), true,  aa1, aa1_rw, w_beta, w_beta_rw, ep_sock(3u), ba1, ba1_rw, l1_st, era, cops, cvals, a_pot.p[2], b_pot.p[2]);
                end_contract(buf);
                ctr_add_u64(&ctrl->u_commits, 1ULL);
                ctr_add_u64(&ctrl->beta_commits, 1ULL);
                ctr_add_u64(&ctrl->beta_free_skips, 1ULL);
                ctr_add_u64(&ctrl->io_inline_fast, 1ULL);
                return;
            }
            step_lam_app_baseline_rw(arena, buf, lane, aa0, aa1, ba0, ba1, aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                                     w_ab, w_ab_rw, l1_st, era, cops, cvals, estk, a_pot, b_pot);
            return;
        }

        if (ta == TAG_DUP_POS && tb == TAG_DUP_NEG) {
            if constexpr (!SL) {
                if (pot_track_enabled() && (ctrl->v04_flags & V16_FLAG_AUDIT_POTBAND) != 0u) {
                    pot_audit_wire_cold(a_pot.src, a_pot.p[0], a_traj);
                    pot_audit_wire_cold(b_pot.src, b_pot.p[0], b_traj);
                }
            }
            uint32_t c_screen_tag = 0u;
            uint64_t c_t0 = 0ULL;
            uint64_t c_rt0 = 0ULL;
            if constexpr (CausalP::ENABLED) {
                c_screen_tag = cp->shadow_screen_pn(a_cs, b_cs);
                c_t0  = cp->now_cyc();
                c_rt0 = l1_st.gramcut_ops;
            }
            uint32_t vf = ctrl->v04_flags;
            int dup_dec = -1; // 1 = ANN, 0 = COMM, -1 = fallback
            bool has_ja_o1 = false;
            int32_t s_ja_o1 = 0;
            uint32_t b_ja_o1 = BIT_EMPTY;
            bool count_bp_sc = false;
            int32_t p_ja_rw_seed = RW_UNKNOWN;

            if (w_ab == ROPE_ID && a_traj == b_traj) {
                dup_dec = 1;
            } else if ((vf & V04_FLAG_ORIG_COMM) != 0u && a_orig != 0u && b_orig != 0u && a_orig != b_orig) {
                // 1. 54A/55A Unconditional O(1) Origin Fast-Reject (`oa != ob => COMM`)
                if ((vf & V08_FLAG_AUDIT_ORIG_COMM) != 0u && estk != nullptr) {
                    audit_orig_fast_comm_exact(a_traj, w_ab, b_traj, l1_st, era, cops, cvals, estk);
                }
                l1_st.orig_comm_kills += 1ULL;
                l1_st.orig_fast_comm  += 1ULL;
                l1_st.l1_steps += 1ULL;
                count_bp_sc = true;
                dup_dec = 0;
            } else if (track_rw() && w_ab_rw == RW_ID && a_traj_rw != RW_UNKNOWN && a_traj_rw == b_traj_rw) {
                // 2. Zero-cost `RankWord` identical-trajectory ANN check!
                if ((vf & V05_FLAG_AUDIT_GC) != 0u && estk != nullptr) {
                    audit_gc_pair_cold(a_traj, w_ab, b_traj, 0, 0xBAD00001u, era, cops, cvals, estk);
                }
                l1_st.rw_id_ann_hits += 1ULL;
                l1_st.l1_steps += 1ULL;
                dup_dec = 1;
            } else {
                if constexpr (!SL) {
                    if (!track_rw() && (vf & V14_FLAG_FIXES_GE_ONE) != 0u &&
                        check_fixes_ge_one_pair_cold(vf, a_traj, w_ab, b_traj, l1_st, era, cops, cvals, estk)) {
                        dup_dec = 1;
                    }
                }
                // 3. O(1) `base_pt` shortcut (only when NOT in zero-BitSlp `RangeTable_DAG` mode!)
                bool skip_bp_for_direct_audit = ((vf & V05_FLAG_AUDIT_GC) != 0u) && ((vf & V04_FLAG_CUT64) == 0u);
                if (dup_dec < 0 && !skip_bp_for_direct_audit && !skip_eager_bp_in_rt_dag()) {
                    dup_dec = try_dup_bp_o1_shortcut(a_traj, a_bp, w_ab, b_traj, b_bp,
                                                     has_ja_o1, s_ja_o1, b_ja_o1, l1_st, era);
                }
                // 4. Flagship `v13` `RangeTable_DAG` (`63F` zero_eval_memo-first + dual `lift_peel` + 32-lane coop!)
                if (dup_dec < 0 && track_rw()) {
                    uint64_t gc_ops = 0ULL;
                    uint32_t gc_g = 0u;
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
                            audit_gc_pair_cold(a_traj, w_ab, b_traj, gc_ord, 0xBAD00002u, era, cops, cvals, estk);
                        }
                        l1_st.l1_steps += (1ULL + gc_ops);
                        if (gc_ord == GC_ORD_EQUAL) {
                            l1_st.gramcut_ann_hits += 1ULL;
                            dup_dec = 1;
                        } else {
                            l1_st.gramcut_comm_hits += 1ULL;
                            dup_dec = 0;
                        }
                    } else {
                        l1_st.gramcut_fallbacks += 1ULL;
                    }
                }
            }

            // Unified SINGLE commit site for all hot `DUP-DUP` ANN / COMM decisions!
            if (dup_dec == 1) {
                if (has_ja_o1) era.push_bit(b_ja_o1);
                ctr_add_u64(&ctrl->io_inline_fast, 1ULL);
                commit_dup_ann_rw<CausalP>(arena, buf, aa0, aa1, ba0, ba1, aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                                  a_traj, b_traj, a_orig, b_orig, w_ab, w_ab_rw, l1_st, era, cops, cvals, a_pot, b_pot,
                                  c_screen_tag, c_t0, c_rt0, estk, cp);
                return;
            }
            if (dup_dec == 0) {
                ctr_add_u64(&ctrl->io_inline_fast, 1ULL);
                commit_dup_comm_rw<CausalP>(
                    arena, buf, aa0, aa1, ba0, ba1, aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                    a_traj, b_traj, a_traj_rw, b_traj_rw, a_orig, b_orig,
                    a_bp, b_bp, has_ja_o1, s_ja_o1, b_ja_o1, count_bp_sc, w_ab, w_ab_rw, p_ja_rw_seed,
                    l1_st, era, cops, cvals, a_pot, b_pot,
                    a_cs, b_cs, c_step_id, c_screen_tag, c_t0, c_rt0, estk, cp
                );
                return;
            }

            // 5. Out-of-line `Cut64` / `DyadInt` / `w_loop` / `WaitPair` fallback
            step_dup_dup_fallback_rw<CausalP>(
                arena, buf, lane, vf, aa0, aa1, ba0, ba1, aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                a_traj, b_traj, a_traj_rw, b_traj_rw, a_orig, b_orig, a_bp, b_bp,
                has_ja_o1, s_ja_o1, b_ja_o1, w_ab, w_ab_rw, l1_st, era, cops, cvals, a_pot, b_pot,
                a_cs, b_cs, c_step_id, c_screen_tag, c_t0, c_rt0, estk, cp
            );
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
            if constexpr (!SL) {
                if (pot_track_enabled() && (ctrl->v04_flags & V16_FLAG_AUDIT_POTBAND) != 0u) {
                    pot_audit_wire_cold(a_pot.src, b_pot.p[0], p_ja);
                }
            }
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
            bool dp = pot_track_enabled();
            uint16_t pm0 = dp ? pot_shift_u16(a_pot.p[1], aa0) : 0u;
            uint16_t pm1 = dp ? pot_shift_u16(a_pot.p[2], aa1) : 0u;
            uint16_t pm2 = dp ? pot_shift_u16(b_pot.p[1], ba0) : 0u;
            uint16_t pm3 = dp ? pot_shift_u16(b_pot.p[2], ba1) : 0u;
            if (dp) {
                pot_set(c0, b_pot.p[0], b_pot.p[1], b_pot.p[2], 0u);
                pot_set(c1, b_pot.p[0], b_pot.p[1], b_pot.p[2], 0u);
                pot_set(f0, b_pot.p[0], b_pot.p[0], b_pot.p[0], a_pot.src);
                pot_set(f1, b_pot.p[0], b_pot.p[0], b_pot.p[0], a_pot.src);
            }
            if constexpr (CausalP::ENABLED) {
                cp->on_copy2(f0, f1, a_cs);
            }
            uint32_t ra0 = l1.mk_rev_move(aa0, l1_st, era);
            uint32_t ra1 = l1.mk_rev_move(aa1, l1_st, era);
            emit_wire_pure_rw(arena, buf, ep_sock(0u), true, ep_port(c0, 0u), ra0, rw_inv(aa0_rw), pm0, a_pot.p[0], &l1_st, &era);
            emit_wire_pure_rw(arena, buf, ep_sock(1u), true, ep_port(c1, 0u), ra1, rw_inv(aa1_rw), pm1, a_pot.p[0], &l1_st, &era);
            emit_wire_pure_rw(arena, buf, ep_port(f0, 0u), false, ep_sock(2u), ba0, ba0_rw, b_pot.p[0], pm2, &l1_st, &era);
            emit_wire_pure_rw(arena, buf, ep_port(f1, 0u), true, ep_sock(3u), ba1, ba1_rw, b_pot.p[0], pm3, &l1_st, &era);
            buf.patch(ep_port(c0, 1u), ep_port(f0, 1u));
            buf.patch(ep_port(c1, 1u), ep_port(f0, 2u));
            buf.patch(ep_port(c0, 2u), ep_port(f1, 1u));
            buf.patch(ep_port(c1, 2u), ep_port(f1, 2u));
            end_contract(buf);
            ctr_add_u64(&ctrl->u_commits, 1ULL);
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
            if constexpr (!SL) {
                if (pot_track_enabled() && (ctrl->v04_flags & V16_FLAG_AUDIT_POTBAND) != 0u) {
                    pot_audit_wire_cold(b_pot.src, a_pot.p[1], p_jb_lifted);
                }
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
            bool dp = pot_track_enabled();
            uint16_t pm0 = dp ? pot_shift_u16(a_pot.p[1], aa0) : 0u;
            uint16_t pm1 = dp ? pot_shift_u16(a_pot.p[2], aa1) : 0u;
            uint16_t pm2 = dp ? pot_shift_u16(b_pot.p[1], ba0) : 0u;
            uint16_t pm3 = dp ? pot_shift_u16(b_pot.p[2], ba1) : 0u;
            if (dp) {
                pot_set(c0, a_pot.p[0], a_pot.p[1], a_pot.p[2], 0u);
                pot_set(c1, a_pot.p[0], a_pot.p[1], a_pot.p[2], 0u);
                pot_set(f0, a_pot.p[1], a_pot.p[1], a_pot.p[1], b_pot.src);
                pot_set(f1, a_pot.p[2], a_pot.p[2], a_pot.p[2], b_pot.src);
            }
            if constexpr (CausalP::ENABLED) {
                cp->on_ln(f0, f1, b_cs, c_step_id);
            }
            emit_wire_pure_rw(arena, buf, ep_port(c0, 0u), true, ep_sock(2u), ba0, ba0_rw, b_pot.p[0], pm2, &l1_st, &era);
            emit_wire_pure_rw(arena, buf, ep_port(c1, 0u), true, ep_sock(3u), ba1, ba1_rw, b_pot.p[0], pm3, &l1_st, &era);
            uint32_t ra0 = l1.mk_rev_move(aa0, l1_st, era);
            uint32_t ra1 = l1.mk_rev_move(aa1, l1_st, era);
            emit_wire_pure_rw(arena, buf, ep_sock(0u), false, ep_port(f0, 0u), ra0, rw_inv(aa0_rw), pm0, a_pot.p[1], &l1_st, &era);
            emit_wire_pure_rw(arena, buf, ep_sock(1u), true,  ep_port(f1, 0u), ra1, rw_inv(aa1_rw), pm1, a_pot.p[2], &l1_st, &era);
            buf.patch(ep_port(f0, 1u), ep_port(c0, 1u));
            buf.patch(ep_port(f0, 2u), ep_port(c1, 1u));
            buf.patch(ep_port(f1, 1u), ep_port(c0, 2u));
            buf.patch(ep_port(f1, 2u), ep_port(c1, 2u));
            end_contract(buf);
            ctr_add_u64(&ctrl->u_commits, 1ULL);
            return;
        }
        if (ta == TAG_LAPP && tb == TAG_DUP_NEG) {
            step_pair_lapp_dup_rw<CausalP>(arena, buf, b.is_solo(), aa0, aa1, ba0, ba1, aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                                  b_traj, b_traj_rw, b_orig, b_bp, w_ab, w_ab_rw, l1_st, era, cops, cvals, a_pot, b_pot, b_cs, cp);
            return;
        }
        step_pair_aux_rules_rw<CausalP>(arena, buf, ta, tb, ka, kb, aa0, aa1, ba0, ba1, aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                               a_traj, b_traj, a_traj_rw, b_traj_rw, a_orig, b_orig, w_ab, w_ab_rw,
                               l1_st, era, cops, cvals, a_pot, b_pot, a_cs, b_cs, cp);
    }

    template <typename CausalP = NullCausalPolicy>
    __host__ __device__ IN4IN_NOINLINE void step_wait_wake(
        WarpArena& arena, uint32_t wait_id, bool ans,
        L1Stats& l1_st, FlatEraBuf& era, CatOp* cops, uint32_t* cvals,
        EvalFrame* c_estk = nullptr, CausalP* cp = nullptr
    ) const {
        L0PotSlot w_pot = pot_get(wait_id);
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
            uint16_t lap = static_cast<uint16_t>(w_pot.p[0] + 1u);
            emit_wire_fused_rw(arena, buf, ep_sock(0u), false, aa0, aa0_rw, wb0,    w_beta_rw, ep_sock(2u), ab0, ab0_rw, l1_st, era, cops, cvals, lap, w_pot.p[1]);
            emit_wire_fused_rw(arena, buf, ep_sock(1u), true,  aa1, aa1_rw, w_beta, w_beta_rw, ep_sock(3u), ab1, ab1_rw, l1_st, era, cops, cvals, lap, w_pot.p[1]);
            end_contract(buf);
            ctr_add_u64(&ctrl->u_commits, 1ULL);
            ctr_add_u64(&ctrl->beta_commits, 1ULL);
            return;
        }
        if (w.tag() == TAG_WAIT_PAIR) {
            L0PotSlot ap{{w_pot.p[0], w_pot.p[0], w_pot.p[0]}, w_pot.p[2]};
            L0PotSlot bp{{w_pot.p[1], w_pot.p[1], w_pot.p[1]}, w_pot.src};
            typename CausalP::State a_cs{}, b_cs{};
            uint32_t c_step_id = 0u, c_screen_tag = 0u;
            uint64_t c_t0 = 0ULL, c_rt0 = 0ULL;
            if constexpr (CausalP::ENABLED) {
                cp->pop_wait(wait_id, a_cs, b_cs, c_step_id, c_screen_tag, c_t0, c_rt0);
            } else {
                (void)c_estk; (void)cp;
            }
            if (ans) {
                commit_dup_ann_rw<CausalP>(arena, buf, aa0, aa1, ab0, ab1, aa0_rw, aa1_rw, ab0_rw, ab1_rw,
                                  traj_a, traj_b, orig_a, orig_b, w_ab, w_ab_rw, l1_st, era, cops, cvals, ap, bp,
                                  c_screen_tag, c_t0, c_rt0, c_estk, cp);
            } else {
                commit_dup_comm_rw<CausalP>(
                    arena, buf, aa0, aa1, ab0, ab1, aa0_rw, aa1_rw, ab0_rw, ab1_rw,
                    traj_a, traj_b, traj_a_rw, traj_b_rw, orig_a, orig_b,
                    0u, 0u, false, 0, BIT_EMPTY, false, w_ab, w_ab_rw, RW_UNKNOWN,
                    l1_st, era, cops, cvals, ap, bp,
                    a_cs, b_cs, c_step_id, c_screen_tag, c_t0, c_rt0, c_estk, cp
                );
            }
        }
    }

    __host__ __device__ __forceinline__ uint32_t get_mate_dw(uint32_t ep) const {
        if (ep == EP_ROOT) return ctrl->root_mate;
        if (ep_is_port(ep)) return l0_slots[ep_node(ep)].ports[ep_slot(ep)];
        return EP_UNLINKED;
    }

    __host__ __device__ __forceinline__ void set_mate_dw(uint32_t ep, uint32_t val) const {
        if (ep == EP_ROOT) {
            ctrl->root_mate = val;
        } else if (ep_is_port(ep)) {
            l0_slots[ep_node(ep)].ports[ep_slot(ep)] = val;
        }
    }

    __host__ __device__ IN4IN_NOINLINE void force_lapp_in_place(uint32_t nid) const {
        L0Slot& sl = l0_slots[nid];
        sl.tag_flags = (sl.tag_flags & ~0xFu & ~L0_FLAG_POS) | TAG_APP;
        uint32_t out_m = sl.ports[0];
        uint32_t fn_m  = sl.ports[2];
        sl.ports[0] = fn_m;
        sl.ports[2] = out_m;
        uint32_t bkh = sl.bk_handle;
        if (bkh != 0u) {
            uint32_t tmp = l0_bk[bkh].w[0];
            l0_bk[bkh].w[0] = l0_bk[bkh].w[2];
            l0_bk[bkh].w[2] = tmp;
            if (track_rw() && (sl.tag_flags & L0_FLAG_BK_RW_NON_ID) != 0u) {
                int32_t rtmp = l0_bk_rw[bkh].rw[0];
                l0_bk_rw[bkh].rw[0] = l0_bk_rw[bkh].rw[2];
                l0_bk_rw[bkh].rw[2] = rtmp;
            }
        }
        set_mate_dw(out_m, ep_port(nid, 2u));
        set_mate_dw(fn_m,  ep_port(nid, 0u));
        if (ep_is_port(fn_m) && ep_slot(fn_m) == 0u) {
            uint32_t fid = ep_node(fn_m);
            L0Slot fsl = l0_slots[fid];
            if constexpr (SL) {
                if (fsl.tag() == TAG_ERA_POS) push_active(fid, nid);
            } else {
                if (fsl.is_pos() && fsl.tag() != TAG_LAPP) push_active(fid, nid);
            }
        }
        if constexpr (SL) {
            if (ep_is_port(out_m) && ep_slot(out_m) == 0u && l0_slots[ep_node(out_m)].tag() == TAG_ERA_NEG) {
                push_active(0x40000000u | nid, ep_node(out_m));
            }
        }
    }

    __host__ __device__ IN4IN_NOINLINE void set_core_p_acc_rw(
        uint32_t nid, uint32_t new_p, int32_t new_p_rw, uint32_t& old_p, int32_t& old_p_rw
    ) const {
        L0Slot& sl = l0_slots[nid];
        uint32_t bkh = sl.bk_handle;
        bool trw = track_rw();
        if (bkh == 0u) {
            old_p = ROPE_ID;
            old_p_rw = RW_ID;
            if (new_p == ROPE_ID) {
                check_rw_id_sync(new_p, new_p_rw);
            } else {
                int32_t old_traj_rw = (trw && l0_rw != nullptr && (sl.tag_flags & L0_FLAG_RW_NON_ID) != 0u)
                    ? l0_rw[nid].rw[0] : RW_ID;
                uint32_t w[8] = {new_p, 0u, 0u, sl.aux, sl.aux2, 0u, 0u, 0u};
                int32_t  rw[8] = {new_p_rw, RW_ID, RW_ID, old_traj_rw, RW_ID, RW_ID, RW_ID, RW_ID};
                bool bk_rw_nz = false;
                uint32_t nbk = alloc_l0_bk_rw(w, rw, bk_rw_nz);
                sl.bk_handle = nbk;
                sl.aux = 0u;
                sl.aux2 = 0u;
                sl.tag_flags = (sl.tag_flags & ~L0_FLAG_RW_NON_ID) | L0_FLAG_NON_ID_BK |
                               (bk_rw_nz ? L0_FLAG_BK_RW_NON_ID : 0u);
            }
        } else {
            old_p = l0_bk[bkh].w[0];
            l0_bk[bkh].w[0] = new_p;
            if (trw && l0_bk_rw != nullptr) {
                if ((sl.tag_flags & L0_FLAG_BK_RW_NON_ID) != 0u) {
                    old_p_rw = l0_bk_rw[bkh].rw[0];
                    l0_bk_rw[bkh].rw[0] = new_p_rw;
                } else {
                    old_p_rw = RW_ID;
                    if (new_p_rw != RW_ID) {
                        for (uint32_t j = 0u; j < 8u; ++j) l0_bk_rw[bkh].rw[j] = RW_ID;
                        l0_bk_rw[bkh].rw[0] = new_p_rw;
                        sl.tag_flags |= L0_FLAG_BK_RW_NON_ID;
                    }
                }
            } else {
                old_p_rw = RW_ID;
            }
        }
    }

    // Bounded dynamic closed-component clone (`Lam >< DupNeg`, <= 96 slots, 0 stack/spills via `sib_stk`)!
    // Matches Rust `v0.8.9` `try_dyn_clone` -- clones closed lambdas (`uni.blc`, Church booleans, `cons`) in O(k)
    // with ZERO `DUP_POS` / `DUP_COMM` bookkeeping blowup!
    __host__ __device__ IN4IN_NOINLINE bool try_dyn_clone_rw(
        WarpArena& arena, uint32_t lam_id, uint32_t dup_id,
        L1Stats& l1_st, FlatEraBuf& era, CatOp* cops, uint32_t* cvals
    ) const {
        constexpr uint32_t MAX_K = 64u;
        uint32_t* dc_buf = l1.bits.sib_stk;
        if (dc_buf == nullptr) return false;
        uint32_t* comp     = dc_buf;
        uint32_t* comp_new = dc_buf + MAX_K;
        uint32_t* ormp_k   = dc_buf + 2u * MAX_K;
        uint32_t* ormp_v   = dc_buf + 3u * MAX_K;

        uint32_t comp_len = 1u;
        comp[0] = lam_id;
        for (uint32_t idx = 0u; idx < comp_len; ++idx) {
            uint32_t u = comp[idx];
            L0Slot cu = l0_slots[u];
            if (!cu.is_live()) return false;
            uint32_t tag = cu.tag();
            if (tag_is_wait(tag) || tag == TAG_DUP_POS || (tag == TAG_DUP_NEG && !cu.is_solo())) {
                return false;
            }
            uint32_t arity = tag_aux_arity(tag);
            uint32_t start_s = (u == lam_id) ? 1u : 0u;
            for (uint32_t s = start_s; s <= arity; ++s) {
                uint32_t nb = cu.ports[s];
                if (!ep_is_port(nb)) return false;
                uint32_t vn = ep_node(nb);
                uint32_t vs = ep_slot(nb);
                if (vn == dup_id || (vn == lam_id && vs == 0u)) return false;
                bool seen = false;
                for (uint32_t j = 0u; j < comp_len; ++j) {
                    if (comp[j] == vn) { seen = true; break; }
                }
                if (!seen) {
                    if (comp_len >= MAX_K) return false;
                    comp[comp_len++] = vn;
                }
            }
        }

        // Closed component verified! Pop `dup_id` and clone component directly.
        L0Slot dup_sl{}; bool dup_hbk = false;
        uint32_t dup_bk[8]; int32_t dup_rw[2], dup_bkrw[8]; uint32_t dup_orig = 0u;
        pop_l0_node_rw(dup_id, dup_sl, dup_hbk, dup_bk, dup_rw, dup_bkrw, dup_orig);
        uint32_t e1 = dup_sl.ports[1];
        uint32_t e2 = dup_sl.ports[2];
        uint32_t pb_acc = 0u, ba0 = 0u, ba1 = 0u, b_traj = 0u;
        int32_t pb_acc_rw = RW_ID, ba0_rw = RW_ID, ba1_rw = RW_ID, b_traj_rw = RW_ID;
        unpack_core(dup_sl, dup_hbk, dup_bk, pb_acc, ba0, ba1, b_traj);
        unpack_core_rw(dup_hbk, dup_rw, dup_bkrw, pb_acc_rw, ba0_rw, ba1_rw, b_traj_rw);
        era.push_rope(b_traj);

        uint32_t pa_acc = ROPE_ID; int32_t pa_acc_rw = RW_ID;
        set_core_p_acc_rw(lam_id, ROPE_ID, RW_ID, pa_acc, pa_acc_rw);
        uint32_t w_ab = ROPE_ID;
        if (pa_acc != ROPE_ID || pb_acc != ROPE_ID) {
            uint32_t rev_pb = l1.mk_rev_move(pb_acc, l1_st, era);
            w_ab = l1.mk_cat_move(pa_acc, rev_pb, l1_st, era, cops, cvals);
        }
        int32_t w_ab_rw = rw_cat(pa_acc_rw, rw_inv(pb_acc_rw));
        check_rw_id_sync(w_ab, w_ab_rw);
        uint32_t dummy_p = ROPE_ID; int32_t dummy_rw = RW_ID;
        set_core_p_acc_rw(lam_id, l1.retain_rope(w_ab), w_ab_rw, dummy_p, dummy_rw);

        uint32_t ormp_len = 0u;
        bool trw = track_rw();
        for (uint32_t i = 0u; i < comp_len; ++i) {
            uint32_t u = comp[i];
            L0Slot cu = l0_slots[u];
            uint32_t tag = cu.tag();
            uint32_t nu = 0u;
            if (tag_is_mgr(tag)) {
                uint32_t f = l1.retain_rope(cu.aux);
                uint32_t b = l1.retain_rope(cu.aux2);
                int32_t f_rw = RW_ID, b_rw = RW_ID;
                if (trw && l0_rw != nullptr && (cu.tag_flags & L0_FLAG_RW_NON_ID) != 0u) {
                    f_rw = l0_rw[u].rw[0]; b_rw = l0_rw[u].rw[1];
                }
                nu = alloc_mgr_rw(arena, cu.is_pos(), f, b, f_rw, b_rw);
            } else {
                bool hbk = (cu.bk_handle != 0u);
                uint32_t ubk[8] = {0u,0u,0u,0u,0u,0u,0u,0u};
                int32_t urw[2] = {RW_ID, RW_ID};
                int32_t ubkrw[8] = {RW_ID,RW_ID,RW_ID,RW_ID,RW_ID,RW_ID,RW_ID,RW_ID};
                if (hbk) {
                    for (uint32_t j = 0u; j < 8u; ++j) ubk[j] = l0_bk[cu.bk_handle].w[j];
                    if (trw && l0_bk_rw != nullptr && (cu.tag_flags & L0_FLAG_BK_RW_NON_ID) != 0u) {
                        for (uint32_t j = 0u; j < 8u; ++j) ubkrw[j] = l0_bk_rw[cu.bk_handle].rw[j];
                    }
                }
                if (trw && l0_rw != nullptr && (cu.tag_flags & L0_FLAG_RW_NON_ID) != 0u) {
                    urw[0] = l0_rw[u].rw[0]; urw[1] = l0_rw[u].rw[1];
                }
                uint32_t p_acc = 0u, acc0 = 0u, acc1 = 0u, traj = 0u;
                int32_t p_acc_rw = RW_ID, acc0_rw = RW_ID, acc1_rw = RW_ID, traj_rw = RW_ID;
                unpack_core(cu, hbk, ubk, p_acc, acc0, acc1, traj);
                unpack_core_rw(hbk, urw, ubkrw, p_acc_rw, acc0_rw, acc1_rw, traj_rw);
                uint32_t p_cl = (u == lam_id) ? l1.retain_rope(w_ab) : l1.retain_rope(p_acc);
                int32_t  p_cl_rw = (u == lam_id) ? w_ab_rw : p_acc_rw;
                uint32_t a0_c = l1.retain_rope(acc0);
                uint32_t a1_c = l1.retain_rope(acc1);
                uint32_t tr_c = l1.retain_rope(traj);
                uint32_t noid = 0u;
                if (tag_is_dup(tag)) {
                    uint32_t oid = (l0_origins != nullptr) ? l0_origins[u] : (hbk ? ubk[4] : cu.aux2);
                    bool found = false;
                    for (uint32_t k = 0u; k < ormp_len; ++k) {
                        if (ormp_k[k] == oid) { noid = ormp_v[k]; found = true; break; }
                    }
                    if (!found) {
                        uint32_t fresh = ctr_add_u32(&ctrl->next_orig_id, 1u);
                        if (fresh == 0u) fresh = ctr_add_u32(&ctrl->next_orig_id, 1u);
                        noid = fresh;
                        if (ormp_len < MAX_K) { ormp_k[ormp_len] = oid; ormp_v[ormp_len] = fresh; ++ormp_len; }
                    }
                } else if (tag == TAG_CLOSED_BOX) {
                    noid = hbk ? ubk[4] : cu.aux2;
                }
                nu = alloc_core_rw(arena, tag, p_cl, a0_c, a1_c, tr_c, noid, p_cl_rw, acc0_rw, acc1_rw, traj_rw);
                if (cu.is_solo()) l0_slots[nu].tag_flags |= L0_FLAG_DUP_SOLO;
            }
            comp_new[i] = nu;
        }
        era.push_rope(w_ab);

        uint32_t clone_root = comp_new[0];
        for (uint32_t i = 0u; i < comp_len; ++i) {
            uint32_t u = comp[i];
            L0Slot cu = l0_slots[u];
            uint32_t arity = tag_aux_arity(cu.tag());
            uint32_t start_s = (u == lam_id) ? 1u : 0u;
            for (uint32_t s = start_s; s <= arity; ++s) {
                uint32_t nb = cu.ports[s];
                uint32_t vn = ep_node(nb);
                uint32_t vs = ep_slot(nb);
                if (u < vn || (u == vn && s < vs)) {
                    uint32_t nu = comp_new[i];
                    uint32_t nv = 0u;
                    for (uint32_t j = 0u; j < comp_len; ++j) {
                        if (comp[j] == vn) { nv = comp_new[j]; break; }
                    }
                    link(ep_port(nu, s), ep_port(nv, vs));
                }
            }
        }
        if (ba0 == ROPE_ID) {
            check_rw_id_sync(ba0, ba0_rw);
            link(ep_port(lam_id, 0u), e1);
        } else {
            uint32_t m0 = alloc_mgr_rw(arena, true, ba0, ROPE_ID, ba0_rw, RW_ID);
            link(ep_port(lam_id, 0u), ep_port(m0, 1u));
            link(ep_port(m0, 0u), e1);
        }
        if (ba1 == ROPE_ID) {
            check_rw_id_sync(ba1, ba1_rw);
            link(ep_port(clone_root, 0u), e2);
        } else {
            uint32_t m1 = alloc_mgr_rw(arena, true, ba1, ROPE_ID, ba1_rw, RW_ID);
            link(ep_port(clone_root, 0u), ep_port(m1, 1u));
            link(ep_port(m1, 0u), e2);
        }
        ctr_add_u64(&ctrl->u_commits, 1ULL);
        return true;
    }

    // Eager `DeadMgr` / `DeadApp` / `Solo` accelerators (strictly for `V12_FLAG_DEMAND_WALK` / `uni_tower2`!)
    __host__ __device__ IN4IN_NOINLINE void step_era_accel(
        WarpArena& arena, uint32_t tagged_id, uint32_t e_id,
        L1Stats& l1_st, FlatEraBuf& era, CatOp* cops, uint32_t* cvals
    ) const {
        uint32_t kind = tagged_id & 0xE0000000u;
        uint32_t nid  = tagged_id & 0x1FFFFFFFu;
        if (kind == 0x80000000u) {
            // DeadMgr(m_id, e_id)
            L0Slot sm = l0_slots[nid];
            L0Slot se = l0_slots[e_id];
            if (!sm.is_live() || !se.is_live() || !tag_is_mgr(sm.tag()) || !tag_is_era(se.tag()) ||
                sm.ports[1] != ep_port(e_id, 0u)) return;
            L0Slot m_sl{}; bool m_hbk = false; uint32_t m_bk[8]; int32_t m_rw[2], m_bkrw[8]; uint32_t m_orig = 0u;
            pop_l0_node_rw(nid, m_sl, m_hbk, m_bk, m_rw, m_bkrw, m_orig);
            era.push_rope(m_sl.aux);
            era.push_rope(m_sl.aux2);
            link(m_sl.ports[0], ep_port(e_id, 0u));
            ctr_add_u64(&ctrl->l0_silent, 1ULL);
        } else if (kind == 0x40000000u) {
            // DeadApp(a_id, e_id)
            L0Slot sa = l0_slots[nid];
            L0Slot se = l0_slots[e_id];
            if (!sa.is_live() || !se.is_live() || sa.tag() != TAG_APP || se.tag() != TAG_ERA_NEG ||
                sa.ports[2] != ep_port(e_id, 0u)) return;
            L0Slot a_sl{}, e_sl{}; bool a_hbk = false, e_hbk = false;
            uint32_t a_bk[8], e_bk[8]; int32_t a_rw[2], e_rw[2], a_bkrw[8], e_bkrw[8]; uint32_t a_o = 0u, e_o = 0u;
            pop_l0_node_rw(nid,  a_sl, a_hbk, a_bk, a_rw, a_bkrw, a_o);
            pop_l0_node_rw(e_id, e_sl, e_hbk, e_bk, e_rw, e_bkrw, e_o);
            uint32_t ap, a0, a1, at, ep_r, e0_r, e1_r, et;
            unpack_core(a_sl, a_hbk, a_bk, ap, a0, a1, at);
            unpack_core(e_sl, e_hbk, e_bk, ep_r, e0_r, e1_r, et);
            era.push_rope(ap); era.push_rope(a0); era.push_rope(a1); era.push_rope(at);
            era.push_rope(ep_r); era.push_rope(e0_r); era.push_rope(e1_r); era.push_rope(et);
            uint32_t n0 = alloc_core(arena, TAG_ERA_NEG, 0u, 0u, 0u, 0u, 0u);
            uint32_t n1 = alloc_core(arena, TAG_ERA_NEG, 0u, 0u, 0u, 0u, 0u);
            link(a_sl.ports[0], ep_port(n0, 0u));
            link(a_sl.ports[1], ep_port(n1, 0u));
            ctr_add_u64(&ctrl->u_commits, 1ULL);
        } else {
            // Solo(d_id, ds, e_id): kind == 0x20000000u -> ds=1, kind == 0x60000000u -> ds=2
            uint32_t ds = (kind == 0x20000000u) ? 1u : 2u;
            uint32_t ks = (ds == 1u) ? 2u : 1u;
            L0Slot sd = l0_slots[nid];
            L0Slot se = l0_slots[e_id];
            if (!sd.is_live() || !se.is_live() || sd.tag() != TAG_DUP_NEG || !sd.is_solo() ||
                se.tag() != TAG_ERA_NEG || sd.ports[ds] != ep_port(e_id, 0u)) return;
            uint32_t ep0 = sd.ports[0];
            uint32_t epk = sd.ports[ks];
            if ((ep_is_port(ep0) && ep_node(ep0) == nid) || (ep_is_port(epk) && ep_node(epk) == nid)) return;
            L0Slot d_sl{}, e_sl{}; bool d_hbk = false, e_hbk = false;
            uint32_t d_bk[8], e_bk[8]; int32_t d_rw[2], e_rw[2], d_bkrw[8], e_bkrw[8]; uint32_t d_o = 0u, e_o = 0u;
            pop_l0_node_rw(nid,  d_sl, d_hbk, d_bk, d_rw, d_bkrw, d_o);
            pop_l0_node_rw(e_id, e_sl, e_hbk, e_bk, e_rw, e_bkrw, e_o);
            uint32_t ep_r, e0_r, e1_r, et;
            unpack_core(e_sl, e_hbk, e_bk, ep_r, e0_r, e1_r, et);
            era.push_rope(ep_r); era.push_rope(e0_r); era.push_rope(e1_r); era.push_rope(et);
            uint32_t p_acc = 0u, a0 = 0u, a1 = 0u, traj = 0u;
            int32_t p_acc_rw = RW_ID, a0_rw = RW_ID, a1_rw = RW_ID, traj_rw = RW_ID;
            unpack_core(d_sl, d_hbk, d_bk, p_acc, a0, a1, traj);
            unpack_core_rw(d_hbk, d_rw, d_bkrw, p_acc_rw, a0_rw, a1_rw, traj_rw);
            era.push_rope(traj);
            uint32_t keep_a = (ks == 1u) ? a0 : a1;
            uint32_t drop_a = (ks == 1u) ? a1 : a0;
            int32_t  keep_a_rw = (ks == 1u) ? a0_rw : a1_rw;
            era.push_rope(drop_a);
            uint32_t w = keep_a;
            if (p_acc != ROPE_ID) {
                uint32_t rp = l1.mk_rev_move(p_acc, l1_st, era);
                w = l1.mk_cat_move(rp, keep_a, l1_st, era, cops, cvals);
            }
            int32_t w_rw = rw_cat(rw_inv(p_acc_rw), keep_a_rw);
            if (w == ROPE_ID) {
                check_rw_id_sync(w, w_rw);
                link(ep0, epk);
            } else {
                uint32_t m = alloc_mgr_rw(arena, true, w, ROPE_ID, w_rw, RW_ID);
                link(ep0, ep_port(m, 1u));
                link(ep_port(m, 0u), epk);
            }
            ctr_add_u64(&ctrl->u_commits, 1ULL);
        }
    }

    struct DwWhnfFrame {
        uint32_t kind; // 0 = Enter(ep, eg), 1 = AfterChild(ep, eg, cid, cgen)
        uint32_t ep;
        uint32_t eg;
        uint32_t cid;
        uint32_t cgen;
    };

    struct DwNfFrame {
        uint32_t ep;
        uint32_t eg;
        uint32_t ctx_off;
        uint32_t ctx_len;
        uint32_t br_top;
    };

    struct DwCtxEntry {
        int32_t  s;
        uint32_t bit_id;
        uint32_t br_head;
        uint32_t _pad;
    };

    struct DwBrNode {
        uint32_t prev;
        uint32_t branch;
    };

    __host__ __device__ __forceinline__ bool is_live_gen_dw(uint32_t ep, uint32_t eg) const {
        if (ep == EP_ROOT) return true;
        if (!ep_is_port(ep)) return false;
        L0Slot sl = l0_slots[ep_node(ep)];
        return sl.is_live() && sl.meta == eg;
    }

    __host__ __device__ __forceinline__ bool is_reducible_aux_dw(uint32_t nid, uint32_t slot) const {
        uint32_t tag = l0_slots[nid].tag();
        if (tag == TAG_LAPP) return slot == 0u;
        if (tag == TAG_APP) return slot == 2u;
        if (tag == TAG_DUP_NEG) return (slot == 1u || slot == 2u);
        if (tag == TAG_MGR_POS || tag == TAG_MGR_NEG) return slot == 1u;
        return false;
    }

    struct DwEmitFrame {
        uint32_t kind_allow; // bit 0: 0=Enter, 1=ExitLam; bit 1: allow_box
        uint32_t tid_or_nid;
        uint32_t sink_or_d;
        uint32_t p_acc;
        int32_t  p_acc_rw;
    };
    struct DwUseNode {
        uint32_t u_port;
        uint32_t u_depth;
        uint32_t next;
    };
    struct DwBindUse {
        uint32_t u_port;
        uint32_t u_depth;
    };
    struct DwBindFrame {
        uint32_t src;
        uint32_t lo;
        uint32_t hi;
    };

    __host__ __device__ IN4IN_NOINLINE bool try_attach_acc_rw_dw(
        uint32_t ep, uint32_t acc, int32_t acc_rw
    ) const {
        if (!ep_is_port(ep)) return false;
        uint32_t nid = ep_node(ep);
        uint32_t s = ep_slot(ep);
        if (s < 1u || s > 2u) return false;
        L0Slot& sl = l0_slots[nid];
        if (!tag_is_core(sl.tag())) return false;
        if (sl.bk_handle == 0u) {
            uint32_t w[8] = {0u, 0u, 0u, sl.aux, sl.aux2, 0u, 0u, 0u};
            w[s] = acc;
            int32_t old_traj_rw = (track_rw() && l0_rw != nullptr && (sl.tag_flags & L0_FLAG_RW_NON_ID) != 0u) ? l0_rw[nid].rw[0] : RW_ID;
            int32_t rws[8] = {RW_ID, RW_ID, RW_ID, old_traj_rw, RW_ID, RW_ID, RW_ID, RW_ID};
            rws[s] = acc_rw;
            bool bk_rw_nz = false;
            sl.bk_handle = alloc_l0_bk_rw(w, rws, bk_rw_nz);
            sl.aux = 0u;
            sl.aux2 = 0u;
            sl.tag_flags = (sl.tag_flags & ~L0_FLAG_RW_NON_ID) |
                           L0_FLAG_NON_ID_BK |
                           (bk_rw_nz ? L0_FLAG_BK_RW_NON_ID : 0u);
            return true;
        }
        if (l0_bk[sl.bk_handle].w[s] == ROPE_ID) {
            l0_bk[sl.bk_handle].w[s] = acc;
            if (track_rw() && l0_bk_rw != nullptr) {
                if ((sl.tag_flags & L0_FLAG_BK_RW_NON_ID) != 0u) {
                    if (l0_bk_rw[sl.bk_handle].rw[s] != RW_ID) {
                        taint_rw();
                    } else {
                        l0_bk_rw[sl.bk_handle].rw[s] = acc_rw;
                    }
                } else if (acc_rw != RW_ID) {
                    for (uint32_t j = 0u; j < 8u; ++j) l0_bk_rw[sl.bk_handle].rw[j] = RW_ID;
                    l0_bk_rw[sl.bk_handle].rw[s] = acc_rw;
                    sl.tag_flags |= L0_FLAG_BK_RW_NON_ID;
                }
            }
            return true;
        }
        return false;
    }

    // Stackless iterative on-GPU `ClosedBox` unboxer (exact match to Rust `v0.8.9`
    // `unbox_closed_box` + `emit_subterm_converged` + `bind_tree_converged`, ZERO recursion, LOCAL: 0!)
    __host__ __device__ IN4IN_NOINLINE void unbox_closed_box_dw(
        WarpArena& arena, uint32_t bid, L1Stats& l1_st, FlatEraBuf& era
    ) const {
        if (term_nodes == nullptr || dw_scratch == nullptr) {
            ctrl->error_code = 0xDEAD0003u;
            return;
        }
        L0Slot sl{}; bool hbk = false;
        uint32_t bk[8]; int32_t rw[2], bkrw[8]; uint32_t root_tid = 0u;
        pop_l0_node_rw(bid, sl, hbk, bk, rw, bkrw, root_tid);
        uint32_t other = sl.ports[0];
        uint32_t p_acc = ROPE_ID, a0 = ROPE_ID, a1 = ROPE_ID, traj = ROPE_ID;
        int32_t p_acc_rw = RW_ID, a0_rw = RW_ID, a1_rw = RW_ID, traj_rw = RW_ID;
        unpack_core(sl, hbk, bk, p_acc, a0, a1, traj);
        unpack_core_rw(hbk, rw, bkrw, p_acc_rw, a0_rw, a1_rw, traj_rw);
        (void)a0_rw; (void)a1_rw; (void)traj_rw;
        era.push_rope(a0);
        era.push_rope(a1);
        era.push_rope(traj);

        constexpr uint32_t EMIT_STK_CAP = 4096u;
        constexpr uint32_t ENV_CAP      = 4096u;
        constexpr uint32_t USE_POOL_CAP = 8192u;
        constexpr uint32_t BIND_STK_CAP = 4096u;
        DwEmitFrame* estk      = reinterpret_cast<DwEmitFrame*>(dw_scratch->r64_stk);
        uint32_t*    env_head  = reinterpret_cast<uint32_t*>(dw_scratch->lrun_stk);
        DwUseNode*   use_pool  = reinterpret_cast<DwUseNode*>(dw_scratch->sh_stk);
        DwBindUse*   flat_uses = reinterpret_cast<DwBindUse*>(dw_scratch->ver_stk);
        DwBindFrame* bstk      = reinterpret_cast<DwBindFrame*>(dw_scratch->win_stk);

        uint32_t esp = 0u;
        uint32_t env_depth = 0u;
        uint32_t use_top = 0u;
        estk[esp++] = DwEmitFrame{0u /*Enter, allow_box=0*/, root_tid, other, p_acc, p_acc_rw};

        while (esp > 0u) {
            DwEmitFrame fr = estk[--esp];
            if ((fr.kind_allow & 1u) == 0u) {
                uint32_t tid = fr.tid_or_nid;
                bool allow_box = ((fr.kind_allow & 2u) != 0u);
                GpuTermNode nd = term_nodes[tid];
                uint32_t kind = nd.kind_box & 3u;
                if (kind == 0u) {
                    // Var(nd.a)
                    uint32_t idx = nd.a;
                    if (idx >= env_depth || use_top >= USE_POOL_CAP) {
                        ctrl->error_code = 0xDEAD0003u;
                        return;
                    }
                    uint32_t slot = env_depth - 1u - idx;
                    uint32_t un = use_top++;
                    use_pool[un] = DwUseNode{fr.sink_or_d, env_depth, env_head[slot]};
                    env_head[slot] = un;
                } else if (kind == 1u) {
                    // Lam(nd.a)
                    if (allow_box && ((nd.kind_box & 4u) != 0u)) {
                        uint32_t cbid = alloc_core_rw(arena, TAG_CLOSED_BOX, fr.p_acc, ROPE_ID, ROPE_ID, 0u, tid,
                                                      fr.p_acc_rw, RW_ID, RW_ID, RW_ID);
                        link(ep_port(cbid, 0u), fr.sink_or_d);
                    } else {
                        if (env_depth >= ENV_CAP || esp + 2u >= EMIT_STK_CAP) {
                            ctrl->error_code = 0xDEAD0003u;
                            return;
                        }
                        uint32_t d = env_depth++;
                        env_head[d] = 0xFFFFFFFFu;
                        uint32_t nid = alloc_core_rw(arena, TAG_LAM, fr.p_acc, ROPE_ID, ROPE_ID, 0u, 0u,
                                                     fr.p_acc_rw, RW_ID, RW_ID, RW_ID);
                        link(ep_port(nid, 0u), fr.sink_or_d);
                        estk[esp++] = DwEmitFrame{1u, nid, d, ROPE_ID, RW_ID};
                        estk[esp++] = DwEmitFrame{2u, nd.a, ep_port(nid, 2u), ROPE_ID, RW_ID};
                    }
                } else {
                    // App(nd.a, nd.b) -> AllLapp (`TAG_LAPP`)
                    if (esp + 2u >= EMIT_STK_CAP) {
                        ctrl->error_code = 0xDEAD0003u;
                        return;
                    }
                    uint32_t nid = alloc_core_rw(arena, TAG_LAPP, fr.p_acc, ROPE_ID, ROPE_ID, 0u, 0u,
                                                 fr.p_acc_rw, RW_ID, RW_ID, RW_ID);
                    link(ep_port(nid, 0u), fr.sink_or_d);
                    estk[esp++] = DwEmitFrame{2u, nd.b, ep_port(nid, 1u), ROPE_ID, RW_ID};
                    estk[esp++] = DwEmitFrame{2u, nd.a, ep_port(nid, 2u), ROPE_ID, RW_ID};
                }
            } else {
                // ExitLam(nid, d)
                uint32_t nid = fr.tid_or_nid;
                uint32_t d   = fr.sink_or_d;
                env_depth = d;
                uint32_t n_uses = 0u;
                for (uint32_t cur = env_head[d]; cur != 0xFFFFFFFFu; cur = use_pool[cur].next) {
                    if (n_uses >= USE_POOL_CAP) {
                        ctrl->error_code = 0xDEAD0003u;
                        return;
                    }
                    flat_uses[n_uses++] = DwBindUse{use_pool[cur].u_port, use_pool[cur].u_depth};
                }
                for (uint32_t i = 0u; i < (n_uses >> 1); ++i) {
                    DwBindUse tmp = flat_uses[i];
                    flat_uses[i] = flat_uses[n_uses - 1u - i];
                    flat_uses[n_uses - 1u - i] = tmp;
                }
                if (n_uses == 0u) {
                    uint32_t e = alloc_core(arena, TAG_ERA_NEG, 0u, 0u, 0u, 0u, 0u);
                    link(ep_port(nid, 1u), ep_port(e, 0u));
                } else {
                    uint32_t bsp = 0u;
                    bstk[bsp++] = DwBindFrame{ep_port(nid, 1u), 0u, n_uses};
                    while (bsp > 0u) {
                        DwBindFrame bf = bstk[--bsp];
                        uint32_t cnt_u = bf.hi - bf.lo;
                        if (cnt_u == 1u) {
                            uint32_t u_port  = flat_uses[bf.lo].u_port;
                            uint32_t u_depth = flat_uses[bf.lo].u_depth;
                            int32_t shift_k = static_cast<int32_t>(u_depth - (d + 1u));
                            if (shift_k > 0) {
                                uint32_t w = l1.mk_bshift(0, shift_k, false, l1_st, era);
                                int32_t w_rw = track_rw() ? gc->dag_shift(shift_k) : RW_ID;
                                try_attach_acc_rw_dw(bf.src, w, w_rw);
                            }
                            link(bf.src, u_port);
                        } else {
                            if (bsp + 2u >= BIND_STK_CAP) {
                                ctrl->error_code = 0xDEAD0003u;
                                return;
                            }
                            uint32_t mid = bf.lo + (cnt_u >> 1);
                            uint32_t oid = ctr_add_u32(&ctrl->next_orig_id, 1u);
                            if (oid == 0u) oid = ctr_add_u32(&ctrl->next_orig_id, 1u);
                            uint32_t fk = alloc_core_rw(arena, TAG_DUP_NEG, 0u, 0u, 0u, ROPE_ID, oid,
                                                        RW_ID, RW_ID, RW_ID, RW_ID);
                            l0_slots[fk].tag_flags |= L0_FLAG_DUP_SOLO;
                            link(bf.src, ep_port(fk, 0u));
                            bstk[bsp++] = DwBindFrame{ep_port(fk, 2u), mid, bf.hi};
                            bstk[bsp++] = DwBindFrame{ep_port(fk, 1u), bf.lo, mid};
                        }
                    }
                }
            }
        }
    }

    __host__ __device__ IN4IN_NOINLINE void step_pair_dw(
        WarpArena& arena, uint32_t pos_id, uint32_t neg_id,
        L1Stats& l1_st, FlatEraBuf& era, CatOp* cops, uint32_t* cvals, EvalFrame* estk
    ) const {
        uint32_t tp = l0_slots[pos_id].tag();
        uint32_t tn = l0_slots[neg_id].tag();
        if (term_nodes != nullptr && tp == TAG_CLOSED_BOX) {
            if (tn == TAG_APP || tn == TAG_FRC || tn == TAG_NFRC_NEG) {
                unbox_closed_box_dw(arena, pos_id, l1_st, era);
                if (ctrl->error_code != 0u) return;
                uint32_t lm = get_mate_dw(ep_port(neg_id, 0u));
                pos_id = ep_node(lm);
                tp = l0_slots[pos_id].tag();
            }
        }
        if (tp == TAG_LAM && tn == TAG_DUP_NEG) {
            if (try_dyn_clone_rw(arena, pos_id, neg_id, l1_st, era, cops, cvals)) return;
        }
        step_pair(arena, pos_id, neg_id, 0u, l1_st, era, cops, cvals, estk);
    }

    // Persistent O(1)-per-commit on-GPU Demand-Walk WHNF-to-NF reducer (exact 1:1 port of Rust `v0.8.9`
    // `whnf_port` + `AfterChild` + `drain_era_l0` + `ClosedBox` + `DynClone(64)` + `ctx`-guided NF descent!)
    __host__ __device__ IN4IN_NOINLINE void run_demand_walk_nf(
        WarpArena& arena,
        DwWhnfFrame* whnf_stk, uint32_t whnf_cap,
        DwNfFrame* nf_stk, uint32_t nf_cap,
        DwCtxEntry* ctx_pool, uint32_t ctx_pool_cap,
        DwBrNode* br_pool, uint32_t br_pool_cap,
        DwCtxEntry* cur_ctx, uint32_t cur_ctx_cap,
        L1Stats& l1_st, FlatEraBuf& era, CatOp* cops, uint32_t* cvals, EvalFrame* estk,
        uint64_t max_commits
    ) const {
        auto drain_era_and_io = [&]() -> bool {
            while (true) {
                while (ctrl->in_flight > 0u) {
                    IOMsg req{};
                    if (ring_try_pop_single(req_cells, req_rc, req)) {
                        bool ans = (req.op_flags == IO_OP_BETA_REQ)
                            ? l1.eval_query_beta(req.arg0_rope, l1_st, era, estk)
                            : l1.eval_query_pair_post_stab(req.arg0_rope, req.arg1_rope, l1_st, era, estk);
                        ctr_sub_u32(&ctrl->in_flight, 1u);
                        step_wait_wake(arena, req.wait_slot, ans, l1_st, era, cops, cvals);
                        if (era.len() >= 128u) l1.drain_era(era);
                    } else {
                        break;
                    }
                }
                if (ctrl->active_head == ctrl->active_tail) break;
                if (ctrl->error_code != 0u || ctrl->u_commits >= max_commits) return false;
                uint32_t avail = ctrl->active_tail - ctrl->active_head;
                if ((sb_ctrl->slot_live + 256u >= (sb_ctrl->sb_cap << SB_SHIFT)) ||
                    (ctrl->bk_live + 256u >= ctrl->bk_cap) ||
                    (l1.rope_ctrl->live + 256u >= l1.rope_ctrl->cap) ||
                    (l1.bits.ctrl->live + 256u >= l1.bits.ctrl->cap) ||
                    (l1.ze_ctrl->live + 512u >= l1.ze_ctrl->cap) ||
                    (avail + 256u >= ctrl->active_mask)) {
                    ctrl->error_code = 0xDEAD0002u;
                    return false;
                }
                ActivePair pr = active_ring[(ctrl->active_head++) & ctrl->active_mask];
                if ((pr.pos_id & 0xE0000000u) != 0u) {
                    step_era_accel(arena, pr.pos_id, pr.neg_id, l1_st, era, cops, cvals);
                } else {
                    L0Slot sa = l0_slots[pr.pos_id];
                    L0Slot sb = l0_slots[pr.neg_id];
                    if (sa.is_live() && sb.is_live() &&
                        sa.ports[0] == ep_port(pr.neg_id, 0u) && sb.ports[0] == ep_port(pr.pos_id, 0u)) {
                        step_pair(arena, pr.pos_id, pr.neg_id, 0u, l1_st, era, cops, cvals, estk);
                    }
                }
                if (era.len() >= 128u) l1.drain_era(era);
            }
            return (ctrl->error_code == 0u && ctrl->u_commits < max_commits);
        };

        uint32_t cur_len = 0u;
        uint32_t ctx_top = 0u;
        uint32_t br_top  = 0u;

        // Sprint 66F (`v13`, ported from `65F` `v0.9.0`): immediate `BitSlp` release on `cur_ctx` teardown!
        auto release_cur_ctx = [&]() {
            if (cur_len > 0u) {
                for (uint32_t i = 0u; i < cur_len; ++i) era.push_bit(cur_ctx[i].bit_id);
                cur_len = 0u;
                l1.drain_era(era);
            }
        };

        auto release_all_ctx = [&]() {
            for (uint32_t i = 0u; i < cur_len; ++i) era.push_bit(cur_ctx[i].bit_id);
            cur_len = 0u;
            for (uint32_t i = 0u; i < ctx_top; ++i) era.push_bit(ctx_pool[i].bit_id);
            ctx_top = 0u;
            l1.drain_era(era);
        };

        auto step_out_rope_dw = [&](uint32_t ep) -> uint32_t {
            if (!ep_is_port(ep)) return ROPE_ID;
            uint32_t nid = ep_node(ep);
            uint32_t s   = ep_slot(ep);
            L0Slot sl = l0_slots[nid];
            if (!tag_is_core(sl.tag()) || sl.bk_handle == 0u) return ROPE_ID;
            return l0_bk[sl.bk_handle].w[s];
        };

        auto transport_cur_ctx = [&](uint32_t w) {
            if (cur_len == 0u || w == ROPE_ID) return;
            for (uint32_t i = 0u; i < cur_len; ++i) {
                int32_t s2 = 0; uint32_t b2 = BIT_EMPTY;
                l1.eval_point_sync(w, cur_ctx[i].s, cur_ctx[i].bit_id, s2, b2, l1_st, era, estk);
                era.push_bit(cur_ctx[i].bit_id);
                cur_ctx[i].s = s2;
                cur_ctx[i].bit_id = b2;
            }
            l1.drain_era(era);
        };

        auto bit_eq_dw = [&](uint32_t a, uint32_t b) -> bool {
            int fast = l1.compare_base_pts_fast(0, a, 0, b);
            if (fast >= 0) return (fast == 1);
            if (l1.bits.trail_ones(a) != l1.bits.trail_ones(b)) return false;
            return l1.bits.transport_range_sync(a, FlatLen::zero(), b, FlatLen::zero(), l1.bits.length(a), l1_st);
        };

        uint32_t nf_sp = 0u;
        nf_stk[nf_sp++] = DwNfFrame{EP_ROOT, 0u, 0u, 0u, 0u};
        uint64_t ticks = 0ULL;
        uint64_t max_ticks = max_commits * 32ULL + 1000000ULL;

        while (nf_sp > 0u) {
            DwNfFrame nf = nf_stk[--nf_sp];
            for (uint32_t i = 0u; i < nf.ctx_len; ++i) cur_ctx[i] = ctx_pool[nf.ctx_off + i];
            cur_len = nf.ctx_len;
            ctx_top = nf.ctx_off;
            br_top  = nf.br_top;

            uint32_t cur_ep = nf.ep;
            uint32_t cur_eg = nf.eg;

            while (true) {
                if (!is_live_gen_dw(cur_ep, cur_eg)) {
                    release_cur_ctx();
                    break;
                }

                // Phase 1: Reduce `cur_ep` to exact WHNF using persistent `whnf_stk` (O(1) per commit!)
                uint32_t wsp = 0u;
                whnf_stk[wsp++] = DwWhnfFrame{0u, cur_ep, cur_eg, 0u, 0u};
                while (wsp > 0u) {
                    ++ticks;
                    if (ticks > max_ticks) {
                        release_all_ctx();
                        ctrl->error_code = 0xDEAD0001u;
                        ctrl->halted = 0u;
                        return;
                    }
                    if (ctrl->in_flight != 0u || ctrl->active_head != ctrl->active_tail) {
                        if (!drain_era_and_io()) {
                            release_all_ctx();
                            ctrl->halted = 0u;
                            return;
                        }
                    } else if (ctrl->error_code != 0u || ctrl->u_commits >= max_commits) {
                        release_all_ctx();
                        ctrl->halted = 0u;
                        return;
                    }
                    if ((ticks & 63ULL) == 0ULL) {
                        if ((sb_ctrl->slot_live + 256u >= (sb_ctrl->sb_cap << SB_SHIFT)) ||
                            (ctrl->bk_live + 256u >= ctrl->bk_cap) ||
                            (l1.rope_ctrl->live + 256u >= l1.rope_ctrl->cap) ||
                            (l1.bits.ctrl->live + 256u >= l1.bits.ctrl->cap) ||
                            (l1.ze_ctrl->live + 512u >= l1.ze_ctrl->cap)) {
                            release_all_ctx();
                            ctrl->error_code = 0xDEAD0002u;
                            ctrl->halted = 0u;
                            return;
                        }
                    }
                    if (wsp + 4u >= whnf_cap || nf_sp + 4u >= nf_cap) {
                        release_all_ctx();
                        ctrl->error_code = 0xDEAD0004u;
                        ctrl->halted = 0u;
                        return;
                    }
                    DwWhnfFrame fr = whnf_stk[--wsp];
                    if (fr.kind == 0u) {
                        uint32_t ep = fr.ep, eg = fr.eg;
                        if (!is_live_gen_dw(ep, eg)) continue;
                        uint32_t target = get_mate_dw(ep);
                        if (!ep_is_port(target)) continue;
                        uint32_t nid = ep_node(target);
                        uint32_t slot = ep_slot(target);
                        L0Slot cell = l0_slots[nid];
                        uint32_t ngen = cell.meta;
                        uint32_t tag = cell.tag();
                        if (tag_is_mgr(tag)) {
                            bool is_pos_mgr = cell.is_pos();
                            if (slot == 0u) {
                                if (ep_is_port(ep) && ep_slot(ep) == 0u) {
                                    uint32_t ep_nid = ep_node(ep);
                                    uint32_t p = is_pos_mgr ? nid : ep_nid;
                                    uint32_t n = is_pos_mgr ? ep_nid : nid;
                                    step_pair(arena, p, n, 0u, l1_st, era, cops, cvals, estk);
                                } else if (wsp < whnf_cap) {
                                    whnf_stk[wsp++] = DwWhnfFrame{0u, ep_port(nid, 1u), ngen, 0u, 0u};
                                }
                            } else {
                                uint32_t p_ep = ep_port(nid, 0u);
                                uint32_t mm = get_mate_dw(p_ep);
                                if (ep_is_port(mm)) {
                                    uint32_t mid = ep_node(mm);
                                    uint32_t ms = ep_slot(mm);
                                    if (ms == 0u) {
                                        uint32_t p = is_pos_mgr ? nid : mid;
                                        uint32_t n = is_pos_mgr ? mid : nid;
                                        step_pair(arena, p, n, 0u, l1_st, era, cops, cvals, estk);
                                        if (wsp < whnf_cap) whnf_stk[wsp++] = DwWhnfFrame{0u, ep, eg, 0u, 0u};
                                    } else if (is_reducible_aux_dw(mid, ms) && wsp + 2u <= whnf_cap) {
                                        whnf_stk[wsp++] = DwWhnfFrame{1u, ep, eg, nid, ngen};
                                        whnf_stk[wsp++] = DwWhnfFrame{0u, p_ep, ngen, 0u, 0u};
                                    }
                                }
                            }
                        } else if (tag == TAG_LAPP && slot == 0u) {
                            force_lapp_in_place(nid);
                            if (wsp < whnf_cap) whnf_stk[wsp++] = DwWhnfFrame{0u, ep, eg, 0u, 0u};
                        } else if ((tag == TAG_APP && slot == 2u) || (tag == TAG_DUP_NEG && (slot == 1u || slot == 2u))) {
                            uint32_t p_ep = ep_port(nid, 0u);
                            uint32_t fm = get_mate_dw(p_ep);
                            if (ep_is_port(fm)) {
                                uint32_t fid = ep_node(fm);
                                uint32_t fs = ep_slot(fm);
                                if (fs == 0u) {
                                    if (l0_slots[fid].tag() == TAG_LAPP) {
                                        force_lapp_in_place(fid);
                                        if (wsp + 2u <= whnf_cap) {
                                            whnf_stk[wsp++] = DwWhnfFrame{1u, ep, eg, nid, ngen};
                                            whnf_stk[wsp++] = DwWhnfFrame{0u, p_ep, ngen, 0u, 0u};
                                        }
                                    } else {
                                        step_pair_dw(arena, fid, nid, l1_st, era, cops, cvals, estk);
                                        if (wsp < whnf_cap) whnf_stk[wsp++] = DwWhnfFrame{0u, ep, eg, 0u, 0u};
                                    }
                                } else if (is_reducible_aux_dw(fid, fs) && wsp + 2u <= whnf_cap) {
                                    whnf_stk[wsp++] = DwWhnfFrame{1u, ep, eg, nid, ngen};
                                    whnf_stk[wsp++] = DwWhnfFrame{0u, p_ep, ngen, 0u, 0u};
                                }
                            }
                        } else if ((tag == TAG_DUP_POS || tag == TAG_ERA_POS) && slot == 0u) {
                            if (ep_is_port(ep) && ep_slot(ep) == 0u) {
                                step_pair(arena, nid, ep_node(ep), 0u, l1_st, era, cops, cvals, estk);
                            }
                        }
                    } else {
                        // AfterChild(ep, eg, child_id, child_gen)
                        uint32_t ep = fr.ep, eg = fr.eg, child_id = fr.cid, child_gen = fr.cgen;
                        if (!is_live_gen_dw(ep, eg)) continue;
                        L0Slot cslot = l0_slots[child_id];
                        if (!cslot.is_live() || cslot.meta != child_gen) {
                            if (wsp < whnf_cap) whnf_stk[wsp++] = DwWhnfFrame{0u, ep, eg, 0u, 0u};
                            continue;
                        }
                        uint32_t c_ep = ep_port(child_id, 0u);
                        uint32_t cm = get_mate_dw(c_ep);
                        if (ep_is_port(cm) && ep_slot(cm) == 0u) {
                            uint32_t mid = ep_node(cm);
                            bool child_is_mgr = tag_is_mgr(cslot.tag());
                            bool is_lapp = (l0_slots[mid].tag() == TAG_LAPP);
                            if (is_lapp && !child_is_mgr) {
                                force_lapp_in_place(mid);
                                if (wsp + 2u <= whnf_cap) {
                                    whnf_stk[wsp++] = DwWhnfFrame{1u, ep, eg, child_id, child_gen};
                                    whnf_stk[wsp++] = DwWhnfFrame{0u, c_ep, child_gen, 0u, 0u};
                                }
                            } else {
                                bool child_is_pos = cslot.is_pos();
                                uint32_t p = child_is_pos ? child_id : mid;
                                uint32_t n = child_is_pos ? mid : child_id;
                                step_pair_dw(arena, p, n, l1_st, era, cops, cvals, estk);
                                if (wsp < whnf_cap) whnf_stk[wsp++] = DwWhnfFrame{0u, ep, eg, 0u, 0u};
                            }
                        }
                    }
                    if (era.len() >= 128u) l1.drain_era(era);
                }
                if (!drain_era_and_io()) {
                    release_all_ctx();
                    ctrl->halted = 0u;
                    return;
                }

                // Phase 2: Peek past passive Mgr chain BEFORE transporting `cur_ctx` to catch ClosedBox / LApp!
                uint32_t peek = get_mate_dw(cur_ep);
                while (ep_is_port(peek)) {
                    uint32_t mid = ep_node(peek);
                    uint32_t ms  = ep_slot(peek);
                    if (tag_is_mgr(l0_slots[mid].tag())) {
                        peek = get_mate_dw(ep_port(mid, (ms == 0u) ? 1u : 0u));
                    } else {
                        break;
                    }
                }
                if (ep_is_port(peek) && ep_slot(peek) == 0u) {
                    uint32_t ptag = l0_slots[ep_node(peek)].tag();
                    if (ptag == TAG_CLOSED_BOX) {
                        unbox_closed_box_dw(arena, ep_node(peek), l1_st, era);
                        if (ctrl->error_code != 0u) {
                            release_all_ctx();
                            ctrl->halted = 0u;
                            return;
                        }
                        continue;
                    }
                    if (ptag == TAG_LAPP) {
                        force_lapp_in_place(ep_node(peek));
                        continue;
                    }
                }

                // Exact `ctx`-guided NF descent (1:1 port of Rust `v0.8.9` `layer0.rs:7508-7661`)
                if (cur_len > 0u) {
                    uint32_t w_out = step_out_rope_dw(cur_ep);
                    transport_cur_ctx(w_out);
                }

                uint32_t nxt = get_mate_dw(cur_ep);
                while (ep_is_port(nxt)) {
                    uint32_t nid  = ep_node(nxt);
                    uint32_t s_in = ep_slot(nxt);
                    L0Slot sl = l0_slots[nid];
                    if (tag_is_mgr(sl.tag())) {
                        if (cur_len > 0u) {
                            uint32_t fwd = l1.retain_rope(sl.aux);
                            uint32_t bwd = l1.retain_rope(sl.aux2);
                            uint32_t wm = ROPE_ID;
                            if (s_in == 1u) {
                                wm = l1.mk_cat_move(bwd, fwd, l1_st, era, cops, cvals);
                            } else {
                                uint32_t rf = l1.mk_rev_move(fwd, l1_st, era);
                                uint32_t rb = l1.mk_rev_move(bwd, l1_st, era);
                                wm = l1.mk_cat_move(rf, rb, l1_st, era, cops, cvals);
                            }
                            transport_cur_ctx(wm);
                            era.push_rope(wm);
                            if (era.len() >= 128u) l1.drain_era(era);
                        }
                        nxt = get_mate_dw(ep_port(nid, (s_in == 1u) ? 0u : 1u));
                    } else {
                        break;
                    }
                }
                if (!ep_is_port(nxt)) {
                    release_cur_ctx();
                    break;
                }
                if (cur_len > 0u) {
                    uint32_t w_out_in = step_out_rope_dw(nxt);
                    if (w_out_in != ROPE_ID) {
                        uint32_t w_in = l1.mk_rev_move(l1.retain_rope(w_out_in), l1_st, era);
                        transport_cur_ctx(w_in);
                        era.push_rope(w_in);
                        if (era.len() >= 128u) l1.drain_era(era);
                    }
                }

                uint32_t wnid  = ep_node(nxt);
                uint32_t wslot = ep_slot(nxt);
                L0Slot wsl     = l0_slots[wnid];
                uint32_t wtag  = wsl.tag();
                uint32_t wng   = wsl.meta;

                if (wtag == TAG_NFRC_POS || wtag == TAG_NFRC_NEG || wtag == TAG_FRC) {
                    cur_ep = ep_port(wnid, (wslot == 0u) ? 1u : 0u);
                    cur_eg = wng;
                } else if (wtag == TAG_LAM && wslot == 0u) {
                    for (uint32_t i = 0u; i < cur_len; ++i) cur_ctx[i].s += 1;
                    cur_ep = ep_port(wnid, 2u);
                    cur_eg = wng;
                } else if (wtag == TAG_LAM && wslot == 1u) {
                    release_cur_ctx();
                    break;
                } else if (wtag == TAG_APP && wslot == 2u) {
                    if (nf_sp >= nf_cap || ctx_top + cur_len > ctx_pool_cap) {
                        release_all_ctx();
                        ctrl->error_code = 0xDEAD0004u;
                        ctrl->halted = 0u;
                        return;
                    }
                    uint32_t off = ctx_top;
                    for (uint32_t i = 0u; i < cur_len; ++i) {
                        ctx_pool[ctx_top++] = DwCtxEntry{
                            cur_ctx[i].s, l1.bits.retain(cur_ctx[i].bit_id), cur_ctx[i].br_head, 0u
                        };
                    }
                    nf_stk[nf_sp++] = DwNfFrame{ep_port(wnid, 1u), wng, off, cur_len, br_top};
                    cur_ep = ep_port(wnid, 0u);
                    cur_eg = wng;
                } else if (tag_is_dup(wtag) && (wslot == 1u || wslot == 2u)) {
                    uint32_t traj = (wsl.bk_handle != 0u) ? l0_bk[wsl.bk_handle].w[3] : wsl.aux;
                    int32_t ks = 0; uint32_t kb = BIT_EMPTY;
                    l1.eval_point_sync(traj, 0, BIT_EMPTY, ks, kb, l1_st, era, estk);
                    if (br_top + 1u >= br_pool_cap) {
                        era.push_bit(kb);
                        release_all_ctx();
                        ctrl->error_code = 0xDEAD0004u;
                        ctrl->halted = 0u;
                        return;
                    }
                    uint32_t found = cur_len;
                    for (uint32_t i = 0u; i < cur_len; ++i) {
                        if (cur_ctx[i].s == ks && bit_eq_dw(cur_ctx[i].bit_id, kb)) {
                            found = i;
                            break;
                        }
                    }
                    if (found < cur_len) {
                        era.push_bit(kb);
                        l1.drain_era(era);
                        uint32_t bn = ++br_top;
                        br_pool[bn] = DwBrNode{cur_ctx[found].br_head, wslot};
                        cur_ctx[found].br_head = bn;
                    } else {
                        if (cur_len >= cur_ctx_cap) {
                            era.push_bit(kb);
                            release_all_ctx();
                            ctrl->error_code = 0xDEAD0004u;
                            ctrl->halted = 0u;
                            return;
                        }
                        uint32_t bn = ++br_top;
                        br_pool[bn] = DwBrNode{0u, wslot};
                        cur_ctx[cur_len++] = DwCtxEntry{ks, kb, bn, 0u};
                    }
                    cur_ep = ep_port(wnid, 0u);
                    cur_eg = wng;
                } else if (tag_is_dup(wtag) && wslot == 0u) {
                    // Sprint 66F (`v13`, ported from `65F` `v0.9.0`): empty-`cur_ctx` skip + immediate `BitSlp` release!
                    if (cur_len == 0u) {
                        break;
                    }
                    uint32_t traj = (wsl.bk_handle != 0u) ? l0_bk[wsl.bk_handle].w[3] : wsl.aux;
                    int32_t ks = 0; uint32_t kb = BIT_EMPTY;
                    l1.eval_point_sync(traj, 0, BIT_EMPTY, ks, kb, l1_st, era, estk);
                    uint32_t found = cur_len;
                    for (uint32_t i = 0u; i < cur_len; ++i) {
                        if (cur_ctx[i].s == ks && bit_eq_dw(cur_ctx[i].bit_id, kb)) {
                            found = i;
                            break;
                        }
                    }
                    era.push_bit(kb);
                    if (found < cur_len && cur_ctx[found].br_head != 0u) {
                        uint32_t bn = cur_ctx[found].br_head;
                        uint32_t br = br_pool[bn].branch;
                        cur_ctx[found].br_head = br_pool[bn].prev;
                        if (cur_ctx[found].br_head == 0u) {
                            era.push_bit(cur_ctx[found].bit_id);
                            cur_ctx[found] = cur_ctx[--cur_len];
                        }
                        l1.drain_era(era);
                        cur_ep = ep_port(wnid, br);
                        cur_eg = wng;
                    } else {
                        release_cur_ctx();
                        l1.drain_era(era);
                        break;
                    }
                } else {
                    release_cur_ctx();
                    break;
                }
                if (era.len() >= 128u) l1.drain_era(era);
            }
        }
        release_all_ctx();
        if (drain_era_and_io() && ctrl->error_code == 0u && ctrl->in_flight == 0u) {
            ctrl->halted = 1u;
        }
    }
};

using L0NetView = L0NetViewT<false>;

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

    // Sprint 64F (`v12`): ALL hot control blocks, per-lane `L1Stats[32]`, and `FlatEraBuf[32]`
    // live in 20-cycle SM 8.9 `__shared__` SRAM (~30.2 KiB <= 48 KiB) -> ZERO L2 ctrl traffic & ZERO kernel spills!
    struct OrigCtrlPtrs {
        L0NetCtrl*          ctrl;
        SuperblockPoolCtrl* sb_ctrl;
        SimpleSlabCtrl*     rope_ctrl;
        L1ModeCtrl*         mode_ctrl;
        SimpleSlabCtrl*     bp_ctrl;
        SimpleSlabCtrl*     ze_ctrl;
        BitCtrl*            bit_ctrl;
        BigLimbCtrl*        big_ctrl;
        JumpBlockCtrl*      jump_ctrl;
        GpuRingCtrl*        req_rc;
        GpuRingCtrl*        ack_rc;
        RtDagCtrl*          gc_ctrl;
        uint32_t            use_shared_gc;
    };

    __shared__ OrigCtrlPtrs       s_orig;
    __shared__ L0NetCtrl          s_l0_ctrl;
    __shared__ SuperblockPoolCtrl s_sb_ctrl;
    __shared__ SimpleSlabCtrl     s_rope_ctrl;
    __shared__ L1ModeCtrl         s_mode_ctrl;
    __shared__ SimpleSlabCtrl     s_bp_ctrl;
    __shared__ SimpleSlabCtrl     s_ze_ctrl;
    __shared__ BitCtrl            s_bit_ctrl;
    __shared__ BigLimbCtrl        s_big_ctrl;
    __shared__ JumpBlockCtrl      s_jump_ctrl;
    __shared__ GpuRingCtrl        s_req_rc;
    __shared__ GpuRingCtrl        s_ack_rc;
    __shared__ WarpArena          s_warp_arena;
    __shared__ ActivePair         s_pairs[32];
    __shared__ uint8_t            s_rkeys[32];
    __shared__ uint32_t           s_count;
    __shared__ uint32_t           s_stop;
    __shared__ uint64_t           s_tel[6];
    __shared__ RtDagView          s_gc_view;
    __shared__ RtDagCtrl          s_gc_ctrl;
    __shared__ RtFastStacks       s_rt_fast;
    __shared__ L1Stats            s_l1_st[32];
    __shared__ FlatEraBuf         s_era[32];

    s_l1_st[lane] = L1Stats{};
    s_era[lane]   = FlatEraBuf{sc.era_ring, ERA_RING_MASK, 0u, 0u};

    uint64_t t_cyc0 = 0ULL;
    if (lane == 0u) {
        s_orig.ctrl          = net.ctrl;
        s_orig.sb_ctrl       = net.sb_ctrl;
        s_orig.rope_ctrl     = net.l1.rope_ctrl;
        s_orig.mode_ctrl     = net.l1.mode_ctrl;
        s_orig.bp_ctrl       = net.l1.bp_ctrl;
        s_orig.ze_ctrl       = net.l1.ze_ctrl;
        s_orig.bit_ctrl      = net.l1.bits.ctrl;
        s_orig.big_ctrl      = net.l1.bits.big_ctrl;
        s_orig.jump_ctrl     = net.l1.bits.jump_ctrl;
        s_orig.req_rc        = net.req_rc;
        s_orig.ack_rc        = net.ack_rc;
        s_orig.gc_ctrl       = nullptr;
        s_orig.use_shared_gc = 0u;

        s_l0_ctrl   = *net.ctrl;
        s_sb_ctrl   = *net.sb_ctrl;
        s_rope_ctrl = *net.l1.rope_ctrl;
        if (net.l1.mode_ctrl != nullptr) s_mode_ctrl = *net.l1.mode_ctrl;
        s_bp_ctrl   = *net.l1.bp_ctrl;
        s_ze_ctrl   = *net.l1.ze_ctrl;
        s_bit_ctrl  = *net.l1.bits.ctrl;
        s_big_ctrl  = *net.l1.bits.big_ctrl;
        if (net.l1.bits.jump_ctrl != nullptr) s_jump_ctrl = *net.l1.bits.jump_ctrl;
        s_req_rc    = *net.req_rc;
        s_ack_rc    = *net.ack_rc;

        s_warp_arena = WarpArena::empty();
        s_count = 0u;
        s_stop = 0u;
        for (int i = 0; i < 6; ++i) s_tel[i] = 0ULL;
        if ((s_l0_ctrl.v04_flags & V05_FLAG_RANK_GRAMCUT) != 0u && net.gc != nullptr && net.gc->ctrl != nullptr) {
            s_gc_view = *net.gc;
            s_orig.gc_ctrl = s_gc_view.ctrl;
            s_gc_ctrl = *s_orig.gc_ctrl;
            s_gc_view.ctrl = &s_gc_ctrl;
            s_gc_view.fast = &s_rt_fast;
            s_gc_view.seed_dag_intern_prefix();
            s_orig.use_shared_gc = 1u;
        }
        t_cyc0 = static_cast<uint64_t>(clock64());
    }
    __syncwarp();
    net.ctrl           = &s_l0_ctrl;
    net.sb_ctrl        = &s_sb_ctrl;
    net.l1.rope_ctrl   = &s_rope_ctrl;
    if (net.l1.mode_ctrl != nullptr) net.l1.mode_ctrl = &s_mode_ctrl;
    net.l1.bp_ctrl     = &s_bp_ctrl;
    net.l1.ze_ctrl     = &s_ze_ctrl;
    net.l1.bits.ctrl   = &s_bit_ctrl;
    net.l1.bits.big_ctrl = &s_big_ctrl;
    if (net.l1.bits.jump_ctrl != nullptr) net.l1.bits.jump_ctrl = &s_jump_ctrl;
    net.req_rc         = &s_req_rc;
    net.ack_rc         = &s_ack_rc;
    net.gc             = (s_orig.use_shared_gc != 0u) ? &s_gc_view : nullptr;

    L1Stats&    l1_st = s_l1_st[lane];
    FlatEraBuf& era   = s_era[lane];

    uint64_t outer_iters = 0ULL;
    uint64_t outer_cap = max_commits * 16ULL + 200000ULL;

    while (true) {
        // 1. Check termination & pop up to 32 active pairs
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
                // Lightweight rule-bucketing sort when n >= 4 (skip insertion sort if already ordered!)
                if (n >= 4u) {
                    bool unsorted = false;
                    uint8_t prev_rk = 0u;
                    for (uint32_t i = 0u; i < n; ++i) {
                        uint8_t rk = static_cast<uint8_t>((net.l0_slots[s_pairs[i].pos_id].tag() << 4) | net.l0_slots[s_pairs[i].neg_id].tag());
                        s_rkeys[i] = rk;
                        if (i > 0u && rk < prev_rk) unsorted = true;
                        prev_rk = rk;
                    }
                    if (unsorted) {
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
                }
                s_count = n;
            }
        }
        __syncwarp();
        if (s_stop != 0u) break;

        // 2. Phase A: Warp-32 Register-Only `__shfl_sync` 1-Hop Disjointness Filter + Uniform `!src_alive` Skip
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
                bool src_alive = __shfl_sync(0xFFFFFFFFu, keep, src);
                if (!src_alive) continue;
                uint32_t s0 = __shfl_sync(0xFFFFFFFFu, fp[0], src);
                uint32_t s1 = __shfl_sync(0xFFFFFFFFu, fp[1], src);
                uint32_t s2 = __shfl_sync(0xFFFFFFFFu, fp[2], src);
                uint32_t s3 = __shfl_sync(0xFFFFFFFFu, fp[3], src);
                uint32_t s4 = __shfl_sync(0xFFFFFFFFu, fp[4], src);
                uint32_t s5 = __shfl_sync(0xFFFFFFFFu, fp[5], src);
                if (static_cast<int>(lane) > src && keep) {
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
        if (multi || s_l0_ctrl.in_flight > 0u || (s_l0_ctrl.active_tail - s_l0_ctrl.active_head) > 1u) {
            gc_fence_cta();
        }
        __syncwarp();

        // 4. Phase C: Full-Device Parallel Stackless Layer-1 Oracle Phase (`req_ring` -> `ack_ring`)
        // All 32 lanes pop pending `IOMsg`s from Vyukov `req_ring` and evaluate in parallel on-GPU!
        uint32_t c_iters = 0u;
        while (s_l0_ctrl.in_flight > 0u && c_iters < 4096u) {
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
                if (ans) cta_atomic_add_u32(&net.ack_rc->ack_true, 1u);
                else     cta_atomic_add_u32(&net.ack_rc->ack_false, 1u);
            }
            gc_fence_cta();
            __syncwarp();

            // 5. Phase D: Drain `ack_ring` and wake WaitBeta / WaitPair slots cleanly
            bool woke_any = false;
            if (lane == 0u) {
                IOMsg ack{};
                while (net.ring_try_pop_single(net.ack_cells, net.ack_rc, ack)) {
                    woke_any = true;
                    cta_atomic_sub_u32(&net.ctrl->in_flight, 1u);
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
        s_l0_ctrl.wavefronts           += s_tel[0];
        s_l0_ctrl.total_lanes_fired    += s_tel[1];
        s_l0_ctrl.total_unique_rules   += s_tel[2];
        s_l0_ctrl.uniform_warps        += s_tel[3];
        s_l0_ctrl.l0_slots_accessed    += s_tel[4];
        s_l0_ctrl.l0_unique_128b_lines += s_tel[5];
        sb_retire_arena_cta(s_warp_arena, net.sb_meta, net.sb_ctrl);
        s_l0_ctrl.gpu_cycles = static_cast<uint64_t>(clock64()) - t_cyc0;

        *s_orig.ctrl      = s_l0_ctrl;
        *s_orig.sb_ctrl   = s_sb_ctrl;
        *s_orig.rope_ctrl = s_rope_ctrl;
        if (s_orig.mode_ctrl != nullptr) *s_orig.mode_ctrl = s_mode_ctrl;
        *s_orig.bp_ctrl   = s_bp_ctrl;
        *s_orig.ze_ctrl   = s_ze_ctrl;
        *s_orig.bit_ctrl  = s_bit_ctrl;
        *s_orig.big_ctrl  = s_big_ctrl;
        if (s_orig.jump_ctrl != nullptr) *s_orig.jump_ctrl = s_jump_ctrl;
        *s_orig.req_rc    = s_req_rc;
        *s_orig.ack_rc    = s_ack_rc;
        if (s_orig.use_shared_gc != 0u && s_orig.gc_ctrl != nullptr) {
            *s_orig.gc_ctrl = s_gc_ctrl;
        }
    }
    out_l1_stats[lane] = l1_st;
}

// =============================================================================
// Kernel 1E: Multi-SM Batched On-GPU Demand-Walk WHNF-to-NF Kernel (`uni_tower2`)
// Runs `gridDim.x` independent `uni_tower2` nets concurrently across separate
// RTX 4080 SMs (1 CTA / 32-lane warp per net, 100% CTA-scope isolated, LOCAL: 0),
// keeping `k_in4in_full_device_reduce` 100% pure Warp-32 with minimal spills!
// =============================================================================
// Compact 8 MiB Demand-Walk extra-stacks buffer (replaces 5 x ~7.6 MiB idle L1WorkerScratch -> -30 MiB/slot!)
static constexpr size_t DW_EXTRA_BUF_BYTES = 8ULL * 1024ULL * 1024ULL;

__global__ void k_in4in_demand_walk_reduce(
    const L0NetView* __restrict__ views,
    L1WorkerScratch* const* __restrict__ scratches_arr,
    L1Stats* const* __restrict__ out_l1_stats_arr,
    const GpuTermNode* const* __restrict__ term_nodes_arr,
    uint8_t* const* __restrict__ dw_extra_arr,
    uint64_t max_commits
) {
    uint32_t lane = threadIdx.x & 31u;
    uint32_t bid  = blockIdx.x;
    L1Stats* out_l1_stats = out_l1_stats_arr[bid];
    if (lane != 0u) {
        out_l1_stats[lane] = L1Stats{};
        return;
    }

    const L0NetView& v0 = views[bid];
    L0NetViewT<true> net = v0.template to_mode<true>(nullptr);
    L1WorkerScratch* scratches = scratches_arr[bid];
    uint8_t* dw_extra = (dw_extra_arr != nullptr) ? dw_extra_arr[bid] : nullptr;
    net.term_nodes = (term_nodes_arr != nullptr) ? term_nodes_arr[bid] : nullptr;
    net.dw_scratch = (dw_extra != nullptr) ? &scratches[1] : &scratches[2];

    L1WorkerScratch& sc = scratches[0];
    net.l1.bits.r64_stk  = sc.r64_stk;
    net.l1.bits.lrun_stk = sc.lrun_stk;
    net.l1.bits.sh_stk   = sc.sh_stk;
    net.l1.bits.ver_stk  = sc.ver_stk;
    net.l1.bits.win_stk  = sc.win_stk;
    net.l1.bits.sib_stk  = sc.sib_stk;
    sc.lcp.in_use        = 0u;
    net.l1.lcp_scratch   = &sc.lcp;

    struct OrigCtrlPtrs {
        L0NetCtrl*          ctrl;
        SuperblockPoolCtrl* sb_ctrl;
        SimpleSlabCtrl*     rope_ctrl;
        L1ModeCtrl*         mode_ctrl;
        SimpleSlabCtrl*     bp_ctrl;
        SimpleSlabCtrl*     ze_ctrl;
        BitCtrl*            bit_ctrl;
        BigLimbCtrl*        big_ctrl;
        JumpBlockCtrl*      jump_ctrl;
        GpuRingCtrl*        req_rc;
        GpuRingCtrl*        ack_rc;
        RtDagCtrl*          gc_ctrl;
        uint32_t            use_shared_gc;
    };

    __shared__ OrigCtrlPtrs       s_orig;
    __shared__ L0NetCtrl          s_l0_ctrl;
    __shared__ SuperblockPoolCtrl s_sb_ctrl;
    __shared__ SimpleSlabCtrl     s_rope_ctrl;
    __shared__ L1ModeCtrl         s_mode_ctrl;
    __shared__ SimpleSlabCtrl     s_bp_ctrl;
    __shared__ SimpleSlabCtrl     s_ze_ctrl;
    __shared__ BitCtrl            s_bit_ctrl;
    __shared__ BigLimbCtrl        s_big_ctrl;
    __shared__ JumpBlockCtrl      s_jump_ctrl;
    __shared__ GpuRingCtrl        s_req_rc;
    __shared__ GpuRingCtrl        s_ack_rc;
    __shared__ WarpArena          s_warp_arena;
    __shared__ RtDagViewT<true>   s_gc_view;
    __shared__ RtDagCtrl          s_gc_ctrl;
    __shared__ RtFastStacks       s_rt_fast;
    __shared__ L1Stats            s_l1_st;
    __shared__ FlatEraBuf         s_era;

    s_l1_st = L1Stats{};
    s_era   = FlatEraBuf{sc.era_ring, ERA_RING_MASK, 0u, 0u};
    s_orig.ctrl          = net.ctrl;
    s_orig.sb_ctrl       = net.sb_ctrl;
    s_orig.rope_ctrl     = net.l1.rope_ctrl;
    s_orig.mode_ctrl     = net.l1.mode_ctrl;
    s_orig.bp_ctrl       = net.l1.bp_ctrl;
    s_orig.ze_ctrl       = net.l1.ze_ctrl;
    s_orig.bit_ctrl      = net.l1.bits.ctrl;
    s_orig.big_ctrl      = net.l1.bits.big_ctrl;
    s_orig.jump_ctrl     = net.l1.bits.jump_ctrl;
    s_orig.req_rc        = net.req_rc;
    s_orig.ack_rc        = net.ack_rc;
    s_orig.gc_ctrl       = (v0.gc != nullptr) ? v0.gc->ctrl : nullptr;
    s_orig.use_shared_gc = 0u;
    s_l0_ctrl   = *net.ctrl;
    s_sb_ctrl   = *net.sb_ctrl;
    s_rope_ctrl = *net.l1.rope_ctrl;
    if (net.l1.mode_ctrl != nullptr) s_mode_ctrl = *net.l1.mode_ctrl;
    s_bp_ctrl   = *net.l1.bp_ctrl;
    s_ze_ctrl   = *net.l1.ze_ctrl;
    s_bit_ctrl  = *net.l1.bits.ctrl;
    s_big_ctrl  = *net.l1.bits.big_ctrl;
    if (net.l1.bits.jump_ctrl != nullptr) s_jump_ctrl = *net.l1.bits.jump_ctrl;
    s_req_rc    = *net.req_rc;
    s_ack_rc    = *net.ack_rc;
    s_warp_arena = WarpArena::empty();
    if (v0.gc != nullptr && (s_l0_ctrl.v04_flags & V05_FLAG_RANK_GRAMCUT) != 0u) {
        s_gc_view = v0.gc->template to_mode<true>();
        s_gc_ctrl = *s_gc_view.ctrl;
        s_gc_view.ctrl = &s_gc_ctrl;
        s_gc_view.fast = &s_rt_fast;
        s_gc_view.seed_dag_intern_prefix();
        s_orig.use_shared_gc = 1u;
    }
    uint64_t t_cyc0 = static_cast<uint64_t>(clock64());

    net.ctrl             = &s_l0_ctrl;
    net.sb_ctrl          = &s_sb_ctrl;
    net.l1.rope_ctrl     = &s_rope_ctrl;
    if (net.l1.mode_ctrl != nullptr) net.l1.mode_ctrl = &s_mode_ctrl;
    net.l1.bp_ctrl       = &s_bp_ctrl;
    net.l1.ze_ctrl       = &s_ze_ctrl;
    net.l1.bits.ctrl     = &s_bit_ctrl;
    net.l1.bits.big_ctrl = &s_big_ctrl;
    if (net.l1.bits.jump_ctrl != nullptr) net.l1.bits.jump_ctrl = &s_jump_ctrl;
    net.req_rc           = &s_req_rc;
    net.ack_rc           = &s_ack_rc;
    net.gc               = (s_orig.use_shared_gc != 0u) ? &s_gc_view : nullptr;

    static_assert(sizeof(L1WorkerScratch::era_ring) >= 65536u * sizeof(L0NetViewT<true>::DwWhnfFrame),
                  "DwWhnfFrame stack must fit cleanly in idle scratches[1].era_ring");
    static_assert(sizeof(L1WorkerScratch::era_ring) >= 65536u * sizeof(L0NetViewT<true>::DwNfFrame),
                  "DwNfFrame stack must fit cleanly in idle scratches[3].era_ring");
    static_assert(sizeof(L1WorkerScratch::era_ring) >= 131072u * sizeof(L0NetViewT<true>::DwCtxEntry),
                  "DwCtxEntry pool must fit cleanly in idle scratches[4].era_ring");
    static_assert(sizeof(L1WorkerScratch::era_ring) >= 262144u * sizeof(L0NetViewT<true>::DwBrNode),
                  "DwBrNode pool must fit cleanly in idle scratches[5].era_ring");
    static_assert(sizeof(L1WorkerScratch::era_ring) >= 4096u * sizeof(L0NetViewT<true>::DwCtxEntry),
                  "cur_ctx buffer must fit cleanly in idle scratches[6].era_ring");
    L0NetViewT<true>::DwWhnfFrame* dw_whnf = (dw_extra != nullptr)
        ? reinterpret_cast<L0NetViewT<true>::DwWhnfFrame*>(dw_extra + 0ULL)
        : reinterpret_cast<L0NetViewT<true>::DwWhnfFrame*>(scratches[1].era_ring);
    L0NetViewT<true>::DwNfFrame* dw_nf = (dw_extra != nullptr)
        ? reinterpret_cast<L0NetViewT<true>::DwNfFrame*>(dw_extra + (1536ULL << 10))
        : reinterpret_cast<L0NetViewT<true>::DwNfFrame*>(scratches[3].era_ring);
    L0NetViewT<true>::DwCtxEntry* dw_ctx = (dw_extra != nullptr)
        ? reinterpret_cast<L0NetViewT<true>::DwCtxEntry*>(dw_extra + (3072ULL << 10))
        : reinterpret_cast<L0NetViewT<true>::DwCtxEntry*>(scratches[4].era_ring);
    L0NetViewT<true>::DwBrNode* dw_br = (dw_extra != nullptr)
        ? reinterpret_cast<L0NetViewT<true>::DwBrNode*>(dw_extra + (5120ULL << 10))
        : reinterpret_cast<L0NetViewT<true>::DwBrNode*>(scratches[5].era_ring);
    L0NetViewT<true>::DwCtxEntry* dw_cur = (dw_extra != nullptr)
        ? reinterpret_cast<L0NetViewT<true>::DwCtxEntry*>(dw_extra + (7168ULL << 10))
        : reinterpret_cast<L0NetViewT<true>::DwCtxEntry*>(scratches[6].era_ring);
    net.run_demand_walk_nf(
        s_warp_arena,
        dw_whnf, 65536u,
        dw_nf,   65536u,
        dw_ctx,  131072u,
        dw_br,   262144u,
        dw_cur,  4096u,
        s_l1_st, s_era, sc.cat_ops, sc.cat_vals, sc.eval_stk, max_commits
    );
    net.l1.drain_era(s_era);
    s_l0_ctrl.gpu_cycles = static_cast<uint64_t>(clock64()) - t_cyc0;

    *s_orig.ctrl      = s_l0_ctrl;
    *s_orig.sb_ctrl   = s_sb_ctrl;
    *s_orig.rope_ctrl = s_rope_ctrl;
    if (s_orig.mode_ctrl != nullptr) *s_orig.mode_ctrl = s_mode_ctrl;
    *s_orig.bp_ctrl   = s_bp_ctrl;
    *s_orig.ze_ctrl   = s_ze_ctrl;
    *s_orig.bit_ctrl  = s_bit_ctrl;
    *s_orig.big_ctrl  = s_big_ctrl;
    if (s_orig.jump_ctrl != nullptr) *s_orig.jump_ctrl = s_jump_ctrl;
    *s_orig.req_rc    = s_req_rc;
    *s_orig.ack_rc    = s_ack_rc;
    if (s_orig.use_shared_gc != 0u) {
        *s_orig.gc_ctrl = s_gc_ctrl;
    }
    out_l1_stats[0] = s_l1_st;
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

    constexpr uint32_t MAX_R = 96u;
    __shared__ FlatEraBuf s_era;
    __shared__ L1Stats    s_st;
    __shared__ uint32_t   ropes[MAX_R];
    __shared__ int32_t    ex_s[MAX_R];
    __shared__ uint32_t   ex_b[MAX_R];
    s_era = FlatEraBuf{sc.era_ring, ERA_RING_MASK, 0u, 0u};
    s_st  = L1Stats{};
    FlatEraBuf& era = s_era;
    L1Stats&    st  = s_st;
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

    __shared__ FlatEraBuf s_era;
    __shared__ L1Stats    s_st;
    s_era = FlatEraBuf{sc.era_ring, ERA_RING_MASK, 0u, 0u};
    s_st  = L1Stats{};
    FlatEraBuf& era = s_era;
    L1Stats&    st  = s_st;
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
// Kernel 1F: Track 68F1 Zero-Alloc Top-Down `LCP` (`detlc_lcp_topdown`)
//            RTX 4080 Verification & Height-Scaling Benchmark (`LOCAL: 0`)!
//   - 2^4..2^{30}-bit Thue-Morse canonical BitSlp ropes (exact 67F1 mirror!)
//   - F_12..F_44 Fibonacci BitSlp ropes (> 700M bits!)
//   - 220 deterministic canonical BitSlp pairs (ZERO/ONE/LIT/ZEROS/REP/CAT)
//   - Measures exact 0-alloc proof, 0 mismatches, GPU clock64() & work speedups!
// =============================================================================

struct LcpBenchRow {
    uint32_t k;
    uint32_t kind; // 0 = Thue-Morse, 1 = Fibonacci
    uint64_t rope_len;
    uint64_t expected_lcp;
    uint64_t td_lcp;
    uint64_t bs_lcp;
    uint64_t td_hops;
    uint64_t bs_work;
    uint32_t td_bit_allocs;
    uint32_t td_big_allocs;
    uint32_t bs_bit_allocs;
    uint32_t bs_big_allocs;
    uint64_t td_cycles;
    uint64_t bs_cycles;
    uint32_t parity_ok;
    uint32_t _pad;
};

struct LcpBenchSummary {
    LcpBenchRow tm_rows[7];   // k = 4, 8, 12, 16, 20, 24, 30
    LcpBenchRow fib_rows[5];  // n = 12, 20, 28, 36, 44
    uint32_t    pairs_checked;
    uint32_t    pairs_mismatches;
    uint32_t    pairs_td_bit_allocs;
    uint32_t    pairs_td_big_allocs;
    uint32_t    live_bits_after;
    uint32_t    live_biglimbs_after;
    uint32_t    all_ok;
    uint32_t    _pad;
};

__device__ static IN4IN_NOINLINE uint32_t lcp_bench_flip_bit_at(
    BitSlabView& bits, uint32_t root, const FlatLen& pos, L1Stats& st, FlatEraBuf& era
) {
    FlatLen total = bits.length(root);
    FlatLen one = FlatLen::one();
    uint64_t old_b = bits.bit_get_range64(root, pos, 1u, st);
    uint32_t flipped = (old_b == 0ULL) ? BIT_ONE : BIT_ZERO;
    uint32_t pref = pos.is_zero() ? BIT_EMPTY : bits.bit_take_move(bits.retain(root), pos, st, era);
    FlatLen next_p = pos.add(one);
    uint32_t suff = (next_p >= total) ? BIT_EMPTY : bits.bit_drop_move(bits.retain(root), next_p, st, era);
    uint32_t p1 = (pref == BIT_EMPTY) ? flipped : bits.bit_cat_move(pref, flipped, st, era);
    return (suff == BIT_EMPTY) ? p1 : bits.bit_cat_move(p1, suff, st, era);
}

__global__ void k_test_detlc_lcp_topdown_gpu(
    L0NetView net,
    L1WorkerScratch* __restrict__ scratches,
    LcpBenchSummary* __restrict__ out_sum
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

    // Use `__shared__` arrays (576 B SMEM, ZERO conflict with `sib_stk` used by `bit_take_move`, `LOCAL: 0`)!
    __shared__ uint32_t tm_pos[32];
    __shared__ uint32_t tm_neg[32];
    __shared__ uint32_t fib_nd[48];
    __shared__ uint32_t canon_pool[32];

    // 1. Build Thue-Morse `T_0 .. T_30` (2^30 = 1,073,741,824 bits!) and complements `C_0 .. C_30`
    tm_pos[0] = BIT_ZERO;
    tm_neg[0] = BIT_ONE;
    for (uint32_t k = 1u; k <= 30u; ++k) {
        tm_pos[k] = bits.bit_cat_move(bits.retain(tm_pos[k - 1u]), bits.retain(tm_neg[k - 1u]), st, era);
        tm_neg[k] = bits.bit_cat_move(bits.retain(tm_neg[k - 1u]), bits.retain(tm_pos[k - 1u]), st, era);
    }

    const uint32_t tm_ks[7] = {4u, 8u, 12u, 16u, 20u, 24u, 30u};
    for (uint32_t r = 0u; r < 7u; ++r) {
        uint32_t k = tm_ks[r];
        uint32_t u = tm_pos[k];
        FlatLen ulen = bits.length(u);
        uint64_t len64 = ulen.as_u64();
        uint64_t mut_pos = (len64 * 3ULL) / 5ULL; // exact 60% position (matching 67F1 Table 3.1!)
        uint32_t v = lcp_bench_flip_bit_at(bits, u, FlatLen::from_u64(mut_pos), st, era);

        // Measure zero-alloc `detlc_lcp_topdown` (`skip_fast_prefix = true` so full top-down machine runs!)
        uint32_t b_before = bits.ctrl->allocated;
        uint32_t g_before = bits.big_ctrl->allocated;
        FlatLen td_lcp{};
        uint64_t td_hops = 0ULL;
        int8_t td_cmp = 0;
        uint64_t t0 = static_cast<uint64_t>(clock64());
        bool td_ok = bits.detlc_lcp_topdown(u, v, st, td_lcp, td_hops, td_cmp, true);
        uint64_t td_cyc = static_cast<uint64_t>(clock64()) - t0;
        uint32_t td_b_alloc = bits.ctrl->allocated - b_before;
        uint32_t td_g_alloc = bits.big_ctrl->allocated - g_before;

        // Measure allocating binary-search `lcp_binsearch_alloc_ref` (65C reference!)
        uint64_t bs_work = 0ULL;
        uint32_t bs_b_alloc = 0u, bs_g_alloc = 0u;
        uint64_t t1 = static_cast<uint64_t>(clock64());
        FlatLen bs_lcp = bits.lcp_binsearch_alloc_ref(u, v, st, era, bs_work, bs_b_alloc, bs_g_alloc);
        uint64_t bs_cyc = static_cast<uint64_t>(clock64()) - t1;

        // Cross-check `cmp_canon_bits_sync` vs `cmp_canon_bits_binsearch` AND exact boundary bit!
        int8_t c_td = bits.cmp_canon_bits_sync(u, v, st);
        int8_t c_bs = bits.cmp_canon_bits_binsearch(u, v, st);
        uint64_t bu = bits.bit_get_range64(u, td_lcp, 1u, st);
        uint64_t bv = bits.bit_get_range64(v, td_lcp, 1u, st);
        int8_t exp_cmp = (bu == 0ULL && bv != 0ULL) ? -1 : 1;

        bool ok = td_ok && td_lcp.fits_u64() && bs_lcp.fits_u64() &&
                  (td_lcp.as_u64() == mut_pos) && (bs_lcp.as_u64() == mut_pos) &&
                  (td_b_alloc == 0u) && (td_g_alloc == 0u) &&
                  (bu != bv) && (td_cmp == exp_cmp) && (c_td == c_bs);
        if (!ok) all_ok = false;

        out_sum->tm_rows[r] = LcpBenchRow{
            k, 0u, len64, mut_pos, td_lcp.as_u64(), bs_lcp.as_u64(),
            td_hops, bs_work, td_b_alloc, td_g_alloc, bs_b_alloc, bs_g_alloc,
            td_cyc, bs_cyc, ok ? 1u : 0u, 0u
        };
        era.push_bit(v);
        net.l1.drain_era(era);
    }

    // 2. Build Fibonacci ropes `F_0 .. F_44` (`F_44 = 701,408,733` bits!)
    fib_nd[0] = BIT_ZERO;
    fib_nd[1] = BIT_ONE;
    for (uint32_t n = 2u; n <= 44u; ++n) {
        fib_nd[n] = bits.bit_cat_move(bits.retain(fib_nd[n - 1u]), bits.retain(fib_nd[n - 2u]), st, era);
    }
    const uint32_t fib_ns[5] = {12u, 20u, 28u, 36u, 44u};
    for (uint32_t r = 0u; r < 5u; ++r) {
        uint32_t n = fib_ns[r];
        uint32_t u = fib_nd[n];
        uint64_t len64 = bits.length(u).as_u64();
        uint64_t mut_pos = bits.length(fib_nd[n - 1u]).as_u64() + (bits.length(fib_nd[n - 2u]).as_u64() >> 1);
        uint32_t v = lcp_bench_flip_bit_at(bits, u, FlatLen::from_u64(mut_pos), st, era);

        uint32_t b_before = bits.ctrl->allocated;
        uint32_t g_before = bits.big_ctrl->allocated;
        FlatLen td_lcp{};
        uint64_t td_hops = 0ULL;
        int8_t td_cmp = 0;
        uint64_t t0 = static_cast<uint64_t>(clock64());
        bool td_ok = bits.detlc_lcp_topdown(u, v, st, td_lcp, td_hops, td_cmp, true);
        uint64_t td_cyc = static_cast<uint64_t>(clock64()) - t0;
        uint32_t td_b_alloc = bits.ctrl->allocated - b_before;
        uint32_t td_g_alloc = bits.big_ctrl->allocated - g_before;

        uint64_t bs_work = 0ULL;
        uint32_t bs_b_alloc = 0u, bs_g_alloc = 0u;
        uint64_t t1 = static_cast<uint64_t>(clock64());
        FlatLen bs_lcp = bits.lcp_binsearch_alloc_ref(u, v, st, era, bs_work, bs_b_alloc, bs_g_alloc);
        uint64_t bs_cyc = static_cast<uint64_t>(clock64()) - t1;

        int8_t c_td = bits.cmp_canon_bits_sync(u, v, st);
        int8_t c_bs = bits.cmp_canon_bits_binsearch(u, v, st);
        bool ok = td_ok && td_lcp.fits_u64() && bs_lcp.fits_u64() &&
                  (td_lcp.as_u64() == mut_pos) && (bs_lcp.as_u64() == mut_pos) &&
                  (td_b_alloc == 0u) && (td_g_alloc == 0u) && (c_td == c_bs);
        if (!ok) all_ok = false;

        out_sum->fib_rows[r] = LcpBenchRow{
            n, 1u, len64, mut_pos, td_lcp.as_u64(), bs_lcp.as_u64(),
            td_hops, bs_work, td_b_alloc, td_g_alloc, bs_b_alloc, bs_g_alloc,
            td_cyc, bs_cyc, ok ? 1u : 0u, 0u
        };
        era.push_bit(v);
        net.l1.drain_era(era);
    }

    // 3. Exhaustive 220+ canonical `BitSlp` pair matrix (`ZERO`, `ONE`, `LIT`, `ZEROS`, `REP`, `CAT`!)
    uint32_t np = 0u;
    canon_pool[np++] = BIT_EMPTY;
    canon_pool[np++] = BIT_ZERO;
    canon_pool[np++] = bits.mk_zeros(FlatLen::from_u64(5ULL), st, era);
    canon_pool[np++] = bits.mk_zeros(FlatLen::from_u64(130ULL), st, era);
    canon_pool[np++] = bits.bit_cat_move(BIT_ONE, BIT_ZERO, st, era);
    canon_pool[np++] = bits.bit_cat_move(bits.mk_zeros(FlatLen::from_u64(3ULL), st, era), bits.bit_cat_move(BIT_ONE, BIT_ZERO, st, era), st, era);
    canon_pool[np++] = bits.mk_repeat_move(bits.bit_cat_move(BIT_ZERO, BIT_ONE, st, era), FlatLen::from_u64(40ULL), st, era);
    canon_pool[np++] = bits.bit_cat_move(bits.retain(canon_pool[6]), BIT_ZERO, st, era);
    canon_pool[np++] = bits.mk_repeat_move(bits.bit_cat_move(BIT_ONE, BIT_ZERO, st, era), FlatLen::from_u64(40ULL), st, era);
    canon_pool[np++] = bits.bit_cat_move(bits.retain(tm_pos[8]), BIT_ZERO, st, era);
    canon_pool[np++] = bits.bit_cat_move(bits.retain(tm_neg[8]), BIT_ZERO, st, era);
    canon_pool[np++] = bits.bit_cat_move(bits.retain(fib_nd[12]), BIT_ZERO, st, era);
    canon_pool[np++] = bits.bit_cat_move(bits.retain(canon_pool[5]), bits.retain(canon_pool[7]), st, era);
    canon_pool[np++] = bits.bit_cat_move(bits.retain(canon_pool[5]), bits.retain(canon_pool[8]), st, era);
    canon_pool[np++] = bits.bit_cat_move(bits.mk_zeros(FlatLen::from_u64(64ULL), st, era), bits.retain(tm_pos[6]), st, era);
    canon_pool[np++] = bits.bit_cat_move(bits.mk_zeros(FlatLen::from_u64(64ULL), st, era), bits.retain(tm_neg[6]), st, era);
    // Strip trailing ones on all pool elements so canonical order applies cleanly!
    for (uint32_t i = 0u; i < np; ++i) {
        canon_pool[i] = bits.bit_strip_ones_move(canon_pool[i], st, era);
    }

    uint32_t p_checked = 0u, p_mism = 0u;
    uint32_t pb_before = bits.ctrl->allocated;
    uint32_t pg_before = bits.big_ctrl->allocated;
    for (uint32_t i = 0u; i < np; ++i) {
        for (uint32_t j = 0u; j < np; ++j) {
            int8_t o1 = bits.cmp_canon_bits_sync(canon_pool[i], canon_pool[j], st);
            int8_t o2 = bits.cmp_canon_bits_binsearch(canon_pool[i], canon_pool[j], st);
            p_checked += 1u;
            if (o1 != o2) p_mism += 1u;
        }
    }
    uint32_t p_td_b = bits.ctrl->allocated - pb_before;
    uint32_t p_td_g = bits.big_ctrl->allocated - pg_before;
    if (p_mism != 0u || p_td_b != 0u || p_td_g != 0u) all_ok = false;

    // 4. Full teardown & exact zero-leak verification!
    for (uint32_t i = 0u; i < np; ++i) era.push_bit(canon_pool[i]);
    for (uint32_t k = 0u; k <= 30u; ++k) { era.push_bit(tm_pos[k]); era.push_bit(tm_neg[k]); }
    for (uint32_t n = 0u; n <= 44u; ++n) era.push_bit(fib_nd[n]);
    net.l1.drain_era(era);

    uint32_t lb  = bits.ctrl->live;
    uint32_t lbl = bits.big_ctrl->live;
    if (lb != 0u || lbl != 0u) all_ok = false;

    out_sum->pairs_checked       = p_checked;
    out_sum->pairs_mismatches    = p_mism;
    out_sum->pairs_td_bit_allocs = p_td_b;
    out_sum->pairs_td_big_allocs = p_td_g;
    out_sum->live_bits_after     = lb;
    out_sum->live_biglimbs_after = lbl;
    out_sum->all_ok              = all_ok ? 1u : 0u;
}

// =============================================================================
// Kernel 1G: Track 68F1 Highway #4 On-GPU `CombOrbitJump` Verification &
//            `ZeroCombStepSLP(k=1..50)` (`2^{50}` Bumps!) Benchmark (`LOCAL: 0`)!
// =============================================================================

struct H4CombRow {
    uint32_t k;
    uint32_t flat_ran;
    uint64_t bumps;
    uint64_t h4_base_evals;
    uint64_t h4_orbit_jumps;
    uint64_t h4_steps_skipped;
    uint64_t h4_cycles;
    uint64_t flat_cycles;
    uint64_t flat_l1_steps;
    uint32_t oracle_match;
    uint32_t flat_match;
};

struct H4CombSummary {
    H4CombRow rows[13]; // k = 1, 2, 3, 4, 5, 6, 8, 10, 15, 20, 30, 40, 50
    uint32_t  live_ropes_after;
    uint32_t  live_bits_after;
    uint32_t  live_biglimbs_after;
    uint32_t  all_ok;
};

__global__ void k_test_highway4_comb_orbit_gpu(
    L0NetView net,
    L1WorkerScratch* __restrict__ scratches,
    H4CombSummary* __restrict__ out_sum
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

    // Build shared Thompson-`F` building blocks in `__shared__` (416 B SMEM, ZERO conflict with `sib_stk`, `LOCAL: 0`!)
    // `xpow[i] = X^{2^i}` for i = 0..50 (`X = ROPE_DEL0_FWD`, using `mk_pow_raw_move` so 0 int32 overflow up to 2^50!)
    __shared__ uint32_t xpow[52];
    __shared__ uint32_t comb[52];
    xpow[0] = ROPE_DEL0_FWD;
    for (uint32_t i = 1u; i <= 50u; ++i) {
        xpow[i] = l1.mk_pow_raw_move(ROPE_DEL0_FWD, 1ULL << i, st, era);
    }

    // `B_base = [x_0, lift(x_0)] = x_0 ; lift(x_0) ; X ; lift(X)`
    uint32_t l_x0 = l1.mk_lift_move(ROPE_X0, 1, st, era);
    uint32_t l_X  = l1.mk_lift_move(ROPE_DEL0_FWD, 1, st, era);
    uint32_t t1   = l1.mk_cat_move(ROPE_X0, l_x0, st, era, sc.cat_ops, sc.cat_vals, 0);
    uint32_t t2   = l1.mk_cat_move(t1, ROPE_DEL0_FWD, st, era, sc.cat_ops, sc.cat_vals, 0);
    uint32_t b_base = l1.mk_cat_move(t2, l_X, st, era, sc.cat_ops, sc.cat_vals, 0);
    // `B_0 = x_0^2 ; B_base ; X^2` (exact support `(1/8, 1/2]`, `z in [1, 3)`, `FixesGeOne(B_0)`!)
    uint32_t x2   = xpow[1];
    uint32_t rev_x2 = l1.mk_rev_move(l1.retain_rope(x2), st, era);
    uint32_t b0_a = l1.mk_cat_raw_move(rev_x2, b_base, st, era);
    uint32_t b_cur = l1.mk_cat_raw_move(b0_a, l1.retain_rope(x2), st, era);

    // Build comb ladder `comb[0..50]` (`comb[i] = (-X^{2^i} ; comb[i-1] ; X^{2^i}) ; comb[i-1]`)
    comb[0] = b_cur;
    for (uint32_t i = 1u; i <= 50u; ++i) {
        uint32_t rsh = l1.mk_rev_move(l1.retain_rope(xpow[i]), st, era);
        uint32_t c1  = l1.mk_cat_raw_move(rsh, l1.retain_rope(comb[i - 1u]), st, era);
        uint32_t c2  = l1.mk_cat_raw_move(c1, l1.retain_rope(xpow[i]), st, era);
        comb[i]      = l1.mk_cat_raw_move(c2, l1.retain_rope(comb[i - 1u]), st, era);
    }

    const uint32_t ks[13] = {1u, 2u, 3u, 4u, 5u, 6u, 8u, 10u, 15u, 20u, 30u, 40u, 50u};
    for (uint32_t r = 0u; r < 13u; ++r) {
        uint32_t k = ks[r];
        uint64_t n_bumps = 1ULL << k;
        // `F_0 = comb[k] ; X^2` and `F_k = F_0^{2^k}`
        uint32_t f0 = l1.mk_cat_raw_move(l1.retain_rope(comb[k]), l1.retain_rope(x2), st, era);
        uint32_t fk = l1.mk_pow_raw_move(f0, n_bumps, st, era);

        // Input: `0 ++ 1^{2^k + 3} ++ 0`
        uint32_t ones_in = bits.mk_repeat_move(BIT_ONE, FlatLen::from_u64(n_bumps + 3ULL), st, era);
        uint32_t b_in = bits.bit_cat_move(BIT_ZERO, bits.bit_cat_move(ones_in, BIT_ZERO, st, era), st, era);

        // Exact closed-form oracle: `0^{1 + 2*2^k} ++ 1^{2*2^k + 3} ++ 0`
        uint32_t exp_z = bits.mk_zeros(FlatLen::from_u64(1ULL + 2ULL * n_bumps), st, era);
        uint32_t exp_1 = bits.mk_repeat_move(BIT_ONE, FlatLen::from_u64(2ULL * n_bumps + 3ULL), st, era);
        uint32_t exp_b = bits.bit_cat_move(exp_z, bits.bit_cat_move(exp_1, BIT_ZERO, st, era), st, era);

        // 1. Run Highway #4 `eval_highway4_comb_orbit_l1`!
        int32_t h4_s = -1;
        uint32_t h4_b = BIT_EMPTY;
        uint64_t h4_evals = 0ULL, h4_jumps = 0ULL, h4_skip = 0ULL;
        uint64_t t0 = static_cast<uint64_t>(clock64());
        bool h4_ok = l1.eval_highway4_comb_orbit_l1(
            fk, bits.retain(b_in), h4_s, h4_b, h4_evals, h4_jumps, h4_skip, st, era, sc.eval_stk
        );
        uint64_t h4_cyc = static_cast<uint64_t>(clock64()) - t0;
        bool oracle_ok = h4_ok && (h4_s == 0) && bits.bit_eq_sync(h4_b, exp_b, st);

        // 2. Run flat `eval_point_sync` (`v13` baseline) for `k <= 8` (`2^8 = 256` bumps)!
        uint32_t flat_ran = 0u;
        uint32_t flat_match = 1u;
        uint64_t flat_cyc = 0ULL;
        uint64_t flat_steps = 0ULL;
        if (k <= 8u) {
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

        if (!oracle_ok || flat_match == 0u || h4_skip != (n_bumps - 1ULL)) all_ok = false;

        out_sum->rows[r] = H4CombRow{
            k, flat_ran, n_bumps, h4_evals, h4_jumps, h4_skip,
            h4_cyc, flat_cyc, flat_steps, oracle_ok ? 1u : 0u, flat_match
        };

        era.push_bit(h4_b);
        era.push_bit(b_in);
        era.push_bit(exp_b);
        era.push_rope(fk);
        l1.drain_era(era);
    }

    // Full teardown & exact zero-leak check across Ropes, Bits, and BigLimbs!
    for (uint32_t i = 0u; i <= 50u; ++i) {
        era.push_rope(comb[i]);
        if (i >= 1u) era.push_rope(xpow[i]);
    }
    l1.drain_era(era);

    uint32_t lr = l1.rope_ctrl->live;
    uint32_t lb = bits.ctrl->live;
    uint32_t lg = bits.big_ctrl->live;
    if (lr != 0u || lb != 0u || lg != 0u) all_ok = false;

    out_sum->live_ropes_after    = lr;
    out_sum->live_bits_after     = lb;
    out_sum->live_biglimbs_after = lg;
    out_sum->all_ok              = all_ok ? 1u : 0u;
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
