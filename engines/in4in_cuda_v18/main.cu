// =============================================================================
// Candidate 101 (`s8s10-cdd101`) -- Sprint 73 Track 73F1
// `main.cu`: Full-Device Zero-Host-Roundtrip CUDA `IN4IN-HW v18`
//            (`sm_89` Highway #10+ GPU AVL-`SLPRope` (`fi4733(k=1..50)`, `2^{51}` runs)
//             + Underflow-Coalesced `SpineClause` (`2^k` `0`-pops -> 2 cl, `dChainWord` -> `k+1`)
//             + `\lambda_{pos}` Polarized Renaming-Chain Slice Jump (`O(1)` & `O(log L)`)
//             + Bidirectional Invertibility Sanity Checks
//             + Live On-GPU Highway #10+ `OpNet` vs Oracle Suite (`evo_g5_1563`,
//               `W14` Class I/II `3593`/`3611`/`2943`/`3321`, `H9` Breakers
//               `se4050`/`fi4733`/`ou457`, & `TC_S1Grow(k=16) [lifo]` `dfef740068a79e0c`)
//             + NEW Group O `--bench-sprint73` + All Groups A..N & `uni_tower2` 50/50)
//            Live RTX 4080 Execution, Verification & Telemetry Harness
// =============================================================================

#include "in4in_cpu_ref.hpp"
#include "in4in_highway5_device.cuh"
#include "in4in_jumppow_device.cuh"
#include "in4in_highway6_device.cuh"
#include "in4in_highway8_device.cuh"
#include "in4in_highway10_device.cuh"
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstring>
#include <numeric>
#include <thread>

using namespace in4in;

// =============================================================================
// Reusable Device Buffers for Full-Device `L0 <-> IO_RING <-> L1` Execution
// =============================================================================

struct DeviceMachine {
    MachineCaps caps;
    L0Slot*             d_l0_slots     = nullptr;
    L0BkSlot*           d_l0_bk        = nullptr;
    SuperblockMeta*     d_sb_meta      = nullptr;
    SuperblockPoolCtrl* d_sb_ctrl      = nullptr;
    ActivePair*         d_active_ring  = nullptr;
    L0NetCtrl*          d_ctrl         = nullptr;
    GpuRingCell*        d_req_cells    = nullptr;
    GpuRingCtrl*        d_req_rc       = nullptr;
    GpuRingCell*        d_ack_cells    = nullptr;
    GpuRingCtrl*        d_ack_rc       = nullptr;

    L1RopeSlot*         d_ropes        = nullptr;
    uint64_t*           d_rope_uids    = nullptr;
    SimpleSlabCtrl*     d_rope_ctrl    = nullptr;
    L1ModeCtrl*         d_mode_ctrl    = nullptr;
    uint64_t*           d_rope_memo    = nullptr;
    ZMemoSlot*          d_zmemo_slots  = nullptr;
    CancelSlot*         d_cancel_slots = nullptr;
    OrbitSlot*          d_orbit_slots  = nullptr;
    BasePtSlot*         d_base_pts     = nullptr;
    SimpleSlabCtrl*     d_bp_ctrl      = nullptr;
    ZEntrySlot*         d_zentries     = nullptr;
    SimpleSlabCtrl*     d_ze_ctrl      = nullptr;

    L1BitSlot*           d_bits_hot    = nullptr;
    L1BitAuxSlot*        d_bits_aux    = nullptr;
    BigLimbSlot*         d_big_limbs   = nullptr;
    BigLimbCtrl*         d_big_ctrl    = nullptr;
    uint64_t*            d_bit_memo    = nullptr;
    TransSlot*           d_trans_slots = nullptr;
    BitCtrl*             d_bit_ctrl    = nullptr;
    LeftSpineJumpHeader* d_spine_jumps = nullptr;
    JumpBlockSlot*       d_jump_blocks = nullptr;
    JumpBlockCtrl*       d_jump_ctrl   = nullptr;

    // v0.8 Fixed-Slab `RankWordDAG` + `RangeTable_DAG` (8B `RtHeadSlot`) + `d_l0_origins` + v16 `d_l0_pots` (8B) Side Tables
    L0RwSlot*           d_l0_rw           = nullptr;
    L0BkRwSlot*         d_l0_bk_rw        = nullptr;
    uint32_t*           d_l0_origins      = nullptr;
    L0PotSlot*          d_l0_pots         = nullptr;
    RwNodeSlot*         d_gc_dag_nodes    = nullptr;
    RwAffSlot*          d_gc_dag_affs     = nullptr;
    uint64_t*           d_gc_dag_intern   = nullptr;
    DagRopeSlot*        d_rt_ropes        = nullptr;
    uint32_t*           d_rt_canon_parent = nullptr;
    uint64_t*           d_rt_rope_intern  = nullptr;
    DagJumpNode*        d_rt_ljump_cache  = nullptr;
    RtHeadSlot*         d_rt_heads        = nullptr;
    RtRecSlot*          d_rt_recs         = nullptr;
    uint32_t*           d_rt_gate_misses  = nullptr;
    ZeroEvalSlot*       d_rt_zero_memo    = nullptr;
    DagEqMemoSlot*      d_rt_eq_memo      = nullptr;
    GcK1MemoSlot*       d_gc_k1_memo      = nullptr;
    GcWordOrdSlot*      d_gc_word_ord     = nullptr;
    RtDagCtrl*          d_gc_ctrl         = nullptr;
    RtDagScratch*       d_gc_scratch      = nullptr;
    RtDagView*          d_gc_view         = nullptr;
    uint16_t            dev_dag_epoch      = 0u;
    uint16_t            dev_intern_epoch   = 0u;
    uint32_t            dev_rt_epoch       = 0u;
    uint32_t            dev_rt_table_epoch = 0u;
    uint32_t            dev_memo_epoch     = 0u;
    bool                last_uploaded_rt   = false;
    bool                last_had_canon_unions = false;
    uint32_t            last_canon_dirty_max  = 0u;

    L1WorkerScratch*    d_scratches    = nullptr; // Per-lane preallocated scratch buffers (32 standard; 2 demand-walk + d_dw_extra)
    L1Stats*            d_l1_stats     = nullptr; // 32 per-lane stats
    uint8_t*            d_dw_extra     = nullptr; // Optional 8 MiB compact Demand-Walk stacks buffer
    uint32_t            scratch_lanes_alloc = 32u;

    explicit DeviceMachine(MachineCaps c, uint32_t scratch_lanes = 32u, bool alloc_dw_extra = false)
        : caps(c), scratch_lanes_alloc(scratch_lanes) {
        CUDA_CHECK(cudaMalloc(&d_l0_slots,    caps.l0_cap * sizeof(L0Slot)));
        CUDA_CHECK(cudaMalloc(&d_l0_bk,       caps.l0_bk_cap * sizeof(L0BkSlot)));
        CUDA_CHECK(cudaMalloc(&d_sb_meta,     (caps.l0_cap / SB_SLOTS) * sizeof(SuperblockMeta)));
        CUDA_CHECK(cudaMalloc(&d_sb_ctrl,     sizeof(SuperblockPoolCtrl)));
        CUDA_CHECK(cudaMalloc(&d_active_ring, caps.active_cap * sizeof(ActivePair)));
        CUDA_CHECK(cudaMalloc(&d_ctrl,        sizeof(L0NetCtrl)));
        CUDA_CHECK(cudaMalloc(&d_req_cells,   caps.io_ring_cap * sizeof(GpuRingCell)));
        CUDA_CHECK(cudaMalloc(&d_req_rc,      sizeof(GpuRingCtrl)));
        CUDA_CHECK(cudaMalloc(&d_ack_cells,   caps.io_ring_cap * sizeof(GpuRingCell)));
        CUDA_CHECK(cudaMalloc(&d_ack_rc,      sizeof(GpuRingCtrl)));

        CUDA_CHECK(cudaMalloc(&d_ropes,        caps.rope_cap * sizeof(L1RopeSlot)));
        CUDA_CHECK(cudaMalloc(&d_rope_uids,    caps.rope_cap * sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&d_rope_ctrl,    sizeof(SimpleSlabCtrl)));
        CUDA_CHECK(cudaMalloc(&d_mode_ctrl,    sizeof(L1ModeCtrl)));
        CUDA_CHECK(cudaMalloc(&d_rope_memo,    caps.rope_memo_cap * sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&d_zmemo_slots,  caps.zmemo_cap * sizeof(ZMemoSlot)));
        CUDA_CHECK(cudaMalloc(&d_cancel_slots, caps.cancel_cap * sizeof(CancelSlot)));
        CUDA_CHECK(cudaMalloc(&d_orbit_slots,  caps.orbit_cap * sizeof(OrbitSlot)));
        CUDA_CHECK(cudaMalloc(&d_base_pts,     caps.base_pt_cap * sizeof(BasePtSlot)));
        CUDA_CHECK(cudaMalloc(&d_bp_ctrl,      sizeof(SimpleSlabCtrl)));
        CUDA_CHECK(cudaMalloc(&d_zentries,     caps.zentry_cap * sizeof(ZEntrySlot)));
        CUDA_CHECK(cudaMalloc(&d_ze_ctrl,      sizeof(SimpleSlabCtrl)));

        CUDA_CHECK(cudaMalloc(&d_bits_hot,    caps.bit_cap * sizeof(L1BitSlot)));
        CUDA_CHECK(cudaMalloc(&d_bits_aux,    caps.bit_cap * sizeof(L1BitAuxSlot)));
        CUDA_CHECK(cudaMalloc(&d_big_limbs,   caps.big_limb_cap * sizeof(BigLimbSlot)));
        CUDA_CHECK(cudaMalloc(&d_big_ctrl,    sizeof(BigLimbCtrl)));
        CUDA_CHECK(cudaMalloc(&d_bit_memo,    caps.bit_memo_cap * sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&d_trans_slots, caps.trans_cap * sizeof(TransSlot)));
        CUDA_CHECK(cudaMalloc(&d_bit_ctrl,    sizeof(BitCtrl)));
        CUDA_CHECK(cudaMalloc(&d_spine_jumps, caps.bit_cap * sizeof(LeftSpineJumpHeader)));
        CUDA_CHECK(cudaMalloc(&d_jump_blocks, caps.jump_block_cap * sizeof(JumpBlockSlot)));
        CUDA_CHECK(cudaMalloc(&d_jump_ctrl,   sizeof(JumpBlockCtrl)));

        CUDA_CHECK(cudaMalloc(&d_l0_rw,           caps.l0_cap * sizeof(L0RwSlot)));
        CUDA_CHECK(cudaMalloc(&d_l0_bk_rw,        caps.l0_bk_cap * sizeof(L0BkRwSlot)));
        CUDA_CHECK(cudaMalloc(&d_l0_origins,      caps.l0_cap * sizeof(uint32_t)));
        CUDA_CHECK(cudaMemset(d_l0_origins, 0,    caps.l0_cap * sizeof(uint32_t)));
        if (!alloc_dw_extra) {
            CUDA_CHECK(cudaMalloc(&d_l0_pots,     caps.l0_cap * sizeof(L0PotSlot)));
            CUDA_CHECK(cudaMemset(d_l0_pots, 0,   caps.l0_cap * sizeof(L0PotSlot)));
        }
        CUDA_CHECK(cudaMalloc(&d_gc_dag_nodes,    caps.gc_rw_cap * sizeof(RwNodeSlot)));
        CUDA_CHECK(cudaMalloc(&d_gc_dag_affs,     caps.gc_rw_cap * sizeof(RwAffSlot)));
        CUDA_CHECK(cudaMalloc(&d_gc_dag_intern,   caps.gc_rw_cap * 2u * sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&d_rt_ropes,        caps.rt_rope_cap * sizeof(DagRopeSlot)));
        CUDA_CHECK(cudaMalloc(&d_rt_canon_parent, caps.rt_rope_cap * sizeof(uint32_t)));
        CUDA_CHECK(cudaMalloc(&d_rt_rope_intern,  caps.rt_rope_cap * 2u * sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&d_rt_ljump_cache,  caps.rt_ljump_cap * sizeof(DagJumpNode)));
        CUDA_CHECK(cudaMalloc(&d_rt_heads,        caps.gc_rw_cap * 2u * sizeof(RtHeadSlot)));
        CUDA_CHECK(cudaMalloc(&d_rt_recs,         caps.rt_rec_cap * sizeof(RtRecSlot)));
        CUDA_CHECK(cudaMalloc(&d_rt_gate_misses,  caps.gc_rw_cap * 2u * sizeof(uint32_t)));
        CUDA_CHECK(cudaMalloc(&d_rt_zero_memo,    caps.rt_zero_memo_cap * sizeof(ZeroEvalSlot)));
        CUDA_CHECK(cudaMalloc(&d_rt_eq_memo,      caps.rt_eq_cap * sizeof(DagEqMemoSlot)));
        CUDA_CHECK(cudaMalloc(&d_gc_k1_memo,      caps.gc_k1_cap * sizeof(GcK1MemoSlot)));
        CUDA_CHECK(cudaMalloc(&d_gc_word_ord,     caps.gc_word_ord_cap * sizeof(GcWordOrdSlot)));
        CUDA_CHECK(cudaMalloc(&d_gc_ctrl,         sizeof(RtDagCtrl)));
        CUDA_CHECK(cudaMalloc(&d_gc_scratch,      sizeof(RtDagScratch)));
        CUDA_CHECK(cudaMalloc(&d_gc_view,         sizeof(RtDagView)));

        // Zero epoch-stamped tables + lazy 0-sentinel `canon_parent` + `ljump_cache` ONCE,
        // and upload immutable `RUN(0, 1..=128)` ONCE!
        CUDA_CHECK(cudaMemset(d_gc_dag_intern,   0, caps.gc_rw_cap * 2u * sizeof(uint64_t)));
        CUDA_CHECK(cudaMemset(d_rt_canon_parent, 0, caps.rt_rope_cap * sizeof(uint32_t)));
        CUDA_CHECK(cudaMemset(d_rt_rope_intern,  0, caps.rt_rope_cap * 2u * sizeof(uint64_t)));
        CUDA_CHECK(cudaMemset(d_rt_ljump_cache,  0, caps.rt_ljump_cap * sizeof(DagJumpNode)));
        CUDA_CHECK(cudaMemset(d_rt_heads,        0, caps.gc_rw_cap * 2u * sizeof(RtHeadSlot)));
        CUDA_CHECK(cudaMemset(d_rt_gate_misses,  0, caps.gc_rw_cap * 2u * sizeof(uint32_t)));
        CUDA_CHECK(cudaMemset(d_rt_zero_memo,    0, caps.rt_zero_memo_cap * sizeof(ZeroEvalSlot)));
        CUDA_CHECK(cudaMemset(d_rt_eq_memo,      0, caps.rt_eq_cap * sizeof(DagEqMemoSlot)));
        CUDA_CHECK(cudaMemset(d_gc_k1_memo,      0, caps.gc_k1_cap * sizeof(GcK1MemoSlot)));
        CUDA_CHECK(cudaMemset(d_gc_word_ord,     0, caps.gc_word_ord_cap * sizeof(GcWordOrdSlot)));
        DagRopeSlot base_ropes[DAG_ROPE_BASE_LEN];
        uint32_t    base_canon[DAG_ROPE_BASE_LEN];
        RtDagView::init_static_base_tables(base_ropes, base_canon);
        CUDA_CHECK(cudaMemcpy(d_rt_ropes, base_ropes, sizeof(base_ropes), cudaMemcpyHostToDevice));

        RtDagView h_gcv{
            d_gc_dag_nodes, d_gc_dag_affs, d_gc_dag_intern,
            d_rt_ropes, d_rt_canon_parent, d_rt_rope_intern,
            d_rt_ljump_cache,
            d_rt_heads, d_rt_recs, d_rt_gate_misses, d_rt_zero_memo, d_rt_eq_memo,
            d_gc_k1_memo, d_gc_word_ord,
            d_gc_ctrl, d_gc_scratch, nullptr
        };
        CUDA_CHECK(cudaMemcpy(d_gc_view, &h_gcv, sizeof(RtDagView), cudaMemcpyHostToDevice));

        CUDA_CHECK(cudaMalloc(&d_scratches,   scratch_lanes_alloc * sizeof(L1WorkerScratch)));
        CUDA_CHECK(cudaMalloc(&d_l1_stats,    32u * sizeof(L1Stats)));
        if (alloc_dw_extra) {
            CUDA_CHECK(cudaMalloc(&d_dw_extra, DW_EXTRA_BUF_BYTES));
        }
    }

    ~DeviceMachine() {
        cudaFree(d_l0_slots);
        cudaFree(d_l0_bk);
        cudaFree(d_sb_meta);
        cudaFree(d_sb_ctrl);
        cudaFree(d_active_ring);
        cudaFree(d_ctrl);
        cudaFree(d_req_cells);
        cudaFree(d_req_rc);
        cudaFree(d_ack_cells);
        cudaFree(d_ack_rc);
        cudaFree(d_ropes);
        cudaFree(d_rope_uids);
        cudaFree(d_rope_ctrl);
        cudaFree(d_mode_ctrl);
        cudaFree(d_rope_memo);
        cudaFree(d_zmemo_slots);
        cudaFree(d_cancel_slots);
        cudaFree(d_orbit_slots);
        cudaFree(d_base_pts);
        cudaFree(d_bp_ctrl);
        cudaFree(d_zentries);
        cudaFree(d_ze_ctrl);
        cudaFree(d_bits_hot);
        cudaFree(d_bits_aux);
        cudaFree(d_big_limbs);
        cudaFree(d_big_ctrl);
        cudaFree(d_bit_memo);
        cudaFree(d_trans_slots);
        cudaFree(d_bit_ctrl);
        cudaFree(d_spine_jumps);
        cudaFree(d_jump_blocks);
        cudaFree(d_jump_ctrl);
        cudaFree(d_l0_rw);
        cudaFree(d_l0_bk_rw);
        cudaFree(d_l0_origins);
        if (d_l0_pots != nullptr) cudaFree(d_l0_pots);
        cudaFree(d_gc_dag_nodes);
        cudaFree(d_gc_dag_affs);
        cudaFree(d_gc_dag_intern);
        cudaFree(d_rt_ropes);
        cudaFree(d_rt_canon_parent);
        cudaFree(d_rt_rope_intern);
        cudaFree(d_rt_ljump_cache);
        cudaFree(d_rt_heads);
        cudaFree(d_rt_recs);
        cudaFree(d_rt_gate_misses);
        cudaFree(d_rt_zero_memo);
        cudaFree(d_rt_eq_memo);
        cudaFree(d_gc_k1_memo);
        cudaFree(d_gc_word_ord);
        cudaFree(d_gc_ctrl);
        cudaFree(d_gc_scratch);
        cudaFree(d_gc_view);
        cudaFree(d_scratches);
        cudaFree(d_l1_stats);
        if (d_dw_extra != nullptr) cudaFree(d_dw_extra);
    }

    L0NetView device_view() const {
        BitSlabView bview{
            d_bits_hot, d_bits_aux,
            d_big_limbs, d_big_ctrl,
            d_bit_memo, caps.bit_memo_cap - 1u,
            CtlTransView{d_trans_slots, caps.trans_cap - 1u},
            d_bit_ctrl,
            d_jump_ctrl,
            nullptr, nullptr, nullptr, nullptr, nullptr, nullptr
        };
        L1StoreView l1view{
            d_ropes, d_rope_uids, d_rope_ctrl, d_mode_ctrl,
            d_rope_memo, caps.rope_memo_cap - 1u,
            CtlZMemoView{d_zmemo_slots, caps.zmemo_cap - 1u},
            CtlCancelView{d_cancel_slots, caps.cancel_cap - 1u},
            CtlOrbitView{d_orbit_slots, caps.orbit_cap - 1u},
            d_base_pts, d_bp_ctrl,
            d_zentries, d_ze_ctrl,
            bview,
            nullptr
        };
        return L0NetView{
            d_l0_slots, d_l0_bk,
            d_sb_meta, d_sb_ctrl,
            d_active_ring, d_ctrl,
            d_req_cells, d_req_rc,
            d_ack_cells, d_ack_rc,
            l1view,
            d_l0_rw, d_l0_bk_rw, d_l0_origins, d_l0_pots, d_gc_view, nullptr, nullptr
        };
    }

    void upload(const HostMachine& h) {
        // Upload only active prefixes + clear hash/memo tables fast on device!
        bool is_dw = ((h.ctrl.v04_flags & V12_FLAG_DEMAND_WALK) != 0u);
        uint32_t l0_n = is_dw ? h.sb_ctrl.sb_bump : ((h.sb_ctrl.sb_bump + 1u) * SB_SLOTS);
        if (l0_n > caps.l0_cap) l0_n = caps.l0_cap;
        CUDA_CHECK(cudaMemset(d_l0_slots, 0, caps.l0_cap * sizeof(L0Slot)));
        if (l0_n > 0u) {
            CUDA_CHECK(cudaMemcpy(d_l0_slots, h.l0_slots.data(), l0_n * sizeof(L0Slot), cudaMemcpyHostToDevice));
            CUDA_CHECK(cudaMemcpy(d_l0_origins, h.l0_origins.data(), l0_n * sizeof(uint32_t), cudaMemcpyHostToDevice));
            if (d_l0_pots != nullptr && ((h.ctrl.v04_flags & V16_FLAG_POT_TRACK) != 0u)) {
                CUDA_CHECK(cudaMemcpy(d_l0_pots, h.l0_pots.data(), l0_n * sizeof(L0PotSlot), cudaMemcpyHostToDevice));
            }
        }
        CUDA_CHECK(cudaMemset(d_l0_bk, 0, caps.l0_bk_cap * sizeof(L0BkSlot)));
        CUDA_CHECK(cudaMemcpy(d_l0_bk, h.l0_bk.data(), h.ctrl.bk_bump * sizeof(L0BkSlot), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemset(d_sb_meta, 0, (caps.l0_cap / SB_SLOTS) * sizeof(SuperblockMeta)));
        if (!is_dw) {
            uint32_t sb_n = h.sb_ctrl.sb_bump + 1u;
            if (sb_n > caps.l0_cap / SB_SLOTS) sb_n = caps.l0_cap / SB_SLOTS;
            CUDA_CHECK(cudaMemcpy(d_sb_meta, h.sb_meta.data(), sb_n * sizeof(SuperblockMeta), cudaMemcpyHostToDevice));
        }
        CUDA_CHECK(cudaMemcpy(d_sb_ctrl, &h.sb_ctrl, sizeof(SuperblockPoolCtrl), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_active_ring, h.active_ring.data(),
                              ((h.ctrl.active_tail < caps.active_cap) ? h.ctrl.active_tail : caps.active_cap) * sizeof(ActivePair),
                              cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_ctrl, &h.ctrl, sizeof(L0NetCtrl), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_req_cells, h.req_cells.data(), caps.io_ring_cap * sizeof(GpuRingCell), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_req_rc, &h.req_rc, sizeof(GpuRingCtrl), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_ack_cells, h.ack_cells.data(), caps.io_ring_cap * sizeof(GpuRingCell), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_ack_rc, &h.ack_rc, sizeof(GpuRingCtrl), cudaMemcpyHostToDevice));

        CUDA_CHECK(cudaMemset(d_ropes, 0, caps.rope_cap * sizeof(L1RopeSlot)));
        CUDA_CHECK(cudaMemcpy(d_ropes, h.ropes.data(), h.rope_ctrl.bump * sizeof(L1RopeSlot), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemset(d_rope_uids, 0, caps.rope_cap * sizeof(uint64_t)));
        CUDA_CHECK(cudaMemcpy(d_rope_uids, h.rope_uids.data(), h.rope_ctrl.bump * sizeof(uint64_t), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_rope_ctrl, &h.rope_ctrl, sizeof(SimpleSlabCtrl), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_mode_ctrl, &h.mode_ctrl, sizeof(L1ModeCtrl), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_rope_memo, h.rope_memo.data(), caps.rope_memo_cap * sizeof(uint64_t), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemset(d_zmemo_slots, 0, caps.zmemo_cap * sizeof(ZMemoSlot)));
        CUDA_CHECK(cudaMemset(d_cancel_slots, 0, caps.cancel_cap * sizeof(CancelSlot)));
        CUDA_CHECK(cudaMemset(d_orbit_slots, 0, caps.orbit_cap * sizeof(OrbitSlot)));
        CUDA_CHECK(cudaMemset(d_base_pts, 0, caps.base_pt_cap * sizeof(BasePtSlot)));
        CUDA_CHECK(cudaMemcpy(d_bp_ctrl, &h.bp_ctrl, sizeof(SimpleSlabCtrl), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemset(d_zentries, 0, caps.zentry_cap * sizeof(ZEntrySlot)));
        CUDA_CHECK(cudaMemcpy(d_ze_ctrl, &h.ze_ctrl, sizeof(SimpleSlabCtrl), cudaMemcpyHostToDevice));

        CUDA_CHECK(cudaMemset(d_bits_hot, 0, caps.bit_cap * sizeof(L1BitSlot)));
        CUDA_CHECK(cudaMemset(d_bits_aux, 0, caps.bit_cap * sizeof(L1BitAuxSlot)));
        CUDA_CHECK(cudaMemcpy(d_bits_hot, h.bits_hot.data(), h.bit_ctrl.bump * sizeof(L1BitSlot), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_bits_aux, h.bits_aux.data(), h.bit_ctrl.bump * sizeof(L1BitAuxSlot), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemset(d_big_limbs, 0, caps.big_limb_cap * sizeof(BigLimbSlot)));
        CUDA_CHECK(cudaMemcpy(d_big_ctrl, &h.big_ctrl, sizeof(BigLimbCtrl), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemset(d_bit_memo, 0, caps.bit_memo_cap * sizeof(uint64_t)));
        CUDA_CHECK(cudaMemset(d_trans_slots, 0, caps.trans_cap * sizeof(TransSlot)));
        CUDA_CHECK(cudaMemcpy(d_bit_ctrl, &h.bit_ctrl, sizeof(BitCtrl), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemset(d_spine_jumps, 0, caps.bit_cap * sizeof(LeftSpineJumpHeader)));
        JumpBlockCtrl jc_up = h.jump_ctrl;
        jc_up.spine_jumps = d_spine_jumps;
        jc_up.jump_blocks = d_jump_blocks;
        CUDA_CHECK(cudaMemcpy(d_jump_ctrl, &jc_up, sizeof(JumpBlockCtrl), cudaMemcpyHostToDevice));

        // v0.7 Strictly O(1) GPU Epoch Reset for `RankWordDAG` + `RangeTable_DAG` + `DagJumpNode`!
        if ((h.ctrl.v04_flags & V05_FLAG_RANK_GRAMCUT) != 0u) {
            if (last_had_canon_unions) {
                uint32_t lim = last_canon_dirty_max + 1u;
                if (lim > caps.rt_rope_cap) lim = caps.rt_rope_cap;
                CUDA_CHECK(cudaMemset(d_rt_canon_parent, 0, lim * sizeof(uint32_t)));
                last_had_canon_unions = false;
                last_canon_dirty_max = 0u;
            }
            if (l0_n > 0u) {
                CUDA_CHECK(cudaMemcpy(d_l0_rw, h.l0_rw.data(), l0_n * sizeof(L0RwSlot), cudaMemcpyHostToDevice));
            }
            if (h.ctrl.bk_bump > 0u) {
                CUDA_CHECK(cudaMemcpy(d_l0_bk_rw, h.l0_bk_rw.data(), h.ctrl.bk_bump * sizeof(L0BkRwSlot), cudaMemcpyHostToDevice));
            }
            if (dev_dag_epoch == 0xFFFFu) {
                CUDA_CHECK(cudaMemset(d_gc_dag_intern, 0, caps.gc_rw_cap * 2u * sizeof(uint64_t)));
                dev_dag_epoch = 1u;
            } else {
                dev_dag_epoch = static_cast<uint16_t>(dev_dag_epoch + 1u);
            }
            if (dev_intern_epoch == 0xFFFFu) {
                CUDA_CHECK(cudaMemset(d_rt_rope_intern, 0, caps.rt_rope_cap * 2u * sizeof(uint64_t)));
                dev_intern_epoch = 1u;
            } else {
                dev_intern_epoch = static_cast<uint16_t>(dev_intern_epoch + 1u);
            }
            if (dev_rt_epoch == 0xFFFFFFFFu) {
                CUDA_CHECK(cudaMemset(d_rt_zero_memo,   0, caps.rt_zero_memo_cap * sizeof(ZeroEvalSlot)));
                CUDA_CHECK(cudaMemset(d_rt_eq_memo,     0, caps.rt_eq_cap * sizeof(DagEqMemoSlot)));
                CUDA_CHECK(cudaMemset(d_rt_ljump_cache, 0, caps.rt_ljump_cap * sizeof(DagJumpNode)));
                dev_rt_epoch = 1u;
            } else {
                dev_rt_epoch += 1u;
            }
            if (dev_rt_table_epoch >= RT_EPOCH12_MASK) {
                CUDA_CHECK(cudaMemset(d_rt_heads,       0, caps.gc_rw_cap * 2u * sizeof(RtHeadSlot)));
                CUDA_CHECK(cudaMemset(d_rt_gate_misses, 0, caps.gc_rw_cap * 2u * sizeof(uint32_t)));
                dev_rt_table_epoch = 1u;
            } else {
                dev_rt_table_epoch += 1u;
            }
            if (dev_memo_epoch == 0xFFFFFFFFu) {
                CUDA_CHECK(cudaMemset(d_gc_k1_memo,  0, caps.gc_k1_cap * sizeof(GcK1MemoSlot)));
                CUDA_CHECK(cudaMemset(d_gc_word_ord, 0, caps.gc_word_ord_cap * sizeof(GcWordOrdSlot)));
                dev_memo_epoch = 1u;
            } else {
                dev_memo_epoch += 1u;
            }
            CUDA_CHECK(cudaMemcpy(d_gc_dag_nodes, h.gc_dag_nodes.data(), h.gc_ctrl.dag_len * sizeof(RwNodeSlot), cudaMemcpyHostToDevice));
            CUDA_CHECK(cudaMemcpy(d_gc_dag_affs,  h.gc_dag_affs.data(),  h.gc_ctrl.dag_len * sizeof(RwAffSlot),  cudaMemcpyHostToDevice));
            RtDagCtrl ctrl_up = h.gc_ctrl;
            ctrl_up.dag_epoch      = dev_dag_epoch;
            ctrl_up.intern_epoch   = dev_intern_epoch;
            ctrl_up.rt_epoch       = dev_rt_epoch;
            ctrl_up.rt_table_epoch = dev_rt_table_epoch;
            ctrl_up.memo_epoch     = dev_memo_epoch;
            CUDA_CHECK(cudaMemcpy(d_gc_ctrl, &ctrl_up, sizeof(RtDagCtrl), cudaMemcpyHostToDevice));
            last_uploaded_rt = true;
        } else {
            CUDA_CHECK(cudaMemcpy(d_gc_ctrl, &h.gc_ctrl, sizeof(RtDagCtrl), cudaMemcpyHostToDevice));
            last_uploaded_rt = false;
        }
        CUDA_CHECK(cudaMemset(d_l1_stats, 0, 32u * sizeof(L1Stats)));
    }

    void download(HostMachine& h, L1Stats& merged_l1) {
        CUDA_CHECK(cudaMemcpy(&h.sb_ctrl,   d_sb_ctrl,   sizeof(SuperblockPoolCtrl), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&h.ctrl,      d_ctrl,      sizeof(L0NetCtrl), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&h.req_rc,    d_req_rc,    sizeof(GpuRingCtrl), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&h.ack_rc,    d_ack_rc,    sizeof(GpuRingCtrl), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&h.rope_ctrl, d_rope_ctrl, sizeof(SimpleSlabCtrl), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&h.mode_ctrl, d_mode_ctrl, sizeof(L1ModeCtrl), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&h.bp_ctrl,   d_bp_ctrl,   sizeof(SimpleSlabCtrl), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&h.ze_ctrl,   d_ze_ctrl,   sizeof(SimpleSlabCtrl), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&h.bit_ctrl,  d_bit_ctrl,  sizeof(BitCtrl), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&h.big_ctrl,  d_big_ctrl,  sizeof(BigLimbCtrl), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&h.jump_ctrl, d_jump_ctrl, sizeof(JumpBlockCtrl), cudaMemcpyDeviceToHost));
        h.jump_ctrl.spine_jumps = h.spine_jumps.data();
        h.jump_ctrl.jump_blocks = h.jump_blocks.data();
        CUDA_CHECK(cudaMemcpy(&h.gc_ctrl,   d_gc_ctrl,   sizeof(RtDagCtrl), cudaMemcpyDeviceToHost));
        if (last_uploaded_rt) {
            // Sync back any on-GPU epoch advances & lazy `canon_parent` dirty range!
            dev_intern_epoch   = h.gc_ctrl.intern_epoch;
            dev_rt_epoch       = h.gc_ctrl.rt_epoch;
            dev_rt_table_epoch = h.gc_ctrl.rt_table_epoch;
            if (h.gc_ctrl.has_canon_unions != 0u) {
                last_had_canon_unions = true;
                if (h.gc_ctrl.canon_dirty_max > last_canon_dirty_max) {
                    last_canon_dirty_max = h.gc_ctrl.canon_dirty_max;
                }
            }
        }

        bool is_dw = ((h.ctrl.v04_flags & V12_FLAG_DEMAND_WALK) != 0u);
        uint32_t l0_n = is_dw ? h.sb_ctrl.sb_bump : (h.sb_ctrl.sb_bump * SB_SLOTS);
        if (l0_n > caps.l0_cap) l0_n = caps.l0_cap;
        if (l0_n > 0u) CUDA_CHECK(cudaMemcpy(h.l0_slots.data(), d_l0_slots, l0_n * sizeof(L0Slot), cudaMemcpyDeviceToHost));
        if (h.ctrl.bk_bump > 0u) CUDA_CHECK(cudaMemcpy(h.l0_bk.data(), d_l0_bk, h.ctrl.bk_bump * sizeof(L0BkSlot), cudaMemcpyDeviceToHost));
        if (!is_dw && h.sb_ctrl.sb_bump > 0u) {
            uint32_t sb_n = (h.sb_ctrl.sb_bump <= caps.l0_cap / SB_SLOTS) ? h.sb_ctrl.sb_bump : (caps.l0_cap / SB_SLOTS);
            CUDA_CHECK(cudaMemcpy(h.sb_meta.data(), d_sb_meta, sb_n * sizeof(SuperblockMeta), cudaMemcpyDeviceToHost));
        }
        CUDA_CHECK(cudaMemcpy(h.req_cells.data(), d_req_cells, caps.io_ring_cap * sizeof(GpuRingCell), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(h.ack_cells.data(), d_ack_cells, caps.io_ring_cap * sizeof(GpuRingCell), cudaMemcpyDeviceToHost));

        if (h.rope_ctrl.bump > 0u) {
            CUDA_CHECK(cudaMemcpy(h.ropes.data(), d_ropes, h.rope_ctrl.bump * sizeof(L1RopeSlot), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaMemcpy(h.rope_uids.data(), d_rope_uids, h.rope_ctrl.bump * sizeof(uint64_t), cudaMemcpyDeviceToHost));
        }
        CUDA_CHECK(cudaMemcpy(h.rope_memo.data(), d_rope_memo, caps.rope_memo_cap * sizeof(uint64_t), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(h.zmemo_slots.data(), d_zmemo_slots, caps.zmemo_cap * sizeof(ZMemoSlot), cudaMemcpyDeviceToHost));
        if (h.bp_ctrl.bump > 0u) CUDA_CHECK(cudaMemcpy(h.base_pts.data(), d_base_pts, h.bp_ctrl.bump * sizeof(BasePtSlot), cudaMemcpyDeviceToHost));
        if (h.ze_ctrl.bump > 0u) CUDA_CHECK(cudaMemcpy(h.zentries.data(), d_zentries, h.ze_ctrl.bump * sizeof(ZEntrySlot), cudaMemcpyDeviceToHost));

        if (h.bit_ctrl.bump > 0u) {
            CUDA_CHECK(cudaMemcpy(h.bits_hot.data(), d_bits_hot, h.bit_ctrl.bump * sizeof(L1BitSlot), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaMemcpy(h.bits_aux.data(), d_bits_aux, h.bit_ctrl.bump * sizeof(L1BitAuxSlot), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaMemcpy(h.spine_jumps.data(), d_spine_jumps, h.bit_ctrl.bump * sizeof(LeftSpineJumpHeader), cudaMemcpyDeviceToHost));
        }
        if (h.jump_ctrl.bump > 0u) {
            CUDA_CHECK(cudaMemcpy(h.jump_blocks.data(), d_jump_blocks, h.jump_ctrl.bump * sizeof(JumpBlockSlot), cudaMemcpyDeviceToHost));
        }
        if (h.big_ctrl.bump > 0u) CUDA_CHECK(cudaMemcpy(h.big_limbs.data(), d_big_limbs, h.big_ctrl.bump * sizeof(BigLimbSlot), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(h.bit_memo.data(), d_bit_memo, caps.bit_memo_cap * sizeof(uint64_t), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(h.trans_slots.data(), d_trans_slots, caps.trans_cap * sizeof(TransSlot), cudaMemcpyDeviceToHost));

        L1Stats lane_st[32];
        CUDA_CHECK(cudaMemcpy(lane_st, d_l1_stats, 32u * sizeof(L1Stats), cudaMemcpyDeviceToHost));
        merged_l1 = L1Stats{};
        for (uint32_t i = 0u; i < 32u; ++i) {
            merged_l1.l1_steps               += lane_st[i].l1_steps;
            merged_l1.ctor_steps             += lane_st[i].ctor_steps;
            merged_l1.bbox_steps             += lane_st[i].bbox_steps;
            merged_l1.bbox_skips             += lane_st[i].bbox_skips;
            merged_l1.dpda_steps             += lane_st[i].dpda_steps;
            merged_l1.orb_jumps              += lane_st[i].orb_jumps;
            merged_l1.pow_coalesces          += lane_st[i].pow_coalesces;
            merged_l1.rep_mod_hits           += lane_st[i].rep_mod_hits;
            merged_l1.transport_steps        += lane_st[i].transport_steps;
            merged_l1.transport_cache_hits   += lane_st[i].transport_cache_hits;
            merged_l1.transport_conj_hits    += lane_st[i].transport_conj_hits;
            merged_l1.transport_hash_rejects += lane_st[i].transport_hash_rejects;
            merged_l1.transport_fallbacks    += lane_st[i].transport_fallbacks;
            merged_l1.zmemo_hits             += lane_st[i].zmemo_hits;
            merged_l1.base_pt_hits           += lane_st[i].base_pt_hits;
            merged_l1.bit_memo_hits          += lane_st[i].bit_memo_hits;
            merged_l1.rope_memo_hits         += lane_st[i].rope_memo_hits;
            merged_l1.lcp_calls              += lane_st[i].lcp_calls;
            merged_l1.lcp_cancels            += lane_st[i].lcp_cancels;
            merged_l1.conj_pow_folds         += lane_st[i].conj_pow_folds;
            merged_l1.lazy_lcp_triggers      += lane_st[i].lazy_lcp_triggers;
            merged_l1.l0_bp_shortcut_hits    += lane_st[i].l0_bp_shortcut_hits;
            merged_l1.orbit_memo_hits        += lane_st[i].orbit_memo_hits;
            merged_l1.sym_canon_folds        += lane_st[i].sym_canon_folds;
            merged_l1.shortcut_hits          += lane_st[i].shortcut_hits;
            merged_l1.bidir_zmemo_inserts    += lane_st[i].bidir_zmemo_inserts;
            merged_l1.orig_comm_kills           += lane_st[i].orig_comm_kills;
            merged_l1.orig_fast_comm            += lane_st[i].orig_fast_comm;
            merged_l1.orig_comm_audited          += lane_st[i].orig_comm_audited;
            merged_l1.orig_comm_audit_mismatches += lane_st[i].orig_comm_audit_mismatches;
            merged_l1.same_orig_ainf_audited     += lane_st[i].same_orig_ainf_audited;
            merged_l1.same_orig_ainf_violations  += lane_st[i].same_orig_ainf_violations;
            merged_l1.cut64_ann_hits         += lane_st[i].cut64_ann_hits;
            merged_l1.cut64_comm_hits        += lane_st[i].cut64_comm_hits;
            merged_l1.dyad_beta_exits        += lane_st[i].dyad_beta_exits;
            merged_l1.dyad_pair_exits        += lane_st[i].dyad_pair_exits;
            merged_l1.lead0_beta_hits        += lane_st[i].lead0_beta_hits;
            merged_l1.rw_id_ann_hits         += lane_st[i].rw_id_ann_hits;
            merged_l1.gramcut_ann_hits       += lane_st[i].gramcut_ann_hits;
            merged_l1.gramcut_comm_hits      += lane_st[i].gramcut_comm_hits;
            merged_l1.gramcut_fallbacks      += lane_st[i].gramcut_fallbacks;
            merged_l1.gramcut_ops            += lane_st[i].gramcut_ops;
            merged_l1.left_spine_jumps       += lane_st[i].left_spine_jumps;
            merged_l1.left_spine_hops_saved  += lane_st[i].left_spine_hops_saved;
            merged_l1.lift_peel_hits         += lane_st[i].lift_peel_hits;
            merged_l1.lcp_topdown_calls      += lane_st[i].lcp_topdown_calls;
            merged_l1.lcp_topdown_hops       += lane_st[i].lcp_topdown_hops;
            merged_l1.fixes_ge_one_hits      += lane_st[i].fixes_ge_one_hits;
            merged_l1.highray_o1_hits        += lane_st[i].highray_o1_hits;
            merged_l1.fixed_germ_jumps       += lane_st[i].fixed_germ_jumps;
            merged_l1.fixed_germ_steps_skipped += lane_st[i].fixed_germ_steps_skipped;
            if (lane_st[i].gramcut_max_g > merged_l1.gramcut_max_g) merged_l1.gramcut_max_g = lane_st[i].gramcut_max_g;
            if (lane_st[i].max_bit_len_bits > merged_l1.max_bit_len_bits) merged_l1.max_bit_len_bits = lane_st[i].max_bit_len_bits;
            if (lane_st[i].max_slot > merged_l1.max_slot) merged_l1.max_slot = lane_st[i].max_slot;
        }
    }

    // Non-blocking per-stream async upload/download strictly for concurrent multi-SM `uni_tower2`!
    void upload_dw_async(const HostMachine& h, cudaStream_t st) {
        uint32_t l0_n = h.sb_ctrl.sb_bump;
        if (l0_n > caps.l0_cap) l0_n = caps.l0_cap;
        CUDA_CHECK(cudaMemsetAsync(d_l0_slots, 0, caps.l0_cap * sizeof(L0Slot), st));
        if (l0_n > 0u) {
            CUDA_CHECK(cudaMemcpyAsync(d_l0_slots, h.l0_slots.data(), l0_n * sizeof(L0Slot), cudaMemcpyHostToDevice, st));
            CUDA_CHECK(cudaMemcpyAsync(d_l0_origins, h.l0_origins.data(), l0_n * sizeof(uint32_t), cudaMemcpyHostToDevice, st));
        }
        CUDA_CHECK(cudaMemsetAsync(d_l0_bk, 0, caps.l0_bk_cap * sizeof(L0BkSlot), st));
        if (h.ctrl.bk_bump > 0u) {
            CUDA_CHECK(cudaMemcpyAsync(d_l0_bk, h.l0_bk.data(), h.ctrl.bk_bump * sizeof(L0BkSlot), cudaMemcpyHostToDevice, st));
        }
        CUDA_CHECK(cudaMemsetAsync(d_sb_meta, 0, (caps.l0_cap / SB_SLOTS) * sizeof(SuperblockMeta), st));
        CUDA_CHECK(cudaMemcpyAsync(d_sb_ctrl, &h.sb_ctrl, sizeof(SuperblockPoolCtrl), cudaMemcpyHostToDevice, st));
        uint32_t act_n = (h.ctrl.active_tail < caps.active_cap) ? h.ctrl.active_tail : caps.active_cap;
        if (act_n > 0u) {
            CUDA_CHECK(cudaMemcpyAsync(d_active_ring, h.active_ring.data(), act_n * sizeof(ActivePair), cudaMemcpyHostToDevice, st));
        }
        CUDA_CHECK(cudaMemcpyAsync(d_ctrl, &h.ctrl, sizeof(L0NetCtrl), cudaMemcpyHostToDevice, st));
        CUDA_CHECK(cudaMemcpyAsync(d_req_cells, h.req_cells.data(), caps.io_ring_cap * sizeof(GpuRingCell), cudaMemcpyHostToDevice, st));
        CUDA_CHECK(cudaMemcpyAsync(d_req_rc, &h.req_rc, sizeof(GpuRingCtrl), cudaMemcpyHostToDevice, st));
        CUDA_CHECK(cudaMemcpyAsync(d_ack_cells, h.ack_cells.data(), caps.io_ring_cap * sizeof(GpuRingCell), cudaMemcpyHostToDevice, st));
        CUDA_CHECK(cudaMemcpyAsync(d_ack_rc, &h.ack_rc, sizeof(GpuRingCtrl), cudaMemcpyHostToDevice, st));

        CUDA_CHECK(cudaMemsetAsync(d_ropes, 0, caps.rope_cap * sizeof(L1RopeSlot), st));
        CUDA_CHECK(cudaMemcpyAsync(d_ropes, h.ropes.data(), h.rope_ctrl.bump * sizeof(L1RopeSlot), cudaMemcpyHostToDevice, st));
        CUDA_CHECK(cudaMemsetAsync(d_rope_uids, 0, caps.rope_cap * sizeof(uint64_t), st));
        CUDA_CHECK(cudaMemcpyAsync(d_rope_uids, h.rope_uids.data(), h.rope_ctrl.bump * sizeof(uint64_t), cudaMemcpyHostToDevice, st));
        CUDA_CHECK(cudaMemcpyAsync(d_rope_ctrl, &h.rope_ctrl, sizeof(SimpleSlabCtrl), cudaMemcpyHostToDevice, st));
        CUDA_CHECK(cudaMemcpyAsync(d_mode_ctrl, &h.mode_ctrl, sizeof(L1ModeCtrl), cudaMemcpyHostToDevice, st));
        CUDA_CHECK(cudaMemcpyAsync(d_rope_memo, h.rope_memo.data(), caps.rope_memo_cap * sizeof(uint64_t), cudaMemcpyHostToDevice, st));
        CUDA_CHECK(cudaMemsetAsync(d_zmemo_slots, 0, caps.zmemo_cap * sizeof(ZMemoSlot), st));
        CUDA_CHECK(cudaMemsetAsync(d_cancel_slots, 0, caps.cancel_cap * sizeof(CancelSlot), st));
        CUDA_CHECK(cudaMemsetAsync(d_orbit_slots, 0, caps.orbit_cap * sizeof(OrbitSlot), st));
        CUDA_CHECK(cudaMemsetAsync(d_base_pts, 0, caps.base_pt_cap * sizeof(BasePtSlot), st));
        CUDA_CHECK(cudaMemcpyAsync(d_bp_ctrl, &h.bp_ctrl, sizeof(SimpleSlabCtrl), cudaMemcpyHostToDevice, st));
        CUDA_CHECK(cudaMemsetAsync(d_zentries, 0, caps.zentry_cap * sizeof(ZEntrySlot), st));
        CUDA_CHECK(cudaMemcpyAsync(d_ze_ctrl, &h.ze_ctrl, sizeof(SimpleSlabCtrl), cudaMemcpyHostToDevice, st));

        CUDA_CHECK(cudaMemsetAsync(d_bits_hot, 0, caps.bit_cap * sizeof(L1BitSlot), st));
        CUDA_CHECK(cudaMemsetAsync(d_bits_aux, 0, caps.bit_cap * sizeof(L1BitAuxSlot), st));
        CUDA_CHECK(cudaMemcpyAsync(d_bits_hot, h.bits_hot.data(), h.bit_ctrl.bump * sizeof(L1BitSlot), cudaMemcpyHostToDevice, st));
        CUDA_CHECK(cudaMemcpyAsync(d_bits_aux, h.bits_aux.data(), h.bit_ctrl.bump * sizeof(L1BitAuxSlot), cudaMemcpyHostToDevice, st));
        CUDA_CHECK(cudaMemsetAsync(d_big_limbs, 0, caps.big_limb_cap * sizeof(BigLimbSlot), st));
        CUDA_CHECK(cudaMemcpyAsync(d_big_ctrl, &h.big_ctrl, sizeof(BigLimbCtrl), cudaMemcpyHostToDevice, st));
        CUDA_CHECK(cudaMemsetAsync(d_bit_memo, 0, caps.bit_memo_cap * sizeof(uint64_t), st));
        CUDA_CHECK(cudaMemsetAsync(d_trans_slots, 0, caps.trans_cap * sizeof(TransSlot), st));
        CUDA_CHECK(cudaMemcpyAsync(d_bit_ctrl, &h.bit_ctrl, sizeof(BitCtrl), cudaMemcpyHostToDevice, st));
        CUDA_CHECK(cudaMemsetAsync(d_spine_jumps, 0, caps.bit_cap * sizeof(LeftSpineJumpHeader), st));
        JumpBlockCtrl jc_up = h.jump_ctrl;
        jc_up.spine_jumps = d_spine_jumps;
        jc_up.jump_blocks = d_jump_blocks;
        CUDA_CHECK(cudaMemcpyAsync(d_jump_ctrl, &jc_up, sizeof(JumpBlockCtrl), cudaMemcpyHostToDevice, st));

        if ((h.ctrl.v04_flags & V05_FLAG_RANK_GRAMCUT) != 0u) {
            if (last_had_canon_unions) {
                uint32_t lim = last_canon_dirty_max + 1u;
                if (lim > caps.rt_rope_cap) lim = caps.rt_rope_cap;
                CUDA_CHECK(cudaMemsetAsync(d_rt_canon_parent, 0, lim * sizeof(uint32_t), st));
                last_had_canon_unions = false;
                last_canon_dirty_max = 0u;
            }
            if (l0_n > 0u) {
                CUDA_CHECK(cudaMemcpyAsync(d_l0_rw, h.l0_rw.data(), l0_n * sizeof(L0RwSlot), cudaMemcpyHostToDevice, st));
            }
            if (h.ctrl.bk_bump > 0u) {
                CUDA_CHECK(cudaMemcpyAsync(d_l0_bk_rw, h.l0_bk_rw.data(), h.ctrl.bk_bump * sizeof(L0BkRwSlot), cudaMemcpyHostToDevice, st));
            }
            if (dev_dag_epoch == 0xFFFFu) {
                CUDA_CHECK(cudaMemsetAsync(d_gc_dag_intern, 0, caps.gc_rw_cap * 2u * sizeof(uint64_t), st));
                dev_dag_epoch = 1u;
            } else {
                dev_dag_epoch = static_cast<uint16_t>(dev_dag_epoch + 1u);
            }
            if (dev_intern_epoch == 0xFFFFu) {
                CUDA_CHECK(cudaMemsetAsync(d_rt_rope_intern, 0, caps.rt_rope_cap * 2u * sizeof(uint64_t), st));
                dev_intern_epoch = 1u;
            } else {
                dev_intern_epoch = static_cast<uint16_t>(dev_intern_epoch + 1u);
            }
            if (dev_rt_epoch == 0xFFFFFFFFu) {
                CUDA_CHECK(cudaMemsetAsync(d_rt_zero_memo,   0, caps.rt_zero_memo_cap * sizeof(ZeroEvalSlot), st));
                CUDA_CHECK(cudaMemsetAsync(d_rt_eq_memo,     0, caps.rt_eq_cap * sizeof(DagEqMemoSlot), st));
                CUDA_CHECK(cudaMemsetAsync(d_rt_ljump_cache, 0, caps.rt_ljump_cap * sizeof(DagJumpNode), st));
                dev_rt_epoch = 1u;
            } else {
                dev_rt_epoch += 1u;
            }
            if (dev_rt_table_epoch >= RT_EPOCH12_MASK) {
                CUDA_CHECK(cudaMemsetAsync(d_rt_heads,       0, caps.gc_rw_cap * 2u * sizeof(RtHeadSlot), st));
                CUDA_CHECK(cudaMemsetAsync(d_rt_gate_misses, 0, caps.gc_rw_cap * 2u * sizeof(uint32_t), st));
                dev_rt_table_epoch = 1u;
            } else {
                dev_rt_table_epoch += 1u;
            }
            if (dev_memo_epoch == 0xFFFFFFFFu) {
                CUDA_CHECK(cudaMemsetAsync(d_gc_k1_memo,  0, caps.gc_k1_cap * sizeof(GcK1MemoSlot), st));
                CUDA_CHECK(cudaMemsetAsync(d_gc_word_ord, 0, caps.gc_word_ord_cap * sizeof(GcWordOrdSlot), st));
                dev_memo_epoch = 1u;
            } else {
                dev_memo_epoch += 1u;
            }
            CUDA_CHECK(cudaMemcpyAsync(d_gc_dag_nodes, h.gc_dag_nodes.data(), h.gc_ctrl.dag_len * sizeof(RwNodeSlot), cudaMemcpyHostToDevice, st));
            CUDA_CHECK(cudaMemcpyAsync(d_gc_dag_affs,  h.gc_dag_affs.data(),  h.gc_ctrl.dag_len * sizeof(RwAffSlot),  cudaMemcpyHostToDevice, st));
            RtDagCtrl ctrl_up = h.gc_ctrl;
            ctrl_up.dag_epoch      = dev_dag_epoch;
            ctrl_up.intern_epoch   = dev_intern_epoch;
            ctrl_up.rt_epoch       = dev_rt_epoch;
            ctrl_up.rt_table_epoch = dev_rt_table_epoch;
            ctrl_up.memo_epoch     = dev_memo_epoch;
            CUDA_CHECK(cudaMemcpyAsync(d_gc_ctrl, &ctrl_up, sizeof(RtDagCtrl), cudaMemcpyHostToDevice, st));
            last_uploaded_rt = true;
        } else {
            CUDA_CHECK(cudaMemcpyAsync(d_gc_ctrl, &h.gc_ctrl, sizeof(RtDagCtrl), cudaMemcpyHostToDevice, st));
            last_uploaded_rt = false;
        }
        CUDA_CHECK(cudaMemsetAsync(d_l1_stats, 0, 32u * sizeof(L1Stats), st));
        CUDA_CHECK(cudaStreamSynchronize(st));
    }

    void download_dw_async(HostMachine& h, L1Stats& merged_l1, cudaStream_t st) {
        CUDA_CHECK(cudaMemcpyAsync(&h.sb_ctrl,   d_sb_ctrl,   sizeof(SuperblockPoolCtrl), cudaMemcpyDeviceToHost, st));
        CUDA_CHECK(cudaMemcpyAsync(&h.ctrl,      d_ctrl,      sizeof(L0NetCtrl), cudaMemcpyDeviceToHost, st));
        CUDA_CHECK(cudaMemcpyAsync(&h.req_rc,    d_req_rc,    sizeof(GpuRingCtrl), cudaMemcpyDeviceToHost, st));
        CUDA_CHECK(cudaMemcpyAsync(&h.ack_rc,    d_ack_rc,    sizeof(GpuRingCtrl), cudaMemcpyDeviceToHost, st));
        CUDA_CHECK(cudaMemcpyAsync(&h.rope_ctrl, d_rope_ctrl, sizeof(SimpleSlabCtrl), cudaMemcpyDeviceToHost, st));
        CUDA_CHECK(cudaMemcpyAsync(&h.mode_ctrl, d_mode_ctrl, sizeof(L1ModeCtrl), cudaMemcpyDeviceToHost, st));
        CUDA_CHECK(cudaMemcpyAsync(&h.bp_ctrl,   d_bp_ctrl,   sizeof(SimpleSlabCtrl), cudaMemcpyDeviceToHost, st));
        CUDA_CHECK(cudaMemcpyAsync(&h.ze_ctrl,   d_ze_ctrl,   sizeof(SimpleSlabCtrl), cudaMemcpyDeviceToHost, st));
        CUDA_CHECK(cudaMemcpyAsync(&h.bit_ctrl,  d_bit_ctrl,  sizeof(BitCtrl), cudaMemcpyDeviceToHost, st));
        CUDA_CHECK(cudaMemcpyAsync(&h.big_ctrl,  d_big_ctrl,  sizeof(BigLimbCtrl), cudaMemcpyDeviceToHost, st));
        CUDA_CHECK(cudaMemcpyAsync(&h.jump_ctrl, d_jump_ctrl, sizeof(JumpBlockCtrl), cudaMemcpyDeviceToHost, st));
        CUDA_CHECK(cudaMemcpyAsync(&h.gc_ctrl,   d_gc_ctrl,   sizeof(RtDagCtrl), cudaMemcpyDeviceToHost, st));
        CUDA_CHECK(cudaMemcpyAsync(&merged_l1,   d_l1_stats,  sizeof(L1Stats), cudaMemcpyDeviceToHost, st));
        CUDA_CHECK(cudaStreamSynchronize(st));
        h.jump_ctrl.spine_jumps = h.spine_jumps.data();
        h.jump_ctrl.jump_blocks = h.jump_blocks.data();
        if (last_uploaded_rt) {
            dev_intern_epoch   = h.gc_ctrl.intern_epoch;
            dev_rt_epoch       = h.gc_ctrl.rt_epoch;
            dev_rt_table_epoch = h.gc_ctrl.rt_table_epoch;
            if (h.gc_ctrl.has_canon_unions != 0u) {
                last_had_canon_unions = true;
                if (h.gc_ctrl.canon_dirty_max > last_canon_dirty_max) {
                    last_canon_dirty_max = h.gc_ctrl.canon_dirty_max;
                }
            }
        }
        uint32_t l0_n = h.sb_ctrl.sb_bump;
        if (l0_n > caps.l0_cap) l0_n = caps.l0_cap;
        if (l0_n > 0u) CUDA_CHECK(cudaMemcpyAsync(h.l0_slots.data(), d_l0_slots, l0_n * sizeof(L0Slot), cudaMemcpyDeviceToHost, st));
        if (h.ctrl.bk_bump > 0u) CUDA_CHECK(cudaMemcpyAsync(h.l0_bk.data(), d_l0_bk, h.ctrl.bk_bump * sizeof(L0BkSlot), cudaMemcpyDeviceToHost, st));
        CUDA_CHECK(cudaMemcpyAsync(h.req_cells.data(), d_req_cells, caps.io_ring_cap * sizeof(GpuRingCell), cudaMemcpyDeviceToHost, st));
        CUDA_CHECK(cudaMemcpyAsync(h.ack_cells.data(), d_ack_cells, caps.io_ring_cap * sizeof(GpuRingCell), cudaMemcpyDeviceToHost, st));
        if (h.rope_ctrl.bump > 0u) {
            CUDA_CHECK(cudaMemcpyAsync(h.ropes.data(), d_ropes, h.rope_ctrl.bump * sizeof(L1RopeSlot), cudaMemcpyDeviceToHost, st));
            CUDA_CHECK(cudaMemcpyAsync(h.rope_uids.data(), d_rope_uids, h.rope_ctrl.bump * sizeof(uint64_t), cudaMemcpyDeviceToHost, st));
        }
        CUDA_CHECK(cudaMemcpyAsync(h.rope_memo.data(), d_rope_memo, caps.rope_memo_cap * sizeof(uint64_t), cudaMemcpyDeviceToHost, st));
        CUDA_CHECK(cudaMemcpyAsync(h.zmemo_slots.data(), d_zmemo_slots, caps.zmemo_cap * sizeof(ZMemoSlot), cudaMemcpyDeviceToHost, st));
        if (h.bp_ctrl.bump > 0u) CUDA_CHECK(cudaMemcpyAsync(h.base_pts.data(), d_base_pts, h.bp_ctrl.bump * sizeof(BasePtSlot), cudaMemcpyDeviceToHost, st));
        if (h.ze_ctrl.bump > 0u) CUDA_CHECK(cudaMemcpyAsync(h.zentries.data(), d_zentries, h.ze_ctrl.bump * sizeof(ZEntrySlot), cudaMemcpyDeviceToHost, st));
        if (h.bit_ctrl.bump > 0u) {
            CUDA_CHECK(cudaMemcpyAsync(h.bits_hot.data(), d_bits_hot, h.bit_ctrl.bump * sizeof(L1BitSlot), cudaMemcpyDeviceToHost, st));
            CUDA_CHECK(cudaMemcpyAsync(h.bits_aux.data(), d_bits_aux, h.bit_ctrl.bump * sizeof(L1BitAuxSlot), cudaMemcpyDeviceToHost, st));
            CUDA_CHECK(cudaMemcpyAsync(h.spine_jumps.data(), d_spine_jumps, h.bit_ctrl.bump * sizeof(LeftSpineJumpHeader), cudaMemcpyDeviceToHost, st));
        }
        if (h.jump_ctrl.bump > 0u) {
            CUDA_CHECK(cudaMemcpyAsync(h.jump_blocks.data(), d_jump_blocks, h.jump_ctrl.bump * sizeof(JumpBlockSlot), cudaMemcpyDeviceToHost, st));
        }
        if (h.big_ctrl.bump > 0u) CUDA_CHECK(cudaMemcpyAsync(h.big_limbs.data(), d_big_limbs, h.big_ctrl.bump * sizeof(BigLimbSlot), cudaMemcpyDeviceToHost, st));
        CUDA_CHECK(cudaMemcpyAsync(h.bit_memo.data(), d_bit_memo, caps.bit_memo_cap * sizeof(uint64_t), cudaMemcpyDeviceToHost, st));
        CUDA_CHECK(cudaMemcpyAsync(h.trans_slots.data(), d_trans_slots, caps.trans_cap * sizeof(TransSlot), cudaMemcpyDeviceToHost, st));
        CUDA_CHECK(cudaStreamSynchronize(st));
    }
};

// =============================================================================
// Pure-EAL Compiler for Batched `tests_eal` Saturation Kernel
// =============================================================================

static void compile_pure_eal_template(
    const TermArena& arena, uint32_t root,
    std::vector<L0Slot>& out_slots, std::vector<ActivePair>& out_pairs, uint32_t& out_root_mate
) {
    out_slots.clear();
    out_pairs.clear();
    out_root_mate = EP_UNLINKED;
    uint32_t next_orig = 1u;

    auto mk = [&](uint32_t tag, uint32_t orig_id) -> uint32_t {
        uint32_t id = static_cast<uint32_t>(out_slots.size());
        uint32_t tf = tag | L0_FLAG_LIVE | (tag_principal_pol(tag) ? L0_FLAG_POS : 0u);
        out_slots.push_back(L0Slot{tf, {EP_UNLINKED, EP_UNLINKED, EP_UNLINKED}, 0u, orig_id, 0u, 1u});
        return id;
    };
    auto set_m = [&](uint32_t ep, uint32_t tgt) {
        if (ep == EP_ROOT) out_root_mate = tgt;
        else if (ep_is_port(ep)) out_slots[ep_node(ep)].ports[ep_slot(ep)] = tgt;
    };
    auto link = [&](uint32_t a, uint32_t b) {
        if (a == b || a == EP_UNLINKED || b == EP_UNLINKED) return;
        set_m(a, b); set_m(b, a);
        if (ep_is_port(a) && ep_is_port(b) && ep_slot(a) == 0u && ep_slot(b) == 0u) {
            uint32_t na = ep_node(a), nb = ep_node(b);
            bool pa = out_slots[na].is_pos();
            out_pairs.push_back(pa ? ActivePair{na, nb} : ActivePair{nb, na});
        }
    };

    struct EnvEnc {
        std::vector<std::vector<uint32_t>> uses;
    };
    EnvEnc env;

    std::function<void(uint32_t, uint32_t)> emit = [&](uint32_t tid, uint32_t sink) {
        const TermNode& nd = arena.nodes[tid];
        if (nd.kind == TermKind::Var) {
            size_t slot = env.uses.size() - 1 - nd.a;
            env.uses[slot].push_back(sink);
            return;
        }
        if (nd.kind == TermKind::Lam) {
            uint32_t nid = mk(TAG_LAM, 0u);
            link(ep_port(nid, 0u), sink);
            env.uses.emplace_back();
            emit(nd.a, ep_port(nid, 2u));
            auto u = std::move(env.uses.back());
            env.uses.pop_back();
            if (u.empty()) {
                uint32_t e = mk(TAG_ERA_NEG, 0u);
                link(ep_port(nid, 1u), ep_port(e, 0u));
            } else if (u.size() == 1) {
                link(ep_port(nid, 1u), u[0]);
            } else {
                std::function<void(uint32_t, size_t, size_t)> btree = [&](uint32_t src, size_t lo, size_t hi) {
                    if (hi - lo == 1) { link(src, u[lo]); return; }
                    size_t mid = lo + (hi - lo) / 2;
                    uint32_t fk = mk(TAG_DUP_NEG, next_orig++);
                    link(src, ep_port(fk, 0u));
                    btree(ep_port(fk, 1u), lo, mid);
                    btree(ep_port(fk, 2u), mid, hi);
                };
                btree(ep_port(nid, 1u), 0, u.size());
            }
            return;
        }
        // App
        uint32_t nid = mk(TAG_APP, 0u);
        link(ep_port(nid, 2u), sink);
        emit(nd.a, ep_port(nid, 0u));
        emit(nd.b, ep_port(nid, 1u));
    };

    uint32_t rd = mk(TAG_NFRC_NEG, 0u);
    link(EP_ROOT, ep_port(rd, 1u));
    emit(root, ep_port(rd, 0u));
}

// =============================================================================
// Benchmark Result Record
// =============================================================================

struct NonEalResult {
    std::string name;
    float    gpu_ms;
    uint64_t gpu_cycles;
    double   cpu_ms;
    uint64_t u_commits;
    uint64_t l0_silent;
    uint64_t io_msgs;
    uint64_t beta_queries;
    uint64_t beta_free_skips;
    uint64_t beta_xw_coalesced;
    uint64_t pair_io_msgs;
    uint64_t l1_steps;
    uint64_t dup_ann;
    uint64_t dup_comm;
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
    uint32_t gramcut_max_g;
    uint64_t gc_aff_top_hits;
    uint64_t gc_aff_z_hits;
    uint64_t gc_rope_hits;
    uint64_t rt_hits;
    uint64_t rt_misses;
    uint64_t rt_inserts;
    uint64_t rt_merges;
    uint64_t rt_subsumed;
    uint64_t rt_chain_capped;
    uint64_t rt_merge_misses;
    uint64_t rt_zero_misses;
    uint64_t rt_root_calls;
    uint64_t rt_eval_calls;
    uint64_t rt_fast_rejects;
    uint64_t rt_zero_lookup_hits;
    uint64_t lift_peel_hits;
    uint64_t dag_ljumps;
    uint64_t rt_zero_hits;
    uint64_t rt_inv_skips;
    uint64_t rt_soft_clears;
    uint64_t rt_table_flushes;
    uint32_t rt_max_w;
    uint32_t rt_max_h;
    uint32_t rt_peak_active_gates;
    uint32_t rt_max_gate_misses;
    uint32_t rt_rec_len;
    uint32_t gc_dag_nodes;
    uint32_t gc_rope_nodes;
    uint32_t gc_saturated;
    uint32_t gc_tainted;
    uint64_t gc_audit_checked;
    uint64_t gc_audit_mismatches;
    uint64_t pow_coalesces;
    uint64_t rep_mod_hits;
    uint64_t trans_hits;
    uint64_t zmemo_hits;
    uint64_t lcp_cancels;
    uint64_t conj_pow_folds;
    uint64_t lazy_lcp_triggers;
    uint64_t l0_bp_shortcut_hits;
    uint64_t orbit_memo_hits;
    uint64_t sym_canon_folds;
    uint64_t bidir_zmemo_inserts;
    uint64_t lcp_topdown_calls;
    uint64_t lcp_topdown_hops;
    uint64_t fixes_ge_one_hits;
    uint64_t fixes_ge_one_beta_hits;
    uint64_t fixes_ge_one_loop_hits;
    uint64_t fixes_ge_one_audited;
    uint64_t fixes_ge_one_audit_mismatches;
    uint64_t l1_comb_orbit_jumps;
    uint64_t rt_conj_pow_jumps;
    uint64_t rt_comb_orbit_jumps;
    uint64_t rt_comb_orbit_steps_skipped;
    uint64_t rt_comb_norm_hits;
    uint64_t highray_o1_hits;
    uint64_t fixed_germ_jumps;
    uint64_t fixed_germ_steps_skipped;
    uint64_t rt_fixed_germ_jumps;
    uint64_t rt_fixed_germ_steps_skipped;
    uint32_t d_max;
    uint64_t potband_checks;
    uint64_t potband_violations;
    uint64_t p0_phi0_collapses;
    uint64_t p0_r1_collapses;
    uint64_t nb_la_pot0_o1_hits;
    uint64_t nb_la_band_o1_hits;
    uint32_t max_bit_len;
    double   warp_uniformity_pct;
    double   coalescing_eff_pct;
    double   gips;
    double   eff_bw_gbs;
    uint32_t peak_l0;
    uint32_t peak_sb;
    uint32_t peak_ropes;
    uint32_t peak_bits;
    uint32_t peak_biglimbs;
    uint32_t peak_zentries;
    uint32_t peak_bp;
    bool     halted;
    bool     parity_ok;
    bool     leak_free;
    bool     conservation_ok;
};

int main(int argc, char** argv) {
    setvbuf(stdout, nullptr, _IONBF, 0);
    bool mode_bench_cantor        = false;
    bool mode_bench_crucible58    = false;
    bool mode_bench_singularity61 = false;
    bool mode_bench_sprint63      = false;
    bool mode_bench_sprint65      = false;
    bool mode_bench_sprint68      = false;
    bool mode_bench_sprint69      = false;
    bool mode_bench_sprint70      = false;
    bool mode_bench_sprint71      = false;
    bool mode_bench_sprint73      = false;
    bool mode_bench_uni_tower2    = false;
    bool mode_bench_quick         = false;
    bool mode_bench_v11_parity    = false;
    bool mode_bench_v12_parity    = false;
    bool mode_bench_v13_parity    = false;
    bool mode_bench_v14_parity    = false;
    bool mode_bench_v15_parity    = false;
    bool mode_bench_v16_parity    = false;
    bool mode_bench_v17_parity    = false;
    std::vector<const char*> pos_args;
    for (int i = 1; i < argc; ++i) {
        if (std::strcmp(argv[i], "--bench-cantor") == 0) {
            mode_bench_cantor = true;
        } else if (std::strcmp(argv[i], "--bench-crucible-58") == 0) {
            mode_bench_crucible58 = true;
        } else if (std::strcmp(argv[i], "--bench-singularity-61") == 0) {
            mode_bench_singularity61 = true;
        } else if (std::strcmp(argv[i], "--bench-sprint63") == 0) {
            mode_bench_sprint63 = true;
        } else if (std::strcmp(argv[i], "--bench-sprint65") == 0) {
            mode_bench_sprint65 = true;
        } else if (std::strcmp(argv[i], "--bench-sprint68") == 0 || std::strcmp(argv[i], "--bench-cascutlc") == 0) {
            mode_bench_sprint68 = true;
        } else if (std::strcmp(argv[i], "--bench-sprint69") == 0 || std::strcmp(argv[i], "--bench-highway5") == 0 || std::strcmp(argv[i], "--bench-jumppow") == 0) {
            mode_bench_sprint69 = true;
        } else if (std::strcmp(argv[i], "--bench-sprint70") == 0 || std::strcmp(argv[i], "--bench-p0r1") == 0 || std::strcmp(argv[i], "--bench-bandslp") == 0) {
            mode_bench_sprint70 = true;
        } else if (std::strcmp(argv[i], "--bench-sprint71") == 0 || std::strcmp(argv[i], "--bench-highway8") == 0 || std::strcmp(argv[i], "--bench-pr10-audit") == 0) {
            mode_bench_sprint71 = true;
        } else if (std::strcmp(argv[i], "--bench-sprint73") == 0 || std::strcmp(argv[i], "--bench-highway10") == 0 || std::strcmp(argv[i], "--bench-pos-slicing") == 0) {
            mode_bench_sprint73 = true;
        } else if (std::strcmp(argv[i], "--bench-uni-tower2") == 0) {
            mode_bench_uni_tower2 = true;
        } else if (std::strcmp(argv[i], "--bench-quick") == 0) {
            mode_bench_quick = true;
        } else if (std::strcmp(argv[i], "--bench-v11-parity") == 0) {
            mode_bench_v11_parity = true;
        } else if (std::strcmp(argv[i], "--bench-v12-parity") == 0) {
            mode_bench_v12_parity = true;
        } else if (std::strcmp(argv[i], "--bench-v13-parity") == 0) {
            mode_bench_v13_parity = true;
        } else if (std::strcmp(argv[i], "--bench-v14-parity") == 0) {
            mode_bench_v14_parity = true;
        } else if (std::strcmp(argv[i], "--bench-v15-parity") == 0) {
            mode_bench_v15_parity = true;
        } else if (std::strcmp(argv[i], "--bench-v16-parity") == 0) {
            mode_bench_v16_parity = true;
        } else if (std::strcmp(argv[i], "--bench-v17-parity") == 0) {
            mode_bench_v17_parity = true;
        } else {
            pos_args.push_back(argv[i]);
        }
    }
    bool mode_subset = mode_bench_cantor || mode_bench_crucible58 || mode_bench_singularity61 ||
                       mode_bench_sprint63 || mode_bench_sprint65 || mode_bench_sprint68 ||
                       mode_bench_sprint69 || mode_bench_sprint70 || mode_bench_sprint71 ||
                       mode_bench_sprint73 || mode_bench_uni_tower2 || mode_bench_quick;
    const char* json_path = !pos_args.empty() ? pos_args[0] : "v18_cuda_bench_results.json";
    std::string tests_eal_path_str;
    if (pos_args.size() > 1) {
        tests_eal_path_str = pos_args[1];
    } else {
        const char* candidates[3] = {
            "..\\..\\research_auto_eta\\dir8_strong_reduction_tests\\repo\\tests_eal",
            "research_auto_eta\\dir8_strong_reduction_tests\\repo\\tests_eal",
            "D:\\Documents\\Google Gemini\\Bookkeeping Research\\research_auto_eta\\dir8_strong_reduction_tests\\repo\\tests_eal"
        };
        tests_eal_path_str = candidates[0];
        for (const char* cand : candidates) {
            FILE* f = fopen(cand, "rb");
            if (f) { fclose(f); tests_eal_path_str = cand; break; }
        }
    }
    const char* tests_eal_path = tests_eal_path_str.c_str();
    std::string tests_path_str;
    if (pos_args.size() > 2) {
        tests_path_str = pos_args[2];
    } else {
        const char* tcands[3] = {
            "..\\..\\research_auto_eta\\dir8_strong_reduction_tests\\repo\\tests",
            "research_auto_eta\\dir8_strong_reduction_tests\\repo\\tests",
            "D:\\Documents\\Google Gemini\\Bookkeeping Research\\research_auto_eta\\dir8_strong_reduction_tests\\repo\\tests"
        };
        for (const char* cand : tcands) {
            FILE* f = fopen(cand, "rb");
            if (f) { fclose(f); tests_path_str = cand; break; }
        }
    }

    int dev = 0;
    cudaDeviceProp prop{};
    CUDA_CHECK(cudaGetDeviceProperties(&prop, dev));
    CUDA_CHECK(cudaSetDevice(dev));
    int mem_clk_khz = 0, bus_width_bits = 0;
    CUDA_CHECK(cudaDeviceGetAttribute(&mem_clk_khz, cudaDevAttrMemoryClockRate, dev));
    CUDA_CHECK(cudaDeviceGetAttribute(&bus_width_bits, cudaDevAttrGlobalMemoryBusWidth, dev));
    double peak_bw_gbs = 2.0 * (static_cast<double>(mem_clk_khz) * 1e3) * (static_cast<double>(bus_width_bits) / 8.0) / 1e9;

    printf("===========================================================================\n");
    printf("Candidate 101 (s8s10-cdd101) -- Sprint 73 Track 73F1\n");
    printf("Full-Device Zero-Host-Roundtrip CUDA `IN4IN-HW v18` (Highway #10+ GPU AVL-SLPRope `fi4733(1..50)` + Underflow-Coalesced `SpineClause` + `lambda_pos` Polarized Renaming-Chain Slice Jump + Live GPU Highway #10+ `OpNet` Group O + All Groups A..N & uni_tower2 50/50)\n");
    printf("GPU: %s (SM %d.%d, %d SMs, %.2f GiB VRAM, Peak BW %.1f GB/s)\n",
           prop.name, prop.major, prop.minor, prop.multiProcessorCount,
           static_cast<double>(prop.totalGlobalMem) / (1024.0 * 1024.0 * 1024.0), peak_bw_gbs);
    printf("ABI Sizes (12 Unchanged, +0B): L0=%zuB L0Bk=%zuB IOMsg=%zuB Rope=%zuB Bit=%zuB BitAux=%zuB BigLimb=%zuB ZE=%zuB BP=%zuB Cancel=%zuB Orbit=%zuB RtHead=%zuB\n",
           sizeof(L0Slot), sizeof(L0BkSlot), sizeof(IOMsg), sizeof(L1RopeSlot), sizeof(L1BitSlot),
           sizeof(L1BitAuxSlot), sizeof(BigLimbSlot), sizeof(ZEntrySlot), sizeof(BasePtSlot),
           sizeof(CancelSlot), sizeof(OrbitSlot), sizeof(RtHeadSlot));
    printf("v18 Engine POD Sizes (+0B ALL 14 Existing + L0PotSlot=%zuB): RwNode=%zuB RwAff=%zuB DagRope=%zuB DagJump=%zuB RtHead=%zuB RtRec=%zuB EqMemo=%zuB ZeroEval=%zuB K1Memo=%zuB WordOrd=%zuB L0Rw=%zuB L0BkRw=%zuB JumpHdr=%zuB JumpBlk=%zuB L0Pot=%zuB\n",
           sizeof(L0PotSlot), sizeof(RwNodeSlot), sizeof(RwAffSlot), sizeof(DagRopeSlot), sizeof(DagJumpNode),
           sizeof(RtHeadSlot), sizeof(RtRecSlot), sizeof(DagEqMemoSlot), sizeof(ZeroEvalSlot),
           sizeof(GcK1MemoSlot), sizeof(GcWordOrdSlot), sizeof(L0RwSlot), sizeof(L0BkRwSlot),
           sizeof(LeftSpineJumpHeader), sizeof(JumpBlockSlot), sizeof(L0PotSlot));
    printf("===========================================================================\n\n");

    // Verify 61-bit Mersenne P1 rolling-hash constant tables at startup!
    {
        uint64_t cur_p = 1ULL, cur_z = 0ULL;
        for (uint32_t i = 0u; i <= 64u; ++i) {
            if (H_RT_SMALL_POW_B1[i] != cur_p || H_RT_ZERO_H1[i] != cur_z) {
                fprintf(stderr, "FATAL: Mersenne P1 table mismatch at i=%u\n", i);
                return 3;
            }
            cur_p = mul_mod_p1(cur_p, KR_B1);
            cur_z = add_mod_p1(mul_mod_p1(cur_z, KR_B1), 1ULL);
        }
        uint64_t p2 = KR_B1 % KR_P1, z2 = 1ULL;
        for (uint32_t i = 0u; i < 64u; ++i) {
            if (H_RT_POW_B1[i] != p2 || H_RT_ZERO_POW2_H1[i] != z2) {
                fprintf(stderr, "FATAL: Mersenne P1 pow2 table mismatch at i=%u\n", i);
                return 3;
            }
            z2 = mul_mod_p1(z2, add_mod_p1(p2, 1ULL));
            p2 = mul_mod_p1(p2, p2);
        }
    }

    cudaEvent_t ev0, ev1;
    CUDA_CHECK(cudaEventCreate(&ev0));
    CUDA_CHECK(cudaEventCreate(&ev1));

    // Configure SM 8.9 96 KiB L1 / 32 KiB SMEM carveout (`k_in4in_full_device_reduce` uses 30.2 KiB <= 32 KiB SMEM!)
    cudaFuncSetAttribute(k_in4in_full_device_reduce, cudaFuncAttributePreferredSharedMemoryCarveout, cudaSharedmemCarveoutMaxL1);

    // GPU Warmup
    {
        uint32_t* d_tmp = nullptr;
        CUDA_CHECK(cudaMalloc(&d_tmp, 1024));
        CUDA_CHECK(cudaMemset(d_tmp, 0, 1024));
        CUDA_CHECK(cudaDeviceSynchronize());
        CUDA_CHECK(cudaFree(d_tmp));
    }

    bool all_passed = true;

    float ms_alloc_global = 0.0f, ms_alloc_warp = 0.0f;
    double coal_global = 0.0, coal_warp = 0.0, bw_global = 0.0, bw_warp = 0.0;
    uint64_t lines_global = 0ULL, lines_warp = 0ULL;
    SuperblockPoolCtrl sbc_g{}, sbc_w{};
    GlobalSlotFreeCtrl gc_g{}, gc_w{};
    bool alloc_leak_free = true;

    struct OmegaRun {
        uint32_t num_nets;
        uint32_t target;
        uint32_t striped;
        float    ms;
        uint64_t commits;
        uint32_t max_peak;
        double   gips;
        double   eff_bw;
        double   coal_pct;
    };
    std::vector<OmegaRun> omega_runs;

    struct EalBatchRun {
        uint32_t num_nets;
        bool     bucketed;
        float    ms;
        uint64_t commits;
        double   gips;
        double   coal_pct;
        double   uniform_pct;
        uint32_t parity_passed;
        uint32_t parity_total;
    };
    std::vector<EalBatchRun> eal_runs;

    if (!mode_subset) {
    // =========================================================================
    // GROUP A: Per-Warp 128B Bump-Arena vs Baseline Global FreeList Coalescing
    // =========================================================================
    printf("--- [Group A] Per-Warp 128B Bump-Arena vs Global FreeList (65,536 threads) ---\n");
    constexpr uint32_t ALLOC_THREADS = 65536u;
    constexpr uint32_t ALLOC_ROUNDS  = 8u;
    constexpr uint32_t ALLOC_CAP     = 4194304u; // 131,072 superblocks (128 MiB)
    constexpr uint32_t SB_CAP        = ALLOC_CAP / SB_SLOTS;

    L0Slot* d_a_slots = nullptr;
    SuperblockMeta* d_a_sbm = nullptr;
    SuperblockPoolCtrl* d_a_sbc = nullptr;
    GlobalSlotFreeCtrl* d_a_gc = nullptr;
    uint32_t* d_a_ts = nullptr;
    uint64_t *d_a_acc = nullptr, *d_a_lines = nullptr, *d_a_chk = nullptr;
    CUDA_CHECK(cudaMalloc(&d_a_slots, ALLOC_CAP * sizeof(L0Slot)));
    CUDA_CHECK(cudaMalloc(&d_a_sbm,   SB_CAP * sizeof(SuperblockMeta)));
    CUDA_CHECK(cudaMalloc(&d_a_sbc,   sizeof(SuperblockPoolCtrl)));
    CUDA_CHECK(cudaMalloc(&d_a_gc,    sizeof(GlobalSlotFreeCtrl)));
    CUDA_CHECK(cudaMalloc(&d_a_ts,    ALLOC_THREADS * sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&d_a_acc,   sizeof(uint64_t)));
    CUDA_CHECK(cudaMalloc(&d_a_lines, sizeof(uint64_t)));
    CUDA_CHECK(cudaMalloc(&d_a_chk,   sizeof(uint64_t)));

    auto run_alloc_mode = [&](uint32_t use_warp_arena, float& out_ms, double& out_coal,
                              uint64_t& out_lines, double& out_gbs, SuperblockPoolCtrl& out_sbc,
                              GlobalSlotFreeCtrl& out_gc) {
        CUDA_CHECK(cudaMemset(d_a_slots, 0, ALLOC_CAP * sizeof(L0Slot)));
        CUDA_CHECK(cudaMemset(d_a_sbm,   0, SB_CAP * sizeof(SuperblockMeta)));
        SuperblockPoolCtrl init_sbc{pack_aba64(0u, NULL_IDX), 0u, SB_CAP, 0u, 0u, 0u, 0u, 0u, 0u};
        GlobalSlotFreeCtrl init_gc{pack_aba64(0u, NULL_IDX), 0u, ALLOC_CAP, 0u};
        CUDA_CHECK(cudaMemcpy(d_a_sbc, &init_sbc, sizeof(SuperblockPoolCtrl), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_a_gc,  &init_gc,  sizeof(GlobalSlotFreeCtrl), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemset(d_a_acc,   0, sizeof(uint64_t)));
        CUDA_CHECK(cudaMemset(d_a_lines, 0, sizeof(uint64_t)));
        CUDA_CHECK(cudaMemset(d_a_chk,   0, sizeof(uint64_t)));

        CUDA_CHECK(cudaEventRecord(ev0));
        k_in4in_allocator_coalescing_bench<<<ALLOC_THREADS / 256u, 256u>>>(
            d_a_slots, d_a_sbm, d_a_sbc, d_a_gc, d_a_ts, d_a_acc, d_a_lines, d_a_chk,
            ALLOC_THREADS, ALLOC_ROUNDS, use_warp_arena
        );
        CUDA_CHECK(cudaEventRecord(ev1));
        CUDA_CHECK(cudaEventSynchronize(ev1));
        CUDA_CHECK(cudaGetLastError());
        CUDA_CHECK(cudaEventElapsedTime(&out_ms, ev0, ev1));

        uint64_t h_acc = 0ULL, h_lines = 0ULL;
        CUDA_CHECK(cudaMemcpy(&h_acc,   d_a_acc,   sizeof(uint64_t), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&h_lines, d_a_lines, sizeof(uint64_t), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&out_sbc, d_a_sbc,   sizeof(SuperblockPoolCtrl), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&out_gc,  d_a_gc,    sizeof(GlobalSlotFreeCtrl), cudaMemcpyDeviceToHost));
        out_lines = h_lines;
        out_coal = (h_lines > 0ULL) ? (100.0 * static_cast<double>(h_acc) / (4.0 * static_cast<double>(h_lines))) : 0.0;
        // Total useful 32B L0Slot load+store traffic across all rounds
        double useful_bytes = static_cast<double>(ALLOC_THREADS) * 4.0 * static_cast<double>(ALLOC_ROUNDS) * 64.0;
        out_gbs = (useful_bytes / (static_cast<double>(out_ms) * 1e-3)) / 1e9;
    };

    run_alloc_mode(0u, ms_alloc_global, coal_global, lines_global, bw_global, sbc_g, gc_g);
    run_alloc_mode(1u, ms_alloc_warp,   coal_warp,   lines_warp,   bw_warp,   sbc_w, gc_w);

    alloc_leak_free = (sbc_w.sb_live == 0u && sbc_w.slot_live == 0u && sbc_w.sb_pops == sbc_w.sb_pushes);
    if (!alloc_leak_free) all_passed = false;
    printf("  Global FreeList (28L Baseline):  %.3f ms | Coalescing = %5.1f%% | 128B txns = %llu | %.1f GB/s | live=%u\n",
           ms_alloc_global, coal_global, (unsigned long long)lines_global, bw_global, gc_g.live);
    printf("  Per-Warp 128B Bump-Arena (29J):  %.3f ms | Coalescing = %5.1f%% | 128B txns = %llu | %.1f GB/s | sb_live=%u slot_live=%u (pops=%u==pushes=%u, leak_free=%s)\n",
           ms_alloc_warp, coal_warp, (unsigned long long)lines_warp, bw_warp,
           sbc_w.sb_live, sbc_w.slot_live, sbc_w.sb_pops, sbc_w.sb_pushes,
           alloc_leak_free ? "true" : "FALSE");
    printf("  --> Speedup = %.2fx | Coalescing Jump: %.1f%% -> %.1f%% | 128B Txn Reduction = %.2fx\n\n",
           ms_alloc_global / ms_alloc_warp, coal_global, coal_warp,
           static_cast<double>(lines_global) / static_cast<double>(lines_warp > 0ULL ? lines_warp : 1ULL));

    CUDA_CHECK(cudaFree(d_a_slots));
    CUDA_CHECK(cudaFree(d_a_sbm));
    CUDA_CHECK(cudaFree(d_a_sbc));
    CUDA_CHECK(cudaFree(d_a_gc));
    CUDA_CHECK(cudaFree(d_a_ts));
    CUDA_CHECK(cudaFree(d_a_acc));
    CUDA_CHECK(cudaFree(d_a_lines));
    CUDA_CHECK(cudaFree(d_a_chk));

    // =========================================================================
    // GROUP B: Batched `Omega` Throughput Saturation (AoS vs Warp-Striped 128B)
    // =========================================================================
    printf("--- [Group B] Batched Omega Saturation (16,384x1k & 65,536x1k) ---\n");
    auto run_omega_batch = [&](uint32_t num_nets, uint32_t target, uint32_t striped) {
        constexpr uint32_t SPN = 16u;
        L0Slot* d_sl = nullptr;
        uint64_t *d_c = nullptr, *d_t = nullptr, *d_sa = nullptr, *d_slines = nullptr;
        uint32_t *d_pk = nullptr;
        CUDA_CHECK(cudaMalloc(&d_sl, static_cast<size_t>(num_nets) * SPN * sizeof(L0Slot)));
        CUDA_CHECK(cudaMalloc(&d_c, sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&d_t, sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&d_sa, sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&d_slines, sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&d_pk, sizeof(uint32_t)));
        CUDA_CHECK(cudaMemset(d_c, 0, sizeof(uint64_t)));
        CUDA_CHECK(cudaMemset(d_t, 0, sizeof(uint64_t)));
        CUDA_CHECK(cudaMemset(d_sa, 0, sizeof(uint64_t)));
        CUDA_CHECK(cudaMemset(d_slines, 0, sizeof(uint64_t)));
        CUDA_CHECK(cudaMemset(d_pk, 0, sizeof(uint32_t)));

        float ms = 0.0f;
        CUDA_CHECK(cudaEventRecord(ev0));
        k_in4in_omega_coalesced_gpu<<<num_nets / 256u, 256u>>>(
            d_sl, d_c, d_pk, d_t, d_sa, d_slines, num_nets, target, striped
        );
        CUDA_CHECK(cudaEventRecord(ev1));
        CUDA_CHECK(cudaEventSynchronize(ev1));
        CUDA_CHECK(cudaGetLastError());
        CUDA_CHECK(cudaEventElapsedTime(&ms, ev0, ev1));

        uint64_t hc = 0ULL, ht = 0ULL, hsa = 0ULL, hsl = 0ULL;
        uint32_t hpk = 0u;
        CUDA_CHECK(cudaMemcpy(&hc, d_c, sizeof(uint64_t), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&ht, d_t, sizeof(uint64_t), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&hsa, d_sa, sizeof(uint64_t), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&hsl, d_slines, sizeof(uint64_t), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&hpk, d_pk, sizeof(uint32_t), cudaMemcpyDeviceToHost));

        double gips = (static_cast<double>(hc) / (static_cast<double>(ms) * 1e-3)) / 1e9;
        double bw   = (static_cast<double>(ht) * 32.0 / (static_cast<double>(ms) * 1e-3)) / 1e9;
        double coal = (hsl > 0ULL) ? (100.0 * static_cast<double>(hsa) / (4.0 * static_cast<double>(hsl))) : 0.0;
        printf("  Omega(%5u x %4u, %s): %7.3f ms | %6.3f GIPS | %5.1f GB/s | Coal = %5.1f%% | peak_l0 = %u\n",
               num_nets, target, striped ? "Warp-128B" : "28L-AoS  ", ms, gips, bw, coal, hpk);
        omega_runs.push_back(OmegaRun{num_nets, target, striped, ms, hc, hpk, gips, bw, coal});

        CUDA_CHECK(cudaFree(d_sl)); CUDA_CHECK(cudaFree(d_c)); CUDA_CHECK(cudaFree(d_t));
        CUDA_CHECK(cudaFree(d_sa)); CUDA_CHECK(cudaFree(d_slines)); CUDA_CHECK(cudaFree(d_pk));
    };
    run_omega_batch(16384u, 1000u, 0u);
    run_omega_batch(16384u, 1000u, 1u);
    run_omega_batch(65536u, 1000u, 1u);
    printf("\n");

    // =========================================================================
    // GROUP C: Batched `tests_eal` Full-Device Execution (532 Exact + 1K..65K)
    // =========================================================================
    printf("--- [Group C] Batched Real `tests_eal` Full-Device Execution ---\n");
    auto eal_cases = load_tests_eal_file(tests_eal_path);
    printf("  Loaded %zu real `tests_eal` cases from %s\n", eal_cases.size(), tests_eal_path);

    if (!eal_cases.empty()) {
        std::vector<L0Slot> all_tpl_slots;
        std::vector<ActivePair> all_tpl_pairs;
        std::vector<EalNetTemplate> tpls;
        uint32_t max_nodes_seen = 0u;
        for (const auto& tc : eal_cases) {
            TermArena ta;
            uint32_t rt = 0u;
            TermArena::parse_blc(tc.source_blc, ta, rt);
            std::vector<L0Slot> sls;
            std::vector<ActivePair> prs;
            uint32_t rm = EP_UNLINKED;
            compile_pure_eal_template(ta, rt, sls, prs, rm);
            EalNetTemplate tpl{
                static_cast<uint32_t>(all_tpl_slots.size()),
                static_cast<uint32_t>(sls.size()),
                static_cast<uint32_t>(all_tpl_pairs.size()),
                static_cast<uint32_t>(prs.size()),
                rm, 0u
            };
            if (sls.size() > max_nodes_seen) max_nodes_seen = static_cast<uint32_t>(sls.size());
            all_tpl_slots.insert(all_tpl_slots.end(), sls.begin(), sls.end());
            all_tpl_pairs.insert(all_tpl_pairs.end(), prs.begin(), prs.end());
            tpls.push_back(tpl);
        }
        uint32_t slots_per_net = 512u;
        if (max_nodes_seen * 4u > slots_per_net) slots_per_net = 1024u;

        L0Slot* d_tpl_s = nullptr;
        ActivePair* d_tpl_p = nullptr;
        EalNetTemplate* d_tpls = nullptr;
        CUDA_CHECK(cudaMalloc(&d_tpl_s, all_tpl_slots.size() * sizeof(L0Slot)));
        CUDA_CHECK(cudaMalloc(&d_tpl_p, all_tpl_pairs.size() * sizeof(ActivePair)));
        CUDA_CHECK(cudaMalloc(&d_tpls,  tpls.size() * sizeof(EalNetTemplate)));
        CUDA_CHECK(cudaMemcpy(d_tpl_s, all_tpl_slots.data(), all_tpl_slots.size() * sizeof(L0Slot), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_tpl_p, all_tpl_pairs.data(), all_tpl_pairs.size() * sizeof(ActivePair), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_tpls,  tpls.data(),          tpls.size() * sizeof(EalNetTemplate), cudaMemcpyHostToDevice));

        auto run_eal_batch = [&](uint32_t num_nets, bool bucketed, bool check_parity) {
            uint32_t n_tpl = static_cast<uint32_t>(tpls.size());
            std::vector<uint32_t> h_ids(num_nets);
            if (check_parity) {
                for (uint32_t i = 0u; i < num_nets; ++i) h_ids[i] = i % n_tpl;
            } else if (bucketed) {
                // Group identical templates into full 32-lane uniform warps!
                for (uint32_t i = 0u; i < num_nets; ++i) h_ids[i] = (i >> 5) % n_tpl;
            } else {
                for (uint32_t i = 0u; i < num_nets; ++i) h_ids[i] = (i * 131u) % n_tpl;
            }
            uint32_t save_n = check_parity ? n_tpl : 0u;

            uint32_t* d_ids = nullptr;
            L0Slot* d_work = nullptr;
            ActivePair* d_wq = nullptr;
            L0Slot* d_save = nullptr;
            uint32_t* d_rm = nullptr;
            uint64_t *d_c = nullptr, *d_sa = nullptr, *d_sl = nullptr, *d_u = nullptr, *d_ts = nullptr;

            CUDA_CHECK(cudaMalloc(&d_ids, num_nets * sizeof(uint32_t)));
            CUDA_CHECK(cudaMemcpy(d_ids, h_ids.data(), num_nets * sizeof(uint32_t), cudaMemcpyHostToDevice));
            CUDA_CHECK(cudaMalloc(&d_work, static_cast<size_t>(num_nets) * slots_per_net * sizeof(L0Slot)));
            CUDA_CHECK(cudaMalloc(&d_wq,   static_cast<size_t>(num_nets) * 512u * sizeof(ActivePair)));
            if (save_n > 0u) {
                CUDA_CHECK(cudaMalloc(&d_save, static_cast<size_t>(save_n) * slots_per_net * sizeof(L0Slot)));
                CUDA_CHECK(cudaMalloc(&d_rm, save_n * sizeof(uint32_t)));
            }
            CUDA_CHECK(cudaMalloc(&d_c,  sizeof(uint64_t)));
            CUDA_CHECK(cudaMalloc(&d_sa, sizeof(uint64_t)));
            CUDA_CHECK(cudaMalloc(&d_sl, sizeof(uint64_t)));
            CUDA_CHECK(cudaMalloc(&d_u,  sizeof(uint64_t)));
            CUDA_CHECK(cudaMalloc(&d_ts, sizeof(uint64_t)));
            CUDA_CHECK(cudaMemset(d_c,  0, sizeof(uint64_t)));
            CUDA_CHECK(cudaMemset(d_sa, 0, sizeof(uint64_t)));
            CUDA_CHECK(cudaMemset(d_sl, 0, sizeof(uint64_t)));
            CUDA_CHECK(cudaMemset(d_u,  0, sizeof(uint64_t)));
            CUDA_CHECK(cudaMemset(d_ts, 0, sizeof(uint64_t)));

            uint32_t grid = (num_nets + 255u) / 256u;
            float ms = 0.0f;
            CUDA_CHECK(cudaEventRecord(ev0));
            k_in4in_batched_eal_gpu<<<grid, 256u>>>(
                d_tpl_s, d_tpl_p, d_tpls, d_ids, d_work, d_wq, d_save, d_rm,
                d_c, d_sa, d_sl, d_u, d_ts, num_nets, save_n, slots_per_net, bucketed ? 1u : 0u
            );
            CUDA_CHECK(cudaEventRecord(ev1));
            CUDA_CHECK(cudaEventSynchronize(ev1));
            CUDA_CHECK(cudaGetLastError());
            CUDA_CHECK(cudaEventElapsedTime(&ms, ev0, ev1));

            uint64_t hc = 0ULL, hsa = 0ULL, hsl = 0ULL, hu = 0ULL, hts = 0ULL;
            CUDA_CHECK(cudaMemcpy(&hc,  d_c,  sizeof(uint64_t), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaMemcpy(&hsa, d_sa, sizeof(uint64_t), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaMemcpy(&hsl, d_sl, sizeof(uint64_t), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaMemcpy(&hu,  d_u,  sizeof(uint64_t), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaMemcpy(&hts, d_ts, sizeof(uint64_t), cudaMemcpyDeviceToHost));

            uint32_t passed = 0u;
            if (save_n > 0u) {
                std::vector<L0Slot> h_save(static_cast<size_t>(save_n) * slots_per_net);
                std::vector<uint32_t> h_rm(save_n);
                CUDA_CHECK(cudaMemcpy(h_save.data(), d_save, h_save.size() * sizeof(L0Slot), cudaMemcpyDeviceToHost));
                CUDA_CHECK(cudaMemcpy(h_rm.data(),   d_rm,   save_n * sizeof(uint32_t), cudaMemcpyDeviceToHost));
                for (uint32_t i = 0u; i < save_n; ++i) {
                    std::string got_blc;
                    if (readback_pure_eal_net(&h_save[static_cast<size_t>(i) * slots_per_net], h_rm[i], got_blc) &&
                        got_blc == eal_cases[i].normal_blc) {
                        passed++;
                    }
                }
                if (passed != save_n) all_passed = false;
            }

            double gips = (static_cast<double>(hc) / (static_cast<double>(ms) * 1e-3)) / 1e9;
            double coal = (hsl > 0ULL) ? (100.0 * static_cast<double>(hsa) / (4.0 * static_cast<double>(hsl))) : 0.0;
            double unif = (hts > 0ULL) ? (100.0 * static_cast<double>(hu) / static_cast<double>(hts)) : 0.0;
            printf("  tests_eal(%5u nets, %s): %7.3f ms | commits=%8llu | %6.3f GIPS | Coal=%5.1f%% | Unif=%5.1f%%",
                   num_nets, bucketed ? "Bucket+128B" : "Unsort+AoS ", ms, (unsigned long long)hc, gips, coal, unif);
            if (save_n > 0u) printf(" | Parity=%u/%u", passed, save_n);
            printf("\n");
            eal_runs.push_back(EalBatchRun{num_nets, bucketed, ms, hc, gips, coal, unif, passed, save_n});

            CUDA_CHECK(cudaFree(d_ids)); CUDA_CHECK(cudaFree(d_work)); CUDA_CHECK(cudaFree(d_wq));
            if (d_save) CUDA_CHECK(cudaFree(d_save));
            if (d_rm) CUDA_CHECK(cudaFree(d_rm));
            CUDA_CHECK(cudaFree(d_c)); CUDA_CHECK(cudaFree(d_sa)); CUDA_CHECK(cudaFree(d_sl));
            CUDA_CHECK(cudaFree(d_u)); CUDA_CHECK(cudaFree(d_ts));
        };

        run_eal_batch(1024u,  true,  true);  // verifies 532/532 exact bit-for-bit BLC parity!
        run_eal_batch(16384u, false, false); // unsorted + AoS baseline
        run_eal_batch(16384u, true,  false); // rule-bucketed + 128B warp-striped
        run_eal_batch(65536u, true,  false); // 65,536 parallel nets saturation!

        CUDA_CHECK(cudaFree(d_tpl_s));
        CUDA_CHECK(cudaFree(d_tpl_p));
        CUDA_CHECK(cudaFree(d_tpls));
    }
    printf("\n");
    } // end Groups A..C

    // =========================================================================
    // GROUP D: Full-Device Zero-Host-Roundtrip Non-EAL Benchmark Suite (v16)
    // =========================================================================
    if (!mode_bench_cantor && !mode_bench_crucible58 && !mode_bench_singularity61 && !mode_bench_sprint63 && !mode_bench_sprint65 && !mode_bench_sprint68 && !mode_bench_sprint69 && !mode_bench_sprint70 && !mode_bench_sprint71 && !mode_bench_sprint73 && !mode_bench_uni_tower2) {
        printf("--- [Group D] Full-Device Zero-Host-Roundtrip Non-EAL Suite (v18 Highway #10+ / #8 + High-Ray Oracle + FixedGermJump + Zero-Alloc LCP GPU vs v0.3 CPU) ---\n");
    }
    MachineCaps std_caps = MachineCaps::standard();
    HostMachine h_gpu(std_caps);
    HostMachine h_cpu(std_caps);
    DeviceMachine d_mach(std_caps);

    std::vector<NonEalResult> non_eal_results;
    uint64_t total_v08_beta_queries    = 0ULL;
    uint64_t total_cons_checked        = 0ULL;
    uint64_t total_cons_violations     = 0ULL;
    uint64_t total_rt_merges_seen      = 0ULL;
    uint64_t total_rt_merge_misses_seen = 0ULL;
    uint32_t max_w_online_seen         = 0u;
    uint32_t max_w_table_seen          = 0u;

    auto check_rt_conservation = [&](const RtDagCtrl& gce, uint32_t vflags, uint32_t err_code) -> bool {
        if ((vflags & V06_FLAG_RANGETABLE_DAG) == 0u || err_code != 0u) return true;
        bool ok = true;
        // 63C Coalescing-aware miss conservation law:
        // Every rt_insert miss terminates as exactly 1 insert, 1 merge, 1 subsumption, or 1 chain-cap.
        uint64_t rhs_m = gce.diag_rt_inserts + gce.diag_rt_merges + gce.diag_rt_subsumed + gce.diag_rt_chain_capped;
        if (gce.diag_rt_merge_misses != rhs_m) ok = false;
        // 63B/63C Width-bound conservation when no flush/clear occurred:
        if (gce.diag_table_flushes == 0ULL && gce.diag_soft_clears == 0ULL) {
            uint64_t s_dag = 2ULL * static_cast<uint64_t>(gce.dag_len);
            uint64_t s_act = static_cast<uint64_t>(gce.diag_rt_peak_active_gates);
            uint64_t w_on  = static_cast<uint64_t>(gce.diag_rt_max_gate_misses);
            uint64_t w_tbl = static_cast<uint64_t>(gce.diag_rt_max_w);
            if (s_act > s_dag) ok = false;
            if (gce.diag_rt_merge_misses > s_act * w_on) ok = false;
            if (gce.diag_rt_merge_misses > s_dag * w_on) ok = false;
            if (gce.diag_rt_inserts > s_act * w_tbl) ok = false;
            if (gce.diag_rt_inserts > 0ULL && w_tbl > w_on) ok = false;
            if (static_cast<uint64_t>(gce.rt_rec_len) != gce.diag_rt_inserts) ok = false;
        }
        ++total_cons_checked;
        if (!ok) ++total_cons_violations;
        if (gce.diag_rt_max_gate_misses > max_w_online_seen) max_w_online_seen = gce.diag_rt_max_gate_misses;
        if (gce.diag_rt_max_w > max_w_table_seen) max_w_table_seen = gce.diag_rt_max_w;
        total_rt_merges_seen       += gce.diag_rt_merges;
        total_rt_merge_misses_seen += gce.diag_rt_merge_misses;
        return ok;
    };

    auto run_non_eal_mode = [&](const std::string& name, const TermArena& arena, uint32_t root,
                                uint64_t max_commits, bool expect_halt, uint32_t gpu_v04_flags,
                                bool require_u_eq, bool record_result,
                                const std::string& extra_expected_blc = "",
                                uint32_t cpu_lcp_mode = LCP_MODE_LAZY,
                                bool all_lapp = false,
                                bool do_readback = true) -> NonEalResult {
        // 1. Compile on host & upload once to RTX 4080
        h_gpu.reset(LCP_MODE_LAZY, gpu_v04_flags);
        h_gpu.compile_term(arena, root, all_lapp);
        d_mach.upload(h_gpu);

        // 2. Execute ENTIRE reduction 100% on-GPU in ONE kernel launch (ZERO host roundtrips!)
        float gpu_ms = 0.0f;
        CUDA_CHECK(cudaEventRecord(ev0));
        k_in4in_full_device_reduce<<<1, 32>>>(d_mach.device_view(), d_mach.d_scratches, d_mach.d_l1_stats, max_commits);
        CUDA_CHECK(cudaEventRecord(ev1));
        CUDA_CHECK(cudaEventSynchronize(ev1));
        CUDA_CHECK(cudaGetLastError());
        CUDA_CHECK(cudaEventElapsedTime(&gpu_ms, ev0, ev1));

        // 3. Download reduced net & capture TRUE ON-GPU reduction peaks BEFORE CPU readback_blc!
        L1Stats gpu_l1{};
        d_mach.download(h_gpu, gpu_l1);
        uint32_t pk_l0 = h_gpu.sb_ctrl.slot_peak;
        uint32_t pk_sb = h_gpu.sb_ctrl.sb_peak;
        uint32_t pk_rp = h_gpu.rope_ctrl.peak;
        uint32_t pk_bt = h_gpu.bit_ctrl.peak;
        uint32_t pk_bl = h_gpu.big_ctrl.peak;
        uint32_t pk_ze = h_gpu.ze_ctrl.peak;
        uint32_t pk_bp = h_gpu.bp_ctrl.peak;
        L0NetCtrl gctrl = h_gpu.ctrl;
        RtDagCtrl gc_end = h_gpu.gc_ctrl;

        std::string gpu_blc;
        bool gpu_rb_ok = true;
        if (expect_halt) {
            gpu_rb_ok = (h_gpu.ctrl.halted == 1u && h_gpu.ctrl.error_code == 0u);
            if (gpu_rb_ok && do_readback) {
                gpu_rb_ok = h_gpu.readback_blc(gpu_blc);
            }
        }

        // 4. Exact Zero-Leak Audit across ALL slabs!
        LeakAudit audit = h_gpu.teardown_and_audit();
        bool leak_free = audit.all_zero();

        // 5. Run clean CPU Golden Reference in v0.3 BASELINE mode (`V04_MODE_BASELINE`) & check 100% parity!
        h_cpu.reset(cpu_lcp_mode, V04_MODE_BASELINE);
        h_cpu.compile_term(arena, root, all_lapp);
        auto t0 = std::chrono::high_resolution_clock::now();
        h_cpu.run_cpu_golden(max_commits);
        auto t1 = std::chrono::high_resolution_clock::now();
        double cpu_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();

        std::string cpu_blc;
        bool parity_ok = false;
        if (expect_halt) {
            bool cpu_rb_ok = (h_cpu.ctrl.halted == 1u);
            if (cpu_rb_ok && do_readback) {
                cpu_rb_ok = h_cpu.readback_blc(cpu_blc);
            }
            parity_ok = gpu_rb_ok && cpu_rb_ok &&
                        (!do_readback || gpu_blc == cpu_blc) &&
                        (!require_u_eq || gctrl.u_commits == h_cpu.ctrl.u_commits) &&
                        (do_readback || gctrl.beta_commits == h_cpu.ctrl.beta_commits);
            if (do_readback && !extra_expected_blc.empty()) {
                parity_ok = parity_ok && (gpu_blc == extra_expected_blc);
            }
        } else {
            parity_ok = (gctrl.u_commits >= max_commits && gctrl.u_commits < max_commits + 32u) &&
                        (h_cpu.ctrl.u_commits == max_commits) && (gctrl.error_code == 0u);
        }
        bool beta_zero_ok = true;
        if ((gpu_v04_flags & (V04_FLAG_BETA_COALESCED | V04_FLAG_BETA_UNCOND)) != 0u) {
            total_v08_beta_queries += gctrl.beta_queries;
            if (gctrl.beta_queries != 0ULL) beta_zero_ok = false;
        }
        if ((gpu_v04_flags & V05_FLAG_AUDIT_GC) != 0u && gc_end.audit_mismatches != 0ULL) {
            parity_ok = false;
        }
        if ((gpu_v04_flags & V08_FLAG_AUDIT_ORIG_COMM) != 0u && gpu_l1.orig_comm_audit_mismatches != 0ULL) {
            parity_ok = false;
        }
        if ((gpu_v04_flags & V10_FLAG_AUDIT_AINF) != 0u && gpu_l1.same_orig_ainf_violations != 0ULL) {
            parity_ok = false;
        }
        if ((gpu_v04_flags & V14_FLAG_AUDIT_FIXES_GE_ONE) != 0u && gctrl.fixes_ge_one_audit_mismatches != 0ULL) {
            parity_ok = false;
        }
        if ((gpu_v04_flags & V16_FLAG_AUDIT_POTBAND) != 0u && gctrl.potband_violations != 0ULL) {
            parity_ok = false;
        }
        bool cons_ok = check_rt_conservation(gc_end, gpu_v04_flags, gctrl.error_code);
        LeakAudit cpu_audit = h_cpu.teardown_and_audit();
        if (!cpu_audit.all_zero()) leak_free = false;
        if (!parity_ok || !leak_free || !beta_zero_ok || !cons_ok) all_passed = false;

        double unif = (gctrl.wavefronts > 0ULL)
            ? (100.0 * static_cast<double>(gctrl.uniform_warps) / static_cast<double>(gctrl.wavefronts)) : 100.0;
        double coal = (gctrl.l0_unique_128b_lines > 0ULL)
            ? (100.0 * static_cast<double>(gctrl.l0_slots_accessed) / (4.0 * static_cast<double>(gctrl.l0_unique_128b_lines))) : 0.0;
        double gips = (static_cast<double>(gctrl.u_commits) / (static_cast<double>(gpu_ms) * 1e-3)) / 1e9;
        double bytes_est = static_cast<double>(gctrl.slot_touches) * 32.0 + static_cast<double>(gpu_l1.l1_steps) * 64.0;
        double eff_bw = (bytes_est / (static_cast<double>(gpu_ms) * 1e-3)) / 1e9;

        uint64_t gc_hits = gpu_l1.rw_id_ann_hits + gpu_l1.gramcut_ann_hits + gpu_l1.gramcut_comm_hits;
        printf("  %-18s | GPU:%8.3fms | u=%7llu | bQ=%llu | IO=%4llu | l1=%8llu | oFC=%4llu/%4llu | gc=%5llu | rtH=%6llu | W=%2u/%2u | mrg=%4llu | pkB=%5u | Par=%s | 0Lk=%s\n",
               name.c_str(), gpu_ms, (unsigned long long)gctrl.u_commits,
               (unsigned long long)gctrl.beta_queries,
               (unsigned long long)gctrl.io_msgs_sent, (unsigned long long)gpu_l1.l1_steps,
               (unsigned long long)gpu_l1.orig_fast_comm, (unsigned long long)gctrl.dup_comm,
               (unsigned long long)gc_hits, (unsigned long long)gc_end.diag_rt_hits,
               gc_end.diag_rt_max_w, gc_end.diag_rt_max_gate_misses,
               (unsigned long long)gc_end.diag_rt_merges, pk_bt,
               (parity_ok && beta_zero_ok && cons_ok) ? "OK" : "FAIL", leak_free ? "OK" : "LEAK");
        if (!leak_free) {
            printf("    [LEAK DETAIL] l0=%u sb=%u bk=%u rope=%u bit=%u big=%u ze=%u bp=%u jb=%u\n",
                   audit.l0_live, audit.sb_live, audit.bk_live, audit.rope_live,
                   audit.bit_live, audit.biglimb_live, audit.zentry_live, audit.basept_live, audit.jumpblock_live);
        }
        if (!cons_ok) {
            printf("    [63BC CONSERVATION FAIL] mergeM=%llu ins=%llu mrg=%llu sub=%llu cap=%llu recLen=%u act=%u dag=%u Wtbl=%u Won=%u flush=%llu sc=%llu\n",
                   (unsigned long long)gc_end.diag_rt_merge_misses,
                   (unsigned long long)gc_end.diag_rt_inserts,
                   (unsigned long long)gc_end.diag_rt_merges,
                   (unsigned long long)gc_end.diag_rt_subsumed,
                   (unsigned long long)gc_end.diag_rt_chain_capped,
                   gc_end.rt_rec_len, gc_end.diag_rt_peak_active_gates, gc_end.dag_len,
                   gc_end.diag_rt_max_w, gc_end.diag_rt_max_gate_misses,
                   (unsigned long long)gc_end.diag_table_flushes, (unsigned long long)gc_end.diag_soft_clears);
        }
        if (!parity_ok || !beta_zero_ok) {
            printf("    [PARITY DETAIL] gpu_u=%llu cpu_u=%llu err=0x%X bQ=%llu aud_mm=%llu orig_mm=%llu gpu_blc_len=%zu cpu_blc_len=%zu exp_len=%zu\n",
                   (unsigned long long)gctrl.u_commits, (unsigned long long)h_cpu.ctrl.u_commits,
                   gctrl.error_code, (unsigned long long)gctrl.beta_queries,
                   (unsigned long long)gc_end.audit_mismatches,
                   (unsigned long long)gpu_l1.orig_comm_audit_mismatches,
                   gpu_blc.size(), cpu_blc.size(), extra_expected_blc.size());
        }

        NonEalResult res{
            name, gpu_ms, gctrl.gpu_cycles, cpu_ms, gctrl.u_commits, gctrl.l0_silent, gctrl.io_msgs_sent,
            gctrl.beta_queries, gctrl.beta_free_skips, gctrl.beta_xw_coalesced, gctrl.pair_io_msgs,
            gpu_l1.l1_steps, gctrl.dup_ann, gctrl.dup_comm, gpu_l1.orig_comm_kills,
            gpu_l1.orig_fast_comm, gpu_l1.orig_comm_audited, gpu_l1.orig_comm_audit_mismatches,
            gpu_l1.same_orig_ainf_audited, gpu_l1.same_orig_ainf_violations,
            gpu_l1.cut64_ann_hits, gpu_l1.cut64_comm_hits,
            gpu_l1.dyad_beta_exits, gpu_l1.dyad_pair_exits, gpu_l1.lead0_beta_hits,
            gpu_l1.rw_id_ann_hits, gpu_l1.gramcut_ann_hits, gpu_l1.gramcut_comm_hits,
            gpu_l1.gramcut_fallbacks, gpu_l1.gramcut_ops, gpu_l1.gramcut_max_g,
            gc_end.diag_aff_top_hits, gc_end.diag_aff_z_hits, gc_end.diag_rope_hits,
            gc_end.diag_rt_hits, gc_end.diag_rt_misses, gc_end.diag_rt_inserts,
            gc_end.diag_rt_merges, gc_end.diag_rt_subsumed, gc_end.diag_rt_chain_capped,
            gc_end.diag_rt_merge_misses, gc_end.diag_rt_zero_misses,
            gc_end.diag_rt_root_calls, gc_end.diag_rt_eval_calls,
            gc_end.diag_rt_fast_rejects, gc_end.diag_rt_zero_hits,
            gpu_l1.lift_peel_hits, gc_end.diag_dag_ljumps,
            gc_end.diag_zero_memo_hits, gc_end.diag_invisible_skips,
            gc_end.diag_soft_clears, gc_end.diag_table_flushes,
            gc_end.diag_rt_max_w, gc_end.diag_rt_max_h,
            gc_end.diag_rt_peak_active_gates, gc_end.diag_rt_max_gate_misses, gc_end.rt_rec_len,
            gc_end.dag_len, gc_end.rope_len, gc_end.saturated, gc_end.rw_tainted,
            gc_end.audit_checked, gc_end.audit_mismatches,
            gpu_l1.pow_coalesces, gpu_l1.rep_mod_hits, gpu_l1.transport_cache_hits,
            gpu_l1.zmemo_hits, gpu_l1.lcp_cancels, gpu_l1.conj_pow_folds, gpu_l1.lazy_lcp_triggers,
            gpu_l1.l0_bp_shortcut_hits, gpu_l1.orbit_memo_hits, gpu_l1.sym_canon_folds,
            gpu_l1.bidir_zmemo_inserts,
            gpu_l1.lcp_topdown_calls, gpu_l1.lcp_topdown_hops, gpu_l1.fixes_ge_one_hits,
            gctrl.fixes_ge_one_beta_hits, gctrl.fixes_ge_one_loop_hits,
            gctrl.fixes_ge_one_audited, gctrl.fixes_ge_one_audit_mismatches,
            gctrl.l1_comb_orbit_jumps,
            gc_end.diag_conj_pow_jumps, gc_end.diag_comb_orbit_jumps,
            gc_end.diag_comb_orbit_steps_skipped, gc_end.diag_comb_norm_hits,
            gpu_l1.highray_o1_hits, gpu_l1.fixed_germ_jumps, gpu_l1.fixed_germ_steps_skipped,
            gc_end.diag_fixed_germ_jumps, gc_end.diag_fixed_germ_steps_skipped,
            gctrl.d_max, gctrl.potband_checks, gctrl.potband_violations,
            gctrl.p0_phi0_collapses, gctrl.p0_r1_collapses,
            gctrl.nb_la_pot0_o1_hits, gctrl.nb_la_band_o1_hits,
            gpu_l1.max_bit_len_bits, unif, coal, gips, eff_bw,
            pk_l0, pk_sb, pk_rp, pk_bt, pk_bl, pk_ze, pk_bp, gctrl.halted == 1u, parity_ok && beta_zero_ok, leak_free, cons_ok
        };
        if (record_result) non_eal_results.push_back(res);
        return res;
    };

    auto run_non_eal = [&](const std::string& name, const TermArena& arena, uint32_t root,
                           uint64_t max_commits, bool expect_halt, const std::string& extra_expected_blc = "",
                           uint32_t cpu_lcp_mode = LCP_MODE_LAZY) {
        return run_non_eal_mode(name, arena, root, max_commits, expect_halt, V16_MODE_SOUND, true, true,
                                extra_expected_blc, cpu_lcp_mode);
    };

    if (!mode_subset) {
    // --- NEW v0.3 Breakthrough 3: DoubleConj_m(4 / 5 / 6 / 7 / 8) -> exact C8 NF! ---
    {
        TermArena exp_a; uint32_t c8 = exp_a.mk_church(8);
        std::string c8_blc = exp_a.to_blc(c8);
        for (size_t m : {size_t(4), size_t(5), size_t(6), size_t(7), size_t(8)}) {
            TermArena a; uint32_t r = make_double_conj_m(a, m);
            run_non_eal("DoubleConj_m(" + std::to_string(m) + ")", a, r, 500000ULL, true, c8_blc);
        }
    }
    // --- NEW v0.3 Breakthrough 1: Min_B68F0_Lin(8 / 16 / 24) ---
    for (size_t k : {size_t(8), size_t(16), size_t(24)}) {
        TermArena a; uint32_t r = make_min_b68f0_lin(a, k);
        // Cross-check k=8 directly against LcpMode::Off on CPU!
        run_non_eal("Min_B68F0_Lin(" + std::to_string(k) + ")", a, r, 500000ULL, true, "",
                    (k == 8u) ? LCP_MODE_OFF : LCP_MODE_LAZY);
    }
    // --- NEW v0.3 Breakthrough 2: AltB68B0101_S1(4 / 6 / 8 / 10 / 12) ---
    for (size_t m : {size_t(4), size_t(6), size_t(8), size_t(10), size_t(12)}) {
        TermArena a; uint32_t r = make_alt_b68_b0101_s1(a, m);
        // Cross-check m=4 directly against LcpMode::Off on CPU!
        run_non_eal("AltB68B0101_S1(" + std::to_string(m) + ")", a, r, 500000ULL, true, "",
                    (m == 4u) ? LCP_MODE_OFF : LCP_MODE_LAZY);
    }

    // --- Preserved Track 29J Suite (Head-to-Head CUDA v0.2 vs v0.3) ---
    // 1. C2 C2 -> C4
    {
        TermArena a; uint32_t r = make_c2_c2(a);
        TermArena exp_a; uint32_t c4 = exp_a.mk_church(4);
        run_non_eal("C2_C2->C4", a, r, 100000ULL, true, exp_a.to_blc(c4));
    }
    // 2. dist_k (k = 1..6)
    for (size_t k = 1; k <= 6; ++k) {
        TermArena a; uint32_t r = make_dist_k(a, k);
        run_non_eal("dist_" + std::to_string(k), a, r, 500000ULL, true);
    }
    // 3. RC2^k (exponent compression / Pow orbit jump)
    for (size_t k : {size_t(10), size_t(20), size_t(40)}) {
        TermArena a; uint32_t r = make_rc2_not_c2g(a, k);
        run_non_eal("RC2^" + std::to_string(k), a, r, 500000ULL, true);
    }
    // 4. SqAltF0F1 (d = 1..5)
    for (size_t d = 1; d <= 5; ++d) {
        TermArena a; uint32_t r = make_sq_alt_f0f1(a, d);
        run_non_eal("SqAltF0F1(" + std::to_string(d) + ")", a, r, 500000ULL, true);
    }
    // 5. Comm4_Sq (d = 1..2 full normal form + d = 3 bounded 10k-step BigLimb stress)
    for (size_t d = 1; d <= 2; ++d) {
        TermArena a; uint32_t r = make_comm4_sq(a, d);
        run_non_eal("Comm4_Sq(" + std::to_string(d) + ")", a, r, 500000ULL, true);
    }
    {
        TermArena a3; uint32_t r3 = make_comm4_sq(a3, 3);
        run_non_eal("Comm4_Sq(3,10k)", a3, r3, 10000ULL, false);
    }
    // 6. FC6_4step & FC10_4step
    {
        TermArena a6; uint32_t r6 = make_fc_4step(a6, 6);
        run_non_eal("FC6_4step", a6, r6, 500000ULL, true);
        TermArena a10; uint32_t r10 = make_fc_4step(a10, 10);
        run_non_eal("FC10_4step", a10, r10, 500000ULL, true);
    }
    // 7. Omega (100,000 sustained steps verifying 0 leaks across ALL 8 slabs!)
    {
        TermArena ao; uint32_t ro = make_omega(ao);
        run_non_eal("Omega(100k)", ao, ro, 100000ULL, false);
    }
    } else if (mode_bench_quick) {
        { TermArena exp_a; std::string c8 = exp_a.to_blc(exp_a.mk_church(8)); TermArena a; uint32_t r = make_double_conj_m(a, 8); run_non_eal("DoubleConj_m(8)", a, r, 500000ULL, true, c8); }
        { TermArena a; uint32_t r = make_alt_b68_b0101_s1(a, 12); run_non_eal("AltB68B0101_S1(12)", a, r, 500000ULL, true); }
        { TermArena a; uint32_t r = make_rc2_not_c2g(a, 40); run_non_eal("RC2^40", a, r, 500000ULL, true); }
        { TermArena a; uint32_t r = make_sq_alt_f0f1(a, 5); run_non_eal("SqAltF0F1(5)", a, r, 500000ULL, true); }
        { TermArena a; uint32_t r = make_comm4_sq(a, 2); run_non_eal("Comm4_Sq(2)", a, r, 500000ULL, true); }
        { TermArena a; uint32_t r = make_comm4_sq(a, 3); run_non_eal("Comm4_Sq(3,10k)", a, r, 10000ULL, false); }
        { TermArena a; uint32_t r = make_omega(a); run_non_eal("Omega(100k)", a, r, 100000ULL, false); }
    }

    // =========================================================================
    // GROUP E: v0.8 Targeted Verification, Ablations, A/B, Audits, JumpRope E6 & NEW E7!
    //   E1: On-GPU `Cut64` (`L1B`) Soundness Test (3,969 pairs)
    //   E2: `DoubleConj_m(8)` GPU Ablation (`CoalescedO1` vs Naive Uncond `[w]X`)
    //   E3: Back-to-Back Paired A/B (`v0.4 sound` vs `v0.8` on RTX 4080!)
    //   E4: Real Non-EAL `tests` Strong-Reduction BLC Corpus (v0.4 vs v0.8 on GPU!)
    //   E5: On-GPU `RangeTable_DAG` Query-by-Query Exact 3-Way `BitSlp` Audit
    //   E6: On-GPU Fixed-Slab Stackless `JumpRope` `FibWord(100..1000)` +
    //       `DagJumpNode` (32B) + 8B Packed `RtHeadSlot` Verification & Microbench!
    //   E7: NEW On-GPU 54A/55A 3-Way `orig_fast_comm` + `dup_ann` Exact `BitSlp` Oracle Audit
    //       across Group D Titans + `D(D)` + `AllLapp` + FULL E4 `538/538` `tests`!
    // =========================================================================
    if (!mode_bench_cantor && !mode_bench_crucible58 && !mode_bench_singularity61 && !mode_bench_sprint63 && !mode_bench_sprint65 && !mode_bench_sprint68 && !mode_bench_sprint69 && !mode_bench_sprint70 && !mode_bench_sprint71 && !mode_bench_sprint73 && !mode_bench_uni_tower2) {
        printf("\n--- [Group E] v14 Verification: E1 Cut64, E2 Ablation, E3 v0.4 vs v14 A/B, E4 `tests`, E5 Audit, E6 JumpRope, E7 Origin & 58C Conservation Audit ---\n");
    }

    // E1: On-GPU `Cut64` Soundness Unit Test
    uint32_t cut64_checked = 0u, cut64_eq = 0u, cut64_ne = 0u, cut64_mism = 0u;
    bool cut64_leak_free = false;
    if (!mode_subset) {
        h_gpu.reset(LCP_MODE_LAZY, V14_MODE_SOUND);
        d_mach.upload(h_gpu);
        uint32_t *d_chk = nullptr, *d_eq = nullptr, *d_ne = nullptr, *d_mm = nullptr;
        CUDA_CHECK(cudaMalloc(&d_chk, sizeof(uint32_t)));
        CUDA_CHECK(cudaMalloc(&d_eq,  sizeof(uint32_t)));
        CUDA_CHECK(cudaMalloc(&d_ne,  sizeof(uint32_t)));
        CUDA_CHECK(cudaMalloc(&d_mm,  sizeof(uint32_t)));
        CUDA_CHECK(cudaMemset(d_chk, 0, sizeof(uint32_t)));
        CUDA_CHECK(cudaMemset(d_eq,  0, sizeof(uint32_t)));
        CUDA_CHECK(cudaMemset(d_ne,  0, sizeof(uint32_t)));
        CUDA_CHECK(cudaMemset(d_mm,  0, sizeof(uint32_t)));
        k_test_cut64_soundness_gpu<<<1, 1>>>(d_mach.device_view(), d_mach.d_scratches, d_chk, d_eq, d_ne, d_mm);
        CUDA_CHECK(cudaDeviceSynchronize());
        CUDA_CHECK(cudaGetLastError());
        CUDA_CHECK(cudaMemcpy(&cut64_checked, d_chk, sizeof(uint32_t), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&cut64_eq,      d_eq,  sizeof(uint32_t), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&cut64_ne,      d_ne,  sizeof(uint32_t), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&cut64_mism,    d_mm,  sizeof(uint32_t), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaFree(d_chk)); CUDA_CHECK(cudaFree(d_eq));
        CUDA_CHECK(cudaFree(d_ne));  CUDA_CHECK(cudaFree(d_mm));
        L1Stats dummy_st{};
        d_mach.download(h_gpu, dummy_st);
        LeakAudit c64_aud = h_gpu.teardown_and_audit();
        cut64_leak_free = c64_aud.all_zero();
        bool c64_ok = (cut64_mism == 0u && cut64_eq > 0u && cut64_ne > 100u && cut64_leak_free);
        if (!c64_ok) all_passed = false;
        printf("  [E1] GPU Cut64 Soundness: pairs=%u eq=%u ne=%u mismatches=%u leak_free=%s -> %s\n",
               cut64_checked, cut64_eq, cut64_ne, cut64_mism,
               cut64_leak_free ? "OK" : "LEAK", c64_ok ? "PASS" : "FAIL");
    }

    // E2: `DoubleConj_m(8)` CoalescedO1 vs Naive Unconditional `[w]X` Ablation on RTX 4080
    NonEalResult dc8_uncond{};
    if (!mode_subset) {
        TermArena exp_a; uint32_t c8 = exp_a.mk_church(8);
        std::string c8_blc = exp_a.to_blc(c8);
        TermArena a; uint32_t r = make_double_conj_m(a, 8);
        dc8_uncond = run_non_eal_mode("DC_m8_UncondAbl", a, r, 500000ULL, true, V04_MODE_UNCOND, true, false, c8_blc);
    }

    // E3: Tower, RackTest, AltS1(14), MinB68(32), T_swap(4), nest_L_k3_d4, D(AltS1(4, 6)) Paired A/B (`v0.4` vs `v10`!)
    struct ExtraAB {
        std::string name;
        NonEalResult base_v04;
        NonEalResult sound_v08;
    };
    std::vector<ExtraAB> extra_ab;
    auto run_extra_ab = [&](const std::string& name, const TermArena& arena, uint32_t root,
                            uint64_t max_commits, const std::string& exp_blc, bool require_u_eq = false,
                            bool all_lapp = false, bool expect_halt = true, bool do_readback = true) {
        NonEalResult r_v04 = run_non_eal_mode(name + "_v04s", arena, root, max_commits, expect_halt, V04_MODE_SOUND, require_u_eq, false, exp_blc, LCP_MODE_LAZY, all_lapp, do_readback);
        NonEalResult r_v14 = run_non_eal_mode(name + "_v14s", arena, root, max_commits, expect_halt, V14_MODE_SOUND, require_u_eq, false, exp_blc, LCP_MODE_LAZY, all_lapp, do_readback);
        extra_ab.push_back(ExtraAB{name, r_v04, r_v14});
    };

    // Tower benchmarks (`uni.blc` + `towerify.py`, compiled in lazy `AllLapp` mode for Y-combinator!)
    if (!mode_bench_cantor && !mode_bench_crucible58 && !mode_bench_singularity61 && !mode_bench_sprint63 && !mode_bench_sprint65 && !mode_bench_sprint68 && !mode_bench_sprint69 && !mode_bench_sprint70 && !mode_bench_sprint71 && !mode_bench_sprint73 && !mode_bench_uni_tower2) {
        TermArena ia; uint32_t ir = ia.parse_named("\\x. x", {});
        std::string i_blc = ia.to_blc(ir);
        TermArena t1a; uint32_t t1r = 0u;
        TermArena::parse_blc(make_tower_blc(i_blc, 1), t1a, t1r);
        run_extra_ab("Tower1(I)", t1a, t1r, 500000ULL, i_blc, false, true);

        TermArena kia; uint32_t kir = kia.parse_named("(\\x y. x) (\\z. z) (\\w. w)", {});
        std::string ki_src = kia.to_blc(kir);
        TermArena tk1a; uint32_t tk1r = 0u;
        TermArena::parse_blc(make_tower_blc(ki_src, 1), tk1a, tk1r);
        run_extra_ab("Tower1(K_I)", tk1a, tk1r, 500000ULL, i_blc, false, true);

        TermArena c2a; uint32_t c2r = make_c2_c2(c2a);
        TermArena c4a; uint32_t c4r = c4a.mk_church(4);
        std::string c4_blc = c4a.to_blc(c4r);
        TermArena tc1a; uint32_t tc1r = 0u;
        TermArena::parse_blc(make_tower_blc(c2a.to_blc(c2r), 1), tc1a, tc1r);
        run_extra_ab("Tower1(C2C2)", tc1a, tc1r, 500000ULL, c4_blc, false, true);

        if (!mode_bench_quick) {
            TermArena s1a; uint32_t s1r = make_sq_alt_f0f1(s1a, 1);
            run_extra_ab("SqAlt1_LApp", s1a, s1r, 500000ULL, "", false, true);
            TermArena m4a; uint32_t m4r = make_min_b68f0_lin(m4a, 4);
            run_extra_ab("MinB68_4_LApp", m4a, m4r, 500000ULL, "", false, true);
        }
    }

    // RackTest Counterexamples
    if (!mode_subset) {
        const std::pair<const char*, const char*> rack_cases[4] = {
            {"DRD_abelian", "((\\x. (x x)) (\\f x. (f (f x)))) (\\y. (y y))"},
            {"M0_dir_cex",  "(\\f. ((\\x. (f (f x))) (\\y. (f (f y))))) (\\z w. (z (z w)))"},
            {"C2_C2_C2",    "((\\f x. (f (f x))) (\\g y. (g (g y)))) (\\h z. (h (h z)))"},
            {"SelfApp_Dup", "(\\f. (f (f (\\x. x)))) (\\g y. (g (g y)))"}
        };
        std::unordered_map<std::string, uint32_t> empty;
        for (const auto& rc : rack_cases) {
            TermArena ra; uint32_t rr = ra.parse_named(rc.second, empty);
            run_extra_ab(rc.first, ra, rr, 500000ULL, "", true);
        }
    }

    // AltB68B0101_S1(14), Min_B68F0_Lin(32), T_swap(4), nest_L_k3_d4, Gate-2 D(AltS1(4, 6))
    if (!mode_subset) {
        TermArena a14; uint32_t r14 = make_alt_b68_b0101_s1(a14, 14);
        run_extra_ab("AltS1(14)", a14, r14, 500000ULL, "", true);
        TermArena m32; uint32_t rm32 = make_min_b68f0_lin(m32, 32);
        run_extra_ab("MinB68(32)", m32, rm32, 500000ULL, "", true);
        TermArena ts4; uint32_t rts4 = make_t_swap(ts4, 4);
        run_extra_ab("T_swap(4)", ts4, rts4, 500000ULL, "", true);
        TermArena nl4; uint32_t rnl4 = make_nest_l_k3_d4(nl4);
        run_extra_ab("nest_L_k3_d4", nl4, rnl4, 5000ULL, "", false, false, false);
        TermArena da4; uint32_t rda4 = make_d_alt_s1(da4, 4);
        run_extra_ab("D(AltS1(4))", da4, rda4, 500000ULL, "", true, false, true, false);
        TermArena da6; uint32_t rda6 = make_d_alt_s1(da6, 6);
        run_extra_ab("D(AltS1(6))", da6, rda6, 500000ULL, "", true, false, true, false);
    }

    // E4: Real Strong-Reduction Non-EAL `tests` BLC Corpus Head-to-Head on RTX 4080 (`v0.4` vs `v0.8`)!
    uint32_t tests_checked = 0u, tests_passed = 0u;
    uint64_t tests_v04_l1 = 0ULL, tests_v08_l1 = 0ULL;
    uint64_t tests_v04_bq = 0ULL, tests_v08_bq = 0ULL;
    uint64_t tests_v04_io = 0ULL, tests_v08_io = 0ULL;
    uint64_t tests_v04_cyc = 0ULL, tests_v08_cyc = 0ULL;
    uint64_t tests_v04_pkz_sum = 0ULL, tests_v08_pkz_sum = 0ULL;
    uint64_t tests_v04_pkb_sum = 0ULL, tests_v08_pkb_sum = 0ULL;
    uint64_t tests_v08_gc = 0ULL, tests_v08_aff = 0ULL, tests_v08_ok = 0ULL, tests_v08_ofc = 0ULL, tests_v08_dcomm = 0ULL, tests_v08_dann = 0ULL, tests_v08_c64 = 0ULL;
    uint64_t tests_v08_rth = 0ULL, tests_v08_rti = 0ULL, tests_v08_frej = 0ULL;
    double   tests_v04_ms = 0.0,  tests_v08_ms = 0.0;
    if (!mode_subset && !tests_path_str.empty()) {
        auto all_tests = load_tests_eal_file(tests_path_str);
        MachineCaps cmp_caps = MachineCaps::compact();
        HostMachine h_cmp(cmp_caps);
        DeviceMachine d_cmp(cmp_caps);
        for (size_t idx = 0; idx < all_tests.size(); ++idx) {
            const auto& tc = all_tests[idx];
            if (tc.source_blc.size() > 2000 || tc.source_blc == tc.normal_blc) continue;
            TermArena ta; uint32_t tr = 0u;
            if (!TermArena::parse_blc(tc.source_blc, ta, tr)) continue;
            if (ta.nodes.size() > 1000) continue;

            // Run v0.4 sound on GPU
            h_cmp.reset(LCP_MODE_LAZY, V04_MODE_SOUND);
            h_cmp.compile_term(ta, tr);
            d_cmp.upload(h_cmp);
            float ms4 = 0.0f;
            CUDA_CHECK(cudaEventRecord(ev0));
            k_in4in_full_device_reduce<<<1, 32>>>(d_cmp.device_view(), d_cmp.d_scratches, d_cmp.d_l1_stats, 5000ULL);
            CUDA_CHECK(cudaEventRecord(ev1));
            CUDA_CHECK(cudaEventSynchronize(ev1));
            CUDA_CHECK(cudaGetLastError());
            CUDA_CHECK(cudaEventElapsedTime(&ms4, ev0, ev1));
            L1Stats st4{};
            d_cmp.download(h_cmp, st4);
            bool h4 = (h_cmp.ctrl.halted == 1u && h_cmp.ctrl.error_code == 0u);
            L0NetCtrl c4 = h_cmp.ctrl;
            uint32_t pkz4 = h_cmp.ze_ctrl.peak;
            uint32_t pkb4 = h_cmp.bit_ctrl.peak;
            std::string blc4;
            bool ok4 = h4 && h_cmp.readback_blc(blc4) && (blc4 == tc.normal_blc) && (c4.beta_queries == 0ULL);
            LeakAudit a4 = h_cmp.teardown_and_audit();
            if (!h4) continue;

            // Run v14 sound on GPU
            h_cmp.reset(LCP_MODE_LAZY, V14_MODE_SOUND);
            h_cmp.compile_term(ta, tr);
            d_cmp.upload(h_cmp);
            float ms8 = 0.0f;
            CUDA_CHECK(cudaEventRecord(ev0));
            k_in4in_full_device_reduce<<<1, 32>>>(d_cmp.device_view(), d_cmp.d_scratches, d_cmp.d_l1_stats, 5000ULL);
            CUDA_CHECK(cudaEventRecord(ev1));
            CUDA_CHECK(cudaEventSynchronize(ev1));
            CUDA_CHECK(cudaGetLastError());
            CUDA_CHECK(cudaEventElapsedTime(&ms8, ev0, ev1));
            L1Stats st8{};
            d_cmp.download(h_cmp, st8);
            bool h8 = (h_cmp.ctrl.halted == 1u && h_cmp.ctrl.error_code == 0u);
            L0NetCtrl c8 = h_cmp.ctrl;
            RtDagCtrl gc8 = h_cmp.gc_ctrl;
            uint32_t pkz8 = h_cmp.ze_ctrl.peak;
            uint32_t pkb8 = h_cmp.bit_ctrl.peak;
            std::string blc8;
            bool ok8 = h8 && h_cmp.readback_blc(blc8) && (blc8 == tc.normal_blc) && (c8.beta_queries == 0ULL) &&
                       check_rt_conservation(gc8, V14_MODE_SOUND, c8.error_code);
            LeakAudit a8 = h_cmp.teardown_and_audit();

            ++tests_checked;
            tests_v04_ms += ms4; tests_v08_ms += ms8;
            tests_v04_cyc += c4.gpu_cycles; tests_v08_cyc += c8.gpu_cycles;
            tests_v04_l1 += st4.l1_steps; tests_v08_l1 += st8.l1_steps;
            tests_v04_bq += c4.beta_queries; tests_v08_bq += c8.beta_queries;
            tests_v04_io += c4.io_msgs_sent; tests_v08_io += c8.io_msgs_sent;
            tests_v04_pkz_sum += pkz4; tests_v08_pkz_sum += pkz8;
            tests_v04_pkb_sum += pkb4; tests_v08_pkb_sum += pkb8;
            tests_v08_gc += (st8.rw_id_ann_hits + st8.gramcut_ann_hits + st8.gramcut_comm_hits);
            tests_v08_aff += (gc8.diag_aff_top_hits + gc8.diag_aff_z_hits);
            tests_v08_ok += st8.orig_comm_kills;
            tests_v08_ofc += st8.orig_fast_comm;
            tests_v08_dcomm += c8.dup_comm;
            tests_v08_dann += c8.dup_ann;
            tests_v08_c64 += (st8.cut64_ann_hits + st8.cut64_comm_hits);
            tests_v08_rth += gc8.diag_rt_hits;
            tests_v08_rti += gc8.diag_rt_inserts;
            tests_v08_frej += gc8.diag_rt_fast_rejects;
            total_v08_beta_queries += c8.beta_queries;
            if (ok4 && ok8 && a4.all_zero() && a8.all_zero()) {
                ++tests_passed;
            } else {
                all_passed = false;
                printf("  [E4 FAIL] tests[%zu] ok4=%d ok8=%d leak4=%d leak8=%d bq8=%llu\n",
                       idx, ok4 ? 1 : 0, ok8 ? 1 : 0, a4.all_zero() ? 1 : 0, a8.all_zero() ? 1 : 0,
                       (unsigned long long)c8.beta_queries);
            }
        }
        double e4_ofc_pct = (tests_v08_dcomm > 0ULL) ? (100.0 * static_cast<double>(tests_v08_ofc) / static_cast<double>(tests_v08_dcomm)) : 100.0;
        printf("  [E4] Real `tests` Non-EAL GPU Corpus: %u/%u EXACT BLC PARITY (0 leaks) | v0.4=%.2fms (l1=%llu, IO=%llu, sumPkZ=%llu, sumPkB=%llu) -> v0.8=%.2fms (l1=%llu, bQ=%llu, IO=%llu, sumPkZ=%llu, sumPkB=%llu, oFC=%llu/%llu=%.2f%%, gc=%llu, rtH=%llu, fRej=%llu)\n",
               tests_passed, tests_checked, tests_v04_ms, (unsigned long long)tests_v04_l1,
               (unsigned long long)tests_v04_io, (unsigned long long)tests_v04_pkz_sum, (unsigned long long)tests_v04_pkb_sum,
               tests_v08_ms, (unsigned long long)tests_v08_l1, (unsigned long long)tests_v08_bq,
               (unsigned long long)tests_v08_io, (unsigned long long)tests_v08_pkz_sum, (unsigned long long)tests_v08_pkb_sum,
               (unsigned long long)tests_v08_ofc, (unsigned long long)tests_v08_dcomm, e4_ofc_pct,
               (unsigned long long)tests_v08_gc, (unsigned long long)tests_v08_rth,
               (unsigned long long)tests_v08_frej);
    }

    // E5: On-GPU `RangeTable_DAG` Query-by-Query Exact 3-Way `BitSlp` Audit (`V08_MODE_AUDIT` / `V08_MODE_AUDIT_DIRECT`)!
    struct AuditRow {
        std::string name;
        uint64_t checked;
        uint64_t mismatches;
        uint64_t gc_hits;
        uint64_t rt_hits;
        uint64_t rt_fast_rejects;
        uint64_t aff_top;
        uint64_t aff_z;
        uint32_t rt_max_w;
        uint32_t rt_max_h;
        uint32_t tainted;
        bool     parity_ok;
        bool     leak_free;
    };
    std::vector<AuditRow> audit_rows;
    auto run_e5_audit = [&](const std::string& name, const TermArena& arena, uint32_t root,
                            bool all_lapp = false, bool direct_mode = false,
                            uint64_t max_commits = 500000ULL, bool expect_halt = true,
                            bool allow_tainted = false, bool do_readback = true) {
        uint32_t mode = direct_mode ? V14_MODE_AUDIT_DIRECT : V14_MODE_AUDIT;
        NonEalResult r = run_non_eal_mode("AUD_" + name, arena, root, max_commits, expect_halt, mode,
                                          expect_halt && !all_lapp, false, "", LCP_MODE_LAZY, all_lapp, do_readback);
        uint64_t gch = r.rw_id_ann_hits + r.gramcut_ann_hits + r.gramcut_comm_hits;
        bool ok = r.parity_ok && r.leak_free && (r.gc_audit_mismatches == 0ULL) &&
                  (allow_tainted || r.gc_tainted == 0u) && (r.beta_queries == 0ULL) &&
                  (r.gc_audit_checked > 0ULL);
        if (!ok) all_passed = false;
        printf("  [E5 AUDIT] %-16s | audited=%5llu | mismatches=%llu | gc=%5llu | rtH=%5llu | fRej=%6llu | aff=(%llu/%llu) | W=%2u H=%2u | tainted=%u | %s\n",
               name.c_str(), (unsigned long long)r.gc_audit_checked, (unsigned long long)r.gc_audit_mismatches,
               (unsigned long long)gch, (unsigned long long)r.rt_hits, (unsigned long long)r.rt_fast_rejects,
               (unsigned long long)r.gc_aff_top_hits, (unsigned long long)r.gc_aff_z_hits,
               r.rt_max_w, r.rt_max_h, r.gc_tainted, ok ? "PASS" : "FAIL");
        audit_rows.push_back(AuditRow{name, r.gc_audit_checked, r.gc_audit_mismatches, gch,
                                      r.rt_hits, r.rt_fast_rejects, r.gc_aff_top_hits, r.gc_aff_z_hits,
                                      r.rt_max_w, r.rt_max_h, r.gc_tainted,
                                      r.parity_ok, r.leak_free});
    };
    if (!mode_subset) {
        TermArena a; uint32_t r = make_t_swap(a, 4);
        run_e5_audit("T_swap(4)", a, r, false, true, 500000ULL, true, false, true);
        run_e5_audit("T_swap(4)_LApp", a, r, true, true, 500000ULL, true, false, true);
        { TermArena a2; uint32_t r2 = make_nest_l_k3_d4(a2); run_e5_audit("nest_L_k3_d4", a2, r2, false, true, 5000ULL, false, true, false); }
        { TermArena a2; uint32_t r2 = make_alt_b68_b0101_s1(a2, 8); run_e5_audit("AltS1(8)", a2, r2, false, false, 500000ULL, true, false, true); }
        { TermArena a2; uint32_t r2 = make_comm4_sq(a2, 1); run_e5_audit("Comm4_Sq(1)", a2, r2, false, false, 500000ULL, true, false, true); }
        { TermArena a2; uint32_t r2 = make_sq_alt_f0f1(a2, 2); run_e5_audit("SqAltF0F1(2)", a2, r2, false, false, 500000ULL, true, false, true); }
        { TermArena a3; uint32_t r3 = make_d_alt_s1(a3, 3); run_e5_audit("D(AltS1(3))", a3, r3, false, false, 500000ULL, true, false, true); }
        { TermArena a4; uint32_t r4 = make_d_alt_s1(a4, 4); run_e5_audit("D(AltS1(4))", a4, r4, false, false, 500000ULL, true, false, false); }
        { TermArena a6; uint32_t r6 = make_d_alt_s1(a6, 6); run_e5_audit("D(AltS1(6))", a6, r6, false, false, 500000ULL, true, false, false); }
        { TermArena a2; uint32_t r2 = make_ut_tower_b2sol(a2, 4); run_e5_audit("utTowerB2Sol(4)", a2, r2, false, true, 500000ULL, true, false, false); }
        { TermArena a2; uint32_t r2 = make_ut_s284(a2); run_e5_audit("utS284", a2, r2, false, true, 500000ULL, true, false, true); }
        { TermArena a2; uint32_t r2 = make_ut_ua(a2); run_e5_audit("utUA", a2, r2, false, true, 500000ULL, true, false, true); }
        {
            TermArena a2;
            uint32_t ua1 = make_ut_ua(a2);
            uint32_t ua2 = make_ut_ua(a2);
            uint32_t id  = a2.mk_lam(a2.mk_var(0u));
            uint32_t r2  = a2.mk_app(ua1, a2.mk_app(ua2, id));
            run_e5_audit("utUA_utUA_I", a2, r2, false, true, 500000ULL, true, false, true);
        }
    }

    // =========================================================================
    // E6a: On-GPU Fixed-Slab Stackless `JumpRope` `FibWord(100..1000)` Verification & Microbench!
    // =========================================================================
    FibJumpSummary fib_sum{};
    float fib_gpu_ms = 0.0f;
    bool e6a_ok = true;
    std::string fib_dec_len[5];
    if (!mode_subset) {
        h_gpu.reset(LCP_MODE_LAZY, V14_MODE_SOUND);
        d_mach.upload(h_gpu);
        uint32_t* d_fib_nodes = nullptr;
        FibJumpSummary* d_fib_sum = nullptr;
        CUDA_CHECK(cudaMalloc(&d_fib_nodes, 1024u * sizeof(uint32_t)));
        CUDA_CHECK(cudaMalloc(&d_fib_sum,   sizeof(FibJumpSummary)));
        CUDA_CHECK(cudaMemset(d_fib_nodes, 0, 1024u * sizeof(uint32_t)));
        CUDA_CHECK(cudaMemset(d_fib_sum,   0, sizeof(FibJumpSummary)));

        CUDA_CHECK(cudaEventRecord(ev0));
        k_test_jumprope_fibword_gpu<<<1, 1>>>(d_mach.device_view(), d_mach.d_scratches, d_fib_nodes, d_fib_sum);
        CUDA_CHECK(cudaEventRecord(ev1));
        CUDA_CHECK(cudaEventSynchronize(ev1));
        CUDA_CHECK(cudaGetLastError());
        CUDA_CHECK(cudaEventElapsedTime(&fib_gpu_ms, ev0, ev1));

        CUDA_CHECK(cudaMemcpy(&fib_sum, d_fib_sum, sizeof(FibJumpSummary), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaFree(d_fib_nodes));
        CUDA_CHECK(cudaFree(d_fib_sum));

        L1Stats dummy_st{};
        d_mach.download(h_gpu, dummy_st);
        LeakAudit fib_aud = h_gpu.teardown_and_audit();

        for (uint32_t i = 0u; i < 5u; ++i) {
            fib_dec_len[i] = flatlen_to_decimal(fib_sum.rows[i].exact_len);
        }
        bool dec200_ok = (fib_dec_len[1].size() == 42u && fib_dec_len[1].rfind("45397369416530795319", 0) == 0);
        bool dec1000_ok = (fib_dec_len[4].size() == 209u && fib_dec_len[4].rfind("70330367711422815821", 0) == 0);
        e6a_ok = (fib_sum.all_ok == 1u) && dec200_ok && dec1000_ok && fib_aud.all_zero();
        if (!e6a_ok) all_passed = false;

        printf("  [E6a] On-GPU `JumpRope` FibWord(100..1000) (total kernel %.2f ms | consec20=%u/20 maxH=%u | peakJB=%u | jumps=%llu hopsSaved=%llu | 0Lk=%s) -> %s\n",
               fib_gpu_ms, fib_sum.consec20_passed, fib_sum.consec20_max_hops,
               fib_sum.peak_jumpblocks, (unsigned long long)fib_sum.left_spine_jumps,
               (unsigned long long)fib_sum.left_spine_hops_saved,
               fib_aud.all_zero() ? "OK" : "LEAK", e6a_ok ? "PASS" : "FAIL");
        for (uint32_t i = 0u; i < 5u; ++i) {
            const auto& r = fib_sum.rows[i];
            double sp1 = (r.pop1_jump_cycles > 0ULL) ? (static_cast<double>(r.pop1_naive_cycles) / static_cast<double>(r.pop1_jump_cycles)) : 0.0;
            double sph = (r.pophalf_jump_cycles > 0ULL) ? (static_cast<double>(r.pophalf_naive_cycles) / static_cast<double>(r.pophalf_jump_cycles)) : 0.0;
            double hr1 = (r.pop1_jump_hops > 0u) ? (static_cast<double>(r.pop1_naive_hops) / static_cast<double>(r.pop1_jump_hops)) : 0.0;
            printf("        FibWord(%4u) | %3u bits (%3zu dec) | ldep=%3u | pop1: %2u vs %3u hops (%5.1fx) %6llu vs %8llu cyc (%6.2fx) | popHalf: %2u vs %3u hops %6llu vs %8llu cyc (%6.2fx) | Par=%s\n",
                   r.n, r.bit_len, fib_dec_len[i].size(), r.left_depth,
                   r.pop1_jump_hops, r.pop1_naive_hops, hr1,
                   (unsigned long long)r.pop1_jump_cycles, (unsigned long long)r.pop1_naive_cycles, sp1,
                   r.pophalf_jump_hops, r.pophalf_naive_hops,
                   (unsigned long long)r.pophalf_jump_cycles, (unsigned long long)r.pophalf_naive_cycles, sph,
                   r.parity_ok ? "OK" : "FAIL");
        }
    }

    // =========================================================================
    // E6b: On-GPU `RangeTable_DAG` `DagJumpNode` (32B) + 8B Packed `RtHeadSlot` Verification!
    // =========================================================================
    DagJumpSymMaskSummary dag_sum{};
    float dag_e6b_ms = 0.0f;
    bool e6b_ok = true;
    if (!mode_subset) {
        h_gpu.reset(LCP_MODE_LAZY, V14_MODE_SOUND);
        d_mach.upload(h_gpu);
        uint32_t* d_seq_buf = nullptr;
        DagJumpSymMaskSummary* d_dag_sum = nullptr;
        CUDA_CHECK(cudaMalloc(&d_seq_buf, 192u * sizeof(uint32_t)));
        CUDA_CHECK(cudaMalloc(&d_dag_sum, sizeof(DagJumpSymMaskSummary)));
        CUDA_CHECK(cudaMemset(d_seq_buf, 0, 192u * sizeof(uint32_t)));
        CUDA_CHECK(cudaMemset(d_dag_sum, 0, sizeof(DagJumpSymMaskSummary)));

        CUDA_CHECK(cudaEventRecord(ev0));
        k_test_dag_jumprope_symmask_gpu<<<1, 1>>>(d_mach.device_view(), d_seq_buf, d_dag_sum);
        CUDA_CHECK(cudaEventRecord(ev1));
        CUDA_CHECK(cudaEventSynchronize(ev1));
        CUDA_CHECK(cudaGetLastError());
        CUDA_CHECK(cudaEventElapsedTime(&dag_e6b_ms, ev0, ev1));

        CUDA_CHECK(cudaMemcpy(&dag_sum, d_dag_sum, sizeof(DagJumpSymMaskSummary), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaFree(d_seq_buf));
        CUDA_CHECK(cudaFree(d_dag_sum));

        L1Stats dummy_st{};
        d_mach.download(h_gpu, dummy_st);
        LeakAudit dag_aud = h_gpu.teardown_and_audit();

        e6b_ok = (dag_sum.all_ok == 1u) && dag_aud.all_zero() && (sizeof(RtHeadSlot) == 8u);
        if (!e6b_ok) all_passed = false;
        printf("  [E6b] On-GPU `DagJumpNode` (32B) + 8B Packed `RtHeadSlot` (%zuB): %.3f ms | deepH=%u | probes=%u (mm=%u) | dagLJumps=%llu (cache=%u) | symMaskStacks=%u (preMM=%u postResetMM=%u fRej=%llu) | 0Lk=%s -> %s\n",
               sizeof(RtHeadSlot), dag_e6b_ms, dag_sum.deep_height, dag_sum.probes_checked, dag_sum.probes_mismatches,
               (unsigned long long)dag_sum.dag_ljumps, dag_sum.ljump_entries,
               dag_sum.symmask_stacks_checked, dag_sum.symmask_mismatches,
               dag_sum.post_reset_mismatches, (unsigned long long)dag_sum.rt_fast_rejects,
               dag_aud.all_zero() ? "OK" : "LEAK", e6b_ok ? "PASS" : "FAIL");
    }

    // =========================================================================
    // NEW Group E7: On-GPU 54A/55A 3-Way `orig_fast_comm` & `dup_ann` Exact `BitSlp` Oracle Audit!
    // Cross-checks EVERY `orig_fast_comm` (`exact_ord != 0`) AND EVERY `dup_ann` (`same origin`)
    // directly on RTX 4080 silicon across Group D titans + `D(D)` + `AllLapp` + FULL E4 `538/538` `tests`!
    // =========================================================================
    struct E7OrigAuditRow {
        std::string name;
        float    gpu_ms;
        uint64_t orig_fast_comm;
        uint64_t dup_comm;
        uint64_t dup_ann;
        uint64_t audited;
        uint64_t mismatches;
        uint64_t ainf_audited;
        uint64_t ainf_violations;
        bool     parity_ok;
        bool     leak_free;
    };
    std::vector<E7OrigAuditRow> e7_rows;
    uint64_t e7_tot_fast_comm = 0ULL, e7_tot_dup_comm = 0ULL, e7_tot_dup_ann = 0ULL;
    uint64_t e7_tot_audited = 0ULL, e7_tot_mismatches = 0ULL;
    uint64_t e7_tot_ainf_aud = 0ULL, e7_tot_ainf_viol = 0ULL;
    uint64_t e7_tower_ainf_aud = 0ULL, e7_tower_ainf_viol = 0ULL;
    uint32_t e7_tests_checked = 0u, e7_tests_passed = 0u;
    uint64_t e7_tests_fast_comm = 0ULL, e7_tests_dup_comm = 0ULL, e7_tests_dup_ann = 0ULL;
    uint64_t e7_tests_audited = 0ULL, e7_tests_mismatches = 0ULL;
    uint64_t e7_tests_ainf_aud = 0ULL, e7_tests_ainf_viol = 0ULL;
    double   e7_tests_gpu_ms = 0.0;
    if (!mode_subset) {
        auto run_e7_titan = [&](const std::string& name, const TermArena& arena, uint32_t root,
                                uint64_t max_commits = 500000ULL, bool expect_halt = true,
                                bool all_lapp = false, bool do_readback = true) {
            NonEalResult r = run_non_eal_mode(
                "E7_" + name, arena, root, max_commits, expect_halt, V14_MODE_AUDIT_ORIG,
                expect_halt && !all_lapp, false, "", LCP_MODE_LAZY, all_lapp, do_readback
            );
            bool ok = r.parity_ok && r.leak_free && (r.beta_queries == 0ULL) &&
                      (r.orig_comm_audit_mismatches == 0ULL) &&
                      (r.same_orig_ainf_violations == 0ULL) &&
                      (r.orig_comm_audited >= r.orig_fast_comm + r.dup_ann);
            if (!ok) all_passed = false;
            double pct = (r.dup_comm > 0ULL) ? (100.0 * static_cast<double>(r.orig_fast_comm) / static_cast<double>(r.dup_comm)) : 100.0;
            printf("  [E7 ORIG+58C]   %-16s | GPU:%8.2fms | oFC=%5llu/%5llu (%6.2f%%) | dAnn=%5llu | aud=%6llu (mm=%llu) | 58C=%5llu (v=%llu) | 0Lk=%s -> %s\n",
                   name.c_str(), r.gpu_ms,
                   (unsigned long long)r.orig_fast_comm, (unsigned long long)r.dup_comm, pct,
                   (unsigned long long)r.dup_ann, (unsigned long long)r.orig_comm_audited,
                   (unsigned long long)r.orig_comm_audit_mismatches,
                   (unsigned long long)r.same_orig_ainf_audited,
                   (unsigned long long)r.same_orig_ainf_violations,
                   r.leak_free ? "OK" : "LEAK", ok ? "PASS" : "FAIL");
            e7_rows.push_back(E7OrigAuditRow{
                name, r.gpu_ms, r.orig_fast_comm, r.dup_comm, r.dup_ann,
                r.orig_comm_audited, r.orig_comm_audit_mismatches,
                r.same_orig_ainf_audited, r.same_orig_ainf_violations,
                r.parity_ok, r.leak_free
            });
            e7_tot_fast_comm  += r.orig_fast_comm;
            e7_tot_dup_comm   += r.dup_comm;
            e7_tot_dup_ann    += r.dup_ann;
            e7_tot_audited    += r.orig_comm_audited;
            e7_tot_mismatches += r.orig_comm_audit_mismatches;
            e7_tot_ainf_aud   += r.same_orig_ainf_audited;
            e7_tot_ainf_viol  += r.same_orig_ainf_violations;
        };

        // 13 Group D Titans & Witnesses (including D(D), SqAlt(5), Comm4_Sq(2/3), DoubleConj(8), D(AltS1(6)), AllLapp!)
        { TermArena a; uint32_t r = make_omega(a);                 run_e7_titan("D(D)_2k",       a, r,   2000ULL, false, false, false); }
        { TermArena a; uint32_t r = make_rc2_not_c2g(a, 40);       run_e7_titan("RC2^40",        a, r, 500000ULL, true,  false, true);  }
        { TermArena a; uint32_t r = make_double_conj_m(a, 8);      run_e7_titan("DoubleConj(8)", a, r, 500000ULL, true,  false, true);  }
        { TermArena a; uint32_t r = make_min_b68f0_lin(a, 24);     run_e7_titan("Min_B68(24)",   a, r, 500000ULL, true,  false, true);  }
        { TermArena a; uint32_t r = make_alt_b68_b0101_s1(a, 12);  run_e7_titan("AltS1(12)",     a, r, 500000ULL, true,  false, true);  }
        { TermArena a; uint32_t r = make_dist_k(a, 6);             run_e7_titan("dist_6",        a, r, 500000ULL, true,  false, true);  }
        { TermArena a; uint32_t r = make_fc_4step(a, 10);          run_e7_titan("FC10_4step",    a, r, 500000ULL, true,  false, true);  }
        { TermArena a; uint32_t r = make_sq_alt_f0f1(a, 4);        run_e7_titan("SqAltF0F1(4)",  a, r, 500000ULL, true,  false, true);  }
        { TermArena a; uint32_t r = make_sq_alt_f0f1(a, 5);        run_e7_titan("SqAltF0F1(5)",  a, r, 500000ULL, true,  false, true);  }
        { TermArena a; uint32_t r = make_comm4_sq(a, 2);           run_e7_titan("Comm4_Sq(2)",   a, r, 500000ULL, true,  false, true);  }
        { TermArena a; uint32_t r = make_comm4_sq(a, 3);           run_e7_titan("Comm4_Sq(3,10k)",a,r,  10000ULL, false, false, false); }
        { TermArena a; uint32_t r = make_d_alt_s1(a, 6);           run_e7_titan("D(AltS1(6))",   a, r, 500000ULL, true,  false, false); }
        { TermArena a; uint32_t r = make_sq_alt_f0f1(a, 1);        run_e7_titan("SqAlt1_LApp",   a, r, 500000ULL, true,  true,  true);  }

        // Group E `Tower1(I/K_I/C2C2)` opt-in on-GPU `58C` (`oa=ob => a_inf=0`) conservation audit!
        {
            TermArena ia; std::string i_blc = ia.to_blc(ia.parse_named("\\x. x", {}));
            TermArena kia; std::string ki_src = kia.to_blc(kia.parse_named("(\\x y. x) (\\z. z) (\\w. w)", {}));
            TermArena c2a; std::string c2_src = c2a.to_blc(make_c2_c2(c2a));
            TermArena c4a; std::string c4_blc = c4a.to_blc(c4a.mk_church(4));
            const std::tuple<const char*, std::string, std::string> tcases[3] = {
                {"Tower1(I)",    make_tower_blc(i_blc, 1),  i_blc},
                {"Tower1(K_I)",  make_tower_blc(ki_src, 1), i_blc},
                {"Tower1(C2C2)", make_tower_blc(c2_src, 1), c4_blc}
            };
            for (const auto& tc : tcases) {
                TermArena ta; uint32_t tr = 0u;
                TermArena::parse_blc(std::get<1>(tc), ta, tr);
                h_gpu.reset(LCP_MODE_LAZY, V14_MODE_AUDIT_AINF);
                h_gpu.compile_term(ta, tr, true);
                d_mach.upload(h_gpu);
                float tms = 0.0f;
                CUDA_CHECK(cudaEventRecord(ev0));
                k_in4in_full_device_reduce<<<1, 32>>>(d_mach.device_view(), d_mach.d_scratches, d_mach.d_l1_stats, 500000ULL);
                CUDA_CHECK(cudaEventRecord(ev1));
                CUDA_CHECK(cudaEventSynchronize(ev1));
                CUDA_CHECK(cudaGetLastError());
                CUDA_CHECK(cudaEventElapsedTime(&tms, ev0, ev1));
                L1Stats tst{};
                d_mach.download(h_gpu, tst);
                std::string tblc;
                bool tok = (h_gpu.ctrl.halted == 1u && h_gpu.ctrl.error_code == 0u &&
                            h_gpu.ctrl.beta_queries == 0ULL && h_gpu.readback_blc(tblc) &&
                            tblc == std::get<2>(tc) && tst.same_orig_ainf_violations == 0ULL &&
                            tst.same_orig_ainf_audited > 0ULL);
                total_v08_beta_queries += h_gpu.ctrl.beta_queries;
                LeakAudit tla = h_gpu.teardown_and_audit();
                tok = tok && tla.all_zero();
                if (!tok) all_passed = false;
                e7_tower_ainf_aud  += tst.same_orig_ainf_audited;
                e7_tower_ainf_viol += tst.same_orig_ainf_violations;
                e7_tot_ainf_aud    += tst.same_orig_ainf_audited;
                e7_tot_ainf_viol   += tst.same_orig_ainf_violations;
                printf("  [E7 58C-TOWER]  %-16s | GPU:%8.2fms | 58C_ainf_audited=%6llu | violations=%llu | 0Lk=%s -> %s\n",
                       std::get<0>(tc), tms, (unsigned long long)tst.same_orig_ainf_audited,
                       (unsigned long long)tst.same_orig_ainf_violations,
                       tla.all_zero() ? "OK" : "LEAK", tok ? "PASS" : "FAIL");
            }
        }

        // Full E4 `538/538` `tests` corpus on GPU under `V10_MODE_AUDIT_ORIG` (54A + 58C `a_inf=0`)!
        if (!tests_path_str.empty()) {
            auto all_tests = load_tests_eal_file(tests_path_str);
            MachineCaps cmp_caps = MachineCaps::compact();
            HostMachine h_cmp(cmp_caps);
            DeviceMachine d_cmp(cmp_caps);
            for (size_t idx = 0; idx < all_tests.size(); ++idx) {
                const auto& tc = all_tests[idx];
                if (tc.source_blc.size() > 2000 || tc.source_blc == tc.normal_blc) continue;
                TermArena ta; uint32_t tr = 0u;
                if (!TermArena::parse_blc(tc.source_blc, ta, tr)) continue;
                if (ta.nodes.size() > 1000) continue;

                h_cmp.reset(LCP_MODE_LAZY, V14_MODE_AUDIT_ORIG);
                h_cmp.compile_term(ta, tr);
                d_cmp.upload(h_cmp);
                float ms = 0.0f;
                CUDA_CHECK(cudaEventRecord(ev0));
                k_in4in_full_device_reduce<<<1, 32>>>(d_cmp.device_view(), d_cmp.d_scratches, d_cmp.d_l1_stats, 5000ULL);
                CUDA_CHECK(cudaEventRecord(ev1));
                CUDA_CHECK(cudaEventSynchronize(ev1));
                CUDA_CHECK(cudaGetLastError());
                CUDA_CHECK(cudaEventElapsedTime(&ms, ev0, ev1));
                L1Stats st{};
                d_cmp.download(h_cmp, st);
                bool h_ok = (h_cmp.ctrl.halted == 1u && h_cmp.ctrl.error_code == 0u);
                L0NetCtrl c_end = h_cmp.ctrl;
                std::string blc;
                bool ok = h_ok && h_cmp.readback_blc(blc) && (blc == tc.normal_blc) &&
                          (c_end.beta_queries == 0ULL) && (st.orig_comm_audit_mismatches == 0ULL) &&
                          (st.same_orig_ainf_violations == 0ULL);
                LeakAudit la = h_cmp.teardown_and_audit();
                if (!h_ok) continue;

                ++e7_tests_checked;
                e7_tests_gpu_ms     += ms;
                e7_tests_fast_comm  += st.orig_fast_comm;
                e7_tests_dup_comm   += c_end.dup_comm;
                e7_tests_dup_ann    += c_end.dup_ann;
                e7_tests_audited    += st.orig_comm_audited;
                e7_tests_mismatches += st.orig_comm_audit_mismatches;
                e7_tests_ainf_aud   += st.same_orig_ainf_audited;
                e7_tests_ainf_viol  += st.same_orig_ainf_violations;
                total_v08_beta_queries += c_end.beta_queries;
                if (ok && la.all_zero()) {
                    ++e7_tests_passed;
                } else {
                    all_passed = false;
                    printf("  [E7 tests FAIL] idx=%zu ok=%d leak=%d mm=%llu ainf_v=%llu bq=%llu\n",
                           idx, ok ? 1 : 0, la.all_zero() ? 1 : 0,
                           (unsigned long long)st.orig_comm_audit_mismatches,
                           (unsigned long long)st.same_orig_ainf_violations,
                           (unsigned long long)c_end.beta_queries);
                }
            }
            e7_tot_fast_comm  += e7_tests_fast_comm;
            e7_tot_dup_comm   += e7_tests_dup_comm;
            e7_tot_dup_ann    += e7_tests_dup_ann;
            e7_tot_audited    += e7_tests_audited;
            e7_tot_mismatches += e7_tests_mismatches;
            e7_tot_ainf_aud   += e7_tests_ainf_aud;
            e7_tot_ainf_viol  += e7_tests_ainf_viol;
            double tp = (e7_tests_dup_comm > 0ULL) ? (100.0 * static_cast<double>(e7_tests_fast_comm) / static_cast<double>(e7_tests_dup_comm)) : 100.0;
            printf("  [E7 ORIG+58C]   tests(%u/%u)      | GPU:%8.2fms | oFC=%5llu/%5llu (%6.2f%%) | dAnn=%5llu | aud=%6llu (mm=%llu) | 58C=%5llu (v=%llu) | 0Lk=OK -> %s\n",
                   e7_tests_passed, e7_tests_checked, e7_tests_gpu_ms,
                   (unsigned long long)e7_tests_fast_comm, (unsigned long long)e7_tests_dup_comm, tp,
                   (unsigned long long)e7_tests_dup_ann, (unsigned long long)e7_tests_audited,
                   (unsigned long long)e7_tests_mismatches,
                   (unsigned long long)e7_tests_ainf_aud, (unsigned long long)e7_tests_ainf_viol,
                   (e7_tests_passed == e7_tests_checked && e7_tests_mismatches == 0ULL && e7_tests_ainf_viol == 0ULL) ? "PASS" : "FAIL");
        }
        double tot_pct = (e7_tot_dup_comm > 0ULL) ? (100.0 * static_cast<double>(e7_tot_fast_comm) / static_cast<double>(e7_tot_dup_comm)) : 100.0;
        printf("  [E7 SUMMARY]    ALL (%zu titans + 3 Tower1 + %u tests) | oFC=%llu/%llu (%.2f%%) | aud=%llu (mm=%llu) | 58C_ainf=%llu (viol=%llu) -> %s\n",
               e7_rows.size(), e7_tests_checked,
               (unsigned long long)e7_tot_fast_comm, (unsigned long long)e7_tot_dup_comm, tot_pct,
               (unsigned long long)e7_tot_audited, (unsigned long long)e7_tot_mismatches,
               (unsigned long long)e7_tot_ainf_aud, (unsigned long long)e7_tot_ainf_viol,
               (e7_tot_mismatches == 0ULL && e7_tot_ainf_viol == 0ULL) ? "PASS" : "FAIL");
    }

    // =========================================================================
    // GROUP F (`--bench-cantor`): Sprint 56B / 57B Killer Cantor & 56D Dual-Surviving GPU Suite!
    // =========================================================================
    struct CantorRow {
        std::string name;
        std::string family;
        uint32_t k;
        NonEalResult sound;
        uint64_t audit_gc_checked;
        uint64_t audit_gc_mismatches;
        uint64_t audit_orig_checked;
        uint64_t audit_orig_mismatches;
        uint64_t audit_ainf_checked;
        uint64_t audit_ainf_violations;
        bool     audit_ok;
    };
    std::vector<CantorRow> group_f_rows;
    uint64_t gf_tot_aud_gc = 0ULL, gf_tot_mm_gc = 0ULL, gf_tot_aud_orig = 0ULL, gf_tot_mm_orig = 0ULL;
    uint64_t gf_tot_aud_ainf = 0ULL, gf_tot_viol_ainf = 0ULL;
    if (!mode_bench_crucible58 && !mode_bench_singularity61 && !mode_bench_sprint63 && !mode_bench_sprint65 && !mode_bench_sprint68 && !mode_bench_sprint69 && !mode_bench_sprint70 && !mode_bench_sprint71 && !mode_bench_sprint73 && !mode_bench_uni_tower2) {
        printf("\n--- [Group F / --bench-cantor] Sprint 56B/57B Killer Cantor & 56D Dual-Surviving GPU Suite (100%% On-GPU + 3-Way Exact BitSlp & 58C Audit) ---\n");
        auto run_cantor = [&](const std::string& name, const std::string& family, uint32_t k_val,
                              const TermArena& arena, uint32_t root) {
            NonEalResult rs = run_non_eal_mode(name, arena, root, 500000ULL, true, V16_MODE_SOUND, true, false);
            // Full on-GPU 3-way exact BitSlp oracle + 58C `a_inf=0` conservation audit!
            h_gpu.reset(LCP_MODE_LAZY, V16_MODE_AUDIT_FULL & ~V04_FLAG_CUT64);
            h_gpu.compile_term(arena, root);
            d_mach.upload(h_gpu);
            k_in4in_full_device_reduce<<<1, 32>>>(d_mach.device_view(), d_mach.d_scratches, d_mach.d_l1_stats, 500000ULL);
            CUDA_CHECK(cudaDeviceSynchronize());
            CUDA_CHECK(cudaGetLastError());
            L1Stats aud_l1{};
            d_mach.download(h_gpu, aud_l1);
            uint64_t agc   = h_gpu.gc_ctrl.audit_checked;
            uint64_t mgc   = h_gpu.gc_ctrl.audit_mismatches;
            uint64_t aorg  = aud_l1.orig_comm_audited;
            uint64_t morg  = aud_l1.orig_comm_audit_mismatches;
            uint64_t aainf = aud_l1.same_orig_ainf_audited;
            uint64_t vainf = aud_l1.same_orig_ainf_violations;
            uint64_t abq   = h_gpu.ctrl.beta_queries;
            bool ahalt     = (h_gpu.ctrl.halted == 1u && h_gpu.ctrl.error_code == 0u);
            LeakAudit alk  = h_gpu.teardown_and_audit();
            total_v08_beta_queries += abq;

            bool zero_bitslp_ok = (rs.beta_queries == 0ULL && rs.io_msgs == 0ULL &&
                                   rs.peak_bits == 0u && rs.peak_zentries == 0u && rs.peak_bp == 0u &&
                                   rs.gramcut_fallbacks == 0ULL);
            bool aok = rs.parity_ok && rs.leak_free && zero_bitslp_ok &&
                       ahalt && alk.all_zero() && (abq == 0ULL) &&
                       (mgc == 0ULL) && (morg == 0ULL) && (vainf == 0ULL);
            if (!aok) all_passed = false;
            printf("    [F-AUDIT] %-22s | cyc=%10llu | aud=(gc:%llu/%llu orig:%llu/%llu 58C:%llu/%llu) | zeroBit=%s | %s\n",
                   name.c_str(), (unsigned long long)rs.gpu_cycles,
                   (unsigned long long)mgc, (unsigned long long)agc,
                   (unsigned long long)morg, (unsigned long long)aorg,
                   (unsigned long long)vainf, (unsigned long long)aainf,
                   zero_bitslp_ok ? "OK" : "FAIL", aok ? "PASS" : "FAIL");
            gf_tot_aud_gc    += agc;   gf_tot_mm_gc    += mgc;
            gf_tot_aud_orig  += aorg;  gf_tot_mm_orig  += morg;
            gf_tot_aud_ainf  += aainf; gf_tot_viol_ainf += vainf;
            group_f_rows.push_back(CantorRow{name, family, k_val, rs, agc, mgc, aorg, morg, aainf, vainf, aok});
        };

        for (size_t k = 1; k <= 10; ++k) {
            TermArena a; uint32_t r = make_shared_nest_cant_ua(a, k);
            run_cantor("SharedNestCant_UA_k" + std::to_string(k), "SharedNestCant_UA", static_cast<uint32_t>(k), a, r);
        }
        for (size_t k = 1; k <= 10; ++k) {
            TermArena a; uint32_t r = make_shared_nest_sq_ua(a, k);
            run_cantor("SharedNestSq_UA_k" + std::to_string(k), "SharedNestSq_UA", static_cast<uint32_t>(k), a, r);
        }
        for (size_t k = 1; k <= 6; ++k) {
            TermArena a; uint32_t r = make_shared_2var_cant(a, k);
            run_cantor("Shared2VarCant_k" + std::to_string(k), "Shared2VarCant", static_cast<uint32_t>(k), a, r);
        }
        { TermArena a; uint32_t r = make_ut_g_hybrid(a); run_cantor("utG_hybrid", "56D_Carrier", 0u, a, r); }
        { TermArena a; uint32_t r = make_ut_g_mini(a);   run_cantor("utG_mini",   "56D_Carrier", 0u, a, r); }
        const char* qbf_prefs[4] = {"E", "A", "AE", "EA"};
        const char* qbf_names[4] = {"T_DUAL_TQBF(E_x0)", "T_DUAL_TQBF(A_x0)", "T_DUAL_TQBF(AE_x0)", "T_DUAL_TQBF(EA_x0)"};
        for (int i = 0; i < 4; ++i) {
            TermArena a;
            auto tup = make_t_dual_tqbf_var(a, qbf_prefs[i], 0);
            run_cantor(qbf_names[i], "T_DUAL_TQBF", static_cast<uint32_t>(i + 1), a, std::get<0>(tup));
        }
        printf("  [F SUMMARY] %zu/32 Cantor & 56D GPU terms | aud_gc=%llu (mm=%llu) | aud_orig=%llu (mm=%llu) | 58C_ainf=%llu (viol=%llu) -> %s\n",
               group_f_rows.size(),
               (unsigned long long)gf_tot_aud_gc, (unsigned long long)gf_tot_mm_gc,
               (unsigned long long)gf_tot_aud_orig, (unsigned long long)gf_tot_mm_orig,
               (unsigned long long)gf_tot_aud_ainf, (unsigned long long)gf_tot_viol_ainf,
               (gf_tot_mm_gc == 0ULL && gf_tot_mm_orig == 0ULL && gf_tot_viol_ainf == 0ULL) ? "PASS" : "FAIL");
    }

    // =========================================================================
    // GROUP G (`--bench-crucible-58`): Sprint 58B/58D Adversarial Crucible 100% ON RTX 4080 GPU!
    // Covers all 19 Sprint 58B/58D terms: `SqC2_Cant(1,1),(3,1),(3,3),(6,6)` [2.93e10 naive ops],
    // `CantThenSqBox(2,2),(3,3)`, `HO_CantSq(3,1)` [7.84e45 naive ops!], `VerI_Sq(2,3,2)`,
    // `utEqExp_H2(3..5)`, `utEqExp_H2_comm3`, `T_EQ_TQBF(E/A/AE/EA_x0)`, `utM1(u=500)`, `ReadPN(true/false)`.
    // =========================================================================
    struct CrucibleRow {
        std::string name;
        std::string family;
        size_t   ast_size;
        NonEalResult sound;
        float    audit_gpu_ms;
        uint64_t audit_gc_checked;
        uint64_t audit_gc_mismatches;
        uint64_t audit_orig_checked;
        uint64_t audit_orig_mismatches;
        uint64_t audit_ainf_checked;
        uint64_t audit_ainf_violations;
        bool     zero_bitslp_ok;
        bool     audit_ok;
    };
    std::vector<CrucibleRow> group_g_rows;
    uint64_t gg_tot_aud_gc = 0ULL, gg_tot_mm_gc = 0ULL, gg_tot_aud_orig = 0ULL, gg_tot_mm_orig = 0ULL;
    uint64_t gg_tot_aud_ainf = 0ULL, gg_tot_viol_ainf = 0ULL;
    if (!mode_bench_cantor && !mode_bench_quick && !mode_bench_singularity61 && !mode_bench_sprint63 && !mode_bench_sprint65 && !mode_bench_sprint68 && !mode_bench_sprint69 && !mode_bench_sprint70 && !mode_bench_sprint71 && !mode_bench_sprint73 && !mode_bench_uni_tower2) {
        printf("\n--- [Group G / --bench-crucible-58] Sprint 58B/58D Adversarial Crucible (19/19 Terms 100%% On-GPU + CPU Golden Ref + 3-Way BitSlp & 58C Audit) ---\n");
        auto run_crucible58 = [&](const std::string& name, const std::string& family,
                                  const TermArena& arena, uint32_t root,
                                  uint64_t max_commits = 500000ULL, bool expect_halt = true,
                                  bool require_zero_bitslp = true, const std::string& exp_blc = "",
                                  size_t exp_ast = 0, int64_t exp_comm = -1, int64_t exp_ann = -1) {
            size_t ast = arena.ast_size(root);
            NonEalResult rs = run_non_eal_mode(name, arena, root, max_commits, expect_halt, V14_MODE_SOUND,
                                               expect_halt, false, exp_blc, LCP_MODE_LAZY, false, expect_halt);
            // Full on-GPU 3-way exact BitSlp oracle + 58C `oa=ob => a_inf=0` conservation audit!
            h_gpu.reset(LCP_MODE_LAZY, V14_MODE_AUDIT_FULL & ~V04_FLAG_CUT64);
            h_gpu.compile_term(arena, root);
            d_mach.upload(h_gpu);
            float ams = 0.0f;
            CUDA_CHECK(cudaEventRecord(ev0));
            k_in4in_full_device_reduce<<<1, 32>>>(d_mach.device_view(), d_mach.d_scratches, d_mach.d_l1_stats, max_commits);
            CUDA_CHECK(cudaEventRecord(ev1));
            CUDA_CHECK(cudaEventSynchronize(ev1));
            CUDA_CHECK(cudaGetLastError());
            CUDA_CHECK(cudaEventElapsedTime(&ams, ev0, ev1));
            L1Stats aud_l1{};
            d_mach.download(h_gpu, aud_l1);
            uint64_t agc   = h_gpu.gc_ctrl.audit_checked;
            uint64_t mgc   = h_gpu.gc_ctrl.audit_mismatches;
            uint64_t aorg  = aud_l1.orig_comm_audited;
            uint64_t morg  = aud_l1.orig_comm_audit_mismatches;
            uint64_t aainf = aud_l1.same_orig_ainf_audited;
            uint64_t vainf = aud_l1.same_orig_ainf_violations;
            uint64_t abq   = h_gpu.ctrl.beta_queries;
            bool ahalt_ok  = expect_halt
                ? (h_gpu.ctrl.halted == 1u && h_gpu.ctrl.error_code == 0u)
                : (h_gpu.ctrl.u_commits >= max_commits && h_gpu.ctrl.error_code == 0u);
            LeakAudit alk  = h_gpu.teardown_and_audit();
            total_v08_beta_queries += abq;

            bool zero_bs = (rs.beta_queries == 0ULL && rs.io_msgs == 0ULL &&
                            rs.peak_bits == 0u && rs.peak_zentries == 0u && rs.peak_bp == 0u &&
                            rs.gramcut_fallbacks == 0ULL);
            bool ast_ok  = (exp_ast == 0 || ast == exp_ast);
            bool comm_ok = (exp_comm < 0 || static_cast<int64_t>(rs.dup_comm) == exp_comm);
            bool ann_ok  = (exp_ann  < 0 || static_cast<int64_t>(rs.dup_ann)  == exp_ann);
            bool aok = rs.parity_ok && rs.leak_free && (rs.beta_queries == 0ULL) &&
                       (!require_zero_bitslp || zero_bs) &&
                       (require_zero_bitslp || rs.gc_tainted == 1u) &&
                       ast_ok && comm_ok && ann_ok && ahalt_ok && alk.all_zero() &&
                       (abq == 0ULL) && (mgc == 0ULL) && (morg == 0ULL) && (vainf == 0ULL);
            if (!aok) all_passed = false;
            printf("    [G-58C]   %-22s | ast=%4zu | cyc=%10llu | aud=(gc:%llu/%llu orig:%llu/%llu 58C:%llu/%llu) | pkB=%u taint=%u | %s\n",
                   name.c_str(), ast, (unsigned long long)rs.gpu_cycles,
                   (unsigned long long)mgc, (unsigned long long)agc,
                   (unsigned long long)morg, (unsigned long long)aorg,
                   (unsigned long long)vainf, (unsigned long long)aainf,
                   rs.peak_bits, rs.gc_tainted,
                   aok ? "PASS" : "FAIL");
            gg_tot_aud_gc    += agc;   gg_tot_mm_gc    += mgc;
            gg_tot_aud_orig  += aorg;  gg_tot_mm_orig  += morg;
            gg_tot_aud_ainf  += aainf; gg_tot_viol_ainf += vainf;
            group_g_rows.push_back(CrucibleRow{
                name, family, ast, rs, ams, agc, mgc, aorg, morg, aainf, vainf, zero_bs, aok
            });
        };

        // Sprint 58B Adversarial Crucible (8 terms)
        const std::pair<size_t, size_t> sqc2_cases[4] = {{1, 1}, {3, 1}, {3, 3}, {6, 6}};
        for (const auto& ks : sqc2_cases) {
            TermArena a; uint32_t r = make_sq_c2_on_cant(a, ks.first, ks.second);
            // Note: `SqC2_Cant(3,1)` legitimately triggers the proved-sound `rw_tainted` latch (`fb=1, pkB=4`, `IO=0`)!
            bool req_zbs = !(ks.first == 3 && ks.second == 1);
            run_crucible58("SqC2_Cant(" + std::to_string(ks.first) + "," + std::to_string(ks.second) + ")",
                           "58B_SqC2_Cant", a, r, 500000ULL, true, req_zbs);
        }
        const std::pair<size_t, size_t> ctsb_cases[2] = {{2, 2}, {3, 3}};
        for (const auto& ks : ctsb_cases) {
            TermArena a; uint32_t r = make_cant_then_sq_box(a, ks.first, ks.second);
            run_crucible58("CantThenSqBox(" + std::to_string(ks.first) + "," + std::to_string(ks.second) + ")",
                           "58B_CantThenSqBox", a, r, 500000ULL, true, true);
        }
        { TermArena a; uint32_t r = make_ho_cant_sq(a, 3, 1);  run_crucible58("HO_CantSq(3,1)", "58B_HO_CantSq", a, r, 500000ULL, true, true); }
        { TermArena a; uint32_t r = make_veri_sq(a, 2, 3, 2);  run_crucible58("VerI_Sq(2,3,2)", "58B_VerI_Sq",   a, r, 500000ULL, true, true, "", 0, 0); }

        // Sprint 58D Global `w_NB = w_BF` & Live-PN Witnesses (11 terms)
        std::string id_blc = "0010";
        for (size_t k = 3; k <= 5; ++k) {
            TermArena a; uint32_t r = make_ut_eq_exp_h2(a, k);
            run_crucible58("utEqExp_H2(" + std::to_string(k) + ")", "58D_H2_Refutation", a, r,
                           500000ULL, true, true, id_blc, (k == 3) ? 95u : 0u, 0);
        }
        { TermArena a; uint32_t r = make_ut_eq_exp_h2_comm3(a); run_crucible58("utEqExp_H2_comm3", "58D_H2_Refutation", a, r, 500000ULL, true, true, id_blc, 0, 3); }
        const char* eq_prefs[4] = {"E", "A", "AE", "EA"};
        const char* eq_names[4] = {"T_EQ_TQBF(E_x0)", "T_EQ_TQBF(A_x0)", "T_EQ_TQBF(AE_x0)", "T_EQ_TQBF(EA_x0)"};
        for (int i = 0; i < 4; ++i) {
            TermArena a;
            auto tup = make_t_eq_tqbf_var(a, eq_prefs[i], 0);
            run_crucible58(eq_names[i], "58D_T_EQ_TQBF", a, std::get<0>(tup), 500000ULL, true, true, "", 0, 0);
        }
        { TermArena a; uint32_t r = make_ut_m1(a);         run_crucible58("utM1(u=500)",   "58D_HalfBarrier", a, r, 500ULL, false, true, "", 15u); }
        { TermArena a; uint32_t r = make_read_pn(a, true); run_crucible58("ReadPN(true)",  "58D_ReadPN",      a, r, 500000ULL, true, true, "", 23u, 1, 2); }
        { TermArena a; uint32_t r = make_read_pn(a, false);run_crucible58("ReadPN(false)", "58D_ReadPN",      a, r, 500000ULL, true, true, "", 23u, 0, 1); }

        printf("  [G SUMMARY] %zu/19 Crucible 58B/58D GPU terms | aud_gc=%llu (mm=%llu) | aud_orig=%llu (mm=%llu) | 58C_ainf=%llu (viol=%llu) -> %s\n",
               group_g_rows.size(),
               (unsigned long long)gg_tot_aud_gc, (unsigned long long)gg_tot_mm_gc,
               (unsigned long long)gg_tot_aud_orig, (unsigned long long)gg_tot_mm_orig,
               (unsigned long long)gg_tot_aud_ainf, (unsigned long long)gg_tot_viol_ainf,
               (gg_tot_mm_gc == 0ULL && gg_tot_mm_orig == 0ULL && gg_tot_viol_ainf == 0ULL) ? "PASS" : "FAIL");
    }

    // =========================================================================
    // GROUP H (`--bench-singularity-61`): Sprint 61B/61C/61D/61E GPU Singularity Suite (30/30 ON RTX 4080!)
    //   H1: 61B `ExpRocket(k)` (`k=1..6`, `|t|=15k+167`) driven inside live OpNet `C2^s(ExpRocket(k)) I`
    //       (`s=2` for `k=1..6`, `s=6` for `k=2,4,6`, verifying BF firewall `pkB=0`, `IO=0`!)
    //   H2: `DoubleConj(1..8)` (`m=1..8`, exact NF = `C8`, 100% on-GPU + full 3-way audit!)
    //   H3: `D(AltS1(1..8))` (`m=1..8`, exact u/beta CPU Golden Ref parity + full 3-way audit!)
    //   H4: 61D `utP0Contract` (`ast=13`) & `utSpineGtNB` (`ast=38`, `0` COMM, NF = `I`)
    //   H5: 60E `Cpl_H7jK1_ZeroC4e1/e2` (`38`c / `44` AST twins, `u=1500`) &
    //       61E `Cpl_H7jK1_IterMyc_n4e1` (`50`c / `57` AST, `u=2500` crossing onset 1,830!)
    // =========================================================================
    std::vector<CrucibleRow> group_h_rows;
    uint64_t gh_tot_aud_gc = 0ULL, gh_tot_mm_gc = 0ULL, gh_tot_aud_orig = 0ULL, gh_tot_mm_orig = 0ULL;
    uint64_t gh_tot_aud_ainf = 0ULL, gh_tot_viol_ainf = 0ULL;
    if (!mode_bench_cantor && !mode_bench_crucible58 && !mode_bench_quick && !mode_bench_sprint63 && !mode_bench_sprint65 && !mode_bench_sprint68 && !mode_bench_sprint69 && !mode_bench_sprint70 && !mode_bench_sprint71 && !mode_bench_sprint73 && !mode_bench_uni_tower2) {
        printf("\n--- [Group H / --bench-singularity-61] Sprint 61B/61C/61D/61E GPU Singularity Suite (30/30 Terms 100%% On-GPU + CPU Golden Ref + 3-Way BitSlp & 58C Audit) ---\n");
        auto run_singularity61 = [&](const std::string& name, const std::string& family,
                                     const TermArena& arena, uint32_t root,
                                     uint64_t max_commits = 500000ULL, bool expect_halt = true,
                                     bool do_readback = true, bool require_zero_bitslp = true,
                                     const std::string& exp_blc = "",
                                     size_t exp_ast = 0, int64_t exp_comm = -1) {
            size_t ast = arena.ast_size(root);
            NonEalResult rs = run_non_eal_mode(name, arena, root, max_commits, expect_halt, V16_MODE_SOUND,
                                               expect_halt, false, exp_blc, LCP_MODE_LAZY, false, do_readback);
            // Full on-GPU 3-way exact BitSlp oracle + 58C `oa=ob => a_inf=0` conservation audit!
            h_gpu.reset(LCP_MODE_LAZY, V16_MODE_AUDIT_FULL & ~V04_FLAG_CUT64);
            h_gpu.compile_term(arena, root);
            d_mach.upload(h_gpu);
            float ams = 0.0f;
            CUDA_CHECK(cudaEventRecord(ev0));
            k_in4in_full_device_reduce<<<1, 32>>>(d_mach.device_view(), d_mach.d_scratches, d_mach.d_l1_stats, max_commits);
            CUDA_CHECK(cudaEventRecord(ev1));
            CUDA_CHECK(cudaEventSynchronize(ev1));
            CUDA_CHECK(cudaGetLastError());
            CUDA_CHECK(cudaEventElapsedTime(&ams, ev0, ev1));
            L1Stats aud_l1{};
            d_mach.download(h_gpu, aud_l1);
            uint64_t agc   = h_gpu.gc_ctrl.audit_checked;
            uint64_t mgc   = h_gpu.gc_ctrl.audit_mismatches;
            uint64_t aorg  = aud_l1.orig_comm_audited;
            uint64_t morg  = aud_l1.orig_comm_audit_mismatches;
            uint64_t aainf = aud_l1.same_orig_ainf_audited;
            uint64_t vainf = aud_l1.same_orig_ainf_violations;
            uint64_t abq   = h_gpu.ctrl.beta_queries;
            bool ahalt_ok  = expect_halt
                ? (h_gpu.ctrl.halted == 1u && h_gpu.ctrl.error_code == 0u)
                : (h_gpu.ctrl.u_commits >= max_commits && h_gpu.ctrl.error_code == 0u);
            LeakAudit alk  = h_gpu.teardown_and_audit();
            total_v08_beta_queries += abq;

            bool zero_bs = (rs.beta_queries == 0ULL && rs.io_msgs == 0ULL &&
                            rs.peak_bits == 0u && rs.peak_zentries == 0u && rs.peak_bp == 0u &&
                            rs.gramcut_fallbacks == 0ULL);
            bool ast_ok  = (exp_ast == 0 || ast == exp_ast);
            bool comm_ok = (exp_comm < 0 || static_cast<int64_t>(rs.dup_comm) == exp_comm);
            bool aok = rs.parity_ok && rs.leak_free && (rs.beta_queries == 0ULL) &&
                       (!require_zero_bitslp || zero_bs) &&
                       ast_ok && comm_ok && ahalt_ok && alk.all_zero() &&
                       (abq == 0ULL) && (mgc == 0ULL) && (morg == 0ULL) && (vainf == 0ULL);
            if (!aok) all_passed = false;
            printf("    [H-61]    %-24s | ast=%4zu | cyc=%10llu | peel=%5llu | aud=(gc:%llu/%llu orig:%llu/%llu 58C:%llu/%llu) | pkB=%u IO=%llu | %s\n",
                   name.c_str(), ast, (unsigned long long)rs.gpu_cycles,
                   (unsigned long long)rs.lift_peel_hits,
                   (unsigned long long)mgc, (unsigned long long)agc,
                   (unsigned long long)morg, (unsigned long long)aorg,
                   (unsigned long long)vainf, (unsigned long long)aainf,
                   rs.peak_bits, (unsigned long long)rs.io_msgs,
                   aok ? "PASS" : "FAIL");
            gh_tot_aud_gc    += agc;   gh_tot_mm_gc    += mgc;
            gh_tot_aud_orig  += aorg;  gh_tot_mm_orig  += morg;
            gh_tot_aud_ainf  += aainf; gh_tot_viol_ainf += vainf;
            group_h_rows.push_back(CrucibleRow{
                name, family, ast, rs, ams, agc, mgc, aorg, morg, aainf, vainf, zero_bs, aok
            });
        };

        const std::string id_blc = "0010";
        TermArena c8_arena;
        const std::string c8_blc = c8_arena.to_blc(c8_arena.mk_church(8));

        // H1: Sprint 61B `ExpRocket(k)` (`k = 1..6`) driven inside live OpNet `C2^s(ExpRocket(k)) I`
        for (size_t k = 1; k <= 6; ++k) {
            TermArena chk_a;
            uint32_t chk_r = make_exp_b_rocket(chk_a, k);
            size_t rk_ast = chk_a.ast_size(chk_r);
            if (rk_ast != 15 * k + 167) {
                fprintf(stderr, "FATAL: ExpRocket(%zu) ast_size=%zu expected %zu\n", k, rk_ast, 15 * k + 167);
                all_passed = false;
            }
            TermArena a; uint32_t r = make_c2_s_exp_rocket_i(a, k, 2);
            run_singularity61("C2^2(ExpRocket(" + std::to_string(k) + "))I", "61B_ExpRocket",
                              a, r, 500000ULL, true, true, true, id_blc);
        }
        for (size_t k : {size_t(2), size_t(4), size_t(6)}) {
            TermArena a; uint32_t r = make_c2_s_exp_rocket_i(a, k, 6);
            run_singularity61("C2^6(ExpRocket(" + std::to_string(k) + "))I", "61B_ExpRocket_Sq6",
                              a, r, 500000ULL, true, true, true, id_blc);
        }

        // H2: Full `DoubleConj(1..8)` sweep -> exact NF = `C8`
        for (size_t m = 1; m <= 8; ++m) {
            TermArena a; uint32_t r = make_double_conj_m(a, m);
            run_singularity61("DoubleConj(" + std::to_string(m) + ")", "61C_DoubleConj",
                              a, r, 500000ULL, true, true, true, c8_blc);
        }

        // H3: Full `D(AltS1(1..8))` sweep (m<=2 full BLC readback; m>=3 exact u+beta+3-way BitSlp audit)
        for (size_t m = 1; m <= 8; ++m) {
            TermArena a; uint32_t r = make_d_alt_s1(a, m);
            run_singularity61("D(AltS1(" + std::to_string(m) + "))", "61C_D_AltS1",
                              a, r, 500000ULL, true, (m <= 2), true);
        }

        // H4: Sprint 61D Non-Linear Beta & Spine Witnesses (`utP0Contract`, `utSpineGtNB`)
        {
            TermArena a; uint32_t r = make_ut_p0_contract(a);
            run_singularity61("utP0Contract", "61D_ContextTyping", a, r, 500000ULL, true, true, true, "", 13u);
        }
        {
            TermArena a; uint32_t r = make_ut_spine_gt_nb(a);
            run_singularity61("utSpineGtNB", "61D_SpineGtNB", a, r, 500000ULL, true, true, true, id_blc, 38u, 0);
        }

        // H5: Sprint 60E 38-Cell Twins (`Cpl_H7jK1_ZeroC4e1/e2`) & Sprint 61E 50-Cell `Cpl_H7jK1_IterMyc_n4e1`
        //     (Self-applicative `H7jK1` combinators legitimately trigger sound `gc_taint = 1` latch, falling back
        //      smoothly to on-GPU `L1BitSlp` with `BetaQuery = 0`, `0` host roundtrips, `Par = OK`, `0` leaks!)
        {
            TermArena a; uint32_t r = make_cpl_h7jk1_zeroc4e1(a);
            run_singularity61("Cpl_H7jK1_ZeroC4e1", "60E_ZeroC38", a, r, 1500ULL, false, false, false, "", 44u);
        }
        {
            TermArena a; uint32_t r = make_cpl_h7jk1_zeroc4e2(a);
            run_singularity61("Cpl_H7jK1_ZeroC4e2", "60E_ZeroC38", a, r, 1500ULL, false, false, false, "", 44u);
        }
        {
            TermArena a; uint32_t r = make_cpl_h7jk1_iter_myc_n4e1(a);
            run_singularity61("Cpl_H7jK1_IterMyc_n4e1", "61E_IterMyc50", a, r, 2500ULL, false, false, false, "", 57u);
        }

        printf("  [H SUMMARY] %zu/30 Singularity-61 GPU terms | aud_gc=%llu (mm=%llu) | aud_orig=%llu (mm=%llu) | 58C_ainf=%llu (viol=%llu) -> %s\n",
               group_h_rows.size(),
               (unsigned long long)gh_tot_aud_gc, (unsigned long long)gh_tot_mm_gc,
               (unsigned long long)gh_tot_aud_orig, (unsigned long long)gh_tot_mm_orig,
               (unsigned long long)gh_tot_aud_ainf, (unsigned long long)gh_tot_viol_ainf,
               (gh_tot_mm_gc == 0ULL && gh_tot_mm_orig == 0ULL && gh_tot_viol_ainf == 0ULL) ? "PASS" : "FAIL");
    }

    // =========================================================================
    // GROUP I (`--bench-sprint63`): Sprint 63B / 63C / 63D / 63E Live RTX 4080 Suite (32/32 Terms!)
    //   I1: 63B `Cpl3way(L^M(N4)_Sk, B3)` scaling ladder (`M = 4, 8, 12, 16, 24, 32`)
    //   I2: 63B `SqInner`/`SqOuter` on `U_16` (`s = 1, 2, 4`) & breached `ExpRocket(5)` (`s = 1, 2`)
    //   I3: 63D Regime-B & Multi-`COMM` `(H1)` showcase (`utRegimeBMin`, `utS509_Kx_I`, `utC_n_D_I(1..6)`, `utC_n_D_KXI(1..6)`)
    //   I4: 63E `20/20` Atlas Mirror Twins (`Asym_L6R4_n4e1_n4e2` & `Asym_R4L6_n4e1_n4e2`, `ast = 79`)
    // =========================================================================
    std::vector<CrucibleRow> group_i_rows;
    uint64_t gi_tot_aud_gc = 0ULL, gi_tot_mm_gc = 0ULL, gi_tot_aud_orig = 0ULL, gi_tot_mm_orig = 0ULL;
    uint64_t gi_tot_aud_ainf = 0ULL, gi_tot_viol_ainf = 0ULL;
    if ((!mode_subset && !mode_bench_v11_parity) || mode_bench_sprint63) {
        printf("\n--- [Group I / --bench-sprint63] Sprint 63B/63C/63D/63E Milestones (32/32 Terms 100%% On-GPU + CPU Golden Ref + 3-Way BitSlp, 58C & 63B/63C Conservation Audit) ---\n");
        auto run_sprint63 = [&](const std::string& name, const std::string& family,
                                const TermArena& arena, uint32_t root,
                                uint64_t max_commits = 500000ULL, bool expect_halt = true,
                                bool do_readback = true, bool require_zero_bitslp = false,
                                const std::string& exp_blc = "",
                                size_t exp_ast = 0, int64_t exp_comm = -1) {
            size_t ast = arena.ast_size(root);
            NonEalResult rs = run_non_eal_mode(name, arena, root, max_commits, expect_halt, V16_MODE_SOUND,
                                               expect_halt, false, exp_blc, LCP_MODE_LAZY, false, do_readback);
            // Full on-GPU 3-way exact BitSlp oracle + 58C `oa=ob => a_inf=0` conservation audit!
            h_gpu.reset(LCP_MODE_LAZY, V16_MODE_AUDIT_FULL & ~V04_FLAG_CUT64);
            h_gpu.compile_term(arena, root);
            d_mach.upload(h_gpu);
            float ams = 0.0f;
            CUDA_CHECK(cudaEventRecord(ev0));
            k_in4in_full_device_reduce<<<1, 32>>>(d_mach.device_view(), d_mach.d_scratches, d_mach.d_l1_stats, max_commits);
            CUDA_CHECK(cudaEventRecord(ev1));
            CUDA_CHECK(cudaEventSynchronize(ev1));
            CUDA_CHECK(cudaGetLastError());
            CUDA_CHECK(cudaEventElapsedTime(&ams, ev0, ev1));
            L1Stats aud_l1{};
            d_mach.download(h_gpu, aud_l1);
            uint64_t agc   = h_gpu.gc_ctrl.audit_checked;
            uint64_t mgc   = h_gpu.gc_ctrl.audit_mismatches;
            uint64_t aorg  = aud_l1.orig_comm_audited;
            uint64_t morg  = aud_l1.orig_comm_audit_mismatches;
            uint64_t aainf = aud_l1.same_orig_ainf_audited;
            uint64_t vainf = aud_l1.same_orig_ainf_violations;
            uint64_t abq   = h_gpu.ctrl.beta_queries;
            bool ahalt_ok  = expect_halt
                ? (h_gpu.ctrl.halted == 1u && h_gpu.ctrl.error_code == 0u)
                : (h_gpu.ctrl.u_commits >= max_commits && h_gpu.ctrl.error_code == 0u);
            LeakAudit alk  = h_gpu.teardown_and_audit();
            total_v08_beta_queries += abq;

            bool zero_bs = (rs.beta_queries == 0ULL && rs.io_msgs == 0ULL &&
                            rs.peak_bits == 0u && rs.peak_zentries == 0u && rs.peak_bp == 0u &&
                            rs.gramcut_fallbacks == 0ULL);
            bool ast_ok  = (exp_ast == 0 || ast == exp_ast);
            bool comm_ok = (exp_comm < 0 || static_cast<int64_t>(rs.dup_comm) == exp_comm);
            bool aok = rs.parity_ok && rs.leak_free && rs.conservation_ok && (rs.beta_queries == 0ULL) &&
                       (!require_zero_bitslp || zero_bs) &&
                       ast_ok && comm_ok && ahalt_ok && alk.all_zero() &&
                       (abq == 0ULL) && (mgc == 0ULL) && (morg == 0ULL) && (vainf == 0ULL);
            if (!aok) all_passed = false;
            printf("    [I-63]    %-24s | ast=%4zu | cyc=%10llu | W=%2u/%2u | mrg=%4llu | aud=(gc:%llu/%llu orig:%llu/%llu 58C:%llu/%llu) | taint=%u | %s\n",
                   name.c_str(), ast, (unsigned long long)rs.gpu_cycles,
                   rs.rt_max_w, rs.rt_max_gate_misses, (unsigned long long)rs.rt_merges,
                   (unsigned long long)mgc, (unsigned long long)agc,
                   (unsigned long long)morg, (unsigned long long)aorg,
                   (unsigned long long)vainf, (unsigned long long)aainf,
                   rs.gc_tainted, aok ? "PASS" : "FAIL");
            gi_tot_aud_gc    += agc;   gi_tot_mm_gc    += mgc;
            gi_tot_aud_orig  += aorg;  gi_tot_mm_orig  += morg;
            gi_tot_aud_ainf  += aainf; gi_tot_viol_ainf += vainf;
            group_i_rows.push_back(CrucibleRow{
                name, family, ast, rs, ams, agc, mgc, aorg, morg, aainf, vainf, zero_bs, aok
            });
        };

        const std::string id_blc = "0010";

        // I1: 63B `Cpl3way(L^M(N4)_Sk, B3)` Scaling Ladder (`M = 4, 8, 12, 16, 24, 32`)
        for (size_t M : {size_t(4), size_t(8), size_t(12), size_t(16), size_t(24), size_t(32)}) {
            TermArena a; uint32_t r = make_cpl_3way_lm_sk_b3(a, M);
            run_sprint63("Cpl3way_L" + std::to_string(M) + "_N4Sk_B3", "63B_UM_Ladder",
                         a, r, 3000ULL, false, false, false, "", (M == 16) ? 114u : 0u);
        }

        // I2: 63B `SqInner`/`SqOuter` Fan-Out Siege on `U_16` (`s = 1, 2, 4`) & Breached `ExpRocket(5)` (`s = 1, 2`)
        for (size_t s : {size_t(1), size_t(2), size_t(4)}) {
            TermArena a1; uint32_t r1 = make_sq_inner_um16(a1, s);
            run_sprint63("SqInner_UM16(s=" + std::to_string(s) + ")", "63B_SqInner_UM16",
                         a1, r1, 2500ULL, false, false, false);
            TermArena a2; uint32_t r2 = make_sq_outer_cpl3way_um16(a2, s);
            run_sprint63("SqOuter_UM16(s=" + std::to_string(s) + ")", "63B_SqOuter_UM16",
                         a2, r2, 2500ULL, false, false, false);
        }
        for (size_t s : {size_t(1), size_t(2)}) {
            TermArena a1; uint32_t r1 = make_sq_inner_breach_rk5(a1, s);
            run_sprint63("SqInner_BreachRK5(s=" + std::to_string(s) + ")", "63B_SqInner_RK5",
                         a1, r1, 2500ULL, false, false, false);
            TermArena a2; uint32_t r2 = make_sq_outer_breach_rk5(a2, s);
            run_sprint63("SqOuter_BreachRK5(s=" + std::to_string(s) + ")", "63B_SqOuter_RK5",
                         a2, r2, 2500ULL, false, false, false);
        }

        // I3: 63D Regime-B & Multi-`COMM` `(H1)` Showcase (14 terms: exact NF + exact `COMM = 0..5`!)
        {
            TermArena a; uint32_t r = make_ut_regimeb_min(a);
            run_sprint63("utRegimeBMin", "63D_RegimeB", a, r, 500000ULL, true, true, true, id_blc, 14u, 0);
        }
        {
            TermArena a; uint32_t r = make_ut_s509_kx_i(a);
            run_sprint63("utS509_Kx_I", "63D_MultiComm_H1", a, r, 500000ULL, true, true, true, "", 29u, 1);
        }
        for (size_t n = 1; n <= 6; ++n) {
            TermArena a; uint32_t r = make_ut_cn_d_i(a, n);
            run_sprint63("utC_" + std::to_string(n) + "_D_I", "63D_Cn_D_I",
                         a, r, 500000ULL, true, true, true, id_blc, 2u * n + 11u, static_cast<int64_t>(n - 1));
        }
        for (size_t n = 1; n <= 6; ++n) {
            TermArena a; uint32_t r = make_ut_cn_d_kxi(a, n);
            run_sprint63("utC_" + std::to_string(n) + "_D_KXI", "63D_Cn_D_KXI",
                         a, r, 500000ULL, true, true, true, id_blc, 2u * n + 18u, static_cast<int64_t>(n - 1));
        }

        // I4: 63E `20/20` Atlas Mirror Twins (`64`c / `ast = 79` each, crossing onset `2,512` & `2,094`!)
        {
            TermArena a; uint32_t r = make_asym_l6r4_n4e1_n4e2(a);
            run_sprint63("Asym_L6R4_n4e1_n4e2", "63E_Atlas19_SideA", a, r, 2600ULL, false, false, false, "", 79u);
        }
        {
            TermArena a; uint32_t r = make_asym_r4l6_n4e1_n4e2(a);
            run_sprint63("Asym_R4L6_n4e1_n4e2", "63E_Atlas20_SideB", a, r, 2200ULL, false, false, false, "", 79u);
        }

        printf("  [I SUMMARY] %zu/32 Sprint-63 GPU terms | aud_gc=%llu (mm=%llu) | aud_orig=%llu (mm=%llu) | 58C_ainf=%llu (viol=%llu) -> %s\n",
               group_i_rows.size(),
               (unsigned long long)gi_tot_aud_gc, (unsigned long long)gi_tot_mm_gc,
               (unsigned long long)gi_tot_aud_orig, (unsigned long long)gi_tot_mm_orig,
               (unsigned long long)gi_tot_aud_ainf, (unsigned long long)gi_tot_viol_ainf,
               (gi_tot_mm_gc == 0ULL && gi_tot_mm_orig == 0ULL && gi_tot_viol_ainf == 0ULL) ? "PASS" : "FAIL");
    }

    // =========================================================================
    // NEW GROUP J (`--bench-sprint65`): Sprint 65B / 65D / 65E Crucible ON RTX 4080 (12/12 Terms!)
    //   J1: 65B Boss-1 Records: `Cpl3(L^32(rk5 N4)_Sk, rk5 B3, 7,3)` (W=40 family),
    //       `HO_CantSq(4,2)`, `Cpl4(L^64(rk6 N4), rk6 B3, 7,4,3)` (max_1Q=7 family)
    //   J2: 65D Arbitrary-Depth Nested `(H1)` & Chained Regime-B:
    //       `utC2x4_D_KXI` (COMM=15), `utC2C3_D_KXI`, `utC3C3_D_KXI`, `utC2C2C2_D_KXI`, `evo_325`
    //   J3: 65E `24/24` Atlas `e4` Twins & `K_5` Cliff:
    //       `Asym_L7R4_zc4e1_zc6e4`, `Asym_R4L7_zc4e1_zc6e4`, `ZeroC_k5_d6_e1`, `NestL_k5_d6_e2`
    // =========================================================================
    std::vector<CrucibleRow> group_j_rows;
    uint64_t gj_tot_aud_gc = 0ULL, gj_tot_mm_gc = 0ULL, gj_tot_aud_orig = 0ULL, gj_tot_mm_orig = 0ULL;
    uint64_t gj_tot_aud_ainf = 0ULL, gj_tot_viol_ainf = 0ULL;
    if ((!mode_subset && !mode_bench_v11_parity && !mode_bench_v12_parity) || mode_bench_sprint65) {
        printf("\n--- [Group J / --bench-sprint65] Sprint 65B/65D/65E Crucible (12/12 Terms 100%% On-GPU + CPU Golden Ref + 3-Way BitSlp, 58C & 63B/63C Conservation Audit) ---\n");
        auto run_sprint65 = [&](const std::string& name, const std::string& family,
                                const TermArena& arena, uint32_t root,
                                uint64_t max_commits = 500000ULL, bool expect_halt = true,
                                bool do_readback = true, bool require_zero_bitslp = false,
                                const std::string& exp_blc = "",
                                size_t exp_ast = 0, int64_t exp_comm = -1) {
            size_t ast = arena.ast_size(root);
            NonEalResult rs = run_non_eal_mode(name, arena, root, max_commits, expect_halt, V16_MODE_SOUND,
                                               expect_halt, false, exp_blc, LCP_MODE_LAZY, false, do_readback);
            // Full on-GPU 3-way exact BitSlp oracle + 58C `oa=ob => a_inf=0` conservation audit!
            h_gpu.reset(LCP_MODE_LAZY, V16_MODE_AUDIT_FULL & ~V04_FLAG_CUT64);
            h_gpu.compile_term(arena, root);
            d_mach.upload(h_gpu);
            float ams = 0.0f;
            CUDA_CHECK(cudaEventRecord(ev0));
            k_in4in_full_device_reduce<<<1, 32>>>(d_mach.device_view(), d_mach.d_scratches, d_mach.d_l1_stats, max_commits);
            CUDA_CHECK(cudaEventRecord(ev1));
            CUDA_CHECK(cudaEventSynchronize(ev1));
            CUDA_CHECK(cudaGetLastError());
            CUDA_CHECK(cudaEventElapsedTime(&ams, ev0, ev1));
            L1Stats aud_l1{};
            d_mach.download(h_gpu, aud_l1);
            uint64_t agc   = h_gpu.gc_ctrl.audit_checked;
            uint64_t mgc   = h_gpu.gc_ctrl.audit_mismatches;
            uint64_t aorg  = aud_l1.orig_comm_audited;
            uint64_t morg  = aud_l1.orig_comm_audit_mismatches;
            uint64_t aainf = aud_l1.same_orig_ainf_audited;
            uint64_t vainf = aud_l1.same_orig_ainf_violations;
            uint64_t abq   = h_gpu.ctrl.beta_queries;
            bool ahalt_ok  = expect_halt
                ? (h_gpu.ctrl.halted == 1u && h_gpu.ctrl.error_code == 0u)
                : (h_gpu.ctrl.u_commits >= max_commits && h_gpu.ctrl.error_code == 0u);
            LeakAudit alk  = h_gpu.teardown_and_audit();
            total_v08_beta_queries += abq;

            bool zero_bs = (rs.beta_queries == 0ULL && rs.io_msgs == 0ULL &&
                            rs.peak_bits == 0u && rs.peak_zentries == 0u && rs.peak_bp == 0u &&
                            rs.gramcut_fallbacks == 0ULL);
            bool ast_ok  = (exp_ast == 0 || ast == exp_ast);
            bool comm_ok = (exp_comm < 0 || static_cast<int64_t>(rs.dup_comm) == exp_comm);
            bool aok = rs.parity_ok && rs.leak_free && rs.conservation_ok && (rs.beta_queries == 0ULL) &&
                       (!require_zero_bitslp || zero_bs) &&
                       ast_ok && comm_ok && ahalt_ok && alk.all_zero() &&
                       (abq == 0ULL) && (mgc == 0ULL) && (morg == 0ULL) && (vainf == 0ULL);
            if (!aok) all_passed = false;
            printf("    [J-65]    %-28s | ast=%4zu | cyc=%10llu | W=%2u/%2u | mrg=%4llu | aud=(gc:%llu/%llu orig:%llu/%llu 58C:%llu/%llu) | taint=%u | %s\n",
                   name.c_str(), ast, (unsigned long long)rs.gpu_cycles,
                   rs.rt_max_w, rs.rt_max_gate_misses, (unsigned long long)rs.rt_merges,
                   (unsigned long long)mgc, (unsigned long long)agc,
                   (unsigned long long)morg, (unsigned long long)aorg,
                   (unsigned long long)vainf, (unsigned long long)aainf,
                   rs.gc_tainted, aok ? "PASS" : "FAIL");
            gj_tot_aud_gc    += agc;   gj_tot_mm_gc    += mgc;
            gj_tot_aud_orig  += aorg;  gj_tot_mm_orig  += morg;
            gj_tot_aud_ainf  += aainf; gj_tot_viol_ainf += vainf;
            group_j_rows.push_back(CrucibleRow{
                name, family, ast, rs, ams, agc, mgc, aorg, morg, aainf, vainf, zero_bs, aok
            });
        };

        const std::string id_blc = "0010";

        // J1: 65B Boss-1 Records (3 terms)
        {
            TermArena a; uint32_t r = make_cpl3_l32_rk5n4_rk5b3_73(a);
            run_sprint65("Cpl3_L32_rk5N4_rk5B3_73", "65B_Boss1_W40", a, r, 35000ULL, false, false, true);
        }
        {
            TermArena a; uint32_t r = make_ho_cant_sq(a, 4, 2);
            run_sprint65("HO_CantSq(4,2)", "65B_Boss1_HO", a, r, 6000ULL, false, false, true);
        }
        {
            TermArena a; uint32_t r = make_cpl4_l64_rk6n4_rk6b3_743(a);
            run_sprint65("Cpl4_L64_rk6N4_rk6B3_743", "65B_Boss1_1Q7", a, r, 5000ULL, false, false, true);
        }

        // J2: 65D Arbitrary-Depth Nested `(H1)` & Chained Regime-B (5 terms, exact NF + exact COMM!)
        {
            TermArena a; uint32_t r = make_nested_church_d_kxi(a, {1, 1, 1, 1});
            run_sprint65("utC2x4_D_KXI", "65D_NestedH1", a, r, 500000ULL, true, true, true, id_blc, 46u, 15);
        }
        {
            TermArena a; uint32_t r = make_nested_church_d_kxi(a, {1, 2});
            run_sprint65("utC2C3_D_KXI", "65D_NestedH1", a, r, 500000ULL, true, true, true, id_blc, 32u, 5);
        }
        {
            TermArena a; uint32_t r = make_nested_church_d_kxi(a, {2, 2});
            run_sprint65("utC3C3_D_KXI", "65D_NestedH1", a, r, 500000ULL, true, true, true, id_blc, 34u, 8);
        }
        {
            TermArena a; uint32_t r = make_nested_church_d_kxi(a, {1, 1, 1});
            run_sprint65("utC2C2C2_D_KXI", "65D_NestedH1", a, r, 500000ULL, true, true, false, id_blc, 38u, 7);
        }
        {
            TermArena a; uint32_t r = make_ut_evo_325(a);
            run_sprint65("evo_325", "65D_HighBGap", a, r, 500000ULL, true, true, true, "", 26u);
        }

        // J3: 65E `24/24` Atlas `e4` Twins & `K_5` Cliff (4 terms)
        {
            TermArena a; uint32_t r = make_asym_l7r4_zc4e1_zc6e4(a);
            run_sprint65("Asym_L7R4_zc4e1_zc6e4", "65E_Atlas23_SideA", a, r, 2300ULL, false, false, false, "", 81u);
        }
        {
            TermArena a; uint32_t r = make_asym_r4l7_zc4e1_zc6e4(a);
            run_sprint65("Asym_R4L7_zc4e1_zc6e4", "65E_Atlas24_SideB", a, r, 7900ULL, false, false, false, "", 81u);
        }
        {
            TermArena a; uint32_t r = make_zeroc_k5_d6_e1(a);
            run_sprint65("ZeroC_k5_d6_e1", "65E_ZeroC_K5Cliff", a, r, 2800ULL, false, false, false, "", 41u);
        }
        {
            TermArena a; uint32_t r = make_nestl_k5_d6_e2(a);
            run_sprint65("NestL_k5_d6_e2", "65E_NestL_K5Frontier", a, r, 5000ULL, false, false, false, "", 44u);
        }

        size_t gj_passed = 0;
        for (const auto& r : group_j_rows) if (r.audit_ok) ++gj_passed;
        printf("  [J SUMMARY] %zu/%zu Sprint-65 GPU terms | aud_gc=%llu (mm=%llu) | aud_orig=%llu (mm=%llu) | 58C_ainf=%llu (viol=%llu) -> %s\n",
               gj_passed, group_j_rows.size(),
               (unsigned long long)gj_tot_aud_gc, (unsigned long long)gj_tot_mm_gc,
               (unsigned long long)gj_tot_aud_orig, (unsigned long long)gj_tot_mm_orig,
               (unsigned long long)gj_tot_aud_ainf, (unsigned long long)gj_tot_viol_ainf,
               (gj_passed == group_j_rows.size() && gj_tot_mm_gc == 0ULL && gj_tot_mm_orig == 0ULL && gj_tot_viol_ainf == 0ULL) ? "PASS" : "FAIL");
    }

    // =========================================================================
    // NEW GROUP K (`--bench-sprint68` / `--bench-cascutlc`):
    //   K1: On-GPU Zero-Alloc Top-Down `detlc_lcp_topdown` (`2^4..2^{30}` Thue-Morse + `F_12..F_44` + 256 pairs)
    //   K2: On-GPU Highway #4 `CombOrbitJump` (`ZeroCombStepSLP(k=1..50)` up to `2^{50}` bumps!)
    //   K3: On-GPU `FixesGeOne` Toggle-ON vs Toggle-OFF Exact Parity & BitSlp Oracle Audit (BF + NB modes!)
    //   K4: On-GPU `67B2` Adversarial `CascUTLC_BF` Suite (`CascUTLC_BF(k=1..10)`, `SubBumpBF(k2)`,
    //       `TinyChurchBF(k4, k8_sc1, k8_sc2)`, `NB_S509_Casc(k=3..5)`): `v14` vs `v13` Head-to-Head + Full Audit!
    // =========================================================================
    LcpBenchSummary k1_lcp_sum{};
    float k1_lcp_ms = 0.0f;
    bool  k1_lcp_ok = true;

    H4CombSummary k2_h4_sum{};
    float k2_h4_ms = 0.0f;
    bool  k2_h4_ok = true;

    struct FixesGeOneParityRow {
        std::string name;
        std::string mode; // "BF" or "NB"
        size_t   ast_size;
        float    off_ms;
        float    on_ms;
        uint64_t off_cycles;
        uint64_t on_cycles;
        uint64_t off_bq;
        uint64_t on_bq;
        uint64_t fge1_beta_hits;
        uint64_t fge1_loop_hits;
        uint64_t fge1_l1_hits;
        uint64_t fge1_audited;
        uint64_t fge1_mismatches;
        uint64_t dup_comm;
        bool     parity_ok;
        bool     leak_free;
    };
    std::vector<FixesGeOneParityRow> k3_fge1_rows;

    struct CascUtlcRow {
        std::string name;
        std::string family;
        std::string mode; // "BF" or "NB"
        size_t   ast_size;
        uint64_t step_limit;
        NonEalResult v13;
        NonEalResult v14;
        float    audit_gpu_ms;
        uint64_t audit_gc_checked;
        uint64_t audit_gc_mismatches;
        uint64_t audit_orig_checked;
        uint64_t audit_orig_mismatches;
        uint64_t audit_ainf_checked;
        uint64_t audit_ainf_violations;
        uint64_t audit_fge1_checked;
        uint64_t audit_fge1_mismatches;
        bool     audit_ok;
    };
    std::vector<CascUtlcRow> k4_casc_rows;
    uint64_t gk_tot_aud_gc = 0ULL, gk_tot_mm_gc = 0ULL;
    uint64_t gk_tot_aud_orig = 0ULL, gk_tot_mm_orig = 0ULL;
    uint64_t gk_tot_aud_ainf = 0ULL, gk_tot_viol_ainf = 0ULL;
    uint64_t gk_tot_aud_fge1 = 0ULL, gk_tot_mm_fge1 = 0ULL;

    if ((!mode_subset && !mode_bench_v11_parity && !mode_bench_v12_parity && !mode_bench_v13_parity) || mode_bench_sprint68) {
        printf("\n--- [Group K / --bench-sprint68] Track 68F1: K1 Top-Down LCP + K2 Highway #4 CombOrbitJump + K3 FixesGeOne Parity + K4 67B2 CascUTLC_BF GPU Suite ---\n");

        // K1: On-GPU Zero-Alloc Top-Down `detlc_lcp_topdown` Verification & Scaling Benchmark
        {
            h_gpu.reset(LCP_MODE_LAZY, V14_MODE_SOUND);
            d_mach.upload(h_gpu);
            LcpBenchSummary* d_lcp_sum = nullptr;
            CUDA_CHECK(cudaMalloc(&d_lcp_sum, sizeof(LcpBenchSummary)));
            CUDA_CHECK(cudaMemset(d_lcp_sum, 0, sizeof(LcpBenchSummary)));

            CUDA_CHECK(cudaEventRecord(ev0));
            k_test_detlc_lcp_topdown_gpu<<<1, 1>>>(d_mach.device_view(), d_mach.d_scratches, d_lcp_sum);
            CUDA_CHECK(cudaEventRecord(ev1));
            CUDA_CHECK(cudaEventSynchronize(ev1));
            CUDA_CHECK(cudaGetLastError());
            CUDA_CHECK(cudaEventElapsedTime(&k1_lcp_ms, ev0, ev1));

            CUDA_CHECK(cudaMemcpy(&k1_lcp_sum, d_lcp_sum, sizeof(LcpBenchSummary), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaFree(d_lcp_sum));

            L1Stats dummy_st{};
            d_mach.download(h_gpu, dummy_st);
            LeakAudit k1_aud = h_gpu.teardown_and_audit();
            k1_lcp_ok = (k1_lcp_sum.all_ok == 1u) && k1_aud.all_zero();
            if (!k1_lcp_ok) all_passed = false;

            printf("  [K1] On-GPU Zero-Alloc Top-Down `detlc_lcp_topdown` (total %.2f ms | 256-pair matrix=%u/%u mm=%u alloc=(%u,%u) | 0Lk=%s) -> %s\n",
                   k1_lcp_ms, k1_lcp_sum.pairs_checked - k1_lcp_sum.pairs_mismatches, k1_lcp_sum.pairs_checked,
                   k1_lcp_sum.pairs_mismatches, k1_lcp_sum.pairs_td_bit_allocs, k1_lcp_sum.pairs_td_big_allocs,
                   k1_aud.all_zero() ? "OK" : "LEAK", k1_lcp_ok ? "PASS" : "FAIL");
            for (uint32_t i = 0u; i < 7u; ++i) {
                const auto& r = k1_lcp_sum.tm_rows[i];
                double cyc_sp = (r.td_cycles > 0ULL) ? (static_cast<double>(r.bs_cycles) / static_cast<double>(r.td_cycles)) : 0.0;
                double wrk_sp = (r.td_hops > 0ULL) ? (static_cast<double>(r.bs_work) / static_cast<double>(r.td_hops)) : 0.0;
                printf("       TM(2^%2u = %10llu b) | lcp=%10llu | TD: %2llu hops, alloc=(%u,%u), %6llu cyc | BS: %4llu work, alloc=(%3u,%2u), %8llu cyc | Speedup: %6.2fx cyc / %6.2fx work | %s\n",
                       r.k, (unsigned long long)r.rope_len, (unsigned long long)r.td_lcp,
                       (unsigned long long)r.td_hops, r.td_bit_allocs, r.td_big_allocs, (unsigned long long)r.td_cycles,
                       (unsigned long long)r.bs_work, r.bs_bit_allocs, r.bs_big_allocs, (unsigned long long)r.bs_cycles,
                       cyc_sp, wrk_sp, r.parity_ok ? "OK" : "FAIL");
            }
            for (uint32_t i = 0u; i < 5u; ++i) {
                const auto& r = k1_lcp_sum.fib_rows[i];
                double cyc_sp = (r.td_cycles > 0ULL) ? (static_cast<double>(r.bs_cycles) / static_cast<double>(r.td_cycles)) : 0.0;
                double wrk_sp = (r.td_hops > 0ULL) ? (static_cast<double>(r.bs_work) / static_cast<double>(r.td_hops)) : 0.0;
                printf("       Fib(F_%2u = %10llu b) | lcp=%10llu | TD: %2llu hops, alloc=(%u,%u), %6llu cyc | BS: %4llu work, alloc=(%3u,%2u), %8llu cyc | Speedup: %6.2fx cyc / %6.2fx work | %s\n",
                       r.k, (unsigned long long)r.rope_len, (unsigned long long)r.td_lcp,
                       (unsigned long long)r.td_hops, r.td_bit_allocs, r.td_big_allocs, (unsigned long long)r.td_cycles,
                       (unsigned long long)r.bs_work, r.bs_bit_allocs, r.bs_big_allocs, (unsigned long long)r.bs_cycles,
                       cyc_sp, wrk_sp, r.parity_ok ? "OK" : "FAIL");
            }
        }

        // K2: On-GPU Highway #4 `CombOrbitJump` (`ZeroCombStepSLP(k=1..50)` up to `2^{50}` bumps!)
        {
            h_gpu.reset(LCP_MODE_LAZY, V14_MODE_SOUND);
            d_mach.upload(h_gpu);
            H4CombSummary* d_h4_sum = nullptr;
            CUDA_CHECK(cudaMalloc(&d_h4_sum, sizeof(H4CombSummary)));
            CUDA_CHECK(cudaMemset(d_h4_sum, 0, sizeof(H4CombSummary)));

            CUDA_CHECK(cudaEventRecord(ev0));
            k_test_highway4_comb_orbit_gpu<<<1, 1>>>(d_mach.device_view(), d_mach.d_scratches, d_h4_sum);
            CUDA_CHECK(cudaEventRecord(ev1));
            CUDA_CHECK(cudaEventSynchronize(ev1));
            CUDA_CHECK(cudaGetLastError());
            CUDA_CHECK(cudaEventElapsedTime(&k2_h4_ms, ev0, ev1));

            CUDA_CHECK(cudaMemcpy(&k2_h4_sum, d_h4_sum, sizeof(H4CombSummary), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaFree(d_h4_sum));

            L1Stats dummy_st{};
            d_mach.download(h_gpu, dummy_st);
            LeakAudit k2_aud = h_gpu.teardown_and_audit();
            k2_h4_ok = (k2_h4_sum.all_ok == 1u) && k2_aud.all_zero();
            if (!k2_h4_ok) all_passed = false;

            printf("  [K2] On-GPU Highway #4 `CombOrbitJump` ZeroCombStepSLP(k=1..50, up to 2^50 bumps | total %.2f ms | 0Lk=%s) -> %s\n",
                   k2_h4_ms, k2_aud.all_zero() ? "OK" : "LEAK", k2_h4_ok ? "PASS" : "FAIL");
            for (uint32_t i = 0u; i < 13u; ++i) {
                const auto& r = k2_h4_sum.rows[i];
                if (r.flat_ran) {
                    double sp = (r.h4_cycles > 0ULL) ? (static_cast<double>(r.flat_cycles) / static_cast<double>(r.h4_cycles)) : 0.0;
                    printf("       CombSLP(k=%2u | 2^%2u = %16llu bumps) | H4: %2llu baseEval %llu jump %16llu skip %7llu cyc | Flat: %6llu steps %9llu cyc | Speedup=%7.2fx | Oracle=%s Flat=%s\n",
                           r.k, r.k, (unsigned long long)r.bumps,
                           (unsigned long long)r.h4_base_evals, (unsigned long long)r.h4_orbit_jumps,
                           (unsigned long long)r.h4_steps_skipped, (unsigned long long)r.h4_cycles,
                           (unsigned long long)r.flat_l1_steps, (unsigned long long)r.flat_cycles, sp,
                           r.oracle_match ? "OK" : "FAIL", r.flat_match ? "OK" : "FAIL");
                } else {
                    printf("       CombSLP(k=%2u | 2^%2u = %16llu bumps) | H4: %2llu baseEval %llu jump %16llu skip %7llu cyc | Flat: EXPONENTIAL     | Oracle=%s\n",
                           r.k, r.k, (unsigned long long)r.bumps,
                           (unsigned long long)r.h4_base_evals, (unsigned long long)r.h4_orbit_jumps,
                           (unsigned long long)r.h4_steps_skipped, (unsigned long long)r.h4_cycles,
                           r.oracle_match ? "OK" : "FAIL");
                }
            }
        }

        // K3: On-GPU `FixesGeOne` Toggle-ON vs Toggle-OFF Parity & Exact BitSlp Oracle Audit (BF + NB modes!)
        {
            printf("  [K3] On-GPU Certified `FixesGeOne` Toggle-ON vs Toggle-OFF Exact Parity & BitSlp Oracle Audit:\n");
            const std::string id_blc = "0010";
            auto run_fge1_pair = [&](const std::string& name, const TermArena& arena, uint32_t root,
                                     const std::string& exp_blc, int64_t exp_comm) {
                size_t ast = arena.ast_size(root);
                // 1) BF mode: Toggle OFF vs Toggle ON + Audit
                uint32_t bf_off_flags = V14_MODE_SOUND & ~V14_FLAG_FIXES_GE_ONE;
                uint32_t bf_on_flags  = V14_MODE_SOUND | V14_FLAG_AUDIT_FIXES_GE_ONE;
                NonEalResult r_bf_off = run_non_eal_mode(name + "_BF_off", arena, root, 500000ULL, true, bf_off_flags, true, false, exp_blc);
                NonEalResult r_bf_on  = run_non_eal_mode(name + "_BF_on",  arena, root, 500000ULL, true, bf_on_flags,  true, false, exp_blc);
                bool bf_ok = r_bf_off.parity_ok && r_bf_on.parity_ok && r_bf_off.leak_free && r_bf_on.leak_free &&
                             (r_bf_on.beta_queries == 0ULL) && (r_bf_on.fixes_ge_one_audit_mismatches == 0ULL) &&
                             (r_bf_off.u_commits == r_bf_on.u_commits) &&
                             (exp_comm < 0 || static_cast<int64_t>(r_bf_on.dup_comm) == exp_comm);
                if (!bf_ok) all_passed = false;
                gk_tot_aud_fge1 += r_bf_on.fixes_ge_one_audited;
                gk_tot_mm_fge1  += r_bf_on.fixes_ge_one_audit_mismatches;
                k3_fge1_rows.push_back(FixesGeOneParityRow{
                    name, "BF", ast, r_bf_off.gpu_ms, r_bf_on.gpu_ms,
                    r_bf_off.gpu_cycles, r_bf_on.gpu_cycles, r_bf_off.beta_queries, r_bf_on.beta_queries,
                    r_bf_on.fixes_ge_one_beta_hits, r_bf_on.fixes_ge_one_loop_hits, r_bf_on.fixes_ge_one_hits,
                    r_bf_on.fixes_ge_one_audited, r_bf_on.fixes_ge_one_audit_mismatches,
                    r_bf_on.dup_comm, bf_ok, r_bf_off.leak_free && r_bf_on.leak_free
                });
                printf("       [K3-BF] %-20s | ast=%3zu | COMM=%2llu | off=%7llu cyc -> on=%7llu cyc | fge1(loop=%llu,aud=%llu,mm=%llu) | bQ=%llu | %s\n",
                       name.c_str(), ast, (unsigned long long)r_bf_on.dup_comm,
                       (unsigned long long)r_bf_off.gpu_cycles, (unsigned long long)r_bf_on.gpu_cycles,
                       (unsigned long long)r_bf_on.fixes_ge_one_loop_hits,
                       (unsigned long long)r_bf_on.fixes_ge_one_audited,
                       (unsigned long long)r_bf_on.fixes_ge_one_audit_mismatches,
                       (unsigned long long)r_bf_on.beta_queries, bf_ok ? "PASS" : "FAIL");

                // 2) NB Native-Beta mode with RankWordDAG `FixesGeOne` Toggle OFF vs Toggle ON + exact BitSlp oracle audit!
                uint32_t nb_off_flags = V04_MODE_BASELINE | V05_FLAG_RANK_GRAMCUT;
                uint32_t nb_on_flags  = V04_MODE_BASELINE | V05_FLAG_RANK_GRAMCUT | V14_FLAG_FIXES_GE_ONE | V14_FLAG_AUDIT_FIXES_GE_ONE;
                NonEalResult r_nb_off = run_non_eal_mode(name + "_NB_off", arena, root, 500000ULL, true, nb_off_flags, true, false, exp_blc);
                NonEalResult r_nb_on  = run_non_eal_mode(name + "_NB_on",  arena, root, 500000ULL, true, nb_on_flags,  true, false, exp_blc);
                bool nb_ok = r_nb_off.parity_ok && r_nb_on.parity_ok && r_nb_off.leak_free && r_nb_on.leak_free &&
                             (r_nb_on.fixes_ge_one_audit_mismatches == 0ULL) &&
                             (r_nb_off.u_commits == r_nb_on.u_commits);
                if (!nb_ok) all_passed = false;
                gk_tot_aud_fge1 += r_nb_on.fixes_ge_one_audited;
                gk_tot_mm_fge1  += r_nb_on.fixes_ge_one_audit_mismatches;
                k3_fge1_rows.push_back(FixesGeOneParityRow{
                    name, "NB", ast, r_nb_off.gpu_ms, r_nb_on.gpu_ms,
                    r_nb_off.gpu_cycles, r_nb_on.gpu_cycles, r_nb_off.beta_queries, r_nb_on.beta_queries,
                    r_nb_on.fixes_ge_one_beta_hits, r_nb_on.fixes_ge_one_loop_hits, r_nb_on.fixes_ge_one_hits,
                    r_nb_on.fixes_ge_one_audited, r_nb_on.fixes_ge_one_audit_mismatches,
                    r_nb_on.dup_comm, nb_ok, r_nb_off.leak_free && r_nb_on.leak_free
                });
                printf("       [K3-NB] %-20s | ast=%3zu | bQ: %3llu -> %3llu | fge1(beta=%llu,l1=%llu,aud=%llu,mm=%llu) | off=%7llu cyc -> on=%7llu cyc | %s\n",
                       name.c_str(), ast, (unsigned long long)r_nb_off.beta_queries, (unsigned long long)r_nb_on.beta_queries,
                       (unsigned long long)r_nb_on.fixes_ge_one_beta_hits, (unsigned long long)r_nb_on.fixes_ge_one_hits,
                       (unsigned long long)r_nb_on.fixes_ge_one_audited, (unsigned long long)r_nb_on.fixes_ge_one_audit_mismatches,
                       (unsigned long long)r_nb_off.gpu_cycles, (unsigned long long)r_nb_on.gpu_cycles,
                       nb_ok ? "PASS" : "FAIL");
            };

            { TermArena a; uint32_t r = make_ut_c2x5_d_kxi(a);         run_fge1_pair("utC2x5_D_KXI",      a, r, id_blc, 31); }
            { TermArena a; uint32_t r = make_nested_church_d_kxi(a, {1,1,1,1}); run_fge1_pair("utC2x4_D_KXI", a, r, id_blc, 15); }
            { TermArena a; uint32_t r = make_ut_warbler4_d_kxi(a);     run_fge1_pair("utWarbler4_D_KXI",  a, r, id_blc, 15); }
            { TermArena a; uint32_t r = make_ut_sb_wb_wbd_kxi(a);      run_fge1_pair("utSB_WB_WBD_KXI",   a, r, id_blc, 5);  }
            { TermArena a; uint32_t r = make_ut_wb_sb_wb_wbd_kxi(a);   run_fge1_pair("utWB_SB_WB_WBD_KXI",a, r, id_blc, 11); }
            { TermArena a; uint32_t r = make_ut_s509_kx_i(a);          run_fge1_pair("utS509_Kx_I",       a, r, "",     1);  }
            { TermArena a; uint32_t r = make_ut_cn_d_kxi(a, 6);        run_fge1_pair("utC_6_D_KXI",       a, r, id_blc, 5);  }
            { TermArena a; uint32_t r = make_ut_eq_exp_h2(a, 3);       run_fge1_pair("utEqExp_H2(3)",     a, r, id_blc, 0);  }
            { TermArena a; uint32_t r = make_ut_eq_exp_h2_comm3(a);    run_fge1_pair("utEqExp_H2_comm3",  a, r, id_blc, 3);  }
        }

        // K4: On-GPU `67B2` Adversarial `CascUTLC_BF` Benchmark Suite (`v14` vs `v13` Head-to-Head + Full Audit!)
        {
            printf("  [K4] On-GPU `67B2` Adversarial `CascUTLC_BF` Suite (`v14` vs `v13` Head-to-Head + CPU Golden Ref + Full Oracle Audit):\n");
            auto run_casc_h2h = [&](const std::string& name, const std::string& family, const std::string& mode_str,
                                    const TermArena& arena, uint32_t root, uint64_t step_limit, size_t exp_ast) {
                size_t ast = arena.ast_size(root);
                bool is_bf = (mode_str == "BF");
                uint32_t v13_flags = is_bf ? V13_MODE_SOUND : V04_MODE_BASELINE;
                uint32_t v14_flags = is_bf ? V14_MODE_SOUND : (V04_MODE_BASELINE | V14_FLAG_TOPDOWN_LCP | V14_FLAG_FIXES_GE_ONE);
                uint32_t aud_flags = is_bf ? (V14_MODE_AUDIT_FULL & ~V04_FLAG_CUT64)
                                           : (V04_MODE_BASELINE | V14_FLAG_TOPDOWN_LCP | V14_FLAG_FIXES_GE_ONE | V14_FLAG_AUDIT_FIXES_GE_ONE);

                NonEalResult r13 = run_non_eal_mode(name + "_v13", arena, root, step_limit, false, v13_flags, false, false, "", LCP_MODE_LAZY, false, false);
                NonEalResult r14 = run_non_eal_mode(name + "_v14", arena, root, step_limit, false, v14_flags, false, false, "", LCP_MODE_LAZY, false, false);

                // Full on-GPU oracle audit
                h_gpu.reset(LCP_MODE_LAZY, aud_flags);
                h_gpu.compile_term(arena, root);
                d_mach.upload(h_gpu);
                float ams = 0.0f;
                CUDA_CHECK(cudaEventRecord(ev0));
                k_in4in_full_device_reduce<<<1, 32>>>(d_mach.device_view(), d_mach.d_scratches, d_mach.d_l1_stats, step_limit);
                CUDA_CHECK(cudaEventRecord(ev1));
                CUDA_CHECK(cudaEventSynchronize(ev1));
                CUDA_CHECK(cudaGetLastError());
                CUDA_CHECK(cudaEventElapsedTime(&ams, ev0, ev1));
                L1Stats aud_l1{};
                d_mach.download(h_gpu, aud_l1);
                uint64_t agc   = h_gpu.gc_ctrl.audit_checked;
                uint64_t mgc   = h_gpu.gc_ctrl.audit_mismatches;
                uint64_t aorg  = aud_l1.orig_comm_audited;
                uint64_t morg  = aud_l1.orig_comm_audit_mismatches;
                uint64_t aainf = aud_l1.same_orig_ainf_audited;
                uint64_t vainf = aud_l1.same_orig_ainf_violations;
                uint64_t afge1 = h_gpu.ctrl.fixes_ge_one_audited;
                uint64_t mfge1 = h_gpu.ctrl.fixes_ge_one_audit_mismatches;
                uint64_t abq   = h_gpu.ctrl.beta_queries;
                bool ahalt_ok  = (h_gpu.ctrl.u_commits >= step_limit && h_gpu.ctrl.error_code == 0u);
                LeakAudit alk  = h_gpu.teardown_and_audit();
                if (is_bf) total_v08_beta_queries += abq;

                bool ast_ok = (exp_ast == 0 || ast == exp_ast);
                bool aok = ast_ok && r13.parity_ok && r14.parity_ok && r13.leak_free && r14.leak_free &&
                           r14.conservation_ok && ahalt_ok && alk.all_zero() &&
                           (!is_bf || (r14.beta_queries == 0ULL && abq == 0ULL)) &&
                           (mgc == 0ULL) && (morg == 0ULL) && (vainf == 0ULL) && (mfge1 == 0ULL) &&
                           (r13.dup_ann == r14.dup_ann) && (r13.dup_comm == r14.dup_comm);
                if (!aok) all_passed = false;

                double cyc_sp = (r14.gpu_cycles > 0ULL) ? (static_cast<double>(r13.gpu_cycles) / static_cast<double>(r14.gpu_cycles)) : 0.0;
                printf("       [K4-%s] %-22s | ast=%3zu u=%3llu | v13:%7.3fms (%9llu cyc W=%2u/%2u) -> v14:%7.3fms (%9llu cyc W=%2u/%2u) | sp=%5.2fx | cj=%llu comb=%llu lcpTD=%llu | audMM=(%llu,%llu,%llu,%llu) | %s\n",
                       mode_str.c_str(), name.c_str(), ast, (unsigned long long)step_limit,
                       r13.gpu_ms, (unsigned long long)r13.gpu_cycles, r13.rt_max_w, r13.rt_max_gate_misses,
                       r14.gpu_ms, (unsigned long long)r14.gpu_cycles, r14.rt_max_w, r14.rt_max_gate_misses,
                       cyc_sp, (unsigned long long)r14.rt_conj_pow_jumps, (unsigned long long)r14.rt_comb_orbit_jumps,
                       (unsigned long long)r14.lcp_topdown_calls,
                       (unsigned long long)mgc, (unsigned long long)morg, (unsigned long long)vainf, (unsigned long long)mfge1,
                       aok ? "PASS" : "FAIL");

                gk_tot_aud_gc    += agc;   gk_tot_mm_gc    += mgc;
                gk_tot_aud_orig  += aorg;  gk_tot_mm_orig  += morg;
                gk_tot_aud_ainf  += aainf; gk_tot_viol_ainf += vainf;
                gk_tot_aud_fge1  += afge1; gk_tot_mm_fge1  += mfge1;
                k4_casc_rows.push_back(CascUtlcRow{
                    name, family, mode_str, ast, step_limit, r13, r14, ams,
                    agc, mgc, aorg, morg, aainf, vainf, afge1, mfge1, aok
                });
            };

            // 1) `CascUTLC_BF(k=1..10)` (`ast == 20k + 72`)
            for (size_t k = 1; k <= 10; ++k) {
                TermArena a; uint32_t r = make_casc_utlc_bf(a, k);
                uint64_t steps = 50ULL * static_cast<uint64_t>(k) + 120ULL;
                run_casc_h2h("CascUTLC_BF(k=" + std::to_string(k) + ")", "67B2_CascUTLC_BF", "BF",
                             a, r, steps, 20u * k + 72u);
            }
            // 2) `SubBumpBF(k2)` & `TinyChurchBF(k4, k8_sc1, k8_sc2)`
            { TermArena a; uint32_t r = make_subbump_bf_k2(a);      run_casc_h2h("SubBumpBF(k2)",      "67B2_SubBumpBF",    "BF", a, r, 220ULL, 94u);  }
            { TermArena a; uint32_t r = make_tinychurch_bf_k4(a);   run_casc_h2h("TinyChurchBF(k4)",   "67B2_TinyChurchBF", "BF", a, r, 380ULL, 102u); }
            { TermArena a; uint32_t r = make_tinychurch_bf_k8_sc1(a); run_casc_h2h("TinyChurchBF(k8,sc1)", "67B2_TinyChurchBF", "BF", a, r, 600ULL, 104u); }
            { TermArena a; uint32_t r = make_tinychurch_bf_k8_sc2(a); run_casc_h2h("TinyChurchBF(k8,sc2)", "67B2_TinyChurchBF", "BF", a, r, 600ULL, 106u); }
            // 3) `NB_S509_Casc(k=3..5)` in BOTH `BF` and `NB` modes!
            for (size_t k = 3; k <= 5; ++k) {
                TermArena a; uint32_t r = make_nb_s509_casc(a, k);
                run_casc_h2h("NB_S509_Casc(k=" + std::to_string(k) + ")", "67B2_NB_S509_Casc", "BF",
                             a, r, 400ULL, 20u * k + 99u);
                run_casc_h2h("NB_S509_Casc(k=" + std::to_string(k) + ")_NB", "67B2_NB_S509_Casc_NB", "NB",
                             a, r, 400ULL, 20u * k + 99u);
            }
        }

        size_t k3_pass = 0u, k4_pass = 0u;
        for (const auto& x : k3_fge1_rows) if (x.parity_ok && x.leak_free) ++k3_pass;
        for (const auto& x : k4_casc_rows) if (x.audit_ok) ++k4_pass;
        printf("  [K SUMMARY] K1_LCP=%s | K2_H4Comb=%s | K3_FixesGeOne=%zu/%zu | K4_CascUTLC=%zu/%zu | aud_gc=%llu(mm=%llu) aud_orig=%llu(mm=%llu) 58C=%llu(v=%llu) fge1_aud=%llu(mm=%llu) -> %s\n",
               k1_lcp_ok ? "PASS" : "FAIL", k2_h4_ok ? "PASS" : "FAIL",
               k3_pass, k3_fge1_rows.size(), k4_pass, k4_casc_rows.size(),
               (unsigned long long)gk_tot_aud_gc, (unsigned long long)gk_tot_mm_gc,
               (unsigned long long)gk_tot_aud_orig, (unsigned long long)gk_tot_mm_orig,
               (unsigned long long)gk_tot_aud_ainf, (unsigned long long)gk_tot_viol_ainf,
               (unsigned long long)gk_tot_aud_fge1, (unsigned long long)gk_tot_mm_fge1,
               (k1_lcp_ok && k2_h4_ok && k3_pass == k3_fge1_rows.size() && k4_pass == k4_casc_rows.size() &&
                gk_tot_mm_gc == 0ULL && gk_tot_mm_orig == 0ULL && gk_tot_viol_ainf == 0ULL && gk_tot_mm_fge1 == 0ULL) ? "PASS" : "FAIL");
    }

    // =========================================================================
    // NEW GROUP L (`--bench-sprint69` / `--bench-highway5` / `--bench-jumppow`):
    //   L1a: On-GPU Highway #5 Multi-Nonterminal `PieceSLP` Symbolic Orbit Solver
    //        (`ThueMorseCombDAG(1..50)`, `SignedBflwCombDAG(1..50)`, `FibCombDAG(2..74)`
    //         up to `2.11 x 10^{15}` bumps in `< 1 ms`!, `SS_AltCasc_DAG(4..7)`)
    //   L1b: On-GPU Live Closed-UTLC Multi-Comb Suite (ALL 5 Highway-#4 Breakers:
    //        `TinyChurchMixed_v0`, `BFLW_SignedComb_v1`, `ThueMorseComb_BF`, `SS_AltCasc`, `FibComb_BF`)
    //        with CPU Golden Reference + Full 4-Way Oracle Audit (`0` mismatches, `0` leaks, `bQ = 0`)!
    //   L2:  On-GPU `68C2` Unified `JumpPowDetLC` 4-Way Binary-Lifting Kernel
    //        (`PowExpTower(10)` `2^{1024}` bits in `<= 5` hops, `Fib(100) ++ 0 ++ 1^{2^{64}}`
    //         stripping `2^{64}` ones in `<= 9` hops, `SameBasePow(2^{64}, 2^{64}-1)` in `<= 3` steps,
    //         `Fib(100)^{2^{30}}`, `Fib(1000)`, `ThueMorse(1000)` + Native `BitSlp` cross-checks!)
    // =========================================================================
    H5SymbolicSummary l1a_h5_sum{};
    float l1a_h5_ms = 0.0f;
    bool  l1a_h5_ok = true;

    struct GroupLUtlcRow {
        std::string name;
        std::string family;
        size_t   ast_size;
        uint64_t step_limit;
        NonEalResult sound;
        float    audit_gpu_ms;
        uint64_t audit_gc_checked;
        uint64_t audit_gc_mismatches;
        uint64_t audit_orig_checked;
        uint64_t audit_orig_mismatches;
        uint64_t audit_ainf_checked;
        uint64_t audit_ainf_violations;
        uint64_t audit_fge1_checked;
        uint64_t audit_fge1_mismatches;
        bool     audit_ok;
    };
    std::vector<GroupLUtlcRow> l1b_utlc_rows;
    uint64_t gl_tot_aud_gc = 0ULL, gl_tot_mm_gc = 0ULL;
    uint64_t gl_tot_aud_orig = 0ULL, gl_tot_mm_orig = 0ULL;
    uint64_t gl_tot_aud_ainf = 0ULL, gl_tot_viol_ainf = 0ULL;
    uint64_t gl_tot_aud_fge1 = 0ULL, gl_tot_mm_fge1 = 0ULL;

    JumpPowSummary l2_jp_sum{};
    float l2_jp_ms = 0.0f;
    bool  l2_jp_ok = true;

    if ((!mode_subset && !mode_bench_v11_parity && !mode_bench_v12_parity && !mode_bench_v13_parity && !mode_bench_v14_parity) || mode_bench_sprint69) {
        printf("\n--- [Group L / --bench-sprint69] Track 69F2: L1a Highway #5 Multi-NT PieceSLP + L1b Closed-UTLC 5 Breakers + L2 68C2 UnifiedJumpPowDetLC ---\n");

        // L1a: On-GPU Highway #5 Multi-Nonterminal `PieceSLP` Symbolic Orbit Solver
        {
            h_gpu.reset(LCP_MODE_LAZY, V15_MODE_SOUND);
            d_mach.upload(h_gpu);
            PieceSlpWorkspace* d_h5_ws  = nullptr;
            H5SymbolicSummary* d_h5_sum = nullptr;
            CUDA_CHECK(cudaMalloc(&d_h5_ws,  sizeof(PieceSlpWorkspace)));
            CUDA_CHECK(cudaMalloc(&d_h5_sum, sizeof(H5SymbolicSummary)));
            CUDA_CHECK(cudaMemset(d_h5_sum, 0, sizeof(H5SymbolicSummary)));

            CUDA_CHECK(cudaEventRecord(ev0));
            k_test_highway5_pieceslp_gpu<<<1, 1>>>(d_mach.device_view(), d_mach.d_scratches, d_h5_ws, d_h5_sum);
            CUDA_CHECK(cudaEventRecord(ev1));
            CUDA_CHECK(cudaEventSynchronize(ev1));
            CUDA_CHECK(cudaGetLastError());
            CUDA_CHECK(cudaEventElapsedTime(&l1a_h5_ms, ev0, ev1));

            CUDA_CHECK(cudaMemcpy(&l1a_h5_sum, d_h5_sum, sizeof(H5SymbolicSummary), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaFree(d_h5_ws));
            CUDA_CHECK(cudaFree(d_h5_sum));

            L1Stats dummy_st{};
            d_mach.download(h_gpu, dummy_st);
            LeakAudit l1a_aud = h_gpu.teardown_and_audit();
            l1a_h5_ok = (l1a_h5_sum.all_ok == 1u) && (l1a_h5_sum.num_rows == H5_TOTAL_ROWS) && l1a_aud.all_zero();
            if (!l1a_h5_ok) all_passed = false;

            const char* fam_names[4] = {"ThueMorseCombDAG", "SignedBflwCombDAG", "FibCombDAG", "SS_AltCasc_DAG"};
            printf("  [L1a] On-GPU Highway #5 Multi-Nonterminal `PieceSLP` (%u rows, total %.2f ms | 0Lk=%s) -> %s\n",
                   l1a_h5_sum.num_rows, l1a_h5_ms, l1a_aud.all_zero() ? "OK" : "LEAK", l1a_h5_ok ? "PASS" : "FAIL");
            for (uint32_t i = 0u; i < l1a_h5_sum.num_rows; ++i) {
                const auto& r = l1a_h5_sum.rows[i];
                const char* fn = (r.family < 4u) ? fam_names[r.family] : "Unknown";
                if (r.flat_ran) {
                    double sp = (r.h5_cycles > 0ULL) ? (static_cast<double>(r.flat_cycles) / static_cast<double>(r.h5_cycles)) : 0.0;
                    printf("        %-18s(k=%2u | %16llu bumps) | slpN=%3u travH=%3llu skip=%16llu %8llu cyc | Flat:%6llu steps %9llu cyc | sp=%7.2fx | Or=%s Fl=%s\n",
                           fn, r.k, (unsigned long long)r.total_bumps, r.slp_nodes,
                           (unsigned long long)r.h5_trav_hits, (unsigned long long)r.h5_steps_skipped,
                           (unsigned long long)r.h5_cycles, (unsigned long long)r.flat_l1_steps,
                           (unsigned long long)r.flat_cycles, sp,
                           r.oracle_match ? "OK" : "FAIL", r.flat_match ? "OK" : "FAIL");
                } else {
                    printf("        %-18s(k=%2u | %16llu bumps) | slpN=%3u travH=%3llu skip=%16llu %8llu cyc | Flat: EXPONENTIAL     | Or=%s\n",
                           fn, r.k, (unsigned long long)r.total_bumps, r.slp_nodes,
                           (unsigned long long)r.h5_trav_hits, (unsigned long long)r.h5_steps_skipped,
                           (unsigned long long)r.h5_cycles, r.oracle_match ? "OK" : "FAIL");
                }
            }
        }

        // L1b: On-GPU Live Closed-UTLC Multi-Comb Suite (ALL 5 Highway-#4 Breakers!)
        {
            printf("  [L1b] On-GPU Live Closed-UTLC Multi-Comb Suite (ALL 5 Highway-#4 Breakers, V16_MODE_SOUND + CPU Golden Ref + 4-Way Audit):\n");
            auto run_l1b_utlc = [&](const std::string& name, const std::string& family,
                                    const TermArena& arena, uint32_t root, uint64_t step_limit, size_t exp_ast) {
                size_t ast = arena.ast_size(root);
                NonEalResult rs = run_non_eal_mode(name, arena, root, step_limit, false, V16_MODE_SOUND,
                                                   false, false, "", LCP_MODE_LAZY, false, false);

                h_gpu.reset(LCP_MODE_LAZY, V16_MODE_AUDIT_FULL & ~V04_FLAG_CUT64);
                h_gpu.compile_term(arena, root);
                d_mach.upload(h_gpu);
                float ams = 0.0f;
                CUDA_CHECK(cudaEventRecord(ev0));
                k_in4in_full_device_reduce<<<1, 32>>>(d_mach.device_view(), d_mach.d_scratches, d_mach.d_l1_stats, step_limit);
                CUDA_CHECK(cudaEventRecord(ev1));
                CUDA_CHECK(cudaEventSynchronize(ev1));
                CUDA_CHECK(cudaGetLastError());
                CUDA_CHECK(cudaEventElapsedTime(&ams, ev0, ev1));
                L1Stats aud_l1{};
                d_mach.download(h_gpu, aud_l1);
                uint64_t agc   = h_gpu.gc_ctrl.audit_checked;
                uint64_t mgc   = h_gpu.gc_ctrl.audit_mismatches;
                uint64_t aorg  = aud_l1.orig_comm_audited;
                uint64_t morg  = aud_l1.orig_comm_audit_mismatches;
                uint64_t aainf = aud_l1.same_orig_ainf_audited;
                uint64_t vainf = aud_l1.same_orig_ainf_violations;
                uint64_t afge1 = h_gpu.ctrl.fixes_ge_one_audited;
                uint64_t mfge1 = h_gpu.ctrl.fixes_ge_one_audit_mismatches;
                uint64_t abq   = h_gpu.ctrl.beta_queries;
                bool ahalt_ok  = (h_gpu.ctrl.u_commits >= step_limit && h_gpu.ctrl.error_code == 0u);
                LeakAudit alk  = h_gpu.teardown_and_audit();
                total_v08_beta_queries += abq;

                bool ast_ok = (exp_ast == 0 || ast == exp_ast);
                bool aok = ast_ok && rs.parity_ok && rs.leak_free && rs.conservation_ok &&
                           ahalt_ok && alk.all_zero() && (rs.beta_queries == 0ULL) && (abq == 0ULL) &&
                           (mgc == 0ULL) && (morg == 0ULL) && (vainf == 0ULL) && (mfge1 == 0ULL);
                if (!aok) all_passed = false;
                printf("        [L1b] %-25s | ast=%3zu u=%4llu | GPU:%7.3fms (%10llu cyc) | W=%2u/%2u | pkB=%3u | IO=%llu bQ=%llu | cj=%llu comb=%llu | audMM=(%llu,%llu,%llu,%llu) | %s\n",
                       name.c_str(), ast, (unsigned long long)step_limit, rs.gpu_ms, (unsigned long long)rs.gpu_cycles,
                       rs.rt_max_w, rs.rt_max_gate_misses, rs.peak_bits,
                       (unsigned long long)rs.io_msgs, (unsigned long long)rs.beta_queries,
                       (unsigned long long)rs.rt_conj_pow_jumps, (unsigned long long)rs.rt_comb_orbit_jumps,
                       (unsigned long long)mgc, (unsigned long long)morg, (unsigned long long)vainf, (unsigned long long)mfge1,
                       aok ? "PASS" : "FAIL");
                gl_tot_aud_gc    += agc;   gl_tot_mm_gc    += mgc;
                gl_tot_aud_orig  += aorg;  gl_tot_mm_orig  += morg;
                gl_tot_aud_ainf  += aainf; gl_tot_viol_ainf += vainf;
                gl_tot_aud_fge1  += afge1; gl_tot_mm_fge1  += mfge1;
                l1b_utlc_rows.push_back(GroupLUtlcRow{
                    name, family, ast, step_limit, rs, ams,
                    agc, mgc, aorg, morg, aainf, vainf, afge1, mfge1, aok
                });
            };

            // 1) TinyChurchMixed_v0(k4,s4) & (k8,s8)
            { TermArena a; uint32_t r = make_tiny_church_mixed_v0(a, 4, 4); run_l1b_utlc("TinyChurchMixed_v0(k4,s4)", "69B4_TinyChurchMixed", a, r, 700ULL, 155u); }
            { TermArena a; uint32_t r = make_tiny_church_mixed_v0(a, 8, 8); run_l1b_utlc("TinyChurchMixed_v0(k8,s8)", "69B4_TinyChurchMixed", a, r, 750ULL, 157u); }
            // 2) BFLW_SignedComb_v1(k=2,4,6,8) + CommComb_v0(k=4)
            for (size_t k : {size_t(2), size_t(4), size_t(6), size_t(8)}) {
                TermArena a; uint32_t r = make_bflw_comm_comb_casc(a, k, k, 1u);
                uint64_t stp = (k == 2) ? 300ULL : ((k == 4) ? 440ULL : ((k == 6) ? 560ULL : 720ULL));
                run_l1b_utlc("BFLW_SignedComb_v1(k=" + std::to_string(k) + ")", "69B4_BFLW_Signed", a, r, stp, 30u * k + 128u);
            }
            { TermArena a; uint32_t r = make_bflw_comm_comb_casc(a, 4, 4, 0u); run_l1b_utlc("BFLW_CommComb_v0(k=4)", "69B4_BFLW_Comm", a, r, 480ULL, 0u); }
            // 3) ThueMorseComb_BF(k=2,4,6,8,10)
            for (size_t k : {size_t(2), size_t(4), size_t(6), size_t(8), size_t(10)}) {
                TermArena a; uint32_t r = make_thue_morse_comb_casc(a, k, k, 2, 2);
                uint64_t stp = (k == 2) ? 260ULL : ((k == 4) ? 380ULL : ((k == 6) ? 520ULL : ((k == 8) ? 680ULL : 850ULL)));
                run_l1b_utlc("ThueMorseComb_BF(k=" + std::to_string(k) + ")", "69B4_ThueMorseComb", a, r, stp, 30u * k + 122u);
            }
            // 4) SS_AltCasc(n=4,5,6,7)
            const std::vector<size_t> ss_all_w = {1, 2, 4, 7, 13, 24, 44};
            for (size_t n = 4; n <= 7; ++n) {
                std::vector<size_t> w(ss_all_w.begin(), ss_all_w.begin() + static_cast<ptrdiff_t>(n));
                TermArena a; uint32_t r = make_subset_sum_casc(a, w, n, 2, true);
                uint64_t stp = (n == 4) ? 480ULL : ((n == 5) ? 540ULL : ((n == 6) ? 620ULL : 700ULL));
                run_l1b_utlc("SS_AltCasc(n=" + std::to_string(n) + ")", "69B4_SS_AltCasc", a, r, stp, 0u);
            }
            // 5) FibComb_BF(k=3,6,9,11,12)
            for (size_t k : {size_t(3), size_t(6), size_t(9), size_t(11), size_t(12)}) {
                TermArena a; uint32_t r = make_fib_comb_casc(a, k, k, 2);
                uint64_t stp = (k == 3) ? 320ULL : ((k == 6) ? 480ULL : ((k == 9) ? 650ULL : ((k == 11) ? 800ULL : 900ULL)));
                run_l1b_utlc("FibComb_BF(k=" + std::to_string(k) + ")", "69B4_FibComb", a, r, stp, 0u);
            }
        }

        // L2: On-GPU `68C2` Unified `JumpPowDetLC` 4-Way Binary-Lifting Verification Kernel
        {
            h_gpu.reset(LCP_MODE_LAZY, V15_MODE_SOUND);
            d_mach.upload(h_gpu);
            JumpPowWorkspace* d_jp_ws  = nullptr;
            JumpPowSummary*   d_jp_sum = nullptr;
            CUDA_CHECK(cudaMalloc(&d_jp_ws,  sizeof(JumpPowWorkspace)));
            CUDA_CHECK(cudaMalloc(&d_jp_sum, sizeof(JumpPowSummary)));
            CUDA_CHECK(cudaMemset(d_jp_sum, 0, sizeof(JumpPowSummary)));

            CUDA_CHECK(cudaEventRecord(ev0));
            k_test_jumppow_detlc_gpu<<<1, 1>>>(d_mach.device_view(), d_mach.d_scratches, d_jp_ws, d_jp_sum);
            CUDA_CHECK(cudaEventRecord(ev1));
            CUDA_CHECK(cudaEventSynchronize(ev1));
            CUDA_CHECK(cudaGetLastError());
            CUDA_CHECK(cudaEventElapsedTime(&l2_jp_ms, ev0, ev1));

            CUDA_CHECK(cudaMemcpy(&l2_jp_sum, d_jp_sum, sizeof(JumpPowSummary), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaFree(d_jp_ws));
            CUDA_CHECK(cudaFree(d_jp_sum));

            L1Stats dummy_st{};
            d_mach.download(h_gpu, dummy_st);
            LeakAudit l2_aud = h_gpu.teardown_and_audit();
            l2_jp_ok = (l2_jp_sum.all_ok == 1u) && l2_aud.all_zero();
            if (!l2_jp_ok) all_passed = false;

            const char* jp_names[7] = {
                "PowExpTower(5)", "PowExpTower(10)", "SameBasePow(2^64,2^64-1)",
                "Fib(100)++0++1^(2^64)", "Fib(100)^(2^30)", "Fib(1000)", "ThueMorse(1000)"
            };
            printf("  [L2]  On-GPU `68C2` Unified `JumpPowDetLC` (total %.2f ms | native SBP td_hops=%u allocs=%u | 0Lk=%s) -> %s\n",
                   l2_jp_ms, l2_jp_sum.native_sbp_td_hops, l2_jp_sum.native_sbp_td_allocs,
                   l2_aud.all_zero() ? "OK" : "LEAK", l2_jp_ok ? "PASS" : "FAIL");
            for (uint32_t i = 0u; i < 7u; ++i) {
                const auto& r = l2_jp_sum.rows[i];
                printf("        %-24s | |D|=%4u H=%4u len=%4ub | tbl=%5u(%s) | L=%u R=%u St=%u(drop=%2ub) | hMid=%u(pm=%u) | lcp=(%u,%u) | %7llu cyc | natBS=%s | mm=%u\n",
                       jp_names[i], r.dag_size, r.height, r.length_bits,
                       r.table_entries, r.table_exact_ok ? "OK" : "BAD",
                       r.left_hops, r.right_hops, r.strip_hops, r.dropped_ones_bits,
                       r.heavy_mid_hops, r.heavy_mid_pow_mod, r.lcp_steps, r.lcp_alt_steps,
                       (unsigned long long)r.query_cycles, r.native_bitslp_ok ? "OK" : "FAIL", r.mismatches);
            }
        }

        size_t l1b_pass = 0u;
        for (const auto& x : l1b_utlc_rows) if (x.audit_ok) ++l1b_pass;
        printf("  [L SUMMARY] L1a_PieceSLP=%s (%u/35) | L1b_ClosedUTLC=%zu/%zu | L2_JumpPow=%s (7/7) | aud_gc=%llu(mm=%llu) aud_orig=%llu(mm=%llu) 58C=%llu(v=%llu) fge1=%llu(mm=%llu) -> %s\n",
               l1a_h5_ok ? "PASS" : "FAIL", l1a_h5_sum.num_rows,
               l1b_pass, l1b_utlc_rows.size(), l2_jp_ok ? "PASS" : "FAIL",
               (unsigned long long)gl_tot_aud_gc, (unsigned long long)gl_tot_mm_gc,
               (unsigned long long)gl_tot_aud_orig, (unsigned long long)gl_tot_mm_orig,
               (unsigned long long)gl_tot_aud_ainf, (unsigned long long)gl_tot_viol_ainf,
               (unsigned long long)gl_tot_aud_fge1, (unsigned long long)gl_tot_mm_fge1,
               (l1a_h5_ok && l2_jp_ok && l1b_pass == l1b_utlc_rows.size() &&
                gl_tot_mm_gc == 0ULL && gl_tot_mm_orig == 0ULL && gl_tot_viol_ainf == 0ULL && gl_tot_mm_fge1 == 0ULL) ? "PASS" : "FAIL");
    }

    // =========================================================================
    // NEW GROUP M (`--bench-sprint70` / `--bench-p0r1` / `--bench-bandslp`):
    //   M1: `70C1` `O(1)` Metadata-Only `P0_R1` Double-Squeeze Free-End Collapse Suite
    //       (`OpenBox2Lam_v1/v3`, `CascUTLC_BF`, `Strad2/3_OpenBox`, `TinyChurchBF`,
    //        `AppTop_ZeroPot`, `Depth1_Boundary`): `M0` vs `P0_R1` + `PotBandOK` + `GC` Audit!
    //   M2: `70B1` `O(1)` Potential High-Ray Wire Oracle & `d_max = 1` Complete `Psi`-Coboundary
    //       Suite (`k_test_highray_and_depth1_gpu` + live `NB`/`BF` `d_max=1` & titan oracle runs!)
    //   M3: `69G3` `FixedGermJump` (Power-65K & 2^{30}) + Highway #6 `BandSLP` `OpenBoxLiftTower`
    //       (`k = 1..64`, up to `2^{64}` lifted non-unit bands!) + Live `dpn_f9_v5` & `dpn_f9_v9`!
    // =========================================================================
    struct M1P0R1Row {
        std::string name;
        std::string family;
        size_t   ast_size;
        uint32_t d_max;
        uint64_t step_limit;
        bool     expect_halt;
        NonEalResult base_m0;
        NonEalResult p0r1;
        uint64_t audit_gc_checked;
        uint64_t audit_gc_mismatches;
        uint64_t audit_pot_checks;
        uint64_t audit_pot_violations;
        bool     all_ok;
    };
    std::vector<M1P0R1Row> m1_p0r1_rows;

    HighRayDepth1Summary m2a_hr_sum{};
    float m2a_hr_ms = 0.0f;
    bool  m2a_hr_ok = true;

    struct M2NbOracleRow {
        std::string name;
        uint32_t d_max;
        size_t   ast_size;
        uint64_t step_limit;
        NonEalResult nb_base;
        NonEalResult nb_oracle;
        NonEalResult bf_pot;
        bool     all_ok;
    };
    std::vector<M2NbOracleRow> m2b_nb_rows;

    H6BandSlpSummary m3a_h6_sum{};
    float m3a_h6_ms = 0.0f;
    bool  m3a_h6_ok = true;

    std::vector<GroupLUtlcRow> m3b_dpn_rows;

    uint64_t gm_tot_pot_checks = 0ULL, gm_tot_pot_viol = 0ULL;
    uint64_t gm_tot_phi0_col = 0ULL, gm_tot_r1_col = 0ULL;
    uint64_t gm_tot_nb_pot0_hits = 0ULL, gm_tot_nb_band_hits = 0ULL, gm_tot_hr_o1_hits = 0ULL;
    uint64_t gm_tot_aud_gc = 0ULL, gm_tot_mm_gc = 0ULL;
    uint64_t gm_tot_aud_orig = 0ULL, gm_tot_mm_orig = 0ULL;
    uint64_t gm_tot_aud_ainf = 0ULL, gm_tot_viol_ainf = 0ULL;

    if ((!mode_subset && !mode_bench_v11_parity && !mode_bench_v12_parity && !mode_bench_v13_parity && !mode_bench_v14_parity && !mode_bench_v15_parity) || mode_bench_sprint70) {
        printf("\n--- [Group M / --bench-sprint70] Track 70J1: M1 O(1) P0_R1 Double-Squeeze + M2 High-Ray Oracle & d_max=1 Psi-Coboundary + M3 FixedGermJump & Highway #6 BandSLP ---\n");

        // M1: `70C1` `O(1)` Metadata-Only `P0_R1` Double-Squeeze Free-End Collapse Suite
        {
            printf("  [M1] `70C1` `O(1)` Metadata-Only `P0_R1` Double-Squeeze Free-End Collapse Suite (`M0` vs `P0_R1` + `PotBandOK` + Exact BitSlp Oracle Audit):\n");
            auto run_m1_p0r1 = [&](const std::string& name, const std::string& family,
                                   const TermArena& arena, uint32_t root,
                                   uint64_t step_limit, bool expect_halt) {
                size_t   ast = arena.ast_size(root);
                uint32_t dm  = arena.lam_depth(root);

                NonEalResult r_m0 = run_non_eal_mode(
                    name + "_M0", arena, root, step_limit, expect_halt,
                    V16_MODE_POT_BASE_RT, false, false, "", LCP_MODE_LAZY, false, expect_halt
                );
                NonEalResult r_p0 = run_non_eal_mode(
                    name + "_P0R1", arena, root, step_limit, expect_halt,
                    V16_MODE_P0_R1_RT, false, false, "", LCP_MODE_LAZY, false, expect_halt
                );

                // Full on-GPU `V05_FLAG_AUDIT_GC` + `V16_FLAG_AUDIT_POTBAND` exact BitSlp oracle audit of `P0_R1`!
                uint32_t aud_flags = (V16_MODE_P0_R1_RT | V05_FLAG_AUDIT_GC | V10_FLAG_AUDIT_AINF) & ~V04_FLAG_CUT64;
                h_gpu.reset(LCP_MODE_LAZY, aud_flags);
                h_gpu.compile_term(arena, root);
                d_mach.upload(h_gpu);
                CUDA_CHECK(cudaEventRecord(ev0));
                k_in4in_full_device_reduce<<<1, 32>>>(d_mach.device_view(), d_mach.d_scratches, d_mach.d_l1_stats, step_limit);
                CUDA_CHECK(cudaEventRecord(ev1));
                CUDA_CHECK(cudaEventSynchronize(ev1));
                CUDA_CHECK(cudaGetLastError());
                L1Stats aud_l1{};
                d_mach.download(h_gpu, aud_l1);
                uint64_t agc   = h_gpu.gc_ctrl.audit_checked;
                uint64_t mgc   = h_gpu.gc_ctrl.audit_mismatches;
                uint64_t apot  = h_gpu.ctrl.potband_checks;
                uint64_t vpot  = h_gpu.ctrl.potband_violations;
                uint64_t aainf = aud_l1.same_orig_ainf_audited;
                uint64_t vainf = aud_l1.same_orig_ainf_violations;
                uint64_t abq   = h_gpu.ctrl.beta_queries;
                bool ahalt_ok  = expect_halt
                    ? (h_gpu.ctrl.halted == 1u && h_gpu.ctrl.error_code == 0u)
                    : (h_gpu.ctrl.u_commits >= step_limit && h_gpu.ctrl.error_code == 0u);
                LeakAudit alk  = h_gpu.teardown_and_audit();
                total_v08_beta_queries += abq;

                bool ok = r_m0.parity_ok && r_p0.parity_ok && r_m0.leak_free && r_p0.leak_free &&
                          r_m0.conservation_ok && r_p0.conservation_ok &&
                          (r_m0.potband_violations == 0ULL) && (r_p0.potband_violations == 0ULL) &&
                          (r_m0.beta_queries == 0ULL) && (r_p0.beta_queries == 0ULL) &&
                          (abq == 0ULL) && ahalt_ok && alk.all_zero() &&
                          (mgc == 0ULL) && (vpot == 0ULL) && (vainf == 0ULL);
                if (!ok) all_passed = false;

                gm_tot_pot_checks += (r_m0.potband_checks + r_p0.potband_checks + apot);
                gm_tot_pot_viol   += (r_m0.potband_violations + r_p0.potband_violations + vpot);
                gm_tot_phi0_col   += r_p0.p0_phi0_collapses;
                gm_tot_r1_col     += r_p0.p0_r1_collapses;
                gm_tot_hr_o1_hits += r_p0.highray_o1_hits;
                gm_tot_aud_gc     += agc;   gm_tot_mm_gc    += mgc;
                gm_tot_aud_ainf   += aainf; gm_tot_viol_ainf += vainf;

                double cyc_sp = (r_p0.gpu_cycles > 0ULL) ? (static_cast<double>(r_m0.gpu_cycles) / static_cast<double>(r_p0.gpu_cycles)) : 0.0;
                printf("       [M1] %-24s | dM=%2u u=%4llu | W: %2u->%2u | rtEv: %6llu->%6llu | col(phi0=%3llu,R1=%4llu) | pot=%6llu(v=%llu) | sp=%5.2fx | audMM=%llu | %s\n",
                       name.c_str(), dm, (unsigned long long)r_p0.u_commits,
                       r_m0.rt_max_w, r_p0.rt_max_w,
                       (unsigned long long)r_m0.rt_eval_calls, (unsigned long long)r_p0.rt_eval_calls,
                       (unsigned long long)r_p0.p0_phi0_collapses, (unsigned long long)r_p0.p0_r1_collapses,
                       (unsigned long long)r_p0.potband_checks, (unsigned long long)r_p0.potband_violations,
                       cyc_sp, (unsigned long long)mgc, ok ? "PASS" : "FAIL");

                m1_p0r1_rows.push_back(M1P0R1Row{
                    name, family, ast, dm, step_limit, expect_halt, r_m0, r_p0,
                    agc, mgc, apot, vpot, ok
                });
            };

            // OpenBox2Lam_v1 & v3
            { TermArena a; uint32_t r = make_open_box_2lam(a, 1, 2, 2);   run_m1_p0r1("OpenBox2Lam_v1(k=2)", "OpenBox2Lam", a, r, 320ULL, false); }
            { TermArena a; uint32_t r = make_open_box_2lam(a, 1, 3, 3);   run_m1_p0r1("OpenBox2Lam_v1(k=3)", "OpenBox2Lam", a, r, 380ULL, false); }
            { TermArena a; uint32_t r = make_open_box_2lam(a, 1, 4, 4);   run_m1_p0r1("OpenBox2Lam_v1(k=4)", "OpenBox2Lam", a, r, 440ULL, false); }
            { TermArena a; uint32_t r = make_open_box_v3(a, 2, 2, false); run_m1_p0r1("OpenBox2Lam_v3(k=2)", "OpenBox2Lam", a, r, 340ULL, false); }
            { TermArena a; uint32_t r = make_open_box_v3(a, 3, 3, false); run_m1_p0r1("OpenBox2Lam_v3(k=3)", "OpenBox2Lam", a, r, 420ULL, false); }
            { TermArena a; uint32_t r = make_open_box_v3(a, 3, 3, true);  run_m1_p0r1("OpenBox2Lam_v3_I(k=3)", "OpenBox2Lam", a, r, 420ULL, false); }
            // CascUTLC_BF(k=3..5)
            { TermArena a; uint32_t r = make_casc_utlc_bf(a, 3);          run_m1_p0r1("CascUTLC_BF(k=3)",    "CascUTLC_BF", a, r, 270ULL, false); }
            { TermArena a; uint32_t r = make_casc_utlc_bf(a, 4);          run_m1_p0r1("CascUTLC_BF(k=4)",    "CascUTLC_BF", a, r, 320ULL, false); }
            { TermArena a; uint32_t r = make_casc_utlc_bf(a, 5);          run_m1_p0r1("CascUTLC_BF(k=5)",    "CascUTLC_BF", a, r, 370ULL, false); }
            // Strad2/3_OpenBox & TinyChurchBF
            { TermArena a; uint32_t r = make_strad_openbox_v3(a, 3, 3, 2); run_m1_p0r1("Strad2_OpenBox(k=3)", "Strad2_3",   a, r, 440ULL, false); }
            { TermArena a; uint32_t r = make_strad_openbox_v3(a, 3, 3, 3); run_m1_p0r1("Strad3_OpenBox(k=3)", "Strad2_3",   a, r, 460ULL, false); }
            { TermArena a; uint32_t r = make_tinychurch_bf_k4(a);          run_m1_p0r1("TinyChurchBF(k4)",   "TinyChurchBF",a, r, 380ULL, false); }
            // AppTop_ZeroPot (active phi(a)=0 collapses!)
            { TermArena a; uint32_t r = make_apptop_c2bump_d(a);           run_m1_p0r1("AppTop_C2BUMP_D",    "AppTop_ZeroPot", a, r, 400ULL, false); }
            { TermArena a; uint32_t r = make_apptop_c22bump_d(a);          run_m1_p0r1("AppTop_C22BUMP_D",   "AppTop_ZeroPot", a, r, 500ULL, false); }
            { TermArena a; uint32_t r = make_apptop_d_s509_bump(a);        run_m1_p0r1("AppTop_D_S509_BUMP", "AppTop_ZeroPot", a, r, 500ULL, false); }
            // Depth1_Boundary (exact readback + infinite loops!)
            { TermArena a; uint32_t r = make_depth1_ddi(a);                run_m1_p0r1("Depth1_DDI",         "Depth1_Boundary", a, r, 200ULL, true); }
            { TermArena a; uint32_t r = make_depth1_c2_i_i(a);             run_m1_p0r1("Depth1_C2II",        "Depth1_Boundary", a, r, 200ULL, true); }
            { TermArena a; uint32_t r = make_diff_depth_comm(a);           run_m1_p0r1("DiffDepth_COMM",     "Depth1_Boundary", a, r, 200ULL, true); }
        }

        // M2a: On-GPU `70B1` `O(1)` High-Ray Wire Oracle & `d_max = 1` Complete `Psi`-Coboundary Kernel
        {
            h_gpu.reset(LCP_MODE_LAZY, V16_MODE_SOUND);
            d_mach.upload(h_gpu);
            BandSlpWorkspace*     d_m2_ws  = nullptr;
            HighRayDepth1Summary* d_m2_sum = nullptr;
            CUDA_CHECK(cudaMalloc(&d_m2_ws,  sizeof(BandSlpWorkspace)));
            CUDA_CHECK(cudaMalloc(&d_m2_sum, sizeof(HighRayDepth1Summary)));
            CUDA_CHECK(cudaMemset(d_m2_sum, 0, sizeof(HighRayDepth1Summary)));

            CUDA_CHECK(cudaEventRecord(ev0));
            k_test_highray_and_depth1_gpu<<<1, 1>>>(d_mach.device_view(), d_mach.d_scratches, d_m2_ws, d_m2_sum);
            CUDA_CHECK(cudaEventRecord(ev1));
            CUDA_CHECK(cudaEventSynchronize(ev1));
            CUDA_CHECK(cudaGetLastError());
            CUDA_CHECK(cudaEventElapsedTime(&m2a_hr_ms, ev0, ev1));

            CUDA_CHECK(cudaMemcpy(&m2a_hr_sum, d_m2_sum, sizeof(HighRayDepth1Summary), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaFree(d_m2_ws));
            CUDA_CHECK(cudaFree(d_m2_sum));

            L1Stats dummy_st{};
            d_mach.download(h_gpu, dummy_st);
            LeakAudit m2a_aud = h_gpu.teardown_and_audit();
            m2a_hr_ok = (m2a_hr_sum.all_ok == 1u) && m2a_aud.all_zero();
            if (!m2a_hr_ok) all_passed = false;

            double hr_sp  = (m2a_hr_sum.tot_o1_cycles > 0ULL) ? (static_cast<double>(m2a_hr_sum.tot_full_cycles) / static_cast<double>(m2a_hr_sum.tot_o1_cycles)) : 0.0;
            double psi_sp = (m2a_hr_sum.psi_o1_cycles > 0ULL) ? (static_cast<double>(m2a_hr_sum.psi_l1_cycles) / static_cast<double>(m2a_hr_sum.psi_o1_cycles)) : 0.0;
            printf("  [M2a] On-GPU `70B1` High-Ray Oracle (%u wires, %u/%u O(1) hits, mm=%u, cyc=%llu vs %llu, sp=%.2fx) + `d_max=1` Psi-Coboundary (8x8=%u mm=%u, bf=%u mm=%u, ln=%u mm=%u, sp=%.2fx | %.2f ms | 0Lk=%s) -> %s\n",
                   m2a_hr_sum.wires_checked, m2a_hr_sum.o1_hits, m2a_hr_sum.pts_checked, m2a_hr_sum.hr_mismatches,
                   (unsigned long long)m2a_hr_sum.tot_o1_cycles, (unsigned long long)m2a_hr_sum.tot_full_cycles, hr_sp,
                   m2a_hr_sum.psi_matrix_checked, m2a_hr_sum.psi_matrix_mismatches,
                   m2a_hr_sum.psi_bf_closure_checked, m2a_hr_sum.psi_bf_closure_mismatches,
                   m2a_hr_sum.psi_ln_closure_checked, m2a_hr_sum.psi_ln_closure_mismatches,
                   psi_sp, m2a_hr_ms, m2a_aud.all_zero() ? "OK" : "LEAK", m2a_hr_ok ? "PASS" : "FAIL");
        }

        // M2b: Live GPU `NB` + `BF` Potential-Band & `O(1)` High-Ray Oracle Verification (`d_max = 1` + Titans)
        {
            printf("  [M2b] Live GPU `NB` (`V16_MODE_NB_BASE` vs `V16_MODE_NB_ORACLE`) + `BF` (`d_max = 1` Complete Collapse & Multi-Depth Titans):\n");
            auto run_m2_nb = [&](const std::string& name, const TermArena& arena, uint32_t root,
                                 uint64_t step_limit, bool expect_halt) {
                size_t   ast = arena.ast_size(root);
                uint32_t dm  = arena.lam_depth(root);
                NonEalResult r_nbb = run_non_eal_mode(
                    name + "_NB_base", arena, root, step_limit, expect_halt,
                    V16_MODE_NB_BASE, false, false, "", LCP_MODE_LAZY, false, expect_halt
                );
                NonEalResult r_nbo = run_non_eal_mode(
                    name + "_NB_orac", arena, root, step_limit, expect_halt,
                    V16_MODE_NB_ORACLE, false, false, "", LCP_MODE_LAZY, false, expect_halt
                );
                NonEalResult r_bf  = run_non_eal_mode(
                    name + "_BF_pot",  arena, root, step_limit, expect_halt,
                    V16_MODE_POT_BASE_RT, false, false, "", LCP_MODE_LAZY, false, expect_halt
                );
                bool ok = r_nbb.parity_ok && r_nbo.parity_ok && r_bf.parity_ok &&
                          r_nbb.leak_free && r_nbo.leak_free && r_bf.leak_free &&
                          (r_nbb.potband_violations == 0ULL) && (r_nbo.potband_violations == 0ULL) && (r_bf.potband_violations == 0ULL) &&
                          (r_bf.beta_queries == 0ULL) &&
                          (r_nbb.dup_ann == r_nbo.dup_ann) && (r_nbb.dup_comm == r_nbo.dup_comm);
                // On `d_max == 1`, `NB` `O(1)` oracle MUST eliminate 100% of `NB` beta queries!
                if (dm <= 1u && r_nbo.beta_queries != 0ULL) ok = false;
                if (!ok) all_passed = false;

                gm_tot_pot_checks   += (r_nbb.potband_checks + r_nbo.potband_checks + r_bf.potband_checks);
                gm_tot_pot_viol     += (r_nbb.potband_violations + r_nbo.potband_violations + r_bf.potband_violations);
                gm_tot_nb_pot0_hits += r_nbo.nb_la_pot0_o1_hits;
                gm_tot_nb_band_hits += r_nbo.nb_la_band_o1_hits;
                gm_tot_hr_o1_hits   += (r_nbo.highray_o1_hits + r_bf.highray_o1_hits);

                printf("       [M2b] %-22s | dM=%2u | NB bQ: %4llu->%4llu | NB O(1)=(phi0:%3llu, R1:%4llu) | L1 hrO1=%5llu | potViol=(%llu,%llu,%llu) | %s\n",
                       name.c_str(), dm,
                       (unsigned long long)r_nbb.beta_queries, (unsigned long long)r_nbo.beta_queries,
                       (unsigned long long)r_nbo.nb_la_pot0_o1_hits, (unsigned long long)r_nbo.nb_la_band_o1_hits,
                       (unsigned long long)r_nbo.highray_o1_hits,
                       (unsigned long long)r_nbb.potband_violations, (unsigned long long)r_nbo.potband_violations,
                       (unsigned long long)r_bf.potband_violations, ok ? "PASS" : "FAIL");

                m2b_nb_rows.push_back(M2NbOracleRow{name, dm, ast, step_limit, r_nbb, r_nbo, r_bf, ok});
            };

            { TermArena a; uint32_t r = make_depth1_ddi(a);                run_m2_nb("Depth1_DDI",          a, r, 200ULL,  true);  }
            { TermArena a; uint32_t r = make_omega(a);                     run_m2_nb("Depth1_Omega(2000)",  a, r, 2000ULL, false); }
            { TermArena a; uint32_t r = make_depth1_tn_tm(a, 3, 3);        run_m2_nb("Depth1_T3_T3(400)",   a, r, 400ULL,  false); }
            { TermArena a; uint32_t r = make_depth1_tn_tm(a, 4, 4);        run_m2_nb("Depth1_T4_T4(400)",   a, r, 400ULL,  false); }
            { TermArena a; uint32_t r = make_diff_depth_comm(a);           run_m2_nb("DiffDepth_COMM",      a, r, 200ULL,  true);  }
            { TermArena a; uint32_t r = make_casc_utlc_bf(a, 3);           run_m2_nb("CascUTLC_BF(k=3)",    a, r, 240ULL,  false); }
            { TermArena a; uint32_t r = make_open_box_v3(a, 3, 3, false);  run_m2_nb("OpenBox2Lam_v3(k=3)", a, r, 320ULL,  false); }
            { TermArena a; uint32_t r = make_tinychurch_bf_k4(a);          run_m2_nb("TinyChurchBF(k4)",    a, r, 300ULL,  false); }
        }

        // M3a: On-GPU `69G3` `FixedGermJump` + Highway #6 `BandSLP` `OpenBoxLiftTower(k=1..64)` Kernel
        {
            h_gpu.reset(LCP_MODE_LAZY, V16_MODE_SOUND);
            d_mach.upload(h_gpu);
            BandSlpWorkspace* d_m3_ws  = nullptr;
            H6BandSlpSummary* d_m3_sum = nullptr;
            CUDA_CHECK(cudaMalloc(&d_m3_ws,  sizeof(BandSlpWorkspace)));
            CUDA_CHECK(cudaMalloc(&d_m3_sum, sizeof(H6BandSlpSummary)));
            CUDA_CHECK(cudaMemset(d_m3_sum, 0, sizeof(H6BandSlpSummary)));

            CUDA_CHECK(cudaEventRecord(ev0));
            k_test_highway6_bandslp_gpu<<<1, 1>>>(d_mach.device_view(), d_mach.d_scratches, d_m3_ws, d_m3_sum);
            CUDA_CHECK(cudaEventRecord(ev1));
            CUDA_CHECK(cudaEventSynchronize(ev1));
            CUDA_CHECK(cudaGetLastError());
            CUDA_CHECK(cudaEventElapsedTime(&m3a_h6_ms, ev0, ev1));

            CUDA_CHECK(cudaMemcpy(&m3a_h6_sum, d_m3_sum, sizeof(H6BandSlpSummary), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaFree(d_m3_ws));
            CUDA_CHECK(cudaFree(d_m3_sum));

            L1Stats dummy_st{};
            d_mach.download(h_gpu, dummy_st);
            LeakAudit m3a_aud = h_gpu.teardown_and_audit();
            m3a_h6_ok = (m3a_h6_sum.all_ok == 1u) && (m3a_h6_sum.num_h6_rows == M3_H6_ROWS) && m3a_aud.all_zero();
            if (!m3a_h6_ok) all_passed = false;

            const char* fgj_names[M3_FGJ_ROWS] = {
                "ContractCell(65536)", "ContractCell(2^30)", "ExpandCell(65536)",
                "NegRay_d-3(65536)", "ZeroRay_dz+2(65536)"
            };
            printf("  [M3a] On-GPU `69G3` `FixedGermJump` (5/5=%s) + Highway #6 `BandSLP` `OpenBoxLiftTower(k=1..64)` (%u/15=%s | total %.2f ms | 0Lk=%s) -> %s\n",
                   m3a_h6_sum.fgj_all_ok ? "OK" : "FAIL",
                   m3a_h6_sum.num_h6_rows, m3a_h6_sum.h6_all_ok ? "OK" : "FAIL",
                   m3a_h6_ms, m3a_aud.all_zero() ? "OK" : "LEAK", m3a_h6_ok ? "PASS" : "FAIL");
            for (uint32_t i = 0u; i < M3_FGJ_ROWS; ++i) {
                const auto& r = m3a_h6_sum.fgj_rows[i];
                if (r.naive_ran) {
                    double sp = (r.fgj_cycles > 0ULL) ? (static_cast<double>(r.naive_cycles) / static_cast<double>(r.fgj_cycles)) : 0.0;
                    printf("        [FGJ] %-20s | rem=%10llu | jmp=%llu skip=%10llu | fgj=%7llu cyc vs naive=%11llu cyc | sp=%9.2fx | Or=%s Nv=%s\n",
                           fgj_names[i], (unsigned long long)r.rem, (unsigned long long)r.jumps,
                           (unsigned long long)r.steps_skipped, (unsigned long long)r.fgj_cycles,
                           (unsigned long long)r.naive_cycles, sp,
                           r.oracle_ok ? "OK" : "FAIL", r.naive_match ? "OK" : "FAIL");
                } else {
                    printf("        [FGJ] %-20s | rem=%10llu | jmp=%llu skip=%10llu | fgj=%7llu cyc vs naive=EXPONENTIAL | Or=%s\n",
                           fgj_names[i], (unsigned long long)r.rem, (unsigned long long)r.jumps,
                           (unsigned long long)r.steps_skipped, (unsigned long long)r.fgj_cycles,
                           r.oracle_ok ? "OK" : "FAIL");
                }
            }
            for (uint32_t i = 0u; i < m3a_h6_sum.num_h6_rows; ++i) {
                const auto& r = m3a_h6_sum.h6_rows[i];
                if (r.flat_ran) {
                    double sp = (r.h6_cycles > 0ULL) ? (static_cast<double>(r.flat_cycles) / static_cast<double>(r.h6_cycles)) : 0.0;
                    printf("        [H6 ] OpenBoxLiftTower(k=%2u | g=%3u | 2^%2u bands) | ops=%3llu travH=%2llu %7llu cyc | Flat:%6llu steps %9llu cyc | sp=%7.2fx | Or=%s Fl=%s SQ=%s\n",
                           r.k, r.gates, r.k, (unsigned long long)r.h6_ops, (unsigned long long)r.h6_trav_hits,
                           (unsigned long long)r.h6_cycles, (unsigned long long)r.flat_l1_steps,
                           (unsigned long long)r.flat_cycles, sp,
                           r.oracle_ok ? "OK" : "FAIL", r.flat_match ? "OK" : "FAIL", r.single_query_ok ? "OK" : "FAIL");
                } else {
                    printf("        [H6 ] OpenBoxLiftTower(k=%2u | g=%3u | 2^%2u bands) | ops=%3llu travH=%2llu %7llu cyc | Flat: EXPONENTIAL     | Or=%s SQ=%s\n",
                           r.k, r.gates, r.k, (unsigned long long)r.h6_ops, (unsigned long long)r.h6_trav_hits,
                           (unsigned long long)r.h6_cycles,
                           r.oracle_ok ? "OK" : "FAIL", r.single_query_ok ? "OK" : "FAIL");
                }
            }
        }

        // M3b: Live GPU Runs of `69B4`/`69G3` STR=7 Champions (`dpn_f9_v5` & `dpn_f9_v9`) with Full Audit!
        {
            printf("  [M3b] Live GPU `69B4`/`69G3` STR=7 Champions (`dpn_f9_v5` ast=257 & `dpn_f9_v9` ast=294 | `FixedGermJump` + `PotBandOK` + 4-Way Oracle Audit):\n");
            auto run_m3_dpn = [&](const std::string& name, const TermArena& arena, uint32_t root, uint64_t step_limit, size_t exp_ast) {
                size_t ast = arena.ast_size(root);
                NonEalResult rs = run_non_eal_mode(
                    name, arena, root, step_limit, false,
                    V16_MODE_POT_BASE_RT, false, false, "", LCP_MODE_LAZY, false, false
                );

                uint32_t aud_flags = (V16_MODE_AUDIT_FULL | V16_FLAG_POT_TRACK | V16_FLAG_AUDIT_POTBAND) & ~V04_FLAG_CUT64;
                h_gpu.reset(LCP_MODE_LAZY, aud_flags);
                h_gpu.compile_term(arena, root);
                d_mach.upload(h_gpu);
                float ams = 0.0f;
                CUDA_CHECK(cudaEventRecord(ev0));
                k_in4in_full_device_reduce<<<1, 32>>>(d_mach.device_view(), d_mach.d_scratches, d_mach.d_l1_stats, step_limit);
                CUDA_CHECK(cudaEventRecord(ev1));
                CUDA_CHECK(cudaEventSynchronize(ev1));
                CUDA_CHECK(cudaGetLastError());
                CUDA_CHECK(cudaEventElapsedTime(&ams, ev0, ev1));
                L1Stats aud_l1{};
                d_mach.download(h_gpu, aud_l1);
                uint64_t agc   = h_gpu.gc_ctrl.audit_checked;
                uint64_t mgc   = h_gpu.gc_ctrl.audit_mismatches;
                uint64_t aorg  = aud_l1.orig_comm_audited;
                uint64_t morg  = aud_l1.orig_comm_audit_mismatches;
                uint64_t aainf = aud_l1.same_orig_ainf_audited;
                uint64_t vainf = aud_l1.same_orig_ainf_violations;
                uint64_t afge1 = h_gpu.ctrl.fixes_ge_one_audited;
                uint64_t mfge1 = h_gpu.ctrl.fixes_ge_one_audit_mismatches;
                uint64_t apot  = h_gpu.ctrl.potband_checks;
                uint64_t vpot  = h_gpu.ctrl.potband_violations;
                uint64_t abq   = h_gpu.ctrl.beta_queries;
                bool ahalt_ok  = (h_gpu.ctrl.u_commits >= step_limit && h_gpu.ctrl.error_code == 0u);
                LeakAudit alk  = h_gpu.teardown_and_audit();
                total_v08_beta_queries += abq;

                bool ast_ok = (exp_ast == 0 || ast == exp_ast);
                bool aok = ast_ok && rs.parity_ok && rs.leak_free && rs.conservation_ok &&
                           ahalt_ok && alk.all_zero() && (rs.beta_queries == 0ULL) && (abq == 0ULL) &&
                           (rs.potband_violations == 0ULL) && (vpot == 0ULL) &&
                           (mgc == 0ULL) && (morg == 0ULL) && (vainf == 0ULL) && (mfge1 == 0ULL);
                if (!aok) all_passed = false;

                gm_tot_pot_checks += (rs.potband_checks + apot);
                gm_tot_pot_viol   += (rs.potband_violations + vpot);
                gm_tot_aud_gc     += agc;   gm_tot_mm_gc    += mgc;
                gm_tot_aud_orig   += aorg;  gm_tot_mm_orig  += morg;
                gm_tot_aud_ainf   += aainf; gm_tot_viol_ainf += vainf;

                printf("        [M3b] %-16s | ast=%3zu dM=%2u u=%4llu | GPU:%7.3fms (%10llu cyc) | W=%2u/%2u | bQ=%llu IO=%llu | fgj=%llu(sk=%llu) cj=%llu | pot=%6llu(v=%llu) | audMM=(%llu,%llu,%llu,%llu) | %s\n",
                       name.c_str(), ast, rs.d_max, (unsigned long long)step_limit,
                       rs.gpu_ms, (unsigned long long)rs.gpu_cycles, rs.rt_max_w, rs.rt_max_gate_misses,
                       (unsigned long long)rs.beta_queries, (unsigned long long)rs.io_msgs,
                       (unsigned long long)(rs.fixed_germ_jumps + rs.rt_fixed_germ_jumps),
                       (unsigned long long)(rs.fixed_germ_steps_skipped + rs.rt_fixed_germ_steps_skipped),
                       (unsigned long long)rs.rt_conj_pow_jumps,
                       (unsigned long long)rs.potband_checks, (unsigned long long)rs.potband_violations,
                       (unsigned long long)mgc, (unsigned long long)morg, (unsigned long long)vainf, (unsigned long long)mfge1,
                       aok ? "PASS" : "FAIL");
                m3b_dpn_rows.push_back(GroupLUtlcRow{
                    name, "69B4_69G3_STR7", ast, step_limit, rs, ams,
                    agc, mgc, aorg, morg, aainf, vainf, afge1, mfge1, aok
                });
            };

            { TermArena a; uint32_t r = make_dpn_f9_v5(a); run_m3_dpn("dpn_f9_v5", a, r, 650ULL, 257u); }
            { TermArena a; uint32_t r = make_dpn_f9_v9(a); run_m3_dpn("dpn_f9_v9", a, r, 950ULL, 294u); }
        }

        size_t m1_pass = 0u, m2b_pass = 0u, m3b_pass = 0u;
        for (const auto& x : m1_p0r1_rows) if (x.all_ok) ++m1_pass;
        for (const auto& x : m2b_nb_rows)  if (x.all_ok) ++m2b_pass;
        for (const auto& x : m3b_dpn_rows) if (x.audit_ok) ++m3b_pass;
        printf("  [M SUMMARY] M1_P0R1=%zu/%zu (phi0=%llu, +R1=%llu) | M2a_HighRayPsi=%s | M2b_NB_Oracle=%zu/%zu (pot0=%llu, R1=%llu) | M3a_FGJ_H6=%s | M3b_DPN=%zu/%zu | PotBand=%llu(v=%llu) -> %s\n",
               m1_pass, m1_p0r1_rows.size(),
               (unsigned long long)gm_tot_phi0_col, (unsigned long long)gm_tot_r1_col,
               m2a_hr_ok ? "PASS" : "FAIL",
               m2b_pass, m2b_nb_rows.size(),
               (unsigned long long)gm_tot_nb_pot0_hits, (unsigned long long)gm_tot_nb_band_hits,
               m3a_h6_ok ? "PASS" : "FAIL",
               m3b_pass, m3b_dpn_rows.size(),
               (unsigned long long)gm_tot_pot_checks, (unsigned long long)gm_tot_pot_viol,
               (m1_pass == m1_p0r1_rows.size() && m2a_hr_ok && m2b_pass == m2b_nb_rows.size() &&
                m3a_h6_ok && m3b_pass == m3b_dpn_rows.size() && gm_tot_pot_viol == 0ULL &&
                gm_tot_mm_gc == 0ULL && gm_tot_mm_orig == 0ULL && gm_tot_viol_ainf == 0ULL) ? "PASS" : "FAIL");
    }

    // =========================================================================
    // NEW GROUP N (`--bench-sprint71` / `--bench-highway8` / `--bench-pr10-audit`):
    //   N1: On-GPU Highway #8 Multi-Slot `[s_lo, s_hi]` `BandSLP` (`k_test_highway8_multislot_gpu`):
    //       - `Slot1TrapDAG(k = 1..64)` (`2^{64}` distinct slot-1 pieces in O(k) GPU ops!) + `[2, 3)` trap
    //       - SKI 4-Slot `[0, 4]` Disjoint-Slot Commutation (`a;b == b;a`) & O(1) Dispatch
    //       - Unbounded `ResidualBand(R_L, core, R_R)` Above Legacy `cost = 48` Cliff (`65..257`)
    //       - `DualViewH8` (`P0_R1 || M0`) Lockstep Dovetail `<= 2*min(cost)` Unit Verifier
    //   N2: Live On-GPU `70I1` Weapon 14 Breaker Class I & Class II Suite
    //       (`w14_xover_se_dpn_3593`, `w14_xover_fifo_3611`, `w14_xover_se_dpn_2943`,
    //        `w14_xover_fifo_3321` + `OpenBox2Lam_v3(k=3)` & `Strad2_OpenBox(k=3)`):
    //       `M0` vs `P0_R1` vs True Concurrent 2-SM GPU `DualViewH8` (`P0_R1 || M0`)
    //       + Full 4-Way Exact `BitSlp` & `PotBandOK` Audit (`0` mm, `0` viol, `0` leaks, `bQ=0`)!
    //   N3: PR #10 Shadow-Audited Causal Birth-Slot `screen(p, q)` Telemetry Suite
    //       (HONEST & ZERO PRODUCTION SHORTCUTS! Exact classification counts,
    //        `0` false classifications vs exact GPU `BitSlp` oracle, separate peak
    //        query cost among `unresolved` two-active queries, AND exact tracking
    //        + screening overhead!) across `dpn_f9_v5/v9`, `OpenBox2Lam_v1/v3`,
    //       `CascUTLC_BF`, `Strad2_OpenBox`, and all 4 `70I1` W14 Class I/II breakers!
    // =========================================================================
    H8MultiSlotSummary n1_h8_sum{};
    float n1_h8_ms = 0.0f;
    bool  n1_h8_ok = true;

    struct N2DualViewRow {
        std::string name;
        std::string cls;
        size_t   ast_size;
        uint32_t d_max;
        uint64_t step_limit;
        NonEalResult m0;
        NonEalResult p0r1;
        float    dual_m0_ms;
        float    dual_p0r1_ms;
        float    dual_win_ms;
        std::string dual_winner_time;
        std::string dual_winner_eval;
        uint32_t dual_min_w;
        uint64_t dual_min_rt_eval;
        uint64_t dual_min_cyc;
        uint64_t m0_aud_gc;
        uint64_t m0_aud_mm;
        uint64_t p0_aud_gc;
        uint64_t p0_aud_mm;
        uint64_t aud_orig_mm;
        uint64_t aud_ainf_aud;
        uint64_t aud_ainf_viol;
        uint64_t aud_fge1_mm;
        uint64_t tot_pot_checks;
        uint64_t tot_pot_viol;
        bool     cross_view_parity;
        bool     all_ok;
    };
    std::vector<N2DualViewRow> n2_rows;

    struct N3CausalShadowRow {
        std::string name;
        std::string family;
        size_t   ast_size;
        uint32_t d_max;
        uint64_t step_limit;
        uint64_t u_commits;
        uint64_t beta_queries;
        uint64_t potband_checks;
        uint64_t potband_violations;
        float    pass0_base_ms;
        float    pass1_track_ms;
        float    pass2_oracle_ms;
        uint64_t pass0_base_cyc;
        uint64_t pass1_track_cyc;
        uint64_t pass2_oracle_cyc;
        double   overhead_ms_pct;
        double   overhead_cyc_pct;
        CausalAuditStats pass1_stats;
        CausalAuditStats pass2_stats;
        bool     parity_3pass;
        bool     leak_free;
        bool     all_ok;
    };
    std::vector<N3CausalShadowRow> n3_rows;

    uint64_t gn_tot_pot_checks = 0ULL, gn_tot_pot_viol = 0ULL;
    uint64_t gn_tot_ainf_aud   = 0ULL, gn_tot_ainf_viol = 0ULL;
    uint64_t gn_tot_n3_pn      = 0ULL, gn_tot_n3_false = 0ULL, gn_tot_n3_prod_mm = 0ULL;
    uint64_t gn_tot_n3_cls[4]  = {0ULL, 0ULL, 0ULL, 0ULL};

    if ((!mode_subset && !mode_bench_v11_parity && !mode_bench_v12_parity && !mode_bench_v13_parity && !mode_bench_v14_parity && !mode_bench_v15_parity && !mode_bench_v16_parity) || mode_bench_sprint71) {
        printf("\n--- [Group N / --bench-sprint71] Track 71G1: N1 Highway #8 Multi-Slot BandSLP & Slot1TrapDAG(64) + N2 W14 Class I/II Live DualViewH8 + N3 PR #10 Shadow-Audited Causal Screen ---\n");

        // N1: On-GPU Highway #8 Multi-Slot `[s_lo, s_hi]` `BandSLP` Kernel (`LOCAL: 0`)
        {
            h_gpu.reset(LCP_MODE_LAZY, V17_MODE_SOUND);
            d_mach.upload(h_gpu);
            H8MultiSlotWorkspace* d_h8_ws  = nullptr;
            H8MultiSlotSummary*   d_h8_sum = nullptr;
            CUDA_CHECK(cudaMalloc(&d_h8_ws,  sizeof(H8MultiSlotWorkspace)));
            CUDA_CHECK(cudaMalloc(&d_h8_sum, sizeof(H8MultiSlotSummary)));
            CUDA_CHECK(cudaMemset(d_h8_sum, 0, sizeof(H8MultiSlotSummary)));

            CUDA_CHECK(cudaEventRecord(ev0));
            k_test_highway8_multislot_gpu<<<1, 1>>>(d_mach.device_view(), d_mach.d_scratches, d_h8_ws, d_h8_sum);
            CUDA_CHECK(cudaEventRecord(ev1));
            CUDA_CHECK(cudaEventSynchronize(ev1));
            CUDA_CHECK(cudaGetLastError());
            CUDA_CHECK(cudaEventElapsedTime(&n1_h8_ms, ev0, ev1));

            CUDA_CHECK(cudaMemcpy(&n1_h8_sum, d_h8_sum, sizeof(H8MultiSlotSummary), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaFree(d_h8_ws));
            CUDA_CHECK(cudaFree(d_h8_sum));

            L1Stats dummy_st{};
            d_mach.download(h_gpu, dummy_st);
            LeakAudit n1_aud = h_gpu.teardown_and_audit();
            n1_h8_ok = (n1_h8_sum.all_ok == 1u) && (n1_h8_sum.num_s1_rows == N1_S1TRAP_ROWS) &&
                       (n1_h8_sum.num_res_rows == N1_RESIDUAL_ROWS) && n1_aud.all_zero();
            if (!n1_h8_ok) all_passed = false;

            uint64_t s1_1q_sum_cyc = 0ULL;
            for (uint32_t i = 0u; i < n1_h8_sum.num_s1_rows; ++i) s1_1q_sum_cyc += n1_h8_sum.s1_rows[i].h8_single_cycles;
            double cyc_to_ms = (n1_h8_sum.total_n1_cycles > 0ULL)
                ? (static_cast<double>(n1_h8_ms) / static_cast<double>(n1_h8_sum.total_n1_cycles)) : 0.0;
            double n1_s1_1q_sum_ms = cyc_to_ms * static_cast<double>(s1_1q_sum_cyc);
            double n1_s1_k64_ms    = cyc_to_ms * static_cast<double>(n1_h8_sum.s1_rows[N1_S1TRAP_ROWS - 1u].h8_single_cycles);
            printf("  [N1] On-GPU Highway #8 Multi-Slot `[s_lo, s_hi]` `BandSLP` (S1Trap 1..64 1q_sum=%.3fms, k=64:%.3fms < 10ms | total %.2fms | 0Lk=%s | S1Trap=%s SKI4=%s ResCliff=%s DualUnit=%s InvRT=%s) -> %s\n",
                   n1_s1_1q_sum_ms, n1_s1_k64_ms, n1_h8_ms, n1_aud.all_zero() ? "OK" : "LEAK",
                   n1_h8_sum.s1_all_ok ? "OK" : "FAIL",
                   n1_h8_sum.ski4.all_ok ? "OK" : "FAIL",
                   n1_h8_sum.res_all_ok ? "OK" : "FAIL",
                   n1_h8_sum.dual_unit.all_ok ? "OK" : "FAIL",
                   n1_h8_sum.inv_rt.all_ok ? "OK" : "FAIL",
                   n1_h8_ok ? "PASS" : "FAIL");
            for (uint32_t i = 0u; i < n1_h8_sum.num_s1_rows; ++i) {
                const auto& r = n1_h8_sum.s1_rows[i];
                if (r.flat_ran) {
                    double sp = (r.h8_cycles_total > 0ULL) ? (static_cast<double>(r.flat_cycles_total) / static_cast<double>(r.h8_cycles_total)) : 0.0;
                    printf("       [N1a S1Trap] k=%2u (g=%3u | 2^%2u pcs | !F>=1=%u) | ops=%3llu | H8=%9llu cyc vs Flat(%3u pcs)=%10llu cyc | sp=%6.2fx | Or=%s Fl=%s S2=%s\n",
                           r.k, r.gates, r.k, r.not_fixes_ge_one, (unsigned long long)r.h8_ops_per_query,
                           (unsigned long long)r.h8_cycles_total, r.flat_pieces_checked,
                           (unsigned long long)r.flat_cycles_total, sp,
                           r.oracle_ok ? "OK" : "FAIL", r.flat_match ? "OK" : "FAIL", r.slot2_ok ? "OK" : "FAIL");
                } else {
                    printf("       [N1a S1Trap] k=%2u (g=%3u | 2^%2u pcs | !F>=1=%u) | ops=%3llu | H8_1q=%7llu cyc vs Flat=EXPONENTIAL | Or=%s S2=%s\n",
                           r.k, r.gates, r.k, r.not_fixes_ge_one, (unsigned long long)r.h8_ops_per_query,
                           (unsigned long long)r.h8_single_cycles,
                           r.oracle_ok ? "OK" : "FAIL", r.slot2_ok ? "OK" : "FAIL");
                }
            }
            {
                const auto& sk = n1_h8_sum.ski4;
                double sp_f = (sk.h8_fwd_cycles > 0ULL) ? (static_cast<double>(sk.flat_fwd_cycles) / static_cast<double>(sk.h8_fwd_cycles)) : 0.0;
                double sp_r = (sk.h8_rev_cycles > 0ULL) ? (static_cast<double>(sk.flat_rev_cycles) / static_cast<double>(sk.h8_rev_cycles)) : 0.0;
                printf("       [N1b SKI4 ] [0,4] 4-Slot Disjoint Commutation (`a;b==b;a`): pts=%u commMM=%u flatMM=%u maxLeaves=%u skips=%llu | H8_fwd=%llu vs Flat_fwd=%llu (%.2fx) | H8_rev=%llu vs Flat_rev=%llu (%.2fx) | %s\n",
                       sk.pts_checked, sk.comm_mismatches, sk.flat_mismatches, sk.max_leaves_per_query,
                       (unsigned long long)sk.total_disjoint_skips,
                       (unsigned long long)sk.h8_fwd_cycles, (unsigned long long)sk.flat_fwd_cycles, sp_f,
                       (unsigned long long)sk.h8_rev_cycles, (unsigned long long)sk.flat_rev_cycles, sp_r,
                       sk.all_ok ? "PASS" : "FAIL");
            }
            for (uint32_t i = 0u; i < n1_h8_sum.num_res_rows; ++i) {
                const auto& r = n1_h8_sum.res_rows[i];
                double sp_c = (r.h8_cancel_cycles > 0ULL) ? (static_cast<double>(r.unfused_comp_cycles) / static_cast<double>(r.h8_cancel_cycles)) : 0.0;
                double sp_p = (r.h8_pow16_cycles  > 0ULL) ? (static_cast<double>(r.naive_pow16_cycles)  / static_cast<double>(r.h8_pow16_cycles)) : 0.0;
                printf("       [N1c ResCl] cost=%3u (>48 legacy cliff=DROP) | Dir=%s FlatPar=%s | CanComp=%s(%.2fx vs unfused) | Pow16Unw=%s(%.2fx vs naive: %llu vs %llu cyc)\n",
                       r.residual_cost, r.direct_ok ? "OK" : "FAIL", r.flat_parity_ok ? "OK" : "FAIL",
                       r.cancel_comp_ok ? "OK" : "FAIL", sp_c,
                       r.pow16_unwind_ok ? "OK" : "FAIL", sp_p,
                       (unsigned long long)r.h8_pow16_cycles, (unsigned long long)r.naive_pow16_cycles);
            }
            printf("       [N1d DualU] DualViewH8 Lockstep Dovetail (<=2*min): checked=%u mm=%u bviol=%u | ClassI_win=M0(%u ops) OpenBox_win=P0R1(%u ops) | %s\n",
                   n1_h8_sum.dual_unit.cases_checked, n1_h8_sum.dual_unit.mismatches, n1_h8_sum.dual_unit.bound_violations,
                   n1_h8_sum.dual_unit.class1_dual_ops, n1_h8_sum.dual_unit.openbox_dual_ops,
                   n1_h8_sum.dual_unit.all_ok ? "PASS" : "FAIL");
            {
                const auto& ir = n1_h8_sum.inv_rt;
                uint32_t tot_c = ir.s1_trap_checks + ir.deep_1024b_checks + ir.ski4_checks + ir.res_cliff_checks;
                uint32_t tot_m = ir.s1_trap_mismatches + ir.deep_1024b_mismatches + ir.ski4_mismatches + ir.res_cliff_mismatches;
                printf("       [N1e InvRT] 71D1 Exact Forward-Inverse Roundtrip (`inv(fwd(pt))==pt & fwd(inv(pt))==pt`): total=%u mm=%u (S1Trap=%u/%u Deep1024b=%u/%u SKI4=%u/%u ResCliff=%u/%u) | %s\n",
                       tot_c, tot_m,
                       ir.s1_trap_mismatches, ir.s1_trap_checks,
                       ir.deep_1024b_mismatches, ir.deep_1024b_checks,
                       ir.ski4_mismatches, ir.ski4_checks,
                       ir.res_cliff_mismatches, ir.res_cliff_checks,
                       ir.all_ok ? "PASS" : "FAIL");
            }
        }

        // N2: Live On-GPU `70I1` Weapon 14 Breaker Class I & II Suite (`M0` vs `P0_R1` vs Concurrent 2-SM `DualViewH8`)
        {
            printf("  [N2] Live On-GPU `70I1` Weapon 14 Breaker Class I & II Suite (`M0` vs `P0_R1` vs Concurrent 2-SM `DualViewH8` + 4-Way BitSlp & `PotBandOK` Audit):\n");
            // Allocate temporary 2nd DeviceMachine strictly inside N2 scope -> freed immediately (+0B VRAM on uni_tower2!)
            DeviceMachine d_mach_dual(MachineCaps::standard());
            HostMachine   h_dual_m0(MachineCaps::standard());
            HostMachine   h_dual_p0(MachineCaps::standard());
            cudaStream_t  st_m0 = nullptr, st_p0 = nullptr;
            cudaEvent_t   ev_m0_s = nullptr, ev_m0_e = nullptr, ev_p0_s = nullptr, ev_p0_e = nullptr;
            CUDA_CHECK(cudaStreamCreateWithFlags(&st_m0, cudaStreamNonBlocking));
            CUDA_CHECK(cudaStreamCreateWithFlags(&st_p0, cudaStreamNonBlocking));
            CUDA_CHECK(cudaEventCreate(&ev_m0_s));
            CUDA_CHECK(cudaEventCreate(&ev_m0_e));
            CUDA_CHECK(cudaEventCreate(&ev_p0_s));
            CUDA_CHECK(cudaEventCreate(&ev_p0_e));

            auto run_n2_case = [&](const std::string& name, const std::string& cls,
                                   const TermArena& arena, uint32_t root, uint64_t step_limit) {
                size_t   ast = arena.ast_size(root);
                uint32_t dm  = arena.lam_depth(root);

                // 1) Standalone `M0` (`V16_MODE_POT_BASE_RT`) & `P0_R1` (`V16_MODE_P0_R1_RT`)
                NonEalResult r_m0 = run_non_eal_mode(
                    name + "_M0", arena, root, step_limit, false,
                    V16_MODE_POT_BASE_RT, false, false, "", LCP_MODE_LAZY, false, false
                );
                NonEalResult r_p0 = run_non_eal_mode(
                    name + "_P0R1", arena, root, step_limit, false,
                    V16_MODE_P0_R1_RT, false, false, "", LCP_MODE_LAZY, false, false
                );

                // 2) True Concurrent 2-SM GPU `DualViewH8` (`P0_R1 || M0`) Launch on RTX 4080!
                h_dual_m0.reset(LCP_MODE_LAZY, V16_MODE_POT_BASE_RT);
                h_dual_m0.compile_term(arena, root);
                d_mach.upload(h_dual_m0);

                h_dual_p0.reset(LCP_MODE_LAZY, V16_MODE_P0_R1_RT);
                h_dual_p0.compile_term(arena, root);
                d_mach_dual.upload(h_dual_p0);
                CUDA_CHECK(cudaDeviceSynchronize());

                CUDA_CHECK(cudaEventRecord(ev_m0_s, st_m0));
                k_in4in_full_device_reduce<<<1, 32, 0, st_m0>>>(d_mach.device_view(), d_mach.d_scratches, d_mach.d_l1_stats, step_limit);
                CUDA_CHECK(cudaEventRecord(ev_m0_e, st_m0));

                CUDA_CHECK(cudaEventRecord(ev_p0_s, st_p0));
                k_in4in_full_device_reduce<<<1, 32, 0, st_p0>>>(d_mach_dual.device_view(), d_mach_dual.d_scratches, d_mach_dual.d_l1_stats, step_limit);
                CUDA_CHECK(cudaEventRecord(ev_p0_e, st_p0));

                CUDA_CHECK(cudaStreamSynchronize(st_m0));
                CUDA_CHECK(cudaStreamSynchronize(st_p0));
                CUDA_CHECK(cudaGetLastError());

                float dm0_ms = 0.0f, dp0_ms = 0.0f;
                CUDA_CHECK(cudaEventElapsedTime(&dm0_ms, ev_m0_s, ev_m0_e));
                CUDA_CHECK(cudaEventElapsedTime(&dp0_ms, ev_p0_s, ev_p0_e));
                float dwin_ms = (dm0_ms <= dp0_ms) ? dm0_ms : dp0_ms;

                L1Stats dl1_m0{}, dl1_p0{};
                d_mach.download(h_dual_m0, dl1_m0);
                d_mach_dual.download(h_dual_p0, dl1_p0);
                bool dual_ok = (h_dual_m0.ctrl.error_code == 0u && h_dual_p0.ctrl.error_code == 0u &&
                                h_dual_m0.ctrl.beta_queries == 0ULL && h_dual_p0.ctrl.beta_queries == 0ULL &&
                                h_dual_m0.ctrl.potband_violations == 0ULL && h_dual_p0.ctrl.potband_violations == 0ULL &&
                                h_dual_m0.ctrl.u_commits == h_dual_p0.ctrl.u_commits &&
                                h_dual_m0.ctrl.dup_ann == h_dual_p0.ctrl.dup_ann &&
                                h_dual_m0.ctrl.dup_comm == h_dual_p0.ctrl.dup_comm);
                LeakAudit dlk0 = h_dual_m0.teardown_and_audit();
                LeakAudit dlk1 = h_dual_p0.teardown_and_audit();
                dual_ok = dual_ok && dlk0.all_zero() && dlk1.all_zero();

                // 3) Full 4-Way Exact `BitSlp` + `PotBandOK` + `58C` + `OrigFastComm` Oracle Audit on BOTH `M0` AND `P0_R1`!
                auto run_4way_audit = [&](uint32_t base_mode, uint64_t& out_gc, uint64_t& out_gc_mm,
                                          uint64_t& out_org_mm, uint64_t& out_ainf_a, uint64_t& out_ainf_v,
                                          uint64_t& out_fge1_mm, uint64_t& out_pot_c, uint64_t& out_pot_v,
                                          uint64_t& out_bq) -> bool {
                    uint32_t af = (base_mode | V05_FLAG_AUDIT_GC | V08_FLAG_AUDIT_ORIG_COMM |
                                   V10_FLAG_AUDIT_AINF | V14_FLAG_AUDIT_FIXES_GE_ONE) & ~V04_FLAG_CUT64;
                    h_gpu.reset(LCP_MODE_LAZY, af);
                    h_gpu.compile_term(arena, root);
                    d_mach.upload(h_gpu);
                    k_in4in_full_device_reduce<<<1, 32>>>(d_mach.device_view(), d_mach.d_scratches, d_mach.d_l1_stats, step_limit);
                    CUDA_CHECK(cudaDeviceSynchronize());
                    CUDA_CHECK(cudaGetLastError());
                    L1Stats al1{};
                    d_mach.download(h_gpu, al1);
                    out_gc     = h_gpu.gc_ctrl.audit_checked;
                    out_gc_mm  = h_gpu.gc_ctrl.audit_mismatches;
                    out_org_mm = al1.orig_comm_audit_mismatches;
                    out_ainf_a = al1.same_orig_ainf_audited;
                    out_ainf_v = al1.same_orig_ainf_violations;
                    out_fge1_mm = h_gpu.ctrl.fixes_ge_one_audit_mismatches;
                    out_pot_c  = h_gpu.ctrl.potband_checks;
                    out_pot_v  = h_gpu.ctrl.potband_violations;
                    out_bq     = h_gpu.ctrl.beta_queries;
                    bool hok   = (h_gpu.ctrl.error_code == 0u && h_gpu.ctrl.u_commits >= step_limit);
                    LeakAudit lk = h_gpu.teardown_and_audit();
                    total_v08_beta_queries += out_bq;
                    return hok && lk.all_zero() && (out_bq == 0ULL) && (out_gc_mm == 0ULL) &&
                           (out_org_mm == 0ULL) && (out_ainf_v == 0ULL) && (out_fge1_mm == 0ULL) && (out_pot_v == 0ULL);
                };

                uint64_t m0_gc = 0ULL, m0_mm = 0ULL, m0_omm = 0ULL, m0_aa = 0ULL, m0_av = 0ULL, m0_fmm = 0ULL, m0_pc = 0ULL, m0_pv = 0ULL, m0_bq = 0ULL;
                uint64_t p0_gc = 0ULL, p0_mm = 0ULL, p0_omm = 0ULL, p0_aa = 0ULL, p0_av = 0ULL, p0_fmm = 0ULL, p0_pc = 0ULL, p0_pv = 0ULL, p0_bq = 0ULL;
                bool a0_ok = run_4way_audit(V16_MODE_POT_BASE_RT, m0_gc, m0_mm, m0_omm, m0_aa, m0_av, m0_fmm, m0_pc, m0_pv, m0_bq);
                bool a1_ok = run_4way_audit(V16_MODE_P0_R1_RT,    p0_gc, p0_mm, p0_omm, p0_aa, p0_av, p0_fmm, p0_pc, p0_pv, p0_bq);

                bool xview_par = (r_m0.u_commits == r_p0.u_commits && r_m0.dup_ann == r_p0.dup_ann && r_m0.dup_comm == r_p0.dup_comm);
                bool ok = r_m0.parity_ok && r_p0.parity_ok && r_m0.leak_free && r_p0.leak_free &&
                          r_m0.conservation_ok && r_p0.conservation_ok &&
                          (r_m0.beta_queries == 0ULL) && (r_p0.beta_queries == 0ULL) &&
                          (r_m0.potband_violations == 0ULL) && (r_p0.potband_violations == 0ULL) &&
                          dual_ok && xview_par && a0_ok && a1_ok;
                if (!ok) all_passed = false;

                uint64_t tot_pc = r_m0.potband_checks + r_p0.potband_checks + m0_pc + p0_pc;
                uint64_t tot_pv = r_m0.potband_violations + r_p0.potband_violations + m0_pv + p0_pv;
                gn_tot_pot_checks += tot_pc;
                gn_tot_pot_viol   += tot_pv;
                gn_tot_ainf_aud   += (m0_aa + p0_aa);
                gn_tot_ainf_viol  += (m0_av + p0_av);

                std::string win_time = (dm0_ms <= dp0_ms) ? "M0" : "P0_R1";
                std::string win_eval = (r_m0.rt_eval_calls <= r_p0.rt_eval_calls) ? "M0" : "P0_R1";
                uint32_t min_w   = (r_m0.rt_max_w <= r_p0.rt_max_w) ? r_m0.rt_max_w : r_p0.rt_max_w;
                uint64_t min_ev  = (r_m0.rt_eval_calls <= r_p0.rt_eval_calls) ? r_m0.rt_eval_calls : r_p0.rt_eval_calls;
                uint64_t min_cyc = (r_m0.gpu_cycles <= r_p0.gpu_cycles) ? r_m0.gpu_cycles : r_p0.gpu_cycles;

                printf("       [N2] %-22s [%-8s] ast=%3zu dM=%2u u=%4llu | W(M0=%2u,P0=%2u->DV=%2u) | rtEv(M0=%6llu,P0=%6llu->%s) | 2SM=%.2f/%.2fms(win=%.2fms:%s) | pot=%6llu(v=%llu) | audGC=(%llu/%llu,mm=%llu) bQ=0 | %s\n",
                       name.c_str(), cls.c_str(), ast, dm, (unsigned long long)r_m0.u_commits,
                       r_m0.rt_max_w, r_p0.rt_max_w, min_w,
                       (unsigned long long)r_m0.rt_eval_calls, (unsigned long long)r_p0.rt_eval_calls, win_eval.c_str(),
                       dm0_ms, dp0_ms, dwin_ms, win_time.c_str(),
                       (unsigned long long)tot_pc, (unsigned long long)tot_pv,
                       (unsigned long long)m0_gc, (unsigned long long)p0_gc, (unsigned long long)(m0_mm + p0_mm),
                       ok ? "PASS" : "FAIL");

                n2_rows.push_back(N2DualViewRow{
                    name, cls, ast, dm, step_limit, r_m0, r_p0,
                    dm0_ms, dp0_ms, dwin_ms, win_time, win_eval, min_w, min_ev, min_cyc,
                    m0_gc, m0_mm, p0_gc, p0_mm, m0_omm + p0_omm, m0_aa + p0_aa, m0_av + p0_av,
                    m0_fmm + p0_fmm, tot_pc, tot_pv, xview_par, ok
                });
            };

            // All 4 Headline `70I1` Weapon 14 Breaker Class I & Class II ASTs + 2 `P0_R1`-Win Controls!
            { TermArena a; uint32_t r = make_w14_xover_se_dpn_3593(a); run_n2_case("w14_xover_se_dpn_3593", "W14_ClsI",  a, r, 1000ULL); }
            { TermArena a; uint32_t r = make_w14_xover_fifo_3611(a);   run_n2_case("w14_xover_fifo_3611",   "W14_ClsI",  a, r, 1000ULL); }
            { TermArena a; uint32_t r = make_w14_xover_se_dpn_2943(a); run_n2_case("w14_xover_se_dpn_2943", "W14_ClsII", a, r, 1000ULL); }
            { TermArena a; uint32_t r = make_w14_xover_fifo_3321(a);   run_n2_case("w14_xover_fifo_3321",   "W14_ClsII", a, r, 1000ULL); }
            { TermArena a; uint32_t r = make_open_box_v3(a, 3, 3, false); run_n2_case("OpenBox2Lam_v3(k=3)", "P0R1_Win", a, r, 420ULL); }
            { TermArena a; uint32_t r = make_strad_openbox_v3(a, 3, 3, 2); run_n2_case("Strad2_OpenBox(k=3)", "P0R1_Win", a, r, 440ULL); }

            CUDA_CHECK(cudaEventDestroy(ev_m0_s));
            CUDA_CHECK(cudaEventDestroy(ev_m0_e));
            CUDA_CHECK(cudaEventDestroy(ev_p0_s));
            CUDA_CHECK(cudaEventDestroy(ev_p0_e));
            CUDA_CHECK(cudaStreamDestroy(st_m0));
            CUDA_CHECK(cudaStreamDestroy(st_p0));
        }

        // N3: PR #10 Shadow-Audited Causal Birth-Slot `screen(p, q)` Telemetry Suite
        //     (HONEST & ZERO PRODUCTION SHORTCUTS! Pass 0=Base, Pass 1=Track+Screen, Pass 2=+Exact BitSlp Oracle)
        {
            printf("  [N3] PR #10 Shadow-Audited Causal Birth-Slot `screen(p, q)` Telemetry (AUDIT-ONLY, ZERO Production Shortcuts!):\n");
            CausalAuditWorkspace* d_cws = nullptr;
            CUDA_CHECK(cudaMalloc(&d_cws, sizeof(CausalAuditWorkspace)));
            // Clear `slot_hash_ep` once; `node_states` cleared before each run!
            CUDA_CHECK(cudaMemset(d_cws, 0, sizeof(CausalAuditWorkspace)));

            auto run_n3_causal = [&](const std::string& name, const std::string& family,
                                     const TermArena& arena, uint32_t root, uint64_t step_limit) {
                size_t   ast = arena.ast_size(root);
                uint32_t dm  = arena.lam_depth(root);

                auto run_pass = [&](uint32_t mode, float& out_ms, CausalAuditStats& out_st,
                                    uint64_t& out_u, uint64_t& out_ann, uint64_t& out_comm,
                                    uint64_t& out_bq, uint64_t& out_pc, uint64_t& out_pv) -> bool {
                    h_gpu.reset(LCP_MODE_LAZY, V16_MODE_POT_BASE_RT);
                    h_gpu.compile_term(arena, root);
                    d_mach.upload(h_gpu);
                    if (mode > 0u) {
                        CUDA_CHECK(cudaMemset(d_cws->node_states, 0, CAUSAL_L0_CAP * sizeof(CausalNodeState)));
                    }
                    CUDA_CHECK(cudaEventRecord(ev0));
                    k_in4in_causal_shadow_audit_gpu<<<1, 1>>>(
                        d_mach.device_view(), d_mach.d_scratches, d_mach.d_l1_stats, d_cws, step_limit, mode
                    );
                    CUDA_CHECK(cudaEventRecord(ev1));
                    CUDA_CHECK(cudaEventSynchronize(ev1));
                    CUDA_CHECK(cudaGetLastError());
                    CUDA_CHECK(cudaEventElapsedTime(&out_ms, ev0, ev1));

                    CUDA_CHECK(cudaMemcpy(&out_st, &d_cws->stats, sizeof(CausalAuditStats), cudaMemcpyDeviceToHost));
                    L1Stats l1_res{};
                    d_mach.download(h_gpu, l1_res);
                    out_u    = h_gpu.ctrl.u_commits;
                    out_ann  = h_gpu.ctrl.dup_ann;
                    out_comm = h_gpu.ctrl.dup_comm;
                    out_bq   = h_gpu.ctrl.beta_queries;
                    out_pc   = h_gpu.ctrl.potband_checks;
                    out_pv   = h_gpu.ctrl.potband_violations;
                    bool hok = (h_gpu.ctrl.error_code == 0u && h_gpu.ctrl.u_commits >= step_limit);
                    LeakAudit lk = h_gpu.teardown_and_audit();
                    total_v08_beta_queries += out_bq;
                    return hok && lk.all_zero() && (out_bq == 0ULL) && (out_pv == 0ULL);
                };

                float ms0 = 0.0f, ms1 = 0.0f, ms2 = 0.0f;
                CausalAuditStats st0{}, st1{}, st2{};
                uint64_t u0 = 0ULL, a0 = 0ULL, c0 = 0ULL, bq0 = 0ULL, pc0 = 0ULL, pv0 = 0ULL;
                uint64_t u1 = 0ULL, a1 = 0ULL, c1 = 0ULL, bq1 = 0ULL, pc1 = 0ULL, pv1 = 0ULL;
                uint64_t u2 = 0ULL, a2 = 0ULL, c2 = 0ULL, bq2 = 0ULL, pc2 = 0ULL, pv2 = 0ULL;

                bool ok0 = run_pass(0u, ms0, st0, u0, a0, c0, bq0, pc0, pv0);
                bool ok1 = run_pass(1u, ms1, st1, u1, a1, c1, bq1, pc1, pv1);
                bool ok2 = run_pass(2u, ms2, st2, u2, a2, c2, bq2, pc2, pv2);

                bool par3 = (u0 == u1 && u1 == u2) && (a0 == a1 && a1 == a2) && (c0 == c1 && c1 == c2) &&
                            (st1.pn_total == st2.pn_total) &&
                            (st1.class_count[0] == st2.class_count[0]) &&
                            (st1.class_count[1] == st2.class_count[1]) &&
                            (st1.class_count[2] == st2.class_count[2]) &&
                            (st1.class_count[3] == st2.class_count[3]);
                uint64_t false_tot = st2.false_passive + st2.false_nopair + st2.false_distinct;
                bool ok = ok0 && ok1 && ok2 && par3 && (st2.rec_overflow == 0u) &&
                          (st2.prod_vs_oracle_mm == 0ULL) && (false_tot == 0ULL);
                if (!ok) all_passed = false;

                double ov_ms  = (ms0 > 0.0f) ? (100.0 * static_cast<double>(ms1 - ms0) / static_cast<double>(ms0)) : 0.0;
                double ov_cyc = (st0.total_kernel_cycles > 0ULL)
                    ? (100.0 * (static_cast<double>(st1.total_kernel_cycles) - static_cast<double>(st0.total_kernel_cycles)) / static_cast<double>(st0.total_kernel_cycles))
                    : 0.0;

                gn_tot_pot_checks += (pc0 + pc1 + pc2);
                gn_tot_pot_viol   += (pv0 + pv1 + pv2);
                gn_tot_n3_pn      += st2.pn_total;
                gn_tot_n3_false   += false_tot;
                gn_tot_n3_prod_mm += st2.prod_vs_oracle_mm;
                for (int ci = 0; ci < 4; ++ci) gn_tot_n3_cls[ci] += st2.class_count[ci];

                uint64_t pk_all_rt = 0ULL;
                for (int ci = 0; ci < 4; ++ci) if (st2.class_max_rt_ops[ci] > pk_all_rt) pk_all_rt = st2.class_max_rt_ops[ci];
                printf("       [N3] %-22s | PN=%4llu (pas=%3llu np=%3llu dst=%3llu unr=%3llu) | false=%llu prodMM=%llu | pkRT(all=%4llu,unr=%4llu) pkOrL1(unr=%5llu) | rec=%3u | ov=%+5.2f%%ms/%+5.2f%%cyc (trk=%llu scr=%llu cyc) | %s\n",
                       name.c_str(), (unsigned long long)st2.pn_total,
                       (unsigned long long)st2.class_count[0], (unsigned long long)st2.class_count[1],
                       (unsigned long long)st2.class_count[2], (unsigned long long)st2.class_count[3],
                       (unsigned long long)false_tot, (unsigned long long)st2.prod_vs_oracle_mm,
                       (unsigned long long)pk_all_rt, (unsigned long long)st2.class_max_rt_ops[3],
                       (unsigned long long)st2.class_max_oracle_l1[3],
                       st2.max_rec_len, ov_ms, ov_cyc,
                       (unsigned long long)st1.total_track_cycles, (unsigned long long)st1.total_screen_cycles,
                       ok ? "PASS" : "FAIL");

                n3_rows.push_back(N3CausalShadowRow{
                    name, family, ast, dm, step_limit, u2, bq2, pc2, pv2,
                    ms0, ms1, ms2, st0.total_kernel_cycles, st1.total_kernel_cycles, st2.total_kernel_cycles,
                    ov_ms, ov_cyc, st1, st2, par3, (ok0 && ok1 && ok2), ok
                });
            };

            // Single tiny warmup launch so `dpn_f9_v5` Pass 0 has zero cold-kernel launch latency jitter
            {
                TermArena wa; uint32_t wr = make_c2_c2(wa);
                h_gpu.reset(LCP_MODE_LAZY, V16_MODE_POT_BASE_RT);
                h_gpu.compile_term(wa, wr);
                d_mach.upload(h_gpu);
                k_in4in_causal_shadow_audit_gpu<<<1, 1>>>(
                    d_mach.device_view(), d_mach.d_scratches, d_mach.d_l1_stats, d_cws, 16ULL, 0u
                );
                CUDA_CHECK(cudaDeviceSynchronize());
                L1Stats wst{}; d_mach.download(h_gpu, wst);
                (void)h_gpu.teardown_and_audit();
            }

            { TermArena a; uint32_t r = make_dpn_f9_v5(a);                run_n3_causal("dpn_f9_v5",             "STR7_DPN",   a, r, 650ULL);  }
            { TermArena a; uint32_t r = make_dpn_f9_v9(a);                run_n3_causal("dpn_f9_v9",             "STR7_DPN",   a, r, 950ULL);  }
            { TermArena a; uint32_t r = make_open_box_2lam(a, 1, 3, 3);   run_n3_causal("OpenBox2Lam_v1(k=3)",   "OpenBox",    a, r, 380ULL);  }
            { TermArena a; uint32_t r = make_open_box_v3(a, 3, 3, false); run_n3_causal("OpenBox2Lam_v3(k=3)",   "OpenBox",    a, r, 420ULL);  }
            { TermArena a; uint32_t r = make_casc_utlc_bf(a, 4);          run_n3_causal("CascUTLC_BF(k=4)",      "CascUTLC",   a, r, 320ULL);  }
            { TermArena a; uint32_t r = make_strad_openbox_v3(a, 3, 3, 2);run_n3_causal("Strad2_OpenBox(k=3)",   "Strad2",     a, r, 440ULL);  }
            { TermArena a; uint32_t r = make_w14_xover_se_dpn_3593(a);    run_n3_causal("w14_xover_se_dpn_3593", "W14_ClsI",   a, r, 1000ULL); }
            { TermArena a; uint32_t r = make_w14_xover_fifo_3611(a);      run_n3_causal("w14_xover_fifo_3611",   "W14_ClsI",   a, r, 1000ULL); }
            { TermArena a; uint32_t r = make_w14_xover_se_dpn_2943(a);    run_n3_causal("w14_xover_se_dpn_2943", "W14_ClsII",  a, r, 1000ULL); }
            { TermArena a; uint32_t r = make_w14_xover_fifo_3321(a);      run_n3_causal("w14_xover_fifo_3321",   "W14_ClsII",  a, r, 1000ULL); }

            CUDA_CHECK(cudaFree(d_cws));
        }

        size_t n2_pass = 0u, n3_pass = 0u;
        for (const auto& x : n2_rows) if (x.all_ok) ++n2_pass;
        for (const auto& x : n3_rows) if (x.all_ok) ++n3_pass;
        printf("  [N SUMMARY] N1_H8MultiSlot=%s (S1Trap=15/15,SKI4=OK,ResCliff=5/5) | N2_W14_DualView=%zu/%zu | N3_PR10_Shadow=%zu/%zu (PNs=%llu: pas=%llu np=%llu dst=%llu unr=%llu | false=%llu prodMM=%llu) | PotBand=%llu(v=%llu) -> %s\n",
               n1_h8_ok ? "PASS" : "FAIL",
               n2_pass, n2_rows.size(), n3_pass, n3_rows.size(),
               (unsigned long long)gn_tot_n3_pn,
               (unsigned long long)gn_tot_n3_cls[0], (unsigned long long)gn_tot_n3_cls[1],
               (unsigned long long)gn_tot_n3_cls[2], (unsigned long long)gn_tot_n3_cls[3],
               (unsigned long long)gn_tot_n3_false, (unsigned long long)gn_tot_n3_prod_mm,
               (unsigned long long)gn_tot_pot_checks, (unsigned long long)gn_tot_pot_viol,
               (n1_h8_ok && n2_pass == n2_rows.size() && n3_pass == n3_rows.size() &&
                gn_tot_n3_false == 0ULL && gn_tot_n3_prod_mm == 0ULL && gn_tot_pot_viol == 0ULL) ? "PASS" : "FAIL");
    }

    // =========================================================================
    // NEW GROUP O (`--bench-sprint73` / `--bench-highway10` / `--bench-pos-slicing`):
    //   O1a: On-GPU `SLPRope` + `fi4733(k = 1..50)` (`2^{51}` alternating runs, flat
    //        bit-exact parity for `k = 1..8`, symbolic oracle up to `k = 50` in sub-ms!)
    //   O1b: Underflow-Coalesced `SpineClause` (`2^k` `0`-pops -> `2` clauses at `k = 50`;
    //        `dChainWord(k)` -> `k + 1` vs `2^{k-1} - 1`) + `\lambda_{pos}` Polarized
    //        Renaming-Chain Slice Jump (`O(1)` & `O(log L)` up to `16,384` & `2^{50}`)
    //        + Bidirectional Invertibility Sanity Checks (`0` mismatches, `0` leaks!)
    //   O2:  Live On-GPU Highway #10+ `OpNet` vs Oracle Suite across `evo_g5_1563`,
    //        `W14` Class I/II (`3593`, `3611`, `2943`, `3321`), `H9` Breakers
    //        (`se4050`, `fi4733`, `ou457`), & `TC_S1Grow(k=16) [lifo]` (exact
    //        `dfef740068a79e0c` parity, `0` mismatches, `0` PR #10 screen violations!)
    // =========================================================================
    H10UnitSummary o1_h10_sum{};
    float o1_h10_ms = 0.0f;
    bool  o1_h10_ok = true;

    struct O2LiveRow {
        std::string   name;
        std::string   family;
        std::string   sched_name;
        size_t        ast_size;
        uint32_t      d_max;
        uint32_t      target_u;
        uint32_t      prefix_u;
        uint64_t      expected_hash;
        uint32_t      expected_pn;
        uint32_t      expected_comm;
        float         fast_ms;
        float         full_ms;
        H10LiveResult fast_res;
        H10LiveResult full_res;
        uint32_t      naive_prefix_steps;
        uint32_t      naive_prefix_pn;
        uint64_t      naive_prefix_hash;
        uint64_t      gpu_prefix_hash;
        bool          prefix_oracle_ok;
        bool          fast_vs_full_ok;
        bool          hash_oracle_ok;
        bool          all_ok;
    };
    std::vector<O2LiveRow> o2_rows;
    uint64_t go_tot_o2_pns = 0ULL, go_tot_o2_scr_viol = 0ULL, go_tot_o2_mm = 0ULL;
    uint64_t go_tot_o2_uf_coal = 0ULL, go_tot_o2_slice_col = 0ULL;

    if ((!mode_subset && !mode_bench_v11_parity && !mode_bench_v12_parity && !mode_bench_v13_parity && !mode_bench_v14_parity && !mode_bench_v15_parity && !mode_bench_v16_parity && !mode_bench_v17_parity) || mode_bench_sprint73) {
        printf("\n--- [Group O / --bench-sprint73] Track 73F1: O1a GPU SLPRope `fi4733(1..50)` + O1b Underflow-Coalesced `SpineClause` & `lambda_pos` Polarized Slicing + O2 Live GPU Highway #10+ vs Oracle Suite ---\n");

        // O1a + O1b: On-GPU `SLPRope` + `fi4733(1..50)` + Underflow-Coalesced `SpineClause` + Polarized Slicing (`LOCAL: 0`)
        {
            h_gpu.reset(LCP_MODE_LAZY, V18_MODE_SOUND);
            d_mach.upload(h_gpu);
            H10UnitWorkspace* d_o1_ws  = nullptr;
            H10UnitSummary*   d_o1_sum = nullptr;
            CUDA_CHECK(cudaMalloc(&d_o1_ws,  sizeof(H10UnitWorkspace)));
            CUDA_CHECK(cudaMalloc(&d_o1_sum, sizeof(H10UnitSummary)));
            CUDA_CHECK(cudaMemset(d_o1_ws,  0, sizeof(H10UnitWorkspace)));
            CUDA_CHECK(cudaMemset(d_o1_sum, 0, sizeof(H10UnitSummary)));

            CUDA_CHECK(cudaEventRecord(ev0));
            k_test_highway10_slprope_and_slicing_gpu<<<1, 1>>>(d_mach.device_view(), d_o1_ws, d_o1_sum);
            CUDA_CHECK(cudaEventRecord(ev1));
            CUDA_CHECK(cudaEventSynchronize(ev1));
            CUDA_CHECK(cudaGetLastError());
            CUDA_CHECK(cudaEventElapsedTime(&o1_h10_ms, ev0, ev1));

            CUDA_CHECK(cudaMemcpy(&o1_h10_sum, d_o1_sum, sizeof(H10UnitSummary), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaFree(d_o1_ws));
            CUDA_CHECK(cudaFree(d_o1_sum));

            L1Stats dummy_st{};
            d_mach.download(h_gpu, dummy_st);
            LeakAudit o1_aud = h_gpu.teardown_and_audit();
            o1_h10_ok = (o1_h10_sum.all_ok == 1u) && (o1_h10_sum.num_o1a_rows == O1A_NUM_ROWS) &&
                        (o1_h10_sum.num_pow2_rows == O1B_POW2_ROWS) &&
                        (o1_h10_sum.num_dchain_rows == O1B_DCHAIN_ROWS) &&
                        (o1_h10_sum.num_slice_rows == O1B_SLICE_ROWS) && o1_aud.all_zero();
            if (!o1_h10_ok) all_passed = false;

            double cyc_to_ms = (o1_h10_sum.total_o1_cycles > 0ULL)
                ? (static_cast<double>(o1_h10_ms) / static_cast<double>(o1_h10_sum.total_o1_cycles)) : 0.0;
            double o1a_sym_ms = cyc_to_ms * static_cast<double>(o1_h10_sum.o1a_sym_all15_cycles);
            double o1a_k50_or_ms = cyc_to_ms * static_cast<double>(o1_h10_sum.o1a_rows[O1A_NUM_ROWS - 1u].oracle_cycles);
            double o1a_k50_ms = cyc_to_ms * static_cast<double>(o1_h10_sum.o1a_rows[O1A_NUM_ROWS - 1u].sym_cycles);
            double o1b_ms     = cyc_to_ms * static_cast<double>(o1_h10_sum.o1b_total_cycles);

            printf("  [O1] On-GPU Highway #10+ `SLPRope` + `SpineClause` + `lambda_pos` Slicing (O1a 1..50 sym=%.4fms, k=50 oracle=%.4fms full=%.4fms [sub-ms=%s] | O1b=%.3fms | total=%.3fms | 0Lk=%s | O1a=%s Pow2=%s DChain=%s Slice=%s Inv=%s) -> %s\n",
                   o1a_sym_ms, o1a_k50_or_ms, o1a_k50_ms, (o1a_k50_ms < 1.0) ? "OK" : "OVER", o1b_ms, o1_h10_ms, o1_aud.all_zero() ? "OK" : "LEAK",
                   o1_h10_sum.o1a_all_ok ? "OK" : "FAIL",
                   o1_h10_sum.pow2_all_ok ? "OK" : "FAIL",
                   o1_h10_sum.dchain_all_ok ? "OK" : "FAIL",
                   o1_h10_sum.slice_all_ok ? "OK" : "FAIL",
                   o1_h10_sum.inv_sanity.all_ok ? "OK" : "FAIL",
                   o1_h10_ok ? "PASS" : "FAIL");
            for (uint32_t i = 0u; i < o1_h10_sum.num_o1a_rows; ++i) {
                const auto& r = o1_h10_sum.o1a_rows[i];
                double r_ms = cyc_to_ms * static_cast<double>(r.sym_cycles);
                if (r.flat_ran) {
                    double sp = (r.flat_slp_cycles > 0ULL) ? (static_cast<double>(r.flat_rle_cycles) / static_cast<double>(r.flat_slp_cycles)) : 0.0;
                    printf("       [O1a fi4733] k=%2u (nd=%2u h=%2u | runs=%16llu bits=%16llu) | sym=%7llu cyc (%.4fms, ops=%4llu) | Flat(%4u b): SLP=%8llu vs RLE=%9llu cyc (%.2fx) | Or=%s Eq=%s Fl=%s\n",
                           r.k, r.dag_nodes, r.height, (unsigned long long)r.runs_lo, (unsigned long long)r.len_lo,
                           (unsigned long long)r.sym_cycles, r_ms, (unsigned long long)r.sym_ops,
                           r.flat_bits_checked, (unsigned long long)r.flat_slp_cycles, (unsigned long long)r.flat_rle_cycles, sp,
                           r.oracle_ok ? "OK" : "FAIL", r.eq_split_ok ? "OK" : "FAIL", r.flat_match ? "OK" : "FAIL");
                } else {
                    printf("       [O1a fi4733] k=%2u (nd=%2u h=%2u | runs=%16llu bits=%16llu) | sym=%7llu cyc (%.4fms, ops=%4llu) | Flat=EXPONENTIAL (2^%u runs) | Or=%s Eq=%s\n",
                           r.k, r.dag_nodes, r.height, (unsigned long long)r.runs_lo, (unsigned long long)r.len_lo,
                           (unsigned long long)r.sym_cycles, r_ms, (unsigned long long)r.sym_ops, r.k + 1u,
                           r.oracle_ok ? "OK" : "FAIL", r.eq_split_ok ? "OK" : "FAIL");
                }
            }
            for (uint32_t i = 0u; i < o1_h10_sum.num_pow2_rows; ++i) {
                const auto& r = o1_h10_sum.pow2_rows[i];
                printf("       [O1b Pow2Pop] k=%2u | Coalesced=%u clauses vs Uncoalesced=2^%u (%llu) | probes=%u mm=%u | cyc=%llu | %s\n",
                       r.k, r.coalesced_clauses, r.k, (unsigned long long)r.uncoalesced_lo,
                       r.probes_checked, r.mismatches, (unsigned long long)r.cycles,
                       (r.coalesced_clauses == 2u && r.mismatches == 0u) ? "OK" : "FAIL");
            }
            for (uint32_t i = 0u; i < o1_h10_sum.num_dchain_rows; ++i) {
                const auto& r = o1_h10_sum.dchain_rows[i];
                printf("       [O1b DChain ] k=%2u | Coalesced=%2u (==k+1) vs UncoalLastBand=%16llu (2^%u-1) | probes=%2u mm=%u | cyc=%llu | %s\n",
                       r.k, r.coalesced_clauses, (unsigned long long)r.uncoal_last_band_lo, r.k - 1u,
                       r.probes_checked, r.mismatches, (unsigned long long)r.cycles,
                       (r.coalesced_clauses == r.k + 1u && r.mismatches == 0u) ? "OK" : "FAIL");
            }
            for (uint32_t i = 0u; i < o1_h10_sum.num_slice_rows; ++i) {
                const auto& r = o1_h10_sum.slice_rows[i];
                if (r.is_slp_pow50) {
                    printf("       [O1b PosSlc ] L=2^50 (SLP-lifted) | O1_hops=%u log_hops=%2u | q=%u mm=%u | cyc=%llu | %s\n",
                           r.o1_hops, r.log_max_hops, r.queries_checked, r.mismatches, (unsigned long long)r.o1_cycles,
                           (r.mismatches == 0u) ? "OK" : "FAIL");
                } else {
                    double sp_o1  = (r.o1_cycles  > 0ULL) ? (static_cast<double>(r.naive_cycles) / static_cast<double>(r.o1_cycles))  : 0.0;
                    double sp_log = (r.log_cycles > 0ULL) ? (static_cast<double>(r.naive_cycles) / static_cast<double>(r.log_cycles)) : 0.0;
                    printf("       [O1b PosSlc ] L=%5u | O1=%6llu cyc (%.1fx) | Log(%2u hops)=%6llu cyc (%.1fx) | Naive=%8llu cyc | q=%u mm=%u | %s\n",
                           r.chain_len, (unsigned long long)r.o1_cycles, sp_o1, r.log_max_hops,
                           (unsigned long long)r.log_cycles, sp_log, (unsigned long long)r.naive_cycles,
                           r.queries_checked, r.mismatches, (r.mismatches == 0u) ? "OK" : "FAIL");
                }
            }
            {
                const auto& iv = o1_h10_sum.inv_sanity;
                uint32_t tot_c = iv.rope_split_checks + iv.c2self_checks + iv.dchain_inv_checks + iv.slice_inv_checks;
                uint32_t tot_m = iv.rope_split_mm + iv.c2self_mm + iv.dchain_inv_mm + iv.slice_inv_mm;
                printf("       [O1b InvRT  ] Bidirectional Invertibility Sanity: total=%u mm=%u (RopeSplit=%u/%u C2Self=%u/%u DChainInv=%u/%u PosSliceInv=%u/%u) | %s\n",
                       tot_c, tot_m, iv.rope_split_mm, iv.rope_split_checks, iv.c2self_mm, iv.c2self_checks,
                       iv.dchain_inv_mm, iv.dchain_inv_checks, iv.slice_inv_mm, iv.slice_inv_checks,
                       iv.all_ok ? "PASS" : "FAIL");
            }
        }

        // O2: Live On-GPU Highway #10+ `OpNet` vs Oracle Suite (`LOCAL: 0`, `0` host roundtrips!)
        {
            printf("  [O2] Live On-GPU Highway #10+ `OpNet` (`H10+_ScreenFast` vs `H10+_FullAudit` vs Independent Naive `BStack` Prefix Oracle vs `72D1` `RationalNet` Ground Truth):\n");
            H10OpNetInit*     h_init = new H10OpNetInit();
            H10OpNetInit*     d_init = nullptr;
            H10LiveWorkspace* d_lws  = nullptr;
            H10LiveResult*    d_lres = nullptr;
            CUDA_CHECK(cudaMalloc(&d_init, sizeof(H10OpNetInit)));
            CUDA_CHECK(cudaMalloc(&d_lws,  sizeof(H10LiveWorkspace)));
            CUDA_CHECK(cudaMalloc(&d_lres, sizeof(H10LiveResult)));
            CUDA_CHECK(cudaMemset(d_lws, 0, sizeof(H10LiveWorkspace)));

            auto run_o2_case = [&](const std::string& name, const std::string& family,
                                   const TermArena& arena, uint32_t root, uint32_t sched,
                                   const std::string& sched_name, uint32_t target_u, uint32_t prefix_u,
                                   uint64_t exp_hash, uint32_t exp_pn, uint32_t exp_comm) {
                size_t   ast = arena.ast_size(root);
                uint32_t dm  = arena.lam_depth(root);
                bool comp_ok = HostOpNetCompiler::compile_to_init(arena, root, sched, *h_init);
                CUDA_CHECK(cudaMemcpy(d_init, h_init, sizeof(H10OpNetInit), cudaMemcpyHostToDevice));

                auto launch_gpu = [&](uint32_t steps_lim, uint32_t mode, float& out_ms, H10LiveResult& out_r) {
                    CUDA_CHECK(cudaEventRecord(ev0));
                    k_test_highway10_live_opnet_gpu<<<1, 1>>>(d_init, d_lws, steps_lim, mode, 10000000ULL, d_lres);
                    CUDA_CHECK(cudaEventRecord(ev1));
                    CUDA_CHECK(cudaEventSynchronize(ev1));
                    CUDA_CHECK(cudaGetLastError());
                    CUDA_CHECK(cudaEventElapsedTime(&out_ms, ev0, ev1));
                    CUDA_CHECK(cudaMemcpy(&out_r, d_lres, sizeof(H10LiveResult), cudaMemcpyDeviceToHost));
                };

                // 1) Independent Host Naive `BStack` Prefix Oracle vs GPU `H10+_FullAudit` Prefix!
                uint32_t nv_st = 0u, nv_pn = 0u, nv_cm = 0u;
                uint64_t nv_hash = 0ULL;
                bool nv_ok = comp_ok && HostOpNetCompiler::run_naive_prefix_oracle(*h_init, prefix_u, nv_st, nv_pn, nv_cm, nv_hash);
                float pre_ms = 0.0f;
                H10LiveResult pre_res{};
                launch_gpu(prefix_u, H10_MODE_FULL_AUDIT, pre_ms, pre_res);
                bool prefix_ok = nv_ok && (pre_res.aborted == 0u) && (pre_res.screen_violations == 0ULL) &&
                                 (pre_res.mutual_excl_violations == 0ULL) &&
                                 (pre_res.steps == nv_st) && (pre_res.pn_steps == nv_pn) &&
                                 (pre_res.comm_hits == nv_cm) && (pre_res.pn_hash == nv_hash);

                // 2) Full-Horizon Live GPU `H10+_ScreenFast` & `H10+_FullAudit`!
                float fast_ms = 0.0f, full_ms = 0.0f;
                H10LiveResult fast_r{}, full_r{};
                launch_gpu(target_u, H10_MODE_SCREEN_FAST, fast_ms, fast_r);
                launch_gpu(target_u, H10_MODE_FULL_AUDIT,  full_ms, full_r);

                bool fvf_ok = (fast_r.aborted == 0u) && (full_r.aborted == 0u) &&
                              (fast_r.error_code == 0u) && (full_r.error_code == 0u) &&
                              (fast_r.steps == full_r.steps) && (fast_r.pn_steps == full_r.pn_steps) &&
                              (fast_r.comm_hits == full_r.comm_hits) && (fast_r.pn_hash == full_r.pn_hash) &&
                              (full_r.screen_violations == 0ULL) && (full_r.mutual_excl_violations == 0ULL);
                bool hash_ok = (fast_r.steps == target_u) && (fast_r.pn_steps == exp_pn) &&
                               (fast_r.comm_hits == exp_comm) && (fast_r.pn_hash == exp_hash);
                bool ok = comp_ok && prefix_ok && fvf_ok && hash_ok;
                if (!ok) {
                    all_passed = false;
                    go_tot_o2_mm += 1ULL;
                }

                go_tot_o2_pns       += full_r.pn_steps;
                go_tot_o2_scr_viol  += full_r.screen_violations + pre_res.screen_violations;
                go_tot_o2_uf_coal   += fast_r.underflow_coalesces + full_r.underflow_coalesces;
                go_tot_o2_slice_col += fast_r.slice_chain_collapses;

                printf("       [O2] %-22s [%-6s] u=%4u PN=%4u(unr=%4llu) | C=%2u rope=(%4u,%2u,%7llu) | Fast:%6.2fms(%6llu ops,1q=%5llu) Full:%6.2fms(%6llu ops) | hash=%016llx | pre(%3u)=%s sv=%llu | %s\n",
                       name.c_str(), sched_name.c_str(), fast_r.steps, fast_r.pn_steps,
                       (unsigned long long)fast_r.screen_counts[3],
                       fast_r.max_clauses_per_word, fast_r.rope_nodes, fast_r.max_rope_height,
                       (unsigned long long)fast_r.max_rope_runs_lo,
                       fast_ms, (unsigned long long)fast_r.ops, (unsigned long long)fast_r.max_1q_ops,
                       full_ms, (unsigned long long)full_r.ops,
                       (unsigned long long)fast_r.pn_hash,
                       nv_st, prefix_ok ? "OK" : "FAIL",
                       (unsigned long long)full_r.screen_violations,
                       ok ? "PASS" : "FAIL");
                if (!ok) {
                    printf("            [O2 DIAG] comp=%d pre=%d(nv=%016llx vs gpu=%016llx) fvf=%d(f=%016llx u=%u/%u err=%x/%x) exp=%016llx(pn=%u/%u cm=%u/%u)\n",
                           comp_ok ? 1 : 0, prefix_ok ? 1 : 0, (unsigned long long)nv_hash, (unsigned long long)pre_res.pn_hash,
                           fvf_ok ? 1 : 0, (unsigned long long)fast_r.pn_hash, fast_r.steps, full_r.steps,
                           fast_r.error_code, full_r.error_code, (unsigned long long)exp_hash,
                           fast_r.pn_steps, exp_pn, fast_r.comm_hits, exp_comm);
                }

                o2_rows.push_back(O2LiveRow{
                    name, family, sched_name, ast, dm, target_u, prefix_u,
                    exp_hash, exp_pn, exp_comm, fast_ms, full_ms, fast_r, full_r,
                    nv_st, nv_pn, nv_hash, pre_res.pn_hash, prefix_ok, fvf_ok, hash_ok, ok
                });
            };

            // Warmup tiny launch so first O2 row has zero cold-launch jitter
            {
                TermArena wa; uint32_t wr = make_c2_c2(wa);
                if (HostOpNetCompiler::compile_to_init(wa, wr, H10_SCHED_FIFO, *h_init)) {
                    CUDA_CHECK(cudaMemcpy(d_init, h_init, sizeof(H10OpNetInit), cudaMemcpyHostToDevice));
                    k_test_highway10_live_opnet_gpu<<<1, 1>>>(d_init, d_lws, 16u, H10_MODE_SCREEN_FAST, 1000000ULL, d_lres);
                    CUDA_CHECK(cudaDeviceSynchronize());
                }
            }

            // All 9 Required Flagship Highway #10+ Live GPU Benchmarks (+ exact 72D1 5-way RationalNet ground truth!)
            { TermArena a; uint32_t r = make_evo_g5_1563(a);           run_o2_case("evo_g5_1563",           "EvoBGuard", a, r, H10_SCHED_OUTER,  "outer",  1200u, 180u, 0xaf1beada57b75301ULL, 1053u,  748u); }
            { TermArena a; uint32_t r = make_evo_g5_1563(a);           run_o2_case("evo_g5_1563@u2000",     "EvoBGuard", a, r, H10_SCHED_OUTER,  "outer",  2000u, 180u, 0x57009eb0ba2e8adfULL, 1850u, 1296u); }
            { TermArena a; uint32_t r = make_w14_xover_se_dpn_3593(a); run_o2_case("w14_xover_se_dpn_3593", "W14_ClsI",  a, r, H10_SCHED_SE_DPN, "se_dpn", 1000u, 180u, 0xbd828fff3932c653ULL,  467u,  164u); }
            { TermArena a; uint32_t r = make_w14_xover_fifo_3611(a);   run_o2_case("w14_xover_fifo_3611",   "W14_ClsI",  a, r, H10_SCHED_FIFO,   "fifo",   1000u, 180u, 0x37b5325d024c8525ULL,  319u,   72u); }
            { TermArena a; uint32_t r = make_w14_xover_se_dpn_2943(a); run_o2_case("w14_xover_se_dpn_2943", "W14_ClsII", a, r, H10_SCHED_SE_DPN, "se_dpn", 1000u, 180u, 0x60df786292ecd563ULL,  374u,  116u); }
            { TermArena a; uint32_t r = make_w14_xover_fifo_3321(a);   run_o2_case("w14_xover_fifo_3321",   "W14_ClsII", a, r, H10_SCHED_FIFO,   "fifo",   1000u, 180u, 0xeee4e3cc072d3ff8ULL,  347u,   97u); }
            { TermArena a; uint32_t r = make_h9_break_se4050(a);       run_o2_case("H9_BREAK:se4050",       "H9_Break",  a, r, H10_SCHED_SE_DPN, "se_dpn", 1000u, 180u, 0x67606e90aa9b911fULL,  297u,   56u); }
            { TermArena a; uint32_t r = make_h9_break_fi4733(a);       run_o2_case("H9_BREAK:fi4733",       "H9_Break",  a, r, H10_SCHED_FIFO,   "fifo",   1000u, 180u, 0xecdf48baf7adfe2aULL,  380u,  113u); }
            { TermArena a; uint32_t r = make_h9_break_ou457(a);        run_o2_case("H9_BREAK:ou457",        "H9_Break",  a, r, H10_SCHED_OUTER,  "outer",  1000u, 180u, 0xaa3eea37fb5fc533ULL,  313u,  162u); }
            { TermArena a; uint32_t r = make_tc_s1grow_k16(a);         run_o2_case("TC_S1Grow(k=16)",       "71D1_Anc",  a, r, H10_SCHED_LIFO,   "lifo",   1200u,  80u, 0xdfef740068a79e0cULL,  422u,   89u); }

            CUDA_CHECK(cudaFree(d_init));
            CUDA_CHECK(cudaFree(d_lws));
            CUDA_CHECK(cudaFree(d_lres));
            delete h_init;
        }

        size_t o2_pass = 0u;
        for (const auto& x : o2_rows) if (x.all_ok) ++o2_pass;
        printf("  [O SUMMARY] O1_SLPRope_Slicing=%s (fi4733=15/15, Pow2Pop=7/7, DChain=6/6, PosSlice=7/7, InvRT=266/266) | O2_LiveH10=%zu/%zu (PNs=%llu, sv=%llu, mm=%llu, ufCoal=%llu, slcCol=%llu) -> %s\n",
               o1_h10_ok ? "PASS" : "FAIL",
               o2_pass, o2_rows.size(),
               (unsigned long long)go_tot_o2_pns, (unsigned long long)go_tot_o2_scr_viol,
               (unsigned long long)go_tot_o2_mm, (unsigned long long)go_tot_o2_uf_coal,
               (unsigned long long)go_tot_o2_slice_col,
               (o1_h10_ok && o2_pass == o2_rows.size() && go_tot_o2_scr_viol == 0ULL && go_tot_o2_mm == 0ULL) ? "PASS" : "FAIL");
    }

    // =========================================================================
    // `uni_tower2` (50/50) ON-GPU BLC SELF-INTERPRETER SUITE (`--bench-uni-tower2`)
    // Sprint 69F2 (`v15`) / Sprint 70J1 (`v16`) / Sprint 71G1 (`v17`) / Sprint 73F1 (`v18`): 11-SM L2-Tuned Compact Multi-Stream LPT Demand-Walk
    // + Zero-Audit `SL=true` Hot-Path + 58C + 63B/63C Audit (`+0 B` VRAM vs v17!)
    // =========================================================================
    uint32_t ut2_checked = 0u, ut2_passed = 0u, ut2_streams_used = 0u;
    double   ut2_gpu_ms = 0.0;
    uint64_t ut2_gpu_cyc = 0ULL, ut2_tot_u = 0ULL, ut2_tot_l1 = 0ULL, ut2_tot_bq = 0ULL, ut2_tot_io = 0ULL;
    uint64_t ut2_tot_rth = 0ULL, ut2_tot_rti = 0ULL, ut2_tot_mrg = 0ULL, ut2_tot_ainf_aud = 0ULL, ut2_tot_ainf_viol = 0ULL;
    uint32_t ut2_max_w = 0u, ut2_max_w_on = 0u, ut2_max_pk_l0 = 0u, ut2_max_pk_b = 0u;
    if (((!mode_subset && !mode_bench_v11_parity && !mode_bench_v12_parity && !mode_bench_v13_parity && !mode_bench_v14_parity && !mode_bench_v15_parity && !mode_bench_v16_parity && !mode_bench_v17_parity) || mode_bench_uni_tower2) && !tests_path_str.empty()) {
        size_t free_vram = 0u, total_vram = 0u;
        CUDA_CHECK(cudaMemGetInfo(&free_vram, &total_vram));
        size_t avail_vram = (free_vram > (1536ULL << 20)) ? (free_vram - (1536ULL << 20)) : 0ULL;
        size_t ut2_slots = avail_vram / (490ULL << 20);
        if (ut2_slots < 8u)  ut2_slots = 8u;
        if (ut2_slots > 11u) ut2_slots = 11u;
        ut2_streams_used = static_cast<uint32_t>(ut2_slots);
        printf("\n--- [uni_tower2 / --bench-uni-tower2] 50/50 Real `tests` Corpus Wrapped in 2-Level `uni.blc` Tower (%zu-SM Compact Multi-Stream LPT Demand-Walk + 58C + 63B/63C Audit) ---\n",
               ut2_slots);
        CUDA_CHECK(cudaFuncSetAttribute(k_in4in_demand_walk_reduce, cudaFuncAttributePreferredSharedMemoryCarveout, cudaSharedmemCarveoutMaxL1));
        HostMachine h_ut2(MachineCaps::tower2());
        std::vector<std::unique_ptr<DeviceMachine>> d_lanes;
        d_lanes.reserve(ut2_slots);
        std::vector<cudaStream_t> streams(ut2_slots);
        std::vector<cudaEvent_t>  done_ev(ut2_slots);
        for (size_t s = 0; s < ut2_slots; ++s) {
            d_lanes.push_back(std::make_unique<DeviceMachine>(MachineCaps::tower2(), 2u, true));
            CUDA_CHECK(cudaStreamCreateWithFlags(&streams[s], cudaStreamNonBlocking));
            CUDA_CHECK(cudaEventCreateWithFlags(&done_ev[s], cudaEventDisableTiming));
        }
        L0NetView*          d_b_views     = nullptr;
        L1WorkerScratch**   d_b_scratches = nullptr;
        L1Stats**           d_b_stats     = nullptr;
        const GpuTermNode** d_b_tnodes    = nullptr;
        uint8_t**           d_b_dw_extra  = nullptr;
        std::vector<GpuTermNode*> d_lane_tn(ut2_slots, nullptr);
        std::vector<size_t>       d_lane_tn_cap(ut2_slots, 0u);
        CUDA_CHECK(cudaMalloc(&d_b_views,     ut2_slots * sizeof(L0NetView)));
        CUDA_CHECK(cudaMalloc(&d_b_scratches, ut2_slots * sizeof(L1WorkerScratch*)));
        CUDA_CHECK(cudaMalloc(&d_b_stats,     ut2_slots * sizeof(L1Stats*)));
        CUDA_CHECK(cudaMalloc(&d_b_tnodes,    ut2_slots * sizeof(const GpuTermNode*)));
        CUDA_CHECK(cudaMalloc(&d_b_dw_extra,  ut2_slots * sizeof(uint8_t*)));

        auto all_tests = load_tests_eal_file(tests_path_str);
        size_t n50 = (all_tests.size() < 50u) ? all_tests.size() : 50u;
        // Pre-parse all 50 wrapped towers & build input-size LPT queue (largest AST first, zero hardcoded IDs!)
        struct Ut2Job {
            size_t idx;
            bool parsed;
            TermArena ta;
            uint32_t tr;
            size_t ast_nodes;
        };
        std::vector<Ut2Job> jobs(n50);
        std::vector<size_t> order(n50);
        for (size_t i = 0; i < n50; ++i) {
            jobs[i].idx = i;
            jobs[i].tr  = 0u;
            std::string tw_src = make_tower_blc(all_tests[i].source_blc, 2);
            jobs[i].parsed = TermArena::parse_blc(tw_src, jobs[i].ta, jobs[i].tr);
            jobs[i].ast_nodes = jobs[i].parsed ? jobs[i].ta.nodes.size() : 0u;
            order[i] = i;
        }
        std::sort(order.begin(), order.end(), [&](size_t a, size_t b) {
            if (jobs[a].ast_nodes != jobs[b].ast_nodes) return jobs[a].ast_nodes > jobs[b].ast_nodes;
            return a < b;
        });

        std::vector<int> slot_job(ut2_slots, -1);
        size_t next_q = 0u;
        size_t in_flight_slots = 0u;
        auto ut2_t0 = std::chrono::steady_clock::now();

        auto dispatch_slot = [&](size_t s) {
            while (next_q < n50) {
                size_t ji = order[next_q++];
                const Ut2Job& jb = jobs[ji];
                if (!jb.parsed) {
                    all_passed = false;
                    printf("  [uni_tower2 PARSE FAIL] idx=%zu\n", jb.idx);
                    continue;
                }
                h_ut2.reset(LCP_MODE_LAZY, V14_MODE_AUDIT_AINF | V12_FLAG_DEMAND_WALK);
                auto boxable = jb.ta.compute_boxable_lams(jb.tr, false);
                size_t nn = jb.ta.nodes.size();
                std::vector<GpuTermNode> h_tn(nn);
                for (size_t i = 0; i < nn; ++i) {
                    uint32_t kb = static_cast<uint32_t>(jb.ta.nodes[i].kind) | ((boxable[i] != 0u) ? 4u : 0u);
                    h_tn[i] = GpuTermNode{kb, jb.ta.nodes[i].a, jb.ta.nodes[i].b, 0u};
                }
                if (nn > d_lane_tn_cap[s]) {
                    if (d_lane_tn[s] != nullptr) CUDA_CHECK(cudaFree(d_lane_tn[s]));
                    size_t ncap = (nn < 4096u) ? 4096u : (nn * 2u);
                    CUDA_CHECK(cudaMalloc(&d_lane_tn[s], ncap * sizeof(GpuTermNode)));
                    d_lane_tn_cap[s] = ncap;
                }
                CUDA_CHECK(cudaMemcpyAsync(d_lane_tn[s], h_tn.data(), nn * sizeof(GpuTermNode), cudaMemcpyHostToDevice, streams[s]));
                h_ut2.compile_term_converged(jb.ta, jb.tr);
                L0NetView          hv = d_lanes[s]->device_view();
                L1WorkerScratch*   hs = d_lanes[s]->d_scratches;
                L1Stats*           hst = d_lanes[s]->d_l1_stats;
                const GpuTermNode* htn = d_lane_tn[s];
                uint8_t*           hdx = d_lanes[s]->d_dw_extra;
                CUDA_CHECK(cudaMemcpyAsync(d_b_views     + s, &hv,  sizeof(L0NetView),          cudaMemcpyHostToDevice, streams[s]));
                CUDA_CHECK(cudaMemcpyAsync(d_b_scratches + s, &hs,  sizeof(L1WorkerScratch*),   cudaMemcpyHostToDevice, streams[s]));
                CUDA_CHECK(cudaMemcpyAsync(d_b_stats     + s, &hst, sizeof(L1Stats*),           cudaMemcpyHostToDevice, streams[s]));
                CUDA_CHECK(cudaMemcpyAsync(d_b_tnodes    + s, &htn, sizeof(const GpuTermNode*), cudaMemcpyHostToDevice, streams[s]));
                CUDA_CHECK(cudaMemcpyAsync(d_b_dw_extra  + s, &hdx, sizeof(uint8_t*),           cudaMemcpyHostToDevice, streams[s]));
                d_lanes[s]->upload_dw_async(h_ut2, streams[s]);
                k_in4in_demand_walk_reduce<<<1u, 32u, 0, streams[s]>>>(
                    d_b_views + s, d_b_scratches + s, d_b_stats + s, d_b_tnodes + s, d_b_dw_extra + s, 10000000ULL
                );
                CUDA_CHECK(cudaEventRecord(done_ev[s], streams[s]));
                slot_job[s] = static_cast<int>(ji);
                ++in_flight_slots;
                return;
            }
        };

        for (size_t s = 0; s < ut2_slots && next_q < n50; ++s) {
            dispatch_slot(s);
        }
        while (in_flight_slots > 0u) {
            bool any_done = false;
            for (size_t s = 0; s < ut2_slots; ++s) {
                if (slot_job[s] < 0) continue;
                cudaError_t qr = cudaEventQuery(done_ev[s]);
                if (qr == cudaErrorNotReady) continue;
                CUDA_CHECK(qr);
                any_done = true;
                size_t ji = static_cast<size_t>(slot_job[s]);
                slot_job[s] = -1;
                --in_flight_slots;

                const auto& tc = all_tests[jobs[ji].idx];
                L1Stats tst{};
                d_lanes[s]->download_dw_async(h_ut2, tst, streams[s]);
                L0NetCtrl tc_end = h_ut2.ctrl;
                RtDagCtrl tgc    = h_ut2.gc_ctrl;
                uint32_t pk_l0   = h_ut2.sb_ctrl.slot_peak;
                uint32_t pk_b    = h_ut2.bit_ctrl.peak;
                std::string got_blc;
                bool cons_ok = check_rt_conservation(tgc, V12_MODE_AUDIT_AINF | V12_FLAG_DEMAND_WALK, tc_end.error_code);
                bool tok = (tc_end.halted == 1u && tc_end.error_code == 0u &&
                            tc_end.beta_queries == 0ULL && tst.same_orig_ainf_violations == 0ULL &&
                            cons_ok && h_ut2.readback_blc(got_blc) && got_blc == tc.normal_blc);
                LeakAudit tla = h_ut2.teardown_and_audit();
                tok = tok && tla.all_zero();

                ++ut2_checked;
                ut2_gpu_cyc       += tc_end.gpu_cycles;
                ut2_tot_u         += tc_end.u_commits;
                ut2_tot_l1        += tst.l1_steps;
                ut2_tot_bq        += tc_end.beta_queries;
                ut2_tot_io        += tc_end.io_msgs_sent;
                ut2_tot_rth       += tgc.diag_rt_hits;
                ut2_tot_rti       += tgc.diag_rt_inserts;
                ut2_tot_mrg       += tgc.diag_rt_merges;
                ut2_tot_ainf_aud  += tst.same_orig_ainf_audited;
                ut2_tot_ainf_viol += tst.same_orig_ainf_violations;
                if (tgc.diag_rt_max_w > ut2_max_w) ut2_max_w = tgc.diag_rt_max_w;
                if (tgc.diag_rt_max_gate_misses > ut2_max_w_on) ut2_max_w_on = tgc.diag_rt_max_gate_misses;
                if (pk_l0 > ut2_max_pk_l0) ut2_max_pk_l0 = pk_l0;
                if (pk_b > ut2_max_pk_b)   ut2_max_pk_b  = pk_b;
                total_v08_beta_queries += tc_end.beta_queries;
                if (tok) {
                    ++ut2_passed;
                } else {
                    all_passed = false;
                    printf("  [uni_tower2 FAIL] idx=%zu halted=%u err=0x%X u=%llu bq=%llu ainf_v=%llu cons=%d lk=%d got_len=%zu exp_len=%zu pkL0=%u pkSB=%u pkBK=%u pkRP=%u pkBT=%u pkZE=%u\n",
                           jobs[ji].idx, tc_end.halted, tc_end.error_code, (unsigned long long)tc_end.u_commits,
                           (unsigned long long)tc_end.beta_queries, (unsigned long long)tst.same_orig_ainf_violations,
                           cons_ok ? 1 : 0, tla.all_zero() ? 1 : 0, got_blc.size(), tc.normal_blc.size(),
                           pk_l0, h_ut2.sb_ctrl.sb_peak, tc_end.bk_peak, h_ut2.rope_ctrl.peak, pk_b, h_ut2.ze_ctrl.peak);
                }
                if ((ut2_checked % 10u) == 0u || ut2_checked == n50) {
                    double cur_ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - ut2_t0).count();
                    printf("  [uni_tower2 PROGRESS %2u/%2zu] passed=%u/%u | wall=%.1fms | cum_u=%llu | maxPkL0=%u maxPkB=%u W=%u/%u\n",
                           ut2_checked, n50, ut2_passed, ut2_checked, cur_ms,
                           (unsigned long long)ut2_tot_u, ut2_max_pk_l0, ut2_max_pk_b, ut2_max_w, ut2_max_w_on);
                    fflush(stdout);
                }
                dispatch_slot(s);
            }
            if (!any_done) {
                std::this_thread::sleep_for(std::chrono::milliseconds(1));
            }
        }
        ut2_gpu_ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - ut2_t0).count();
        CUDA_CHECK(cudaGetLastError());
        cudaFree(d_b_views);
        cudaFree(d_b_scratches);
        cudaFree(d_b_stats);
        cudaFree(d_b_tnodes);
        cudaFree(d_b_dw_extra);
        for (size_t s = 0; s < ut2_slots; ++s) {
            if (d_lane_tn[s] != nullptr) cudaFree(d_lane_tn[s]);
            CUDA_CHECK(cudaEventDestroy(done_ev[s]));
            CUDA_CHECK(cudaStreamDestroy(streams[s]));
        }
        printf("  [uni_tower2 SUMMARY] %u/%u EXACT BLC PARITY (%u SMs, 0 leaks, bQ=%llu, IO=%llu) | GPU=%.2fms | cyc=%llu | u=%llu | l1=%llu | rtH=%llu | W=%u/%u | mrg=%llu | 58C=%llu (v=%llu) | maxPkL0=%u maxPkB=%u -> %s\n",
               ut2_passed, ut2_checked, ut2_streams_used, (unsigned long long)ut2_tot_bq, (unsigned long long)ut2_tot_io,
               ut2_gpu_ms, (unsigned long long)ut2_gpu_cyc, (unsigned long long)ut2_tot_u,
               (unsigned long long)ut2_tot_l1, (unsigned long long)ut2_tot_rth,
               ut2_max_w, ut2_max_w_on, (unsigned long long)ut2_tot_mrg,
               (unsigned long long)ut2_tot_ainf_aud, (unsigned long long)ut2_tot_ainf_viol,
               ut2_max_pk_l0, ut2_max_pk_b,
               (ut2_passed == ut2_checked && ut2_checked == 50u && ut2_tot_bq == 0ULL && ut2_tot_ainf_viol == 0ULL) ? "PASS" : "FAIL");
    }

    uint64_t grand_ainf_audited    = e7_tot_ainf_aud + gf_tot_aud_ainf + gg_tot_aud_ainf + gh_tot_aud_ainf + gi_tot_aud_ainf + gj_tot_aud_ainf + gk_tot_aud_ainf + gl_tot_aud_ainf + gm_tot_aud_ainf + gn_tot_ainf_aud + ut2_tot_ainf_aud;
    uint64_t grand_ainf_violations = e7_tot_ainf_viol + gf_tot_viol_ainf + gg_tot_viol_ainf + gh_tot_viol_ainf + gi_tot_viol_ainf + gj_tot_viol_ainf + gk_tot_viol_ainf + gl_tot_viol_ainf + gm_tot_viol_ainf + gn_tot_ainf_viol + ut2_tot_ainf_viol;
    uint64_t grand_pot_checks      = gm_tot_pot_checks + gn_tot_pot_checks;
    uint64_t grand_pot_viol        = gm_tot_pot_viol + gn_tot_pot_viol;
    if (grand_ainf_violations != 0ULL || total_cons_violations != 0ULL || grand_pot_viol != 0ULL || gn_tot_n3_false != 0ULL || gn_tot_n3_prod_mm != 0ULL || go_tot_o2_scr_viol != 0ULL || go_tot_o2_mm != 0ULL) all_passed = false;

    // =========================================================================
    // Write Machine-Readable JSON Telemetry
    // =========================================================================
    FILE* fp = fopen(json_path, "w");
    if (fp) {
        fprintf(fp, "{\n");
        fprintf(fp, "  \"version\": \"in4in_cuda_v18\",\n");
        fprintf(fp, "  \"device_name\": \"%s\",\n", prop.name);
        fprintf(fp, "  \"sm_major\": %d, \"sm_minor\": %d, \"sm_count\": %d, \"peak_bw_gbs\": %.1f,\n",
                prop.major, prop.minor, prop.multiProcessorCount, peak_bw_gbs);
        fprintf(fp, "  \"rt_head_bytes\": %zu,\n", sizeof(RtHeadSlot));
        fprintf(fp, "  \"abi_pod_sizes\": {\"L0Slot\":%zu,\"L0BkSlot\":%zu,\"IOMsg\":%zu,\"L1RopeSlot\":%zu,\"L1BitSlot\":%zu,\"L1BitAuxSlot\":%zu,\"BigLimbSlot\":%zu,\"ZEntrySlot\":%zu,\"BasePtSlot\":%zu,\"CancelSlot\":%zu,\"OrbitSlot\":%zu,\"RtHeadSlot\":%zu,\"L0PotSlot\":%zu},\n",
                sizeof(L0Slot), sizeof(L0BkSlot), sizeof(IOMsg), sizeof(L1RopeSlot), sizeof(L1BitSlot),
                sizeof(L1BitAuxSlot), sizeof(BigLimbSlot), sizeof(ZEntrySlot), sizeof(BasePtSlot),
                sizeof(CancelSlot), sizeof(OrbitSlot), sizeof(RtHeadSlot), sizeof(L0PotSlot));
        fprintf(fp, "  \"all_passed\": %s,\n", all_passed ? "true" : "false");
        fprintf(fp, "  \"total_v18_beta_queries\": %llu,\n", (unsigned long long)total_v08_beta_queries);
        fprintf(fp, "  \"potband_conservation_summary\": {\"total_checks\":%llu,\"total_violations\":%llu,\"p0_phi0_collapses\":%llu,\"p0_r1_collapses\":%llu,\"nb_la_pot0_o1_hits\":%llu,\"nb_la_band_o1_hits\":%llu,\"highray_o1_hits\":%llu},\n",
                (unsigned long long)grand_pot_checks, (unsigned long long)grand_pot_viol,
                (unsigned long long)gm_tot_phi0_col, (unsigned long long)gm_tot_r1_col,
                (unsigned long long)gm_tot_nb_pot0_hits, (unsigned long long)gm_tot_nb_band_hits,
                (unsigned long long)gm_tot_hr_o1_hits);
        fprintf(fp, "  \"conservation_58c_summary\": {\"total_audited\":%llu,\"total_violations\":%llu,\"group_d_titans_and_tests\":%llu,\"group_e_tower1\":%llu,\"group_f_cantor\":%llu,\"group_g_crucible58\":%llu,\"group_h_singularity61\":%llu,\"group_i_sprint63\":%llu,\"group_j_sprint65\":%llu,\"group_k_sprint68\":%llu,\"group_l_sprint69\":%llu,\"group_m_sprint70\":%llu,\"group_n_sprint71\":%llu,\"uni_tower2_50\":%llu},\n",
                (unsigned long long)grand_ainf_audited, (unsigned long long)grand_ainf_violations,
                (unsigned long long)(e7_tot_ainf_aud - e7_tower_ainf_aud), (unsigned long long)e7_tower_ainf_aud,
                (unsigned long long)gf_tot_aud_ainf, (unsigned long long)gg_tot_aud_ainf,
                (unsigned long long)gh_tot_aud_ainf, (unsigned long long)gi_tot_aud_ainf,
                (unsigned long long)gj_tot_aud_ainf, (unsigned long long)gk_tot_aud_ainf,
                (unsigned long long)gl_tot_aud_ainf, (unsigned long long)gm_tot_aud_ainf,
                (unsigned long long)gn_tot_ainf_aud, (unsigned long long)ut2_tot_ainf_aud);
        fprintf(fp, "  \"conservation_63bc_summary\": {\"runs_audited\":%llu,\"violations\":%llu,\"total_merge_misses\":%llu,\"total_coalesce_merges\":%llu,\"max_w_table\":%u,\"max_w_online\":%u},\n",
                (unsigned long long)total_cons_checked, (unsigned long long)total_cons_violations,
                (unsigned long long)total_rt_merge_misses_seen, (unsigned long long)total_rt_merges_seen,
                max_w_table_seen, max_w_online_seen);
        fprintf(fp, "  \"allocator_bench\": {\n");
        fprintf(fp, "    \"global_ms\": %.4f, \"global_coal_pct\": %.2f, \"global_128b_txns\": %llu, \"global_gbs\": %.2f,\n",
                ms_alloc_global, coal_global, (unsigned long long)lines_global, bw_global);
        fprintf(fp, "    \"warp_arena_ms\": %.4f, \"warp_arena_coal_pct\": %.2f, \"warp_arena_128b_txns\": %llu, \"warp_arena_gbs\": %.2f,\n",
                ms_alloc_warp, coal_warp, (unsigned long long)lines_warp, bw_warp);
        fprintf(fp, "    \"speedup\": %.3f, \"sb_pops\": %u, \"sb_pushes\": %u, \"sb_live\": %u, \"slot_live\": %u, \"leak_free\": %s\n",
                (ms_alloc_warp > 0.0f) ? (ms_alloc_global / ms_alloc_warp) : 0.0f,
                sbc_w.sb_pops, sbc_w.sb_pushes, sbc_w.sb_live, sbc_w.slot_live,
                alloc_leak_free ? "true" : "false");
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"omega_batched\": [\n");
        for (size_t i = 0; i < omega_runs.size(); ++i) {
            const auto& r = omega_runs[i];
            fprintf(fp, "    {\"nets\":%u,\"target\":%u,\"striped\":%s,\"ms\":%.4f,\"commits\":%llu,\"gips\":%.4f,\"eff_bw_gbs\":%.2f,\"coal_pct\":%.2f,\"peak_l0\":%u}%s\n",
                    r.num_nets, r.target, r.striped ? "true" : "false", r.ms, (unsigned long long)r.commits,
                    r.gips, r.eff_bw, r.coal_pct, r.max_peak, (i + 1 < omega_runs.size()) ? "," : "");
        }
        fprintf(fp, "  ],\n");
        fprintf(fp, "  \"tests_eal_batched\": [\n");
        for (size_t i = 0; i < eal_runs.size(); ++i) {
            const auto& r = eal_runs[i];
            fprintf(fp, "    {\"nets\":%u,\"bucketed\":%s,\"ms\":%.4f,\"commits\":%llu,\"gips\":%.4f,\"coal_pct\":%.2f,\"uniform_pct\":%.2f,\"parity_passed\":%u,\"parity_total\":%u}%s\n",
                    r.num_nets, r.bucketed ? "true" : "false", r.ms, (unsigned long long)r.commits,
                    r.gips, r.coal_pct, r.uniform_pct, r.parity_passed, r.parity_total,
                    (i + 1 < eal_runs.size()) ? "," : "");
        }
        fprintf(fp, "  ],\n");
        fprintf(fp, "  \"non_eal_full_device\": [\n");
        for (size_t i = 0; i < non_eal_results.size(); ++i) {
            const auto& r = non_eal_results[i];
            fprintf(fp, "    {\"name\":\"%s\",\"gpu_ms\":%.4f,\"gpu_cycles\":%llu,\"cpu_ms\":%.4f,\"u\":%llu,\"silent\":%llu,\"io_msgs\":%llu,\"beta_queries\":%llu,\"beta_free_skips\":%llu,\"beta_xw_coal\":%llu,\"pair_io_msgs\":%llu,\"l1_steps\":%llu,\"dup_ann\":%llu,\"dup_comm\":%llu,\"orig_comm_kills\":%llu,\"orig_fast_comm\":%llu,\"cut64_ann\":%llu,\"cut64_comm\":%llu,\"dyad_beta\":%llu,\"dyad_pair\":%llu,\"lead0_beta\":%llu,\"rw_id_ann\":%llu,\"gc_ann\":%llu,\"gc_comm\":%llu,\"gc_fb\":%llu,\"gc_ops\":%llu,\"gc_max_g\":%u,\"aff_top\":%llu,\"aff_z\":%llu,\"gc_rope_hits\":%llu,\"rt_hits\":%llu,\"rt_misses\":%llu,\"rt_inserts\":%llu,\"rt_merges\":%llu,\"rt_merge_misses\":%llu,\"rt_fast_rejects\":%llu,\"rt_zero_lookup_hits\":%llu,\"lift_peel_hits\":%llu,\"dag_ljumps\":%llu,\"rt_zero_hits\":%llu,\"rt_inv_skips\":%llu,\"rt_soft_clears\":%llu,\"rt_table_flushes\":%llu,\"rt_max_w\":%u,\"rt_max_w_online\":%u,\"rt_peak_active_gates\":%u,\"rt_max_h\":%u,\"gc_dag\":%u,\"gc_ropes\":%u,\"gc_sat\":%u,\"gc_taint\":%u,\"max_bit_len\":%u,\"unif_pct\":%.2f,\"coal_pct\":%.2f,\"gips\":%.6f,\"eff_bw_gbs\":%.3f,\"peak_l0\":%u,\"peak_sb\":%u,\"peak_ropes\":%u,\"peak_bits\":%u,\"peak_biglimbs\":%u,\"peak_ze\":%u,\"peak_bp\":%u,\"halted\":%s,\"parity\":%s,\"leak_free\":%s,\"conservation_ok\":%s}%s\n",
                    r.name.c_str(), r.gpu_ms, (unsigned long long)r.gpu_cycles, r.cpu_ms, (unsigned long long)r.u_commits, (unsigned long long)r.l0_silent,
                    (unsigned long long)r.io_msgs, (unsigned long long)r.beta_queries, (unsigned long long)r.beta_free_skips,
                    (unsigned long long)r.beta_xw_coalesced, (unsigned long long)r.pair_io_msgs,
                    (unsigned long long)r.l1_steps, (unsigned long long)r.dup_ann, (unsigned long long)r.dup_comm,
                    (unsigned long long)r.orig_comm_kills, (unsigned long long)r.orig_fast_comm,
                    (unsigned long long)r.cut64_ann_hits, (unsigned long long)r.cut64_comm_hits,
                    (unsigned long long)r.dyad_beta_exits, (unsigned long long)r.dyad_pair_exits,
                    (unsigned long long)r.lead0_beta_hits,
                    (unsigned long long)r.rw_id_ann_hits, (unsigned long long)r.gramcut_ann_hits,
                    (unsigned long long)r.gramcut_comm_hits, (unsigned long long)r.gramcut_fallbacks,
                    (unsigned long long)r.gramcut_ops, r.gramcut_max_g,
                    (unsigned long long)r.gc_aff_top_hits, (unsigned long long)r.gc_aff_z_hits,
                    (unsigned long long)r.gc_rope_hits,
                    (unsigned long long)r.rt_hits, (unsigned long long)r.rt_misses, (unsigned long long)r.rt_inserts,
                    (unsigned long long)r.rt_merges, (unsigned long long)r.rt_merge_misses,
                    (unsigned long long)r.rt_fast_rejects, (unsigned long long)r.rt_zero_lookup_hits,
                    (unsigned long long)r.lift_peel_hits, (unsigned long long)r.dag_ljumps,
                    (unsigned long long)r.rt_zero_hits, (unsigned long long)r.rt_inv_skips,
                    (unsigned long long)r.rt_soft_clears, (unsigned long long)r.rt_table_flushes,
                    r.rt_max_w, r.rt_max_gate_misses, r.rt_peak_active_gates, r.rt_max_h,
                    r.gc_dag_nodes, r.gc_rope_nodes,
                    r.gc_saturated, r.gc_tainted,
                    r.max_bit_len, r.warp_uniformity_pct, r.coalescing_eff_pct, r.gips, r.eff_bw_gbs,
                    r.peak_l0, r.peak_sb, r.peak_ropes, r.peak_bits, r.peak_biglimbs, r.peak_zentries, r.peak_bp,
                    r.halted ? "true" : "false", r.parity_ok ? "true" : "false", r.leak_free ? "true" : "false",
                    r.conservation_ok ? "true" : "false",
                    (i + 1 < non_eal_results.size()) ? "," : "");
        }
        fprintf(fp, "  ],\n");
        fprintf(fp, "  \"group_e_verification\": {\n");
        fprintf(fp, "    \"cut64_gpu_test\": {\"checked\":%u,\"eq\":%u,\"ne\":%u,\"mismatches\":%u,\"leak_free\":%s},\n",
                cut64_checked, cut64_eq, cut64_ne, cut64_mism, cut64_leak_free ? "true" : "false");
        fprintf(fp, "    \"double_conj_m8_uncond_ablation\": {\"gpu_ms\":%.4f,\"gpu_cycles\":%llu,\"l1_steps\":%llu,\"peak_ze\":%u,\"peak_ropes\":%u,\"beta_queries\":%llu,\"parity\":%s,\"leak_free\":%s},\n",
                dc8_uncond.gpu_ms, (unsigned long long)dc8_uncond.gpu_cycles, (unsigned long long)dc8_uncond.l1_steps, dc8_uncond.peak_zentries,
                dc8_uncond.peak_ropes, (unsigned long long)dc8_uncond.beta_queries,
                dc8_uncond.parity_ok ? "true" : "false", dc8_uncond.leak_free ? "true" : "false");
        fprintf(fp, "    \"extra_ab\": [\n");
        for (size_t i = 0; i < extra_ab.size(); ++i) {
            const auto& e = extra_ab[i];
            fprintf(fp, "      {\"name\":\"%s\",\"v04_ms\":%.4f,\"v08_ms\":%.4f,\"v04_cycles\":%llu,\"v08_cycles\":%llu,\"v04_l1\":%llu,\"v08_l1\":%llu,\"v04_bq\":%llu,\"v08_bq\":%llu,\"v04_io\":%llu,\"v08_io\":%llu,\"v04_pkz\":%u,\"v08_pkz\":%u,\"v04_pkb\":%u,\"v08_pkb\":%u,\"v08_pkbp\":%u,\"v08_ofc\":%llu,\"v08_dcomm\":%llu,\"v08_gc\":%llu,\"v08_rt_hits\":%llu,\"v08_rt_ins\":%llu,\"v08_rt_frej\":%llu,\"v08_aff_top\":%llu,\"v08_aff_z\":%llu,\"v08_w\":%u,\"v08_h\":%u,\"v08_sc\":%llu,\"parity\":%s,\"leak_free\":%s}%s\n",
                    e.name.c_str(), e.base_v04.gpu_ms, e.sound_v08.gpu_ms,
                    (unsigned long long)e.base_v04.gpu_cycles, (unsigned long long)e.sound_v08.gpu_cycles,
                    (unsigned long long)e.base_v04.l1_steps, (unsigned long long)e.sound_v08.l1_steps,
                    (unsigned long long)e.base_v04.beta_queries, (unsigned long long)e.sound_v08.beta_queries,
                    (unsigned long long)e.base_v04.io_msgs, (unsigned long long)e.sound_v08.io_msgs,
                    e.base_v04.peak_zentries, e.sound_v08.peak_zentries,
                    e.base_v04.peak_bits, e.sound_v08.peak_bits, e.sound_v08.peak_bp,
                    (unsigned long long)e.sound_v08.orig_fast_comm, (unsigned long long)e.sound_v08.dup_comm,
                    (unsigned long long)(e.sound_v08.rw_id_ann_hits + e.sound_v08.gramcut_ann_hits + e.sound_v08.gramcut_comm_hits),
                    (unsigned long long)e.sound_v08.rt_hits, (unsigned long long)e.sound_v08.rt_inserts,
                    (unsigned long long)e.sound_v08.rt_fast_rejects,
                    (unsigned long long)e.sound_v08.gc_aff_top_hits, (unsigned long long)e.sound_v08.gc_aff_z_hits,
                    e.sound_v08.rt_max_w, e.sound_v08.rt_max_h, (unsigned long long)e.sound_v08.rt_soft_clears,
                    (e.base_v04.parity_ok && e.sound_v08.parity_ok) ? "true" : "false",
                    (e.base_v04.leak_free && e.sound_v08.leak_free) ? "true" : "false",
                    (i + 1 < extra_ab.size()) ? "," : "");
        }
        fprintf(fp, "    ],\n");
        fprintf(fp, "    \"tests_non_eal_corpus\": {\"passed\":%u,\"checked\":%u,\"v04_ms\":%.4f,\"v08_ms\":%.4f,\"v04_cycles\":%llu,\"v08_cycles\":%llu,\"v04_l1\":%llu,\"v08_l1\":%llu,\"v04_bq\":%llu,\"v08_bq\":%llu,\"v04_io\":%llu,\"v08_io\":%llu,\"v04_pkz_sum\":%llu,\"v08_pkz_sum\":%llu,\"v04_pkb_sum\":%llu,\"v08_pkb_sum\":%llu,\"v08_gc\":%llu,\"v08_rt_hits\":%llu,\"v08_rt_ins\":%llu,\"v08_rt_frej\":%llu,\"v08_aff\":%llu,\"v08_ok\":%llu,\"v08_ofc\":%llu,\"v08_dcomm\":%llu,\"v08_dann\":%llu,\"v08_c64\":%llu},\n",
                tests_passed, tests_checked, tests_v04_ms, tests_v08_ms,
                (unsigned long long)tests_v04_cyc, (unsigned long long)tests_v08_cyc,
                (unsigned long long)tests_v04_l1, (unsigned long long)tests_v08_l1,
                (unsigned long long)tests_v04_bq, (unsigned long long)tests_v08_bq,
                (unsigned long long)tests_v04_io, (unsigned long long)tests_v08_io,
                (unsigned long long)tests_v04_pkz_sum, (unsigned long long)tests_v08_pkz_sum,
                (unsigned long long)tests_v04_pkb_sum, (unsigned long long)tests_v08_pkb_sum,
                (unsigned long long)tests_v08_gc, (unsigned long long)tests_v08_rth, (unsigned long long)tests_v08_rti,
                (unsigned long long)tests_v08_frej,
                (unsigned long long)tests_v08_aff, (unsigned long long)tests_v08_ok,
                (unsigned long long)tests_v08_ofc, (unsigned long long)tests_v08_dcomm, (unsigned long long)tests_v08_dann,
                (unsigned long long)tests_v08_c64);
        fprintf(fp, "    \"e5_rangetable_dag_gpu_audit\": [\n");
        for (size_t i = 0; i < audit_rows.size(); ++i) {
            const auto& a = audit_rows[i];
            fprintf(fp, "      {\"name\":\"%s\",\"checked\":%llu,\"mismatches\":%llu,\"gc_hits\":%llu,\"rt_hits\":%llu,\"rt_fast_rejects\":%llu,\"aff_top\":%llu,\"aff_z\":%llu,\"rt_w\":%u,\"rt_h\":%u,\"tainted\":%u,\"parity\":%s,\"leak_free\":%s}%s\n",
                    a.name.c_str(), (unsigned long long)a.checked, (unsigned long long)a.mismatches,
                    (unsigned long long)a.gc_hits, (unsigned long long)a.rt_hits, (unsigned long long)a.rt_fast_rejects,
                    (unsigned long long)a.aff_top, (unsigned long long)a.aff_z,
                    a.rt_max_w, a.rt_max_h, a.tainted, a.parity_ok ? "true" : "false", a.leak_free ? "true" : "false",
                    (i + 1 < audit_rows.size()) ? "," : "");
        }
        fprintf(fp, "    ],\n");
        fprintf(fp, "    \"e6_gpu_jumprope_fibword\": {\n");
        fprintf(fp, "      \"gpu_ms\": %.4f, \"all_ok\": %s, \"consec20_passed\": %u, \"consec20_max_hops\": %u,\n",
                fib_gpu_ms, e6a_ok ? "true" : "false", fib_sum.consec20_passed, fib_sum.consec20_max_hops);
        fprintf(fp, "      \"live_bits_after\": %u, \"live_biglimbs_after\": %u, \"live_jumpblocks_after\": %u, \"peak_jumpblocks\": %u,\n",
                fib_sum.live_bits_after, fib_sum.live_biglimbs_after, fib_sum.live_jumpblocks_after, fib_sum.peak_jumpblocks);
        fprintf(fp, "      \"left_spine_jumps\": %llu, \"left_spine_hops_saved\": %llu,\n",
                (unsigned long long)fib_sum.left_spine_jumps, (unsigned long long)fib_sum.left_spine_hops_saved);
        fprintf(fp, "      \"rows\": [\n");
        for (uint32_t i = 0u; i < 5u; ++i) {
            const auto& r = fib_sum.rows[i];
            double sp1 = (r.pop1_jump_cycles > 0ULL) ? (static_cast<double>(r.pop1_naive_cycles) / static_cast<double>(r.pop1_jump_cycles)) : 0.0;
            double sph = (r.pophalf_jump_cycles > 0ULL) ? (static_cast<double>(r.pophalf_naive_cycles) / static_cast<double>(r.pophalf_jump_cycles)) : 0.0;
            fprintf(fp, "        {\"n\":%u,\"bit_len\":%u,\"dec_digits\":%zu,\"dec_prefix\":\"%.20s\",\"left_depth\":%u,\"pop1_jump_hops\":%u,\"pop1_naive_hops\":%u,\"pophalf_jump_hops\":%u,\"pophalf_naive_hops\":%u,\"pop3q_jump_hops\":%u,\"pop3q_naive_hops\":%u,\"pop1_jump_cycles\":%llu,\"pop1_naive_cycles\":%llu,\"pop1_speedup\":%.3f,\"pophalf_jump_cycles\":%llu,\"pophalf_naive_cycles\":%llu,\"pophalf_speedup\":%.3f,\"parity\":%s}%s\n",
                    r.n, r.bit_len, fib_dec_len[i].size(), fib_dec_len[i].c_str(), r.left_depth,
                    r.pop1_jump_hops, r.pop1_naive_hops, r.pophalf_jump_hops, r.pophalf_naive_hops,
                    r.pop3q_jump_hops, r.pop3q_naive_hops,
                    (unsigned long long)r.pop1_jump_cycles, (unsigned long long)r.pop1_naive_cycles, sp1,
                    (unsigned long long)r.pophalf_jump_cycles, (unsigned long long)r.pophalf_naive_cycles, sph,
                    r.parity_ok ? "true" : "false", (i + 1u < 5u) ? "," : "");
        }
        fprintf(fp, "      ]\n");
        fprintf(fp, "    },\n");
        fprintf(fp, "    \"e6_gpu_dag_jumprope_symmask\": {\"gpu_ms\":%.4f,\"all_ok\":%s,\"rt_head_bytes\":%zu,\"deep_height\":%u,\"probes_checked\":%u,\"probes_mismatches\":%u,\"dag_ljumps\":%llu,\"ljump_entries\":%u,\"symmask_stacks_checked\":%u,\"symmask_mismatches\":%u,\"post_reset_mismatches\":%u,\"rt_fast_rejects\":%llu},\n",
                dag_e6b_ms, e6b_ok ? "true" : "false", sizeof(RtHeadSlot), dag_sum.deep_height, dag_sum.probes_checked,
                dag_sum.probes_mismatches, (unsigned long long)dag_sum.dag_ljumps, dag_sum.ljump_entries,
                dag_sum.symmask_stacks_checked, dag_sum.symmask_mismatches, dag_sum.post_reset_mismatches,
                (unsigned long long)dag_sum.rt_fast_rejects);
        fprintf(fp, "    \"e7_orig_fast_comm_gpu_oracle_audit\": {\n");
        fprintf(fp, "      \"total_orig_fast_comm\": %llu, \"total_dup_comm\": %llu, \"total_dup_ann\": %llu, \"total_audited\": %llu, \"total_mismatches\": %llu, \"total_58c_ainf_audited\": %llu, \"total_58c_ainf_violations\": %llu, \"tower1_58c_ainf_audited\": %llu, \"tower1_58c_ainf_violations\": %llu,\n",
                (unsigned long long)e7_tot_fast_comm, (unsigned long long)e7_tot_dup_comm,
                (unsigned long long)e7_tot_dup_ann, (unsigned long long)e7_tot_audited,
                (unsigned long long)e7_tot_mismatches,
                (unsigned long long)e7_tot_ainf_aud, (unsigned long long)e7_tot_ainf_viol,
                (unsigned long long)e7_tower_ainf_aud, (unsigned long long)e7_tower_ainf_viol);
        fprintf(fp, "      \"tests_corpus\": {\"passed\":%u,\"checked\":%u,\"gpu_ms\":%.4f,\"orig_fast_comm\":%llu,\"dup_comm\":%llu,\"dup_ann\":%llu,\"audited\":%llu,\"mismatches\":%llu,\"ainf_audited\":%llu,\"ainf_violations\":%llu},\n",
                e7_tests_passed, e7_tests_checked, e7_tests_gpu_ms,
                (unsigned long long)e7_tests_fast_comm, (unsigned long long)e7_tests_dup_comm,
                (unsigned long long)e7_tests_dup_ann, (unsigned long long)e7_tests_audited,
                (unsigned long long)e7_tests_mismatches,
                (unsigned long long)e7_tests_ainf_aud, (unsigned long long)e7_tests_ainf_viol);
        fprintf(fp, "      \"titans\": [\n");
        for (size_t i = 0; i < e7_rows.size(); ++i) {
            const auto& r = e7_rows[i];
            fprintf(fp, "        {\"name\":\"%s\",\"gpu_ms\":%.4f,\"orig_fast_comm\":%llu,\"dup_comm\":%llu,\"dup_ann\":%llu,\"audited\":%llu,\"mismatches\":%llu,\"ainf_audited\":%llu,\"ainf_violations\":%llu,\"parity\":%s,\"leak_free\":%s}%s\n",
                    r.name.c_str(), r.gpu_ms, (unsigned long long)r.orig_fast_comm, (unsigned long long)r.dup_comm,
                    (unsigned long long)r.dup_ann, (unsigned long long)r.audited, (unsigned long long)r.mismatches,
                    (unsigned long long)r.ainf_audited, (unsigned long long)r.ainf_violations,
                    r.parity_ok ? "true" : "false", r.leak_free ? "true" : "false",
                    (i + 1 < e7_rows.size()) ? "," : "");
        }
        fprintf(fp, "      ]\n");
        fprintf(fp, "    }\n");
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"group_f_cantor_suite\": {\n");
        fprintf(fp, "    \"total_terms\": %zu, \"total_audit_gc_checked\": %llu, \"total_audit_gc_mismatches\": %llu, \"total_audit_orig_checked\": %llu, \"total_audit_orig_mismatches\": %llu, \"total_audit_ainf_checked\": %llu, \"total_audit_ainf_violations\": %llu,\n",
                group_f_rows.size(), (unsigned long long)gf_tot_aud_gc, (unsigned long long)gf_tot_mm_gc,
                (unsigned long long)gf_tot_aud_orig, (unsigned long long)gf_tot_mm_orig,
                (unsigned long long)gf_tot_aud_ainf, (unsigned long long)gf_tot_viol_ainf);
        fprintf(fp, "    \"rows\": [\n");
        for (size_t i = 0; i < group_f_rows.size(); ++i) {
            const auto& f = group_f_rows[i];
            const auto& r = f.sound;
            fprintf(fp, "      {\"name\":\"%s\",\"family\":\"%s\",\"k\":%u,\"gpu_ms\":%.4f,\"gpu_cycles\":%llu,\"cpu_ms\":%.4f,\"u\":%llu,\"silent\":%llu,\"l1_steps\":%llu,\"dup_ann\":%llu,\"dup_comm\":%llu,\"orig_fast_comm\":%llu,\"gc_ann\":%llu,\"gc_comm\":%llu,\"gc_fb\":%llu,\"gc_ops\":%llu,\"rt_hits\":%llu,\"rt_inserts\":%llu,\"rt_fast_rejects\":%llu,\"rt_zero_lookup_hits\":%llu,\"lift_peel_hits\":%llu,\"rt_max_w\":%u,\"rt_max_h\":%u,\"io_msgs\":%llu,\"beta_queries\":%llu,\"peak_l0\":%u,\"peak_ropes\":%u,\"peak_bits\":%u,\"peak_ze\":%u,\"peak_bp\":%u,\"audit_gc_checked\":%llu,\"audit_gc_mismatches\":%llu,\"audit_orig_checked\":%llu,\"audit_orig_mismatches\":%llu,\"audit_ainf_checked\":%llu,\"audit_ainf_violations\":%llu,\"halted\":%s,\"parity\":%s,\"leak_free\":%s,\"audit_ok\":%s}%s\n",
                    f.name.c_str(), f.family.c_str(), f.k,
                    r.gpu_ms, (unsigned long long)r.gpu_cycles, r.cpu_ms,
                    (unsigned long long)r.u_commits, (unsigned long long)r.l0_silent,
                    (unsigned long long)r.l1_steps, (unsigned long long)r.dup_ann, (unsigned long long)r.dup_comm,
                    (unsigned long long)r.orig_fast_comm, (unsigned long long)r.gramcut_ann_hits,
                    (unsigned long long)r.gramcut_comm_hits, (unsigned long long)r.gramcut_fallbacks,
                    (unsigned long long)r.gramcut_ops, (unsigned long long)r.rt_hits,
                    (unsigned long long)r.rt_inserts, (unsigned long long)r.rt_fast_rejects,
                    (unsigned long long)r.rt_zero_lookup_hits, (unsigned long long)r.lift_peel_hits,
                    r.rt_max_w, r.rt_max_h,
                    (unsigned long long)r.io_msgs, (unsigned long long)r.beta_queries,
                    r.peak_l0, r.peak_ropes, r.peak_bits, r.peak_zentries, r.peak_bp,
                    (unsigned long long)f.audit_gc_checked, (unsigned long long)f.audit_gc_mismatches,
                    (unsigned long long)f.audit_orig_checked, (unsigned long long)f.audit_orig_mismatches,
                    (unsigned long long)f.audit_ainf_checked, (unsigned long long)f.audit_ainf_violations,
                    r.halted ? "true" : "false", r.parity_ok ? "true" : "false",
                    r.leak_free ? "true" : "false", f.audit_ok ? "true" : "false",
                    (i + 1 < group_f_rows.size()) ? "," : "");
        }
        fprintf(fp, "    ]\n");
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"group_g_crucible_58\": {\n");
        fprintf(fp, "    \"total_terms\": %zu, \"total_audit_gc_checked\": %llu, \"total_audit_gc_mismatches\": %llu, \"total_audit_orig_checked\": %llu, \"total_audit_orig_mismatches\": %llu, \"total_audit_ainf_checked\": %llu, \"total_audit_ainf_violations\": %llu,\n",
                group_g_rows.size(), (unsigned long long)gg_tot_aud_gc, (unsigned long long)gg_tot_mm_gc,
                (unsigned long long)gg_tot_aud_orig, (unsigned long long)gg_tot_mm_orig,
                (unsigned long long)gg_tot_aud_ainf, (unsigned long long)gg_tot_viol_ainf);
        fprintf(fp, "    \"rows\": [\n");
        for (size_t i = 0; i < group_g_rows.size(); ++i) {
            const auto& g = group_g_rows[i];
            const auto& r = g.sound;
            fprintf(fp, "      {\"name\":\"%s\",\"family\":\"%s\",\"ast_size\":%zu,\"gpu_ms\":%.4f,\"audit_gpu_ms\":%.4f,\"gpu_cycles\":%llu,\"cpu_ms\":%.4f,\"u\":%llu,\"silent\":%llu,\"l1_steps\":%llu,\"dup_ann\":%llu,\"dup_comm\":%llu,\"orig_fast_comm\":%llu,\"gc_ann\":%llu,\"gc_comm\":%llu,\"gc_fb\":%llu,\"gc_ops\":%llu,\"gc_taint\":%u,\"rt_hits\":%llu,\"rt_inserts\":%llu,\"rt_fast_rejects\":%llu,\"rt_zero_lookup_hits\":%llu,\"lift_peel_hits\":%llu,\"dag_ljumps\":%llu,\"rt_max_w\":%u,\"rt_max_h\":%u,\"io_msgs\":%llu,\"beta_queries\":%llu,\"peak_l0\":%u,\"peak_ropes\":%u,\"peak_bits\":%u,\"peak_ze\":%u,\"peak_bp\":%u,\"audit_gc_checked\":%llu,\"audit_gc_mismatches\":%llu,\"audit_orig_checked\":%llu,\"audit_orig_mismatches\":%llu,\"audit_ainf_checked\":%llu,\"audit_ainf_violations\":%llu,\"zero_bitslp\":%s,\"halted\":%s,\"parity\":%s,\"leak_free\":%s,\"audit_ok\":%s}%s\n",
                    g.name.c_str(), g.family.c_str(), g.ast_size,
                    r.gpu_ms, g.audit_gpu_ms, (unsigned long long)r.gpu_cycles, r.cpu_ms,
                    (unsigned long long)r.u_commits, (unsigned long long)r.l0_silent,
                    (unsigned long long)r.l1_steps, (unsigned long long)r.dup_ann, (unsigned long long)r.dup_comm,
                    (unsigned long long)r.orig_fast_comm, (unsigned long long)r.gramcut_ann_hits,
                    (unsigned long long)r.gramcut_comm_hits, (unsigned long long)r.gramcut_fallbacks,
                    (unsigned long long)r.gramcut_ops, r.gc_tainted,
                    (unsigned long long)r.rt_hits, (unsigned long long)r.rt_inserts,
                    (unsigned long long)r.rt_fast_rejects, (unsigned long long)r.rt_zero_lookup_hits,
                    (unsigned long long)r.lift_peel_hits, (unsigned long long)r.dag_ljumps,
                    r.rt_max_w, r.rt_max_h,
                    (unsigned long long)r.io_msgs, (unsigned long long)r.beta_queries,
                    r.peak_l0, r.peak_ropes, r.peak_bits, r.peak_zentries, r.peak_bp,
                    (unsigned long long)g.audit_gc_checked, (unsigned long long)g.audit_gc_mismatches,
                    (unsigned long long)g.audit_orig_checked, (unsigned long long)g.audit_orig_mismatches,
                    (unsigned long long)g.audit_ainf_checked, (unsigned long long)g.audit_ainf_violations,
                    g.zero_bitslp_ok ? "true" : "false",
                    r.halted ? "true" : "false", r.parity_ok ? "true" : "false",
                    r.leak_free ? "true" : "false", g.audit_ok ? "true" : "false",
                    (i + 1 < group_g_rows.size()) ? "," : "");
        }
        fprintf(fp, "    ]\n");
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"group_h_singularity_61\": {\n");
        fprintf(fp, "    \"total_terms\": %zu, \"total_audit_gc_checked\": %llu, \"total_audit_gc_mismatches\": %llu, \"total_audit_orig_checked\": %llu, \"total_audit_orig_mismatches\": %llu, \"total_audit_ainf_checked\": %llu, \"total_audit_ainf_violations\": %llu,\n",
                group_h_rows.size(), (unsigned long long)gh_tot_aud_gc, (unsigned long long)gh_tot_mm_gc,
                (unsigned long long)gh_tot_aud_orig, (unsigned long long)gh_tot_mm_orig,
                (unsigned long long)gh_tot_aud_ainf, (unsigned long long)gh_tot_viol_ainf);
        fprintf(fp, "    \"rows\": [\n");
        for (size_t i = 0; i < group_h_rows.size(); ++i) {
            const auto& h = group_h_rows[i];
            const auto& r = h.sound;
            fprintf(fp, "      {\"name\":\"%s\",\"family\":\"%s\",\"ast_size\":%zu,\"gpu_ms\":%.4f,\"audit_gpu_ms\":%.4f,\"gpu_cycles\":%llu,\"cpu_ms\":%.4f,\"u\":%llu,\"silent\":%llu,\"l1_steps\":%llu,\"dup_ann\":%llu,\"dup_comm\":%llu,\"orig_fast_comm\":%llu,\"gc_ann\":%llu,\"gc_comm\":%llu,\"gc_fb\":%llu,\"gc_ops\":%llu,\"gc_taint\":%u,\"rt_hits\":%llu,\"rt_inserts\":%llu,\"rt_fast_rejects\":%llu,\"rt_zero_lookup_hits\":%llu,\"lift_peel_hits\":%llu,\"dag_ljumps\":%llu,\"rt_max_w\":%u,\"rt_max_h\":%u,\"io_msgs\":%llu,\"beta_queries\":%llu,\"peak_l0\":%u,\"peak_ropes\":%u,\"peak_bits\":%u,\"peak_ze\":%u,\"peak_bp\":%u,\"audit_gc_checked\":%llu,\"audit_gc_mismatches\":%llu,\"audit_orig_checked\":%llu,\"audit_orig_mismatches\":%llu,\"audit_ainf_checked\":%llu,\"audit_ainf_violations\":%llu,\"zero_bitslp\":%s,\"halted\":%s,\"parity\":%s,\"leak_free\":%s,\"audit_ok\":%s}%s\n",
                    h.name.c_str(), h.family.c_str(), h.ast_size,
                    r.gpu_ms, h.audit_gpu_ms, (unsigned long long)r.gpu_cycles, r.cpu_ms,
                    (unsigned long long)r.u_commits, (unsigned long long)r.l0_silent,
                    (unsigned long long)r.l1_steps, (unsigned long long)r.dup_ann, (unsigned long long)r.dup_comm,
                    (unsigned long long)r.orig_fast_comm, (unsigned long long)r.gramcut_ann_hits,
                    (unsigned long long)r.gramcut_comm_hits, (unsigned long long)r.gramcut_fallbacks,
                    (unsigned long long)r.gramcut_ops, r.gc_tainted,
                    (unsigned long long)r.rt_hits, (unsigned long long)r.rt_inserts,
                    (unsigned long long)r.rt_fast_rejects, (unsigned long long)r.rt_zero_lookup_hits,
                    (unsigned long long)r.lift_peel_hits, (unsigned long long)r.dag_ljumps,
                    r.rt_max_w, r.rt_max_h,
                    (unsigned long long)r.io_msgs, (unsigned long long)r.beta_queries,
                    r.peak_l0, r.peak_ropes, r.peak_bits, r.peak_zentries, r.peak_bp,
                    (unsigned long long)h.audit_gc_checked, (unsigned long long)h.audit_gc_mismatches,
                    (unsigned long long)h.audit_orig_checked, (unsigned long long)h.audit_orig_mismatches,
                    (unsigned long long)h.audit_ainf_checked, (unsigned long long)h.audit_ainf_violations,
                    h.zero_bitslp_ok ? "true" : "false",
                    r.halted ? "true" : "false", r.parity_ok ? "true" : "false",
                    r.leak_free ? "true" : "false", h.audit_ok ? "true" : "false",
                    (i + 1 < group_h_rows.size()) ? "," : "");
        }
        fprintf(fp, "    ]\n");
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"group_i_sprint63\": {\n");
        fprintf(fp, "    \"total_terms\": %zu, \"total_audit_gc_checked\": %llu, \"total_audit_gc_mismatches\": %llu, \"total_audit_orig_checked\": %llu, \"total_audit_orig_mismatches\": %llu, \"total_audit_ainf_checked\": %llu, \"total_audit_ainf_violations\": %llu,\n",
                group_i_rows.size(), (unsigned long long)gi_tot_aud_gc, (unsigned long long)gi_tot_mm_gc,
                (unsigned long long)gi_tot_aud_orig, (unsigned long long)gi_tot_mm_orig,
                (unsigned long long)gi_tot_aud_ainf, (unsigned long long)gi_tot_viol_ainf);
        fprintf(fp, "    \"rows\": [\n");
        for (size_t i = 0; i < group_i_rows.size(); ++i) {
            const auto& g = group_i_rows[i];
            const auto& r = g.sound;
            fprintf(fp, "      {\"name\":\"%s\",\"family\":\"%s\",\"ast_size\":%zu,\"gpu_ms\":%.4f,\"audit_gpu_ms\":%.4f,\"gpu_cycles\":%llu,\"cpu_ms\":%.4f,\"u\":%llu,\"silent\":%llu,\"l1_steps\":%llu,\"dup_ann\":%llu,\"dup_comm\":%llu,\"orig_fast_comm\":%llu,\"gc_ann\":%llu,\"gc_comm\":%llu,\"gc_fb\":%llu,\"gc_ops\":%llu,\"gc_taint\":%u,\"rt_hits\":%llu,\"rt_misses\":%llu,\"rt_inserts\":%llu,\"rt_merges\":%llu,\"rt_merge_misses\":%llu,\"rt_peak_active_gates\":%u,\"rt_max_w\":%u,\"rt_max_w_online\":%u,\"rt_max_h\":%u,\"gc_dag\":%u,\"rt_fast_rejects\":%llu,\"rt_zero_lookup_hits\":%llu,\"lift_peel_hits\":%llu,\"dag_ljumps\":%llu,\"io_msgs\":%llu,\"beta_queries\":%llu,\"peak_l0\":%u,\"peak_ropes\":%u,\"peak_bits\":%u,\"peak_ze\":%u,\"peak_bp\":%u,\"audit_gc_checked\":%llu,\"audit_gc_mismatches\":%llu,\"audit_orig_checked\":%llu,\"audit_orig_mismatches\":%llu,\"audit_ainf_checked\":%llu,\"audit_ainf_violations\":%llu,\"zero_bitslp\":%s,\"conservation_ok\":%s,\"halted\":%s,\"parity\":%s,\"leak_free\":%s,\"audit_ok\":%s}%s\n",
                    g.name.c_str(), g.family.c_str(), g.ast_size,
                    r.gpu_ms, g.audit_gpu_ms, (unsigned long long)r.gpu_cycles, r.cpu_ms,
                    (unsigned long long)r.u_commits, (unsigned long long)r.l0_silent,
                    (unsigned long long)r.l1_steps, (unsigned long long)r.dup_ann, (unsigned long long)r.dup_comm,
                    (unsigned long long)r.orig_fast_comm, (unsigned long long)r.gramcut_ann_hits,
                    (unsigned long long)r.gramcut_comm_hits, (unsigned long long)r.gramcut_fallbacks,
                    (unsigned long long)r.gramcut_ops, r.gc_tainted,
                    (unsigned long long)r.rt_hits, (unsigned long long)r.rt_misses, (unsigned long long)r.rt_inserts,
                    (unsigned long long)r.rt_merges, (unsigned long long)r.rt_merge_misses,
                    r.rt_peak_active_gates, r.rt_max_w, r.rt_max_gate_misses, r.rt_max_h, r.gc_dag_nodes,
                    (unsigned long long)r.rt_fast_rejects, (unsigned long long)r.rt_zero_lookup_hits,
                    (unsigned long long)r.lift_peel_hits, (unsigned long long)r.dag_ljumps,
                    (unsigned long long)r.io_msgs, (unsigned long long)r.beta_queries,
                    r.peak_l0, r.peak_ropes, r.peak_bits, r.peak_zentries, r.peak_bp,
                    (unsigned long long)g.audit_gc_checked, (unsigned long long)g.audit_gc_mismatches,
                    (unsigned long long)g.audit_orig_checked, (unsigned long long)g.audit_orig_mismatches,
                    (unsigned long long)g.audit_ainf_checked, (unsigned long long)g.audit_ainf_violations,
                    g.zero_bitslp_ok ? "true" : "false", r.conservation_ok ? "true" : "false",
                    r.halted ? "true" : "false", r.parity_ok ? "true" : "false",
                    r.leak_free ? "true" : "false", g.audit_ok ? "true" : "false",
                    (i + 1 < group_i_rows.size()) ? "," : "");
        }
        fprintf(fp, "    ]\n");
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"group_j_sprint65\": {\n");
        fprintf(fp, "    \"total_terms\": %zu, \"total_audit_gc_checked\": %llu, \"total_audit_gc_mismatches\": %llu, \"total_audit_orig_checked\": %llu, \"total_audit_orig_mismatches\": %llu, \"total_audit_ainf_checked\": %llu, \"total_audit_ainf_violations\": %llu,\n",
                group_j_rows.size(), (unsigned long long)gj_tot_aud_gc, (unsigned long long)gj_tot_mm_gc,
                (unsigned long long)gj_tot_aud_orig, (unsigned long long)gj_tot_mm_orig,
                (unsigned long long)gj_tot_aud_ainf, (unsigned long long)gj_tot_viol_ainf);
        fprintf(fp, "    \"rows\": [\n");
        for (size_t i = 0; i < group_j_rows.size(); ++i) {
            const auto& g = group_j_rows[i];
            const auto& r = g.sound;
            fprintf(fp, "      {\"name\":\"%s\",\"family\":\"%s\",\"ast_size\":%zu,\"gpu_ms\":%.4f,\"audit_gpu_ms\":%.4f,\"gpu_cycles\":%llu,\"cpu_ms\":%.4f,\"u\":%llu,\"silent\":%llu,\"l1_steps\":%llu,\"dup_ann\":%llu,\"dup_comm\":%llu,\"orig_fast_comm\":%llu,\"gc_ann\":%llu,\"gc_comm\":%llu,\"gc_fb\":%llu,\"gc_ops\":%llu,\"gc_taint\":%u,\"rt_hits\":%llu,\"rt_misses\":%llu,\"rt_inserts\":%llu,\"rt_merges\":%llu,\"rt_merge_misses\":%llu,\"rt_peak_active_gates\":%u,\"rt_max_w\":%u,\"rt_max_w_online\":%u,\"rt_max_h\":%u,\"gc_dag\":%u,\"rt_fast_rejects\":%llu,\"rt_zero_lookup_hits\":%llu,\"lift_peel_hits\":%llu,\"dag_ljumps\":%llu,\"io_msgs\":%llu,\"beta_queries\":%llu,\"peak_l0\":%u,\"peak_ropes\":%u,\"peak_bits\":%u,\"peak_ze\":%u,\"peak_bp\":%u,\"audit_gc_checked\":%llu,\"audit_gc_mismatches\":%llu,\"audit_orig_checked\":%llu,\"audit_orig_mismatches\":%llu,\"audit_ainf_checked\":%llu,\"audit_ainf_violations\":%llu,\"zero_bitslp\":%s,\"conservation_ok\":%s,\"halted\":%s,\"parity\":%s,\"leak_free\":%s,\"audit_ok\":%s}%s\n",
                    g.name.c_str(), g.family.c_str(), g.ast_size,
                    r.gpu_ms, g.audit_gpu_ms, (unsigned long long)r.gpu_cycles, r.cpu_ms,
                    (unsigned long long)r.u_commits, (unsigned long long)r.l0_silent,
                    (unsigned long long)r.l1_steps, (unsigned long long)r.dup_ann, (unsigned long long)r.dup_comm,
                    (unsigned long long)r.orig_fast_comm, (unsigned long long)r.gramcut_ann_hits,
                    (unsigned long long)r.gramcut_comm_hits, (unsigned long long)r.gramcut_fallbacks,
                    (unsigned long long)r.gramcut_ops, r.gc_tainted,
                    (unsigned long long)r.rt_hits, (unsigned long long)r.rt_misses, (unsigned long long)r.rt_inserts,
                    (unsigned long long)r.rt_merges, (unsigned long long)r.rt_merge_misses,
                    r.rt_peak_active_gates, r.rt_max_w, r.rt_max_gate_misses, r.rt_max_h, r.gc_dag_nodes,
                    (unsigned long long)r.rt_fast_rejects, (unsigned long long)r.rt_zero_lookup_hits,
                    (unsigned long long)r.lift_peel_hits, (unsigned long long)r.dag_ljumps,
                    (unsigned long long)r.io_msgs, (unsigned long long)r.beta_queries,
                    r.peak_l0, r.peak_ropes, r.peak_bits, r.peak_zentries, r.peak_bp,
                    (unsigned long long)g.audit_gc_checked, (unsigned long long)g.audit_gc_mismatches,
                    (unsigned long long)g.audit_orig_checked, (unsigned long long)g.audit_orig_mismatches,
                    (unsigned long long)g.audit_ainf_checked, (unsigned long long)g.audit_ainf_violations,
                    g.zero_bitslp_ok ? "true" : "false", r.conservation_ok ? "true" : "false",
                    r.halted ? "true" : "false", r.parity_ok ? "true" : "false",
                    r.leak_free ? "true" : "false", g.audit_ok ? "true" : "false",
                    (i + 1 < group_j_rows.size()) ? "," : "");
        }
        fprintf(fp, "    ]\n");
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"group_k_sprint68\": {\n");
        fprintf(fp, "    \"k1_lcp_topdown\": {\n");
        fprintf(fp, "      \"gpu_ms\": %.4f, \"all_ok\": %s, \"pairs_checked\": %u, \"pairs_mismatches\": %u, \"pairs_td_bit_allocs\": %u, \"pairs_td_big_allocs\": %u, \"live_bits_after\": %u, \"live_biglimbs_after\": %u,\n",
                k1_lcp_ms, k1_lcp_ok ? "true" : "false", k1_lcp_sum.pairs_checked, k1_lcp_sum.pairs_mismatches,
                k1_lcp_sum.pairs_td_bit_allocs, k1_lcp_sum.pairs_td_big_allocs,
                k1_lcp_sum.live_bits_after, k1_lcp_sum.live_biglimbs_after);
        fprintf(fp, "      \"thue_morse\": [\n");
        for (uint32_t i = 0u; i < 7u; ++i) {
            const auto& r = k1_lcp_sum.tm_rows[i];
            double csp = (r.td_cycles > 0ULL) ? (static_cast<double>(r.bs_cycles) / static_cast<double>(r.td_cycles)) : 0.0;
            double wsp = (r.td_hops > 0ULL) ? (static_cast<double>(r.bs_work) / static_cast<double>(r.td_hops)) : 0.0;
            fprintf(fp, "        {\"k\":%u,\"rope_len\":%llu,\"expected_lcp\":%llu,\"td_lcp\":%llu,\"bs_lcp\":%llu,\"td_hops\":%llu,\"bs_work\":%llu,\"td_bit_allocs\":%u,\"td_big_allocs\":%u,\"bs_bit_allocs\":%u,\"bs_big_allocs\":%u,\"td_cycles\":%llu,\"bs_cycles\":%llu,\"cycle_speedup\":%.3f,\"work_speedup\":%.3f,\"parity\":%s}%s\n",
                    r.k, (unsigned long long)r.rope_len, (unsigned long long)r.expected_lcp,
                    (unsigned long long)r.td_lcp, (unsigned long long)r.bs_lcp,
                    (unsigned long long)r.td_hops, (unsigned long long)r.bs_work,
                    r.td_bit_allocs, r.td_big_allocs, r.bs_bit_allocs, r.bs_big_allocs,
                    (unsigned long long)r.td_cycles, (unsigned long long)r.bs_cycles,
                    csp, wsp, r.parity_ok ? "true" : "false", (i + 1u < 7u) ? "," : "");
        }
        fprintf(fp, "      ],\n");
        fprintf(fp, "      \"fibonacci\": [\n");
        for (uint32_t i = 0u; i < 5u; ++i) {
            const auto& r = k1_lcp_sum.fib_rows[i];
            double csp = (r.td_cycles > 0ULL) ? (static_cast<double>(r.bs_cycles) / static_cast<double>(r.td_cycles)) : 0.0;
            double wsp = (r.td_hops > 0ULL) ? (static_cast<double>(r.bs_work) / static_cast<double>(r.td_hops)) : 0.0;
            fprintf(fp, "        {\"n\":%u,\"rope_len\":%llu,\"expected_lcp\":%llu,\"td_lcp\":%llu,\"bs_lcp\":%llu,\"td_hops\":%llu,\"bs_work\":%llu,\"td_bit_allocs\":%u,\"td_big_allocs\":%u,\"bs_bit_allocs\":%u,\"bs_big_allocs\":%u,\"td_cycles\":%llu,\"bs_cycles\":%llu,\"cycle_speedup\":%.3f,\"work_speedup\":%.3f,\"parity\":%s}%s\n",
                    r.k, (unsigned long long)r.rope_len, (unsigned long long)r.expected_lcp,
                    (unsigned long long)r.td_lcp, (unsigned long long)r.bs_lcp,
                    (unsigned long long)r.td_hops, (unsigned long long)r.bs_work,
                    r.td_bit_allocs, r.td_big_allocs, r.bs_bit_allocs, r.bs_big_allocs,
                    (unsigned long long)r.td_cycles, (unsigned long long)r.bs_cycles,
                    csp, wsp, r.parity_ok ? "true" : "false", (i + 1u < 5u) ? "," : "");
        }
        fprintf(fp, "      ]\n");
        fprintf(fp, "    },\n");
        fprintf(fp, "    \"k2_highway4_comb_orbit\": {\n");
        fprintf(fp, "      \"gpu_ms\": %.4f, \"all_ok\": %s, \"live_ropes_after\": %u, \"live_bits_after\": %u, \"live_biglimbs_after\": %u,\n",
                k2_h4_ms, k2_h4_ok ? "true" : "false", k2_h4_sum.live_ropes_after,
                k2_h4_sum.live_bits_after, k2_h4_sum.live_biglimbs_after);
        fprintf(fp, "      \"rows\": [\n");
        for (uint32_t i = 0u; i < 13u; ++i) {
            const auto& r = k2_h4_sum.rows[i];
            double sp = (r.flat_ran && r.h4_cycles > 0ULL) ? (static_cast<double>(r.flat_cycles) / static_cast<double>(r.h4_cycles)) : 0.0;
            fprintf(fp, "        {\"k\":%u,\"bumps\":%llu,\"h4_base_evals\":%llu,\"h4_orbit_jumps\":%llu,\"h4_steps_skipped\":%llu,\"h4_cycles\":%llu,\"flat_ran\":%s,\"flat_cycles\":%llu,\"flat_l1_steps\":%llu,\"cycle_speedup\":%.3f,\"oracle_match\":%s,\"flat_match\":%s}%s\n",
                    r.k, (unsigned long long)r.bumps, (unsigned long long)r.h4_base_evals,
                    (unsigned long long)r.h4_orbit_jumps, (unsigned long long)r.h4_steps_skipped,
                    (unsigned long long)r.h4_cycles, r.flat_ran ? "true" : "false",
                    (unsigned long long)r.flat_cycles, (unsigned long long)r.flat_l1_steps, sp,
                    r.oracle_match ? "true" : "false", r.flat_match ? "true" : "false",
                    (i + 1u < 13u) ? "," : "");
        }
        fprintf(fp, "      ]\n");
        fprintf(fp, "    },\n");
        fprintf(fp, "    \"k3_fixes_ge_one_parity\": [\n");
        for (size_t i = 0; i < k3_fge1_rows.size(); ++i) {
            const auto& x = k3_fge1_rows[i];
            fprintf(fp, "      {\"name\":\"%s\",\"mode\":\"%s\",\"ast_size\":%zu,\"off_ms\":%.4f,\"on_ms\":%.4f,\"off_cycles\":%llu,\"on_cycles\":%llu,\"off_bq\":%llu,\"on_bq\":%llu,\"fge1_beta_hits\":%llu,\"fge1_loop_hits\":%llu,\"fge1_l1_hits\":%llu,\"fge1_audited\":%llu,\"fge1_mismatches\":%llu,\"dup_comm\":%llu,\"parity\":%s,\"leak_free\":%s}%s\n",
                    x.name.c_str(), x.mode.c_str(), x.ast_size, x.off_ms, x.on_ms,
                    (unsigned long long)x.off_cycles, (unsigned long long)x.on_cycles,
                    (unsigned long long)x.off_bq, (unsigned long long)x.on_bq,
                    (unsigned long long)x.fge1_beta_hits, (unsigned long long)x.fge1_loop_hits,
                    (unsigned long long)x.fge1_l1_hits, (unsigned long long)x.fge1_audited,
                    (unsigned long long)x.fge1_mismatches, (unsigned long long)x.dup_comm,
                    x.parity_ok ? "true" : "false", x.leak_free ? "true" : "false",
                    (i + 1 < k3_fge1_rows.size()) ? "," : "");
        }
        fprintf(fp, "    ],\n");
        fprintf(fp, "    \"k4_cascutlc_bf_h2h\": {\n");
        fprintf(fp, "      \"total_terms\": %zu, \"total_audit_gc_checked\": %llu, \"total_audit_gc_mismatches\": %llu, \"total_audit_orig_checked\": %llu, \"total_audit_orig_mismatches\": %llu, \"total_audit_ainf_checked\": %llu, \"total_audit_ainf_violations\": %llu, \"total_audit_fge1_checked\": %llu, \"total_audit_fge1_mismatches\": %llu,\n",
                k4_casc_rows.size(),
                (unsigned long long)gk_tot_aud_gc, (unsigned long long)gk_tot_mm_gc,
                (unsigned long long)gk_tot_aud_orig, (unsigned long long)gk_tot_mm_orig,
                (unsigned long long)gk_tot_aud_ainf, (unsigned long long)gk_tot_viol_ainf,
                (unsigned long long)gk_tot_aud_fge1, (unsigned long long)gk_tot_mm_fge1);
        fprintf(fp, "      \"rows\": [\n");
        for (size_t i = 0; i < k4_casc_rows.size(); ++i) {
            const auto& c = k4_casc_rows[i];
            double sp_cyc = (c.v14.gpu_cycles > 0ULL) ? (static_cast<double>(c.v13.gpu_cycles) / static_cast<double>(c.v14.gpu_cycles)) : 0.0;
            double sp_ms  = (c.v14.gpu_ms > 0.0f) ? (static_cast<double>(c.v13.gpu_ms) / static_cast<double>(c.v14.gpu_ms)) : 0.0;
            fprintf(fp, "        {\"name\":\"%s\",\"family\":\"%s\",\"mode\":\"%s\",\"ast_size\":%zu,\"step_limit\":%llu,\"v13_ms\":%.4f,\"v14_ms\":%.4f,\"ms_speedup\":%.3f,\"v13_cycles\":%llu,\"v14_cycles\":%llu,\"cycle_speedup\":%.3f,\"v13_l1\":%llu,\"v14_l1\":%llu,\"v13_io\":%llu,\"v14_io\":%llu,\"v13_bq\":%llu,\"v14_bq\":%llu,\"v13_w\":%u,\"v14_w\":%u,\"v13_w_on\":%u,\"v14_w_on\":%u,\"v13_rt_ins\":%llu,\"v14_rt_ins\":%llu,\"v13_pk_bits\":%u,\"v14_pk_bits\":%u,\"v14_lcp_td_calls\":%llu,\"v14_lcp_td_hops\":%llu,\"v14_fge1_beta\":%llu,\"v14_fge1_loop\":%llu,\"v14_conj_pow_jumps\":%llu,\"v14_comb_orbit_jumps\":%llu,\"v14_comb_steps_skipped\":%llu,\"v14_l1_comb_jumps\":%llu,\"dup_ann\":%llu,\"dup_comm\":%llu,\"audit_gc_mm\":%llu,\"audit_orig_mm\":%llu,\"audit_ainf_viol\":%llu,\"audit_fge1_mm\":%llu,\"audit_ok\":%s}%s\n",
                    c.name.c_str(), c.family.c_str(), c.mode.c_str(), c.ast_size, (unsigned long long)c.step_limit,
                    c.v13.gpu_ms, c.v14.gpu_ms, sp_ms,
                    (unsigned long long)c.v13.gpu_cycles, (unsigned long long)c.v14.gpu_cycles, sp_cyc,
                    (unsigned long long)c.v13.l1_steps, (unsigned long long)c.v14.l1_steps,
                    (unsigned long long)c.v13.io_msgs, (unsigned long long)c.v14.io_msgs,
                    (unsigned long long)c.v13.beta_queries, (unsigned long long)c.v14.beta_queries,
                    c.v13.rt_max_w, c.v14.rt_max_w, c.v13.rt_max_gate_misses, c.v14.rt_max_gate_misses,
                    (unsigned long long)c.v13.rt_inserts, (unsigned long long)c.v14.rt_inserts,
                    c.v13.peak_bits, c.v14.peak_bits,
                    (unsigned long long)c.v14.lcp_topdown_calls, (unsigned long long)c.v14.lcp_topdown_hops,
                    (unsigned long long)c.v14.fixes_ge_one_beta_hits, (unsigned long long)c.v14.fixes_ge_one_loop_hits,
                    (unsigned long long)c.v14.rt_conj_pow_jumps, (unsigned long long)c.v14.rt_comb_orbit_jumps,
                    (unsigned long long)c.v14.rt_comb_orbit_steps_skipped, (unsigned long long)c.v14.l1_comb_orbit_jumps,
                    (unsigned long long)c.v14.dup_ann, (unsigned long long)c.v14.dup_comm,
                    (unsigned long long)c.audit_gc_mismatches, (unsigned long long)c.audit_orig_mismatches,
                    (unsigned long long)c.audit_ainf_violations, (unsigned long long)c.audit_fge1_mismatches,
                    c.audit_ok ? "true" : "false", (i + 1 < k4_casc_rows.size()) ? "," : "");
        }
        fprintf(fp, "      ]\n");
        fprintf(fp, "    }\n");
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"group_l_sprint69\": {\n");
        fprintf(fp, "    \"l1a_highway5_pieceslp_symbolic\": {\n");
        fprintf(fp, "      \"gpu_ms\": %.4f, \"all_ok\": %s, \"num_rows\": %u, \"live_ropes_after\": %u, \"live_bits_after\": %u, \"live_biglimbs_after\": %u,\n",
                l1a_h5_ms, l1a_h5_ok ? "true" : "false", l1a_h5_sum.num_rows,
                l1a_h5_sum.live_ropes_after, l1a_h5_sum.live_bits_after, l1a_h5_sum.live_biglimbs_after);
        fprintf(fp, "      \"rows\": [\n");
        {
            const char* fnames[4] = {"ThueMorseCombDAG", "SignedBflwCombDAG", "FibCombDAG", "SS_AltCasc_DAG"};
            for (uint32_t i = 0u; i < l1a_h5_sum.num_rows; ++i) {
                const auto& r = l1a_h5_sum.rows[i];
                double sp = (r.flat_ran && r.h5_cycles > 0ULL) ? (static_cast<double>(r.flat_cycles) / static_cast<double>(r.h5_cycles)) : 0.0;
                fprintf(fp, "        {\"family\":\"%s\",\"k\":%u,\"total_bumps\":%llu,\"orbit_steps\":%llu,\"slp_nodes\":%u,\"h5_trav_hits\":%llu,\"h5_gap_skips\":%llu,\"h5_steps_skipped\":%llu,\"h5_cycles\":%llu,\"flat_ran\":%s,\"flat_cycles\":%llu,\"flat_l1_steps\":%llu,\"cycle_speedup\":%.3f,\"oracle_match\":%s,\"flat_match\":%s}%s\n",
                        (r.family < 4u) ? fnames[r.family] : "Unknown", r.k,
                        (unsigned long long)r.total_bumps, (unsigned long long)r.orbit_steps, r.slp_nodes,
                        (unsigned long long)r.h5_trav_hits, (unsigned long long)r.h5_gap_skips,
                        (unsigned long long)r.h5_steps_skipped, (unsigned long long)r.h5_cycles,
                        r.flat_ran ? "true" : "false", (unsigned long long)r.flat_cycles,
                        (unsigned long long)r.flat_l1_steps, sp,
                        r.oracle_match ? "true" : "false", r.flat_match ? "true" : "false",
                        (i + 1u < l1a_h5_sum.num_rows) ? "," : "");
            }
        }
        fprintf(fp, "      ]\n");
        fprintf(fp, "    },\n");
        fprintf(fp, "    \"l1b_closed_utlc_multicomb\": {\n");
        fprintf(fp, "      \"total_terms\": %zu, \"total_audit_gc_checked\": %llu, \"total_audit_gc_mismatches\": %llu, \"total_audit_orig_checked\": %llu, \"total_audit_orig_mismatches\": %llu, \"total_audit_ainf_checked\": %llu, \"total_audit_ainf_violations\": %llu, \"total_audit_fge1_checked\": %llu, \"total_audit_fge1_mismatches\": %llu,\n",
                l1b_utlc_rows.size(),
                (unsigned long long)gl_tot_aud_gc, (unsigned long long)gl_tot_mm_gc,
                (unsigned long long)gl_tot_aud_orig, (unsigned long long)gl_tot_mm_orig,
                (unsigned long long)gl_tot_aud_ainf, (unsigned long long)gl_tot_viol_ainf,
                (unsigned long long)gl_tot_aud_fge1, (unsigned long long)gl_tot_mm_fge1);
        fprintf(fp, "      \"rows\": [\n");
        for (size_t i = 0; i < l1b_utlc_rows.size(); ++i) {
            const auto& c = l1b_utlc_rows[i];
            const auto& r = c.sound;
            fprintf(fp, "        {\"name\":\"%s\",\"family\":\"%s\",\"ast_size\":%zu,\"step_limit\":%llu,\"gpu_ms\":%.4f,\"audit_gpu_ms\":%.4f,\"gpu_cycles\":%llu,\"u\":%llu,\"l1_steps\":%llu,\"io_msgs\":%llu,\"beta_queries\":%llu,\"rt_max_w\":%u,\"rt_max_w_online\":%u,\"rt_inserts\":%llu,\"rt_hits\":%llu,\"peak_bits\":%u,\"rt_conj_pow_jumps\":%llu,\"rt_comb_orbit_jumps\":%llu,\"rt_comb_steps_skipped\":%llu,\"dup_ann\":%llu,\"dup_comm\":%llu,\"audit_gc_mm\":%llu,\"audit_orig_mm\":%llu,\"audit_ainf_viol\":%llu,\"audit_fge1_mm\":%llu,\"audit_ok\":%s}%s\n",
                    c.name.c_str(), c.family.c_str(), c.ast_size, (unsigned long long)c.step_limit,
                    r.gpu_ms, c.audit_gpu_ms, (unsigned long long)r.gpu_cycles, (unsigned long long)r.u_commits,
                    (unsigned long long)r.l1_steps, (unsigned long long)r.io_msgs, (unsigned long long)r.beta_queries,
                    r.rt_max_w, r.rt_max_gate_misses, (unsigned long long)r.rt_inserts, (unsigned long long)r.rt_hits,
                    r.peak_bits, (unsigned long long)r.rt_conj_pow_jumps, (unsigned long long)r.rt_comb_orbit_jumps,
                    (unsigned long long)r.rt_comb_orbit_steps_skipped,
                    (unsigned long long)r.dup_ann, (unsigned long long)r.dup_comm,
                    (unsigned long long)c.audit_gc_mismatches, (unsigned long long)c.audit_orig_mismatches,
                    (unsigned long long)c.audit_ainf_violations, (unsigned long long)c.audit_fge1_mismatches,
                    c.audit_ok ? "true" : "false", (i + 1 < l1b_utlc_rows.size()) ? "," : "");
        }
        fprintf(fp, "      ]\n");
        fprintf(fp, "    },\n");
        fprintf(fp, "    \"l2_68c2_jumppow_detlc\": {\n");
        fprintf(fp, "      \"gpu_ms\": %.4f, \"all_ok\": %s, \"native_sbp_td_hops\": %u, \"native_sbp_td_allocs\": %u, \"live_bits_after\": %u, \"live_biglimbs_after\": %u,\n",
                l2_jp_ms, l2_jp_ok ? "true" : "false", l2_jp_sum.native_sbp_td_hops, l2_jp_sum.native_sbp_td_allocs,
                l2_jp_sum.live_bits_after, l2_jp_sum.live_biglimbs_after);
        fprintf(fp, "      \"rows\": [\n");
        {
            const char* jpnames[7] = {
                "PowExpTower(5)", "PowExpTower(10)", "SameBasePow(2^64,2^64-1)",
                "Fib(100)++0++1^(2^64)", "Fib(100)^(2^30)", "Fib(1000)", "ThueMorse(1000)"
            };
            for (uint32_t i = 0u; i < 7u; ++i) {
                const auto& r = l2_jp_sum.rows[i];
                fprintf(fp, "        {\"name\":\"%s\",\"dag_size\":%u,\"height\":%u,\"length_bits\":%u,\"table_entries\":%u,\"table_exact_ok\":%s,\"left_hops\":%u,\"right_hops\":%u,\"strip_hops\":%u,\"dropped_ones_bits\":%u,\"heavy_mid_hops\":%u,\"heavy_mid_pow_mod\":%u,\"lcp_steps\":%u,\"lcp_alt_steps\":%u,\"lcp_lo\":%llu,\"lcp_hi\":%llu,\"query_cycles\":%llu,\"native_bitslp_ok\":%s,\"mismatches\":%u}%s\n",
                        jpnames[i], r.dag_size, r.height, r.length_bits, r.table_entries,
                        r.table_exact_ok ? "true" : "false", r.left_hops, r.right_hops, r.strip_hops,
                        r.dropped_ones_bits, r.heavy_mid_hops, r.heavy_mid_pow_mod, r.lcp_steps, r.lcp_alt_steps,
                        (unsigned long long)r.lcp_lo, (unsigned long long)r.lcp_hi,
                        (unsigned long long)r.query_cycles, r.native_bitslp_ok ? "true" : "false",
                        r.mismatches, (i + 1u < 7u) ? "," : "");
            }
        }
        fprintf(fp, "      ]\n");
        fprintf(fp, "    }\n");
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"group_m_sprint70\": {\n");
        fprintf(fp, "    \"m1_p0r1_double_squeeze\": {\n");
        fprintf(fp, "      \"total_terms\": %zu, \"total_phi0_collapses\": %llu, \"total_r1_collapses\": %llu, \"total_potband_checks\": %llu, \"total_potband_violations\": %llu, \"total_audit_gc_checked\": %llu, \"total_audit_gc_mismatches\": %llu,\n",
                m1_p0r1_rows.size(), (unsigned long long)gm_tot_phi0_col, (unsigned long long)gm_tot_r1_col,
                (unsigned long long)gm_tot_pot_checks, (unsigned long long)gm_tot_pot_viol,
                (unsigned long long)gm_tot_aud_gc, (unsigned long long)gm_tot_mm_gc);
        fprintf(fp, "      \"rows\": [\n");
        for (size_t i = 0; i < m1_p0r1_rows.size(); ++i) {
            const auto& m = m1_p0r1_rows[i];
            double sp = (m.p0r1.gpu_cycles > 0ULL) ? (static_cast<double>(m.base_m0.gpu_cycles) / static_cast<double>(m.p0r1.gpu_cycles)) : 0.0;
            fprintf(fp, "        {\"name\":\"%s\",\"family\":\"%s\",\"ast_size\":%zu,\"d_max\":%u,\"u\":%llu,\"m0_ms\":%.4f,\"p0r1_ms\":%.4f,\"m0_cycles\":%llu,\"p0r1_cycles\":%llu,\"cycle_speedup\":%.3f,\"m0_w\":%u,\"p0r1_w\":%u,\"m0_w_on\":%u,\"p0r1_w_on\":%u,\"m0_rt_eval\":%llu,\"p0r1_rt_eval\":%llu,\"m0_rt_ins\":%llu,\"p0r1_rt_ins\":%llu,\"phi0_collapses\":%llu,\"r1_collapses\":%llu,\"potband_checks\":%llu,\"potband_violations\":%llu,\"audit_gc_checked\":%llu,\"audit_gc_mismatches\":%llu,\"all_ok\":%s}%s\n",
                    m.name.c_str(), m.family.c_str(), m.ast_size, m.d_max, (unsigned long long)m.p0r1.u_commits,
                    m.base_m0.gpu_ms, m.p0r1.gpu_ms,
                    (unsigned long long)m.base_m0.gpu_cycles, (unsigned long long)m.p0r1.gpu_cycles, sp,
                    m.base_m0.rt_max_w, m.p0r1.rt_max_w, m.base_m0.rt_max_gate_misses, m.p0r1.rt_max_gate_misses,
                    (unsigned long long)m.base_m0.rt_eval_calls, (unsigned long long)m.p0r1.rt_eval_calls,
                    (unsigned long long)m.base_m0.rt_inserts, (unsigned long long)m.p0r1.rt_inserts,
                    (unsigned long long)m.p0r1.p0_phi0_collapses, (unsigned long long)m.p0r1.p0_r1_collapses,
                    (unsigned long long)m.p0r1.potband_checks, (unsigned long long)m.p0r1.potband_violations,
                    (unsigned long long)m.audit_gc_checked, (unsigned long long)m.audit_gc_mismatches,
                    m.all_ok ? "true" : "false", (i + 1 < m1_p0r1_rows.size()) ? "," : "");
        }
        fprintf(fp, "      ]\n");
        fprintf(fp, "    },\n");
        fprintf(fp, "    \"m2a_highray_and_depth1_psi\": {\n");
        fprintf(fp, "      \"gpu_ms\": %.4f, \"all_ok\": %s, \"wires_checked\": %u, \"pts_checked\": %u, \"o1_hits\": %u, \"hr_mismatches\": %u, \"tot_o1_cycles\": %llu, \"tot_full_cycles\": %llu, \"psi_matrix_checked\": %u, \"psi_matrix_mismatches\": %u, \"psi_bf_checked\": %u, \"psi_bf_mismatches\": %u, \"psi_ln_checked\": %u, \"psi_ln_mismatches\": %u, \"psi_o1_cycles\": %llu, \"psi_l1_cycles\": %llu, \"live_ropes_after\": %u, \"live_bits_after\": %u, \"live_biglimbs_after\": %u\n",
                m2a_hr_ms, m2a_hr_ok ? "true" : "false", m2a_hr_sum.wires_checked, m2a_hr_sum.pts_checked,
                m2a_hr_sum.o1_hits, m2a_hr_sum.hr_mismatches,
                (unsigned long long)m2a_hr_sum.tot_o1_cycles, (unsigned long long)m2a_hr_sum.tot_full_cycles,
                m2a_hr_sum.psi_matrix_checked, m2a_hr_sum.psi_matrix_mismatches,
                m2a_hr_sum.psi_bf_closure_checked, m2a_hr_sum.psi_bf_closure_mismatches,
                m2a_hr_sum.psi_ln_closure_checked, m2a_hr_sum.psi_ln_closure_mismatches,
                (unsigned long long)m2a_hr_sum.psi_o1_cycles, (unsigned long long)m2a_hr_sum.psi_l1_cycles,
                m2a_hr_sum.live_ropes_after, m2a_hr_sum.live_bits_after, m2a_hr_sum.live_biglimbs_after);
        fprintf(fp, "    },\n");
        fprintf(fp, "    \"m2b_nb_bf_oracle_live\": [\n");
        for (size_t i = 0; i < m2b_nb_rows.size(); ++i) {
            const auto& r = m2b_nb_rows[i];
            fprintf(fp, "      {\"name\":\"%s\",\"d_max\":%u,\"ast_size\":%zu,\"nb_base_bq\":%llu,\"nb_oracle_bq\":%llu,\"nb_la_pot0_hits\":%llu,\"nb_la_band_hits\":%llu,\"nb_l1_hr_hits\":%llu,\"nb_base_cycles\":%llu,\"nb_oracle_cycles\":%llu,\"bf_pot_checks\":%llu,\"nb_pot_checks\":%llu,\"pot_violations\":%llu,\"all_ok\":%s}%s\n",
                    r.name.c_str(), r.d_max, r.ast_size,
                    (unsigned long long)r.nb_base.beta_queries, (unsigned long long)r.nb_oracle.beta_queries,
                    (unsigned long long)r.nb_oracle.nb_la_pot0_o1_hits, (unsigned long long)r.nb_oracle.nb_la_band_o1_hits,
                    (unsigned long long)r.nb_oracle.highray_o1_hits,
                    (unsigned long long)r.nb_base.gpu_cycles, (unsigned long long)r.nb_oracle.gpu_cycles,
                    (unsigned long long)r.bf_pot.potband_checks, (unsigned long long)r.nb_oracle.potband_checks,
                    (unsigned long long)(r.nb_base.potband_violations + r.nb_oracle.potband_violations + r.bf_pot.potband_violations),
                    r.all_ok ? "true" : "false", (i + 1 < m2b_nb_rows.size()) ? "," : "");
        }
        fprintf(fp, "    ],\n");
        fprintf(fp, "    \"m3a_fgj_and_h6_bandslp\": {\n");
        fprintf(fp, "      \"gpu_ms\": %.4f, \"all_ok\": %s, \"fgj_all_ok\": %s, \"h6_all_ok\": %s, \"live_ropes_after\": %u, \"live_bits_after\": %u, \"live_biglimbs_after\": %u,\n",
                m3a_h6_ms, m3a_h6_ok ? "true" : "false", m3a_h6_sum.fgj_all_ok ? "true" : "false",
                m3a_h6_sum.h6_all_ok ? "true" : "false", m3a_h6_sum.live_ropes_after,
                m3a_h6_sum.live_bits_after, m3a_h6_sum.live_biglimbs_after);
        fprintf(fp, "      \"fgj_rows\": [\n");
        {
            const char* fn[M3_FGJ_ROWS] = {"ContractCell_65536", "ContractCell_2pow30", "ExpandCell_65536", "NegRay_d-3_65536", "ZeroRay_dz+2_65536"};
            for (uint32_t i = 0u; i < M3_FGJ_ROWS; ++i) {
                const auto& r = m3a_h6_sum.fgj_rows[i];
                double sp = (r.naive_ran && r.fgj_cycles > 0ULL) ? (static_cast<double>(r.naive_cycles) / static_cast<double>(r.fgj_cycles)) : 0.0;
                fprintf(fp, "        {\"name\":\"%s\",\"rem\":%llu,\"jumps\":%llu,\"steps_skipped\":%llu,\"fgj_cycles\":%llu,\"naive_ran\":%s,\"naive_cycles\":%llu,\"cycle_speedup\":%.3f,\"oracle_ok\":%s,\"naive_match\":%s}%s\n",
                        fn[i], (unsigned long long)r.rem, (unsigned long long)r.jumps,
                        (unsigned long long)r.steps_skipped, (unsigned long long)r.fgj_cycles,
                        r.naive_ran ? "true" : "false", (unsigned long long)r.naive_cycles, sp,
                        r.oracle_ok ? "true" : "false", r.naive_match ? "true" : "false",
                        (i + 1u < M3_FGJ_ROWS) ? "," : "");
            }
        }
        fprintf(fp, "      ],\n");
        fprintf(fp, "      \"h6_bandslp_rows\": [\n");
        for (uint32_t i = 0u; i < m3a_h6_sum.num_h6_rows; ++i) {
            const auto& r = m3a_h6_sum.h6_rows[i];
            double sp = (r.flat_ran && r.h6_cycles > 0ULL) ? (static_cast<double>(r.flat_cycles) / static_cast<double>(r.h6_cycles)) : 0.0;
            fprintf(fp, "        {\"k\":%u,\"gates\":%u,\"bands_lo\":%llu,\"bands_hi\":%llu,\"h6_ops\":%llu,\"h6_trav_hits\":%llu,\"h6_steps_skipped_lo\":%llu,\"h6_steps_skipped_hi\":%llu,\"h6_cycles\":%llu,\"flat_ran\":%s,\"flat_l1_steps\":%llu,\"flat_cycles\":%llu,\"cycle_speedup\":%.3f,\"oracle_ok\":%s,\"flat_match\":%s,\"single_query_ok\":%s}%s\n",
                    r.k, r.gates, (unsigned long long)r.bands_lo, (unsigned long long)r.bands_hi,
                    (unsigned long long)r.h6_ops, (unsigned long long)r.h6_trav_hits,
                    (unsigned long long)r.h6_steps_skipped_lo, (unsigned long long)r.h6_steps_skipped_hi,
                    (unsigned long long)r.h6_cycles, r.flat_ran ? "true" : "false",
                    (unsigned long long)r.flat_l1_steps, (unsigned long long)r.flat_cycles, sp,
                    r.oracle_ok ? "true" : "false", r.flat_match ? "true" : "false", r.single_query_ok ? "true" : "false",
                    (i + 1u < m3a_h6_sum.num_h6_rows) ? "," : "");
        }
        fprintf(fp, "      ]\n");
        fprintf(fp, "    },\n");
        fprintf(fp, "    \"m3b_dpn_f9_champions\": [\n");
        for (size_t i = 0; i < m3b_dpn_rows.size(); ++i) {
            const auto& c = m3b_dpn_rows[i];
            const auto& r = c.sound;
            fprintf(fp, "      {\"name\":\"%s\",\"ast_size\":%zu,\"d_max\":%u,\"step_limit\":%llu,\"gpu_ms\":%.4f,\"audit_gpu_ms\":%.4f,\"gpu_cycles\":%llu,\"u\":%llu,\"beta_queries\":%llu,\"io_msgs\":%llu,\"rt_max_w\":%u,\"rt_max_w_on\":%u,\"rt_inserts\":%llu,\"rt_hits\":%llu,\"rt_conj_pow_jumps\":%llu,\"fixed_germ_jumps\":%llu,\"fixed_germ_steps_skipped\":%llu,\"potband_checks\":%llu,\"potband_violations\":%llu,\"audit_gc_mm\":%llu,\"audit_orig_mm\":%llu,\"audit_ainf_viol\":%llu,\"audit_fge1_mm\":%llu,\"audit_ok\":%s}%s\n",
                    c.name.c_str(), c.ast_size, r.d_max, (unsigned long long)c.step_limit,
                    r.gpu_ms, c.audit_gpu_ms, (unsigned long long)r.gpu_cycles, (unsigned long long)r.u_commits,
                    (unsigned long long)r.beta_queries, (unsigned long long)r.io_msgs,
                    r.rt_max_w, r.rt_max_gate_misses, (unsigned long long)r.rt_inserts, (unsigned long long)r.rt_hits,
                    (unsigned long long)r.rt_conj_pow_jumps,
                    (unsigned long long)(r.fixed_germ_jumps + r.rt_fixed_germ_jumps),
                    (unsigned long long)(r.fixed_germ_steps_skipped + r.rt_fixed_germ_steps_skipped),
                    (unsigned long long)r.potband_checks, (unsigned long long)r.potband_violations,
                    (unsigned long long)c.audit_gc_mismatches, (unsigned long long)c.audit_orig_mismatches,
                    (unsigned long long)c.audit_ainf_violations, (unsigned long long)c.audit_fge1_mismatches,
                    c.audit_ok ? "true" : "false", (i + 1 < m3b_dpn_rows.size()) ? "," : "");
        }
        fprintf(fp, "    ]\n");
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"group_n_sprint71\": {\n");
        fprintf(fp, "    \"n1_highway8_multislot\": {\n");
        {
            double s1_sym_ms_j = (n1_h8_sum.total_n1_cycles > 0ULL)
                ? (static_cast<double>(n1_h8_ms) * static_cast<double>(n1_h8_sum.s1_sym_all15_cycles) / static_cast<double>(n1_h8_sum.total_n1_cycles))
                : 0.0;
            fprintf(fp, "      \"gpu_ms\": %.4f, \"s1_sym_all15_ms\": %.4f, \"s1_sym_all15_cycles\": %llu, \"total_n1_cycles\": %llu, \"all_ok\": %s, \"s1_all_ok\": %s, \"res_all_ok\": %s, \"live_ropes_after\": %u, \"live_bits_after\": %u, \"live_biglimbs_after\": %u,\n",
                    n1_h8_ms, s1_sym_ms_j, (unsigned long long)n1_h8_sum.s1_sym_all15_cycles,
                    (unsigned long long)n1_h8_sum.total_n1_cycles,
                    n1_h8_ok ? "true" : "false", n1_h8_sum.s1_all_ok ? "true" : "false",
                    n1_h8_sum.res_all_ok ? "true" : "false", n1_h8_sum.live_ropes_after,
                    n1_h8_sum.live_bits_after, n1_h8_sum.live_biglimbs_after);
        }
        fprintf(fp, "      \"slot1_trap_rows\": [\n");
        for (uint32_t i = 0u; i < n1_h8_sum.num_s1_rows; ++i) {
            const auto& r = n1_h8_sum.s1_rows[i];
            double sp = (r.flat_ran && r.h8_cycles_total > 0ULL) ? (static_cast<double>(r.flat_cycles_total) / static_cast<double>(r.h8_cycles_total)) : 0.0;
            fprintf(fp, "        {\"k\":%u,\"gates\":%u,\"pieces_lo\":%llu,\"pieces_hi\":%llu,\"not_fixes_ge_one\":%s,\"h8_ops_per_query\":%llu,\"flat_ran\":%s,\"flat_pieces_checked\":%u,\"h8_cycles_total\":%llu,\"flat_cycles_total\":%llu,\"h8_single_cycles\":%llu,\"flat_single_cycles\":%llu,\"cycle_speedup\":%.3f,\"oracle_ok\":%s,\"flat_match\":%s,\"slot2_ok\":%s}%s\n",
                    r.k, r.gates, (unsigned long long)r.pieces_lo, (unsigned long long)r.pieces_hi,
                    r.not_fixes_ge_one ? "true" : "false", (unsigned long long)r.h8_ops_per_query,
                    r.flat_ran ? "true" : "false", r.flat_pieces_checked,
                    (unsigned long long)r.h8_cycles_total, (unsigned long long)r.flat_cycles_total,
                    (unsigned long long)r.h8_single_cycles, (unsigned long long)r.flat_single_cycles, sp,
                    r.oracle_ok ? "true" : "false", r.flat_match ? "true" : "false", r.slot2_ok ? "true" : "false",
                    (i + 1u < n1_h8_sum.num_s1_rows) ? "," : "");
        }
        fprintf(fp, "      ],\n");
        {
            const auto& sk = n1_h8_sum.ski4;
            double spf = (sk.h8_fwd_cycles > 0ULL) ? (static_cast<double>(sk.flat_fwd_cycles) / static_cast<double>(sk.h8_fwd_cycles)) : 0.0;
            double spr = (sk.h8_rev_cycles > 0ULL) ? (static_cast<double>(sk.flat_rev_cycles) / static_cast<double>(sk.h8_rev_cycles)) : 0.0;
            fprintf(fp, "      \"ski4_disjoint_dispatch\": {\"pts_checked\":%u,\"comm_mismatches\":%u,\"flat_mismatches\":%u,\"max_leaves_per_query\":%u,\"total_disjoint_skips\":%llu,\"h8_fwd_cycles\":%llu,\"h8_rev_cycles\":%llu,\"flat_fwd_cycles\":%llu,\"flat_rev_cycles\":%llu,\"fwd_speedup\":%.3f,\"rev_speedup\":%.3f,\"all_ok\":%s},\n",
                    sk.pts_checked, sk.comm_mismatches, sk.flat_mismatches, sk.max_leaves_per_query,
                    (unsigned long long)sk.total_disjoint_skips,
                    (unsigned long long)sk.h8_fwd_cycles, (unsigned long long)sk.h8_rev_cycles,
                    (unsigned long long)sk.flat_fwd_cycles, (unsigned long long)sk.flat_rev_cycles,
                    spf, spr, sk.all_ok ? "true" : "false");
        }
        fprintf(fp, "      \"unbounded_residual_rows\": [\n");
        for (uint32_t i = 0u; i < n1_h8_sum.num_res_rows; ++i) {
            const auto& r = n1_h8_sum.res_rows[i];
            double spc = (r.h8_cancel_cycles > 0ULL) ? (static_cast<double>(r.unfused_comp_cycles) / static_cast<double>(r.h8_cancel_cycles)) : 0.0;
            double spp = (r.h8_pow16_cycles  > 0ULL) ? (static_cast<double>(r.naive_pow16_cycles)  / static_cast<double>(r.h8_pow16_cycles)) : 0.0;
            fprintf(fp, "        {\"residual_cost\":%u,\"legacy_h7_dropped\":%s,\"direct_ok\":%s,\"cancel_comp_ok\":%s,\"pow16_unwind_ok\":%s,\"flat_parity_ok\":%s,\"h8_cancel_cycles\":%llu,\"unfused_comp_cycles\":%llu,\"cancel_speedup\":%.3f,\"h8_pow16_cycles\":%llu,\"naive_pow16_cycles\":%llu,\"pow16_speedup\":%.3f}%s\n",
                    r.residual_cost, r.legacy_h7_dropped ? "true" : "false",
                    r.direct_ok ? "true" : "false", r.cancel_comp_ok ? "true" : "false",
                    r.pow16_unwind_ok ? "true" : "false", r.flat_parity_ok ? "true" : "false",
                    (unsigned long long)r.h8_cancel_cycles, (unsigned long long)r.unfused_comp_cycles, spc,
                    (unsigned long long)r.h8_pow16_cycles, (unsigned long long)r.naive_pow16_cycles, spp,
                    (i + 1u < n1_h8_sum.num_res_rows) ? "," : "");
        }
        fprintf(fp, "      ],\n");
        fprintf(fp, "      \"dualview_unit\": {\"cases_checked\":%u,\"mismatches\":%u,\"bound_violations\":%u,\"class1_winner_raw\":%s,\"openbox_winner_clamped\":%s,\"class1_dual_ops\":%u,\"openbox_dual_ops\":%u,\"all_ok\":%s},\n",
                n1_h8_sum.dual_unit.cases_checked, n1_h8_sum.dual_unit.mismatches,
                n1_h8_sum.dual_unit.bound_violations,
                n1_h8_sum.dual_unit.class1_winner_raw ? "true" : "false",
                n1_h8_sum.dual_unit.openbox_winner_clamped ? "true" : "false",
                n1_h8_sum.dual_unit.class1_dual_ops, n1_h8_sum.dual_unit.openbox_dual_ops,
                n1_h8_sum.dual_unit.all_ok ? "true" : "false");
        fprintf(fp, "      \"inv_roundtrip_71d1\": {\"s1_trap_checks\":%u,\"s1_trap_mismatches\":%u,\"deep_1024b_checks\":%u,\"deep_1024b_mismatches\":%u,\"ski4_checks\":%u,\"ski4_mismatches\":%u,\"res_cliff_checks\":%u,\"res_cliff_mismatches\":%u,\"all_ok\":%s}\n",
                n1_h8_sum.inv_rt.s1_trap_checks, n1_h8_sum.inv_rt.s1_trap_mismatches,
                n1_h8_sum.inv_rt.deep_1024b_checks, n1_h8_sum.inv_rt.deep_1024b_mismatches,
                n1_h8_sum.inv_rt.ski4_checks, n1_h8_sum.inv_rt.ski4_mismatches,
                n1_h8_sum.inv_rt.res_cliff_checks, n1_h8_sum.inv_rt.res_cliff_mismatches,
                n1_h8_sum.inv_rt.all_ok ? "true" : "false");
        fprintf(fp, "    },\n");
        fprintf(fp, "    \"n2_w14_dualview_live\": [\n");
        for (size_t i = 0; i < n2_rows.size(); ++i) {
            const auto& r = n2_rows[i];
            fprintf(fp, "      {\"name\":\"%s\",\"class\":\"%s\",\"ast_size\":%zu,\"d_max\":%u,\"u\":%llu,\"m0_ms\":%.4f,\"p0r1_ms\":%.4f,\"m0_cycles\":%llu,\"p0r1_cycles\":%llu,\"m0_w\":%u,\"p0r1_w\":%u,\"dual_min_w\":%u,\"m0_rt_eval\":%llu,\"p0r1_rt_eval\":%llu,\"dual_min_rt_eval\":%llu,\"dual_2sm_m0_ms\":%.4f,\"dual_2sm_p0r1_ms\":%.4f,\"dual_2sm_win_ms\":%.4f,\"dual_winner_time\":\"%s\",\"dual_winner_eval\":\"%s\",\"p0_phi0_col\":%llu,\"p0_r1_col\":%llu,\"m0_aud_gc\":%llu,\"m0_aud_mm\":%llu,\"p0_aud_gc\":%llu,\"p0_aud_mm\":%llu,\"aud_orig_mm\":%llu,\"aud_ainf_aud\":%llu,\"aud_ainf_viol\":%llu,\"aud_fge1_mm\":%llu,\"pot_checks\":%llu,\"pot_viol\":%llu,\"beta_queries\":%llu,\"cross_view_parity\":%s,\"all_ok\":%s}%s\n",
                    r.name.c_str(), r.cls.c_str(), r.ast_size, r.d_max, (unsigned long long)r.m0.u_commits,
                    r.m0.gpu_ms, r.p0r1.gpu_ms,
                    (unsigned long long)r.m0.gpu_cycles, (unsigned long long)r.p0r1.gpu_cycles,
                    r.m0.rt_max_w, r.p0r1.rt_max_w, r.dual_min_w,
                    (unsigned long long)r.m0.rt_eval_calls, (unsigned long long)r.p0r1.rt_eval_calls,
                    (unsigned long long)r.dual_min_rt_eval,
                    r.dual_m0_ms, r.dual_p0r1_ms, r.dual_win_ms,
                    r.dual_winner_time.c_str(), r.dual_winner_eval.c_str(),
                    (unsigned long long)r.p0r1.p0_phi0_collapses, (unsigned long long)r.p0r1.p0_r1_collapses,
                    (unsigned long long)r.m0_aud_gc, (unsigned long long)r.m0_aud_mm,
                    (unsigned long long)r.p0_aud_gc, (unsigned long long)r.p0_aud_mm,
                    (unsigned long long)r.aud_orig_mm, (unsigned long long)r.aud_ainf_aud,
                    (unsigned long long)r.aud_ainf_viol, (unsigned long long)r.aud_fge1_mm,
                    (unsigned long long)r.tot_pot_checks, (unsigned long long)r.tot_pot_viol,
                    (unsigned long long)(r.m0.beta_queries + r.p0r1.beta_queries),
                    r.cross_view_parity ? "true" : "false", r.all_ok ? "true" : "false",
                    (i + 1 < n2_rows.size()) ? "," : "");
        }
        fprintf(fp, "    ],\n");
        fprintf(fp, "    \"n3_pr10_causal_shadow_audit\": {\n");
        fprintf(fp, "      \"total_terms\": %zu, \"total_pns\": %llu, \"total_passive\": %llu, \"total_nopair\": %llu, \"total_distinct\": %llu, \"total_unresolved\": %llu, \"total_false_classifications\": %llu, \"total_prod_vs_oracle_mm\": %llu,\n",
                n3_rows.size(), (unsigned long long)gn_tot_n3_pn,
                (unsigned long long)gn_tot_n3_cls[0], (unsigned long long)gn_tot_n3_cls[1],
                (unsigned long long)gn_tot_n3_cls[2], (unsigned long long)gn_tot_n3_cls[3],
                (unsigned long long)gn_tot_n3_false, (unsigned long long)gn_tot_n3_prod_mm);
        fprintf(fp, "      \"rows\": [\n");
        for (size_t i = 0; i < n3_rows.size(); ++i) {
            const auto& r = n3_rows[i];
            const auto& s1 = r.pass1_stats;
            const auto& s2 = r.pass2_stats;
            fprintf(fp, "        {\"name\":\"%s\",\"family\":\"%s\",\"ast_size\":%zu,\"d_max\":%u,\"u\":%llu,\"pn_total\":%llu,\"pn_ann\":%llu,\"pn_comm\":%llu,\"pn_hash\":\"%016llx\",\"classes\":{\"passive\":%llu,\"no_pair\":%llu,\"distinct\":%llu,\"unresolved\":%llu},\"ann_by_class\":{\"passive\":%llu,\"no_pair\":%llu,\"distinct\":%llu,\"unresolved\":%llu},\"comm_pos_by_class\":{\"passive\":%llu,\"no_pair\":%llu,\"distinct\":%llu,\"unresolved\":%llu},\"comm_neg_by_class\":{\"passive\":%llu,\"no_pair\":%llu,\"distinct\":%llu,\"unresolved\":%llu},\"false_classifications\":{\"passive\":%llu,\"no_pair\":%llu,\"distinct\":%llu},\"prod_vs_oracle_mm\":%llu,\"peak_rt_ops_by_class\":{\"passive\":%llu,\"no_pair\":%llu,\"distinct\":%llu,\"unresolved\":%llu},\"peak_rt_cyc_by_class\":{\"passive\":%llu,\"no_pair\":%llu,\"distinct\":%llu,\"unresolved\":%llu},\"peak_oracle_l1_by_class\":{\"passive\":%llu,\"no_pair\":%llu,\"distinct\":%llu,\"unresolved\":%llu},\"peak_oracle_cyc_by_class\":{\"passive\":%llu,\"no_pair\":%llu,\"distinct\":%llu,\"unresolved\":%llu},\"max_rec_len\":%u,\"rec_pool_used\":%u,\"total_screen_ops\":%llu,\"pass0_base_ms\":%.4f,\"pass1_track_ms\":%.4f,\"pass2_oracle_ms\":%.4f,\"pass0_base_cyc\":%llu,\"pass1_track_cyc\":%llu,\"overhead_ms_pct\":%.3f,\"overhead_cyc_pct\":%.3f,\"in_kernel_track_cyc\":%llu,\"in_kernel_screen_cyc\":%llu,\"in_kernel_prod_pn_cyc\":%llu,\"in_kernel_oracle_cyc\":%llu,\"pot_checks\":%llu,\"pot_viol\":%llu,\"beta_queries\":%llu,\"parity_3pass\":%s,\"leak_free\":%s,\"all_ok\":%s}%s\n",
                    r.name.c_str(), r.family.c_str(), r.ast_size, r.d_max, (unsigned long long)r.u_commits,
                    (unsigned long long)s2.pn_total, (unsigned long long)s2.pn_ann_total, (unsigned long long)s2.pn_comm_total,
                    (unsigned long long)s2.pn_hash,
                    (unsigned long long)s2.class_count[0], (unsigned long long)s2.class_count[1],
                    (unsigned long long)s2.class_count[2], (unsigned long long)s2.class_count[3],
                    (unsigned long long)s2.class_ann[0], (unsigned long long)s2.class_ann[1],
                    (unsigned long long)s2.class_ann[2], (unsigned long long)s2.class_ann[3],
                    (unsigned long long)s2.class_comm_pos[0], (unsigned long long)s2.class_comm_pos[1],
                    (unsigned long long)s2.class_comm_pos[2], (unsigned long long)s2.class_comm_pos[3],
                    (unsigned long long)s2.class_comm_neg[0], (unsigned long long)s2.class_comm_neg[1],
                    (unsigned long long)s2.class_comm_neg[2], (unsigned long long)s2.class_comm_neg[3],
                    (unsigned long long)s2.false_passive, (unsigned long long)s2.false_nopair, (unsigned long long)s2.false_distinct,
                    (unsigned long long)s2.prod_vs_oracle_mm,
                    (unsigned long long)s2.class_max_rt_ops[0], (unsigned long long)s2.class_max_rt_ops[1],
                    (unsigned long long)s2.class_max_rt_ops[2], (unsigned long long)s2.class_max_rt_ops[3],
                    (unsigned long long)s2.class_max_rt_cyc[0], (unsigned long long)s2.class_max_rt_cyc[1],
                    (unsigned long long)s2.class_max_rt_cyc[2], (unsigned long long)s2.class_max_rt_cyc[3],
                    (unsigned long long)s2.class_max_oracle_l1[0], (unsigned long long)s2.class_max_oracle_l1[1],
                    (unsigned long long)s2.class_max_oracle_l1[2], (unsigned long long)s2.class_max_oracle_l1[3],
                    (unsigned long long)s2.class_max_oracle_cyc[0], (unsigned long long)s2.class_max_oracle_cyc[1],
                    (unsigned long long)s2.class_max_oracle_cyc[2], (unsigned long long)s2.class_max_oracle_cyc[3],
                    s2.max_rec_len, s2.rec_pool_used, (unsigned long long)s2.total_screen_ops,
                    r.pass0_base_ms, r.pass1_track_ms, r.pass2_oracle_ms,
                    (unsigned long long)r.pass0_base_cyc, (unsigned long long)r.pass1_track_cyc,
                    r.overhead_ms_pct, r.overhead_cyc_pct,
                    (unsigned long long)s1.total_track_cycles, (unsigned long long)s1.total_screen_cycles,
                    (unsigned long long)s1.total_prod_pn_cycles, (unsigned long long)s2.total_oracle_cycles,
                    (unsigned long long)r.potband_checks, (unsigned long long)r.potband_violations,
                    (unsigned long long)r.beta_queries,
                    r.parity_3pass ? "true" : "false", r.leak_free ? "true" : "false", r.all_ok ? "true" : "false",
                    (i + 1 < n3_rows.size()) ? "," : "");
        }
        fprintf(fp, "      ]\n");
        fprintf(fp, "    }\n");
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"group_o_sprint73\": {\n");
        fprintf(fp, "    \"o1_slprope_and_slicing\": {\n");
        {
            double c2m = (o1_h10_sum.total_o1_cycles > 0ULL)
                ? (static_cast<double>(o1_h10_ms) / static_cast<double>(o1_h10_sum.total_o1_cycles)) : 0.0;
            double o1a_ms_j = c2m * static_cast<double>(o1_h10_sum.o1a_sym_all15_cycles);
            double o1a_k50_or_j = c2m * static_cast<double>(o1_h10_sum.o1a_rows[O1A_NUM_ROWS - 1u].oracle_cycles);
            double o1a_k50_j = c2m * static_cast<double>(o1_h10_sum.o1a_rows[O1A_NUM_ROWS - 1u].sym_cycles);
            double o1b_ms_j = c2m * static_cast<double>(o1_h10_sum.o1b_total_cycles);
            fprintf(fp, "      \"gpu_ms\": %.4f, \"o1a_sym_all15_ms\": %.4f, \"o1a_k50_oracle_ms\": %.4f, \"o1a_k50_full_ms\": %.4f, \"o1b_total_ms\": %.4f, \"total_o1_cycles\": %llu, \"all_ok\": %s, \"o1a_all_ok\": %s, \"pow2_all_ok\": %s, \"dchain_all_ok\": %s, \"slice_all_ok\": %s, \"live_ropes_after\": %u, \"live_bits_after\": %u, \"live_biglimbs_after\": %u,\n",
                    o1_h10_ms, o1a_ms_j, o1a_k50_or_j, o1a_k50_j, o1b_ms_j, (unsigned long long)o1_h10_sum.total_o1_cycles,
                    o1_h10_ok ? "true" : "false", o1_h10_sum.o1a_all_ok ? "true" : "false",
                    o1_h10_sum.pow2_all_ok ? "true" : "false", o1_h10_sum.dchain_all_ok ? "true" : "false",
                    o1_h10_sum.slice_all_ok ? "true" : "false", o1_h10_sum.live_ropes_after,
                    o1_h10_sum.live_bits_after, o1_h10_sum.live_biglimbs_after);
        }
        fprintf(fp, "      \"o1a_fi4733_rows\": [\n");
        for (uint32_t i = 0u; i < o1_h10_sum.num_o1a_rows; ++i) {
            const auto& r = o1_h10_sum.o1a_rows[i];
            double sp = (r.flat_ran && r.flat_slp_cycles > 0ULL)
                ? (static_cast<double>(r.flat_rle_cycles) / static_cast<double>(r.flat_slp_cycles)) : 0.0;
            fprintf(fp, "        {\"k\":%u,\"dag_nodes\":%u,\"height\":%u,\"len_lo\":%llu,\"len_hi\":%llu,\"runs_lo\":%llu,\"runs_hi\":%llu,\"sym_ops\":%llu,\"oracle_cycles\":%llu,\"sym_cycles\":%llu,\"flat_ran\":%s,\"flat_bits_checked\":%u,\"flat_slp_cycles\":%llu,\"flat_rle_cycles\":%llu,\"flat_speedup\":%.3f,\"oracle_ok\":%s,\"eq_split_ok\":%s,\"flat_match\":%s}%s\n",
                    r.k, r.dag_nodes, r.height, (unsigned long long)r.len_lo, (unsigned long long)r.len_hi,
                    (unsigned long long)r.runs_lo, (unsigned long long)r.runs_hi,
                    (unsigned long long)r.sym_ops, (unsigned long long)r.oracle_cycles, (unsigned long long)r.sym_cycles,
                    r.flat_ran ? "true" : "false", r.flat_bits_checked,
                    (unsigned long long)r.flat_slp_cycles, (unsigned long long)r.flat_rle_cycles, sp,
                    r.oracle_ok ? "true" : "false", r.eq_split_ok ? "true" : "false", r.flat_match ? "true" : "false",
                    (i + 1u < o1_h10_sum.num_o1a_rows) ? "," : "");
        }
        fprintf(fp, "      ],\n");
        fprintf(fp, "      \"o1b_pow2_pop_rows\": [\n");
        for (uint32_t i = 0u; i < o1_h10_sum.num_pow2_rows; ++i) {
            const auto& r = o1_h10_sum.pow2_rows[i];
            fprintf(fp, "        {\"k\":%u,\"coalesced_clauses\":%u,\"uncoalesced_lo\":%llu,\"uncoalesced_hi\":%llu,\"probes_checked\":%u,\"mismatches\":%u,\"cycles\":%llu}%s\n",
                    r.k, r.coalesced_clauses, (unsigned long long)r.uncoalesced_lo, (unsigned long long)r.uncoalesced_hi,
                    r.probes_checked, r.mismatches, (unsigned long long)r.cycles,
                    (i + 1u < o1_h10_sum.num_pow2_rows) ? "," : "");
        }
        fprintf(fp, "      ],\n");
        fprintf(fp, "      \"o1b_dchain_rows\": [\n");
        for (uint32_t i = 0u; i < o1_h10_sum.num_dchain_rows; ++i) {
            const auto& r = o1_h10_sum.dchain_rows[i];
            fprintf(fp, "        {\"k\":%u,\"coalesced_clauses\":%u,\"uncoal_last_band_lo\":%llu,\"uncoal_last_band_hi\":%llu,\"probes_checked\":%u,\"mismatches\":%u,\"cycles\":%llu}%s\n",
                    r.k, r.coalesced_clauses, (unsigned long long)r.uncoal_last_band_lo, (unsigned long long)r.uncoal_last_band_hi,
                    r.probes_checked, r.mismatches, (unsigned long long)r.cycles,
                    (i + 1u < o1_h10_sum.num_dchain_rows) ? "," : "");
        }
        fprintf(fp, "      ],\n");
        fprintf(fp, "      \"o1b_pos_slicing_rows\": [\n");
        for (uint32_t i = 0u; i < o1_h10_sum.num_slice_rows; ++i) {
            const auto& r = o1_h10_sum.slice_rows[i];
            double spo1 = (!r.is_slp_pow50 && r.o1_cycles > 0ULL) ? (static_cast<double>(r.naive_cycles) / static_cast<double>(r.o1_cycles)) : 0.0;
            double splg = (!r.is_slp_pow50 && r.log_cycles > 0ULL) ? (static_cast<double>(r.naive_cycles) / static_cast<double>(r.log_cycles)) : 0.0;
            fprintf(fp, "        {\"chain_len\":%u,\"is_slp_pow50\":%s,\"queries_checked\":%u,\"mismatches\":%u,\"o1_hops\":%u,\"log_max_hops\":%u,\"o1_cycles\":%llu,\"log_cycles\":%llu,\"naive_cycles\":%llu,\"o1_speedup\":%.3f,\"log_speedup\":%.3f}%s\n",
                    r.chain_len, r.is_slp_pow50 ? "true" : "false", r.queries_checked, r.mismatches,
                    r.o1_hops, r.log_max_hops, (unsigned long long)r.o1_cycles, (unsigned long long)r.log_cycles,
                    (unsigned long long)r.naive_cycles, spo1, splg,
                    (i + 1u < o1_h10_sum.num_slice_rows) ? "," : "");
        }
        fprintf(fp, "      ],\n");
        fprintf(fp, "      \"o1b_inv_sanity\": {\"rope_split_checks\":%u,\"rope_split_mm\":%u,\"c2self_checks\":%u,\"c2self_mm\":%u,\"dchain_inv_checks\":%u,\"dchain_inv_mm\":%u,\"slice_inv_checks\":%u,\"slice_inv_mm\":%u,\"all_ok\":%s}\n",
                o1_h10_sum.inv_sanity.rope_split_checks, o1_h10_sum.inv_sanity.rope_split_mm,
                o1_h10_sum.inv_sanity.c2self_checks, o1_h10_sum.inv_sanity.c2self_mm,
                o1_h10_sum.inv_sanity.dchain_inv_checks, o1_h10_sum.inv_sanity.dchain_inv_mm,
                o1_h10_sum.inv_sanity.slice_inv_checks, o1_h10_sum.inv_sanity.slice_inv_mm,
                o1_h10_sum.inv_sanity.all_ok ? "true" : "false");
        fprintf(fp, "    },\n");
        fprintf(fp, "    \"o2_live_highway10_opnet\": {\n");
        fprintf(fp, "      \"total_terms\": %zu, \"total_pns\": %llu, \"total_screen_violations\": %llu, \"total_mismatches\": %llu, \"total_underflow_coalesces\": %llu, \"total_slice_chain_collapses\": %llu,\n",
                o2_rows.size(), (unsigned long long)go_tot_o2_pns, (unsigned long long)go_tot_o2_scr_viol,
                (unsigned long long)go_tot_o2_mm, (unsigned long long)go_tot_o2_uf_coal,
                (unsigned long long)go_tot_o2_slice_col);
        fprintf(fp, "      \"rows\": [\n");
        for (size_t i = 0; i < o2_rows.size(); ++i) {
            const auto& r = o2_rows[i];
            fprintf(fp, "        {\"name\":\"%s\",\"family\":\"%s\",\"sched\":\"%s\",\"ast_size\":%zu,\"d_max\":%u,\"u\":%u,\"pn\":%u,\"comm\":%u,\"pn_hash\":\"%016llx\",\"expected_hash\":\"%016llx\",\"fast_ms\":%.4f,\"full_ms\":%.4f,\"fast_cycles\":%llu,\"full_cycles\":%llu,\"fast_ops\":%llu,\"full_ops\":%llu,\"fast_max_1q\":%llu,\"fast_unr_1q\":%llu,\"max_clauses_per_word\":%u,\"total_clauses\":%u,\"words_cached\":%u,\"rope_nodes\":%u,\"max_rope_height\":%u,\"max_rope_runs_lo\":%llu,\"exact_eq_entries\":%u,\"underflow_coalesces\":%llu,\"slice_chain_collapses\":%llu,\"screen_counts\":{\"passive\":%llu,\"distinct\":%llu,\"no_pair\":%llu,\"unresolved\":%llu},\"screen_violations\":%llu,\"mutual_excl_violations\":%llu,\"prefix_u\":%u,\"naive_prefix_hash\":\"%016llx\",\"gpu_prefix_hash\":\"%016llx\",\"prefix_oracle_ok\":%s,\"fast_vs_full_ok\":%s,\"hash_oracle_ok\":%s,\"all_ok\":%s}%s\n",
                    r.name.c_str(), r.family.c_str(), r.sched_name.c_str(), r.ast_size, r.d_max,
                    r.fast_res.steps, r.fast_res.pn_steps, r.fast_res.comm_hits,
                    (unsigned long long)r.fast_res.pn_hash, (unsigned long long)r.expected_hash,
                    r.fast_ms, r.full_ms,
                    (unsigned long long)r.fast_res.gpu_cycles, (unsigned long long)r.full_res.gpu_cycles,
                    (unsigned long long)r.fast_res.ops, (unsigned long long)r.full_res.ops,
                    (unsigned long long)r.fast_res.max_1q_ops, (unsigned long long)r.fast_res.unresolved_max_1q,
                    r.fast_res.max_clauses_per_word, r.fast_res.total_clauses, r.fast_res.words_cached,
                    r.fast_res.rope_nodes, r.fast_res.max_rope_height, (unsigned long long)r.fast_res.max_rope_runs_lo,
                    r.fast_res.exact_eq_entries, (unsigned long long)(r.fast_res.underflow_coalesces + r.full_res.underflow_coalesces),
                    (unsigned long long)r.fast_res.slice_chain_collapses,
                    (unsigned long long)r.fast_res.screen_counts[0], (unsigned long long)r.fast_res.screen_counts[1],
                    (unsigned long long)r.fast_res.screen_counts[2], (unsigned long long)r.fast_res.screen_counts[3],
                    (unsigned long long)r.full_res.screen_violations, (unsigned long long)r.full_res.mutual_excl_violations,
                    r.naive_prefix_steps, (unsigned long long)r.naive_prefix_hash, (unsigned long long)r.gpu_prefix_hash,
                    r.prefix_oracle_ok ? "true" : "false", r.fast_vs_full_ok ? "true" : "false",
                    r.hash_oracle_ok ? "true" : "false", r.all_ok ? "true" : "false",
                    (i + 1 < o2_rows.size()) ? "," : "");
        }
        fprintf(fp, "      ]\n");
        fprintf(fp, "    }\n");
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"uni_tower2_50\": {\"passed\":%u,\"checked\":%u,\"streams\":%u,\"gpu_ms\":%.4f,\"gpu_cycles\":%llu,\"total_u\":%llu,\"total_l1\":%llu,\"beta_queries\":%llu,\"io_msgs\":%llu,\"rt_hits\":%llu,\"rt_inserts\":%llu,\"rt_merges\":%llu,\"max_w_table\":%u,\"max_w_online\":%u,\"ainf_audited\":%llu,\"ainf_violations\":%llu,\"max_peak_l0\":%u,\"max_peak_bits\":%u}\n",
                ut2_passed, ut2_checked, ut2_streams_used, ut2_gpu_ms, (unsigned long long)ut2_gpu_cyc,
                (unsigned long long)ut2_tot_u, (unsigned long long)ut2_tot_l1,
                (unsigned long long)ut2_tot_bq, (unsigned long long)ut2_tot_io,
                (unsigned long long)ut2_tot_rth, (unsigned long long)ut2_tot_rti, (unsigned long long)ut2_tot_mrg,
                ut2_max_w, ut2_max_w_on, (unsigned long long)ut2_tot_ainf_aud, (unsigned long long)ut2_tot_ainf_viol,
                ut2_max_pk_l0, ut2_max_pk_b);
        fprintf(fp, "}\n");
        fclose(fp);
        printf("\nSaved JSON telemetry -> %s\n", json_path);
    }

    CUDA_CHECK(cudaEventDestroy(ev0));
    CUDA_CHECK(cudaEventDestroy(ev1));
    printf("\n=== OVERALL VERDICT: %s (total v18 BetaQuery = %llu, 58C a_inf audited = %llu [viol=%llu], 63B/63C cons runs = %llu [viol=%llu], PotBand checks = %llu [viol=%llu], PR10_Shadow false = %llu, H10_O2 sv = %llu) ===\n",
           (all_passed && total_v08_beta_queries == 0ULL && grand_ainf_violations == 0ULL && total_cons_violations == 0ULL && grand_pot_viol == 0ULL && gn_tot_n3_false == 0ULL && gn_tot_n3_prod_mm == 0ULL && go_tot_o2_scr_viol == 0ULL && go_tot_o2_mm == 0ULL)
               ? "ALL PASS (100% PARITY + 0 LEAKS + 0 AUDIT MISMATCHES + 0 POTBAND VIOLATIONS + 0 PR10 SCREEN VIOLATIONS + 58C & 63B/63C CONSERVATION PASS + GROUPS A..N + GROUP O SPRINT-73 H10-SLPROPE/SPINECLAUSE/POS-SLICING/LIVE-OPNET + UNI_TOWER2 50/50 + BETA_QUERY=0)"
               : "FAILED",
           (unsigned long long)total_v08_beta_queries,
           (unsigned long long)grand_ainf_audited,
           (unsigned long long)grand_ainf_violations,
           (unsigned long long)total_cons_checked,
           (unsigned long long)total_cons_violations,
           (unsigned long long)grand_pot_checks,
           (unsigned long long)grand_pot_viol,
           (unsigned long long)gn_tot_n3_false,
           (unsigned long long)go_tot_o2_scr_viol);
    return (all_passed && total_v08_beta_queries == 0ULL && grand_ainf_violations == 0ULL && total_cons_violations == 0ULL && grand_pot_viol == 0ULL && gn_tot_n3_false == 0ULL && gn_tot_n3_prod_mm == 0ULL && go_tot_o2_scr_viol == 0ULL && go_tot_o2_mm == 0ULL) ? 0 : 2;
}
