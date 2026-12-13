// =============================================================================
// Candidate 101 (`s8s10-cdd101`) -- Sprint 29 Track 29L
// `in4in_top.sv`: Synthesizable Multi-PE Tiled `IN4IN-HW-RTL` Top-Level
//   - Connects `N_PE` pipelined `in4in_l0_pe` tiles over a bank-interleaved
//     `N_BANKS`-way `node_slab_t` (256-bit) SRAM array + crossbar arbiter
//   - Hardware Vyukov-style `CTL_IO` request/ack FIFO rings (`ctl_msg_t`, 256-bit)
//   - 4-way banked `in4in_ctl_memo_cam` with quiescent-epoch compaction FSM
//   - `in4in_ctl_era_freelist` 128B bump-slab + ABA-tagged free-list controller
// =============================================================================

module in4in_top
    import in4in_pkg::*;
#(
    parameter int unsigned N_PE           = 8,
    parameter int unsigned N_BANKS        = 8,
    parameter int unsigned SLAB_CAP       = 1024,
    parameter int unsigned IO_RING_DEPTH  = 64,
    parameter int unsigned CAM_SETS       = 256,
    localparam int unsigned BANK_W        = $clog2(N_BANKS),
    localparam int unsigned BANK_DEPTH    = SLAB_CAP / N_BANKS,
    localparam int unsigned IO_PTR_W      = $clog2(IO_RING_DEPTH)
) (
    input  logic        clk,
    input  logic        rst_n,

    // Host / External Active-Pair Injection Port
    input  logic         inj_pair_valid_i,
    output logic         inj_pair_ready_o,
    input  active_pair_t inj_pair_i,

    // Host / External Slab Initialization Write Port (used before run)
    input  logic         host_wr_en_i,
    input  logic [31:0]  host_wr_addr_i,
    input  node_slab_t   host_wr_data_i,

    // External Layer-1 `Pure-F+` Oracle Interface (via `CTL_IO` Vyukov Ring)
    output logic         l1_req_valid_o,
    input  logic         l1_req_ready_i,
    output ctl_msg_t     l1_req_msg_o,

    input  logic         l1_ack_valid_i,
    output logic         l1_ack_ready_o,
    input  ctl_msg_t     l1_ack_msg_i,

    // Direct `CTL_MEMO` CAM Port (for Layer-1 Rope Hash-Consing & Compaction)
    input  logic         cam_req_valid_i,
    output logic         cam_req_ready_o,
    input  logic [1:0]   cam_cmd_op_i,
    input  logic [63:0]  cam_key_hash_i,
    input  logic [63:0]  cam_rope_key_i,
    input  logic [31:0]  cam_cand_slot_i,
    output logic         cam_rsp_valid_o,
    output logic         cam_rsp_hit_o,
    output logic         cam_rsp_inserted_o,
    output logic [31:0]  cam_rsp_slot_o,
    input  logic         cam_compact_req_i,

    // Top-Level Telemetry & Conservation Status
    output logic [63:0]  cycle_cnt_o,
    output logic [63:0]  commit_cnt_o,
    output logic [31:0]  io_offload_cnt_o,
    output logic [31:0]  live_slots_o,
    output logic [31:0]  peak_slots_o,
    output logic [31:0]  cam_live_o,
    output logic [31:0]  cam_tombstones_o,
    output logic [31:0]  cam_epoch_o,
    output logic         all_idle_o,
    output logic         leak_free_o
);

    // -------------------------------------------------------------------------
    // Bank-Interleaved 256-bit `node_slab_t` SRAM Array
    // -------------------------------------------------------------------------
    node_slab_t slab_banks [0:N_BANKS-1][0:BANK_DEPTH-1];

    // -------------------------------------------------------------------------
    // Per-PE Interconnect Signals
    // -------------------------------------------------------------------------
    logic         pe_pair_valid [0:N_PE-1];
    logic         pe_pair_ready [0:N_PE-1];
    active_pair_t pe_pair_data  [0:N_PE-1];

    logic         pe_rd_req     [0:N_PE-1];
    logic [31:0]  pe_rd_pos_a   [0:N_PE-1];
    logic [31:0]  pe_rd_neg_a   [0:N_PE-1];
    logic         pe_rd_grant   [0:N_PE-1];
    node_slab_t   pe_rd_pos_d   [0:N_PE-1];
    node_slab_t   pe_rd_neg_d   [0:N_PE-1];

    logic         pe_alloc_req   [0:N_PE-1];
    logic [2:0]   pe_alloc_cnt   [0:N_PE-1];
    logic         pe_alloc_grant [0:N_PE-1];
    logic [31:0]  pe_alloc_idx   [0:N_PE-1][0:3];

    logic [1:0]   pe_free_valid [0:N_PE-1];
    logic [31:0]  pe_free_idx   [0:N_PE-1][0:1];

    logic [3:0]   pe_wr_valid   [0:N_PE-1];
    logic [31:0]  pe_wr_addr    [0:N_PE-1][0:3];
    node_slab_t   pe_wr_data    [0:N_PE-1][0:3];

    logic [3:0]   pe_link_valid [0:N_PE-1];
    logic [31:0]  pe_link_a     [0:N_PE-1][0:3];
    logic [31:0]  pe_link_b     [0:N_PE-1][0:3];

    logic         pe_io_valid   [0:N_PE-1];
    logic         pe_io_ready   [0:N_PE-1];
    ctl_msg_t     pe_io_msg     [0:N_PE-1];

    logic         pe_commit     [0:N_PE-1];
    logic         pe_io_pulse   [0:N_PE-1];
    rule_op_e     pe_rule_out   [0:N_PE-1];

    // -------------------------------------------------------------------------
    // Hardware Vyukov-Style `CTL_IO` Request & Ack Rings (256-bit `ctl_msg_t`)
    // -------------------------------------------------------------------------
    ctl_msg_t           req_ring_mem [0:IO_RING_DEPTH-1];
    logic [IO_PTR_W:0]  req_head_q;
    logic [IO_PTR_W:0]  req_tail_q;
    logic               req_ring_full_c;
    logic               req_ring_empty_c;

    ctl_msg_t           ack_ring_mem [0:IO_RING_DEPTH-1];
    logic [IO_PTR_W:0]  ack_head_q;
    logic [IO_PTR_W:0]  ack_tail_q;
    logic               ack_ring_full_c;
    logic               ack_ring_empty_c;

    assign req_ring_empty_c = (req_head_q == req_tail_q);
    assign req_ring_full_c  = (req_tail_q[IO_PTR_W] != req_head_q[IO_PTR_W]) &&
                              (req_tail_q[IO_PTR_W-1:0] == req_head_q[IO_PTR_W-1:0]);

    assign ack_ring_empty_c = (ack_head_q == ack_tail_q);
    assign ack_ring_full_c  = (ack_tail_q[IO_PTR_W] != ack_head_q[IO_PTR_W]) &&
                              (ack_tail_q[IO_PTR_W-1:0] == ack_head_q[IO_PTR_W-1:0]);

    assign l1_req_valid_o = !req_ring_empty_c;
    assign l1_req_msg_o   = req_ring_mem[req_head_q[IO_PTR_W-1:0]];
    assign l1_ack_ready_o = !ack_ring_full_c;

    // -------------------------------------------------------------------------
    // Round-Robin Crossbar Arbitration for Slab Reads, Allocator, & `CTL_IO`
    // -------------------------------------------------------------------------
    logic [$clog2(N_PE)-1:0] rr_ptr_q;
    logic                    era_alloc_req_c;
    logic [2:0]              era_alloc_cnt_c;
    logic                    era_alloc_grant_w;
    logic [31:0]             era_alloc_idx_w [0:3];
    logic [1:0]              era_free_valid_c;
    logic [31:0]             era_free_idx_c  [0:1];
    logic                    era_free_ready_w;
    aba_ptr_t                era_aba_head_w;
    logic [31:0]             era_bump_ptr_w;
    logic [31:0]             era_fl_cnt_w;
    logic [31:0]             era_ring_cnt_w;

    logic                    cam_era_valid_w;
    logic [31:0]             cam_era_slot_w;
    logic                    cam_compacting_w;
    logic [31:0]             cam_hit_cnt_w;
    logic [31:0]             cam_ins_cnt_w;

    // Bank-conflict-free combinational read crossbar (grants all non-conflicting PEs!)
    always_comb begin
        logic [N_BANKS-1:0] bank_busy;
        bank_busy = '0;
        for (int p = 0; p < N_PE; p++) begin
            pe_rd_grant[p] = 1'b0;
            pe_rd_pos_d[p] = '0;
            pe_rd_neg_d[p] = '0;
        end
        for (int k = 0; k < N_PE; k++) begin
            int unsigned p;
            logic [BANK_W-1:0] bp;
            logic [BANK_W-1:0] bn;
            p  = (k + int'(rr_ptr_q)) % N_PE;
            bp = pe_rd_pos_a[p][BANK_W-1:0];
            bn = pe_rd_neg_a[p][BANK_W-1:0];
            if (pe_rd_req[p] && !bank_busy[bp] && !bank_busy[bn]) begin
                pe_rd_grant[p] = 1'b1;
                bank_busy[bp]  = 1'b1;
                bank_busy[bn]  = 1'b1;
                pe_rd_pos_d[p] = slab_banks[bp][pe_rd_pos_a[p] >> BANK_W];
                pe_rd_neg_d[p] = slab_banks[bn][pe_rd_neg_a[p] >> BANK_W];
            end
        end
    end

    // Single-cycle allocator & CTL_IO arbitration across `N_PE` tiles
    logic [$clog2(N_PE)-1:0] alloc_winner_c;
    logic                    alloc_has_winner_c;
    logic [$clog2(N_PE)-1:0] io_winner_c;
    logic                    io_has_winner_c;

    always_comb begin
        alloc_has_winner_c = 1'b0;
        alloc_winner_c     = '0;
        era_alloc_req_c    = 1'b0;
        era_alloc_cnt_c    = 3'd0;

        io_has_winner_c    = 1'b0;
        io_winner_c        = '0;

        for (int p = 0; p < N_PE; p++) begin
            pe_alloc_grant[p] = 1'b0;
            pe_io_ready[p]    = 1'b0;
            for (int j = 0; j < 4; j++) begin
                pe_alloc_idx[p][j] = era_alloc_idx_w[j];
            end
        end

        for (int k = 0; k < N_PE; k++) begin
            int unsigned p;
            p = (k + int'(rr_ptr_q)) % N_PE;
            if (!alloc_has_winner_c && pe_alloc_req[p]) begin
                alloc_has_winner_c = 1'b1;
                alloc_winner_c     = p[$clog2(N_PE)-1:0];
                era_alloc_req_c    = 1'b1;
                era_alloc_cnt_c    = pe_alloc_cnt[p];
            end
            if (!io_has_winner_c && pe_io_valid[p] && !req_ring_full_c) begin
                io_has_winner_c = 1'b1;
                io_winner_c     = p[$clog2(N_PE)-1:0];
            end
        end

        if (alloc_has_winner_c) begin
            pe_alloc_grant[alloc_winner_c] = era_alloc_grant_w;
        end
        if (io_has_winner_c) begin
            pe_io_ready[io_winner_c] = 1'b1;
        end

        // Collect first active PE free pair for `in4in_ctl_era_freelist`
        era_free_valid_c  = 2'b00;
        era_free_idx_c[0] = 32'd0;
        era_free_idx_c[1] = 32'd0;
        for (int p = 0; p < N_PE; p++) begin
            if ((era_free_valid_c == 2'b00) && (pe_free_valid[p] != 2'b00)) begin
                era_free_valid_c  = pe_free_valid[p];
                era_free_idx_c[0] = pe_free_idx[p][0];
                era_free_idx_c[1] = pe_free_idx[p][1];
            end
        end
    end

    // Dispatch injected pair to first ready PE (round-robin)
    always_comb begin
        inj_pair_ready_o = 1'b0;
        for (int p = 0; p < N_PE; p++) begin
            pe_pair_valid[p] = 1'b0;
            pe_pair_data[p]  = inj_pair_i;
        end
        for (int k = 0; k < N_PE; k++) begin
            int unsigned p;
            p = (k + int'(rr_ptr_q)) % N_PE;
            if (!inj_pair_ready_o && inj_pair_valid_i && pe_pair_ready[p]) begin
                pe_pair_valid[p] = 1'b1;
                inj_pair_ready_o = 1'b1;
            end
        end
    end

    // -------------------------------------------------------------------------
    // Instantiate `N_PE` Layer-0 Pipelined Processing Elements
    // -------------------------------------------------------------------------
    genvar g;
    generate
        for (g = 0; g < N_PE; g++) begin : gen_pe
            in4in_l0_pe #(
                .PE_ID(g)
            ) u_pe (
                .clk                (clk),
                .rst_n              (rst_n),
                .pair_valid_i       (pe_pair_valid[g]),
                .pair_ready_o       (pe_pair_ready[g]),
                .pair_i             (pe_pair_data[g]),
                .rd_req_o           (pe_rd_req[g]),
                .rd_pos_addr_o      (pe_rd_pos_a[g]),
                .rd_neg_addr_o      (pe_rd_neg_a[g]),
                .rd_grant_i         (pe_rd_grant[g]),
                .rd_pos_data_i      (pe_rd_pos_d[g]),
                .rd_neg_data_i      (pe_rd_neg_d[g]),
                .alloc_req_o        (pe_alloc_req[g]),
                .alloc_cnt_o        (pe_alloc_cnt[g]),
                .alloc_grant_i      (pe_alloc_grant[g]),
                .alloc_idx_i        (pe_alloc_idx[g]),
                .free_valid_o       (pe_free_valid[g]),
                .free_idx_o         (pe_free_idx[g]),
                .wr_valid_o         (pe_wr_valid[g]),
                .wr_addr_o          (pe_wr_addr[g]),
                .wr_data_o          (pe_wr_data[g]),
                .link_valid_o       (pe_link_valid[g]),
                .link_ep_a_o        (pe_link_a[g]),
                .link_ep_b_o        (pe_link_b[g]),
                .io_req_valid_o     (pe_io_valid[g]),
                .io_req_ready_i     (pe_io_ready[g]),
                .io_req_msg_o       (pe_io_msg[g]),
                .commit_pulse_o     (pe_commit[g]),
                .io_offload_pulse_o (pe_io_pulse[g]),
                .committed_rule_o   (pe_rule_out[g])
            );
        end
    endgenerate

    // -------------------------------------------------------------------------
    // Instantiate `in4in_ctl_era_freelist` (128B Bump-Slab + ABA Free-List)
    // -------------------------------------------------------------------------
    in4in_ctl_era_freelist #(
        .SLAB_CAP       (SLAB_CAP),
        .ERA_RING_DEPTH (128),
        .N_FREE_PORTS   (2)
    ) u_ctl_era (
        .clk            (clk),
        .rst_n          (rst_n),
        .alloc_req_i    (era_alloc_req_c),
        .alloc_cnt_i    (era_alloc_cnt_c),
        .alloc_grant_o  (era_alloc_grant_w),
        .alloc_idx_o    (era_alloc_idx_w),
        .free_valid_i   (era_free_valid_c),
        .free_idx_i     (era_free_idx_c),
        .free_ready_o   (era_free_ready_w),
        .aba_head_o     (era_aba_head_w),
        .bump_ptr_o     (era_bump_ptr_w),
        .live_cnt_o     (live_slots_o),
        .freelist_cnt_o (era_fl_cnt_w),
        .era_ring_cnt_o (era_ring_cnt_w),
        .peak_live_o    (peak_slots_o),
        .leak_free_o    (leak_free_o)
    );

    // -------------------------------------------------------------------------
    // Instantiate `in4in_ctl_memo_cam` (4-Way Banked CAM + Epoch Compaction)
    // -------------------------------------------------------------------------
    in4in_ctl_memo_cam #(
        .NUM_SETS       (CAM_SETS),
        .NUM_WAYS       (4),
        .COMPACT_THRESH (CAM_SETS / 2)
    ) u_ctl_memo_cam (
        .clk                 (clk),
        .rst_n               (rst_n),
        .req_valid_i         (cam_req_valid_i),
        .req_ready_o         (cam_req_ready_o),
        .cmd_op_i            (cam_cmd_op_i),
        .key_hash_i          (cam_key_hash_i),
        .rope_key_i          (cam_rope_key_i),
        .cand_slot_i         (cam_cand_slot_i),
        .rsp_valid_o         (cam_rsp_valid_o),
        .rsp_hit_o           (cam_rsp_hit_o),
        .rsp_inserted_o      (cam_rsp_inserted_o),
        .rsp_slot_o          (cam_rsp_slot_o),
        .era_reclaim_valid_o (cam_era_valid_w),
        .era_reclaim_slot_o  (cam_era_slot_w),
        .epoch_compact_req_i (cam_compact_req_i),
        .compacting_o        (cam_compacting_w),
        .epoch_id_o          (cam_epoch_o),
        .live_entries_o      (cam_live_o),
        .tombstone_cnt_o     (cam_tombstones_o),
        .hit_cnt_o           (cam_hit_cnt_w),
        .insert_cnt_o        (cam_ins_cnt_w)
    );

    // -------------------------------------------------------------------------
    // Sequential SRAM Writeback, Vyukov Ring Updates, & Global Telemetry
    // -------------------------------------------------------------------------
    logic [63:0] cycle_cnt_q;
    logic [63:0] commit_cnt_q;
    logic [31:0] io_offload_cnt_q;

    assign cycle_cnt_o      = cycle_cnt_q;
    assign commit_cnt_o     = commit_cnt_q;
    assign io_offload_cnt_o = io_offload_cnt_q;
    assign all_idle_o       = req_ring_empty_c && ack_ring_empty_c && !cam_compacting_w;

    always_ff @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            rr_ptr_q         <= '0;
            req_head_q       <= '0;
            req_tail_q       <= '0;
            ack_head_q       <= '0;
            ack_tail_q       <= '0;
            cycle_cnt_q      <= 64'd0;
            commit_cnt_q     <= 64'd0;
            io_offload_cnt_q <= 32'd0;
        end else begin
            logic [31:0] cycle_commits;
            logic [31:0] cycle_ios;
            cycle_commits = 32'd0;
            cycle_ios     = 32'd0;

            rr_ptr_q    <= rr_ptr_q + 1'b1;
            cycle_cnt_q <= cycle_cnt_q + 64'd1;

            // Host initialization write
            if (host_wr_en_i) begin
                slab_banks[host_wr_addr_i[BANK_W-1:0]][host_wr_addr_i >> BANK_W] <= host_wr_data_i;
            end

            // PE slab writebacks, external wire port patches, & commit tally
            for (int p = 0; p < N_PE; p++) begin
                if (pe_commit[p]) begin
                    cycle_commits = cycle_commits + 32'd1;
                end
                if (pe_io_pulse[p]) begin
                    cycle_ios = cycle_ios + 32'd1;
                end
                for (int w = 0; w < 4; w++) begin
                    if (pe_wr_valid[p][w]) begin
                        logic [31:0] wa;
                        wa = pe_wr_addr[p][w];
                        slab_banks[wa[BANK_W-1:0]][wa >> BANK_W] <= pe_wr_data[p][w];
                    end
                    if (pe_link_valid[p][w]) begin
                        logic [31:0] ea, eb;
                        ea = pe_link_a[p][w];
                        eb = pe_link_b[p][w];
                        if (ep_is_port(ea)) begin
                            logic [31:0] na;
                            na = ep_node(ea);
                            case (ep_slot(ea))
                                3'd0: slab_banks[na[BANK_W-1:0]][na >> BANK_W].port0 <= eb;
                                3'd1: slab_banks[na[BANK_W-1:0]][na >> BANK_W].port1 <= eb;
                                3'd2: slab_banks[na[BANK_W-1:0]][na >> BANK_W].port2 <= eb;
                                default: ;
                            endcase
                        end
                        if (ep_is_port(eb)) begin
                            logic [31:0] nb;
                            nb = ep_node(eb);
                            case (ep_slot(eb))
                                3'd0: slab_banks[nb[BANK_W-1:0]][nb >> BANK_W].port0 <= ea;
                                3'd1: slab_banks[nb[BANK_W-1:0]][nb >> BANK_W].port1 <= ea;
                                3'd2: slab_banks[nb[BANK_W-1:0]][nb >> BANK_W].port2 <= ea;
                                default: ;
                            endcase
                        end
                    end
                end
            end

            commit_cnt_q     <= commit_cnt_q + {32'd0, cycle_commits};
            io_offload_cnt_q <= io_offload_cnt_q + cycle_ios;

            // `CTL_IO` Request Ring Push (PE -> L1) & Pop (L1 consumes)
            if (io_has_winner_c) begin
                req_ring_mem[req_tail_q[IO_PTR_W-1:0]] <= pe_io_msg[io_winner_c];
                req_tail_q <= req_tail_q + 1'b1;
            end
            if (l1_req_valid_o && l1_req_ready_i) begin
                req_head_q <= req_head_q + 1'b1;
            end

            // `CTL_IO` Ack Ring Push (L1 -> L0) & Pop
            if (l1_ack_valid_i && l1_ack_ready_o) begin
                ack_ring_mem[ack_tail_q[IO_PTR_W-1:0]] <= l1_ack_msg_i;
                ack_tail_q <= ack_tail_q + 1'b1;
            end
            if (!ack_ring_empty_c) begin
                ack_head_q <= ack_head_q + 1'b1;
            end
        end
    end

endmodule : in4in_top
