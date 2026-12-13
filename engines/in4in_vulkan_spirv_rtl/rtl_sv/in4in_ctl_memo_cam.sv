// =============================================================================
// Candidate 101 (`s8s10-cdd101`) -- Sprint 29 Track 29L
// `in4in_ctl_memo_cam.sv`: Synthesizable 4-Way Banked Hardware CAM + `CTL_MEMO`
//   - 4-way set-associative structural hash-consing table with parallel 1-cycle
//     tag comparison across all 4 ways
//   - Hardware saturating reference counter (`RC`) with atomic retain/drop
//   - Tombstone eviction & Quiescent-Epoch Compaction FSM (mirroring Track 28M
//     Lean 4 Crown Theorem 3: exact live lookup preservation + `tombstones -> 0`)
// =============================================================================

module in4in_ctl_memo_cam
    import in4in_pkg::*;
#(
    parameter int unsigned NUM_SETS        = 256,
    parameter int unsigned NUM_WAYS        = 4,
    parameter int unsigned COMPACT_THRESH  = 128,
    localparam int unsigned SET_W          = $clog2(NUM_SETS),
    localparam int unsigned TOTAL_ENTRIES  = NUM_SETS * NUM_WAYS
) (
    input  logic         clk,
    input  logic         rst_n,

    // Request Interface
    //   cmd_op_i: 2'b00 = NOP, 2'b01 = LOOKUP_RETAIN, 2'b10 = INSERT_OR_GET, 2'b11 = RC_DEC
    input  logic         req_valid_i,
    output logic         req_ready_o,
    input  logic [1:0]   cmd_op_i,
    input  logic [63:0]  key_hash_i,
    input  logic [63:0]  rope_key_i,
    input  logic [31:0]  cand_slot_i,

    // Response Interface
    output logic         rsp_valid_o,
    output logic         rsp_hit_o,
    output logic         rsp_inserted_o,
    output logic [31:0]  rsp_slot_o,

    // `CTL_ERA` Reclamation Trigger (when RC drops 1 -> 0)
    output logic         era_reclaim_valid_o,
    output logic [31:0]  era_reclaim_slot_o,

    // Quiescent-Epoch Compaction Control & Telemetry
    input  logic         epoch_compact_req_i,
    output logic         compacting_o,
    output logic [31:0]  epoch_id_o,
    output logic [31:0]  live_entries_o,
    output logic [31:0]  tombstone_cnt_o,
    output logic [31:0]  hit_cnt_o,
    output logic [31:0]  insert_cnt_o
);

    typedef struct packed {
        logic        valid;
        logic        tombstone;
        logic [63:0] key_hash;
        logic [63:0] rope_key;
        logic [31:0] slot_idx;
        logic [15:0] rc;
    } cam_way_t;

    typedef enum logic [1:0] {
        FSM_IDLE          = 2'd0,
        FSM_COMPACT_SCAN  = 2'd1,
        FSM_COMPACT_WRITE = 2'd2,
        FSM_COMPACT_DONE  = 2'd3
    } cam_fsm_e;

    // 4-way banked storage array
    cam_way_t cam_mem [0:NUM_SETS-1][0:NUM_WAYS-1];

    cam_fsm_e              fsm_q;
    logic [SET_W-1:0]      scan_set_q;
    logic [31:0]           epoch_id_q;
    logic [31:0]           live_cnt_q;
    logic [31:0]           tomb_cnt_q;
    logic [31:0]           hit_cnt_q;
    logic [31:0]           insert_cnt_q;

    // Combinational 4-way parallel lookup on incoming request set
    logic [SET_W-1:0]      req_set_c;
    logic [NUM_WAYS-1:0]   way_hit_c;
    logic [NUM_WAYS-1:0]   way_empty_c;
    logic [NUM_WAYS-1:0]   way_tomb_c;
    logic                  any_hit_c;
    logic [1:0]            hit_way_c;
    logic                  any_alloc_way_c;
    logic [1:0]            alloc_way_c;
    logic                  alloc_reuses_tomb_c;

    assign req_set_c    = key_hash_i[SET_W-1:0];
    assign compacting_o = (fsm_q != FSM_IDLE);
    assign req_ready_o  = (fsm_q == FSM_IDLE) && !epoch_compact_req_i && (tomb_cnt_q < COMPACT_THRESH);

    assign epoch_id_o      = epoch_id_q;
    assign live_entries_o  = live_cnt_q;
    assign tombstone_cnt_o = tomb_cnt_q;
    assign hit_cnt_o       = hit_cnt_q;
    assign insert_cnt_o    = insert_cnt_q;

    always_comb begin
        any_hit_c           = 1'b0;
        hit_way_c           = 2'd0;
        any_alloc_way_c     = 1'b0;
        alloc_way_c         = 2'd0;
        alloc_reuses_tomb_c = 1'b0;

        for (int w = 0; w < NUM_WAYS; w++) begin
            way_hit_c[w]   = cam_mem[req_set_c][w].valid &&
                             (cam_mem[req_set_c][w].key_hash == key_hash_i) &&
                             (cam_mem[req_set_c][w].rope_key == rope_key_i);
            way_empty_c[w] = !cam_mem[req_set_c][w].valid && !cam_mem[req_set_c][w].tombstone;
            way_tomb_c[w]  = !cam_mem[req_set_c][w].valid &&  cam_mem[req_set_c][w].tombstone;
        end

        // Priority encoder for hit way
        for (int w = NUM_WAYS - 1; w >= 0; w--) begin
            if (way_hit_c[w]) begin
                any_hit_c = 1'b1;
                hit_way_c = w[1:0];
            end
        end

        // Prefer tombstone reclamation first, else empty way
        for (int w = NUM_WAYS - 1; w >= 0; w--) begin
            if (way_empty_c[w]) begin
                any_alloc_way_c     = 1'b1;
                alloc_way_c         = w[1:0];
                alloc_reuses_tomb_c = 1'b0;
            end
        end
        for (int w = NUM_WAYS - 1; w >= 0; w--) begin
            if (way_tomb_c[w]) begin
                any_alloc_way_c     = 1'b1;
                alloc_way_c         = w[1:0];
                alloc_reuses_tomb_c = 1'b1;
            end
        end
    end

    // Sequential CAM Operations & Quiescent-Epoch Compaction FSM
    always_ff @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            fsm_q               <= FSM_IDLE;
            scan_set_q          <= '0;
            epoch_id_q          <= 32'd0;
            live_cnt_q          <= 32'd0;
            tomb_cnt_q          <= 32'd0;
            hit_cnt_q           <= 32'd0;
            insert_cnt_q        <= 32'd0;
            rsp_valid_o         <= 1'b0;
            rsp_hit_o           <= 1'b0;
            rsp_inserted_o      <= 1'b0;
            rsp_slot_o          <= NULL_IDX;
            era_reclaim_valid_o <= 1'b0;
            era_reclaim_slot_o  <= NULL_IDX;
            for (int s = 0; s < NUM_SETS; s++) begin
                for (int w = 0; w < NUM_WAYS; w++) begin
                    cam_mem[s][w] <= '0;
                end
            end
        end else begin
            rsp_valid_o         <= 1'b0;
            rsp_hit_o           <= 1'b0;
            rsp_inserted_o      <= 1'b0;
            era_reclaim_valid_o <= 1'b0;

            case (fsm_q)
                FSM_IDLE: begin
                    if (epoch_compact_req_i || (tomb_cnt_q >= COMPACT_THRESH)) begin
                        fsm_q      <= FSM_COMPACT_SCAN;
                        scan_set_q <= '0;
                    end else if (req_valid_i) begin
                        case (cmd_op_i)
                            2'b01: begin // LOOKUP_RETAIN
                                rsp_valid_o <= 1'b1;
                                if (any_hit_c) begin
                                    rsp_hit_o  <= 1'b1;
                                    rsp_slot_o <= cam_mem[req_set_c][hit_way_c].slot_idx;
                                    hit_cnt_q  <= hit_cnt_q + 32'd1;
                                    if (cam_mem[req_set_c][hit_way_c].rc != 16'hFFFF) begin
                                        cam_mem[req_set_c][hit_way_c].rc <= cam_mem[req_set_c][hit_way_c].rc + 16'd1;
                                    end
                                end else begin
                                    rsp_hit_o  <= 1'b0;
                                    rsp_slot_o <= NULL_IDX;
                                end
                            end

                            2'b10: begin // INSERT_OR_GET
                                rsp_valid_o <= 1'b1;
                                if (any_hit_c) begin
                                    rsp_hit_o      <= 1'b1;
                                    rsp_inserted_o <= 1'b0;
                                    rsp_slot_o     <= cam_mem[req_set_c][hit_way_c].slot_idx;
                                    hit_cnt_q      <= hit_cnt_q + 32'd1;
                                    if (cam_mem[req_set_c][hit_way_c].rc != 16'hFFFF) begin
                                        cam_mem[req_set_c][hit_way_c].rc <= cam_mem[req_set_c][hit_way_c].rc + 16'd1;
                                    end
                                end else if (any_alloc_way_c) begin
                                    rsp_hit_o      <= 1'b0;
                                    rsp_inserted_o <= 1'b1;
                                    rsp_slot_o     <= cand_slot_i;
                                    cam_mem[req_set_c][alloc_way_c].valid     <= 1'b1;
                                    cam_mem[req_set_c][alloc_way_c].tombstone <= 1'b0;
                                    cam_mem[req_set_c][alloc_way_c].key_hash  <= key_hash_i;
                                    cam_mem[req_set_c][alloc_way_c].rope_key  <= rope_key_i;
                                    cam_mem[req_set_c][alloc_way_c].slot_idx  <= cand_slot_i;
                                    cam_mem[req_set_c][alloc_way_c].rc        <= 16'd1;
                                    live_cnt_q     <= live_cnt_q + 32'd1;
                                    insert_cnt_q   <= insert_cnt_q + 32'd1;
                                    if (alloc_reuses_tomb_c) begin
                                        tomb_cnt_q <= tomb_cnt_q - 32'd1;
                                    end
                                end else begin
                                    // Set full -> run un-interned (sound!)
                                    rsp_hit_o      <= 1'b0;
                                    rsp_inserted_o <= 1'b0;
                                    rsp_slot_o     <= cand_slot_i;
                                end
                            end

                            2'b11: begin // RC_DEC
                                rsp_valid_o <= 1'b1;
                                if (any_hit_c) begin
                                    rsp_hit_o  <= 1'b1;
                                    rsp_slot_o <= cam_mem[req_set_c][hit_way_c].slot_idx;
                                    if (cam_mem[req_set_c][hit_way_c].rc <= 16'd1) begin
                                        cam_mem[req_set_c][hit_way_c].valid     <= 1'b0;
                                        cam_mem[req_set_c][hit_way_c].tombstone <= 1'b1;
                                        cam_mem[req_set_c][hit_way_c].rc        <= 16'd0;
                                        live_cnt_q          <= live_cnt_q - 32'd1;
                                        tomb_cnt_q          <= tomb_cnt_q + 32'd1;
                                        era_reclaim_valid_o <= 1'b1;
                                        era_reclaim_slot_o  <= cam_mem[req_set_c][hit_way_c].slot_idx;
                                    end else begin
                                        cam_mem[req_set_c][hit_way_c].rc <= cam_mem[req_set_c][hit_way_c].rc - 16'd1;
                                    end
                                end else begin
                                    rsp_hit_o  <= 1'b0;
                                    rsp_slot_o <= NULL_IDX;
                                end
                            end

                            default: begin
                                // NOP
                            end
                        endcase
                    end
                end

                FSM_COMPACT_SCAN: begin
                    // Pack all live ways of `scan_set_q` tightly into lower ways & zero tombstones
                    cam_way_t compacted [0:NUM_WAYS-1];
                    int unsigned wr_ptr;
                    wr_ptr = 0;
                    for (int w = 0; w < NUM_WAYS; w++) begin
                        compacted[w] = '0;
                    end
                    for (int w = 0; w < NUM_WAYS; w++) begin
                        if (cam_mem[scan_set_q][w].valid) begin
                            compacted[wr_ptr]           = cam_mem[scan_set_q][w];
                            compacted[wr_ptr].tombstone = 1'b0;
                            wr_ptr = wr_ptr + 1;
                        end
                    end
                    for (int w = 0; w < NUM_WAYS; w++) begin
                        cam_mem[scan_set_q][w] <= compacted[w];
                    end

                    if (scan_set_q == SET_W'(NUM_SETS - 1)) begin
                        fsm_q <= FSM_COMPACT_DONE;
                    end else begin
                        scan_set_q <= scan_set_q + 1'b1;
                    end
                end

                FSM_COMPACT_DONE: begin
                    tomb_cnt_q <= 32'd0;
                    epoch_id_q <= epoch_id_q + 32'd1;
                    fsm_q      <= FSM_IDLE;
                end

                default: begin
                    fsm_q <= FSM_IDLE;
                end
            endcase
        end
    end

    // -------------------------------------------------------------------------
    // SystemVerilog Assertions (SVA) -- Quiescent-Epoch Compaction Invariants
    // -------------------------------------------------------------------------
`ifndef SYNTHESIS
    // Tombstones strictly zero immediately after quiescent compaction completes
    property p_zero_tombstones_after_compact;
        @(posedge clk) disable iff (!rst_n)
        (fsm_q == FSM_COMPACT_DONE) |=> (tomb_cnt_q == 32'd0);
    endproperty
    assert property (p_zero_tombstones_after_compact);

    // Total live + tombstones never exceeds physical CAM capacity
    property p_cam_capacity_bound;
        @(posedge clk) disable iff (!rst_n)
        (live_cnt_q + tomb_cnt_q) <= TOTAL_ENTRIES[31:0];
    endproperty
    assert property (p_cam_capacity_bound);
`endif

endmodule : in4in_ctl_memo_cam
