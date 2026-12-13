// =============================================================================
// Candidate 101 (`s8s10-cdd101`) -- Sprint 29 Track 29L
// `in4in_l0_pe.sv`: Synthesizable 2-Stage Pipelined Layer-0 S8S10 Processing Element
//   - Stage 1 (S1): Active-pair decode, rule classification, slab read latch
//   - Stage 2 (S2): Structural rewrite, alloc/free handshakes, wire writebacks,
//                   active-pair emission, and `CTL_IO` offload on non-trivial
//                   `DUP >< DUP` bookkeeping
//   - Full coverage: `LAM><APP`, `DUP><LAM`, `DUP><APP`, `DUP><DUP` (fast-path
//     annih/comm + `CTL_IO` offload), `ERA><*`, `LAPP`, `FRC><NFRC`
// =============================================================================

module in4in_l0_pe
    import in4in_pkg::*;
#(
    parameter int unsigned PE_ID = 0
) (
    input  logic          clk,
    input  logic          rst_n,

    // Active-Pair Dispatch Interface (from Top Scheduler)
    input  logic          pair_valid_i,
    output logic          pair_ready_o,
    input  active_pair_t  pair_i,

    // Banked Slab SRAM Read Interface (S1)
    output logic          rd_req_o,
    output logic [31:0]   rd_pos_addr_o,
    output logic [31:0]   rd_neg_addr_o,
    input  logic          rd_grant_i,
    input  node_slab_t    rd_pos_data_i,
    input  node_slab_t    rd_neg_data_i,

    // Allocation Interface (to `in4in_ctl_era_freelist`, up to 4 slots/rule)
    output logic          alloc_req_o,
    output logic [2:0]    alloc_cnt_o,
    input  logic          alloc_grant_i,
    input  logic [31:0]   alloc_idx_i [0:3],

    // Reclamation Interface (to `in4in_ctl_era_freelist`, up to 2 slots/rule)
    output logic [1:0]    free_valid_o,
    output logic [31:0]   free_idx_o  [0:1],

    // Slab Writeback Interface (up to 4 new/updated nodes)
    output logic [3:0]    wr_valid_o,
    output logic [31:0]   wr_addr_o   [0:3],
    output node_slab_t    wr_data_o   [0:3],

    // Wire Re-Link Commands (up to 4 external endpoint port patches)
    output logic [3:0]    link_valid_o,
    output logic [31:0]   link_ep_a_o [0:3],
    output logic [31:0]   link_ep_b_o [0:3],

    // `CTL_IO` Offload Channel (to Hardware Vyukov `req_ring`)
    output logic          io_req_valid_o,
    input  logic          io_req_ready_i,
    output ctl_msg_t      io_req_msg_o,

    // Telemetry Pulses
    output logic          commit_pulse_o,
    output logic          io_offload_pulse_o,
    output rule_op_e      committed_rule_o
);

    // -------------------------------------------------------------------------
    // Stage 1 Combinational Rule Classifier
    // -------------------------------------------------------------------------
    rule_op_e    s1_rule_comb;
    logic [2:0]  s1_alloc_cnt_comb;
    logic [1:0]  s1_free_cnt_comb;
    logic        s1_needs_io_comb;
    s8s10_tag_e  pos_tag_c;
    s8s10_tag_e  neg_tag_c;
    logic        pos_live_c;
    logic        neg_live_c;
    logic        non_id_bk_c;
    logic [2:0]  era_other_arity_c;

    always_comb begin
        pos_tag_c  = get_tag(rd_pos_data_i.tag_flags);
        neg_tag_c  = get_tag(rd_neg_data_i.tag_flags);
        pos_live_c = rd_pos_data_i.tag_flags[5];
        neg_live_c = rd_neg_data_i.tag_flags[5];
        non_id_bk_c = rd_pos_data_i.tag_flags[6] | rd_neg_data_i.tag_flags[6];

        s1_rule_comb      = RULE_NONE;
        s1_alloc_cnt_comb = 3'd0;
        s1_free_cnt_comb  = 2'd0;
        s1_needs_io_comb  = 1'b0;
        era_other_arity_c = 3'd0;

        if (pos_live_c && neg_live_c) begin
            if (pos_tag_c == TAG_ERA_POS || neg_tag_c == TAG_ERA_NEG) begin
                s1_rule_comb      = RULE_ERA_ANY;
                era_other_arity_c = (pos_tag_c == TAG_ERA_POS)
                                    ? tag_aux_arity(neg_tag_c)
                                    : tag_aux_arity(pos_tag_c);
                s1_alloc_cnt_comb = (era_other_arity_c > 3'd2) ? 3'd2 : era_other_arity_c;
                s1_free_cnt_comb  = 2'd2;
            end else if (pos_tag_c == TAG_LAM && neg_tag_c == TAG_APP) begin
                s1_rule_comb      = RULE_LAM_APP;
                s1_alloc_cnt_comb = 3'd0;
                s1_free_cnt_comb  = 2'd2;
            end else if (pos_tag_c == TAG_LAM && neg_tag_c == TAG_DUP_NEG) begin
                s1_rule_comb      = RULE_DUP_LAM;
                s1_alloc_cnt_comb = 3'd4;
                s1_free_cnt_comb  = 2'd2;
            end else if (pos_tag_c == TAG_DUP_POS && neg_tag_c == TAG_APP) begin
                s1_rule_comb      = RULE_DUP_APP;
                s1_alloc_cnt_comb = 3'd4;
                s1_free_cnt_comb  = 2'd2;
            end else if (pos_tag_c == TAG_DUP_POS && neg_tag_c == TAG_DUP_NEG) begin
                if (non_id_bk_c) begin
                    s1_rule_comb      = RULE_DUP_DUP_IO;
                    s1_alloc_cnt_comb = 3'd0; // reuse pos_id in-place as TAG_WAIT_PAIR
                    s1_free_cnt_comb  = 2'd1; // free neg_id
                    s1_needs_io_comb  = 1'b1;
                end else if (rd_pos_data_i.aux == rd_neg_data_i.aux) begin
                    s1_rule_comb      = RULE_DUP_DUP_ANNIH;
                    s1_alloc_cnt_comb = 3'd0;
                    s1_free_cnt_comb  = 2'd2;
                end else begin
                    s1_rule_comb      = RULE_DUP_DUP_COMM;
                    s1_alloc_cnt_comb = 3'd4;
                    s1_free_cnt_comb  = 2'd2;
                end
            end else if (pos_tag_c == TAG_LAPP) begin
                s1_rule_comb      = RULE_LAPP_ANY;
                s1_alloc_cnt_comb = (neg_tag_c == TAG_DUP_NEG) ? 3'd4 : 3'd0;
                s1_free_cnt_comb  = 2'd2;
            end else if ((pos_tag_c == TAG_NFRC_POS && neg_tag_c == TAG_FRC) ||
                         (pos_tag_c == TAG_LAM && neg_tag_c == TAG_NFRC_NEG)) begin
                s1_rule_comb      = RULE_FRC_NFRC;
                s1_alloc_cnt_comb = 3'd0;
                s1_free_cnt_comb  = 2'd2;
            end
        end
    end

    // -------------------------------------------------------------------------
    // Stage 1 -> Stage 2 Pipeline Registers
    // -------------------------------------------------------------------------
    logic         s2_valid_q;
    rule_op_e     s2_rule_q;
    logic [2:0]   s2_alloc_cnt_q;
    logic [1:0]   s2_free_cnt_q;
    logic         s2_needs_io_q;
    logic [31:0]  s2_pos_id_q;
    logic [31:0]  s2_neg_id_q;
    node_slab_t   s2_pos_node_q;
    node_slab_t   s2_neg_node_q;
    logic [31:0]  io_seq_q;

    logic s2_can_commit;
    logic s2_stall;

    always_comb begin
        logic alloc_ok;
        logic io_ok;
        alloc_ok      = (s2_alloc_cnt_q == 3'd0) || alloc_grant_i;
        io_ok         = (!s2_needs_io_q) || io_req_ready_i;
        s2_can_commit = s2_valid_q && alloc_ok && io_ok;
        s2_stall      = s2_valid_q && !s2_can_commit;
    end

    assign rd_req_o      = pair_valid_i && !s2_stall;
    assign rd_pos_addr_o = pair_i.pos_id;
    assign rd_neg_addr_o = pair_i.neg_id;
    assign pair_ready_o  = !s2_stall && rd_grant_i;

    always_ff @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            s2_valid_q     <= 1'b0;
            s2_rule_q      <= RULE_NONE;
            s2_alloc_cnt_q <= 3'd0;
            s2_free_cnt_q  <= 2'd0;
            s2_needs_io_q  <= 1'b0;
            s2_pos_id_q    <= 32'd0;
            s2_neg_id_q    <= 32'd0;
            s2_pos_node_q  <= '0;
            s2_neg_node_q  <= '0;
            io_seq_q       <= 32'd0;
        end else begin
            if (!s2_stall) begin
                if (pair_valid_i && rd_grant_i && (s1_rule_comb != RULE_NONE)) begin
                    s2_valid_q     <= 1'b1;
                    s2_rule_q      <= s1_rule_comb;
                    s2_alloc_cnt_q <= s1_alloc_cnt_comb;
                    s2_free_cnt_q  <= s1_free_cnt_comb;
                    s2_needs_io_q  <= s1_needs_io_comb;
                    s2_pos_id_q    <= pair_i.pos_id;
                    s2_neg_id_q    <= pair_i.neg_id;
                    s2_pos_node_q  <= rd_pos_data_i;
                    s2_neg_node_q  <= rd_neg_data_i;
                end else begin
                    s2_valid_q     <= 1'b0;
                end
            end
            if (s2_can_commit && s2_needs_io_q) begin
                io_seq_q <= io_seq_q + 32'd1;
            end
        end
    end

    // -------------------------------------------------------------------------
    // Stage 2 Combinational Rewrite & Output Generation
    // -------------------------------------------------------------------------
    always_comb begin
        // Safe defaults (zero latches)
        alloc_req_o        = s2_valid_q && (s2_alloc_cnt_q != 3'd0);
        alloc_cnt_o        = s2_alloc_cnt_q;
        free_valid_o       = 2'b00;
        free_idx_o[0]      = 32'd0;
        free_idx_o[1]      = 32'd0;

        wr_valid_o         = 4'b0000;
        for (int i = 0; i < 4; i++) begin
            wr_addr_o[i]   = 32'd0;
            wr_data_o[i]   = '0;
            link_ep_a_o[i] = EP_UNLINKED;
            link_ep_b_o[i] = EP_UNLINKED;
        end
        link_valid_o       = 4'b0000;

        io_req_valid_o     = 1'b0;
        io_req_msg_o       = '0;
        commit_pulse_o     = 1'b0;
        io_offload_pulse_o = 1'b0;
        committed_rule_o   = RULE_NONE;

        if (s2_can_commit) begin
            commit_pulse_o   = !s2_needs_io_q;
            committed_rule_o = s2_rule_q;

            // Default slot reclamation
            if (s2_free_cnt_q == 2'd2) begin
                free_valid_o  = 2'b11;
                free_idx_o[0] = s2_pos_id_q;
                free_idx_o[1] = s2_neg_id_q;
            end else if (s2_free_cnt_q == 2'd1) begin
                free_valid_o  = 2'b01;
                free_idx_o[0] = s2_neg_id_q;
            end

            case (s2_rule_q)
                RULE_LAM_APP: begin
                    // Body <-> AppOut, Var <-> AppArg
                    link_valid_o   = 4'b0011;
                    link_ep_a_o[0] = s2_pos_node_q.port1;
                    link_ep_b_o[0] = s2_neg_node_q.port2;
                    link_ep_a_o[1] = s2_pos_node_q.port2;
                    link_ep_b_o[1] = s2_neg_node_q.port1;
                end

                RULE_DUP_LAM: begin
                    // Allocate l0, l1 (LAM), db (DUP_NEG), dv (DUP_POS)
                    wr_valid_o = 4'b1111;
                    wr_addr_o[0] = alloc_idx_i[0];
                    wr_addr_o[1] = alloc_idx_i[1];
                    wr_addr_o[2] = alloc_idx_i[2];
                    wr_addr_o[3] = alloc_idx_i[3];

                    wr_data_o[0].tag_flags = make_tag_flags(TAG_LAM, 1'b0);
                    wr_data_o[0].port0     = s2_neg_node_q.port1;
                    wr_data_o[0].port1     = ep_port(alloc_idx_i[2], 3'd1);
                    wr_data_o[0].port2     = ep_port(alloc_idx_i[3], 3'd1);
                    wr_data_o[0].meta      = 32'd1;

                    wr_data_o[1].tag_flags = make_tag_flags(TAG_LAM, 1'b0);
                    wr_data_o[1].port0     = s2_neg_node_q.port2;
                    wr_data_o[1].port1     = ep_port(alloc_idx_i[2], 3'd2);
                    wr_data_o[1].port2     = ep_port(alloc_idx_i[3], 3'd2);
                    wr_data_o[1].meta      = 32'd1;

                    wr_data_o[2].tag_flags = make_tag_flags(TAG_DUP_NEG, 1'b0);
                    wr_data_o[2].port0     = s2_pos_node_q.port1;
                    wr_data_o[2].port1     = ep_port(alloc_idx_i[0], 3'd1);
                    wr_data_o[2].port2     = ep_port(alloc_idx_i[1], 3'd1);
                    wr_data_o[2].aux       = s2_neg_node_q.aux;
                    wr_data_o[2].meta      = 32'd1;

                    wr_data_o[3].tag_flags = make_tag_flags(TAG_DUP_POS, 1'b0);
                    wr_data_o[3].port0     = s2_pos_node_q.port2;
                    wr_data_o[3].port1     = ep_port(alloc_idx_i[0], 3'd2);
                    wr_data_o[3].port2     = ep_port(alloc_idx_i[1], 3'd2);
                    wr_data_o[3].aux       = s2_neg_node_q.aux;
                    wr_data_o[3].meta      = 32'd1;

                    link_valid_o   = 4'b1111;
                    link_ep_a_o[0] = ep_port(alloc_idx_i[0], 3'd0);
                    link_ep_b_o[0] = s2_neg_node_q.port1;
                    link_ep_a_o[1] = ep_port(alloc_idx_i[1], 3'd0);
                    link_ep_b_o[1] = s2_neg_node_q.port2;
                    link_ep_a_o[2] = ep_port(alloc_idx_i[2], 3'd0);
                    link_ep_b_o[2] = s2_pos_node_q.port1;
                    link_ep_a_o[3] = ep_port(alloc_idx_i[3], 3'd0);
                    link_ep_b_o[3] = s2_pos_node_q.port2;
                end

                RULE_DUP_APP: begin
                    // Allocate a0, a1 (APP), da (DUP_POS), dr (DUP_NEG)
                    wr_valid_o = 4'b1111;
                    wr_addr_o[0] = alloc_idx_i[0];
                    wr_addr_o[1] = alloc_idx_i[1];
                    wr_addr_o[2] = alloc_idx_i[2];
                    wr_addr_o[3] = alloc_idx_i[3];

                    wr_data_o[0].tag_flags = make_tag_flags(TAG_APP, 1'b0);
                    wr_data_o[0].port0     = s2_pos_node_q.port1;
                    wr_data_o[0].port1     = ep_port(alloc_idx_i[2], 3'd1);
                    wr_data_o[0].port2     = ep_port(alloc_idx_i[3], 3'd1);
                    wr_data_o[0].meta      = 32'd1;

                    wr_data_o[1].tag_flags = make_tag_flags(TAG_APP, 1'b0);
                    wr_data_o[1].port0     = s2_pos_node_q.port2;
                    wr_data_o[1].port1     = ep_port(alloc_idx_i[2], 3'd2);
                    wr_data_o[1].port2     = ep_port(alloc_idx_i[3], 3'd2);
                    wr_data_o[1].meta      = 32'd1;

                    wr_data_o[2].tag_flags = make_tag_flags(TAG_DUP_NEG, 1'b0);
                    wr_data_o[2].port0     = s2_neg_node_q.port1;
                    wr_data_o[2].port1     = ep_port(alloc_idx_i[0], 3'd1);
                    wr_data_o[2].port2     = ep_port(alloc_idx_i[1], 3'd1);
                    wr_data_o[2].aux       = s2_pos_node_q.aux;
                    wr_data_o[2].meta      = 32'd1;

                    wr_data_o[3].tag_flags = make_tag_flags(TAG_DUP_POS, 1'b0);
                    wr_data_o[3].port0     = s2_neg_node_q.port2;
                    wr_data_o[3].port1     = ep_port(alloc_idx_i[0], 3'd2);
                    wr_data_o[3].port2     = ep_port(alloc_idx_i[1], 3'd2);
                    wr_data_o[3].aux       = s2_pos_node_q.aux;
                    wr_data_o[3].meta      = 32'd1;

                    link_valid_o   = 4'b1111;
                    link_ep_a_o[0] = ep_port(alloc_idx_i[0], 3'd0);
                    link_ep_b_o[0] = s2_pos_node_q.port1;
                    link_ep_a_o[1] = ep_port(alloc_idx_i[1], 3'd0);
                    link_ep_b_o[1] = s2_pos_node_q.port2;
                    link_ep_a_o[2] = ep_port(alloc_idx_i[2], 3'd0);
                    link_ep_b_o[2] = s2_neg_node_q.port1;
                    link_ep_a_o[3] = ep_port(alloc_idx_i[3], 3'd0);
                    link_ep_b_o[3] = s2_neg_node_q.port2;
                end

                RULE_DUP_DUP_ANNIH: begin
                    link_valid_o   = 4'b0011;
                    link_ep_a_o[0] = s2_pos_node_q.port1;
                    link_ep_b_o[0] = s2_neg_node_q.port1;
                    link_ep_a_o[1] = s2_pos_node_q.port2;
                    link_ep_b_o[1] = s2_neg_node_q.port2;
                end

                RULE_DUP_DUP_COMM: begin
                    wr_valid_o = 4'b1111;
                    wr_addr_o[0] = alloc_idx_i[0]; // dn0
                    wr_addr_o[1] = alloc_idx_i[1]; // dn1
                    wr_addr_o[2] = alloc_idx_i[2]; // dp0
                    wr_addr_o[3] = alloc_idx_i[3]; // dp1

                    wr_data_o[0].tag_flags = make_tag_flags(TAG_DUP_NEG, 1'b0);
                    wr_data_o[0].port0     = s2_pos_node_q.port1;
                    wr_data_o[0].port1     = ep_port(alloc_idx_i[2], 3'd1);
                    wr_data_o[0].port2     = ep_port(alloc_idx_i[3], 3'd1);
                    wr_data_o[0].aux       = s2_neg_node_q.aux;
                    wr_data_o[0].meta      = 32'd1;

                    wr_data_o[1].tag_flags = make_tag_flags(TAG_DUP_NEG, 1'b0);
                    wr_data_o[1].port0     = s2_pos_node_q.port2;
                    wr_data_o[1].port1     = ep_port(alloc_idx_i[2], 3'd2);
                    wr_data_o[1].port2     = ep_port(alloc_idx_i[3], 3'd2);
                    wr_data_o[1].aux       = s2_neg_node_q.aux;
                    wr_data_o[1].meta      = 32'd1;

                    wr_data_o[2].tag_flags = make_tag_flags(TAG_DUP_POS, 1'b0);
                    wr_data_o[2].port0     = s2_neg_node_q.port1;
                    wr_data_o[2].port1     = ep_port(alloc_idx_i[0], 3'd1);
                    wr_data_o[2].port2     = ep_port(alloc_idx_i[1], 3'd1);
                    wr_data_o[2].aux       = s2_pos_node_q.aux;
                    wr_data_o[2].meta      = 32'd1;

                    wr_data_o[3].tag_flags = make_tag_flags(TAG_DUP_POS, 1'b0);
                    wr_data_o[3].port0     = s2_neg_node_q.port2;
                    wr_data_o[3].port1     = ep_port(alloc_idx_i[0], 3'd2);
                    wr_data_o[3].port2     = ep_port(alloc_idx_i[1], 3'd2);
                    wr_data_o[3].aux       = s2_pos_node_q.aux;
                    wr_data_o[3].meta      = 32'd1;

                    link_valid_o   = 4'b1111;
                    link_ep_a_o[0] = ep_port(alloc_idx_i[0], 3'd0);
                    link_ep_b_o[0] = s2_pos_node_q.port1;
                    link_ep_a_o[1] = ep_port(alloc_idx_i[1], 3'd0);
                    link_ep_b_o[1] = s2_pos_node_q.port2;
                    link_ep_a_o[2] = ep_port(alloc_idx_i[2], 3'd0);
                    link_ep_b_o[2] = s2_neg_node_q.port1;
                    link_ep_a_o[3] = ep_port(alloc_idx_i[3], 3'd0);
                    link_ep_b_o[3] = s2_neg_node_q.port2;
                end

                RULE_DUP_DUP_IO: begin
                    // Reuse `s2_pos_id_q` in-place as `TAG_WAIT_PAIR`, relink all 4 external ports, & push `ctl_msg_t`
                    wr_valid_o             = 4'b0001;
                    wr_addr_o[0]           = s2_pos_id_q;
                    wr_data_o[0].tag_flags = make_tag_flags(TAG_WAIT_PAIR, 1'b1);
                    wr_data_o[0].port0     = s2_neg_node_q.port1; // wait port 3
                    wr_data_o[0].port1     = s2_pos_node_q.port1; // wait port 1
                    wr_data_o[0].port2     = s2_pos_node_q.port2; // wait port 2
                    wr_data_o[0].aux       = s2_neg_node_q.port2; // wait port 4
                    wr_data_o[0].aux2      = s2_pos_node_q.aux2;
                    wr_data_o[0].meta      = s2_pos_node_q.meta;

                    link_valid_o           = 4'b1111;
                    link_ep_a_o[0]         = ep_port(s2_pos_id_q, 3'd1);
                    link_ep_b_o[0]         = s2_pos_node_q.port1;
                    link_ep_a_o[1]         = ep_port(s2_pos_id_q, 3'd2);
                    link_ep_b_o[1]         = s2_pos_node_q.port2;
                    link_ep_a_o[2]         = ep_port(s2_pos_id_q, 3'd3);
                    link_ep_b_o[2]         = s2_neg_node_q.port1;
                    link_ep_a_o[3]         = ep_port(s2_pos_id_q, 3'd4);
                    link_ep_b_o[3]         = s2_neg_node_q.port2;

                    io_req_valid_o         = 1'b1;
                    io_offload_pulse_o     = 1'b1;
                    io_req_msg_o.op_flags  = IO_OP_PAIR_REQ;
                    io_req_msg_o.wait_slot = s2_pos_id_q;
                    io_req_msg_o.arg0_rope = s2_pos_node_q.aux2;
                    io_req_msg_o.arg1_rope = s2_neg_node_q.aux2;
                    io_req_msg_o.epoch_seq = io_seq_q;
                    io_req_msg_o.src_lane  = PE_ID[31:0];
                    io_req_msg_o.aux0      = s2_pos_node_q.aux;
                    io_req_msg_o.aux1      = s2_neg_node_q.aux;
                end

                RULE_ERA_ANY: begin
                    // Fan out 0, 1, or 2 ERA nodes to aux ports of non-ERA partner
                    node_slab_t other_n;
                    s8s10_tag_e other_t;
                    other_n = (get_tag(s2_pos_node_q.tag_flags) == TAG_ERA_POS)
                              ? s2_neg_node_q : s2_pos_node_q;
                    other_t = get_tag(other_n.tag_flags);

                    if (s2_alloc_cnt_q >= 3'd1) begin
                        s8s10_tag_e et0;
                        et0 = (other_t == TAG_LAM || other_t == TAG_DUP_NEG) ? TAG_ERA_NEG : TAG_ERA_POS;
                        wr_valid_o[0]          = 1'b1;
                        wr_addr_o[0]           = alloc_idx_i[0];
                        wr_data_o[0].tag_flags = make_tag_flags(et0, 1'b0);
                        wr_data_o[0].port0     = other_n.port1;
                        wr_data_o[0].meta      = 32'd1;
                        link_valid_o[0]        = 1'b1;
                        link_ep_a_o[0]         = ep_port(alloc_idx_i[0], 3'd0);
                        link_ep_b_o[0]         = other_n.port1;
                    end
                    if (s2_alloc_cnt_q >= 3'd2) begin
                        s8s10_tag_e et1;
                        et1 = (other_t == TAG_APP || other_t == TAG_DUP_NEG) ? TAG_ERA_NEG : TAG_ERA_POS;
                        wr_valid_o[1]          = 1'b1;
                        wr_addr_o[1]           = alloc_idx_i[1];
                        wr_data_o[1].tag_flags = make_tag_flags(et1, 1'b0);
                        wr_data_o[1].port0     = other_n.port2;
                        wr_data_o[1].meta      = 32'd1;
                        link_valid_o[1]        = 1'b1;
                        link_ep_a_o[1]         = ep_port(alloc_idx_i[1], 3'd0);
                        link_ep_b_o[1]         = other_n.port2;
                    end
                end

                RULE_LAPP_ANY, RULE_FRC_NFRC: begin
                    // Linear application / forcing annihilation
                    link_valid_o   = 4'b0011;
                    link_ep_a_o[0] = s2_pos_node_q.port1;
                    link_ep_b_o[0] = s2_neg_node_q.port1;
                    link_ep_a_o[1] = s2_pos_node_q.port2;
                    link_ep_b_o[1] = s2_neg_node_q.port2;
                end

                default: begin
                    // No-op
                end
            endcase
        end
    end

endmodule : in4in_l0_pe
