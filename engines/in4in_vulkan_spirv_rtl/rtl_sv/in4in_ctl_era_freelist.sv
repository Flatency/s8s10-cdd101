// =============================================================================
// Candidate 101 (`s8s10-cdd101`) -- Sprint 29 Track 29L
// `in4in_ctl_era_freelist.sv`: Synthesizable Hardware `CTL_ERA` Ring & 128B
//                              Bump-Slab + ABA-Tagged Free-List Controller
//   - Multi-port `CTL_ERA` circular ring absorbing up to `N_FREE_PORTS` frees/cycle
//   - 128B-aligned (4 x 32B `node_slab_t`) bump-slab allocator + ABA-tagged
//     64-bit Treiber-style free-list stack (`aba_ptr_t`)
//   - Hard SVA (`assert property`) zero-leak conservation & ABA monotonicity
// =============================================================================

module in4in_ctl_era_freelist
    import in4in_pkg::*;
#(
    parameter int unsigned SLAB_CAP       = 1024, // Must be multiple of 4 (128B chunks)
    parameter int unsigned ERA_RING_DEPTH = 128,  // Power of 2
    parameter int unsigned N_FREE_PORTS   = 2,
    localparam int unsigned IDX_W         = $clog2(SLAB_CAP),
    localparam int unsigned RING_W        = $clog2(ERA_RING_DEPTH)
) (
    input  logic        clk,
    input  logic        rst_n,

    // Multi-Slot Allocation Request (1..4 slots in a single cycle)
    input  logic        alloc_req_i,
    input  logic [2:0]  alloc_cnt_i,   // 1..4
    output logic        alloc_grant_o,
    output logic [31:0] alloc_idx_o [0:3],

    // Multi-Port `CTL_ERA` Free Ingress (up to N_FREE_PORTS frees/cycle)
    input  logic [N_FREE_PORTS-1:0] free_valid_i,
    input  logic [31:0]             free_idx_i [0:N_FREE_PORTS-1],
    output logic                    free_ready_o,

    // Observable ABA Head & Exact Conservation Telemetry
    output aba_ptr_t    aba_head_o,
    output logic [31:0] bump_ptr_o,
    output logic [31:0] live_cnt_o,
    output logic [31:0] freelist_cnt_o,
    output logic [31:0] era_ring_cnt_o,
    output logic [31:0] peak_live_o,
    output logic        leak_free_o
);

    // -------------------------------------------------------------------------
    // Hardware Storage: Free-List Stack + `CTL_ERA` Ingress Ring
    // -------------------------------------------------------------------------
    logic [31:0] freelist_mem [0:SLAB_CAP-1];
    logic [31:0] era_ring_mem [0:ERA_RING_DEPTH-1];

    aba_ptr_t         aba_head_q;
    logic [31:0]      fl_sp_q;          // Free-list stack pointer (exact count in free-list)
    logic [31:0]      bump_ptr_q;       // 128B (4-slot) aligned bump pointer
    logic [31:0]      live_cnt_q;       // Currently allocated live slots
    logic [31:0]      peak_live_q;

    logic [RING_W-1:0] ring_head_q;
    logic [RING_W-1:0] ring_tail_q;
    logic [31:0]       ring_cnt_q;

    // Derived availability
    logic [31:0] unbumped_slots_c;
    logic        can_alloc_from_fl_c;
    logic        can_alloc_from_bump_c;
    logic        grant_c;
    logic [2:0]  req_n_c;

    assign unbumped_slots_c      = SLAB_CAP[31:0] - bump_ptr_q;
    assign req_n_c               = (alloc_cnt_i > 3'd4) ? 3'd4 : alloc_cnt_i;
    assign can_alloc_from_fl_c   = (fl_sp_q >= {29'd0, req_n_c});
    assign can_alloc_from_bump_c = (unbumped_slots_c >= 32'd4); // 128B (4-slot) chunk
    assign grant_c               = alloc_req_i && (req_n_c != 3'd0) &&
                                   (can_alloc_from_fl_c || can_alloc_from_bump_c);

    assign alloc_grant_o  = grant_c;
    assign free_ready_o   = (ring_cnt_q + N_FREE_PORTS[31:0] <= ERA_RING_DEPTH[31:0]);
    assign aba_head_o     = aba_head_q;
    assign bump_ptr_o     = bump_ptr_q;
    assign live_cnt_o     = live_cnt_q;
    assign freelist_cnt_o = fl_sp_q;
    assign era_ring_cnt_o = ring_cnt_q;
    assign peak_live_o    = peak_live_q;
    assign leak_free_o    = (live_cnt_q == 32'd0);

    // Combinational output of allocated slot indices
    always_comb begin
        for (int i = 0; i < 4; i++) begin
            alloc_idx_o[i] = NULL_IDX;
        end
        if (grant_c) begin
            if (can_alloc_from_fl_c) begin
                for (int i = 0; i < 4; i++) begin
                    if (i < req_n_c) begin
                        alloc_idx_o[i] = freelist_mem[fl_sp_q - 32'd1 - i[31:0]];
                    end
                end
            end else begin
                // 128B aligned 4-slot chunk from bump-slab
                for (int i = 0; i < 4; i++) begin
                    if (i < req_n_c) begin
                        alloc_idx_o[i] = bump_ptr_q + i[31:0];
                    end
                end
            end
        end
    end

    // Sequential State Update (Strictly Zero-Leak Conserving Every Single Cycle!)
    always_ff @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            aba_head_q.aba_tag  <= 32'd1;
            aba_head_q.slot_idx <= NULL_IDX;
            fl_sp_q             <= 32'd0;
            bump_ptr_q          <= 32'd0;
            live_cnt_q          <= 32'd0;
            peak_live_q         <= 32'd0;
            ring_head_q         <= '0;
            ring_tail_q         <= '0;
            ring_cnt_q          <= 32'd0;
        end else begin
            logic [31:0] next_fl_sp;
            logic [31:0] next_bump;
            logic [31:0] next_live;
            logic [31:0] next_ring_cnt;
            logic [RING_W-1:0] next_rhead;
            logic [RING_W-1:0] next_rtail;
            aba_ptr_t    next_aba;
            logic [31:0] frees_pushed;

            next_fl_sp    = fl_sp_q;
            next_bump     = bump_ptr_q;
            next_live     = live_cnt_q;
            next_ring_cnt = ring_cnt_q;
            next_rhead    = ring_head_q;
            next_rtail    = ring_tail_q;
            next_aba      = aba_head_q;
            frees_pushed  = 32'd0;

            // 1) Process allocation grant
            if (grant_c) begin
                if (can_alloc_from_fl_c) begin
                    next_fl_sp       = next_fl_sp - {29'd0, req_n_c};
                    next_aba.aba_tag = next_aba.aba_tag + 32'd1;
                    next_aba.slot_idx = (next_fl_sp == 32'd0)
                                        ? NULL_IDX
                                        : freelist_mem[next_fl_sp - 32'd1];
                end else begin
                    // Allocate 128B (4-slot) chunk; return unused tail (4 - req_n_c) to free-list
                    next_bump = next_bump + 32'd4;
                    for (int t = 0; t < 4; t++) begin
                        if (t >= req_n_c) begin
                            freelist_mem[next_fl_sp] <= bump_ptr_q + t[31:0];
                            next_fl_sp = next_fl_sp + 32'd1;
                            next_aba.aba_tag  = next_aba.aba_tag + 32'd1;
                            next_aba.slot_idx = bump_ptr_q + t[31:0];
                        end
                    end
                end
                next_live = next_live + {29'd0, req_n_c};
            end

            // 2) Drain 1 entry per cycle from `CTL_ERA` ring onto ABA free-list (when not bumping tail)
            if ((next_ring_cnt != 32'd0) && (!grant_c || can_alloc_from_fl_c)) begin
                logic [31:0] reclaimed_idx;
                reclaimed_idx            = era_ring_mem[next_rhead];
                freelist_mem[next_fl_sp] <= reclaimed_idx;
                next_fl_sp               = next_fl_sp + 32'd1;
                next_rhead               = next_rhead + 1'b1;
                next_ring_cnt            = next_ring_cnt - 32'd1;
                next_aba.aba_tag         = next_aba.aba_tag + 32'd1;
                next_aba.slot_idx        = reclaimed_idx;
            end

            // 3) Absorb incoming `CTL_ERA` free ports into ring
            if (free_ready_o) begin
                for (int p = 0; p < N_FREE_PORTS; p++) begin
                    if (free_valid_i[p]) begin
                        era_ring_mem[next_rtail] <= free_idx_i[p];
                        next_rtail    = next_rtail + 1'b1;
                        next_ring_cnt = next_ring_cnt + 32'd1;
                        frees_pushed  = frees_pushed + 32'd1;
                    end
                end
                next_live = next_live - frees_pushed;
            end

            fl_sp_q     <= next_fl_sp;
            bump_ptr_q  <= next_bump;
            live_cnt_q  <= next_live;
            ring_head_q <= next_rhead;
            ring_tail_q <= next_rtail;
            ring_cnt_q  <= next_ring_cnt;
            aba_head_q  <= next_aba;
            if (next_live > peak_live_q) begin
                peak_live_q <= next_live;
            end
        end
    end

    // -------------------------------------------------------------------------
    // SystemVerilog Assertions (SVA) -- Zero-Leak Conservation & ABA Monotonicity
    // -------------------------------------------------------------------------
`ifndef SYNTHESIS
    // Exact hardware slot conservation every single clock cycle:
    //   live + freelist + era_ring + unbumped == SLAB_CAP
    property p_exact_slot_conservation;
        @(posedge clk) disable iff (!rst_n)
        (live_cnt_q + fl_sp_q + ring_cnt_q + (SLAB_CAP[31:0] - bump_ptr_q)) == SLAB_CAP[31:0];
    endproperty
    assert property (p_exact_slot_conservation);

    // 128B (4-slot) bump pointer alignment invariant
    property p_bump_128b_aligned;
        @(posedge clk) disable iff (!rst_n)
        (bump_ptr_q[1:0] == 2'b00) && (bump_ptr_q <= SLAB_CAP[31:0]);
    endproperty
    assert property (p_bump_128b_aligned);

    // Strict ABA generation tag monotonicity (immune to ABA corruption!)
    property p_aba_tag_monotonic;
        @(posedge clk) disable iff (!rst_n)
        (aba_head_q.aba_tag >= $past(aba_head_q.aba_tag));
    endproperty
    assert property (p_aba_tag_monotonic);
`endif

endmodule : in4in_ctl_era_freelist
