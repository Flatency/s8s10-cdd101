// =============================================================================
// Candidate 101 (`s8s10-cdd101`) -- Sprint 29 Track 29L
// `in4in_pkg.sv`: Synthesizable IEEE 1800-2017 SystemVerilog ABI Package
//   - Bit-exact 256-bit (32B) `node_slab_t` matching `in4in_gpu_slab_rs::L0Slot`
//   - 64-bit ABA tagged handle `aba_ptr_t` (`aba_tag[31:0] | slot_idx[31:0]`)
//   - Bit-exact 256-bit (32B) `ctl_msg_t` matching `in4in_gpu_slab_rs::IOMsg`
//   - S8S10 10-tag core opcodes + control/wait tags & Layer-0 rule enums
// =============================================================================

package in4in_pkg;

    // -------------------------------------------------------------------------
    // Core ABI Widths & Constants
    // -------------------------------------------------------------------------
    localparam int unsigned NODE_SLAB_BITS = 256; // 32 bytes
    localparam int unsigned ABA_PTR_BITS   = 64;  // 8 bytes
    localparam int unsigned CTL_MSG_BITS   = 256; // 32 bytes
    localparam int unsigned ACTIVE_PAIR_BITS = 64;

    localparam logic [31:0] EP_UNLINKED  = 32'd0;
    localparam logic [31:0] EP_ROOT      = 32'd1;
    localparam logic [31:0] EP_SOCK_BASE = 32'd2;
    localparam logic [31:0] NULL_IDX     = 32'hFFFF_FFFF;

    // `node_slab_t.tag_flags` bit flags (exact parity with `layer0.rs`)
    localparam logic [31:0] L0_FLAG_POS       = 32'h0000_0010; // bit 4
    localparam logic [31:0] L0_FLAG_LIVE      = 32'h0000_0020; // bit 5
    localparam logic [31:0] L0_FLAG_NON_ID_BK = 32'h0000_0040; // bit 6
    localparam logic [31:0] L0_FLAG_DUP_SOLO  = 32'h0000_0080; // bit 7

    // Immortal Layer-1 Rope handles
    localparam logic [31:0] ROPE_ID       = 32'd0;
    localparam logic [31:0] ROPE_X0       = 32'd1;
    localparam logic [31:0] ROPE_DEL0_FWD = 32'd2;

    // -------------------------------------------------------------------------
    // S8S10 10-Tag Core Opcodes + Hardware Wait/Control Tags (4-bit)
    // -------------------------------------------------------------------------
    typedef enum logic [3:0] {
        TAG_FREE       = 4'd0,
        // 10 Core S8S10 Opcodes (1..10):
        TAG_LAM        = 4'd1,
        TAG_APP        = 4'd2,
        TAG_LAPP       = 4'd3,
        TAG_FRC        = 4'd4,
        TAG_NFRC_POS   = 4'd5,
        TAG_NFRC_NEG   = 4'd6,
        TAG_ERA_POS    = 4'd7,
        TAG_ERA_NEG    = 4'd8,
        TAG_DUP_POS    = 4'd9,
        TAG_DUP_NEG    = 4'd10,
        // Bookkeeping Manager / Async CTL_IO Wait / ClosedBox (11..15):
        TAG_MGR_POS    = 4'd11,
        TAG_MGR_NEG    = 4'd12,
        TAG_WAIT_BETA  = 4'd13,
        TAG_WAIT_PAIR  = 4'd14,
        TAG_CLOSED_BOX = 4'd15
    } s8s10_tag_e;

    // Layer-0 Active-Pair Rewrite Rule Classification (4-bit)
    typedef enum logic [3:0] {
        RULE_NONE          = 4'd0,
        RULE_LAM_APP       = 4'd1,
        RULE_DUP_LAM       = 4'd2,
        RULE_DUP_APP       = 4'd3,
        RULE_DUP_DUP_ANNIH = 4'd4,
        RULE_DUP_DUP_COMM  = 4'd5,
        RULE_DUP_DUP_IO    = 4'd6,
        RULE_ERA_ANY       = 4'd7,
        RULE_LAPP_ANY      = 4'd8,
        RULE_FRC_NFRC      = 4'd9
    } rule_op_e;

    // S8S-IO Message Opcodes (exact parity with `slab.rs`)
    typedef enum logic [31:0] {
        IO_OP_EMPTY     = 32'd0,
        IO_OP_PAIR_REQ  = 32'd1,
        IO_OP_BETA_REQ  = 32'd2,
        IO_OP_ACK_TRUE  = 32'd3,
        IO_OP_ACK_FALSE = 32'd4,
        IO_OP_SHUTDOWN  = 32'd5
    } ctl_io_op_e;

    // -------------------------------------------------------------------------
    // Bit-Packed 256-bit (32B) `node_slab_t` (Exact `L0Slot` Parity)
    // Total width = 8 * 32 = 256 bits (32 bytes, 4 nodes per 128B cache line)
    // -------------------------------------------------------------------------
    typedef struct packed {
        logic [31:0] tag_flags;  // word 0 (@0B):  [3:0] tag, [4] pos, [5] live, [6] non_id_bk, [7] solo
        logic [31:0] port0;      // word 1 (@4B):  principal port endpoint
        logic [31:0] port1;      // word 2 (@8B):  aux port 1 endpoint
        logic [31:0] port2;      // word 3 (@12B): aux port 2 endpoint
        logic [31:0] bk_handle;  // word 4 (@16B): lazy L0BkSlot index (0 = identity)
        logic [31:0] aux;        // word 5 (@20B): dup label / wait port 4
        logic [31:0] aux2;       // word 6 (@24B): Layer-1 rope handle
        logic [31:0] meta;       // word 7 (@28B): live ABA gen tag (>=1) or free-list next_idx
    } node_slab_t;

    // -------------------------------------------------------------------------
    // Bit-Packed 64-bit ABA Tagged Pointer Handle (`aba_ptr_t`)
    // -------------------------------------------------------------------------
    typedef struct packed {
        logic [31:0] aba_tag;    // [63:32] monotonic generation counter
        logic [31:0] slot_idx;   // [31:0]  slab index (`NULL_IDX` = empty)
    } aba_ptr_t;

    // -------------------------------------------------------------------------
    // Bit-Packed 256-bit (32B) S8S-IO Control Message (`ctl_msg_t`)
    // Exact parity with `slab::IOMsg`
    // -------------------------------------------------------------------------
    typedef struct packed {
        logic [31:0] op_flags;   // word 0 (@0B):  ctl_io_op_e
        logic [31:0] wait_slot;  // word 1 (@4B):  L0 WAIT_PAIR / WAIT_BETA slot index
        logic [31:0] arg0_rope;  // word 2 (@8B):  Layer-1 Rope handle A
        logic [31:0] arg1_rope;  // word 3 (@12B): Layer-1 Rope handle B
        logic [31:0] epoch_seq;  // word 4 (@16B): monotonic IO sequence / epoch
        logic [31:0] src_lane;   // word 5 (@20B): originating PE ID
        logic [31:0] aux0;       // word 6 (@24B): optional checksum / payload
        logic [31:0] aux1;       // word 7 (@28B): optional checksum / payload
    } ctl_msg_t;

    // -------------------------------------------------------------------------
    // Bit-Packed 64-bit Active Pair Descriptor (`active_pair_t`)
    // -------------------------------------------------------------------------
    typedef struct packed {
        logic [31:0] pos_id;
        logic [31:0] neg_id;
    } active_pair_t;

    // -------------------------------------------------------------------------
    // Pure Combinational Endpoint & Tag Helper Functions
    // -------------------------------------------------------------------------
    function automatic logic [31:0] ep_port(input logic [31:0] nid, input logic [2:0] slot);
        return ((nid + 32'd1) << 3) | {29'd0, slot};
    endfunction

    function automatic logic ep_is_port(input logic [31:0] ep);
        return (ep >= 32'd8);
    endfunction

    function automatic logic [31:0] ep_node(input logic [31:0] ep);
        return (ep >> 3) - 32'd1;
    endfunction

    function automatic logic [2:0] ep_slot(input logic [31:0] ep);
        return ep[2:0];
    endfunction

    function automatic s8s10_tag_e get_tag(input logic [31:0] tf);
        return s8s10_tag_e'(tf[3:0]);
    endfunction

    function automatic logic tag_is_pos(input s8s10_tag_e t);
        case (t)
            TAG_LAM,
            TAG_LAPP,
            TAG_NFRC_POS,
            TAG_ERA_POS,
            TAG_DUP_POS,
            TAG_MGR_POS,
            TAG_CLOSED_BOX: return 1'b1;
            default:        return 1'b0;
        endcase
    endfunction

    function automatic logic [2:0] tag_aux_arity(input s8s10_tag_e t);
        case (t)
            TAG_FREE, TAG_ERA_POS, TAG_ERA_NEG, TAG_CLOSED_BOX:
                return 3'd0;
            TAG_FRC, TAG_NFRC_POS, TAG_NFRC_NEG, TAG_MGR_POS, TAG_MGR_NEG:
                return 3'd1;
            TAG_WAIT_BETA, TAG_WAIT_PAIR:
                return 3'd4;
            default:
                return 3'd2;
        endcase
    endfunction

    function automatic logic [31:0] make_tag_flags(input s8s10_tag_e t, input logic non_id_bk);
        logic [31:0] tf;
        tf = {28'd0, t} | L0_FLAG_LIVE;
        if (tag_is_pos(t)) begin
            tf = tf | L0_FLAG_POS;
        end
        if (non_id_bk) begin
            tf = tf | L0_FLAG_NON_ID_BK;
        end
        return tf;
    endfunction

endpackage : in4in_pkg
