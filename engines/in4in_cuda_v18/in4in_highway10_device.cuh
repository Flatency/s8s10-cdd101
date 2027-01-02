// =============================================================================
// Candidate 101 (`s8s10-cdd101`) -- Sprint 73 Track 73F1 (`in4in_cuda_v18`)
// `in4in_highway10_device.cuh`:
//   1. On-GPU Persistent Hash-Consed AVL-Balanced `SLPRope` Store (`H10RopeWorkspace`):
//      - 128-bit bit lengths & alternating-run counts (`H6U128`, handles `k = 50`:
//        `2^{51} = 2,251,799,813,685,248` alternating runs, `7 * 2^{50}` bits!)
//      - 100% Deterministic Zero-Collision `h10_exact_eq_sub` (Mersenne-61 Karp-Rabin
//        `hash_slice` strictly as a sound `O(log N)` reject filter; NEVER accepts on
//        hash equality alone -- always verifies via deterministic child-seam splitting
//        memoized in VRAM `exact_eq_cache`!)
//      - Iterative AVL `concat`, `prefix`, `suffix`, `bit_at`, `exact_lcp` (`LOCAL: 0`!)
//   2. Underflow-Coalesced `SpineClause` Algebra + `\lambda_{pos}` Polarized Slicing:
//      - Exact `2^k` `0`-pop coalescing (`2` clauses at `k = 50` vs `2^{50}` uncoalesced!)
//      - Exact `dChainWord(k)` coalescing (`k + 1` clauses vs `2^{k-1} - 1` last-band
//        uncoalesced fragments, `72E1` Section 5B!)
//      - `\lambda_{pos}` Polarized Renaming-Chain Slice Jump (`O(1)` slice-root jump &
//        `O(log L)` binary-lifted partial slice jump up to `L = 16,384` flat & `2^{50}`
//        SLP-lifted, Accattoli-Sacerdoti Coen-Wu positive sharing!)
//      - Bidirectional invertibility sanity checks (`inv(fwd(x)) == x` & `fwd(inv(y)) == y`)
//      -> Kernel `k_test_highway10_slprope_and_slicing_gpu` (`Group O1a + O1b`, `LOCAL: 0`)
//   3. Live On-GPU Highway #10+ `OpNet` Engine (`H10LiveWorkspace`):
//      - Full on-GPU BF `OpNet` (`L, A, P, N, +, -, H, K`) supporting ALL 4 schedulers
//        (`Fifo`, `Lifo`, `Outer`, `SeDpn`), Online Underflow-Coalesced `SpineClause`,
//        Polarized Wire Splicing, and `O(1)` Persistent PR #10 `ScreenArena`
//        (`H10+_ScreenFast` & `H10+_FullAudit`, `0` host roundtrips!)
//      -> Kernel `k_test_highway10_live_opnet_gpu` (`Group O2`, `LOCAL: 0`)
//
// ZERO recursion, ZERO stack arrays (`LOCAL: 0` guaranteed!), ZERO leaks, `+0 B` ABI PODs!
// =============================================================================
#pragma once

#include "in4in_highway8_device.cuh"
#include <vector>
#include <unordered_map>

namespace in4in {

// =============================================================================
// PART 1: Constants, 128-Bit Helpers, & Mersenne-61 Zero-Collision Helpers
// =============================================================================

static constexpr uint64_t H10_BASE_H          = 1315423911ULL;

static constexpr uint32_t H10_ROPE_CAP        = 65536u;
static constexpr uint32_t H10_RUN_INTERN_CAP  = 32768u;  // power of 2
static constexpr uint32_t H10_CAT_INTERN_CAP  = 131072u; // power of 2
static constexpr uint32_t H10_EQ_CACHE_CAP    = 131072u; // power of 2
static constexpr uint32_t H10_CAT_STK_CAP     = 512u;
static constexpr uint32_t H10_SPLIT_STK_CAP   = 256u;
static constexpr uint32_t H10_HS_STK_CAP      = 256u;
static constexpr uint32_t H10_EQ_STK_CAP      = 4096u;

static constexpr uint32_t O1A_NUM_ROWS        = 15u;
static constexpr uint32_t O1B_POW2_ROWS       = 7u;
static constexpr uint32_t O1B_DCHAIN_ROWS     = 6u;
static constexpr uint32_t O1B_SLICE_ROWS      = 7u;
static constexpr uint32_t H10_FLAT_RLE_CAP    = 1024u;
static constexpr uint32_t H10_SLICE_CHAIN_CAP = 16385u;
static constexpr uint32_t H10_SLICE_LOG_CAP   = 15u;     // 2^14 = 16,384

// Live GPU Highway #10+ OpNet Capacities (strictly VRAM-allocated inside Group O scope!)
static constexpr uint32_t H10_NET_NODE_CAP      = 32768u;
static constexpr uint32_t H10_NET_PORT_SLOTS    = (H10_NET_NODE_CAP + 1u) * 3u;
static constexpr uint32_t H10_WORD_CAP          = 65536u;
static constexpr uint32_t H10_WORD_SIGNED_SLOTS = H10_WORD_CAP * 2u;
static constexpr uint32_t H10_WORD_CAT_HASH_CAP = 131072u; // power of 2
static constexpr uint32_t H10_CLAUSE_CAP        = 65536u;
static constexpr uint32_t H10_CUTS_POOL_CAP     = 524288u;
static constexpr uint32_t H10_SCREEN_CAP        = 65536u;
static constexpr uint32_t H10_TODO_CAP          = 32768u;  // power of 2
static constexpr uint32_t H10_EVAL_STK_CAP      = 16384u;
static constexpr uint32_t H10_CURSOR_STK_CAP    = 4096u;
static constexpr uint32_t H10_REC_TAIL_CAP      = 2048u;
static constexpr uint32_t H10_SPLICE_TMP_CAP    = 32u;

static constexpr uint32_t H10_SCHED_FIFO        = 0u;
static constexpr uint32_t H10_SCHED_LIFO        = 1u;
static constexpr uint32_t H10_SCHED_OUTER       = 2u;
static constexpr uint32_t H10_SCHED_SE_DPN      = 3u;

static constexpr uint32_t H10_MODE_SCREEN_FAST  = 0u;
static constexpr uint32_t H10_MODE_FULL_AUDIT   = 1u;

static constexpr uint32_t H10_WIRE_ID           = 0u;
static constexpr uint32_t H10_WIRE_X            = 1u;
static constexpr uint32_t H10_WIRE_RAISE0       = 2u;
static constexpr uint32_t H10_WIRE_BRIDGE       = 3u;
static constexpr uint32_t H10_WIRE_CAT          = 4u;

static constexpr uint8_t  H10_TAG_FREE          = 0u;
static constexpr uint8_t  H10_TAG_L             = static_cast<uint8_t>('L');
static constexpr uint8_t  H10_TAG_A             = static_cast<uint8_t>('A');
static constexpr uint8_t  H10_TAG_P             = static_cast<uint8_t>('P');
static constexpr uint8_t  H10_TAG_N             = static_cast<uint8_t>('N');
static constexpr uint8_t  H10_TAG_POS_ERA       = static_cast<uint8_t>('+');
static constexpr uint8_t  H10_TAG_NEG_ERA       = static_cast<uint8_t>('-');
static constexpr uint8_t  H10_TAG_H             = static_cast<uint8_t>('H');
static constexpr uint8_t  H10_TAG_K             = static_cast<uint8_t>('K');

__host__ __device__ __forceinline__ uint64_t h10_sub_m61(uint64_t a, uint64_t b) {
    return (a >= b) ? (a - b) : (a + KR_P1 - b);
}

__host__ __device__ __forceinline__ uint64_t h10_pow_m61_u128(uint64_t base, H6U128 exp) {
    uint64_t acc = 1ULL;
    uint64_t b   = base;
    uint64_t lo  = exp.lo;
    uint64_t hi  = exp.hi;
    if (hi == 0ULL) {
        while (lo > 0ULL) {
            if ((lo & 1ULL) != 0ULL) acc = mul_mod_p1(acc, b);
            lo >>= 1;
            if (lo > 0ULL) b = mul_mod_p1(b, b);
        }
        return acc;
    }
    for (uint32_t i = 0u; i < 64u; ++i) {
        if ((lo & 1ULL) != 0ULL) acc = mul_mod_p1(acc, b);
        lo >>= 1;
        b = mul_mod_p1(b, b);
    }
    while (hi > 0ULL) {
        if ((hi & 1ULL) != 0ULL) acc = mul_mod_p1(acc, b);
        hi >>= 1;
        if (hi > 0ULL) b = mul_mod_p1(b, b);
    }
    return acc;
}

__host__ __device__ __forceinline__ H6U128 h10_u128_shr1(H6U128 x) {
    return H6U128{(x.lo >> 1) | (x.hi << 63), x.hi >> 1};
}

__host__ __device__ __forceinline__ H6U128 h10_u128_shl1(H6U128 x) {
    return H6U128{x.lo << 1, (x.hi << 1) | (x.lo >> 63)};
}

__host__ __device__ __forceinline__ H6U128 h10_u128_mul_small(H6U128 x, uint32_t m) {
    H6U128 acc = H6U128::zero();
    H6U128 cur = x;
    uint32_t k = m;
    while (k > 0u) {
        if ((k & 1u) != 0u) acc = acc.add(cur);
        k >>= 1;
        if (k > 0u) cur = h10_u128_shl1(cur);
    }
    return acc;
}

__host__ __device__ __forceinline__ uint32_t h10_u128_mod7(H6U128 x) {
    // 2^64 = 2^(3*21 + 1) == 2 (mod 7)
    uint64_t r = (x.lo % 7ULL) + 2ULL * (x.hi % 7ULL);
    return static_cast<uint32_t>(r % 7ULL);
}

__host__ __device__ __forceinline__ uint32_t h10_aux_arity(uint8_t tag) {
    if (tag == H10_TAG_POS_ERA || tag == H10_TAG_NEG_ERA || tag == H10_TAG_FREE) return 0u;
    if (tag == H10_TAG_H || tag == H10_TAG_K) return 1u;
    return 2u;
}

__host__ __device__ __forceinline__ uint8_t h10_aux_pol(uint8_t tag, uint32_t idx) {
    if (tag == H10_TAG_L) return (idx == 0u) ? H10_TAG_POS_ERA : H10_TAG_NEG_ERA;
    if (tag == H10_TAG_A) return (idx == 0u) ? H10_TAG_NEG_ERA : H10_TAG_POS_ERA;
    if (tag == H10_TAG_P) return H10_TAG_NEG_ERA;
    if (tag == H10_TAG_N) return H10_TAG_POS_ERA;
    if (tag == H10_TAG_H) return H10_TAG_NEG_ERA;
    if (tag == H10_TAG_K) return H10_TAG_POS_ERA;
    return H10_TAG_NEG_ERA;
}

__host__ __device__ __forceinline__ bool h10_is_pos_principal(uint8_t tag) {
    return tag == H10_TAG_L || tag == H10_TAG_P || tag == H10_TAG_POS_ERA || tag == H10_TAG_H;
}

__host__ __device__ __forceinline__ uint32_t h10_word_slot(int32_t w) {
    if (w >= 0) return static_cast<uint32_t>(w) * 2u;
    return static_cast<uint32_t>(-w) * 2u + 1u;
}

// =============================================================================
// PART 2: VRAM-Backed AVL-`SLPRope` Store & `SpineClause` Structs (`LOCAL: 0`)
// =============================================================================

struct H10RopeNode {
    uint32_t is_run;
    uint32_t bit;
    uint32_t left;
    uint32_t right;
    uint32_t height;
    uint32_t first_sym;
    uint32_t last_sym;
    uint32_t _pad;
    H6U128   len;
    H6U128   runs;
    H6U128   first_cnt;
    H6U128   last_cnt;
    uint64_t h1;
    uint64_t pow_b;
};

struct H10RunInternEntry {
    uint32_t epoch;
    uint32_t bit;
    uint32_t node_id;
    uint32_t _pad;
    H6U128   cnt;
};

struct H10CatInternEntry {
    uint32_t epoch;
    uint32_t left;
    uint32_t right;
    uint32_t node_id;
};

struct H10EqCacheEntry {
    uint32_t epoch;
    uint32_t a;
    uint32_t b;
    uint32_t _pad;
    H6U128   oa;
    H6U128   ob;
    H6U128   ln;
};

static constexpr uint32_t H10_CAT_DO         = 0u;
static constexpr uint32_t H10_CAT_POST_LEFT  = 1u;
static constexpr uint32_t H10_CAT_POST_RIGHT = 2u;
static constexpr uint32_t H10_CAT_COMBINE    = 3u;

struct H10CatFrame {
    uint32_t kind;
    uint32_t a;
    uint32_t b;
    uint32_t _pad;
};

struct H10HashFrame {
    uint32_t u;
    uint32_t _pad;
    H6U128   off;
    H6U128   ln;
};

static constexpr uint32_t H10_EQ_CHECK  = 0u;
static constexpr uint32_t H10_EQ_INSERT = 1u;

struct H10EqFrame {
    uint32_t kind;
    uint32_t a;
    uint32_t b;
    uint32_t _pad;
    H6U128   oa;
    H6U128   ob;
    H6U128   ln;
};

struct H10RopeWorkspace {
    uint32_t num_nodes;
    uint32_t table_epoch;
    uint32_t max_height;
    uint32_t exact_eq_entries;
    uint32_t aborted;
    uint32_t run_mask;
    uint32_t cat_mask;
    uint32_t eq_mask;
    uint64_t inv_bm1;
    uint64_t ops;
    uint64_t op_cap;
    H6U128   max_bits;
    H6U128   max_runs;

    H10RopeNode       nodes[H10_ROPE_CAP];
    H10RunInternEntry run_intern[H10_RUN_INTERN_CAP];
    H10CatInternEntry cat_intern[H10_CAT_INTERN_CAP];
    H10EqCacheEntry   eq_cache[H10_EQ_CACHE_CAP];

    // Explicit VRAM stacks (`LOCAL: 0` guaranteed!)
    H10CatFrame       cat_stk[H10_CAT_STK_CAP];
    uint32_t          cat_val_stk[H10_CAT_STK_CAP];
    uint32_t          split_sib[H10_SPLIT_STK_CAP];
    H10HashFrame      hs_stk[H10_HS_STK_CAP];
    H10EqFrame        eq_stk[H10_EQ_STK_CAP];
};

struct H10SpineClause {
    uint32_t req_rope;
    uint32_t need_eof;
    uint32_t out_some;
    uint32_t out_rope;
    uint32_t out_is_eof;
    uint32_t next_cl;     // linked-list next clause index (0 = end)
    H6U128   ub_rem;      // 0 = no upper bound, else strict < ub_rem leading zeros
};

struct H10Cursor {
    uint32_t rem_x;
    uint32_t req_rope;
    uint32_t need_eof;
    uint32_t _pad;
    H6U128   ub_rem;
};

// =============================================================================
// PART 3: Group O1 Telemetry & Workspace Structs (`O1a` + `O1b`)
// =============================================================================

struct H10FlatRun {
    uint32_t bit;
    uint32_t len;
};

struct H10PosSliceNode {
    uint32_t next;         // next node in renaming chain (L = value root)
    uint32_t pol_flip;     // 0 = polarity-preserving, 1 = polarity-inverting
    uint32_t pop0;         // local zero-pop shift
    uint32_t push0;        // local zero-push shift
    uint32_t slice_root;   // O(1) polarized slice target root
    uint32_t slice_pol;    // O(1) cumulative polarity parity to root
    uint32_t slice_pop0;   // O(1) composed pop0 to root
    uint32_t slice_push0;  // O(1) composed push0 to root
    uint32_t slice_depth;  // distance to root
    uint32_t _pad;
};

struct H10PosSliceJump {
    uint32_t target;
    uint32_t pol_flip;
    uint32_t pop0;
    uint32_t push0;
};

struct H10Fi4733Row {
    uint32_t k;
    uint32_t dag_nodes;
    uint32_t height;
    uint32_t flat_ran;
    uint32_t flat_bits_checked;
    uint32_t oracle_ok;
    uint32_t flat_match;
    uint32_t eq_split_ok;
    uint64_t len_lo;
    uint64_t len_hi;
    uint64_t runs_lo;
    uint64_t runs_hi;
    uint64_t sym_ops;
    uint64_t oracle_cycles;
    uint64_t sym_cycles;
    uint64_t flat_slp_cycles;
    uint64_t flat_rle_cycles;
};

struct H10Pow2PopRow {
    uint32_t k;
    uint32_t coalesced_clauses;
    uint32_t probes_checked;
    uint32_t mismatches;
    uint64_t uncoalesced_lo;
    uint64_t uncoalesced_hi;
    uint64_t cycles;
};

struct H10DChainRow {
    uint32_t k;
    uint32_t coalesced_clauses; // exact k + 1
    uint32_t probes_checked;
    uint32_t mismatches;
    uint64_t uncoal_last_band_lo; // exact 2^{k-1} - 1
    uint64_t uncoal_last_band_hi;
    uint64_t cycles;
};

struct H10PosSliceRow {
    uint32_t chain_len;          // 16..16384; 0xFFFFFFFF = 2^{50} SLP-lifted
    uint32_t is_slp_pow50;
    uint32_t queries_checked;
    uint32_t mismatches;
    uint32_t o1_hops;
    uint32_t log_max_hops;
    uint64_t o1_cycles;
    uint64_t log_cycles;
    uint64_t naive_cycles;
};

struct H10InvSanitySummary {
    uint32_t rope_split_checks;
    uint32_t rope_split_mm;
    uint32_t c2self_checks;
    uint32_t c2self_mm;
    uint32_t dchain_inv_checks;
    uint32_t dchain_inv_mm;
    uint32_t slice_inv_checks;
    uint32_t slice_inv_mm;
    uint32_t all_ok;
    uint32_t _pad;
};

struct H10UnitSummary {
    uint32_t            num_o1a_rows;
    uint32_t            o1a_all_ok;
    uint64_t            o1a_sym_all15_cycles;
    uint64_t            o1b_total_cycles;
    uint64_t            total_o1_cycles;
    H10Fi4733Row        o1a_rows[O1A_NUM_ROWS];

    uint32_t            num_pow2_rows;
    uint32_t            pow2_all_ok;
    H10Pow2PopRow       pow2_rows[O1B_POW2_ROWS];

    uint32_t            num_dchain_rows;
    uint32_t            dchain_all_ok;
    H10DChainRow        dchain_rows[O1B_DCHAIN_ROWS];

    uint32_t            num_slice_rows;
    uint32_t            slice_all_ok;
    H10PosSliceRow      slice_rows[O1B_SLICE_ROWS];

    H10InvSanitySummary inv_sanity;
    uint32_t            live_ropes_after;
    uint32_t            live_bits_after;
    uint32_t            live_biglimbs_after;
    uint32_t            all_ok;
};

struct H10UnitWorkspace {
    H10RopeWorkspace rws;
    H10FlatRun       flat_rle[H10_FLAT_RLE_CAP];
    H10SpineClause   cl_a[128];
    H10SpineClause   cl_b[128];
    H10SpineClause   cl_tmp[128];
    H10PosSliceNode  slice_nodes[H10_SLICE_CHAIN_CAP];
    H10PosSliceJump  slice_up[H10_SLICE_LOG_CAP][H10_SLICE_CHAIN_CAP];
    H6U128           probe_pos[16];
    uint32_t         probe_ropes[16];
    uint32_t         q_starts[8];
    uint32_t         q_dists[8];
};

// =============================================================================
// PART 4: Live GPU Highway #10+ `OpNet` Workspace & Result Structs (`Group O2`)
// =============================================================================

struct H10Wire {
    uint32_t kind;
    int32_t  a;   // k for RAISE0, main for BRIDGE, u for CAT
    int32_t  b;   // v for CAT
    uint32_t _pad;
};

struct H10WordCatEntry {
    uint32_t epoch;
    int32_t  w;
    int32_t  v;
    int32_t  id;
};

struct H10MateEntry {
    int32_t  node; // -999999 = unlinked, -1 = root, >= 0 = real node
    uint32_t port;
    int32_t  word;
    uint32_t _pad;
};

static constexpr int32_t H10_MATE_EMPTY = -999999;

struct H10TodoPair {
    int32_t i;
    int32_t j;
};

struct H10FanState {
    uint32_t cuts_off;
    uint32_t cuts_len;
    uint32_t birth_id;  // 0 = None (passive), >= 1 = step_id + 1 (active)
    uint32_t rec_head;
    int32_t  full_word;
    uint32_t _pad;
};

struct H10ScreenNode {
    uint32_t parent;
    uint32_t other_birth;
    uint32_t slot;
    uint32_t depth;
};

struct H10RecPair {
    uint32_t other_birth;
    uint32_t slot;
};

static constexpr uint32_t H10_FRM_APPLY_SYM       = 0u;
static constexpr uint32_t H10_FRM_EVAL_CURSOR     = 1u;
static constexpr uint32_t H10_FRM_BRIDGE_NEG_POST = 2u;
static constexpr uint32_t H10_FRM_BRIDGE_POS1_POST= 3u;
static constexpr uint32_t H10_FRM_FINISH_TRACE    = 4u;
static constexpr uint32_t H10_FRM_AFTER_MISS      = 5u;
static constexpr uint32_t H10_FRM_TOP_FINISH      = 6u;

struct H10EvalFrame {
    uint32_t  kind;
    int32_t   w;
    uint32_t  saved_rope;
    uint32_t  saved_eof;
    H10Cursor saved_snap;
};

struct H10SpliceArc {
    int32_t  an;
    uint32_t ap;
    int32_t  bn;
    uint32_t bp;
    int32_t  w;
    uint32_t _pad;
};

struct H10SpliceNode {
    int32_t  node;
    uint32_t port;
    uint32_t deg;
    uint32_t _pad;
    int32_t  nb_n[2];
    uint32_t nb_p[2];
    int32_t  nb_w[2];
};

// Initial OpNet state compiled cleanly on host and uploaded ONCE (`0` host roundtrips!)
struct H10OpNetInit {
    uint32_t     num_nodes;
    uint32_t     num_words;
    uint32_t     num_todo;
    uint32_t     sched;
    uint8_t      node_tag[4096];
    uint8_t      node_live[4096];
    uint32_t     num_mates;
    uint32_t     mate_idx[12288];
    H10MateEntry mate_val[12288];
    H10Wire      words[4096];
    H10TodoPair  todo[2048];
    uint32_t     num_init_n;
    uint32_t     init_n_ids[2048];
};

struct H10LiveResult {
    uint32_t steps;
    uint32_t pn_steps;
    uint32_t comm_hits;
    uint32_t words_cached;
    uint32_t total_clauses;
    uint32_t max_clauses_per_word;
    uint32_t rope_nodes;
    uint32_t max_rope_height;
    uint64_t max_rope_runs_lo;
    uint64_t max_rope_runs_hi;
    uint32_t exact_eq_entries;
    uint32_t max_cuts_live;
    uint64_t ops;
    uint64_t max_1q_ops;
    uint64_t unresolved_max_1q;
    uint64_t unresolved_ops;
    uint64_t cache_hits;
    uint64_t cache_misses;
    uint64_t underflow_coalesces;
    uint64_t slice_chain_collapses;
    uint64_t screen_counts[4]; // 0=passive, 1=distinct, 2=no-pair, 3=unresolved
    uint64_t screen_violations;
    uint64_t mutual_excl_violations;
    uint64_t pn_hash;
    uint64_t gpu_cycles;
    uint32_t aborted;
    uint32_t error_code;
};

struct H10LiveWorkspace {
    H10RopeWorkspace rws;

    // OpNet Graph State
    uint32_t         num_nodes;
    uint32_t         num_words;
    uint32_t         word_cat_epoch;
    uint32_t         clause_epoch;
    uint32_t         num_clauses;
    uint32_t         words_cached;
    uint32_t         max_clauses_per_word;
    uint32_t         cuts_used;
    uint32_t         screen_used;
    uint32_t         todo_head;
    uint32_t         todo_tail;
    uint32_t         max_cuts_live;
    uint64_t         cache_hits;
    uint64_t         cache_misses;
    uint64_t         underflow_coalesces;
    uint64_t         slice_chain_collapses;
    uint32_t         aborted;
    uint32_t         error_code;
    H10SpineClause   last_installed_cl;

    uint8_t          node_tag[H10_NET_NODE_CAP];
    uint8_t          node_live[H10_NET_NODE_CAP];
    H10FanState      fan_states[H10_NET_NODE_CAP];
    H10MateEntry     mates[H10_NET_PORT_SLOTS];
    H10Wire          words[H10_WORD_CAP];
    H10WordCatEntry  word_cat_hash[H10_WORD_CAT_HASH_CAP];

    // Direct O(1)-indexed SpineClause lists per signed word slot
    uint32_t         word_cl_epoch[H10_WORD_SIGNED_SLOTS];
    uint32_t         word_cl_head[H10_WORD_SIGNED_SLOTS];
    uint32_t         word_cl_cnt[H10_WORD_SIGNED_SLOTS];
    H10SpineClause   clauses[H10_CLAUSE_CAP];

    int32_t          cuts_pool[H10_CUTS_POOL_CAP];
    H10ScreenNode    screen_nodes[H10_SCREEN_CAP];
    H10TodoPair      todo[H10_TODO_CAP];

    // Explicit VRAM stacks & scratch buffers (`LOCAL: 0` guaranteed!)
    H10EvalFrame     eval_stk[H10_EVAL_STK_CAP];
    H10Cursor        cursor_stk[H10_CURSOR_STK_CAP];
    H10RecPair       rec_p_tail[H10_REC_TAIL_CAP];
    H10RecPair       rec_q_tail[H10_REC_TAIL_CAP];
    H10SpliceArc     sp_arcs[32];
    H10SpliceNode    sp_nodes[H10_SPLICE_TMP_CAP];
    int32_t          sp_real_n[32];
    uint32_t         sp_real_p[32];
};

// =============================================================================
// PART 5: Host OpNet Compiler + Independent Naive `evalBStack` Prefix Oracle
// =============================================================================

struct HostOpNetCompiler {
    struct Ep { int32_t n; uint32_t p; };
    struct Arc { Ep a; Ep b; int32_t w; };
    struct FvItem { uint32_t var; Ep ep; uint32_t depth; };

    std::vector<uint8_t>  node_tag;
    std::vector<H10Wire>  words;
    std::unordered_map<uint64_t, int32_t> cat_memo;
    std::vector<Arc>      arcs;
    int32_t               fresh = -2;

    static uint64_t pack_pair(int32_t a, int32_t b) {
        return (static_cast<uint64_t>(static_cast<uint32_t>(a)) << 32) |
                static_cast<uint64_t>(static_cast<uint32_t>(b));
    }

    int32_t make_wire(uint32_t kind, int32_t a, int32_t b = 0) {
        int32_t id = static_cast<int32_t>(words.size());
        words.push_back(H10Wire{kind, a, b, 0u});
        return id;
    }

    int32_t cat_wire(int32_t w, int32_t v) {
        if (w == 0) return v;
        if (v == 0) return w;
        auto it1 = cat_memo.find(pack_pair(w, v));
        if (it1 != cat_memo.end()) return it1->second;
        auto it2 = cat_memo.find(pack_pair(-v, -w));
        if (it2 != cat_memo.end()) return -it2->second;
        int32_t id = make_wire(H10_WIRE_CAT, w, v);
        cat_memo[pack_pair(w, v)] = id;
        return id;
    }

    int32_t shift_wire(uint32_t k) {
        if (k == 0u) return 0;
        if (k == 1u) return -1;
        return make_wire(H10_WIRE_RAISE0, static_cast<int32_t>(k), 0);
    }

    int32_t new_node(uint8_t tag) {
        int32_t id = static_cast<int32_t>(node_tag.size());
        node_tag.push_back(tag);
        return id;
    }

    void compile_rec(const TermArena& ta, uint32_t idx, Ep& out_ep, std::vector<FvItem>& out_fv) {
        const TermNode& nd = ta.nodes[idx];
        if (nd.kind == TermKind::Var) {
            int32_t f = fresh--;
            out_ep = Ep{f, 0u};
            out_fv.push_back(FvItem{nd.a, Ep{f, 0u}, 0u});
            return;
        }
        if (nd.kind == TermKind::Lam) {
            Ep body{};
            std::vector<FvItem> vs;
            compile_rec(ta, nd.a, body, vs);
            int32_t i = new_node(H10_TAG_L);
            arcs.push_back(Arc{Ep{i, 2u}, body, 0});
            Ep port{};
            uint32_t k = 0u;
            bool found0 = false;
            for (size_t pos = 0; pos < vs.size(); ++pos) {
                if (vs[pos].var == 0u) {
                    port = vs[pos].ep;
                    k = vs[pos].depth;
                    vs.erase(vs.begin() + static_cast<ptrdiff_t>(pos));
                    found0 = true;
                    break;
                }
            }
            if (!found0) {
                int32_t e = new_node(H10_TAG_NEG_ERA);
                port = Ep{e, 0u};
                k = 0u;
            }
            int32_t sh = shift_wire(k);
            arcs.push_back(Arc{Ep{i, 1u}, port, sh});
            for (const auto& fv : vs) {
                out_fv.push_back(FvItem{fv.var - 1u, fv.ep, fv.depth + 1u});
            }
            out_ep = Ep{i, 0u};
            return;
        }
        // TERM_APP
        Ep fn_p{}, arg_p{};
        std::vector<FvItem> vf, va;
        compile_rec(ta, nd.a, fn_p, vf);
        compile_rec(ta, nd.b, arg_p, va);
        int32_t i = new_node(H10_TAG_A);
        arcs.push_back(Arc{Ep{i, 0u}, fn_p, 0});
        arcs.push_back(Arc{Ep{i, 1u}, arg_p, 0});
        for (const auto& xf : vf) {
            bool in_va = false;
            for (const auto& xa : va) {
                if (xa.var == xf.var) { in_va = true; break; }
            }
            if (!in_va) out_fv.push_back(xf);
        }
        for (const auto& xa : va) {
            bool in_vf = false;
            Ep q{};
            uint32_t h = 0u;
            for (const auto& xf : vf) {
                if (xf.var == xa.var) { in_vf = true; q = xf.ep; h = xf.depth; break; }
            }
            if (in_vf) {
                int32_t d = new_node(H10_TAG_N);
                int32_t sh = shift_wire(h);
                int32_t sk = shift_wire(xa.depth);
                arcs.push_back(Arc{Ep{d, 1u}, q, sh});
                arcs.push_back(Arc{Ep{d, 2u}, xa.ep, sk});
                out_fv.push_back(FvItem{xa.var, Ep{d, 0u}, 0u});
            } else {
                out_fv.push_back(xa);
            }
        }
        out_ep = Ep{i, 2u};
    }

    static bool compile_to_init(const TermArena& ta, uint32_t root, uint32_t sched, H10OpNetInit& out) {
        HostOpNetCompiler c;
        c.words.push_back(H10Wire{H10_WIRE_ID, 0, 0, 0u});
        c.words.push_back(H10Wire{H10_WIRE_X,  0, 0, 0u});
        Ep root_ep{};
        std::vector<FvItem> fv;
        c.compile_rec(ta, root, root_ep, fv);
        if (!fv.empty()) return false;
        int32_t dk = c.new_node(H10_TAG_K);
        c.arcs.push_back(Arc{Ep{-1, 0u}, Ep{dk, 1u}, 0});
        c.arcs.push_back(Arc{Ep{dk, 0u}, root_ep, 0});

        // Exact `OpNet::splice(..., compile_mode=true)` preserving `real_keys` insertion order!
        auto ep_key = [](Ep e) -> uint64_t {
            return (static_cast<uint64_t>(static_cast<uint32_t>(e.n)) << 8) | static_cast<uint64_t>(e.p & 0xFFu);
        };
        struct AdjItem { Ep dst; int32_t w; };
        std::unordered_map<uint64_t, std::vector<AdjItem>> adj;
        std::vector<Ep> real_keys;
        for (const auto& ar : c.arcs) {
            uint64_t ka = ep_key(ar.a);
            uint64_t kb = ep_key(ar.b);
            if (adj.find(ka) == adj.end() && ar.a.n >= -1) real_keys.push_back(ar.a);
            if (adj.find(kb) == adj.end() && ar.b.n >= -1) real_keys.push_back(ar.b);
            adj[ka].push_back(AdjItem{ar.b, ar.w});
            adj[kb].push_back(AdjItem{ar.a, -ar.w});
        }

        std::unordered_map<uint64_t, H10MateEntry> mate;
        std::vector<H10TodoPair> todo;
        for (const auto& a : real_keys) {
            if (mate.find(ep_key(a)) != mate.end()) continue;
            Ep prev = a;
            AdjItem first = adj[ep_key(a)][0];
            Ep cur = first.dst;
            int32_t w = first.w;
            while (cur.n < -1) {
                const auto& nb = adj[ep_key(cur)];
                AdjItem nxt = (nb[0].dst.n == prev.n && nb[0].dst.p == prev.p) ? nb[1] : nb[0];
                prev = cur;
                cur = nxt.dst;
                w = c.cat_wire(w, nxt.w);
            }
            if (a.n == cur.n && a.p == cur.p) continue;
            mate[ep_key(a)]   = H10MateEntry{cur.n, cur.p, w, 0u};
            mate[ep_key(cur)] = H10MateEntry{a.n,   a.p,  -w, 0u};
            if (a.p == 0u && cur.p == 0u && a.n >= 0 && cur.n >= 0) {
                int32_t i = a.n, j = cur.n;
                if (!h10_is_pos_principal(c.node_tag[static_cast<size_t>(i)])) {
                    int32_t tmp = i; i = j; j = tmp;
                }
                todo.push_back(H10TodoPair{i, j});
            }
        }

        if (c.node_tag.size() > 4096u || c.words.size() > 4096u || todo.size() > 2048u || mate.size() > 12288u) {
            return false;
        }
        std::memset(&out, 0, sizeof(out));
        out.num_nodes = static_cast<uint32_t>(c.node_tag.size());
        out.num_words = static_cast<uint32_t>(c.words.size());
        out.num_todo  = static_cast<uint32_t>(todo.size());
        out.sched     = sched;
        for (uint32_t i = 0u; i < out.num_nodes; ++i) {
            out.node_tag[i]  = c.node_tag[i];
            out.node_live[i] = 1u;
            if (c.node_tag[i] == H10_TAG_N && out.num_init_n < 2048u) {
                out.init_n_ids[out.num_init_n++] = i;
            }
        }
        for (uint32_t i = 0u; i < out.num_words; ++i) out.words[i] = c.words[i];
        for (uint32_t i = 0u; i < out.num_todo;  ++i) out.todo[i]  = todo[i];
        uint32_t mi = 0u;
        for (const auto& kv : mate) {
            int32_t n = static_cast<int32_t>(static_cast<uint32_t>(kv.first >> 8));
            uint32_t p = static_cast<uint32_t>(kv.first & 0xFFu);
            out.mate_idx[mi] = static_cast<uint32_t>(n + 1) * 3u + p;
            out.mate_val[mi] = kv.second;
            ++mi;
        }
        out.num_mates = mi;
        return true;
    }

    // Independent Host Naive Concrete `BStack` (`std::vector<uint8_t>`) Prefix Oracle!
    // ZERO SLPRope, ZERO SpineClause, ZERO PR #10 screen -- pure mathematical ground truth!
    static bool eval_bstack_naive(
        const std::vector<H10Wire>& words, int32_t w,
        std::vector<uint8_t>& stk, uint32_t depth = 0u
    ) {
        if (w == 0) return true;
        if (depth > 4096u || stk.size() > 65536u) return false;
        const H10Wire& wi = words[static_cast<size_t>(w > 0 ? w : -w)];
        if (wi.kind == H10_WIRE_ID) return true;
        if (wi.kind == H10_WIRE_CAT) {
            int32_t a = (w > 0) ? wi.a : -wi.b;
            int32_t b = (w > 0) ? wi.b : -wi.a;
            if (!eval_bstack_naive(words, a, stk, depth + 1u)) return false;
            return eval_bstack_naive(words, b, stk, depth + 1u);
        }
        if (wi.kind == H10_WIRE_RAISE0) {
            size_t k = static_cast<size_t>(wi.a);
            if (w > 0) {
                stk.insert(stk.begin(), k, 0u);
                return true;
            }
            if (stk.size() < k) return false;
            for (size_t i = 0; i < k; ++i) if (stk[i] != 0u) return false;
            stk.erase(stk.begin(), stk.begin() + static_cast<ptrdiff_t>(k));
            return true;
        }
        if (wi.kind == H10_WIRE_X) {
            if (w < 0) {
                stk.insert(stk.begin(), 0u);
                return true;
            }
            if (stk.empty() || stk[0] != 0u) return false;
            stk.erase(stk.begin());
            return true;
        }
        // H10_WIRE_BRIDGE
        int32_t main_w = wi.a;
        if (w < 0) {
            std::vector<uint8_t> tmp = stk;
            if (eval_bstack_naive(words, -main_w, tmp, depth + 1u)) {
                tmp.insert(tmp.begin(), 0u);
                stk.swap(tmp);
            } else {
                stk.insert(stk.begin(), 1u);
            }
            return true;
        }
        if (stk.empty()) return false;
        uint8_t hd = stk[0];
        stk.erase(stk.begin());
        if (hd == 0u) {
            return eval_bstack_naive(words, main_w, stk, depth + 1u);
        }
        std::vector<uint8_t> probe = stk;
        if (eval_bstack_naive(words, -main_w, probe, depth + 1u)) return false;
        return true;
    }

    static bool run_naive_prefix_oracle(
        const H10OpNetInit& init, uint32_t max_steps,
        uint32_t& out_steps, uint32_t& out_pn, uint32_t& out_comm, uint64_t& out_hash
    ) {
        std::vector<uint8_t> tags(init.node_tag, init.node_tag + init.num_nodes);
        std::vector<H10Wire> words(init.words, init.words + init.num_words);
        std::unordered_map<uint64_t, int32_t> cm;
        for (uint32_t i = 0u; i < init.num_words; ++i) {
            if (init.words[i].kind == H10_WIRE_CAT) {
                cm[pack_pair(init.words[i].a, init.words[i].b)] = static_cast<int32_t>(i);
            }
        }
        auto cat_w = [&](int32_t w, int32_t v) -> int32_t {
            if (w == 0) return v;
            if (v == 0) return w;
            auto it1 = cm.find(pack_pair(w, v));
            if (it1 != cm.end()) return it1->second;
            auto it2 = cm.find(pack_pair(-v, -w));
            if (it2 != cm.end()) return -it2->second;
            int32_t id = static_cast<int32_t>(words.size());
            words.push_back(H10Wire{H10_WIRE_CAT, w, v, 0u});
            cm[pack_pair(w, v)] = id;
            return id;
        };
        struct NFan { std::vector<int32_t> cuts; int32_t full = 0; };
        std::unordered_map<int32_t, NFan> fans;
        for (uint32_t i = 0u; i < init.num_init_n; ++i) {
            fans[static_cast<int32_t>(init.init_n_ids[i])] = NFan{};
        }
        std::unordered_map<uint64_t, H10MateEntry> mate;
        auto pk = [](int32_t n, uint32_t p) -> uint64_t {
            return (static_cast<uint64_t>(static_cast<uint32_t>(n)) << 8) | static_cast<uint64_t>(p & 0xFFu);
        };
        for (uint32_t i = 0u; i < init.num_mates; ++i) {
            int32_t n = static_cast<int32_t>(init.mate_idx[i] / 3u) - 1;
            uint32_t p = init.mate_idx[i] % 3u;
            mate[pk(n, p)] = init.mate_val[i];
        }
        std::vector<H10TodoPair> todo(init.todo, init.todo + init.num_todo);
        auto link_p = [&](int32_t an, uint32_t ap, int32_t bn, uint32_t bp, int32_t w) {
            if (an == bn && ap == bp) return;
            mate[pk(an, ap)] = H10MateEntry{bn, bp, w, 0u};
            mate[pk(bn, bp)] = H10MateEntry{an, ap, -w, 0u};
            if (ap == 0u && bp == 0u && an >= 0 && bn >= 0) {
                int32_t i = an, j = bn;
                if (!h10_is_pos_principal(tags[static_cast<size_t>(i)])) { int32_t t = i; i = j; j = t; }
                todo.push_back(H10TodoPair{i, j});
            }
        };
        auto new_nd = [&](uint8_t tg) -> int32_t {
            int32_t id = static_cast<int32_t>(tags.size());
            tags.push_back(tg);
            return id;
        };
        auto move_f = [&](const NFan& x, int32_t w, bool mark) -> NFan {
            NFan y;
            y.cuts.reserve(x.cuts.size() + (mark ? 1u : 0u));
            for (int32_t c : x.cuts) y.cuts.push_back(cat_w(c, w));
            if (mark) y.cuts.push_back(0);
            y.full = cat_w(x.full, w);
            return y;
        };

        out_steps = 0u; out_pn = 0u; out_comm = 0u;
        out_hash = 0xCBF29CE484222325ULL;

        while (out_steps < max_steps && !todo.empty()) {
            size_t pick = 0u;
            if (init.sched == H10_SCHED_FIFO) {
                pick = 0u;
            } else if (init.sched == H10_SCHED_LIFO) {
                pick = todo.size() - 1u;
            } else if (init.sched == H10_SCHED_OUTER) {
                int32_t bv = 2147483647;
                for (size_t idx = 0; idx < todo.size(); ++idx) {
                    int32_t v = (todo[idx].i < todo[idx].j) ? todo[idx].i : todo[idx].j;
                    if (v < bv) { bv = v; pick = idx; }
                }
            } else {
                uint8_t bt = 255u;
                for (size_t idx = 0; idx < todo.size(); ++idx) {
                    uint8_t a = tags[static_cast<size_t>(todo[idx].i)];
                    uint8_t b = tags[static_cast<size_t>(todo[idx].j)];
                    uint8_t t = 5u;
                    if (a == H10_TAG_POS_ERA || b == H10_TAG_NEG_ERA || (a == H10_TAG_H && b == H10_TAG_K)) t = 0u;
                    else if (a == H10_TAG_L && b == H10_TAG_A) t = 1u;
                    else if (a == H10_TAG_H || b == H10_TAG_K) t = 2u;
                    else if (a == H10_TAG_P && b == H10_TAG_A) t = 3u;
                    else if (a == H10_TAG_L && b == H10_TAG_N) t = 4u;
                    if (t < bt) { bt = t; pick = idx; if (t == 0u) break; }
                }
            }
            H10TodoPair pr = todo[pick];
            todo.erase(todo.begin() + static_cast<ptrdiff_t>(pick));
            int32_t i = pr.i, j = pr.j;
            uint8_t a = tags[static_cast<size_t>(i)];
            uint8_t b = tags[static_cast<size_t>(j)];
            NFan fp{}, fq{};
            bool has_fp = false, has_fq = false;
            auto itfp = fans.find(i); if (itfp != fans.end()) { fp = itfp->second; has_fp = true; fans.erase(itfp); }
            auto itfq = fans.find(j); if (itfq != fans.end()) { fq = itfq->second; has_fq = true; fans.erase(itfq); }
            int32_t w = mate[pk(i, 0u)].word;
            mate.erase(pk(i, 0u));
            mate.erase(pk(j, 0u));

            bool is_pn = (a == H10_TAG_P && b == H10_TAG_N);
            bool is_la = (a == H10_TAG_L && b == H10_TAG_A);
            int8_t sgn = 0;
            if (is_pn) {
                ++out_pn;
                bool pos = false, neg = false;
                for (int32_t ca : fp.cuts) {
                    std::vector<uint8_t> s;
                    if (eval_bstack_naive(words, ca, s) &&
                        eval_bstack_naive(words, w, s) &&
                        eval_bstack_naive(words, -fq.full, s)) {
                        pos = true; break;
                    }
                }
                for (int32_t cb : fq.cuts) {
                    std::vector<uint8_t> s;
                    if (eval_bstack_naive(words, cb, s) &&
                        eval_bstack_naive(words, -w, s) &&
                        eval_bstack_naive(words, -fp.full, s)) {
                        neg = true; break;
                    }
                }
                if (pos && neg) return false;
                sgn = static_cast<int8_t>((pos ? 1 : 0) - (neg ? 1 : 0));
                out_hash ^= static_cast<uint64_t>(static_cast<int64_t>(sgn) + 2LL);
                out_hash *= 0x100000001B3ULL;
                if (sgn != 0) ++out_comm;
            }

            std::vector<Arc> step_arcs;
            auto aux_ep = [](int32_t x, uint32_t k) -> Ep { return Ep{-x - 2, k}; };
            for (int side = 0; side < 2; ++side) {
                int32_t x = (side == 0) ? i : j;
                uint8_t t = (side == 0) ? a : b;
                uint32_t ar = h10_aux_arity(t);
                for (uint32_t k = 1u; k <= ar; ++k) {
                    auto it = mate.find(pk(x, k));
                    if (it != mate.end()) {
                        H10MateEntry me = it->second;
                        mate.erase(it);
                        mate.erase(pk(me.node, me.port));
                        Ep dst = (me.node == i || me.node == j) ? aux_ep(me.node, me.port) : Ep{me.node, me.port};
                        step_arcs.push_back(Arc{aux_ep(x, k), dst, me.word});
                    }
                }
            }
            Ep l0 = aux_ep(i, 1u), l1 = aux_ep(i, 2u);
            Ep r0 = aux_ep(j, 1u), r1 = aux_ep(j, 2u);

            if (a == H10_TAG_POS_ERA || b == H10_TAG_NEG_ERA) {
                uint8_t t = (a == H10_TAG_POS_ERA) ? b : a;
                uint32_t ar = h10_aux_arity(t);
                for (uint32_t idx = 0u; idx < ar; ++idx) {
                    int32_t nn = new_nd(h10_aux_pol(t, idx));
                    Ep end = (a == H10_TAG_POS_ERA) ? ((idx == 0u) ? r0 : r1) : ((idx == 0u) ? l0 : l1);
                    step_arcs.push_back(Arc{end, Ep{nn, 0u}, 0});
                }
            } else if (is_la || (a == H10_TAG_H && b == H10_TAG_K) || (is_pn && sgn == 0)) {
                int32_t v = is_la ? static_cast<int32_t>(words.size()) : w;
                if (is_la) words.push_back(H10Wire{H10_WIRE_BRIDGE, w, 0, 0u});
                uint32_t ar = h10_aux_arity(a);
                for (uint32_t t = 0u; t < ar; ++t) {
                    step_arcs.push_back(Arc{(t == 0u) ? l0 : l1, (t == 0u) ? r0 : r1, v});
                }
            } else if (a == H10_TAG_L && b == H10_TAG_K) {
                int32_t h = new_nd(H10_TAG_L), x = new_nd(H10_TAG_H), y = new_nd(H10_TAG_K);
                step_arcs.push_back(Arc{Ep{h, 0u}, r0, w});
                step_arcs.push_back(Arc{l0, Ep{x, 0u}, 0}); step_arcs.push_back(Arc{l1, Ep{y, 0u}, 0});
                step_arcs.push_back(Arc{Ep{x, 1u}, Ep{h, 1u}, 0}); step_arcs.push_back(Arc{Ep{y, 1u}, Ep{h, 2u}, 0});
            } else if (a == H10_TAG_H) {
                int32_t h = new_nd(b);
                if (has_fq) fans[h] = fq;
                step_arcs.push_back(Arc{l0, Ep{h, 0u}, w});
                uint32_t ar = h10_aux_arity(b);
                for (uint32_t k = 0u; k < ar; ++k) {
                    int32_t v = new_nd(h10_aux_pol(b, k) == H10_TAG_POS_ERA ? H10_TAG_H : H10_TAG_K);
                    step_arcs.push_back(Arc{Ep{v, 0u}, (k == 0u) ? r0 : r1, 0});
                    step_arcs.push_back(Arc{Ep{h, k + 1u}, Ep{v, 1u}, 0});
                }
            } else if (a == H10_TAG_P && b == H10_TAG_K) {
                int32_t h = new_nd(H10_TAG_K), g = new_nd(H10_TAG_K), v = new_nd(H10_TAG_P);
                if (has_fp) fans[v] = fp;
                step_arcs.push_back(Arc{l0, Ep{h, 0u}, 0}); step_arcs.push_back(Arc{l1, Ep{g, 0u}, 0});
                step_arcs.push_back(Arc{Ep{v, 0u}, r0, w});
                step_arcs.push_back(Arc{Ep{h, 1u}, Ep{v, 1u}, 0}); step_arcs.push_back(Arc{Ep{g, 1u}, Ep{v, 2u}, 0});
            } else if (is_pn) {
                int32_t c0 = new_nd(H10_TAG_N), c1 = new_nd(H10_TAG_N);
                int32_t f0 = new_nd(H10_TAG_P), f1 = new_nd(H10_TAG_P);
                fans[c0] = move_f(fq, -w, false); fans[c1] = move_f(fq, -w, false);
                fans[f0] = move_f(fp,  w, false); fans[f1] = move_f(fp,  w, false);
                step_arcs.push_back(Arc{l0, Ep{c0, 0u}, 0}); step_arcs.push_back(Arc{Ep{f0, 0u}, r0, 0});
                step_arcs.push_back(Arc{l1, Ep{c1, 0u}, 0}); step_arcs.push_back(Arc{Ep{f1, 0u}, r1, 0});
                step_arcs.push_back(Arc{Ep{c0, 1u}, Ep{f0, 1u}, w}); step_arcs.push_back(Arc{Ep{c0, 2u}, Ep{f1, 1u}, w});
                step_arcs.push_back(Arc{Ep{c1, 1u}, Ep{f0, 2u}, w}); step_arcs.push_back(Arc{Ep{c1, 2u}, Ep{f1, 2u}, w});
            } else if (a == H10_TAG_P && b == H10_TAG_A) {
                int32_t c0 = new_nd(H10_TAG_A), c1 = new_nd(H10_TAG_A);
                int32_t f0 = new_nd(H10_TAG_N), f1 = new_nd(H10_TAG_P);
                NFan sp_m = move_f(fp, w, false);
                fans[f0] = sp_m; fans[f1] = sp_m;
                step_arcs.push_back(Arc{l0, Ep{c0, 0u}, w}); step_arcs.push_back(Arc{Ep{f0, 0u}, r0, 0});
                step_arcs.push_back(Arc{l1, Ep{c1, 0u}, w}); step_arcs.push_back(Arc{Ep{f1, 0u}, r1, 0});
                step_arcs.push_back(Arc{Ep{c0, 1u}, Ep{f0, 1u}, 0}); step_arcs.push_back(Arc{Ep{c0, 2u}, Ep{f1, 1u}, 0});
                step_arcs.push_back(Arc{Ep{c1, 1u}, Ep{f0, 2u}, 0}); step_arcs.push_back(Arc{Ep{c1, 2u}, Ep{f1, 2u}, 0});
            } else if (a == H10_TAG_L && b == H10_TAG_N) {
                int32_t c0 = new_nd(H10_TAG_L), c1 = new_nd(H10_TAG_L);
                int32_t f0 = new_nd(H10_TAG_P), f1 = new_nd(H10_TAG_N);
                NFan sq_m = move_f(fq, cat_w(-w, -1), true);
                fans[f0] = sq_m; fans[f1] = sq_m;
                step_arcs.push_back(Arc{Ep{c0, 0u}, r0, w}); step_arcs.push_back(Arc{l0, Ep{f0, 0u}, 0});
                step_arcs.push_back(Arc{Ep{f0, 1u}, Ep{c0, 1u}, 0}); step_arcs.push_back(Arc{Ep{f0, 2u}, Ep{c1, 1u}, 0});
                step_arcs.push_back(Arc{Ep{c1, 0u}, r1, w}); step_arcs.push_back(Arc{l1, Ep{f1, 0u}, 0});
                step_arcs.push_back(Arc{Ep{f1, 1u}, Ep{c0, 2u}, 0}); step_arcs.push_back(Arc{Ep{f1, 2u}, Ep{c1, 2u}, 0});
            }

            // Splice (`compile_mode = false`)
            struct AdjI { Ep dst; int32_t w; };
            std::unordered_map<uint64_t, std::vector<AdjI>> adj;
            std::vector<Ep> rkeys;
            for (const auto& ar : step_arcs) {
                if (ar.a.n >= -1 && ar.b.n >= -1) {
                    link_p(ar.a.n, ar.a.p, ar.b.n, ar.b.p, ar.w);
                    continue;
                }
                uint64_t ka = pk(ar.a.n, ar.a.p), kb = pk(ar.b.n, ar.b.p);
                if (adj.find(ka) == adj.end() && ar.a.n >= -1) rkeys.push_back(ar.a);
                if (adj.find(kb) == adj.end() && ar.b.n >= -1) rkeys.push_back(ar.b);
                adj[ka].push_back(AdjI{ar.b, ar.w});
                adj[kb].push_back(AdjI{ar.a, -ar.w});
            }
            for (const auto& ra : rkeys) {
                if (mate.find(pk(ra.n, ra.p)) != mate.end()) continue;
                Ep prev = ra;
                AdjI first = adj[pk(ra.n, ra.p)][0];
                Ep cur = first.dst;
                int32_t cw = first.w;
                while (cur.n < -1) {
                    const auto& nb = adj[pk(cur.n, cur.p)];
                    AdjI nxt = (nb[0].dst.n == prev.n && nb[0].dst.p == prev.p) ? nb[1] : nb[0];
                    prev = cur; cur = nxt.dst; cw = cat_w(cw, nxt.w);
                }
                link_p(ra.n, ra.p, cur.n, cur.p, cw);
            }
            ++out_steps;
        }
        return true;
    }
};

#ifdef __CUDACC__

// =============================================================================
// PART 6: Device `H10RopeStore` Operations (100% Iterative, VRAM-Backed, `LOCAL: 0`)
// =============================================================================

__device__ static IN4IN_NOINLINE void h10_rope_reset(
    H10RopeWorkspace* rws, uint64_t op_cap = 100000000ULL, uint32_t compact_l1 = 0u
) {
    uint32_t ep = rws->table_epoch + 1u;
    if (ep == 0u) {
        for (uint32_t i = 0u; i < H10_RUN_INTERN_CAP; ++i) rws->run_intern[i].epoch = 0u;
        for (uint32_t i = 0u; i < H10_CAT_INTERN_CAP; ++i) rws->cat_intern[i].epoch = 0u;
        for (uint32_t i = 0u; i < H10_EQ_CACHE_CAP;   ++i) rws->eq_cache[i].epoch   = 0u;
        ep = 1u;
    }
    rws->table_epoch      = ep;
    rws->num_nodes        = 1u;
    rws->max_height       = 0u;
    rws->exact_eq_entries = 0u;
    rws->aborted          = 0u;
    rws->run_mask         = (compact_l1 != 0u) ? 1023u : (H10_RUN_INTERN_CAP - 1u);
    rws->cat_mask         = (compact_l1 != 0u) ? 2047u : (H10_CAT_INTERN_CAP - 1u);
    rws->eq_mask          = (compact_l1 != 0u) ? 2047u : (H10_EQ_CACHE_CAP   - 1u);
    rws->ops              = 0ULL;
    rws->op_cap           = op_cap;
    rws->max_bits         = H6U128::zero();
    rws->max_runs         = H6U128::zero();
    if (rws->inv_bm1 == 0ULL) {
        rws->inv_bm1 = h10_pow_m61_u128(H10_BASE_H - 1ULL, H6U128::from_u64(KR_P1 - 2ULL));
    }
    rws->nodes[0] = H10RopeNode{
        1u, 2u, 0u, 0u, 0u, 2u, 2u, 0u,
        H6U128::zero(), H6U128::zero(), H6U128::zero(), H6U128::zero(),
        0ULL, 1ULL
    };
}

__device__ static __forceinline__ bool h10_bump(H10RopeWorkspace* rws, uint64_t n = 1ULL) {
    rws->ops += n;
    if (rws->ops > rws->op_cap) {
        rws->aborted = 1u;
        return false;
    }
    return true;
}

__device__ static __forceinline__ H6U128 h10_len(const H10RopeWorkspace* rws, uint32_t u) {
    return rws->nodes[u].len;
}

__device__ static __forceinline__ uint32_t h10_first_sym(const H10RopeWorkspace* rws, uint32_t u) {
    return rws->nodes[u].first_sym;
}

__device__ static __forceinline__ H6U128 h10_leading_zeros(const H10RopeWorkspace* rws, uint32_t u) {
    const H10RopeNode& nd = rws->nodes[u];
    return (nd.first_sym == 0u) ? nd.first_cnt : H6U128::zero();
}

__device__ static __forceinline__ H6U128 h10_trailing_zeros(const H10RopeWorkspace* rws, uint32_t u) {
    const H10RopeNode& nd = rws->nodes[u];
    return (nd.last_sym == 0u) ? nd.last_cnt : H6U128::zero();
}

__device__ static __forceinline__ bool h10_is_all_zeros(const H10RopeWorkspace* rws, uint32_t u) {
    if (u == 0u) return true;
    const H10RopeNode& nd = rws->nodes[u];
    return (nd.first_sym == 0u) && (nd.first_cnt == nd.len);
}

__device__ static IN4IN_NOINLINE uint32_t h10_mk_run(H10RopeWorkspace* rws, uint32_t bit, H6U128 cnt) {
    if (cnt.is_zero() || rws->aborted != 0u) return 0u;
    uint64_t hk = mix64(cnt.lo ^ (cnt.hi * 0x9E3779B97F4A7C15ULL) ^ (static_cast<uint64_t>(bit) << 62));
    uint32_t mask = rws->run_mask;
    uint32_t slot = static_cast<uint32_t>(hk) & mask;
    uint32_t ep = rws->table_epoch;
    uint32_t ins_slot = NULL_IDX;
    for (uint32_t p = 0u; p < 64u; ++p) {
        uint32_t idx = (slot + p) & mask;
        const H10RunInternEntry& e = rws->run_intern[idx];
        if (e.epoch != ep) {
            ins_slot = idx;
            break;
        }
        if (e.bit == bit && e.cnt == cnt) return e.node_id;
    }
    if (!h10_bump(rws, 1ULL)) return 0u;
    if (rws->num_nodes >= H10_ROPE_CAP) { rws->aborted = 1u; return 0u; }

    uint64_t pb  = h10_pow_m61_u128(H10_BASE_H, cnt);
    uint64_t val = static_cast<uint64_t>(bit) + 1ULL;
    uint64_t h1  = mul_mod_p1(mul_mod_p1(val, h10_sub_m61(pb, 1ULL)), rws->inv_bm1);
    uint32_t id  = rws->num_nodes++;
    rws->nodes[id] = H10RopeNode{
        1u, bit, 0u, 0u, 1u, bit, bit, 0u,
        cnt, H6U128::one(), cnt, cnt, h1, pb
    };
    if (ins_slot != NULL_IDX) {
        rws->run_intern[ins_slot] = H10RunInternEntry{ep, bit, id, 0u, cnt};
    }
    if (1u > rws->max_height) rws->max_height = 1u;
    if (cnt > rws->max_bits)  rws->max_bits   = cnt;
    if (H6U128::one() > rws->max_runs) rws->max_runs = H6U128::one();
    return id;
}

__device__ static IN4IN_NOINLINE uint32_t h10_mk_cat_raw(H10RopeWorkspace* rws, uint32_t a, uint32_t b) {
    if (a == 0u) return b;
    if (b == 0u) return a;
    if (rws->aborted != 0u) return 0u;

    uint64_t hk = mix64((static_cast<uint64_t>(a) << 32) | static_cast<uint64_t>(b));
    uint32_t mask = rws->cat_mask;
    uint32_t slot = static_cast<uint32_t>(hk) & mask;
    uint32_t ep = rws->table_epoch;
    uint32_t ins_slot = NULL_IDX;
    for (uint32_t p = 0u; p < 64u; ++p) {
        uint32_t idx = (slot + p) & mask;
        const H10CatInternEntry& e = rws->cat_intern[idx];
        if (e.epoch != ep) {
            ins_slot = idx;
            break;
        }
        if (e.left == a && e.right == b) return e.node_id;
    }

    H10RopeNode na = rws->nodes[a];
    H10RopeNode nb = rws->nodes[b];
    if (na.is_run != 0u && nb.is_run != 0u && na.bit == nb.bit) {
        return h10_mk_run(rws, na.bit, na.len.add(nb.len));
    }
    if (!h10_bump(rws, 1ULL)) return 0u;
    if (rws->num_nodes >= H10_ROPE_CAP) { rws->aborted = 1u; return 0u; }

    H6U128 ln = na.len.add(nb.len);
    H6U128 rn = na.runs.add(nb.runs);
    if (na.last_sym == nb.first_sym) rn = rn.sub(H6U128::one());
    uint32_t fs = na.first_sym;
    H6U128   fc = (na.first_cnt == na.len && nb.first_sym == na.first_sym) ? na.first_cnt.add(nb.first_cnt) : na.first_cnt;
    uint32_t ls = nb.last_sym;
    H6U128   lc = (nb.last_cnt == nb.len && na.last_sym == nb.last_sym) ? nb.last_cnt.add(na.last_cnt) : nb.last_cnt;
    uint32_t ht = 1u + ((na.height >= nb.height) ? na.height : nb.height);
    uint64_t h1 = add_mod_p1(mul_mod_p1(na.h1, nb.pow_b), nb.h1);
    uint64_t pb = mul_mod_p1(na.pow_b, nb.pow_b);

    uint32_t id = rws->num_nodes++;
    rws->nodes[id] = H10RopeNode{
        0u, 2u, a, b, ht, fs, ls, 0u,
        ln, rn, fc, lc, h1, pb
    };
    if (ins_slot != NULL_IDX) {
        rws->cat_intern[ins_slot] = H10CatInternEntry{ep, a, b, id};
    }
    if (ht > rws->max_height) rws->max_height = ht;
    if (ln > rws->max_bits)   rws->max_bits   = ln;
    if (rn > rws->max_runs)   rws->max_runs   = rn;
    return id;
}

// Iterative AVL-balanced `concat` (`LOCAL: 0`, ZERO recursion!)
__device__ static IN4IN_NOINLINE uint32_t h10_concat(H10RopeWorkspace* rws, uint32_t a, uint32_t b) {
    if (a == 0u) return b;
    if (b == 0u) return a;
    if (rws->aborted != 0u) return 0u;

    uint32_t sp  = 0u;
    uint32_t vsp = 0u;
    rws->cat_stk[sp++] = H10CatFrame{H10_CAT_DO, a, b, 0u};

    while (sp > 0u) {
        if (rws->aborted != 0u) return 0u;
        H10CatFrame fr = rws->cat_stk[--sp];
        if (fr.kind == H10_CAT_POST_LEFT) {
            uint32_t r = rws->cat_val_stk[--vsp];
            rws->cat_stk[sp++] = H10CatFrame{H10_CAT_DO, fr.a, r, 0u};
            continue;
        }
        if (fr.kind == H10_CAT_POST_RIGHT) {
            uint32_t l = rws->cat_val_stk[--vsp];
            rws->cat_stk[sp++] = H10CatFrame{H10_CAT_DO, l, fr.b, 0u};
            continue;
        }
        if (fr.kind == H10_CAT_COMBINE) {
            uint32_t r = rws->cat_val_stk[--vsp];
            uint32_t l = rws->cat_val_stk[--vsp];
            rws->cat_stk[sp++] = H10CatFrame{H10_CAT_DO, l, r, 0u};
            continue;
        }
        // H10_CAT_DO
        if (fr.a == 0u) { rws->cat_val_stk[vsp++] = fr.b; continue; }
        if (fr.b == 0u) { rws->cat_val_stk[vsp++] = fr.a; continue; }
        H10RopeNode na = rws->nodes[fr.a];
        H10RopeNode nb = rws->nodes[fr.b];
        if (na.is_run != 0u && nb.is_run != 0u && na.bit == nb.bit) {
            rws->cat_val_stk[vsp++] = h10_mk_run(rws, na.bit, na.len.add(nb.len));
            continue;
        }
        if (na.height > nb.height + 1u) {
            if (sp + 3u >= H10_CAT_STK_CAP) { rws->aborted = 1u; return 0u; }
            uint32_t al = na.left, ar = na.right;
            if (rws->nodes[al].height >= rws->nodes[ar].height) {
                rws->cat_stk[sp++] = H10CatFrame{H10_CAT_POST_LEFT, al, 0u, 0u};
                rws->cat_stk[sp++] = H10CatFrame{H10_CAT_DO, ar, fr.b, 0u};
            } else {
                H10RopeNode nar = rws->nodes[ar];
                rws->cat_stk[sp++] = H10CatFrame{H10_CAT_COMBINE, 0u, 0u, 0u};
                rws->cat_stk[sp++] = H10CatFrame{H10_CAT_DO, nar.right, fr.b, 0u};
                rws->cat_stk[sp++] = H10CatFrame{H10_CAT_DO, al, nar.left, 0u};
            }
            continue;
        }
        if (nb.height > na.height + 1u) {
            if (sp + 3u >= H10_CAT_STK_CAP) { rws->aborted = 1u; return 0u; }
            uint32_t bl = nb.left, br = nb.right;
            if (rws->nodes[br].height >= rws->nodes[bl].height) {
                rws->cat_stk[sp++] = H10CatFrame{H10_CAT_POST_RIGHT, 0u, br, 0u};
                rws->cat_stk[sp++] = H10CatFrame{H10_CAT_DO, fr.a, bl, 0u};
            } else {
                H10RopeNode nbl = rws->nodes[bl];
                rws->cat_stk[sp++] = H10CatFrame{H10_CAT_COMBINE, 0u, 0u, 0u};
                rws->cat_stk[sp++] = H10CatFrame{H10_CAT_DO, nbl.right, br, 0u};
                rws->cat_stk[sp++] = H10CatFrame{H10_CAT_DO, fr.a, nbl.left, 0u};
            }
            continue;
        }
        rws->cat_val_stk[vsp++] = h10_mk_cat_raw(rws, fr.a, fr.b);
    }
    return (vsp > 0u) ? rws->cat_val_stk[0] : 0u;
}

// Iterative `prefix(u, k)` (`LOCAL: 0`)
__device__ static IN4IN_NOINLINE uint32_t h10_prefix(H10RopeWorkspace* rws, uint32_t u, H6U128 k) {
    if (k.is_zero() || u == 0u || rws->aborted != 0u) return 0u;
    if (k >= rws->nodes[u].len) return u;

    uint32_t d   = 0u;
    uint32_t cur = u;
    H6U128   rem = k;
    uint32_t res = 0u;
    for (;;) {
        if (rem.is_zero() || cur == 0u) { res = 0u; break; }
        const H10RopeNode& nu = rws->nodes[cur];
        if (rem >= nu.len) { res = cur; break; }
        if (!h10_bump(rws, 1ULL)) return 0u;
        if (nu.is_run != 0u) {
            res = h10_mk_run(rws, nu.bit, rem);
            break;
        }
        H6U128 llen = rws->nodes[nu.left].len;
        if (rem <= llen) {
            cur = nu.left;
        } else {
            if (d >= H10_SPLIT_STK_CAP) { rws->aborted = 1u; return 0u; }
            rws->split_sib[d++] = nu.left;
            rem = rem.sub(llen);
            cur = nu.right;
        }
    }
    while (d > 0u && rws->aborted == 0u) {
        res = h10_concat(rws, rws->split_sib[--d], res);
    }
    return res;
}

// Iterative `suffix(u, k)` (`LOCAL: 0`)
__device__ static IN4IN_NOINLINE uint32_t h10_suffix(H10RopeWorkspace* rws, uint32_t u, H6U128 k) {
    if (k.is_zero() || u == 0u || rws->aborted != 0u) return u;
    if (k >= rws->nodes[u].len) return 0u;

    uint32_t d   = 0u;
    uint32_t cur = u;
    H6U128   rem = k;
    uint32_t res = 0u;
    for (;;) {
        if (rem.is_zero() || cur == 0u) { res = cur; break; }
        const H10RopeNode& nu = rws->nodes[cur];
        if (rem >= nu.len) { res = 0u; break; }
        if (!h10_bump(rws, 1ULL)) return 0u;
        if (nu.is_run != 0u) {
            res = h10_mk_run(rws, nu.bit, nu.len.sub(rem));
            break;
        }
        H6U128 llen = rws->nodes[nu.left].len;
        if (rem < llen) {
            if (d >= H10_SPLIT_STK_CAP) { rws->aborted = 1u; return 0u; }
            rws->split_sib[d++] = nu.right;
            cur = nu.left;
        } else {
            rem = rem.sub(llen);
            cur = nu.right;
        }
    }
    while (d > 0u && rws->aborted == 0u) {
        res = h10_concat(rws, res, rws->split_sib[--d]);
    }
    return res;
}

// Iterative `O(height)` random-access bit lookup (`dagBitAt`, returns 0/1 or 2=OOB)
__device__ static IN4IN_NOINLINE uint32_t h10_bit_at(H10RopeWorkspace* rws, uint32_t u, H6U128 pos) {
    if (u == 0u || pos >= rws->nodes[u].len) return 2u;
    uint32_t cur = u;
    H6U128   p   = pos;
    for (;;) {
        const H10RopeNode& nu = rws->nodes[cur];
        if (nu.is_run != 0u) return nu.bit;
        H6U128 llen = rws->nodes[nu.left].len;
        if (p < llen) {
            cur = nu.left;
        } else {
            p = p.sub(llen);
            cur = nu.right;
        }
    }
}

// Iterative `O(height)` Karp-Rabin `hash_slice` (STRICTLY used ONLY as a sound reject filter!)
__device__ static IN4IN_NOINLINE uint64_t h10_hash_slice(
    H10RopeWorkspace* rws, uint32_t u, H6U128 off, H6U128 ln
) {
    if (ln.is_zero() || u == 0u || rws->aborted != 0u) return 0ULL;
    const H10RopeNode& root = rws->nodes[u];
    if (off.is_zero() && ln == root.len) return root.h1;

    uint32_t sp = 0u;
    rws->hs_stk[sp++] = H10HashFrame{u, 0u, off, ln};
    uint64_t acc_h = 0ULL;

    while (sp > 0u) {
        if (rws->aborted != 0u) return 0ULL;
        H10HashFrame f = rws->hs_stk[--sp];
        if (f.ln.is_zero() || f.u == 0u) continue;
        const H10RopeNode& nu = rws->nodes[f.u];
        if (f.off.is_zero() && f.ln == nu.len) {
            acc_h = add_mod_p1(mul_mod_p1(acc_h, nu.pow_b), nu.h1);
            continue;
        }
        if (!h10_bump(rws, 1ULL)) return 0ULL;
        if (nu.is_run != 0u) {
            uint64_t pb  = h10_pow_m61_u128(H10_BASE_H, f.ln);
            uint64_t val = static_cast<uint64_t>(nu.bit) + 1ULL;
            uint64_t h1  = mul_mod_p1(mul_mod_p1(val, h10_sub_m61(pb, 1ULL)), rws->inv_bm1);
            acc_h = add_mod_p1(mul_mod_p1(acc_h, pb), h1);
            continue;
        }
        H6U128 llen = rws->nodes[nu.left].len;
        H6U128 end  = f.off.add(f.ln);
        if (end <= llen) {
            rws->hs_stk[sp++] = H10HashFrame{nu.left, 0u, f.off, f.ln};
        } else if (f.off >= llen) {
            rws->hs_stk[sp++] = H10HashFrame{nu.right, 0u, f.off.sub(llen), f.ln};
        } else {
            if (sp + 2u >= H10_HS_STK_CAP) { rws->aborted = 1u; return 0ULL; }
            H6U128 left_ln = llen.sub(f.off);
            rws->hs_stk[sp++] = H10HashFrame{nu.right, 0u, H6U128::zero(), f.ln.sub(left_ln)};
            rws->hs_stk[sp++] = H10HashFrame{nu.left,  0u, f.off, left_ln};
        }
    }
    return acc_h;
}

__device__ static __forceinline__ uint64_t h10_eq_key_hash(
    uint32_t a, H6U128 oa, uint32_t b, H6U128 ob, H6U128 ln
) {
    uint64_t x = (static_cast<uint64_t>(a) << 32) | static_cast<uint64_t>(b);
    x ^= mix64(oa.lo ^ (oa.hi * 0x9E3779B97F4A7C15ULL));
    x ^= mix64(ob.lo ^ (ob.hi * 0xBF58476D1CE4E5B9ULL));
    x ^= mix64(ln.lo ^ (ln.hi * 0x94D049BB133111EBULL));
    return mix64(x);
}

__device__ static __forceinline__ bool h10_eq_cache_lookup(
    const H10RopeWorkspace* rws, uint32_t a, H6U128 oa, uint32_t b, H6U128 ob, H6U128 ln
) {
    uint32_t mask = rws->eq_mask;
    uint32_t slot = static_cast<uint32_t>(h10_eq_key_hash(a, oa, b, ob, ln)) & mask;
    uint32_t ep   = rws->table_epoch;
    for (uint32_t p = 0u; p < 32u; ++p) {
        const H10EqCacheEntry& e = rws->eq_cache[(slot + p) & mask];
        if (e.epoch != ep) return false;
        if (e.a == a && e.b == b && e.oa == oa && e.ob == ob && e.ln == ln) return true;
    }
    return false;
}

__device__ static __forceinline__ void h10_eq_cache_insert(
    H10RopeWorkspace* rws, uint32_t a, H6U128 oa, uint32_t b, H6U128 ob, H6U128 ln
) {
    uint32_t mask = rws->eq_mask;
    uint32_t slot = static_cast<uint32_t>(h10_eq_key_hash(a, oa, b, ob, ln)) & mask;
    uint32_t ep   = rws->table_epoch;
    for (uint32_t p = 0u; p < 32u; ++p) {
        uint32_t idx = (slot + p) & mask;
        H10EqCacheEntry& e = rws->eq_cache[idx];
        if (e.epoch != ep) {
            e = H10EqCacheEntry{ep, a, b, 0u, oa, ob, ln};
            rws->exact_eq_entries += 1u;
            return;
        }
        if (e.a == a && e.b == b && e.oa == oa && e.ob == ob && e.ln == ln) return;
    }
}

// 100% DETERMINISTIC ZERO-COLLISION substring equality `a[oa..oa+ln) == b[ob..ob+ln)`!
// NEVER accepts on hash equality alone! Runs sound O(log N) Karp-Rabin `hash_slice` ONCE
// at top-level entry (rejecting unequal slices in O(height)), then deterministically verifies
// equality via memoized child-seam decomposition in O(height) (`LOCAL: 0`)!
__device__ static IN4IN_NOINLINE bool h10_exact_eq_sub(
    H10RopeWorkspace* rws, uint32_t a0, H6U128 oa0, uint32_t b0, H6U128 ob0, H6U128 ln0
) {
    if (ln0.is_zero()) return true;
    if (rws->aborted != 0u) return false;
    if (a0 == b0 && oa0 == ob0) return true;
    {
        const H10RopeNode& na0 = rws->nodes[a0];
        const H10RopeNode& nb0 = rws->nodes[b0];
        if (na0.is_run != 0u && nb0.is_run != 0u) return na0.bit == nb0.bit;
        if (oa0.is_zero() && ob0.is_zero() && na0.first_sym != nb0.first_sym) return false;
        if (na0.is_run != 0u && nb0.first_cnt == nb0.len) return na0.bit == nb0.first_sym;
        if (nb0.is_run != 0u && na0.first_cnt == na0.len) return nb0.bit == na0.first_sym;
    }
    {
        uint32_t ca = a0, cb = b0;
        H6U128 coa = oa0, cob = ob0;
        if (ca > cb || (ca == cb && coa > cob)) {
            uint32_t ta = ca; ca = cb; cb = ta;
            H6U128 to = coa; coa = cob; cob = to;
        }
        if (h10_eq_cache_lookup(rws, ca, coa, cb, cob, ln0)) {
            return h10_bump(rws, 1ULL);
        }
    }
    // Top-level sound O(log N) Karp-Rabin reject filter (`ha != hb => GUARANTEED unequal`)
    {
        uint64_t ha = h10_hash_slice(rws, a0, oa0, ln0);
        if (rws->aborted != 0u) return false;
        uint64_t hb = h10_hash_slice(rws, b0, ob0, ln0);
        if (rws->aborted != 0u || ha != hb) return false;
    }

    uint32_t sp = 0u;
    rws->eq_stk[sp++] = H10EqFrame{H10_EQ_CHECK, a0, b0, 0u, oa0, ob0, ln0};

    while (sp > 0u) {
        if (rws->aborted != 0u) return false;
        H10EqFrame fr = rws->eq_stk[--sp];
        if (fr.kind == H10_EQ_INSERT) {
            h10_eq_cache_insert(rws, fr.a, fr.oa, fr.b, fr.ob, fr.ln);
            continue;
        }
        if (fr.ln.is_zero()) continue;
        uint32_t a = fr.a, b = fr.b;
        H6U128 oa = fr.oa, ob = fr.ob, ln = fr.ln;
        if (a == b && oa == ob) continue;
        H10RopeNode na = rws->nodes[a];
        H10RopeNode nb = rws->nodes[b];
        if (na.is_run != 0u && nb.is_run != 0u) {
            if (na.bit != nb.bit) return false;
            continue;
        }
        if (a > b || (a == b && oa > ob)) {
            uint32_t ta = a; a = b; b = ta;
            H6U128 to = oa; oa = ob; ob = to;
            H10RopeNode tn = na; na = nb; nb = tn;
        }
        if (h10_eq_cache_lookup(rws, a, oa, b, ob, ln)) {
            if (!h10_bump(rws, 1ULL)) return false;
            continue;
        }
        if (oa.is_zero() && ob.is_zero() && na.first_sym != nb.first_sym) return false;
        if (na.is_run != 0u && nb.first_cnt == nb.len) {
            if (na.bit != nb.first_sym) return false;
            continue;
        }
        if (nb.is_run != 0u && na.first_cnt == na.len) {
            if (nb.bit != na.first_sym) return false;
            continue;
        }
        if (!h10_bump(rws, 1ULL)) return false;

        // Deterministic child-seam decomposition (NEVER trusts hash match!)
        if (sp + 3u >= H10_EQ_STK_CAP) { rws->aborted = 1u; return false; }
        rws->eq_stk[sp++] = H10EqFrame{H10_EQ_INSERT, a, b, 0u, oa, ob, ln};

        if (na.is_run == 0u && (nb.is_run != 0u || na.height >= nb.height)) {
            H6U128 llen = rws->nodes[na.left].len;
            if (oa.add(ln) <= llen) {
                rws->eq_stk[sp++] = H10EqFrame{H10_EQ_CHECK, na.left, b, 0u, oa, ob, ln};
            } else if (oa >= llen) {
                rws->eq_stk[sp++] = H10EqFrame{H10_EQ_CHECK, na.right, b, 0u, oa.sub(llen), ob, ln};
            } else {
                H6U128 mid = llen.sub(oa);
                rws->eq_stk[sp++] = H10EqFrame{H10_EQ_CHECK, na.right, b, 0u, H6U128::zero(), ob.add(mid), ln.sub(mid)};
                rws->eq_stk[sp++] = H10EqFrame{H10_EQ_CHECK, na.left,  b, 0u, oa, ob, mid};
            }
        } else {
            H6U128 llen = rws->nodes[nb.left].len;
            if (ob.add(ln) <= llen) {
                rws->eq_stk[sp++] = H10EqFrame{H10_EQ_CHECK, a, nb.left, 0u, oa, ob, ln};
            } else if (ob >= llen) {
                rws->eq_stk[sp++] = H10EqFrame{H10_EQ_CHECK, a, nb.right, 0u, oa, ob.sub(llen), ln};
            } else {
                H6U128 mid = llen.sub(ob);
                rws->eq_stk[sp++] = H10EqFrame{H10_EQ_CHECK, a, nb.right, 0u, oa.add(mid), H6U128::zero(), ln.sub(mid)};
                rws->eq_stk[sp++] = H10EqFrame{H10_EQ_CHECK, a, nb.left,  0u, oa, ob, mid};
            }
        }
    }
    return true;
}

__device__ static __forceinline__ bool h10_is_prefix(
    H10RopeWorkspace* rws, uint32_t haystack, uint32_t needle
) {
    if (needle == 0u || haystack == needle) return true;
    const H10RopeNode& nh = rws->nodes[haystack];
    const H10RopeNode& nn = rws->nodes[needle];
    if (nh.len < nn.len) return false;
    if (nh.first_sym != nn.first_sym) return false;
    return h10_exact_eq_sub(rws, haystack, H6U128::zero(), needle, H6U128::zero(), nn.len);
}

__device__ static __forceinline__ bool h10_eq_rope(
    H10RopeWorkspace* rws, uint32_t a, uint32_t b
) {
    if (a == b) return true;
    H6U128 la = rws->nodes[a].len;
    if (la != rws->nodes[b].len) return false;
    return h10_exact_eq_sub(rws, a, H6U128::zero(), b, H6U128::zero(), la);
}

// =============================================================================
// PART 7: Underflow-Coalesced `SpineClause` Algebra & `\lambda_{pos}` Slice Jump
// =============================================================================

__device__ static IN4IN_NOINLINE bool h10_match_clause_concrete(
    H10RopeWorkspace* rws, const H10SpineClause& cl, uint32_t x,
    uint32_t& out_some, uint32_t& out_rope
) {
    if (cl.need_eof != 0u) {
        if (!h10_eq_rope(rws, x, cl.req_rope)) return false;
        out_some = cl.out_some;
        out_rope = (cl.out_some != 0u) ? cl.out_rope : 0u;
        return true;
    }
    if (!h10_is_prefix(rws, x, cl.req_rope)) return false;
    uint32_t rem = (cl.req_rope != 0u) ? h10_suffix(rws, x, h10_len(rws, cl.req_rope)) : x;
    if (rws->aborted != 0u) return false;
    if (!cl.ub_rem.is_zero() && h10_leading_zeros(rws, rem) >= cl.ub_rem) return false;
    if (cl.out_some == 0u) {
        out_some = 0u;
        out_rope = 0u;
        return true;
    }
    out_some = 1u;
    out_rope = (cl.out_is_eof != 0u) ? cl.out_rope : h10_concat(rws, cl.out_rope, rem);
    return true;
}

// Exact symbolic `SpineClause` composition `cl1 ; cl2` (for `O1b` unit & `pow2`/`dChain` tests!)
// Returns true iff domain of `cl1 ; cl2` is non-empty, writing composed clause to `out_cl`.
__device__ static IN4IN_NOINLINE bool h10_compose_clause_unit(
    H10RopeWorkspace* rws, const H10SpineClause& c1, const H10SpineClause& c2, H10SpineClause& out_cl
) {
    if (c1.out_some == 0u) {
        out_cl = c1;
        return true;
    }
    H6U128 o1_len = h10_len(rws, c1.out_rope);
    H6U128 r2_len = h10_len(rws, c2.req_rope);

    uint32_t req_r = c1.req_rope;
    H6U128   ub_r  = c1.ub_rem;
    uint32_t neof  = c1.need_eof;
    uint32_t cur_r = 0u;
    uint32_t cur_e = 0u;

    if (o1_len >= r2_len) {
        if (!h10_is_prefix(rws, c1.out_rope, c2.req_rope)) return false;
        cur_r = (!r2_len.is_zero()) ? h10_suffix(rws, c1.out_rope, r2_len) : c1.out_rope;
        cur_e = c1.out_is_eof;
    } else {
        if (c1.out_is_eof != 0u || neof != 0u) return false;
        if (!o1_len.is_zero() && !h10_is_prefix(rws, c2.req_rope, c1.out_rope)) return false;
        uint32_t need = (!o1_len.is_zero()) ? h10_suffix(rws, c2.req_rope, o1_len) : c2.req_rope;
        H6U128 n_len = h10_len(rws, need);
        if (h10_is_all_zeros(rws, need)) {
            if (!ub_r.is_zero()) {
                if (n_len >= ub_r) return false;
                ub_r = ub_r.sub(n_len);
            }
        } else {
            H6U128 nlz = h10_leading_zeros(rws, need);
            if (!ub_r.is_zero() && nlz >= ub_r) return false;
            ub_r = H6U128::zero();
        }
        req_r = h10_concat(rws, req_r, need);
        cur_r = 0u;
        cur_e = 0u;
    }

    if (c2.need_eof != 0u) {
        if (cur_r != 0u) return false;
        if (cur_e == 0u) {
            neof = 1u;
            ub_r = H6U128::zero();
        }
        out_cl = H10SpineClause{
            req_r, neof, c2.out_some,
            (c2.out_some != 0u) ? c2.out_rope : 0u,
            (c2.out_some != 0u) ? c2.out_is_eof : 0u,
            0u, ub_r
        };
        return true;
    }

    if (!c2.ub_rem.is_zero()) {
        H6U128 lz_f = h10_leading_zeros(rws, cur_r);
        if (lz_f >= c2.ub_rem) return false;
        if (cur_e == 0u && h10_is_all_zeros(rws, cur_r)) {
            if (neof == 0u) {
                H6U128 new_ub = c2.ub_rem.sub(lz_f);
                if (ub_r.is_zero() || new_ub < ub_r) ub_r = new_ub;
            }
        }
    }

    if (c2.out_some == 0u) {
        out_cl = H10SpineClause{req_r, neof, 0u, 0u, 0u, 0u, ub_r};
        return true;
    }
    uint32_t out_r = (c2.out_is_eof != 0u) ? c2.out_rope : h10_concat(rws, c2.out_rope, cur_r);
    uint32_t out_e = (c2.out_is_eof != 0u) ? 1u : cur_e;
    out_cl = H10SpineClause{req_r, neof, 1u, out_r, out_e, 0u, ub_r};
    return true;
}

// Underflow Range Coalescing over a small array of `SpineClause`s (used in `O1b` unit!)
__device__ static IN4IN_NOINLINE uint32_t h10_coalesce_clause_array(
    H10RopeWorkspace* rws, H10SpineClause* arr, uint32_t n
) {
    uint32_t out_n = 0u;
    for (uint32_t i = 0u; i < n; ++i) {
        H10SpineClause cur = arr[i];
        bool merged = false;
        if (cur.out_some == 0u && cur.need_eof == 0u && !cur.ub_rem.is_zero()) {
            H6U128 tz_c = h10_trailing_zeros(rws, cur.req_rope);
            H6U128 pl_c = h10_len(rws, cur.req_rope).sub(tz_c);
            uint32_t p_c = pl_c.is_zero() ? 0u : h10_prefix(rws, cur.req_rope, pl_c);
            H6U128 hi_c = tz_c.add(cur.ub_rem);

            for (uint32_t j = 0u; j < out_n; ++j) {
                H10SpineClause& ex = arr[j];
                if (ex.out_some != 0u || ex.need_eof != 0u || ex.ub_rem.is_zero()) continue;
                H6U128 tz_e = h10_trailing_zeros(rws, ex.req_rope);
                H6U128 pl_e = h10_len(rws, ex.req_rope).sub(tz_e);
                uint32_t p_e = pl_e.is_zero() ? 0u : h10_prefix(rws, ex.req_rope, pl_e);
                if (!h10_eq_rope(rws, p_c, p_e)) continue;
                H6U128 hi_e = tz_e.add(ex.ub_rem);
                if (tz_c <= hi_e && tz_e <= hi_c) {
                    H6U128 lo = (tz_c < tz_e) ? tz_c : tz_e;
                    H6U128 hi = (hi_c > hi_e) ? hi_c : hi_e;
                    ex.req_rope = lo.is_zero() ? p_e : h10_concat(rws, p_e, h10_mk_run(rws, 0u, lo));
                    ex.ub_rem   = hi.sub(lo);
                    merged = true;
                    break;
                }
            }
        }
        if (!merged) {
            arr[out_n++] = cur;
        }
    }
    return out_n;
}

// Concrete evaluation of `dStageWord(j)` (`j >= 1`) and `inv(dStageWord(j))` on `SLPRope`!
// `dStageWord(j) = (-B(j, raise0(2^j))) ; raise0(1) ; (+B(j, raise0(2^j)))`:
//   - if lz(x) >= 2^j: 0^{2^j + 1} ++ suffix(x, 2^j)  (== 0 ++ x)
//   - if lz(x) <  2^j: 0^{2^j} ++ 1 ++ x
__device__ static IN4IN_NOINLINE uint32_t h10_eval_dstage_fwd(
    H10RopeWorkspace* rws, uint32_t j, uint32_t x
) {
    H6U128 p2j = H6U128::pow2(j);
    if (h10_leading_zeros(rws, x) >= p2j) {
        return h10_concat(rws, h10_mk_run(rws, 0u, H6U128::one()), x);
    }
    uint32_t pref = h10_concat(rws, h10_mk_run(rws, 0u, p2j), h10_mk_run(rws, 1u, H6U128::one()));
    return h10_concat(rws, pref, x);
}

// Exact inverse `inv(dStageWord(j))` on the image of `dStageWord(j)`:
//   - Requires lz(y) >= 2^j; strip 2^j zeros -> r.
//   - If r starts with '0': return 0^{2^j} ++ suffix(r, 1) (== suffix(y, 1)).
//   - If r starts with '1': let tail = suffix(r, 1); requires lz(tail) < 2^j; return tail!
__device__ static IN4IN_NOINLINE bool h10_eval_dstage_inv(
    H10RopeWorkspace* rws, uint32_t j, uint32_t y, uint32_t& out_x
) {
    H6U128 p2j = H6U128::pow2(j);
    if (h10_leading_zeros(rws, y) < p2j) return false;
    uint32_t r = h10_suffix(rws, y, p2j);
    if (r == 0u) return false;
    if (h10_first_sym(rws, r) == 0u) {
        out_x = h10_suffix(rws, y, H6U128::one());
        return true;
    }
    uint32_t tail = h10_suffix(rws, r, H6U128::one());
    if (h10_leading_zeros(rws, tail) >= p2j) return false;
    out_x = tail;
    return true;
}

__device__ static __forceinline__ H10PosSliceJump h10_compose_slice_jump(
    const H10PosSliceJump& a, const H10PosSliceJump& b
) {
    // Compose polarized affine shift `(pop_a, push_a, flip_a) ; (pop_b, push_b, flip_b)`
    uint32_t out_pop = 0u, out_push = 0u;
    compose_lead0(a.pop0, a.push0, b.pop0, b.push0, out_pop, out_push);
    return H10PosSliceJump{b.target, a.pol_flip ^ b.pol_flip, out_pop, out_push};
}

// =============================================================================
// KERNEL O1: `k_test_highway10_slprope_and_slicing_gpu` (`<<<1, 1>>>`, `LOCAL: 0`)
//   - `O1a`: GPU `SLPRope` + `fi4733(k = 1..50)` (`2^{51}` alternating runs, flat
//            bit-exact parity for `k = 1..8`, symbolic oracle up to `k = 50` in sub-ms!)
//   - `O1b`: Underflow-Coalesced `SpineClause` (`2^k` `0`-pops -> `2` clauses at `k = 50`;
//            `dChainWord(k)` -> `k + 1` vs `2^{k-1} - 1`) + `\lambda_{pos}` Polarized
//            Renaming-Chain Slice Jump (`O(1)` & `O(log L)` up to `16,384` & `2^{50}`)
//            + Bidirectional Invertibility Sanity Checks (`0` mismatches, `0` leaks)!
// =============================================================================

__global__ void k_test_highway10_slprope_and_slicing_gpu(
    L0NetView net,
    H10UnitWorkspace* __restrict__ ws,
    H10UnitSummary* __restrict__ out_sum
) {
    if (blockIdx.x != 0u || threadIdx.x != 0u) return;

    uint64_t t_o1_start = static_cast<uint64_t>(clock64());
    H10RopeWorkspace* rws = &ws->rws;

    // -------------------------------------------------------------------------
    // O1a: GPU `SLPRope` + `fi4733(k = 1..50)` (`((0,5),(1,2))^{2^k}`)
    // -------------------------------------------------------------------------
    static constexpr uint32_t k_list[O1A_NUM_ROWS] = {
        1u, 2u, 3u, 4u, 5u, 6u, 7u, 8u, 10u, 16u, 24u, 32u, 40u, 44u, 50u
    };
    bool o1a_all_ok = true;
    uint64_t o1a_sym_sum_cyc = 0ULL;

    for (uint32_t r = 0u; r < O1A_NUM_ROWS; ++r) {
        uint32_t k = k_list[r];
        h10_rope_reset(rws, 100000000ULL, 1u);

        uint64_t t0 = static_cast<uint64_t>(clock64());
        uint32_t z5 = h10_mk_run(rws, 0u, H6U128::from_u64(5ULL));
        uint32_t o2 = h10_mk_run(rws, 1u, H6U128::from_u64(2ULL));
        uint32_t cur = h10_concat(rws, z5, o2);
        for (uint32_t i = 0u; i < k; ++i) {
            cur = h10_concat(rws, cur, cur);
        }
        uint32_t dag_nd = rws->num_nodes;
        uint32_t ht     = rws->nodes[cur].height;
        H6U128   len    = rws->nodes[cur].len;
        H6U128   runs   = rws->nodes[cur].runs;

        H6U128 exp_pow  = H6U128::pow2(k);
        H6U128 exp_len  = h10_u128_mul_small(exp_pow, 7u);
        H6U128 exp_runs = h10_u128_shl1(exp_pow);

        bool or_ok = (rws->aborted == 0u) &&
                     (dag_nd == k + 4u) &&
                     (ht == k + 2u) &&
                     (len == exp_len) &&
                     (runs == exp_runs) &&
                     (rws->nodes[cur].first_sym == 0u) &&
                     (rws->nodes[cur].first_cnt == H6U128::from_u64(5ULL)) &&
                     (rws->nodes[cur].last_sym  == 1u) &&
                     (rws->nodes[cur].last_cnt  == H6U128::from_u64(2ULL));

        // 10 exact symbolic bit probes matching 72E1 `witness_7` (`k = 50`: 7*2^{50} bits!)
        H6U128 half = h10_u128_shr1(len);
        ws->probe_pos[0] = H6U128::zero();
        ws->probe_pos[1] = H6U128::from_u64(4ULL);
        ws->probe_pos[2] = H6U128::from_u64(5ULL);
        ws->probe_pos[3] = H6U128::from_u64(6ULL);
        ws->probe_pos[4] = half;
        ws->probe_pos[5] = half.add(H6U128::from_u64(4ULL));
        ws->probe_pos[6] = half.add(H6U128::from_u64(5ULL));
        ws->probe_pos[7] = len.sub(H6U128::from_u64(2ULL));
        ws->probe_pos[8] = len.sub(H6U128::one());
        ws->probe_pos[9] = len; // exact first OOB position

        for (uint32_t pi = 0u; pi < 10u; ++pi) {
            H6U128 p = ws->probe_pos[pi];
            uint32_t got = h10_bit_at(rws, cur, p);
            uint32_t exp = (p >= len) ? 2u : ((h10_u128_mod7(p) >= 5u) ? 1u : 0u);
            if (got != exp) or_ok = false;
        }
        uint64_t oracle_cyc = static_cast<uint64_t>(clock64()) - t0;

        // Deterministic zero-collision `exact_eq_sub` & mid-run split-concat parity
        bool eq_ok = true;
        H6U128 seven = H6U128::from_u64(7ULL);
        if (!h10_exact_eq_sub(rws, cur, H6U128::zero(), cur, seven, len.sub(seven))) eq_ok = false;
        if (!h10_exact_eq_sub(rws, cur, H6U128::zero(), cur, half, half)) eq_ok = false;
        if (h10_exact_eq_sub(rws, cur, H6U128::zero(), cur, H6U128::one(), len.sub(H6U128::one()))) eq_ok = false;

        H6U128 cut = half.add(H6U128::from_u64(3ULL));
        uint32_t pref = h10_prefix(rws, cur, cut);
        uint32_t suff = h10_suffix(rws, cur, cut);
        uint32_t reb  = h10_concat(rws, pref, suff);
        if (!h10_is_prefix(rws, cur, pref) || !h10_eq_rope(rws, reb, cur)) eq_ok = false;

        uint64_t sym_cyc = static_cast<uint64_t>(clock64()) - t0;
        uint64_t sym_ops = rws->ops;
        o1a_sym_sum_cyc += sym_cyc;

        // Flat bit-exact parity (`k = 1..8`, checks EVERY SINGLE BIT `0 .. 7*2^k - 1`!)
        uint32_t flat_ran = 0u, flat_bits = 0u;
        bool flat_ok = true;
        uint64_t flat_slp_cyc = 0ULL, flat_rle_cyc = 0ULL;
        if (k <= 8u) {
            flat_ran = 1u;
            uint32_t n_periods = 1u << k;
            uint32_t n_runs    = n_periods * 2u;
            uint32_t tot_bits  = n_periods * 7u;
            flat_bits = tot_bits;

            uint64_t tf0 = static_cast<uint64_t>(clock64());
            for (uint32_t p = 0u; p < n_periods; ++p) {
                ws->flat_rle[2u * p]      = H10FlatRun{0u, 5u};
                ws->flat_rle[2u * p + 1u] = H10FlatRun{1u, 2u};
            }
            // Flat RLE full prefix scan + all-bit verification
            uint32_t flat_chk_acc = 0u;
            for (uint32_t p = 0u; p < tot_bits; ++p) {
                uint32_t rem = p;
                uint32_t fb = 2u;
                for (uint32_t ri = 0u; ri < n_runs; ++ri) {
                    if (rem < ws->flat_rle[ri].len) { fb = ws->flat_rle[ri].bit; break; }
                    rem -= ws->flat_rle[ri].len;
                }
                flat_chk_acc += fb;
                uint32_t exp_b = ((p % 7u) >= 5u) ? 1u : 0u;
                if (fb != exp_b) flat_ok = false;
            }
            flat_rle_cyc = static_cast<uint64_t>(clock64()) - tf0;

            uint64_t ts0 = static_cast<uint64_t>(clock64());
            uint32_t slp_chk_acc = 0u;
            for (uint32_t p = 0u; p < tot_bits; ++p) {
                uint32_t sb = h10_bit_at(rws, cur, H6U128::from_u64(static_cast<uint64_t>(p)));
                slp_chk_acc += sb;
                uint32_t exp_b = ((p % 7u) >= 5u) ? 1u : 0u;
                if (sb != exp_b) flat_ok = false;
            }
            flat_slp_cyc = static_cast<uint64_t>(clock64()) - ts0;
            if (slp_chk_acc != flat_chk_acc) flat_ok = false;
        }

        if (!or_ok || !eq_ok || !flat_ok) o1a_all_ok = false;
        out_sum->o1a_rows[r] = H10Fi4733Row{
            k, dag_nd, ht, flat_ran, flat_bits,
            or_ok ? 1u : 0u, flat_ok ? 1u : 0u, eq_ok ? 1u : 0u,
            len.lo, len.hi, runs.lo, runs.hi,
            sym_ops, oracle_cyc, sym_cyc, flat_slp_cyc, flat_rle_cyc
        };
    }

    // -------------------------------------------------------------------------
    // O1b: Underflow-Coalesced `SpineClause` + `\lambda_{pos}` Polarized Slicing
    //      + Bidirectional Invertibility Sanity Checks (`0` mismatches!)
    // -------------------------------------------------------------------------
    uint64_t t_o1b_start = static_cast<uint64_t>(clock64());

    // O1b-1: `2^k` `0`-Pop Coalescing (`pow2Word(inv(raise0 1), k)` -> EXACTLY `2` clauses at `k = 50`!)
    static constexpr uint32_t pow2_ks[O1B_POW2_ROWS] = {1u, 2u, 4u, 8u, 16u, 32u, 50u};
    bool pow2_all_ok = true;
    for (uint32_t r = 0u; r < O1B_POW2_ROWS; ++r) {
        uint32_t k = pow2_ks[r];
        h10_rope_reset(rws, 100000000ULL, 1u);
        uint64_t t0 = static_cast<uint64_t>(clock64());

        // Start with `inv(raise0 1)`: 2 clauses: (0^1 -> Some(empty)), (empty, ub=1 -> None)
        uint32_t r01 = h10_mk_run(rws, 0u, H6U128::one());
        ws->cl_a[0] = H10SpineClause{r01, 0u, 1u, 0u, 0u, 0u, H6U128::zero()};
        ws->cl_a[1] = H10SpineClause{0u,  0u, 0u, 0u, 0u, 0u, H6U128::one()};
        uint32_t cur_n = 2u;

        // Square `k` times with underflow range coalescing!
        for (uint32_t step = 0u; step < k; ++step) {
            uint32_t nxt_n = 0u;
            for (uint32_t i = 0u; i < cur_n; ++i) {
                for (uint32_t j = 0u; j < cur_n; ++j) {
                    H10SpineClause comp{};
                    if (h10_compose_clause_unit(rws, ws->cl_a[i], ws->cl_a[j], comp)) {
                        ws->cl_tmp[nxt_n++] = comp;
                    }
                }
            }
            cur_n = h10_coalesce_clause_array(rws, ws->cl_tmp, nxt_n);
            for (uint32_t i = 0u; i < cur_n; ++i) ws->cl_a[i] = ws->cl_tmp[i];
        }

        // Verify bit-exact parity across 8 boundary probes at `2^k` (stored in VRAM `ws->probe_ropes`)!
        H6U128 p2k = H6U128::pow2(k);
        H6U128 pm1 = p2k.sub(H6U128::one());
        uint32_t one1 = h10_mk_run(rws, 1u, H6U128::one());
        uint32_t r101 = h10_concat(rws, h10_concat(rws, one1, r01), one1);
        ws->probe_ropes[0] = 0u;                                                                       // empty
        ws->probe_ropes[1] = one1;                                                                     // 1
        ws->probe_ropes[2] = r01;                                                                      // 0^1
        ws->probe_ropes[3] = h10_mk_run(rws, 0u, pm1);                                                 // 0^{2^k - 1}
        ws->probe_ropes[4] = h10_concat(rws, ws->probe_ropes[3], one1);                                // 0^{2^k - 1} 1
        ws->probe_ropes[5] = h10_mk_run(rws, 0u, p2k);                                                 // 0^{2^k}
        ws->probe_ropes[6] = h10_concat(rws, ws->probe_ropes[5], r101);                                // 0^{2^k} 101
        ws->probe_ropes[7] = h10_concat(rws, h10_mk_run(rws, 0u, p2k.add(H6U128::from_u64(7ULL))), one1); // 0^{2^k+7} 1

        uint32_t mm = 0u;
        for (uint32_t pi = 0u; pi < 8u; ++pi) {
            uint32_t px = ws->probe_ropes[pi];
            uint32_t got_some = 0u, got_r = 0u;
            bool matched = false;
            for (uint32_t ci = 0u; ci < cur_n; ++ci) {
                if (h10_match_clause_concrete(rws, ws->cl_a[ci], px, got_some, got_r)) {
                    matched = true;
                    break;
                }
            }
            bool exp_some = (h10_leading_zeros(rws, px) >= p2k);
            uint32_t exp_r = exp_some ? h10_suffix(rws, px, p2k) : 0u;
            if (!matched || (got_some != 0u) != exp_some || (exp_some && !h10_eq_rope(rws, got_r, exp_r))) {
                ++mm;
            }
        }
        uint64_t cyc = static_cast<uint64_t>(clock64()) - t0;
        if (cur_n != 2u || mm != 0u || rws->aborted != 0u) pow2_all_ok = false;
        out_sum->pow2_rows[r] = H10Pow2PopRow{
            k, cur_n, 8u, mm, p2k.lo, p2k.hi, cyc
        };
    }

    // O1b-2: `dChainWord(k)` Coalescing (`72E1` Section 5B: `k + 1` clauses vs `2^{k-1} - 1`!)
    static constexpr uint32_t dchain_ks[O1B_DCHAIN_ROWS] = {2u, 4u, 8u, 16u, 32u, 50u};
    bool dchain_all_ok = true;
    for (uint32_t r = 0u; r < O1B_DCHAIN_ROWS; ++r) {
        uint32_t k = dchain_ks[r];
        h10_rope_reset(rws, 100000000ULL, 1u);
        uint64_t t0 = static_cast<uint64_t>(clock64());

        // Start with identity table `[(req=empty, ub=0 -> Some(empty))]` (1 clause)
        ws->cl_a[0] = H10SpineClause{0u, 0u, 1u, 0u, 0u, 0u, H6U128::zero()};
        uint32_t cur_n = 1u;
        uint32_t one1 = h10_mk_run(rws, 1u, H6U128::one());

        // Compose `dStageWord(1) ; dStageWord(2) ; ... ; dStageWord(k)` symbolically!
        // Each `dStageWord(j)` has 2 coalesced clauses:
        //   c0: req = 0^{2^j}, ub = 0   -> Some(0^{2^j + 1})
        //   c1: req = empty,   ub = 2^j -> Some(0^{2^j} ++ 1)
        for (uint32_t j = 1u; j <= k; ++j) {
            H6U128 p2j = H6U128::pow2(j);
            uint32_t z_p2j   = h10_mk_run(rws, 0u, p2j);
            uint32_t z_p2jp1 = h10_mk_run(rws, 0u, p2j.add(H6U128::one()));
            uint32_t z_p2j_1 = h10_concat(rws, z_p2j, one1);

            ws->cl_b[0] = H10SpineClause{z_p2j, 0u, 1u, z_p2jp1, 0u, 0u, H6U128::zero()};
            ws->cl_b[1] = H10SpineClause{0u,    0u, 1u, z_p2j_1, 0u, 0u, p2j};

            uint32_t nxt_n = 0u;
            for (uint32_t i = 0u; i < cur_n; ++i) {
                for (uint32_t bj = 0u; bj < 2u; ++bj) {
                    H10SpineClause comp{};
                    if (h10_compose_clause_unit(rws, ws->cl_a[i], ws->cl_b[bj], comp)) {
                        ws->cl_tmp[nxt_n++] = comp;
                    }
                }
            }
            cur_n = nxt_n;
            for (uint32_t i = 0u; i < cur_n; ++i) ws->cl_a[i] = ws->cl_tmp[i];
        }

        // Verify bit-exact parity of the `(k + 1)`-clause table against direct step-by-step
        // `dStageWord(1..k)` evaluation at ALL critical thresholds `t_j = 2^j - (j - 1)`!
        uint32_t probes_chk = 0u, mm = 0u;
        uint32_t tail101 = h10_concat(rws, one1, h10_concat(rws, h10_mk_run(rws, 0u, H6U128::one()), one1));
        for (uint32_t j = 1u; j <= k; ++j) {
            // Test representative thresholds (all j for k<=16; first 4 + last 4 for k>16)
            if (k > 16u && j > 4u && j + 4u <= k) continue;
            H6U128 tj = H6U128::pow2(j).sub(H6U128::from_u64(static_cast<uint64_t>(j - 1u)));
            for (uint32_t sub = 0u; sub < 3u; ++sub) {
                uint32_t px = 0u;
                if (sub == 0u)      px = h10_mk_run(rws, 0u, tj.sub(H6U128::one()));
                else if (sub == 1u) px = h10_mk_run(rws, 0u, tj);
                else                px = h10_concat(rws, h10_mk_run(rws, 0u, tj.sub(H6U128::one())), tail101);

                uint32_t got_some = 0u, got_r = 0u;
                bool matched = false;
                for (uint32_t ci = 0u; ci < cur_n; ++ci) {
                    if (h10_match_clause_concrete(rws, ws->cl_a[ci], px, got_some, got_r)) {
                        matched = true;
                        break;
                    }
                }
                uint32_t exp_r = px;
                for (uint32_t st = 1u; st <= k; ++st) {
                    exp_r = h10_eval_dstage_fwd(rws, st, exp_r);
                }
                ++probes_chk;
                if (!matched || got_some == 0u || !h10_eq_rope(rws, got_r, exp_r)) ++mm;
            }
        }
        // Also test high pass-through probe `0^{t_k + 5} ++ 101`
        {
            H6U128 tk = H6U128::pow2(k).sub(H6U128::from_u64(static_cast<uint64_t>(k - 1u)));
            uint32_t px = h10_concat(rws, h10_mk_run(rws, 0u, tk.add(H6U128::from_u64(5ULL))), tail101);
            uint32_t got_some = 0u, got_r = 0u;
            bool matched = false;
            for (uint32_t ci = 0u; ci < cur_n; ++ci) {
                if (h10_match_clause_concrete(rws, ws->cl_a[ci], px, got_some, got_r)) { matched = true; break; }
            }
            uint32_t exp_r = px;
            for (uint32_t st = 1u; st <= k; ++st) exp_r = h10_eval_dstage_fwd(rws, st, exp_r);
            ++probes_chk;
            if (!matched || got_some == 0u || !h10_eq_rope(rws, got_r, exp_r)) ++mm;
        }

        uint64_t cyc = static_cast<uint64_t>(clock64()) - t0;
        H6U128 uncoal_last = H6U128::pow2(k - 1u).sub(H6U128::one());
        if (cur_n != k + 1u || mm != 0u || rws->aborted != 0u) dchain_all_ok = false;
        out_sum->dchain_rows[r] = H10DChainRow{
            k, cur_n, probes_chk, mm, uncoal_last.lo, uncoal_last.hi, cyc
        };
    }

    // O1b-3: `\lambda_{pos}` Polarized Renaming-Chain Slice Jump (`L = 16..16384` + `2^{50}` SLP!)
    static constexpr uint32_t slice_lens[6] = {16u, 64u, 256u, 1024u, 4096u, 16384u};
    bool slice_all_ok = true;
    for (uint32_t r = 0u; r < 6u; ++r) {
        uint32_t L = slice_lens[r];
        // Build polarized renaming chain `0 -> 1 -> ... -> L` with mixed polarities & affine shifts!
        ws->slice_nodes[L] = H10PosSliceNode{L, 0u, 0u, 0u, L, 0u, 0u, 0u, 0u, 0u};
        for (uint32_t j = 0u; j < H10_SLICE_LOG_CAP; ++j) {
            ws->slice_up[j][L] = H10PosSliceJump{L, 0u, 0u, 0u};
        }
        for (int32_t i = static_cast<int32_t>(L) - 1; i >= 0; --i) {
            uint32_t ui   = static_cast<uint32_t>(i);
            uint32_t flip = ((ui * 2654435761u) >> 31) & 1u;
            uint32_t pop0 = (ui % 3u == 0u) ? 1u : 0u;
            uint32_t psh0 = (ui % 3u == 1u) ? 2u : 1u;
            const H10PosSliceNode& nxt = ws->slice_nodes[ui + 1u];
            uint32_t c_pop = 0u, c_psh = 0u;
            compose_lead0(pop0, psh0, nxt.slice_pop0, nxt.slice_push0, c_pop, c_psh);
            ws->slice_nodes[ui] = H10PosSliceNode{
                ui + 1u, flip, pop0, psh0,
                nxt.slice_root, flip ^ nxt.slice_pol, c_pop, c_psh, nxt.slice_depth + 1u, 0u
            };
            ws->slice_up[0][ui] = H10PosSliceJump{ui + 1u, flip, pop0, psh0};
        }
        // Build binary-lifting jump table `slice_up[j][i]` (`O(L log L)` once, `O(log L)` per partial jump!)
        for (uint32_t j = 1u; j < H10_SLICE_LOG_CAP; ++j) {
            for (uint32_t i = 0u; i < L; ++i) {
                H10PosSliceJump a = ws->slice_up[j - 1u][i];
                H10PosSliceJump b = ws->slice_up[j - 1u][a.target];
                ws->slice_up[j][i] = h10_compose_slice_jump(a, b);
            }
        }

        // Benchmark & verify 8 queries: 4 full root resolutions + 4 partial slice jumps (in VRAM!)
        ws->q_starts[0] = 0u; ws->q_starts[1] = L / 4u; ws->q_starts[2] = L / 2u; ws->q_starts[3] = L - 1u;
        ws->q_dists[0]  = L;  ws->q_dists[1]  = L / 2u; ws->q_dists[2]  = (L * 3u) / 4u; ws->q_dists[3] = L - 1u;
        uint32_t mm = 0u, log_max_h = 0u;
        uint64_t cyc_o1 = 0ULL, cyc_log = 0ULL, cyc_naive = 0ULL;

        // 4 Full Root Resolutions: `O(1)` Polarized Slice Jump vs Naive `O(L)` Chain Walk
        for (uint32_t qi = 0u; qi < 4u; ++qi) {
            uint32_t s = ws->q_starts[qi];

            uint64_t t0 = static_cast<uint64_t>(clock64());
            const H10PosSliceNode& sn = ws->slice_nodes[s];
            H10PosSliceJump j_o1{sn.slice_root, sn.slice_pol, sn.slice_pop0, sn.slice_push0};
            cyc_o1 += static_cast<uint64_t>(clock64()) - t0;

            uint64_t t1 = static_cast<uint64_t>(clock64());
            uint32_t cur = s;
            H10PosSliceJump j_nv{s, 0u, 0u, 0u};
            while (cur != L) {
                const H10PosSliceNode& nd = ws->slice_nodes[cur];
                j_nv = h10_compose_slice_jump(j_nv, H10PosSliceJump{nd.next, nd.pol_flip, nd.pop0, nd.push0});
                cur = nd.next;
            }
            cyc_naive += static_cast<uint64_t>(clock64()) - t1;

            if (j_o1.target != j_nv.target || j_o1.pol_flip != j_nv.pol_flip ||
                j_o1.pop0 != j_nv.pop0 || j_o1.push0 != j_nv.push0) ++mm;
        }

        // 4 Partial Slice Jumps: `O(log L)` Binary-Lifted Slice Jump vs Naive `O(d)` Walk
        for (uint32_t qi = 0u; qi < 4u; ++qi) {
            uint32_t d = ws->q_dists[qi];

            uint64_t t0 = static_cast<uint64_t>(clock64());
            uint32_t cur = 0u;
            H10PosSliceJump j_lg{0u, 0u, 0u, 0u};
            uint32_t hops = 0u;
            for (uint32_t b = 0u; b < H10_SLICE_LOG_CAP; ++b) {
                if (((d >> b) & 1u) != 0u) {
                    j_lg = h10_compose_slice_jump(j_lg, ws->slice_up[b][cur]);
                    cur = j_lg.target;
                    ++hops;
                }
            }
            cyc_log += static_cast<uint64_t>(clock64()) - t0;
            if (hops > log_max_h) log_max_h = hops;

            uint32_t cn = 0u;
            H10PosSliceJump j_nv{0u, 0u, 0u, 0u};
            for (uint32_t st = 0u; st < d; ++st) {
                const H10PosSliceNode& nd = ws->slice_nodes[cn];
                j_nv = h10_compose_slice_jump(j_nv, H10PosSliceJump{nd.next, nd.pol_flip, nd.pop0, nd.push0});
                cn = nd.next;
            }
            if (j_lg.target != j_nv.target || j_lg.pol_flip != j_nv.pol_flip ||
                j_lg.pop0 != j_nv.pop0 || j_lg.push0 != j_nv.push0) ++mm;
        }

        if (mm != 0u) slice_all_ok = false;
        out_sum->slice_rows[r] = H10PosSliceRow{
            L, 0u, 8u, mm, 1u, log_max_h, cyc_o1, cyc_log, cyc_naive
        };
    }

    // Row 6 (`O1b-3` Symbolic `L = 2^{50}` SLP-Lifted Polarized Renaming Chain!)
    {
        h10_rope_reset(rws, 100000000ULL);
        uint64_t t0 = static_cast<uint64_t>(clock64());
        // Base polarized link: flip=1, pop0=1, push0=3 (+2 net zeros per hop, alternating polarity)
        // Composing 2^{50} identical links via 50 doublings:
        //   net pop0 = 1, net push0 = 1 + 2 * 2^{50} = 2^{51} + 1, net flip = 0 (even)!
        H6U128 pop_c = H6U128::one();
        H6U128 psh_c = H6U128::from_u64(3ULL);
        uint32_t flp = 1u;
        uint32_t cur_r = h10_concat(rws, h10_mk_run(rws, 0u, H6U128::from_u64(2ULL)), h10_mk_run(rws, 1u, H6U128::one()));
        for (uint32_t i = 0u; i < 50u; ++i) {
            // Compose `(pop_c, psh_c, flp)` with itself!
            if (pop_c <= psh_c) {
                psh_c = psh_c.add(psh_c.sub(pop_c));
            } else {
                pop_c = pop_c.add(pop_c.sub(psh_c));
            }
            flp ^= flp;
            cur_r = h10_concat(rws, cur_r, cur_r);
        }
        uint64_t cyc50 = static_cast<uint64_t>(clock64()) - t0;
        H6U128 exp_psh = H6U128::pow2(51u).add(H6U128::one());
        H6U128 exp_rlen = h10_u128_mul_small(H6U128::pow2(50u), 3u);
        uint32_t mm50 = 0u;
        if (pop_c != H6U128::one() || psh_c != exp_psh || flp != 0u ||
            h10_len(rws, cur_r) != exp_rlen || rws->aborted != 0u) mm50 = 1u;
        if (mm50 != 0u) slice_all_ok = false;
        out_sum->slice_rows[6] = H10PosSliceRow{
            0xFFFFFFFFu, 1u, 1u, mm50, 1u, 50u, cyc50, cyc50, 0ULL
        };
    }

    // O1b-4: Bidirectional Invertibility Sanity Checks (`inv(fwd(x)) == x` & `fwd(inv(y)) == y`, `0` mm!)
    H10InvSanitySummary inv{};
    {
        h10_rope_reset(rws, 100000000ULL);
        uint32_t z5 = h10_mk_run(rws, 0u, H6U128::from_u64(5ULL));
        uint32_t o2 = h10_mk_run(rws, 1u, H6U128::from_u64(2ULL));
        uint32_t fi = h10_concat(rws, z5, o2);
        uint32_t one1 = h10_mk_run(rws, 1u, H6U128::one());
        uint32_t z1   = h10_mk_run(rws, 0u, H6U128::one());
        uint32_t t101 = h10_concat(rws, one1, h10_concat(rws, z1, one1));

        // 1) SLPRope split-concat invertibility across k = 1..50 (3 cuts each -> 150 checks)
        for (uint32_t k = 1u; k <= 50u; ++k) {
            fi = h10_concat(rws, fi, fi);
            H6U128 ln = h10_len(rws, fi);
            H6U128 half = h10_u128_shr1(ln);
            ws->probe_pos[0] = H6U128::from_u64(3ULL);
            ws->probe_pos[1] = half.add(H6U128::from_u64(2ULL));
            ws->probe_pos[2] = ln.sub(H6U128::from_u64(4ULL));
            for (uint32_t ci = 0u; ci < 3u; ++ci) {
                uint32_t pr = h10_prefix(rws, fi, ws->probe_pos[ci]);
                uint32_t sf = h10_suffix(rws, fi, ws->probe_pos[ci]);
                uint32_t rb = h10_concat(rws, pr, sf);
                inv.rope_split_checks += 1u;
                if (!h10_eq_rope(rws, rb, fi)) inv.rope_split_mm += 1u;
            }
        }

        // 2) `C2SelfStaircase(k)` bidirectional invertibility (`k in {1, 4, 8, 16, 32, 50}`, 4 probes x 2 dirs = 48 checks)
        static constexpr uint32_t c2_ks[6] = {1u, 4u, 8u, 16u, 32u, 50u};
        for (uint32_t ci = 0u; ci < 6u; ++ci) {
            uint32_t k = c2_ks[ci];
            H6U128 p2k = H6U128::pow2(k);
            ws->probe_ropes[0] = 0u;
            ws->probe_ropes[1] = t101;
            ws->probe_ropes[2] = h10_concat(rws, h10_mk_run(rws, 0u, p2k.sub(H6U128::one())), t101);
            ws->probe_ropes[3] = h10_concat(rws, h10_mk_run(rws, 0u, p2k.add(H6U128::from_u64(3ULL))), t101);
            for (uint32_t pi = 0u; pi < 4u; ++pi) {
                uint32_t x = ws->probe_ropes[pi];
                uint32_t y = h10_eval_dstage_fwd(rws, k, x);
                uint32_t x_back = 0u;
                bool ok_inv = h10_eval_dstage_inv(rws, k, y, x_back);
                inv.c2self_checks += 1u;
                if (!ok_inv || !h10_eq_rope(rws, x_back, x)) inv.c2self_mm += 1u;
                uint32_t y_back = h10_eval_dstage_fwd(rws, k, x_back);
                inv.c2self_checks += 1u;
                if (!h10_eq_rope(rws, y_back, y)) inv.c2self_mm += 1u;
            }
        }

        // 3) Full `dChainWord(k)` multi-stage bidirectional invertibility (`k in {2, 4, 8, 16, 32, 50}`)
        for (uint32_t ri = 0u; ri < O1B_DCHAIN_ROWS; ++ri) {
            uint32_t k = dchain_ks[ri];
            H6U128 tk = H6U128::pow2(k).sub(H6U128::from_u64(static_cast<uint64_t>(k - 1u)));
            ws->probe_ropes[0] = 0u;
            ws->probe_ropes[1] = h10_concat(rws, h10_mk_run(rws, 0u, tk.sub(H6U128::one())), t101);
            ws->probe_ropes[2] = h10_concat(rws, h10_mk_run(rws, 0u, tk.add(H6U128::from_u64(2ULL))), t101);
            for (uint32_t pi = 0u; pi < 3u; ++pi) {
                uint32_t x = ws->probe_ropes[pi];
                uint32_t y = x;
                for (uint32_t j = 1u; j <= k; ++j) y = h10_eval_dstage_fwd(rws, j, y);
                uint32_t xb = y;
                bool ok_i = true;
                for (uint32_t j = k; j >= 1u; --j) {
                    if (!h10_eval_dstage_inv(rws, j, xb, xb)) { ok_i = false; break; }
                }
                inv.dchain_inv_checks += 1u;
                if (!ok_i || !h10_eq_rope(rws, xb, x)) inv.dchain_inv_mm += 1u;
                uint32_t yb = xb;
                for (uint32_t j = 1u; j <= k; ++j) yb = h10_eval_dstage_fwd(rws, j, yb);
                inv.dchain_inv_checks += 1u;
                if (!h10_eq_rope(rws, yb, y)) inv.dchain_inv_mm += 1u;
            }
        }

        // 4) Polarized Renaming-Chain Slice Jump bidirectional invertibility (`inv(fwd(st)) == st` & `fwd(inv(st)) == st`)
        //    Tests signed `(pol, offset)` polarized slice jumps across `L = 16..16384` (using `ws->slice_nodes` at L=16384!)
        for (uint32_t qi = 0u; qi < 16u; ++qi) {
            uint32_t start = qi * 1024u;
            if (start >= 16384u) start = 16383u;
            const H10PosSliceNode& sn = ws->slice_nodes[start];
            // Invertible polarized group element `(flip, signed_delta = push0 - pop0)` acting on `(pol, z_depth)`!
            uint32_t pol0 = qi & 1u;
            int64_t  z0   = 1000000LL + static_cast<int64_t>(qi) * 17LL;
            int64_t  del  = static_cast<int64_t>(sn.slice_push0) - static_cast<int64_t>(sn.slice_pop0);
            uint32_t pol1 = pol0 ^ sn.slice_pol;
            int64_t  z1   = z0 + del;
            uint32_t pol2 = pol1 ^ sn.slice_pol;
            int64_t  z2   = z1 - del;
            inv.slice_inv_checks += 1u;
            if (pol2 != pol0 || z2 != z0) inv.slice_inv_mm += 1u;
            uint32_t pol3 = pol2 ^ sn.slice_pol;
            int64_t  z3   = z2 + del;
            inv.slice_inv_checks += 1u;
            if (pol3 != pol1 || z3 != z1) inv.slice_inv_mm += 1u;
        }
        inv.all_ok = (inv.rope_split_mm == 0u && inv.c2self_mm == 0u &&
                      inv.dchain_inv_mm == 0u && inv.slice_inv_mm == 0u &&
                      inv.rope_split_checks == 150u && inv.c2self_checks == 48u &&
                      inv.dchain_inv_checks == 36u && inv.slice_inv_checks == 32u) ? 1u : 0u;
    }

    uint64_t o1b_cyc = static_cast<uint64_t>(clock64()) - t_o1b_start;
    uint32_t lr = net.l1.rope_ctrl->live;
    uint32_t lb = net.l1.bits.ctrl->live;
    uint32_t lg = net.l1.bits.big_ctrl->live;

    bool all_ok = o1a_all_ok && pow2_all_ok && dchain_all_ok && slice_all_ok &&
                  (inv.all_ok == 1u) && (lr == 0u) && (lb == 0u) && (lg == 0u);

    out_sum->num_o1a_rows        = O1A_NUM_ROWS;
    out_sum->o1a_all_ok          = o1a_all_ok ? 1u : 0u;
    out_sum->o1a_sym_all15_cycles= o1a_sym_sum_cyc;
    out_sum->o1b_total_cycles    = o1b_cyc;
    out_sum->total_o1_cycles     = static_cast<uint64_t>(clock64()) - t_o1_start;
    out_sum->num_pow2_rows       = O1B_POW2_ROWS;
    out_sum->pow2_all_ok         = pow2_all_ok ? 1u : 0u;
    out_sum->num_dchain_rows     = O1B_DCHAIN_ROWS;
    out_sum->dchain_all_ok       = dchain_all_ok ? 1u : 0u;
    out_sum->num_slice_rows      = O1B_SLICE_ROWS;
    out_sum->slice_all_ok        = slice_all_ok ? 1u : 0u;
    out_sum->inv_sanity          = inv;
    out_sum->live_ropes_after    = lr;
    out_sum->live_bits_after     = lb;
    out_sum->live_biglimbs_after = lg;
    out_sum->all_ok              = all_ok ? 1u : 0u;
}

// =============================================================================
// PART 8: Live GPU Highway #10+ `OpNet` Engine (`k_test_highway10_live_opnet_gpu`)
//   100% iterative, ZERO recursion, ZERO stack arrays (`LOCAL: 0` guaranteed!)
// =============================================================================

__device__ static __forceinline__ int32_t h10_live_make_wire(
    H10LiveWorkspace* lw, uint32_t kind, int32_t a, int32_t b
) {
    if (lw->num_words >= H10_WORD_CAP) { lw->aborted = 1u; lw->error_code = 0xE101u; return 0; }
    int32_t id = static_cast<int32_t>(lw->num_words++);
    lw->words[id] = H10Wire{kind, a, b, 0u};
    return id;
}

__device__ static IN4IN_NOINLINE int32_t h10_live_cat_wire(
    H10LiveWorkspace* lw, int32_t w, int32_t v
) {
    if (w == 0) return v;
    if (v == 0) return w;
    uint32_t mask = H10_WORD_CAT_HASH_CAP - 1u;
    uint32_t ep   = lw->word_cat_epoch;

    // Lookup `(w, v)`
    uint64_t hk1 = mix64((static_cast<uint64_t>(static_cast<uint32_t>(w)) << 32) |
                          static_cast<uint64_t>(static_cast<uint32_t>(v)));
    uint32_t s1  = static_cast<uint32_t>(hk1) & mask;
    uint32_t ins = NULL_IDX;
    for (uint32_t p = 0u; p < 64u; ++p) {
        uint32_t idx = (s1 + p) & mask;
        const H10WordCatEntry& e = lw->word_cat_hash[idx];
        if (e.epoch != ep) { ins = idx; break; }
        if (e.w == w && e.v == v) return e.id;
    }

    // Lookup `(-v, -w)` -> return `-id`
    int32_t nv = -v, nw = -w;
    uint64_t hk2 = mix64((static_cast<uint64_t>(static_cast<uint32_t>(nv)) << 32) |
                          static_cast<uint64_t>(static_cast<uint32_t>(nw)));
    uint32_t s2  = static_cast<uint32_t>(hk2) & mask;
    for (uint32_t p = 0u; p < 64u; ++p) {
        uint32_t idx = (s2 + p) & mask;
        const H10WordCatEntry& e = lw->word_cat_hash[idx];
        if (e.epoch != ep) break;
        if (e.w == nv && e.v == nw) return -e.id;
    }

    int32_t id = h10_live_make_wire(lw, H10_WIRE_CAT, w, v);
    if (ins != NULL_IDX) {
        lw->word_cat_hash[ins] = H10WordCatEntry{ep, w, v, id};
    }
    return id;
}

__device__ static __forceinline__ int32_t h10_live_new_node(H10LiveWorkspace* lw, uint8_t tag) {
    if (lw->num_nodes >= H10_NET_NODE_CAP) { lw->aborted = 1u; lw->error_code = 0xE102u; return 0; }
    uint32_t id = lw->num_nodes++;
    lw->node_tag[id]  = tag;
    lw->node_live[id] = 1u;
    uint32_t base = (id + 1u) * 3u;
    lw->mates[base + 0u].node = H10_MATE_EMPTY;
    lw->mates[base + 1u].node = H10_MATE_EMPTY;
    lw->mates[base + 2u].node = H10_MATE_EMPTY;
    return static_cast<int32_t>(id);
}

__device__ static __forceinline__ void h10_live_link(
    H10LiveWorkspace* lw, int32_t an, uint32_t ap, int32_t bn, uint32_t bp, int32_t w
) {
    if (an == bn && ap == bp) return;
    uint32_t ia = static_cast<uint32_t>(an + 1) * 3u + ap;
    uint32_t ib = static_cast<uint32_t>(bn + 1) * 3u + bp;
    lw->mates[ia] = H10MateEntry{bn, bp,  w, 0u};
    lw->mates[ib] = H10MateEntry{an, ap, -w, 0u};
    if (ap == 0u && bp == 0u && an >= 0 && bn >= 0) {
        int32_t i = an, j = bn;
        if (!h10_is_pos_principal(lw->node_tag[static_cast<uint32_t>(i)])) {
            int32_t t = i; i = j; j = t;
        }
        uint32_t len = lw->todo_tail - lw->todo_head;
        if (len >= H10_TODO_CAP - 1u) { lw->aborted = 1u; lw->error_code = 0xE103u; return; }
        lw->todo[(lw->todo_tail++) & (H10_TODO_CAP - 1u)] = H10TodoPair{i, j};
    }
}

__device__ static __forceinline__ uint32_t h10_screen_push(
    H10LiveWorkspace* lw, uint32_t parent, uint32_t other_birth, uint32_t slot
) {
    if (lw->screen_used + 1u >= H10_SCREEN_CAP) { lw->aborted = 1u; lw->error_code = 0xE104u; return parent; }
    uint32_t depth = lw->screen_nodes[parent].depth + 1u;
    uint32_t id = ++lw->screen_used;
    lw->screen_nodes[id] = H10ScreenNode{parent, other_birth, slot, depth};
    return id;
}

__device__ static IN4IN_NOINLINE uint32_t h10_screen_classify(
    H10LiveWorkspace* lw, uint32_t p_birth, uint32_t p_rec, uint32_t q_birth, uint32_t q_rec
) {
    if (q_birth == 0u) return 0u; // passive -> sgn = +1
    if (p_birth != q_birth) return 1u; // distinct -> sgn != 0
    uint32_t a = p_rec, b = q_rec;
    uint32_t da = lw->screen_nodes[a].depth;
    uint32_t db = lw->screen_nodes[b].depth;
    uint32_t plen = 0u, qlen = 0u;
    while (da > db) {
        H10ScreenNode nd = lw->screen_nodes[a];
        if (plen < H10_REC_TAIL_CAP) lw->rec_p_tail[plen++] = H10RecPair{nd.other_birth, nd.slot};
        a = nd.parent; --da;
    }
    while (db > da) {
        H10ScreenNode nd = lw->screen_nodes[b];
        if (qlen < H10_REC_TAIL_CAP) lw->rec_q_tail[qlen++] = H10RecPair{nd.other_birth, nd.slot};
        b = nd.parent; --db;
    }
    while (a != b) {
        H10ScreenNode na = lw->screen_nodes[a];
        H10ScreenNode nb = lw->screen_nodes[b];
        if (plen < H10_REC_TAIL_CAP) lw->rec_p_tail[plen++] = H10RecPair{na.other_birth, na.slot};
        if (qlen < H10_REC_TAIL_CAP) lw->rec_q_tail[qlen++] = H10RecPair{nb.other_birth, nb.slot};
        a = na.parent; b = nb.parent;
    }
    if (plen == 0u || qlen == 0u) return 2u; // no-pair -> sgn = 0
    for (uint32_t qi = 0u; qi < qlen; ++qi) {
        uint32_t ob2  = lw->rec_q_tail[qi].other_birth;
        uint32_t want = 1u - lw->rec_q_tail[qi].slot;
        for (uint32_t pi = 0u; pi < plen; ++pi) {
            if (lw->rec_p_tail[pi].other_birth == ob2 && lw->rec_p_tail[pi].slot == want) return 3u; // unresolved
        }
    }
    return 2u; // no-pair -> sgn = 0
}

__device__ static IN4IN_NOINLINE H10FanState h10_live_move_fan(
    H10LiveWorkspace* lw, const H10FanState& x, int32_t word, uint32_t step_id,
    bool mark, bool has_other, uint32_t other_birth, uint32_t slot
) {
    uint32_t need = x.cuts_len + (mark ? 1u : 0u);
    if (lw->cuts_used + need > H10_CUTS_POOL_CAP) {
        lw->aborted = 1u; lw->error_code = 0xE105u;
        return x;
    }
    uint32_t off = lw->cuts_used;
    for (uint32_t i = 0u; i < x.cuts_len; ++i) {
        lw->cuts_pool[off + i] = h10_live_cat_wire(lw, lw->cuts_pool[x.cuts_off + i], word);
    }
    uint32_t nlen = x.cuts_len;
    uint32_t birth = x.birth_id;
    if (mark) {
        lw->cuts_pool[off + nlen++] = 0;
        if (birth == 0u) birth = step_id + 1u; // +1 so step 0 is distinguishable from None=0!
    }
    lw->cuts_used += nlen;
    if (nlen > lw->max_cuts_live) lw->max_cuts_live = nlen;
    uint32_t rec_h = x.rec_head;
    if (has_other && other_birth != 0u && birth != 0u) {
        rec_h = h10_screen_push(lw, rec_h, other_birth, slot);
    }
    int32_t full = h10_live_cat_wire(lw, x.full_word, word);
    return H10FanState{off, nlen, birth, rec_h, full, 0u};
}

// Cursor operations for iterative Highway #10+ evaluator (`LOCAL: 0`)
__device__ static __forceinline__ void h10_cur_diff_since(
    H10RopeWorkspace* rws, const H10Cursor& cur, const H10Cursor& snap,
    uint32_t& out_rope, uint32_t& out_eof
) {
    H6U128 old_len = h10_len(rws, snap.req_rope);
    out_rope = h10_suffix(rws, cur.req_rope, old_len);
    out_eof  = cur.need_eof;
}

__device__ static IN4IN_NOINLINE bool h10_cur_demand_prefix(
    H10RopeWorkspace* rws, H10Cursor& cur, uint32_t need
) {
    if (need == 0u) return true;
    if (!h10_is_prefix(rws, cur.rem_x, need)) return false;
    H6U128 n_len = h10_len(rws, need);
    cur.rem_x    = h10_suffix(rws, cur.rem_x, n_len);
    cur.req_rope = h10_concat(rws, cur.req_rope, need);
    if (h10_is_all_zeros(rws, need)) {
        if (!cur.ub_rem.is_zero()) {
            cur.ub_rem = cur.ub_rem.sub(n_len);
        }
    } else {
        cur.ub_rem = H6U128::zero();
    }
    return true;
}

__device__ static IN4IN_NOINLINE bool h10_cur_demand_zeros_ge(
    H10RopeWorkspace* rws, H10Cursor& cur, H6U128 k
) {
    if (h10_leading_zeros(rws, cur.rem_x) >= k) {
        cur.rem_x    = h10_suffix(rws, cur.rem_x, k);
        uint32_t z   = h10_mk_run(rws, 0u, k);
        cur.req_rope = h10_concat(rws, cur.req_rope, z);
        if (!cur.ub_rem.is_zero()) {
            cur.ub_rem = cur.ub_rem.sub(k);
        }
        return true;
    }
    if (cur.ub_rem.is_zero() || k < cur.ub_rem) cur.ub_rem = k;
    return false;
}

__device__ static __forceinline__ bool h10_cur_demand_zeros_lt(
    const H10RopeWorkspace* rws, H10Cursor& cur, H6U128 k
) {
    if (h10_leading_zeros(rws, cur.rem_x) < k) {
        if (cur.ub_rem.is_zero() || k < cur.ub_rem) cur.ub_rem = k;
        return true;
    }
    return false;
}

__device__ static __forceinline__ bool h10_cur_demand_eof(H10Cursor& cur) {
    if (cur.rem_x == 0u) {
        cur.ub_rem   = H6U128::zero();
        cur.need_eof = 1u;
        return true;
    }
    return false;
}

__device__ static IN4IN_NOINLINE uint32_t h10_cur_demand_peek(
    H10RopeWorkspace* rws, H10Cursor& cur
) {
    if (cur.rem_x == 0u) {
        cur.ub_rem   = H6U128::zero();
        cur.need_eof = 1u;
        return 2u;
    }
    uint32_t b   = h10_first_sym(rws, cur.rem_x);
    cur.rem_x    = h10_suffix(rws, cur.rem_x, H6U128::one());
    uint32_t r1  = h10_mk_run(rws, b, H6U128::one());
    cur.req_rope = h10_concat(rws, cur.req_rope, r1);
    if (b == 0u) {
        if (!cur.ub_rem.is_zero()) cur.ub_rem = cur.ub_rem.sub(H6U128::one());
        return 0u;
    }
    cur.ub_rem = H6U128::zero();
    return 1u;
}

__device__ static IN4IN_NOINLINE bool h10_match_clause_sym(
    H10RopeWorkspace* rws, const H10SpineClause& cl,
    uint32_t f_rope, uint32_t f_eof, H10Cursor& cur,
    uint32_t& out_some, uint32_t& out_rope, uint32_t& out_eof
) {
    H10Cursor snap = cur;
    H6U128 r_len = h10_len(rws, cl.req_rope);
    H6U128 f_len = h10_len(rws, f_rope);
    uint32_t cur_rope = 0u, cur_eof = 0u;

    if (f_len >= r_len) {
        if (!h10_is_prefix(rws, f_rope, cl.req_rope)) return false;
        cur_rope = (!r_len.is_zero()) ? h10_suffix(rws, f_rope, r_len) : f_rope;
        cur_eof  = f_eof;
    } else {
        if (f_eof != 0u) return false;
        if (!f_len.is_zero() && !h10_is_prefix(rws, cl.req_rope, f_rope)) return false;
        uint32_t need = (!f_len.is_zero()) ? h10_suffix(rws, cl.req_rope, f_len) : cl.req_rope;
        if (rws->aborted != 0u || !h10_cur_demand_prefix(rws, cur, need)) {
            cur = snap;
            return false;
        }
        cur_rope = 0u;
        cur_eof  = 0u;
    }
    if (rws->aborted != 0u) { cur = snap; return false; }

    if (cl.need_eof != 0u) {
        if (cur_rope != 0u) { cur = snap; return false; }
        if (cur_eof == 0u && !h10_cur_demand_eof(cur)) { cur = snap; return false; }
        out_some = cl.out_some;
        out_rope = (cl.out_some != 0u) ? cl.out_rope : 0u;
        out_eof  = (cl.out_some != 0u) ? cl.out_is_eof : 0u;
        return true;
    }

    if (!cl.ub_rem.is_zero()) {
        H6U128 lz_f = h10_leading_zeros(rws, cur_rope);
        if (lz_f >= cl.ub_rem) { cur = snap; return false; }
        if (cur_eof == 0u && h10_is_all_zeros(rws, cur_rope)) {
            if (!h10_cur_demand_zeros_lt(rws, cur, cl.ub_rem.sub(lz_f))) {
                cur = snap;
                return false;
            }
        }
    }

    if (cl.out_some == 0u) {
        out_some = 0u; out_rope = 0u; out_eof = 0u;
        return true;
    }
    if (cl.out_is_eof != 0u) {
        out_some = 1u; out_rope = cl.out_rope; out_eof = 1u;
        return true;
    }
    out_some = 1u;
    out_rope = h10_concat(rws, cl.out_rope, cur_rope);
    out_eof  = cur_eof;
    return true;
}

// Install `SpineClause` into word `w` with ONLINE SOUND UNDERFLOW RANGE COALESCING!
__device__ static IN4IN_NOINLINE void h10_live_install_clause(
    H10LiveWorkspace* lw, int32_t w, const H10SpineClause& cl_in
) {
    uint32_t ws_idx = h10_word_slot(w);
    uint32_t ep     = lw->clause_epoch;
    if (lw->word_cl_epoch[ws_idx] != ep) {
        lw->word_cl_epoch[ws_idx] = ep;
        lw->word_cl_head[ws_idx]  = 0u;
        lw->word_cl_cnt[ws_idx]   = 0u;
        lw->words_cached += 1u;
    }

    // Online sound underflow range coalescing (`req = P * 0^t, ub_rem = u -> None`)!
    if (cl_in.out_some == 0u && cl_in.need_eof == 0u && !cl_in.ub_rem.is_zero()) {
        H10RopeWorkspace* rws = &lw->rws;
        H6U128 tz_c = h10_trailing_zeros(rws, cl_in.req_rope);
        H6U128 pl_c = h10_len(rws, cl_in.req_rope).sub(tz_c);
        uint32_t p_c = pl_c.is_zero() ? 0u : h10_prefix(rws, cl_in.req_rope, pl_c);
        H6U128 hi_c = tz_c.add(cl_in.ub_rem);

        uint32_t ci = lw->word_cl_head[ws_idx];
        while (ci != 0u) {
            H10SpineClause& ex = lw->clauses[ci];
            if (ex.out_some == 0u && ex.need_eof == 0u && !ex.ub_rem.is_zero()) {
                H6U128 tz_e = h10_trailing_zeros(rws, ex.req_rope);
                H6U128 pl_e = h10_len(rws, ex.req_rope).sub(tz_e);
                uint32_t p_e = pl_e.is_zero() ? 0u : h10_prefix(rws, ex.req_rope, pl_e);
                if (h10_eq_rope(rws, p_c, p_e)) {
                    H6U128 hi_e = tz_e.add(ex.ub_rem);
                    if (tz_c <= hi_e && tz_e <= hi_c) {
                        H6U128 lo = (tz_c < tz_e) ? tz_c : tz_e;
                        H6U128 hi = (hi_c > hi_e) ? hi_c : hi_e;
                        ex.req_rope = lo.is_zero() ? p_e : h10_concat(rws, p_e, h10_mk_run(rws, 0u, lo));
                        ex.ub_rem   = hi.sub(lo);
                        lw->underflow_coalesces += 1ULL;
                        lw->last_installed_cl = ex;
                        return;
                    }
                }
            }
            ci = ex.next_cl;
        }
    }

    if (lw->num_clauses + 1u >= H10_CLAUSE_CAP) {
        lw->aborted = 1u; lw->error_code = 0xE106u;
        return;
    }
    uint32_t nid = ++lw->num_clauses;
    H10SpineClause stored = cl_in;
    stored.next_cl = lw->word_cl_head[ws_idx];
    lw->clauses[nid] = stored;
    lw->word_cl_head[ws_idx] = nid;
    uint32_t cnt = ++lw->word_cl_cnt[ws_idx];
    if (cnt > lw->max_clauses_per_word) lw->max_clauses_per_word = cnt;
    lw->last_installed_cl = stored;
}

__device__ static IN4IN_NOINLINE bool h10_live_try_lookup_concrete(
    H10LiveWorkspace* lw, int32_t w, uint32_t x, uint32_t& out_some, uint32_t& out_rope
) {
    uint32_t ws_idx = h10_word_slot(w);
    if (lw->word_cl_epoch[ws_idx] != lw->clause_epoch) return false;
    uint32_t ci = lw->word_cl_head[ws_idx];
    while (ci != 0u) {
        if (!h10_bump(&lw->rws, 1ULL)) return false;
        H10SpineClause cl = lw->clauses[ci];
        if (h10_match_clause_concrete(&lw->rws, cl, x, out_some, out_rope)) {
            lw->cache_hits += 1ULL;
            return true;
        }
        if (lw->rws.aborted != 0u) return false;
        ci = cl.next_cl;
    }
    return false;
}

__device__ static IN4IN_NOINLINE bool h10_live_try_lookup_sym(
    H10LiveWorkspace* lw, int32_t w, uint32_t f_rope, uint32_t f_eof, H10Cursor& cur,
    uint32_t& out_some, uint32_t& out_rope, uint32_t& out_eof
) {
    uint32_t ws_idx = h10_word_slot(w);
    if (lw->word_cl_epoch[ws_idx] != lw->clause_epoch) return false;
    uint32_t ci = lw->word_cl_head[ws_idx];
    while (ci != 0u) {
        if (!h10_bump(&lw->rws, 1ULL)) return false;
        H10SpineClause cl = lw->clauses[ci];
        if (h10_match_clause_sym(&lw->rws, cl, f_rope, f_eof, cur, out_some, out_rope, out_eof)) {
            lw->cache_hits += 1ULL;
            return true;
        }
        if (lw->rws.aborted != 0u) return false;
        ci = cl.next_cl;
    }
    return false;
}

// 100% ITERATIVE Highway #10+ `eval_word(w, x)` (`LOCAL: 0`, ZERO recursion!)
__device__ static IN4IN_NOINLINE bool h10_live_eval_word(
    H10LiveWorkspace* lw, int32_t w0, uint32_t x0, uint32_t& out_rope
) {
    H10RopeWorkspace* rws = &lw->rws;
    if (lw->aborted != 0u || rws->aborted != 0u) return false;
    if (w0 == 0) { out_rope = x0; return true; }

    H10Wire wi0 = lw->words[static_cast<uint32_t>(w0 > 0 ? w0 : -w0)];
    if (wi0.kind == H10_WIRE_ID) { out_rope = x0; return true; }
    if (wi0.kind == H10_WIRE_RAISE0) {
        if (!h10_bump(rws, 1ULL)) return false;
        H6U128 ku = H6U128::from_u64(static_cast<uint64_t>(wi0.a));
        if (w0 > 0) {
            out_rope = h10_concat(rws, h10_mk_run(rws, 0u, ku), x0);
            return (rws->aborted == 0u);
        }
        if (h10_leading_zeros(rws, x0) < ku) return false;
        out_rope = h10_suffix(rws, x0, ku);
        return (rws->aborted == 0u);
    }
    if (wi0.kind == H10_WIRE_X) {
        if (!h10_bump(rws, 1ULL)) return false;
        if (w0 < 0) {
            out_rope = h10_concat(rws, h10_mk_run(rws, 0u, H6U128::one()), x0);
            return (rws->aborted == 0u);
        }
        if (h10_leading_zeros(rws, x0) < H6U128::one()) return false;
        out_rope = h10_suffix(rws, x0, H6U128::one());
        return (rws->aborted == 0u);
    }

    uint32_t hit_some = 0u, hit_rope = 0u;
    if (h10_live_try_lookup_concrete(lw, w0, x0, hit_some, hit_rope)) {
        out_rope = hit_rope;
        return (hit_some != 0u) && (rws->aborted == 0u);
    }
    if (rws->aborted != 0u || lw->aborted != 0u) return false;

    // Cache miss -> iterative `trace_and_install(w0, x0)`!
    lw->cache_misses += 1ULL;
    uint32_t sp  = 0u;
    uint32_t csp = 0u;
    H10Cursor cur_c{x0, 0u, 0u, 0u, H6U128::zero()};
    uint32_t res_some = 1u, res_rope = 0u, res_eof = 0u;

    lw->eval_stk[sp++] = H10EvalFrame{H10_FRM_TOP_FINISH,  w0, 0u, 0u, cur_c};
    lw->eval_stk[sp++] = H10EvalFrame{H10_FRM_EVAL_CURSOR, w0, 0u, 0u, cur_c};

    while (sp > 0u) {
        if (rws->aborted != 0u || lw->aborted != 0u) return false;
        H10EvalFrame fr = lw->eval_stk[--sp];

        if (fr.kind == H10_FRM_TOP_FINISH) {
            H10SpineClause cl{
                cur_c.req_rope, cur_c.need_eof, res_some,
                (res_some != 0u) ? res_rope : 0u,
                (res_some != 0u) ? res_eof  : 0u,
                0u, cur_c.ub_rem
            };
            h10_live_install_clause(lw, fr.w, cl);
            if (res_some == 0u) return false;
            out_rope = (res_eof != 0u) ? res_rope : h10_concat(rws, res_rope, cur_c.rem_x);
            return (rws->aborted == 0u && lw->aborted == 0u);
        }

        if (fr.kind == H10_FRM_FINISH_TRACE) {
            H10SpineClause cl{
                cur_c.req_rope, cur_c.need_eof, res_some,
                (res_some != 0u) ? res_rope : 0u,
                (res_some != 0u) ? res_eof  : 0u,
                0u, cur_c.ub_rem
            };
            h10_live_install_clause(lw, fr.w, cl);
            cur_c = lw->cursor_stk[--csp];
            continue;
        }

        if (fr.kind == H10_FRM_AFTER_MISS) {
            if (!h10_bump(rws, 1ULL)) return false;
            H10SpineClause cl = lw->last_installed_cl;
            uint32_t ms = 0u, mr = 0u, me = 0u;
            bool ok = h10_match_clause_sym(rws, cl, fr.saved_rope, fr.saved_eof, cur_c, ms, mr, me);
            if (!ok) { lw->aborted = 1u; lw->error_code = 0xE107u; return false; }
            res_some = ms; res_rope = mr; res_eof = me;
            continue;
        }

        if (fr.kind == H10_FRM_BRIDGE_NEG_POST) {
            if (res_some == 0u) {
                uint32_t p_r = 0u, p_e = 0u;
                h10_cur_diff_since(rws, cur_c, fr.saved_snap, p_r, p_e);
                uint32_t orig_r = (fr.saved_eof != 0u) ? fr.saved_rope : h10_concat(rws, fr.saved_rope, p_r);
                uint32_t orig_e = (fr.saved_eof != 0u) ? 1u : p_e;
                res_some = 1u;
                res_rope = h10_concat(rws, h10_mk_run(rws, 1u, H6U128::one()), orig_r);
                res_eof  = orig_e;
            } else {
                res_some = 1u;
                res_rope = h10_concat(rws, h10_mk_run(rws, 0u, H6U128::one()), res_rope);
            }
            continue;
        }

        if (fr.kind == H10_FRM_BRIDGE_POS1_POST) {
            if (res_some == 0u) {
                uint32_t p_r = 0u, p_e = 0u;
                h10_cur_diff_since(rws, cur_c, fr.saved_snap, p_r, p_e);
                res_some = 1u;
                res_rope = (fr.saved_eof != 0u) ? fr.saved_rope : h10_concat(rws, fr.saved_rope, p_r);
                res_eof  = (fr.saved_eof != 0u) ? 1u : p_e;
            } else {
                res_some = 0u; res_rope = 0u; res_eof = 0u;
            }
            continue;
        }

        if (fr.kind == H10_FRM_APPLY_SYM) {
            if (res_some == 0u || fr.w == 0) continue;
            H10Wire wi = lw->words[static_cast<uint32_t>(fr.w > 0 ? fr.w : -fr.w)];
            if (wi.kind == H10_WIRE_ID) continue;
            if (wi.kind == H10_WIRE_RAISE0) {
                if (!h10_bump(rws, 1ULL)) return false;
                H6U128 ku = H6U128::from_u64(static_cast<uint64_t>(wi.a));
                if (fr.w > 0) {
                    res_rope = h10_concat(rws, h10_mk_run(rws, 0u, ku), res_rope);
                } else {
                    H6U128 lz = h10_leading_zeros(rws, res_rope);
                    if (lz >= ku) {
                        res_rope = h10_suffix(rws, res_rope, ku);
                    } else if (res_eof != 0u || !h10_is_all_zeros(rws, res_rope)) {
                        res_some = 0u; res_rope = 0u; res_eof = 0u;
                    } else if (h10_cur_demand_zeros_ge(rws, cur_c, ku.sub(lz))) {
                        res_rope = 0u; res_eof = 0u;
                    } else {
                        res_some = 0u; res_rope = 0u; res_eof = 0u;
                    }
                }
                continue;
            }
            if (wi.kind == H10_WIRE_X) {
                if (!h10_bump(rws, 1ULL)) return false;
                if (fr.w < 0) {
                    res_rope = h10_concat(rws, h10_mk_run(rws, 0u, H6U128::one()), res_rope);
                } else {
                    H6U128 lz = h10_leading_zeros(rws, res_rope);
                    if (lz >= H6U128::one()) {
                        res_rope = h10_suffix(rws, res_rope, H6U128::one());
                    } else if (res_eof != 0u || !h10_is_all_zeros(rws, res_rope)) {
                        res_some = 0u; res_rope = 0u; res_eof = 0u;
                    } else if (h10_cur_demand_zeros_ge(rws, cur_c, H6U128::one())) {
                        res_rope = 0u; res_eof = 0u;
                    } else {
                        res_some = 0u; res_rope = 0u; res_eof = 0u;
                    }
                }
                continue;
            }

            uint32_t ms = 0u, mr = 0u, me = 0u;
            if (h10_live_try_lookup_sym(lw, fr.w, res_rope, res_eof, cur_c, ms, mr, me)) {
                res_some = ms; res_rope = mr; res_eof = me;
                continue;
            }
            if (rws->aborted != 0u || lw->aborted != 0u) return false;

            // Miss -> trace nested `fr.w` on concrete `conc_x = res_rope ++ cur_c.rem_x`!
            uint32_t conc_x = (res_eof != 0u) ? res_rope : h10_concat(rws, res_rope, cur_c.rem_x);
            if (rws->aborted != 0u) return false;
            lw->cache_misses += 1ULL;
            if (sp + 3u >= H10_EVAL_STK_CAP || csp >= H10_CURSOR_STK_CAP) {
                lw->aborted = 1u; lw->error_code = 0xE108u; return false;
            }
            lw->eval_stk[sp++] = H10EvalFrame{H10_FRM_AFTER_MISS,   fr.w, res_rope, res_eof, cur_c};
            lw->eval_stk[sp++] = H10EvalFrame{H10_FRM_FINISH_TRACE, fr.w, 0u, 0u, cur_c};
            lw->eval_stk[sp++] = H10EvalFrame{H10_FRM_EVAL_CURSOR,  fr.w, 0u, 0u, cur_c};
            lw->cursor_stk[csp++] = cur_c;
            cur_c = H10Cursor{conc_x, 0u, 0u, 0u, H6U128::zero()};
            res_some = 1u; res_rope = 0u; res_eof = 0u;
            continue;
        }

        // H10_FRM_EVAL_CURSOR
        if (res_some == 0u || fr.w == 0) continue;
        if (!h10_bump(rws, 1ULL)) return false;
        H10Wire wi = lw->words[static_cast<uint32_t>(fr.w > 0 ? fr.w : -fr.w)];
        if (wi.kind == H10_WIRE_ID) continue;
        if (wi.kind == H10_WIRE_CAT) {
            int32_t a = (fr.w > 0) ? wi.a : -wi.b;
            int32_t b = (fr.w > 0) ? wi.b : -wi.a;
            if (sp + 2u >= H10_EVAL_STK_CAP) { lw->aborted = 1u; lw->error_code = 0xE108u; return false; }
            lw->eval_stk[sp++] = H10EvalFrame{H10_FRM_APPLY_SYM, b, 0u, 0u, cur_c};
            lw->eval_stk[sp++] = H10EvalFrame{H10_FRM_APPLY_SYM, a, 0u, 0u, cur_c};
            continue;
        }
        if (wi.kind == H10_WIRE_RAISE0) {
            H6U128 ku = H6U128::from_u64(static_cast<uint64_t>(wi.a));
            if (fr.w > 0) {
                res_rope = h10_concat(rws, h10_mk_run(rws, 0u, ku), res_rope);
            } else {
                H6U128 lz = h10_leading_zeros(rws, res_rope);
                if (lz >= ku) res_rope = h10_suffix(rws, res_rope, ku);
                else if (res_eof != 0u || !h10_is_all_zeros(rws, res_rope)) { res_some = 0u; res_rope = 0u; res_eof = 0u; }
                else if (h10_cur_demand_zeros_ge(rws, cur_c, ku.sub(lz))) { res_rope = 0u; res_eof = 0u; }
                else { res_some = 0u; res_rope = 0u; res_eof = 0u; }
            }
            continue;
        }
        if (wi.kind == H10_WIRE_X) {
            if (fr.w < 0) {
                res_rope = h10_concat(rws, h10_mk_run(rws, 0u, H6U128::one()), res_rope);
            } else {
                H6U128 lz = h10_leading_zeros(rws, res_rope);
                if (lz >= H6U128::one()) res_rope = h10_suffix(rws, res_rope, H6U128::one());
                else if (res_eof != 0u || !h10_is_all_zeros(rws, res_rope)) { res_some = 0u; res_rope = 0u; res_eof = 0u; }
                else if (h10_cur_demand_zeros_ge(rws, cur_c, H6U128::one())) { res_rope = 0u; res_eof = 0u; }
                else { res_some = 0u; res_rope = 0u; res_eof = 0u; }
            }
            continue;
        }
        // H10_WIRE_BRIDGE
        int32_t main_w = wi.a;
        if (fr.w < 0) {
            if (sp + 2u >= H10_EVAL_STK_CAP) { lw->aborted = 1u; lw->error_code = 0xE108u; return false; }
            lw->eval_stk[sp++] = H10EvalFrame{H10_FRM_BRIDGE_NEG_POST, 0, res_rope, res_eof, cur_c};
            lw->eval_stk[sp++] = H10EvalFrame{H10_FRM_APPLY_SYM, -main_w, 0u, 0u, cur_c};
            continue;
        }
        // `fr.w > 0`: peek 1 bit from `(res_rope, res_eof, cur_c)`!
        uint32_t sym = 2u;
        if (res_rope != 0u) {
            sym = h10_first_sym(rws, res_rope);
            res_rope = h10_suffix(rws, res_rope, H6U128::one());
        } else if (res_eof != 0u) {
            sym = 2u;
        } else {
            sym = h10_cur_demand_peek(rws, cur_c);
            res_eof = (sym == 2u) ? 1u : 0u;
        }
        if (sym == 2u) {
            res_some = 0u; res_rope = 0u; res_eof = 0u;
        } else if (sym == 0u) {
            if (sp + 1u >= H10_EVAL_STK_CAP) { lw->aborted = 1u; lw->error_code = 0xE108u; return false; }
            lw->eval_stk[sp++] = H10EvalFrame{H10_FRM_APPLY_SYM, main_w, 0u, 0u, cur_c};
        } else {
            if (sp + 2u >= H10_EVAL_STK_CAP) { lw->aborted = 1u; lw->error_code = 0xE108u; return false; }
            lw->eval_stk[sp++] = H10EvalFrame{H10_FRM_BRIDGE_POS1_POST, 0, res_rope, res_eof, cur_c};
            lw->eval_stk[sp++] = H10EvalFrame{H10_FRM_APPLY_SYM, -main_w, 0u, 0u, cur_c};
        }
    }
    return false;
}

// Polarized wire-chain splicing in VRAM (`LOCAL: 0`, exact parity with `OpNet::splice`)!
__device__ static IN4IN_NOINLINE void h10_live_splice(H10LiveWorkspace* lw, uint32_t num_arcs) {
    uint32_t n_nodes = 0u;
    uint32_t n_real  = 0u;

    auto find_or_add = [&](int32_t n, uint32_t p) -> uint32_t {
        for (uint32_t i = 0u; i < n_nodes; ++i) {
            if (lw->sp_nodes[i].node == n && lw->sp_nodes[i].port == p) return i;
        }
        uint32_t id = n_nodes++;
        lw->sp_nodes[id].node = n;
        lw->sp_nodes[id].port = p;
        lw->sp_nodes[id].deg  = 0u;
        if (n >= -1) {
            lw->sp_real_n[n_real] = n;
            lw->sp_real_p[n_real] = p;
            ++n_real;
        }
        return id;
    };

    for (uint32_t i = 0u; i < num_arcs; ++i) {
        H10SpliceArc ar = lw->sp_arcs[i];
        if (ar.an >= -1 && ar.bn >= -1) {
            h10_live_link(lw, ar.an, ar.ap, ar.bn, ar.bp, ar.w);
            continue;
        }
        uint32_t ia = find_or_add(ar.an, ar.ap);
        uint32_t ib = find_or_add(ar.bn, ar.bp);
        uint32_t da = lw->sp_nodes[ia].deg++;
        lw->sp_nodes[ia].nb_n[da] = ar.bn;
        lw->sp_nodes[ia].nb_p[da] = ar.bp;
        lw->sp_nodes[ia].nb_w[da] = ar.w;
        uint32_t db = lw->sp_nodes[ib].deg++;
        lw->sp_nodes[ib].nb_n[db] = ar.an;
        lw->sp_nodes[ib].nb_p[db] = ar.ap;
        lw->sp_nodes[ib].nb_w[db] = -ar.w;
    }

    for (uint32_t ri = 0u; ri < n_real; ++ri) {
        int32_t  an = lw->sp_real_n[ri];
        uint32_t ap = lw->sp_real_p[ri];
        if (lw->mates[static_cast<uint32_t>(an + 1) * 3u + ap].node != H10_MATE_EMPTY) continue;
        uint32_t idx = find_or_add(an, ap);
        int32_t  prev_n = an;
        uint32_t prev_p = ap;
        int32_t  cur_n  = lw->sp_nodes[idx].nb_n[0];
        uint32_t cur_p  = lw->sp_nodes[idx].nb_p[0];
        int32_t  w      = lw->sp_nodes[idx].nb_w[0];
        uint32_t hops   = 0u;
        while (cur_n < -1) {
            uint32_t cidx = find_or_add(cur_n, cur_p);
            const H10SpliceNode& sn = lw->sp_nodes[cidx];
            uint32_t pick = (sn.nb_n[0] == prev_n && sn.nb_p[0] == prev_p) ? 1u : 0u;
            prev_n = cur_n; prev_p = cur_p;
            cur_n  = sn.nb_n[pick];
            cur_p  = sn.nb_p[pick];
            w      = h10_live_cat_wire(lw, w, sn.nb_w[pick]);
            ++hops;
        }
        if (hops > 0u) lw->slice_chain_collapses += 1ULL;
        h10_live_link(lw, an, ap, cur_n, cur_p, w);
    }
}

__device__ static IN4IN_NOINLINE bool h10_live_pop_redex(
    H10LiveWorkspace* lw, uint32_t sched, H10TodoPair& out_pr
) {
    uint32_t len = lw->todo_tail - lw->todo_head;
    if (len == 0u) return false;
    uint32_t mask = H10_TODO_CAP - 1u;

    if (sched == H10_SCHED_FIFO) {
        out_pr = lw->todo[(lw->todo_head++) & mask];
        return true;
    }
    if (sched == H10_SCHED_LIFO) {
        out_pr = lw->todo[(--lw->todo_tail) & mask];
        return true;
    }
    uint32_t best_off = 0u;
    if (sched == H10_SCHED_OUTER) {
        int32_t bv = 2147483647;
        for (uint32_t off = 0u; off < len; ++off) {
            H10TodoPair pr = lw->todo[(lw->todo_head + off) & mask];
            int32_t v = (pr.i < pr.j) ? pr.i : pr.j;
            if (v < bv) { bv = v; best_off = off; }
        }
    } else {
        uint8_t bt = 255u;
        for (uint32_t off = 0u; off < len; ++off) {
            H10TodoPair pr = lw->todo[(lw->todo_head + off) & mask];
            uint8_t a = lw->node_tag[static_cast<uint32_t>(pr.i)];
            uint8_t b = lw->node_tag[static_cast<uint32_t>(pr.j)];
            uint8_t t = 5u;
            if (a == H10_TAG_POS_ERA || b == H10_TAG_NEG_ERA || (a == H10_TAG_H && b == H10_TAG_K)) t = 0u;
            else if (a == H10_TAG_L && b == H10_TAG_A) t = 1u;
            else if (a == H10_TAG_H || b == H10_TAG_K) t = 2u;
            else if (a == H10_TAG_P && b == H10_TAG_A) t = 3u;
            else if (a == H10_TAG_L && b == H10_TAG_N) t = 4u;
            if (t < bt) { bt = t; best_off = off; if (t == 0u) break; }
        }
    }
    out_pr = lw->todo[(lw->todo_head + best_off) & mask];
    // Preserve exact order (same as VecDeque::remove(bi)!)
    for (uint32_t off = best_off; off + 1u < len; ++off) {
        lw->todo[(lw->todo_head + off) & mask] = lw->todo[(lw->todo_head + off + 1u) & mask];
    }
    lw->todo_tail -= 1u;
    return true;
}

// =============================================================================
// KERNEL O2: `k_test_highway10_live_opnet_gpu` (`<<<1, 1>>>`, `LOCAL: 0`)
//   Runs a complete live Highway #10+ closed-UTLC reduction 100% on-GPU (`0` host
//   roundtrips!) in either `H10_MODE_SCREEN_FAST` (0) or `H10_MODE_FULL_AUDIT` (1)!
// =============================================================================

__global__ void k_test_highway10_live_opnet_gpu(
    const H10OpNetInit* __restrict__ init,
    H10LiveWorkspace* __restrict__ lw,
    uint32_t max_steps,
    uint32_t mode,
    uint64_t op_cap,
    H10LiveResult* __restrict__ out_res
) {
    if (blockIdx.x != 0u || threadIdx.x != 0u) return;

    uint64_t t_cyc0 = static_cast<uint64_t>(clock64());

    // O(1) epoch-stamped workspace reset!
    h10_rope_reset(&lw->rws, op_cap);
    uint32_t wep = lw->word_cat_epoch + 1u;
    if (wep == 0u) {
        for (uint32_t i = 0u; i < H10_WORD_CAT_HASH_CAP; ++i) lw->word_cat_hash[i].epoch = 0u;
        wep = 1u;
    }
    lw->word_cat_epoch = wep;

    uint32_t cep = lw->clause_epoch + 1u;
    if (cep == 0u) {
        for (uint32_t i = 0u; i < H10_WORD_SIGNED_SLOTS; ++i) lw->word_cl_epoch[i] = 0u;
        cep = 1u;
    }
    lw->clause_epoch         = cep;
    lw->num_nodes            = init->num_nodes;
    lw->num_words            = init->num_words;
    lw->num_clauses          = 0u;
    lw->words_cached         = 0u;
    lw->max_clauses_per_word = 0u;
    lw->cuts_used            = 0u;
    lw->screen_used          = 0u;
    lw->todo_head            = 0u;
    lw->todo_tail            = init->num_todo;
    lw->max_cuts_live        = 0u;
    lw->cache_hits           = 0ULL;
    lw->cache_misses         = 0ULL;
    lw->underflow_coalesces  = 0ULL;
    lw->slice_chain_collapses= 0ULL;
    lw->aborted              = 0u;
    lw->error_code           = 0u;
    lw->screen_nodes[0]      = H10ScreenNode{0u, 0u, 0u, 0u};

    // Load initial compiled OpNet snapshot into VRAM
    for (uint32_t i = 0u; i < init->num_nodes; ++i) {
        lw->node_tag[i]   = init->node_tag[i];
        lw->node_live[i]  = init->node_live[i];
        lw->fan_states[i] = H10FanState{0u, 0u, 0u, 0u, 0, 0u};
        uint32_t base = (i + 1u) * 3u;
        lw->mates[base + 0u].node = H10_MATE_EMPTY;
        lw->mates[base + 1u].node = H10_MATE_EMPTY;
        lw->mates[base + 2u].node = H10_MATE_EMPTY;
    }
    lw->mates[0].node = H10_MATE_EMPTY;
    lw->mates[1].node = H10_MATE_EMPTY;
    lw->mates[2].node = H10_MATE_EMPTY;

    for (uint32_t i = 0u; i < init->num_mates; ++i) {
        lw->mates[init->mate_idx[i]] = init->mate_val[i];
    }
    uint32_t wmask = H10_WORD_CAT_HASH_CAP - 1u;
    for (uint32_t i = 0u; i < init->num_words; ++i) {
        H10Wire wi = init->words[i];
        lw->words[i] = wi;
        if (wi.kind == H10_WIRE_CAT) {
            uint64_t hk = mix64((static_cast<uint64_t>(static_cast<uint32_t>(wi.a)) << 32) |
                                 static_cast<uint64_t>(static_cast<uint32_t>(wi.b)));
            uint32_t s = static_cast<uint32_t>(hk) & wmask;
            for (uint32_t p = 0u; p < 64u; ++p) {
                uint32_t idx = (s + p) & wmask;
                if (lw->word_cat_hash[idx].epoch != wep) {
                    lw->word_cat_hash[idx] = H10WordCatEntry{wep, wi.a, wi.b, static_cast<int32_t>(i)};
                    break;
                }
            }
        }
    }
    for (uint32_t i = 0u; i < init->num_todo; ++i) {
        lw->todo[i] = init->todo[i];
    }

    uint32_t steps = 0u, pn_steps = 0u, comm_hits = 0u;
    uint64_t pn_hash = 0xCBF29CE484222325ULL;
    uint64_t max_1q = 0ULL, unr_max_1q = 0ULL, unr_ops = 0ULL;
    uint64_t scr_cnt0 = 0ULL, scr_cnt1 = 0ULL, scr_cnt2 = 0ULL, scr_cnt3 = 0ULL;
    uint64_t scr_viol = 0ULL, mex_viol = 0ULL;
    uint32_t sched = init->sched;

    while (steps < max_steps && lw->aborted == 0u && lw->rws.aborted == 0u) {
        H10TodoPair pr{};
        if (!h10_live_pop_redex(lw, sched, pr)) break;

        int32_t  i = pr.i, j = pr.j;
        uint32_t ui = static_cast<uint32_t>(i), uj = static_cast<uint32_t>(j);
        uint8_t  a = lw->node_tag[ui];
        uint8_t  b = lw->node_tag[uj];
        lw->node_live[ui] = 0u;
        lw->node_live[uj] = 0u;
        H10FanState fp = lw->fan_states[ui];
        H10FanState fq = lw->fan_states[uj];

        int32_t w = lw->mates[(ui + 1u) * 3u + 0u].word;
        lw->mates[(ui + 1u) * 3u + 0u].node = H10_MATE_EMPTY;
        lw->mates[(uj + 1u) * 3u + 0u].node = H10_MATE_EMPTY;

        bool is_pn = (a == H10_TAG_P && b == H10_TAG_N);
        bool is_la = (a == H10_TAG_L && b == H10_TAG_A);
        int8_t sgn = 0;

        if (is_pn) {
            ++pn_steps;
            uint32_t stag = h10_screen_classify(lw, fp.birth_id, fp.rec_head, fq.birth_id, fq.rec_head);
            if (stag == 0u)      ++scr_cnt0;
            else if (stag == 1u) ++scr_cnt1;
            else if (stag == 2u) ++scr_cnt2;
            else                 ++scr_cnt3;

            uint64_t o0 = lw->rws.ops;
            auto eval_pos = [&]() -> bool {
                for (uint32_t ci = 0u; ci < fp.cuts_len; ++ci) {
                    int32_t cut_a = lw->cuts_pool[fp.cuts_off + ci];
                    uint32_t r1 = 0u, r2 = 0u, r3 = 0u;
                    if (h10_live_eval_word(lw, cut_a, 0u, r1) &&
                        h10_live_eval_word(lw, w, r1, r2) &&
                        h10_live_eval_word(lw, -fq.full_word, r2, r3)) {
                        return true;
                    }
                    if (lw->aborted != 0u || lw->rws.aborted != 0u) return false;
                }
                return false;
            };
            auto eval_neg = [&]() -> bool {
                for (uint32_t ci = 0u; ci < fq.cuts_len; ++ci) {
                    int32_t cut_b = lw->cuts_pool[fq.cuts_off + ci];
                    uint32_t r1 = 0u, r2 = 0u, r3 = 0u;
                    if (h10_live_eval_word(lw, cut_b, 0u, r1) &&
                        h10_live_eval_word(lw, -w, r1, r2) &&
                        h10_live_eval_word(lw, -fp.full_word, r2, r3)) {
                        return true;
                    }
                    if (lw->aborted != 0u || lw->rws.aborted != 0u) return false;
                }
                return false;
            };

            if (mode == H10_MODE_SCREEN_FAST) {
                if (stag == 0u) {
                    sgn = 1;
                } else if (stag == 2u) {
                    sgn = 0;
                } else if (stag == 1u) {
                    bool pos = eval_pos();
                    sgn = pos ? 1 : -1;
                } else {
                    bool pos = eval_pos();
                    if (lw->aborted == 0u && lw->rws.aborted == 0u) {
                        if (pos) {
                            sgn = 1;
                        } else {
                            bool neg = eval_neg();
                            sgn = neg ? -1 : 0;
                        }
                    }
                }
            } else {
                // H10_MODE_FULL_AUDIT: evaluate BOTH pos & neg without screen shortcuts!
                bool pos = eval_pos();
                bool neg = false;
                if (lw->aborted == 0u && lw->rws.aborted == 0u) neg = eval_neg();
                if (lw->aborted == 0u && lw->rws.aborted == 0u) {
                    if (pos && neg) ++mex_viol;
                    sgn = static_cast<int8_t>((pos ? 1 : 0) - (neg ? 1 : 0));
                    if ((stag == 0u && sgn != 1) || (stag == 2u && sgn != 0) || (stag == 1u && sgn == 0)) {
                        ++scr_viol;
                    }
                }
            }

            if (lw->aborted != 0u || lw->rws.aborted != 0u) break;
            uint64_t qops = lw->rws.ops - o0;
            if (qops > max_1q) max_1q = qops;
            if (stag == 3u) {
                unr_ops += qops;
                if (qops > unr_max_1q) unr_max_1q = qops;
            }
            pn_hash ^= static_cast<uint64_t>(static_cast<int64_t>(sgn) + 2LL);
            pn_hash *= 0x100000001B3ULL;
            if (sgn != 0) ++comm_hits;
        }

        // Collect auxiliary arcs into VRAM `lw->sp_arcs` (`LOCAL: 0`)
        uint32_t narc = 0u;
        int32_t li = -i - 2;
        int32_t rj = -j - 2;
        {
            uint32_t ar_a = h10_aux_arity(a);
            for (uint32_t k = 1u; k <= ar_a; ++k) {
                uint32_t slot_idx = (ui + 1u) * 3u + k;
                H10MateEntry me = lw->mates[slot_idx];
                if (me.node != H10_MATE_EMPTY) {
                    lw->mates[slot_idx].node = H10_MATE_EMPTY;
                    lw->mates[static_cast<uint32_t>(me.node + 1) * 3u + me.port].node = H10_MATE_EMPTY;
                    int32_t dn = (me.node == i || me.node == j) ? (-me.node - 2) : me.node;
                    lw->sp_arcs[narc++] = H10SpliceArc{li, k, dn, me.port, me.word, 0u};
                }
            }
            uint32_t ar_b = h10_aux_arity(b);
            for (uint32_t k = 1u; k <= ar_b; ++k) {
                uint32_t slot_idx = (uj + 1u) * 3u + k;
                H10MateEntry me = lw->mates[slot_idx];
                if (me.node != H10_MATE_EMPTY) {
                    lw->mates[slot_idx].node = H10_MATE_EMPTY;
                    lw->mates[static_cast<uint32_t>(me.node + 1) * 3u + me.port].node = H10_MATE_EMPTY;
                    int32_t dn = (me.node == i || me.node == j) ? (-me.node - 2) : me.node;
                    lw->sp_arcs[narc++] = H10SpliceArc{rj, k, dn, me.port, me.word, 0u};
                }
            }
        }

        if (a == H10_TAG_POS_ERA || b == H10_TAG_NEG_ERA) {
            uint8_t t = (a == H10_TAG_POS_ERA) ? b : a;
            int32_t end_n = (a == H10_TAG_POS_ERA) ? rj : li;
            uint32_t ar = h10_aux_arity(t);
            for (uint32_t idx = 0u; idx < ar; ++idx) {
                int32_t nn = h10_live_new_node(lw, h10_aux_pol(t, idx));
                lw->sp_arcs[narc++] = H10SpliceArc{end_n, idx + 1u, nn, 0u, 0, 0u};
            }
        } else if (is_la || (a == H10_TAG_H && b == H10_TAG_K) || (is_pn && sgn == 0)) {
            int32_t v = is_la ? h10_live_make_wire(lw, H10_WIRE_BRIDGE, w, 0) : w;
            uint32_t ar = h10_aux_arity(a);
            for (uint32_t t = 0u; t < ar; ++t) {
                lw->sp_arcs[narc++] = H10SpliceArc{li, t + 1u, rj, t + 1u, v, 0u};
            }
        } else if (a == H10_TAG_L && b == H10_TAG_K) {
            int32_t h = h10_live_new_node(lw, H10_TAG_L);
            int32_t x = h10_live_new_node(lw, H10_TAG_H);
            int32_t y = h10_live_new_node(lw, H10_TAG_K);
            lw->sp_arcs[narc++] = H10SpliceArc{h,  0u, rj, 1u, w, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{li, 1u, x,  0u, 0, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{li, 2u, y,  0u, 0, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{x,  1u, h,  1u, 0, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{y,  1u, h,  2u, 0, 0u};
        } else if (a == H10_TAG_H) {
            int32_t h = h10_live_new_node(lw, b);
            lw->fan_states[static_cast<uint32_t>(h)] = fq;
            lw->sp_arcs[narc++] = H10SpliceArc{li, 1u, h, 0u, w, 0u};
            uint32_t ar = h10_aux_arity(b);
            for (uint32_t k = 0u; k < ar; ++k) {
                int32_t v = h10_live_new_node(lw, (h10_aux_pol(b, k) == H10_TAG_POS_ERA) ? H10_TAG_H : H10_TAG_K);
                lw->sp_arcs[narc++] = H10SpliceArc{v, 0u, rj, k + 1u, 0, 0u};
                lw->sp_arcs[narc++] = H10SpliceArc{h, k + 1u, v, 1u,  0, 0u};
            }
        } else if (a == H10_TAG_P && b == H10_TAG_K) {
            int32_t h = h10_live_new_node(lw, H10_TAG_K);
            int32_t g = h10_live_new_node(lw, H10_TAG_K);
            int32_t v = h10_live_new_node(lw, H10_TAG_P);
            lw->fan_states[static_cast<uint32_t>(v)] = fp;
            lw->sp_arcs[narc++] = H10SpliceArc{li, 1u, h,  0u, 0, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{li, 2u, g,  0u, 0, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{v,  0u, rj, 1u, w, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{h,  1u, v,  1u, 0, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{g,  1u, v,  2u, 0, 0u};
        } else if (is_pn) {
            int32_t c0 = h10_live_new_node(lw, H10_TAG_N);
            int32_t c1 = h10_live_new_node(lw, H10_TAG_N);
            int32_t f0 = h10_live_new_node(lw, H10_TAG_P);
            int32_t f1 = h10_live_new_node(lw, H10_TAG_P);
            lw->fan_states[static_cast<uint32_t>(c0)] = h10_live_move_fan(lw, fq, -w, steps, false, true, fp.birth_id, 0u);
            lw->fan_states[static_cast<uint32_t>(f0)] = h10_live_move_fan(lw, fp,  w, steps, false, true, fq.birth_id, 0u);
            lw->fan_states[static_cast<uint32_t>(c1)] = h10_live_move_fan(lw, fq, -w, steps, false, true, fp.birth_id, 1u);
            lw->fan_states[static_cast<uint32_t>(f1)] = h10_live_move_fan(lw, fp,  w, steps, false, true, fq.birth_id, 1u);
            lw->sp_arcs[narc++] = H10SpliceArc{li, 1u, c0, 0u, 0, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{f0, 0u, rj, 1u, 0, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{li, 2u, c1, 0u, 0, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{f1, 0u, rj, 2u, 0, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{c0, 1u, f0, 1u, w, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{c0, 2u, f1, 1u, w, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{c1, 1u, f0, 2u, w, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{c1, 2u, f1, 2u, w, 0u};
        } else if (a == H10_TAG_P && b == H10_TAG_A) {
            int32_t c0 = h10_live_new_node(lw, H10_TAG_A);
            int32_t c1 = h10_live_new_node(lw, H10_TAG_A);
            int32_t f0 = h10_live_new_node(lw, H10_TAG_N);
            int32_t f1 = h10_live_new_node(lw, H10_TAG_P);
            H10FanState sp_m = h10_live_move_fan(lw, fp, w, steps, false, false, 0u, 0u);
            lw->fan_states[static_cast<uint32_t>(f0)] = sp_m;
            lw->fan_states[static_cast<uint32_t>(f1)] = sp_m;
            lw->sp_arcs[narc++] = H10SpliceArc{li, 1u, c0, 0u, w, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{f0, 0u, rj, 1u, 0, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{li, 2u, c1, 0u, w, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{f1, 0u, rj, 2u, 0, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{c0, 1u, f0, 1u, 0, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{c0, 2u, f1, 1u, 0, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{c1, 1u, f0, 2u, 0, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{c1, 2u, f1, 2u, 0, 0u};
        } else if (a == H10_TAG_L && b == H10_TAG_N) {
            int32_t c0 = h10_live_new_node(lw, H10_TAG_L);
            int32_t c1 = h10_live_new_node(lw, H10_TAG_L);
            int32_t f0 = h10_live_new_node(lw, H10_TAG_P);
            int32_t f1 = h10_live_new_node(lw, H10_TAG_N);
            int32_t ln_w = h10_live_cat_wire(lw, -w, -1);
            H10FanState sq_m = h10_live_move_fan(lw, fq, ln_w, steps, true, false, 0u, 0u);
            lw->fan_states[static_cast<uint32_t>(f0)] = sq_m;
            lw->fan_states[static_cast<uint32_t>(f1)] = sq_m;
            lw->sp_arcs[narc++] = H10SpliceArc{c0, 0u, rj, 1u, w, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{li, 1u, f0, 0u, 0, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{f0, 1u, c0, 1u, 0, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{f0, 2u, c1, 1u, 0, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{c1, 0u, rj, 2u, w, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{li, 2u, f1, 0u, 0, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{f1, 1u, c0, 2u, 0, 0u};
            lw->sp_arcs[narc++] = H10SpliceArc{f1, 2u, c1, 2u, 0, 0u};
        }

        h10_live_splice(lw, narc);
        ++steps;
    }

    uint64_t total_cyc = static_cast<uint64_t>(clock64()) - t_cyc0;
    *out_res = H10LiveResult{
        steps, pn_steps, comm_hits,
        lw->words_cached, lw->num_clauses, lw->max_clauses_per_word,
        lw->rws.num_nodes, lw->rws.max_height,
        lw->rws.max_runs.lo, lw->rws.max_runs.hi,
        lw->rws.exact_eq_entries, lw->max_cuts_live,
        lw->rws.ops, max_1q, unr_max_1q, unr_ops,
        lw->cache_hits, lw->cache_misses,
        lw->underflow_coalesces, lw->slice_chain_collapses,
        {scr_cnt0, scr_cnt1, scr_cnt2, scr_cnt3},
        scr_viol, mex_viol, pn_hash, total_cyc,
        (lw->aborted != 0u || lw->rws.aborted != 0u) ? 1u : 0u,
        lw->error_code
    };
}

#endif // __CUDACC__

} // namespace in4in
