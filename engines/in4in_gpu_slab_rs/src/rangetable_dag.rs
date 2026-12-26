//! Track 53F (`in4in_gpu_slab_rs v0.8.4`):
//! Proved-Sound Compressed `RangeTable_DAG` Engine (`(p_rope_id, [lo, hi], q_rope_id)`)
//! over Cache-Aligned 64B Persistent AVL RLE-Normal `DagRope` (118-bit exact lengths!)
//! + Sprint 52C Persistent Left-Spine Binary-Lifting (`DagJumpNode = 32B`, `O(log H)` descent!)
//! + Sprint 52F 8B Zero-Load Fast-Reject `RtRecSlot` (`32B`, zero `ropes[p]` loads on reject!)
//! + `48C` `O(1)` Invertible Affine Shifts (`top_aff` / `z_aff`) with Zero-Load `RwNode` Pre-Filter
//! + 61-bit Mersenne Rolling Hash + 100% Deterministic Zero-Collision `slice_eq` + `O(1)` Epoch Soft-Clear!
//!
//! Mathematical Soundness Grounding:
//! - Track 52C (`LeftSpineJumpNearLinearRangeTable.lean`, Lean 4.24.0, 60 theorems, 0 external imports):
//!   `theorem_jumpPtr_exact_invariant`, `theorem_jumpTable_size_olog_dagSize`,
//!   `theorem_popLeftSpineJump_exact_and_olog_dagSize`, `theorem_left_spine_jump_m_independent_near_linear`.
//! - Track 50C (`CompressedRangeTableDAG.lean`, Lean 4.24.0, 160 theorems, 0 external imports):
//!   `evalRope_cat_of_valid`, `flattenRope_ropeDropPrefix`, `ropeCharAt_eq_flatten`,
//!   `ropeCanonicalCmp_eq_cmpStack`, `theorem_compTopAffRec_exact`, `theorem_compZAffRec_exact`,
//!   `theorem_compRope_range_compose_exact`, `theorem_compressed_rangetable_zero_maxp_blowup`,
//!   `theorem_disjoint_compRangeTable_wrange_eq_wext`, `theorem_rangetable_dag_near_linear_of_const_wext`.
//! - Track 48C (`CanonicalQuotientGramCut.lean`, Lean 4.24.0):
//!   `theorem_top_affine_shift_exact`, `theorem_zero_run_affine_shift_exact`.
//! - Track 47C (`LocalRankSoundnessAndGramCut.lean`, Lean 4.24.0):
//!   `theorem_maxTs_beta_high_ray_exact`, `theorem_maxTs_ln_high_ray_exact`,
//!   `onlineRankReuse_preserves_all_PN_trichotomies`.
//!
//! Hardware & Engineering Invariants:
//! - `#![forbid(unsafe_code)]`, `0` external dependencies, `0` heap allocation during `run()`,
//! - `O(1)` epoch reset between suite cases and `O(1)` rope/range pool soft-clear on saturation,
//! - `0` bytes added to ANY of the 10 GPU/ASIC POD structs!

use core::cmp::Ordering;

use crate::bigint::{add_mod_p1, mul_mod_p1, POW_B1, SMALL_POW_B1, ZERO_H1, ZERO_POW2_H1};
use crate::rank_gramcut::{
    CutErr, EpochSlot, RankWordDAG, RwKind, AFF_OVF_I64, RW_FLAG_TOP_NEG_AT1, RW_FLAG_TOP_NEG_OK,
    RW_FLAG_TOP_POS_AT1, RW_FLAG_TOP_POS_OK, RW_FLAG_Z_NEG_AT1, RW_FLAG_Z_NEG_OK,
    RW_FLAG_Z_POS_AT1, RW_FLAG_Z_POS_OK, RW_ID, RW_UNKNOWN,
};

pub const DAG_SYM_INF: u32 = u32::MAX;
pub const DAG_RID_EMPTY: u32 = 0;
pub const DAG_RID_ZERO: u32 = 1; // RUN(0, 1) = [0]

const DAG_ROPE_EMPTY: u8 = 0;
const DAG_ROPE_RUN: u8 = 1;
const DAG_ROPE_CAT: u8 = 2;

const DAG_Z_LUT_MAX: u64 = 128;
const DAG_ROPE_BASE_LEN: usize = (DAG_Z_LUT_MAX as usize) + 1;
const DAG_SYM_LUT_LEN: usize = 128;

const DAG_MAX_ROPE_HEIGHT: u8 = 220;
const DAG_LEN_HI_MASK: u64 = (1u64 << 54) - 1;
const DAG_MAX_LEN: u128 = ((DAG_LEN_HI_MASK as u128) << 64) | (u64::MAX as u128);
const DAG_HASH_MAX_PROBE: usize = 16;
const DAG_MAX_CHAIN_LEN: usize = 64;
const DAG_LJUMP_MIN_HEIGHT: u8 = 24;
const RT_HYBRID_MIN_H: u8 = 56;
const DAG_LJUMP_MAX_LEVELS: usize = 5; // 2^1=2 .. 2^5=32 left hops per 32B cache slot!
const DAG_LJUMP_CACHE_CAP: usize = 4096; // 4096 * 32B = 128 KB L2-hot, O(1) epoch flush!

#[inline(always)]
fn run_geom_and_pow_p1(cnt: u64) -> (u64, u64) {
    if cnt <= 64 {
        let i = cnt as usize;
        return (ZERO_H1[i], SMALL_POW_B1[i]);
    }
    let mut g = 0u64;
    let mut p = 1u64;
    let mut w = cnt;
    while w != 0 {
        let bi = w.trailing_zeros() as usize;
        let pb = POW_B1[bi];
        let zb = ZERO_POW2_H1[bi];
        g = add_mod_p1(mul_mod_p1(g, pb), zb);
        p = mul_mod_p1(p, pb);
        w &= w - 1;
    }
    (g, p)
}

/// 64-byte (exact 1 CPU cache line, 64B-aligned!) persistent AVL-balanced RLE-normal `DagRope` node.
/// Sprint 52F 4×16B hot-chunk layout: hot fields `(len_lo, len_hi_kh, first_cnt, first_sym, a)` sit
/// in the first 32 bytes; cold fields `(last_cnt, last_sym, b, h1, p1)` sit in bytes 32..64.
/// Stores exact 118-bit unfolded length (up to `3.32 × 10^{35}`), exact 61-bit Mersenne rolling hash
/// `(h1, p1)`, and `O(1)` boundary metadata `(first_sym, first_cnt, last_sym, last_cnt)`.
#[repr(C, align(64))]
#[derive(Copy, Clone, Debug, Default)]
struct DagRopeNode {
    len_lo: u64,
    len_hi_kh: u64, // bits 0..54: len_hi; bits 54..62: height (u8); bits 62..64: kind (u8)
    first_cnt: u64,
    first_sym: u32, // INF if EMPTY
    a: u32,         // RUN: sym; CAT: left_rid
    last_cnt: u64,
    last_sym: u32,  // INF if EMPTY
    b: u32,         // RUN: 0;   CAT: right_rid
    h1: u64,
    p1: u64,
}

/// 32-byte (exact half cache-line!) epoch-stamped Sprint 52C left-spine binary-lifting cache slot
/// for deep `DagRope`s (`height >= 48`), storing exact `2^1..2^5`-th left-spine ancestors (`tgt[k]`).
/// Direct-mapped 128KB L2-hot cache => ZERO per-rope `mk_cat_raw` write overhead & `O(1)` epoch flush!
#[repr(C, align(32))]
#[derive(Copy, Clone, Debug, Default)]
struct DagJumpNode {
    epoch: u32,
    rid: u32,
    levels: u32, // number of valid entries in `tgt` (`1..=5`)
    tgt: [u32; DAG_LJUMP_MAX_LEVELS],
}

const _: () = {
    assert!(core::mem::size_of::<DagRopeNode>() == 64);
    assert!(core::mem::size_of::<DagJumpNode>() == 32);
};

impl DagRopeNode {
    #[inline(always)]
    const fn pack_len_hi_kh(len: u128, height: u8, kind: u8) -> (u64, u64) {
        let lo = len as u64;
        let hi = ((len >> 64) as u64) & DAG_LEN_HI_MASK;
        let hi_kh = hi | ((height as u64) << 54) | (((kind as u64) & 3) << 62);
        (lo, hi_kh)
    }

    #[inline(always)]
    const fn len(&self) -> u128 {
        (((self.len_hi_kh & DAG_LEN_HI_MASK) as u128) << 64) | (self.len_lo as u128)
    }

    #[inline(always)]
    const fn height(&self) -> u8 {
        ((self.len_hi_kh >> 54) & 0xFF) as u8
    }

    #[inline(always)]
    const fn kind(&self) -> u8 {
        (self.len_hi_kh >> 62) as u8
    }
}

const RT_EPOCH12_MASK: u16 = 0x0FFF;
const RT_HEAD_EMPTY20: u32 = 0x000F_FFFF;

/// 8-byte (single 64-bit register load!) epoch-stamped direct head pointer + 32-bit exact
/// symbol-set zero-load pre-filter per signed `RankWordId` (cuts `rt_heads` RAM 50%: 16MB -> 8MB/worker!).
/// Layout of `word: u64`:
/// - bits 0..12:  `epoch: u16` (`1..=4095`; `0` = empty/invalid)
/// - bits 12..32: `head20: u32` (`RT_HEAD_EMPTY20` = empty, max `1,048,574` records)
/// - bits 32..64: `sym_mask32: u32` (exact bit for symbols `0..=30`, bit `31` for `>= 31`; single `>> 32`!)
#[repr(C, align(8))]
#[derive(Copy, Clone, Debug, Default)]
struct RtHead {
    word: u64,
}

impl RtHead {
    #[inline(always)]
    const fn pack(epoch: u16, head20: u32, sym_mask32: u32) -> Self {
        Self {
            word: ((epoch & RT_EPOCH12_MASK) as u64)
                | (((head20 & RT_HEAD_EMPTY20) as u64) << 12)
                | ((sym_mask32 as u64) << 32),
        }
    }

    #[inline(always)]
    const fn epoch(self) -> u16 {
        (self.word as u16) & RT_EPOCH12_MASK
    }

    #[inline(always)]
    const fn head(self) -> u32 {
        ((self.word >> 12) as u32) & RT_HEAD_EMPTY20
    }

    #[inline(always)]
    const fn sym_mask(self) -> u32 {
        (self.word >> 32) as u32
    }

    #[inline(always)]
    fn or_sym_mask(&mut self, rec_mask: u32) {
        self.word |= (rec_mask as u64) << 32;
    }
}

/// 32-byte (exact half cache-line, power-of-2!) compressed `RangeTable_DAG` record `(p, [lo, hi], q)`
/// with Sprint 52F 8B zero-load inline fast-reject metadata (`p_len32`, `p_fc_kind`)!
/// Rejects non-matching records and resolves small `RUN` hits with ZERO `ropes[rec.p]` loads!
#[repr(C, align(32))]
#[derive(Copy, Clone, Debug, Default)]
struct RtRecSlot {
    p: u32,
    q: u32,
    lo: u32,
    hi: u32,
    next: u32,
    p_first: u32,
    /// Exact `p.len()` if `p.len() < u32::MAX`, else `u32::MAX`.
    p_len32: u32,
    /// Bit 31: `1` iff `p.kind() == DAG_ROPE_RUN`; bits 0..31: `min(p.first_cnt, 0x7FFF_FFFF)`.
    p_fc_kind: u32,
}

const _: () = {
    assert!(core::mem::size_of::<RtHead>() == 8);
    assert!(core::mem::size_of::<RtRecSlot>() == 32);
};

#[derive(Copy, Clone, Debug, Default)]
pub struct RtRecVal {
    pub p: u32,
    pub q: u32,
    pub lo: u32,
    pub hi: u32,
}

impl RtRecVal {
    #[inline(always)]
    const fn id_all() -> Self {
        Self {
            p: DAG_RID_EMPTY,
            q: DAG_RID_EMPTY,
            lo: 0,
            hi: DAG_SYM_INF,
        }
    }
}

/// 64-byte exact proved-equal slice memo entry (supports full 118-bit offsets & lengths!).
#[repr(C, align(64))]
#[derive(Copy, Clone, Debug, Default)]
struct DagEqMemoSlot {
    epoch: u32,
    u: u32,
    v: u32,
    _pad: u32,
    ou: u128,
    ov: u128,
    len: u128,
}

const _: () = {
    assert!(core::mem::size_of::<DagEqMemoSlot>() == 64);
};

/// 16-byte direct cache for `eval(w, [0]) -> out_rid` (4-way cache-aligned!).
#[repr(C, align(16))]
#[derive(Copy, Clone, Debug, Default)]
struct ZeroEvalSlot {
    epoch: u32,
    w: i32,
    out_rid: u32,
    _pad: u32,
}

#[derive(Copy, Clone, Debug)]
enum RtEvalFrame {
    Second { v: i32 },
    SecondFromZero { v: i32 },
    Merge { w: i32, r1: RtRecVal },
    StoreZero { w: i32 },
}

#[derive(Copy, Clone, Debug)]
enum EqFrame {
    Check {
        u: u32,
        ou: u128,
        v: u32,
        ov: u128,
        len: u128,
    },
    MarkEq {
        u: u32,
        ou: u128,
        v: u32,
        ov: u128,
        len: u128,
    },
}

pub struct RangeTableDagEngine {
    // Persistent AVL RLE-normal `DagRope` pool + exact union-find canonical representatives
    ropes: Vec<DagRopeNode>,
    canon_parent: Vec<u32>,
    has_canon_unions: bool,
    rope_len: usize,
    rope_intern: Vec<EpochSlot>,
    rope_mask: usize,
    // Sprint 52C / 60F compact direct-mapped left-spine binary-lifting cache (256KB, ZERO mk_cat writes!)
    ljump_cache: Vec<DagJumpNode>,
    ljump_mask: usize,
    ljump_len: usize,
    // Sprint 60F 1-entry Sector-0-first `x -> x[x.first_cnt]` cache (cleared on epoch/pool reset!)
    last_run_x: u32,
    last_run_nxt: u32,
    // L1-resident direct LUTs (zero hash probes for common small ropes!)
    run1_lut: [u32; DAG_SYM_LUT_LEN],
    pair_0e_lut: [u32; DAG_SYM_LUT_LEN],
    pair_e0_lut: [u32; DAG_SYM_LUT_LEN],
    // Direct `wid -> RangeRec` linked-list index (0 hashing, independent O(1) epoch flush!)
    rt_heads: Vec<RtHead>,
    /// `v0.9.0` (`63B/63C` + `64F`) packed `epoch12 | misses20` side array for exact `W_online`
    /// conservation telemetry (`+0B` on `RtHead` / `RtRecSlot` POD structs!).
    rt_gate_misses: Vec<u32>,
    rt_recs: Vec<RtRecSlot>,
    rt_rec_len: usize,
    // Direct `eval(w, [0]) -> out_rid` 4-way cache
    zero_eval_memo: Vec<ZeroEvalSlot>,
    zero_eval_mask: usize,
    // Exact deterministic proved-equal slice memo
    eq_memo: Vec<DagEqMemoSlot>,
    eq_memo_mask: usize,
    // Preallocated stackless evaluation + equality + left-spine scratch buffers
    eval_stk: Vec<RtEvalFrame>,
    eq_stk: Vec<EqFrame>,
    spine_buf: [u32; 256],
    shift_spine: [u32; 256],
    // O(1) epoch counters
    intern_epoch: u16,
    rt_epoch: u32,       // governs `zero_eval_memo` & `eq_memo` (bumped on reset/rope soft-clear)
    rt_table_epoch: u16, // governs 8B packed `rt_heads` ONLY (flushed independently when `rt_recs` fills!)
    // Telemetry
    pub diag_rt_hits: u64,
    pub diag_rt_misses: u64,
    pub diag_rt_inserts: u64,
    pub diag_rt_merges: u64,
    pub diag_rt_merge_misses: u64,
    pub diag_rt_subsumed: u64,
    pub diag_rt_chain_capped: u64,
    pub diag_rt_fast_rejects: u64,
    pub diag_dag_ljumps: u64,
    pub diag_rt_max_w: u32,
    pub diag_rt_max_w_online: u32,
    pub diag_rt_active_gates: u32,
    pub diag_rt_peak_active_gates: u32,
    pub diag_rt_max_h: u32,
    pub diag_aff_top_hits: u64,
    pub diag_aff_z_hits: u64,
    pub diag_invisible_skips: u64,
    pub diag_zero_memo_hits: u64,
    pub diag_soft_clears: u64,
    pub diag_table_flushes: u64,
    pub diag_budget_hits: u64,
    pub diag_pool_ovf: u64,
    pub diag_stk_ovf: u64,
}

impl RangeTableDagEngine {
    pub fn new(rw_cap: usize, rope_cap: usize, rec_cap: usize) -> Self {
        let rcap = rope_cap.max(4096);
        let rhcap = (rcap * 2).next_power_of_two();
        let lj_cap = DAG_LJUMP_CACHE_CAP;
        let heads_cap = rw_cap.max(1024) * 2;
        let recs_cap = rec_cap.clamp(4096, RT_HEAD_EMPTY20 as usize);
        let zm_cap = (recs_cap / 2).clamp(4096, 131_072).next_power_of_two();
        let eq_cap = if rcap >= 1_048_576 {
            65_536
        } else if rcap >= 524_288 {
            16_384
        } else {
            8_192
        };

        let mut eng = Self {
            ropes: vec![DagRopeNode::default(); rcap],
            canon_parent: vec![0u32; rcap],
            has_canon_unions: false,
            rope_len: 0,
            rope_intern: vec![EpochSlot::default(); rhcap],
            rope_mask: rhcap - 1,
            ljump_cache: vec![DagJumpNode::default(); lj_cap],
            ljump_mask: lj_cap - 1,
            ljump_len: 0,
            last_run_x: DAG_RID_EMPTY,
            last_run_nxt: DAG_SYM_INF,
            run1_lut: [0u32; DAG_SYM_LUT_LEN],
            pair_0e_lut: [0u32; DAG_SYM_LUT_LEN],
            pair_e0_lut: [0u32; DAG_SYM_LUT_LEN],
            rt_heads: vec![RtHead::default(); heads_cap],
            rt_gate_misses: vec![0u32; heads_cap],
            rt_recs: vec![RtRecSlot::default(); recs_cap],
            rt_rec_len: 0,
            zero_eval_memo: vec![ZeroEvalSlot::default(); zm_cap],
            zero_eval_mask: zm_cap - 1,
            eq_memo: vec![DagEqMemoSlot::default(); eq_cap],
            eq_memo_mask: eq_cap - 1,
            eval_stk: Vec::with_capacity(16_384),
            eq_stk: Vec::with_capacity(4096),
            spine_buf: [0u32; 256],
            shift_spine: [0u32; 256],
            intern_epoch: 1,
            rt_epoch: 1,
            rt_table_epoch: 1,
            diag_rt_hits: 0,
            diag_rt_misses: 0,
            diag_rt_inserts: 0,
            diag_rt_merges: 0,
            diag_rt_merge_misses: 0,
            diag_rt_subsumed: 0,
            diag_rt_chain_capped: 0,
            diag_rt_fast_rejects: 0,
            diag_dag_ljumps: 0,
            diag_rt_max_w: 0,
            diag_rt_max_w_online: 0,
            diag_rt_active_gates: 0,
            diag_rt_peak_active_gates: 0,
            diag_rt_max_h: 0,
            diag_aff_top_hits: 0,
            diag_aff_z_hits: 0,
            diag_invisible_skips: 0,
            diag_zero_memo_hits: 0,
            diag_soft_clears: 0,
            diag_table_flushes: 0,
            diag_budget_hits: 0,
            diag_pool_ovf: 0,
            diag_stk_ovf: 0,
        };
        eng.init_base_ropes();
        eng
    }

    pub fn new_empty() -> Self {
        Self {
            ropes: Vec::new(),
            canon_parent: Vec::new(),
            has_canon_unions: false,
            rope_len: 0,
            rope_intern: Vec::new(),
            rope_mask: 0,
            ljump_cache: Vec::new(),
            ljump_mask: 0,
            ljump_len: 0,
            last_run_x: DAG_RID_EMPTY,
            last_run_nxt: DAG_SYM_INF,
            run1_lut: [0u32; DAG_SYM_LUT_LEN],
            pair_0e_lut: [0u32; DAG_SYM_LUT_LEN],
            pair_e0_lut: [0u32; DAG_SYM_LUT_LEN],
            rt_heads: Vec::new(),
            rt_gate_misses: Vec::new(),
            rt_recs: Vec::new(),
            rt_rec_len: 0,
            zero_eval_memo: Vec::new(),
            zero_eval_mask: 0,
            eq_memo: Vec::new(),
            eq_memo_mask: 0,
            eval_stk: Vec::new(),
            eq_stk: Vec::new(),
            spine_buf: [0u32; 256],
            shift_spine: [0u32; 256],
            intern_epoch: 1,
            rt_epoch: 1,
            rt_table_epoch: 1,
            diag_rt_hits: 0,
            diag_rt_misses: 0,
            diag_rt_inserts: 0,
            diag_rt_merges: 0,
            diag_rt_merge_misses: 0,
            diag_rt_subsumed: 0,
            diag_rt_chain_capped: 0,
            diag_rt_fast_rejects: 0,
            diag_dag_ljumps: 0,
            diag_rt_max_w: 0,
            diag_rt_max_w_online: 0,
            diag_rt_active_gates: 0,
            diag_rt_peak_active_gates: 0,
            diag_rt_max_h: 0,
            diag_aff_top_hits: 0,
            diag_aff_z_hits: 0,
            diag_invisible_skips: 0,
            diag_zero_memo_hits: 0,
            diag_soft_clears: 0,
            diag_table_flushes: 0,
            diag_budget_hits: 0,
            diag_pool_ovf: 0,
            diag_stk_ovf: 0,
        }
    }

    #[inline(always)]
    pub fn is_allocated(&self) -> bool {
        !self.ropes.is_empty()
    }

    #[inline(always)]
    pub fn rope_count(&self) -> usize {
        self.rope_len
    }

    #[inline(always)]
    pub fn rec_count(&self) -> usize {
        self.rt_rec_len
    }

    #[inline(always)]
    pub fn ljump_count(&self) -> usize {
        self.ljump_len
    }

    #[inline(always)]
    pub const fn rt_head_size() -> usize {
        core::mem::size_of::<RtHead>()
    }

    #[inline(always)]
    pub const fn rt_rec_slot_size() -> usize {
        core::mem::size_of::<RtRecSlot>()
    }

    #[inline(always)]
    pub const fn dag_rope_node_size() -> usize {
        core::mem::size_of::<DagRopeNode>()
    }

    #[inline(always)]
    pub const fn dag_jump_node_size() -> usize {
        core::mem::size_of::<DagJumpNode>()
    }

    #[inline(always)]
    pub fn rt_epoch(&self) -> u32 {
        self.rt_epoch
    }

    pub fn capacity_sum(&self) -> usize {
        self.ropes.capacity()
            + self.canon_parent.capacity()
            + self.rope_intern.capacity()
            + self.ljump_cache.capacity()
            + self.rt_heads.capacity()
            + self.rt_gate_misses.capacity()
            + self.rt_recs.capacity()
            + self.zero_eval_memo.capacity()
            + self.eq_memo.capacity()
            + self.eval_stk.capacity()
            + self.eq_stk.capacity()
    }

    /// Exact `63B/63C` online miss/merge conservation invariant on `RangeTable_DAG`:
    /// `merge_misses == inserts + merges + subsumed + chain_capped` and `max_w <= max_w_online`!
    #[inline(always)]
    pub fn conservation_ok(&self) -> bool {
        self.diag_rt_merge_misses
            == self.diag_rt_inserts
                + self.diag_rt_merges
                + self.diag_rt_subsumed
                + self.diag_rt_chain_capped
            && self.diag_rt_max_w <= self.diag_rt_max_w_online
    }

    /// Runtime audit of all 4 `RangeTable_DAG` POD struct sizes (`RtHead=8B`, `RtRecSlot=32B`,
    /// `DagRopeNode=64B`, `DagJumpNode=32B` — strictly `+0B`!).
    #[inline(always)]
    pub const fn pod_sizes() -> (usize, usize, usize, usize) {
        (
            core::mem::size_of::<RtHead>(),
            core::mem::size_of::<RtRecSlot>(),
            core::mem::size_of::<DagRopeNode>(),
            core::mem::size_of::<DagJumpNode>(),
        )
    }

    fn init_base_ropes(&mut self) {
        if self.ropes.len() < DAG_ROPE_BASE_LEN {
            return;
        }
        if self.has_canon_unions {
            let n = self.rope_len.min(self.canon_parent.len());
            self.canon_parent[..n].fill(0);
            self.has_canon_unions = false;
        }
        let (elo, ehi) = DagRopeNode::pack_len_hi_kh(0, 0, DAG_ROPE_EMPTY);
        self.ropes[DAG_RID_EMPTY as usize] = DagRopeNode {
            len_lo: elo,
            len_hi_kh: ehi,
            first_cnt: 0,
            first_sym: DAG_SYM_INF,
            a: 0,
            last_cnt: 0,
            last_sym: DAG_SYM_INF,
            b: 0,
            h1: 0,
            p1: 1,
        };
        for c in 1..=DAG_Z_LUT_MAX {
            let (g, p1) = run_geom_and_pow_p1(c);
            let (lo, hi) = DagRopeNode::pack_len_hi_kh(c as u128, 1, DAG_ROPE_RUN);
            self.ropes[c as usize] = DagRopeNode {
                len_lo: lo,
                len_hi_kh: hi,
                first_cnt: c,
                first_sym: 0,
                a: 0,
                last_cnt: c,
                last_sym: 0,
                b: 0,
                h1: g, // (0 + 1) * g == g
                p1,
            };
        }
        self.rope_len = DAG_ROPE_BASE_LEN;
        self.ljump_len = 0;
        self.last_run_x = DAG_RID_EMPTY;
        self.last_run_nxt = DAG_SYM_INF;
        self.rt_rec_len = 0;
        self.run1_lut = [0u32; DAG_SYM_LUT_LEN];
        self.run1_lut[0] = DAG_RID_ZERO;
        self.pair_0e_lut = [0u32; DAG_SYM_LUT_LEN];
        self.pair_e0_lut = [0u32; DAG_SYM_LUT_LEN];
    }

    /// `O(1)` independent flush of ONLY `rt_heads`/`rt_recs` (keeps ALL `DagRope`s, `canon_parent`,
    /// `eq_memo`, and `zero_eval_memo` 100% intact and NEVER aborts `eval_at`!).
    #[inline]
    fn flush_rt_table_only(&mut self) {
        if self.rt_table_epoch == RT_EPOCH12_MASK {
            self.rt_heads.fill(RtHead::default());
            self.rt_gate_misses.fill(0);
            self.rt_table_epoch = 1;
        } else {
            self.rt_table_epoch += 1;
        }
        self.rt_rec_len = 0;
        self.diag_rt_active_gates = 0;
        self.diag_table_flushes += 1;
    }

    /// `O(1)` soft-clear of ONLY ephemeral `DagRope` + `RangeTable` pools (keeps `RankWordDAG` intact!).
    /// ZERO heap allocations! Used when `rope_cap` saturates mid-run (e.g. `SqAltF0F1(5)`).
    pub fn soft_clear_pools(&mut self) {
        if self.ropes.is_empty() {
            return;
        }
        if self.intern_epoch == u16::MAX {
            self.rope_intern.fill(EpochSlot::default());
            self.intern_epoch = 1;
        } else {
            self.intern_epoch += 1;
        }
        if self.rt_epoch == u32::MAX {
            self.zero_eval_memo.fill(ZeroEvalSlot::default());
            self.eq_memo.fill(DagEqMemoSlot::default());
            self.ljump_cache.fill(DagJumpNode::default());
            self.rt_epoch = 1;
        } else {
            self.rt_epoch += 1;
        }
        if self.rt_table_epoch == RT_EPOCH12_MASK {
            self.rt_heads.fill(RtHead::default());
            self.rt_gate_misses.fill(0);
            self.rt_table_epoch = 1;
        } else {
            self.rt_table_epoch += 1;
        }
        self.diag_rt_active_gates = 0;
        self.eval_stk.clear();
        self.eq_stk.clear();
        self.init_base_ropes();
        self.diag_soft_clears += 1;
    }

    /// Full `O(1)` epoch reset between terms/runs!
    pub fn reset(&mut self) {
        if self.ropes.is_empty() {
            return;
        }
        if self.intern_epoch == u16::MAX {
            self.rope_intern.fill(EpochSlot::default());
            self.intern_epoch = 1;
        } else {
            self.intern_epoch += 1;
        }
        if self.rt_epoch == u32::MAX {
            self.zero_eval_memo.fill(ZeroEvalSlot::default());
            self.eq_memo.fill(DagEqMemoSlot::default());
            self.ljump_cache.fill(DagJumpNode::default());
            self.rt_epoch = 1;
        } else {
            self.rt_epoch += 1;
        }
        if self.rt_table_epoch == RT_EPOCH12_MASK {
            self.rt_heads.fill(RtHead::default());
            self.rt_gate_misses.fill(0);
            self.rt_table_epoch = 1;
        } else {
            self.rt_table_epoch += 1;
        }
        self.eval_stk.clear();
        self.eq_stk.clear();
        self.diag_rt_hits = 0;
        self.diag_rt_misses = 0;
        self.diag_rt_inserts = 0;
        self.diag_rt_merges = 0;
        self.diag_rt_merge_misses = 0;
        self.diag_rt_subsumed = 0;
        self.diag_rt_chain_capped = 0;
        self.diag_rt_fast_rejects = 0;
        self.diag_dag_ljumps = 0;
        self.diag_rt_max_w = 0;
        self.diag_rt_max_w_online = 0;
        self.diag_rt_active_gates = 0;
        self.diag_rt_peak_active_gates = 0;
        self.diag_rt_max_h = 0;
        self.diag_aff_top_hits = 0;
        self.diag_aff_z_hits = 0;
        self.diag_invisible_skips = 0;
        self.diag_zero_memo_hits = 0;
        self.diag_soft_clears = 0;
        self.diag_table_flushes = 0;
        self.diag_budget_hits = 0;
        self.diag_pool_ovf = 0;
        self.diag_stk_ovf = 0;
        self.init_base_ropes();
    }

    #[inline(always)]
    fn find_canon(&mut self, mut u: u32) -> u32 {
        if !self.has_canon_unions || (u as usize) < DAG_ROPE_BASE_LEN {
            return u;
        }
        let mut p = self.canon_parent[u as usize];
        if p == 0 {
            return u;
        }
        loop {
            let gp = self.canon_parent[p as usize];
            if gp == 0 {
                return p;
            }
            self.canon_parent[u as usize] = gp;
            u = p;
            p = gp;
        }
    }

    #[inline(always)]
    fn union_canon(&mut self, u: u32, v: u32) {
        if u == DAG_RID_EMPTY || v == DAG_RID_EMPTY {
            return;
        }
        let ru = self.find_canon(u);
        let rv = self.find_canon(v);
        if ru == rv {
            return;
        }
        self.has_canon_unions = true;
        // Prefer strictly shallower valid AVL tree as canonical representative (tie-break smaller ID)
        let hu = self.ropes[ru as usize].height();
        let hv = self.ropes[rv as usize].height();
        if hu < hv || (hu == hv && ru < rv) {
            self.canon_parent[rv as usize] = ru;
        } else {
            self.canon_parent[ru as usize] = rv;
        }
    }

    #[inline(always)]
    fn ljump_slot(&self, u: u32) -> usize {
        (u.wrapping_mul(0x9e37_79b1) as usize) & self.ljump_mask
    }

    #[inline(always)]
    fn peek_ljump(&self, u: u32) -> Option<DagJumpNode> {
        if self.ljump_cache.is_empty() {
            return None;
        }
        let cur_e = self.ljump_cache[self.ljump_slot(u)];
        if cur_e.epoch == self.rt_epoch && cur_e.rid == u {
            Some(cur_e)
        } else {
            None
        }
    }

    #[inline(never)]
    fn build_ljump_slow(&mut self, u: u32) -> Option<DagJumpNode> {
        let mut tgt = [0u32; DAG_LJUMP_MAX_LEVELS];
        let mut cur = u;
        let mut step = 0u32;
        let mut levels = 0u32;
        let mut next_pow = 2u32;
        while step < 32 {
            let (rk, ra) = {
                let rn = &self.ropes[cur as usize];
                (rn.kind(), rn.a)
            };
            if rk != DAG_ROPE_CAT {
                break;
            }
            cur = ra;
            step += 1;
            if step == next_pow {
                tgt[levels as usize] = cur;
                levels += 1;
                next_pow <<= 1;
            }
        }
        if levels == 0 {
            return None;
        }
        let node = DagJumpNode {
            epoch: self.rt_epoch,
            rid: u,
            levels,
            tgt,
        };
        let slot = self.ljump_slot(u);
        self.ljump_cache[slot] = node;
        self.ljump_len += 1;
        Some(node)
    }

    /// Looks up or builds a 32B epoch-stamped binary-lifting jump entry (`2^1..2^5` left hops)
    /// for deep `DagRope`s (`height >= 12`). Fast-path cache hit stays inline; miss builds out-of-line!
    #[inline(always)]
    fn get_or_build_ljump(&mut self, u: u32) -> Option<DagJumpNode> {
        if self.ljump_cache.is_empty() {
            return None;
        }
        let cur_e = self.ljump_cache[self.ljump_slot(u)];
        if cur_e.epoch == self.rt_epoch && cur_e.rid == u {
            return Some(cur_e);
        }
        self.build_ljump_slow(u)
    }

    // -------------------------------------------------------------------------
    // 1. Persistent AVL-Balanced RLE-Normal `DagRope` Primitives
    // -------------------------------------------------------------------------

    #[inline(always)]
    fn hash_run(sym: u32, cnt: u64) -> u64 {
        let mut x = ((DAG_ROPE_RUN as u64) << 56)
            ^ ((sym as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15))
            ^ cnt.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        x ^= x >> 31;
        x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^ (x >> 29)
    }

    #[inline(always)]
    fn hash_cat(l: u32, r: u32) -> u64 {
        let mut x = ((DAG_ROPE_CAT as u64) << 56)
            ^ ((l as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15))
            ^ ((r as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9));
        x ^= x >> 31;
        x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^ (x >> 29)
    }

    #[inline(always)]
    pub fn mk_run(&mut self, sym: u32, cnt: u64) -> Result<u32, CutErr> {
        if cnt == 0 {
            return Ok(DAG_RID_EMPTY);
        }
        if sym == 0 && cnt <= DAG_Z_LUT_MAX {
            return Ok(cnt as u32);
        }
        if cnt == 1 && (sym as usize) < DAG_SYM_LUT_LEN {
            let c = self.run1_lut[sym as usize];
            if c != 0 {
                return Ok(c);
            }
            let id = self.mk_run_slow(sym, 1)?;
            self.run1_lut[sym as usize] = id;
            return Ok(id);
        }
        self.mk_run_slow(sym, cnt)
    }

    fn mk_run_slow(&mut self, sym: u32, cnt: u64) -> Result<u32, CutErr> {
        let h = Self::hash_run(sym, cnt);
        let ep = self.intern_epoch;
        let fp = (h >> 48) as u16;
        let start = (h as usize) & self.rope_mask;
        let mut free_bi = usize::MAX;
        for step in 0..DAG_HASH_MAX_PROBE {
            let bi = (start + step) & self.rope_mask;
            let sl = self.rope_intern[bi];
            if sl.epoch != ep {
                free_bi = bi;
                break;
            }
            if sl.fp16 != fp {
                continue;
            }
            let rn = &self.ropes[sl.val as usize];
            if rn.kind() == DAG_ROPE_RUN && rn.a == sym && rn.first_cnt == cnt {
                return Ok(sl.val);
            }
        }
        if self.rope_len >= self.ropes.len() {
            self.diag_pool_ovf += 1;
            return Err(CutErr::PoolFull);
        }
        let (g, p1) = run_geom_and_pow_p1(cnt);
        let h1 = mul_mod_p1((sym as u64) + 1, g);
        let (lo, hi) = DagRopeNode::pack_len_hi_kh(cnt as u128, 1, DAG_ROPE_RUN);
        let id = self.rope_len as u32;
        self.ropes[self.rope_len] = DagRopeNode {
            len_lo: lo,
            len_hi_kh: hi,
            first_cnt: cnt,
            first_sym: sym,
            a: sym,
            last_cnt: cnt,
            last_sym: sym,
            b: 0,
            h1,
            p1,
        };
        self.rope_len += 1;
        if free_bi != usize::MAX {
            self.rope_intern[free_bi] = EpochSlot {
                epoch: ep,
                fp16: fp,
                val: id,
            };
        }
        if 1 > self.diag_rt_max_h {
            self.diag_rt_max_h = 1;
        }
        Ok(id)
    }

    #[inline(always)]
    fn mk_cat_raw(&mut self, l: u32, r: u32) -> Result<u32, CutErr> {
        let h = Self::hash_cat(l, r);
        let ep = self.intern_epoch;
        let fp = (h >> 48) as u16;
        let start = (h as usize) & self.rope_mask;
        let mut free_bi = usize::MAX;
        for step in 0..DAG_HASH_MAX_PROBE {
            let bi = (start + step) & self.rope_mask;
            let sl = self.rope_intern[bi];
            if sl.epoch != ep {
                free_bi = bi;
                break;
            }
            if sl.fp16 != fp {
                continue;
            }
            let rn = &self.ropes[sl.val as usize];
            if rn.kind() == DAG_ROPE_CAT && rn.a == l && rn.b == r {
                return Ok(sl.val);
            }
        }
        self.mk_cat_alloc_slow(l, r, ep, fp, free_bi)
    }

    #[inline(never)]
    fn mk_cat_alloc_slow(
        &mut self,
        l: u32,
        r: u32,
        ep: u16,
        fp: u16,
        free_bi: usize,
    ) -> Result<u32, CutErr> {
        if self.rope_len >= self.ropes.len() {
            self.diag_pool_ovf += 1;
            return Err(CutErr::PoolFull);
        }
        let nl = &self.ropes[l as usize];
        let nr = &self.ropes[r as usize];
        debug_assert!(nl.last_sym != nr.first_sym);
        let ln = nl.len().checked_add(nr.len()).ok_or(CutErr::Overflow)?;
        if ln > DAG_MAX_LEN {
            return Err(CutErr::Overflow);
        }
        let hl = nl.height();
        let hr = nr.height();
        let ht = (if hl >= hr { hl } else { hr }).saturating_add(1);
        if ht >= DAG_MAX_ROPE_HEIGHT {
            return Err(CutErr::Overflow);
        }
        let pr1 = nr.p1;
        let hv1 = add_mod_p1(mul_mod_p1(nl.h1, pr1), nr.h1);
        let pw1 = mul_mod_p1(nl.p1, pr1);
        let nl_fc = nl.first_cnt;
        let nl_fs = nl.first_sym;
        let nr_lc = nr.last_cnt;
        let nr_ls = nr.last_sym;
        let (lo, hi) = DagRopeNode::pack_len_hi_kh(ln, ht, DAG_ROPE_CAT);
        let id = self.rope_len as u32;
        self.ropes[self.rope_len] = DagRopeNode {
            len_lo: lo,
            len_hi_kh: hi,
            first_cnt: nl_fc,
            first_sym: nl_fs,
            a: l,
            last_cnt: nr_lc,
            last_sym: nr_ls,
            b: r,
            h1: hv1,
            p1: pw1,
        };
        self.rope_len += 1;
        if free_bi != usize::MAX {
            self.rope_intern[free_bi] = EpochSlot {
                epoch: ep,
                fp16: fp,
                val: id,
            };
        }
        if (ht as u32) > self.diag_rt_max_h {
            self.diag_rt_max_h = ht as u32;
        }
        Ok(id)
    }

    #[inline(always)]
    fn atom_ids(&mut self, e: u32) -> Result<(u32, u32, u32), CutErr> {
        let re = self.mk_run(e, 1)?;
        if (e as usize) < DAG_SYM_LUT_LEN {
            let mut r0e = self.pair_0e_lut[e as usize];
            if r0e == 0 {
                r0e = self.mk_cat_raw(DAG_RID_ZERO, re)?;
                self.pair_0e_lut[e as usize] = r0e;
            }
            let mut re0 = self.pair_e0_lut[e as usize];
            if re0 == 0 {
                re0 = self.mk_cat_raw(re, DAG_RID_ZERO)?;
                self.pair_e0_lut[e as usize] = re0;
            }
            return Ok((re, r0e, re0));
        }
        let r0e = self.mk_cat_raw(DAG_RID_ZERO, re)?;
        let re0 = self.mk_cat_raw(re, DAG_RID_ZERO)?;
        Ok((re, r0e, re0))
    }

    fn balance(&mut self, l: u32, r: u32) -> Result<u32, CutErr> {
        let (hl, ll, lr) = {
            let nl = &self.ropes[l as usize];
            (nl.height(), nl.a, nl.b)
        };
        let (hr, rl, rr) = {
            let nr = &self.ropes[r as usize];
            (nr.height(), nr.a, nr.b)
        };
        if hl > hr + 1 {
            if self.ropes[ll as usize].height() >= self.ropes[lr as usize].height() {
                let nr2 = self.mk_cat_raw(lr, r)?;
                return self.mk_cat_raw(ll, nr2);
            }
            let (lra, lrb) = {
                let nlr = &self.ropes[lr as usize];
                (nlr.a, nlr.b)
            };
            let c1 = self.mk_cat_raw(ll, lra)?;
            let c2 = self.mk_cat_raw(lrb, r)?;
            return self.mk_cat_raw(c1, c2);
        }
        if hr > hl + 1 {
            if self.ropes[rr as usize].height() >= self.ropes[rl as usize].height() {
                let nl2 = self.mk_cat_raw(l, rl)?;
                return self.mk_cat_raw(nl2, rr);
            }
            let (rla, rlb) = {
                let nrl = &self.ropes[rl as usize];
                (nrl.a, nrl.b)
            };
            let c1 = self.mk_cat_raw(l, rla)?;
            let c2 = self.mk_cat_raw(rlb, rr)?;
            return self.mk_cat_raw(c1, c2);
        }
        self.mk_cat_raw(l, r)
    }

    /// `v0.9.0` (`64F`) inline height-matched `join_disjoint_fast`: avoids recursion on the
    /// common balanced (`|hu - hv| <= 1`) case!
    #[inline(always)]
    fn join_disjoint_fast(&mut self, u: u32, v: u32) -> Result<u32, CutErr> {
        if u == DAG_RID_EMPTY {
            return Ok(v);
        }
        if v == DAG_RID_EMPTY {
            return Ok(u);
        }
        let hu = self.ropes[u as usize].height();
        let hv = self.ropes[v as usize].height();
        if hu <= hv + 1 && hv <= hu + 1 {
            return self.mk_cat_raw(u, v);
        }
        self.join_disjoint(u, v)
    }

    fn join_disjoint(&mut self, u: u32, v: u32) -> Result<u32, CutErr> {
        if u == DAG_RID_EMPTY {
            return Ok(v);
        }
        if v == DAG_RID_EMPTY {
            return Ok(u);
        }
        let (hu, ua, ub) = {
            let nu = &self.ropes[u as usize];
            (nu.height(), nu.a, nu.b)
        };
        let (hv, va, vb) = {
            let nv = &self.ropes[v as usize];
            (nv.height(), nv.a, nv.b)
        };
        if hu > hv + 1 {
            let nr = self.join_disjoint(ub, v)?;
            return self.balance(ua, nr);
        }
        if hv > hu + 1 {
            let nl = self.join_disjoint(u, va)?;
            return self.balance(nl, vb);
        }
        self.mk_cat_raw(u, v)
    }

    fn drop_left_run(&mut self, u: u32) -> Result<u32, CutErr> {
        if u == DAG_RID_EMPTY {
            return Ok(DAG_RID_EMPTY);
        }
        let (k, ua, ub) = {
            let nu = &self.ropes[u as usize];
            (nu.kind(), nu.a, nu.b)
        };
        if k == DAG_ROPE_RUN {
            return Ok(DAG_RID_EMPTY);
        }
        let nl = self.drop_left_run(ua)?;
        if nl == DAG_RID_EMPTY {
            Ok(ub)
        } else {
            self.balance(nl, ub)
        }
    }

    fn drop_right_run(&mut self, u: u32) -> Result<u32, CutErr> {
        if u == DAG_RID_EMPTY {
            return Ok(DAG_RID_EMPTY);
        }
        let (k, ua, ub) = {
            let nu = &self.ropes[u as usize];
            (nu.kind(), nu.a, nu.b)
        };
        if k == DAG_ROPE_RUN {
            return Ok(DAG_RID_EMPTY);
        }
        let nr = self.drop_right_run(ub)?;
        if nr == DAG_RID_EMPTY {
            Ok(ua)
        } else {
            self.balance(ua, nr)
        }
    }

    pub fn concat(&mut self, u: u32, v: u32) -> Result<u32, CutErr> {
        if u == DAG_RID_EMPTY {
            return Ok(v);
        }
        if v == DAG_RID_EMPTY {
            return Ok(u);
        }
        let (u, v) = if self.has_canon_unions {
            (self.find_canon(u), self.find_canon(v))
        } else {
            (u, v)
        };
        let (u_ls, u_lc, u_kind, u_fc) = {
            let nu = &self.ropes[u as usize];
            (nu.last_sym, nu.last_cnt, nu.kind(), nu.first_cnt)
        };
        let (v_fs, v_fc, v_kind) = {
            let nv = &self.ropes[v as usize];
            (nv.first_sym, nv.first_cnt, nv.kind())
        };
        if u_ls == v_fs {
            let sym = u_ls;
            let cnt = u_lc.checked_add(v_fc).ok_or(CutErr::Overflow)?;
            if u_kind == DAG_ROPE_RUN && v_kind == DAG_ROPE_RUN {
                return self.mk_run(sym, cnt);
            }
            if u_kind == DAG_ROPE_RUN {
                if u_fc <= (i64::MAX as u64) {
                    return self.shift_first_cnt(v, u_fc as i64);
                }
            } else if v_kind == DAG_ROPE_RUN && v_fc <= (i64::MAX as u64) {
                return self.shift_last_cnt(u, v_fc as i64);
            }
            let mid = self.mk_run(sym, cnt)?;
            let u_rem = self.drop_right_run(u)?;
            let v_rem = self.drop_left_run(v)?;
            let lm = self.join_disjoint_fast(u_rem, mid)?;
            return self.join_disjoint_fast(lm, v_rem);
        }
        self.join_disjoint_fast(u, v)
    }

    #[inline]
    pub fn shift_first_cnt(&mut self, u: u32, delta: i64) -> Result<u32, CutErr> {
        if delta == 0 || u == DAG_RID_EMPTY {
            return Ok(u);
        }
        let (k0, fc0, a0) = {
            let nu0 = &self.ropes[u as usize];
            (nu0.kind(), nu0.first_cnt, nu0.a)
        };
        if k0 == DAG_ROPE_RUN {
            let nc = (fc0 as i128) + (delta as i128);
            if nc < 1 || nc > (u64::MAX as i128) {
                return Err(CutErr::Overflow);
            }
            return self.mk_run(a0, nc as u64);
        }
        let mut cur = u;
        let mut slen = 0usize;
        loop {
            let (k, a, b, fc) = {
                let rn = &self.ropes[cur as usize];
                (rn.kind(), rn.a, rn.b, rn.first_cnt)
            };
            if k == DAG_ROPE_CAT {
                if slen >= self.shift_spine.len() {
                    return Err(CutErr::Overflow);
                }
                self.shift_spine[slen] = b;
                slen += 1;
                cur = a;
            } else {
                let nc = (fc as i128) + (delta as i128);
                if nc < 1 || nc > (u64::MAX as i128) {
                    return Err(CutErr::Overflow);
                }
                let mut acc = self.mk_run(a, nc as u64)?;
                while slen > 0 {
                    slen -= 1;
                    let r = self.shift_spine[slen];
                    acc = self.mk_cat_raw(acc, r)?;
                }
                return Ok(acc);
            }
        }
    }

    #[inline]
    fn shift_last_cnt(&mut self, u: u32, delta: i64) -> Result<u32, CutErr> {
        if delta == 0 || u == DAG_RID_EMPTY {
            return Ok(u);
        }
        let (k0, lc0, a0) = {
            let nu0 = &self.ropes[u as usize];
            (nu0.kind(), nu0.last_cnt, nu0.a)
        };
        if k0 == DAG_ROPE_RUN {
            let nc = (lc0 as i128) + (delta as i128);
            if nc < 1 || nc > (u64::MAX as i128) {
                return Err(CutErr::Overflow);
            }
            return self.mk_run(a0, nc as u64);
        }
        let mut cur = u;
        let mut slen = 0usize;
        loop {
            let (k, a, b, lc) = {
                let rn = &self.ropes[cur as usize];
                (rn.kind(), rn.a, rn.b, rn.last_cnt)
            };
            if k == DAG_ROPE_CAT {
                if slen >= self.shift_spine.len() {
                    return Err(CutErr::Overflow);
                }
                self.shift_spine[slen] = a;
                slen += 1;
                cur = b;
            } else {
                let nc = (lc as i128) + (delta as i128);
                if nc < 1 || nc > (u64::MAX as i128) {
                    return Err(CutErr::Overflow);
                }
                let mut acc = self.mk_run(a, nc as u64)?;
                while slen > 0 {
                    slen -= 1;
                    let l = self.shift_spine[slen];
                    acc = self.mk_cat_raw(l, acc)?;
                }
                return Ok(acc);
            }
        }
    }

    pub fn drop_prefix(&mut self, u: u32, k: u128) -> Result<u32, CutErr> {
        if k == 0 {
            return Ok(u);
        }
        let (ln, rk, fc, l, r) = {
            let nu = &self.ropes[u as usize];
            (nu.len(), nu.kind(), nu.first_cnt as u128, nu.a, nu.b)
        };
        if k == ln {
            return Ok(DAG_RID_EMPTY);
        }
        if rk == DAG_ROPE_RUN {
            let rem = ln - k;
            if rem > (u64::MAX as u128) {
                return Err(CutErr::Overflow);
            }
            return self.mk_run(l, rem as u64);
        }
        if k < fc && k <= (i64::MAX as u128) {
            return self.shift_first_cnt(u, -(k as i64));
        }
        if k == fc {
            return self.drop_left_run(u);
        }
        let ll = self.ropes[l as usize].len();
        if k == ll {
            return Ok(r);
        }
        if k < ll {
            let dl = self.drop_prefix(l, k)?;
            return self.join_disjoint(dl, r);
        }
        self.drop_prefix(r, k - ll)
    }

    /// Strictly `O(H)` height-matched spine splice: computes exact
    /// `concat(head, cur_rem ++ spine_buf[slen-1] ++ ... ++ spine_buf[0])`
    /// by accumulating lower right-siblings until `height(xs) >= height(head)`,
    /// splicing `head` ONCE at matched height, then folding upper siblings ONCE!
    #[inline]
    fn splice_head_and_spine(
        &mut self,
        head: u32,
        cur_rem: u32,
        slen: usize,
    ) -> Result<u32, CutErr> {
        if head == DAG_RID_EMPTY {
            let mut xs = cur_rem;
            for i in (0..slen).rev() {
                xs = self.join_disjoint(xs, self.spine_buf[i])?;
            }
            return Ok(xs);
        }
        let h_head = self.ropes[head as usize].height();
        let (mut xs, mut next_i) = if cur_rem != DAG_RID_EMPTY {
            (cur_rem, slen)
        } else if slen > 0 {
            (self.spine_buf[slen - 1], slen - 1)
        } else {
            return Ok(head);
        };
        // Step 1: fold lower spine siblings while `height(xs) < height(head)` (O(1) per level!)
        while next_i > 0 && self.ropes[xs as usize].height() < h_head {
            next_i -= 1;
            xs = self.join_disjoint(xs, self.spine_buf[next_i])?;
        }
        // Step 2: splice `head` ONCE at matched height!
        let mut out = self.concat(head, xs)?;
        // Step 3: fold remaining upper spine siblings (100% RLE-disjoint, O(1) per level!)
        while next_i > 0 {
            next_i -= 1;
            out = self.join_disjoint(out, self.spine_buf[next_i])?;
        }
        Ok(out)
    }

    /// Single-pass `O(H)` height-matched prefix replacement: exact `concat(head, drop_prefix(body, k))`!
    #[inline]
    fn replace_prefix(&mut self, body: u32, k: u128, head: u32) -> Result<u32, CutErr> {
        if k == 0 {
            return self.concat(head, body);
        }
        if head == DAG_RID_EMPTY {
            return self.drop_prefix(body, k);
        }
        let body = if self.has_canon_unions {
            self.find_canon(body)
        } else {
            body
        };
        let head = self.find_canon(head);
        let (blen, b_fc, b_fs) = {
            let nb = &self.ropes[body as usize];
            (nb.len(), nb.first_cnt as u128, nb.first_sym)
        };
        if k == blen {
            return Ok(head);
        }
        // Super fast path: shifting first run in place (0 rebalancing, 1 spine pass!)
        if k < b_fc {
            let (hk, ha, hfc) = {
                let nh = &self.ropes[head as usize];
                (nh.kind(), nh.a, nh.first_cnt)
            };
            if hk == DAG_ROPE_RUN && ha == b_fs {
                let delta = (hfc as i128) - (k as i128);
                if delta >= (i64::MIN as i128) && delta <= (i64::MAX as i128) {
                    return self.shift_first_cnt(body, delta as i64);
                }
            }
        }
        let mut cur = body;
        let mut slen = 0usize;
        let mut cur_len = blen;
        while cur_len > k {
            let (ck, l, r) = {
                let rn_c = &self.ropes[cur as usize];
                (rn_c.kind(), rn_c.a, rn_c.b)
            };
            if ck != DAG_ROPE_CAT {
                break;
            }
            let ll = self.ropes[l as usize].len();
            if ll < k {
                break;
            }
            if slen >= self.spine_buf.len() {
                return Err(CutErr::Overflow);
            }
            self.spine_buf[slen] = r;
            slen += 1;
            cur = l;
            cur_len = ll;
        }
        let cur_rem = if cur_len == k {
            DAG_RID_EMPTY
        } else {
            self.drop_prefix(cur, k)?
        };
        self.splice_head_and_spine(head, cur_rem, slen)
    }

    #[inline(always)]
    pub fn char_at(&self, u: u32, idx: u128) -> u32 {
        if u == DAG_RID_EMPTY {
            return DAG_SYM_INF;
        }
        let mut cur = u;
        let mut rem = idx;
        let n0 = self.ropes[cur as usize];
        if rem >= n0.len() {
            return DAG_SYM_INF;
        }
        if rem < (n0.first_cnt as u128) {
            return n0.first_sym;
        }
        loop {
            let rn = self.ropes[cur as usize];
            if rn.kind() != DAG_ROPE_CAT {
                return rn.a;
            }
            if rn.height() >= DAG_LJUMP_MIN_HEIGHT && !self.ljump_cache.is_empty() {
                let jn = self.ljump_cache[self.ljump_slot(cur)];
                if jn.epoch == self.rt_epoch && jn.rid == cur {
                    let mut jumped = false;
                    for lv in (0..(jn.levels as usize)).rev() {
                        let t = jn.tgt[lv];
                        if rem < self.ropes[t as usize].len() {
                            cur = t;
                            jumped = true;
                            break;
                        }
                    }
                    if jumped {
                        continue;
                    }
                }
            }
            let l = rn.a;
            let ll = self.ropes[l as usize].len();
            if rem < ll {
                cur = l;
            } else {
                rem -= ll;
                cur = rn.b;
            }
        }
    }

    #[inline(always)]
    pub fn char_at_fast(&mut self, u: u32, idx: u128) -> u32 {
        if u == DAG_RID_EMPTY {
            return DAG_SYM_INF;
        }
        let mut cur = u;
        let mut rem = idx;
        {
            let n0 = &self.ropes[cur as usize];
            if rem >= n0.len() {
                return DAG_SYM_INF;
            }
            if rem < (n0.first_cnt as u128) {
                return n0.first_sym;
            }
        }
        loop {
            let (ck, ch, l, r) = {
                let rn = &self.ropes[cur as usize];
                (rn.kind(), rn.height(), rn.a, rn.b)
            };
            if ck != DAG_ROPE_CAT {
                return l;
            }
            let ll = self.ropes[l as usize].len();
            if rem < ll {
                if ch >= DAG_LJUMP_MIN_HEIGHT {
                    if let Some(jn) = self.get_or_build_ljump(cur) {
                        let mut jumped = false;
                        for lv in (0..(jn.levels as usize)).rev() {
                            let t = jn.tgt[lv];
                            if rem < self.ropes[t as usize].len() {
                                cur = t;
                                self.diag_dag_ljumps += 1;
                                jumped = true;
                                break;
                            }
                        }
                        if jumped {
                            continue;
                        }
                    }
                }
                cur = l;
            } else {
                rem -= ll;
                cur = r;
                if rem == 0 {
                    return self.ropes[cur as usize].first_sym;
                }
            }
        }
    }

    /// Sprint 60F Sector-0-first `ljump`-accelerated left-spine descent to find `x[x.first_cnt]`.
    /// Touches ONLY hot bytes `0..32` (`kind`/`height`/`a`) and ZERO `spine_buf` writes until the leaf parent!
    #[inline(never)]
    fn find_run_nxt_sector0(&mut self, x: u32, mut cur_h: u8) -> u32 {
        let mut cur = x;
        'deep: while cur_h >= DAG_LJUMP_MIN_HEIGHT {
            if let Some(jn) = self.get_or_build_ljump(cur) {
                if jn.levels >= 5 {
                    let t = jn.tgt[4];
                    let rn_t = &self.ropes[t as usize];
                    if rn_t.kind() == DAG_ROPE_CAT {
                        cur = t;
                        cur_h = rn_t.height();
                        self.diag_dag_ljumps += 1;
                        continue 'deep;
                    }
                }
                if jn.levels >= 4 {
                    let t = jn.tgt[3];
                    let rn_t = &self.ropes[t as usize];
                    if rn_t.kind() == DAG_ROPE_CAT {
                        cur = t;
                        cur_h = rn_t.height();
                        self.diag_dag_ljumps += 1;
                        continue 'deep;
                    }
                }
                if jn.levels >= 3 {
                    let t = jn.tgt[2];
                    let rn_t = &self.ropes[t as usize];
                    if rn_t.kind() == DAG_ROPE_CAT {
                        cur = t;
                        cur_h = rn_t.height();
                        self.diag_dag_ljumps += 1;
                        continue 'deep;
                    }
                }
                if jn.levels >= 2 {
                    let t = jn.tgt[1];
                    let rn_t = &self.ropes[t as usize];
                    if rn_t.kind() == DAG_ROPE_CAT {
                        cur = t;
                        cur_h = rn_t.height();
                        self.diag_dag_ljumps += 1;
                        continue 'deep;
                    }
                }
                if jn.levels >= 1 {
                    let t = jn.tgt[0];
                    let rn_t = &self.ropes[t as usize];
                    if rn_t.kind() == DAG_ROPE_CAT {
                        cur = t;
                        cur_h = rn_t.height();
                        self.diag_dag_ljumps += 1;
                        continue 'deep;
                    }
                }
            }
            let l = self.ropes[cur as usize].a;
            let rn_l = &self.ropes[l as usize];
            if rn_l.kind() != DAG_ROPE_CAT {
                let b = self.ropes[cur as usize].b;
                return self.ropes[b as usize].first_sym;
            }
            cur = l;
            cur_h = rn_l.height();
        }
        loop {
            let l = self.ropes[cur as usize].a;
            if self.ropes[l as usize].kind() != DAG_ROPE_CAT {
                let b = self.ropes[cur as usize].b;
                return self.ropes[b as usize].first_sym;
            }
            cur = l;
        }
    }

    /// Fast out-of-line iterative left-run replacement (no recursion, no `len()` loads along spine!).
    #[inline(never)]
    fn replace_left_run(&mut self, x: u32, q: u32) -> Result<u32, CutErr> {
        let mut cur = x;
        let mut slen = 0usize;
        loop {
            let (ck, la, rb) = {
                let rn = &self.ropes[cur as usize];
                (rn.kind(), rn.a, rn.b)
            };
            if ck != DAG_ROPE_CAT {
                break;
            }
            if slen >= self.spine_buf.len() {
                return Err(CutErr::Overflow);
            }
            self.spine_buf[slen] = rb;
            slen += 1;
            cur = la;
        }
        self.splice_head_and_spine(q, DAG_RID_EMPTY, slen)
    }

    /// Sprint 60F out-of-line deep `!p_is_run` matcher (keeps `rt_lookup` I-cache compact!):
    /// uses `ljump` binary-lifting with strict `tl.len() > plen`, touches ZERO `spine_buf` on reject,
    /// and collects/splices the spine ONLY after a match is confirmed!
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn match_cat_deep(
        &mut self,
        x: u32,
        x_h: u8,
        xlen: u128,
        rec_p: u32,
        rec_q: u32,
        rec_lo: u32,
        rec_hi: u32,
        plen: u128,
    ) -> Result<Option<u32>, CutErr> {
        let mut cur = x;
        let mut prev = DAG_RID_EMPTY;
        let mut cur_h = x_h;
        let mut cur_kind = DAG_ROPE_CAT;
        let mut cur_len = xlen;
        'walk: while cur_len > plen && cur_kind == DAG_ROPE_CAT {
            if cur_h >= DAG_LJUMP_MIN_HEIGHT {
                if let Some(jn) = self.get_or_build_ljump(cur) {
                    if jn.levels >= 5 {
                        let t = jn.tgt[4];
                        let rn_t = &self.ropes[t as usize];
                        let tl = rn_t.len();
                        if tl > plen {
                            cur = t;
                            cur_h = rn_t.height();
                            cur_kind = rn_t.kind();
                            cur_len = tl;
                            self.diag_dag_ljumps += 1;
                            continue 'walk;
                        }
                    }
                    if jn.levels >= 4 {
                        let t = jn.tgt[3];
                        let rn_t = &self.ropes[t as usize];
                        let tl = rn_t.len();
                        if tl > plen {
                            cur = t;
                            cur_h = rn_t.height();
                            cur_kind = rn_t.kind();
                            cur_len = tl;
                            self.diag_dag_ljumps += 1;
                            continue 'walk;
                        }
                    }
                    if jn.levels >= 3 {
                        let t = jn.tgt[2];
                        let rn_t = &self.ropes[t as usize];
                        let tl = rn_t.len();
                        if tl > plen {
                            cur = t;
                            cur_h = rn_t.height();
                            cur_kind = rn_t.kind();
                            cur_len = tl;
                            self.diag_dag_ljumps += 1;
                            continue 'walk;
                        }
                    }
                    if jn.levels >= 2 {
                        let t = jn.tgt[1];
                        let rn_t = &self.ropes[t as usize];
                        let tl = rn_t.len();
                        if tl > plen {
                            cur = t;
                            cur_h = rn_t.height();
                            cur_kind = rn_t.kind();
                            cur_len = tl;
                            self.diag_dag_ljumps += 1;
                            continue 'walk;
                        }
                    }
                    if jn.levels >= 1 {
                        let t = jn.tgt[0];
                        let rn_t = &self.ropes[t as usize];
                        let tl = rn_t.len();
                        if tl > plen {
                            cur = t;
                            cur_h = rn_t.height();
                            cur_kind = rn_t.kind();
                            cur_len = tl;
                            self.diag_dag_ljumps += 1;
                            continue 'walk;
                        }
                    }
                }
            }
            let l = self.ropes[cur as usize].a;
            let (ll, lk, lh) = {
                let rn_l = &self.ropes[l as usize];
                (rn_l.len(), rn_l.kind(), rn_l.height())
            };
            if ll < plen {
                break;
            }
            prev = cur;
            cur = l;
            cur_kind = lk;
            cur_h = lh;
            cur_len = ll;
        }
        let rp_h1 = self.ropes[rec_p as usize].h1;
        let matched = if cur_len == plen {
            debug_assert!(prev != DAG_RID_EMPTY && self.ropes[prev as usize].a == cur);
            let nxt = self.ropes[self.ropes[prev as usize].b as usize].first_sym;
            if nxt >= rec_lo && nxt <= rec_hi {
                let c_cur = self.find_canon(cur);
                let c_p = self.find_canon(rec_p);
                c_cur == c_p
                    || (self.ropes[c_cur as usize].h1 == rp_h1
                        && self.slice_eq(c_cur, 0, c_p, 0, plen)?)
            } else {
                false
            }
        } else {
            let nxt_ok = if rec_lo == 0 && rec_hi == DAG_SYM_INF {
                true
            } else {
                let nxt = self.char_at_fast(cur, plen);
                nxt >= rec_lo && nxt <= rec_hi
            };
            if nxt_ok && self.prefix_hash_fast(cur, plen) == rp_h1 {
                let c_p = self.find_canon(rec_p);
                self.slice_eq(cur, 0, c_p, 0, plen)?
            } else {
                false
            }
        };
        if !matched {
            return Ok(None);
        }
        let mut sc = x;
        let mut slen = 0usize;
        while sc != cur {
            if slen >= self.spine_buf.len() {
                return Err(CutErr::Overflow);
            }
            let (la, rb) = {
                let rn_s = &self.ropes[sc as usize];
                (rn_s.a, rn_s.b)
            };
            self.spine_buf[slen] = rb;
            slen += 1;
            sc = la;
        }
        let cur_rem = if cur_len == plen {
            DAG_RID_EMPTY
        } else {
            self.drop_prefix(cur, plen)?
        };
        let out = self.splice_head_and_spine(rec_q, cur_rem, slen)?;
        Ok(Some(out))
    }

    fn prefix_hash_fast(&mut self, u: u32, k: u128) -> u64 {
        if k == 0 {
            return 0;
        }
        let mut acc1 = 0u64;
        let mut cur = u;
        let mut rem = k;
        while rem > 0 {
            let (clen, ck, ch, l, r, cp1, ch1) = {
                let rn = &self.ropes[cur as usize];
                (rn.len(), rn.kind(), rn.height(), rn.a, rn.b, rn.p1, rn.h1)
            };
            if rem == clen {
                acc1 = add_mod_p1(mul_mod_p1(acc1, cp1), ch1);
                break;
            }
            if ck == DAG_ROPE_RUN {
                let (g, p1) = run_geom_and_pow_p1(rem as u64);
                let rh1 = mul_mod_p1((l as u64) + 1, g);
                acc1 = add_mod_p1(mul_mod_p1(acc1, p1), rh1);
                break;
            }
            let (ll, lp1, lh1) = {
                let nl = &self.ropes[l as usize];
                (nl.len(), nl.p1, nl.h1)
            };
            if rem <= ll {
                if ch >= DAG_LJUMP_MIN_HEIGHT {
                    if let Some(jn) = self.peek_ljump(cur) {
                        let mut jumped = false;
                        for lv in (0..(jn.levels as usize)).rev() {
                            let t = jn.tgt[lv];
                            if rem <= self.ropes[t as usize].len() {
                                cur = t;
                                self.diag_dag_ljumps += 1;
                                jumped = true;
                                break;
                            }
                        }
                        if jumped {
                            continue;
                        }
                    }
                }
                cur = l;
            } else {
                acc1 = add_mod_p1(mul_mod_p1(acc1, lp1), lh1);
                rem -= ll;
                cur = r;
            }
        }
        acc1
    }

    // -------------------------------------------------------------------------
    // 2. Deterministic Zero-Collision `slice_eq` & Structural `cmp_stacks`
    // -------------------------------------------------------------------------

    #[inline(always)]
    fn eq_key(u: u32, ou: u128, v: u32, ov: u128) -> (u32, u128, u32, u128) {
        if (u, ou) <= (v, ov) {
            (u, ou, v, ov)
        } else {
            (v, ov, u, ou)
        }
    }

    #[inline(always)]
    fn eq_bucket(&self, u: u32, ou: u128, v: u32, ov: u128, len: u128) -> usize {
        let mut h = (u as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)
            ^ (v as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9)
            ^ (ou as u64).rotate_left(13)
            ^ ((ou >> 64) as u64).rotate_left(7)
            ^ (ov as u64).rotate_left(29)
            ^ ((ov >> 64) as u64).rotate_left(19)
            ^ (len as u64).wrapping_mul(0x94d0_49bb_1331_11eb);
        h ^= h >> 31;
        h = h.wrapping_mul(0x94d0_49bb_1331_11eb);
        (((h ^ (h >> 29)) as usize) & !3usize) & self.eq_memo_mask
    }

    #[inline(always)]
    fn eq_memo_has(&self, u: u32, ou: u128, v: u32, ov: u128, len: u128) -> bool {
        if self.eq_memo.is_empty() {
            return false;
        }
        let (x, ox, y, oy) = Self::eq_key(u, ou, v, ov);
        let base = self.eq_bucket(x, ox, y, oy, len);
        let ep = self.rt_epoch;
        for way in 0..4 {
            let sl = self.eq_memo[base + way];
            if sl.epoch == ep && sl.u == x && sl.v == y && sl.ou == ox && sl.ov == oy && sl.len == len
            {
                return true;
            }
        }
        false
    }

    #[inline(always)]
    fn eq_memo_put(&mut self, u: u32, ou: u128, v: u32, ov: u128, len: u128) {
        if self.eq_memo.is_empty() || (u == v && ou == ov) {
            return;
        }
        let (x, ox, y, oy) = Self::eq_key(u, ou, v, ov);
        let base = self.eq_bucket(x, ox, y, oy, len);
        let ep = self.rt_epoch;
        for way in 0..4 {
            let sl = self.eq_memo[base + way];
            if sl.epoch != ep
                || (sl.u == x && sl.v == y && sl.ou == ox && sl.ov == oy && sl.len == len)
            {
                self.eq_memo[base + way] = DagEqMemoSlot {
                    epoch: ep,
                    u: x,
                    v: y,
                    _pad: 0,
                    ou: ox,
                    ov: oy,
                    len,
                };
                return;
            }
        }
        let vic = ((x ^ y.rotate_left(5) ^ (ox as u32)) & 3) as usize;
        self.eq_memo[base + vic] = DagEqMemoSlot {
            epoch: ep,
            u: x,
            v: y,
            _pad: 0,
            ou: ox,
            ov: oy,
            len,
        };
    }

    /// 100% deterministic zero-collision exact slice equality `u0[ou0..ou0+l0] == v0[ov0..ov0+l0]`.
    pub fn slice_eq(
        &mut self,
        u0: u32,
        ou0: u128,
        v0: u32,
        ov0: u128,
        l0: u128,
    ) -> Result<bool, CutErr> {
        if l0 == 0 || (u0 == v0 && ou0 == ov0) {
            return Ok(true);
        }
        self.eq_stk.clear();
        if self.eq_stk.capacity() < 16 {
            return Err(CutErr::Overflow);
        }
        self.eq_stk.push(EqFrame::Check {
            u: u0,
            ou: ou0,
            v: v0,
            ov: ov0,
            len: l0,
        });
        let mut steps = 0u32;
        while let Some(fr) = self.eq_stk.pop() {
            match fr {
                EqFrame::MarkEq { u, ou, v, ov, len } => {
                    if ou == 0
                        && ov == 0
                        && len == self.ropes[u as usize].len()
                        && len == self.ropes[v as usize].len()
                    {
                        self.union_canon(u, v);
                    } else {
                        self.eq_memo_put(u, ou, v, ov, len);
                    }
                }
                EqFrame::Check {
                    mut u,
                    mut ou,
                    mut v,
                    mut ov,
                    len,
                } => {
                    if len == 0 {
                        continue;
                    }
                    loop {
                        let nu = self.ropes[u as usize];
                        if nu.kind() != DAG_ROPE_CAT {
                            break;
                        }
                        let lul = self.ropes[nu.a as usize].len();
                        if ou + len <= lul {
                            u = nu.a;
                        } else if ou >= lul {
                            ou -= lul;
                            u = nu.b;
                        } else {
                            break;
                        }
                    }
                    loop {
                        let nv = self.ropes[v as usize];
                        if nv.kind() != DAG_ROPE_CAT {
                            break;
                        }
                        let lvl = self.ropes[nv.a as usize].len();
                        if ov + len <= lvl {
                            v = nv.a;
                        } else if ov >= lvl {
                            ov -= lvl;
                            v = nv.b;
                        } else {
                            break;
                        }
                    }
                    if u == v && ou == ov {
                        continue;
                    }
                    let mut nu = self.ropes[u as usize];
                    let mut nv = self.ropes[v as usize];
                    let full_u = ou == 0 && len == nu.len();
                    let full_v = ov == 0 && len == nv.len();
                    if full_u {
                        let cu = self.find_canon(u);
                        if cu != u {
                            u = cu;
                            nu = self.ropes[u as usize];
                        }
                    }
                    if full_v {
                        let cv = self.find_canon(v);
                        if cv != v {
                            v = cv;
                            nv = self.ropes[v as usize];
                        }
                    }
                    if u == v && ou == ov {
                        continue;
                    }
                    let ku = nu.kind();
                    let kv = nv.kind();
                    if ku == DAG_ROPE_RUN && kv == DAG_ROPE_RUN {
                        if nu.a != nv.a {
                            self.eq_stk.clear();
                            return Ok(false);
                        }
                        continue;
                    }
                    // Strict RLE-normal invariant: a straddling CAT slice always has >= 2 distinct symbols,
                    // while a RUN has only 1 symbol -> guaranteed unequal!
                    if ku == DAG_ROPE_RUN || kv == DAG_ROPE_RUN {
                        self.eq_stk.clear();
                        return Ok(false);
                    }
                    if full_u && full_v && nu.h1 != nv.h1 {
                        self.eq_stk.clear();
                        return Ok(false);
                    }
                    if self.eq_memo_has(u, ou, v, ov, len) {
                        continue;
                    }
                    steps += 1;
                    if steps > 131_072 {
                        self.eq_stk.clear();
                        return Err(CutErr::Budget);
                    }
                    if self.eq_stk.len() + 3 > self.eq_stk.capacity() {
                        self.diag_stk_ovf += 1;
                        self.eq_stk.clear();
                        return Err(CutErr::Overflow);
                    }
                    let ul = nu.a;
                    let ur = nu.b;
                    let vl = nv.a;
                    let vr = nv.b;
                    let lu = self.ropes[ul as usize].len() - ou;
                    let lv = self.ropes[vl as usize].len() - ov;
                    self.eq_stk.push(EqFrame::MarkEq { u, ou, v, ov, len });
                    if lu == lv {
                        self.eq_stk.push(EqFrame::Check {
                            u: ur,
                            ou: 0,
                            v: vr,
                            ov: 0,
                            len: len - lu,
                        });
                        self.eq_stk.push(EqFrame::Check {
                            u: ul,
                            ou,
                            v: vl,
                            ov,
                            len: lu,
                        });
                    } else if lu < lv {
                        self.eq_stk.push(EqFrame::Check {
                            u: ur,
                            ou: 0,
                            v,
                            ov: ov + lu,
                            len: len - lu,
                        });
                        self.eq_stk.push(EqFrame::Check {
                            u: ul,
                            ou,
                            v: vl,
                            ov,
                            len: lu,
                        });
                    } else {
                        self.eq_stk.push(EqFrame::Check {
                            u,
                            ou: ou + lv,
                            v: vr,
                            ov: 0,
                            len: len - lv,
                        });
                        self.eq_stk.push(EqFrame::Check {
                            u: ul,
                            ou,
                            v: vl,
                            ov,
                            len: lv,
                        });
                    }
                }
            }
        }
        Ok(true)
    }

    #[inline(always)]
    pub fn rope_eq(&mut self, u: u32, v: u32) -> Result<bool, CutErr> {
        let cu = self.find_canon(u);
        let cv = self.find_canon(v);
        if cu == cv {
            return Ok(true);
        }
        let nu = self.ropes[cu as usize];
        let nv = self.ropes[cv as usize];
        if nu.len() != nv.len()
            || nu.h1 != nv.h1
            || nu.first_sym != nv.first_sym
            || nu.first_cnt != nv.first_cnt
        {
            return Ok(false);
        }
        self.slice_eq(cu, 0, cv, 0, nu.len())
    }

    #[allow(clippy::too_many_arguments)]
    fn cmp_slices_rec(
        &mut self,
        mut u: u32,
        mut ou: u128,
        mut v: u32,
        mut ov: u128,
        len: u128,
        depth: usize,
        steps: &mut u32,
    ) -> Result<Ordering, CutErr> {
        if len == 0 || (u == v && ou == ov) {
            return Ok(Ordering::Equal);
        }
        loop {
            let nu = self.ropes[u as usize];
            if nu.kind() != DAG_ROPE_CAT {
                break;
            }
            let lul = self.ropes[nu.a as usize].len();
            if ou + len <= lul {
                u = nu.a;
            } else if ou >= lul {
                ou -= lul;
                u = nu.b;
            } else {
                break;
            }
        }
        loop {
            let nv = self.ropes[v as usize];
            if nv.kind() != DAG_ROPE_CAT {
                break;
            }
            let lvl = self.ropes[nv.a as usize].len();
            if ov + len <= lvl {
                v = nv.a;
            } else if ov >= lvl {
                ov -= lvl;
                v = nv.b;
            } else {
                break;
            }
        }
        if u == v && ou == ov {
            return Ok(Ordering::Equal);
        }
        let nu = self.ropes[u as usize];
        let nv = self.ropes[v as usize];
        if ou == 0 && ov == 0 && nu.first_sym != nv.first_sym {
            return Ok(nv.first_sym.cmp(&nu.first_sym));
        }
        let ku = nu.kind();
        let kv = nv.kind();
        if ku == DAG_ROPE_RUN && kv == DAG_ROPE_RUN {
            return Ok(nv.a.cmp(&nu.a));
        }
        let has_cat = ku == DAG_ROPE_CAT || kv == DAG_ROPE_CAT;
        if has_cat && self.eq_memo_has(u, ou, v, ov, len) {
            return Ok(Ordering::Equal);
        }
        *steps += 1;
        if *steps > 131_072 || depth > 512 {
            return Err(CutErr::Budget);
        }
        if ku == DAG_ROPE_CAT && kv == DAG_ROPE_CAT {
            let ul = nu.a;
            let vl = nv.a;
            let lu = self.ropes[ul as usize].len() - ou;
            let lv = self.ropes[vl as usize].len() - ov;
            let ord = if lu == lv {
                let o1 = self.cmp_slices_rec(ul, ou, vl, ov, lu, depth + 1, steps)?;
                if o1 != Ordering::Equal {
                    o1
                } else {
                    self.cmp_slices_rec(nu.b, 0, nv.b, 0, len - lu, depth + 1, steps)?
                }
            } else if lu < lv {
                let o1 = self.cmp_slices_rec(ul, ou, vl, ov, lu, depth + 1, steps)?;
                if o1 != Ordering::Equal {
                    o1
                } else {
                    self.cmp_slices_rec(nu.b, 0, v, ov + lu, len - lu, depth + 1, steps)?
                }
            } else {
                let o1 = self.cmp_slices_rec(ul, ou, vl, ov, lv, depth + 1, steps)?;
                if o1 != Ordering::Equal {
                    o1
                } else {
                    self.cmp_slices_rec(u, ou + lv, nv.b, 0, len - lv, depth + 1, steps)?
                }
            };
            if ord == Ordering::Equal {
                if ou == 0 && ov == 0 && len == nu.len() && len == nv.len() {
                    self.union_canon(u, v);
                } else {
                    self.eq_memo_put(u, ou, v, ov, len);
                }
            }
            return Ok(ord);
        }
        if ku == DAG_ROPE_CAT {
            let ul = nu.a;
            let lu = self.ropes[ul as usize].len() - ou;
            let o1 = self.cmp_slices_rec(ul, ou, v, ov, lu, depth + 1, steps)?;
            if o1 != Ordering::Equal {
                return Ok(o1);
            }
            return self.cmp_slices_rec(nu.b, 0, v, ov + lu, len - lu, depth + 1, steps);
        }
        let vl = nv.a;
        let lv = self.ropes[vl as usize].len() - ov;
        let o1 = self.cmp_slices_rec(u, ou, vl, ov, lv, depth + 1, steps)?;
        if o1 != Ordering::Equal {
            return Ok(o1);
        }
        self.cmp_slices_rec(u, ou + lv, nv.b, 0, len - lv, depth + 1, steps)
    }

    /// Exact `ValidStack` comparator (`[1, 0] < [0] < [0, 0]`), 100% deterministic!
    pub fn cmp_stacks(&mut self, u: u32, v: u32) -> Result<Ordering, CutErr> {
        let u = self.find_canon(u);
        let v = self.find_canon(v);
        if u == v {
            return Ok(Ordering::Equal);
        }
        if u == DAG_RID_EMPTY {
            return Ok(Ordering::Less);
        }
        if v == DAG_RID_EMPTY {
            return Ok(Ordering::Greater);
        }
        let (u_fs, u_fc, lu, u_h, u_h1) = {
            let nu = &self.ropes[u as usize];
            (nu.first_sym, nu.first_cnt, nu.len(), nu.height(), nu.h1)
        };
        let (v_fs, v_fc, lv, v_h, v_h1) = {
            let nv = &self.ropes[v as usize];
            (nv.first_sym, nv.first_cnt, nv.len(), nv.height(), nv.h1)
        };
        if u_fs != v_fs {
            return Ok(v_fs.cmp(&u_fs));
        }
        if lu == lv && u_h1 == v_h1 && u_fc == v_fc {
            if self.slice_eq(u, 0, v, 0, lu)? {
                return Ok(Ordering::Equal);
            }
        }
        if u_fc != v_fc {
            if u_fc < v_fc {
                let l = u_fc as u128;
                if lu == l {
                    return Ok(Ordering::Less);
                }
                let su = if u_h >= RT_HYBRID_MIN_H {
                    self.find_run_nxt_sector0(u, u_h)
                } else {
                    self.char_at_fast(u, l)
                };
                return Ok(v_fs.cmp(&su));
            } else {
                let l = v_fc as u128;
                if lv == l {
                    return Ok(Ordering::Greater);
                }
                let sv = if v_h >= RT_HYBRID_MIN_H {
                    self.find_run_nxt_sector0(v, v_h)
                } else {
                    self.char_at_fast(v, l)
                };
                return Ok(sv.cmp(&u_fs));
            }
        }
        let min_l = lu.min(lv);
        let mut steps = 0u32;
        let o = self.cmp_slices_rec(u, 0, v, 0, min_l, 0, &mut steps)?;
        if o != Ordering::Equal {
            Ok(o)
        } else {
            Ok(lu.cmp(&lv))
        }
    }

    #[inline(always)]
    pub fn stack_cmp_one(&self, rid: u32) -> Ordering {
        if rid == DAG_RID_ZERO {
            return Ordering::Equal;
        }
        let rn = &self.ropes[rid as usize];
        if rn.first_sym > 0 {
            Ordering::Less
        } else if rn.len() == 1 {
            Ordering::Equal
        } else {
            Ordering::Greater
        }
    }

    // -------------------------------------------------------------------------
    // 3. Direct `ZeroEval` Cache & Direct-Indexed `RangeTable` (`rt_heads`/`rt_recs`)
    // -------------------------------------------------------------------------

    #[inline(always)]
    fn wid_slot(wid: i32) -> usize {
        ((wid.unsigned_abs() as usize) << 1) | usize::from(wid < 0)
    }

    #[inline(always)]
    fn zero_memo_bucket(&self, w: i32) -> usize {
        let mut x = ((w as u32) as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        x ^= x >> 31;
        x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
        (((x ^ (x >> 29)) as usize) & !3usize) & self.zero_eval_mask
    }

    #[inline(always)]
    pub fn zero_memo_get(&self, w: i32) -> Option<u32> {
        if self.zero_eval_memo.is_empty() {
            return None;
        }
        let base = self.zero_memo_bucket(w);
        let ep = self.rt_epoch;
        for way in 0..4 {
            let sl = self.zero_eval_memo[base + way];
            if sl.epoch == ep && sl.w == w {
                return Some(sl.out_rid);
            }
        }
        None
    }

    #[inline(always)]
    pub fn zero_memo_put(&mut self, w: i32, out_rid: u32) {
        if self.zero_eval_memo.is_empty() || w == RW_ID || w == RW_UNKNOWN || out_rid == DAG_RID_EMPTY
        {
            return;
        }
        let base = self.zero_memo_bucket(w);
        let ep = self.rt_epoch;
        for way in 0..4 {
            let sl = self.zero_eval_memo[base + way];
            if sl.epoch != ep || sl.w == w {
                self.zero_eval_memo[base + way] = ZeroEvalSlot {
                    epoch: ep,
                    w,
                    out_rid,
                    _pad: 0,
                };
                return;
            }
        }
        let vic = ((w as u32) & 3) as usize;
        self.zero_eval_memo[base + vic] = ZeroEvalSlot {
            epoch: ep,
            w,
            out_rid,
            _pad: 0,
        };
    }

    #[inline(always)]
    fn rt_rec_sym_mask(p: u32, p_first: u32, lo: u32, hi: u32) -> u32 {
        if p == DAG_RID_EMPTY {
            if lo > hi {
                return 0;
            }
            let lc = lo.min(31);
            let hc = hi.min(31);
            ((!0u32) >> (31 - (hc - lc))) << lc
        } else {
            1u32 << p_first.min(31)
        }
    }

    /// `v0.8.9` (`62F`) 1-load `#[inline(always)]` `RtHead` pre-filter for `x == DAG_RID_ZERO` (`[0]`).
    #[inline(always)]
    fn rt_head_probe_zero(&mut self, wid: i32) -> Option<RtHead> {
        let slot = Self::wid_slot(wid);
        if slot >= self.rt_heads.len() {
            return None;
        }
        let hd = self.rt_heads[slot];
        if hd.epoch() != self.rt_table_epoch {
            return None;
        }
        if (hd.word & (1u64 << 32)) == 0 {
            self.diag_rt_fast_rejects += 1;
            return None;
        }
        Some(hd)
    }

    /// Zero-`ropes`-load chain scan for `x == DAG_RID_ZERO` (`[0]`).
    #[inline]
    fn rt_lookup_zero_chain(&mut self, hd: RtHead) -> Result<Option<u32>, CutErr> {
        let mut idx = hd.head();
        while idx != RT_HEAD_EMPTY20 {
            let (rec_p, rec_q, rec_lo, rec_hi, rec_next) = {
                let rec = &self.rt_recs[idx as usize];
                (rec.p, rec.q, rec.lo, rec.hi, rec.next)
            };
            if rec_p == DAG_RID_EMPTY {
                if rec_lo == 0 {
                    let out = if rec_q == DAG_RID_EMPTY {
                        DAG_RID_ZERO
                    } else {
                        self.concat(rec_q, DAG_RID_ZERO)?
                    };
                    return Ok(Some(out));
                }
            } else if rec_p == DAG_RID_ZERO {
                if rec_hi == DAG_SYM_INF {
                    return Ok(Some(rec_q));
                }
            } else {
                self.diag_rt_fast_rejects += 1;
            }
            idx = rec_next;
        }
        Ok(None)
    }

    /// Dedicated zero-`ropes`-load lookup for `x == DAG_RID_ZERO` (`[0]`)!
    #[inline(always)]
    fn rt_lookup_zero(&mut self, wid: i32) -> Result<Option<u32>, CutErr> {
        match self.rt_head_probe_zero(wid) {
            Some(hd) => self.rt_lookup_zero_chain(hd),
            None => Ok(None),
        }
    }

    /// Out-of-line Sprint 60F Sector-0-first `ljump`-guarded hybrid `RangeTable_DAG` lookup
    /// invoked ONLY for genuinely deep ropes (`x_h >= RT_HYBRID_MIN_H`), keeping shallow `rt_lookup`
    /// and `eval_at` compact and 100% free of `ljump`/`last_run_x` register pressure or stores!
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn rt_lookup_deep_60f(
        &mut self,
        hd: RtHead,
        x: u32,
        xf: u32,
        xlen: u128,
        xfc: u64,
        x_kind: u8,
        x_h: u8,
        x_a: u32,
    ) -> Result<Option<(u32, RtRecVal)>, CutErr> {
        let mut has_run_nxt = false;
        let mut run_nxt = DAG_SYM_INF;
        let mut idx = hd.head();
        while idx != RT_HEAD_EMPTY20 {
            let (rec_p, rec_q, rec_lo, rec_hi, rec_next, rec_p_first, rec_p_len32, rec_p_fc_kind) = {
                let rec = &self.rt_recs[idx as usize];
                (
                    rec.p,
                    rec.q,
                    rec.lo,
                    rec.hi,
                    rec.next,
                    rec.p_first,
                    rec.p_len32,
                    rec.p_fc_kind,
                )
            };
            if rec_p == DAG_RID_EMPTY {
                if xf >= rec_lo && xf <= rec_hi {
                    let out = if rec_q == DAG_RID_EMPTY {
                        x
                    } else {
                        self.concat(rec_q, x)?
                    };
                    return Ok(Some((
                        out,
                        RtRecVal {
                            p: rec_p,
                            q: rec_q,
                            lo: rec_lo,
                            hi: rec_hi,
                        },
                    )));
                }
            } else if rec_p_first == xf {
                if rec_p_len32 != u32::MAX && xlen < (rec_p_len32 as u128) {
                    self.diag_rt_fast_rejects += 1;
                    idx = rec_next;
                    continue;
                }
                let p_is_run = (rec_p_fc_kind & 0x8000_0000) != 0;
                let p_fc31 = rec_p_fc_kind & 0x7FFF_FFFF;
                if !p_is_run && x_kind == DAG_ROPE_RUN {
                    self.diag_rt_fast_rejects += 1;
                    idx = rec_next;
                    continue;
                }
                if p_fc31 != 0x7FFF_FFFF {
                    if p_is_run {
                        if xfc < (p_fc31 as u64) {
                            self.diag_rt_fast_rejects += 1;
                            idx = rec_next;
                            continue;
                        }
                    } else if xfc != (p_fc31 as u64) {
                        self.diag_rt_fast_rejects += 1;
                        idx = rec_next;
                        continue;
                    }
                }
                if p_is_run {
                    let plen = if rec_p_len32 != u32::MAX {
                        rec_p_len32 as u128
                    } else {
                        self.ropes[rec_p as usize].len()
                    };
                    let p_fc = if p_fc31 != 0x7FFF_FFFF {
                        p_fc31 as u64
                    } else {
                        plen as u64
                    };
                    if xlen >= plen && xfc >= p_fc {
                        if xlen == plen {
                            if rec_hi == DAG_SYM_INF {
                                return Ok(Some((
                                    rec_q,
                                    RtRecVal {
                                        p: rec_p,
                                        q: rec_q,
                                        lo: rec_lo,
                                        hi: rec_hi,
                                    },
                                )));
                            }
                        } else if xfc > p_fc {
                            if xf >= rec_lo && xf <= rec_hi {
                                let out = if rec_q == DAG_RID_EMPTY && plen <= (i64::MAX as u128) {
                                    self.shift_first_cnt(x, -(plen as i64))?
                                } else {
                                    self.replace_prefix(x, plen, rec_q)?
                                };
                                return Ok(Some((
                                    out,
                                    RtRecVal {
                                        p: rec_p,
                                        q: rec_q,
                                        lo: rec_lo,
                                        hi: rec_hi,
                                    },
                                )));
                            }
                        } else if x_kind == DAG_ROPE_CAT && x_a == rec_p {
                            let xs = self.ropes[x as usize].b;
                            let ok = (rec_lo == 0 && rec_hi == DAG_SYM_INF) || {
                                let nxt = self.ropes[xs as usize].first_sym;
                                nxt >= rec_lo && nxt <= rec_hi
                            };
                            if ok {
                                let out = if rec_q == DAG_RID_EMPTY {
                                    xs
                                } else {
                                    self.concat(rec_q, xs)?
                                };
                                return Ok(Some((
                                    out,
                                    RtRecVal {
                                        p: rec_p,
                                        q: rec_q,
                                        lo: rec_lo,
                                        hi: rec_hi,
                                    },
                                )));
                            }
                        } else if rec_lo == 0 && rec_hi == DAG_SYM_INF {
                            let out = self.replace_left_run(x, rec_q)?;
                            return Ok(Some((
                                out,
                                RtRecVal {
                                    p: rec_p,
                                    q: rec_q,
                                    lo: rec_lo,
                                    hi: rec_hi,
                                },
                            )));
                        } else {
                            if !has_run_nxt {
                                if self.last_run_x == x {
                                    run_nxt = self.last_run_nxt;
                                } else {
                                    run_nxt = self.find_run_nxt_sector0(x, x_h);
                                    self.last_run_x = x;
                                    self.last_run_nxt = run_nxt;
                                }
                                has_run_nxt = true;
                            }
                            if run_nxt >= rec_lo && run_nxt <= rec_hi {
                                let out = self.replace_left_run(x, rec_q)?;
                                return Ok(Some((
                                    out,
                                    RtRecVal {
                                        p: rec_p,
                                        q: rec_q,
                                        lo: rec_lo,
                                        hi: rec_hi,
                                    },
                                )));
                            }
                        }
                    }
                } else {
                    let plen = if rec_p_len32 != u32::MAX {
                        rec_p_len32 as u128
                    } else {
                        self.ropes[rec_p as usize].len()
                    };
                    let fc_ok =
                        p_fc31 != 0x7FFF_FFFF || xfc == self.ropes[rec_p as usize].first_cnt;
                    if fc_ok && xlen >= plen {
                        if xlen == plen {
                            if rec_hi == DAG_SYM_INF {
                                let cp = self.find_canon(rec_p);
                                if x == cp
                                    || (self.ropes[x as usize].h1 == self.ropes[rec_p as usize].h1
                                        && self.slice_eq(x, 0, cp, 0, plen)?)
                                {
                                    return Ok(Some((
                                        rec_q,
                                        RtRecVal {
                                            p: rec_p,
                                            q: rec_q,
                                            lo: rec_lo,
                                            hi: rec_hi,
                                        },
                                    )));
                                }
                            }
                        } else if let Some(out) = self.match_cat_deep(
                            x, x_h, xlen, rec_p, rec_q, rec_lo, rec_hi, plen,
                        )? {
                            return Ok(Some((
                                out,
                                RtRecVal {
                                    p: rec_p,
                                    q: rec_q,
                                    lo: rec_lo,
                                    hi: rec_hi,
                                },
                            )));
                        }
                    }
                }
            }
            idx = rec_next;
        }
        Ok(None)
    }

    /// `v0.8.9` (`62F`) 1-load `#[inline(always)]` `RtHead` pre-filter for `xf_hint`!
    #[inline(always)]
    fn rt_head_probe(&mut self, wid: i32, xf_hint: u32) -> Option<RtHead> {
        let slot = Self::wid_slot(wid);
        if slot >= self.rt_heads.len() {
            return None;
        }
        let hd = self.rt_heads[slot];
        if hd.epoch() != self.rt_table_epoch {
            return None;
        }
        if (hd.sym_mask() & (1u32 << xf_hint.min(31))) == 0 {
            self.diag_rt_fast_rejects += 1;
            return None;
        }
        Some(hd)
    }

    /// Ultra-fast `v0.8.9` (`60F` + `62F` split-head hybrid) `RangeTable_DAG` lookup:
    /// 1. 1-cycle single-register `RtHead::sym_mask()` bit-test inline in `eval_at` BEFORE any call,
    /// 2. Out-of-line chain scan keeping `eval_at` ultra-compact in L1 I-cache with zero register spills,
    /// 3. Zero-overhead unconstrained `(rec_lo == 0 && rec_hi == DAG_SYM_INF)` fast bypass!
    #[inline(always)]
    fn rt_lookup(
        &mut self,
        wid: i32,
        x: u32,
        xf_hint: u32,
    ) -> Result<Option<(u32, RtRecVal)>, CutErr> {
        debug_assert_ne!(x, DAG_RID_ZERO);
        match self.rt_head_probe(wid, xf_hint) {
            Some(hd) => self.rt_lookup_chain(hd, x, xf_hint),
            None => Ok(None),
        }
    }

    #[inline]
    fn rt_lookup_chain(
        &mut self,
        hd: RtHead,
        x: u32,
        xf_hint: u32,
    ) -> Result<Option<(u32, RtRecVal)>, CutErr> {
        let x = if self.has_canon_unions {
            self.find_canon(x)
        } else {
            x
        };
        let xf = xf_hint;
        // `ropes[x]` bytes 0..32 were just touched by `eval_at` -> guaranteed L1D-hot!
        let (xlen, x_kind, x_h, xfc, x_a) = {
            let rn_x = &self.ropes[x as usize];
            (rn_x.len(), rn_x.kind(), rn_x.height(), rn_x.first_cnt, rn_x.a)
        };
        if x_h >= RT_HYBRID_MIN_H {
            return self.rt_lookup_deep_60f(hd, x, xf, xlen, xfc, x_kind, x_h, x_a);
        }

        let mut idx = hd.head();
        while idx != RT_HEAD_EMPTY20 {
            let (rec_p, rec_q, rec_lo, rec_hi, rec_next, rec_p_first, rec_p_len32, rec_p_fc_kind) = {
                let rec = &self.rt_recs[idx as usize];
                (
                    rec.p,
                    rec.q,
                    rec.lo,
                    rec.hi,
                    rec.next,
                    rec.p_first,
                    rec.p_len32,
                    rec.p_fc_kind,
                )
            };
            if rec_p == DAG_RID_EMPTY {
                if xf >= rec_lo && xf <= rec_hi {
                    let out = if rec_q == DAG_RID_EMPTY {
                        x
                    } else {
                        self.concat(rec_q, x)?
                    };
                    return Ok(Some((
                        out,
                        RtRecVal {
                            p: rec_p,
                            q: rec_q,
                            lo: rec_lo,
                            hi: rec_hi,
                        },
                    )));
                }
            } else if rec_p_first == xf {
                // Sprint 52F Zero-Load Inline Fast-Reject using 8B packed metadata in 32B `RtRecSlot`!
                if rec_p_len32 != u32::MAX && xlen < (rec_p_len32 as u128) {
                    self.diag_rt_fast_rejects += 1;
                    idx = rec_next;
                    continue;
                }
                let p_is_run = (rec_p_fc_kind & 0x8000_0000) != 0;
                let p_fc31 = rec_p_fc_kind & 0x7FFF_FFFF;
                if !p_is_run && x_kind == DAG_ROPE_RUN {
                    // RLE-normal invariant: a CAT prefix has >= 2 distinct symbols, a RUN has 1!
                    self.diag_rt_fast_rejects += 1;
                    idx = rec_next;
                    continue;
                }
                if p_fc31 != 0x7FFF_FFFF {
                    if p_is_run {
                        if xfc < (p_fc31 as u64) {
                            self.diag_rt_fast_rejects += 1;
                            idx = rec_next;
                            continue;
                        }
                    } else if xfc != (p_fc31 as u64) {
                        self.diag_rt_fast_rejects += 1;
                        idx = rec_next;
                        continue;
                    }
                }
                if p_is_run {
                    let plen = if rec_p_len32 != u32::MAX {
                        rec_p_len32 as u128
                    } else {
                        self.ropes[rec_p as usize].len()
                    };
                    let p_fc = if p_fc31 != 0x7FFF_FFFF {
                        p_fc31 as u64
                    } else {
                        plen as u64
                    };
                    if xlen >= plen && xfc >= p_fc {
                        if xlen == plen {
                            if rec_hi == DAG_SYM_INF {
                                return Ok(Some((
                                    rec_q,
                                    RtRecVal {
                                        p: rec_p,
                                        q: rec_q,
                                        lo: rec_lo,
                                        hi: rec_hi,
                                    },
                                )));
                            }
                        } else if xfc > p_fc {
                            if xf >= rec_lo && xf <= rec_hi {
                                let out = if rec_q == DAG_RID_EMPTY && plen <= (i64::MAX as u128) {
                                    self.shift_first_cnt(x, -(plen as i64))?
                                } else {
                                    self.replace_prefix(x, plen, rec_q)?
                                };
                                return Ok(Some((
                                    out,
                                    RtRecVal {
                                        p: rec_p,
                                        q: rec_q,
                                        lo: rec_lo,
                                        hi: rec_hi,
                                    },
                                )));
                            }
                        } else if x_kind == DAG_ROPE_CAT && x_a == rec_p {
                            let xs = self.ropes[x as usize].b;
                            let ok = (rec_lo == 0 && rec_hi == DAG_SYM_INF) || {
                                let nxt = self.ropes[xs as usize].first_sym;
                                nxt >= rec_lo && nxt <= rec_hi
                            };
                            if ok {
                                let out = if rec_q == DAG_RID_EMPTY {
                                    xs
                                } else {
                                    self.concat(rec_q, xs)?
                                };
                                return Ok(Some((
                                    out,
                                    RtRecVal {
                                        p: rec_p,
                                        q: rec_q,
                                        lo: rec_lo,
                                        hi: rec_hi,
                                    },
                                )));
                            }
                        } else {
                            // Razor-sharp shallow single-pass left-spine walk + unconstrained bypass!
                            let mut cur = x;
                            let mut slen = 0usize;
                            loop {
                                let (ck, la, rb) = {
                                    let rn_c = &self.ropes[cur as usize];
                                    (rn_c.kind(), rn_c.a, rn_c.b)
                                };
                                if ck != DAG_ROPE_CAT {
                                    break;
                                }
                                if slen >= self.spine_buf.len() {
                                    return Err(CutErr::Overflow);
                                }
                                self.spine_buf[slen] = rb;
                                slen += 1;
                                cur = la;
                            }
                            let ok = (rec_lo == 0 && rec_hi == DAG_SYM_INF) || {
                                let nxt = self.ropes[self.spine_buf[slen - 1] as usize].first_sym;
                                nxt >= rec_lo && nxt <= rec_hi
                            };
                            if ok {
                                let out =
                                    self.splice_head_and_spine(rec_q, DAG_RID_EMPTY, slen)?;
                                return Ok(Some((
                                    out,
                                    RtRecVal {
                                        p: rec_p,
                                        q: rec_q,
                                        lo: rec_lo,
                                        hi: rec_hi,
                                    },
                                )));
                            }
                        }
                    }
                } else {
                    let plen = if rec_p_len32 != u32::MAX {
                        rec_p_len32 as u128
                    } else {
                        self.ropes[rec_p as usize].len()
                    };
                    let fc_ok =
                        p_fc31 != 0x7FFF_FFFF || xfc == self.ropes[rec_p as usize].first_cnt;
                    if fc_ok && xlen >= plen {
                        if xlen == plen {
                            if rec_hi == DAG_SYM_INF {
                                let cp = self.find_canon(rec_p);
                                if x == cp
                                    || (self.ropes[x as usize].h1 == self.ropes[rec_p as usize].h1
                                        && self.slice_eq(x, 0, cp, 0, plen)?)
                                {
                                    return Ok(Some((
                                        rec_q,
                                        RtRecVal {
                                            p: rec_p,
                                            q: rec_q,
                                            lo: rec_lo,
                                            hi: rec_hi,
                                        },
                                    )));
                                }
                            }
                        } else {
                            let mut cur = x;
                            let mut slen = 0usize;
                            let mut cur_len = xlen;
                            while cur_len > plen {
                                let (ck, l, r) = {
                                    let rn_c = &self.ropes[cur as usize];
                                    (rn_c.kind(), rn_c.a, rn_c.b)
                                };
                                if ck != DAG_ROPE_CAT {
                                    break;
                                }
                                let ll = self.ropes[l as usize].len();
                                if ll < plen {
                                    break;
                                }
                                if slen >= self.spine_buf.len() {
                                    return Err(CutErr::Overflow);
                                }
                                self.spine_buf[slen] = r;
                                slen += 1;
                                cur = l;
                                cur_len = ll;
                            }
                            let rp_h1 = self.ropes[rec_p as usize].h1;
                            if cur_len == plen {
                                let ok = (rec_lo == 0 && rec_hi == DAG_SYM_INF) || {
                                    let nxt =
                                        self.ropes[self.spine_buf[slen - 1] as usize].first_sym;
                                    nxt >= rec_lo && nxt <= rec_hi
                                };
                                if ok {
                                    let c_cur = self.find_canon(cur);
                                    let c_p = self.find_canon(rec_p);
                                    let eq = c_cur == c_p
                                        || (self.ropes[c_cur as usize].h1 == rp_h1
                                            && self.slice_eq(c_cur, 0, c_p, 0, plen)?);
                                    if eq {
                                        let out = self.splice_head_and_spine(
                                            rec_q,
                                            DAG_RID_EMPTY,
                                            slen,
                                        )?;
                                        return Ok(Some((
                                            out,
                                            RtRecVal {
                                                p: rec_p,
                                                q: rec_q,
                                                lo: rec_lo,
                                                hi: rec_hi,
                                            },
                                        )));
                                    }
                                }
                            } else {
                                let nxt_ok = if rec_lo == 0 && rec_hi == DAG_SYM_INF {
                                    true
                                } else {
                                    let nxt = self.char_at_fast(cur, plen);
                                    nxt >= rec_lo && nxt <= rec_hi
                                };
                                if nxt_ok && self.prefix_hash_fast(cur, plen) == rp_h1 {
                                    let c_p = self.find_canon(rec_p);
                                    if self.slice_eq(cur, 0, c_p, 0, plen)? {
                                        let cur_rem = self.drop_prefix(cur, plen)?;
                                        let out =
                                            self.splice_head_and_spine(rec_q, cur_rem, slen)?;
                                        return Ok(Some((
                                            out,
                                            RtRecVal {
                                                p: rec_p,
                                                q: rec_q,
                                                lo: rec_lo,
                                                hi: rec_hi,
                                            },
                                        )));
                                    }
                                }
                            }
                        }
                    }
                }
            }
            idx = rec_next;
        }
        Ok(None)
    }

    /// Inserts `rec` into `wid`'s chain with Sprint 52F 8B zero-load pre-filter, sound coalescing,
    /// and `v0.9.0` (`63B/63C` + `64F`) exact `W_online` & merge conservation telemetry (`+0B` POD!).
    fn rt_insert(&mut self, wid: i32, mut rec: RtRecVal) -> Result<(), CutErr> {
        let slot = Self::wid_slot(wid);
        if slot >= self.rt_heads.len() {
            return Ok(());
        }
        if self.has_canon_unions {
            rec.p = self.find_canon(rec.p);
            rec.q = self.find_canon(rec.q);
        }
        let (p_first, p_len32, p_fc_kind) = if rec.p == DAG_RID_EMPTY {
            (DAG_SYM_INF, 0u32, 0u32)
        } else {
            let rp = &self.ropes[rec.p as usize];
            let plen = rp.len();
            let len32 = if plen < (u32::MAX as u128) {
                plen as u32
            } else {
                u32::MAX
            };
            let fc31 = if rp.first_cnt < 0x7FFF_FFFFu64 {
                rp.first_cnt as u32
            } else {
                0x7FFF_FFFFu32
            };
            let is_run_bit = if rp.kind() == DAG_ROPE_RUN {
                0x8000_0000u32
            } else {
                0u32
            };
            (rp.first_sym, len32, is_run_bit | fc31)
        };
        let rec_mask = Self::rt_rec_sym_mask(rec.p, p_first, rec.lo, rec.hi);
        let hd = self.rt_heads[slot];
        let mut tep = self.rt_table_epoch;
        let (mut old_head, mut old_mask) = if hd.epoch() == tep {
            (hd.head(), hd.sym_mask())
        } else {
            (RT_HEAD_EMPTY20, 0u32)
        };

        // 63B/63C + 64F Exact Online Miss & Width Conservation Telemetry (+0B POD!)
        // Lazy 1st-miss elision: >80% of gates see only 1 miss (`old_head == RT_HEAD_EMPTY20`),
        // so `rt_gate_misses[slot]` stores `(tep << 20) | (misses - 1)` ONLY on 2nd+ miss —
        // zero extra cache-line traffic on first insert while staying 100% exact!
        self.diag_rt_merge_misses += 1;
        if old_head == RT_HEAD_EMPTY20 {
            if self.diag_rt_max_w_online == 0 {
                self.diag_rt_max_w_online = 1;
            }
        } else if slot < self.rt_gate_misses.len() {
            let tep32 = tep as u32;
            let raw_gm = self.rt_gate_misses[slot];
            let extra = if (raw_gm >> 20) == tep32 {
                ((raw_gm & RT_HEAD_EMPTY20) + 1).min(RT_HEAD_EMPTY20)
            } else {
                1u32
            };
            self.rt_gate_misses[slot] = (tep32 << 20) | extra;
            let gcnt = (1 + extra).min(RT_HEAD_EMPTY20);
            if gcnt > self.diag_rt_max_w_online {
                self.diag_rt_max_w_online = gcnt;
            }
        }

        let mut chain_len = 0usize;
        let mut cur = old_head;
        while cur != RT_HEAD_EMPTY20 {
            let ex = &self.rt_recs[cur as usize];
            let ex_next = ex.next;
            chain_len += 1;
            if ex.p_first == p_first && ex.p_len32 == p_len32 && ex.p_fc_kind == p_fc_kind {
                let ex_lo = ex.lo;
                let ex_hi = ex.hi;
                let ex_p = ex.p;
                let ex_q = ex.q;
                let touch = (rec.lo as u64) <= (ex_hi as u64) + 1
                    && (ex_lo as u64) <= (rec.hi as u64) + 1;
                if touch && (ex_p == rec.p || self.rope_eq(ex_p, rec.p)?) {
                    if ex_lo <= rec.lo && rec.hi <= ex_hi {
                        self.diag_rt_subsumed += 1;
                        return Ok(()); // Already subsumed!
                    }
                    if ex_q == rec.q || self.rope_eq(ex_q, rec.q)? {
                        self.rt_recs[cur as usize].lo = ex_lo.min(rec.lo);
                        self.rt_recs[cur as usize].hi = ex_hi.max(rec.hi);
                        self.rt_heads[slot].or_sym_mask(rec_mask);
                        self.diag_rt_merges += 1;
                        return Ok(());
                    }
                }
            }
            cur = ex_next;
        }
        if chain_len >= DAG_MAX_CHAIN_LEN {
            self.diag_rt_chain_capped += 1;
            return Ok(()); // Bounded per-node width safety cap (100% sound cache skip!)
        }
        if self.rt_rec_len >= self.rt_recs.len() {
            // Independent O(1) RangeTable flush (keeps ALL DagRopes intact, zero PoolFull!)
            self.flush_rt_table_only();
            tep = self.rt_table_epoch;
            old_head = RT_HEAD_EMPTY20;
            old_mask = 0;
            chain_len = 0;
            if self.diag_rt_max_w_online == 0 {
                self.diag_rt_max_w_online = 1;
            }
        }
        let new_idx = self.rt_rec_len as u32;
        self.rt_recs[self.rt_rec_len] = RtRecSlot {
            p: rec.p,
            q: rec.q,
            lo: rec.lo,
            hi: rec.hi,
            next: old_head,
            p_first,
            p_len32,
            p_fc_kind,
        };
        self.rt_rec_len += 1;
        self.rt_heads[slot] = RtHead::pack(tep, new_idx, old_mask | rec_mask);
        if old_head == RT_HEAD_EMPTY20 {
            self.diag_rt_active_gates += 1;
            if self.diag_rt_active_gates > self.diag_rt_peak_active_gates {
                self.diag_rt_peak_active_gates = self.diag_rt_active_gates;
            }
        }
        self.diag_rt_inserts += 1;
        let new_w = (chain_len + 1) as u32;
        if new_w > self.diag_rt_max_w {
            self.diag_rt_max_w = new_w;
        }
        Ok(())
    }

    // -------------------------------------------------------------------------
    // 4. Exact Compressed Atomic Step, `pow1` Step, & `RangeRec` Composition
    // -------------------------------------------------------------------------

    fn atomic_step(&mut self, e: u32, inv: bool, x: u32) -> Result<(u32, RtRecVal), CutErr> {
        let (s0, fc0, len0) = {
            let rnx = &self.ropes[x as usize];
            (rnx.first_sym, rnx.first_cnt, rnx.len())
        };
        if s0 > e {
            return Ok((
                x,
                RtRecVal {
                    p: DAG_RID_EMPTY,
                    q: DAG_RID_EMPTY,
                    lo: e + 1,
                    hi: DAG_SYM_INF,
                },
            ));
        }
        if !inv {
            if s0 > 0 {
                let re = self.mk_run(e, 1)?;
                let out = self.concat(re, x)?;
                return Ok((
                    out,
                    RtRecVal {
                        p: DAG_RID_EMPTY,
                        q: re,
                        lo: 1,
                        hi: e,
                    },
                ));
            }
            // s0 == 0
            if fc0 > 1 {
                // s1 == 0 < e -> O(1)-pass shift_first_cnt(-1)!
                let tail1 = self.shift_first_cnt(x, -1)?;
                return Ok((
                    tail1,
                    RtRecVal {
                        p: DAG_RID_ZERO,
                        q: DAG_RID_EMPTY,
                        lo: 0,
                        hi: e - 1,
                    },
                ));
            }
            if len0 == 1 {
                // x == [0] -> s1 == INF > e!
                let (_, _, re0) = self.atom_ids(e)?;
                return Ok((
                    re0,
                    RtRecVal {
                        p: DAG_RID_ZERO,
                        q: re0,
                        lo: e + 1,
                        hi: DAG_SYM_INF,
                    },
                ));
            }
            // v0.8.6 single-pass left-spine walk (eliminates double descent `char_at_fast` + `drop_left_run`/`replace_prefix`!)
            let mut cur = x;
            let mut slen = 0usize;
            loop {
                let (ck, la, rb) = {
                    let rn_c = &self.ropes[cur as usize];
                    (rn_c.kind(), rn_c.a, rn_c.b)
                };
                if ck != DAG_ROPE_CAT {
                    break;
                }
                if slen >= self.spine_buf.len() {
                    return Err(CutErr::Overflow);
                }
                self.spine_buf[slen] = rb;
                slen += 1;
                cur = la;
            }
            let top_sib = self.spine_buf[slen - 1];
            let s1 = self.ropes[top_sib as usize].first_sym;
            if s1 < e {
                let tail1 = self.splice_head_and_spine(DAG_RID_EMPTY, DAG_RID_EMPTY, slen)?;
                return Ok((
                    tail1,
                    RtRecVal {
                        p: DAG_RID_ZERO,
                        q: DAG_RID_EMPTY,
                        lo: 0,
                        hi: e - 1,
                    },
                ));
            }
            let (_, r0e, re0) = self.atom_ids(e)?;
            if s1 == e {
                let cur_rem = if self.ropes[top_sib as usize].first_cnt > 1 {
                    self.shift_first_cnt(top_sib, -1)?
                } else {
                    self.drop_left_run(top_sib)?
                };
                let out = self.splice_head_and_spine(re0, cur_rem, slen - 1)?;
                return Ok((
                    out,
                    RtRecVal {
                        p: r0e,
                        q: re0,
                        lo: 0,
                        hi: DAG_SYM_INF,
                    },
                ));
            }
            let out = self.splice_head_and_spine(re0, DAG_RID_EMPTY, slen)?;
            Ok((
                out,
                RtRecVal {
                    p: DAG_RID_ZERO,
                    q: re0,
                    lo: e + 1,
                    hi: DAG_SYM_INF,
                },
            ))
        } else {
            if s0 < e {
                let out = self.concat(DAG_RID_ZERO, x)?;
                return Ok((
                    out,
                    RtRecVal {
                        p: DAG_RID_EMPTY,
                        q: DAG_RID_ZERO,
                        lo: 0,
                        hi: e - 1,
                    },
                ));
            }
            // s0 == e
            if fc0 > 1 {
                // s1 == e > 0 -> 1-pass shift_first_cnt(-1)!
                let re = self.mk_run(e, 1)?;
                let tail1 = self.shift_first_cnt(x, -1)?;
                return Ok((
                    tail1,
                    RtRecVal {
                        p: re,
                        q: DAG_RID_EMPTY,
                        lo: 1,
                        hi: e,
                    },
                ));
            }
            if len0 == 1 {
                let re = self.mk_run(e, 1)?;
                return Ok((
                    DAG_RID_EMPTY,
                    RtRecVal {
                        p: re,
                        q: DAG_RID_EMPTY,
                        lo: 1,
                        hi: e,
                    },
                ));
            }
            // v0.8.6 single-pass left-spine walk!
            let mut cur = x;
            let mut slen = 0usize;
            loop {
                let (ck, la, rb) = {
                    let rn_c = &self.ropes[cur as usize];
                    (rn_c.kind(), rn_c.a, rn_c.b)
                };
                if ck != DAG_ROPE_CAT {
                    break;
                }
                if slen >= self.spine_buf.len() {
                    return Err(CutErr::Overflow);
                }
                self.spine_buf[slen] = rb;
                slen += 1;
                cur = la;
            }
            let top_sib = self.spine_buf[slen - 1];
            let (s1, top_fc, top_len) = {
                let rt = &self.ropes[top_sib as usize];
                (rt.first_sym, rt.first_cnt, rt.len())
            };
            if s1 > 0 {
                let re = self.mk_run(e, 1)?;
                let tail1 = self.splice_head_and_spine(DAG_RID_EMPTY, DAG_RID_EMPTY, slen)?;
                return Ok((
                    tail1,
                    RtRecVal {
                        p: re,
                        q: DAG_RID_EMPTY,
                        lo: 1,
                        hi: e,
                    },
                ));
            }
            let (_, r0e, re0) = self.atom_ids(e)?;
            if top_fc > 1 {
                // s2 == 0 <= e!
                let cur_rem = self.shift_first_cnt(top_sib, -1)?;
                let out = self.splice_head_and_spine(r0e, cur_rem, slen - 1)?;
                return Ok((
                    out,
                    RtRecVal {
                        p: re0,
                        q: r0e,
                        lo: 0,
                        hi: e,
                    },
                ));
            }
            let s2 = if top_len == 1 {
                if slen >= 2 {
                    self.ropes[self.spine_buf[slen - 2] as usize].first_sym
                } else {
                    DAG_SYM_INF
                }
            } else {
                self.char_at_fast(top_sib, 1)
            };
            if s2 > e {
                let tail1 = self.splice_head_and_spine(DAG_RID_EMPTY, DAG_RID_EMPTY, slen)?;
                return Ok((
                    tail1,
                    RtRecVal {
                        p: re0,
                        q: DAG_RID_ZERO,
                        lo: e + 1,
                        hi: DAG_SYM_INF,
                    },
                ));
            }
            let cur_rem = if top_len == 1 {
                DAG_RID_EMPTY
            } else {
                self.drop_left_run(top_sib)?
            };
            let out = self.splice_head_and_spine(r0e, cur_rem, slen - 1)?;
            Ok((
                out,
                RtRecVal {
                    p: re0,
                    q: r0e,
                    lo: 0,
                    hi: e,
                },
            ))
        }
    }

    fn pow1_step(&mut self, k: i64, x: u32) -> Result<(u32, RtRecVal), CutErr> {
        let (s0, c0) = {
            let rnx = &self.ropes[x as usize];
            (rnx.first_sym, rnx.first_cnt)
        };
        if s0 > 1 {
            return Ok((
                x,
                RtRecVal {
                    p: DAG_RID_EMPTY,
                    q: DAG_RID_EMPTY,
                    lo: 2,
                    hi: DAG_SYM_INF,
                },
            ));
        }
        if k > 0 {
            let m = k as u64;
            if s0 == 1 {
                let q = self.mk_run(1, m)?;
                let out = self.shift_first_cnt(x, k)?;
                return Ok((
                    out,
                    RtRecVal {
                        p: DAG_RID_EMPTY,
                        q,
                        lo: 1,
                        hi: 1,
                    },
                ));
            }
            if c0 > m {
                let mp1 = m.checked_add(1).ok_or(CutErr::Overflow)?;
                let p = self.mk_run(0, mp1)?;
                let out = self.shift_first_cnt(x, -k)?;
                return Ok((
                    out,
                    RtRecVal {
                        p,
                        q: DAG_RID_ZERO,
                        lo: 0,
                        hi: DAG_SYM_INF,
                    },
                ));
            }
            let r = m - (c0 - 1);
            let s1 = self.char_at_fast(x, c0 as u128);
            let r1r = self.mk_run(1, r)?;
            let q = self.concat(r1r, DAG_RID_ZERO)?;
            if s1 > 1 {
                let p = self.mk_run(0, c0)?;
                let out = self.replace_prefix(x, c0 as u128, q)?;
                return Ok((
                    out,
                    RtRecVal {
                        p,
                        q,
                        lo: 2,
                        hi: DAG_SYM_INF,
                    },
                ));
            }
            let r0c = self.mk_run(0, c0)?;
            let r11 = self.mk_run(1, 1)?;
            let p = self.concat(r0c, r11)?;
            let out = self.replace_prefix(x, (c0 as u128) + 1, q)?;
            Ok((
                out,
                RtRecVal {
                    p,
                    q,
                    lo: 0,
                    hi: DAG_SYM_INF,
                },
            ))
        } else {
            let m = k.unsigned_abs();
            if s0 == 0 {
                let q = self.mk_run(0, m)?;
                let out = self.shift_first_cnt(x, m as i64)?;
                return Ok((
                    out,
                    RtRecVal {
                        p: DAG_RID_EMPTY,
                        q,
                        lo: 0,
                        hi: 0,
                    },
                ));
            }
            if c0 > m {
                let mp1 = m.checked_add(1).ok_or(CutErr::Overflow)?;
                let p = self.mk_run(1, mp1)?;
                let q = self.mk_run(1, 1)?;
                let out = self.shift_first_cnt(x, -(m as i64))?;
                return Ok((
                    out,
                    RtRecVal {
                        p,
                        q,
                        lo: 0,
                        hi: DAG_SYM_INF,
                    },
                ));
            }
            let r = m - (c0 - 1);
            let s2 = self.char_at_fast(x, (c0 as u128) + 1);
            let r1c = self.mk_run(1, c0)?;
            let p = self.concat(r1c, DAG_RID_ZERO)?;
            if s2 > 1 {
                let q = self.mk_run(0, r)?;
                let out = self.replace_prefix(x, (c0 as u128) + 1, q)?;
                return Ok((
                    out,
                    RtRecVal {
                        p,
                        q,
                        lo: 2,
                        hi: DAG_SYM_INF,
                    },
                ));
            }
            let r0r = self.mk_run(0, r)?;
            let r11 = self.mk_run(1, 1)?;
            let q = self.concat(r0r, r11)?;
            let out = self.replace_prefix(x, (c0 as u128) + 1, q)?;
            Ok((
                out,
                RtRecVal {
                    p,
                    q,
                    lo: 0,
                    hi: 1,
                },
            ))
        }
    }

    #[inline]
    fn compose_rec(&mut self, r1: RtRecVal, r2: RtRecVal) -> Result<RtRecVal, CutErr> {
        if r1.q == DAG_RID_EMPTY {
            if r2.p == DAG_RID_EMPTY {
                let lo = r1.lo.max(r2.lo);
                let hi = r1.hi.min(r2.hi);
                debug_assert!(lo <= hi);
                return Ok(RtRecVal {
                    p: r1.p,
                    q: r2.q,
                    lo,
                    hi,
                });
            }
            let p = if r1.p == DAG_RID_EMPTY {
                r2.p
            } else {
                self.concat(r1.p, r2.p)?
            };
            return Ok(RtRecVal {
                p,
                q: r2.q,
                lo: r2.lo,
                hi: r2.hi,
            });
        }
        if r2.p == DAG_RID_EMPTY {
            let q = if r2.q == DAG_RID_EMPTY {
                r1.q
            } else {
                self.concat(r2.q, r1.q)?
            };
            return Ok(RtRecVal {
                p: r1.p,
                q,
                lo: r1.lo,
                hi: r1.hi,
            });
        }
        let lq1 = self.ropes[r1.q as usize].len();
        let lp2 = self.ropes[r2.p as usize].len();
        if lq1 == lp2 {
            let lo = r1.lo.max(r2.lo);
            let hi = r1.hi.min(r2.hi);
            debug_assert!(lo <= hi);
            return Ok(RtRecVal {
                p: r1.p,
                q: r2.q,
                lo,
                hi,
            });
        }
        if lq1 > lp2 {
            let q = self.replace_prefix(r1.q, lp2, r2.q)?;
            return Ok(RtRecVal {
                p: r1.p,
                q,
                lo: r1.lo,
                hi: r1.hi,
            });
        }
        let p = self.replace_prefix(r2.p, lq1, r1.p)?;
        Ok(RtRecVal {
            p,
            q: r2.q,
            lo: r2.lo,
            hi: r2.hi,
        })
    }

    // -------------------------------------------------------------------------
    // 5. Stackless Compressed `RangeTable_DAG` Evaluator (`eval_at`)
    // -------------------------------------------------------------------------

    pub fn eval_at(
        &mut self,
        dag: &RankWordDAG,
        wid: i32,
        in_rid: u32,
        work_budget: u64,
    ) -> Result<(u32, u64), CutErr> {
        if wid == RW_ID {
            return Ok((in_rid, 0));
        }
        if wid == RW_UNKNOWN || !self.is_allocated() {
            return Err(CutErr::Overflow);
        }
        // v0.8.7 Direct `zero_eval_memo` O(1) hit BEFORE loading `dag.node_info(wid)`!
        if in_rid == DAG_RID_ZERO {
            if let Some(hit) = self.zero_memo_get(wid) {
                self.diag_zero_memo_hits += 1;
                return Ok((hit, 1));
            }
        }
        // Single-load `RwNode` check at entry (zero eval_stk / RangeTable overhead on leaves!)
        let inv0 = wid < 0;
        let (kind0, mx0, af0) = dag.node_info(wid);
        let (u0_dir, v0_dir) = match kind0 {
            RwKind::Id => return Ok((in_rid, 0)),
            RwKind::Atom(e) => {
                let (out, _) = self.atomic_step(e, inv0, in_rid)?;
                return Ok((out, 1));
            }
            RwKind::Pow1(exp) => {
                let k_signed = i64::try_from(exp).map_err(|_| CutErr::Overflow)?;
                let k = if inv0 { -k_signed } else { k_signed };
                let (out, _) = self.pow1_step(k, in_rid)?;
                return Ok((out, 1));
            }
            RwKind::Cat(u, v) => {
                if inv0 {
                    (-v, -u)
                } else {
                    (u, v)
                }
            }
        };
        if in_rid == DAG_RID_ZERO {
            let z_at1_bit = if inv0 { RW_FLAG_Z_NEG_AT1 } else { RW_FLAG_Z_POS_AT1 };
            if (af0 & z_at1_bit) != 0 {
                let (d0, p0) = dag.z_aff_i64_raw(wid);
                if p0 != AFF_OVF_I64 && 1i128 + (p0 as i128) >= 1 {
                    self.diag_aff_z_hits += 1;
                    let nc = 1i128 + (d0 as i128);
                    if nc < 1 || nc > (u64::MAX as i128) {
                        return Err(CutErr::Overflow);
                    }
                    let out = self.mk_run(0, nc as u64)?;
                    self.zero_memo_put(wid, out);
                    return Ok((out, 1));
                }
            }
            if let Some(out) = self.rt_lookup_zero(wid)? {
                self.diag_rt_hits += 1;
                self.zero_memo_put(wid, out);
                return Ok((out, 1));
            }
        } else {
            let (s0, fc0) = {
                let rnx0 = &self.ropes[in_rid as usize];
                (rnx0.first_sym, rnx0.first_cnt)
            };
            if s0 > mx0 {
                self.diag_invisible_skips += 1;
                return Ok((in_rid, 0));
            }
            if s0 == mx0 && mx0 >= 1 {
                let top_bit = if fc0 == 1 {
                    if inv0 { RW_FLAG_TOP_NEG_AT1 } else { RW_FLAG_TOP_POS_AT1 }
                } else if inv0 {
                    RW_FLAG_TOP_NEG_OK
                } else {
                    RW_FLAG_TOP_POS_OK
                };
                if (af0 & top_bit) != 0 {
                    let (dm, pm) = dag.top_aff_i64_raw(wid);
                    if pm != AFF_OVF_I64 && (fc0 as i128) + (pm as i128) >= 1 {
                        self.diag_aff_top_hits += 1;
                        let out = self.shift_first_cnt(in_rid, dm)?;
                        return Ok((out, 1));
                    }
                }
            } else if s0 == 0 {
                let z_bit = if fc0 == 1 {
                    if inv0 { RW_FLAG_Z_NEG_AT1 } else { RW_FLAG_Z_POS_AT1 }
                } else if inv0 {
                    RW_FLAG_Z_NEG_OK
                } else {
                    RW_FLAG_Z_POS_OK
                };
                if (af0 & z_bit) != 0 {
                    let (d0, p0) = dag.z_aff_i64_raw(wid);
                    if p0 != AFF_OVF_I64 && (fc0 as i128) + (p0 as i128) >= 1 {
                        self.diag_aff_z_hits += 1;
                        let out = self.shift_first_cnt(in_rid, d0)?;
                        return Ok((out, 1));
                    }
                }
            }
            if let Some((out, _)) = self.rt_lookup(wid, in_rid, s0)? {
                self.diag_rt_hits += 1;
                return Ok((out, 1));
            }
        }

        // Root miss: expand `(u0_dir, v0_dir)` directly + Sprint 62F zero-bloat tight inner-loop
        // left-spine descent (eliminates Eval/EvalZero stack roundtrips AND redundant ropes[x] loads!).
        self.diag_rt_misses += 1;
        let mut ops = 1u64;
        if ops > work_budget {
            self.diag_budget_hits += 1;
            return Err(CutErr::Budget);
        }
        self.eval_stk.clear();
        if self.eval_stk.capacity() < 32 {
            return Err(CutErr::Overflow);
        }
        let mut cur_w = u0_dir;
        let mut cur_x = in_rid;
        let mut eval_zero_mode = in_rid == DAG_RID_ZERO;
        if eval_zero_mode {
            self.eval_stk.push(RtEvalFrame::StoreZero { w: wid });
            self.eval_stk
                .push(RtEvalFrame::SecondFromZero { v: v0_dir });
        } else {
            self.eval_stk.push(RtEvalFrame::Merge {
                w: wid,
                r1: RtRecVal::id_all(),
            });
            self.eval_stk.push(RtEvalFrame::Second { v: v0_dir });
        }
        let mut res_st;
        let mut res_rec = RtRecVal::id_all();

        loop {
            if eval_zero_mode {
                let mut w = cur_w;
                loop {
                    if w == RW_ID {
                        res_st = DAG_RID_ZERO;
                        break;
                    }
                    if let Some(hit) = self.zero_memo_get(w) {
                        self.diag_zero_memo_hits += 1;
                        res_st = hit;
                        break;
                    }
                    let inv = w < 0;
                    let (knd, _, af) = dag.node_info(w);
                    let (u_dir, v_dir) = match knd {
                        RwKind::Id => {
                            res_st = DAG_RID_ZERO;
                            break;
                        }
                        RwKind::Atom(e) => {
                            ops += 1;
                            if ops > work_budget {
                                self.diag_budget_hits += 1;
                                self.eval_stk.clear();
                                return Err(CutErr::Budget);
                            }
                            let (out, _) = self.atomic_step(e, inv, DAG_RID_ZERO)?;
                            res_st = out;
                            break;
                        }
                        RwKind::Pow1(exp) => {
                            ops += 1;
                            if ops > work_budget {
                                self.diag_budget_hits += 1;
                                self.eval_stk.clear();
                                return Err(CutErr::Budget);
                            }
                            let k_signed = i64::try_from(exp).map_err(|_| CutErr::Overflow)?;
                            let k = if inv { -k_signed } else { k_signed };
                            let (out, _) = self.pow1_step(k, DAG_RID_ZERO)?;
                            res_st = out;
                            break;
                        }
                        RwKind::Cat(u, v) => {
                            if inv { (-v, -u) } else { (u, v) }
                        }
                    };
                    let z_at1_bit = if inv { RW_FLAG_Z_NEG_AT1 } else { RW_FLAG_Z_POS_AT1 };
                    if (af & z_at1_bit) != 0 {
                        let (d0, p0) = dag.z_aff_i64_raw(w);
                        if p0 != AFF_OVF_I64 && 1i128 + (p0 as i128) >= 1 {
                            self.diag_aff_z_hits += 1;
                            let nc = 1i128 + (d0 as i128);
                            if nc < 1 || nc > (u64::MAX as i128) {
                                return Err(CutErr::Overflow);
                            }
                            res_st = self.mk_run(0, nc as u64)?;
                            self.zero_memo_put(w, res_st);
                            break;
                        }
                    }
                    if let Some(out) = self.rt_lookup_zero(w)? {
                        self.diag_rt_hits += 1;
                        self.zero_memo_put(w, out);
                        res_st = out;
                        break;
                    }
                    self.diag_rt_misses += 1;
                    ops += 1;
                    if ops > work_budget {
                        self.diag_budget_hits += 1;
                        self.eval_stk.clear();
                        return Err(CutErr::Budget);
                    }
                    if self.eval_stk.len() + 2 > self.eval_stk.capacity() {
                        self.diag_stk_ovf += 1;
                        self.eval_stk.clear();
                        return Err(CutErr::Overflow);
                    }
                    self.eval_stk.push(RtEvalFrame::StoreZero { w });
                    self.eval_stk.push(RtEvalFrame::SecondFromZero { v: v_dir });
                    w = u_dir;
                }
            } else {
                let mut w = cur_w;
                let x = cur_x;
                let mut have_rnx = false;
                let mut sx = 0u32;
                let mut fcx = 0u64;
                loop {
                    if w == RW_ID {
                        res_st = x;
                        res_rec = RtRecVal::id_all();
                        break;
                    }
                    let inv = w < 0;
                    let (knd, mx, af) = dag.node_info(w);
                    let (u_dir, v_dir) = match knd {
                        RwKind::Id => {
                            res_st = x;
                            res_rec = RtRecVal::id_all();
                            break;
                        }
                        RwKind::Atom(e) => {
                            ops += 1;
                            if ops > work_budget {
                                self.diag_budget_hits += 1;
                                self.eval_stk.clear();
                                return Err(CutErr::Budget);
                            }
                            let (out, rec) = self.atomic_step(e, inv, x)?;
                            res_st = out;
                            res_rec = rec;
                            break;
                        }
                        RwKind::Pow1(exp) => {
                            ops += 1;
                            if ops > work_budget {
                                self.diag_budget_hits += 1;
                                self.eval_stk.clear();
                                return Err(CutErr::Budget);
                            }
                            let k_signed = i64::try_from(exp).map_err(|_| CutErr::Overflow)?;
                            let k = if inv { -k_signed } else { k_signed };
                            let (out, rec) = self.pow1_step(k, x)?;
                            res_st = out;
                            res_rec = rec;
                            break;
                        }
                        RwKind::Cat(u, v) => {
                            if inv { (-v, -u) } else { (u, v) }
                        }
                    };
                    if !have_rnx {
                        let rnx = &self.ropes[x as usize];
                        sx = rnx.first_sym;
                        fcx = rnx.first_cnt;
                        have_rnx = true;
                    }
                    if sx > mx {
                        self.diag_invisible_skips += 1;
                        res_st = x;
                        res_rec = RtRecVal {
                            p: DAG_RID_EMPTY,
                            q: DAG_RID_EMPTY,
                            lo: mx + 1,
                            hi: DAG_SYM_INF,
                        };
                        break;
                    }
                    if sx == mx && mx >= 1 {
                        let top_bit = if fcx == 1 {
                            if inv { RW_FLAG_TOP_NEG_AT1 } else { RW_FLAG_TOP_POS_AT1 }
                        } else if inv {
                            RW_FLAG_TOP_NEG_OK
                        } else {
                            RW_FLAG_TOP_POS_OK
                        };
                        if (af & top_bit) != 0 {
                            let (dm, pm) = dag.top_aff_i64_raw(w);
                            if pm != AFF_OVF_I64 && (fcx as i128) + (pm as i128) >= 1 {
                                self.diag_aff_top_hits += 1;
                                res_st = self.shift_first_cnt(x, dm)?;
                                res_rec = if pm == 0 && dm >= 0 {
                                    let q = if dm > 0 {
                                        self.mk_run(mx, dm as u64)?
                                    } else {
                                        DAG_RID_EMPTY
                                    };
                                    RtRecVal {
                                        p: DAG_RID_EMPTY,
                                        q,
                                        lo: mx,
                                        hi: mx,
                                    }
                                } else {
                                    let k = (1i128 - (pm as i128)) as u64;
                                    let kd = ((k as i128) + (dm as i128)) as u64;
                                    let p = self.mk_run(mx, k)?;
                                    let q = self.mk_run(mx, kd)?;
                                    RtRecVal {
                                        p,
                                        q,
                                        lo: 0,
                                        hi: DAG_SYM_INF,
                                    }
                                };
                                break;
                            }
                        }
                    } else if sx == 0 {
                        let z_bit = if fcx == 1 {
                            if inv { RW_FLAG_Z_NEG_AT1 } else { RW_FLAG_Z_POS_AT1 }
                        } else if inv {
                            RW_FLAG_Z_NEG_OK
                        } else {
                            RW_FLAG_Z_POS_OK
                        };
                        if (af & z_bit) != 0 {
                            let (d0, p0) = dag.z_aff_i64_raw(w);
                            if p0 != AFF_OVF_I64 && (fcx as i128) + (p0 as i128) >= 1 {
                                self.diag_aff_z_hits += 1;
                                res_st = self.shift_first_cnt(x, d0)?;
                                res_rec = if p0 == 0 && d0 >= 0 {
                                    let q = if d0 > 0 {
                                        self.mk_run(0, d0 as u64)?
                                    } else {
                                        DAG_RID_EMPTY
                                    };
                                    RtRecVal {
                                        p: DAG_RID_EMPTY,
                                        q,
                                        lo: 0,
                                        hi: 0,
                                    }
                                } else {
                                    let k0 = (1i128 - (p0 as i128)) as u64;
                                    let k0d = ((k0 as i128) + (d0 as i128)) as u64;
                                    let p = self.mk_run(0, k0)?;
                                    let q = self.mk_run(0, k0d)?;
                                    RtRecVal {
                                        p,
                                        q,
                                        lo: 0,
                                        hi: DAG_SYM_INF,
                                    }
                                };
                                break;
                            }
                        }
                    }

                    if let Some((out, rec)) = self.rt_lookup(w, x, sx)? {
                        self.diag_rt_hits += 1;
                        res_st = out;
                        res_rec = rec;
                        break;
                    }

                    self.diag_rt_misses += 1;
                    ops += 1;
                    if ops > work_budget {
                        self.diag_budget_hits += 1;
                        self.eval_stk.clear();
                        return Err(CutErr::Budget);
                    }
                    if self.eval_stk.len() + 2 > self.eval_stk.capacity() {
                        self.diag_stk_ovf += 1;
                        self.eval_stk.clear();
                        return Err(CutErr::Overflow);
                    }
                    self.eval_stk.push(RtEvalFrame::Merge {
                        w,
                        r1: RtRecVal::id_all(),
                    });
                    self.eval_stk.push(RtEvalFrame::Second { v: v_dir });
                    w = u_dir;
                }
            }

            // Drain continuation frames until next evaluation work item or completion!
            let mut has_next = false;
            while let Some(fr) = self.eval_stk.pop() {
                match fr {
                    RtEvalFrame::StoreZero { w } => {
                        self.zero_memo_put(w, res_st);
                    }
                    RtEvalFrame::Merge { w, r1 } => {
                        res_rec = self.compose_rec(r1, res_rec)?;
                        self.rt_insert(w, res_rec)?;
                    }
                    RtEvalFrame::SecondFromZero { v } => {
                        cur_w = v;
                        cur_x = res_st;
                        eval_zero_mode = res_st == DAG_RID_ZERO;
                        has_next = true;
                        break;
                    }
                    RtEvalFrame::Second { v } => {
                        if let Some(RtEvalFrame::Merge { r1, .. }) = self.eval_stk.last_mut() {
                            *r1 = res_rec;
                        }
                        cur_w = v;
                        cur_x = res_st;
                        eval_zero_mode = false;
                        has_next = true;
                        break;
                    }
                }
            }
            if !has_next {
                break;
            }
        }

        if in_rid == DAG_RID_ZERO {
            self.zero_memo_put(wid, res_st);
        }
        Ok((res_st, ops))
    }

    // -------------------------------------------------------------------------
    // 6. Concrete Stack Encode/Expand Helpers for Exact Unit Verification
    // -------------------------------------------------------------------------

    pub fn encode_concrete_stack(&mut self, stack: &[u32]) -> Result<u32, CutErr> {
        let mut rid = DAG_RID_EMPTY;
        let mut i = 0usize;
        while i < stack.len() {
            let s = stack[i];
            let mut c = 0u64;
            while i < stack.len() && stack[i] == s {
                c += 1;
                i += 1;
            }
            let r = self.mk_run(s, c)?;
            rid = self.concat(rid, r)?;
        }
        Ok(rid)
    }

    pub fn expand_concrete(&self, rid: u32) -> Vec<u32> {
        fn rec(eng: &RangeTableDagEngine, u: u32, out: &mut Vec<u32>) {
            if u == DAG_RID_EMPTY {
                return;
            }
            let rn = eng.ropes[u as usize];
            if rn.kind() == DAG_ROPE_RUN {
                for _ in 0..rn.first_cnt {
                    out.push(rn.a);
                }
            } else if rn.kind() == DAG_ROPE_CAT {
                rec(eng, rn.a, out);
                rec(eng, rn.b, out);
            }
        }
        let mut out = Vec::new();
        rec(self, rid, &mut out);
        out
    }

    #[inline(always)]
    pub fn rope_len_u128(&self, rid: u32) -> u128 {
        self.ropes[rid as usize].len()
    }

    #[inline(always)]
    pub fn rope_height(&self, rid: u32) -> u8 {
        self.ropes[rid as usize].height()
    }

    /// Verifies strict AVL balance & RLE-normal invariants over the entire reachable DAG (O(|DAG|))!
    pub fn check_invariants(&self, rid: u32) -> bool {
        let mut visited = std::collections::HashSet::new();
        let mut stack = vec![rid];
        while let Some(u) = stack.pop() {
            if u == DAG_RID_EMPTY || !visited.insert(u) {
                continue;
            }
            let rn = self.ropes[u as usize];
            match rn.kind() {
                DAG_ROPE_RUN => {
                    if !(rn.height() == 1
                        && rn.first_cnt >= 1
                        && rn.first_cnt == rn.last_cnt
                        && rn.len() == (rn.first_cnt as u128)
                        && rn.first_sym == rn.a
                        && rn.last_sym == rn.a)
                    {
                        return false;
                    }
                }
                DAG_ROPE_CAT => {
                    let nl = self.ropes[rn.a as usize];
                    let nr = self.ropes[rn.b as usize];
                    let hl = nl.height() as i16;
                    let hr = nr.height() as i16;
                    if !((hl - hr).abs() <= 1
                        && nl.last_sym != nr.first_sym
                        && rn.len() == nl.len() + nr.len()
                        && rn.first_sym == nl.first_sym
                        && rn.first_cnt == nl.first_cnt
                        && rn.last_sym == nr.last_sym
                        && rn.last_cnt == nr.last_cnt)
                    {
                        return false;
                    }
                    stack.push(rn.a);
                    stack.push(rn.b);
                }
                _ => return false,
            }
        }
        true
    }
}
