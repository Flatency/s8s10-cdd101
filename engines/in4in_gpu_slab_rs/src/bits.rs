//! Flat-Slab Layer-1 Symbolic Bit-Streams (`bits.rs`) for `IN4IN-HW` (`in4in_gpu_slab_rs`).
//!
//! 100% Safe (`#![forbid(unsafe_code)]`), ZERO `Arc`, ZERO `Box`, ZERO `Mutex`, ZERO `RwLock`,
//! ZERO `HashMap`, ZERO heap allocation after slab initialization!
//!
//! Hardware-Friendly AoS-to-SoA 64-Byte Cache-Line Layout:
//! - `L1BitSlot` (`#[repr(C)]`, EXACTLY 64B): hot metadata (`kind_flags`, `rc`, `left_idx`, `right_idx`,
//!   inline `u128` bit-length or `BigLimbSlot` idx, `h1`, `h2`, `head64`, `val_or_cnt`).
//! - `L1BitAuxSlot` (`#[repr(C)]`, EXACTLY 64B): companion cold metadata at the same `u32` index
//!   (`p1`, `p2`, `lz`, `lo`, `tz`, `to`, `big_mask`, `memo_bucket`, monotonic `uid`).
//! - `BigLimbSlab` (`#[repr(C)]`, 64B): arbitrary-precision `> 128`-bit limb chains up to `> 10^{182}`+ bits!

use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicUsize, Ordering};

use crate::bigint::{
    add_mod_p1, add_mod_p2, geom_sum_mod_p1_len, geom_sum_mod_p2_len, inline_hashes_msb,
    mask_high_bits, mix64, mul_mod_p1, mul_mod_p2, ones_hash_and_pow_len, pow_mod_p1_len,
    pow_mod_p2_len, zeros_hash_and_pow_len, BigLimbSlab, FlatLen, FlatOff, SMALL_POW_B1,
    SMALL_POW_B2,
};
use crate::slab::{
    CtlDropCache, CtlMemoTable, CtlTransTable, FlatEraRing, MemoProbeMatch, MEMO_UNINTERNED,
};

pub const LIT_MAX: u64 = 64;
const TRANSPORT_DEFAULT_BUDGET: u64 = 50_000_000;

/// Immortal constant `BitIdx` handles (ZERO atomics, ZERO slab access!).
pub const BIT_EMPTY: u32 = 0;
pub const BIT_ZERO: u32 = 1;
pub const BIT_ONE: u32 = 2;

/// Bit flags inside `L1BitSlot.kind_flags`.
const BIT_FLAG_BIG_LEN: u32 = 1 << 12;
const BIT_FLAG_ALL_ZEROS: u32 = 1 << 13;
const BIT_FLAG_ALL_ONES: u32 = 1 << 14;
const BIT_FLAG_BIG_COUNT: u32 = 1 << 15;

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
#[repr(u8)]
pub enum BitKind {
    Empty = 0,
    Lit = 1,
    Zeros = 2,
    Rep = 3,
    Cat = 4,
    DequeCons = 5,
    DequeSnoc = 6,
    HeadBuf = 7,
    TailBuf = 8,
}

impl BitKind {
    #[inline(always)]
    pub const fn from_u32(v: u32) -> Self {
        match v & 0xF {
            1 => BitKind::Lit,
            2 => BitKind::Zeros,
            3 => BitKind::Rep,
            4 => BitKind::Cat,
            5 => BitKind::DequeCons,
            6 => BitKind::DequeSnoc,
            7 => BitKind::HeadBuf,
            8 => BitKind::TailBuf,
            _ => BitKind::Empty,
        }
    }

    #[inline(always)]
    pub const fn is_internal(self) -> bool {
        matches!(self, BitKind::Cat | BitKind::DequeCons | BitKind::DequeSnoc)
    }

    #[inline(always)]
    pub const fn is_buf(self) -> bool {
        matches!(self, BitKind::HeadBuf | BitKind::TailBuf)
    }
}

/// Ownership-safe argument passing for flat `u32` handles: move an owned `+1` RC or borrow.
#[derive(Copy, Clone)]
pub enum PassIdx {
    Move(u32),
    Share(u32),
}

impl PassIdx {
    #[inline(always)]
    pub const fn idx(self) -> u32 {
        match self {
            PassIdx::Move(i) | PassIdx::Share(i) => i,
        }
    }
}

// =============================================================================
// Hot `L1BitSlot` (64B) + Cold `L1BitAuxSlot` (64B) Parallel Flat Slabs
// =============================================================================

/// Hot Layer-1 Bit-Stream Slab Slot (`#[repr(C)]`, EXACTLY 64 bytes = 1 cache line!).
#[repr(C)]
pub struct L1BitSlot {
    /// bits 0..4: `BitKind`, bits 4..12: `buf_len`, bits 12..16: flags, bits 16..32: `height: u16`.
    pub kind_flags: AtomicU32,
    /// Atomic reference count (`0` = free/reclaiming, `>= 1` = live & immutable).
    pub rc: AtomicU32,
    /// When live: `left_idx` (or `base_idx` for `Rep`). When free (`rc == 0`): `next_free`!
    pub left_idx: AtomicU32,
    /// `right_idx` (`0` if unused).
    pub right_idx: AtomicU32,
    /// Inline `u128` bit-length low 64b, OR `big_len_idx as u64` when `BIT_FLAG_BIG_LEN` is set.
    pub len_lo: AtomicU64,
    /// Inline `u128` bit-length high 64b (or `0` when `BIT_FLAG_BIG_LEN`).
    pub len_hi: AtomicU64,
    /// Exact Karp-Rabin hash 1 mod `P1`.
    pub h1: AtomicU64,
    /// Exact Karp-Rabin hash 2 mod `P2`.
    pub h2: AtomicU64,
    /// First `min(64, len)` bits MSB-aligned (also `val` for `Lit` & `HeadBuf`!).
    pub head64: AtomicU64,
    /// `val` for `TailBuf`, inline `count: u64` for `Rep`, OR `big_cnt_idx as u64` when `BIT_FLAG_BIG_COUNT`.
    pub val_or_cnt: AtomicU64,
}

impl L1BitSlot {
    fn new_empty() -> Self {
        Self {
            kind_flags: AtomicU32::new(0),
            rc: AtomicU32::new(0),
            left_idx: AtomicU32::new(0),
            right_idx: AtomicU32::new(0),
            len_lo: AtomicU64::new(0),
            len_hi: AtomicU64::new(0),
            h1: AtomicU64::new(0),
            h2: AtomicU64::new(0),
            head64: AtomicU64::new(0),
            val_or_cnt: AtomicU64::new(0),
        }
    }
}

/// Cold Layer-1 Bit-Stream Aux Slot (`#[repr(C)]`, EXACTLY 64 bytes = 1 cache line!), 1:1 indexed by `BitIdx`.
#[repr(C)]
pub struct L1BitAuxSlot {
    pub p1: AtomicU64,
    pub p2: AtomicU64,
    /// Inline `u64` run length OR `BigLimbIdx` (low 32b) if corresponding `big_mask` bit is set.
    pub lz: AtomicU64,
    pub lo: AtomicU64,
    pub tz: AtomicU64,
    pub to: AtomicU64,
    /// bits 0..3: `lz`, `lo`, `tz`, `to` stored in `BigLimbSlab`.
    pub big_mask: AtomicU32,
    /// Bucket index in `CTL_MEMO` for O(1) CAS clear on death (`MEMO_UNINTERNED` if uninterned).
    pub memo_bucket: AtomicU32,
    /// Monotonic unique 64-bit ID (NEVER reused -> 100% ABA-free `CTL_TRANS` & `CTL_DROP`!).
    pub uid: AtomicU64,
}

impl L1BitAuxSlot {
    fn new_empty() -> Self {
        Self {
            p1: AtomicU64::new(1),
            p2: AtomicU64::new(1),
            lz: AtomicU64::new(0),
            lo: AtomicU64::new(0),
            tz: AtomicU64::new(0),
            to: AtomicU64::new(0),
            big_mask: AtomicU32::new(0),
            memo_bucket: AtomicU32::new(MEMO_UNINTERNED),
            uid: AtomicU64::new(0),
        }
    }
}

// =============================================================================
// Per-Worker Local L1 Stats
// =============================================================================

#[derive(Clone, Debug, Default)]
pub struct LocalL1Stats {
    pub l1_steps: u64,
    pub ctor_steps: u64,
    pub bbox_steps: u64,
    pub bbox_skips: u64,
    pub dpda_s0_steps: u64,
    pub dpda_s1_steps: u64,
    pub orb_jump_steps: u64,
    pub orb_jumps_fixed: u64,
    pub orb_jumps_shift: u64,
    pub orb_jumps_contract: u64,
    pub orb_jumps_expand: u64,
    pub orb_binary_splits: u64,
    pub transport_steps: u64,
    pub transport_lcp_steps: u64,
    pub transport_leaf_checks: u64,
    pub transport_cache_hits: u64,
    pub transport_conj_hits: u64,
    pub transport_hash_rejects: u64,
    pub transport_fallbacks: u64,
    pub rep_mod_hits: u64,
    pub deque_head_hits: u64,
    pub deque_refills: u64,
    pub deque_cache_hits: u64,
    pub max_bit_height: u16,
    pub shortcut_installs: u64,
    pub shortcut_hits: u64,
    pub memo_lookup_steps: u64,
    pub memo_write_steps: u64,
    pub memo_base_hits: u64,
    pub memo_base_coalesced: u64,
    pub memo_ztrie_hits: u64,
    pub zmemo_hits: u64,
    pub memo_misses: u64,
    pub era_steps: u64,
    pub query_pair_steps: u64,
    pub query_beta_steps: u64,
    pub stab_cancels: u64,
    pub beta_o1_skips: u64,
    pub bit_op_steps: u64,
    pub thompson_shifts: u64,
    pub thompson_lift_transports: u64,
    pub linear_moves: u64,
    pub pow_nodes_created: u64,
    pub pow_coalesces: u64,
    pub max_pow_exp: u64,
    pub mirror_cancels: u64,
    pub boundary_cancels: u64,
    pub lcp_calls: u64,
    pub lcp_cancels: u64,
    pub conj_pow_folds: u64,
    pub suffix_strips: u64,
    pub suffix_strip_ops: u64,
    pub lazy_lcp_triggers: u64,
    pub l0_bp_shortcut_hits: u64,
    pub orbit_memo_hits: u64,
    pub orbit_jump_hits: u64,
    pub sym_canon_folds: u64,
    pub lead0_skips: u64,
    pub left_spine_jumps: u64,
    pub left_spine_hops_saved: u64,
    pub sh_inf_comm_kills: u64,
    pub dyad_beta_exits: u64,
    pub dyad_comm_exits: u64,
    pub inert_wrapper_strips: u64,
    pub core_jet_hits: u64,
    pub beta_dual_splits: u64,
    pub beta_lo_strips: u64,
    pub beta_thresh_hits: u64,
    pub local_id_fwd_hits: u64,
    pub local_id_fwd_installs: u64,
    pub cut64_ann_hits: u64,
    pub cut64_comm_hits: u64,
    pub cut64_dir_hits: u64,
    pub orig_comm_kills: u64,
    pub orig_fast_comm: u64,
    pub orig_comm_audited: u64,
    pub orig_comm_audit_mismatches: u64,
    pub same_orig_ainf_audited: u64,
    pub same_orig_ainf_violations: u64,
    pub sl2_comm_kills: u64,
    pub l1a_key_ann_hits: u64,
    pub rw_id_ann_hits: u64,
    pub gramcut_ann_hits: u64,
    pub gramcut_comm_hits: u64,
    pub gramcut_dir_hits: u64,
    pub gramcut_ops: u64,
    pub gramcut_fallbacks: u64,
    pub gramcut_max_g: u32,
    pub gramcut_aff_top_hits: u64,
    pub gramcut_aff_z_hits: u64,
    pub gramcut_qcut_exact_hits: u64,
    pub gramcut_qcut_g_hits: u64,
    pub gramcut_rope_hits: u64,
    pub rt_dag_hits: u64,
    pub rt_dag_misses: u64,
    pub rt_dag_inserts: u64,
    pub rt_dag_max_w: u32,
    pub rt_dag_max_h: u32,
    pub rt_dag_soft_clears: u64,
    pub rt_dag_fast_rejects: u64,
    pub rt_dag_ljumps: u64,
    pub rt_dag_lift_peels: u64,
    pub rt_dag_merges: u64,
    pub rt_dag_merge_misses: u64,
    pub rt_dag_subsumed: u64,
    pub rt_dag_chain_capped: u64,
    pub rt_dag_max_w_online: u32,
    pub rt_dag_peak_active_gates: u32,
    pub beta_xw_coalesced: u64,
    pub wait_pair_avoided: u64,
    pub gauge_loops_erased: u64,
    pub max_bit_len: FlatLen,
    pub max_slot: i32,
    pub l1_slot_touches: u64,
}

impl LocalL1Stats {
    pub fn merge_from(&mut self, other: &LocalL1Stats) {
        self.l1_steps += other.l1_steps;
        self.ctor_steps += other.ctor_steps;
        self.bbox_steps += other.bbox_steps;
        self.bbox_skips += other.bbox_skips;
        self.dpda_s0_steps += other.dpda_s0_steps;
        self.dpda_s1_steps += other.dpda_s1_steps;
        self.orb_jump_steps += other.orb_jump_steps;
        self.orb_jumps_fixed += other.orb_jumps_fixed;
        self.orb_jumps_shift += other.orb_jumps_shift;
        self.orb_jumps_contract += other.orb_jumps_contract;
        self.orb_jumps_expand += other.orb_jumps_expand;
        self.orb_binary_splits += other.orb_binary_splits;
        self.transport_steps += other.transport_steps;
        self.transport_lcp_steps += other.transport_lcp_steps;
        self.transport_leaf_checks += other.transport_leaf_checks;
        self.transport_cache_hits += other.transport_cache_hits;
        self.transport_conj_hits += other.transport_conj_hits;
        self.transport_hash_rejects += other.transport_hash_rejects;
        self.transport_fallbacks += other.transport_fallbacks;
        self.rep_mod_hits += other.rep_mod_hits;
        self.deque_head_hits += other.deque_head_hits;
        self.deque_refills += other.deque_refills;
        self.deque_cache_hits += other.deque_cache_hits;
        if other.max_bit_height > self.max_bit_height {
            self.max_bit_height = other.max_bit_height;
        }
        self.shortcut_installs += other.shortcut_installs;
        self.shortcut_hits += other.shortcut_hits;
        self.memo_lookup_steps += other.memo_lookup_steps;
        self.memo_write_steps += other.memo_write_steps;
        self.memo_base_hits += other.memo_base_hits;
        self.memo_base_coalesced += other.memo_base_coalesced;
        self.memo_ztrie_hits += other.memo_ztrie_hits;
        self.zmemo_hits += other.zmemo_hits;
        self.memo_misses += other.memo_misses;
        self.era_steps += other.era_steps;
        self.query_pair_steps += other.query_pair_steps;
        self.query_beta_steps += other.query_beta_steps;
        self.stab_cancels += other.stab_cancels;
        self.beta_o1_skips += other.beta_o1_skips;
        self.bit_op_steps += other.bit_op_steps;
        self.thompson_shifts += other.thompson_shifts;
        self.thompson_lift_transports += other.thompson_lift_transports;
        self.linear_moves += other.linear_moves;
        self.pow_nodes_created += other.pow_nodes_created;
        self.pow_coalesces += other.pow_coalesces;
        if other.max_pow_exp > self.max_pow_exp {
            self.max_pow_exp = other.max_pow_exp;
        }
        self.mirror_cancels += other.mirror_cancels;
        self.boundary_cancels += other.boundary_cancels;
        self.lcp_calls += other.lcp_calls;
        self.lcp_cancels += other.lcp_cancels;
        self.conj_pow_folds += other.conj_pow_folds;
        self.suffix_strips += other.suffix_strips;
        self.suffix_strip_ops += other.suffix_strip_ops;
        self.lazy_lcp_triggers += other.lazy_lcp_triggers;
        self.l0_bp_shortcut_hits += other.l0_bp_shortcut_hits;
        self.orbit_memo_hits += other.orbit_memo_hits;
        self.orbit_jump_hits += other.orbit_jump_hits;
        self.sym_canon_folds += other.sym_canon_folds;
        self.lead0_skips += other.lead0_skips;
        self.left_spine_jumps += other.left_spine_jumps;
        self.left_spine_hops_saved += other.left_spine_hops_saved;
        self.sh_inf_comm_kills += other.sh_inf_comm_kills;
        self.dyad_beta_exits += other.dyad_beta_exits;
        self.dyad_comm_exits += other.dyad_comm_exits;
        self.inert_wrapper_strips += other.inert_wrapper_strips;
        self.core_jet_hits += other.core_jet_hits;
        self.beta_dual_splits += other.beta_dual_splits;
        self.beta_lo_strips += other.beta_lo_strips;
        self.beta_thresh_hits += other.beta_thresh_hits;
        self.local_id_fwd_hits += other.local_id_fwd_hits;
        self.local_id_fwd_installs += other.local_id_fwd_installs;
        self.cut64_ann_hits += other.cut64_ann_hits;
        self.cut64_comm_hits += other.cut64_comm_hits;
        self.cut64_dir_hits += other.cut64_dir_hits;
        self.orig_comm_kills += other.orig_comm_kills;
        self.orig_fast_comm += other.orig_fast_comm;
        self.orig_comm_audited += other.orig_comm_audited;
        self.orig_comm_audit_mismatches += other.orig_comm_audit_mismatches;
        self.same_orig_ainf_audited += other.same_orig_ainf_audited;
        self.same_orig_ainf_violations += other.same_orig_ainf_violations;
        self.sl2_comm_kills += other.sl2_comm_kills;
        self.l1a_key_ann_hits += other.l1a_key_ann_hits;
        self.rw_id_ann_hits += other.rw_id_ann_hits;
        self.gramcut_ann_hits += other.gramcut_ann_hits;
        self.gramcut_comm_hits += other.gramcut_comm_hits;
        self.gramcut_dir_hits += other.gramcut_dir_hits;
        self.gramcut_ops += other.gramcut_ops;
        self.gramcut_fallbacks += other.gramcut_fallbacks;
        if other.gramcut_max_g > self.gramcut_max_g {
            self.gramcut_max_g = other.gramcut_max_g;
        }
        self.gramcut_aff_top_hits += other.gramcut_aff_top_hits;
        self.gramcut_aff_z_hits += other.gramcut_aff_z_hits;
        self.gramcut_qcut_exact_hits += other.gramcut_qcut_exact_hits;
        self.gramcut_qcut_g_hits += other.gramcut_qcut_g_hits;
        self.gramcut_rope_hits += other.gramcut_rope_hits;
        self.rt_dag_hits += other.rt_dag_hits;
        self.rt_dag_misses += other.rt_dag_misses;
        self.rt_dag_inserts += other.rt_dag_inserts;
        if other.rt_dag_max_w > self.rt_dag_max_w {
            self.rt_dag_max_w = other.rt_dag_max_w;
        }
        if other.rt_dag_max_h > self.rt_dag_max_h {
            self.rt_dag_max_h = other.rt_dag_max_h;
        }
        self.rt_dag_soft_clears += other.rt_dag_soft_clears;
        self.rt_dag_fast_rejects += other.rt_dag_fast_rejects;
        self.rt_dag_ljumps += other.rt_dag_ljumps;
        self.rt_dag_lift_peels += other.rt_dag_lift_peels;
        self.rt_dag_merges += other.rt_dag_merges;
        self.rt_dag_merge_misses += other.rt_dag_merge_misses;
        self.rt_dag_subsumed += other.rt_dag_subsumed;
        self.rt_dag_chain_capped += other.rt_dag_chain_capped;
        if other.rt_dag_max_w_online > self.rt_dag_max_w_online {
            self.rt_dag_max_w_online = other.rt_dag_max_w_online;
        }
        if other.rt_dag_peak_active_gates > self.rt_dag_peak_active_gates {
            self.rt_dag_peak_active_gates = other.rt_dag_peak_active_gates;
        }
        self.beta_xw_coalesced += other.beta_xw_coalesced;
        self.wait_pair_avoided += other.wait_pair_avoided;
        self.gauge_loops_erased += other.gauge_loops_erased;
        if other.max_bit_len > self.max_bit_len {
            self.max_bit_len = other.max_bit_len;
        }
        if other.max_slot > self.max_slot {
            self.max_slot = other.max_slot;
        }
        self.l1_slot_touches += other.l1_slot_touches;
    }
}

/// Maximum power-of-2 binary-lifting levels per `JumpBlock` (`2^1 = 2` up to `2^15 = 32,768` hops!).
pub const BL_MAX_LEVELS: usize = 15;

/// Compact 8-byte per-`BitIdx` header for Sprint 52C / `v0.8.4` Persistent Power-of-2
/// Left-Spine Binary-Lifting `JumpRope` (ZERO bytes added to `64B` `L1BitSlot` / `64B` `L1BitAuxSlot`,
/// and 50% smaller than `v0.8.3`'s 16-byte Myers `LeftSpineJumpSlot`!).
///
/// `state_levels`:
/// - low 8 bits: `0 = unset`, `1 = installing`, `2 = trivial (left_depth < 2 or pool full)`, `3 = ready`
/// - bits 8..16: `levels` (`1..=15`) when ready (`block_idx` holds a 1-based `JumpBlock` index).
pub struct LeftSpineJumpHeader {
    pub state_levels: AtomicU32,
    pub block_idx: AtomicU32,
}

impl LeftSpineJumpHeader {
    fn new_empty() -> Self {
        Self {
            state_levels: AtomicU32::new(0),
            block_idx: AtomicU32::new(0),
        }
    }
}

/// Fixed 128-byte (2 cache lines!) preallocated binary-lifting jump block (`k = 1..=15`, `2^1..2^15`).
///
/// Invariant for every populated `lv in 0..levels` (representing jump `2^(lv + 1)`):
/// - `entries[lv]` packs `((rs_idx as u64) << 32) | (tgt_idx as u64)`,
/// - `self == tgt_idx · rs_idx`, where `tgt_idx` is the borrowed exact `2^(lv + 1)`-th left-spine
///   descendant of `self` (kept alive by `self`'s own `left_idx` chain!) and `rs_idx` is an owned
///   `+1 RC` concatenated right-suffix (`length(rs_idx) < length(self)`, strictly acyclic!).
pub struct JumpBlock {
    pub entries: [AtomicU64; BL_MAX_LEVELS],
    pub next_free: AtomicU32,
    pub _pad: AtomicU32,
}

impl JumpBlock {
    fn new_empty() -> Self {
        Self {
            entries: core::array::from_fn(|_| AtomicU64::new(0)),
            next_free: AtomicU32::new(0),
            _pad: AtomicU32::new(0),
        }
    }
}

/// Lock-free preallocated flat slab of `JumpBlock`s (index `0` reserved as NULL) with ABA-safe
/// tagged Treiber free-list recycling (`0` heap growth during `run()`, `0` leaks on teardown!).
pub struct JumpBlockSlab {
    pub blocks: Vec<JumpBlock>,
    free_head: AtomicU64,
    bump: AtomicU32,
    pub allocated: AtomicU64,
    pub reclaimed: AtomicU64,
    pub live: AtomicUsize,
    pub peak: AtomicUsize,
}

impl JumpBlockSlab {
    pub fn new(capacity: usize) -> Self {
        let cap = capacity.max(128);
        let mut blocks = Vec::with_capacity(cap);
        for _ in 0..cap {
            blocks.push(JumpBlock::new_empty());
        }
        Self {
            blocks,
            free_head: AtomicU64::new(0),
            bump: AtomicU32::new(1),
            allocated: AtomicU64::new(0),
            reclaimed: AtomicU64::new(0),
            live: AtomicUsize::new(0),
            peak: AtomicUsize::new(0),
        }
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.blocks.capacity()
    }

    pub fn reset_if_empty(&self) {
        debug_assert_eq!(self.live.load(Ordering::Relaxed), 0);
        self.free_head.store(0, Ordering::Relaxed);
        self.bump.store(1, Ordering::Relaxed);
        self.allocated.store(0, Ordering::Relaxed);
        self.reclaimed.store(0, Ordering::Relaxed);
        self.peak.store(0, Ordering::Relaxed);
    }

    #[inline]
    fn record_peak(&self, v: usize) {
        let mut cur = self.peak.load(Ordering::Relaxed);
        while v > cur {
            match self
                .peak
                .compare_exchange_weak(cur, v, Ordering::Relaxed, Ordering::Relaxed)
            {
                Ok(_) => break,
                Err(x) => cur = x,
            }
        }
    }

    fn try_alloc_raw(&self) -> Option<u32> {
        loop {
            let head = self.free_head.load(Ordering::Acquire);
            let idx = head as u32;
            if idx == 0 {
                let mut cur_b = self.bump.load(Ordering::Relaxed);
                loop {
                    if (cur_b as usize) >= self.blocks.len() {
                        return None;
                    }
                    match self.bump.compare_exchange_weak(
                        cur_b,
                        cur_b + 1,
                        Ordering::Relaxed,
                        Ordering::Relaxed,
                    ) {
                        Ok(_) => {
                            self.allocated.fetch_add(1, Ordering::Relaxed);
                            let lv = self.live.fetch_add(1, Ordering::Relaxed) + 1;
                            self.record_peak(lv);
                            return Some(cur_b);
                        }
                        Err(x) => cur_b = x,
                    }
                }
            }
            let tag = (head >> 32) as u32;
            let next = self.blocks[idx as usize].next_free.load(Ordering::Relaxed);
            let new_head = ((tag.wrapping_add(1) as u64) << 32) | (next as u64);
            if self
                .free_head
                .compare_exchange_weak(head, new_head, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
            {
                self.allocated.fetch_add(1, Ordering::Relaxed);
                let lv = self.live.fetch_add(1, Ordering::Relaxed) + 1;
                self.record_peak(lv);
                return Some(idx);
            }
        }
    }

    fn free_raw(&self, idx: u32) {
        debug_assert!(idx >= 1);
        self.reclaimed.fetch_add(1, Ordering::Relaxed);
        self.live.fetch_sub(1, Ordering::Relaxed);
        loop {
            let head = self.free_head.load(Ordering::Acquire);
            let old_idx = head as u32;
            let tag = (head >> 32) as u32;
            self.blocks[idx as usize]
                .next_free
                .store(old_idx, Ordering::Relaxed);
            let new_head = ((tag.wrapping_add(1) as u64) << 32) | (idx as u64);
            if self
                .free_head
                .compare_exchange_weak(head, new_head, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
            {
                return;
            }
        }
    }
}

// =============================================================================
// Lock-Free Flat `BitSlabStore`
// =============================================================================

#[repr(align(64))]
struct CachePadded<T>(T);

pub struct BitSlabStore {
    pub hot: Vec<L1BitSlot>,
    pub aux: Vec<L1BitAuxSlot>,
    pub spine_jumps: Vec<LeftSpineJumpHeader>,
    pub jump_blocks: JumpBlockSlab,
    pub big_limbs: BigLimbSlab,
    pub memo: CtlMemoTable,
    pub trans: CtlTransTable,
    pub drop_cache: CtlDropCache,
    free_head: CachePadded<AtomicU64>,
    bump: CachePadded<AtomicU32>,
    next_uid: AtomicU64,
    pub allocated: AtomicU64,
    pub reclaimed: AtomicU64,
    pub live: AtomicUsize,
    pub peak: AtomicUsize,
    single_thread: AtomicBool,
}

impl BitSlabStore {
    pub fn new(
        bit_cap: usize,
        big_limb_cap: usize,
        memo_cap: usize,
        trans_cap: usize,
        drop_cap: usize,
    ) -> Self {
        let cap = bit_cap.max(256);
        let jblk_cap = (cap / 16).clamp(2_048, 65_536);
        let mut hot = Vec::with_capacity(cap);
        let mut aux = Vec::with_capacity(cap);
        let mut spine_jumps = Vec::with_capacity(cap);
        for _ in 0..cap {
            hot.push(L1BitSlot::new_empty());
            aux.push(L1BitAuxSlot::new_empty());
            spine_jumps.push(LeftSpineJumpHeader::new_empty());
        }
        Self {
            hot,
            aux,
            spine_jumps,
            jump_blocks: JumpBlockSlab::new(jblk_cap),
            big_limbs: BigLimbSlab::new(big_limb_cap),
            memo: CtlMemoTable::new(memo_cap),
            trans: CtlTransTable::new(trans_cap),
            drop_cache: CtlDropCache::new(drop_cap),
            free_head: CachePadded(AtomicU64::new(0)),
            bump: CachePadded(AtomicU32::new(3)), // 0 = Empty, 1 = Zero, 2 = One
            next_uid: AtomicU64::new(3),
            allocated: AtomicU64::new(0),
            reclaimed: AtomicU64::new(0),
            live: AtomicUsize::new(0),
            peak: AtomicUsize::new(0),
            single_thread: AtomicBool::new(false),
        }
    }

    #[inline(always)]
    pub fn set_single_thread(&self, enable: bool) {
        self.single_thread.store(enable, Ordering::Release);
        self.memo.set_single_thread(enable);
    }

    #[inline]
    pub fn capacities(&self) -> (usize, usize, usize, usize, usize, usize, usize) {
        (
            self.hot.capacity(),
            self.aux.capacity(),
            self.spine_jumps.capacity() + self.jump_blocks.capacity(),
            self.big_limbs.capacity(),
            self.memo.capacity(),
            self.trans.capacity(),
            self.drop_cache.capacity(),
        )
    }

    #[inline]
    pub fn jump_blocks_live(&self) -> usize {
        self.jump_blocks.live.load(Ordering::Relaxed)
    }

    #[inline]
    pub fn jump_blocks_peak(&self) -> usize {
        self.jump_blocks.peak.load(Ordering::Relaxed)
    }

    pub fn reset_if_empty(&self, clear_memo: bool) {
        debug_assert_eq!(self.live.load(Ordering::Relaxed), 0);
        self.free_head.0.store(0, Ordering::Relaxed);
        self.bump.0.store(3, Ordering::Relaxed);
        self.allocated.store(0, Ordering::Relaxed);
        self.reclaimed.store(0, Ordering::Relaxed);
        self.peak.store(0, Ordering::Relaxed);
        self.jump_blocks.reset_if_empty();
        self.big_limbs.reset_if_empty();
        if clear_memo {
            self.memo.clear();
        }
    }

    #[inline]
    fn record_peak(&self, v: usize) {
        let mut cur = self.peak.load(Ordering::Relaxed);
        while v > cur {
            match self
                .peak
                .compare_exchange_weak(cur, v, Ordering::Relaxed, Ordering::Relaxed)
            {
                Ok(_) => break,
                Err(x) => cur = x,
            }
        }
    }

    fn alloc_raw(&self) -> u32 {
        if self.single_thread.load(Ordering::Relaxed) {
            let head = self.free_head.0.load(Ordering::Relaxed);
            let idx = head as u32;
            let out = if idx == 0 {
                let fresh = self.bump.0.load(Ordering::Relaxed);
                self.bump.0.store(fresh + 1, Ordering::Relaxed);
                assert!(
                    (fresh as usize) < self.hot.len(),
                    "BitSlabStore exhausted (cap={})",
                    self.hot.len()
                );
                fresh
            } else {
                let tag = (head >> 32) as u32;
                let next = self.hot[idx as usize].left_idx.load(Ordering::Relaxed);
                let new_head = ((tag.wrapping_add(1) as u64) << 32) | (next as u64);
                self.free_head.0.store(new_head, Ordering::Relaxed);
                idx
            };
            self.allocated
                .store(self.allocated.load(Ordering::Relaxed) + 1, Ordering::Relaxed);
            let lv = self.live.load(Ordering::Relaxed) + 1;
            self.live.store(lv, Ordering::Relaxed);
            if lv > self.peak.load(Ordering::Relaxed) {
                self.peak.store(lv, Ordering::Relaxed);
            }
            return out;
        }
        loop {
            let head = self.free_head.0.load(Ordering::Acquire);
            let idx = head as u32;
            if idx == 0 {
                let fresh = self.bump.0.fetch_add(1, Ordering::Relaxed);
                assert!(
                    (fresh as usize) < self.hot.len(),
                    "BitSlabStore exhausted (cap={})",
                    self.hot.len()
                );
                self.allocated.fetch_add(1, Ordering::Relaxed);
                let lv = self.live.fetch_add(1, Ordering::Relaxed) + 1;
                self.record_peak(lv);
                return fresh;
            }
            let tag = (head >> 32) as u32;
            let next = self.hot[idx as usize].left_idx.load(Ordering::Relaxed);
            let new_head = ((tag.wrapping_add(1) as u64) << 32) | (next as u64);
            if self
                .free_head
                .0
                .compare_exchange_weak(head, new_head, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
            {
                self.allocated.fetch_add(1, Ordering::Relaxed);
                let lv = self.live.fetch_add(1, Ordering::Relaxed) + 1;
                self.record_peak(lv);
                return idx;
            }
        }
    }

    fn free_raw(&self, idx: u32) {
        debug_assert!(idx >= 3);
        if self.single_thread.load(Ordering::Relaxed) {
            self.reclaimed
                .store(self.reclaimed.load(Ordering::Relaxed) + 1, Ordering::Relaxed);
            self.live
                .store(self.live.load(Ordering::Relaxed) - 1, Ordering::Relaxed);
            let head = self.free_head.0.load(Ordering::Relaxed);
            let old_idx = head as u32;
            let tag = (head >> 32) as u32;
            self.hot[idx as usize]
                .left_idx
                .store(old_idx, Ordering::Relaxed);
            let new_head = ((tag.wrapping_add(1) as u64) << 32) | (idx as u64);
            self.free_head.0.store(new_head, Ordering::Relaxed);
            return;
        }
        self.reclaimed.fetch_add(1, Ordering::Relaxed);
        self.live.fetch_sub(1, Ordering::Relaxed);
        loop {
            let head = self.free_head.0.load(Ordering::Acquire);
            let old_idx = head as u32;
            let tag = (head >> 32) as u32;
            self.hot[idx as usize]
                .left_idx
                .store(old_idx, Ordering::Relaxed);
            let new_head = ((tag.wrapping_add(1) as u64) << 32) | (idx as u64);
            if self
                .free_head
                .0
                .compare_exchange_weak(head, new_head, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
            {
                return;
            }
        }
    }

    #[inline(always)]
    pub fn retain(&self, idx: u32) -> u32 {
        if idx >= 3 {
            if self.single_thread.load(Ordering::Relaxed) {
                let rc = &self.hot[idx as usize].rc;
                let prev = rc.load(Ordering::Relaxed);
                debug_assert!(prev >= 1, "BitSlabStore::retain on dead slot {}", idx);
                rc.store(prev + 1, Ordering::Relaxed);
            } else {
                let prev = self.hot[idx as usize].rc.fetch_add(1, Ordering::Relaxed);
                debug_assert!(prev >= 1, "BitSlabStore::retain on dead slot {}", idx);
            }
        }
        idx
    }

    #[inline(always)]
    pub fn try_retain(&self, idx: u32) -> bool {
        if idx < 3 {
            return true;
        }
        let rc = &self.hot[idx as usize].rc;
        if self.single_thread.load(Ordering::Relaxed) {
            let cur = rc.load(Ordering::Relaxed);
            if cur == 0 {
                return false;
            }
            rc.store(cur + 1, Ordering::Relaxed);
            return true;
        }
        let mut cur = rc.load(Ordering::Acquire);
        loop {
            if cur == 0 {
                return false;
            }
            match rc.compare_exchange_weak(cur, cur + 1, Ordering::AcqRel, Ordering::Acquire) {
                Ok(_) => return true,
                Err(v) => cur = v,
            }
        }
    }

    /// Reclaim ONE `BitIdx` reference (decrements `rc`; if `1 -> 0`, clears `CTL_MEMO`,
    /// queues child `BitIdx`s onto `era`, frees owned `BigLimbSlot` chains, returns `idx` to free-list).
    pub fn era_release_one(&self, idx: u32, era: &mut FlatEraRing) {
        if idx < 3 {
            return;
        }
        let slot = &self.hot[idx as usize];
        let is_st = self.single_thread.load(Ordering::Relaxed);
        let prev = if is_st {
            let cur = slot.rc.load(Ordering::Relaxed);
            debug_assert!(cur >= 1, "BitSlabStore::era_release_one underflow on {}", idx);
            slot.rc.store(cur - 1, Ordering::Relaxed);
            cur
        } else {
            let p = slot.rc.fetch_sub(1, Ordering::AcqRel);
            debug_assert!(p >= 1, "BitSlabStore::era_release_one underflow on {}", idx);
            p
        };
        if prev != 1 {
            return;
        }
        let aux = &self.aux[idx as usize];
        let bucket = aux.memo_bucket.load(Ordering::Acquire);
        if bucket != MEMO_UNINTERNED {
            let hash = self.compute_slot_hash(idx);
            self.memo.clear_bucket(bucket, hash, idx);
        }
        let kf = slot.kind_flags.load(Ordering::Relaxed);
        let bm = aux.big_mask.load(Ordering::Relaxed);
        // v0.8.8: skip `LOCK XCHG` when unset or in single-thread mode!
        if BitKind::from_u32(kf).is_internal() && (bm >> 16) >= 2 {
            let jh = &self.spine_jumps[idx as usize];
            let jst0 = jh.state_levels.load(Ordering::Relaxed);
            if (jst0 & 0xFF) != 0 {
                let jst = if is_st {
                    jh.state_levels.store(0, Ordering::Relaxed);
                    jst0
                } else {
                    jh.state_levels.swap(0, Ordering::AcqRel)
                };
                if (jst & 0xFF) == 3 {
                    let levels = ((jst >> 8) & 0xFF) as usize;
                    let bidx = if is_st {
                        let b = jh.block_idx.load(Ordering::Relaxed);
                        jh.block_idx.store(0, Ordering::Relaxed);
                        b
                    } else {
                        jh.block_idx.swap(0, Ordering::Relaxed)
                    };
                    if bidx != 0 {
                        let blk = &self.jump_blocks.blocks[bidx as usize];
                        for lv in 0..levels.min(BL_MAX_LEVELS) {
                            let raw = blk.entries[lv].load(Ordering::Relaxed);
                            let rs = (raw >> 32) as u32;
                            if rs >= 3 {
                                era.push_bit(rs);
                            }
                        }
                        self.jump_blocks.free_raw(bidx);
                    }
                }
            }
        }
        let left = slot.left_idx.load(Ordering::Relaxed);
        let right = slot.right_idx.load(Ordering::Relaxed);
        if left >= 3 {
            era.push_bit(left);
        }
        if right >= 3 {
            era.push_bit(right);
        }
        if (kf & BIT_FLAG_BIG_LEN) != 0 {
            self.big_limbs
                .release(slot.len_lo.load(Ordering::Relaxed) as u32);
        }
        if (kf & BIT_FLAG_BIG_COUNT) != 0 {
            self.big_limbs
                .release(slot.val_or_cnt.load(Ordering::Relaxed) as u32);
        }
        if (bm & 1) != 0 {
            self.big_limbs.release(aux.lz.load(Ordering::Relaxed) as u32);
        }
        if (bm & 2) != 0 {
            self.big_limbs.release(aux.lo.load(Ordering::Relaxed) as u32);
        }
        if (bm & 4) != 0 {
            self.big_limbs.release(aux.tz.load(Ordering::Relaxed) as u32);
        }
        if (bm & 8) != 0 {
            self.big_limbs.release(aux.to.load(Ordering::Relaxed) as u32);
        }
        aux.memo_bucket.store(MEMO_UNINTERNED, Ordering::Relaxed);
        self.free_raw(idx);
    }

    // ---- Zero-overhead field accessors ----

    #[inline(always)]
    pub fn kind(&self, idx: u32) -> BitKind {
        match idx {
            BIT_EMPTY => BitKind::Empty,
            BIT_ZERO | BIT_ONE => BitKind::Lit,
            _ => BitKind::from_u32(self.hot[idx as usize].kind_flags.load(Ordering::Relaxed)),
        }
    }

    #[inline(always)]
    pub fn uid(&self, idx: u32) -> u64 {
        if idx < 3 {
            idx as u64
        } else {
            self.aux[idx as usize].uid.load(Ordering::Relaxed)
        }
    }

    #[inline(always)]
    pub fn height(&self, idx: u32) -> u16 {
        match idx {
            BIT_EMPTY => 0,
            BIT_ZERO | BIT_ONE => 1,
            _ => (self.hot[idx as usize].kind_flags.load(Ordering::Relaxed) >> 16) as u16,
        }
    }

    /// Number of consecutive internal (`Cat`/`DequeCons`/`DequeSnoc`) left-child edges below `idx`
    /// (packed into spare upper 16 bits of `L1BitAuxSlot.big_mask`, ZERO byte increase!).
    #[inline(always)]
    pub fn left_depth(&self, idx: u32) -> u16 {
        if idx < 3 {
            0
        } else {
            (self.aux[idx as usize].big_mask.load(Ordering::Relaxed) >> 16) as u16
        }
    }

    /// Read-only lock-free lookup of a ready binary-lifting jump header `(block_idx, levels)`.
    #[inline(always)]
    pub fn try_binary_lift_header(&self, idx: u32) -> Option<(u32, usize)> {
        if idx < 3 {
            return None;
        }
        let jh = &self.spine_jumps[idx as usize];
        let st = jh.state_levels.load(Ordering::Acquire);
        if (st & 0xFF) == 3 {
            let levels = ((st >> 8) & 0xFF) as usize;
            let bidx = jh.block_idx.load(Ordering::Relaxed);
            if bidx != 0 && levels > 0 {
                return Some((bidx, levels));
            }
        }
        None
    }

    /// Reads binary-lifting level `k` (`1 <= k <= levels`, jump of `2^k` left-spine steps) -> `(tgt, rs)`.
    #[inline(always)]
    pub fn binary_lift_entry(&self, block_idx: u32, level_1based: usize) -> (u32, u32) {
        let raw = self.jump_blocks.blocks[block_idx as usize].entries[level_1based - 1]
            .load(Ordering::Relaxed);
        (raw as u32, (raw >> 32) as u32)
    }

    /// Read-only lock-free lookup of level `k` (`1 <= k <= 15`) on node `idx`.
    #[inline(always)]
    pub fn try_binary_lift_level(&self, idx: u32, level_1based: usize) -> Option<(u32, u32)> {
        let (bidx, levels) = self.try_binary_lift_header(idx)?;
        if level_1based >= 1 && level_1based <= levels {
            Some(self.binary_lift_entry(bidx, level_1based))
        } else {
            None
        }
    }

    #[inline(always)]
    pub fn buf_len(&self, idx: u32) -> u8 {
        match idx {
            BIT_EMPTY => 0,
            BIT_ZERO | BIT_ONE => 1,
            _ => ((self.hot[idx as usize].kind_flags.load(Ordering::Relaxed) >> 4) & 0xFF) as u8,
        }
    }

    #[inline(always)]
    pub fn is_all_zeros(&self, idx: u32) -> bool {
        match idx {
            BIT_EMPTY | BIT_ZERO => true,
            BIT_ONE => false,
            _ => (self.hot[idx as usize].kind_flags.load(Ordering::Relaxed) & BIT_FLAG_ALL_ZEROS) != 0,
        }
    }

    #[inline(always)]
    pub fn is_all_ones(&self, idx: u32) -> bool {
        match idx {
            BIT_EMPTY | BIT_ONE => true,
            BIT_ZERO => false,
            _ => (self.hot[idx as usize].kind_flags.load(Ordering::Relaxed) & BIT_FLAG_ALL_ONES) != 0,
        }
    }

    #[inline(always)]
    pub fn left(&self, idx: u32) -> u32 {
        self.hot[idx as usize].left_idx.load(Ordering::Relaxed)
    }

    #[inline(always)]
    pub fn right(&self, idx: u32) -> u32 {
        self.hot[idx as usize].right_idx.load(Ordering::Relaxed)
    }

    #[inline(always)]
    pub fn length(&self, idx: u32) -> FlatLen {
        match idx {
            BIT_EMPTY => FlatLen::ZERO,
            BIT_ZERO | BIT_ONE => FlatLen::ONE,
            _ => {
                let s = &self.hot[idx as usize];
                let kf = s.kind_flags.load(Ordering::Relaxed);
                if (kf & BIT_FLAG_BIG_LEN) != 0 {
                    self.big_limbs.load_len(s.len_lo.load(Ordering::Relaxed) as u32)
                } else {
                    FlatLen::from_u128_parts(
                        s.len_lo.load(Ordering::Relaxed),
                        s.len_hi.load(Ordering::Relaxed),
                    )
                }
            }
        }
    }

    #[inline(always)]
    pub fn rep_count(&self, idx: u32) -> FlatLen {
        let s = &self.hot[idx as usize];
        let kf = s.kind_flags.load(Ordering::Relaxed);
        let raw = s.val_or_cnt.load(Ordering::Relaxed);
        if (kf & BIT_FLAG_BIG_COUNT) != 0 {
            self.big_limbs.load_len(raw as u32)
        } else {
            FlatLen::from_u64(raw)
        }
    }

    #[inline(always)]
    pub fn h1(&self, idx: u32) -> u64 {
        match idx {
            BIT_EMPTY => 0,
            BIT_ZERO => 1,
            BIT_ONE => 2,
            _ => self.hot[idx as usize].h1.load(Ordering::Relaxed),
        }
    }

    #[inline(always)]
    pub fn h2(&self, idx: u32) -> u64 {
        match idx {
            BIT_EMPTY => 0,
            BIT_ZERO => 1,
            BIT_ONE => 2,
            _ => self.hot[idx as usize].h2.load(Ordering::Relaxed),
        }
    }

    #[inline(always)]
    pub fn p1(&self, idx: u32) -> u64 {
        match idx {
            BIT_EMPTY => 1,
            BIT_ZERO | BIT_ONE => SMALL_POW_B1[1],
            _ => self.aux[idx as usize].p1.load(Ordering::Relaxed),
        }
    }

    #[inline(always)]
    pub fn p2(&self, idx: u32) -> u64 {
        match idx {
            BIT_EMPTY => 1,
            BIT_ZERO | BIT_ONE => SMALL_POW_B2[1],
            _ => self.aux[idx as usize].p2.load(Ordering::Relaxed),
        }
    }

    #[inline(always)]
    pub fn head64(&self, idx: u32) -> u64 {
        match idx {
            BIT_EMPTY | BIT_ZERO => 0,
            BIT_ONE => 1u64 << 63,
            _ => self.hot[idx as usize].head64.load(Ordering::Relaxed),
        }
    }

    #[inline(always)]
    pub fn lit_or_head_val(&self, idx: u32) -> u64 {
        self.head64(idx) & mask_high_bits(self.buf_len(idx))
    }

    #[inline(always)]
    pub fn tail_val(&self, idx: u32) -> u64 {
        self.hot[idx as usize].val_or_cnt.load(Ordering::Relaxed)
    }

    #[inline(always)]
    pub fn lead_zeros_ge_u32(&self, idx: u32, need: u32) -> bool {
        if need == 0 {
            return true;
        }
        match idx {
            BIT_EMPTY | BIT_ONE => false,
            BIT_ZERO => need <= 1,
            _ => {
                let a = &self.aux[idx as usize];
                if (a.big_mask.load(Ordering::Relaxed) & 1) != 0 {
                    true
                } else {
                    a.lz.load(Ordering::Relaxed) >= (need as u64)
                }
            }
        }
    }

    #[inline(always)]
    pub fn lead_zeros(&self, idx: u32) -> FlatLen {
        match idx {
            BIT_EMPTY | BIT_ONE => FlatLen::ZERO,
            BIT_ZERO => FlatLen::ONE,
            _ => {
                let a = &self.aux[idx as usize];
                let raw = a.lz.load(Ordering::Relaxed);
                if (a.big_mask.load(Ordering::Relaxed) & 1) != 0 {
                    self.big_limbs.load_len(raw as u32)
                } else {
                    FlatLen::from_u64(raw)
                }
            }
        }
    }

    #[inline(always)]
    pub fn lead_ones(&self, idx: u32) -> FlatLen {
        match idx {
            BIT_EMPTY | BIT_ZERO => FlatLen::ZERO,
            BIT_ONE => FlatLen::ONE,
            _ => {
                let a = &self.aux[idx as usize];
                let raw = a.lo.load(Ordering::Relaxed);
                if (a.big_mask.load(Ordering::Relaxed) & 2) != 0 {
                    self.big_limbs.load_len(raw as u32)
                } else {
                    FlatLen::from_u64(raw)
                }
            }
        }
    }

    #[inline(always)]
    pub fn trail_zeros(&self, idx: u32) -> FlatLen {
        match idx {
            BIT_EMPTY | BIT_ONE => FlatLen::ZERO,
            BIT_ZERO => FlatLen::ONE,
            _ => {
                let a = &self.aux[idx as usize];
                let raw = a.tz.load(Ordering::Relaxed);
                if (a.big_mask.load(Ordering::Relaxed) & 4) != 0 {
                    self.big_limbs.load_len(raw as u32)
                } else {
                    FlatLen::from_u64(raw)
                }
            }
        }
    }

    #[inline(always)]
    pub fn trail_ones(&self, idx: u32) -> FlatLen {
        match idx {
            BIT_EMPTY | BIT_ZERO => FlatLen::ZERO,
            BIT_ONE => FlatLen::ONE,
            _ => {
                let a = &self.aux[idx as usize];
                let raw = a.to.load(Ordering::Relaxed);
                if (a.big_mask.load(Ordering::Relaxed) & 8) != 0 {
                    self.big_limbs.load_len(raw as u32)
                } else {
                    FlatLen::from_u64(raw)
                }
            }
        }
    }

    // ---- Deterministic structural intern key hashing & matching ----

    #[inline]
    fn key_hash(
        kind: BitKind,
        left_idx: u32,
        right_idx: u32,
        val: u64,
        buf_len: u8,
        len_or_cnt: &FlatLen,
    ) -> u64 {
        match kind {
            BitKind::Lit => mix64(0x1111_0000 ^ val ^ ((buf_len as u64) << 56)),
            BitKind::Zeros => mix64(0x2222_0000 ^ len_or_cnt.hash64()),
            BitKind::Rep => {
                mix64(0x3333_0000 ^ ((left_idx as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)) ^ len_or_cnt.hash64())
            }
            BitKind::HeadBuf => {
                mix64(0x4444_0000 ^ val ^ ((buf_len as u64) << 56) ^ ((right_idx as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)))
            }
            BitKind::TailBuf => {
                mix64(0x5555_0000 ^ ((left_idx as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)) ^ val ^ ((buf_len as u64) << 56))
            }
            BitKind::Cat | BitKind::DequeCons | BitKind::DequeSnoc => {
                mix64(((kind as u64) << 56) ^ ((left_idx as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)) ^ (right_idx as u64))
            }
            BitKind::Empty => 0,
        }
    }

    fn compute_slot_hash(&self, idx: u32) -> u64 {
        let k = self.kind(idx);
        match k {
            BitKind::Lit => Self::key_hash(k, 0, 0, self.head64(idx), self.buf_len(idx), &FlatLen::ZERO),
            BitKind::Zeros => {
                let ln = self.length(idx);
                Self::key_hash(k, 0, 0, 0, 0, &ln)
            }
            BitKind::Rep => {
                let cnt = self.rep_count(idx);
                Self::key_hash(k, self.left(idx), 0, 0, 0, &cnt)
            }
            BitKind::HeadBuf => {
                Self::key_hash(k, 0, self.right(idx), self.lit_or_head_val(idx), self.buf_len(idx), &FlatLen::ZERO)
            }
            BitKind::TailBuf => {
                Self::key_hash(k, self.left(idx), 0, self.tail_val(idx), self.buf_len(idx), &FlatLen::ZERO)
            }
            BitKind::Cat | BitKind::DequeCons | BitKind::DequeSnoc => {
                Self::key_hash(k, self.left(idx), self.right(idx), 0, 0, &FlatLen::ZERO)
            }
            BitKind::Empty => 0,
        }
    }

    #[inline]
    fn slot_matches_key(
        &self,
        idx: u32,
        kind: BitKind,
        left_idx: u32,
        right_idx: u32,
        val: u64,
        buf_len: u8,
        len_or_cnt: &FlatLen,
    ) -> bool {
        if self.kind(idx) != kind {
            return false;
        }
        match kind {
            BitKind::Lit => self.buf_len(idx) == buf_len && self.head64(idx) == val,
            BitKind::Zeros => &self.length(idx) == len_or_cnt,
            BitKind::Rep => self.left(idx) == left_idx && &self.rep_count(idx) == len_or_cnt,
            BitKind::HeadBuf => {
                self.right(idx) == right_idx
                    && self.buf_len(idx) == buf_len
                    && self.lit_or_head_val(idx) == val
            }
            BitKind::TailBuf => {
                self.left(idx) == left_idx
                    && self.buf_len(idx) == buf_len
                    && self.tail_val(idx) == val
            }
            BitKind::Cat | BitKind::DequeCons | BitKind::DequeSnoc => {
                self.left(idx) == left_idx && self.right(idx) == right_idx
            }
            BitKind::Empty => true,
        }
    }
}

// =============================================================================
// Helper: `lit_stats_msb` & `within_trail`
// =============================================================================

#[inline]
pub fn lit_stats_msb(bits: u64, len: u8) -> (u64, u64, u64, u64, u64, u64, u64, u64) {
    if len == 0 {
        return (0, 0, 0, 0, 0, 0, 1, 1);
    }
    let l = len as u64;
    let mask = mask_high_bits(len);
    let b = bits & mask;
    let p1 = SMALL_POW_B1[len as usize];
    let p2 = SMALL_POW_B2[len as usize];
    let lz = (b.leading_zeros() as u64).min(l);
    let lo = ((!b).leading_zeros() as u64).min(l);
    let tz = if b == 0 {
        l
    } else {
        (b.trailing_zeros() as u64) - (64 - l)
    };
    let shifted = b >> (64 - len);
    let to = (!shifted).trailing_zeros().min(len as u32) as u64;
    let (h1, h2) = inline_hashes_msb(b, len);
    (lz, lo, tz, to, h1, h2, p1, p2)
}

#[inline(always)]
fn within_trail(pos: &FlatLen, total: &FlatLen, trail: &FlatLen) -> bool {
    if trail.is_zero() {
        return false;
    }
    if trail == total {
        return true;
    }
    if pos.is_zero() {
        return false;
    }
    let tb = total.bit_len();
    if pos.bit_len() + 1 < tb && trail.bit_len() + 1 < tb {
        return false;
    }
    &pos.add_ref(trail) >= total
}

// =============================================================================
// `BitCtx`: Zero-Heap Operations Context on Flat `BitSlabStore`
// =============================================================================

pub struct BitCtx<'a> {
    pub store: &'a BitSlabStore,
    pub stats: &'a mut LocalL1Stats,
    pub era: &'a mut FlatEraRing,
}

impl<'a> BitCtx<'a> {
    #[inline(always)]
    pub fn emit_era_bit(&mut self, b: u32) {
        self.era.push_bit(b);
    }

    #[inline(always)]
    pub fn release_pass(&mut self, p: PassIdx) {
        if let PassIdx::Move(b) = p {
            self.era.push_bit(b);
        }
    }

    #[inline(always)]
    pub fn take_pass(&mut self, p: PassIdx) -> u32 {
        match p {
            PassIdx::Move(b) => {
                if b >= 3 {
                    self.stats.linear_moves += 1;
                }
                b
            }
            PassIdx::Share(b) => self.store.retain(b),
        }
    }

    #[inline]
    fn lookup_intern(
        &mut self,
        hash: u64,
        kind: BitKind,
        left_idx: u32,
        right_idx: u32,
        val: u64,
        buf_len: u8,
        len_or_cnt: &FlatLen,
    ) -> Option<u32> {
        let store = self.store;
        let era = &mut *self.era;
        store.memo.lookup(hash, |sidx| {
            if !store.try_retain(sidx) {
                return MemoProbeMatch::Dead;
            }
            if store.slot_matches_key(sidx, kind, left_idx, right_idx, val, buf_len, len_or_cnt) {
                MemoProbeMatch::Hit(sidx)
            } else {
                era.push_bit(sidx);
                MemoProbeMatch::Mismatch
            }
        })
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn alloc_bit_interned(
        &mut self,
        kind: BitKind,
        length: FlatLen,
        height: u16,
        lz: FlatLen,
        lo: FlatLen,
        tz: FlatLen,
        to: FlatLen,
        h1: u64,
        h2: u64,
        p1: u64,
        p2: u64,
        head64: u64,
        val_or_cnt_u64: u64,
        rep_cnt: FlatLen,
        buf_len: u8,
        left_idx: u32,
        right_idx: u32,
        key_val: u64,
        key_len_or_cnt: &FlatLen,
    ) -> u32 {
        self.stats.l1_slot_touches += 2;
        if height > self.stats.max_bit_height {
            self.stats.max_bit_height = height;
        }
        let hash = BitSlabStore::key_hash(kind, left_idx, right_idx, key_val, buf_len, key_len_or_cnt);
        let is_st = self.store.single_thread.load(Ordering::Relaxed);
        let st_free_bucket = if is_st {
            let store = self.store;
            let era = &mut *self.era;
            match store.memo.lookup_or_free_st(hash, |sidx| {
                if !store.try_retain(sidx) {
                    return MemoProbeMatch::Dead;
                }
                if store.slot_matches_key(sidx, kind, left_idx, right_idx, key_val, buf_len, key_len_or_cnt) {
                    MemoProbeMatch::Hit(sidx)
                } else {
                    era.push_bit(sidx);
                    MemoProbeMatch::Mismatch
                }
            }) {
                Ok(hit) => {
                    self.era.push_bit(left_idx);
                    self.era.push_bit(right_idx);
                    return hit;
                }
                Err(free_b) => free_b,
            }
        } else {
            if let Some(hit) = self.lookup_intern(hash, kind, left_idx, right_idx, key_val, buf_len, key_len_or_cnt) {
                self.era.push_bit(left_idx);
                self.era.push_bit(right_idx);
                return hit;
            }
            MEMO_UNINTERNED
        };

        let idx = self.store.alloc_raw();
        let slot = &self.store.hot[idx as usize];
        let aux = &self.store.aux[idx as usize];

        let mut kf = (kind as u32) | ((buf_len as u32) << 4) | ((height as u32) << 16);
        if lz == length {
            kf |= BIT_FLAG_ALL_ZEROS;
        }
        if lo == length {
            kf |= BIT_FLAG_ALL_ONES;
        }
        if length.fits_u128() {
            let v = length.as_u128();
            slot.len_lo.store(v as u64, Ordering::Relaxed);
            slot.len_hi.store((v >> 64) as u64, Ordering::Relaxed);
        } else {
            kf |= BIT_FLAG_BIG_LEN;
            let bidx = self.store.big_limbs.store_len(&length);
            slot.len_lo.store(bidx as u64, Ordering::Relaxed);
            slot.len_hi.store(0, Ordering::Relaxed);
        }
        if kind == BitKind::Rep {
            if rep_cnt.fits_u64() {
                slot.val_or_cnt.store(rep_cnt.as_u64(), Ordering::Relaxed);
            } else {
                kf |= BIT_FLAG_BIG_COUNT;
                let cidx = self.store.big_limbs.store_len(&rep_cnt);
                slot.val_or_cnt.store(cidx as u64, Ordering::Relaxed);
            }
        } else {
            slot.val_or_cnt.store(val_or_cnt_u64, Ordering::Relaxed);
        }

        slot.kind_flags.store(kf, Ordering::Relaxed);
        slot.left_idx.store(left_idx, Ordering::Relaxed);
        slot.right_idx.store(right_idx, Ordering::Relaxed);
        slot.h1.store(h1, Ordering::Relaxed);
        slot.h2.store(h2, Ordering::Relaxed);
        slot.head64.store(head64, Ordering::Relaxed);

        aux.p1.store(p1, Ordering::Relaxed);
        aux.p2.store(p2, Ordering::Relaxed);
        let mut bm = 0u32;
        if lz.fits_u64() {
            aux.lz.store(lz.as_u64(), Ordering::Relaxed);
        } else {
            bm |= 1;
            aux.lz.store(self.store.big_limbs.store_len(&lz) as u64, Ordering::Relaxed);
        }
        if lo.fits_u64() {
            aux.lo.store(lo.as_u64(), Ordering::Relaxed);
        } else {
            bm |= 2;
            aux.lo.store(self.store.big_limbs.store_len(&lo) as u64, Ordering::Relaxed);
        }
        if tz.fits_u64() {
            aux.tz.store(tz.as_u64(), Ordering::Relaxed);
        } else {
            bm |= 4;
            aux.tz.store(self.store.big_limbs.store_len(&tz) as u64, Ordering::Relaxed);
        }
        if to.fits_u64() {
            aux.to.store(to.as_u64(), Ordering::Relaxed);
        } else {
            bm |= 8;
            aux.to.store(self.store.big_limbs.store_len(&to) as u64, Ordering::Relaxed);
        }
        let ldepth: u16 = if kind.is_internal() {
            self.store.left_depth(left_idx).saturating_add(1)
        } else {
            0
        };
        aux.big_mask
            .store(bm | ((ldepth as u32) << 16), Ordering::Relaxed);
        aux.memo_bucket.store(MEMO_UNINTERNED, Ordering::Relaxed);
        let uid = if is_st {
            let u = self.store.next_uid.load(Ordering::Relaxed);
            self.store.next_uid.store(u + 1, Ordering::Relaxed);
            u
        } else {
            self.store.next_uid.fetch_add(1, Ordering::Relaxed)
        };
        aux.uid.store(uid, Ordering::Relaxed);
        // v0.8.5: `spine_jumps` starts zeroed and is ALWAYS cleared to 0 before `free_raw`
        // whenever `(state_levels & 0xFF) != 0` — zero cold cache-line writes on allocation!

        if is_st {
            slot.rc.store(1, Ordering::Relaxed);
            let bucket = self.store.memo.insert_direct_st(st_free_bucket, hash, idx);
            aux.memo_bucket.store(bucket, Ordering::Relaxed);
            return idx;
        }

        // Publish slot with Release before exposing via CTL_MEMO!
        slot.rc.store(1, Ordering::Release);

        let store = self.store;
        let era = &mut *self.era;
        match store.memo.insert_or_get(hash, idx, |sidx| {
            if !store.try_retain(sidx) {
                return MemoProbeMatch::Dead;
            }
            if store.slot_matches_key(sidx, kind, left_idx, right_idx, key_val, buf_len, key_len_or_cnt) {
                MemoProbeMatch::Hit(sidx)
            } else {
                era.push_bit(sidx);
                MemoProbeMatch::Mismatch
            }
        }) {
            Ok(bucket) => {
                aux.memo_bucket.store(bucket, Ordering::Release);
                idx
            }
            Err(winner) => {
                self.era.push_bit(idx);
                winner
            }
        }
    }

    // =========================================================================
    // Constructors: Lit, ZerosNode, Ones, Rep
    // =========================================================================

    pub fn mk_bit_lit_msb(&mut self, bits: u64, length: u8) -> u32 {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        if length == 0 {
            return BIT_EMPTY;
        }
        let b = bits & mask_high_bits(length);
        if length == 1 {
            return if (b >> 63) != 0 { BIT_ONE } else { BIT_ZERO };
        }
        let hash = BitSlabStore::key_hash(BitKind::Lit, 0, 0, b, length, &FlatLen::ZERO);
        if let Some(hit) = self.lookup_intern(hash, BitKind::Lit, 0, 0, b, length, &FlatLen::ZERO) {
            return hit;
        }
        let (lz, lo, tz, to, h1, h2, p1, p2) = lit_stats_msb(b, length);
        self.alloc_bit_interned(
            BitKind::Lit,
            FlatLen::from_u64(length as u64),
            1,
            FlatLen::from_u64(lz),
            FlatLen::from_u64(lo),
            FlatLen::from_u64(tz),
            FlatLen::from_u64(to),
            h1,
            h2,
            p1,
            p2,
            b,
            0,
            FlatLen::ZERO,
            length,
            0,
            0,
            b,
            &FlatLen::ZERO,
        )
    }

    pub fn mk_bit_zeros(&mut self, k: &FlatLen) -> u32 {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        if k.is_zero() {
            return BIT_EMPTY;
        }
        if k.is_one() {
            return BIT_ZERO;
        }
        if k.fits_u64() && k.as_u64() <= LIT_MAX {
            return self.mk_bit_lit_msb(0, k.as_u64() as u8);
        }
        let hash = BitSlabStore::key_hash(BitKind::Zeros, 0, 0, 0, 0, k);
        if let Some(hit) = self.lookup_intern(hash, BitKind::Zeros, 0, 0, 0, 0, k) {
            return hit;
        }
        let (h1, h2, p1, p2) = zeros_hash_and_pow_len(k);
        self.alloc_bit_interned(
            BitKind::Zeros,
            *k,
            1,
            *k,
            FlatLen::ZERO,
            *k,
            FlatLen::ZERO,
            h1,
            h2,
            p1,
            p2,
            0,
            0,
            FlatLen::ZERO,
            0,
            0,
            0,
            0,
            k,
        )
    }

    pub fn mk_bit_ones(&mut self, k: &FlatLen) -> u32 {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        if k.is_zero() {
            return BIT_EMPTY;
        }
        if k.is_one() {
            return BIT_ONE;
        }
        if k.fits_u64() && k.as_u64() <= LIT_MAX {
            let l = k.as_u64() as u8;
            return self.mk_bit_lit_msb(mask_high_bits(l), l);
        }
        let hash = BitSlabStore::key_hash(BitKind::Rep, BIT_ONE, 0, 0, 0, k);
        if let Some(hit) = self.lookup_intern(hash, BitKind::Rep, BIT_ONE, 0, 0, 0, k) {
            return hit;
        }
        let (h1, h2, p1, p2) = ones_hash_and_pow_len(k);
        self.alloc_bit_interned(
            BitKind::Rep,
            *k,
            1,
            FlatLen::ZERO,
            *k,
            FlatLen::ZERO,
            *k,
            h1,
            h2,
            p1,
            p2,
            !0u64,
            0,
            *k,
            0,
            BIT_ONE,
            0,
            0,
            k,
        )
    }

    pub fn mk_bit_repeat(&mut self, base: PassIdx, count: FlatLen) -> u32 {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        let b_idx = base.idx();
        if count.is_zero() || b_idx == BIT_EMPTY {
            self.release_pass(base);
            return BIT_EMPTY;
        }
        if count.is_one() {
            return self.take_pass(base);
        }
        if self.store.is_all_zeros(b_idx) {
            let tot = self.store.length(b_idx).mul_ref(&count);
            self.release_pass(base);
            return self.mk_bit_zeros(&tot);
        }
        if self.store.is_all_ones(b_idx) {
            let tot = self.store.length(b_idx).mul_ref(&count);
            self.release_pass(base);
            return self.mk_bit_ones(&tot);
        }
        if self.store.kind(b_idx) == BitKind::Rep {
            let inner_base = self.store.retain(self.store.left(b_idx));
            let inner_cnt = self.store.rep_count(b_idx);
            self.release_pass(base);
            return self.mk_bit_repeat(PassIdx::Move(inner_base), inner_cnt.mul_ref(&count));
        }
        let owned_in = self.take_pass(base);
        let owned_base = self.flush_to_spine(owned_in);
        let bl = self.store.length(owned_base);
        let tot = bl.mul_ref(&count);
        if tot.fits_u64() && tot.as_u64() <= LIT_MAX {
            let bl8 = bl.as_u64() as u8;
            let unit = self.bit_get_range64(owned_base, &FlatLen::ZERO, bl8);
            let cnt_u = count.as_u64();
            let mut tiled = 0u64;
            let mut filled = 0u8;
            for _ in 0..cnt_u {
                tiled |= unit >> filled;
                filled += bl8;
            }
            self.emit_era_bit(owned_base);
            return self.mk_bit_lit_msb(tiled, tot.as_u64() as u8);
        }
        let hash = BitSlabStore::key_hash(BitKind::Rep, owned_base, 0, 0, 0, &count);
        if let Some(hit) = self.lookup_intern(hash, BitKind::Rep, owned_base, 0, 0, 0, &count) {
            self.emit_era_bit(owned_base);
            return hit;
        }
        let lz = self.store.lead_zeros(owned_base);
        let lo = self.store.lead_ones(owned_base);
        let tz = self.store.trail_zeros(owned_base);
        let to = self.store.trail_ones(owned_base);
        let r1 = self.store.p1(owned_base);
        let r2 = self.store.p2(owned_base);
        let h1 = mul_mod_p1(self.store.h1(owned_base), geom_sum_mod_p1_len(r1, &count));
        let h2 = mul_mod_p2(self.store.h2(owned_base), geom_sum_mod_p2_len(r2, &count));
        let p1 = pow_mod_p1_len(r1, &count);
        let p2 = pow_mod_p2_len(r2, &count);
        let head64 = if bl >= FlatLen::from_u64(64) {
            self.store.head64(owned_base)
        } else {
            let bl8 = bl.as_u64() as u8;
            let bh = self.store.head64(owned_base);
            let mut tiled = 0u64;
            let mut filled = 0u8;
            let mut rem_c = count.saturating_u64();
            while filled < 64 && rem_c > 0 {
                tiled |= bh >> filled;
                filled = filled.saturating_add(bl8);
                rem_c -= 1;
            }
            tiled
        };
        self.alloc_bit_interned(
            BitKind::Rep,
            tot,
            1,
            lz,
            lo,
            tz,
            to,
            h1,
            h2,
            p1,
            p2,
            head64,
            0,
            count,
            0,
            owned_base,
            0,
            0,
            &count,
        )
    }

    // =========================================================================
    // Symmetric Persistent Two-Ended Carry Deque (`HeadBuf`/`TailBuf`/`DequeCons`/`DequeSnoc`)
    // =========================================================================

    fn mk_head_buf(&mut self, head_bits: u64, head_len: u8, tail: u32) -> u32 {
        debug_assert!((1..=64).contains(&head_len));
        debug_assert!(tail != BIT_EMPTY && self.store.kind(tail) != BitKind::HeadBuf);
        let hb = head_bits & mask_high_bits(head_len);
        let hl = FlatLen::from_u64(head_len as u64);
        let t_len = self.store.length(tail);
        let tot = hl.add_ref(&t_len);
        if tot.fits_u64() && tot.as_u64() <= LIT_MAX {
            let tl = t_len.as_u64() as u8;
            let tb = self.bit_get_range64(tail, &FlatLen::ZERO, tl);
            self.emit_era_bit(tail);
            return self.mk_bit_lit_msb(hb | (tb >> head_len), tot.as_u64() as u8);
        }
        if hb == 0 && self.store.is_all_zeros(tail) {
            self.emit_era_bit(tail);
            return self.mk_bit_zeros(&tot);
        }
        if hb == mask_high_bits(head_len) && self.store.is_all_ones(tail) {
            self.emit_era_bit(tail);
            return self.mk_bit_ones(&tot);
        }
        let hash = BitSlabStore::key_hash(BitKind::HeadBuf, 0, tail, hb, head_len, &FlatLen::ZERO);
        if let Some(hit) = self.lookup_intern(hash, BitKind::HeadBuf, 0, tail, hb, head_len, &FlatLen::ZERO) {
            self.emit_era_bit(tail);
            return hit;
        }
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        let (hlz, hlo, htz, hto, hh1, hh2, hp1, hp2) = lit_stats_msb(hb, head_len);
        let nlz = if hlz == (head_len as u64) {
            hl.add_ref(&self.store.lead_zeros(tail))
        } else {
            FlatLen::from_u64(hlz)
        };
        let nlo = if hlo == (head_len as u64) {
            hl.add_ref(&self.store.lead_ones(tail))
        } else {
            FlatLen::from_u64(hlo)
        };
        let ntz = if self.store.is_all_zeros(tail) {
            t_len.add_ref(&FlatLen::from_u64(htz))
        } else {
            self.store.trail_zeros(tail)
        };
        let nto = if self.store.is_all_ones(tail) {
            t_len.add_ref(&FlatLen::from_u64(hto))
        } else {
            self.store.trail_ones(tail)
        };
        let tp1 = self.store.p1(tail);
        let tp2 = self.store.p2(tail);
        let nh1 = add_mod_p1(mul_mod_p1(hh1, tp1), self.store.h1(tail));
        let nh2 = add_mod_p2(mul_mod_p2(hh2, tp2), self.store.h2(tail));
        let np1 = mul_mod_p1(hp1, tp1);
        let np2 = mul_mod_p2(hp2, tp2);
        let head64 = if head_len == 64 {
            hb
        } else {
            hb | (self.store.head64(tail) >> head_len)
        };
        let nh = self.store.height(tail);
        self.alloc_bit_interned(
            BitKind::HeadBuf,
            tot,
            nh,
            nlz,
            nlo,
            ntz,
            nto,
            nh1,
            nh2,
            np1,
            np2,
            head64,
            0,
            FlatLen::ZERO,
            head_len,
            0,
            tail,
            hb,
            &FlatLen::ZERO,
        )
    }

    fn mk_tail_buf(&mut self, init: u32, tail_bits: u64, tail_len: u8) -> u32 {
        debug_assert!((1..=64).contains(&tail_len));
        debug_assert!(init != BIT_EMPTY && !self.store.kind(init).is_buf());
        let tb = tail_bits & mask_high_bits(tail_len);
        let tl = FlatLen::from_u64(tail_len as u64);
        let i_len = self.store.length(init);
        let tot = i_len.add_ref(&tl);
        if tot.fits_u64() && tot.as_u64() <= LIT_MAX {
            let il = i_len.as_u64() as u8;
            let ib = self.bit_get_range64(init, &FlatLen::ZERO, il);
            self.emit_era_bit(init);
            return self.mk_bit_lit_msb(ib | (tb >> il), tot.as_u64() as u8);
        }
        if tb == 0 && self.store.is_all_zeros(init) {
            self.emit_era_bit(init);
            return self.mk_bit_zeros(&tot);
        }
        if tb == mask_high_bits(tail_len) && self.store.is_all_ones(init) {
            self.emit_era_bit(init);
            return self.mk_bit_ones(&tot);
        }
        let hash = BitSlabStore::key_hash(BitKind::TailBuf, init, 0, tb, tail_len, &FlatLen::ZERO);
        if let Some(hit) = self.lookup_intern(hash, BitKind::TailBuf, init, 0, tb, tail_len, &FlatLen::ZERO) {
            self.emit_era_bit(init);
            return hit;
        }
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        let (tlz, tlo, ttz, tto, th1, th2, tp1, tp2) = lit_stats_msb(tb, tail_len);
        let nlz = if self.store.is_all_zeros(init) {
            i_len.add_ref(&FlatLen::from_u64(tlz))
        } else {
            self.store.lead_zeros(init)
        };
        let nlo = if self.store.is_all_ones(init) {
            i_len.add_ref(&FlatLen::from_u64(tlo))
        } else {
            self.store.lead_ones(init)
        };
        let ntz = if ttz == (tail_len as u64) {
            tl.add_ref(&self.store.trail_zeros(init))
        } else {
            FlatLen::from_u64(ttz)
        };
        let nto = if tto == (tail_len as u64) {
            tl.add_ref(&self.store.trail_ones(init))
        } else {
            FlatLen::from_u64(tto)
        };
        let nh1 = add_mod_p1(mul_mod_p1(self.store.h1(init), tp1), th1);
        let nh2 = add_mod_p2(mul_mod_p2(self.store.h2(init), tp2), th2);
        let np1 = mul_mod_p1(self.store.p1(init), tp1);
        let np2 = mul_mod_p2(self.store.p2(init), tp2);
        let head64 = if i_len >= FlatLen::from_u64(64) {
            self.store.head64(init)
        } else {
            let il8 = i_len.as_u64() as u8;
            self.store.head64(init) | (tb >> il8)
        };
        let nh = self.store.height(init);
        self.alloc_bit_interned(
            BitKind::TailBuf,
            tot,
            nh,
            nlz,
            nlo,
            ntz,
            nto,
            nh1,
            nh2,
            np1,
            np2,
            head64,
            tb,
            FlatLen::ZERO,
            tail_len,
            init,
            0,
            tb,
            &FlatLen::ZERO,
        )
    }

    fn mk_cat_kind(&mut self, a: u32, b: u32, kind: BitKind) -> u32 {
        debug_assert!(a != BIT_EMPTY && b != BIT_EMPTY);
        let la = self.store.length(a);
        let lb = self.store.length(b);
        let tot = la.add_ref(&lb);
        if tot.fits_u64() && tot.as_u64() <= LIT_MAX {
            let la8 = la.as_u64() as u8;
            let lb8 = lb.as_u64() as u8;
            let ba = self.bit_get_range64(a, &FlatLen::ZERO, la8);
            let bb = self.bit_get_range64(b, &FlatLen::ZERO, lb8);
            self.emit_era_bit(a);
            self.emit_era_bit(b);
            return self.mk_bit_lit_msb(ba | (bb >> la8), la8 + lb8);
        }
        let hash = BitSlabStore::key_hash(kind, a, b, 0, 0, &FlatLen::ZERO);
        if let Some(hit) = self.lookup_intern(hash, kind, a, b, 0, 0, &FlatLen::ZERO) {
            self.emit_era_bit(a);
            self.emit_era_bit(b);
            return hit;
        }
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        let nh = self.store.height(a).max(self.store.height(b)).saturating_add(1);
        let nlz = if self.store.is_all_zeros(a) {
            la.add_ref(&self.store.lead_zeros(b))
        } else {
            self.store.lead_zeros(a)
        };
        let nlo = if self.store.is_all_ones(a) {
            la.add_ref(&self.store.lead_ones(b))
        } else {
            self.store.lead_ones(a)
        };
        let ntz = if self.store.is_all_zeros(b) {
            lb.add_ref(&self.store.trail_zeros(a))
        } else {
            self.store.trail_zeros(b)
        };
        let nto = if self.store.is_all_ones(b) {
            lb.add_ref(&self.store.trail_ones(a))
        } else {
            self.store.trail_ones(b)
        };
        let bp1 = self.store.p1(b);
        let bp2 = self.store.p2(b);
        let nh1 = add_mod_p1(mul_mod_p1(self.store.h1(a), bp1), self.store.h1(b));
        let nh2 = add_mod_p2(mul_mod_p2(self.store.h2(a), bp2), self.store.h2(b));
        let np1 = mul_mod_p1(self.store.p1(a), bp1);
        let np2 = mul_mod_p2(self.store.p2(a), bp2);
        let head64 = if la >= FlatLen::from_u64(64) {
            self.store.head64(a)
        } else {
            let la8 = la.as_u64() as u8;
            self.store.head64(a) | (self.store.head64(b) >> la8)
        };
        self.alloc_bit_interned(
            kind,
            tot,
            nh,
            nlz,
            nlo,
            ntz,
            nto,
            nh1,
            nh2,
            np1,
            np2,
            head64,
            0,
            FlatLen::ZERO,
            0,
            a,
            b,
            0,
            &FlatLen::ZERO,
        )
    }

    fn flush_to_spine(&mut self, n: u32) -> u32 {
        let k = self.store.kind(n);
        if k == BitKind::HeadBuf {
            let hb = self.store.lit_or_head_val(n);
            let hlen = self.store.buf_len(n);
            let tail = self.store.retain(self.store.right(n));
            self.emit_era_bit(n);
            let spine = self.flush_to_spine(tail);
            let chunk = self.mk_bit_lit_msb(hb, hlen);
            return self.deque_push_front(chunk, spine);
        }
        if k == BitKind::TailBuf {
            let init = self.store.retain(self.store.left(n));
            let tb = self.store.tail_val(n);
            let tlen = self.store.buf_len(n);
            self.emit_era_bit(n);
            let chunk = self.mk_bit_lit_msb(tb, tlen);
            return self.deque_push_back(init, chunk);
        }
        n
    }

    fn deque_push_front(&mut self, mut chunk: u32, mut tail: u32) -> u32 {
        if self.store.kind(tail).is_buf() {
            tail = self.flush_to_spine(tail);
        }
        while self.store.kind(tail) == BitKind::DequeCons {
            let hc = self.store.height(chunk);
            let fl = self.store.left(tail);
            let hf = self.store.height(fl);
            if hc == hf || hc == hf + 1 {
                let f = self.store.retain(fl);
                let back = self.store.retain(self.store.right(tail));
                self.emit_era_bit(tail);
                chunk = self.mk_cat_kind(chunk, f, BitKind::Cat);
                tail = back;
            } else {
                break;
            }
        }
        let hc = self.store.height(chunk) as i32;
        let ht = self.store.height(tail) as i32;
        if hc + 1 < ht {
            self.mk_cat_kind(chunk, tail, BitKind::DequeCons)
        } else if hc <= ht + 1 {
            self.mk_cat_kind(chunk, tail, BitKind::Cat)
        } else {
            self.mk_cat_kind(chunk, tail, BitKind::DequeSnoc)
        }
    }

    fn deque_push_back(&mut self, mut init: u32, mut chunk: u32) -> u32 {
        if self.store.kind(init).is_buf() {
            init = self.flush_to_spine(init);
        }
        while self.store.kind(init) == BitKind::DequeSnoc {
            let hc = self.store.height(chunk);
            let fr = self.store.right(init);
            let hb = self.store.height(fr);
            if hc == hb || hc == hb + 1 {
                let prev = self.store.retain(self.store.left(init));
                let back = self.store.retain(fr);
                self.emit_era_bit(init);
                chunk = self.mk_cat_kind(back, chunk, BitKind::Cat);
                init = prev;
            } else {
                break;
            }
        }
        let hi = self.store.height(init) as i32;
        let hc = self.store.height(chunk) as i32;
        if hc + 1 < hi {
            self.mk_cat_kind(init, chunk, BitKind::DequeSnoc)
        } else if hc <= hi + 1 {
            self.mk_cat_kind(init, chunk, BitKind::Cat)
        } else {
            self.mk_cat_kind(init, chunk, BitKind::DequeCons)
        }
    }

    fn prepend_bits_owned(&mut self, bits: u64, len: u8, target: u32) -> u32 {
        let b = bits & mask_high_bits(len);
        if self.store.kind(target) == BitKind::HeadBuf {
            let hb = self.store.lit_or_head_val(target);
            let hlen = self.store.buf_len(target);
            let tail = self.store.retain(self.store.right(target));
            self.emit_era_bit(target);
            let tot = (len as u16) + (hlen as u16);
            if tot <= 64 {
                self.stats.deque_head_hits += 1;
                return self.mk_head_buf(b | (hb >> len), tot as u8, tail);
            }
            let bot_len = (tot / 2).min(64) as u8;
            let top_len = (tot as u8) - bot_len;
            let (top_bits, bot_bits) = if top_len <= len {
                let top = b & mask_high_bits(top_len);
                let rem_from_b = len - top_len;
                let bot = if rem_from_b == 0 {
                    hb
                } else {
                    (b << top_len) | (hb >> rem_from_b)
                };
                (top, bot & mask_high_bits(bot_len))
            } else {
                let take_from_hb = top_len - len;
                let top = b | ((hb & mask_high_bits(take_from_hb)) >> len);
                let bot = (hb << take_from_hb) & mask_high_bits(bot_len);
                (top, bot)
            };
            let bot_chunk = self.mk_bit_lit_msb(bot_bits, bot_len);
            let new_tail = if self.store.kind(tail) == BitKind::TailBuf {
                let init = self.store.retain(self.store.left(tail));
                let tb = self.store.tail_val(tail);
                let tlen = self.store.buf_len(tail);
                self.emit_era_bit(tail);
                let new_init = self.deque_push_front(bot_chunk, init);
                self.mk_tail_buf(new_init, tb, tlen)
            } else {
                self.deque_push_front(bot_chunk, tail)
            };
            return self.mk_head_buf(top_bits, top_len, new_tail);
        }
        self.stats.deque_head_hits += 1;
        self.mk_head_buf(b, len, target)
    }

    fn append_bits_owned(&mut self, target: u32, bits: u64, len: u8) -> u32 {
        let b = bits & mask_high_bits(len);
        let tk = self.store.kind(target);
        if tk == BitKind::HeadBuf {
            let hb = self.store.lit_or_head_val(target);
            let hlen = self.store.buf_len(target);
            let tail = self.store.retain(self.store.right(target));
            self.emit_era_bit(target);
            let nt = self.append_bits_owned(tail, b, len);
            return self.mk_head_buf(hb, hlen, nt);
        }
        if tk == BitKind::TailBuf {
            let init = self.store.retain(self.store.left(target));
            let tb = self.store.tail_val(target);
            let tlen = self.store.buf_len(target);
            self.emit_era_bit(target);
            let tot = (tlen as u16) + (len as u16);
            if tot <= 64 {
                self.stats.deque_head_hits += 1;
                return self.mk_tail_buf(init, tb | (b >> tlen), tot as u8);
            }
            let top_len = (tot / 2).min(64) as u8;
            let bot_len = (tot as u8) - top_len;
            let (top_bits, bot_bits) = if top_len <= tlen {
                let top = tb & mask_high_bits(top_len);
                let rem_tb = tlen - top_len;
                let bot = if rem_tb == 0 {
                    b
                } else {
                    (tb << top_len) | (b >> rem_tb)
                };
                (top, bot & mask_high_bits(bot_len))
            } else {
                let take_from_b = top_len - tlen;
                let top = tb | ((b & mask_high_bits(take_from_b)) >> tlen);
                let bot = (b << take_from_b) & mask_high_bits(bot_len);
                (top, bot)
            };
            let top_chunk = self.mk_bit_lit_msb(top_bits, top_len);
            let new_init = self.deque_push_back(init, top_chunk);
            return self.mk_tail_buf(new_init, bot_bits, bot_len);
        }
        self.stats.deque_head_hits += 1;
        self.mk_tail_buf(target, b, len)
    }

    fn cat_spine_nonempty(&mut self, a: u32, b: u32) -> u32 {
        let la = self.store.length(a);
        let lb = self.store.length(b);
        let tot = la.add_ref(&lb);
        if tot.fits_u64() && tot.as_u64() <= LIT_MAX {
            let la8 = la.as_u64() as u8;
            let lb8 = lb.as_u64() as u8;
            let ba = self.bit_get_range64(a, &FlatLen::ZERO, la8);
            let bb = self.bit_get_range64(b, &FlatLen::ZERO, lb8);
            self.emit_era_bit(a);
            self.emit_era_bit(b);
            return self.mk_bit_lit_msb(ba | (bb >> la8), la8 + lb8);
        }
        let ha = self.store.height(a);
        let hb = self.store.height(b);
        if ha == 1 && a == b {
            self.emit_era_bit(b);
            return self.mk_bit_repeat(PassIdx::Move(a), FlatLen::from_u64(2));
        }
        let ka = self.store.kind(a);
        let kb = self.store.kind(b);
        if ka == BitKind::Rep && kb == BitKind::Rep {
            let ab = self.store.left(a);
            let bb = self.store.left(b);
            if ab == bb {
                let base_c = self.store.retain(ab);
                let cnt = self.store.rep_count(a).add_ref(&self.store.rep_count(b));
                self.emit_era_bit(a);
                self.emit_era_bit(b);
                return self.mk_bit_repeat(PassIdx::Move(base_c), cnt);
            }
        } else if ka == BitKind::Rep && hb == 1 && self.store.left(a) == b {
            let cnt = self.store.rep_count(a).add_ref(&FlatLen::ONE);
            self.emit_era_bit(a);
            return self.mk_bit_repeat(PassIdx::Move(b), cnt);
        } else if kb == BitKind::Rep && ha == 1 && self.store.left(b) == a {
            let cnt = self.store.rep_count(b).add_ref(&FlatLen::ONE);
            self.emit_era_bit(b);
            return self.mk_bit_repeat(PassIdx::Move(a), cnt);
        }
        let hai = ha as i32;
        let hbi = hb as i32;
        if (-1..=1).contains(&(hai - hbi)) {
            return self.mk_cat_kind(a, b, BitKind::Cat);
        }
        if hai + 1 < hbi {
            self.deque_push_front(a, b)
        } else {
            self.deque_push_back(a, b)
        }
    }

    fn cat_owned(&mut self, a: u32, b: u32) -> u32 {
        if self.store.is_all_zeros(a) && self.store.is_all_zeros(b) {
            let tot = self.store.length(a).add_ref(&self.store.length(b));
            self.emit_era_bit(a);
            self.emit_era_bit(b);
            return self.mk_bit_zeros(&tot);
        }
        if self.store.is_all_ones(a) && self.store.is_all_ones(b) {
            let tot = self.store.length(a).add_ref(&self.store.length(b));
            self.emit_era_bit(a);
            self.emit_era_bit(b);
            return self.mk_bit_ones(&tot);
        }
        if self.store.kind(a) == BitKind::Lit {
            let la = self.store.length(a).as_u64() as u8;
            let ba = self.store.lit_or_head_val(a);
            self.emit_era_bit(a);
            return self.prepend_bits_owned(ba, la, b);
        }
        if self.store.kind(b) == BitKind::Lit {
            let lb = self.store.length(b).as_u64() as u8;
            let bb = self.store.lit_or_head_val(b);
            self.emit_era_bit(b);
            return self.append_bits_owned(a, bb, lb);
        }
        let (a_head, a_rest) = if self.store.kind(a) == BitKind::HeadBuf {
            let hb = self.store.lit_or_head_val(a);
            let hlen = self.store.buf_len(a);
            let tail = self.store.retain(self.store.right(a));
            self.emit_era_bit(a);
            (Some((hb, hlen)), tail)
        } else {
            (None, a)
        };
        let (a_spine, b_with_mid) = if self.store.kind(a_rest) == BitKind::TailBuf {
            let init = self.store.retain(self.store.left(a_rest));
            let tb = self.store.tail_val(a_rest);
            let tlen = self.store.buf_len(a_rest);
            self.emit_era_bit(a_rest);
            let b2 = self.prepend_bits_owned(tb, tlen, b);
            (init, b2)
        } else {
            (a_rest, b)
        };
        let (b_mid_head, b_after_head) = if self.store.kind(b_with_mid) == BitKind::HeadBuf {
            let hb = self.store.lit_or_head_val(b_with_mid);
            let hlen = self.store.buf_len(b_with_mid);
            let tail = self.store.retain(self.store.right(b_with_mid));
            self.emit_era_bit(b_with_mid);
            (Some((hb, hlen)), tail)
        } else {
            (None, b_with_mid)
        };
        let (b_spine_raw, b_tail) = if self.store.kind(b_after_head) == BitKind::TailBuf {
            let init = self.store.retain(self.store.left(b_after_head));
            let tb = self.store.tail_val(b_after_head);
            let tlen = self.store.buf_len(b_after_head);
            self.emit_era_bit(b_after_head);
            (init, Some((tb, tlen)))
        } else {
            (b_after_head, None)
        };
        let b_spine = if let Some((hb, hlen)) = b_mid_head {
            let chunk = self.mk_bit_lit_msb(hb, hlen);
            self.deque_push_front(chunk, b_spine_raw)
        } else {
            b_spine_raw
        };
        let mut combined = self.cat_spine_nonempty(a_spine, b_spine);
        if let Some((tb, tlen)) = b_tail {
            combined = self.mk_tail_buf(combined, tb, tlen);
        }
        if let Some((hb, hlen)) = a_head {
            combined = self.mk_head_buf(hb, hlen, combined);
        }
        combined
    }

    pub fn bit_cat(&mut self, a: PassIdx, b: PassIdx) -> u32 {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        let ai = a.idx();
        let bi = b.idx();
        if ai == BIT_EMPTY {
            self.release_pass(a);
            return self.take_pass(b);
        }
        if bi == BIT_EMPTY {
            self.release_pass(b);
            return self.take_pass(a);
        }
        if self.store.is_all_zeros(ai) && self.store.is_all_zeros(bi) {
            let tot = self.store.length(ai).add_ref(&self.store.length(bi));
            self.release_pass(a);
            self.release_pass(b);
            return self.mk_bit_zeros(&tot);
        }
        if self.store.is_all_ones(ai) && self.store.is_all_ones(bi) {
            let tot = self.store.length(ai).add_ref(&self.store.length(bi));
            self.release_pass(a);
            self.release_pass(b);
            return self.mk_bit_ones(&tot);
        }
        if self.store.kind(ai) == BitKind::Lit && self.store.kind(bi) == BitKind::Lit {
            let la = self.store.length(ai).as_u64() as u8;
            let lb = self.store.length(bi).as_u64() as u8;
            if (la as u64) + (lb as u64) <= LIT_MAX {
                let ba = self.store.lit_or_head_val(ai);
                let bb = self.store.lit_or_head_val(bi);
                self.release_pass(a);
                self.release_pass(b);
                return self.mk_bit_lit_msb(ba | (bb >> la), la + lb);
            }
        }
        let oa = self.take_pass(a);
        let ob = self.take_pass(b);
        self.cat_owned(oa, ob)
    }

    /// Raw lazy-cat `Cat(a, b)` preserving exact left-spine DAG structure (for Sprint 52C `JumpRope`
    /// arbitrary-precision `FibWord(1..1000)` construction with zero `HeadBuf` coalescing!).
    pub fn bit_cat_lazy(&mut self, a: PassIdx, b: PassIdx) -> u32 {
        let ai = a.idx();
        let bi = b.idx();
        if ai == BIT_EMPTY {
            self.release_pass(a);
            return self.take_pass(b);
        }
        if bi == BIT_EMPTY {
            self.release_pass(b);
            return self.take_pass(a);
        }
        let oa = self.take_pass(a);
        let ob = self.take_pass(b);
        self.mk_cat_kind(oa, ob, BitKind::Cat)
    }

    // =========================================================================
    // v0.8.4 Upgrade 1 (Track 52C): Persistent Power-of-2 Binary-Lifting `JumpRope`
    // =========================================================================

    #[inline]
    fn get_or_install_binary_lift(&mut self, u: u32) -> Option<(u32, usize)> {
        if u < 3 || self.store.left_depth(u) < 2 {
            return None;
        }
        let st = self.store.spine_jumps[u as usize]
            .state_levels
            .load(Ordering::Acquire);
        let code = st & 0xFF;
        if code == 3 {
            let levels = ((st >> 8) & 0xFF) as usize;
            let bidx = self.store.spine_jumps[u as usize]
                .block_idx
                .load(Ordering::Relaxed);
            if bidx != 0 && levels > 0 {
                return Some((bidx, levels));
            }
            return None;
        }
        if code != 0 {
            return None;
        }
        self.install_binary_lift_iter(u);
        self.store.try_binary_lift_header(u)
    }

    #[inline(never)]
    fn install_binary_lift_iter(&mut self, root: u32) {
        if self.store.live.load(Ordering::Relaxed) * 4 >= self.store.hot.len() * 3 {
            return;
        }
        let mut stack = [0u32; 256];
        for _chunk in 0..256 {
            if (self.store.spine_jumps[root as usize]
                .state_levels
                .load(Ordering::Acquire)
                & 0xFF)
                != 0
            {
                break;
            }
            if self.store.live.load(Ordering::Relaxed) * 4 >= self.store.hot.len() * 3 {
                break;
            }
            let mut cur = root;
            let mut ring_pos = 0usize;
            let mut total_uninit = 0usize;
            while cur >= 3
                && self.store.left_depth(cur) >= 2
                && (self.store.spine_jumps[cur as usize]
                    .state_levels
                    .load(Ordering::Acquire)
                    & 0xFF)
                    == 0
            {
                stack[ring_pos] = cur;
                ring_pos = (ring_pos + 1) & 255;
                total_uninit += 1;
                cur = self.store.left(cur);
            }
            if total_uninit == 0 {
                break;
            }
            let count = total_uninit.min(256);
            for i in 0..count {
                let idx = (ring_pos + 256 - 1 - i) & 255;
                let v = stack[idx];
                let jh = &self.store.spine_jumps[v as usize];
                if (jh.state_levels.load(Ordering::Acquire) & 0xFF) != 0 {
                    continue;
                }
                let l = self.store.left(v);
                if l < 3 || !self.store.kind(l).is_internal() {
                    let _ = jh
                        .state_levels
                        .compare_exchange(0, 2, Ordering::AcqRel, Ordering::Acquire);
                    continue;
                }
                if self.store.live.load(Ordering::Relaxed) * 4 >= self.store.hot.len() * 3 {
                    let _ = jh
                        .state_levels
                        .compare_exchange(0, 2, Ordering::AcqRel, Ordering::Acquire);
                    continue;
                }
                if jh
                    .state_levels
                    .compare_exchange(0, 1, Ordering::AcqRel, Ordering::Acquire)
                    .is_err()
                {
                    continue;
                }
                let Some(bidx) = self.store.jump_blocks.try_alloc_raw() else {
                    jh.state_levels.store(2, Ordering::Release);
                    continue;
                };
                // Level 1 (2^1 = 2 hops): v = left(l) ++ (right(l) ++ right(v))
                let tgt1 = self.store.left(l);
                let lr_own = self.store.retain(self.store.right(l));
                let rv_own = self.store.retain(self.store.right(v));
                let rs1 = self.cat_owned(lr_own, rv_own);
                let blk = &self.store.jump_blocks.blocks[bidx as usize];
                blk.entries[0].store(((rs1 as u64) << 32) | (tgt1 as u64), Ordering::Relaxed);
                let mut levels = 1usize;
                let mut cur_tgt = tgt1;
                let mut cur_rs = rs1;
                while levels < BL_MAX_LEVELS {
                    if self.store.live.load(Ordering::Relaxed) * 4 >= self.store.hot.len() * 3 {
                        break;
                    }
                    let Some((next_tgt, mid_rs)) =
                        self.store.try_binary_lift_level(cur_tgt, levels)
                    else {
                        break;
                    };
                    // Exact associativity: v = cur_tgt ++ cur_rs = (next_tgt ++ mid_rs) ++ cur_rs
                    //                        = next_tgt ++ (mid_rs ++ cur_rs)
                    let mid_rs_own = self.store.retain(mid_rs);
                    let cur_rs_own = self.store.retain(cur_rs);
                    let next_rs = self.cat_owned(mid_rs_own, cur_rs_own);
                    blk.entries[levels]
                        .store(((next_rs as u64) << 32) | (next_tgt as u64), Ordering::Relaxed);
                    cur_tgt = next_tgt;
                    cur_rs = next_rs;
                    levels += 1;
                }
                jh.block_idx.store(bidx, Ordering::Relaxed);
                jh.state_levels
                    .store(3 | ((levels as u32) << 8), Ordering::Release);
            }
            if total_uninit <= 256 {
                break;
            }
        }
    }

    /// Direct `O(log |D|)` arbitrary-precision `FlatLen` front-drop (`JumpRope` power-of-2 binary
    /// lifting, Sprint 52C) returning `(result, descent_hops)`.
    /// Achieves `<= 7` hops on `FibWord(1000)` (length `7.033 x 10^208` bits!) vs `998` naive steps!
    pub fn bit_drop_front_with_hops(&mut self, s: PassIdx, k: &FlatLen) -> (u32, u32) {
        if k.is_zero() {
            return (self.take_pass(s), 0);
        }
        let si = s.idx();
        let ln = self.store.length(si);
        if k >= &ln {
            self.release_pass(s);
            return (BIT_EMPTY, 1);
        }
        if !self.store.kind(si).is_internal() || self.store.left_depth(si) < 2 {
            return (self.bit_drop(s, k), 1);
        }
        let mut cur = self.take_pass(s);
        let mut skip = *k;
        let mut siblings = [0u32; 128];
        let mut sib_len = 0usize;
        let mut hops = 0u32;
        let bottom = loop {
            if skip.is_zero() {
                break cur;
            }
            let c_len = self.store.length(cur);
            if skip >= c_len {
                self.emit_era_bit(cur);
                break BIT_EMPTY;
            }
            if !self.store.kind(cur).is_internal() {
                hops += 1;
                break self.bit_drop(PassIdx::Move(cur), &skip);
            }
            let left_ch = self.store.left(cur);
            let ll = self.store.length(left_ch);
            if skip <= ll {
                if self.store.left_depth(cur) >= 2 {
                    if let Some((mut bidx, mut levels)) = self.get_or_install_binary_lift(cur) {
                        let mut j = levels;
                        let mut exact_hit = 0u32;
                        let mut hit_exact = false;
                        while j >= 1 {
                            if j <= levels {
                                let (tgt, rs) = self.store.binary_lift_entry(bidx, j);
                                let tl = self.store.length(tgt);
                                if skip < tl {
                                    if sib_len == 128 {
                                        let mut acc = siblings[0];
                                        for i in 1..128 {
                                            acc = self.cat_owned(siblings[i], acc);
                                        }
                                        siblings[0] = acc;
                                        sib_len = 1;
                                    }
                                    siblings[sib_len] = self.store.retain(rs);
                                    sib_len += 1;
                                    let nxt = self.store.retain(tgt);
                                    self.emit_era_bit(cur);
                                    cur = nxt;
                                    hops += 1;
                                    self.stats.left_spine_jumps += 1;
                                    self.stats.left_spine_hops_saved += (1u64 << j) - 1;
                                    if !self.store.kind(cur).is_internal() {
                                        break;
                                    }
                                    if let Some((nb, nl)) = self.store.try_binary_lift_header(cur) {
                                        bidx = nb;
                                        levels = nl;
                                        if j > levels + 1 {
                                            j = levels + 1;
                                        }
                                    } else {
                                        break;
                                    }
                                } else if skip == tl {
                                    exact_hit = self.store.retain(rs);
                                    self.emit_era_bit(cur);
                                    hops += 1;
                                    self.stats.left_spine_jumps += 1;
                                    self.stats.left_spine_hops_saved += (1u64 << j) - 1;
                                    hit_exact = true;
                                    break;
                                }
                            }
                            j -= 1;
                        }
                        if hit_exact {
                            break exact_hit;
                        }
                        if !self.store.kind(cur).is_internal() {
                            continue;
                        }
                    }
                }
                // Single left-child edge (2^0 = 1 hop) or right branch if skip > left_len(cur)
                let l = self.store.retain(self.store.left(cur));
                let r = self.store.retain(self.store.right(cur));
                self.emit_era_bit(cur);
                let cur_ll = self.store.length(l);
                hops += 1;
                if skip < cur_ll {
                    if sib_len == 128 {
                        let mut acc = siblings[0];
                        for i in 1..128 {
                            acc = self.cat_owned(siblings[i], acc);
                        }
                        siblings[0] = acc;
                        sib_len = 1;
                    }
                    siblings[sib_len] = r;
                    sib_len += 1;
                    cur = l;
                } else if skip == cur_ll {
                    self.emit_era_bit(l);
                    break r;
                } else {
                    self.emit_era_bit(l);
                    skip = skip.sub_ref(&cur_ll);
                    cur = r;
                }
            } else {
                let r = self.store.retain(self.store.right(cur));
                self.emit_era_bit(cur);
                skip = skip.sub_ref(&ll);
                cur = r;
                hops += 1;
            }
        };
        let res = if sib_len == 0 {
            bottom
        } else {
            let mut acc = siblings[0];
            for i in 1..sib_len {
                acc = self.cat_owned(siblings[i], acc);
            }
            if bottom == BIT_EMPTY {
                acc
            } else {
                self.cat_owned(bottom, acc)
            }
        };
        (res, hops)
    }

    /// Direct `O(log |D|)` front-drop fast-path for `u64` offsets returning `(result, hops)`.
    #[inline]
    pub fn bit_drop_front_small_with_hops(&mut self, s: PassIdx, k: u64) -> (u32, u32) {
        self.bit_drop_front_with_hops(s, &FlatLen::from_u64(k))
    }

    /// Naive un-jumped left/right spine descent `drop_front(k)` returning `(result, hops)`
    /// (reference oracle for Suite C `JumpRope` vs naive left-spine microbenchmark!).
    pub fn bit_drop_front_naive_with_hops(&mut self, s: PassIdx, k: &FlatLen) -> (u32, u32) {
        if k.is_zero() {
            return (self.take_pass(s), 0);
        }
        let si = s.idx();
        let ln = self.store.length(si);
        if k >= &ln {
            self.release_pass(s);
            return (BIT_EMPTY, 1);
        }
        let mut cur = self.take_pass(s);
        let mut skip = *k;
        let mut siblings: Vec<u32> = Vec::new();
        let mut hops = 0u32;
        let bottom = loop {
            if skip.is_zero() {
                break cur;
            }
            let c_len = self.store.length(cur);
            if skip >= c_len {
                self.emit_era_bit(cur);
                break BIT_EMPTY;
            }
            if !self.store.kind(cur).is_internal() {
                hops += 1;
                break self.bit_drop(PassIdx::Move(cur), &skip);
            }
            let l = self.store.retain(self.store.left(cur));
            let r = self.store.retain(self.store.right(cur));
            self.emit_era_bit(cur);
            let ll = self.store.length(l);
            hops += 1;
            if skip < ll {
                siblings.push(r);
                cur = l;
            } else if skip == ll {
                self.emit_era_bit(l);
                break r;
            } else {
                self.emit_era_bit(l);
                skip = skip.sub_ref(&ll);
                cur = r;
            }
        };
        let res = if siblings.is_empty() {
            bottom
        } else {
            let mut acc = siblings[0];
            for &sib in &siblings[1..] {
                acc = self.cat_owned(sib, acc);
            }
            if bottom == BIT_EMPTY {
                acc
            } else {
                self.cat_owned(bottom, acc)
            }
        };
        (res, hops)
    }

    // =========================================================================
    // Zero-Heap Persistent Deque Left-Spine Drop + 64-Bit `HeadBuf` Refill
    // =========================================================================

    fn drop_small_with_refill(&mut self, node: u32, k: u64) -> u32 {
        let ku = FlatLen::from_u64(k);
        let n_len = self.store.length(node);
        let n_uid = self.store.uid(node);
        if n_uid >= 3 {
            if let Some((dst_idx, dst_uid)) = self.store.drop_cache.get(n_uid, k as u8) {
                if self.store.try_retain(dst_idx) {
                    if self.store.uid(dst_idx) == dst_uid {
                        self.stats.deque_cache_hits += 1;
                        self.emit_era_bit(node);
                        return dst_idx;
                    } else {
                        self.emit_era_bit(dst_idx);
                    }
                }
            }
        }
        self.stats.deque_refills += 1;

        if self.store.left_depth(node) >= 6 {
            let _ = self.get_or_install_binary_lift(node);
        }
        let refill_bits = self.bit_get_range64(node, &ku, 64);
        let total_drop = ku.add_ref(&FlatLen::from_u64(64));
        if total_drop == n_len {
            self.emit_era_bit(node);
            return self.mk_bit_lit_msb(refill_bits, 64);
        }

        let (outer_tail_buf, mut cur) = if self.store.kind(node) == BitKind::TailBuf {
            let init = self.store.retain(self.store.left(node));
            let tb = self.store.tail_val(node);
            let tlen = self.store.buf_len(node);
            let i_len = self.store.length(init);
            if total_drop < i_len {
                self.emit_era_bit(node);
                (Some((tb, tlen)), init)
            } else {
                let rem_tb = n_len.sub_ref(&total_drop).as_u64() as u8;
                let off_tb = total_drop.sub_ref(&i_len).as_u64() as u8;
                self.emit_era_bit(init);
                self.emit_era_bit(node);
                let rest_leaf = self.mk_bit_lit_msb(tb << off_tb, rem_tb);
                return self.mk_head_buf(refill_bits, 64, rest_leaf);
            }
        } else {
            (None, node)
        };

        let mut skip = total_drop;
        let mut siblings = [0u32; 128];
        let mut sib_len = 0usize;
        let bottom: u32 = loop {
            self.stats.l1_steps += 1;
            self.stats.bit_op_steps += 1;
            if skip.is_zero() {
                break cur;
            }
            let c_len = self.store.length(cur);
            if self.store.is_all_zeros(cur) || skip >= c_len.sub_ref(&self.store.trail_zeros(cur)) {
                let rem_l = c_len.sub_ref(&skip);
                self.emit_era_bit(cur);
                break self.mk_bit_zeros(&rem_l);
            }
            if self.store.is_all_ones(cur) || skip >= c_len.sub_ref(&self.store.trail_ones(cur)) {
                let rem_l = c_len.sub_ref(&skip);
                self.emit_era_bit(cur);
                break self.mk_bit_ones(&rem_l);
            }
            match self.store.kind(cur) {
                BitKind::Empty => break BIT_EMPTY,
                BitKind::Lit => {
                    let rem_l = c_len.sub_ref(&skip).as_u64() as u8;
                    let sk = skip.as_u64() as u32;
                    let bits = self.store.lit_or_head_val(cur) << sk;
                    self.emit_era_bit(cur);
                    break self.mk_bit_lit_msb(bits, rem_l);
                }
                BitKind::Zeros => {
                    let rem_l = c_len.sub_ref(&skip);
                    self.emit_era_bit(cur);
                    break self.mk_bit_zeros(&rem_l);
                }
                BitKind::Rep => {
                    let base = self.store.retain(self.store.left(cur));
                    let cnt = self.store.rep_count(cur);
                    self.emit_era_bit(cur);
                    let bl = self.store.length(base);
                    let (full_drop, rem_drop) = skip.div_rem(&bl);
                    let rem_cnt = cnt.sub_ref(&full_drop);
                    if rem_drop.is_zero() {
                        break self.mk_bit_repeat(PassIdx::Move(base), rem_cnt);
                    }
                    let head = self.bit_drop(PassIdx::Share(base), &rem_drop);
                    if rem_cnt.is_one() {
                        self.emit_era_bit(base);
                        break head;
                    }
                    let tail = self.mk_bit_repeat(PassIdx::Move(base), rem_cnt.sub_ref(&FlatLen::ONE));
                    break self.cat_owned(head, tail);
                }
                BitKind::HeadBuf => {
                    let hb = self.store.lit_or_head_val(cur);
                    let hlen = self.store.buf_len(cur);
                    let tail = self.store.retain(self.store.right(cur));
                    self.emit_era_bit(cur);
                    let hl = FlatLen::from_u64(hlen as u64);
                    if skip < hl {
                        let s8 = skip.as_u64() as u8;
                        let nh = self.mk_bit_lit_msb(hb << s8, hlen - s8);
                        let tsp = self.flush_to_spine(tail);
                        break self.deque_push_front(nh, tsp);
                    }
                    skip = skip.sub_ref(&hl);
                    cur = tail;
                }
                BitKind::TailBuf => {
                    let init = self.store.retain(self.store.left(cur));
                    let tb = self.store.tail_val(cur);
                    let tlen = self.store.buf_len(cur);
                    let il = self.store.length(init);
                    if skip < il {
                        self.emit_era_bit(cur);
                        let tb_leaf = self.mk_bit_lit_msb(tb, tlen);
                        siblings[sib_len] = tb_leaf;
                        sib_len += 1;
                        cur = init;
                    } else {
                        let rem_tb = c_len.sub_ref(&skip).as_u64() as u8;
                        let off_tb = skip.sub_ref(&il).as_u64() as u8;
                        self.emit_era_bit(init);
                        self.emit_era_bit(cur);
                        break self.mk_bit_lit_msb(tb << off_tb, rem_tb);
                    }
                }
                BitKind::Cat | BitKind::DequeCons | BitKind::DequeSnoc => {
                    if self.store.left_depth(cur) >= 6 {
                        if let Some((mut bidx, mut levels)) = self.get_or_install_binary_lift(cur) {
                            let mut j = levels;
                            let mut jumped_any = false;
                            let mut exact_hit = 0u32;
                            let mut hit_exact = false;
                            while j >= 1 {
                                if j <= levels {
                                    let (tgt, rs) = self.store.binary_lift_entry(bidx, j);
                                    let tl = self.store.length(tgt);
                                    if skip < tl {
                                        if sib_len == 128 {
                                            let mut acc = siblings[0];
                                            for i in 1..128 {
                                                acc = self.deque_push_front(siblings[i], acc);
                                            }
                                            siblings[0] = acc;
                                            sib_len = 1;
                                        }
                                        siblings[sib_len] = self.store.retain(rs);
                                        sib_len += 1;
                                        let nxt = self.store.retain(tgt);
                                        self.emit_era_bit(cur);
                                        cur = nxt;
                                        jumped_any = true;
                                        self.stats.left_spine_jumps += 1;
                                        self.stats.left_spine_hops_saved += (1u64 << j) - 1;
                                        if !self.store.kind(cur).is_internal() {
                                            break;
                                        }
                                        if let Some((nb, nl)) = self.store.try_binary_lift_header(cur) {
                                            bidx = nb;
                                            levels = nl;
                                            if j > levels + 1 {
                                                j = levels + 1;
                                            }
                                        } else {
                                            break;
                                        }
                                    } else if skip == tl {
                                        exact_hit = self.store.retain(rs);
                                        self.emit_era_bit(cur);
                                        self.stats.left_spine_jumps += 1;
                                        self.stats.left_spine_hops_saved += (1u64 << j) - 1;
                                        hit_exact = true;
                                        break;
                                    }
                                }
                                j -= 1;
                            }
                            if hit_exact {
                                break exact_hit;
                            }
                            if jumped_any {
                                continue;
                            }
                        }
                    }
                    let l = self.store.retain(self.store.left(cur));
                    let r = self.store.retain(self.store.right(cur));
                    self.emit_era_bit(cur);
                    let ll = self.store.length(l);
                    if skip < ll {
                        if sib_len == 128 {
                            let mut acc = siblings[0];
                            for i in 1..128 {
                                acc = self.deque_push_front(siblings[i], acc);
                            }
                            siblings[0] = acc;
                            sib_len = 1;
                        }
                        siblings[sib_len] = r;
                        sib_len += 1;
                        cur = l;
                    } else if skip == ll {
                        self.emit_era_bit(l);
                        break r;
                    } else {
                        self.emit_era_bit(l);
                        skip = skip.sub_ref(&ll);
                        cur = r;
                    }
                }
            }
        };

        let rest = if sib_len == 0 {
            bottom
        } else {
            let mut acc = siblings[0];
            for i in 1..sib_len {
                acc = self.deque_push_front(siblings[i], acc);
            }
            if bottom == BIT_EMPTY {
                acc
            } else {
                let b_fl = self.flush_to_spine(bottom);
                self.deque_push_front(b_fl, acc)
            }
        };

        let mut rest_tail = self.flush_to_spine(rest);
        if let Some((tb, tlen)) = outer_tail_buf {
            rest_tail = self.mk_tail_buf(rest_tail, tb, tlen);
        }
        let result = self.mk_head_buf(refill_bits, 64, rest_tail);
        if n_uid >= 3 && result >= 3 {
            let dst_uid = self.store.uid(result);
            self.store.drop_cache.insert(n_uid, k as u8, result, dst_uid);
        }
        result
    }

    pub fn bit_drop(&mut self, s: PassIdx, k: &FlatLen) -> u32 {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        if k.is_zero() {
            return self.take_pass(s);
        }
        let si = s.idx();
        let ln = self.store.length(si);
        if k >= &ln {
            self.release_pass(s);
            return BIT_EMPTY;
        }
        let rem = ln.sub_ref(k);
        if self.store.is_all_zeros(si) || k >= &ln.sub_ref(&self.store.trail_zeros(si)) {
            self.release_pass(s);
            return self.mk_bit_zeros(&rem);
        }
        if self.store.is_all_ones(si) || k >= &ln.sub_ref(&self.store.trail_ones(si)) {
            self.release_pass(s);
            return self.mk_bit_ones(&rem);
        }
        if rem.fits_u64() && rem.as_u64() <= LIT_MAX {
            let r8 = rem.as_u64() as u8;
            let bits = self.bit_get_range64(si, k, r8);
            self.release_pass(s);
            return self.mk_bit_lit_msb(bits, r8);
        }
        match self.store.kind(si) {
            BitKind::Empty => {
                self.release_pass(s);
                BIT_EMPTY
            }
            BitKind::Lit => {
                let r8 = rem.as_u64() as u8;
                let k8 = k.as_u64() as u32;
                let bits = self.store.lit_or_head_val(si) << k8;
                self.release_pass(s);
                self.mk_bit_lit_msb(bits, r8)
            }
            BitKind::Zeros => {
                self.release_pass(s);
                self.mk_bit_zeros(&rem)
            }
            BitKind::HeadBuf => {
                let hb = self.store.lit_or_head_val(si);
                let hlen = self.store.buf_len(si);
                let tail = self.store.retain(self.store.right(si));
                self.release_pass(s);
                let hl = FlatLen::from_u64(hlen as u64);
                if k < &hl {
                    self.stats.deque_head_hits += 1;
                    let k8 = k.as_u64() as u8;
                    self.mk_head_buf(hb << k8, hlen - k8, tail)
                } else if k == &hl {
                    self.stats.deque_head_hits += 1;
                    tail
                } else {
                    let rem_k = k.sub_ref(&hl);
                    if rem_k.fits_u64()
                        && rem_k.as_u64() <= 64
                        && self.store.length(tail).sub_ref(&rem_k) > FlatLen::from_u64(LIT_MAX)
                    {
                        self.drop_small_with_refill(tail, rem_k.as_u64())
                    } else {
                        self.bit_drop(PassIdx::Move(tail), &rem_k)
                    }
                }
            }
            _ => {
                if k.fits_u64() && k.as_u64() <= 64 && rem > FlatLen::from_u64(LIT_MAX) {
                    let owned = self.take_pass(s);
                    return self.drop_small_with_refill(owned, k.as_u64());
                }
                match self.store.kind(si) {
                    BitKind::TailBuf => {
                        let init = self.store.retain(self.store.left(si));
                        let tb = self.store.tail_val(si);
                        let tlen = self.store.buf_len(si);
                        self.release_pass(s);
                        let il = self.store.length(init);
                        if k < &il {
                            let di = self.bit_drop(PassIdx::Move(init), k);
                            self.append_bits_owned(di, tb, tlen)
                        } else if k == &il {
                            self.emit_era_bit(init);
                            self.mk_bit_lit_msb(tb, tlen)
                        } else {
                            let off = k.sub_ref(&il).as_u64() as u8;
                            self.emit_era_bit(init);
                            self.mk_bit_lit_msb(tb << off, tlen - off)
                        }
                    }
                    BitKind::Rep => {
                        let base = self.store.retain(self.store.left(si));
                        let cnt = self.store.rep_count(si);
                        self.release_pass(s);
                        let bl = self.store.length(base);
                        let (full_drop, rem_drop) = k.div_rem(&bl);
                        let rem_cnt = cnt.sub_ref(&full_drop);
                        if rem_drop.is_zero() {
                            return self.mk_bit_repeat(PassIdx::Move(base), rem_cnt);
                        }
                        let head = self.bit_drop(PassIdx::Share(base), &rem_drop);
                        if rem_cnt.is_one() {
                            self.emit_era_bit(base);
                            return head;
                        }
                        let tail =
                            self.mk_bit_repeat(PassIdx::Move(base), rem_cnt.sub_ref(&FlatLen::ONE));
                        self.cat_owned(head, tail)
                    }
                    BitKind::Cat | BitKind::DequeCons | BitKind::DequeSnoc => {
                        if self.store.left_depth(si) >= 6 {
                            if let Some((bidx, levels)) = self.get_or_install_binary_lift(si) {
                                for j in (1..=levels).rev() {
                                    let (tgt, rs) = self.store.binary_lift_entry(bidx, j);
                                    let tl = self.store.length(tgt);
                                    if k < &tl {
                                        let tgt_own = self.store.retain(tgt);
                                        let rs_own = self.store.retain(rs);
                                        self.release_pass(s);
                                        self.stats.left_spine_jumps += 1;
                                        self.stats.left_spine_hops_saved += (1u64 << j) - 1;
                                        let dl = self.bit_drop(PassIdx::Move(tgt_own), k);
                                        return self.cat_owned(dl, rs_own);
                                    } else if k == &tl {
                                        let rs_own = self.store.retain(rs);
                                        self.release_pass(s);
                                        self.stats.left_spine_jumps += 1;
                                        self.stats.left_spine_hops_saved += (1u64 << j) - 1;
                                        return rs_own;
                                    }
                                }
                            }
                        }
                        let left = self.store.retain(self.store.left(si));
                        let right = self.store.retain(self.store.right(si));
                        self.release_pass(s);
                        let ll = self.store.length(left);
                        if k < &ll {
                            let dl = self.bit_drop(PassIdx::Move(left), k);
                            self.cat_owned(dl, right)
                        } else if k == &ll {
                            self.emit_era_bit(left);
                            right
                        } else {
                            self.emit_era_bit(left);
                            self.bit_drop(PassIdx::Move(right), &k.sub_ref(&ll))
                        }
                    }
                    _ => unreachable!(),
                }
            }
        }
    }

    pub fn bit_take(&mut self, s: PassIdx, k: &FlatLen) -> u32 {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        if k.is_zero() {
            self.release_pass(s);
            return BIT_EMPTY;
        }
        let si = s.idx();
        let ln = self.store.length(si);
        if k >= &ln {
            return self.take_pass(s);
        }
        if k <= &self.store.lead_zeros(si) {
            self.release_pass(s);
            return self.mk_bit_zeros(k);
        }
        if k <= &self.store.lead_ones(si) {
            self.release_pass(s);
            return self.mk_bit_ones(k);
        }
        if k.fits_u64() && k.as_u64() <= LIT_MAX {
            let k8 = k.as_u64() as u8;
            let bits = self.store.head64(si) & mask_high_bits(k8);
            self.release_pass(s);
            return self.mk_bit_lit_msb(bits, k8);
        }
        match self.store.kind(si) {
            BitKind::Empty => {
                self.release_pass(s);
                BIT_EMPTY
            }
            BitKind::Lit => {
                let k8 = k.as_u64() as u8;
                let bits = self.store.lit_or_head_val(si) & mask_high_bits(k8);
                self.release_pass(s);
                self.mk_bit_lit_msb(bits, k8)
            }
            BitKind::Zeros => {
                self.release_pass(s);
                self.mk_bit_zeros(k)
            }
            BitKind::HeadBuf => {
                let hb = self.store.lit_or_head_val(si);
                let hlen = self.store.buf_len(si);
                let tail = self.store.retain(self.store.right(si));
                self.release_pass(s);
                let hl = FlatLen::from_u64(hlen as u64);
                if k <= &hl {
                    self.emit_era_bit(tail);
                    let k8 = k.as_u64() as u8;
                    self.mk_bit_lit_msb(hb & mask_high_bits(k8), k8)
                } else {
                    let tr = self.bit_take(PassIdx::Move(tail), &k.sub_ref(&hl));
                    if self.store.kind(tr) == BitKind::HeadBuf {
                        self.prepend_bits_owned(hb, hlen, tr)
                    } else {
                        self.mk_head_buf(hb, hlen, tr)
                    }
                }
            }
            BitKind::TailBuf => {
                let init = self.store.retain(self.store.left(si));
                let tb = self.store.tail_val(si);
                self.release_pass(s);
                let il = self.store.length(init);
                if k < &il {
                    self.bit_take(PassIdx::Move(init), k)
                } else if k == &il {
                    self.stats.deque_head_hits += 1;
                    init
                } else {
                    self.stats.deque_head_hits += 1;
                    let keep_tb = k.sub_ref(&il).as_u64() as u8;
                    self.mk_tail_buf(init, tb & mask_high_bits(keep_tb), keep_tb)
                }
            }
            BitKind::Rep => {
                let base = self.store.retain(self.store.left(si));
                self.release_pass(s);
                let bl = self.store.length(base);
                let (full_take, rem_take) = k.div_rem(&bl);
                if rem_take.is_zero() {
                    return self.mk_bit_repeat(PassIdx::Move(base), full_take);
                }
                let tail = self.bit_take(PassIdx::Share(base), &rem_take);
                if full_take.is_zero() {
                    self.emit_era_bit(base);
                    return tail;
                }
                let head = self.mk_bit_repeat(PassIdx::Move(base), full_take);
                self.cat_owned(head, tail)
            }
            BitKind::Cat | BitKind::DequeCons | BitKind::DequeSnoc => {
                if self.store.left_depth(si) >= 6 {
                    let ll_imm = self.store.length(self.store.left(si));
                    if k <= &ll_imm {
                        if let Some((bidx, levels)) = self.get_or_install_binary_lift(si) {
                            for j in (1..=levels).rev() {
                                let (tgt, _) = self.store.binary_lift_entry(bidx, j);
                                let tl = self.store.length(tgt);
                                if k < &tl {
                                    let tgt_own = self.store.retain(tgt);
                                    self.release_pass(s);
                                    self.stats.left_spine_jumps += 1;
                                    self.stats.left_spine_hops_saved += (1u64 << j) - 1;
                                    return self.bit_take(PassIdx::Move(tgt_own), k);
                                } else if k == &tl {
                                    let tgt_own = self.store.retain(tgt);
                                    self.release_pass(s);
                                    self.stats.left_spine_jumps += 1;
                                    self.stats.left_spine_hops_saved += (1u64 << j) - 1;
                                    return tgt_own;
                                }
                            }
                        }
                    }
                }
                let left = self.store.retain(self.store.left(si));
                let right = self.store.retain(self.store.right(si));
                self.release_pass(s);
                let ll = self.store.length(left);
                if k < &ll {
                    self.emit_era_bit(right);
                    self.bit_take(PassIdx::Move(left), k)
                } else if k == &ll {
                    self.emit_era_bit(right);
                    left
                } else {
                    let tr = self.bit_take(PassIdx::Move(right), &k.sub_ref(&ll));
                    self.cat_owned(left, tr)
                }
            }
        }
    }

    /// `v0.9.2` (`68C1`) Direct `O(log |D|)` left-spine binary-lifting prefix `take(k)` returning `(result, hops)`.
    pub fn bit_take_with_hops(&mut self, s: PassIdx, k: &FlatLen) -> (u32, u32) {
        if k.is_zero() {
            self.release_pass(s);
            return (BIT_EMPTY, 0);
        }
        let si = s.idx();
        let ln = self.store.length(si);
        if k >= &ln {
            return (self.take_pass(s), 1);
        }
        if !self.store.kind(si).is_internal() || self.store.left_depth(si) < 2 {
            return (self.bit_take(s, k), 1);
        }
        let mut cur = self.take_pass(s);
        let mut take_rem = *k;
        let mut left_acc = BIT_EMPTY;
        let mut hops = 0u32;
        let tail = loop {
            if take_rem.is_zero() {
                self.emit_era_bit(cur);
                break BIT_EMPTY;
            }
            let c_len = self.store.length(cur);
            if take_rem >= c_len {
                break cur;
            }
            if !self.store.kind(cur).is_internal() {
                hops += 1;
                break self.bit_take(PassIdx::Move(cur), &take_rem);
            }
            let ll = self.store.length(self.store.left(cur));
            if take_rem <= ll {
                if self.store.left_depth(cur) >= 2 {
                    if let Some((mut bidx, mut levels)) = self.get_or_install_binary_lift(cur) {
                        let mut j = levels;
                        let mut hit_exact = false;
                        while j >= 1 {
                            if j <= levels {
                                let (tgt, _) = self.store.binary_lift_entry(bidx, j);
                                let tl = self.store.length(tgt);
                                if take_rem < tl {
                                    let nxt = self.store.retain(tgt);
                                    self.emit_era_bit(cur);
                                    cur = nxt;
                                    hops += 1;
                                    self.stats.left_spine_jumps += 1;
                                    self.stats.left_spine_hops_saved += (1u64 << j) - 1;
                                    if !self.store.kind(cur).is_internal() {
                                        break;
                                    }
                                    if let Some((nb, nl)) = self.store.try_binary_lift_header(cur) {
                                        bidx = nb;
                                        levels = nl;
                                        if j > levels + 1 {
                                            j = levels + 1;
                                        }
                                    } else {
                                        break;
                                    }
                                } else if take_rem == tl {
                                    let nxt = self.store.retain(tgt);
                                    self.emit_era_bit(cur);
                                    cur = nxt;
                                    hops += 1;
                                    self.stats.left_spine_jumps += 1;
                                    self.stats.left_spine_hops_saved += (1u64 << j) - 1;
                                    hit_exact = true;
                                    break;
                                }
                            }
                            j -= 1;
                        }
                        if hit_exact {
                            break cur;
                        }
                        if !self.store.kind(cur).is_internal() {
                            continue;
                        }
                    }
                }
                let l = self.store.retain(self.store.left(cur));
                let r = self.store.retain(self.store.right(cur));
                self.emit_era_bit(cur);
                let cur_ll = self.store.length(l);
                hops += 1;
                if take_rem < cur_ll {
                    self.emit_era_bit(r);
                    cur = l;
                } else if take_rem == cur_ll {
                    self.emit_era_bit(r);
                    break l;
                } else {
                    left_acc = if left_acc == BIT_EMPTY {
                        l
                    } else {
                        self.cat_owned(left_acc, l)
                    };
                    take_rem = take_rem.sub_ref(&cur_ll);
                    cur = r;
                }
            } else {
                let l = self.store.retain(self.store.left(cur));
                let r = self.store.retain(self.store.right(cur));
                self.emit_era_bit(cur);
                left_acc = if left_acc == BIT_EMPTY {
                    l
                } else {
                    self.cat_owned(left_acc, l)
                };
                take_rem = take_rem.sub_ref(&ll);
                cur = r;
                hops += 1;
            }
        };
        let res = if left_acc == BIT_EMPTY {
            tail
        } else if tail == BIT_EMPTY {
            left_acc
        } else {
            self.cat_owned(left_acc, tail)
        };
        (res, hops)
    }

    /// Naive un-jumped prefix `take(k)` returning `(result, hops)` for `68C1` hop-crush parity tests.
    pub fn bit_take_naive_with_hops(&mut self, s: PassIdx, k: &FlatLen) -> (u32, u32) {
        if k.is_zero() {
            self.release_pass(s);
            return (BIT_EMPTY, 0);
        }
        let si = s.idx();
        let ln = self.store.length(si);
        if k >= &ln {
            return (self.take_pass(s), 1);
        }
        let mut cur = self.take_pass(s);
        let mut take_rem = *k;
        let mut left_acc = BIT_EMPTY;
        let mut hops = 0u32;
        let tail = loop {
            if take_rem.is_zero() {
                self.emit_era_bit(cur);
                break BIT_EMPTY;
            }
            let c_len = self.store.length(cur);
            if take_rem >= c_len {
                break cur;
            }
            if !self.store.kind(cur).is_internal() {
                hops += 1;
                break self.bit_take(PassIdx::Move(cur), &take_rem);
            }
            let l = self.store.retain(self.store.left(cur));
            let r = self.store.retain(self.store.right(cur));
            self.emit_era_bit(cur);
            let ll = self.store.length(l);
            hops += 1;
            if take_rem < ll {
                self.emit_era_bit(r);
                cur = l;
            } else if take_rem == ll {
                self.emit_era_bit(r);
                break l;
            } else {
                left_acc = if left_acc == BIT_EMPTY {
                    l
                } else {
                    self.cat_owned(left_acc, l)
                };
                take_rem = take_rem.sub_ref(&ll);
                cur = r;
            }
        };
        let res = if left_acc == BIT_EMPTY {
            tail
        } else if tail == BIT_EMPTY {
            left_acc
        } else {
            self.cat_owned(left_acc, tail)
        };
        (res, hops)
    }

    pub fn bit_strip_ones(&mut self, s: PassIdx) -> u32 {
        let si = s.idx();
        let to = self.store.trail_ones(si);
        if to.is_zero() {
            return self.take_pass(s);
        }
        let target = self.store.length(si).sub_ref(&to);
        self.bit_take(s, &target)
    }

    /// Track `68C2` (`v0.9.3`) `O(log |D|)` Trailing-Ones Stripper with exact hop telemetry:
    /// leverages `trail_ones` + binary-lifting `bit_take_with_hops` to strip `1^{2^{64}}`
    /// across `BitKind::Rep` / `Cat` spines in `O(log |D|)` hops (`+0B` on `L1BitSlot`!).
    pub fn bit_strip_ones_with_hops(&mut self, s: PassIdx) -> (u32, FlatLen, u32) {
        let si = s.idx();
        let to = self.store.trail_ones(si);
        if to.is_zero() {
            return (self.take_pass(s), FlatLen::ZERO, 0);
        }
        let target = self.store.length(si).sub_ref(&to);
        let (res, hops) = self.bit_take_with_hops(s, &target);
        (res, to, hops)
    }

    /// Track `68C2` (`v0.9.3`) `O(1)` Same-Base `Pow` (`BitKind::Rep`) Exact LCP:
    /// unwraps at most one `BitKind::Rep` wrapper on `a` and `b`; if they share the exact
    /// same base node `base_a == base_b`, returns `Some((min(e1, e2) * len(base), 2))` in `O(1)`!
    pub fn bit_same_base_pow_lcp_with_steps(&self, a: u32, b: u32) -> Option<(FlatLen, u32)> {
        if a == BIT_EMPTY || b == BIT_EMPTY {
            return None;
        }
        let unwrap_rep = |u: u32| -> (u32, FlatLen) {
            if self.store.kind(u) == BitKind::Rep {
                (self.store.left(u), self.store.rep_count(u))
            } else {
                (u, FlatLen::ONE)
            }
        };
        let (ba, ea) = unwrap_rep(a);
        let (bb, eb) = unwrap_rep(b);
        if ba == bb {
            let min_e = if ea <= eb { ea } else { eb };
            let base_len = self.store.length(ba);
            Some((min_e.mul_ref(&base_len), 2))
        } else {
            None
        }
    }

    /// Track `68C2` (`v0.9.3`) `O(log |D|)` Front-Pop `k <= 64` (e.g. Thompson-`F` `k <= 21`):
    /// returns `(prefix_high_aligned_bits, remaining_node, total_hops)`.
    pub fn bit_pop_front_k_with_hops(&mut self, s: PassIdx, k: u8) -> (u64, u32, u32) {
        debug_assert!(k <= 64);
        if k == 0 {
            return (0, self.take_pass(s), 0);
        }
        let si = s.idx();
        let pref = self.bit_get_range64(si, &FlatLen::ZERO, k);
        let (rem, hops) = self.bit_drop_front_with_hops(s, &FlatLen::from_u64(k as u64));
        (pref, rem, hops)
    }

    // =========================================================================
    // Zero-Alloc Range Extraction, Cursor Queries & Exact Prefix/Sub-Range Hash
    // =========================================================================

    pub fn bit_get_range64(&mut self, mut nd: u32, start: &FlatLen, length: u8) -> u64 {
        if length == 0 {
            return 0;
        }
        let mut cur_start = *start;
        loop {
            self.stats.l1_steps += 1;
            self.stats.bit_op_steps += 1;
            if cur_start.fits_u64() && cur_start.as_u64().saturating_add(length as u64) <= 64 {
                return (self.store.head64(nd) << (cur_start.as_u64() as u32)) & mask_high_bits(length);
            }
            let ln = self.store.length(nd);
            let end = cur_start.add_ref(&FlatLen::from_u64(length as u64));
            if end <= self.store.lead_zeros(nd) || within_trail(&cur_start, &ln, &self.store.trail_zeros(nd)) {
                return 0;
            }
            if end <= self.store.lead_ones(nd) || within_trail(&cur_start, &ln, &self.store.trail_ones(nd)) {
                return mask_high_bits(length);
            }
            match self.store.kind(nd) {
                BitKind::Empty | BitKind::Zeros => return 0,
                BitKind::Lit => {
                    return (self.store.lit_or_head_val(nd) << (cur_start.as_u64() as u32))
                        & mask_high_bits(length);
                }
                BitKind::HeadBuf => {
                    let tail = self.store.right(nd);
                    let hl = FlatLen::from_u64(self.store.buf_len(nd) as u64);
                    let val = self.store.lit_or_head_val(nd);
                    if end <= hl {
                        return (val << (cur_start.as_u64() as u32)) & mask_high_bits(length);
                    } else if cur_start >= hl {
                        nd = tail;
                        cur_start = cur_start.sub_ref(&hl);
                        continue;
                    } else {
                        let left_n = hl.sub_ref(&cur_start).as_u64() as u8;
                        let right_n = length - left_n;
                        let lb = (val << (cur_start.as_u64() as u32)) & mask_high_bits(left_n);
                        let rb = self.bit_get_range64(tail, &FlatLen::ZERO, right_n);
                        return lb | (rb >> left_n);
                    }
                }
                BitKind::TailBuf => {
                    let init = self.store.left(nd);
                    let il = self.store.length(init);
                    let val = self.store.tail_val(nd);
                    if end <= il {
                        nd = init;
                        continue;
                    } else if cur_start >= il {
                        let toff = cur_start.sub_ref(&il).as_u64() as u32;
                        return (val << toff) & mask_high_bits(length);
                    } else {
                        let left_n = il.sub_ref(&cur_start).as_u64() as u8;
                        let right_n = length - left_n;
                        let lb = self.bit_get_range64(init, &cur_start, left_n);
                        let rb = val & mask_high_bits(right_n);
                        return lb | (rb >> left_n);
                    }
                }
                BitKind::Rep => {
                    let base = self.store.left(nd);
                    let bl = self.store.length(base);
                    let mut out = 0u64;
                    let mut filled = 0u8;
                    let (_, mut cur_off) = cur_start.div_rem(&bl);
                    while filled < length {
                        let rem_in_b = bl.sub_ref(&cur_off);
                        let want = FlatLen::from_u64((length - filled) as u64);
                        let take = if want <= rem_in_b {
                            length - filled
                        } else {
                            rem_in_b.as_u64() as u8
                        };
                        let chunk = self.bit_get_range64(base, &cur_off, take);
                        out |= chunk >> filled;
                        filled += take;
                        cur_off = FlatLen::ZERO;
                    }
                    return out;
                }
                BitKind::Cat | BitKind::DequeCons | BitKind::DequeSnoc => {
                    // Read-only lock-free lookup ONLY (never call `get_or_install_binary_lift` here,
                    // because `install_binary_lift_iter` -> `cat_owned` can invoke `bit_get_range64`!)
                    if let Some((mut bidx, mut levels)) = self.store.try_binary_lift_header(nd) {
                        let mut cur = nd;
                        let mut j = levels;
                        let mut jumped_any = false;
                        while j >= 1 {
                            if j <= levels {
                                let (tgt, _) = self.store.binary_lift_entry(bidx, j);
                                if end <= self.store.length(tgt) {
                                    cur = tgt;
                                    jumped_any = true;
                                    self.stats.left_spine_jumps += 1;
                                    self.stats.left_spine_hops_saved += (1u64 << j) - 1;
                                    if let Some((nb, nl)) = self.store.try_binary_lift_header(cur) {
                                        bidx = nb;
                                        levels = nl;
                                        if j > levels + 1 {
                                            j = levels + 1;
                                        }
                                    } else {
                                        break;
                                    }
                                }
                            }
                            j -= 1;
                        }
                        if jumped_any {
                            nd = cur;
                            continue;
                        }
                    }
                    let left = self.store.left(nd);
                    let right = self.store.right(nd);
                    let ll = self.store.length(left);
                    if end <= ll {
                        nd = left;
                        continue;
                    } else if cur_start >= ll {
                        nd = right;
                        cur_start = cur_start.sub_ref(&ll);
                        continue;
                    } else {
                        let left_n = ll.sub_ref(&cur_start).as_u64() as u8;
                        let right_n = length - left_n;
                        let lb = self.bit_get_range64(left, &cur_start, left_n);
                        let rb = self.bit_get_range64(right, &FlatLen::ZERO, right_n);
                        return lb | (rb >> left_n);
                    }
                }
            }
        }
    }

    pub fn bit_lead_zeros_at(&mut self, nd: u32, pos: &FlatLen, lim: &FlatLen) -> FlatLen {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        let ln = self.store.length(nd);
        if pos >= &ln || lim.is_zero() {
            return FlatLen::ZERO;
        }
        let avail = ln.sub_ref(pos);
        let rem = if &avail <= lim { avail } else { *lim };
        let nd_lz = self.store.lead_zeros(nd);
        if pos.is_zero() {
            return if rem <= nd_lz { rem } else { nd_lz };
        }
        if self.store.is_all_zeros(nd) || within_trail(pos, &ln, &self.store.trail_zeros(nd)) {
            return rem;
        }
        if self.store.is_all_ones(nd) || within_trail(pos, &ln, &self.store.trail_ones(nd)) {
            return FlatLen::ZERO;
        }
        if pos < &nd_lz {
            let from_lead = nd_lz.sub_ref(pos);
            return if rem <= from_lead { rem } else { from_lead };
        }
        match self.store.kind(nd) {
            BitKind::Empty => FlatLen::ZERO,
            BitKind::Zeros => rem,
            BitKind::Lit => {
                let rem_u = rem.as_u64() as u8;
                let v = (self.store.lit_or_head_val(nd) << (pos.as_u64() as u32))
                    & mask_high_bits(rem_u);
                FlatLen::from_u64((v.leading_zeros() as u64).min(rem_u as u64))
            }
            BitKind::HeadBuf => {
                let tail = self.store.right(nd);
                let hl = FlatLen::from_u64(self.store.buf_len(nd) as u64);
                if pos >= &hl {
                    return self.bit_lead_zeros_at(tail, &pos.sub_ref(&hl), &rem);
                }
                let left_avail = hl.sub_ref(pos);
                let take = if rem <= left_avail {
                    rem.as_u64() as u8
                } else {
                    left_avail.as_u64() as u8
                };
                let v = (self.store.lit_or_head_val(nd) << (pos.as_u64() as u32))
                    & mask_high_bits(take);
                let zl = (v.leading_zeros() as u64).min(take as u64);
                let zlu = FlatLen::from_u64(zl);
                if rem <= left_avail || zlu < left_avail {
                    return zlu;
                }
                let rest = rem.sub_ref(&zlu);
                let tlz = self.store.lead_zeros(tail);
                zlu.add_ref(if rest <= tlz { &rest } else { &tlz })
            }
            BitKind::TailBuf => {
                let init = self.store.left(nd);
                let il = self.store.length(init);
                let val = self.store.tail_val(nd);
                if pos >= &il {
                    let off = pos.sub_ref(&il).as_u64() as u32;
                    let rem_u = rem.as_u64() as u8;
                    let v = (val << off) & mask_high_bits(rem_u);
                    return FlatLen::from_u64((v.leading_zeros() as u64).min(rem_u as u64));
                }
                let left_avail = il.sub_ref(pos);
                if rem <= left_avail {
                    return self.bit_lead_zeros_at(init, pos, &rem);
                }
                let zl = self.bit_lead_zeros_at(init, pos, &left_avail);
                if zl < left_avail {
                    return zl;
                }
                let rest = rem.sub_ref(&zl).as_u64() as u8;
                let v = val & mask_high_bits(rest);
                let zr = (v.leading_zeros() as u64).min(rest as u64);
                zl.add_ref(&FlatLen::from_u64(zr))
            }
            BitKind::Rep => {
                let base = self.store.left(nd);
                let bl = self.store.length(base);
                let (_, in_b) = pos.div_rem(&bl);
                let take1 = bl.sub_ref(&in_b);
                if rem <= take1 {
                    return self.bit_lead_zeros_at(base, &in_b, &rem);
                }
                let z1 = self.bit_lead_zeros_at(base, &in_b, &take1);
                if z1 < take1 {
                    return z1;
                }
                if self.store.is_all_zeros(base) {
                    return rem;
                }
                let rest = rem.sub_ref(&z1);
                let blz = self.store.lead_zeros(base);
                z1.add_ref(if rest <= blz { &rest } else { &blz })
            }
            BitKind::Cat | BitKind::DequeCons | BitKind::DequeSnoc => {
                let left = self.store.left(nd);
                let right = self.store.right(nd);
                let ll = self.store.length(left);
                if pos >= &ll {
                    return self.bit_lead_zeros_at(right, &pos.sub_ref(&ll), &rem);
                }
                let left_avail = ll.sub_ref(pos);
                if rem <= left_avail {
                    return self.bit_lead_zeros_at(left, pos, &rem);
                }
                let zl = self.bit_lead_zeros_at(left, pos, &left_avail);
                if zl < left_avail {
                    return zl;
                }
                let rest = rem.sub_ref(&zl);
                let rlz = self.store.lead_zeros(right);
                zl.add_ref(if rest <= rlz { &rest } else { &rlz })
            }
        }
    }

    pub fn bit_lead_ones_at(&mut self, nd: u32, pos: &FlatLen, lim: &FlatLen) -> FlatLen {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        let ln = self.store.length(nd);
        if pos >= &ln || lim.is_zero() {
            return FlatLen::ZERO;
        }
        let avail = ln.sub_ref(pos);
        let rem = if &avail <= lim { avail } else { *lim };
        let nd_lo = self.store.lead_ones(nd);
        if pos.is_zero() {
            return if rem <= nd_lo { rem } else { nd_lo };
        }
        if self.store.is_all_ones(nd) || within_trail(pos, &ln, &self.store.trail_ones(nd)) {
            return rem;
        }
        if self.store.is_all_zeros(nd) || within_trail(pos, &ln, &self.store.trail_zeros(nd)) {
            return FlatLen::ZERO;
        }
        if pos < &nd_lo {
            let from_lead = nd_lo.sub_ref(pos);
            return if rem <= from_lead { rem } else { from_lead };
        }
        match self.store.kind(nd) {
            BitKind::Empty | BitKind::Zeros => FlatLen::ZERO,
            BitKind::Lit => {
                let rem_u = rem.as_u64() as u8;
                let v = !((self.store.lit_or_head_val(nd) << (pos.as_u64() as u32))
                    & mask_high_bits(rem_u));
                FlatLen::from_u64((v.leading_zeros() as u64).min(rem_u as u64))
            }
            BitKind::HeadBuf => {
                let tail = self.store.right(nd);
                let hl = FlatLen::from_u64(self.store.buf_len(nd) as u64);
                if pos >= &hl {
                    return self.bit_lead_ones_at(tail, &pos.sub_ref(&hl), &rem);
                }
                let left_avail = hl.sub_ref(pos);
                let take = if rem <= left_avail {
                    rem.as_u64() as u8
                } else {
                    left_avail.as_u64() as u8
                };
                let v = !((self.store.lit_or_head_val(nd) << (pos.as_u64() as u32))
                    & mask_high_bits(take));
                let ol = (v.leading_zeros() as u64).min(take as u64);
                let olu = FlatLen::from_u64(ol);
                if rem <= left_avail || olu < left_avail {
                    return olu;
                }
                let rest = rem.sub_ref(&olu);
                let tlo = self.store.lead_ones(tail);
                olu.add_ref(if rest <= tlo { &rest } else { &tlo })
            }
            BitKind::TailBuf => {
                let init = self.store.left(nd);
                let il = self.store.length(init);
                let val = self.store.tail_val(nd);
                if pos >= &il {
                    let off = pos.sub_ref(&il).as_u64() as u32;
                    let rem_u = rem.as_u64() as u8;
                    let v = !((val << off) & mask_high_bits(rem_u));
                    return FlatLen::from_u64((v.leading_zeros() as u64).min(rem_u as u64));
                }
                let left_avail = il.sub_ref(pos);
                if rem <= left_avail {
                    return self.bit_lead_ones_at(init, pos, &rem);
                }
                let ol = self.bit_lead_ones_at(init, pos, &left_avail);
                if ol < left_avail {
                    return ol;
                }
                let rest = rem.sub_ref(&ol).as_u64() as u8;
                let v = !(val & mask_high_bits(rest));
                let or = (v.leading_zeros() as u64).min(rest as u64);
                ol.add_ref(&FlatLen::from_u64(or))
            }
            BitKind::Rep => {
                let base = self.store.left(nd);
                let bl = self.store.length(base);
                let (_, in_b) = pos.div_rem(&bl);
                let take1 = bl.sub_ref(&in_b);
                if rem <= take1 {
                    return self.bit_lead_ones_at(base, &in_b, &rem);
                }
                let o1 = self.bit_lead_ones_at(base, &in_b, &take1);
                if o1 < take1 {
                    return o1;
                }
                if self.store.is_all_ones(base) {
                    return rem;
                }
                let rest = rem.sub_ref(&o1);
                let blo = self.store.lead_ones(base);
                o1.add_ref(if rest <= blo { &rest } else { &blo })
            }
            BitKind::Cat | BitKind::DequeCons | BitKind::DequeSnoc => {
                let left = self.store.left(nd);
                let right = self.store.right(nd);
                let ll = self.store.length(left);
                if pos >= &ll {
                    return self.bit_lead_ones_at(right, &pos.sub_ref(&ll), &rem);
                }
                let left_avail = ll.sub_ref(pos);
                if rem <= left_avail {
                    return self.bit_lead_ones_at(left, pos, &rem);
                }
                let ol = self.bit_lead_ones_at(left, pos, &left_avail);
                if ol < left_avail {
                    return ol;
                }
                let rest = rem.sub_ref(&ol);
                let rlo = self.store.lead_ones(right);
                ol.add_ref(if rest <= rlo { &rest } else { &rlo })
            }
        }
    }

    pub fn prefix_hash_exact(&mut self, nd: u32, k: &FlatLen) -> (u64, u64, u64, u64) {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        if k.is_zero() {
            return (0, 0, 1, 1);
        }
        if k == &self.store.length(nd) {
            return (
                self.store.h1(nd),
                self.store.h2(nd),
                self.store.p1(nd),
                self.store.p2(nd),
            );
        }
        if k <= &self.store.lead_zeros(nd) {
            return zeros_hash_and_pow_len(k);
        }
        if k <= &self.store.lead_ones(nd) {
            return ones_hash_and_pow_len(k);
        }
        if k.fits_u64() && k.as_u64() <= 64 {
            let k8 = k.as_u64() as u8;
            let (h1, h2) = inline_hashes_msb(self.store.head64(nd) & mask_high_bits(k8), k8);
            return (h1, h2, SMALL_POW_B1[k8 as usize], SMALL_POW_B2[k8 as usize]);
        }
        match self.store.kind(nd) {
            BitKind::Empty => (0, 0, 1, 1),
            BitKind::Zeros => zeros_hash_and_pow_len(k),
            BitKind::Lit => {
                let k8 = k.as_u64() as u8;
                let (h1, h2) =
                    inline_hashes_msb(self.store.lit_or_head_val(nd) & mask_high_bits(k8), k8);
                (h1, h2, SMALL_POW_B1[k8 as usize], SMALL_POW_B2[k8 as usize])
            }
            BitKind::HeadBuf => {
                let tail = self.store.right(nd);
                let blen = self.store.buf_len(nd);
                let hl = FlatLen::from_u64(blen as u64);
                let (hh1, hh2) = inline_hashes_msb(self.store.lit_or_head_val(nd), blen);
                let hp1 = SMALL_POW_B1[blen as usize];
                let hp2 = SMALL_POW_B2[blen as usize];
                let (th1, th2, tp1, tp2) = self.prefix_hash_exact(tail, &k.sub_ref(&hl));
                (
                    add_mod_p1(mul_mod_p1(hh1, tp1), th1),
                    add_mod_p2(mul_mod_p2(hh2, tp2), th2),
                    mul_mod_p1(hp1, tp1),
                    mul_mod_p2(hp2, tp2),
                )
            }
            BitKind::TailBuf => {
                let init = self.store.left(nd);
                let il = self.store.length(init);
                if k <= &il {
                    return self.prefix_hash_exact(init, k);
                }
                let r8 = k.sub_ref(&il).as_u64() as u8;
                let (th1, th2) = inline_hashes_msb(self.store.tail_val(nd) & mask_high_bits(r8), r8);
                let tp1 = SMALL_POW_B1[r8 as usize];
                let tp2 = SMALL_POW_B2[r8 as usize];
                (
                    add_mod_p1(mul_mod_p1(self.store.h1(init), tp1), th1),
                    add_mod_p2(mul_mod_p2(self.store.h2(init), tp2), th2),
                    mul_mod_p1(self.store.p1(init), tp1),
                    mul_mod_p2(self.store.p2(init), tp2),
                )
            }
            BitKind::Rep => {
                let base = self.store.left(nd);
                let bl = self.store.length(base);
                let (full_cnt, rem) = k.div_rem(&bl);
                let (fh1, fh2, fp1, fp2) = if full_cnt.is_zero() {
                    (0, 0, 1, 1)
                } else if full_cnt.is_one() {
                    (
                        self.store.h1(base),
                        self.store.h2(base),
                        self.store.p1(base),
                        self.store.p2(base),
                    )
                } else {
                    let r1 = self.store.p1(base);
                    let r2 = self.store.p2(base);
                    (
                        mul_mod_p1(self.store.h1(base), geom_sum_mod_p1_len(r1, &full_cnt)),
                        mul_mod_p2(self.store.h2(base), geom_sum_mod_p2_len(r2, &full_cnt)),
                        pow_mod_p1_len(r1, &full_cnt),
                        pow_mod_p2_len(r2, &full_cnt),
                    )
                };
                if rem.is_zero() {
                    return (fh1, fh2, fp1, fp2);
                }
                let (rh1, rh2, rp1, rp2) = self.prefix_hash_exact(base, &rem);
                (
                    add_mod_p1(mul_mod_p1(fh1, rp1), rh1),
                    add_mod_p2(mul_mod_p2(fh2, rp2), rh2),
                    mul_mod_p1(fp1, rp1),
                    mul_mod_p2(fp2, rp2),
                )
            }
            BitKind::Cat | BitKind::DequeCons | BitKind::DequeSnoc => {
                let left = self.store.left(nd);
                let right = self.store.right(nd);
                let ll = self.store.length(left);
                if k <= &ll {
                    self.prefix_hash_exact(left, k)
                } else {
                    let (rh1, rh2, rp1, rp2) = self.prefix_hash_exact(right, &k.sub_ref(&ll));
                    (
                        add_mod_p1(mul_mod_p1(self.store.h1(left), rp1), rh1),
                        add_mod_p2(mul_mod_p2(self.store.h2(left), rp2), rh2),
                        mul_mod_p1(self.store.p1(left), rp1),
                        mul_mod_p2(self.store.p2(left), rp2),
                    )
                }
            }
        }
    }

    pub fn sub_hash_exact(&mut self, nd: u32, start: &FlatLen, len: &FlatLen) -> (u64, u64, u64, u64) {
        if len.is_zero() {
            return (0, 0, 1, 1);
        }
        if start.is_zero() {
            return self.prefix_hash_exact(nd, len);
        }
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        let ln = self.store.length(nd);
        let end = start.add_ref(len);
        if end <= self.store.lead_zeros(nd) || within_trail(start, &ln, &self.store.trail_zeros(nd)) {
            return zeros_hash_and_pow_len(len);
        }
        if end <= self.store.lead_ones(nd) || within_trail(start, &ln, &self.store.trail_ones(nd)) {
            return ones_hash_and_pow_len(len);
        }
        if len.fits_u64() && len.as_u64() <= 64 {
            let l8 = len.as_u64() as u8;
            let bits = self.bit_get_range64(nd, start, l8);
            let (h1, h2) = inline_hashes_msb(bits, l8);
            return (h1, h2, SMALL_POW_B1[l8 as usize], SMALL_POW_B2[l8 as usize]);
        }
        match self.store.kind(nd) {
            BitKind::Empty => (0, 0, 1, 1),
            BitKind::Zeros => zeros_hash_and_pow_len(len),
            BitKind::Lit => {
                let l8 = len.as_u64() as u8;
                let bits = (self.store.lit_or_head_val(nd) << (start.as_u64() as u32))
                    & mask_high_bits(l8);
                let (h1, h2) = inline_hashes_msb(bits, l8);
                (h1, h2, SMALL_POW_B1[l8 as usize], SMALL_POW_B2[l8 as usize])
            }
            BitKind::HeadBuf => {
                let tail = self.store.right(nd);
                let hl = FlatLen::from_u64(self.store.buf_len(nd) as u64);
                if start >= &hl {
                    return self.sub_hash_exact(tail, &start.sub_ref(&hl), len);
                }
                let left_n = hl.sub_ref(start).as_u64() as u8;
                let lb = (self.store.lit_or_head_val(nd) << (start.as_u64() as u32))
                    & mask_high_bits(left_n);
                let (lh1, lh2) = inline_hashes_msb(lb, left_n);
                let lp1 = SMALL_POW_B1[left_n as usize];
                let lp2 = SMALL_POW_B2[left_n as usize];
                let (rh1, rh2, rp1, rp2) =
                    self.prefix_hash_exact(tail, &len.sub_ref(&FlatLen::from_u64(left_n as u64)));
                (
                    add_mod_p1(mul_mod_p1(lh1, rp1), rh1),
                    add_mod_p2(mul_mod_p2(lh2, rp2), rh2),
                    mul_mod_p1(lp1, rp1),
                    mul_mod_p2(lp2, rp2),
                )
            }
            BitKind::TailBuf => {
                let init = self.store.left(nd);
                let il = self.store.length(init);
                let val = self.store.tail_val(nd);
                if end <= il {
                    return self.sub_hash_exact(init, start, len);
                }
                if start >= &il {
                    let l8 = len.as_u64() as u8;
                    let off = start.sub_ref(&il).as_u64() as u32;
                    let bits = (val << off) & mask_high_bits(l8);
                    let (h1, h2) = inline_hashes_msb(bits, l8);
                    return (h1, h2, SMALL_POW_B1[l8 as usize], SMALL_POW_B2[l8 as usize]);
                }
                let left_len = il.sub_ref(start);
                let right_n = end.sub_ref(&il).as_u64() as u8;
                let (lh1, lh2, lp1, lp2) = self.sub_hash_exact(init, start, &left_len);
                let (rh1, rh2) = inline_hashes_msb(val & mask_high_bits(right_n), right_n);
                let rp1 = SMALL_POW_B1[right_n as usize];
                let rp2 = SMALL_POW_B2[right_n as usize];
                (
                    add_mod_p1(mul_mod_p1(lh1, rp1), rh1),
                    add_mod_p2(mul_mod_p2(lh2, rp2), rh2),
                    mul_mod_p1(lp1, rp1),
                    mul_mod_p2(lp2, rp2),
                )
            }
            BitKind::Rep => {
                let base = self.store.left(nd);
                let bl = self.store.length(base);
                let (_, in_b) = start.div_rem(&bl);
                let first_avail = bl.sub_ref(&in_b);
                if len <= &first_avail {
                    return self.sub_hash_exact(base, &in_b, len);
                }
                let (h1_a, h2_a, p1_a, p2_a) = self.sub_hash_exact(base, &in_b, &first_avail);
                let rem_after = len.sub_ref(&first_avail);
                let (full_cnt, tail_rem) = rem_after.div_rem(&bl);
                let (mut ah1, mut ah2, mut ap1, mut ap2) = (h1_a, h2_a, p1_a, p2_a);
                if !full_cnt.is_zero() {
                    let r1 = self.store.p1(base);
                    let r2 = self.store.p2(base);
                    let fh1 = mul_mod_p1(self.store.h1(base), geom_sum_mod_p1_len(r1, &full_cnt));
                    let fh2 = mul_mod_p2(self.store.h2(base), geom_sum_mod_p2_len(r2, &full_cnt));
                    let fp1 = pow_mod_p1_len(r1, &full_cnt);
                    let fp2 = pow_mod_p2_len(r2, &full_cnt);
                    ah1 = add_mod_p1(mul_mod_p1(ah1, fp1), fh1);
                    ah2 = add_mod_p2(mul_mod_p2(ah2, fp2), fh2);
                    ap1 = mul_mod_p1(ap1, fp1);
                    ap2 = mul_mod_p2(ap2, fp2);
                }
                if !tail_rem.is_zero() {
                    let (th1, th2, tp1, tp2) = self.prefix_hash_exact(base, &tail_rem);
                    ah1 = add_mod_p1(mul_mod_p1(ah1, tp1), th1);
                    ah2 = add_mod_p2(mul_mod_p2(ah2, tp2), th2);
                    ap1 = mul_mod_p1(ap1, tp1);
                    ap2 = mul_mod_p2(ap2, tp2);
                }
                (ah1, ah2, ap1, ap2)
            }
            BitKind::Cat | BitKind::DequeCons | BitKind::DequeSnoc => {
                let left = self.store.left(nd);
                let right = self.store.right(nd);
                let ll = self.store.length(left);
                if end <= ll {
                    self.sub_hash_exact(left, start, len)
                } else if start >= &ll {
                    self.sub_hash_exact(right, &start.sub_ref(&ll), len)
                } else {
                    let left_len = ll.sub_ref(start);
                    let right_len = end.sub_ref(&ll);
                    let (lh1, lh2, lp1, lp2) = self.sub_hash_exact(left, start, &left_len);
                    let (rh1, rh2, rp1, rp2) = self.prefix_hash_exact(right, &right_len);
                    (
                        add_mod_p1(mul_mod_p1(lh1, rp1), rh1),
                        add_mod_p2(mul_mod_p2(lh2, rp2), rh2),
                        mul_mod_p1(lp1, rp1),
                        mul_mod_p2(lp2, rp2),
                    )
                }
            }
        }
    }

    // =========================================================================
    // Zero-Slicing `verify_overlap` (`Transport(L,X,Y,R)`) + `RepMod` + `CTL_TRANS`
    // =========================================================================

    pub fn verify_overlap(
        &mut self,
        a: u32,
        b: u32,
        off: FlatOff,
        budget: &mut u64,
    ) -> Option<bool> {
        if *budget == 0 {
            return None;
        }
        *budget -= 1;
        self.stats.l1_steps += 1;
        self.stats.transport_steps += 1;

        let la = self.store.length(a);
        let lb = self.store.length(b);
        let (ov_lo, ov_len, b_start) = match off.overlap_bounds(&la, &lb) {
            Some(v) => v,
            None => return Some(true),
        };
        let ov_hi = ov_lo.add_ref(&ov_len);
        let b_end = b_start.add_ref(&ov_len);

        // 1. Exact aligned pointer / full-length / prefix O(1) checks
        if off.is_zero() {
            if a == b {
                self.stats.transport_cache_hits += 1;
                return Some(true);
            }
            if la == lb {
                if self.store.h1(a) != self.store.h1(b)
                    || self.store.h2(a) != self.store.h2(b)
                    || self.store.head64(a) != self.store.head64(b)
                    || self.store.lead_zeros(a) != self.store.lead_zeros(b)
                    || self.store.lead_ones(a) != self.store.lead_ones(b)
                    || self.store.trail_zeros(a) != self.store.trail_zeros(b)
                    || self.store.trail_ones(a) != self.store.trail_ones(b)
                {
                    self.stats.transport_hash_rejects += 1;
                    return Some(false);
                }
            } else {
                let alz = self.store.lead_zeros(a);
                let blz = self.store.lead_zeros(b);
                let mlz = if alz <= blz { alz } else { blz };
                if ov_len > mlz && alz != blz {
                    return Some(false);
                }
            }
        }

        // 1b. O(1) `head64` overlap pre-filter
        if ov_lo.fits_u64() && b_start.fits_u64() {
            let ao = ov_lo.as_u64();
            let bo = b_start.as_u64();
            if ao < 64 && bo < 64 {
                let avail = (64 - ao).min(64 - bo).min(ov_len.saturating_u64()) as u8;
                if avail > 0 {
                    let mask = mask_high_bits(avail);
                    let va = (self.store.head64(a) << (ao as u32)) & mask;
                    let vb = (self.store.head64(b) << (bo as u32)) & mask;
                    if va != vb {
                        return Some(false);
                    }
                    if ov_len.fits_u64() && ov_len.as_u64() == (avail as u64) {
                        return Some(true);
                    }
                }
            }
        }

        // 2. Exact O(1) unary-run overlap checks
        let a_all_zero = self.store.is_all_zeros(a)
            || ov_hi <= self.store.lead_zeros(a)
            || within_trail(&ov_lo, &la, &self.store.trail_zeros(a));
        let b_all_zero = self.store.is_all_zeros(b)
            || b_end <= self.store.lead_zeros(b)
            || within_trail(&b_start, &lb, &self.store.trail_zeros(b));
        if a_all_zero && b_all_zero {
            return Some(true);
        }
        let a_all_one = self.store.is_all_ones(a)
            || ov_hi <= self.store.lead_ones(a)
            || within_trail(&ov_lo, &la, &self.store.trail_ones(a));
        let b_all_one = self.store.is_all_ones(b)
            || b_end <= self.store.lead_ones(b)
            || within_trail(&b_start, &lb, &self.store.trail_ones(b));
        if a_all_one && b_all_one {
            return Some(true);
        }
        if (a_all_zero && b_all_one) || (a_all_one && b_all_zero) {
            return Some(false);
        }
        if a_all_zero {
            return Some(self.bit_lead_zeros_at(b, &b_start, &ov_len) == ov_len);
        }
        if b_all_zero {
            return Some(self.bit_lead_zeros_at(a, &ov_lo, &ov_len) == ov_len);
        }
        if a_all_one {
            return Some(self.bit_lead_ones_at(b, &b_start, &ov_len) == ov_len);
        }
        if b_all_one {
            return Some(self.bit_lead_ones_at(a, &ov_lo, &ov_len) == ov_len);
        }

        // 3. Exact small-overlap leaf check (`ov_len <= 64`)
        if ov_len.fits_u64() && ov_len.as_u64() <= 64 {
            let l8 = ov_len.as_u64() as u8;
            self.stats.transport_leaf_checks += 1;
            let va = self.bit_get_range64(a, &ov_lo, l8);
            let vb = self.bit_get_range64(b, &b_start, l8);
            return Some(va == vb);
        }

        // 4. Lock-free flat `CTL_TRANS` cache lookup (keyed by monotonic UIDs -> 0 ABA!)
        let ua = self.store.uid(a);
        let ub = self.store.uid(b);
        let cache_key = if ua >= 3 && ub >= 3 {
            let k = CtlTransTable::canonical_key(ua, ub, &off);
            if self.store.trans.contains(k.0, k.1, &k.2) {
                self.stats.transport_cache_hits += 1;
                return Some(true);
            }
            Some(k)
        } else {
            None
        };

        let ka = self.store.kind(a);
        let kb = self.store.kind(b);

        // 5. Fast O(1) `HeadBuf` & `TailBuf` unwrapping
        if ka == BitKind::HeadBuf {
            let tail = self.store.right(a);
            let hl = FlatLen::from_u64(self.store.buf_len(a) as u64);
            let aval = self.store.lit_or_head_val(a);
            if ov_lo < hl {
                let p_hi = if ov_hi <= hl { ov_hi } else { hl };
                let plen = p_hi.sub_ref(&ov_lo).as_u64() as u8;
                let va = (aval << (ov_lo.as_u64() as u32)) & mask_high_bits(plen);
                let vb = self.bit_get_range64(b, &b_start, plen);
                if va != vb {
                    return Some(false);
                }
            }
            let ok = if ov_hi <= hl {
                true
            } else {
                self.verify_overlap(tail, b, off.sub_len(&hl), budget)?
            };
            if ok {
                if let Some(k) = cache_key {
                    self.store.trans.insert(k.0, k.1, &k.2);
                }
            }
            return Some(ok);
        }
        if kb == BitKind::HeadBuf {
            let tail = self.store.right(b);
            let hl = FlatLen::from_u64(self.store.buf_len(b) as u64);
            let bval = self.store.lit_or_head_val(b);
            if b_start < hl {
                let bp_hi = if b_end <= hl { b_end } else { hl };
                let plen = bp_hi.sub_ref(&b_start).as_u64() as u8;
                let va = self.bit_get_range64(a, &ov_lo, plen);
                let vb = (bval << (b_start.as_u64() as u32)) & mask_high_bits(plen);
                if va != vb {
                    return Some(false);
                }
            }
            let ok = if b_end <= hl {
                true
            } else {
                self.verify_overlap(a, tail, off.add_len(&hl), budget)?
            };
            if ok {
                if let Some(k) = cache_key {
                    self.store.trans.insert(k.0, k.1, &k.2);
                }
            }
            return Some(ok);
        }
        if ka == BitKind::TailBuf {
            let init = self.store.left(a);
            let il = self.store.length(init);
            let aval = self.store.tail_val(a);
            if ov_hi > il {
                let p_lo = if ov_lo >= il { ov_lo } else { il };
                let plen = ov_hi.sub_ref(&p_lo).as_u64() as u8;
                let va = (aval << (p_lo.sub_ref(&il).as_u64() as u32)) & mask_high_bits(plen);
                let vb_off = b_start.add_ref(&p_lo.sub_ref(&ov_lo));
                let vb = self.bit_get_range64(b, &vb_off, plen);
                if va != vb {
                    return Some(false);
                }
            }
            let ok = if ov_lo >= il {
                true
            } else {
                self.verify_overlap(init, b, off, budget)?
            };
            if ok {
                if let Some(k) = cache_key {
                    self.store.trans.insert(k.0, k.1, &k.2);
                }
            }
            return Some(ok);
        }
        if kb == BitKind::TailBuf {
            let init = self.store.left(b);
            let il = self.store.length(init);
            let bval = self.store.tail_val(b);
            if b_end > il {
                let bp_lo = if b_start >= il { b_start } else { il };
                let plen = b_end.sub_ref(&bp_lo).as_u64() as u8;
                let va_off = ov_lo.add_ref(&bp_lo.sub_ref(&b_start));
                let va = self.bit_get_range64(a, &va_off, plen);
                let vb = (bval << (bp_lo.sub_ref(&il).as_u64() as u32)) & mask_high_bits(plen);
                if va != vb {
                    return Some(false);
                }
            }
            let ok = if b_start >= il {
                true
            } else {
                self.verify_overlap(a, init, off, budget)?
            };
            if ok {
                if let Some(k) = cache_key {
                    self.store.trans.insert(k.0, k.1, &k.2);
                }
            }
            return Some(ok);
        }

        // 6. Aligned O(1) Head/Tail sharing skip
        if off.is_zero() && ka.is_internal() && kb.is_internal() {
            let al = self.store.left(a);
            let ar = self.store.right(a);
            let bl = self.store.left(b);
            let br = self.store.right(b);
            if al == bl {
                let ok = self.verify_overlap(ar, br, FlatOff::ZERO, budget)?;
                if ok {
                    if let Some(k) = cache_key {
                        self.store.trans.insert(k.0, k.1, &k.2);
                    }
                }
                return Some(ok);
            }
            if la == lb && ar == br {
                let ok = self.verify_overlap(al, bl, FlatOff::ZERO, budget)?;
                if ok {
                    if let Some(k) = cache_key {
                        self.store.trans.insert(k.0, k.1, &k.2);
                    }
                }
                return Some(ok);
            }
        }

        // 7. Algebraic Conjugate Power Rule & Fine-Wilf for `Rep` vs `Rep`
        if ka == BitKind::Rep && kb == BitKind::Rep {
            let ba = self.store.left(a);
            let bb = self.store.left(b);
            let pa = self.store.length(ba);
            let pb = self.store.length(bb);
            if pa == pb && ov_len >= pa {
                let shift = off.euclid_rem(&pa);
                if shift.is_zero() && ba == bb {
                    self.stats.transport_conj_hits += 1;
                    if let Some(k) = cache_key {
                        self.store.trans.insert(k.0, k.1, &k.2);
                    }
                    return Some(true);
                }
                let ok1 = self.verify_overlap(ba, bb, FlatOff::from_len(&shift), budget)?;
                let ok2 = if ok1 {
                    self.verify_overlap(ba, bb, FlatOff::from_len(&shift).sub_len(&pa), budget)?
                } else {
                    false
                };
                if ok2 {
                    self.stats.transport_conj_hits += 1;
                    if let Some(k) = cache_key {
                        self.store.trans.insert(k.0, k.1, &k.2);
                    }
                }
                return Some(ok2);
            }
            let fw = if pa == pb {
                pa
            } else {
                pa.add_ref(&pb).sub_ref(&FlatLen::gcd(&pa, &pb))
            };
            let check = if ov_len <= fw { ov_len } else { fw };
            let ok = self.transport_rep_window_eq(a, &ov_lo, b, &b_start, &check, &pa, &pb);
            if ok {
                if ov_len > fw {
                    self.stats.transport_conj_hits += 1;
                }
                if let Some(k) = cache_key {
                    self.store.trans.insert(k.0, k.1, &k.2);
                }
            }
            return Some(ok);
        }

        // 8a. Single-Child Non-Branching Descent BEFORE 2-way split
        if ka.is_internal() {
            let al = self.store.left(a);
            let ar = self.store.right(a);
            let ll = self.store.length(al);
            if ov_hi <= ll {
                let ok = self.verify_overlap(al, b, off, budget)?;
                if ok {
                    if let Some(k) = cache_key {
                        self.store.trans.insert(k.0, k.1, &k.2);
                    }
                }
                return Some(ok);
            }
            if ov_lo >= ll {
                let ok = self.verify_overlap(ar, b, off.sub_len(&ll), budget)?;
                if ok {
                    if let Some(k) = cache_key {
                        self.store.trans.insert(k.0, k.1, &k.2);
                    }
                }
                return Some(ok);
            }
        }
        if kb.is_internal() {
            let bl = self.store.left(b);
            let br = self.store.right(b);
            let ll = self.store.length(bl);
            if b_end <= ll {
                let ok = self.verify_overlap(a, bl, off, budget)?;
                if ok {
                    if let Some(k) = cache_key {
                        self.store.trans.insert(k.0, k.1, &k.2);
                    }
                }
                return Some(ok);
            }
            if b_start >= ll {
                let ok = self.verify_overlap(a, br, off.add_len(&ll), budget)?;
                if ok {
                    if let Some(k) = cache_key {
                        self.store.trans.insert(k.0, k.1, &k.2);
                    }
                }
                return Some(ok);
            }
        }

        // 8a-RepMod: Period-Modulo `RepMod` canonicalization + 1-copy/2-copy reduction!
        if ka == BitKind::Rep {
            let ba = self.store.left(a);
            let pa = self.store.length(ba);
            let (c0, in_a) = ov_lo.div_rem(&pa);
            if in_a.add_ref(&ov_len) <= pa {
                self.stats.rep_mod_hits += 1;
                let ok = self.verify_overlap(ba, b, off.sub_len(&pa.mul_ref(&c0)), budget)?;
                if ok {
                    if let Some(k) = cache_key {
                        self.store.trans.insert(k.0, k.1, &k.2);
                    }
                }
                return Some(ok);
            }
            if ov_len <= pa {
                self.stats.rep_mod_hits += 1;
                let off1 = FlatOff::from_diff(&in_a, &b_start);
                let ok1 = self.verify_overlap(ba, b, off1, budget)?;
                let ok = if ok1 {
                    self.verify_overlap(ba, b, off1.sub_len(&pa), budget)?
                } else {
                    false
                };
                if ok {
                    if let Some(k) = cache_key {
                        self.store.trans.insert(k.0, k.1, &k.2);
                    }
                }
                return Some(ok);
            }
            if !c0.is_zero() && b_end == lb {
                self.stats.rep_mod_hits += 1;
                let ok = self.verify_overlap(a, b, FlatOff::from_len(&in_a), budget)?;
                if ok {
                    if let Some(k) = cache_key {
                        self.store.trans.insert(k.0, k.1, &k.2);
                    }
                }
                return Some(ok);
            }
        }
        if kb == BitKind::Rep {
            let bb = self.store.left(b);
            let pb = self.store.length(bb);
            let (c0, in_b) = b_start.div_rem(&pb);
            if in_b.add_ref(&ov_len) <= pb {
                self.stats.rep_mod_hits += 1;
                let ok = self.verify_overlap(a, bb, off.add_len(&pb.mul_ref(&c0)), budget)?;
                if ok {
                    if let Some(k) = cache_key {
                        self.store.trans.insert(k.0, k.1, &k.2);
                    }
                }
                return Some(ok);
            }
            if ov_len <= pb {
                self.stats.rep_mod_hits += 1;
                let off1 = FlatOff::from_diff(&ov_lo, &in_b);
                let ok1 = self.verify_overlap(a, bb, off1, budget)?;
                let ok = if ok1 {
                    self.verify_overlap(a, bb, off1.add_len(&pb), budget)?
                } else {
                    false
                };
                if ok {
                    if let Some(k) = cache_key {
                        self.store.trans.insert(k.0, k.1, &k.2);
                    }
                }
                return Some(ok);
            }
            if !c0.is_zero() && ov_hi == la {
                self.stats.rep_mod_hits += 1;
                let ok = self.verify_overlap(a, b, FlatOff::from_neg_len(&in_b), budget)?;
                if ok {
                    if let Some(k) = cache_key {
                        self.store.trans.insert(k.0, k.1, &k.2);
                    }
                }
                return Some(ok);
            }
        }

        // 8b. 2-way split (larger length first)
        let expand_a = ka.is_internal() && (!kb.is_internal() || la >= lb);
        let ok = if expand_a {
            let al = self.store.left(a);
            let ar = self.store.right(a);
            let ok_l = self.verify_overlap(al, b, off, budget)?;
            if ok_l {
                self.verify_overlap(ar, b, off.sub_len(&self.store.length(al)), budget)?
            } else {
                false
            }
        } else if kb.is_internal() {
            let bl = self.store.left(b);
            let br = self.store.right(b);
            let ok_l = self.verify_overlap(a, bl, off, budget)?;
            if ok_l {
                self.verify_overlap(a, br, off.add_len(&self.store.length(bl)), budget)?
            } else {
                false
            }
        } else {
            false
        };

        if ok {
            if let Some(k) = cache_key {
                self.store.trans.insert(k.0, k.1, &k.2);
            }
        }
        Some(ok)
    }

    fn transport_rep_window_eq(
        &mut self,
        a: u32,
        oa: &FlatLen,
        b: u32,
        ob: &FlatLen,
        check: &FlatLen,
        pa: &FlatLen,
        pb: &FlatLen,
    ) -> bool {
        if pb >= pa {
            let bb = self.store.left(b);
            let mut pos = FlatLen::ZERO;
            while &pos < check {
                let (_, in_b) = ob.add_ref(&pos).div_rem(pb);
                let avail_b = pb.sub_ref(&in_b);
                let rem_c = check.sub_ref(&pos);
                let take = if avail_b <= rem_c { avail_b } else { rem_c };
                if !self.transport_range_sync(a, &oa.add_ref(&pos), bb, &in_b, &take) {
                    return false;
                }
                pos = pos.add_ref(&take);
            }
            true
        } else {
            let ab = self.store.left(a);
            let mut pos = FlatLen::ZERO;
            while &pos < check {
                let (_, in_a) = oa.add_ref(&pos).div_rem(pa);
                let avail_a = pa.sub_ref(&in_a);
                let rem_c = check.sub_ref(&pos);
                let take = if avail_a <= rem_c { avail_a } else { rem_c };
                if !self.transport_range_sync(ab, &in_a, b, &ob.add_ref(&pos), &take) {
                    return false;
                }
                pos = pos.add_ref(&take);
            }
            true
        }
    }

    pub fn transport_range_sync(
        &mut self,
        a: u32,
        oa: &FlatLen,
        b: u32,
        ob: &FlatLen,
        lim: &FlatLen,
    ) -> bool {
        self.stats.l1_steps += 1;
        self.stats.transport_steps += 1;
        if lim.is_zero() {
            return true;
        }
        if oa == ob && a == b {
            return true;
        }
        let la = self.store.length(a);
        let lb = self.store.length(b);
        let off = FlatOff::from_diff(oa, ob);
        if let Some((ov_lo, ov_len, _)) = off.overlap_bounds(&la, &lb) {
            if &ov_lo == oa && &ov_len == lim {
                if !lim.fits_u64() || lim.as_u64() > 64 {
                    let (ha1, ha2, _, _) = self.sub_hash_exact(a, oa, lim);
                    let (hb1, hb2, _, _) = self.sub_hash_exact(b, ob, lim);
                    if ha1 != hb1 || ha2 != hb2 {
                        self.stats.transport_hash_rejects += 1;
                        return false;
                    }
                }
                let mut budget = TRANSPORT_DEFAULT_BUDGET;
                if let Some(res) = self.verify_overlap(a, b, off, &mut budget) {
                    return res;
                }
                self.stats.transport_fallbacks += 1;
            }
        }
        self.transport_window_sync(a, oa, b, ob, lim)
    }

    fn transport_window_sync(
        &mut self,
        a: u32,
        oa: &FlatLen,
        b: u32,
        ob: &FlatLen,
        lim: &FlatLen,
    ) -> bool {
        self.stats.l1_steps += 1;
        self.stats.transport_steps += 1;
        if lim.is_zero() || (oa == ob && a == b) {
            return true;
        }
        if self.store.is_all_zeros(a) && self.store.is_all_zeros(b) {
            return true;
        }
        if self.store.is_all_ones(a) && self.store.is_all_ones(b) {
            return true;
        }
        if self.store.is_all_zeros(a) {
            return &self.bit_lead_zeros_at(b, ob, lim) == lim;
        }
        if self.store.is_all_zeros(b) {
            return &self.bit_lead_zeros_at(a, oa, lim) == lim;
        }
        if self.store.is_all_ones(a) {
            return &self.bit_lead_ones_at(b, ob, lim) == lim;
        }
        if self.store.is_all_ones(b) {
            return &self.bit_lead_ones_at(a, oa, lim) == lim;
        }
        if lim.fits_u64() && lim.as_u64() <= 64 {
            let l8 = lim.as_u64() as u8;
            self.stats.transport_leaf_checks += 1;
            return self.bit_get_range64(a, oa, l8) == self.bit_get_range64(b, ob, l8);
        }
        let ka = self.store.kind(a);
        let kb = self.store.kind(b);
        if ka == BitKind::HeadBuf {
            let tail = self.store.right(a);
            let hl = FlatLen::from_u64(self.store.buf_len(a) as u64);
            let aval = self.store.lit_or_head_val(a);
            if oa >= &hl {
                return self.transport_window_sync(tail, &oa.sub_ref(&hl), b, ob, lim);
            }
            let a_end = oa.add_ref(lim);
            if a_end <= hl {
                let l8 = lim.as_u64() as u8;
                let va = (aval << (oa.as_u64() as u32)) & mask_high_bits(l8);
                return va == self.bit_get_range64(b, ob, l8);
            }
            let left_n = hl.sub_ref(oa).as_u64() as u8;
            let va = (aval << (oa.as_u64() as u32)) & mask_high_bits(left_n);
            if va != self.bit_get_range64(b, ob, left_n) {
                return false;
            }
            let ln_u = FlatLen::from_u64(left_n as u64);
            return self.transport_window_sync(
                tail,
                &FlatLen::ZERO,
                b,
                &ob.add_ref(&ln_u),
                &lim.sub_ref(&ln_u),
            );
        }
        if kb == BitKind::HeadBuf {
            return self.transport_window_sync(b, ob, a, oa, lim);
        }
        if ka == BitKind::TailBuf {
            let init = self.store.left(a);
            let il = self.store.length(init);
            let aval = self.store.tail_val(a);
            let a_end = oa.add_ref(lim);
            if a_end <= il {
                return self.transport_window_sync(init, oa, b, ob, lim);
            }
            if oa >= &il {
                let l8 = lim.as_u64() as u8;
                let va = (aval << (oa.sub_ref(&il).as_u64() as u32)) & mask_high_bits(l8);
                return va == self.bit_get_range64(b, ob, l8);
            }
            let left_len = il.sub_ref(oa);
            let right_n = a_end.sub_ref(&il).as_u64() as u8;
            let va = aval & mask_high_bits(right_n);
            if va != self.bit_get_range64(b, &ob.add_ref(&left_len), right_n) {
                return false;
            }
            return self.transport_window_sync(init, oa, b, ob, &left_len);
        }
        if kb == BitKind::TailBuf {
            return self.transport_window_sync(b, ob, a, oa, lim);
        }
        if ka.is_internal() {
            let al = self.store.left(a);
            let ar = self.store.right(a);
            let ll = self.store.length(al);
            if oa >= &ll {
                return self.transport_window_sync(ar, &oa.sub_ref(&ll), b, ob, lim);
            }
            if oa.add_ref(lim) <= ll {
                return self.transport_window_sync(al, oa, b, ob, lim);
            }
        }
        if kb.is_internal() {
            let bl = self.store.left(b);
            let br = self.store.right(b);
            let ll = self.store.length(bl);
            if ob >= &ll {
                return self.transport_window_sync(a, oa, br, &ob.sub_ref(&ll), lim);
            }
            if ob.add_ref(lim) <= ll {
                return self.transport_window_sync(a, oa, bl, ob, lim);
            }
        }
        if ka == BitKind::Rep {
            let ba = self.store.left(a);
            let pa = self.store.length(ba);
            let (_, in_a) = oa.div_rem(&pa);
            if in_a.add_ref(lim) <= pa {
                return self.transport_window_sync(ba, &in_a, b, ob, lim);
            }
        }
        if kb == BitKind::Rep {
            let bb = self.store.left(b);
            let pb = self.store.length(bb);
            let (_, in_b) = ob.div_rem(&pb);
            if in_b.add_ref(lim) <= pb {
                return self.transport_window_sync(a, oa, bb, &in_b, lim);
            }
        }
        if ka == BitKind::Rep && kb == BitKind::Rep {
            let ba = self.store.left(a);
            let bb = self.store.left(b);
            let pa = self.store.length(ba);
            let pb = self.store.length(bb);
            if pa == pb && oa.div_rem(&pa).1 == ob.div_rem(&pa).1 && ba == bb {
                return true;
            }
            let fw = if pa == pb {
                pa
            } else {
                pa.add_ref(&pb).sub_ref(&FlatLen::gcd(&pa, &pb))
            };
            let check = if lim <= &fw { *lim } else { fw };
            let ok = self.transport_rep_window_eq(a, oa, b, ob, &check, &pa, &pb);
            if ok && lim > &fw {
                self.stats.transport_conj_hits += 1;
            }
            return ok;
        }
        let expand_a = ka.is_internal() && (!kb.is_internal() || self.store.length(a) >= self.store.length(b));
        if expand_a {
            let al = self.store.left(a);
            let ar = self.store.right(a);
            let left_lim = self.store.length(al).sub_ref(oa);
            self.transport_window_sync(al, oa, b, ob, &left_lim)
                && self.transport_window_sync(
                    ar,
                    &FlatLen::ZERO,
                    b,
                    &ob.add_ref(&left_lim),
                    &lim.sub_ref(&left_lim),
                )
        } else if kb.is_internal() {
            let bl = self.store.left(b);
            let br = self.store.right(b);
            let left_lim = self.store.length(bl).sub_ref(ob);
            self.transport_window_sync(a, oa, bl, ob, &left_lim)
                && self.transport_window_sync(
                    a,
                    &oa.add_ref(&left_lim),
                    br,
                    &FlatLen::ZERO,
                    &lim.sub_ref(&left_lim),
                )
        } else {
            false
        }
    }

    pub fn transport_lcp_sync(
        &mut self,
        a: u32,
        oa: &FlatLen,
        b: u32,
        ob: &FlatLen,
        lim: &FlatLen,
    ) -> FlatLen {
        self.stats.l1_steps += 1;
        self.stats.transport_steps += 1;
        self.stats.transport_lcp_steps += 1;
        if lim.is_zero() {
            return FlatLen::ZERO;
        }
        if a == b && oa == ob {
            return *lim;
        }
        if self.store.is_all_zeros(a) {
            return self.bit_lead_zeros_at(b, ob, lim);
        }
        if self.store.is_all_zeros(b) {
            return self.bit_lead_zeros_at(a, oa, lim);
        }
        if self.store.is_all_ones(a) {
            return self.bit_lead_ones_at(b, ob, lim);
        }
        if self.store.is_all_ones(b) {
            return self.bit_lead_ones_at(a, oa, lim);
        }
        if oa.is_zero() && ob.is_zero() {
            let ha = self.store.head64(a);
            let hb = self.store.head64(b);
            if ha != hb {
                let diff = FlatLen::from_u64((ha ^ hb).leading_zeros() as u64);
                return if &diff <= lim { diff } else { *lim };
            }
            let alz = self.store.lead_zeros(a);
            let blz = self.store.lead_zeros(b);
            if alz != blz {
                let m = if alz <= blz { alz } else { blz };
                return if &m <= lim { m } else { *lim };
            }
            let alo = self.store.lead_ones(a);
            let blo = self.store.lead_ones(b);
            if alo != blo {
                let m = if alo <= blo { alo } else { blo };
                return if &m <= lim { m } else { *lim };
            }
        }
        if lim.fits_u64() && lim.as_u64() <= 64 {
            let l8 = lim.as_u64() as u8;
            self.stats.transport_leaf_checks += 1;
            let va = self.bit_get_range64(a, oa, l8);
            let vb = self.bit_get_range64(b, ob, l8);
            let diff = va ^ vb;
            return if diff == 0 {
                *lim
            } else {
                FlatLen::from_u64((diff.leading_zeros() as u64).min(l8 as u64))
            };
        }

        let off = FlatOff::from_diff(oa, ob);
        let ua = self.store.uid(a);
        let ub = self.store.uid(b);
        let cache_key = if ua >= 3 && ub >= 3 {
            let k = CtlTransTable::canonical_key(ua, ub, &off);
            if self.store.trans.contains(k.0, k.1, &k.2) {
                self.stats.transport_cache_hits += 1;
                return *lim;
            }
            Some(k)
        } else {
            None
        };

        let ka = self.store.kind(a);
        let kb = self.store.kind(b);

        if ka == BitKind::HeadBuf {
            let tail = self.store.right(a);
            let hl = FlatLen::from_u64(self.store.buf_len(a) as u64);
            let aval = self.store.lit_or_head_val(a);
            if oa >= &hl {
                return self.transport_lcp_sync(tail, &oa.sub_ref(&hl), b, ob, lim);
            }
            let avail = hl.sub_ref(oa);
            let take = if lim <= &avail {
                lim.as_u64() as u8
            } else {
                avail.as_u64() as u8
            };
            let va = (aval << (oa.as_u64() as u32)) & mask_high_bits(take);
            let vb = self.bit_get_range64(b, ob, take);
            let diff = va ^ vb;
            if diff != 0 {
                return FlatLen::from_u64((diff.leading_zeros() as u64).min(take as u64));
            }
            if lim <= &avail {
                return *lim;
            }
            let take_l = FlatLen::from_u64(take as u64);
            let l2 = self.transport_lcp_sync(
                tail,
                &FlatLen::ZERO,
                b,
                &ob.add_ref(&take_l),
                &lim.sub_ref(&take_l),
            );
            return take_l.add_ref(&l2);
        }
        if kb == BitKind::HeadBuf {
            return self.transport_lcp_sync(b, ob, a, oa, lim);
        }
        if ka == BitKind::TailBuf {
            let init = self.store.left(a);
            let il = self.store.length(init);
            let aval = self.store.tail_val(a);
            let a_end = oa.add_ref(lim);
            if a_end <= il {
                return self.transport_lcp_sync(init, oa, b, ob, lim);
            }
            if oa >= &il {
                let l8 = lim.as_u64() as u8;
                let va = (aval << (oa.sub_ref(&il).as_u64() as u32)) & mask_high_bits(l8);
                let vb = self.bit_get_range64(b, ob, l8);
                let diff = va ^ vb;
                return if diff == 0 {
                    *lim
                } else {
                    FlatLen::from_u64((diff.leading_zeros() as u64).min(l8 as u64))
                };
            }
            let left_lim = il.sub_ref(oa);
            let l1 = self.transport_lcp_sync(init, oa, b, ob, &left_lim);
            if l1 < left_lim {
                return l1;
            }
            let right_n = a_end.sub_ref(&il).as_u64() as u8;
            let va = aval & mask_high_bits(right_n);
            let vb = self.bit_get_range64(b, &ob.add_ref(&left_lim), right_n);
            let diff = va ^ vb;
            let l2 = if diff == 0 {
                right_n as u64
            } else {
                (diff.leading_zeros() as u64).min(right_n as u64)
            };
            return left_lim.add_ref(&FlatLen::from_u64(l2));
        }
        if kb == BitKind::TailBuf {
            return self.transport_lcp_sync(b, ob, a, oa, lim);
        }

        if ka.is_internal() {
            let al = self.store.left(a);
            let ar = self.store.right(a);
            let ll = self.store.length(al);
            if oa >= &ll {
                return self.transport_lcp_sync(ar, &oa.sub_ref(&ll), b, ob, lim);
            }
            if oa.add_ref(lim) <= ll {
                return self.transport_lcp_sync(al, oa, b, ob, lim);
            }
        }
        if kb.is_internal() {
            let bl = self.store.left(b);
            let br = self.store.right(b);
            let ll = self.store.length(bl);
            if ob >= &ll {
                return self.transport_lcp_sync(a, oa, br, &ob.sub_ref(&ll), lim);
            }
            if ob.add_ref(lim) <= ll {
                return self.transport_lcp_sync(a, oa, bl, ob, lim);
            }
        }
        if ka == BitKind::Rep {
            let ab = self.store.left(a);
            let pa = self.store.length(ab);
            let (_, in_a) = oa.div_rem(&pa);
            if in_a.add_ref(lim) <= pa {
                return self.transport_lcp_sync(ab, &in_a, b, ob, lim);
            }
        }
        if kb == BitKind::Rep {
            let bb = self.store.left(b);
            let pb = self.store.length(bb);
            let (_, in_b) = ob.div_rem(&pb);
            if in_b.add_ref(lim) <= pb {
                return self.transport_lcp_sync(a, oa, bb, &in_b, lim);
            }
        }

        if ka == BitKind::Rep && kb == BitKind::Rep {
            let ab = self.store.left(a);
            let bb = self.store.left(b);
            let pa = self.store.length(ab);
            let pb = self.store.length(bb);
            let res = if pa == pb && oa.div_rem(&pa).1 == ob.div_rem(&pa).1 && ab == bb {
                *lim
            } else {
                let fw = if pa == pb {
                    pa
                } else {
                    pa.add_ref(&pb).sub_ref(&FlatLen::gcd(&pa, &pb))
                };
                let check = if lim <= &fw { *lim } else { fw };
                let mut matched = FlatLen::ZERO;
                if pb >= pa {
                    while matched < check {
                        let (_, in_b) = ob.add_ref(&matched).div_rem(&pb);
                        let avail = pb.sub_ref(&in_b);
                        let rem = check.sub_ref(&matched);
                        let take = if avail <= rem { avail } else { rem };
                        let got = self.transport_lcp_sync(
                            a,
                            &oa.add_ref(&matched),
                            bb,
                            &in_b,
                            &take,
                        );
                        matched = matched.add_ref(&got);
                        if got < take {
                            return matched;
                        }
                    }
                } else {
                    while matched < check {
                        let (_, in_a) = oa.add_ref(&matched).div_rem(&pa);
                        let avail = pa.sub_ref(&in_a);
                        let rem = check.sub_ref(&matched);
                        let take = if avail <= rem { avail } else { rem };
                        let got = self.transport_lcp_sync(
                            ab,
                            &in_a,
                            b,
                            &ob.add_ref(&matched),
                            &take,
                        );
                        matched = matched.add_ref(&got);
                        if got < take {
                            return matched;
                        }
                    }
                }
                if lim > &fw {
                    self.stats.transport_conj_hits += 1;
                }
                *lim
            };
            if &res == lim {
                if let Some(k) = cache_key {
                    let la = self.store.length(a);
                    let lb = self.store.length(b);
                    if let Some((ov_lo, ov_len, _)) = off.overlap_bounds(&la, &lb) {
                        if &ov_lo == oa && &ov_len == lim {
                            self.store.trans.insert(k.0, k.1, &k.2);
                        }
                    }
                }
            }
            return res;
        }

        let expand_a = ka.is_internal() && (!kb.is_internal() || self.store.length(a) >= self.store.length(b));
        let res = if expand_a {
            let al = self.store.left(a);
            let ar = self.store.right(a);
            let left_lim = self.store.length(al).sub_ref(oa);
            let l1 = self.transport_lcp_sync(al, oa, b, ob, &left_lim);
            if l1 < left_lim {
                return l1;
            }
            let l2 = self.transport_lcp_sync(
                ar,
                &FlatLen::ZERO,
                b,
                &ob.add_ref(&left_lim),
                &lim.sub_ref(&left_lim),
            );
            left_lim.add_ref(&l2)
        } else {
            let bl = self.store.left(b);
            let br = self.store.right(b);
            let left_lim = self.store.length(bl).sub_ref(ob);
            let l1 = self.transport_lcp_sync(a, oa, bl, ob, &left_lim);
            if l1 < left_lim {
                return l1;
            }
            let l2 = self.transport_lcp_sync(
                a,
                &oa.add_ref(&left_lim),
                br,
                &FlatLen::ZERO,
                &lim.sub_ref(&left_lim),
            );
            left_lim.add_ref(&l2)
        };

        if &res == lim {
            if let Some(k) = cache_key {
                let la = self.store.length(a);
                let lb = self.store.length(b);
                if let Some((ov_lo, ov_len, _)) = off.overlap_bounds(&la, &lb) {
                    if &ov_lo == oa && &ov_len == lim {
                        self.store.trans.insert(k.0, k.1, &k.2);
                    }
                }
            }
        }
        res
    }

    #[inline]
    pub fn bit_eq_sync(&mut self, a: u32, b: u32) -> bool {
        if a == b {
            return true;
        }
        let la = self.store.length(a);
        if la != self.store.length(b) {
            return false;
        }
        if la.fits_u64() && la.as_u64() <= 64 {
            let m = mask_high_bits(la.as_u64() as u8);
            return ((self.store.head64(a) ^ self.store.head64(b)) & m) == 0;
        }
        if self.store.h1(a) != self.store.h1(b)
            || self.store.h2(a) != self.store.h2(b)
            || self.store.head64(a) != self.store.head64(b)
        {
            return false;
        }
        self.transport_range_sync(a, &FlatLen::ZERO, b, &FlatLen::ZERO, &la)
    }

    #[inline]
    pub fn bit_is_prefix_sync(&mut self, pref: u32, full: u32) -> bool {
        if pref == BIT_EMPTY {
            return true;
        }
        let pl = self.store.length(pref);
        if pl > self.store.length(full) {
            return false;
        }
        if pl.fits_u64() && pl.as_u64() <= 64 {
            let m = mask_high_bits(pl.as_u64() as u8);
            return ((self.store.head64(pref) ^ self.store.head64(full)) & m) == 0;
        }
        if self.store.head64(pref) != self.store.head64(full) {
            return false;
        }
        self.transport_range_sync(pref, &FlatLen::ZERO, full, &FlatLen::ZERO, &pl)
    }

    pub fn bit_count_prefix_repeats_sync(
        &mut self,
        s: u32,
        unit: u32,
        max_count: &FlatLen,
    ) -> FlatLen {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        let sl = self.store.length(s);
        let ul = self.store.length(unit);
        if max_count.is_zero() || unit == BIT_EMPTY || sl < ul {
            return FlatLen::ZERO;
        }
        if self.store.is_all_zeros(unit) {
            let (q, _) = self.store.lead_zeros(s).div_rem(&ul);
            return if max_count <= &q { *max_count } else { q };
        }
        if self.store.is_all_ones(unit) {
            let (q, _) = self.store.lead_ones(s).div_rem(&ul);
            return if max_count <= &q { *max_count } else { q };
        }
        if !self.transport_range_sync(unit, &FlatLen::ZERO, s, &FlatLen::ZERO, &ul) {
            return FlatLen::ZERO;
        }
        let (max_fit, _) = sl.div_rem(&ul);
        let limit = if max_count <= &max_fit {
            *max_count
        } else {
            max_fit
        };
        if limit.is_one() {
            return FlatLen::ONE;
        }
        let span = limit.sub_ref(&FlatLen::ONE).mul_ref(&ul);
        let lcp = self.transport_lcp_sync(s, &FlatLen::ZERO, s, &ul, &span);
        FlatLen::ONE.add_ref(&lcp.div_rem(&ul).0)
    }

    /// Exact total order on canonical (trailing-`1`-stripped) bit-streams `a · 1^∞` vs `b · 1^∞`
    /// inside `(0, 1]`, for Track 36G `BetaQuery` Half-Space Dualization (`U(o) <= V^{-1}(o)`).
    /// Zero heap allocation; works for arbitrary `> 10^{182}`-bit streams!
    #[inline]
    pub fn cmp_canon_bits(&mut self, a: u32, b: u32) -> core::cmp::Ordering {
        use core::cmp::Ordering;
        debug_assert!(
            self.store.trail_ones(a).is_zero() && self.store.trail_ones(b).is_zero(),
            "cmp_canon_bits requires trailing-1-stripped canonical bit-streams"
        );
        if a == b {
            return Ordering::Equal;
        }
        if a == BIT_EMPTY {
            return Ordering::Greater;
        }
        if b == BIT_EMPTY {
            return Ordering::Less;
        }
        let lza = self.store.lead_zeros(a);
        let lzb = self.store.lead_zeros(b);
        if lza != lzb {
            return if lza > lzb {
                Ordering::Less
            } else {
                Ordering::Greater
            };
        }
        let la = self.store.length(a);
        let lb = self.store.length(b);
        let min_l = if la <= lb { la } else { lb };
        let ha = self.store.head64(a);
        let hb = self.store.head64(b);
        if min_l.fits_u64() && min_l.as_u64() <= 64 {
            let m = mask_high_bits(min_l.as_u64() as u8);
            let ma = ha & m;
            let mb = hb & m;
            if ma != mb {
                return ma.cmp(&mb);
            }
            // One is a prefix of the other; shorter stripped stream has implicit `1^∞` > `0`!
            return lb.cmp(&la);
        }
        if ha != hb {
            return ha.cmp(&hb);
        }
        if la == lb
            && self.store.h1(a) == self.store.h1(b)
            && self.store.h2(a) == self.store.h2(b)
            && self.transport_range_sync(a, &FlatLen::ZERO, b, &FlatLen::ZERO, &la)
        {
            return Ordering::Equal;
        }
        let lcp = self.transport_lcp_sync(a, &FlatLen::ZERO, b, &FlatLen::ZERO, &min_l);
        if lcp == min_l {
            return lb.cmp(&la);
        }
        if self.transport_range_sync(a, &lcp, BIT_ZERO, &FlatLen::ZERO, &FlatLen::ONE) {
            Ordering::Less
        } else {
            Ordering::Greater
        }
    }

    /// Exact total order on canonical points `(sa, ba)` vs `(sb, bb)` in `CanonPoint ≃ D_{>0}`.
    #[inline]
    pub fn cmp_canon_point(
        &mut self,
        sa: i32,
        ba: u32,
        sb: i32,
        bb: u32,
    ) -> core::cmp::Ordering {
        if sa != sb {
            return sa.cmp(&sb);
        }
        self.cmp_canon_bits(ba, bb)
    }
}
