//! Layer-1 Symbolic Bit-Stream `MemoCell` (`BitCell`), `O(1)`-Height `ZerosNode(BitLen)`,
//! Symmetric Persistent Two-Ended Carry Deque (`HeadBuf`/`TailBuf`/`DequeCons`/`DequeSnoc`),
//! Zero-Alloc `prefix_hash_exact`, Single-Child Non-Branching `verify_overlap` (`Transport`),
//! Lock-Light Sharded Concurrent `transport_cache`, and `TransportLCP`.
//!
//! Candidate 101 (`s8s10-cdd101`) `v0.2.0` — 100% safe Rust (`#![forbid(unsafe_code)]`),
//! zero external crates, arbitrary-precision `BitLen`/`BitOff`, atomic `ERA` reclamation.

use std::collections::VecDeque;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, RwLock, Weak};

use crate::bigint::{
    add_mod_p1, add_mod_p2, fx_hash_u64, geom_sum_mod_p1_len, geom_sum_mod_p2_len,
    inline_hashes_msb, mask_high_bits, mul_mod_p1, mul_mod_p2, ones_hash_and_pow_len,
    pow_mod_p1_len, pow_mod_p2_len, zeros_hash_and_pow_len, BitLen, BitOff, FxHashMap, FxHashSet,
    SMALL_POW_B1, SMALL_POW_B2,
};

pub const LIT_MAX: u64 = 64;
pub const DIR_SHARDS: usize = 64;
const TRANSPORT_DEFAULT_BUDGET: u64 = 50_000_000;
const TRANSPORT_SHARD_CAP: usize = 65_536;

/// Ownership-safe argument passing: either linear-move an owned handle or borrow a shared handle.
pub enum Pass<'a, T> {
    Move(T),
    Share(&'a T),
}

impl<'a, T> Pass<'a, T> {
    #[inline(always)]
    pub fn as_ref(&self) -> &T {
        match self {
            Pass::Move(v) => v,
            Pass::Share(r) => r,
        }
    }
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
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
    pub const fn is_internal(self) -> bool {
        matches!(self, BitKind::Cat | BitKind::DequeCons | BitKind::DequeSnoc)
    }

    #[inline(always)]
    pub const fn is_buf(self) -> bool {
        matches!(self, BitKind::HeadBuf | BitKind::TailBuf)
    }
}

#[derive(Clone, Eq, PartialEq, Hash, Debug)]
pub enum BitInternKey {
    Lit(u64, u8),
    Zeros(BitLen),
    Rep(u64, BitLen),
    HeadBuf(u64, u8, u64),
    TailBuf(u64, u64, u8),
    Cat(u8, u64, u64),
}

impl BitInternKey {
    #[inline]
    pub fn shard_idx(&self) -> usize {
        let h = match self {
            BitInternKey::Lit(v, l) => fx_hash_u64(v ^ ((*l as u64) << 56)),
            BitInternKey::Zeros(k) => fx_hash_u64(k.low_u64() ^ ((k.bit_len() as u64) << 40)),
            BitInternKey::Rep(uid, cnt) => {
                fx_hash_u64(uid ^ cnt.low_u64() ^ ((cnt.bit_len() as u64) << 32))
            }
            BitInternKey::HeadBuf(bits, len, t) => {
                fx_hash_u64(bits ^ ((*len as u64) << 56) ^ t.wrapping_mul(0x9e37_79b9_7f4a_7c15))
            }
            BitInternKey::TailBuf(i, bits, len) => {
                fx_hash_u64(i.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ bits ^ ((*len as u64) << 56))
            }
            BitInternKey::Cat(tag, a, b) => {
                fx_hash_u64(((*tag as u64) << 56) ^ a.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ b)
            }
        };
        (h as usize) & (DIR_SHARDS - 1)
    }
}

/// Immutable Layer-1 symbolic bit-stream `MemoCell` actor (100% safe Rust).
pub struct BitCell {
    pub uid: u64,
    pub kind: BitKind,
    pub length: BitLen,
    /// Catenation-spine height (1 for `Lit`/`Zeros`/`Rep`; `tail.height` for `HeadBuf`/`TailBuf`).
    pub height: u16,
    pub lead_zeros: BitLen,
    pub lead_ones: BitLen,
    pub trail_zeros: BitLen,
    pub trail_ones: BitLen,
    pub h1: u64,
    pub h2: u64,
    pub p1: u64,
    pub p2: u64,
    /// Exact first `min(64, length)` bits MSB-aligned (bit 63 = first bit, unused trailing bits = 0).
    pub head64: u64,
    /// MSB-aligned packed bits for `Lit`, `HeadBuf`, `TailBuf`.
    pub val: u64,
    /// Bit length of `val` for `Lit`, `HeadBuf`, `TailBuf` (`1..=64`).
    pub buf_len: u8,
    /// Repeat count for `Rep`.
    pub count: BitLen,
    pub base: Option<BitRef>,
    pub left: Option<BitRef>,
    pub right: Option<BitRef>,
    pub intern_key: Option<BitInternKey>,
    pub reclaimed: bool,
}

impl Drop for BitCell {
    fn drop(&mut self) {
        debug_assert!(
            self.reclaimed,
            "BitCell {} dropped outside explicit ERA reclamation!",
            self.uid
        );
    }
}

/// Owned handle to a Layer-1 `BitCell` (constants `Empty`, `Zero`, `One` incur zero atomics!).
#[derive(Clone)]
pub enum BitRef {
    Empty,
    Zero,
    One,
    Cell(Arc<BitCell>),
}

impl BitRef {
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        matches!(self, BitRef::Empty)
    }

    #[inline(always)]
    pub fn is_const(&self) -> bool {
        !matches!(self, BitRef::Cell(_))
    }

    #[inline(always)]
    pub fn uid(&self) -> u64 {
        match self {
            BitRef::Empty => 0,
            BitRef::Zero => 1,
            BitRef::One => 2,
            BitRef::Cell(c) => c.uid,
        }
    }

    #[inline(always)]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        self.uid() == other.uid()
    }

    #[inline(always)]
    pub fn kind(&self) -> BitKind {
        match self {
            BitRef::Empty => BitKind::Empty,
            BitRef::Zero | BitRef::One => BitKind::Lit,
            BitRef::Cell(c) => c.kind,
        }
    }

    #[inline(always)]
    pub fn is_internal(&self) -> bool {
        self.kind().is_internal()
    }

    #[inline(always)]
    pub fn is_buf(&self) -> bool {
        self.kind().is_buf()
    }

    #[inline(always)]
    pub fn is_head_buf(&self) -> bool {
        self.kind() == BitKind::HeadBuf
    }

    #[inline(always)]
    pub fn is_tail_buf(&self) -> bool {
        self.kind() == BitKind::TailBuf
    }

    #[inline(always)]
    pub fn is_deque_cons(&self) -> bool {
        self.kind() == BitKind::DequeCons
    }

    #[inline(always)]
    pub fn is_deque_snoc(&self) -> bool {
        self.kind() == BitKind::DequeSnoc
    }

    #[inline(always)]
    pub fn length(&self) -> BitLen {
        match self {
            BitRef::Empty => BitLen::ZERO,
            BitRef::Zero | BitRef::One => BitLen::ONE,
            BitRef::Cell(c) => c.length.clone(),
        }
    }

    #[inline(always)]
    pub fn length_ref(&self) -> &BitLen {
        static ZERO_LEN: BitLen = BitLen::ZERO;
        static ONE_LEN: BitLen = BitLen::ONE;
        match self {
            BitRef::Empty => &ZERO_LEN,
            BitRef::Zero | BitRef::One => &ONE_LEN,
            BitRef::Cell(c) => &c.length,
        }
    }

    #[inline(always)]
    pub fn height(&self) -> u16 {
        match self {
            BitRef::Empty => 0,
            BitRef::Zero | BitRef::One => 1,
            BitRef::Cell(c) => c.height,
        }
    }

    #[inline(always)]
    pub fn lead_zeros(&self) -> BitLen {
        match self {
            BitRef::Empty | BitRef::One => BitLen::ZERO,
            BitRef::Zero => BitLen::ONE,
            BitRef::Cell(c) => c.lead_zeros.clone(),
        }
    }

    #[inline(always)]
    pub fn lead_zeros_ref(&self) -> &BitLen {
        static ZERO_LEN: BitLen = BitLen::ZERO;
        static ONE_LEN: BitLen = BitLen::ONE;
        match self {
            BitRef::Empty | BitRef::One => &ZERO_LEN,
            BitRef::Zero => &ONE_LEN,
            BitRef::Cell(c) => &c.lead_zeros,
        }
    }

    #[inline(always)]
    pub fn lead_ones(&self) -> BitLen {
        match self {
            BitRef::Empty | BitRef::Zero => BitLen::ZERO,
            BitRef::One => BitLen::ONE,
            BitRef::Cell(c) => c.lead_ones.clone(),
        }
    }

    #[inline(always)]
    pub fn lead_ones_ref(&self) -> &BitLen {
        static ZERO_LEN: BitLen = BitLen::ZERO;
        static ONE_LEN: BitLen = BitLen::ONE;
        match self {
            BitRef::Empty | BitRef::Zero => &ZERO_LEN,
            BitRef::One => &ONE_LEN,
            BitRef::Cell(c) => &c.lead_ones,
        }
    }

    #[inline(always)]
    pub fn trail_zeros(&self) -> BitLen {
        match self {
            BitRef::Empty | BitRef::One => BitLen::ZERO,
            BitRef::Zero => BitLen::ONE,
            BitRef::Cell(c) => c.trail_zeros.clone(),
        }
    }

    #[inline(always)]
    pub fn trail_zeros_ref(&self) -> &BitLen {
        static ZERO_LEN: BitLen = BitLen::ZERO;
        static ONE_LEN: BitLen = BitLen::ONE;
        match self {
            BitRef::Empty | BitRef::One => &ZERO_LEN,
            BitRef::Zero => &ONE_LEN,
            BitRef::Cell(c) => &c.trail_zeros,
        }
    }

    #[inline(always)]
    pub fn trail_ones(&self) -> BitLen {
        match self {
            BitRef::Empty | BitRef::Zero => BitLen::ZERO,
            BitRef::One => BitLen::ONE,
            BitRef::Cell(c) => c.trail_ones.clone(),
        }
    }

    #[inline(always)]
    pub fn trail_ones_ref(&self) -> &BitLen {
        static ZERO_LEN: BitLen = BitLen::ZERO;
        static ONE_LEN: BitLen = BitLen::ONE;
        match self {
            BitRef::Empty | BitRef::Zero => &ZERO_LEN,
            BitRef::One => &ONE_LEN,
            BitRef::Cell(c) => &c.trail_ones,
        }
    }

    #[inline(always)]
    pub fn h1(&self) -> u64 {
        match self {
            BitRef::Empty => 0,
            BitRef::Zero => 1,
            BitRef::One => 2,
            BitRef::Cell(c) => c.h1,
        }
    }

    #[inline(always)]
    pub fn h2(&self) -> u64 {
        match self {
            BitRef::Empty => 0,
            BitRef::Zero => 1,
            BitRef::One => 2,
            BitRef::Cell(c) => c.h2,
        }
    }

    #[inline(always)]
    pub fn p1(&self) -> u64 {
        match self {
            BitRef::Empty => 1,
            BitRef::Zero | BitRef::One => SMALL_POW_B1[1],
            BitRef::Cell(c) => c.p1,
        }
    }

    #[inline(always)]
    pub fn p2(&self) -> u64 {
        match self {
            BitRef::Empty => 1,
            BitRef::Zero | BitRef::One => SMALL_POW_B2[1],
            BitRef::Cell(c) => c.p2,
        }
    }

    #[inline(always)]
    pub fn head64(&self) -> u64 {
        match self {
            BitRef::Empty | BitRef::Zero => 0,
            BitRef::One => 1u64 << 63,
            BitRef::Cell(c) => c.head64,
        }
    }

    /// MSB-aligned packed bits for `Lit`, `HeadBuf`, `TailBuf`.
    #[inline(always)]
    pub fn lit_bits(&self) -> u64 {
        match self {
            BitRef::Empty | BitRef::Zero => 0,
            BitRef::One => 1u64 << 63,
            BitRef::Cell(c) => c.val,
        }
    }

    #[inline(always)]
    pub fn buf_len(&self) -> u8 {
        match self {
            BitRef::Empty => 0,
            BitRef::Zero | BitRef::One => 1,
            BitRef::Cell(c) => c.buf_len,
        }
    }

    #[inline(always)]
    pub fn is_all_zeros(&self) -> bool {
        self.lead_zeros_ref() == self.length_ref()
    }

    #[inline(always)]
    pub fn is_all_ones(&self) -> bool {
        self.trail_ones_ref() == self.length_ref()
    }

    #[inline(always)]
    pub fn as_cell(&self) -> Option<&Arc<BitCell>> {
        match self {
            BitRef::Cell(c) => Some(c),
            _ => None,
        }
    }
}

// =============================================================================
// Sharded Concurrent Weak Interning Directory, Drop Cache & Transport Cache
// =============================================================================

/// Sharded weak-reference interning directory for `BitCell`s (lock-free across shards, 0 leaks).
pub struct BitDir {
    shards: Vec<Mutex<FxHashMap<BitInternKey, Weak<BitCell>>>>,
}

impl BitDir {
    pub fn new() -> Self {
        let mut shards = Vec::with_capacity(DIR_SHARDS);
        for _ in 0..DIR_SHARDS {
            shards.push(Mutex::new(FxHashMap::default()));
        }
        Self { shards }
    }

    #[inline]
    pub fn get(&self, key: &BitInternKey) -> Option<BitRef> {
        let guard = self.shards[key.shard_idx()].lock().unwrap();
        if let Some(w) = guard.get(key) {
            if let Some(arc) = w.upgrade() {
                return Some(BitRef::Cell(arc));
            }
        }
        None
    }

    #[inline]
    pub fn remove_if_dead(&self, key: &BitInternKey) {
        let mut guard = self.shards[key.shard_idx()].lock().unwrap();
        if let Some(w) = guard.get(key) {
            if w.strong_count() == 0 {
                guard.remove(key);
            }
        }
    }

    pub fn total_entries(&self) -> usize {
        let mut tot = 0;
        for s in &self.shards {
            let mut g = s.lock().unwrap();
            g.retain(|_, w| w.strong_count() > 0);
            tot += g.len();
        }
        tot
    }
}

/// Sharded weak drop-refill cache `(node_uid, k: u8) -> Weak<BitCell>` for O(1) shared-branch drops.
pub struct ShardedDropCache {
    shards: Vec<Mutex<FxHashMap<(u64, u8), Weak<BitCell>>>>,
}

impl ShardedDropCache {
    pub fn new() -> Self {
        let mut shards = Vec::with_capacity(DIR_SHARDS);
        for _ in 0..DIR_SHARDS {
            shards.push(Mutex::new(FxHashMap::default()));
        }
        Self { shards }
    }

    #[inline]
    fn shard_idx(uid: u64, k: u8) -> usize {
        (fx_hash_u64(uid ^ ((k as u64) << 56)) as usize) & (DIR_SHARDS - 1)
    }

    #[inline]
    pub fn get(&self, uid: u64, k: u8) -> Option<BitRef> {
        let g = self.shards[Self::shard_idx(uid, k)].lock().unwrap();
        if let Some(w) = g.get(&(uid, k)) {
            if let Some(arc) = w.upgrade() {
                return Some(BitRef::Cell(arc));
            }
        }
        None
    }

    #[inline]
    pub fn insert(&self, uid: u64, k: u8, cell: &Arc<BitCell>) {
        let mut g = self.shards[Self::shard_idx(uid, k)].lock().unwrap();
        if g.len() >= 4096 {
            g.retain(|_, w| w.strong_count() > 0);
        }
        g.insert((uid, k), Arc::downgrade(cell));
    }

    pub fn clear(&self) {
        for s in &self.shards {
            s.lock().unwrap().clear();
        }
    }
}

/// Lock-light sharded concurrent verified-overlap cache `(ua, ub, canonical_off)`.
/// Holds NO strong `BitCell` references (ZERO RC cycles) and is cleared on teardown (`live_bigs == 0`).
pub struct ShardedTransportCache {
    shards: Vec<RwLock<FxHashSet<(u64, u64, BitOff)>>>,
}

impl ShardedTransportCache {
    pub fn new() -> Self {
        let mut shards = Vec::with_capacity(DIR_SHARDS);
        for _ in 0..DIR_SHARDS {
            shards.push(RwLock::new(FxHashSet::default()));
        }
        Self { shards }
    }

    #[inline]
    fn shard_idx(ua: u64, ub: u64) -> usize {
        (fx_hash_u64(ua.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ ub) as usize) & (DIR_SHARDS - 1)
    }

    #[inline]
    pub fn canonical_key(ua: u64, ub: u64, off: &BitOff) -> (u64, u64, BitOff) {
        if ua < ub {
            (ua, ub, off.clone())
        } else if ua > ub {
            (ub, ua, off.negate())
        } else {
            (
                ua,
                ub,
                if off.is_neg() {
                    off.negate()
                } else {
                    off.clone()
                },
            )
        }
    }

    #[inline]
    pub fn contains(&self, key: &(u64, u64, BitOff)) -> bool {
        let idx = Self::shard_idx(key.0, key.1);
        self.shards[idx].read().unwrap().contains(key)
    }

    #[inline]
    pub fn insert(&self, key: (u64, u64, BitOff)) {
        let idx = Self::shard_idx(key.0, key.1);
        let mut w = self.shards[idx].write().unwrap();
        if w.len() >= TRANSPORT_SHARD_CAP {
            w.clear();
        }
        w.insert(key);
    }

    pub fn clear(&self) {
        for s in &self.shards {
            s.write().unwrap().clear();
        }
    }
}

// =============================================================================
// Stats & Counters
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
    pub max_pow_exp: u128,
    pub mirror_cancels: u64,
    pub boundary_cancels: u64,
    pub max_bit_len: BitLen,
    pub max_slot: i64,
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
        if other.max_pow_exp > self.max_pow_exp {
            self.max_pow_exp = other.max_pow_exp;
        }
        self.mirror_cancels += other.mirror_cancels;
        self.boundary_cancels += other.boundary_cancels;
        if other.max_bit_len > self.max_bit_len {
            self.max_bit_len = other.max_bit_len.clone();
        }
        if other.max_slot > self.max_slot {
            self.max_slot = other.max_slot;
        }
    }
}

pub struct MemoCounters {
    pub next_bit_uid: AtomicU64,
    pub next_rope_uid: AtomicU64,
    pub bit_allocated: AtomicU64,
    pub bit_reclaimed: AtomicU64,
    pub rope_allocated: AtomicU64,
    pub rope_reclaimed: AtomicU64,
    pub live_bits: AtomicUsize,
    pub live_ropes: AtomicUsize,
    pub max_live_memo_cells: AtomicUsize,
}

impl MemoCounters {
    pub fn new() -> Self {
        Self {
            next_bit_uid: AtomicU64::new(3),
            next_rope_uid: AtomicU64::new(1),
            bit_allocated: AtomicU64::new(0),
            bit_reclaimed: AtomicU64::new(0),
            rope_allocated: AtomicU64::new(0),
            rope_reclaimed: AtomicU64::new(0),
            live_bits: AtomicUsize::new(0),
            live_ropes: AtomicUsize::new(0),
            max_live_memo_cells: AtomicUsize::new(0),
        }
    }

    #[inline]
    pub fn record_peak(&self) {
        let tot = self.live_bits.load(Ordering::Relaxed) + self.live_ropes.load(Ordering::Relaxed);
        let mut cur = self.max_live_memo_cells.load(Ordering::Relaxed);
        while tot > cur {
            match self.max_live_memo_cells.compare_exchange_weak(
                cur,
                tot,
                Ordering::Relaxed,
                Ordering::Relaxed,
            ) {
                Ok(_) => break,
                Err(v) => cur = v,
            }
        }
    }

    #[inline]
    pub fn on_bit_alloc(&self) {
        self.bit_allocated.fetch_add(1, Ordering::Relaxed);
        self.live_bits.fetch_add(1, Ordering::Relaxed);
        self.record_peak();
    }

    #[inline]
    pub fn on_bit_reclaim(&self) {
        self.bit_reclaimed.fetch_add(1, Ordering::Relaxed);
        self.live_bits.fetch_sub(1, Ordering::Relaxed);
    }

    #[inline]
    pub fn on_rope_alloc(&self) {
        self.rope_allocated.fetch_add(1, Ordering::Relaxed);
        self.live_ropes.fetch_add(1, Ordering::Relaxed);
        self.record_peak();
    }

    #[inline]
    pub fn on_rope_reclaim(&self) {
        self.rope_reclaimed.fetch_add(1, Ordering::Relaxed);
        self.live_ropes.fetch_sub(1, Ordering::Relaxed);
    }
}

/// Helper computing MSB-aligned literal stats `(lz, lo, tz, to, h1, h2, p1, p2)` for `1 <= len <= 64`.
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

pub trait EraBitSink {
    fn push_bit_era(&mut self, b: BitRef);
}

impl EraBitSink for VecDeque<BitRef> {
    #[inline]
    fn push_bit_era(&mut self, b: BitRef) {
        if !b.is_const() {
            self.push_back(b);
        }
    }
}

/// Bit-level operations context borrowing shared directories, counters, caches, local stats, and `ERA` sink.
pub struct BitCtx<'a, Q> {
    pub dir: &'a BitDir,
    pub drop_cache: &'a ShardedDropCache,
    pub transport_cache: &'a ShardedTransportCache,
    pub counters: &'a MemoCounters,
    pub stats: &'a mut LocalL1Stats,
    pub era_push: &'a mut Q,
    pub enable_linear_move: bool,
}

#[inline(always)]
fn within_trail(pos: &BitLen, total: &BitLen, trail: &BitLen) -> bool {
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

impl<'a, Q: EraBitSink> BitCtx<'a, Q> {
    #[inline]
    pub fn emit_era_bit(&mut self, b: BitRef) {
        if !b.is_const() {
            self.era_push.push_bit_era(b);
        }
    }

    #[inline]
    pub fn release_pass(&mut self, p: Pass<'_, BitRef>) {
        if let Pass::Move(b) = p {
            self.emit_era_bit(b);
        }
    }

    #[inline]
    pub fn note_move_bit(&mut self, b: &BitRef) {
        if !b.is_const() {
            if self.enable_linear_move {
                self.stats.linear_moves += 1;
            } else {
                self.emit_era_bit(b.clone());
            }
        }
    }

    #[inline]
    pub fn take_pass(&mut self, p: Pass<'_, BitRef>) -> BitRef {
        match p {
            Pass::Move(b) => {
                self.note_move_bit(&b);
                b
            }
            Pass::Share(b) => b.clone(),
        }
    }

    #[inline]
    #[allow(clippy::too_many_arguments)]
    fn alloc_bit_safe(
        &mut self,
        key: Option<BitInternKey>,
        kind: BitKind,
        length: BitLen,
        height: u16,
        lz: BitLen,
        lo: BitLen,
        tz: BitLen,
        to: BitLen,
        h1: u64,
        h2: u64,
        p1: u64,
        p2: u64,
        head64: u64,
        val: u64,
        buf_len: u8,
        base: Option<BitRef>,
        count: BitLen,
        left: Option<BitRef>,
        right: Option<BitRef>,
    ) -> BitRef {
        if height > self.stats.max_bit_height {
            self.stats.max_bit_height = height;
        }
        if let Some(ref k) = key {
            if let Some(hit) = self.dir.get(k) {
                if let Some(b) = base {
                    self.emit_era_bit(b);
                }
                if let Some(l) = left {
                    self.emit_era_bit(l);
                }
                if let Some(r) = right {
                    self.emit_era_bit(r);
                }
                return hit;
            }
        }
        let uid = self.counters.next_bit_uid.fetch_add(1, Ordering::Relaxed);
        let cell = Arc::new(BitCell {
            uid,
            kind,
            length,
            height,
            lead_zeros: lz,
            lead_ones: lo,
            trail_zeros: tz,
            trail_ones: to,
            h1,
            h2,
            p1,
            p2,
            head64,
            val,
            buf_len,
            count,
            base,
            left,
            right,
            intern_key: key.clone(),
            reclaimed: false,
        });
        if let Some(k) = key {
            let shard = &self.dir.shards[k.shard_idx()];
            let existing_opt = {
                let mut guard = shard.lock().unwrap();
                if let Some(w) = guard.get(&k) {
                    if let Some(existing) = w.upgrade() {
                        Some(existing)
                    } else {
                        guard.insert(k, Arc::downgrade(&cell));
                        None
                    }
                } else {
                    guard.insert(k, Arc::downgrade(&cell));
                    None
                }
            };
            if let Some(existing) = existing_opt {
                if let Some(mut loser) = Arc::into_inner(cell) {
                    loser.reclaimed = true;
                    if let Some(b) = loser.base.take() {
                        self.emit_era_bit(b);
                    }
                    if let Some(l) = loser.left.take() {
                        self.emit_era_bit(l);
                    }
                    if let Some(r) = loser.right.take() {
                        self.emit_era_bit(r);
                    }
                }
                return BitRef::Cell(existing);
            }
        }
        self.counters.on_bit_alloc();
        BitRef::Cell(cell)
    }

    // =========================================================================
    // Constructors: Lit, O(1)-Height ZerosNode(BitLen), Ones, Rep
    // =========================================================================

    /// Construct a `1..=64`-bit literal from MSB-aligned `bits` (bit 63 = first bit).
    pub fn mk_bit_lit_msb(&mut self, bits: u64, length: u8) -> BitRef {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        if length == 0 {
            return BitRef::Empty;
        }
        let b = bits & mask_high_bits(length);
        if length == 1 {
            return if (b >> 63) != 0 {
                BitRef::One
            } else {
                BitRef::Zero
            };
        }
        debug_assert!((length as u64) <= LIT_MAX);
        let key = BitInternKey::Lit(b, length);
        if let Some(hit) = self.dir.get(&key) {
            return hit;
        }
        let (lz, lo, tz, to, h1, h2, p1, p2) = lit_stats_msb(b, length);
        self.alloc_bit_safe(
            Some(key),
            BitKind::Lit,
            BitLen::from_u64(length as u64),
            1,
            BitLen::from_u64(lz),
            BitLen::from_u64(lo),
            BitLen::from_u64(tz),
            BitLen::from_u64(to),
            h1,
            h2,
            p1,
            p2,
            b,
            b,
            length,
            None,
            BitLen::ZERO,
            None,
            None,
        )
    }

    /// O(1)-node, height-1 arbitrary-precision `ZerosNode(k: BitLen)` constructor!
    /// Uses 1024-bit `ZERO_POW2_H1/H2` tables for O(popcount(k)) zero-alloc hashing even at `k > 2^{600}`!
    pub fn mk_bit_zeros(&mut self, k: &BitLen) -> BitRef {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        if k.is_zero() {
            return BitRef::Empty;
        }
        if k.is_one() {
            return BitRef::Zero;
        }
        if k.fits_u64() && k.as_u64() <= LIT_MAX {
            return self.mk_bit_lit_msb(0, k.as_u64() as u8);
        }
        let key = BitInternKey::Zeros(k.clone());
        if let Some(hit) = self.dir.get(&key) {
            return hit;
        }
        let (h1, h2, p1, p2) = zeros_hash_and_pow_len(k);
        self.alloc_bit_safe(
            Some(key),
            BitKind::Zeros,
            k.clone(),
            1,
            k.clone(),
            BitLen::ZERO,
            k.clone(),
            BitLen::ZERO,
            h1,
            h2,
            p1,
            p2,
            0,
            0,
            0,
            None,
            BitLen::ZERO,
            None,
            None,
        )
    }

    pub fn mk_bit_ones(&mut self, k: &BitLen) -> BitRef {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        if k.is_zero() {
            return BitRef::Empty;
        }
        if k.is_one() {
            return BitRef::One;
        }
        if k.fits_u64() && k.as_u64() <= LIT_MAX {
            let l = k.as_u64() as u8;
            return self.mk_bit_lit_msb(mask_high_bits(l), l);
        }
        let key = BitInternKey::Rep(BitRef::One.uid(), k.clone());
        if let Some(hit) = self.dir.get(&key) {
            return hit;
        }
        let (h1, h2, p1, p2) = ones_hash_and_pow_len(k);
        self.alloc_bit_safe(
            Some(key),
            BitKind::Rep,
            k.clone(),
            1,
            BitLen::ZERO,
            k.clone(),
            BitLen::ZERO,
            k.clone(),
            h1,
            h2,
            p1,
            p2,
            !0u64,
            0,
            0,
            Some(BitRef::One),
            k.clone(),
            None,
            None,
        )
    }

    pub fn mk_bit_repeat(&mut self, base: Pass<'_, BitRef>, count: BitLen) -> BitRef {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        if count.is_zero() || base.as_ref().is_empty() {
            self.release_pass(base);
            return BitRef::Empty;
        }
        if count.is_one() {
            return self.take_pass(base);
        }
        if base.as_ref().is_all_zeros() {
            let tot = base.as_ref().length_ref().mul_ref(&count);
            self.release_pass(base);
            return self.mk_bit_zeros(&tot);
        }
        if base.as_ref().is_all_ones() {
            let tot = base.as_ref().length_ref().mul_ref(&count);
            self.release_pass(base);
            return self.mk_bit_ones(&tot);
        }
        if base.as_ref().kind() == BitKind::Rep {
            let (inner_base, inner_cnt) = {
                let c = base.as_ref().as_cell().unwrap();
                (c.base.as_ref().unwrap().clone(), c.count.clone())
            };
            self.release_pass(base);
            return self.mk_bit_repeat(Pass::Move(inner_base), inner_cnt.mul_ref(&count));
        }
        let owned_in = self.take_pass(base);
        let owned_base = self.flush_to_spine(owned_in);
        let bl = owned_base.length();
        let tot = bl.mul_ref(&count);
        if tot.fits_u64() && tot.as_u64() <= LIT_MAX {
            let bl8 = bl.as_u64() as u8;
            let unit = self.bit_get_range64(&owned_base, &BitLen::ZERO, bl8);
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
        let key = BitInternKey::Rep(owned_base.uid(), count.clone());
        if let Some(hit) = self.dir.get(&key) {
            self.emit_era_bit(owned_base);
            return hit;
        }
        let (lz, lo, tz, to) = (
            owned_base.lead_zeros(),
            owned_base.lead_ones(),
            owned_base.trail_zeros(),
            owned_base.trail_ones(),
        );
        let r1 = owned_base.p1();
        let r2 = owned_base.p2();
        let h1 = mul_mod_p1(owned_base.h1(), geom_sum_mod_p1_len(r1, &count));
        let h2 = mul_mod_p2(owned_base.h2(), geom_sum_mod_p2_len(r2, &count));
        let p1 = pow_mod_p1_len(r1, &count);
        let p2 = pow_mod_p2_len(r2, &count);
        let head64 = if bl >= BitLen::from_u64(64) {
            owned_base.head64()
        } else {
            let bl8 = bl.as_u64() as u8;
            let bh = owned_base.head64();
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
        self.alloc_bit_safe(
            Some(key),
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
            0,
            Some(owned_base),
            count,
            None,
            None,
        )
    }

    // =========================================================================
    // Symmetric Persistent Two-Ended Carry Deque (`HeadBuf` / `TailBuf` / `DequeCons` / `DequeSnoc`)
    // =========================================================================

    /// Construct a `HeadBuf(head_bits, head_len, tail)` in strict $O(1)$ (ZERO `pow_mod`!).
    /// Caller guarantees `tail` is NOT `Empty` and NOT `HeadBuf`, and `1 <= head_len <= 64`.
    fn mk_head_buf(&mut self, head_bits: u64, head_len: u8, tail: BitRef) -> BitRef {
        debug_assert!((1..=64).contains(&head_len));
        debug_assert!(!tail.is_empty() && !tail.is_head_buf());
        let hb = head_bits & mask_high_bits(head_len);
        let hl = BitLen::from_u64(head_len as u64);
        let tot = hl.add_ref(tail.length_ref());
        if tot.fits_u64() && tot.as_u64() <= LIT_MAX {
            let tl = tail.length_ref().as_u64() as u8;
            let tb = self.bit_get_range64(&tail, &BitLen::ZERO, tl);
            self.emit_era_bit(tail);
            return self.mk_bit_lit_msb(hb | (tb >> head_len), tot.as_u64() as u8);
        }
        if hb == 0 && tail.is_all_zeros() {
            self.emit_era_bit(tail);
            return self.mk_bit_zeros(&tot);
        }
        if hb == mask_high_bits(head_len) && tail.is_all_ones() {
            self.emit_era_bit(tail);
            return self.mk_bit_ones(&tot);
        }
        let key = BitInternKey::HeadBuf(hb, head_len, tail.uid());
        if let Some(hit) = self.dir.get(&key) {
            self.emit_era_bit(tail);
            return hit;
        }
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        let (hlz, hlo, htz, hto, hh1, hh2, hp1, hp2) = lit_stats_msb(hb, head_len);
        let nlz = if hlz == (head_len as u64) {
            hl.add_ref(tail.lead_zeros_ref())
        } else {
            BitLen::from_u64(hlz)
        };
        let nlo = if hlo == (head_len as u64) {
            hl.add_ref(tail.lead_ones_ref())
        } else {
            BitLen::from_u64(hlo)
        };
        let ntz = if tail.is_all_zeros() {
            tail.length_ref().add_ref(&BitLen::from_u64(htz))
        } else {
            tail.trail_zeros()
        };
        let nto = if tail.is_all_ones() {
            tail.length_ref().add_ref(&BitLen::from_u64(hto))
        } else {
            tail.trail_ones()
        };
        let nh1 = add_mod_p1(mul_mod_p1(hh1, tail.p1()), tail.h1());
        let nh2 = add_mod_p2(mul_mod_p2(hh2, tail.p2()), tail.h2());
        let np1 = mul_mod_p1(hp1, tail.p1());
        let np2 = mul_mod_p2(hp2, tail.p2());
        let head64 = if head_len == 64 {
            hb
        } else {
            hb | (tail.head64() >> head_len)
        };
        let nh = tail.height();
        self.alloc_bit_safe(
            Some(key),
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
            hb,
            head_len,
            None,
            BitLen::ZERO,
            None,
            Some(tail),
        )
    }

    /// Construct a `TailBuf(init, tail_bits, tail_len)` in strict $O(1)$ (ZERO `pow_mod`!).
    /// Caller guarantees `init` is a Spine node (NOT `Empty` and NOT `HeadBuf`/`TailBuf`).
    fn mk_tail_buf(&mut self, init: BitRef, tail_bits: u64, tail_len: u8) -> BitRef {
        debug_assert!((1..=64).contains(&tail_len));
        debug_assert!(!init.is_empty() && !init.is_buf());
        let tb = tail_bits & mask_high_bits(tail_len);
        let tl = BitLen::from_u64(tail_len as u64);
        let tot = init.length_ref().add_ref(&tl);
        if tot.fits_u64() && tot.as_u64() <= LIT_MAX {
            let il = init.length_ref().as_u64() as u8;
            let ib = self.bit_get_range64(&init, &BitLen::ZERO, il);
            self.emit_era_bit(init);
            return self.mk_bit_lit_msb(ib | (tb >> il), tot.as_u64() as u8);
        }
        if tb == 0 && init.is_all_zeros() {
            self.emit_era_bit(init);
            return self.mk_bit_zeros(&tot);
        }
        if tb == mask_high_bits(tail_len) && init.is_all_ones() {
            self.emit_era_bit(init);
            return self.mk_bit_ones(&tot);
        }
        let key = BitInternKey::TailBuf(init.uid(), tb, tail_len);
        if let Some(hit) = self.dir.get(&key) {
            self.emit_era_bit(init);
            return hit;
        }
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        let (tlz, tlo, ttz, tto, th1, th2, tp1, tp2) = lit_stats_msb(tb, tail_len);
        let nlz = if init.is_all_zeros() {
            init.length_ref().add_ref(&BitLen::from_u64(tlz))
        } else {
            init.lead_zeros()
        };
        let nlo = if init.is_all_ones() {
            init.length_ref().add_ref(&BitLen::from_u64(tlo))
        } else {
            init.lead_ones()
        };
        let ntz = if ttz == (tail_len as u64) {
            tl.add_ref(init.trail_zeros_ref())
        } else {
            BitLen::from_u64(ttz)
        };
        let nto = if tto == (tail_len as u64) {
            tl.add_ref(init.trail_ones_ref())
        } else {
            BitLen::from_u64(tto)
        };
        let nh1 = add_mod_p1(mul_mod_p1(init.h1(), tp1), th1);
        let nh2 = add_mod_p2(mul_mod_p2(init.h2(), tp2), th2);
        let np1 = mul_mod_p1(init.p1(), tp1);
        let np2 = mul_mod_p2(init.p2(), tp2);
        let head64 = if init.length_ref() >= &BitLen::from_u64(64) {
            init.head64()
        } else {
            let il8 = init.length_ref().as_u64() as u8;
            init.head64() | (tb >> il8)
        };
        let nh = init.height();
        self.alloc_bit_safe(
            Some(key),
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
            tail_len,
            None,
            BitLen::ZERO,
            Some(init),
            None,
        )
    }

    /// Construct an immutable binary concatenation node (`Cat`, `DequeCons`, or `DequeSnoc`).
    fn mk_cat_kind(&mut self, a: BitRef, b: BitRef, kind: BitKind) -> BitRef {
        debug_assert!(!a.is_empty() && !b.is_empty());
        debug_assert!(!a.is_buf() && !b.is_buf());
        let tot = a.length_ref().add_ref(b.length_ref());
        if tot.fits_u64() && tot.as_u64() <= LIT_MAX {
            let la8 = a.length_ref().as_u64() as u8;
            let lb8 = b.length_ref().as_u64() as u8;
            let ba = self.bit_get_range64(&a, &BitLen::ZERO, la8);
            let bb = self.bit_get_range64(&b, &BitLen::ZERO, lb8);
            self.emit_era_bit(a);
            self.emit_era_bit(b);
            return self.mk_bit_lit_msb(ba | (bb >> la8), la8 + lb8);
        }
        let key = BitInternKey::Cat(kind as u8, a.uid(), b.uid());
        if let Some(hit) = self.dir.get(&key) {
            self.emit_era_bit(a);
            self.emit_era_bit(b);
            return hit;
        }
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        let nh = a.height().max(b.height()).saturating_add(1);
        let nlz = if a.is_all_zeros() {
            a.length_ref().add_ref(b.lead_zeros_ref())
        } else {
            a.lead_zeros()
        };
        let nlo = if a.is_all_ones() {
            a.length_ref().add_ref(b.lead_ones_ref())
        } else {
            a.lead_ones()
        };
        let ntz = if b.is_all_zeros() {
            b.length_ref().add_ref(a.trail_zeros_ref())
        } else {
            b.trail_zeros()
        };
        let nto = if b.is_all_ones() {
            b.length_ref().add_ref(a.trail_ones_ref())
        } else {
            b.trail_ones()
        };
        let nh1 = add_mod_p1(mul_mod_p1(a.h1(), b.p1()), b.h1());
        let nh2 = add_mod_p2(mul_mod_p2(a.h2(), b.p2()), b.h2());
        let np1 = mul_mod_p1(a.p1(), b.p1());
        let np2 = mul_mod_p2(a.p2(), b.p2());
        let head64 = if a.length_ref() >= &BitLen::from_u64(64) {
            a.head64()
        } else {
            let la8 = a.length_ref().as_u64() as u8;
            a.head64() | (b.head64() >> la8)
        };
        self.alloc_bit_safe(
            Some(key),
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
            0,
            None,
            BitLen::ZERO,
            Some(a),
            Some(b),
        )
    }

    /// Flush any `HeadBuf`/`TailBuf` into a Spine node (`Lit | Zeros | Rep | Cat | DequeCons | DequeSnoc`).
    fn flush_to_spine(&mut self, n: BitRef) -> BitRef {
        if n.is_head_buf() {
            let (hb, hlen, tail) = {
                let c = n.as_cell().unwrap();
                (c.val, c.buf_len, c.right.as_ref().unwrap().clone())
            };
            self.emit_era_bit(n);
            let spine = self.flush_to_spine(tail);
            let chunk = self.mk_bit_lit_msb(hb, hlen);
            return self.deque_push_front(chunk, spine);
        }
        if n.is_tail_buf() {
            let (init, tb, tlen) = {
                let c = n.as_cell().unwrap();
                (c.left.as_ref().unwrap().clone(), c.val, c.buf_len)
            };
            self.emit_era_bit(n);
            let chunk = self.mk_bit_lit_msb(tb, tlen);
            return self.deque_push_back(init, chunk);
        }
        n
    }

    /// Left binary-carry persistent deque push: O(1) amortized, NEVER rotates shared sub-DAGs!
    fn deque_push_front(&mut self, mut chunk: BitRef, mut tail: BitRef) -> BitRef {
        debug_assert!(!chunk.is_empty() && !chunk.is_buf());
        if tail.is_buf() {
            tail = self.flush_to_spine(tail);
        }
        while tail.is_deque_cons() {
            let (hc, hf) = {
                let tc = tail.as_cell().unwrap();
                (chunk.height(), tc.left.as_ref().unwrap().height())
            };
            if hc == hf || hc == hf + 1 {
                let (f, back) = {
                    let tc = tail.as_cell().unwrap();
                    (
                        tc.left.as_ref().unwrap().clone(),
                        tc.right.as_ref().unwrap().clone(),
                    )
                };
                self.emit_era_bit(tail);
                chunk = self.mk_cat_kind(chunk, f, BitKind::Cat);
                tail = back;
            } else {
                break;
            }
        }
        let hc = chunk.height() as i32;
        let ht = tail.height() as i32;
        if hc + 1 < ht {
            self.mk_cat_kind(chunk, tail, BitKind::DequeCons)
        } else if hc <= ht + 1 {
            self.mk_cat_kind(chunk, tail, BitKind::Cat)
        } else {
            self.mk_cat_kind(chunk, tail, BitKind::DequeSnoc)
        }
    }

    /// Symmetric right binary-carry persistent deque push: O(1) amortized, ZERO shared-DAG destruction!
    fn deque_push_back(&mut self, mut init: BitRef, mut chunk: BitRef) -> BitRef {
        debug_assert!(!chunk.is_empty() && !chunk.is_buf());
        if init.is_buf() {
            init = self.flush_to_spine(init);
        }
        while init.is_deque_snoc() {
            let (hc, hb) = {
                let ic = init.as_cell().unwrap();
                (chunk.height(), ic.right.as_ref().unwrap().height())
            };
            if hc == hb || hc == hb + 1 {
                let (prev, back) = {
                    let ic = init.as_cell().unwrap();
                    (
                        ic.left.as_ref().unwrap().clone(),
                        ic.right.as_ref().unwrap().clone(),
                    )
                };
                self.emit_era_bit(init);
                chunk = self.mk_cat_kind(back, chunk, BitKind::Cat);
                init = prev;
            } else {
                break;
            }
        }
        let hi = init.height() as i32;
        let hc = chunk.height() as i32;
        if hc + 1 < hi {
            self.mk_cat_kind(init, chunk, BitKind::DequeSnoc)
        } else if hc <= hi + 1 {
            self.mk_cat_kind(init, chunk, BitKind::Cat)
        } else {
            self.mk_cat_kind(init, chunk, BitKind::DequeCons)
        }
    }

    /// Prepend `1..=64` MSB-aligned bits to ANY non-empty `BitRef` via `HeadBuf` + `DequeCons` hysteresis spill!
    fn prepend_bits_owned(&mut self, bits: u64, len: u8, target: BitRef) -> BitRef {
        debug_assert!((1..=64).contains(&len));
        let b = bits & mask_high_bits(len);
        if target.is_head_buf() {
            let (hb, hlen, tail) = {
                let c = target.as_cell().unwrap();
                (c.val, c.buf_len, c.right.as_ref().unwrap().clone())
            };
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
            let new_tail = if tail.is_tail_buf() {
                let (init, tb, tlen) = {
                    let tc = tail.as_cell().unwrap();
                    (tc.left.as_ref().unwrap().clone(), tc.val, tc.buf_len)
                };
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

    /// Append `1..=64` MSB-aligned bits to ANY non-empty `BitRef` via `TailBuf` + `DequeSnoc` hysteresis spill!
    fn append_bits_owned(&mut self, target: BitRef, bits: u64, len: u8) -> BitRef {
        debug_assert!((1..=64).contains(&len));
        let b = bits & mask_high_bits(len);
        if target.is_head_buf() {
            let (hb, hlen, tail) = {
                let c = target.as_cell().unwrap();
                (c.val, c.buf_len, c.right.as_ref().unwrap().clone())
            };
            self.emit_era_bit(target);
            let nt = self.append_bits_owned(tail, b, len);
            return self.mk_head_buf(hb, hlen, nt);
        }
        if target.is_tail_buf() {
            let (init, tb, tlen) = {
                let c = target.as_cell().unwrap();
                (c.left.as_ref().unwrap().clone(), c.val, c.buf_len)
            };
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

    /// Symmetric two-ended binary-carry spine concatenation (preserves ALL shared `uid`s!).
    fn cat_spine_nonempty(&mut self, a: BitRef, b: BitRef) -> BitRef {
        debug_assert!(!a.is_empty() && !b.is_empty());
        debug_assert!(!a.is_buf() && !b.is_buf());
        let tot = a.length_ref().add_ref(b.length_ref());
        if tot.fits_u64() && tot.as_u64() <= LIT_MAX {
            let la = a.length_ref().as_u64() as u8;
            let lb = b.length_ref().as_u64() as u8;
            let ba = self.bit_get_range64(&a, &BitLen::ZERO, la);
            let bb = self.bit_get_range64(&b, &BitLen::ZERO, lb);
            self.emit_era_bit(a);
            self.emit_era_bit(b);
            return self.mk_bit_lit_msb(ba | (bb >> la), la + lb);
        }
        if a.height() == 1 && a.ptr_eq(&b) {
            self.emit_era_bit(b);
            return self.mk_bit_repeat(Pass::Move(a), BitLen::from_u64(2));
        }
        if a.kind() == BitKind::Rep && b.kind() == BitKind::Rep {
            let same = {
                let ac = a.as_cell().unwrap();
                let bc = b.as_cell().unwrap();
                let ab = ac.base.as_ref().unwrap();
                let bb = bc.base.as_ref().unwrap();
                if ab.ptr_eq(bb) {
                    Some((ab.clone(), ac.count.add_ref(&bc.count)))
                } else {
                    None
                }
            };
            if let Some((base_c, cnt)) = same {
                self.emit_era_bit(a);
                self.emit_era_bit(b);
                return self.mk_bit_repeat(Pass::Move(base_c), cnt);
            }
        } else if a.kind() == BitKind::Rep && b.height() == 1 {
            let hit = {
                let ac = a.as_cell().unwrap();
                if ac.base.as_ref().unwrap().ptr_eq(&b) {
                    Some(ac.count.add_ref(&BitLen::ONE))
                } else {
                    None
                }
            };
            if let Some(cnt) = hit {
                self.emit_era_bit(a);
                return self.mk_bit_repeat(Pass::Move(b), cnt);
            }
        } else if b.kind() == BitKind::Rep && a.height() == 1 {
            let hit = {
                let bc = b.as_cell().unwrap();
                if bc.base.as_ref().unwrap().ptr_eq(&a) {
                    Some(bc.count.add_ref(&BitLen::ONE))
                } else {
                    None
                }
            };
            if let Some(cnt) = hit {
                self.emit_era_bit(b);
                return self.mk_bit_repeat(Pass::Move(a), cnt);
            }
        }
        let ha = a.height() as i32;
        let hb = b.height() as i32;
        if (-1..=1).contains(&(ha - hb)) {
            return self.mk_cat_kind(a, b, BitKind::Cat);
        }
        if ha + 1 < hb {
            self.deque_push_front(a, b)
        } else {
            self.deque_push_back(a, b)
        }
    }

    /// Persistent two-ended catenation of two arbitrary non-empty `BitRef`s!
    fn cat_owned(&mut self, a: BitRef, b: BitRef) -> BitRef {
        if a.is_all_zeros() && b.is_all_zeros() {
            let tot = a.length_ref().add_ref(b.length_ref());
            self.emit_era_bit(a);
            self.emit_era_bit(b);
            return self.mk_bit_zeros(&tot);
        }
        if a.is_all_ones() && b.is_all_ones() {
            let tot = a.length_ref().add_ref(b.length_ref());
            self.emit_era_bit(a);
            self.emit_era_bit(b);
            return self.mk_bit_ones(&tot);
        }
        if a.kind() == BitKind::Lit {
            let la = a.length_ref().as_u64() as u8;
            let ba = a.lit_bits();
            self.emit_era_bit(a);
            return self.prepend_bits_owned(ba, la, b);
        }
        if b.kind() == BitKind::Lit {
            let lb = b.length_ref().as_u64() as u8;
            let bb = b.lit_bits();
            self.emit_era_bit(b);
            return self.append_bits_owned(a, bb, lb);
        }
        // Peel outer `HeadBuf` from `a`
        let (a_head, a_rest) = if a.is_head_buf() {
            let (hb, hlen, tail) = {
                let c = a.as_cell().unwrap();
                (c.val, c.buf_len, c.right.as_ref().unwrap().clone())
            };
            self.emit_era_bit(a);
            (Some((hb, hlen)), tail)
        } else {
            (None, a)
        };
        // Peel outer `TailBuf` from `a_rest` and shift it onto `b`'s front in O(1)!
        let (a_spine, b_with_mid) = if a_rest.is_tail_buf() {
            let (init, tb, tlen) = {
                let c = a_rest.as_cell().unwrap();
                (c.left.as_ref().unwrap().clone(), c.val, c.buf_len)
            };
            self.emit_era_bit(a_rest);
            let b2 = self.prepend_bits_owned(tb, tlen, b);
            (init, b2)
        } else {
            (a_rest, b)
        };
        // Peel `HeadBuf` and `TailBuf` from `b_with_mid`
        let (b_mid_head, b_after_head) = if b_with_mid.is_head_buf() {
            let (hb, hlen, tail) = {
                let c = b_with_mid.as_cell().unwrap();
                (c.val, c.buf_len, c.right.as_ref().unwrap().clone())
            };
            self.emit_era_bit(b_with_mid);
            (Some((hb, hlen)), tail)
        } else {
            (None, b_with_mid)
        };
        let (b_spine_raw, b_tail) = if b_after_head.is_tail_buf() {
            let (init, tb, tlen) = {
                let c = b_after_head.as_cell().unwrap();
                (c.left.as_ref().unwrap().clone(), c.val, c.buf_len)
            };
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

    pub fn bit_cat(&mut self, a: Pass<'_, BitRef>, b: Pass<'_, BitRef>) -> BitRef {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        if a.as_ref().is_empty() {
            self.release_pass(a);
            return self.take_pass(b);
        }
        if b.as_ref().is_empty() {
            self.release_pass(b);
            return self.take_pass(a);
        }
        if a.as_ref().is_all_zeros() && b.as_ref().is_all_zeros() {
            let tot = a.as_ref().length_ref().add_ref(b.as_ref().length_ref());
            self.release_pass(a);
            self.release_pass(b);
            return self.mk_bit_zeros(&tot);
        }
        if a.as_ref().is_all_ones() && b.as_ref().is_all_ones() {
            let tot = a.as_ref().length_ref().add_ref(b.as_ref().length_ref());
            self.release_pass(a);
            self.release_pass(b);
            return self.mk_bit_ones(&tot);
        }
        if a.as_ref().kind() == BitKind::Lit && b.as_ref().kind() == BitKind::Lit {
            let la = a.as_ref().length_ref().as_u64() as u8;
            let lb = b.as_ref().length_ref().as_u64() as u8;
            if (la as u64) + (lb as u64) <= LIT_MAX {
                let ba = a.as_ref().lit_bits();
                let bb = b.as_ref().lit_bits();
                self.release_pass(a);
                self.release_pass(b);
                return self.mk_bit_lit_msb(ba | (bb >> la), la + lb);
            }
        }
        let oa = self.take_pass(a);
        let ob = self.take_pass(b);
        self.cat_owned(oa, ob)
    }

    // =========================================================================
    // Persistent Deque Left-Spine Drop + 64-Bit `HeadBuf` Refill & Reversal
    // =========================================================================

    fn drop_small_with_refill(&mut self, node: BitRef, k: u64) -> BitRef {
        debug_assert!(!node.is_head_buf());
        debug_assert!((1..=64).contains(&k));
        let ku = BitLen::from_u64(k);
        let rem = node.length_ref().sub_ref(&ku);
        debug_assert!(rem > BitLen::from_u64(LIT_MAX));

        let n_uid = node.uid();
        if n_uid >= 3 {
            if let Some(hit) = self.drop_cache.get(n_uid, k as u8) {
                self.stats.deque_cache_hits += 1;
                self.emit_era_bit(node);
                return hit;
            }
        }
        self.stats.deque_refills += 1;

        let refill_bits = self.bit_get_range64(&node, &ku, 64);
        let total_drop = ku.add_ref(&BitLen::from_u64(64));
        if &total_drop == node.length_ref() {
            self.emit_era_bit(node);
            return self.mk_bit_lit_msb(refill_bits, 64);
        }

        let (outer_tail_buf, mut cur) = if node.is_tail_buf() {
            let (init, tb, tlen) = {
                let c = node.as_cell().unwrap();
                (c.left.as_ref().unwrap().clone(), c.val, c.buf_len)
            };
            if &total_drop < init.length_ref() {
                self.emit_era_bit(node);
                (Some((tb, tlen)), init)
            } else {
                let rem_tb = node.length_ref().sub_ref(&total_drop).as_u64() as u8;
                let off_tb = total_drop.sub_ref(init.length_ref()).as_u64() as u8;
                self.emit_era_bit(init);
                self.emit_era_bit(node);
                let rest_leaf = self.mk_bit_lit_msb(tb << off_tb, rem_tb);
                return self.mk_head_buf(refill_bits, 64, rest_leaf);
            }
        } else {
            (None, node)
        };
        let mut skip = total_drop;
        let mut siblings: Vec<BitRef> = Vec::new();
        let bottom: BitRef = loop {
            self.stats.l1_steps += 1;
            self.stats.bit_op_steps += 1;
            if skip.is_zero() {
                break cur;
            }
            if cur.is_all_zeros()
                || &skip >= &cur.length_ref().sub_ref(cur.trail_zeros_ref())
            {
                let rem_l = cur.length_ref().sub_ref(&skip);
                self.emit_era_bit(cur);
                break self.mk_bit_zeros(&rem_l);
            }
            if cur.is_all_ones()
                || &skip >= &cur.length_ref().sub_ref(cur.trail_ones_ref())
            {
                let rem_l = cur.length_ref().sub_ref(&skip);
                self.emit_era_bit(cur);
                break self.mk_bit_ones(&rem_l);
            }
            match cur.kind() {
                BitKind::Empty => break BitRef::Empty,
                BitKind::Lit => {
                    let rem_l = cur.length_ref().sub_ref(&skip).as_u64() as u8;
                    let sk = skip.as_u64() as u32;
                    let bits = cur.lit_bits() << sk;
                    self.emit_era_bit(cur);
                    break self.mk_bit_lit_msb(bits, rem_l);
                }
                BitKind::Zeros => {
                    let rem_l = cur.length_ref().sub_ref(&skip);
                    self.emit_era_bit(cur);
                    break self.mk_bit_zeros(&rem_l);
                }
                BitKind::Rep => {
                    let (base, cnt) = {
                        let c = cur.as_cell().unwrap();
                        (c.base.as_ref().unwrap().clone(), c.count.clone())
                    };
                    self.emit_era_bit(cur);
                    let (full_drop, rem_drop) = skip.div_rem(base.length_ref());
                    let rem_cnt = cnt.sub_ref(&full_drop);
                    if rem_drop.is_zero() {
                        break self.mk_bit_repeat(Pass::Move(base), rem_cnt);
                    }
                    let head = self.bit_drop(Pass::Share(&base), &rem_drop);
                    if rem_cnt.is_one() {
                        self.emit_era_bit(base);
                        break head;
                    }
                    let tail = self.mk_bit_repeat(Pass::Move(base), rem_cnt.sub_ref(&BitLen::ONE));
                    break self.cat_owned(head, tail);
                }
                BitKind::HeadBuf => {
                    let (hb, hlen, tail) = {
                        let c = cur.as_cell().unwrap();
                        (c.val, c.buf_len, c.right.as_ref().unwrap().clone())
                    };
                    self.emit_era_bit(cur);
                    let hl = BitLen::from_u64(hlen as u64);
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
                    let (init, tb, tlen) = {
                        let c = cur.as_cell().unwrap();
                        (c.left.as_ref().unwrap().clone(), c.val, c.buf_len)
                    };
                    if &skip < init.length_ref() {
                        self.emit_era_bit(cur);
                        let tb_leaf = self.mk_bit_lit_msb(tb, tlen);
                        siblings.push(tb_leaf);
                        cur = init;
                    } else {
                        let rem_tb = cur.length_ref().sub_ref(&skip).as_u64() as u8;
                        let off_tb = skip.sub_ref(init.length_ref()).as_u64() as u8;
                        self.emit_era_bit(init);
                        self.emit_era_bit(cur);
                        break self.mk_bit_lit_msb(tb << off_tb, rem_tb);
                    }
                }
                BitKind::Cat | BitKind::DequeCons | BitKind::DequeSnoc => {
                    let (l, r) = {
                        let c = cur.as_cell().unwrap();
                        (
                            c.left.as_ref().unwrap().clone(),
                            c.right.as_ref().unwrap().clone(),
                        )
                    };
                    self.emit_era_bit(cur);
                    let ll = l.length();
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
                }
            }
        };

        let rest = if siblings.is_empty() {
            bottom
        } else {
            let mut it = siblings.into_iter();
            let mut acc = it.next().unwrap();
            for sib in it {
                acc = self.deque_push_front(sib, acc);
            }
            if bottom.is_empty() {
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
        if n_uid >= 3 {
            if let BitRef::Cell(ref rc) = result {
                self.drop_cache.insert(n_uid, k as u8, rc);
            }
        }
        result
    }

    pub fn bit_drop(&mut self, s: Pass<'_, BitRef>, k: &BitLen) -> BitRef {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        if k.is_zero() {
            return self.take_pass(s);
        }
        let ln = s.as_ref().length();
        if k >= &ln {
            debug_assert!(k == &ln, "bit_drop({}) > {}", k, ln);
            self.release_pass(s);
            return BitRef::Empty;
        }
        let rem = ln.sub_ref(k);
        if s.as_ref().is_all_zeros()
            || k >= &ln.sub_ref(s.as_ref().trail_zeros_ref())
        {
            self.release_pass(s);
            return self.mk_bit_zeros(&rem);
        }
        if s.as_ref().is_all_ones()
            || k >= &ln.sub_ref(s.as_ref().trail_ones_ref())
        {
            self.release_pass(s);
            return self.mk_bit_ones(&rem);
        }
        if rem.fits_u64() && rem.as_u64() <= LIT_MAX {
            let r8 = rem.as_u64() as u8;
            let bits = self.bit_get_range64(s.as_ref(), k, r8);
            self.release_pass(s);
            return self.mk_bit_lit_msb(bits, r8);
        }
        match s.as_ref().kind() {
            BitKind::Empty => {
                self.release_pass(s);
                BitRef::Empty
            }
            BitKind::Lit => {
                let r8 = rem.as_u64() as u8;
                let k8 = k.as_u64() as u32;
                let bits = s.as_ref().lit_bits() << k8;
                self.release_pass(s);
                self.mk_bit_lit_msb(bits, r8)
            }
            BitKind::Zeros => {
                self.release_pass(s);
                self.mk_bit_zeros(&rem)
            }
            BitKind::HeadBuf => {
                let (hb, hlen, tail) = {
                    let c = s.as_ref().as_cell().unwrap();
                    (c.val, c.buf_len, c.right.as_ref().unwrap().clone())
                };
                self.release_pass(s);
                let hl = BitLen::from_u64(hlen as u64);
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
                        && tail.length_ref().sub_ref(&rem_k) > BitLen::from_u64(LIT_MAX)
                    {
                        self.drop_small_with_refill(tail, rem_k.as_u64())
                    } else {
                        self.bit_drop(Pass::Move(tail), &rem_k)
                    }
                }
            }
            _ => {
                if k.fits_u64() && k.as_u64() <= 64 && rem > BitLen::from_u64(LIT_MAX) {
                    let owned = self.take_pass(s);
                    return self.drop_small_with_refill(owned, k.as_u64());
                }
                match s.as_ref().kind() {
                    BitKind::TailBuf => {
                        let (init, tb, tlen) = {
                            let c = s.as_ref().as_cell().unwrap();
                            (c.left.as_ref().unwrap().clone(), c.val, c.buf_len)
                        };
                        self.release_pass(s);
                        if k < init.length_ref() {
                            let di = self.bit_drop(Pass::Move(init), k);
                            self.append_bits_owned(di, tb, tlen)
                        } else if k == init.length_ref() {
                            self.emit_era_bit(init);
                            self.mk_bit_lit_msb(tb, tlen)
                        } else {
                            let off = k.sub_ref(init.length_ref()).as_u64() as u8;
                            self.emit_era_bit(init);
                            self.mk_bit_lit_msb(tb << off, tlen - off)
                        }
                    }
                    BitKind::Rep => {
                        let (base, cnt) = {
                            let c = s.as_ref().as_cell().unwrap();
                            (c.base.as_ref().unwrap().clone(), c.count.clone())
                        };
                        self.release_pass(s);
                        let (full_drop, rem_drop) = k.div_rem(base.length_ref());
                        let rem_cnt = cnt.sub_ref(&full_drop);
                        if rem_drop.is_zero() {
                            return self.mk_bit_repeat(Pass::Move(base), rem_cnt);
                        }
                        let head = self.bit_drop(Pass::Share(&base), &rem_drop);
                        if rem_cnt.is_one() {
                            self.emit_era_bit(base);
                            return head;
                        }
                        let tail =
                            self.mk_bit_repeat(Pass::Move(base), rem_cnt.sub_ref(&BitLen::ONE));
                        self.cat_owned(head, tail)
                    }
                    BitKind::Cat | BitKind::DequeCons | BitKind::DequeSnoc => {
                        let (left, right) = {
                            let c = s.as_ref().as_cell().unwrap();
                            (
                                c.left.as_ref().unwrap().clone(),
                                c.right.as_ref().unwrap().clone(),
                            )
                        };
                        self.release_pass(s);
                        let ll = left.length();
                        if k < &ll {
                            let dl = self.bit_drop(Pass::Move(left), k);
                            self.cat_owned(dl, right)
                        } else if k == &ll {
                            self.emit_era_bit(left);
                            right
                        } else {
                            self.emit_era_bit(left);
                            self.bit_drop(Pass::Move(right), &k.sub_ref(&ll))
                        }
                    }
                    _ => unreachable!(),
                }
            }
        }
    }

    pub fn bit_take(&mut self, s: Pass<'_, BitRef>, k: &BitLen) -> BitRef {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        if k.is_zero() {
            self.release_pass(s);
            return BitRef::Empty;
        }
        if k >= s.as_ref().length_ref() {
            return self.take_pass(s);
        }
        if k <= s.as_ref().lead_zeros_ref() {
            self.release_pass(s);
            return self.mk_bit_zeros(k);
        }
        if k <= s.as_ref().lead_ones_ref() {
            self.release_pass(s);
            return self.mk_bit_ones(k);
        }
        if k.fits_u64() && k.as_u64() <= LIT_MAX {
            let k8 = k.as_u64() as u8;
            let bits = s.as_ref().head64() & mask_high_bits(k8);
            self.release_pass(s);
            return self.mk_bit_lit_msb(bits, k8);
        }
        match s.as_ref().kind() {
            BitKind::Empty => {
                self.release_pass(s);
                BitRef::Empty
            }
            BitKind::Lit => {
                let k8 = k.as_u64() as u8;
                let bits = s.as_ref().lit_bits() & mask_high_bits(k8);
                self.release_pass(s);
                self.mk_bit_lit_msb(bits, k8)
            }
            BitKind::Zeros => {
                self.release_pass(s);
                self.mk_bit_zeros(k)
            }
            BitKind::HeadBuf => {
                let (hb, hlen, tail) = {
                    let c = s.as_ref().as_cell().unwrap();
                    (c.val, c.buf_len, c.right.as_ref().unwrap().clone())
                };
                self.release_pass(s);
                let hl = BitLen::from_u64(hlen as u64);
                if k <= &hl {
                    self.emit_era_bit(tail);
                    let k8 = k.as_u64() as u8;
                    self.mk_bit_lit_msb(hb & mask_high_bits(k8), k8)
                } else {
                    let tr = self.bit_take(Pass::Move(tail), &k.sub_ref(&hl));
                    if tr.is_head_buf() {
                        self.prepend_bits_owned(hb, hlen, tr)
                    } else {
                        self.mk_head_buf(hb, hlen, tr)
                    }
                }
            }
            BitKind::TailBuf => {
                let (init, tb, _) = {
                    let c = s.as_ref().as_cell().unwrap();
                    (c.left.as_ref().unwrap().clone(), c.val, c.buf_len)
                };
                self.release_pass(s);
                if k < init.length_ref() {
                    self.bit_take(Pass::Move(init), k)
                } else if k == init.length_ref() {
                    self.stats.deque_head_hits += 1;
                    init
                } else {
                    self.stats.deque_head_hits += 1;
                    let keep_tb = k.sub_ref(init.length_ref()).as_u64() as u8;
                    self.mk_tail_buf(init, tb & mask_high_bits(keep_tb), keep_tb)
                }
            }
            BitKind::Rep => {
                let base = s.as_ref().as_cell().unwrap().base.as_ref().unwrap().clone();
                self.release_pass(s);
                let (full_take, rem_take) = k.div_rem(base.length_ref());
                if rem_take.is_zero() {
                    return self.mk_bit_repeat(Pass::Move(base), full_take);
                }
                let tail = self.bit_take(Pass::Share(&base), &rem_take);
                if full_take.is_zero() {
                    self.emit_era_bit(base);
                    return tail;
                }
                let head = self.mk_bit_repeat(Pass::Move(base), full_take);
                self.cat_owned(head, tail)
            }
            BitKind::Cat | BitKind::DequeCons | BitKind::DequeSnoc => {
                let (left, right) = {
                    let c = s.as_ref().as_cell().unwrap();
                    (
                        c.left.as_ref().unwrap().clone(),
                        c.right.as_ref().unwrap().clone(),
                    )
                };
                self.release_pass(s);
                let ll = left.length();
                if k < &ll {
                    self.emit_era_bit(right);
                    self.bit_take(Pass::Move(left), k)
                } else if k == &ll {
                    self.emit_era_bit(right);
                    left
                } else {
                    let tr = self.bit_take(Pass::Move(right), &k.sub_ref(&ll));
                    self.cat_owned(left, tr)
                }
            }
        }
    }

    pub fn bit_strip_ones(&mut self, s: Pass<'_, BitRef>) -> BitRef {
        let to = s.as_ref().trail_ones();
        if to.is_zero() {
            return self.take_pass(s);
        }
        let target = s.as_ref().length_ref().sub_ref(&to);
        self.bit_take(s, &target)
    }

    // =========================================================================
    // Zero-Alloc Range Extraction, Cursor Queries & Zero-Alloc Prefix Hash
    // =========================================================================

    /// Extract exact packed `length <= 64` bits (MSB-aligned) from `nd[start .. start + length]` with ZERO allocations!
    pub fn bit_get_range64(&mut self, nd: &BitRef, start: &BitLen, length: u8) -> u64 {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        if length == 0 {
            return 0;
        }
        if start.fits_u64() && start.as_u64().saturating_add(length as u64) <= 64 {
            return (nd.head64() << (start.as_u64() as u32)) & mask_high_bits(length);
        }
        let ln = nd.length_ref();
        let end = start.add_ref(&BitLen::from_u64(length as u64));
        if &end <= nd.lead_zeros_ref() || within_trail(start, ln, nd.trail_zeros_ref()) {
            return 0;
        }
        if &end <= nd.lead_ones_ref() || within_trail(start, ln, nd.trail_ones_ref()) {
            return mask_high_bits(length);
        }
        match nd.kind() {
            BitKind::Empty | BitKind::Zeros => 0,
            BitKind::Lit => (nd.lit_bits() << (start.as_u64() as u32)) & mask_high_bits(length),
            BitKind::HeadBuf => {
                let c = nd.as_cell().unwrap();
                let tail = c.right.as_ref().unwrap();
                let hl = BitLen::from_u64(c.buf_len as u64);
                if end <= hl {
                    (c.val << (start.as_u64() as u32)) & mask_high_bits(length)
                } else if start >= &hl {
                    self.bit_get_range64(tail, &start.sub_ref(&hl), length)
                } else {
                    let left_n = hl.sub_ref(start).as_u64() as u8;
                    let right_n = length - left_n;
                    let lb = (c.val << (start.as_u64() as u32)) & mask_high_bits(left_n);
                    let rb = self.bit_get_range64(tail, &BitLen::ZERO, right_n);
                    lb | (rb >> left_n)
                }
            }
            BitKind::TailBuf => {
                let c = nd.as_cell().unwrap();
                let init = c.left.as_ref().unwrap();
                let il = init.length_ref();
                if &end <= il {
                    self.bit_get_range64(init, start, length)
                } else if start >= il {
                    let toff = start.sub_ref(il).as_u64() as u32;
                    (c.val << toff) & mask_high_bits(length)
                } else {
                    let left_n = il.sub_ref(start).as_u64() as u8;
                    let right_n = length - left_n;
                    let lb = self.bit_get_range64(init, start, left_n);
                    let rb = c.val & mask_high_bits(right_n);
                    lb | (rb >> left_n)
                }
            }
            BitKind::Rep => {
                let c = nd.as_cell().unwrap();
                let base = c.base.as_ref().unwrap();
                let bl = base.length_ref();
                let mut out = 0u64;
                let mut filled = 0u8;
                let (_, mut cur_off) = start.div_rem(bl);
                while filled < length {
                    let rem_in_b = bl.sub_ref(&cur_off);
                    let want = BitLen::from_u64((length - filled) as u64);
                    let take = if want <= rem_in_b {
                        length - filled
                    } else {
                        rem_in_b.as_u64() as u8
                    };
                    let chunk = self.bit_get_range64(base, &cur_off, take);
                    out |= chunk >> filled;
                    filled += take;
                    cur_off = BitLen::ZERO;
                }
                out
            }
            BitKind::Cat | BitKind::DequeCons | BitKind::DequeSnoc => {
                let c = nd.as_cell().unwrap();
                let left = c.left.as_ref().unwrap();
                let right = c.right.as_ref().unwrap();
                let ll = left.length_ref();
                if &end <= ll {
                    self.bit_get_range64(left, start, length)
                } else if start >= ll {
                    self.bit_get_range64(right, &start.sub_ref(ll), length)
                } else {
                    let left_n = ll.sub_ref(start).as_u64() as u8;
                    let right_n = length - left_n;
                    let lb = self.bit_get_range64(left, start, left_n);
                    let rb = self.bit_get_range64(right, &BitLen::ZERO, right_n);
                    lb | (rb >> left_n)
                }
            }
        }
    }

    pub fn bit_lead_zeros_at(&mut self, nd: &BitRef, pos: &BitLen, lim: &BitLen) -> BitLen {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        let ln = nd.length_ref();
        if pos >= ln || lim.is_zero() {
            return BitLen::ZERO;
        }
        let avail = ln.sub_ref(pos);
        let rem = if &avail <= lim { avail } else { lim.clone() };
        if pos.is_zero() {
            let lz = nd.lead_zeros_ref();
            return if &rem <= lz { rem } else { lz.clone() };
        }
        if nd.is_all_zeros() || within_trail(pos, ln, nd.trail_zeros_ref()) {
            return rem;
        }
        if nd.is_all_ones() || within_trail(pos, ln, nd.trail_ones_ref()) {
            return BitLen::ZERO;
        }
        if pos < nd.lead_zeros_ref() {
            let from_lead = nd.lead_zeros_ref().sub_ref(pos);
            return if rem <= from_lead { rem } else { from_lead };
        }
        match nd.kind() {
            BitKind::Empty => BitLen::ZERO,
            BitKind::Zeros => rem,
            BitKind::Lit => {
                let rem_u = rem.as_u64() as u8;
                let v = (nd.lit_bits() << (pos.as_u64() as u32)) & mask_high_bits(rem_u);
                BitLen::from_u64((v.leading_zeros() as u64).min(rem_u as u64))
            }
            BitKind::HeadBuf => {
                let c = nd.as_cell().unwrap();
                let tail = c.right.as_ref().unwrap();
                let hl = BitLen::from_u64(c.buf_len as u64);
                if pos >= &hl {
                    return self.bit_lead_zeros_at(tail, &pos.sub_ref(&hl), &rem);
                }
                let left_avail = hl.sub_ref(pos);
                let take = if rem <= left_avail {
                    rem.as_u64() as u8
                } else {
                    left_avail.as_u64() as u8
                };
                let v = (c.val << (pos.as_u64() as u32)) & mask_high_bits(take);
                let zl = (v.leading_zeros() as u64).min(take as u64);
                let zlu = BitLen::from_u64(zl);
                if rem <= left_avail || zlu < left_avail {
                    return zlu;
                }
                let rest = rem.sub_ref(&zlu);
                let tlz = tail.lead_zeros_ref();
                zlu.add_ref(if &rest <= tlz { &rest } else { tlz })
            }
            BitKind::TailBuf => {
                let c = nd.as_cell().unwrap();
                let init = c.left.as_ref().unwrap();
                let il = init.length_ref();
                if pos >= il {
                    let off = pos.sub_ref(il).as_u64() as u32;
                    let rem_u = rem.as_u64() as u8;
                    let v = (c.val << off) & mask_high_bits(rem_u);
                    return BitLen::from_u64((v.leading_zeros() as u64).min(rem_u as u64));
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
                let v = c.val & mask_high_bits(rest);
                let zr = (v.leading_zeros() as u64).min(rest as u64);
                zl.add_ref(&BitLen::from_u64(zr))
            }
            BitKind::Rep => {
                let c = nd.as_cell().unwrap();
                let base = c.base.as_ref().unwrap();
                let bl = base.length_ref();
                let (_, in_b) = pos.div_rem(bl);
                let take1 = bl.sub_ref(&in_b);
                if rem <= take1 {
                    return self.bit_lead_zeros_at(base, &in_b, &rem);
                }
                let z1 = self.bit_lead_zeros_at(base, &in_b, &take1);
                if z1 < take1 {
                    return z1;
                }
                if base.is_all_zeros() {
                    return rem;
                }
                let rest = rem.sub_ref(&z1);
                let blz = base.lead_zeros_ref();
                z1.add_ref(if &rest <= blz { &rest } else { blz })
            }
            BitKind::Cat | BitKind::DequeCons | BitKind::DequeSnoc => {
                let c = nd.as_cell().unwrap();
                let left = c.left.as_ref().unwrap();
                let right = c.right.as_ref().unwrap();
                let ll = left.length_ref();
                if pos >= ll {
                    return self.bit_lead_zeros_at(right, &pos.sub_ref(ll), &rem);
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
                let rlz = right.lead_zeros_ref();
                zl.add_ref(if &rest <= rlz { &rest } else { rlz })
            }
        }
    }

    pub fn bit_lead_ones_at(&mut self, nd: &BitRef, pos: &BitLen, lim: &BitLen) -> BitLen {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        let ln = nd.length_ref();
        if pos >= ln || lim.is_zero() {
            return BitLen::ZERO;
        }
        let avail = ln.sub_ref(pos);
        let rem = if &avail <= lim { avail } else { lim.clone() };
        if pos.is_zero() {
            let lo = nd.lead_ones_ref();
            return if &rem <= lo { rem } else { lo.clone() };
        }
        if nd.is_all_ones() || within_trail(pos, ln, nd.trail_ones_ref()) {
            return rem;
        }
        if nd.is_all_zeros() || within_trail(pos, ln, nd.trail_zeros_ref()) {
            return BitLen::ZERO;
        }
        if pos < nd.lead_ones_ref() {
            let from_lead = nd.lead_ones_ref().sub_ref(pos);
            return if rem <= from_lead { rem } else { from_lead };
        }
        match nd.kind() {
            BitKind::Empty | BitKind::Zeros => BitLen::ZERO,
            BitKind::Lit => {
                let rem_u = rem.as_u64() as u8;
                let v = !((nd.lit_bits() << (pos.as_u64() as u32)) & mask_high_bits(rem_u));
                BitLen::from_u64((v.leading_zeros() as u64).min(rem_u as u64))
            }
            BitKind::HeadBuf => {
                let c = nd.as_cell().unwrap();
                let tail = c.right.as_ref().unwrap();
                let hl = BitLen::from_u64(c.buf_len as u64);
                if pos >= &hl {
                    return self.bit_lead_ones_at(tail, &pos.sub_ref(&hl), &rem);
                }
                let left_avail = hl.sub_ref(pos);
                let take = if rem <= left_avail {
                    rem.as_u64() as u8
                } else {
                    left_avail.as_u64() as u8
                };
                let v = !((c.val << (pos.as_u64() as u32)) & mask_high_bits(take));
                let ol = (v.leading_zeros() as u64).min(take as u64);
                let olu = BitLen::from_u64(ol);
                if rem <= left_avail || olu < left_avail {
                    return olu;
                }
                let rest = rem.sub_ref(&olu);
                let tlo = tail.lead_ones_ref();
                olu.add_ref(if &rest <= tlo { &rest } else { tlo })
            }
            BitKind::TailBuf => {
                let c = nd.as_cell().unwrap();
                let init = c.left.as_ref().unwrap();
                let il = init.length_ref();
                if pos >= il {
                    let off = pos.sub_ref(il).as_u64() as u32;
                    let rem_u = rem.as_u64() as u8;
                    let v = !((c.val << off) & mask_high_bits(rem_u));
                    return BitLen::from_u64((v.leading_zeros() as u64).min(rem_u as u64));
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
                let v = !(c.val & mask_high_bits(rest));
                let or = (v.leading_zeros() as u64).min(rest as u64);
                ol.add_ref(&BitLen::from_u64(or))
            }
            BitKind::Rep => {
                let c = nd.as_cell().unwrap();
                let base = c.base.as_ref().unwrap();
                let bl = base.length_ref();
                let (_, in_b) = pos.div_rem(bl);
                let take1 = bl.sub_ref(&in_b);
                if rem <= take1 {
                    return self.bit_lead_ones_at(base, &in_b, &rem);
                }
                let o1 = self.bit_lead_ones_at(base, &in_b, &take1);
                if o1 < take1 {
                    return o1;
                }
                if base.is_all_ones() {
                    return rem;
                }
                let rest = rem.sub_ref(&o1);
                let blo = base.lead_ones_ref();
                o1.add_ref(if &rest <= blo { &rest } else { blo })
            }
            BitKind::Cat | BitKind::DequeCons | BitKind::DequeSnoc => {
                let c = nd.as_cell().unwrap();
                let left = c.left.as_ref().unwrap();
                let right = c.right.as_ref().unwrap();
                let ll = left.length_ref();
                if pos >= ll {
                    return self.bit_lead_ones_at(right, &pos.sub_ref(ll), &rem);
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
                let rlo = right.lead_ones_ref();
                ol.add_ref(if &rest <= rlo { &rest } else { rlo })
            }
        }
    }

    pub fn bit_trail_zeros_at(&mut self, nd: &BitRef, end_pos: &BitLen) -> BitLen {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        if end_pos.is_zero() {
            return BitLen::ZERO;
        }
        let ln = nd.length_ref();
        if end_pos >= ln {
            return nd.trail_zeros();
        }
        if nd.is_all_zeros() || end_pos <= nd.lead_zeros_ref() {
            return end_pos.clone();
        }
        if nd.is_all_ones() || end_pos <= nd.lead_ones_ref() {
            return BitLen::ZERO;
        }
        match nd.kind() {
            BitKind::Empty => BitLen::ZERO,
            BitKind::Zeros => end_pos.clone(),
            BitKind::Lit => {
                let ep = end_pos.as_u64() as u8;
                let v = nd.lit_bits() & mask_high_bits(ep);
                if v == 0 {
                    end_pos.clone()
                } else {
                    BitLen::from_u64((v.trailing_zeros() as u64) - (64 - (ep as u64)))
                }
            }
            BitKind::HeadBuf => {
                let c = nd.as_cell().unwrap();
                let tail = c.right.as_ref().unwrap();
                let hl = BitLen::from_u64(c.buf_len as u64);
                if end_pos <= &hl {
                    let ep = end_pos.as_u64() as u8;
                    let v = c.val & mask_high_bits(ep);
                    if v == 0 {
                        return end_pos.clone();
                    }
                    return BitLen::from_u64((v.trailing_zeros() as u64) - (64 - (ep as u64)));
                }
                let right_len = end_pos.sub_ref(&hl);
                let zr = self.bit_trail_zeros_at(tail, &right_len);
                if zr < right_len {
                    return zr;
                }
                let h_tz = if c.val == 0 {
                    c.buf_len as u64
                } else {
                    (c.val.trailing_zeros() as u64) - (64 - (c.buf_len as u64))
                };
                zr.add_ref(&BitLen::from_u64(h_tz))
            }
            BitKind::TailBuf => {
                let c = nd.as_cell().unwrap();
                let init = c.left.as_ref().unwrap();
                let il = init.length_ref();
                if end_pos <= il {
                    return self.bit_trail_zeros_at(init, end_pos);
                }
                let ep = end_pos.sub_ref(il).as_u64() as u8;
                let v = c.val & mask_high_bits(ep);
                if v == 0 {
                    BitLen::from_u64(ep as u64).add_ref(init.trail_zeros_ref())
                } else {
                    BitLen::from_u64((v.trailing_zeros() as u64) - (64 - (ep as u64)))
                }
            }
            BitKind::Rep => {
                let c = nd.as_cell().unwrap();
                let base = c.base.as_ref().unwrap();
                let bl = base.length_ref();
                let (_, in_b) = end_pos.div_rem(bl);
                if in_b.is_zero() {
                    if base.is_all_zeros() {
                        return end_pos.clone();
                    }
                    return base.trail_zeros();
                }
                let z1 = self.bit_trail_zeros_at(base, &in_b);
                if z1 < in_b || end_pos == &in_b {
                    return z1;
                }
                if base.is_all_zeros() {
                    return end_pos.clone();
                }
                z1.add_ref(base.trail_zeros_ref())
            }
            BitKind::Cat | BitKind::DequeCons | BitKind::DequeSnoc => {
                let c = nd.as_cell().unwrap();
                let left = c.left.as_ref().unwrap();
                let right = c.right.as_ref().unwrap();
                let ll = left.length_ref();
                if end_pos <= ll {
                    return self.bit_trail_zeros_at(left, end_pos);
                }
                let right_len = end_pos.sub_ref(ll);
                let zr = self.bit_trail_zeros_at(right, &right_len);
                if zr < right_len {
                    return zr;
                }
                zr.add_ref(left.trail_zeros_ref())
            }
        }
    }

    /// Zero-allocation, zero-`pow_mod`, single-path O(height) exact 128-bit KR prefix hash `(h1, h2, p1, p2)` of `nd[0..k]`!
    pub fn prefix_hash_exact(&mut self, nd: &BitRef, k: &BitLen) -> (u64, u64, u64, u64) {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        if k.is_zero() {
            return (0, 0, 1, 1);
        }
        if k == nd.length_ref() {
            return (nd.h1(), nd.h2(), nd.p1(), nd.p2());
        }
        if k <= nd.lead_zeros_ref() {
            return zeros_hash_and_pow_len(k);
        }
        if k <= nd.lead_ones_ref() {
            return ones_hash_and_pow_len(k);
        }
        if k.fits_u64() && k.as_u64() <= 64 {
            let k8 = k.as_u64() as u8;
            let (h1, h2) = inline_hashes_msb(nd.head64() & mask_high_bits(k8), k8);
            return (h1, h2, SMALL_POW_B1[k8 as usize], SMALL_POW_B2[k8 as usize]);
        }
        match nd.kind() {
            BitKind::Empty => (0, 0, 1, 1),
            BitKind::Zeros => zeros_hash_and_pow_len(k),
            BitKind::Lit => {
                let k8 = k.as_u64() as u8;
                let (h1, h2) = inline_hashes_msb(nd.lit_bits() & mask_high_bits(k8), k8);
                (h1, h2, SMALL_POW_B1[k8 as usize], SMALL_POW_B2[k8 as usize])
            }
            BitKind::HeadBuf => {
                let c = nd.as_cell().unwrap();
                let tail = c.right.as_ref().unwrap();
                let hl = BitLen::from_u64(c.buf_len as u64);
                let (hh1, hh2) = inline_hashes_msb(c.val, c.buf_len);
                let hp1 = SMALL_POW_B1[c.buf_len as usize];
                let hp2 = SMALL_POW_B2[c.buf_len as usize];
                let (th1, th2, tp1, tp2) = self.prefix_hash_exact(tail, &k.sub_ref(&hl));
                (
                    add_mod_p1(mul_mod_p1(hh1, tp1), th1),
                    add_mod_p2(mul_mod_p2(hh2, tp2), th2),
                    mul_mod_p1(hp1, tp1),
                    mul_mod_p2(hp2, tp2),
                )
            }
            BitKind::TailBuf => {
                let c = nd.as_cell().unwrap();
                let init = c.left.as_ref().unwrap();
                if k <= init.length_ref() {
                    return self.prefix_hash_exact(init, k);
                }
                let r8 = k.sub_ref(init.length_ref()).as_u64() as u8;
                let (th1, th2) = inline_hashes_msb(c.val & mask_high_bits(r8), r8);
                let tp1 = SMALL_POW_B1[r8 as usize];
                let tp2 = SMALL_POW_B2[r8 as usize];
                (
                    add_mod_p1(mul_mod_p1(init.h1(), tp1), th1),
                    add_mod_p2(mul_mod_p2(init.h2(), tp2), th2),
                    mul_mod_p1(init.p1(), tp1),
                    mul_mod_p2(init.p2(), tp2),
                )
            }
            BitKind::Rep => {
                let c = nd.as_cell().unwrap();
                let base = c.base.as_ref().unwrap();
                let (full_cnt, rem) = k.div_rem(base.length_ref());
                let (fh1, fh2, fp1, fp2) = if full_cnt.is_zero() {
                    (0, 0, 1, 1)
                } else if full_cnt.is_one() {
                    (base.h1(), base.h2(), base.p1(), base.p2())
                } else {
                    let r1 = base.p1();
                    let r2 = base.p2();
                    (
                        mul_mod_p1(base.h1(), geom_sum_mod_p1_len(r1, &full_cnt)),
                        mul_mod_p2(base.h2(), geom_sum_mod_p2_len(r2, &full_cnt)),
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
                let c = nd.as_cell().unwrap();
                let left = c.left.as_ref().unwrap();
                let right = c.right.as_ref().unwrap();
                if k <= left.length_ref() {
                    self.prefix_hash_exact(left, k)
                } else {
                    let (rh1, rh2, rp1, rp2) =
                        self.prefix_hash_exact(right, &k.sub_ref(left.length_ref()));
                    (
                        add_mod_p1(mul_mod_p1(left.h1(), rp1), rh1),
                        add_mod_p2(mul_mod_p2(left.h2(), rp2), rh2),
                        mul_mod_p1(left.p1(), rp1),
                        mul_mod_p2(left.p2(), rp2),
                    )
                }
            }
        }
    }

    /// Zero-allocation exact 128-bit KR sub-range hash `(h1, h2, p1, p2)` of `nd[start .. start + len]`!
    pub fn sub_hash_exact(
        &mut self,
        nd: &BitRef,
        start: &BitLen,
        len: &BitLen,
    ) -> (u64, u64, u64, u64) {
        if len.is_zero() {
            return (0, 0, 1, 1);
        }
        if start.is_zero() {
            return self.prefix_hash_exact(nd, len);
        }
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        let ln = nd.length_ref();
        let end = start.add_ref(len);
        if &end <= nd.lead_zeros_ref() || within_trail(start, ln, nd.trail_zeros_ref()) {
            return zeros_hash_and_pow_len(len);
        }
        if &end <= nd.lead_ones_ref() || within_trail(start, ln, nd.trail_ones_ref()) {
            return ones_hash_and_pow_len(len);
        }
        if len.fits_u64() && len.as_u64() <= 64 {
            let l8 = len.as_u64() as u8;
            let bits = self.bit_get_range64(nd, start, l8);
            let (h1, h2) = inline_hashes_msb(bits, l8);
            return (h1, h2, SMALL_POW_B1[l8 as usize], SMALL_POW_B2[l8 as usize]);
        }
        match nd.kind() {
            BitKind::Empty => (0, 0, 1, 1),
            BitKind::Zeros => zeros_hash_and_pow_len(len),
            BitKind::Lit => {
                let l8 = len.as_u64() as u8;
                let bits = (nd.lit_bits() << (start.as_u64() as u32)) & mask_high_bits(l8);
                let (h1, h2) = inline_hashes_msb(bits, l8);
                (h1, h2, SMALL_POW_B1[l8 as usize], SMALL_POW_B2[l8 as usize])
            }
            BitKind::HeadBuf => {
                let c = nd.as_cell().unwrap();
                let tail = c.right.as_ref().unwrap();
                let hl = BitLen::from_u64(c.buf_len as u64);
                if start >= &hl {
                    return self.sub_hash_exact(tail, &start.sub_ref(&hl), len);
                }
                let left_n = hl.sub_ref(start).as_u64() as u8;
                let lb = (c.val << (start.as_u64() as u32)) & mask_high_bits(left_n);
                let (lh1, lh2) = inline_hashes_msb(lb, left_n);
                let lp1 = SMALL_POW_B1[left_n as usize];
                let lp2 = SMALL_POW_B2[left_n as usize];
                let (rh1, rh2, rp1, rp2) =
                    self.prefix_hash_exact(tail, &len.sub_ref(&BitLen::from_u64(left_n as u64)));
                (
                    add_mod_p1(mul_mod_p1(lh1, rp1), rh1),
                    add_mod_p2(mul_mod_p2(lh2, rp2), rh2),
                    mul_mod_p1(lp1, rp1),
                    mul_mod_p2(lp2, rp2),
                )
            }
            BitKind::TailBuf => {
                let c = nd.as_cell().unwrap();
                let init = c.left.as_ref().unwrap();
                let il = init.length_ref();
                if &end <= il {
                    return self.sub_hash_exact(init, start, len);
                }
                if start >= il {
                    let l8 = len.as_u64() as u8;
                    let off = start.sub_ref(il).as_u64() as u32;
                    let bits = (c.val << off) & mask_high_bits(l8);
                    let (h1, h2) = inline_hashes_msb(bits, l8);
                    return (h1, h2, SMALL_POW_B1[l8 as usize], SMALL_POW_B2[l8 as usize]);
                }
                let left_len = il.sub_ref(start);
                let right_n = end.sub_ref(il).as_u64() as u8;
                let (lh1, lh2, lp1, lp2) = self.sub_hash_exact(init, start, &left_len);
                let (rh1, rh2) = inline_hashes_msb(c.val & mask_high_bits(right_n), right_n);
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
                let c = nd.as_cell().unwrap();
                let base = c.base.as_ref().unwrap();
                let bl = base.length_ref();
                let (_, in_b) = start.div_rem(bl);
                let first_avail = bl.sub_ref(&in_b);
                if len <= &first_avail {
                    return self.sub_hash_exact(base, &in_b, len);
                }
                let (h1_a, h2_a, p1_a, p2_a) = self.sub_hash_exact(base, &in_b, &first_avail);
                let rem_after = len.sub_ref(&first_avail);
                let (full_cnt, tail_rem) = rem_after.div_rem(bl);
                let (mut ah1, mut ah2, mut ap1, mut ap2) = (h1_a, h2_a, p1_a, p2_a);
                if !full_cnt.is_zero() {
                    let r1 = base.p1();
                    let r2 = base.p2();
                    let fh1 = mul_mod_p1(base.h1(), geom_sum_mod_p1_len(r1, &full_cnt));
                    let fh2 = mul_mod_p2(base.h2(), geom_sum_mod_p2_len(r2, &full_cnt));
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
                let c = nd.as_cell().unwrap();
                let left = c.left.as_ref().unwrap();
                let right = c.right.as_ref().unwrap();
                let ll = left.length_ref();
                if &end <= ll {
                    self.sub_hash_exact(left, start, len)
                } else if start >= ll {
                    self.sub_hash_exact(right, &start.sub_ref(ll), len)
                } else {
                    let left_len = ll.sub_ref(start);
                    let right_len = end.sub_ref(ll);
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

    pub fn bit_from_str(&mut self, s: &str) -> BitRef {
        if s.is_empty() {
            return BitRef::Empty;
        }
        let bytes = s.as_bytes();
        let mut acc = BitRef::Empty;
        let mut i = 0;
        while i < bytes.len() {
            let take = (bytes.len() - i).min(LIT_MAX as usize);
            let mut bits = 0u64;
            for j in 0..take {
                if bytes[i + j] == b'1' {
                    bits |= 1u64 << (63 - j);
                }
            }
            let lit = self.mk_bit_lit_msb(bits, take as u8);
            acc = self.bit_cat(Pass::Move(acc), Pass::Move(lit));
            i += take;
        }
        acc
    }

    pub fn bit_to_str(nd: &BitRef, max_len: usize) -> Result<String, String> {
        let ln = nd.length_ref();
        if !ln.fits_u64() || (ln.as_u64() as usize) > max_len {
            return Err(format!("BitCell length {} exceeds max_len={}", ln, max_len));
        }
        let mut out = String::with_capacity(ln.as_u64() as usize);
        let mut stk: Vec<BitRef> = vec![nd.clone()];
        while let Some(cur) = stk.pop() {
            match cur.kind() {
                BitKind::Empty => {}
                BitKind::Zeros => {
                    let n = cur.length_ref().as_u64() as usize;
                    for _ in 0..n {
                        out.push('0');
                    }
                }
                BitKind::Lit => {
                    let l = cur.length_ref().as_u64() as u8;
                    let bits = cur.lit_bits();
                    for i in 0..l {
                        out.push(if ((bits >> (63 - i)) & 1) != 0 {
                            '1'
                        } else {
                            '0'
                        });
                    }
                }
                BitKind::HeadBuf => {
                    let c = cur.as_cell().unwrap();
                    for i in 0..c.buf_len {
                        out.push(if ((c.val >> (63 - i)) & 1) != 0 {
                            '1'
                        } else {
                            '0'
                        });
                    }
                    stk.push(c.right.as_ref().unwrap().clone());
                }
                BitKind::TailBuf => {
                    let c = cur.as_cell().unwrap();
                    let sub = Self::bit_to_str(c.left.as_ref().unwrap(), max_len)?;
                    out.push_str(&sub);
                    for i in 0..c.buf_len {
                        out.push(if ((c.val >> (63 - i)) & 1) != 0 {
                            '1'
                        } else {
                            '0'
                        });
                    }
                }
                BitKind::Rep => {
                    let c = cur.as_cell().unwrap();
                    let sub = Self::bit_to_str(c.base.as_ref().unwrap(), max_len)?;
                    let cnt = c.count.as_u64() as usize;
                    for _ in 0..cnt {
                        out.push_str(&sub);
                    }
                }
                BitKind::Cat | BitKind::DequeCons | BitKind::DequeSnoc => {
                    let c = cur.as_cell().unwrap();
                    stk.push(c.right.as_ref().unwrap().clone());
                    stk.push(c.left.as_ref().unwrap().clone());
                }
            }
        }
        Ok(out)
    }

    // =========================================================================
    // Zero-Slicing Single-Child Non-Branching `verify_overlap` (`Transport(L,X,Y,R)`)
    // =========================================================================

    /// Zero-slicing, single-child non-branching deterministic overlap prover!
    /// Proves bit-for-bit equality of `a[0..|a|)` and `b[0..|b|)` placed at `[off, off + |b|)`
    /// on their maximal overlap `[max(0, off), min(|a|, off + |b|))` with ZERO hash trust!
    pub fn verify_overlap(
        &mut self,
        a: &BitRef,
        b: &BitRef,
        off: BitOff,
        budget: &mut u64,
    ) -> Option<bool> {
        if *budget == 0 {
            return None;
        }
        *budget -= 1;
        self.stats.l1_steps += 1;
        self.stats.transport_steps += 1;

        let la = a.length_ref();
        let lb = b.length_ref();
        let (ov_lo, ov_len, b_start) = match off.overlap_bounds(la, lb) {
            Some(v) => v,
            None => return Some(true),
        };
        let ov_hi = ov_lo.add_ref(&ov_len);
        let b_end = b_start.add_ref(&ov_len);

        // 1. Exact aligned pointer / full-length / prefix O(1) checks
        if off.is_zero() {
            if a.ptr_eq(b) {
                self.stats.transport_cache_hits += 1;
                return Some(true);
            }
            if la == lb {
                if a.lead_zeros_ref() != b.lead_zeros_ref()
                    || a.lead_ones_ref() != b.lead_ones_ref()
                    || a.trail_zeros_ref() != b.trail_zeros_ref()
                    || a.trail_ones_ref() != b.trail_ones_ref()
                    || a.head64() != b.head64()
                    || a.h1() != b.h1()
                    || a.h2() != b.h2()
                {
                    self.stats.transport_hash_rejects += 1;
                    return Some(false);
                }
            } else {
                let mlz = if a.lead_zeros_ref() <= b.lead_zeros_ref() {
                    a.lead_zeros_ref()
                } else {
                    b.lead_zeros_ref()
                };
                if &ov_len > mlz && a.lead_zeros_ref() != b.lead_zeros_ref() {
                    return Some(false);
                }
            }
        }

        // 1b. O(1) `head64` overlap pre-filter for ALL `|off| < 64`!
        if ov_lo.fits_u64() && b_start.fits_u64() {
            let ao = ov_lo.as_u64();
            let bo = b_start.as_u64();
            if ao < 64 && bo < 64 {
                let avail = (64 - ao).min(64 - bo).min(ov_len.saturating_u64()) as u8;
                if avail > 0 {
                    let mask = mask_high_bits(avail);
                    let va = (a.head64() << (ao as u32)) & mask;
                    let vb = (b.head64() << (bo as u32)) & mask;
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
        let a_all_zero = a.is_all_zeros()
            || &ov_hi <= a.lead_zeros_ref()
            || within_trail(&ov_lo, la, a.trail_zeros_ref());
        let b_all_zero = b.is_all_zeros()
            || &b_end <= b.lead_zeros_ref()
            || within_trail(&b_start, lb, b.trail_zeros_ref());
        if a_all_zero && b_all_zero {
            return Some(true);
        }
        let a_all_one = a.is_all_ones()
            || &ov_hi <= a.lead_ones_ref()
            || within_trail(&ov_lo, la, a.trail_ones_ref());
        let b_all_one = b.is_all_ones()
            || &b_end <= b.lead_ones_ref()
            || within_trail(&b_start, lb, b.trail_ones_ref());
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

        // 3. Exact small-overlap leaf check (`ov_len <= 64`) with ZERO allocations!
        if ov_len.fits_u64() && ov_len.as_u64() <= 64 {
            let l8 = ov_len.as_u64() as u8;
            self.stats.transport_leaf_checks += 1;
            let va = self.bit_get_range64(a, &ov_lo, l8);
            let vb = self.bit_get_range64(b, &b_start, l8);
            return Some(va == vb);
        }

        // 4. Lock-Light Sharded Concurrent `transport_cache` lookup!
        let ua = a.uid();
        let ub = b.uid();
        let cache_key = if ua >= 3 && ub >= 3 {
            let k = ShardedTransportCache::canonical_key(ua, ub, &off);
            if self.transport_cache.contains(&k) {
                self.stats.transport_cache_hits += 1;
                return Some(true);
            }
            Some(k)
        } else {
            None
        };

        // 5. Fast O(1) `HeadBuf` & `TailBuf` unwrapping (ZERO allocations!)
        if a.is_head_buf() {
            let ac = a.as_cell().unwrap();
            let tail = ac.right.as_ref().unwrap();
            let hl = BitLen::from_u64(ac.buf_len as u64);
            if ov_lo < hl {
                let p_hi = if ov_hi <= hl { ov_hi.clone() } else { hl.clone() };
                let plen = p_hi.sub_ref(&ov_lo).as_u64() as u8;
                let va = (ac.val << (ov_lo.as_u64() as u32)) & mask_high_bits(plen);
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
                    self.transport_cache.insert(k);
                }
            }
            return Some(ok);
        }
        if b.is_head_buf() {
            let bc = b.as_cell().unwrap();
            let tail = bc.right.as_ref().unwrap();
            let hl = BitLen::from_u64(bc.buf_len as u64);
            if b_start < hl {
                let bp_hi = if b_end <= hl { b_end.clone() } else { hl.clone() };
                let plen = bp_hi.sub_ref(&b_start).as_u64() as u8;
                let va = self.bit_get_range64(a, &ov_lo, plen);
                let vb = (bc.val << (b_start.as_u64() as u32)) & mask_high_bits(plen);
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
                    self.transport_cache.insert(k);
                }
            }
            return Some(ok);
        }
        if a.is_tail_buf() {
            let ac = a.as_cell().unwrap();
            let init = ac.left.as_ref().unwrap();
            let il = init.length_ref();
            if &ov_hi > il {
                let p_lo = if &ov_lo >= il { ov_lo.clone() } else { il.clone() };
                let plen = ov_hi.sub_ref(&p_lo).as_u64() as u8;
                let va = (ac.val << (p_lo.sub_ref(il).as_u64() as u32)) & mask_high_bits(plen);
                let vb_off = b_start.add_ref(&p_lo.sub_ref(&ov_lo));
                let vb = self.bit_get_range64(b, &vb_off, plen);
                if va != vb {
                    return Some(false);
                }
            }
            let ok = if &ov_lo >= il {
                true
            } else {
                self.verify_overlap(init, b, off, budget)?
            };
            if ok {
                if let Some(k) = cache_key {
                    self.transport_cache.insert(k);
                }
            }
            return Some(ok);
        }
        if b.is_tail_buf() {
            let bc = b.as_cell().unwrap();
            let init = bc.left.as_ref().unwrap();
            let il = init.length_ref();
            if &b_end > il {
                let bp_lo = if &b_start >= il { b_start.clone() } else { il.clone() };
                let plen = b_end.sub_ref(&bp_lo).as_u64() as u8;
                let va_off = ov_lo.add_ref(&bp_lo.sub_ref(&b_start));
                let va = self.bit_get_range64(a, &va_off, plen);
                let vb = (bc.val << (bp_lo.sub_ref(il).as_u64() as u32)) & mask_high_bits(plen);
                if va != vb {
                    return Some(false);
                }
            }
            let ok = if &b_start >= il {
                true
            } else {
                self.verify_overlap(a, init, off, budget)?
            };
            if ok {
                if let Some(k) = cache_key {
                    self.transport_cache.insert(k);
                }
            }
            return Some(ok);
        }

        // 6. Aligned O(1) Head-Sharing / Tail-Sharing Skip for internal vs internal!
        if off.is_zero() && a.is_internal() && b.is_internal() {
            let ac = a.as_cell().unwrap();
            let bc = b.as_cell().unwrap();
            let al = ac.left.as_ref().unwrap();
            let ar = ac.right.as_ref().unwrap();
            let bl = bc.left.as_ref().unwrap();
            let br = bc.right.as_ref().unwrap();
            if al.ptr_eq(bl) {
                let ok = self.verify_overlap(ar, br, BitOff::ZERO, budget)?;
                if ok {
                    if let Some(k) = cache_key {
                        self.transport_cache.insert(k);
                    }
                }
                return Some(ok);
            }
            if la == lb && ar.ptr_eq(br) {
                let ok = self.verify_overlap(al, bl, BitOff::ZERO, budget)?;
                if ok {
                    if let Some(k) = cache_key {
                        self.transport_cache.insert(k);
                    }
                }
                return Some(ok);
            }
        }

        // 7. Algebraic Conjugate Power Rule & Fine-Wilf for `Rep` vs `Rep`!
        if a.kind() == BitKind::Rep && b.kind() == BitKind::Rep {
            let ac = a.as_cell().unwrap();
            let bc = b.as_cell().unwrap();
            let ba = ac.base.as_ref().unwrap();
            let bb = bc.base.as_ref().unwrap();
            let pa = ba.length_ref();
            let pb = bb.length_ref();
            if pa == pb && &ov_len >= pa {
                let shift = off.euclid_rem(pa);
                if shift.is_zero() && ba.ptr_eq(bb) {
                    self.stats.transport_conj_hits += 1;
                    if let Some(k) = cache_key {
                        self.transport_cache.insert(k);
                    }
                    return Some(true);
                }
                let ok1 = self.verify_overlap(ba, bb, BitOff::from_len(&shift), budget)?;
                let ok2 = if ok1 {
                    self.verify_overlap(ba, bb, BitOff::from_len(&shift).sub_len(pa), budget)?
                } else {
                    false
                };
                if ok2 {
                    self.stats.transport_conj_hits += 1;
                    if let Some(k) = cache_key {
                        self.transport_cache.insert(k);
                    }
                }
                return Some(ok2);
            }
            let fw = if pa == pb {
                pa.clone()
            } else {
                pa.add_ref(pb).sub_ref(&BitLen::gcd(pa, pb))
            };
            let check = if ov_len <= fw { ov_len.clone() } else { fw.clone() };
            let ok = self.transport_rep_window_eq(a, &ov_lo, b, &b_start, &check, pa, pb);
            if ok {
                if ov_len > fw {
                    self.stats.transport_conj_hits += 1;
                }
                if let Some(k) = cache_key {
                    self.transport_cache.insert(k);
                }
            }
            return Some(ok);
        }

        // 8a. Single-Child Non-Branching Descent BEFORE any 2-way split (ZERO empty-overlap calls!)
        if a.is_internal() {
            let ac = a.as_cell().unwrap();
            let al = ac.left.as_ref().unwrap();
            let ar = ac.right.as_ref().unwrap();
            let ll = al.length_ref();
            if &ov_hi <= ll {
                let ok = self.verify_overlap(al, b, off, budget)?;
                if ok {
                    if let Some(k) = cache_key {
                        self.transport_cache.insert(k);
                    }
                }
                return Some(ok);
            }
            if &ov_lo >= ll {
                let ok = self.verify_overlap(ar, b, off.sub_len(ll), budget)?;
                if ok {
                    if let Some(k) = cache_key {
                        self.transport_cache.insert(k);
                    }
                }
                return Some(ok);
            }
        }
        if b.is_internal() {
            let bc = b.as_cell().unwrap();
            let bl = bc.left.as_ref().unwrap();
            let br = bc.right.as_ref().unwrap();
            let ll = bl.length_ref();
            if &b_end <= ll {
                let ok = self.verify_overlap(a, bl, off, budget)?;
                if ok {
                    if let Some(k) = cache_key {
                        self.transport_cache.insert(k);
                    }
                }
                return Some(ok);
            }
            if &b_start >= ll {
                let ok = self.verify_overlap(a, br, off.add_len(ll), budget)?;
                if ok {
                    if let Some(k) = cache_key {
                        self.transport_cache.insert(k);
                    }
                }
                return Some(ok);
            }
        }
        // Period-Modulo `RepMod` canonicalization + 1-copy / 2-copy reduction (Track 26E theorem!):
        // Eliminates exponential splits when non-unary `Rep(P, c)` meets shifted `Cat` trees (`FC{r}_4step`).
        if a.kind() == BitKind::Rep {
            let ba = a.as_cell().unwrap().base.as_ref().unwrap();
            let pa = ba.length_ref();
            let (c0, in_a) = ov_lo.div_rem(pa);
            if &in_a.add_ref(&ov_len) <= pa {
                let ok = self.verify_overlap(ba, b, off.sub_len(&pa.mul_ref(&c0)), budget)?;
                if ok {
                    if let Some(k) = cache_key {
                        self.transport_cache.insert(k);
                    }
                }
                return Some(ok);
            }
            if &ov_len <= pa {
                // Theorem: `in_a + ov_len > pa && ov_len <= pa` implies `b_start == 0` and `b_end == lb == ov_len`.
                // Split `b` cleanly across two adjacent copies of `P` using ONLY `in_a = off % pa`!
                let off1 = BitOff::from_len(&in_a);
                let ok1 = self.verify_overlap(ba, b, off1.clone(), budget)?;
                let ok = if ok1 {
                    self.verify_overlap(ba, b, off1.sub_len(pa), budget)?
                } else {
                    false
                };
                if ok {
                    if let Some(k) = cache_key {
                        self.transport_cache.insert(k);
                    }
                }
                return Some(ok);
            }
            if !c0.is_zero() && &b_end == lb {
                // `ov_lo >= pa` (`b_start == 0`) and `a` covers all of `b`: canonicalize `off -> +in_a`!
                let ok = self.verify_overlap(a, b, BitOff::from_len(&in_a), budget)?;
                if ok {
                    if let Some(k) = cache_key {
                        self.transport_cache.insert(k);
                    }
                }
                return Some(ok);
            }
        }
        if b.kind() == BitKind::Rep {
            let bb = b.as_cell().unwrap().base.as_ref().unwrap();
            let pb = bb.length_ref();
            let (c0, in_b) = b_start.div_rem(pb);
            if &in_b.add_ref(&ov_len) <= pb {
                let ok = self.verify_overlap(a, bb, off.add_len(&pb.mul_ref(&c0)), budget)?;
                if ok {
                    if let Some(k) = cache_key {
                        self.transport_cache.insert(k);
                    }
                }
                return Some(ok);
            }
            if &ov_len <= pb {
                // Theorem: `in_b + ov_len > pb && ov_len <= pb` implies `ov_hi == la`.
                // Split `a` cleanly across two adjacent copies of `P` using ONLY `ov_lo - in_b`!
                let off1 = BitOff::from_diff(&ov_lo, &in_b);
                let ok1 = self.verify_overlap(a, bb, off1.clone(), budget)?;
                let ok = if ok1 {
                    self.verify_overlap(a, bb, off1.add_len(pb), budget)?
                } else {
                    false
                };
                if ok {
                    if let Some(k) = cache_key {
                        self.transport_cache.insert(k);
                    }
                }
                return Some(ok);
            }
            if !c0.is_zero() && &ov_hi == la {
                // `b_start >= pb` (`ov_lo == 0`) and `b` covers all of `a`: canonicalize `off -> -in_b`!
                let ok = self.verify_overlap(a, b, BitOff::from_neg_len(&in_b), budget)?;
                if ok {
                    if let Some(k) = cache_key {
                        self.transport_cache.insert(k);
                    }
                }
                return Some(ok);
            }
        }

        // 8b. 2-way Split (larger length first; BOTH children are guaranteed non-empty overlap!)
        let expand_a = a.is_internal() && (!b.is_internal() || la >= lb);
        let ok = if expand_a {
            let ac = a.as_cell().unwrap();
            let al = ac.left.as_ref().unwrap();
            let ar = ac.right.as_ref().unwrap();
            let ok_l = self.verify_overlap(al, b, off.clone(), budget)?;
            if ok_l {
                self.verify_overlap(ar, b, off.sub_len(al.length_ref()), budget)?
            } else {
                false
            }
        } else if b.is_internal() {
            let bc = b.as_cell().unwrap();
            let bl = bc.left.as_ref().unwrap();
            let br = bc.right.as_ref().unwrap();
            let ok_l = self.verify_overlap(a, bl, off.clone(), budget)?;
            if ok_l {
                self.verify_overlap(a, br, off.add_len(bl.length_ref()), budget)?
            } else {
                false
            }
        } else {
            false
        };

        if ok {
            if let Some(k) = cache_key {
                self.transport_cache.insert(k);
            }
        }
        Some(ok)
    }

    fn transport_rep_window_eq(
        &mut self,
        a: &BitRef,
        oa: &BitLen,
        b: &BitRef,
        ob: &BitLen,
        check: &BitLen,
        pa: &BitLen,
        pb: &BitLen,
    ) -> bool {
        if pb >= pa {
            let bb = b.as_cell().unwrap().base.as_ref().unwrap();
            let mut pos = BitLen::ZERO;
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
            let ab = a.as_cell().unwrap().base.as_ref().unwrap();
            let mut pos = BitLen::ZERO;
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

    /// Exact zero-slicing range equality on `a[oa .. oa + lim]` vs `b[ob .. ob + lim]`.
    /// Dispatches directly to `verify_overlap` whenever the window matches maximal overlap
    /// (100% of `bit_eq_sync`, `bit_is_prefix_sync`, and `ztrie_lookup`!).
    pub fn transport_range_sync(
        &mut self,
        a: &BitRef,
        oa: &BitLen,
        b: &BitRef,
        ob: &BitLen,
        lim: &BitLen,
    ) -> bool {
        self.stats.l1_steps += 1;
        self.stats.transport_steps += 1;
        if lim.is_zero() {
            return true;
        }
        if oa == ob && a.ptr_eq(b) {
            return true;
        }
        let la = a.length_ref();
        let lb = b.length_ref();

        // Fast path: check if `[oa, oa + lim)` vs `[ob, ob + lim)` IS the maximal overlap!
        let off = BitOff::from_diff(oa, ob);
        if let Some((ov_lo, ov_len, _)) = off.overlap_bounds(la, lb) {
            if &ov_lo == oa && &ov_len == lim {
                // Zero-alloc prefix/sub-range 128-bit KR hash pre-filter when `lim > 64`
                // (sound rejection of mismatches; matches ALWAYS run deterministic `verify_overlap`!)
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

        // General sub-window deterministic verification (for strict sub-ranges smaller than maximal overlap)
        self.transport_window_sync(a, oa, b, ob, lim)
    }

    fn transport_window_sync(
        &mut self,
        a: &BitRef,
        oa: &BitLen,
        b: &BitRef,
        ob: &BitLen,
        lim: &BitLen,
    ) -> bool {
        self.stats.l1_steps += 1;
        self.stats.transport_steps += 1;
        if lim.is_zero() || (oa == ob && a.ptr_eq(b)) {
            return true;
        }
        if a.is_all_zeros() && b.is_all_zeros() {
            return true;
        }
        if a.is_all_ones() && b.is_all_ones() {
            return true;
        }
        if a.is_all_zeros() {
            return &self.bit_lead_zeros_at(b, ob, lim) == lim;
        }
        if b.is_all_zeros() {
            return &self.bit_lead_zeros_at(a, oa, lim) == lim;
        }
        if a.is_all_ones() {
            return &self.bit_lead_ones_at(b, ob, lim) == lim;
        }
        if b.is_all_ones() {
            return &self.bit_lead_ones_at(a, oa, lim) == lim;
        }
        if lim.fits_u64() && lim.as_u64() <= 64 {
            let l8 = lim.as_u64() as u8;
            self.stats.transport_leaf_checks += 1;
            return self.bit_get_range64(a, oa, l8) == self.bit_get_range64(b, ob, l8);
        }
        // Unwrap HeadBuf / TailBuf
        if a.is_head_buf() {
            let ac = a.as_cell().unwrap();
            let tail = ac.right.as_ref().unwrap();
            let hl = BitLen::from_u64(ac.buf_len as u64);
            if oa >= &hl {
                return self.transport_window_sync(tail, &oa.sub_ref(&hl), b, ob, lim);
            }
            let a_end = oa.add_ref(lim);
            if a_end <= hl {
                let l8 = lim.as_u64() as u8;
                let va = (ac.val << (oa.as_u64() as u32)) & mask_high_bits(l8);
                return va == self.bit_get_range64(b, ob, l8);
            }
            let left_n = hl.sub_ref(oa).as_u64() as u8;
            let va = (ac.val << (oa.as_u64() as u32)) & mask_high_bits(left_n);
            if va != self.bit_get_range64(b, ob, left_n) {
                return false;
            }
            let ln_u = BitLen::from_u64(left_n as u64);
            return self.transport_window_sync(
                tail,
                &BitLen::ZERO,
                b,
                &ob.add_ref(&ln_u),
                &lim.sub_ref(&ln_u),
            );
        }
        if b.is_head_buf() {
            return self.transport_window_sync(b, ob, a, oa, lim);
        }
        if a.is_tail_buf() {
            let ac = a.as_cell().unwrap();
            let init = ac.left.as_ref().unwrap();
            let il = init.length_ref();
            let a_end = oa.add_ref(lim);
            if &a_end <= il {
                return self.transport_window_sync(init, oa, b, ob, lim);
            }
            if oa >= il {
                let l8 = lim.as_u64() as u8;
                let va = (ac.val << (oa.sub_ref(il).as_u64() as u32)) & mask_high_bits(l8);
                return va == self.bit_get_range64(b, ob, l8);
            }
            let left_len = il.sub_ref(oa);
            let right_n = a_end.sub_ref(il).as_u64() as u8;
            let va = ac.val & mask_high_bits(right_n);
            if va != self.bit_get_range64(b, &ob.add_ref(&left_len), right_n) {
                return false;
            }
            return self.transport_window_sync(init, oa, b, ob, &left_len);
        }
        if b.is_tail_buf() {
            return self.transport_window_sync(b, ob, a, oa, lim);
        }
        // Single-child non-branching descent
        if a.is_internal() {
            let ac = a.as_cell().unwrap();
            let al = ac.left.as_ref().unwrap();
            let ar = ac.right.as_ref().unwrap();
            let ll = al.length_ref();
            if oa >= ll {
                return self.transport_window_sync(ar, &oa.sub_ref(ll), b, ob, lim);
            }
            if &oa.add_ref(lim) <= ll {
                return self.transport_window_sync(al, oa, b, ob, lim);
            }
        }
        if b.is_internal() {
            let bc = b.as_cell().unwrap();
            let bl = bc.left.as_ref().unwrap();
            let br = bc.right.as_ref().unwrap();
            let ll = bl.length_ref();
            if ob >= ll {
                return self.transport_window_sync(a, oa, br, &ob.sub_ref(ll), lim);
            }
            if &ob.add_ref(lim) <= ll {
                return self.transport_window_sync(a, oa, bl, ob, lim);
            }
        }
        if a.kind() == BitKind::Rep {
            let ba = a.as_cell().unwrap().base.as_ref().unwrap();
            let pa = ba.length_ref();
            let (_, in_a) = oa.div_rem(pa);
            if &in_a.add_ref(lim) <= pa {
                return self.transport_window_sync(ba, &in_a, b, ob, lim);
            }
        }
        if b.kind() == BitKind::Rep {
            let bb = b.as_cell().unwrap().base.as_ref().unwrap();
            let pb = bb.length_ref();
            let (_, in_b) = ob.div_rem(pb);
            if &in_b.add_ref(lim) <= pb {
                return self.transport_window_sync(a, oa, bb, &in_b, lim);
            }
        }
        if a.kind() == BitKind::Rep && b.kind() == BitKind::Rep {
            let ba = a.as_cell().unwrap().base.as_ref().unwrap();
            let bb = b.as_cell().unwrap().base.as_ref().unwrap();
            let pa = ba.length_ref();
            let pb = bb.length_ref();
            if pa == pb && oa.div_rem(pa).1 == ob.div_rem(pa).1 && ba.ptr_eq(bb) {
                return true;
            }
            let fw = if pa == pb {
                pa.clone()
            } else {
                pa.add_ref(pb).sub_ref(&BitLen::gcd(pa, pb))
            };
            let check = if lim <= &fw { lim.clone() } else { fw.clone() };
            let ok = self.transport_rep_window_eq(a, oa, b, ob, &check, pa, pb);
            if ok && lim > &fw {
                self.stats.transport_conj_hits += 1;
            }
            return ok;
        }
        let expand_a = a.is_internal() && (!b.is_internal() || a.length_ref() >= b.length_ref());
        if expand_a {
            let ac = a.as_cell().unwrap();
            let al = ac.left.as_ref().unwrap();
            let ar = ac.right.as_ref().unwrap();
            let left_lim = al.length_ref().sub_ref(oa);
            self.transport_window_sync(al, oa, b, ob, &left_lim)
                && self.transport_window_sync(
                    ar,
                    &BitLen::ZERO,
                    b,
                    &ob.add_ref(&left_lim),
                    &lim.sub_ref(&left_lim),
                )
        } else if b.is_internal() {
            let bc = b.as_cell().unwrap();
            let bl = bc.left.as_ref().unwrap();
            let br = bc.right.as_ref().unwrap();
            let left_lim = bl.length_ref().sub_ref(ob);
            self.transport_window_sync(a, oa, bl, ob, &left_lim)
                && self.transport_window_sync(
                    a,
                    &oa.add_ref(&left_lim),
                    br,
                    &BitLen::ZERO,
                    &lim.sub_ref(&left_lim),
                )
        } else {
            false
        }
    }

    // =========================================================================
    // Single-Pass Zero-Slicing `TransportLCP`
    // =========================================================================

    pub fn transport_lcp_sync(
        &mut self,
        a: &BitRef,
        oa: &BitLen,
        b: &BitRef,
        ob: &BitLen,
        lim: &BitLen,
    ) -> BitLen {
        self.stats.l1_steps += 1;
        self.stats.transport_steps += 1;
        self.stats.transport_lcp_steps += 1;
        if lim.is_zero() {
            return BitLen::ZERO;
        }
        if a.ptr_eq(b) && oa == ob {
            return lim.clone();
        }
        if a.is_all_zeros() {
            return self.bit_lead_zeros_at(b, ob, lim);
        }
        if b.is_all_zeros() {
            return self.bit_lead_zeros_at(a, oa, lim);
        }
        if a.is_all_ones() {
            return self.bit_lead_ones_at(b, ob, lim);
        }
        if b.is_all_ones() {
            return self.bit_lead_ones_at(a, oa, lim);
        }
        if oa.is_zero() && ob.is_zero() {
            if a.head64() != b.head64() {
                let diff = BitLen::from_u64((a.head64() ^ b.head64()).leading_zeros() as u64);
                return if &diff <= lim { diff } else { lim.clone() };
            }
            if a.lead_zeros_ref() != b.lead_zeros_ref() {
                let m = if a.lead_zeros_ref() <= b.lead_zeros_ref() {
                    a.lead_zeros_ref()
                } else {
                    b.lead_zeros_ref()
                };
                return if m <= lim { m.clone() } else { lim.clone() };
            }
            if a.lead_ones_ref() != b.lead_ones_ref() {
                let m = if a.lead_ones_ref() <= b.lead_ones_ref() {
                    a.lead_ones_ref()
                } else {
                    b.lead_ones_ref()
                };
                return if m <= lim { m.clone() } else { lim.clone() };
            }
        }
        if lim.fits_u64() && lim.as_u64() <= 64 {
            let l8 = lim.as_u64() as u8;
            self.stats.transport_leaf_checks += 1;
            let va = self.bit_get_range64(a, oa, l8);
            let vb = self.bit_get_range64(b, ob, l8);
            let diff = va ^ vb;
            return if diff == 0 {
                lim.clone()
            } else {
                BitLen::from_u64((diff.leading_zeros() as u64).min(l8 as u64))
            };
        }

        // Check maximal overlap cache
        let off = BitOff::from_diff(oa, ob);
        let ua = a.uid();
        let ub = b.uid();
        let cache_key = if ua >= 3 && ub >= 3 {
            let k = ShardedTransportCache::canonical_key(ua, ub, &off);
            if self.transport_cache.contains(&k) {
                self.stats.transport_cache_hits += 1;
                return lim.clone();
            }
            Some(k)
        } else {
            None
        };

        // Unwrap HeadBuf / TailBuf
        if a.is_head_buf() {
            let ac = a.as_cell().unwrap();
            let tail = ac.right.as_ref().unwrap();
            let hl = BitLen::from_u64(ac.buf_len as u64);
            if oa >= &hl {
                return self.transport_lcp_sync(tail, &oa.sub_ref(&hl), b, ob, lim);
            }
            let avail = hl.sub_ref(oa);
            let take = if lim <= &avail {
                lim.as_u64() as u8
            } else {
                avail.as_u64() as u8
            };
            let va = (ac.val << (oa.as_u64() as u32)) & mask_high_bits(take);
            let vb = self.bit_get_range64(b, ob, take);
            let diff = va ^ vb;
            if diff != 0 {
                return BitLen::from_u64((diff.leading_zeros() as u64).min(take as u64));
            }
            if lim <= &avail {
                return lim.clone();
            }
            let take_l = BitLen::from_u64(take as u64);
            let l2 = self.transport_lcp_sync(
                tail,
                &BitLen::ZERO,
                b,
                &ob.add_ref(&take_l),
                &lim.sub_ref(&take_l),
            );
            return take_l.add_ref(&l2);
        }
        if b.is_head_buf() {
            return self.transport_lcp_sync(b, ob, a, oa, lim);
        }
        if a.is_tail_buf() {
            let ac = a.as_cell().unwrap();
            let init = ac.left.as_ref().unwrap();
            let il = init.length_ref();
            let a_end = oa.add_ref(lim);
            if &a_end <= il {
                return self.transport_lcp_sync(init, oa, b, ob, lim);
            }
            if oa >= il {
                let l8 = lim.as_u64() as u8;
                let va = (ac.val << (oa.sub_ref(il).as_u64() as u32)) & mask_high_bits(l8);
                let vb = self.bit_get_range64(b, ob, l8);
                let diff = va ^ vb;
                return if diff == 0 {
                    lim.clone()
                } else {
                    BitLen::from_u64((diff.leading_zeros() as u64).min(l8 as u64))
                };
            }
            let left_lim = il.sub_ref(oa);
            let l1 = self.transport_lcp_sync(init, oa, b, ob, &left_lim);
            if l1 < left_lim {
                return l1;
            }
            let right_n = a_end.sub_ref(il).as_u64() as u8;
            let va = ac.val & mask_high_bits(right_n);
            let vb = self.bit_get_range64(b, &ob.add_ref(&left_lim), right_n);
            let diff = va ^ vb;
            let l2 = if diff == 0 {
                right_n as u64
            } else {
                (diff.leading_zeros() as u64).min(right_n as u64)
            };
            return left_lim.add_ref(&BitLen::from_u64(l2));
        }
        if b.is_tail_buf() {
            return self.transport_lcp_sync(b, ob, a, oa, lim);
        }

        // Single-child non-branching descent
        if a.is_internal() {
            let ac = a.as_cell().unwrap();
            let al = ac.left.as_ref().unwrap();
            let ar = ac.right.as_ref().unwrap();
            let ll = al.length_ref();
            if oa >= ll {
                return self.transport_lcp_sync(ar, &oa.sub_ref(ll), b, ob, lim);
            }
            if &oa.add_ref(lim) <= ll {
                return self.transport_lcp_sync(al, oa, b, ob, lim);
            }
        }
        if b.is_internal() {
            let bc = b.as_cell().unwrap();
            let bl = bc.left.as_ref().unwrap();
            let br = bc.right.as_ref().unwrap();
            let ll = bl.length_ref();
            if ob >= ll {
                return self.transport_lcp_sync(a, oa, br, &ob.sub_ref(ll), lim);
            }
            if &ob.add_ref(lim) <= ll {
                return self.transport_lcp_sync(a, oa, bl, ob, lim);
            }
        }
        if a.kind() == BitKind::Rep {
            let ab = a.as_cell().unwrap().base.as_ref().unwrap();
            let pa = ab.length_ref();
            let (_, in_a) = oa.div_rem(pa);
            if &in_a.add_ref(lim) <= pa {
                return self.transport_lcp_sync(ab, &in_a, b, ob, lim);
            }
        }
        if b.kind() == BitKind::Rep {
            let bb = b.as_cell().unwrap().base.as_ref().unwrap();
            let pb = bb.length_ref();
            let (_, in_b) = ob.div_rem(pb);
            if &in_b.add_ref(lim) <= pb {
                return self.transport_lcp_sync(a, oa, bb, &in_b, lim);
            }
        }

        if a.kind() == BitKind::Rep && b.kind() == BitKind::Rep {
            let ab = a.as_cell().unwrap().base.as_ref().unwrap();
            let bb = b.as_cell().unwrap().base.as_ref().unwrap();
            let pa = ab.length_ref();
            let pb = bb.length_ref();
            let res = if pa == pb && oa.div_rem(pa).1 == ob.div_rem(pa).1 && ab.ptr_eq(bb) {
                lim.clone()
            } else {
                let fw = if pa == pb {
                    pa.clone()
                } else {
                    pa.add_ref(pb).sub_ref(&BitLen::gcd(pa, pb))
                };
                let check = if lim <= &fw { lim.clone() } else { fw.clone() };
                let mut matched = BitLen::ZERO;
                if pb >= pa {
                    while matched < check {
                        let (_, in_b) = ob.add_ref(&matched).div_rem(pb);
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
                        let (_, in_a) = oa.add_ref(&matched).div_rem(pa);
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
                lim.clone()
            };
            if &res == lim {
                if let Some(k) = cache_key {
                    if let Some((ov_lo, ov_len, _)) = off.overlap_bounds(a.length_ref(), b.length_ref()) {
                        if &ov_lo == oa && &ov_len == lim {
                            self.transport_cache.insert(k);
                        }
                    }
                }
            }
            return res;
        }

        let expand_a = a.is_internal() && (!b.is_internal() || a.length_ref() >= b.length_ref());
        let res = if expand_a {
            let ac = a.as_cell().unwrap();
            let al = ac.left.as_ref().unwrap();
            let ar = ac.right.as_ref().unwrap();
            let left_lim = al.length_ref().sub_ref(oa);
            let l1 = self.transport_lcp_sync(al, oa, b, ob, &left_lim);
            if l1 < left_lim {
                return l1;
            }
            let l2 = self.transport_lcp_sync(
                ar,
                &BitLen::ZERO,
                b,
                &ob.add_ref(&left_lim),
                &lim.sub_ref(&left_lim),
            );
            left_lim.add_ref(&l2)
        } else {
            let bc = b.as_cell().unwrap();
            let bl = bc.left.as_ref().unwrap();
            let br = bc.right.as_ref().unwrap();
            let left_lim = bl.length_ref().sub_ref(ob);
            let l1 = self.transport_lcp_sync(a, oa, bl, ob, &left_lim);
            if l1 < left_lim {
                return l1;
            }
            let l2 = self.transport_lcp_sync(
                a,
                &oa.add_ref(&left_lim),
                br,
                &BitLen::ZERO,
                &lim.sub_ref(&left_lim),
            );
            left_lim.add_ref(&l2)
        };

        if &res == lim {
            if let Some(k) = cache_key {
                if let Some((ov_lo, ov_len, _)) = off.overlap_bounds(a.length_ref(), b.length_ref()) {
                    if &ov_lo == oa && &ov_len == lim {
                        self.transport_cache.insert(k);
                    }
                }
            }
        }
        res
    }

    #[inline]
    pub fn bit_eq_sync(&mut self, a: &BitRef, b: &BitRef) -> bool {
        if a.ptr_eq(b) {
            return true;
        }
        if a.length_ref() != b.length_ref() {
            return false;
        }
        let ln = a.length();
        self.transport_range_sync(a, &BitLen::ZERO, b, &BitLen::ZERO, &ln)
    }

    #[inline]
    pub fn bit_is_prefix_sync(&mut self, pref: &BitRef, full: &BitRef) -> bool {
        if pref.is_empty() {
            return true;
        }
        if pref.length_ref() > full.length_ref() {
            return false;
        }
        let pl = pref.length();
        self.transport_range_sync(pref, &BitLen::ZERO, full, &BitLen::ZERO, &pl)
    }

    /// Count max `m <= max_count` s.t. `unit^m` is a prefix of `s` via zero-alloc self-shifted LCP!
    pub fn bit_count_prefix_repeats_sync(
        &mut self,
        s: &BitRef,
        unit: &BitRef,
        max_count: &BitLen,
    ) -> BitLen {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        if max_count.is_zero() || unit.is_empty() || s.length_ref() < unit.length_ref() {
            return BitLen::ZERO;
        }
        let ul = unit.length_ref();
        if unit.is_all_zeros() {
            let (q, _) = s.lead_zeros_ref().div_rem(ul);
            return if max_count <= &q {
                max_count.clone()
            } else {
                q
            };
        }
        if unit.is_all_ones() {
            let (q, _) = s.lead_ones_ref().div_rem(ul);
            return if max_count <= &q {
                max_count.clone()
            } else {
                q
            };
        }
        if !self.transport_range_sync(unit, &BitLen::ZERO, s, &BitLen::ZERO, ul) {
            return BitLen::ZERO;
        }
        let (max_fit, _) = s.length_ref().div_rem(ul);
        let limit = if max_count <= &max_fit {
            max_count.clone()
        } else {
            max_fit
        };
        if limit.is_one() {
            return BitLen::ONE;
        }
        let span = limit.sub_ref(&BitLen::ONE).mul_ref(ul);
        let lcp = self.transport_lcp_sync(s, &BitLen::ZERO, s, ul, &span);
        BitLen::ONE.add_ref(&lcp.div_rem(ul).0)
    }

    /// Adversarial test helper: construct an un-interned `BitCell` clone with maliciously forged `(h1, h2)`
    /// strictly for proving `0` false positives under arbitrary 128-bit KR hash collisions!
    pub fn forge_hash_collision_clone(
        &mut self,
        src: &BitRef,
        forged_h1: u64,
        forged_h2: u64,
    ) -> BitRef {
        match src {
            BitRef::Cell(c) => self.alloc_bit_safe(
                None,
                c.kind,
                c.length.clone(),
                c.height,
                c.lead_zeros.clone(),
                c.lead_ones.clone(),
                c.trail_zeros.clone(),
                c.trail_ones.clone(),
                forged_h1,
                forged_h2,
                c.p1,
                c.p2,
                c.head64,
                c.val,
                c.buf_len,
                c.base.clone(),
                c.count.clone(),
                c.left.clone(),
                c.right.clone(),
            ),
            BitRef::Zero => self.alloc_bit_safe(
                None,
                BitKind::Lit,
                BitLen::ONE,
                1,
                BitLen::ONE,
                BitLen::ZERO,
                BitLen::ONE,
                BitLen::ZERO,
                forged_h1,
                forged_h2,
                SMALL_POW_B1[1],
                SMALL_POW_B2[1],
                0,
                0,
                1,
                None,
                BitLen::ZERO,
                None,
                None,
            ),
            BitRef::One => self.alloc_bit_safe(
                None,
                BitKind::Lit,
                BitLen::ONE,
                1,
                BitLen::ZERO,
                BitLen::ONE,
                BitLen::ZERO,
                BitLen::ONE,
                forged_h1,
                forged_h2,
                SMALL_POW_B1[1],
                SMALL_POW_B2[1],
                1u64 << 63,
                1u64 << 63,
                1,
                None,
                BitLen::ZERO,
                None,
                None,
            ),
            BitRef::Empty => BitRef::Empty,
        }
    }
}
