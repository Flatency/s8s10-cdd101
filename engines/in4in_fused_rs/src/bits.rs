//! Layer-1 Symbolic Bit-Stream `MemoCell` (`BitCell`), Zero-Slicing Cursor Queries,
//! Right-Buffer `Transport(L, X, Y, R)`, Fine-Wilf Periodic Jump, and `TransportLCP`.
//!
//! Candidate 101 (`s8s10-cdd101`) — 100% safe Rust, zero external crates,
//! exact `U256`/`I256` bit lengths/offsets, atomic `ERA` reclamation (`allocated == reclaimed`).

use std::collections::VecDeque;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock, RwLock, Weak};

use crate::num256::{
    add_mod_p1, add_mod_p2, fx_hash_u64, geom_sum_mod_p1_u256, geom_sum_mod_p2_u256, mul_mod_p1,
    mul_mod_p2, pow_mod_p1_u256, pow_mod_p2_u256, FxHashMap, FxHashSet, B1, B2, I256, POW_B1_SMALL,
    POW_B2_SMALL, U256,
};

pub const LIT_MAX: u64 = 60;
pub const DIR_SHARDS: usize = 64;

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
    Rep = 2,
    Cat = 3,
}

#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub enum BitInternKey {
    Lit(u64, u8),
    Rep(u64, U256),
    Cat(u64, u64),
}

impl BitInternKey {
    #[inline]
    pub fn shard_idx(&self) -> usize {
        let h = match *self {
            BitInternKey::Lit(v, l) => fx_hash_u64(v ^ ((l as u64) << 56)),
            BitInternKey::Rep(uid, cnt) => {
                fx_hash_u64(uid ^ (cnt.lo as u64) ^ ((cnt.lo >> 64) as u64))
            }
            BitInternKey::Cat(a, b) => fx_hash_u64(a.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ b),
        };
        (h as usize) & (DIR_SHARDS - 1)
    }
}

/// Immutable Layer-1 symbolic bit-stream `MemoCell` actor with monotonic write-once `eq_overlaps`.
pub struct BitCell {
    pub uid: u64,
    pub kind: BitKind,
    pub length: U256,
    pub depth: u32,
    pub lead_zeros: U256,
    pub lead_ones: U256,
    pub trail_zeros: U256,
    pub trail_ones: U256,
    pub h1: u64,
    pub h2: u64,
    pub p1: u64,
    pub p2: u64,
    pub val: u64,
    pub count: U256,
    pub base: Option<BitRef>,
    pub left: Option<BitRef>,
    pub right: Option<BitRef>,
    pub intern_key: Option<BitInternKey>,
    /// Monotonic write-once verified overlap cache `(other_uid, canonical_off)`.
    /// Holds NO strong references -> ZERO RC cycles!
    pub eq_overlaps: OnceLock<RwLock<FxHashSet<(u64, I256)>>>,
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
    pub fn length(&self) -> U256 {
        match self {
            BitRef::Empty => U256::ZERO,
            BitRef::Zero | BitRef::One => U256::ONE,
            BitRef::Cell(c) => c.length,
        }
    }

    #[inline(always)]
    pub fn depth(&self) -> u32 {
        match self {
            BitRef::Empty => 0,
            BitRef::Zero | BitRef::One => 1,
            BitRef::Cell(c) => c.depth,
        }
    }

    #[inline(always)]
    pub fn lead_zeros(&self) -> U256 {
        match self {
            BitRef::Empty | BitRef::One => U256::ZERO,
            BitRef::Zero => U256::ONE,
            BitRef::Cell(c) => c.lead_zeros,
        }
    }

    #[inline(always)]
    pub fn lead_ones(&self) -> U256 {
        match self {
            BitRef::Empty | BitRef::Zero => U256::ZERO,
            BitRef::One => U256::ONE,
            BitRef::Cell(c) => c.lead_ones,
        }
    }

    #[inline(always)]
    pub fn trail_zeros(&self) -> U256 {
        match self {
            BitRef::Empty | BitRef::One => U256::ZERO,
            BitRef::Zero => U256::ONE,
            BitRef::Cell(c) => c.trail_zeros,
        }
    }

    #[inline(always)]
    pub fn trail_ones(&self) -> U256 {
        match self {
            BitRef::Empty | BitRef::Zero => U256::ZERO,
            BitRef::One => U256::ONE,
            BitRef::Cell(c) => c.trail_ones,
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
            BitRef::Zero | BitRef::One => POW_B1_SMALL[1],
            BitRef::Cell(c) => c.p1,
        }
    }

    #[inline(always)]
    pub fn p2(&self) -> u64 {
        match self {
            BitRef::Empty => 1,
            BitRef::Zero | BitRef::One => POW_B2_SMALL[1],
            BitRef::Cell(c) => c.p2,
        }
    }

    #[inline(always)]
    pub fn lit_val(&self) -> u64 {
        match self {
            BitRef::Empty | BitRef::Zero => 0,
            BitRef::One => 1,
            BitRef::Cell(c) => c.val,
        }
    }

    #[inline(always)]
    pub fn is_all_zeros(&self) -> bool {
        self.lead_zeros() == self.length()
    }

    #[inline(always)]
    pub fn is_all_ones(&self) -> bool {
        self.trail_ones() == self.length()
    }

    #[inline(always)]
    pub fn as_cell(&self) -> Option<&Arc<BitCell>> {
        match self {
            BitRef::Cell(c) => Some(c),
            _ => None,
        }
    }

    #[inline]
    pub fn has_overlap(&self, other_uid: u64, coff: I256) -> bool {
        match self {
            BitRef::Cell(c) => {
                if let Some(lock) = c.eq_overlaps.get() {
                    lock.read().unwrap().contains(&(other_uid, coff))
                } else {
                    false
                }
            }
            _ => false,
        }
    }

    #[inline]
    pub fn insert_overlap(&self, other_uid: u64, coff: I256) {
        if let BitRef::Cell(c) = self {
            let lock = c
                .eq_overlaps
                .get_or_init(|| RwLock::new(FxHashSet::default()));
            let mut w = lock.write().unwrap();
            w.insert((other_uid, coff));
        }
    }
}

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
    pub fn get(&self, key: BitInternKey) -> Option<BitRef> {
        let guard = self.shards[key.shard_idx()].lock().unwrap();
        if let Some(w) = guard.get(&key) {
            if let Some(arc) = w.upgrade() {
                return Some(BitRef::Cell(arc));
            }
        }
        None
    }

    #[inline]
    pub fn remove_if_dead(&self, key: BitInternKey) {
        let mut guard = self.shards[key.shard_idx()].lock().unwrap();
        if let Some(w) = guard.get(&key) {
            if w.strong_count() == 0 {
                guard.remove(&key);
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

/// Local per-worker Layer-1 step counters (merged into global stats without atomic contention).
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
    pub max_bit_len: U256,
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
            self.max_bit_len = other.max_bit_len;
        }
        if other.max_slot > self.max_slot {
            self.max_slot = other.max_slot;
        }
    }
}

/// Shared atomic allocation & live counters for `BitCell` + `RopeCell` `MemoCell`s.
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

/// Helper computing literal stats `(lz, lo, tz, to, h1, h2, p1, p2)` for `1 <= len <= 60`.
#[inline]
pub fn lit_stats(val: u64, len: u8) -> (u64, u64, u64, u64, u64, u64, u64, u64) {
    let l = len as u64;
    let p1 = POW_B1_SMALL[len as usize];
    let p2 = POW_B2_SMALL[len as usize];
    if len == 0 {
        return (0, 0, 0, 0, 0, 0, 1, 1);
    }
    if val == 0 {
        let h1 = geom_sum_mod_p1_u256(B1, U256::from_u64(l));
        let h2 = geom_sum_mod_p2_u256(B2, U256::from_u64(l));
        return (l, 0, l, 0, h1, h2, p1, p2);
    }
    let all_ones = (1u64 << len) - 1;
    if val == all_ones {
        let g1 = geom_sum_mod_p1_u256(B1, U256::from_u64(l));
        let g2 = geom_sum_mod_p2_u256(B2, U256::from_u64(l));
        let h1 = add_mod_p1(g1, g1);
        let h2 = add_mod_p2(g2, g2);
        return (0, l, 0, l, h1, h2, p1, p2);
    }
    let bl_val = (64 - val.leading_zeros()) as u64;
    let lz = l - bl_val;
    let inv = all_ones ^ val;
    let bl_inv = (64 - inv.leading_zeros()) as u64;
    let lo = l - bl_inv;
    let tz = val.trailing_zeros() as u64;
    let to = inv.trailing_zeros() as u64;
    let mut h1 = 0u64;
    let mut h2 = 0u64;
    for shift in (0..len).rev() {
        let d = if ((val >> shift) & 1) != 0 { 2u64 } else { 1u64 };
        h1 = add_mod_p1(mul_mod_p1(h1, B1), d);
        h2 = add_mod_p2(mul_mod_p2(h2, B2), d);
    }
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

/// Bit-level operations context borrowing shared `BitDir`, `MemoCounters`, local stats, and `ERA` sink.
pub struct BitCtx<'a, Q> {
    pub dir: &'a BitDir,
    pub counters: &'a MemoCounters,
    pub stats: &'a mut LocalL1Stats,
    pub era_push: &'a mut Q,
    pub enable_linear_move: bool,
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
    fn alloc_bit_safe(
        &mut self,
        key: BitInternKey,
        kind: BitKind,
        length: U256,
        depth: u32,
        lz: U256,
        lo: U256,
        tz: U256,
        to: U256,
        h1: u64,
        h2: u64,
        p1: u64,
        p2: u64,
        val: u64,
        base: Option<BitRef>,
        count: U256,
        left: Option<BitRef>,
        right: Option<BitRef>,
    ) -> BitRef {
        if let Some(hit) = self.dir.get(key) {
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
        let uid = self.counters.next_bit_uid.fetch_add(1, Ordering::Relaxed);
        let cell = Arc::new(BitCell {
            uid,
            kind,
            length,
            depth,
            lead_zeros: lz,
            lead_ones: lo,
            trail_zeros: tz,
            trail_ones: to,
            h1,
            h2,
            p1,
            p2,
            val,
            count,
            base,
            left,
            right,
            intern_key: Some(key),
            eq_overlaps: OnceLock::new(),
            reclaimed: false,
        });
        let shard = &self.dir.shards[key.shard_idx()];
        let existing_opt = {
            let mut guard = shard.lock().unwrap();
            if let Some(w) = guard.get(&key) {
                if let Some(existing) = w.upgrade() {
                    Some(existing)
                } else {
                    guard.insert(key, Arc::downgrade(&cell));
                    None
                }
            } else {
                guard.insert(key, Arc::downgrade(&cell));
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
        self.counters.on_bit_alloc();
        BitRef::Cell(cell)
    }

    pub fn mk_bit_lit(&mut self, val: u64, length: u8) -> BitRef {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        if length == 0 {
            return BitRef::Empty;
        }
        if length == 1 {
            return if (val & 1) != 0 {
                BitRef::One
            } else {
                BitRef::Zero
            };
        }
        debug_assert!((length as u64) <= LIT_MAX);
        let mask = (1u64 << length) - 1;
        let v = val & mask;
        let key = BitInternKey::Lit(v, length);
        if let Some(hit) = self.dir.get(key) {
            return hit;
        }
        let (lz, lo, tz, to, h1, h2, p1, p2) = lit_stats(v, length);
        self.alloc_bit_safe(
            key,
            BitKind::Lit,
            U256::from_u64(length as u64),
            1,
            U256::from_u64(lz),
            U256::from_u64(lo),
            U256::from_u64(tz),
            U256::from_u64(to),
            h1,
            h2,
            p1,
            p2,
            v,
            None,
            U256::ZERO,
            None,
            None,
        )
    }

    pub fn mk_bit_zeros(&mut self, k: U256) -> BitRef {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        if k.is_zero() {
            return BitRef::Empty;
        }
        if k.is_one() {
            return BitRef::Zero;
        }
        if k.fits_u64() && k.as_u64() <= LIT_MAX {
            return self.mk_bit_lit(0, k.as_u64() as u8);
        }
        self.mk_bit_repeat(Pass::Share(&BitRef::Zero), k)
    }

    pub fn mk_bit_ones(&mut self, k: U256) -> BitRef {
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
            return self.mk_bit_lit((1u64 << l) - 1, l);
        }
        self.mk_bit_repeat(Pass::Share(&BitRef::One), k)
    }

    pub fn mk_bit_repeat(&mut self, mut base: Pass<'_, BitRef>, mut count: U256) -> BitRef {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        if count.is_zero() || base.as_ref().is_empty() {
            self.release_pass(base);
            return BitRef::Empty;
        }
        if count.is_one() {
            return self.take_pass(base);
        }
        if base.as_ref().kind() == BitKind::Rep {
            let (inner_base, inner_cnt) = {
                let c = base.as_ref().as_cell().unwrap();
                (c.base.as_ref().unwrap().clone(), c.count)
            };
            self.release_pass(base);
            return self.mk_bit_repeat(Pass::Move(inner_base), inner_cnt.mul(count));
        }
        let bl = base.as_ref().length();
        if base.as_ref().is_all_zeros() {
            let tot = bl.mul(count);
            self.release_pass(base);
            if tot.fits_u64() && tot.as_u64() <= LIT_MAX {
                return self.mk_bit_lit(0, tot.as_u64() as u8);
            }
            base = Pass::Move(BitRef::Zero);
            count = tot;
        } else if base.as_ref().is_all_ones() {
            let tot = bl.mul(count);
            self.release_pass(base);
            if tot.fits_u64() && tot.as_u64() <= LIT_MAX {
                let l = tot.as_u64() as u8;
                return self.mk_bit_lit((1u64 << l) - 1, l);
            }
            base = Pass::Move(BitRef::One);
            count = tot;
        } else if base.as_ref().kind() == BitKind::Lit {
            let tot = bl.mul(count);
            if tot.fits_u64() && tot.as_u64() <= LIT_MAX {
                let bl_u = bl.as_u64() as u8;
                let bv = base.as_ref().lit_val();
                let cnt_u = count.as_u64();
                let mut v = 0u64;
                for _ in 0..cnt_u {
                    v = (v << bl_u) | bv;
                }
                self.release_pass(base);
                return self.mk_bit_lit(v, tot.as_u64() as u8);
            }
        }

        let key = BitInternKey::Rep(base.as_ref().uid(), count);
        if let Some(hit) = self.dir.get(key) {
            self.release_pass(base);
            return hit;
        }
        let b_ref = base.as_ref();
        let bl = b_ref.length();
        let tot = bl.mul(count);
        let (lz, lo, tz, to) = if b_ref.is_all_zeros() {
            (tot, U256::ZERO, tot, U256::ZERO)
        } else if b_ref.is_all_ones() {
            (U256::ZERO, tot, U256::ZERO, tot)
        } else {
            (
                b_ref.lead_zeros(),
                b_ref.lead_ones(),
                b_ref.trail_zeros(),
                b_ref.trail_ones(),
            )
        };
        let r1 = b_ref.p1();
        let r2 = b_ref.p2();
        let h1 = mul_mod_p1(b_ref.h1(), geom_sum_mod_p1_u256(r1, count));
        let h2 = mul_mod_p2(b_ref.h2(), geom_sum_mod_p2_u256(r2, count));
        let p1 = pow_mod_p1_u256(r1, count);
        let p2 = pow_mod_p2_u256(r2, count);
        let depth = b_ref.depth() + 1;
        let owned_base = self.take_pass(base);
        self.alloc_bit_safe(
            key,
            BitKind::Rep,
            tot,
            depth,
            lz,
            lo,
            tz,
            to,
            h1,
            h2,
            p1,
            p2,
            0,
            Some(owned_base),
            count,
            None,
            None,
        )
    }

    fn mk_bit_cat_raw(&mut self, a: Pass<'_, BitRef>, b: Pass<'_, BitRef>) -> BitRef {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        let key = BitInternKey::Cat(a.as_ref().uid(), b.as_ref().uid());
        if let Some(hit) = self.dir.get(key) {
            self.release_pass(a);
            self.release_pass(b);
            return hit;
        }
        let ar = a.as_ref();
        let br = b.as_ref();
        let la = ar.length();
        let lb = br.length();
        let dep = ar.depth().max(br.depth()) + 1;
        let nlz = if ar.lead_zeros() == la {
            la + br.lead_zeros()
        } else {
            ar.lead_zeros()
        };
        let nlo = if ar.lead_ones() == la {
            la + br.lead_ones()
        } else {
            ar.lead_ones()
        };
        let ntz = if br.trail_zeros() == lb {
            lb + ar.trail_zeros()
        } else {
            br.trail_zeros()
        };
        let nto = if br.trail_ones() == lb {
            lb + ar.trail_ones()
        } else {
            br.trail_ones()
        };
        let nh1 = add_mod_p1(mul_mod_p1(ar.h1(), br.p1()), br.h1());
        let nh2 = add_mod_p2(mul_mod_p2(ar.h2(), br.p2()), br.h2());
        let np1 = mul_mod_p1(ar.p1(), br.p1());
        let np2 = mul_mod_p2(ar.p2(), br.p2());
        let oa = self.take_pass(a);
        let ob = self.take_pass(b);
        self.alloc_bit_safe(
            key,
            BitKind::Cat,
            la + lb,
            dep,
            nlz,
            nlo,
            ntz,
            nto,
            nh1,
            nh2,
            np1,
            np2,
            0,
            None,
            U256::ZERO,
            Some(oa),
            Some(ob),
        )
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
            let tot = a.as_ref().length() + b.as_ref().length();
            self.release_pass(a);
            self.release_pass(b);
            return self.mk_bit_zeros(tot);
        }
        if a.as_ref().is_all_ones() && b.as_ref().is_all_ones() {
            let tot = a.as_ref().length() + b.as_ref().length();
            self.release_pass(a);
            self.release_pass(b);
            return self.mk_bit_ones(tot);
        }
        if a.as_ref().kind() == BitKind::Lit && b.as_ref().kind() == BitKind::Lit {
            let la = a.as_ref().length().as_u64();
            let lb = b.as_ref().length().as_u64();
            if la + lb <= LIT_MAX {
                let nv = (a.as_ref().lit_val() << lb) | b.as_ref().lit_val();
                let nl = (la + lb) as u8;
                self.release_pass(a);
                self.release_pass(b);
                return self.mk_bit_lit(nv, nl);
            }
        }
        if a.as_ref().ptr_eq(b.as_ref()) {
            match (a, b) {
                (Pass::Move(va), Pass::Move(vb)) => {
                    self.emit_era_bit(vb);
                    return self.mk_bit_repeat(Pass::Move(va), U256::from_u64(2));
                }
                (Pass::Move(va), Pass::Share(_)) => {
                    return self.mk_bit_repeat(Pass::Move(va), U256::from_u64(2));
                }
                (Pass::Share(_), Pass::Move(vb)) => {
                    return self.mk_bit_repeat(Pass::Move(vb), U256::from_u64(2));
                }
                (Pass::Share(ra), Pass::Share(_)) => {
                    return self.mk_bit_repeat(Pass::Share(ra), U256::from_u64(2));
                }
            }
        }
        if a.as_ref().kind() == BitKind::Rep && b.as_ref().kind() == BitKind::Rep {
            let same_base = {
                let ac = a.as_ref().as_cell().unwrap();
                let bc = b.as_ref().as_cell().unwrap();
                let ab = ac.base.as_ref().unwrap();
                let bb = bc.base.as_ref().unwrap();
                if ab.ptr_eq(bb) {
                    Some((ab.clone(), ac.count + bc.count))
                } else {
                    None
                }
            };
            if let Some((base_c, cnt)) = same_base {
                self.release_pass(a);
                self.release_pass(b);
                return self.mk_bit_repeat(Pass::Move(base_c), cnt);
            }
        }
        if a.as_ref().kind() == BitKind::Rep {
            let hit_cnt = {
                let ac = a.as_ref().as_cell().unwrap();
                if ac.base.as_ref().unwrap().ptr_eq(b.as_ref()) {
                    Some(ac.count + U256::ONE)
                } else {
                    None
                }
            };
            if let Some(cnt) = hit_cnt {
                self.release_pass(a);
                return self.mk_bit_repeat(b, cnt);
            }
        }
        if b.as_ref().kind() == BitKind::Rep {
            let hit_cnt = {
                let bc = b.as_ref().as_cell().unwrap();
                if bc.base.as_ref().unwrap().ptr_eq(a.as_ref()) {
                    Some(bc.count + U256::ONE)
                } else {
                    None
                }
            };
            if let Some(cnt) = hit_cnt {
                self.release_pass(b);
                return self.mk_bit_repeat(a, cnt);
            }
        }
        if a.as_ref().kind() == BitKind::Lit && b.as_ref().kind() == BitKind::Cat {
            enum MergeLit {
                Lit(u64, u8, BitRef),
                Zeros(U256, BitRef),
                Ones(U256, BitRef),
                None,
            }
            let merge = {
                let ar = a.as_ref();
                let bc = b.as_ref().as_cell().unwrap();
                let bl = bc.left.as_ref().unwrap();
                let br = bc.right.as_ref().unwrap();
                if bl.kind() == BitKind::Lit
                    && ar.length().as_u64() + bl.length().as_u64() <= LIT_MAX
                {
                    let lbl = bl.length().as_u64();
                    MergeLit::Lit(
                        (ar.lit_val() << lbl) | bl.lit_val(),
                        (ar.length().as_u64() + lbl) as u8,
                        br.clone(),
                    )
                } else if ar.is_all_zeros() && bl.is_all_zeros() {
                    MergeLit::Zeros(ar.length() + bl.length(), br.clone())
                } else if ar.is_all_ones() && bl.is_all_ones() {
                    MergeLit::Ones(ar.length() + bl.length(), br.clone())
                } else {
                    MergeLit::None
                }
            };
            match merge {
                MergeLit::Lit(v, l, br_c) => {
                    let merged = self.mk_bit_lit(v, l);
                    self.release_pass(a);
                    self.release_pass(b);
                    return self.mk_bit_cat_raw(Pass::Move(merged), Pass::Move(br_c));
                }
                MergeLit::Zeros(tot, br_c) => {
                    let merged = self.mk_bit_zeros(tot);
                    self.release_pass(a);
                    self.release_pass(b);
                    return self.mk_bit_cat_raw(Pass::Move(merged), Pass::Move(br_c));
                }
                MergeLit::Ones(tot, br_c) => {
                    let merged = self.mk_bit_ones(tot);
                    self.release_pass(a);
                    self.release_pass(b);
                    return self.mk_bit_cat_raw(Pass::Move(merged), Pass::Move(br_c));
                }
                MergeLit::None => {}
            }
        }
        if a.as_ref().kind() == BitKind::Rep && b.as_ref().kind() == BitKind::Cat {
            let merge = {
                let ac = a.as_ref().as_cell().unwrap();
                let ab = ac.base.as_ref().unwrap();
                let bc = b.as_ref().as_cell().unwrap();
                let bl = bc.left.as_ref().unwrap();
                let br = bc.right.as_ref().unwrap();
                if bl.kind() == BitKind::Rep
                    && bl.as_cell().unwrap().base.as_ref().unwrap().ptr_eq(ab)
                {
                    Some((ab.clone(), ac.count + bl.as_cell().unwrap().count, br.clone()))
                } else if bl.ptr_eq(ab) {
                    Some((bl.clone(), ac.count + U256::ONE, br.clone()))
                } else {
                    None
                }
            };
            if let Some((base_c, cnt, br_c)) = merge {
                let merged = self.mk_bit_repeat(Pass::Move(base_c), cnt);
                self.release_pass(a);
                self.release_pass(b);
                return self.mk_bit_cat_raw(Pass::Move(merged), Pass::Move(br_c));
            }
        }
        self.mk_bit_cat_raw(a, b)
    }

    pub fn bit_drop(&mut self, s: Pass<'_, BitRef>, k: U256) -> BitRef {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        if k.is_zero() {
            return self.take_pass(s);
        }
        let ln = s.as_ref().length();
        if k >= ln {
            debug_assert!(k == ln, "bit_drop({}) > {}", k, ln);
            self.release_pass(s);
            return BitRef::Empty;
        }
        if s.as_ref().is_all_zeros() {
            self.release_pass(s);
            return self.mk_bit_zeros(ln - k);
        }
        if s.as_ref().is_all_ones() {
            self.release_pass(s);
            return self.mk_bit_ones(ln - k);
        }
        match s.as_ref().kind() {
            BitKind::Empty => {
                self.release_pass(s);
                BitRef::Empty
            }
            BitKind::Lit => {
                let rem_len = (ln - k).as_u64() as u8;
                let val = s.as_ref().lit_val() & ((1u64 << rem_len) - 1);
                self.release_pass(s);
                self.mk_bit_lit(val, rem_len)
            }
            BitKind::Rep => {
                let (base, cnt) = {
                    let c = s.as_ref().as_cell().unwrap();
                    (c.base.as_ref().unwrap().clone(), c.count)
                };
                self.release_pass(s);
                let bl = base.length();
                let (full_drop, rem_drop) = k.div_rem(bl);
                let rem_cnt = cnt - full_drop;
                if rem_drop.is_zero() {
                    return self.mk_bit_repeat(Pass::Move(base), rem_cnt);
                }
                let head = self.bit_drop(Pass::Share(&base), rem_drop);
                if rem_cnt.is_one() {
                    self.emit_era_bit(base);
                    return head;
                }
                let tail = self.mk_bit_repeat(Pass::Move(base), rem_cnt - U256::ONE);
                self.bit_cat(Pass::Move(head), Pass::Move(tail))
            }
            BitKind::Cat => {
                let (left, right) = {
                    let c = s.as_ref().as_cell().unwrap();
                    (
                        c.left.as_ref().unwrap().clone(),
                        c.right.as_ref().unwrap().clone(),
                    )
                };
                self.release_pass(s);
                let ll = left.length();
                if k < ll {
                    let dl = self.bit_drop(Pass::Move(left), k);
                    self.bit_cat(Pass::Move(dl), Pass::Move(right))
                } else if k == ll {
                    self.emit_era_bit(left);
                    right
                } else {
                    self.emit_era_bit(left);
                    self.bit_drop(Pass::Move(right), k - ll)
                }
            }
        }
    }

    pub fn bit_take(&mut self, s: Pass<'_, BitRef>, k: U256) -> BitRef {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        if k.is_zero() {
            self.release_pass(s);
            return BitRef::Empty;
        }
        let ln = s.as_ref().length();
        if k >= ln {
            return self.take_pass(s);
        }
        if k <= s.as_ref().lead_zeros() {
            self.release_pass(s);
            return self.mk_bit_zeros(k);
        }
        if s.as_ref().is_all_ones() {
            self.release_pass(s);
            return self.mk_bit_ones(k);
        }
        match s.as_ref().kind() {
            BitKind::Empty => {
                self.release_pass(s);
                BitRef::Empty
            }
            BitKind::Lit => {
                let ku = k.as_u64() as u8;
                let shift = (ln - k).as_u64() as u8;
                let val = s.as_ref().lit_val() >> shift;
                self.release_pass(s);
                self.mk_bit_lit(val, ku)
            }
            BitKind::Rep => {
                let base = s.as_ref().as_cell().unwrap().base.as_ref().unwrap().clone();
                self.release_pass(s);
                let bl = base.length();
                let (full_take, rem_take) = k.div_rem(bl);
                if rem_take.is_zero() {
                    return self.mk_bit_repeat(Pass::Move(base), full_take);
                }
                let tail = self.bit_take(Pass::Share(&base), rem_take);
                if full_take.is_zero() {
                    self.emit_era_bit(base);
                    return tail;
                }
                let head = self.mk_bit_repeat(Pass::Move(base), full_take);
                self.bit_cat(Pass::Move(head), Pass::Move(tail))
            }
            BitKind::Cat => {
                let (left, right) = {
                    let c = s.as_ref().as_cell().unwrap();
                    (
                        c.left.as_ref().unwrap().clone(),
                        c.right.as_ref().unwrap().clone(),
                    )
                };
                self.release_pass(s);
                let ll = left.length();
                if k < ll {
                    self.emit_era_bit(right);
                    self.bit_take(Pass::Move(left), k)
                } else if k == ll {
                    self.emit_era_bit(right);
                    left
                } else {
                    let tr = self.bit_take(Pass::Move(right), k - ll);
                    self.bit_cat(Pass::Move(left), Pass::Move(tr))
                }
            }
        }
    }

    pub fn bit_strip_ones(&mut self, s: Pass<'_, BitRef>) -> BitRef {
        let to = s.as_ref().trail_ones();
        if to.is_zero() {
            return self.take_pass(s);
        }
        let target = s.as_ref().length() - to;
        self.bit_take(s, target)
    }

    /// Extract exact packed `length <= 60` bits from `nd[start .. start + length]` with ZERO allocations.
    pub fn bit_get_range60(&mut self, nd: &BitRef, start: U256, length: u8) -> u64 {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        if length == 0 || nd.is_all_zeros() {
            return 0;
        }
        if nd.is_all_ones() {
            return (1u64 << length) - 1;
        }
        match nd.kind() {
            BitKind::Empty => 0,
            BitKind::Lit => {
                let ln = nd.length().as_u64();
                let shift = (ln - (start.as_u64() + length as u64)) as u8;
                (nd.lit_val() >> shift) & ((1u64 << length) - 1)
            }
            BitKind::Rep => {
                let c = nd.as_cell().unwrap();
                let base = c.base.as_ref().unwrap();
                let bl = base.length();
                let mut acc = 0u64;
                let mut pos = start;
                let mut rem = length as u64;
                while rem > 0 {
                    let (_, in_b) = pos.div_rem(bl);
                    let avail = bl - in_b;
                    let take_n = if avail.fits_u64() && avail.as_u64() < rem {
                        avail.as_u64() as u8
                    } else {
                        rem as u8
                    };
                    let chunk = self.bit_get_range60(base, in_b, take_n);
                    acc = (acc << take_n) | chunk;
                    pos = pos + U256::from_u64(take_n as u64);
                    rem -= take_n as u64;
                }
                acc
            }
            BitKind::Cat => {
                let c = nd.as_cell().unwrap();
                let left = c.left.as_ref().unwrap();
                let right = c.right.as_ref().unwrap();
                let ll = left.length();
                let end = start + U256::from_u64(length as u64);
                if end <= ll {
                    self.bit_get_range60(left, start, length)
                } else if start >= ll {
                    self.bit_get_range60(right, start - ll, length)
                } else {
                    let left_n = (ll - start).as_u64() as u8;
                    let right_n = length - left_n;
                    let vl = self.bit_get_range60(left, start, left_n);
                    let vr = self.bit_get_range60(right, U256::ZERO, right_n);
                    (vl << right_n) | vr
                }
            }
        }
    }

    // =========================================================================
    // Zero-Slicing Cursor Bit-Run Queries (ZERO Allocations, Every Step Counted)
    // =========================================================================

    pub fn bit_lead_zeros_at(&mut self, nd: &BitRef, pos: U256, lim: U256) -> U256 {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        let ln = nd.length();
        if pos >= ln || lim.is_zero() {
            return U256::ZERO;
        }
        let avail = ln - pos;
        let rem = avail.min(lim);
        if pos.is_zero() {
            return rem.min(nd.lead_zeros());
        }
        if nd.is_all_zeros() {
            return rem;
        }
        if nd.is_all_ones() {
            return U256::ZERO;
        }
        match nd.kind() {
            BitKind::Empty => U256::ZERO,
            BitKind::Lit => {
                let rem_u = rem.as_u64() as u8;
                let shift = (ln - pos - rem).as_u64() as u8;
                let v = (nd.lit_val() >> shift) & ((1u64 << rem_u) - 1);
                if v == 0 {
                    rem
                } else {
                    U256::from_u64((rem_u as u64) - (64 - v.leading_zeros()) as u64)
                }
            }
            BitKind::Rep => {
                let c = nd.as_cell().unwrap();
                let base = c.base.as_ref().unwrap();
                let bl = base.length();
                let (_, in_b) = pos.div_rem(bl);
                let take1 = bl - in_b;
                if rem <= take1 {
                    return self.bit_lead_zeros_at(base, in_b, rem);
                }
                let z1 = self.bit_lead_zeros_at(base, in_b, take1);
                if z1 < take1 {
                    return z1;
                }
                if base.is_all_zeros() {
                    return rem;
                }
                let rest = rem - z1;
                z1 + rest.min(base.lead_zeros())
            }
            BitKind::Cat => {
                let c = nd.as_cell().unwrap();
                let left = c.left.as_ref().unwrap();
                let right = c.right.as_ref().unwrap();
                let ll = left.length();
                if pos >= ll {
                    return self.bit_lead_zeros_at(right, pos - ll, rem);
                }
                let left_avail = ll - pos;
                if rem <= left_avail {
                    return self.bit_lead_zeros_at(left, pos, rem);
                }
                let zl = self.bit_lead_zeros_at(left, pos, left_avail);
                if zl < left_avail {
                    return zl;
                }
                let rest = rem - zl;
                zl + rest.min(right.lead_zeros())
            }
        }
    }

    pub fn bit_lead_ones_at(&mut self, nd: &BitRef, pos: U256, lim: U256) -> U256 {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        let ln = nd.length();
        if pos >= ln || lim.is_zero() {
            return U256::ZERO;
        }
        let avail = ln - pos;
        let rem = avail.min(lim);
        if pos.is_zero() {
            return rem.min(nd.lead_ones());
        }
        if nd.is_all_ones() {
            return rem;
        }
        if nd.is_all_zeros() {
            return U256::ZERO;
        }
        match nd.kind() {
            BitKind::Empty => U256::ZERO,
            BitKind::Lit => {
                let rem_u = rem.as_u64() as u8;
                let shift = (ln - pos - rem).as_u64() as u8;
                let mask = (1u64 << rem_u) - 1;
                let v = ((nd.lit_val() >> shift) & mask) ^ mask;
                if v == 0 {
                    rem
                } else {
                    U256::from_u64((rem_u as u64) - (64 - v.leading_zeros()) as u64)
                }
            }
            BitKind::Rep => {
                let c = nd.as_cell().unwrap();
                let base = c.base.as_ref().unwrap();
                let bl = base.length();
                let (_, in_b) = pos.div_rem(bl);
                let take1 = bl - in_b;
                if rem <= take1 {
                    return self.bit_lead_ones_at(base, in_b, rem);
                }
                let o1 = self.bit_lead_ones_at(base, in_b, take1);
                if o1 < take1 {
                    return o1;
                }
                if base.is_all_ones() {
                    return rem;
                }
                let rest = rem - o1;
                o1 + rest.min(base.lead_ones())
            }
            BitKind::Cat => {
                let c = nd.as_cell().unwrap();
                let left = c.left.as_ref().unwrap();
                let right = c.right.as_ref().unwrap();
                let ll = left.length();
                if pos >= ll {
                    return self.bit_lead_ones_at(right, pos - ll, rem);
                }
                let left_avail = ll - pos;
                if rem <= left_avail {
                    return self.bit_lead_ones_at(left, pos, rem);
                }
                let ol = self.bit_lead_ones_at(left, pos, left_avail);
                if ol < left_avail {
                    return ol;
                }
                let rest = rem - ol;
                ol + rest.min(right.lead_ones())
            }
        }
    }

    pub fn bit_trail_zeros_at(&mut self, nd: &BitRef, end_pos: U256) -> U256 {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        if end_pos.is_zero() {
            return U256::ZERO;
        }
        let ln = nd.length();
        if end_pos >= ln {
            return nd.trail_zeros();
        }
        if nd.is_all_zeros() {
            return end_pos;
        }
        if nd.is_all_ones() {
            return U256::ZERO;
        }
        match nd.kind() {
            BitKind::Empty => U256::ZERO,
            BitKind::Lit => {
                let shift = (ln - end_pos).as_u64() as u8;
                let v = nd.lit_val() >> shift;
                if v == 0 {
                    end_pos
                } else {
                    U256::from_u64(v.trailing_zeros() as u64)
                }
            }
            BitKind::Rep => {
                let c = nd.as_cell().unwrap();
                let base = c.base.as_ref().unwrap();
                let bl = base.length();
                let (_, in_b) = end_pos.div_rem(bl);
                if in_b.is_zero() {
                    if base.is_all_zeros() {
                        return end_pos;
                    }
                    return base.trail_zeros();
                }
                let z1 = self.bit_trail_zeros_at(base, in_b);
                if z1 < in_b || end_pos == in_b {
                    return z1;
                }
                if base.is_all_zeros() {
                    return end_pos;
                }
                z1 + base.trail_zeros()
            }
            BitKind::Cat => {
                let c = nd.as_cell().unwrap();
                let left = c.left.as_ref().unwrap();
                let right = c.right.as_ref().unwrap();
                let ll = left.length();
                if end_pos <= ll {
                    return self.bit_trail_zeros_at(left, end_pos);
                }
                let right_len = end_pos - ll;
                let zr = self.bit_trail_zeros_at(right, right_len);
                if zr < right_len {
                    return zr;
                }
                zr + left.trail_zeros()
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
            let end = (i + LIT_MAX as usize).min(bytes.len());
            let mut val = 0u64;
            for &ch in &bytes[i..end] {
                val = (val << 1) | u64::from(ch == b'1');
            }
            let lit = self.mk_bit_lit(val, (end - i) as u8);
            acc = self.bit_cat(Pass::Move(acc), Pass::Move(lit));
            i = end;
        }
        acc
    }

    pub fn bit_to_str(nd: &BitRef, max_len: usize) -> Result<String, String> {
        let ln = nd.length();
        if !ln.fits_u64() || (ln.as_u64() as usize) > max_len {
            return Err(format!("BitCell length {} exceeds max_len={}", ln, max_len));
        }
        let mut out = String::with_capacity(ln.as_u64() as usize);
        let mut stk: Vec<BitRef> = vec![nd.clone()];
        while let Some(cur) = stk.pop() {
            match cur.kind() {
                BitKind::Empty => {}
                BitKind::Lit => {
                    let l = cur.length().as_u64() as u8;
                    let v = cur.lit_val();
                    for shift in (0..l).rev() {
                        out.push(if ((v >> shift) & 1) != 0 { '1' } else { '0' });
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
                BitKind::Cat => {
                    let c = cur.as_cell().unwrap();
                    stk.push(c.right.as_ref().unwrap().clone());
                    stk.push(c.left.as_ref().unwrap().clone());
                }
            }
        }
        Ok(out)
    }

    // =========================================================================
    // Zero-Slicing Right-Buffer `Transport(L, X, Y, R)` & `TransportLCP`
    // =========================================================================

    pub fn transport_range_sync(
        &mut self,
        a: &BitRef,
        oa: U256,
        b: &BitRef,
        ob: U256,
        lim: U256,
    ) -> bool {
        self.stats.l1_steps += 1;
        self.stats.transport_steps += 1;
        if lim.is_zero() {
            return true;
        }
        if oa == ob && a.ptr_eq(b) {
            return true;
        }
        let la = a.length();
        let lb = b.length();
        if oa.is_zero() && ob.is_zero() && lim == la && lim == lb {
            if a.h1() != b.h1()
                || a.h2() != b.h2()
                || a.lead_zeros() != b.lead_zeros()
                || a.trail_ones() != b.trail_ones()
            {
                self.stats.transport_hash_rejects += 1;
                return false;
            }
        }
        if a.is_all_zeros() && b.is_all_zeros() {
            return true;
        }
        if a.is_all_ones() && b.is_all_ones() {
            return true;
        }
        if a.is_all_zeros() {
            return self.bit_lead_zeros_at(b, ob, lim) == lim;
        }
        if b.is_all_zeros() {
            return self.bit_lead_zeros_at(a, oa, lim) == lim;
        }
        if a.is_all_ones() {
            return self.bit_lead_ones_at(b, ob, lim) == lim;
        }
        if b.is_all_ones() {
            return self.bit_lead_ones_at(a, oa, lim) == lim;
        }
        if lim.fits_u64() && lim.as_u64() <= LIT_MAX {
            let lu = lim.as_u64() as u8;
            self.stats.transport_leaf_checks += 1;
            let va = if a.kind() == BitKind::Lit {
                let shift = (la - oa - lim).as_u64() as u8;
                (a.lit_val() >> shift) & ((1u64 << lu) - 1)
            } else {
                self.bit_get_range60(a, oa, lu)
            };
            let vb = if b.kind() == BitKind::Lit {
                let shift = (lb - ob - lim).as_u64() as u8;
                (b.lit_val() >> shift) & ((1u64 << lu) - 1)
            } else {
                self.bit_get_range60(b, ob, lu)
            };
            return va == vb;
        }

        let off = I256::from_diff(oa, ob);
        let (host, other_uid, coff) = if b.uid() >= a.uid() {
            (b, a.uid(), off.negated())
        } else {
            (a, b.uid(), off)
        };
        if host.has_overlap(other_uid, coff) {
            self.stats.transport_cache_hits += 1;
            return true;
        }

        if a.kind() == BitKind::Cat {
            let ac = a.as_cell().unwrap();
            let al = ac.left.as_ref().unwrap();
            let ar = ac.right.as_ref().unwrap();
            let ll = al.length();
            if oa >= ll {
                return self.transport_range_sync(ar, oa - ll, b, ob, lim);
            }
            if oa + lim <= ll {
                return self.transport_range_sync(al, oa, b, ob, lim);
            }
        }
        if b.kind() == BitKind::Cat {
            let bc = b.as_cell().unwrap();
            let bl = bc.left.as_ref().unwrap();
            let br = bc.right.as_ref().unwrap();
            let ll = bl.length();
            if ob >= ll {
                return self.transport_range_sync(a, oa, br, ob - ll, lim);
            }
            if ob + lim <= ll {
                return self.transport_range_sync(a, oa, bl, ob, lim);
            }
        }
        if a.kind() == BitKind::Rep {
            let ac = a.as_cell().unwrap();
            let ab = ac.base.as_ref().unwrap();
            let pa = ab.length();
            let (_, in_a) = oa.div_rem(pa);
            if in_a + lim <= pa {
                return self.transport_range_sync(ab, in_a, b, ob, lim);
            }
        }
        if b.kind() == BitKind::Rep {
            let bc = b.as_cell().unwrap();
            let bb = bc.base.as_ref().unwrap();
            let pb = bb.length();
            let (_, in_b) = ob.div_rem(pb);
            if in_b + lim <= pb {
                return self.transport_range_sync(a, oa, bb, in_b, lim);
            }
        }

        if a.kind() == BitKind::Rep && b.kind() == BitKind::Rep {
            let ac = a.as_cell().unwrap();
            let bc = b.as_cell().unwrap();
            let ab = ac.base.as_ref().unwrap();
            let bb = bc.base.as_ref().unwrap();
            let pa = ab.length();
            let pb = bb.length();
            let fw = if pa == pb {
                pa
            } else {
                pa + pb - U256::gcd(pa, pb)
            };
            let ok = if pa == pb && oa.div_rem(pa).1 == ob.div_rem(pa).1 && ab.ptr_eq(bb) {
                true
            } else {
                let check = lim.min(fw);
                self.transport_rep_window_eq(a, oa, b, ob, check, pa, pb)
            };
            if ok {
                if lim > fw {
                    self.stats.transport_conj_hits += 1;
                }
                let (ov_lo, ov_hi) = I256::overlap_bounds(off, la, lb);
                if oa == ov_lo && oa + lim == ov_hi {
                    host.insert_overlap(other_uid, coff);
                }
            }
            return ok;
        }

        let expand_a = a.kind() == BitKind::Cat && (b.kind() != BitKind::Cat || la >= lb);
        let ok = if expand_a {
            let ac = a.as_cell().unwrap();
            let al = ac.left.as_ref().unwrap();
            let ar = ac.right.as_ref().unwrap();
            let left_lim = al.length() - oa;
            self.transport_range_sync(al, oa, b, ob, left_lim)
                && self.transport_range_sync(ar, U256::ZERO, b, ob + left_lim, lim - left_lim)
        } else if b.kind() == BitKind::Cat {
            let bc = b.as_cell().unwrap();
            let bl = bc.left.as_ref().unwrap();
            let br = bc.right.as_ref().unwrap();
            let left_lim = bl.length() - ob;
            self.transport_range_sync(a, oa, bl, ob, left_lim)
                && self.transport_range_sync(a, oa + left_lim, br, U256::ZERO, lim - left_lim)
        } else {
            false
        };

        if ok {
            let (ov_lo, ov_hi) = I256::overlap_bounds(off, la, lb);
            if oa == ov_lo && oa + lim == ov_hi {
                host.insert_overlap(other_uid, coff);
            }
        }
        ok
    }

    fn transport_rep_window_eq(
        &mut self,
        a: &BitRef,
        oa: U256,
        b: &BitRef,
        ob: U256,
        check: U256,
        pa: U256,
        pb: U256,
    ) -> bool {
        if pb >= pa {
            let bb = b.as_cell().unwrap().base.as_ref().unwrap();
            let mut pos = U256::ZERO;
            while pos < check {
                let (_, in_b) = (ob + pos).div_rem(pb);
                let take = (pb - in_b).min(check - pos);
                if !self.transport_range_sync(a, oa + pos, bb, in_b, take) {
                    return false;
                }
                pos = pos + take;
            }
            true
        } else {
            let ab = a.as_cell().unwrap().base.as_ref().unwrap();
            let mut pos = U256::ZERO;
            while pos < check {
                let (_, in_a) = (oa + pos).div_rem(pa);
                let take = (pa - in_a).min(check - pos);
                if !self.transport_range_sync(ab, in_a, b, ob + pos, take) {
                    return false;
                }
                pos = pos + take;
            }
            true
        }
    }

    /// Single-pass Zero-Slicing `TransportLCP` on `a[oa .. oa + lim]` vs `b[ob .. ob + lim]`.
    pub fn transport_lcp_sync(
        &mut self,
        a: &BitRef,
        oa: U256,
        b: &BitRef,
        ob: U256,
        lim: U256,
    ) -> U256 {
        self.stats.l1_steps += 1;
        self.stats.transport_steps += 1;
        self.stats.transport_lcp_steps += 1;
        if lim.is_zero() {
            return U256::ZERO;
        }
        if a.ptr_eq(b) && oa == ob {
            return lim;
        }
        let la = a.length();
        let lb = b.length();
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
            if a.lead_zeros() != b.lead_zeros() {
                return a.lead_zeros().min(b.lead_zeros()).min(lim);
            }
            if a.lead_ones() != b.lead_ones() {
                return a.lead_ones().min(b.lead_ones()).min(lim);
            }
        }
        if lim.fits_u64() && lim.as_u64() <= LIT_MAX {
            let lu = lim.as_u64() as u8;
            self.stats.transport_leaf_checks += 1;
            let va = if a.kind() == BitKind::Lit {
                let shift = (la - oa - lim).as_u64() as u8;
                (a.lit_val() >> shift) & ((1u64 << lu) - 1)
            } else {
                self.bit_get_range60(a, oa, lu)
            };
            let vb = if b.kind() == BitKind::Lit {
                let shift = (lb - ob - lim).as_u64() as u8;
                (b.lit_val() >> shift) & ((1u64 << lu) - 1)
            } else {
                self.bit_get_range60(b, ob, lu)
            };
            let diff = va ^ vb;
            return if diff == 0 {
                lim
            } else {
                U256::from_u64((lu as u64) - (64 - diff.leading_zeros()) as u64)
            };
        }

        let off = I256::from_diff(oa, ob);
        let (host, other_uid, coff) = if b.uid() >= a.uid() {
            (b, a.uid(), off.negated())
        } else {
            (a, b.uid(), off)
        };
        if host.has_overlap(other_uid, coff) {
            self.stats.transport_cache_hits += 1;
            return lim;
        }

        if a.kind() == BitKind::Cat {
            let ac = a.as_cell().unwrap();
            let al = ac.left.as_ref().unwrap();
            let ar = ac.right.as_ref().unwrap();
            let ll = al.length();
            if oa >= ll {
                return self.transport_lcp_sync(ar, oa - ll, b, ob, lim);
            }
            if oa + lim <= ll {
                return self.transport_lcp_sync(al, oa, b, ob, lim);
            }
        }
        if b.kind() == BitKind::Cat {
            let bc = b.as_cell().unwrap();
            let bl = bc.left.as_ref().unwrap();
            let br = bc.right.as_ref().unwrap();
            let ll = bl.length();
            if ob >= ll {
                return self.transport_lcp_sync(a, oa, br, ob - ll, lim);
            }
            if ob + lim <= ll {
                return self.transport_lcp_sync(a, oa, bl, ob, lim);
            }
        }
        if a.kind() == BitKind::Rep {
            let ac = a.as_cell().unwrap();
            let ab = ac.base.as_ref().unwrap();
            let pa = ab.length();
            let (_, in_a) = oa.div_rem(pa);
            if in_a + lim <= pa {
                return self.transport_lcp_sync(ab, in_a, b, ob, lim);
            }
        }
        if b.kind() == BitKind::Rep {
            let bc = b.as_cell().unwrap();
            let bb = bc.base.as_ref().unwrap();
            let pb = bb.length();
            let (_, in_b) = ob.div_rem(pb);
            if in_b + lim <= pb {
                return self.transport_lcp_sync(a, oa, bb, in_b, lim);
            }
        }

        if a.kind() == BitKind::Rep && b.kind() == BitKind::Rep {
            let ac = a.as_cell().unwrap();
            let bc = b.as_cell().unwrap();
            let ab = ac.base.as_ref().unwrap();
            let bb = bc.base.as_ref().unwrap();
            let pa = ab.length();
            let pb = bb.length();
            let res = if pa == pb && oa.div_rem(pa).1 == ob.div_rem(pa).1 && ab.ptr_eq(bb) {
                lim
            } else {
                let fw = if pa == pb {
                    pa
                } else {
                    pa + pb - U256::gcd(pa, pb)
                };
                let check = lim.min(fw);
                let mut matched = U256::ZERO;
                if pb >= pa {
                    while matched < check {
                        let (_, in_b) = (ob + matched).div_rem(pb);
                        let take = (pb - in_b).min(check - matched);
                        let got = self.transport_lcp_sync(a, oa + matched, bb, in_b, take);
                        matched = matched + got;
                        if got < take {
                            return matched;
                        }
                    }
                } else {
                    while matched < check {
                        let (_, in_a) = (oa + matched).div_rem(pa);
                        let take = (pa - in_a).min(check - matched);
                        let got = self.transport_lcp_sync(ab, in_a, b, ob + matched, take);
                        matched = matched + got;
                        if got < take {
                            return matched;
                        }
                    }
                }
                if lim > fw {
                    self.stats.transport_conj_hits += 1;
                }
                lim
            };
            let (ov_lo, ov_hi) = I256::overlap_bounds(off, la, lb);
            if res == lim && oa == ov_lo && oa + lim == ov_hi {
                host.insert_overlap(other_uid, coff);
            }
            return res;
        }

        let expand_a = a.kind() == BitKind::Cat && (b.kind() != BitKind::Cat || la >= lb);
        let res = if expand_a {
            let ac = a.as_cell().unwrap();
            let al = ac.left.as_ref().unwrap();
            let ar = ac.right.as_ref().unwrap();
            let left_lim = al.length() - oa;
            let l1 = self.transport_lcp_sync(al, oa, b, ob, left_lim);
            if l1 < left_lim {
                return l1;
            }
            let l2 = self.transport_lcp_sync(ar, U256::ZERO, b, ob + left_lim, lim - left_lim);
            left_lim + l2
        } else {
            let bc = b.as_cell().unwrap();
            let bl = bc.left.as_ref().unwrap();
            let br = bc.right.as_ref().unwrap();
            let left_lim = bl.length() - ob;
            let l1 = self.transport_lcp_sync(a, oa, bl, ob, left_lim);
            if l1 < left_lim {
                return l1;
            }
            let l2 = self.transport_lcp_sync(a, oa + left_lim, br, U256::ZERO, lim - left_lim);
            left_lim + l2
        };

        if res == lim {
            let (ov_lo, ov_hi) = I256::overlap_bounds(off, la, lb);
            if oa == ov_lo && oa + lim == ov_hi {
                host.insert_overlap(other_uid, coff);
            }
        }
        res
    }

    #[inline]
    pub fn bit_eq_sync(&mut self, a: &BitRef, b: &BitRef) -> bool {
        if a.ptr_eq(b) {
            return true;
        }
        if a.length() != b.length() {
            return false;
        }
        self.transport_range_sync(a, U256::ZERO, b, U256::ZERO, a.length())
    }

    #[inline]
    pub fn bit_is_prefix_sync(&mut self, pref: &BitRef, full: &BitRef) -> bool {
        if pref.is_empty() {
            return true;
        }
        if pref.length() > full.length() {
            return false;
        }
        self.transport_range_sync(pref, U256::ZERO, full, U256::ZERO, pref.length())
    }

    /// Count max `m <= max_count` s.t. `unit^m` is a prefix of `s` via zero-alloc self-shifted LCP!
    pub fn bit_count_prefix_repeats_sync(
        &mut self,
        s: &BitRef,
        unit: &BitRef,
        max_count: U256,
    ) -> U256 {
        self.stats.l1_steps += 1;
        self.stats.bit_op_steps += 1;
        if max_count.is_zero() || unit.is_empty() || s.length() < unit.length() {
            return U256::ZERO;
        }
        let ul = unit.length();
        if unit.is_all_zeros() {
            return max_count.min(s.lead_zeros().div_rem(ul).0);
        }
        if unit.is_all_ones() {
            return max_count.min(s.lead_ones().div_rem(ul).0);
        }
        if !self.transport_range_sync(unit, U256::ZERO, s, U256::ZERO, ul) {
            return U256::ZERO;
        }
        let limit = max_count.min(s.length().div_rem(ul).0);
        if limit.is_one() {
            return U256::ONE;
        }
        let lcp = self.transport_lcp_sync(s, U256::ZERO, s, ul, (limit - U256::ONE).mul(ul));
        U256::ONE + lcp.div_rem(ul).0
    }
}
