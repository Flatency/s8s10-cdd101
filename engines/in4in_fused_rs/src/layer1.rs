//! Unified Fused Layer-1 First-Order BK Meta-Net (`layer1.rs`) — Candidate 101 (`s8s10-cdd101`).
//!
//! Implements:
//! - Immutable acyclic `RopeCell` `MemoCell`s (`id | bshift | lift | rev | cat | pow`) with
//!   `NUM` Tropical BBox `(lo, ts, sh)` and bounded-distance `(l_bs, r_bs)` boundary summaries.
//! - Canonical Thompson Forward Shift `{T1, T2, T3, T4'}` (`m_left < m_right`) + O(1) 2-BShift
//!   `Rev`/`Lift` push-down + local seam peeling (`unfolded_len <= 4`) -> strict `O(1)` live
//!   `MemoCell`s (`<= 24`) on `Omega(100k)`!
//! - Linear move-semantics (`Pass::Move` / `Pass::Share`) + genuine iterative `ERA` RC reclamation
//!   (`allocated == reclaimed`, `leak_free == true`!).
//! - Cursor-based zero-slicing Z-Trie with `TransportLCP` + `OnceLock`/`RwLock` thread-safe actor
//!   caches and deadlock-free `EvalBase` waiter coalescing across OS threads!
//! - Both explicit step-by-step 1T agent scheduler (`L1Net1T` supporting `fifo`/`lifo`/`random`)
//!   AND thread-local worker executor (`L1Worker`) for genuine multi-core Layer-1 parallelism!

use std::collections::VecDeque;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, OnceLock, RwLock, Weak};

use crate::bits::{
    BitCell, BitCtx, BitDir, BitKind, BitRef, EraBitSink, LocalL1Stats, MemoCounters, Pass,
    DIR_SHARDS, LIT_MAX,
};
use crate::num256::{fx_hash_u64, FxHashMap, Rng64, I256, U256};

pub const INF: i64 = 1_000_000_000_000_000_000;
pub const UNF_CAP: u64 = 1u64 << 62;
pub const BS_SEAM_MAX_DIST: u8 = 4;
const COALESCE_SHARDS: usize = 32;

#[derive(Copy, Clone, Debug)]
pub struct L1Config {
    pub enable_pow: bool,
    pub enable_orbit_jump: bool,
    pub enable_boundary_cancel: bool,
    pub enable_dag_safe_avl: bool,
    pub enable_actor_coalesce: bool,
    pub enable_thompson_shift: bool,
    pub enable_linear_move: bool,
    pub enable_transport_lcp: bool,
}

impl Default for L1Config {
    fn default() -> Self {
        Self {
            enable_pow: true,
            enable_orbit_jump: true,
            enable_boundary_cancel: true,
            enable_dag_safe_avl: true,
            enable_actor_coalesce: true,
            enable_thompson_shift: true,
            enable_linear_move: true,
            enable_transport_lcp: true,
        }
    }
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum RopeKind {
    Id = 0,
    BShift = 1,
    Lift = 2,
    Rev = 3,
    Cat = 4,
    Pow = 5,
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct BShiftSummary {
    pub m: i64,
    pub k: i64,
    pub towards_b: bool,
    pub dist: u8,
}

#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub enum RopeInternKey {
    BShift(i64, i64, bool),
    Lift(u64, i64),
    Rev(u64),
    Cat(u64, u64),
    Pow(u64, u128),
}

impl RopeInternKey {
    #[inline]
    pub fn shard_idx(&self) -> usize {
        let h = match *self {
            RopeInternKey::BShift(m, k, tb) => {
                fx_hash_u64((m as u64) ^ ((k as u64).rotate_left(17)) ^ u64::from(tb))
            }
            RopeInternKey::Lift(u, d) => fx_hash_u64(u.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ (d as u64)),
            RopeInternKey::Rev(u) => fx_hash_u64(u ^ 0x55aa_55aa_55aa_55aa),
            RopeInternKey::Cat(a, b) => fx_hash_u64(a.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ b),
            RopeInternKey::Pow(u, e) => fx_hash_u64(u ^ (e as u64) ^ ((e >> 64) as u64)),
        };
        (h as usize) & (DIR_SHARDS - 1)
    }
}

// =============================================================================
// Z-Trie Data Structure (Thread-Safe Monotonic Actor Memoization Cache)
// =============================================================================

pub struct ZLeaf {
    pub lz: U256,
    pub s_out: i64,
    pub push: BitRef,
    pub full_pop: BitRef,
}

pub enum ZNode {
    Leaf {
        edge: BitRef,
        s_out: i64,
        push: BitRef,
        full_pop: BitRef,
    },
    Branch {
        edge: BitRef,
        children: FxHashMap<U256, ZNode>,
        zleaf: Option<ZLeaf>,
    },
}

impl ZNode {
    #[inline]
    pub fn edge(&self) -> &BitRef {
        match self {
            ZNode::Leaf { edge, .. } => edge,
            ZNode::Branch { edge, .. } => edge,
        }
    }

    #[inline]
    pub fn set_edge(&mut self, new_edge: BitRef) -> BitRef {
        match self {
            ZNode::Leaf { edge, .. } | ZNode::Branch { edge, .. } => {
                std::mem::replace(edge, new_edge)
            }
        }
    }
}

pub type ZTrieMap = FxHashMap<i64, ZNode>;

pub fn release_znode_bits<Q: EraBitSink>(node: ZNode, era: &mut Q) {
    let mut stack = vec![node];
    while let Some(nd) = stack.pop() {
        match nd {
            ZNode::Leaf {
                edge,
                push,
                full_pop,
                ..
            } => {
                era.push_bit_era(edge);
                era.push_bit_era(push);
                era.push_bit_era(full_pop);
            }
            ZNode::Branch {
                edge,
                children,
                zleaf,
            } => {
                era.push_bit_era(edge);
                for (_, ch) in children {
                    stack.push(ch);
                }
                if let Some(zl) = zleaf {
                    era.push_bit_era(zl.push);
                    era.push_bit_era(zl.full_pop);
                }
            }
        }
    }
}

pub fn release_ztrie_map_bits<Q: EraBitSink>(mut map: ZTrieMap, era: &mut Q) {
    for (_, nd) in map.drain() {
        release_znode_bits(nd, era);
    }
}

// =============================================================================
// RopeCell & RopeRef
// =============================================================================

pub struct RopeCell {
    pub uid: u64,
    pub kind: RopeKind,
    pub lo: i64,
    pub ts: i64,
    pub sh: i64,
    pub depth: u32,
    pub unfolded_len: u64,
    pub m: i64,
    pub k: i64,
    pub towards_b: bool,
    pub exp: u128,
    pub left: Option<RopeRef>,
    pub right: Option<RopeRef>,
    pub l_bs: Option<BShiftSummary>,
    pub r_bs: Option<BShiftSummary>,
    pub intern_key: RopeInternKey,
    /// Monotonic write-once actor base-point cache `(s_out, bits)`.
    pub base_pt: OnceLock<(i64, BitRef)>,
    /// Monotonic Z-Trie caches (lazily initialized only on `Cat` / `Pow` nodes!).
    pub memo_fwd: OnceLock<RwLock<ZTrieMap>>,
    pub memo_rev: OnceLock<RwLock<ZTrieMap>>,
    pub reclaimed: bool,
}

impl Drop for RopeCell {
    fn drop(&mut self) {
        debug_assert!(
            self.reclaimed,
            "RopeCell {} dropped outside explicit ERA reclamation!",
            self.uid
        );
    }
}

/// Owned handle to a Layer-1 `RopeCell` (`Id` incurs zero atomics!).
#[derive(Clone)]
pub enum RopeRef {
    Id,
    Cell(Arc<RopeCell>),
}

impl RopeRef {
    #[inline(always)]
    pub fn is_id(&self) -> bool {
        matches!(self, RopeRef::Id)
    }

    #[inline(always)]
    pub fn uid(&self) -> u64 {
        match self {
            RopeRef::Id => 0,
            RopeRef::Cell(c) => c.uid,
        }
    }

    #[inline(always)]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        self.uid() == other.uid()
    }

    #[inline(always)]
    pub fn kind(&self) -> RopeKind {
        match self {
            RopeRef::Id => RopeKind::Id,
            RopeRef::Cell(c) => c.kind,
        }
    }

    #[inline(always)]
    pub fn lo(&self) -> i64 {
        match self {
            RopeRef::Id => INF,
            RopeRef::Cell(c) => c.lo,
        }
    }

    #[inline(always)]
    pub fn ts(&self) -> i64 {
        match self {
            RopeRef::Id => 0,
            RopeRef::Cell(c) => c.ts,
        }
    }

    #[inline(always)]
    pub fn sh(&self) -> i64 {
        match self {
            RopeRef::Id => 0,
            RopeRef::Cell(c) => c.sh,
        }
    }

    #[inline(always)]
    pub fn depth(&self) -> u32 {
        match self {
            RopeRef::Id => 0,
            RopeRef::Cell(c) => c.depth,
        }
    }

    #[inline(always)]
    pub fn unfolded_len(&self) -> u64 {
        match self {
            RopeRef::Id => 0,
            RopeRef::Cell(c) => c.unfolded_len,
        }
    }

    #[inline(always)]
    pub fn as_cell(&self) -> Option<&Arc<RopeCell>> {
        match self {
            RopeRef::Cell(c) => Some(c),
            RopeRef::Id => None,
        }
    }

    #[inline(always)]
    pub fn l_bs(&self) -> Option<BShiftSummary> {
        match self {
            RopeRef::Id => None,
            RopeRef::Cell(c) => c.l_bs,
        }
    }

    #[inline(always)]
    pub fn r_bs(&self) -> Option<BShiftSummary> {
        match self {
            RopeRef::Id => None,
            RopeRef::Cell(c) => c.r_bs,
        }
    }
}

/// Sharded weak-reference interning directory for `RopeCell`s.
pub struct RopeDir {
    shards: Vec<Mutex<FxHashMap<RopeInternKey, Weak<RopeCell>>>>,
}

impl RopeDir {
    pub fn new() -> Self {
        let mut shards = Vec::with_capacity(DIR_SHARDS);
        for _ in 0..DIR_SHARDS {
            shards.push(Mutex::new(FxHashMap::default()));
        }
        Self { shards }
    }

    #[inline]
    pub fn get(&self, key: RopeInternKey) -> Option<RopeRef> {
        let guard = self.shards[key.shard_idx()].lock().unwrap();
        if let Some(w) = guard.get(&key) {
            if let Some(arc) = w.upgrade() {
                return Some(RopeRef::Cell(arc));
            }
        }
        None
    }

    #[inline]
    pub fn remove_if_dead(&self, key: RopeInternKey) {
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

// =============================================================================
// Shared Thread-Safe Layer-1 MemoCell Store (`SharedL1Store`)
// =============================================================================

type BaseWaitSlot = Arc<(Mutex<bool>, Condvar)>;

pub struct SharedL1Store {
    pub config: L1Config,
    pub counters: MemoCounters,
    pub bit_dir: BitDir,
    pub rope_dir: RopeDir,
    pub x0_rope: Mutex<RopeRef>,
    pub del0_fwd_rope: Mutex<RopeRef>,
    inflight_base: Vec<Mutex<FxHashMap<u64, BaseWaitSlot>>>,
    pub max_live_l1_agents: AtomicUsize,
}

impl SharedL1Store {
    pub fn new(config: L1Config) -> Arc<Self> {
        let mut inflight_base = Vec::with_capacity(COALESCE_SHARDS);
        for _ in 0..COALESCE_SHARDS {
            inflight_base.push(Mutex::new(FxHashMap::default()));
        }
        let store = Arc::new(Self {
            config,
            counters: MemoCounters::new(),
            bit_dir: BitDir::new(),
            rope_dir: RopeDir::new(),
            x0_rope: Mutex::new(RopeRef::Id),
            del0_fwd_rope: Mutex::new(RopeRef::Id),
            inflight_base,
            max_live_l1_agents: AtomicUsize::new(0),
        });
        let mut dummy_stats = LocalL1Stats::default();
        let mut dummy_era = EraQueue::new();
        {
            let mut ctx = RopeCtx::new(&store, &mut dummy_stats, &mut dummy_era);
            let x0 = ctx.mk_bshift(0, 1, false);
            let d0 = ctx.mk_bshift(0, 1, true);
            *store.x0_rope.lock().unwrap() = x0;
            *store.del0_fwd_rope.lock().unwrap() = d0;
        }
        store
    }

    #[inline]
    pub fn x0_clone(&self) -> RopeRef {
        self.x0_rope.lock().unwrap().clone()
    }

    #[inline]
    pub fn del0_fwd_clone(&self) -> RopeRef {
        self.del0_fwd_rope.lock().unwrap().clone()
    }

    pub fn teardown_constants(&self, stats: &mut LocalL1Stats, era: &mut EraQueue) {
        let x0 = std::mem::replace(&mut *self.x0_rope.lock().unwrap(), RopeRef::Id);
        let d0 = std::mem::replace(&mut *self.del0_fwd_rope.lock().unwrap(), RopeRef::Id);
        era.push_rope_era(x0);
        era.push_rope_era(d0);
        era.drain(self, stats);
    }

    #[inline]
    pub fn record_agent_peak(&self, live: usize) {
        let mut cur = self.max_live_l1_agents.load(Ordering::Relaxed);
        while live > cur {
            match self.max_live_l1_agents.compare_exchange_weak(
                cur,
                live,
                Ordering::Relaxed,
                Ordering::Relaxed,
            ) {
                Ok(_) => break,
                Err(v) => cur = v,
            }
        }
    }
}

// =============================================================================
// Iterative Atomic `ERA` Reclamation Queue (`EraQueue`)
// =============================================================================

pub enum EraItem {
    Rope(Arc<RopeCell>),
    Bit(Arc<BitCell>),
}

pub struct EraQueue {
    pub items: VecDeque<EraItem>,
}

impl EraQueue {
    pub fn new() -> Self {
        Self {
            items: VecDeque::new(),
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.items.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    #[inline]
    pub fn push_rope_era(&mut self, r: RopeRef) {
        if let RopeRef::Cell(c) = r {
            self.items.push_back(EraItem::Rope(c));
        }
    }

    #[inline]
    pub fn push_bit_era(&mut self, b: BitRef) {
        if let BitRef::Cell(c) = b {
            self.items.push_back(EraItem::Bit(c));
        }
    }

    /// Execute ONE local `ERA` reclamation step. Returns true if an item was processed.
    #[inline]
    pub fn step_one(&mut self, store: &SharedL1Store, stats: &mut LocalL1Stats) -> bool {
        let item = match self.items.pop_front() {
            Some(it) => it,
            None => return false,
        };
        stats.l1_steps += 1;
        stats.era_steps += 1;
        match item {
            EraItem::Rope(arc) => {
                if let Some(mut cell) = Arc::into_inner(arc) {
                    cell.reclaimed = true;
                    store.rope_dir.remove_if_dead(cell.intern_key);
                    store.counters.on_rope_reclaim();
                    if let Some(l) = cell.left.take() {
                        self.push_rope_era(l);
                    }
                    if let Some(r) = cell.right.take() {
                        self.push_rope_era(r);
                    }
                    if let Some((_, b)) = cell.base_pt.take() {
                        self.push_bit_era(b);
                    }
                    if let Some(lock) = cell.memo_fwd.take() {
                        release_ztrie_map_bits(lock.into_inner().unwrap(), self);
                    }
                    if let Some(lock) = cell.memo_rev.take() {
                        release_ztrie_map_bits(lock.into_inner().unwrap(), self);
                    }
                }
            }
            EraItem::Bit(arc) => {
                if let Some(mut cell) = Arc::into_inner(arc) {
                    cell.reclaimed = true;
                    if let Some(key) = cell.intern_key {
                        store.bit_dir.remove_if_dead(key);
                    }
                    store.counters.on_bit_reclaim();
                    cell.eq_overlaps.take();
                    if let Some(b) = cell.base.take() {
                        self.push_bit_era(b);
                    }
                    if let Some(l) = cell.left.take() {
                        self.push_bit_era(l);
                    }
                    if let Some(r) = cell.right.take() {
                        self.push_bit_era(r);
                    }
                }
            }
        }
        true
    }

    #[inline]
    pub fn drain(&mut self, store: &SharedL1Store, stats: &mut LocalL1Stats) {
        while self.step_one(store, stats) {}
    }
}

impl EraBitSink for EraQueue {
    #[inline]
    fn push_bit_era(&mut self, b: BitRef) {
        EraQueue::push_bit_era(self, b);
    }
}

// =============================================================================
// RopeCtx: Rope Constructors + Thompson Forward Shift + Z-Trie Operations
// =============================================================================

pub struct RopeCtx<'a> {
    pub store: &'a SharedL1Store,
    pub stats: &'a mut LocalL1Stats,
    pub era: &'a mut EraQueue,
}

impl<'a> RopeCtx<'a> {
    #[inline]
    pub fn new(store: &'a SharedL1Store, stats: &'a mut LocalL1Stats, era: &'a mut EraQueue) -> Self {
        Self { store, stats, era }
    }

    #[inline]
    pub fn bits(&mut self) -> BitCtx<'_, EraQueue> {
        BitCtx {
            dir: &self.store.bit_dir,
            counters: &self.store.counters,
            stats: self.stats,
            era_push: self.era,
            enable_linear_move: self.store.config.enable_linear_move,
        }
    }

    #[inline]
    pub fn emit_era_rope(&mut self, r: RopeRef) {
        self.era.push_rope_era(r);
    }

    #[inline]
    pub fn emit_era_bit(&mut self, b: BitRef) {
        self.era.push_bit_era(b);
    }

    #[inline]
    pub fn release_rope_pass(&mut self, p: Pass<'_, RopeRef>) {
        if let Pass::Move(r) = p {
            self.emit_era_rope(r);
        }
    }

    #[inline]
    pub fn note_move_rope(&mut self, r: &RopeRef) {
        if !r.is_id() {
            if self.store.config.enable_linear_move {
                self.stats.linear_moves += 1;
            } else {
                self.emit_era_rope(r.clone());
            }
        }
    }

    #[inline]
    pub fn note_move_bit(&mut self, b: &BitRef) {
        if !b.is_const() {
            if self.store.config.enable_linear_move {
                self.stats.linear_moves += 1;
            } else {
                self.emit_era_bit(b.clone());
            }
        }
    }

    #[inline]
    pub fn take_rope_pass(&mut self, p: Pass<'_, RopeRef>) -> RopeRef {
        match p {
            Pass::Move(r) => {
                self.note_move_rope(&r);
                r
            }
            Pass::Share(r) => r.clone(),
        }
    }

    #[inline]
    pub fn bshifts_interact(b1: BShiftSummary, b2: BShiftSummary) -> bool {
        let (m1, _k1, tb1) = (b1.m, b1.k, b1.towards_b);
        let (m2, k2, tb2) = (b2.m, b2.k, b2.towards_b);
        if m1 == m2 {
            return true;
        }
        // T1 (F·F): m1 > m2
        if !tb1 && !tb2 && m1 > m2 {
            return true;
        }
        // T2 (T·T — Thompson Forward Shift): m1 >= m2 + k2 + 1
        if tb1 && tb2 && m1 >= m2 + k2 + 1 {
            return true;
        }
        // T3 (F·T): m1 >= m2 + k2 + 1
        if !tb1 && tb2 && m1 >= m2 + k2 + 1 {
            return true;
        }
        // T4' (T·F — Dual Thompson Shift): m1 >= m2 + 1
        if tb1 && !tb2 && m1 >= m2 + 1 {
            return true;
        }
        false
    }

    #[inline]
    fn alloc_rope_safe(
        &mut self,
        key: RopeInternKey,
        kind: RopeKind,
        lo: i64,
        ts: i64,
        sh: i64,
        depth: u32,
        unf: u64,
        m: i64,
        k: i64,
        towards_b: bool,
        exp: u128,
        left: Option<RopeRef>,
        right: Option<RopeRef>,
        l_bs: Option<BShiftSummary>,
        r_bs: Option<BShiftSummary>,
    ) -> RopeRef {
        if let Some(hit) = self.store.rope_dir.get(key) {
            if let Some(l) = left {
                self.emit_era_rope(l);
            }
            if let Some(r) = right {
                self.emit_era_rope(r);
            }
            return hit;
        }
        let uid = self.store.counters.next_rope_uid.fetch_add(1, Ordering::Relaxed);
        let cell = Arc::new(RopeCell {
            uid,
            kind,
            lo,
            ts,
            sh,
            depth,
            unfolded_len: unf,
            m,
            k,
            towards_b,
            exp,
            left,
            right,
            l_bs,
            r_bs,
            intern_key: key,
            base_pt: OnceLock::new(),
            memo_fwd: OnceLock::new(),
            memo_rev: OnceLock::new(),
            reclaimed: false,
        });
        let shard = &self.store.rope_dir.shards[key.shard_idx()];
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
                if let Some(l) = loser.left.take() {
                    self.emit_era_rope(l);
                }
                if let Some(r) = loser.right.take() {
                    self.emit_era_rope(r);
                }
            }
            return RopeRef::Cell(existing);
        }
        self.store.counters.on_rope_alloc();
        RopeRef::Cell(cell)
    }

    pub fn mk_bshift(&mut self, m: i64, k: i64, towards_b: bool) -> RopeRef {
        self.stats.l1_steps += 1;
        self.stats.ctor_steps += 1;
        if k <= 0 {
            return RopeRef::Id;
        }
        let (ts, sh) = if towards_b {
            (m + k + 1, -k)
        } else {
            (m + 1, k)
        };
        let bs = Some(BShiftSummary {
            m,
            k,
            towards_b,
            dist: 0,
        });
        self.alloc_rope_safe(
            RopeInternKey::BShift(m, k, towards_b),
            RopeKind::BShift,
            m,
            ts,
            sh,
            1,
            1,
            m,
            k,
            towards_b,
            1,
            None,
            None,
            bs,
            bs,
        )
    }

    pub fn mk_pow(&mut self, base: Pass<'_, RopeRef>, exp: u128) -> RopeRef {
        self.stats.l1_steps += 1;
        self.stats.ctor_steps += 1;
        if exp == 0 || base.as_ref().is_id() {
            self.release_rope_pass(base);
            return RopeRef::Id;
        }
        if exp == 1 {
            return self.take_rope_pass(base);
        }
        match base.as_ref().kind() {
            RopeKind::Id => {
                self.release_rope_pass(base);
                return RopeRef::Id;
            }
            RopeKind::BShift => {
                let c = base.as_ref().as_cell().unwrap();
                if let Some(nk) = (c.k as u128).checked_mul(exp).and_then(|v| i64::try_from(v).ok())
                {
                    let (bm, btb) = (c.m, c.towards_b);
                    self.release_rope_pass(base);
                    return self.mk_bshift(bm, nk, btb);
                }
            }
            RopeKind::Pow => {
                let (inner, ne) = {
                    let c = base.as_ref().as_cell().unwrap();
                    (c.left.as_ref().unwrap().clone(), c.exp.saturating_mul(exp))
                };
                self.release_rope_pass(base);
                return self.mk_pow(Pass::Move(inner), ne);
            }
            RopeKind::Rev => {
                let inner = base.as_ref().as_cell().unwrap().left.as_ref().unwrap().clone();
                self.release_rope_pass(base);
                let pw = self.mk_pow(Pass::Move(inner), exp);
                return self.mk_rev(Pass::Move(pw));
            }
            RopeKind::Lift => {
                let (inner, dm) = {
                    let c = base.as_ref().as_cell().unwrap();
                    (c.left.as_ref().unwrap().clone(), c.m)
                };
                self.release_rope_pass(base);
                let pw = self.mk_pow(Pass::Move(inner), exp);
                return self.mk_lift(Pass::Move(pw), dm);
            }
            RopeKind::Cat => {}
        }
        let br = base.as_ref();
        let exp_i64 = i64::try_from(exp).unwrap_or(INF);
        let sh = br.sh().saturating_mul(exp_i64);
        let ts = if br.sh() >= 0 {
            br.ts()
        } else {
            br.ts().saturating_add((exp_i64 - 1).saturating_mul(-br.sh()))
        };
        let unf = br.unfolded_len().saturating_mul(exp.min(UNF_CAP as u128) as u64).min(UNF_CAP);
        if exp > self.stats.max_pow_exp {
            self.stats.max_pow_exp = exp;
        }
        self.stats.pow_nodes_created += 1;
        let key = RopeInternKey::Pow(br.uid(), exp);
        let lo = br.lo();
        let depth = br.depth() + 1;
        let owned = self.take_rope_pass(base);
        self.alloc_rope_safe(
            key,
            RopeKind::Pow,
            lo,
            ts,
            sh,
            depth,
            unf,
            0,
            0,
            false,
            exp,
            Some(owned),
            None,
            None,
            None,
        )
    }

    pub fn mk_lift(&mut self, r: Pass<'_, RopeRef>, d: i64) -> RopeRef {
        if r.as_ref().is_id() || d <= 0 {
            return self.take_rope_pass(r);
        }
        self.stats.l1_steps += 1;
        self.stats.ctor_steps += 1;
        let rr = r.as_ref();
        if rr.kind() == RopeKind::BShift {
            let c = rr.as_cell().unwrap();
            let (m, k, tb) = (c.m + d, c.k, c.towards_b);
            self.release_rope_pass(r);
            return self.mk_bshift(m, k, tb);
        }
        if self.store.config.enable_thompson_shift && rr.kind() == RopeKind::Cat {
            let two_bs = {
                let c = rr.as_cell().unwrap();
                let lc = c.left.as_ref().unwrap();
                let rc = c.right.as_ref().unwrap();
                if lc.kind() == RopeKind::BShift && rc.kind() == RopeKind::BShift {
                    let l = lc.as_cell().unwrap();
                    let r2 = rc.as_cell().unwrap();
                    Some((l.m + d, l.k, l.towards_b, r2.m + d, r2.k, r2.towards_b))
                } else {
                    None
                }
            };
            if let Some((m1, k1, tb1, m2, k2, tb2)) = two_bs {
                self.release_rope_pass(r);
                let b1 = self.mk_bshift(m1, k1, tb1);
                let b2 = self.mk_bshift(m2, k2, tb2);
                return self.mk_cat(Pass::Move(b1), Pass::Move(b2), 0);
            }
        }
        if rr.kind() == RopeKind::Lift {
            let (ch, d2) = {
                let c = rr.as_cell().unwrap();
                (c.left.as_ref().unwrap().clone(), d + c.m)
            };
            self.release_rope_pass(r);
            return self.mk_lift(Pass::Move(ch), d2);
        }
        let mut l_bs = None;
        let mut r_bs = None;
        if self.store.config.enable_thompson_shift {
            let peelable = rr.kind() == RopeKind::Cat
                || (rr.kind() == RopeKind::Rev
                    && rr.as_cell().unwrap().left.as_ref().unwrap().kind() == RopeKind::Cat);
            if peelable {
                if let Some(lb) = rr.l_bs() {
                    l_bs = Some(BShiftSummary { m: lb.m + d, ..lb });
                }
                if let Some(rb) = rr.r_bs() {
                    r_bs = Some(BShiftSummary { m: rb.m + d, ..rb });
                }
            }
        }
        let key = RopeInternKey::Lift(rr.uid(), d);
        let lo = rr.lo() + d;
        let ts = rr.ts() + d;
        let sh = rr.sh();
        let depth = rr.depth() + 1;
        let unf = rr.unfolded_len();
        let owned = self.take_rope_pass(r);
        self.alloc_rope_safe(
            key,
            RopeKind::Lift,
            lo,
            ts,
            sh,
            depth,
            unf,
            d,
            0,
            false,
            1,
            Some(owned),
            None,
            l_bs,
            r_bs,
        )
    }

    pub fn mk_rev(&mut self, r: Pass<'_, RopeRef>) -> RopeRef {
        if r.as_ref().is_id() {
            self.release_rope_pass(r);
            return RopeRef::Id;
        }
        self.stats.l1_steps += 1;
        self.stats.ctor_steps += 1;
        let rr = r.as_ref();
        if rr.kind() == RopeKind::Rev {
            let inner = rr.as_cell().unwrap().left.as_ref().unwrap().clone();
            self.release_rope_pass(r);
            return inner;
        }
        if rr.kind() == RopeKind::BShift {
            let c = rr.as_cell().unwrap();
            let (m, k, tb) = (c.m, c.k, !c.towards_b);
            self.release_rope_pass(r);
            return self.mk_bshift(m, k, tb);
        }
        if self.store.config.enable_thompson_shift && rr.kind() == RopeKind::Cat {
            let two_bs = {
                let c = rr.as_cell().unwrap();
                let lc = c.left.as_ref().unwrap();
                let rc = c.right.as_ref().unwrap();
                if lc.kind() == RopeKind::BShift && rc.kind() == RopeKind::BShift {
                    let l = lc.as_cell().unwrap();
                    let r2 = rc.as_cell().unwrap();
                    Some((r2.m, r2.k, !r2.towards_b, l.m, l.k, !l.towards_b))
                } else {
                    None
                }
            };
            if let Some((m1, k1, tb1, m2, k2, tb2)) = two_bs {
                self.release_rope_pass(r);
                let b1 = self.mk_bshift(m1, k1, tb1);
                let b2 = self.mk_bshift(m2, k2, tb2);
                return self.mk_cat(Pass::Move(b1), Pass::Move(b2), 0);
            }
        }
        if rr.kind() == RopeKind::Lift {
            let (inner, dm) = {
                let c = rr.as_cell().unwrap();
                (c.left.as_ref().unwrap().clone(), c.m)
            };
            self.release_rope_pass(r);
            let rl = self.mk_rev(Pass::Move(inner));
            return self.mk_lift(Pass::Move(rl), dm);
        }
        let mut l_bs = None;
        let mut r_bs = None;
        if self.store.config.enable_thompson_shift && rr.kind() == RopeKind::Cat {
            if let Some(rb) = rr.r_bs() {
                l_bs = Some(BShiftSummary {
                    towards_b: !rb.towards_b,
                    ..rb
                });
            }
            if let Some(lb) = rr.l_bs() {
                r_bs = Some(BShiftSummary {
                    towards_b: !lb.towards_b,
                    ..lb
                });
            }
        }
        let key = RopeInternKey::Rev(rr.uid());
        let lo = rr.lo();
        let ts = rr.ts() + rr.sh();
        let sh = -rr.sh();
        let depth = rr.depth() + 1;
        let unf = rr.unfolded_len();
        let owned = self.take_rope_pass(r);
        self.alloc_rope_safe(
            key,
            RopeKind::Rev,
            lo,
            ts,
            sh,
            depth,
            unf,
            0,
            0,
            false,
            1,
            Some(owned),
            None,
            l_bs,
            r_bs,
        )
    }

    pub fn is_mirror(mut a: &RopeRef, mut b: &RopeRef) -> bool {
        if a.is_id() || b.is_id() {
            return false;
        }
        while a.kind() == RopeKind::Lift && b.kind() == RopeKind::Lift {
            let ac = a.as_cell().unwrap();
            let bc = b.as_cell().unwrap();
            if ac.m != bc.m {
                break;
            }
            a = ac.left.as_ref().unwrap();
            b = bc.left.as_ref().unwrap();
        }
        if a.kind() == RopeKind::Rev && a.as_cell().unwrap().left.as_ref().unwrap().ptr_eq(b) {
            return true;
        }
        if b.kind() == RopeKind::Rev && b.as_cell().unwrap().left.as_ref().unwrap().ptr_eq(a) {
            return true;
        }
        if a.kind() == RopeKind::BShift && b.kind() == RopeKind::BShift {
            let ac = a.as_cell().unwrap();
            let bc = b.as_cell().unwrap();
            return ac.towards_b != bc.towards_b && ac.m == bc.m && ac.k == bc.k;
        }
        if a.kind() == RopeKind::Pow && b.kind() == RopeKind::Pow {
            let ac = a.as_cell().unwrap();
            let bc = b.as_cell().unwrap();
            if ac.exp == bc.exp {
                return Self::is_mirror(ac.left.as_ref().unwrap(), bc.left.as_ref().unwrap());
            }
        }
        false
    }

    fn mk_cat_raw(&mut self, a: Pass<'_, RopeRef>, b: Pass<'_, RopeRef>) -> RopeRef {
        self.stats.l1_steps += 1;
        self.stats.ctor_steps += 1;
        if a.as_ref().is_id() {
            self.release_rope_pass(a);
            return self.take_rope_pass(b);
        }
        if b.as_ref().is_id() {
            self.release_rope_pass(b);
            return self.take_rope_pass(a);
        }
        let ar = a.as_ref();
        let br = b.as_ref();
        let dep = ar.depth().max(br.depth()) + 1;
        let unf = ar.unfolded_len().saturating_add(br.unfolded_len()).min(UNF_CAP);
        let l_bs = ar.l_bs().and_then(|lb| {
            if lb.dist + 1 <= BS_SEAM_MAX_DIST {
                Some(BShiftSummary {
                    dist: lb.dist + 1,
                    ..lb
                })
            } else {
                None
            }
        });
        let r_bs = br.r_bs().and_then(|rb| {
            if rb.dist + 1 <= BS_SEAM_MAX_DIST {
                Some(BShiftSummary {
                    dist: rb.dist + 1,
                    ..rb
                })
            } else {
                None
            }
        });
        let key = RopeInternKey::Cat(ar.uid(), br.uid());
        let lo = ar.lo().min(br.lo());
        let ts = ar.ts().max(br.ts() - ar.sh());
        let sh = ar.sh() + br.sh();
        let oa = self.take_rope_pass(a);
        let ob = self.take_rope_pass(b);
        self.alloc_rope_safe(
            key,
            RopeKind::Cat,
            lo,
            ts,
            sh,
            dep,
            unf,
            0,
            0,
            false,
            1,
            Some(oa),
            Some(ob),
            l_bs,
            r_bs,
        )
    }

    #[inline]
    fn eff_depth(mut r: &RopeRef) -> u32 {
        while matches!(r.kind(), RopeKind::Rev | RopeKind::Lift) {
            r = r.as_cell().unwrap().left.as_ref().unwrap();
        }
        r.depth()
    }

    /// Returns `Some((left_part, right_part))` as NEW owned handles (`must ERA` if unused).
    fn peel_cat(&mut self, r: &RopeRef) -> Option<(RopeRef, RopeRef)> {
        match r.kind() {
            RopeKind::Cat => {
                let c = r.as_cell().unwrap();
                Some((
                    c.left.as_ref().unwrap().clone(),
                    c.right.as_ref().unwrap().clone(),
                ))
            }
            RopeKind::Rev => {
                let inner = r.as_cell().unwrap().left.as_ref().unwrap();
                if inner.kind() == RopeKind::Cat {
                    let ic = inner.as_cell().unwrap();
                    let l = self.mk_rev(Pass::Share(ic.right.as_ref().unwrap()));
                    let r2 = self.mk_rev(Pass::Share(ic.left.as_ref().unwrap()));
                    return Some((l, r2));
                }
                None
            }
            RopeKind::Lift => {
                let c = r.as_cell().unwrap();
                let dm = c.m;
                let inner = c.left.as_ref().unwrap();
                if inner.kind() == RopeKind::Cat {
                    let ic = inner.as_cell().unwrap();
                    let l = self.mk_lift(Pass::Share(ic.left.as_ref().unwrap()), dm);
                    let r2 = self.mk_lift(Pass::Share(ic.right.as_ref().unwrap()), dm);
                    return Some((l, r2));
                }
                if inner.kind() == RopeKind::Rev {
                    let inn2 = inner.as_cell().unwrap().left.as_ref().unwrap();
                    if inn2.kind() == RopeKind::Cat {
                        let ic = inn2.as_cell().unwrap();
                        let rr = self.mk_rev(Pass::Share(ic.right.as_ref().unwrap()));
                        let rl = self.mk_rev(Pass::Share(ic.left.as_ref().unwrap()));
                        let l = self.mk_lift(Pass::Move(rr), dm);
                        let r2 = self.mk_lift(Pass::Move(rl), dm);
                        return Some((l, r2));
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn split_linear(&mut self, r: &RopeRef) -> Option<(RopeRef, RopeRef)> {
        let d = Self::eff_depth(r).max(1) as u64;
        if r.unfolded_len() > 4 * d {
            return None;
        }
        self.peel_cat(r)
    }

    #[inline]
    fn decompose_pow(r: &RopeRef) -> (&RopeRef, u128) {
        if r.kind() == RopeKind::Pow {
            let c = r.as_cell().unwrap();
            (c.left.as_ref().unwrap(), c.exp)
        } else {
            (r, 1)
        }
    }

    pub fn mk_cat(&mut self, a: Pass<'_, RopeRef>, b: Pass<'_, RopeRef>, cancel_depth: u8) -> RopeRef {
        if a.as_ref().is_id() {
            self.release_rope_pass(a);
            return self.take_rope_pass(b);
        }
        if b.as_ref().is_id() {
            self.release_rope_pass(b);
            return self.take_rope_pass(a);
        }
        self.stats.l1_steps += 1;
        self.stats.ctor_steps += 1;

        if Self::is_mirror(a.as_ref(), b.as_ref()) {
            self.stats.mirror_cancels += 1;
            self.release_rope_pass(a);
            self.release_rope_pass(b);
            return RopeRef::Id;
        }

        // Direct BShift · BShift merge, cancel, and canonical Thompson Forward Shift {T1, T2, T3, T4'}
        if a.as_ref().kind() == RopeKind::BShift && b.as_ref().kind() == RopeKind::BShift {
            let (m1, k1, tb1, m2, k2, tb2) = {
                let ac = a.as_ref().as_cell().unwrap();
                let bc = b.as_ref().as_cell().unwrap();
                (ac.m, ac.k, ac.towards_b, bc.m, bc.k, bc.towards_b)
            };
            if m1 == m2 {
                self.release_rope_pass(a);
                self.release_rope_pass(b);
                if tb1 == tb2 {
                    return self.mk_bshift(m1, k1 + k2, tb1);
                }
                if k1 > k2 {
                    return self.mk_bshift(m1, k1 - k2, tb1);
                }
                if k2 > k1 {
                    return self.mk_bshift(m2, k2 - k1, tb2);
                }
                self.stats.mirror_cancels += 1;
                return RopeRef::Id;
            }
            if self.store.config.enable_thompson_shift {
                // T1 (F·F): m1 > m2 -> B(m2, k2, F) · B(m1 + k2, k1, F)
                if !tb1 && !tb2 && m1 > m2 {
                    self.stats.thompson_shifts += 1;
                    self.release_rope_pass(a);
                    let br = self.mk_bshift(m1 + k2, k1, false);
                    return self.mk_cat_raw(b, Pass::Move(br));
                }
                // T2 (T·T — Thompson Forward Shift): m1 >= m2 + k2 + 1
                if tb1 && tb2 && m1 >= m2 + k2 + 1 {
                    self.stats.thompson_shifts += 1;
                    self.release_rope_pass(a);
                    let br = self.mk_bshift(m1 - k2, k1, true);
                    return self.mk_cat_raw(b, Pass::Move(br));
                }
                // T3 (F·T): m1 >= m2 + k2 + 1
                if !tb1 && tb2 && m1 >= m2 + k2 + 1 {
                    self.stats.thompson_shifts += 1;
                    self.release_rope_pass(a);
                    let br = self.mk_bshift(m1 - k2, k1, false);
                    return self.mk_cat_raw(b, Pass::Move(br));
                }
                // T4' (T·F — Dual Thompson Shift): m1 >= m2 + 1
                if tb1 && !tb2 && m1 >= m2 + 1 {
                    self.stats.thompson_shifts += 1;
                    self.release_rope_pass(a);
                    let br = self.mk_bshift(m1 + k2, k1, true);
                    return self.mk_cat_raw(b, Pass::Move(br));
                }
            }
        }

        // Canonical `Lift · BShift -> BShift · Lift` scoped to small local words (`unfolded_len <= 4`)
        if self.store.config.enable_thompson_shift
            && a.as_ref().kind() == RopeKind::Lift
            && b.as_ref().kind() == RopeKind::BShift
            && a.as_ref().unfolded_len() <= 4
        {
            let shift_info = {
                let ac = a.as_ref().as_cell().unwrap();
                let bc = b.as_ref().as_cell().unwrap();
                let d1 = ac.m;
                let (m2, k2, tb2) = (bc.m, bc.k, bc.towards_b);
                if !tb2 && d1 >= m2 + 1 {
                    Some((ac.left.as_ref().unwrap().clone(), d1 + k2))
                } else if tb2 && d1 >= m2 + k2 + 1 {
                    Some((ac.left.as_ref().unwrap().clone(), d1 - k2))
                } else {
                    None
                }
            };
            if let Some((al, new_d)) = shift_info {
                self.stats.thompson_lift_transports += 1;
                self.release_rope_pass(a);
                let lifted = self.mk_lift(Pass::Move(al), new_d);
                return self.mk_cat(b, Pass::Move(lifted), cancel_depth + 1);
            }
        }

        // `Lift · Lift` fusion scoped to small local words (`unfolded_len <= 4`)
        if self.store.config.enable_thompson_shift
            && a.as_ref().kind() == RopeKind::Lift
            && b.as_ref().kind() == RopeKind::Lift
            && a.as_ref().unfolded_len() <= 4
            && b.as_ref().unfolded_len() <= 4
        {
            let (al, d1, bl, d2) = {
                let ac = a.as_ref().as_cell().unwrap();
                let bc = b.as_ref().as_cell().unwrap();
                (
                    ac.left.as_ref().unwrap().clone(),
                    ac.m,
                    bc.left.as_ref().unwrap().clone(),
                    bc.m,
                )
            };
            self.stats.thompson_lift_transports += 1;
            self.release_rope_pass(a);
            self.release_rope_pass(b);
            if d1 == d2 {
                let inner = self.mk_cat(Pass::Move(al), Pass::Move(bl), cancel_depth + 1);
                return self.mk_lift(Pass::Move(inner), d1);
            }
            if d1 > d2 {
                let la = self.mk_lift(Pass::Move(al), d1 - d2);
                let inner = self.mk_cat(Pass::Move(la), Pass::Move(bl), cancel_depth + 1);
                return self.mk_lift(Pass::Move(inner), d2);
            }
            let lb = self.mk_lift(Pass::Move(bl), d2 - d1);
            let inner = self.mk_cat(Pass::Move(al), Pass::Move(lb), cancel_depth + 1);
            return self.mk_lift(Pass::Move(inner), d1);
        }

        // Pow folding & mirror cancellation
        if self.store.config.enable_pow {
            let pow_action = {
                let (ba, ea) = Self::decompose_pow(a.as_ref());
                let (bb, eb) = Self::decompose_pow(b.as_ref());
                if ba.ptr_eq(bb) {
                    Some((ba.clone(), ea.saturating_add(eb), false))
                } else if Self::is_mirror(ba, bb) {
                    if ea == eb {
                        Some((RopeRef::Id, 0, true))
                    } else if ea > eb {
                        Some((ba.clone(), ea - eb, true))
                    } else {
                        Some((bb.clone(), eb - ea, true))
                    }
                } else {
                    None
                }
            };
            if let Some((base_c, ne, is_mirror)) = pow_action {
                if is_mirror {
                    self.stats.mirror_cancels += 1;
                }
                self.release_rope_pass(a);
                self.release_rope_pass(b);
                if ne == 0 {
                    return RopeRef::Id;
                }
                return self.mk_pow(Pass::Move(base_c), ne);
            }
        }

        // Seam cancellation + Thompson Forward Shift boundary peeling
        if self.store.config.enable_boundary_cancel && cancel_depth < 8 {
            let pa = self.peel_cat(a.as_ref());
            let pb = self.peel_cat(b.as_ref());
            let small_seam = self.store.config.enable_thompson_shift
                && a.as_ref().unfolded_len() <= 4
                && b.as_ref().unfolded_len() <= 4;
            let mut res: Option<RopeRef> = None;

            if let Some((ref al, ref ar)) = pa {
                let b_ref = b.as_ref();
                if Self::is_mirror(ar, b_ref) {
                    self.stats.boundary_cancels += 1;
                    res = Some(al.clone());
                } else if (ar.kind() == RopeKind::BShift
                    && b_ref.kind() == RopeKind::BShift
                    && ar.as_cell().unwrap().m == b_ref.as_cell().unwrap().m)
                    || (small_seam
                        && b_ref.kind() == RopeKind::BShift
                        && a.as_ref().r_bs().is_some()
                        && b_ref.l_bs().is_some()
                        && Self::bshifts_interact(a.as_ref().r_bs().unwrap(), b_ref.l_bs().unwrap()))
                {
                    self.stats.boundary_cancels += 1;
                    let mid = self.mk_cat(Pass::Share(ar), Pass::Share(b_ref), cancel_depth + 1);
                    res = Some(self.mk_cat(Pass::Share(al), Pass::Move(mid), cancel_depth + 1));
                } else if self.store.config.enable_pow {
                    let (bar, ear) = Self::decompose_pow(ar);
                    let (bb, eb) = Self::decompose_pow(b_ref);
                    if bar.ptr_eq(bb) {
                        let pw = self.mk_pow(Pass::Share(bar), ear.saturating_add(eb));
                        res = Some(self.mk_cat(Pass::Share(al), Pass::Move(pw), cancel_depth + 1));
                    } else if Self::is_mirror(bar, bb) {
                        self.stats.boundary_cancels += 1;
                        if ear == eb {
                            res = Some(al.clone());
                        } else {
                            let rem = if ear > eb {
                                self.mk_pow(Pass::Share(bar), ear - eb)
                            } else {
                                self.mk_pow(Pass::Share(bb), eb - ear)
                            };
                            res = Some(self.mk_cat(Pass::Share(al), Pass::Move(rem), cancel_depth + 1));
                        }
                    }
                }
            }

            if res.is_none() {
                if let Some((ref bl, ref br)) = pb {
                    let a_ref = a.as_ref();
                    if Self::is_mirror(a_ref, bl) {
                        self.stats.boundary_cancels += 1;
                        res = Some(br.clone());
                    } else if (a_ref.kind() == RopeKind::BShift
                        && bl.kind() == RopeKind::BShift
                        && a_ref.as_cell().unwrap().m == bl.as_cell().unwrap().m)
                        || (small_seam
                            && a_ref.kind() == RopeKind::BShift
                            && a_ref.r_bs().is_some()
                            && b.as_ref().l_bs().is_some()
                            && Self::bshifts_interact(a_ref.r_bs().unwrap(), b.as_ref().l_bs().unwrap()))
                    {
                        self.stats.boundary_cancels += 1;
                        let mid = self.mk_cat(Pass::Share(a_ref), Pass::Share(bl), cancel_depth + 1);
                        res = Some(self.mk_cat(Pass::Move(mid), Pass::Share(br), cancel_depth + 1));
                    } else if self.store.config.enable_pow {
                        let (ba, ea) = Self::decompose_pow(a_ref);
                        let (bbl, ebl) = Self::decompose_pow(bl);
                        if ba.ptr_eq(bbl) {
                            let pw = self.mk_pow(Pass::Share(ba), ea.saturating_add(ebl));
                            res = Some(self.mk_cat(Pass::Move(pw), Pass::Share(br), cancel_depth + 1));
                        } else if Self::is_mirror(ba, bbl) {
                            self.stats.boundary_cancels += 1;
                            if ea == ebl {
                                res = Some(br.clone());
                            } else {
                                let rem = if ea > ebl {
                                    self.mk_pow(Pass::Share(ba), ea - ebl)
                                } else {
                                    self.mk_pow(Pass::Share(bbl), ebl - ea)
                                };
                                res = Some(self.mk_cat(Pass::Move(rem), Pass::Share(br), cancel_depth + 1));
                            }
                        }
                    }
                }
            }

            if res.is_none() {
                if let (Some((ref al, ref ar)), Some((ref bl, ref br))) = (&pa, &pb) {
                    if Self::is_mirror(ar, bl) {
                        self.stats.boundary_cancels += 1;
                        res = Some(self.mk_cat(Pass::Share(al), Pass::Share(br), cancel_depth + 1));
                    } else if (ar.kind() == RopeKind::BShift
                        && bl.kind() == RopeKind::BShift
                        && ar.as_cell().unwrap().m == bl.as_cell().unwrap().m)
                        || (small_seam
                            && a.as_ref().r_bs().is_some()
                            && b.as_ref().l_bs().is_some()
                            && Self::bshifts_interact(
                                a.as_ref().r_bs().unwrap(),
                                b.as_ref().l_bs().unwrap(),
                            ))
                    {
                        self.stats.boundary_cancels += 1;
                        let mid = self.mk_cat(Pass::Share(ar), Pass::Share(bl), cancel_depth + 1);
                        let lhs = self.mk_cat(Pass::Share(al), Pass::Move(mid), cancel_depth + 1);
                        res = Some(self.mk_cat(Pass::Move(lhs), Pass::Share(br), cancel_depth + 1));
                    }
                }
            }

            if let Some((al, ar)) = pa {
                self.emit_era_rope(al);
                self.emit_era_rope(ar);
            }
            if let Some((bl, br)) = pb {
                self.emit_era_rope(bl);
                self.emit_era_rope(br);
            }
            if let Some(r_out) = res {
                self.release_rope_pass(a);
                self.release_rope_pass(b);
                return r_out;
            }
        }

        // DAG-safe AVL balancing
        if self.store.config.enable_dag_safe_avl && cancel_depth == 0 {
            let da = Self::eff_depth(a.as_ref());
            let db = Self::eff_depth(b.as_ref());
            if da > db + 1 {
                if let Some((al, ar)) = self.split_linear(a.as_ref()) {
                    let nr = self.mk_cat(Pass::Move(ar), b, cancel_depth + 1);
                    if Self::eff_depth(&nr) > Self::eff_depth(&al) + 1 {
                        if let Some((nrl, nrr)) = self.split_linear(&nr) {
                            let t = self.mk_cat_raw(Pass::Move(al), Pass::Move(nrl));
                            let res = self.mk_cat_raw(Pass::Move(t), Pass::Move(nrr));
                            self.emit_era_rope(nr);
                            self.release_rope_pass(a);
                            return res;
                        }
                    }
                    let res = self.mk_cat_raw(Pass::Move(al), Pass::Move(nr));
                    self.release_rope_pass(a);
                    return res;
                }
            }
            if db > da + 1 {
                if let Some((bl, br)) = self.split_linear(b.as_ref()) {
                    let nl = self.mk_cat(a, Pass::Move(bl), cancel_depth + 1);
                    if Self::eff_depth(&nl) > Self::eff_depth(&br) + 1 {
                        if let Some((nll, nlr)) = self.split_linear(&nl) {
                            let t = self.mk_cat_raw(Pass::Move(nlr), Pass::Move(br));
                            let res = self.mk_cat_raw(Pass::Move(nll), Pass::Move(t));
                            self.emit_era_rope(nl);
                            self.release_rope_pass(b);
                            return res;
                        }
                    }
                    let res = self.mk_cat_raw(Pass::Move(nl), Pass::Move(br));
                    self.release_rope_pass(b);
                    return res;
                }
            }
        }

        self.mk_cat_raw(a, b)
    }

    // =========================================================================
    // Cursor-Based Zero-Slicing Z-Trie Lookup & `TransportLCP` Insert
    // =========================================================================

    pub fn ztrie_lookup(
        &mut self,
        memo: &ZTrieMap,
        s: i64,
        stk: &BitRef,
    ) -> Option<(i64, BitRef, BitRef, U256)> {
        self.stats.l1_steps += 1;
        self.stats.memo_lookup_steps += 1;
        let mut node = memo.get(&s)?;
        let mut pos = U256::ZERO;
        let stk_len = stk.length();
        loop {
            self.stats.l1_steps += 1;
            self.stats.memo_lookup_steps += 1;
            let e = node.edge();
            let el = e.length();
            let mut cur_len = stk_len - pos;
            if !el.is_zero() {
                if cur_len >= el {
                    if !self.bits().transport_range_sync(e, U256::ZERO, stk, pos, el) {
                        return None;
                    }
                    pos = pos + el;
                    cur_len = cur_len - el;
                } else {
                    if e.trail_ones() < el - cur_len
                        || (!cur_len.is_zero()
                            && !self.bits().transport_range_sync(e, U256::ZERO, stk, pos, cur_len))
                    {
                        return None;
                    }
                    pos = stk_len;
                    cur_len = U256::ZERO;
                }
            }
            match node {
                ZNode::Leaf {
                    s_out,
                    push,
                    full_pop,
                    ..
                } => {
                    self.stats.memo_ztrie_hits += 1;
                    return Some((*s_out, push.clone(), full_pop.clone(), pos));
                }
                ZNode::Branch {
                    children, zleaf, ..
                } => {
                    let lz = self.bits().bit_lead_zeros_at(stk, pos, cur_len);
                    if let Some(zl) = zleaf {
                        if lz >= zl.lz {
                            self.stats.memo_ztrie_hits += 1;
                            return Some((zl.s_out, zl.push.clone(), zl.full_pop.clone(), pos + zl.lz));
                        }
                    }
                    let nxt = children.get(&lz)?;
                    if lz == cur_len {
                        pos = stk_len;
                    } else {
                        pos = pos + lz + U256::ONE;
                    }
                    node = nxt;
                }
            }
        }
    }

    pub fn ztrie_insert(
        &mut self,
        memo: &mut ZTrieMap,
        s: i64,
        full_pop: &BitRef,
        s_out: i64,
        push: &BitRef,
    ) {
        self.stats.l1_steps += 1;
        self.stats.memo_write_steps += 1;
        if !memo.contains_key(&s) {
            memo.insert(
                s,
                ZNode::Leaf {
                    edge: full_pop.clone(),
                    s_out,
                    push: push.clone(),
                    full_pop: full_pop.clone(),
                },
            );
            return;
        }
        let mut node = memo.get_mut(&s).unwrap();
        let mut pos = U256::ZERO;
        let fp_len = full_pop.length();

        loop {
            self.stats.l1_steps += 1;
            self.stats.memo_write_steps += 1;
            let el = node.edge().length();
            let mut rem_len = fp_len - pos;
            let lim = el.min(rem_len);
            let lcp_len = if lim.is_zero() {
                U256::ZERO
            } else {
                self.bits()
                    .transport_lcp_sync(node.edge(), U256::ZERO, full_pop, pos, lim)
            };
            if lcp_len < el {
                if lcp_len == rem_len {
                    let rem_cell = self.bits().bit_drop(Pass::Share(full_pop), pos);
                    let old = std::mem::replace(
                        node,
                        ZNode::Leaf {
                            edge: rem_cell,
                            s_out,
                            push: push.clone(),
                            full_pop: full_pop.clone(),
                        },
                    );
                    release_znode_bits(old, self.era);
                    return;
                }
                let tz = self.bits().bit_trail_zeros_at(node.edge(), lcp_len);
                let cut = lcp_len - tz;
                let common = self.bits().bit_take(Pass::Share(node.edge()), cut);
                let oz = self.bits().bit_lead_zeros_at(node.edge(), cut, el - cut);
                let nz = self
                    .bits()
                    .bit_lead_zeros_at(full_pop, pos + cut, rem_len - cut);
                let mut zmap: FxHashMap<U256, ZNode> = FxHashMap::default();
                let mut zleaf: Option<ZLeaf> = None;

                let old_edge = node.edge().clone();
                let placeholder = ZNode::Leaf {
                    edge: BitRef::Empty,
                    s_out: 0,
                    push: BitRef::Empty,
                    full_pop: BitRef::Empty,
                };
                let mut old_node = std::mem::replace(node, placeholder);
                if oz == el - cut {
                    match old_node {
                        ZNode::Leaf {
                            edge,
                            s_out: os,
                            push: op,
                            full_pop: ofp,
                        } => {
                            self.emit_era_bit(edge);
                            zleaf = Some(ZLeaf {
                                lz: oz,
                                s_out: os,
                                push: op,
                                full_pop: ofp,
                            });
                        }
                        ZNode::Branch { .. } => {
                            release_znode_bits(old_node, self.era);
                        }
                    }
                } else {
                    let new_edge = self
                        .bits()
                        .bit_drop(Pass::Share(&old_edge), cut + oz + U256::ONE);
                    let prev_e = old_node.set_edge(new_edge);
                    self.emit_era_bit(prev_e);
                    zmap.insert(oz, old_node);
                }
                self.emit_era_bit(old_edge);

                if nz == rem_len - cut {
                    if let Some(prev_zl) = zleaf.take() {
                        self.emit_era_bit(prev_zl.push);
                        self.emit_era_bit(prev_zl.full_pop);
                    }
                    zleaf = Some(ZLeaf {
                        lz: nz,
                        s_out,
                        push: push.clone(),
                        full_pop: full_pop.clone(),
                    });
                } else {
                    let ne = self
                        .bits()
                        .bit_drop(Pass::Share(full_pop), pos + cut + nz + U256::ONE);
                    zmap.insert(
                        nz,
                        ZNode::Leaf {
                            edge: ne,
                            s_out,
                            push: push.clone(),
                            full_pop: full_pop.clone(),
                        },
                    );
                }
                *node = ZNode::Branch {
                    edge: common,
                    children: zmap,
                    zleaf,
                };
                return;
            }

            if matches!(node, ZNode::Leaf { .. }) {
                return;
            }

            pos = pos + el;
            rem_len = rem_len - el;
            if rem_len.is_zero() {
                let e_keep = node.edge().clone();
                let old = std::mem::replace(
                    node,
                    ZNode::Leaf {
                        edge: e_keep,
                        s_out,
                        push: push.clone(),
                        full_pop: full_pop.clone(),
                    },
                );
                release_znode_bits(old, self.era);
                return;
            }
            let lz = self.bits().bit_lead_zeros_at(full_pop, pos, rem_len);
            if lz == rem_len {
                if let ZNode::Branch { zleaf, .. } = node {
                    if zleaf.is_none() {
                        *zleaf = Some(ZLeaf {
                            lz,
                            s_out,
                            push: push.clone(),
                            full_pop: full_pop.clone(),
                        });
                    }
                }
                return;
            }
            pos = pos + lz + U256::ONE;
            let has_child = match node {
                ZNode::Branch { children, .. } => children.contains_key(&lz),
                ZNode::Leaf { .. } => unreachable!(),
            };
            if !has_child {
                let ne = self.bits().bit_drop(Pass::Share(full_pop), pos);
                if let ZNode::Branch { children, .. } = node {
                    children.insert(
                        lz,
                        ZNode::Leaf {
                            edge: ne,
                            s_out,
                            push: push.clone(),
                            full_pop: full_pop.clone(),
                        },
                    );
                }
                return;
            }
            node = match node {
                ZNode::Branch { children, .. } => children.get_mut(&lz).unwrap(),
                ZNode::Leaf { .. } => unreachable!(),
            };
        }
    }

    pub fn compose_tuples(
        &mut self,
        t1: (i64, BitRef, BitRef, BitRef),
        t2: (i64, BitRef, BitRef, BitRef),
    ) -> (i64, BitRef, BitRef, BitRef) {
        let (_, p1, pop1, rem1) = t1;
        let (s2, p2, pop2, rem2) = t2;
        let l1 = p1.length();
        let l2 = pop2.length();
        if l2 <= l1 {
            let tot_push = if l2.is_zero() {
                if p2.is_empty() {
                    p1
                } else if p1.is_empty() {
                    p2
                } else {
                    self.bits().bit_cat(Pass::Move(p2), Pass::Move(p1))
                }
            } else if l2 == l1 {
                self.emit_era_bit(p1);
                self.note_move_bit(&p2);
                p2
            } else {
                let dp = self.bits().bit_drop(Pass::Move(p1), l2);
                if p2.is_empty() {
                    dp
                } else {
                    self.bits().bit_cat(Pass::Move(p2), Pass::Move(dp))
                }
            };
            self.note_move_bit(&pop1);
            self.note_move_bit(&rem1);
            self.emit_era_bit(pop2);
            self.emit_era_bit(rem2);
            (s2, tot_push, pop1, rem1)
        } else {
            self.note_move_bit(&p2);
            self.note_move_bit(&rem2);
            let tot_pop = if l1.is_zero() {
                if pop1.is_empty() {
                    pop2
                } else {
                    self.bits().bit_cat(Pass::Move(pop1), Pass::Move(pop2))
                }
            } else {
                let dp = self.bits().bit_drop(Pass::Move(pop2), l1);
                if pop1.is_empty() {
                    dp
                } else {
                    self.bits().bit_cat(Pass::Move(pop1), Pass::Move(dp))
                }
            };
            self.emit_era_bit(p1);
            self.emit_era_bit(rem1);
            (s2, p2, tot_pop, rem2)
        }
    }
}

// =============================================================================
// Layer-1 Explicit First-Order Agent Machine (`L1Net1T`, Deterministic 1T)
// =============================================================================

pub enum L1AgentKind {
    QueryPair {
        p_ja: RopeRef,
        p_b: RopeRef,
        wait_id: u32,
    },
    PairMid {
        p_b: RopeRef,
        wait_id: u32,
        pt_a: Option<(i64, BitRef)>,
    },
    PairJoin {
        pt_a: (i64, BitRef),
        wait_id: u32,
        pt_b: Option<(i64, BitRef)>,
    },
    PairTransportDone {
        b_a: BitRef,
        b_b: BitRef,
        wait_id: u32,
        ok: Option<bool>,
    },
    QueryBeta {
        w_ab: RopeRef,
        wait_id: u32,
    },
    BetaJoin {
        wait_id: u32,
        pt: Option<(i64, BitRef)>,
    },
    EvalBase {
        rope: RopeRef,
        cont_id: usize,
    },
    MemoBaseWrite {
        rope: RopeRef,
        res: Option<(i64, BitRef, BitRef, BitRef)>,
    },
    MemoBaseWriteSingle {
        rope: RopeRef,
        cont_id: usize,
        res: Option<(i64, BitRef, BitRef, BitRef)>,
    },
    SyncSink {
        pinned_rope: RopeRef,
        res: Option<(i64, BitRef, BitRef, BitRef)>,
    },
    BBoxTest {
        rope: RopeRef,
        rev: bool,
        s: i64,
        stk: BitRef,
        cont_id: usize,
    },
    LiftOut {
        dm: i64,
        cont_id: usize,
        res: Option<(i64, BitRef, BitRef, BitRef)>,
    },
    DpdaS1 {
        m: i64,
        bk: i64,
        r: i64,
        stk: BitRef,
        cont_id: usize,
    },
    DpdaS0Emit {
        m: i64,
        rem_zeros: i64,
        stk: BitRef,
        cont_id: usize,
    },
    DpdaS0 {
        m: i64,
        bk: i64,
        eff_bwd: bool,
        stk: BitRef,
        cont_id: usize,
    },
    MemoLookup {
        rope: RopeRef,
        rev: bool,
        s: i64,
        stk: BitRef,
        cont_id: usize,
    },
    CatMid {
        u2: RopeRef,
        r2: bool,
        cont_id: usize,
        t1: Option<(i64, BitRef, BitRef, BitRef)>,
    },
    ComposeJoin {
        t1: (i64, BitRef, BitRef, BitRef),
        cont_id: usize,
        t2: Option<(i64, BitRef, BitRef, BitRef)>,
    },
    MemoWrite {
        rope: RopeRef,
        rev: bool,
        s: i64,
        cont_id: usize,
        res: Option<(i64, BitRef, BitRef, BitRef)>,
    },
    OrbJumpInit {
        base: RopeRef,
        rev: bool,
        exp: u128,
        s: i64,
        stk: BitRef,
        cont_id: usize,
    },
    OrbJumpAnalyze {
        base: RopeRef,
        rev: bool,
        exp: u128,
        s: i64,
        cont_id: usize,
        t1: Option<(i64, BitRef, BitRef, BitRef)>,
    },
    OrbSplitMid {
        base: RopeRef,
        rev: bool,
        exp2: u128,
        cont_id: usize,
        t1: Option<(i64, BitRef, BitRef, BitRef)>,
    },
    TransportBuf {
        a: BitRef,
        oa: U256,
        b: BitRef,
        ob: U256,
        lim: U256,
        cont_id: usize,
    },
    TransportRepChain {
        side_b: bool,
        pa_c: BitRef,
        oa: U256,
        pb_c: BitRef,
        ob: U256,
        period: U256,
        done: U256,
        check: U256,
        lim: U256,
        cont_id: usize,
        ok: Option<bool>,
    },
    TransportBufAnd {
        ra: BitRef,
        roa: U256,
        rb: BitRef,
        rob: U256,
        rlim: U256,
        pa_c: BitRef,
        poa: U256,
        pb_c: BitRef,
        pob: U256,
        plim: U256,
        cont_id: usize,
        ok_left: Option<bool>,
    },
    TransportBufCacheWrite {
        pa_c: BitRef,
        poa: U256,
        pb_c: BitRef,
        pob: U256,
        plim: U256,
        cont_id: usize,
        ok_right: Option<bool>,
    },
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum L1Order {
    Fifo,
    Lifo,
    Random,
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum L1Result {
    Pair(u32, bool),
    Beta(u32, bool),
}

pub struct L1Net1T {
    pub store: Arc<SharedL1Store>,
    pub stats: LocalL1Stats,
    pub era: EraQueue,
    agents: Vec<Option<L1AgentKind>>,
    free_slots: Vec<usize>,
    ready_deque: VecDeque<usize>,
    ready_flags: Vec<bool>,
    live_non_era_agents: usize,
    pub max_live_l1_agents: usize,
    pub in_flight_queries: usize,
    pub max_in_flight_queries: usize,
    base_waiters: FxHashMap<u64, Vec<usize>>,
    pub completed: VecDeque<L1Result>,
    sync_out: Option<(i64, BitRef)>,
}

impl L1Net1T {
    pub fn new(store: Arc<SharedL1Store>) -> Self {
        Self {
            store,
            stats: LocalL1Stats::default(),
            era: EraQueue::new(),
            agents: Vec::with_capacity(256),
            free_slots: Vec::with_capacity(64),
            ready_deque: VecDeque::with_capacity(256),
            ready_flags: Vec::with_capacity(256),
            live_non_era_agents: 0,
            max_live_l1_agents: 0,
            in_flight_queries: 0,
            max_in_flight_queries: 0,
            base_waiters: FxHashMap::default(),
            completed: VecDeque::new(),
            sync_out: None,
        }
    }

    #[inline]
    pub fn ctx(&mut self) -> RopeCtx<'_> {
        RopeCtx::new(&self.store, &mut self.stats, &mut self.era)
    }

    #[inline]
    pub fn live_l1_agents(&self) -> usize {
        self.live_non_era_agents + self.era.len()
    }

    #[inline]
    pub fn has_active_work(&self) -> bool {
        !self.ready_deque.is_empty() || !self.era.is_empty()
    }

    #[inline]
    fn record_agent_peak(&mut self) {
        let tot = self.live_l1_agents();
        if tot > self.max_live_l1_agents {
            self.max_live_l1_agents = tot;
        }
        self.store.record_agent_peak(tot);
    }

    fn alloc_agent(&mut self, ag: L1AgentKind) -> usize {
        let id = if let Some(slot) = self.free_slots.pop() {
            self.agents[slot] = Some(ag);
            self.ready_flags[slot] = false;
            slot
        } else {
            let slot = self.agents.len();
            self.agents.push(Some(ag));
            self.ready_flags.push(false);
            slot
        };
        self.live_non_era_agents += 1;
        self.record_agent_peak();
        id
    }

    #[inline]
    fn spawn_ready(&mut self, ag: L1AgentKind) -> usize {
        let id = self.alloc_agent(ag);
        self.ready_flags[id] = true;
        self.ready_deque.push_back(id);
        id
    }

    #[inline]
    fn spawn_cont(&mut self, ag: L1AgentKind) -> usize {
        self.alloc_agent(ag)
    }

    fn pop_agent(&mut self, id: usize) -> L1AgentKind {
        self.live_non_era_agents -= 1;
        self.free_slots.push(id);
        self.agents[id].take().expect("popped empty L1 agent slot")
    }

    fn deliver_pt(&mut self, cont_id: usize, pt: (i64, BitRef)) {
        match self.agents[cont_id].as_mut().unwrap() {
            L1AgentKind::PairMid { pt_a, .. } => *pt_a = Some(pt),
            L1AgentKind::PairJoin { pt_b, .. } => *pt_b = Some(pt),
            L1AgentKind::BetaJoin { pt: slot, .. } => *slot = Some(pt),
            _ => panic!("deliver_pt to wrong continuation"),
        }
        if !self.ready_flags[cont_id] {
            self.ready_flags[cont_id] = true;
            self.ready_deque.push_back(cont_id);
        }
    }

    fn deliver_tuple(&mut self, cont_id: usize, tup: (i64, BitRef, BitRef, BitRef)) {
        match self.agents[cont_id].as_mut().unwrap() {
            L1AgentKind::MemoBaseWrite { res, .. }
            | L1AgentKind::MemoBaseWriteSingle { res, .. }
            | L1AgentKind::SyncSink { res, .. }
            | L1AgentKind::LiftOut { res, .. }
            | L1AgentKind::MemoWrite { res, .. } => *res = Some(tup),
            L1AgentKind::CatMid { t1, .. }
            | L1AgentKind::OrbJumpAnalyze { t1, .. }
            | L1AgentKind::OrbSplitMid { t1, .. } => *t1 = Some(tup),
            L1AgentKind::ComposeJoin { t2, .. } => *t2 = Some(tup),
            _ => panic!("deliver_tuple to wrong continuation"),
        }
        if !self.ready_flags[cont_id] {
            self.ready_flags[cont_id] = true;
            self.ready_deque.push_back(cont_id);
        }
    }

    fn deliver_bool(&mut self, cont_id: usize, val: bool) {
        match self.agents[cont_id].as_mut().unwrap() {
            L1AgentKind::PairTransportDone { ok, .. } => *ok = Some(val),
            L1AgentKind::TransportRepChain { ok, .. } => *ok = Some(val),
            L1AgentKind::TransportBufAnd { ok_left, .. } => *ok_left = Some(val),
            L1AgentKind::TransportBufCacheWrite { ok_right, .. } => *ok_right = Some(val),
            _ => panic!("deliver_bool to wrong continuation"),
        }
        if !self.ready_flags[cont_id] {
            self.ready_flags[cont_id] = true;
            self.ready_deque.push_back(cont_id);
        }
    }

    pub fn submit_query_pair(&mut self, p_ja: RopeRef, p_b: RopeRef, wait_id: u32) -> usize {
        self.in_flight_queries += 1;
        if self.in_flight_queries > self.max_in_flight_queries {
            self.max_in_flight_queries = self.in_flight_queries;
        }
        self.spawn_ready(L1AgentKind::QueryPair { p_ja, p_b, wait_id })
    }

    pub fn submit_query_beta(&mut self, w_ab: RopeRef, wait_id: u32) -> usize {
        self.in_flight_queries += 1;
        if self.in_flight_queries > self.max_in_flight_queries {
            self.max_in_flight_queries = self.in_flight_queries;
        }
        self.spawn_ready(L1AgentKind::QueryBeta { w_ab, wait_id })
    }

    pub fn eval_point_sync(&mut self, rope: &RopeRef, s: i64, bits: &BitRef) -> (i64, BitRef) {
        debug_assert!(self.sync_out.is_none());
        let cid = self.spawn_cont(L1AgentKind::SyncSink {
            pinned_rope: rope.clone(),
            res: None,
        });
        self.spawn_ready(L1AgentKind::BBoxTest {
            rope: rope.clone(),
            rev: false,
            s,
            stk: bits.clone(),
            cont_id: cid,
        });
        while self.sync_out.is_none() {
            self.step_l1(L1Order::Fifo, None);
        }
        self.sync_out.take().unwrap()
    }

    pub fn drain_era(&mut self) {
        self.record_agent_peak();
        self.era.drain(&self.store, &mut self.stats);
    }

    fn spawn_orb_binsplit(
        &mut self,
        base: RopeRef,
        rev: bool,
        exp: u128,
        s: i64,
        stk: BitRef,
        cont_id: usize,
    ) {
        self.stats.orb_binary_splits += 1;
        if exp == 1 {
            self.spawn_ready(L1AgentKind::BBoxTest {
                rope: base,
                rev,
                s,
                stk,
                cont_id,
            });
            return;
        }
        let half = exp >> 1;
        let mid = self.spawn_cont(L1AgentKind::OrbSplitMid {
            base: base.clone(),
            rev,
            exp2: exp - half,
            cont_id,
            t1: None,
        });
        self.spawn_ready(L1AgentKind::OrbJumpInit {
            base,
            rev,
            exp: half,
            s,
            stk,
            cont_id: mid,
        });
    }

    fn finish_pair(&mut self, wait_id: u32, is_eq: bool) {
        self.in_flight_queries -= 1;
        self.completed.push_back(L1Result::Pair(wait_id, is_eq));
    }

    fn finish_beta(&mut self, wait_id: u32, is_s0: bool) {
        self.in_flight_queries -= 1;
        self.completed.push_back(L1Result::Beta(wait_id, is_s0));
    }

    fn pick_ready(&mut self, order: L1Order, rng: Option<&mut Rng64>) -> Option<usize> {
        if self.ready_deque.is_empty() {
            return None;
        }
        let id = match order {
            L1Order::Fifo => self.ready_deque.pop_front().unwrap(),
            L1Order::Lifo => self.ready_deque.pop_back().unwrap(),
            L1Order::Random => {
                let len = self.ready_deque.len();
                let idx = rng.map(|r| r.gen_range(len)).unwrap_or(0);
                self.ready_deque.swap_remove_back(idx).unwrap()
            }
        };
        self.ready_flags[id] = false;
        Some(id)
    }

    pub fn step_l1(&mut self, order: L1Order, mut rng: Option<&mut Rng64>) -> bool {
        self.record_agent_peak();
        let do_era = !self.era.is_empty()
            && (self.ready_deque.is_empty()
                || (order == L1Order::Random
                    && rng.as_deref_mut().map(|r| r.gen_f64() < 0.35).unwrap_or(false)));
        if do_era {
            self.era.step_one(&self.store, &mut self.stats);
            return true;
        }
        let aid = match self.pick_ready(order, rng) {
            Some(id) => id,
            None => {
                if !self.era.is_empty() {
                    self.era.step_one(&self.store, &mut self.stats);
                    return true;
                }
                return false;
            }
        };
        let ag = self.pop_agent(aid);
        self.stats.l1_steps += 1;

        match ag {
            L1AgentKind::QueryPair { p_ja, p_b, wait_id } => {
                self.stats.query_pair_steps += 1;
                if p_ja.ptr_eq(&p_b) {
                    self.stats.stab_cancels += 1;
                    self.era.push_rope_era(p_ja);
                    self.era.push_rope_era(p_b);
                    self.finish_pair(wait_id, true);
                    return true;
                }
                let w_loop = {
                    let mut ctx = self.ctx();
                    let rev_b = ctx.mk_rev(Pass::Share(&p_b));
                    ctx.mk_cat(Pass::Share(&p_ja), Pass::Move(rev_b), 0)
                };
                if w_loop.is_id() || w_loop.lo() > 0 || (w_loop.ts() == 0 && w_loop.sh() == 0) {
                    self.stats.stab_cancels += 1;
                    self.era.push_rope_era(w_loop);
                    self.era.push_rope_era(p_ja);
                    self.era.push_rope_era(p_b);
                    self.finish_pair(wait_id, true);
                    return true;
                }
                if w_loop.ts() == 0 && w_loop.sh() != 0 {
                    self.stats.stab_cancels += 1;
                    self.era.push_rope_era(w_loop);
                    self.era.push_rope_era(p_ja);
                    self.era.push_rope_era(p_b);
                    self.finish_pair(wait_id, false);
                    return true;
                }
                self.era.push_rope_era(w_loop);
                let mid = self.spawn_cont(L1AgentKind::PairMid {
                    p_b,
                    wait_id,
                    pt_a: None,
                });
                self.spawn_ready(L1AgentKind::EvalBase {
                    rope: p_ja,
                    cont_id: mid,
                });
            }

            L1AgentKind::PairMid { p_b, wait_id, pt_a } => {
                self.stats.query_pair_steps += 1;
                let join = self.spawn_cont(L1AgentKind::PairJoin {
                    pt_a: pt_a.unwrap(),
                    wait_id,
                    pt_b: None,
                });
                self.spawn_ready(L1AgentKind::EvalBase {
                    rope: p_b,
                    cont_id: join,
                });
            }

            L1AgentKind::PairJoin {
                pt_a: (s_a, b_a),
                wait_id,
                pt_b,
            } => {
                self.stats.query_pair_steps += 1;
                let (s_b, b_b) = pt_b.unwrap();
                if s_a != s_b || b_a.length() != b_b.length() {
                    self.era.push_bit_era(b_a);
                    self.era.push_bit_era(b_b);
                    self.finish_pair(wait_id, false);
                    return true;
                }
                if b_a.ptr_eq(&b_b) {
                    self.era.push_bit_era(b_a);
                    self.era.push_bit_era(b_b);
                    self.finish_pair(wait_id, true);
                    return true;
                }
                if b_a.h1() != b_b.h1()
                    || b_a.h2() != b_b.h2()
                    || b_a.lead_zeros() != b_b.lead_zeros()
                    || b_a.trail_ones() != b_b.trail_ones()
                {
                    self.stats.transport_hash_rejects += 1;
                    self.era.push_bit_era(b_a);
                    self.era.push_bit_era(b_b);
                    self.finish_pair(wait_id, false);
                    return true;
                }
                let lim = b_a.length();
                let a_c = b_a.clone();
                let b_c = b_b.clone();
                let fin = self.spawn_cont(L1AgentKind::PairTransportDone {
                    b_a,
                    b_b,
                    wait_id,
                    ok: None,
                });
                self.spawn_ready(L1AgentKind::TransportBuf {
                    a: a_c,
                    oa: U256::ZERO,
                    b: b_c,
                    ob: U256::ZERO,
                    lim,
                    cont_id: fin,
                });
            }

            L1AgentKind::PairTransportDone {
                b_a,
                b_b,
                wait_id,
                ok,
            } => {
                self.stats.query_pair_steps += 1;
                self.era.push_bit_era(b_a);
                self.era.push_bit_era(b_b);
                self.finish_pair(wait_id, ok.unwrap());
            }

            L1AgentKind::QueryBeta { w_ab, wait_id } => {
                self.stats.query_beta_steps += 1;
                if w_ab.is_id() || w_ab.lo() > 0 {
                    self.stats.beta_o1_skips += 1;
                    self.era.push_rope_era(w_ab);
                    self.finish_beta(wait_id, true);
                    return true;
                }
                if w_ab.ts() == 0 {
                    self.stats.beta_o1_skips += 1;
                    let is_s0 = w_ab.sh() == 0;
                    self.era.push_rope_era(w_ab);
                    self.finish_beta(wait_id, is_s0);
                    return true;
                }
                let join = self.spawn_cont(L1AgentKind::BetaJoin { wait_id, pt: None });
                self.spawn_ready(L1AgentKind::EvalBase {
                    rope: w_ab,
                    cont_id: join,
                });
            }

            L1AgentKind::BetaJoin { wait_id, pt } => {
                self.stats.query_beta_steps += 1;
                let (s_out, b_out) = pt.unwrap();
                self.era.push_bit_era(b_out);
                self.finish_beta(wait_id, s_out == 0);
            }

            L1AgentKind::EvalBase { rope, cont_id } => {
                if rope.is_id() {
                    self.era.push_rope_era(rope);
                    self.deliver_pt(cont_id, (0, BitRef::Empty));
                    return true;
                }
                let rc = rope.as_cell().unwrap();
                if let Some((s_c, b_c)) = rc.base_pt.get() {
                    self.stats.memo_base_hits += 1;
                    let res = (*s_c, b_c.clone());
                    self.era.push_rope_era(rope);
                    self.deliver_pt(cont_id, res);
                    return true;
                }
                if self.store.config.enable_actor_coalesce {
                    if let Some(waiters) = self.base_waiters.get_mut(&rc.uid) {
                        self.stats.memo_base_coalesced += 1;
                        waiters.push(cont_id);
                        self.era.push_rope_era(rope);
                        return true;
                    }
                }
                self.stats.memo_misses += 1;
                let rope_for_bb = rope.clone();
                if self.store.config.enable_actor_coalesce {
                    self.base_waiters.insert(rc.uid, vec![cont_id]);
                    let writer = self.spawn_cont(L1AgentKind::MemoBaseWrite { rope, res: None });
                    self.spawn_ready(L1AgentKind::BBoxTest {
                        rope: rope_for_bb,
                        rev: false,
                        s: 0,
                        stk: BitRef::Empty,
                        cont_id: writer,
                    });
                } else {
                    let writer = self.spawn_cont(L1AgentKind::MemoBaseWriteSingle {
                        rope,
                        cont_id,
                        res: None,
                    });
                    self.spawn_ready(L1AgentKind::BBoxTest {
                        rope: rope_for_bb,
                        rev: false,
                        s: 0,
                        stk: BitRef::Empty,
                        cont_id: writer,
                    });
                }
            }

            L1AgentKind::MemoBaseWrite { rope, res } => {
                self.stats.memo_write_steps += 1;
                let (s_out, push, pop, rem) = res.unwrap();
                let stripped = {
                    let mut ctx = self.ctx();
                    let cat_b = if rem.is_empty() {
                        push
                    } else if push.is_empty() {
                        rem
                    } else {
                        ctx.bits().bit_cat(Pass::Move(push), Pass::Move(rem))
                    };
                    let st = ctx.bits().bit_strip_ones(Pass::Move(cat_b));
                    ctx.emit_era_bit(pop);
                    st
                };
                if stripped.length() > self.stats.max_bit_len {
                    self.stats.max_bit_len = stripped.length();
                }
                if s_out > self.stats.max_slot {
                    self.stats.max_slot = s_out;
                }
                let uid = rope.uid();
                if let Some(rc) = rope.as_cell() {
                    if rc.base_pt.get().is_none() {
                        if let Err((_, extra_b)) = rc.base_pt.set((s_out, stripped.clone())) {
                            self.era.push_bit_era(extra_b);
                        }
                    }
                }
                let waiters = self.base_waiters.remove(&uid).unwrap_or_default();
                if waiters.is_empty() {
                    self.era.push_bit_era(stripped);
                } else {
                    let last = waiters.len() - 1;
                    for &w_cid in &waiters[..last] {
                        self.deliver_pt(w_cid, (s_out, stripped.clone()));
                    }
                    self.ctx().note_move_bit(&stripped);
                    self.deliver_pt(waiters[last], (s_out, stripped));
                }
                self.era.push_rope_era(rope);
            }

            L1AgentKind::MemoBaseWriteSingle { rope, cont_id, res } => {
                self.stats.memo_write_steps += 1;
                let (s_out, push, pop, rem) = res.unwrap();
                let stripped = {
                    let mut ctx = self.ctx();
                    let cat_b = if rem.is_empty() {
                        push
                    } else if push.is_empty() {
                        rem
                    } else {
                        ctx.bits().bit_cat(Pass::Move(push), Pass::Move(rem))
                    };
                    let st = ctx.bits().bit_strip_ones(Pass::Move(cat_b));
                    ctx.emit_era_bit(pop);
                    st
                };
                if stripped.length() > self.stats.max_bit_len {
                    self.stats.max_bit_len = stripped.length();
                }
                if s_out > self.stats.max_slot {
                    self.stats.max_slot = s_out;
                }
                if let Some(rc) = rope.as_cell() {
                    if rc.base_pt.get().is_none() {
                        if let Err((_, extra_b)) = rc.base_pt.set((s_out, stripped.clone())) {
                            self.era.push_bit_era(extra_b);
                        }
                    }
                }
                self.era.push_rope_era(rope);
                self.deliver_pt(cont_id, (s_out, stripped));
            }

            L1AgentKind::SyncSink { pinned_rope, res } => {
                let (s_out, push, pop, rem) = res.unwrap();
                let stripped = {
                    let mut ctx = self.ctx();
                    let cat_b = if rem.is_empty() {
                        push
                    } else if push.is_empty() {
                        rem
                    } else {
                        ctx.bits().bit_cat(Pass::Move(push), Pass::Move(rem))
                    };
                    let st = ctx.bits().bit_strip_ones(Pass::Move(cat_b));
                    ctx.emit_era_bit(pop);
                    st
                };
                self.era.push_rope_era(pinned_rope);
                self.sync_out = Some((s_out, stripped));
            }

            L1AgentKind::BBoxTest {
                rope,
                rev,
                s,
                stk,
                cont_id,
            } => {
                self.stats.bbox_steps += 1;
                match rope.kind() {
                    RopeKind::Id => {
                        self.deliver_tuple(cont_id, (s, BitRef::Empty, BitRef::Empty, stk));
                    }
                    RopeKind::Rev => {
                        let child = rope.as_cell().unwrap().left.as_ref().unwrap().clone();
                        self.ctx().note_move_rope(&child);
                        self.era.push_rope_era(rope);
                        self.spawn_ready(L1AgentKind::BBoxTest {
                            rope: child,
                            rev: !rev,
                            s,
                            stk,
                            cont_id,
                        });
                    }
                    _ => {
                        let (lo, ts, sh) = if rev {
                            (rope.lo(), rope.ts() + rope.sh(), -rope.sh())
                        } else {
                            (rope.lo(), rope.ts(), rope.sh())
                        };
                        if s < lo || s >= ts {
                            self.stats.bbox_skips += 1;
                            let s_out = if s < lo { s } else { s + sh };
                            self.era.push_rope_era(rope);
                            self.deliver_tuple(cont_id, (s_out, BitRef::Empty, BitRef::Empty, stk));
                        } else if rope.kind() == RopeKind::Lift {
                            let (child, dm) = {
                                let c = rope.as_cell().unwrap();
                                (c.left.as_ref().unwrap().clone(), c.m)
                            };
                            self.ctx().note_move_rope(&child);
                            self.era.push_rope_era(rope);
                            let lo_cont = self.spawn_cont(L1AgentKind::LiftOut {
                                dm,
                                cont_id,
                                res: None,
                            });
                            self.spawn_ready(L1AgentKind::BBoxTest {
                                rope: child,
                                rev,
                                s: s - dm,
                                stk,
                                cont_id: lo_cont,
                            });
                        } else if rope.kind() == RopeKind::BShift {
                            let (m, bk, eff_bwd) = {
                                let c = rope.as_cell().unwrap();
                                (c.m, c.k, if rev { !c.towards_b } else { c.towards_b })
                            };
                            self.era.push_rope_era(rope);
                            let r = s - m;
                            if eff_bwd && r > 0 {
                                self.spawn_ready(L1AgentKind::DpdaS1 {
                                    m,
                                    bk,
                                    r,
                                    stk,
                                    cont_id,
                                });
                            } else {
                                self.spawn_ready(L1AgentKind::DpdaS0 {
                                    m,
                                    bk,
                                    eff_bwd,
                                    stk,
                                    cont_id,
                                });
                            }
                        } else {
                            self.spawn_ready(L1AgentKind::MemoLookup {
                                rope,
                                rev,
                                s,
                                stk,
                                cont_id,
                            });
                        }
                    }
                }
            }

            L1AgentKind::LiftOut { dm, cont_id, res } => {
                self.stats.bbox_steps += 1;
                let (s1, p, pop, rem) = res.unwrap();
                self.deliver_tuple(cont_id, (s1 + dm, p, pop, rem));
            }

            L1AgentKind::DpdaS1 {
                m,
                bk,
                r,
                stk,
                cont_id,
            } => {
                self.stats.dpda_s1_steps += 1;
                self.spawn_ready(L1AgentKind::DpdaS0Emit {
                    m,
                    rem_zeros: bk - r,
                    stk,
                    cont_id,
                });
            }

            L1AgentKind::DpdaS0Emit {
                m,
                rem_zeros,
                stk,
                cont_id,
            } => {
                self.stats.dpda_s0_steps += 1;
                let push = {
                    let mut ctx = self.ctx();
                    let zs = ctx.bits().mk_bit_zeros(U256::from_u64(rem_zeros as u64));
                    ctx.bits().bit_cat(Pass::Move(zs), Pass::Share(&BitRef::One))
                };
                self.deliver_tuple(cont_id, (m, push, BitRef::Empty, stk));
            }

            L1AgentKind::DpdaS0 {
                m,
                bk,
                eff_bwd,
                stk,
                cont_id,
            } => {
                self.stats.dpda_s0_steps += 1;
                if eff_bwd {
                    let push = self.ctx().bits().mk_bit_zeros(U256::from_u64(bk as u64));
                    self.deliver_tuple(cont_id, (m, push, BitRef::Empty, stk));
                    return true;
                }
                let lz = stk.lead_zeros();
                let bk_u = U256::from_u64(bk as u64);
                if lz >= bk_u {
                    let (pop, rem) = {
                        let mut ctx = self.ctx();
                        let pop = ctx.bits().mk_bit_zeros(bk_u);
                        let rem = ctx.bits().bit_drop(Pass::Move(stk), bk_u);
                        (pop, rem)
                    };
                    self.deliver_tuple(cont_id, (m, BitRef::Empty, pop, rem));
                    return true;
                }
                self.stats.dpda_s1_steps += 1;
                let lz_i64 = lz.as_u64() as i64;
                let (pop, rem) = {
                    let mut ctx = self.ctx();
                    let zs = ctx.bits().mk_bit_zeros(lz);
                    let pop = ctx.bits().bit_cat(Pass::Move(zs), Pass::Share(&BitRef::One));
                    let rem = if lz == stk.length() {
                        ctx.emit_era_bit(stk);
                        BitRef::Empty
                    } else {
                        ctx.bits().bit_drop(Pass::Move(stk), lz + U256::ONE)
                    };
                    (pop, rem)
                };
                self.deliver_tuple(cont_id, (m + bk - lz_i64, BitRef::Empty, pop, rem));
            }

            L1AgentKind::MemoLookup {
                rope,
                rev,
                s,
                stk,
                cont_id,
            } => {
                let hit = {
                    let rc = rope.as_cell().unwrap();
                    let lock_opt = if rev {
                        rc.memo_rev.get()
                    } else {
                        rc.memo_fwd.get()
                    };
                    if let Some(lock) = lock_opt {
                        let map = lock.read().unwrap();
                        let mut ctx = self.ctx();
                        ctx.ztrie_lookup(&map, s, &stk)
                    } else {
                        None
                    }
                };
                if let Some((s_out, push, pop, drop_pos)) = hit {
                    let rem = self.ctx().bits().bit_drop(Pass::Move(stk), drop_pos);
                    self.era.push_rope_era(rope);
                    self.deliver_tuple(cont_id, (s_out, push, pop, rem));
                    return true;
                }
                self.stats.memo_misses += 1;
                let kind = rope.kind();
                let rc_arc = rope.as_cell().unwrap().clone();
                let mw = self.spawn_cont(L1AgentKind::MemoWrite {
                    rope,
                    rev,
                    s,
                    cont_id,
                    res: None,
                });
                if kind == RopeKind::Pow {
                    let base = rc_arc.left.as_ref().unwrap().clone();
                    let exp = rc_arc.exp;
                    self.ctx().note_move_rope(&base);
                    self.spawn_ready(L1AgentKind::OrbJumpInit {
                        base,
                        rev,
                        exp,
                        s,
                        stk,
                        cont_id: mw,
                    });
                } else {
                    let (u1, r1, u2, r2) = if rev {
                        (
                            rc_arc.right.as_ref().unwrap().clone(),
                            true,
                            rc_arc.left.as_ref().unwrap().clone(),
                            true,
                        )
                    } else {
                        (
                            rc_arc.left.as_ref().unwrap().clone(),
                            false,
                            rc_arc.right.as_ref().unwrap().clone(),
                            false,
                        )
                    };
                    self.ctx().note_move_rope(&u1);
                    self.ctx().note_move_rope(&u2);
                    let cm = self.spawn_cont(L1AgentKind::CatMid {
                        u2,
                        r2,
                        cont_id: mw,
                        t1: None,
                    });
                    self.spawn_ready(L1AgentKind::BBoxTest {
                        rope: u1,
                        rev: r1,
                        s,
                        stk,
                        cont_id: cm,
                    });
                }
            }

            L1AgentKind::CatMid {
                u2,
                r2,
                cont_id,
                t1,
            } => {
                let t1 = t1.unwrap();
                let s1 = t1.0;
                let stk1 = if t1.1.is_empty() {
                    t1.3.clone()
                } else if t1.3.is_empty() {
                    t1.1.clone()
                } else {
                    self.ctx()
                        .bits()
                        .bit_cat(Pass::Share(&t1.1), Pass::Share(&t1.3))
                };
                let cj = self.spawn_cont(L1AgentKind::ComposeJoin {
                    t1,
                    cont_id,
                    t2: None,
                });
                self.spawn_ready(L1AgentKind::BBoxTest {
                    rope: u2,
                    rev: r2,
                    s: s1,
                    stk: stk1,
                    cont_id: cj,
                });
            }

            L1AgentKind::ComposeJoin { t1, cont_id, t2 } => {
                let res = self.ctx().compose_tuples(t1, t2.unwrap());
                self.deliver_tuple(cont_id, res);
            }

            L1AgentKind::MemoWrite {
                rope,
                rev,
                s,
                cont_id,
                res,
            } => {
                let res = res.unwrap();
                let (s2, ref tot_push, ref tot_pop, _) = res;
                {
                    let rc = rope.as_cell().unwrap();
                    let lock = if rev {
                        rc.memo_rev.get_or_init(|| RwLock::new(FxHashMap::default()))
                    } else {
                        rc.memo_fwd.get_or_init(|| RwLock::new(FxHashMap::default()))
                    };
                    let mut map = lock.write().unwrap();
                    let mut ctx = self.ctx();
                    ctx.ztrie_insert(&mut map, s, tot_pop, s2, tot_push);
                }
                self.era.push_rope_era(rope);
                self.deliver_tuple(cont_id, res);
            }

            L1AgentKind::OrbJumpInit {
                base,
                rev,
                exp,
                s,
                stk,
                cont_id,
            } => {
                self.stats.orb_jump_steps += 1;
                if exp == 0 || base.is_id() {
                    self.era.push_rope_era(base);
                    self.deliver_tuple(cont_id, (s, BitRef::Empty, BitRef::Empty, stk));
                    return true;
                }
                if exp == 1 {
                    self.spawn_ready(L1AgentKind::BBoxTest {
                        rope: base,
                        rev,
                        s,
                        stk,
                        cont_id,
                    });
                    return true;
                }
                let (b_lo, b_ts, b_sh) = if rev {
                    (base.lo(), base.ts() + base.sh(), -base.sh())
                } else {
                    (base.lo(), base.ts(), base.sh())
                };
                if s < b_lo {
                    self.stats.orb_jumps_fixed += 1;
                    self.era.push_rope_era(base);
                    self.deliver_tuple(cont_id, (s, BitRef::Empty, BitRef::Empty, stk));
                    return true;
                }
                if s >= b_ts {
                    self.stats.orb_jumps_shift += 1;
                    if b_sh >= 0 {
                        let s_out = s + (exp as i64) * b_sh;
                        self.era.push_rope_era(base);
                        self.deliver_tuple(cont_id, (s_out, BitRef::Empty, BitRef::Empty, stk));
                        return true;
                    }
                    let steps_in_zone = ((s - b_ts) / (-b_sh) + 1) as u128;
                    let t = exp.min(steps_in_zone);
                    let s_mid = s + (t as i64) * b_sh;
                    if t == exp {
                        self.era.push_rope_era(base);
                        self.deliver_tuple(cont_id, (s_mid, BitRef::Empty, BitRef::Empty, stk));
                        return true;
                    }
                    self.spawn_ready(L1AgentKind::OrbJumpInit {
                        base,
                        rev,
                        exp: exp - t,
                        s: s_mid,
                        stk,
                        cont_id,
                    });
                    return true;
                }
                if self.store.config.enable_orbit_jump {
                    let b_for_bb = base.clone();
                    let an = self.spawn_cont(L1AgentKind::OrbJumpAnalyze {
                        base,
                        rev,
                        exp,
                        s,
                        cont_id,
                        t1: None,
                    });
                    self.spawn_ready(L1AgentKind::BBoxTest {
                        rope: b_for_bb,
                        rev,
                        s,
                        stk,
                        cont_id: an,
                    });
                } else {
                    self.spawn_orb_binsplit(base, rev, exp, s, stk, cont_id);
                }
            }

            L1AgentKind::OrbJumpAnalyze {
                base,
                rev,
                exp,
                s,
                cont_id,
                t1,
            } => {
                self.stats.orb_jump_steps += 1;
                let (s1, p1, pop1, rem1) = t1.unwrap();
                if s1 == s {
                    // Case 1: Fixed point
                    if p1.length() == pop1.length() && self.ctx().bits().bit_eq_sync(&p1, &pop1) {
                        self.stats.orb_jumps_fixed += 1;
                        self.era.push_bit_era(p1);
                        self.era.push_rope_era(base);
                        let p_out = pop1.clone();
                        self.deliver_tuple(cont_id, (s, p_out, pop1, rem1));
                        return true;
                    }
                    // Case 3: Contracting self-similar bit-push (`p1 = pop1 · u`)
                    if pop1.length() < p1.length() && self.ctx().bits().bit_is_prefix_sync(&pop1, &p1)
                    {
                        self.stats.orb_jumps_contract += 1;
                        let tot_push = {
                            let mut ctx = self.ctx();
                            let u = ctx.bits().bit_drop(Pass::Move(p1), pop1.length());
                            let rep_u = ctx.bits().mk_bit_repeat(Pass::Move(u), U256::from_u128(exp));
                            ctx.bits().bit_cat(Pass::Share(&pop1), Pass::Move(rep_u))
                        };
                        self.era.push_rope_era(base);
                        self.deliver_tuple(cont_id, (s, tot_push, pop1, rem1));
                        return true;
                    }
                    // Case 4: Expanding self-similar bit-pop (`pop1 = p1 · u`)
                    if p1.length() < pop1.length() && self.ctx().bits().bit_is_prefix_sync(&p1, &pop1)
                    {
                        let u = self.ctx().bits().bit_drop(Pass::Share(&pop1), p1.length());
                        let ul = u.length();
                        if u.is_all_ones() && rem1.is_all_ones() {
                            self.stats.orb_jumps_expand += 1;
                            let tot_pop = {
                                let mut ctx = self.ctx();
                                let rep_u =
                                    ctx.bits().mk_bit_repeat(Pass::Move(u), U256::from_u128(exp));
                                ctx.bits().bit_cat(Pass::Share(&p1), Pass::Move(rep_u))
                            };
                            self.era.push_bit_era(pop1);
                            self.era.push_bit_era(rem1);
                            self.era.push_rope_era(base);
                            self.deliver_tuple(cont_id, (s, p1, tot_pop, BitRef::Empty));
                            return true;
                        }
                        let m = self.ctx().bits().bit_count_prefix_repeats_sync(
                            &rem1,
                            &u,
                            U256::from_u128(exp - 1),
                        );
                        if !m.is_zero() {
                            self.stats.orb_jumps_expand += 1;
                            let t_jumped = U256::ONE + m;
                            let (pop_t, rem_t) = {
                                let mut ctx = self.ctx();
                                let rep_u = ctx.bits().mk_bit_repeat(Pass::Move(u), t_jumped);
                                let pop_t =
                                    ctx.bits().bit_cat(Pass::Share(&p1), Pass::Move(rep_u));
                                let rem_t = ctx.bits().bit_drop(Pass::Move(rem1), m.mul(ul));
                                (pop_t, rem_t)
                            };
                            self.era.push_bit_era(pop1);
                            if t_jumped == U256::from_u128(exp) {
                                self.era.push_rope_era(base);
                                self.deliver_tuple(cont_id, (s, p1, pop_t, rem_t));
                                return true;
                            }
                            let stk_next = self
                                .ctx()
                                .bits()
                                .bit_cat(Pass::Share(&p1), Pass::Share(&rem_t));
                            let cj = self.spawn_cont(L1AgentKind::ComposeJoin {
                                t1: (s, p1, pop_t, rem_t),
                                cont_id,
                                t2: None,
                            });
                            let rem_exp = exp - t_jumped.lo;
                            self.spawn_ready(L1AgentKind::OrbJumpInit {
                                base,
                                rev,
                                exp: rem_exp,
                                s,
                                stk: stk_next,
                                cont_id: cj,
                            });
                            return true;
                        }
                        self.era.push_bit_era(u);
                    }
                }
                // Case 5: Breakpoint crossing
                let stk1 = self
                    .ctx()
                    .bits()
                    .bit_cat(Pass::Share(&p1), Pass::Share(&rem1));
                let cj = self.spawn_cont(L1AgentKind::ComposeJoin {
                    t1: (s1, p1, pop1, rem1),
                    cont_id,
                    t2: None,
                });
                if exp == 2 {
                    self.spawn_ready(L1AgentKind::BBoxTest {
                        rope: base,
                        rev,
                        s: s1,
                        stk: stk1,
                        cont_id: cj,
                    });
                } else if exp <= 4 {
                    self.spawn_ready(L1AgentKind::OrbJumpInit {
                        base,
                        rev,
                        exp: exp - 1,
                        s: s1,
                        stk: stk1,
                        cont_id: cj,
                    });
                } else {
                    self.spawn_orb_binsplit(base, rev, exp - 1, s1, stk1, cj);
                }
            }

            L1AgentKind::OrbSplitMid {
                base,
                rev,
                exp2,
                cont_id,
                t1,
            } => {
                self.stats.orb_jump_steps += 1;
                let t1 = t1.unwrap();
                let s1 = t1.0;
                let stk1 = self
                    .ctx()
                    .bits()
                    .bit_cat(Pass::Share(&t1.1), Pass::Share(&t1.3));
                let cj = self.spawn_cont(L1AgentKind::ComposeJoin {
                    t1,
                    cont_id,
                    t2: None,
                });
                self.spawn_ready(L1AgentKind::OrbJumpInit {
                    base,
                    rev,
                    exp: exp2,
                    s: s1,
                    stk: stk1,
                    cont_id: cj,
                });
            }

            L1AgentKind::TransportBuf {
                a,
                oa,
                b,
                ob,
                lim,
                cont_id,
            } => {
                self.stats.transport_steps += 1;
                if lim.is_zero() || (oa == ob && a.ptr_eq(&b)) {
                    self.era.push_bit_era(a);
                    self.era.push_bit_era(b);
                    self.deliver_bool(cont_id, true);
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
                        self.era.push_bit_era(a);
                        self.era.push_bit_era(b);
                        self.deliver_bool(cont_id, false);
                        return true;
                    }
                }
                if (a.is_all_zeros() && b.is_all_zeros()) || (a.is_all_ones() && b.is_all_ones()) {
                    self.era.push_bit_era(a);
                    self.era.push_bit_era(b);
                    self.deliver_bool(cont_id, true);
                    return true;
                }
                if a.is_all_zeros() {
                    let ok = self.ctx().bits().bit_lead_zeros_at(&b, ob, lim) == lim;
                    self.era.push_bit_era(a);
                    self.era.push_bit_era(b);
                    self.deliver_bool(cont_id, ok);
                    return true;
                }
                if b.is_all_zeros() {
                    let ok = self.ctx().bits().bit_lead_zeros_at(&a, oa, lim) == lim;
                    self.era.push_bit_era(a);
                    self.era.push_bit_era(b);
                    self.deliver_bool(cont_id, ok);
                    return true;
                }
                if a.is_all_ones() {
                    let ok = self.ctx().bits().bit_lead_ones_at(&b, ob, lim) == lim;
                    self.era.push_bit_era(a);
                    self.era.push_bit_era(b);
                    self.deliver_bool(cont_id, ok);
                    return true;
                }
                if b.is_all_ones() {
                    let ok = self.ctx().bits().bit_lead_ones_at(&a, oa, lim) == lim;
                    self.era.push_bit_era(a);
                    self.era.push_bit_era(b);
                    self.deliver_bool(cont_id, ok);
                    return true;
                }
                if lim.fits_u64() && lim.as_u64() <= LIT_MAX {
                    let lu = lim.as_u64() as u8;
                    self.stats.transport_leaf_checks += 1;
                    let va = if a.kind() == BitKind::Lit {
                        let shift = (la - oa - lim).as_u64() as u8;
                        (a.lit_val() >> shift) & ((1u64 << lu) - 1)
                    } else {
                        self.ctx().bits().bit_get_range60(&a, oa, lu)
                    };
                    let vb = if b.kind() == BitKind::Lit {
                        let shift = (lb - ob - lim).as_u64() as u8;
                        (b.lit_val() >> shift) & ((1u64 << lu) - 1)
                    } else {
                        self.ctx().bits().bit_get_range60(&b, ob, lu)
                    };
                    self.era.push_bit_era(a);
                    self.era.push_bit_era(b);
                    self.deliver_bool(cont_id, va == vb);
                    return true;
                }

                let off = I256::from_diff(oa, ob);
                let (host_is_b, other_uid, coff) = if b.uid() >= a.uid() {
                    (true, a.uid(), off.negated())
                } else {
                    (false, b.uid(), off)
                };
                let cached = if host_is_b {
                    b.has_overlap(other_uid, coff)
                } else {
                    a.has_overlap(other_uid, coff)
                };
                if cached {
                    self.stats.transport_cache_hits += 1;
                    self.era.push_bit_era(a);
                    self.era.push_bit_era(b);
                    self.deliver_bool(cont_id, true);
                    return true;
                }

                if a.kind() == BitKind::Cat {
                    let (al_len, snap) = {
                        let ac = a.as_cell().unwrap();
                        let al = ac.left.as_ref().unwrap();
                        let ar = ac.right.as_ref().unwrap();
                        let ll = al.length();
                        if oa >= ll {
                            (ll, Some((ar.clone(), oa - ll)))
                        } else if oa + lim <= ll {
                            (ll, Some((al.clone(), oa)))
                        } else {
                            (ll, None)
                        }
                    };
                    let _ = al_len;
                    if let Some((na, noa)) = snap {
                        self.era.push_bit_era(a);
                        self.spawn_ready(L1AgentKind::TransportBuf {
                            a: na,
                            oa: noa,
                            b,
                            ob,
                            lim,
                            cont_id,
                        });
                        return true;
                    }
                }
                if b.kind() == BitKind::Cat {
                    let snap = {
                        let bc = b.as_cell().unwrap();
                        let bl = bc.left.as_ref().unwrap();
                        let br = bc.right.as_ref().unwrap();
                        let ll = bl.length();
                        if ob >= ll {
                            Some((br.clone(), ob - ll))
                        } else if ob + lim <= ll {
                            Some((bl.clone(), ob))
                        } else {
                            None
                        }
                    };
                    if let Some((nb, nob)) = snap {
                        self.era.push_bit_era(b);
                        self.spawn_ready(L1AgentKind::TransportBuf {
                            a,
                            oa,
                            b: nb,
                            ob: nob,
                            lim,
                            cont_id,
                        });
                        return true;
                    }
                }
                if a.kind() == BitKind::Rep {
                    let snap = {
                        let ab = a.as_cell().unwrap().base.as_ref().unwrap();
                        let pa = ab.length();
                        let (_, in_a) = oa.div_rem(pa);
                        if in_a + lim <= pa {
                            Some((ab.clone(), in_a))
                        } else {
                            None
                        }
                    };
                    if let Some((na, noa)) = snap {
                        self.era.push_bit_era(a);
                        self.spawn_ready(L1AgentKind::TransportBuf {
                            a: na,
                            oa: noa,
                            b,
                            ob,
                            lim,
                            cont_id,
                        });
                        return true;
                    }
                }
                if b.kind() == BitKind::Rep {
                    let snap = {
                        let bb = b.as_cell().unwrap().base.as_ref().unwrap();
                        let pb = bb.length();
                        let (_, in_b) = ob.div_rem(pb);
                        if in_b + lim <= pb {
                            Some((bb.clone(), in_b))
                        } else {
                            None
                        }
                    };
                    if let Some((nb, nob)) = snap {
                        self.era.push_bit_era(b);
                        self.spawn_ready(L1AgentKind::TransportBuf {
                            a,
                            oa,
                            b: nb,
                            ob: nob,
                            lim,
                            cont_id,
                        });
                        return true;
                    }
                }

                if a.kind() == BitKind::Rep && b.kind() == BitKind::Rep {
                    let (ab, pa, bb, pb) = {
                        let ab = a.as_cell().unwrap().base.as_ref().unwrap();
                        let bb = b.as_cell().unwrap().base.as_ref().unwrap();
                        (ab.clone(), ab.length(), bb.clone(), bb.length())
                    };
                    let fw = if pa == pb {
                        pa
                    } else {
                        pa + pb - U256::gcd(pa, pb)
                    };
                    if lim > fw {
                        self.stats.transport_conj_hits += 1;
                    }
                    let check = lim.min(fw);
                    if pb >= pa {
                        self.era.push_bit_era(ab);
                        let (_, in_b) = ob.div_rem(pb);
                        let take1 = (pb - in_b).min(check);
                        let a_c = a.clone();
                        let ch = self.spawn_cont(L1AgentKind::TransportRepChain {
                            side_b: true,
                            pa_c: a,
                            oa,
                            pb_c: b,
                            ob,
                            period: pb,
                            done: take1,
                            check,
                            lim,
                            cont_id,
                            ok: None,
                        });
                        self.spawn_ready(L1AgentKind::TransportBuf {
                            a: a_c,
                            oa,
                            b: bb,
                            ob: in_b,
                            lim: take1,
                            cont_id: ch,
                        });
                    } else {
                        self.era.push_bit_era(bb);
                        let (_, in_a) = oa.div_rem(pa);
                        let take1 = (pa - in_a).min(check);
                        let b_c = b.clone();
                        let ch = self.spawn_cont(L1AgentKind::TransportRepChain {
                            side_b: false,
                            pa_c: a,
                            oa,
                            pb_c: b,
                            ob,
                            period: pa,
                            done: take1,
                            check,
                            lim,
                            cont_id,
                            ok: None,
                        });
                        self.spawn_ready(L1AgentKind::TransportBuf {
                            a: ab,
                            oa: in_a,
                            b: b_c,
                            ob,
                            lim: take1,
                            cont_id: ch,
                        });
                    }
                    return true;
                }

                let expand_a = a.kind() == BitKind::Cat && (b.kind() != BitKind::Cat || la >= lb);
                if expand_a {
                    let (al, ar, left_lim) = {
                        let ac = a.as_cell().unwrap();
                        let al = ac.left.as_ref().unwrap();
                        let ar = ac.right.as_ref().unwrap();
                        (al.clone(), ar.clone(), al.length() - oa)
                    };
                    let b_c1 = b.clone();
                    let b_c2 = b.clone();
                    let and_c = self.spawn_cont(L1AgentKind::TransportBufAnd {
                        ra: ar,
                        roa: U256::ZERO,
                        rb: b_c1,
                        rob: ob + left_lim,
                        rlim: lim - left_lim,
                        pa_c: a,
                        poa: oa,
                        pb_c: b,
                        pob: ob,
                        plim: lim,
                        cont_id,
                        ok_left: None,
                    });
                    self.spawn_ready(L1AgentKind::TransportBuf {
                        a: al,
                        oa,
                        b: b_c2,
                        ob,
                        lim: left_lim,
                        cont_id: and_c,
                    });
                } else if b.kind() == BitKind::Cat {
                    let (bl, br, left_lim) = {
                        let bc = b.as_cell().unwrap();
                        let bl = bc.left.as_ref().unwrap();
                        let br = bc.right.as_ref().unwrap();
                        (bl.clone(), br.clone(), bl.length() - ob)
                    };
                    let a_c1 = a.clone();
                    let a_c2 = a.clone();
                    let and_c = self.spawn_cont(L1AgentKind::TransportBufAnd {
                        ra: a_c1,
                        roa: oa + left_lim,
                        rb: br,
                        rob: U256::ZERO,
                        rlim: lim - left_lim,
                        pa_c: a,
                        poa: oa,
                        pb_c: b,
                        pob: ob,
                        plim: lim,
                        cont_id,
                        ok_left: None,
                    });
                    self.spawn_ready(L1AgentKind::TransportBuf {
                        a: a_c2,
                        oa,
                        b: bl,
                        ob,
                        lim: left_lim,
                        cont_id: and_c,
                    });
                } else {
                    self.era.push_bit_era(a);
                    self.era.push_bit_era(b);
                    self.deliver_bool(cont_id, false);
                }
            }

            L1AgentKind::TransportRepChain {
                side_b,
                pa_c,
                oa,
                pb_c,
                ob,
                period,
                done,
                check,
                lim,
                cont_id,
                ok,
            } => {
                self.stats.transport_steps += 1;
                if !ok.unwrap() {
                    self.era.push_bit_era(pa_c);
                    self.era.push_bit_era(pb_c);
                    self.deliver_bool(cont_id, false);
                    return true;
                }
                if done >= check {
                    let off = I256::from_diff(oa, ob);
                    let (ov_lo, ov_hi) = I256::overlap_bounds(off, pa_c.length(), pb_c.length());
                    if oa == ov_lo && oa + lim == ov_hi {
                        if pb_c.uid() >= pa_c.uid() {
                            pb_c.insert_overlap(pa_c.uid(), off.negated());
                        } else {
                            pa_c.insert_overlap(pb_c.uid(), off);
                        }
                    }
                    self.era.push_bit_era(pa_c);
                    self.era.push_bit_era(pb_c);
                    self.deliver_bool(cont_id, true);
                    return true;
                }
                if side_b {
                    let bb = pb_c.as_cell().unwrap().base.as_ref().unwrap().clone();
                    let (_, in_b) = (ob + done).div_rem(period);
                    let take = (period - in_b).min(check - done);
                    let a_c = pa_c.clone();
                    let ch = self.spawn_cont(L1AgentKind::TransportRepChain {
                        side_b: true,
                        pa_c,
                        oa,
                        pb_c,
                        ob,
                        period,
                        done: done + take,
                        check,
                        lim,
                        cont_id,
                        ok: None,
                    });
                    self.spawn_ready(L1AgentKind::TransportBuf {
                        a: a_c,
                        oa: oa + done,
                        b: bb,
                        ob: in_b,
                        lim: take,
                        cont_id: ch,
                    });
                } else {
                    let ab = pa_c.as_cell().unwrap().base.as_ref().unwrap().clone();
                    let (_, in_a) = (oa + done).div_rem(period);
                    let take = (period - in_a).min(check - done);
                    let b_c = pb_c.clone();
                    let ch = self.spawn_cont(L1AgentKind::TransportRepChain {
                        side_b: false,
                        pa_c,
                        oa,
                        pb_c,
                        ob,
                        period,
                        done: done + take,
                        check,
                        lim,
                        cont_id,
                        ok: None,
                    });
                    self.spawn_ready(L1AgentKind::TransportBuf {
                        a: ab,
                        oa: in_a,
                        b: b_c,
                        ob: ob + done,
                        lim: take,
                        cont_id: ch,
                    });
                }
            }

            L1AgentKind::TransportBufAnd {
                ra,
                roa,
                rb,
                rob,
                rlim,
                pa_c,
                poa,
                pb_c,
                pob,
                plim,
                cont_id,
                ok_left,
            } => {
                self.stats.transport_steps += 1;
                if !ok_left.unwrap() {
                    self.era.push_bit_era(ra);
                    self.era.push_bit_era(rb);
                    self.era.push_bit_era(pa_c);
                    self.era.push_bit_era(pb_c);
                    self.deliver_bool(cont_id, false);
                    return true;
                }
                let fin = self.spawn_cont(L1AgentKind::TransportBufCacheWrite {
                    pa_c,
                    poa,
                    pb_c,
                    pob,
                    plim,
                    cont_id,
                    ok_right: None,
                });
                self.spawn_ready(L1AgentKind::TransportBuf {
                    a: ra,
                    oa: roa,
                    b: rb,
                    ob: rob,
                    lim: rlim,
                    cont_id: fin,
                });
            }

            L1AgentKind::TransportBufCacheWrite {
                pa_c,
                poa,
                pb_c,
                pob,
                plim,
                cont_id,
                ok_right,
            } => {
                self.stats.transport_steps += 1;
                let ok = ok_right.unwrap();
                if ok {
                    let off = I256::from_diff(poa, pob);
                    let (ov_lo, ov_hi) = I256::overlap_bounds(off, pa_c.length(), pb_c.length());
                    if poa == ov_lo && poa + plim == ov_hi {
                        if pb_c.uid() >= pa_c.uid() {
                            pb_c.insert_overlap(pa_c.uid(), off.negated());
                        } else {
                            pa_c.insert_overlap(pb_c.uid(), off);
                        }
                    }
                }
                self.era.push_bit_era(pa_c);
                self.era.push_bit_era(pb_c);
                self.deliver_bool(cont_id, ok);
            }
        }
        true
    }
}

// =============================================================================
// Concurrent Thread-Local Layer-1 Worker (`L1Worker`, Multi-Core Execution!)
// =============================================================================

/// Thread-local Layer-1 query executor sharing `SharedL1Store` across OS worker threads.
/// Uses zero cross-thread locks for local continuations or step counters, while sharing
/// lock-free `OnceLock` `base_pt` caches, deadlock-free `EvalBase` coalescing, sharded
/// weak interning tables, `RwLock` Z-Tries, and `RwLock` `eq_overlaps` caches!
pub struct L1Worker {
    pub store: Arc<SharedL1Store>,
    pub stats: LocalL1Stats,
    pub era: EraQueue,
}

impl L1Worker {
    pub fn new(store: Arc<SharedL1Store>) -> Self {
        Self {
            store,
            stats: LocalL1Stats::default(),
            era: EraQueue::new(),
        }
    }

    #[inline]
    pub fn ctx(&mut self) -> RopeCtx<'_> {
        RopeCtx::new(&self.store, &mut self.stats, &mut self.era)
    }

    #[inline]
    pub fn drain_era(&mut self) {
        self.era.drain(&self.store, &mut self.stats);
    }

    /// Evaluate `QueryPair(p_ja, p_b)` after stabilizer check has already been done.
    pub fn eval_query_pair_post_stab(&mut self, p_ja: RopeRef, p_b: RopeRef) -> bool {
        let (s_a, b_a) = self.eval_base_mt(&p_ja);
        let (s_b, b_b) = self.eval_base_mt(&p_b);
        self.era.push_rope_era(p_ja);
        self.era.push_rope_era(p_b);

        self.stats.l1_steps += 2;
        self.stats.query_pair_steps += 2;
        let eq = if s_a != s_b || b_a.length() != b_b.length() {
            false
        } else if b_a.ptr_eq(&b_b) {
            true
        } else if b_a.h1() != b_b.h1()
            || b_a.h2() != b_b.h2()
            || b_a.lead_zeros() != b_b.lead_zeros()
            || b_a.trail_ones() != b_b.trail_ones()
        {
            self.stats.transport_hash_rejects += 1;
            false
        } else {
            let lim = b_a.length();
            self.ctx()
                .bits()
                .transport_range_sync(&b_a, U256::ZERO, &b_b, U256::ZERO, lim)
        };
        self.era.push_bit_era(b_a);
        self.era.push_bit_era(b_b);
        self.drain_era();
        eq
    }

    /// Evaluate `QueryPair(p_ja, p_b)` concurrently on a worker thread (consumes `p_ja` and `p_b`).
    pub fn eval_query_pair(&mut self, p_ja: RopeRef, p_b: RopeRef) -> bool {
        self.stats.l1_steps += 1;
        self.stats.query_pair_steps += 1;
        if p_ja.ptr_eq(&p_b) {
            self.stats.stab_cancels += 1;
            self.era.push_rope_era(p_ja);
            self.era.push_rope_era(p_b);
            self.drain_era();
            return true;
        }
        let w_loop = {
            let mut ctx = self.ctx();
            let rev_b = ctx.mk_rev(Pass::Share(&p_b));
            ctx.mk_cat(Pass::Share(&p_ja), Pass::Move(rev_b), 0)
        };
        if w_loop.is_id() || w_loop.lo() > 0 || (w_loop.ts() == 0 && w_loop.sh() == 0) {
            self.stats.stab_cancels += 1;
            self.era.push_rope_era(w_loop);
            self.era.push_rope_era(p_ja);
            self.era.push_rope_era(p_b);
            self.drain_era();
            return true;
        }
        if w_loop.ts() == 0 && w_loop.sh() != 0 {
            self.stats.stab_cancels += 1;
            self.era.push_rope_era(w_loop);
            self.era.push_rope_era(p_ja);
            self.era.push_rope_era(p_b);
            self.drain_era();
            return false;
        }
        self.era.push_rope_era(w_loop);
        self.eval_query_pair_post_stab(p_ja, p_b)
    }

    /// Evaluate `QueryBeta(w_ab)` concurrently on a worker thread (consumes `w_ab`).
    pub fn eval_query_beta(&mut self, w_ab: RopeRef) -> bool {
        self.stats.l1_steps += 1;
        self.stats.query_beta_steps += 1;
        if w_ab.is_id() || w_ab.lo() > 0 {
            self.stats.beta_o1_skips += 1;
            self.era.push_rope_era(w_ab);
            self.drain_era();
            return true;
        }
        if w_ab.ts() == 0 {
            self.stats.beta_o1_skips += 1;
            let is_s0 = w_ab.sh() == 0;
            self.era.push_rope_era(w_ab);
            self.drain_era();
            return is_s0;
        }
        let (s_out, b_out) = self.eval_base_mt(&w_ab);
        self.era.push_rope_era(w_ab);
        self.era.push_bit_era(b_out);
        self.stats.l1_steps += 1;
        self.stats.query_beta_steps += 1;
        self.drain_era();
        s_out == 0
    }

    /// Thread-safe `EvalBase(rope)` with lock-free `OnceLock` fast-path and deadlock-free coalescing.
    pub fn eval_base_mt(&mut self, rope: &RopeRef) -> (i64, BitRef) {
        self.stats.l1_steps += 1;
        if rope.is_id() {
            return (0, BitRef::Empty);
        }
        let rc = rope.as_cell().unwrap();
        if let Some((s_c, b_c)) = rc.base_pt.get() {
            self.stats.memo_base_hits += 1;
            return (*s_c, b_c.clone());
        }

        // Deadlock-free actor waiter coalescing across threads (`BBox` never calls `eval_base_mt`!)
        let shard_idx = (rc.uid as usize) & (COALESCE_SHARDS - 1);
        let my_slot: Option<BaseWaitSlot> = if self.store.config.enable_actor_coalesce {
            let existing = {
                let mut map = self.store.inflight_base[shard_idx].lock().unwrap();
                if let Some((s_c, b_c)) = rc.base_pt.get() {
                    self.stats.memo_base_hits += 1;
                    return (*s_c, b_c.clone());
                }
                if let Some(waiter_slot) = map.get(&rc.uid) {
                    Err(waiter_slot.clone())
                } else {
                    let slot: BaseWaitSlot = Arc::new((Mutex::new(false), Condvar::new()));
                    map.insert(rc.uid, slot.clone());
                    Ok(slot)
                }
            };
            match existing {
                Err(waiter_slot) => {
                    self.stats.memo_base_coalesced += 1;
                    let (lock, cvar) = &*waiter_slot;
                    let mut done = lock.lock().unwrap();
                    while !*done {
                        done = cvar.wait(done).unwrap();
                    }
                    let (s_c, b_c) = rc.base_pt.get().expect("base_pt populated before notify");
                    return (*s_c, b_c.clone());
                }
                Ok(slot) => Some(slot),
            }
        } else {
            None
        };

        self.stats.memo_misses += 1;
        let (s_out, push, pop, rem) = self.eval_bbox(rope, false, 0, BitRef::Empty);
        self.stats.l1_steps += 1;
        self.stats.memo_write_steps += 1;
        let stripped = {
            let mut ctx = self.ctx();
            let cat_b = if rem.is_empty() {
                push
            } else if push.is_empty() {
                rem
            } else {
                ctx.bits().bit_cat(Pass::Move(push), Pass::Move(rem))
            };
            let st = ctx.bits().bit_strip_ones(Pass::Move(cat_b));
            ctx.emit_era_bit(pop);
            st
        };
        if stripped.length() > self.stats.max_bit_len {
            self.stats.max_bit_len = stripped.length();
        }
        if s_out > self.stats.max_slot {
            self.stats.max_slot = s_out;
        }
        if rc.base_pt.get().is_none() {
            if let Err((_, extra_b)) = rc.base_pt.set((s_out, stripped.clone())) {
                self.era.push_bit_era(extra_b);
            }
        }
        if let Some(slot) = my_slot {
            {
                let mut map = self.store.inflight_base[shard_idx].lock().unwrap();
                map.remove(&rc.uid);
            }
            let (lock, cvar) = &*slot;
            let mut done = lock.lock().unwrap();
            *done = true;
            cvar.notify_all();
        }
        (s_out, stripped)
    }

    /// Direct first-order `BBoxTest` + `DPDA` + `MemoLookup`/`MemoWrite` + `OrbJump` evaluator.
    pub fn eval_bbox(
        &mut self,
        mut rope: &RopeRef,
        mut rev: bool,
        s: i64,
        stk: BitRef,
    ) -> (i64, BitRef, BitRef, BitRef) {
        loop {
            self.stats.l1_steps += 1;
            self.stats.bbox_steps += 1;
            match rope.kind() {
                RopeKind::Id => return (s, BitRef::Empty, BitRef::Empty, stk),
                RopeKind::Rev => {
                    rope = rope.as_cell().unwrap().left.as_ref().unwrap();
                    rev = !rev;
                    self.ctx().note_move_rope(rope);
                    continue;
                }
                _ => {}
            }
            let (lo, ts, sh) = if rev {
                (rope.lo(), rope.ts() + rope.sh(), -rope.sh())
            } else {
                (rope.lo(), rope.ts(), rope.sh())
            };
            if s < lo || s >= ts {
                self.stats.bbox_skips += 1;
                let s_out = if s < lo { s } else { s + sh };
                return (s_out, BitRef::Empty, BitRef::Empty, stk);
            }
            if rope.kind() == RopeKind::Lift {
                let c = rope.as_cell().unwrap();
                let child = c.left.as_ref().unwrap();
                let dm = c.m;
                self.ctx().note_move_rope(child);
                let (s1, p, pop, rem) = self.eval_bbox(child, rev, s - dm, stk);
                self.stats.l1_steps += 1;
                self.stats.bbox_steps += 1;
                return (s1 + dm, p, pop, rem);
            }
            if rope.kind() == RopeKind::BShift {
                let c = rope.as_cell().unwrap();
                let (m, bk) = (c.m, c.k);
                let eff_bwd = if rev { !c.towards_b } else { c.towards_b };
                let r = s - m;
                if eff_bwd && r > 0 {
                    self.stats.l1_steps += 2;
                    self.stats.dpda_s1_steps += 1;
                    self.stats.dpda_s0_steps += 1;
                    let push = {
                        let mut ctx = self.ctx();
                        let zs = ctx.bits().mk_bit_zeros(U256::from_u64((bk - r) as u64));
                        ctx.bits().bit_cat(Pass::Move(zs), Pass::Share(&BitRef::One))
                    };
                    return (m, push, BitRef::Empty, stk);
                }
                self.stats.l1_steps += 1;
                self.stats.dpda_s0_steps += 1;
                if eff_bwd {
                    let push = self.ctx().bits().mk_bit_zeros(U256::from_u64(bk as u64));
                    return (m, push, BitRef::Empty, stk);
                }
                let lz = stk.lead_zeros();
                let bk_u = U256::from_u64(bk as u64);
                if lz >= bk_u {
                    let (pop, rem) = {
                        let mut ctx = self.ctx();
                        let pop = ctx.bits().mk_bit_zeros(bk_u);
                        let rem = ctx.bits().bit_drop(Pass::Move(stk), bk_u);
                        (pop, rem)
                    };
                    return (m, BitRef::Empty, pop, rem);
                }
                self.stats.dpda_s1_steps += 1;
                let lz_i64 = lz.as_u64() as i64;
                let (pop, rem) = {
                    let mut ctx = self.ctx();
                    let zs = ctx.bits().mk_bit_zeros(lz);
                    let pop = ctx.bits().bit_cat(Pass::Move(zs), Pass::Share(&BitRef::One));
                    let rem = if lz == stk.length() {
                        ctx.emit_era_bit(stk);
                        BitRef::Empty
                    } else {
                        ctx.bits().bit_drop(Pass::Move(stk), lz + U256::ONE)
                    };
                    (pop, rem)
                };
                return (m + bk - lz_i64, BitRef::Empty, pop, rem);
            }

            // MemoLookup on Cat / Pow
            self.stats.l1_steps += 1;
            let rc = rope.as_cell().unwrap();
            let hit = {
                let lock_opt = if rev {
                    rc.memo_rev.get()
                } else {
                    rc.memo_fwd.get()
                };
                if let Some(lock) = lock_opt {
                    let map = lock.read().unwrap();
                    let mut ctx = self.ctx();
                    ctx.ztrie_lookup(&map, s, &stk)
                } else {
                    None
                }
            };
            if let Some((s_out, push, pop, drop_pos)) = hit {
                let rem = self.ctx().bits().bit_drop(Pass::Move(stk), drop_pos);
                return (s_out, push, pop, rem);
            }
            self.stats.memo_misses += 1;

            let res = if rope.kind() == RopeKind::Pow {
                let base = rc.left.as_ref().unwrap();
                self.ctx().note_move_rope(base);
                self.eval_orb_jump(base, rev, rc.exp, s, stk)
            } else {
                let (u1, r1, u2, r2) = if rev {
                    (
                        rc.right.as_ref().unwrap(),
                        true,
                        rc.left.as_ref().unwrap(),
                        true,
                    )
                } else {
                    (
                        rc.left.as_ref().unwrap(),
                        false,
                        rc.right.as_ref().unwrap(),
                        false,
                    )
                };
                self.ctx().note_move_rope(u1);
                self.ctx().note_move_rope(u2);
                let t1 = self.eval_bbox(u1, r1, s, stk);
                self.stats.l1_steps += 1;
                let stk1 = if t1.1.is_empty() {
                    t1.3.clone()
                } else if t1.3.is_empty() {
                    t1.1.clone()
                } else {
                    self.ctx()
                        .bits()
                        .bit_cat(Pass::Share(&t1.1), Pass::Share(&t1.3))
                };
                let t2 = self.eval_bbox(u2, r2, t1.0, stk1);
                self.stats.l1_steps += 1;
                self.ctx().compose_tuples(t1, t2)
            };

            // MemoWrite
            self.stats.l1_steps += 1;
            {
                let lock = if rev {
                    rc.memo_rev.get_or_init(|| RwLock::new(FxHashMap::default()))
                } else {
                    rc.memo_fwd.get_or_init(|| RwLock::new(FxHashMap::default()))
                };
                let mut map = lock.write().unwrap();
                let mut ctx = self.ctx();
                ctx.ztrie_insert(&mut map, s, &res.2, res.0, &res.1);
            }
            return res;
        }
    }

    fn eval_orb_jump(
        &mut self,
        base: &RopeRef,
        rev: bool,
        mut exp: u128,
        mut s: i64,
        stk: BitRef,
    ) -> (i64, BitRef, BitRef, BitRef) {
        loop {
            self.stats.l1_steps += 1;
            self.stats.orb_jump_steps += 1;
            if exp == 0 || base.is_id() {
                return (s, BitRef::Empty, BitRef::Empty, stk);
            }
            if exp == 1 {
                return self.eval_bbox(base, rev, s, stk);
            }
            let (b_lo, b_ts, b_sh) = if rev {
                (base.lo(), base.ts() + base.sh(), -base.sh())
            } else {
                (base.lo(), base.ts(), base.sh())
            };
            if s < b_lo {
                self.stats.orb_jumps_fixed += 1;
                return (s, BitRef::Empty, BitRef::Empty, stk);
            }
            if s >= b_ts {
                self.stats.orb_jumps_shift += 1;
                if b_sh >= 0 {
                    return (s + (exp as i64) * b_sh, BitRef::Empty, BitRef::Empty, stk);
                }
                let steps_in_zone = ((s - b_ts) / (-b_sh) + 1) as u128;
                let t = exp.min(steps_in_zone);
                s += (t as i64) * b_sh;
                if t == exp {
                    return (s, BitRef::Empty, BitRef::Empty, stk);
                }
                exp -= t;
                continue;
            }
            if !self.store.config.enable_orbit_jump {
                return self.eval_orb_binsplit(base, rev, exp, s, stk);
            }
            let (s1, p1, pop1, rem1) = self.eval_bbox(base, rev, s, stk);
            self.stats.l1_steps += 1;
            self.stats.orb_jump_steps += 1;
            if s1 == s {
                if p1.length() == pop1.length() && self.ctx().bits().bit_eq_sync(&p1, &pop1) {
                    self.stats.orb_jumps_fixed += 1;
                    self.era.push_bit_era(p1);
                    let p_out = pop1.clone();
                    return (s, p_out, pop1, rem1);
                }
                if pop1.length() < p1.length() && self.ctx().bits().bit_is_prefix_sync(&pop1, &p1)
                {
                    self.stats.orb_jumps_contract += 1;
                    let tot_push = {
                        let mut ctx = self.ctx();
                        let u = ctx.bits().bit_drop(Pass::Move(p1), pop1.length());
                        let rep_u = ctx.bits().mk_bit_repeat(Pass::Move(u), U256::from_u128(exp));
                        ctx.bits().bit_cat(Pass::Share(&pop1), Pass::Move(rep_u))
                    };
                    return (s, tot_push, pop1, rem1);
                }
                if p1.length() < pop1.length() && self.ctx().bits().bit_is_prefix_sync(&p1, &pop1)
                {
                    let u = self.ctx().bits().bit_drop(Pass::Share(&pop1), p1.length());
                    let ul = u.length();
                    if u.is_all_ones() && rem1.is_all_ones() {
                        self.stats.orb_jumps_expand += 1;
                        let tot_pop = {
                            let mut ctx = self.ctx();
                            let rep_u =
                                ctx.bits().mk_bit_repeat(Pass::Move(u), U256::from_u128(exp));
                            ctx.bits().bit_cat(Pass::Share(&p1), Pass::Move(rep_u))
                        };
                        self.era.push_bit_era(pop1);
                        self.era.push_bit_era(rem1);
                        return (s, p1, tot_pop, BitRef::Empty);
                    }
                    let m = self.ctx().bits().bit_count_prefix_repeats_sync(
                        &rem1,
                        &u,
                        U256::from_u128(exp - 1),
                    );
                    if !m.is_zero() {
                        self.stats.orb_jumps_expand += 1;
                        let t_jumped = U256::ONE + m;
                        let (pop_t, rem_t) = {
                            let mut ctx = self.ctx();
                            let rep_u = ctx.bits().mk_bit_repeat(Pass::Move(u), t_jumped);
                            let pop_t = ctx.bits().bit_cat(Pass::Share(&p1), Pass::Move(rep_u));
                            let rem_t = ctx.bits().bit_drop(Pass::Move(rem1), m.mul(ul));
                            (pop_t, rem_t)
                        };
                        self.era.push_bit_era(pop1);
                        if t_jumped == U256::from_u128(exp) {
                            return (s, p1, pop_t, rem_t);
                        }
                        let stk_next = self
                            .ctx()
                            .bits()
                            .bit_cat(Pass::Share(&p1), Pass::Share(&rem_t));
                        let t2 = self.eval_orb_jump(base, rev, exp - t_jumped.lo, s, stk_next);
                        self.stats.l1_steps += 1;
                        return self.ctx().compose_tuples((s, p1, pop_t, rem_t), t2);
                    }
                    self.era.push_bit_era(u);
                }
            }
            let stk1 = self
                .ctx()
                .bits()
                .bit_cat(Pass::Share(&p1), Pass::Share(&rem1));
            let t2 = if exp == 2 {
                self.eval_bbox(base, rev, s1, stk1)
            } else if exp <= 4 {
                self.eval_orb_jump(base, rev, exp - 1, s1, stk1)
            } else {
                self.eval_orb_binsplit(base, rev, exp - 1, s1, stk1)
            };
            self.stats.l1_steps += 1;
            return self.ctx().compose_tuples((s1, p1, pop1, rem1), t2);
        }
    }

    fn eval_orb_binsplit(
        &mut self,
        base: &RopeRef,
        rev: bool,
        exp: u128,
        s: i64,
        stk: BitRef,
    ) -> (i64, BitRef, BitRef, BitRef) {
        self.stats.orb_binary_splits += 1;
        if exp == 1 {
            return self.eval_bbox(base, rev, s, stk);
        }
        let half = exp >> 1;
        let t1 = self.eval_orb_jump(base, rev, half, s, stk);
        self.stats.l1_steps += 1;
        self.stats.orb_jump_steps += 1;
        let stk1 = self
            .ctx()
            .bits()
            .bit_cat(Pass::Share(&t1.1), Pass::Share(&t1.3));
        let t2 = self.eval_orb_jump(base, rev, exp - half, t1.0, stk1);
        self.stats.l1_steps += 1;
        self.ctx().compose_tuples(t1, t2)
    }
}
