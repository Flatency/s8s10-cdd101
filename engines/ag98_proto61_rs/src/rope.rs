//! Zero-global 4-kind `GCSafeRope` (`Id | Shift | Cat | Rev`, **72 bytes**) + Zero-Alloc `InlineShift` fast-path,
//! 100% Lean 4.24.0 guarded `_collapse_same` (Branch A + 12B Branch B) & `_push_shift`
//! (14C Non-Tight Head-On Case 1 & 2), Pure Single-Owner AVL (`Arc::strong_count == 1` + strict-progress guard),
//! O(1) boundary mirror cancellation, cycle-free `Arc` + `Weak` `_rev_ref`,
//! and Inline Fixed-Width `K = 8` / `K = 16` SoA Ring-Buffer FIFO Cache per `Cat` node.

use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};
use std::mem::ManuallyDrop;
use std::ptr;
use std::sync::atomic::{AtomicIsize, AtomicPtr, AtomicU32, Ordering};
use std::sync::{Arc, Mutex, Weak};
use std::time::Instant;

use crate::bits::{
    bit_1, bit_len, bit_lz, bit_tz, fast_is_prefix, BitSlp, DyadicInterval, LocalBitOps,
};

/// Ultra-fast zero-dependency integer hasher for `u64` keys in per-object `ZOverflowTable`.
#[derive(Default)]
pub struct FxHasher {
    hash: u64,
}

impl Hasher for FxHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.hash = self.hash.rotate_left(5) ^ (b as u64);
            self.hash = self.hash.wrapping_mul(0x517cc1b727220a95);
        }
    }

    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.hash = (self.hash.rotate_left(5) ^ i).wrapping_mul(0x517cc1b727220a95);
    }

    #[inline]
    fn finish(&self) -> u64 {
        self.hash
    }
}

pub type FxMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;

pub const CACHE_EMPTY: u64 = u64::MAX;

#[repr(u8)]
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum RopeKind {
    Id = 0,
    Shift = 1,
    Cat = 2,
    Rev = 3,
}

#[repr(u8)]
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum PolClass {
    Id = 0,
    L = 1,
    R = 2,
    LR = 3,
    Mix = 4,
}

#[repr(C)]
#[derive(Copy, Clone, Debug)]
pub struct ShiftOp {
    pub m: u64,
    pub delta: i64,
}

/// Zero-allocation inline shift (16 bytes, `Copy`) for the 99% common case where
/// `m, lo <= u32::MAX` and `delta` fits in `i32`. Eliminates millions of `Arc` allocs!
#[repr(C)]
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct InlineShift {
    pub m: u32,
    pub lo: u32,
    pub delta: i32,
    pub flags: u8, // bit0=all_safe, bit1=towards_b, bit2=is_mix
    pub _pad: [u8; 3],
}

const FLAG_ALL_SAFE: u8 = 1 << 0;
const FLAG_TOWARDS_B: u8 = 1 << 1;
const FLAG_IS_MIX: u8 = 1 << 2;
const FLAG_CACHE_K16: u8 = 1 << 2; // on GCSafeRope.flags

impl InlineShift {
    #[inline]
    pub const fn new(m: u32, delta: i32, lo: u32, safe: bool, towards_b: bool, is_mix: bool) -> Self {
        let mut flags = 0u8;
        if safe {
            flags |= FLAG_ALL_SAFE;
        }
        if towards_b {
            flags |= FLAG_TOWARDS_B;
        }
        if is_mix {
            flags |= FLAG_IS_MIX;
        }
        Self {
            m,
            lo,
            delta,
            flags,
            _pad: [0; 3],
        }
    }

    #[inline]
    pub const fn all_safe(self) -> bool {
        (self.flags & FLAG_ALL_SAFE) != 0
    }

    #[inline]
    pub const fn towards_b(self) -> bool {
        (self.flags & FLAG_TOWARDS_B) != 0
    }

    #[inline]
    pub const fn is_mix(self) -> bool {
        (self.flags & FLAG_IS_MIX) != 0
    }

    #[inline]
    pub const fn pol(self) -> PolClass {
        if self.is_mix() {
            PolClass::Mix
        } else if self.towards_b() {
            PolClass::R
        } else {
            PolClass::L
        }
    }

    #[inline]
    pub const fn flipped(self) -> Self {
        Self {
            flags: self.flags ^ FLAG_TOWARDS_B,
            ..self
        }
    }

    #[inline]
    pub const fn marked_heavy(self) -> Self {
        Self {
            flags: (self.flags & !FLAG_ALL_SAFE) | FLAG_IS_MIX,
            ..self
        }
    }

    #[inline]
    pub const fn bbox(self) -> (u64, i64, i64) {
        let m = self.m as i64;
        let lo = self.lo as i64;
        let d = self.delta as i64;
        let (ts, sh) = if d > 0 {
            if self.towards_b() {
                (m + d + 1, -d)
            } else {
                (m + 1, d)
            }
        } else if self.towards_b() {
            (lo, -d)
        } else {
            (lo - d, d)
        };
        (self.lo as u64, ts, sh)
    }
}

/// Compact 24-byte `Rope` value: `Id` (0 heap), `Shift(InlineShift)` (0 heap!),
/// or `Node(Arc<GCSafeRope>)` (only for `Cat`, `Rev`, or >32-bit shifts).
#[derive(Clone)]
pub enum Rope {
    Id,
    Shift(InlineShift),
    Node(Arc<GCSafeRope>),
}

impl Rope {
    #[inline]
    pub fn is_id(&self) -> bool {
        matches!(self, Rope::Id)
    }

    #[inline]
    pub fn pol(&self) -> PolClass {
        match self {
            Rope::Id => PolClass::Id,
            Rope::Shift(s) => s.pol(),
            Rope::Node(n) => n.pol,
        }
    }
}

#[repr(C)]
pub union RopePayload {
    pub shift: ShiftOp,
    pub cat: ManuallyDrop<(Arc<GCSafeRope>, Arc<GCSafeRope>)>,
    pub rev: ManuallyDrop<(Arc<GCSafeRope>, usize)>,
}

/// One value slot in a `Cat` node's fixed-width K-slot cache (24 bytes; keys stored separately in 1 L1 cache line!).
#[repr(C)]
#[derive(Clone)]
pub struct CacheSlot {
    pub s_out: u64,
    pub pop: BitSlp,
    pub push: BitSlp,
}

impl CacheSlot {
    pub const EMPTY: Self = Self {
        s_out: 0,
        pop: BitSlp::EMPTY,
        push: BitSlp::EMPTY,
    };
}

/// Pure-zeros leaf inside a `ZBranch` (mirrors `proto61_s8s10.py` Z-Node Patricia Trie).
#[derive(Clone)]
pub struct ZeroOnlyLeaf {
    pub zero_len: u64,
    pub s_out: u64,
    pub push: BitSlp,
    pub full_pop: BitSlp,
}

#[derive(Clone)]
pub enum ZTrieNode {
    Leaf {
        edge: BitSlp,
        s_out: u64,
        push: BitSlp,
        full_pop: BitSlp,
    },
    Branch {
        edge: BitSlp,
        zleaf: Option<Box<ZeroOnlyLeaf>>,
        zmap: FxMap<u64, ZTrieNode>,
    },
}

impl ZTrieNode {
    #[inline]
    fn edge(&self) -> &BitSlp {
        match self {
            ZTrieNode::Leaf { edge, .. } | ZTrieNode::Branch { edge, .. } => edge,
        }
    }

    #[inline]
    fn set_edge(&mut self, new_edge: BitSlp) {
        match self {
            ZTrieNode::Leaf { edge, .. } | ZTrieNode::Branch { edge, .. } => *edge = new_edge,
        }
    }
}

/// Per-`Cat` lazy Z-Node overflow trie (allocated ONLY if >K distinct entries hit one hot `Cat` node).
pub struct ZOverflowTable {
    pub roots: FxMap<u64, ZTrieNode>,
}

impl ZOverflowTable {
    pub fn new() -> Self {
        Self {
            roots: FxMap::default(),
        }
    }

    pub fn lookup(
        &self,
        bits: &mut LocalBitOps,
        key: u64,
        stk: &BitSlp,
        ops: &mut u64,
    ) -> Option<(u64, BitSlp, BitSlp, BitSlp)> {
        *ops += 1;
        let mut node = self.roots.get(&key)?;
        let mut cur = stk.clone();
        loop {
            *ops += 1;
            let e = node.edge();
            let el = bit_len(e);
            if el > 0 {
                let matched = match fast_is_prefix(&cur, e) {
                    Some(m) => m,
                    None => {
                        let cl = bit_len(&cur);
                        if cl < el {
                            false
                        } else {
                            let elz = bit_lz(e);
                            let clz = bit_lz(&cur);
                            if elz == el {
                                clz >= el
                            } else if clz != elz {
                                false
                            } else if el == elz + 1 {
                                true
                            } else {
                                let pref = bits.take_bits(&cur, el);
                                bits.eq(&pref, e)
                            }
                        }
                    }
                };
                if !matched {
                    return None;
                }
                cur = bits.drop_bits(&cur, el);
            }
            match node {
                ZTrieNode::Leaf {
                    s_out,
                    push,
                    full_pop,
                    ..
                } => return Some((*s_out, push.clone(), full_pop.clone(), cur)),
                ZTrieNode::Branch { zleaf, zmap, .. } => {
                    let lz = bit_lz(&cur);
                    if let Some(zl) = zleaf {
                        if lz >= zl.zero_len {
                            let rem = bits.drop_bits(&cur, zl.zero_len);
                            return Some((zl.s_out, zl.push.clone(), zl.full_pop.clone(), rem));
                        }
                    }
                    if lz == bit_len(&cur) {
                        return None;
                    }
                    node = zmap.get(&lz)?;
                    cur = bits.drop_bits(&cur, lz + 1);
                }
            }
        }
    }

    fn insert_node(
        slot: &mut ZTrieNode,
        bits: &mut LocalBitOps,
        rem: BitSlp,
        full_pop: BitSlp,
        s_out: u64,
        push: BitSlp,
        ops: &mut u64,
    ) {
        *ops += 1;
        let el = bit_len(slot.edge());
        let lcp_len = if el == 0 {
            0
        } else {
            bits.lcp(slot.edge(), &rem)
        };
        if lcp_len < el {
            if lcp_len == bit_len(&rem) {
                *slot = ZTrieNode::Leaf {
                    edge: rem,
                    s_out,
                    push,
                    full_pop,
                };
                return;
            }
            let pref = bits.take_bits(slot.edge(), lcp_len);
            let cut = lcp_len - bit_tz(&pref);
            let common = if cut < lcp_len {
                bits.take_bits(&pref, cut)
            } else {
                pref
            };
            let old_suf = bits.drop_bits(slot.edge(), cut);
            let new_suf = bits.drop_bits(&rem, cut);
            let mut old_node = std::mem::replace(
                slot,
                ZTrieNode::Leaf {
                    edge: BitSlp::EMPTY,
                    s_out: 0,
                    push: BitSlp::EMPTY,
                    full_pop: BitSlp::EMPTY,
                },
            );
            let mut zmap: FxMap<u64, ZTrieNode> = FxMap::default();
            let mut zleaf: Option<Box<ZeroOnlyLeaf>> = None;
            let oz = bit_lz(&old_suf);
            let nz = bit_lz(&new_suf);
            if oz == bit_len(&old_suf) {
                if let ZTrieNode::Leaf {
                    s_out: os,
                    push: op,
                    full_pop: ofp,
                    ..
                } = old_node
                {
                    zleaf = Some(Box::new(ZeroOnlyLeaf {
                        zero_len: oz,
                        s_out: os,
                        push: op,
                        full_pop: ofp,
                    }));
                }
            } else {
                let oe = bits.drop_bits(&old_suf, oz + 1);
                old_node.set_edge(oe);
                zmap.insert(oz, old_node);
            }
            if nz == bit_len(&new_suf) {
                zleaf = Some(Box::new(ZeroOnlyLeaf {
                    zero_len: nz,
                    s_out,
                    push,
                    full_pop,
                }));
            } else {
                let ne = bits.drop_bits(&new_suf, nz + 1);
                zmap.insert(
                    nz,
                    ZTrieNode::Leaf {
                        edge: ne,
                        s_out,
                        push,
                        full_pop,
                    },
                );
            }
            *slot = ZTrieNode::Branch {
                edge: common,
                zleaf,
                zmap,
            };
            return;
        }

        match slot {
            ZTrieNode::Leaf {
                s_out: os,
                push: op,
                full_pop: ofp,
                ..
            } => {
                *os = s_out;
                *op = push;
                *ofp = full_pop;
            }
            ZTrieNode::Branch { edge, zleaf, zmap } => {
                let rem2 = bits.drop_bits(&rem, el);
                if rem2.is_none() {
                    let e = edge.clone();
                    *slot = ZTrieNode::Leaf {
                        edge: e,
                        s_out,
                        push,
                        full_pop,
                    };
                    return;
                }
                let lz = bit_lz(&rem2);
                if lz == bit_len(&rem2) {
                    *zleaf = Some(Box::new(ZeroOnlyLeaf {
                        zero_len: lz,
                        s_out,
                        push,
                        full_pop,
                    }));
                    return;
                }
                let rem3 = bits.drop_bits(&rem2, lz + 1);
                if let Some(child) = zmap.get_mut(&lz) {
                    Self::insert_node(child, bits, rem3, full_pop, s_out, push, ops);
                } else {
                    zmap.insert(
                        lz,
                        ZTrieNode::Leaf {
                            edge: rem3,
                            s_out,
                            push,
                            full_pop,
                        },
                    );
                }
            }
        }
    }

    pub fn insert(
        &mut self,
        bits: &mut LocalBitOps,
        key: u64,
        full_pop: BitSlp,
        s_out: u64,
        push: BitSlp,
        ops: &mut u64,
    ) {
        *ops += 1;
        if let Some(root) = self.roots.get_mut(&key) {
            let rem = full_pop.clone();
            Self::insert_node(root, bits, rem, full_pop, s_out, push, ops);
        } else {
            self.roots.insert(
                key,
                ZTrieNode::Leaf {
                    edge: full_pop.clone(),
                    s_out,
                    push,
                    full_pop,
                },
            );
        }
    }
}

/// Fixed-width K-slot SoA ring-buffer FIFO cache (+ optional lazy Z-Node overflow on >K hot nodes).
/// `keys: [u64; 8]` fits in EXACTLY 1 L1 cache line (64B) so cache misses never touch `slots`!
/// K = 8 -> 272 bytes (same as v1!); K = 16 -> 528 bytes (same as v1!).
#[repr(C)]
pub struct CatCache<const K: usize> {
    pub lock: AtomicU32,                       // 4B (0 = unlocked, 1 = locked)
    pub count: u16,                            // 2B (0..=K)
    pub head: u16,                             // 2B (FIFO ring-buffer write pointer 0..K)
    pub overflow: Option<Box<ZOverflowTable>>, // 8B (None on 99.5%+ of Cat nodes!)
    pub keys: [u64; K],                        // 8 * K bytes (K=8 -> 1 L1 cache line!)
    pub slots: [CacheSlot; K],                 // 24 * K bytes
}

impl<const K: usize> CatCache<K> {
    pub fn new() -> Self {
        Self {
            lock: AtomicU32::new(0),
            count: 0,
            head: 0,
            overflow: None,
            keys: [CACHE_EMPTY; K],
            slots: [CacheSlot::EMPTY; K],
        }
    }

    #[inline]
    fn acquire(&self) {
        while self
            .lock
            .compare_exchange_weak(0, 1, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            std::hint::spin_loop();
        }
    }

    #[inline]
    fn release(&self) {
        self.lock.store(0, Ordering::Release);
    }
}

pub type CatCache8 = CatCache<8>;
pub type CatCache16 = CatCache<16>;

/// Global live `GCSafeRope` counter proving 0 `Arc` reference cycles on drop.
pub static LIVE_ROPES: AtomicIsize = AtomicIsize::new(0);

#[inline]
pub fn live_ropes_count() -> isize {
    LIVE_ROPES.load(Ordering::Relaxed)
}

/// Zero-global 4-kind `GCSafeRope` — compact **72-byte** payload (`x86_64` Windows; -8B vs v3!).
#[repr(C)]
pub struct GCSafeRope {
    pub lo: u64,                           // offset  0 (8B)
    pub ts: i64,                           // offset  8 (8B)
    pub sh: i64,                           // offset 16 (8B)
    pub payload: RopePayload,              // offset 24 (16B)
    pub rev_weak: Mutex<Weak<GCSafeRope>>, // offset 40 (16B on x86_64 Windows)
    pub cat_cache: AtomicPtr<u8>,          // offset 56 (8B) — null until POL_MIX Cat eval
    pub depth: u32,                        // offset 64 (4B)
    pub kind: RopeKind,                    // offset 68 (1B)
    pub pol: PolClass,                     // offset 69 (1B)
    pub flags: u8,                         // offset 70 (1B)
    pub _pad: u8,                          // offset 71 (1B) -> 72B exact!
}

unsafe impl Send for GCSafeRope {}
unsafe impl Sync for GCSafeRope {}

impl Drop for GCSafeRope {
    fn drop(&mut self) {
        LIVE_ROPES.fetch_sub(1, Ordering::Relaxed);
        let cptr = self.cat_cache.swap(ptr::null_mut(), Ordering::AcqRel);
        if !cptr.is_null() {
            unsafe {
                if (self.flags & FLAG_CACHE_K16) != 0 {
                    drop(Box::from_raw(cptr as *mut CatCache16));
                } else {
                    drop(Box::from_raw(cptr as *mut CatCache8));
                }
            }
        }
        if self.depth <= 64 {
            // Fast zero-alloc direct drop for 99.99%+ of AVL-balanced ropes!
            unsafe {
                match self.kind {
                    RopeKind::Cat => ManuallyDrop::drop(&mut self.payload.cat),
                    RopeKind::Rev => ManuallyDrop::drop(&mut self.payload.rev),
                    RopeKind::Id | RopeKind::Shift => {}
                }
            }
            return;
        }
        // Iterative worklist fallback for pathologically deep chains (>64 depth): 100% stack-overflow proof!
        let mut stack: Vec<Arc<GCSafeRope>> = Vec::with_capacity(64);
        unsafe {
            match self.kind {
                RopeKind::Cat => {
                    let (l, r) = ManuallyDrop::take(&mut self.payload.cat);
                    self.kind = RopeKind::Id;
                    stack.push(l);
                    stack.push(r);
                }
                RopeKind::Rev => {
                    let (c, _) = ManuallyDrop::take(&mut self.payload.rev);
                    self.kind = RopeKind::Id;
                    stack.push(c);
                }
                RopeKind::Id | RopeKind::Shift => {}
            }
        }
        while let Some(arc) = stack.pop() {
            if let Ok(mut inner) = Arc::try_unwrap(arc) {
                unsafe {
                    match inner.kind {
                        RopeKind::Cat => {
                            let (l, r) = ManuallyDrop::take(&mut inner.payload.cat);
                            inner.kind = RopeKind::Id;
                            stack.push(l);
                            stack.push(r);
                        }
                        RopeKind::Rev => {
                            let (c, _) = ManuallyDrop::take(&mut inner.payload.rev);
                            inner.kind = RopeKind::Id;
                            stack.push(c);
                        }
                        RopeKind::Id | RopeKind::Shift => {}
                    }
                }
            }
        }
    }
}

impl GCSafeRope {
    #[inline]
    pub fn all_safe(&self) -> bool {
        (self.flags & FLAG_ALL_SAFE) != 0
    }

    #[inline]
    pub fn towards_b(&self) -> bool {
        (self.flags & FLAG_TOWARDS_B) != 0
    }

    #[inline]
    pub fn shift_op(&self) -> ShiftOp {
        debug_assert_eq!(self.kind, RopeKind::Shift);
        unsafe { self.payload.shift }
    }

    #[inline]
    pub fn cat_children(&self) -> (&Arc<GCSafeRope>, &Arc<GCSafeRope>) {
        debug_assert_eq!(self.kind, RopeKind::Cat);
        unsafe { (&self.payload.cat.0, &self.payload.cat.1) }
    }

    #[inline]
    pub fn rev_child(&self) -> &Arc<GCSafeRope> {
        debug_assert_eq!(self.kind, RopeKind::Rev);
        unsafe { &self.payload.rev.0 }
    }

    #[inline]
    pub fn eff_depth(&self) -> u32 {
        if self.kind == RopeKind::Rev {
            self.rev_child().depth
        } else {
            self.depth
        }
    }
}

/// Unboxed 24-byte shift descriptor used in scratch Vecs (zero Arc allocations during push/cat/rev!).
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct ShiftDesc {
    pub m: u64,
    pub delta: i64,
    pub lo: u64,
    pub all_safe: bool,
    pub towards_b: bool,
    pub is_mix: bool,
}

impl ShiftDesc {
    #[inline]
    pub fn from_inline(s: InlineShift) -> Self {
        Self {
            m: s.m as u64,
            delta: s.delta as i64,
            lo: s.lo as u64,
            all_safe: s.all_safe(),
            towards_b: s.towards_b(),
            is_mix: s.is_mix(),
        }
    }

    #[inline]
    pub fn from_node(n: &GCSafeRope) -> Self {
        let s = n.shift_op();
        Self {
            m: s.m,
            delta: s.delta,
            lo: n.lo,
            all_safe: n.all_safe(),
            towards_b: n.towards_b(),
            is_mix: n.pol == PolClass::Mix,
        }
    }
}

#[derive(Clone, Debug)]
pub struct RopeConfig {
    pub enable_fast: bool,
    pub enable_neg: bool,
    pub enable_single_owner_avl: bool,
    pub fast_max_len: usize,
    pub cache_k: usize,             // 8 (default), 16, or 0 (disabled)
    pub enable_overflow_trie: bool, // false = pure fixed-K FIFO ring; true = K-inline + Z-Node overflow
}

impl Default for RopeConfig {
    fn default() -> Self {
        Self {
            enable_fast: true,
            enable_neg: true,
            enable_single_owner_avl: true,
            fast_max_len: 8,
            cache_k: 8,
            enable_overflow_trie: false,
        }
    }
}

pub struct GCSafeRopeOps {
    pub cfg: RopeConfig,
    pub ops: u64,
    pub shift_ops: u64,
    pub allocated: u64,
    pub mirror_cancels: u64,
    pub rev_weak_hits: u64,
    pub safe_cancel_violations: u64,
    pub branch_b_guard_blocks: u64,
    pub headon_nontight_guard_blocks: u64,
    pub avl_rotations: u64,
    pub single_owner_rotations: u64,
    pub shared_split_blocks: u64,

    // Reusable zero-alloc scratch buffers for polarized cat / rev / push_through
    scratch_st: Vec<ShiftDesc>,
    scratch_b: Vec<ShiftDesc>,
    scratch_pend: Vec<ShiftDesc>,
    scratch_l: Vec<ShiftDesc>,
    scratch_r: Vec<ShiftDesc>,
    scratch_out: Vec<ShiftDesc>,
}

impl GCSafeRopeOps {
    pub fn new(cfg: RopeConfig) -> Self {
        Self {
            cfg,
            ops: 0,
            shift_ops: 0,
            allocated: 0,
            mirror_cancels: 0,
            rev_weak_hits: 0,
            safe_cancel_violations: 0,
            branch_b_guard_blocks: 0,
            headon_nontight_guard_blocks: 0,
            avl_rotations: 0,
            single_owner_rotations: 0,
            shared_split_blocks: 0,
            scratch_st: Vec::with_capacity(32),
            scratch_b: Vec::with_capacity(16),
            scratch_pend: Vec::with_capacity(16),
            scratch_l: Vec::with_capacity(16),
            scratch_r: Vec::with_capacity(16),
            scratch_out: Vec::with_capacity(16),
        }
    }

    #[inline]
    fn alloc_rope(&mut self, r: GCSafeRope) -> Arc<GCSafeRope> {
        self.allocated += 1;
        LIVE_ROPES.fetch_add(1, Ordering::Relaxed);
        Arc::new(r)
    }

    #[inline]
    fn materialize_shift(&mut self, s: InlineShift) -> Arc<GCSafeRope> {
        let (lo, ts, sh) = s.bbox();
        let mut flags = 0u8;
        if s.all_safe() {
            flags |= FLAG_ALL_SAFE;
        }
        if s.towards_b() {
            flags |= FLAG_TOWARDS_B;
        }
        if self.cfg.cache_k == 16 {
            flags |= FLAG_CACHE_K16;
        }
        self.alloc_rope(GCSafeRope {
            lo,
            ts,
            sh,
            payload: RopePayload {
                shift: ShiftOp {
                    m: s.m as u64,
                    delta: s.delta as i64,
                },
            },
            rev_weak: Mutex::new(Weak::new()),
            cat_cache: AtomicPtr::new(ptr::null_mut()),
            depth: 1,
            kind: RopeKind::Shift,
            pol: s.pol(),
            flags,
            _pad: 0,
        })
    }

    #[inline]
    fn materialize(&mut self, r: Rope) -> Option<Arc<GCSafeRope>> {
        match r {
            Rope::Id => None,
            Rope::Shift(s) => Some(self.materialize_shift(s)),
            Rope::Node(n) => Some(n),
        }
    }

    #[inline]
    pub fn mk_shift(
        &mut self,
        m: u64,
        delta: i64,
        lo: u64,
        safe: bool,
        towards_b: bool,
        force_mix: bool,
    ) -> Rope {
        self.ops += 1;
        if delta == 0 {
            return Rope::Id;
        }
        let is_mix = force_mix || !self.cfg.enable_fast;
        if m <= (u32::MAX as u64)
            && lo <= (u32::MAX as u64)
            && delta >= (i32::MIN as i64)
            && delta <= (i32::MAX as i64)
        {
            return Rope::Shift(InlineShift::new(
                m as u32,
                delta as i32,
                lo as u32,
                safe,
                towards_b,
                is_mix,
            ));
        }
        let (ts, sh) = if delta > 0 {
            if towards_b {
                ((m as i64) + delta + 1, -delta)
            } else {
                ((m as i64) + 1, delta)
            }
        } else if towards_b {
            (lo as i64, -delta)
        } else {
            ((lo as i64) - delta, delta)
        };
        let pol = if is_mix {
            PolClass::Mix
        } else if towards_b {
            PolClass::R
        } else {
            PolClass::L
        };
        let mut flags = 0u8;
        if safe {
            flags |= FLAG_ALL_SAFE;
        }
        if towards_b {
            flags |= FLAG_TOWARDS_B;
        }
        if self.cfg.cache_k == 16 {
            flags |= FLAG_CACHE_K16;
        }
        Rope::Node(self.alloc_rope(GCSafeRope {
            lo,
            ts,
            sh,
            payload: RopePayload {
                shift: ShiftOp { m, delta },
            },
            rev_weak: Mutex::new(Weak::new()),
            cat_cache: AtomicPtr::new(ptr::null_mut()),
            depth: 1,
            kind: RopeKind::Shift,
            pol,
            flags,
            _pad: 0,
        }))
    }

    #[inline]
    fn desc_to_rope(&mut self, d: ShiftDesc, force_mix: bool) -> Rope {
        self.mk_shift(d.m, d.delta, d.lo, d.all_safe, d.towards_b, force_mix || d.is_mix)
    }

    /// Zero-clone owned version of `mark_heavy`: moves `Rope::Node` untouched when already `PolClass::Mix`!
    #[inline]
    pub fn mark_heavy_owned(&mut self, r: Rope) -> Rope {
        match r {
            Rope::Id => Rope::Id,
            Rope::Shift(s) => {
                if s.is_mix() {
                    Rope::Shift(s)
                } else {
                    self.ops += 1;
                    Rope::Shift(s.marked_heavy())
                }
            }
            Rope::Node(node) => {
                if node.pol == PolClass::Mix {
                    return Rope::Node(node);
                }
                match node.kind {
                    RopeKind::Shift => {
                        let s = node.shift_op();
                        self.mk_shift(s.m, s.delta, node.lo, false, node.towards_b(), true)
                    }
                    RopeKind::Cat => {
                        let (l, rr) = node.cat_children();
                        self.mk_cat_arcs(Arc::clone(l), Arc::clone(rr), PolClass::Mix)
                    }
                    RopeKind::Rev | RopeKind::Id => Rope::Node(node),
                }
            }
        }
    }

    pub fn mark_heavy(&mut self, r: &Rope) -> Rope {
        match r {
            Rope::Id => Rope::Id,
            Rope::Shift(s) => {
                if s.is_mix() {
                    Rope::Shift(*s)
                } else {
                    self.ops += 1;
                    Rope::Shift(s.marked_heavy())
                }
            }
            Rope::Node(node) => {
                if node.pol == PolClass::Mix {
                    return Rope::Node(Arc::clone(node));
                }
                match node.kind {
                    RopeKind::Shift => {
                        let s = node.shift_op();
                        self.mk_shift(s.m, s.delta, node.lo, false, node.towards_b(), true)
                    }
                    RopeKind::Cat => {
                        let (l, rr) = node.cat_children();
                        self.mk_cat_arcs(Arc::clone(l), Arc::clone(rr), PolClass::Mix)
                    }
                    RopeKind::Rev | RopeKind::Id => Rope::Node(Arc::clone(node)),
                }
            }
        }
    }

    #[inline]
    fn mk_cat_arcs(&mut self, na: Arc<GCSafeRope>, nb: Arc<GCSafeRope>, pol: PolClass) -> Rope {
        self.ops += 1;
        let dep = na.depth.max(nb.depth) + 1;
        let lo = na.lo.min(nb.lo);
        let ts = na.ts.max(nb.ts - na.sh);
        let sh = na.sh + nb.sh;
        let mut flags = 0u8;
        if na.all_safe() && nb.all_safe() {
            flags |= FLAG_ALL_SAFE;
        }
        if self.cfg.cache_k == 16 {
            flags |= FLAG_CACHE_K16;
        }
        Rope::Node(self.alloc_rope(GCSafeRope {
            lo,
            ts,
            sh,
            payload: RopePayload {
                cat: ManuallyDrop::new((na, nb)),
            },
            rev_weak: Mutex::new(Weak::new()),
            cat_cache: AtomicPtr::new(ptr::null_mut()),
            depth: dep,
            kind: RopeKind::Cat,
            pol,
            flags,
            _pad: 0,
        }))
    }

    pub fn mk_cat_raw(&mut self, a: Rope, b: Rope, pol: PolClass) -> Rope {
        match (a, b) {
            (Rope::Id, b) => b,
            (a, Rope::Id) => a,
            (a, b) => {
                let na = self.materialize(a).unwrap();
                let nb = self.materialize(b).unwrap();
                self.mk_cat_arcs(na, nb, pol)
            }
        }
    }

    fn fold_descs(&mut self, ops: &[ShiftDesc], pol: PolClass) -> Rope {
        let force_mix = pol == PolClass::Mix;
        match ops.len() {
            0 => Rope::Id,
            1 => self.desc_to_rope(ops[0], force_mix),
            2 => {
                let l = self.desc_to_rope(ops[0], force_mix);
                let r = self.desc_to_rope(ops[1], force_mix);
                self.mk_cat_raw(l, r, pol)
            }
            n => {
                let mid = n / 2;
                let l = self.fold_descs(&ops[..mid], pol);
                let r = self.fold_descs(&ops[mid..], pol);
                self.mk_cat_raw(l, r, pol)
            }
        }
    }

    pub fn flatten_into(&mut self, r: &Rope, out: &mut Vec<ShiftDesc>) {
        match r {
            Rope::Id => {}
            Rope::Shift(s) => {
                self.shift_ops += 1;
                out.push(ShiftDesc::from_inline(*s));
            }
            Rope::Node(root) => {
                let mut stk: Vec<&GCSafeRope> = Vec::with_capacity(8);
                stk.push(root.as_ref());
                while let Some(cur) = stk.pop() {
                    match cur.kind {
                        RopeKind::Shift => {
                            self.shift_ops += 1;
                            out.push(ShiftDesc::from_node(cur));
                        }
                        RopeKind::Cat => {
                            let (l, rr) = cur.cat_children();
                            stk.push(rr.as_ref());
                            stk.push(l.as_ref());
                        }
                        RopeKind::Id | RopeKind::Rev => {}
                    }
                }
            }
        }
    }

    #[inline]
    fn is_mirror_arcs(a: &Arc<GCSafeRope>, b: &Arc<GCSafeRope>) -> bool {
        if a.kind == RopeKind::Rev && Arc::ptr_eq(a.rev_child(), b) {
            return true;
        }
        if b.kind == RopeKind::Rev && Arc::ptr_eq(b.rev_child(), a) {
            return true;
        }
        if a.kind == RopeKind::Shift && b.kind == RopeKind::Shift {
            let sa = a.shift_op();
            let sb = b.shift_op();
            return a.towards_b() != b.towards_b()
                && sa.m == sb.m
                && sa.delta == sb.delta
                && a.lo == b.lo;
        }
        false
    }

    #[inline]
    fn is_mirror_inline_arc(s: InlineShift, n: &GCSafeRope) -> bool {
        if n.kind == RopeKind::Shift {
            let sn = n.shift_op();
            return s.towards_b() != n.towards_b()
                && (s.m as u64) == sn.m
                && (s.delta as i64) == sn.delta
                && (s.lo as u64) == n.lo;
        }
        false
    }

    #[inline]
    fn is_so_splittable(r: &Arc<GCSafeRope>) -> bool {
        if r.kind == RopeKind::Cat {
            Arc::strong_count(r) == 1
        } else if r.kind == RopeKind::Rev {
            Arc::strong_count(r) == 1
                && r.rev_child().kind == RopeKind::Cat
                && Arc::strong_count(r.rev_child()) == 1
        } else {
            false
        }
    }

    #[inline]
    fn peek_children_depths_and_split(r: &Arc<GCSafeRope>) -> (u32, u32, bool, bool) {
        if r.kind == RopeKind::Cat {
            let (l, rr) = r.cat_children();
            (
                l.eff_depth(),
                rr.eff_depth(),
                Self::is_so_splittable(l),
                Self::is_so_splittable(rr),
            )
        } else {
            let (il, ir) = r.rev_child().cat_children();
            (
                ir.eff_depth(),
                il.eff_depth(),
                Self::is_so_splittable(ir),
                Self::is_so_splittable(il),
            )
        }
    }

    fn split_so_owned(&mut self, r: Arc<GCSafeRope>) -> (Arc<GCSafeRope>, Arc<GCSafeRope>) {
        self.avl_rotations += 1;
        self.single_owner_rotations += 1;
        self.ops += 1;
        if r.kind == RopeKind::Cat {
            let (al, ar) = {
                let (l, rr) = r.cat_children();
                (Arc::clone(l), Arc::clone(rr))
            };
            drop(r);
            return (al, ar);
        }
        debug_assert_eq!(r.kind, RopeKind::Rev);
        let (il, ir) = {
            let inn = r.rev_child();
            let (l, rr) = inn.cat_children();
            (Arc::clone(l), Arc::clone(rr))
        };
        drop(r);
        self.ops += 1;
        let rl_r = self.rev_owned(Rope::Node(ir));
        let rr_r = self.rev_owned(Rope::Node(il));
        let rl = self.materialize(rl_r).unwrap();
        let rr = self.materialize(rr_r).unwrap();
        (rl, rr)
    }

    /// Owned reverse that unwraps `Rev` by value and transfers single-owner `Cat` directly
    /// so `Arc::strong_count == 1` is strictly preserved across rotations and socket rewiring!
    #[inline]
    pub fn rev_owned(&mut self, r: Rope) -> Rope {
        match r {
            Rope::Id => Rope::Id,
            Rope::Shift(s) => {
                self.ops += 1;
                Rope::Shift(s.flipped())
            }
            Rope::Node(node) => {
                self.ops += 1;
                match node.kind {
                    RopeKind::Id => Rope::Id,
                    RopeKind::Rev => {
                        let inner = Arc::clone(node.rev_child());
                        drop(node);
                        Rope::Node(inner)
                    }
                    RopeKind::Shift => {
                        let s = node.shift_op();
                        let res = self.mk_shift(
                            s.m,
                            s.delta,
                            node.lo,
                            node.all_safe(),
                            !node.towards_b(),
                            node.pol == PolClass::Mix,
                        );
                        drop(node);
                        res
                    }
                    RopeKind::Cat => {
                        if node.pol != PolClass::Mix {
                            let res = self.rev(&Rope::Node(Arc::clone(&node)));
                            drop(node);
                            return res;
                        }
                        {
                            let guard = node.rev_weak.lock().unwrap();
                            if let Some(existing) = guard.upgrade() {
                                self.rev_weak_hits += 1;
                                drop(guard);
                                drop(node);
                                return Rope::Node(existing);
                            }
                        }
                        let mut flags = 0u8;
                        if node.all_safe() {
                            flags |= FLAG_ALL_SAFE;
                        }
                        if self.cfg.cache_k == 16 {
                            flags |= FLAG_CACHE_K16;
                        }
                        let lo = node.lo;
                        let ts = node.ts + node.sh;
                        let sh = -node.sh;
                        let depth = node.depth + 1;
                        let rv = self.alloc_rope(GCSafeRope {
                            lo,
                            ts,
                            sh,
                            payload: RopePayload {
                                rev: ManuallyDrop::new((node, 0)),
                            },
                            rev_weak: Mutex::new(Weak::new()),
                            cat_cache: AtomicPtr::new(ptr::null_mut()),
                            depth,
                            kind: RopeKind::Rev,
                            pol: PolClass::Mix,
                            flags,
                            _pad: 0,
                        });
                        {
                            let inn = rv.rev_child();
                            let mut guard = inn.rev_weak.lock().unwrap();
                            if let Some(existing) = guard.upgrade() {
                                self.rev_weak_hits += 1;
                                drop(guard);
                                return Rope::Node(existing);
                            }
                            *guard = Arc::downgrade(&rv);
                        }
                        Rope::Node(rv)
                    }
                }
            }
        }
    }

    #[inline]
    pub fn rev(&mut self, r: &Rope) -> Rope {
        match r {
            Rope::Id => Rope::Id,
            Rope::Shift(s) => {
                self.ops += 1;
                Rope::Shift(s.flipped())
            }
            Rope::Node(node) => {
                self.ops += 1;
                match node.kind {
                    RopeKind::Id => Rope::Id,
                    RopeKind::Rev => Rope::Node(Arc::clone(node.rev_child())),
                    RopeKind::Shift => {
                        let s = node.shift_op();
                        self.mk_shift(
                            s.m,
                            s.delta,
                            node.lo,
                            node.all_safe(),
                            !node.towards_b(),
                            node.pol == PolClass::Mix,
                        )
                    }
                    RopeKind::Cat => {
                        if node.pol != PolClass::Mix {
                            let mut ops = std::mem::take(&mut self.scratch_b);
                            ops.clear();
                            self.flatten_into(r, &mut ops);
                            let mut rev_l = std::mem::take(&mut self.scratch_l);
                            let mut rev_r = std::mem::take(&mut self.scratch_r);
                            rev_l.clear();
                            rev_r.clear();
                            for o in ops.iter().rev() {
                                let flipped = ShiftDesc {
                                    towards_b: !o.towards_b,
                                    is_mix: false,
                                    ..*o
                                };
                                if flipped.towards_b {
                                    rev_r.push(flipped);
                                } else {
                                    rev_l.push(flipped);
                                }
                            }
                            let r_l = self.fold_descs(&rev_l, PolClass::L);
                            let r_r = self.fold_descs(&rev_r, PolClass::R);
                            self.scratch_b = ops;
                            self.scratch_l = rev_l;
                            self.scratch_r = rev_r;
                            return match (r_l, r_r) {
                                (Rope::Id, rr) => rr,
                                (ll, Rope::Id) => ll,
                                (ll, rr) => self.mk_cat_raw(ll, rr, PolClass::LR),
                            };
                        }
                        {
                            let guard = node.rev_weak.lock().unwrap();
                            if let Some(existing) = guard.upgrade() {
                                self.rev_weak_hits += 1;
                                return Rope::Node(existing);
                            }
                        }
                        let mut flags = 0u8;
                        if node.all_safe() {
                            flags |= FLAG_ALL_SAFE;
                        }
                        if self.cfg.cache_k == 16 {
                            flags |= FLAG_CACHE_K16;
                        }
                        let rv = self.alloc_rope(GCSafeRope {
                            lo: node.lo,
                            ts: node.ts + node.sh,
                            sh: -node.sh,
                            payload: RopePayload {
                                rev: ManuallyDrop::new((Arc::clone(node), 0)),
                            },
                            rev_weak: Mutex::new(Weak::new()),
                            cat_cache: AtomicPtr::new(ptr::null_mut()),
                            depth: node.depth + 1,
                            kind: RopeKind::Rev,
                            pol: PolClass::Mix,
                            flags,
                            _pad: 0,
                        });
                        {
                            let mut guard = node.rev_weak.lock().unwrap();
                            if let Some(existing) = guard.upgrade() {
                                self.rev_weak_hits += 1;
                                return Rope::Node(existing);
                            }
                            *guard = Arc::downgrade(&rv);
                        }
                        Rope::Node(rv)
                    }
                }
            }
        }
    }

    /// Exact 1-to-1 mirror of Lean 4.24.0 `TSafeSoundness.lean` Branch A & 12B Branch B.
    /// Returns `Some(None)` if cancelled to `ROPE_ID`, `Some(Some(desc))` if merged, `None` if cannot merge.
    #[inline]
    fn collapse_same_desc(&mut self, lo_op: ShiftDesc, up_op: ShiftDesc) -> Option<Option<ShiftDesc>> {
        let (m, i, lo_lo, s_lo) = (lo_op.m as i64, lo_op.delta, lo_op.lo as i64, lo_op.all_safe);
        let (n, j, lo_up, s_up) = (up_op.m as i64, up_op.delta, up_op.lo as i64, up_op.all_safe);
        let tb = lo_op.towards_b;

        // Exact universal algebraic identity (no `safe` assumption needed!):
        // Shift(m, +i, lo=m) · Shift(m, +j, lo=m) == Shift(m, +(i+j), lo=m) on ALL dyadic intervals.
        // Essential for O(1) shift collapse across nested `ClosedBox` chains (e.g. 1.6M-bit `uni.blc`)!
        if i > 0 && j > 0 && m == n && lo_lo == m && lo_up == m {
            return Some(Some(ShiftDesc {
                m: m as u64,
                delta: i + j,
                lo: m as u64,
                all_safe: s_lo && s_up,
                towards_b: tb,
                is_mix: false,
            }));
        }

        // Branch A (i > 0)
        if i > 0 && s_lo && m <= n && n <= m + i {
            let ni = i + j;
            if ni >= 0 {
                if !(j < 0 && lo_up < m) {
                    return if ni == 0 {
                        Some(None)
                    } else {
                        Some(Some(ShiftDesc {
                            m: m as u64,
                            delta: ni,
                            lo: m as u64,
                            all_safe: true,
                            towards_b: tb,
                            is_mix: false,
                        }))
                    };
                }
            } else {
                let nlo = m.min(lo_up);
                if nlo + (-ni) >= m + 1 {
                    return Some(Some(ShiftDesc {
                        m: m as u64,
                        delta: ni,
                        lo: nlo as u64,
                        all_safe: true,
                        towards_b: tb,
                        is_mix: false,
                    }));
                }
            }
        }

        // Branch B (12B-guarded negative collapse, i < 0)
        if self.cfg.enable_neg && i < 0 && s_lo && s_up && m + i <= n && n <= m {
            if !(lo_lo <= n + 1 && lo_up <= m + 1 + i) {
                self.branch_b_guard_blocks += 1;
                return None;
            }
            let ni = i + j;
            if ni == 0 {
                return Some(None);
            }
            if ni < 0 {
                let nlo = lo_lo.min(lo_up);
                if nlo + (-ni) >= m + 1 {
                    return Some(Some(ShiftDesc {
                        m: m as u64,
                        delta: ni,
                        lo: nlo as u64,
                        all_safe: true,
                        towards_b: tb,
                        is_mix: false,
                    }));
                }
            } else if n == m && lo_lo == m && lo_up == m {
                return Some(Some(ShiftDesc {
                    m: m as u64,
                    delta: ni,
                    lo: m as u64,
                    all_safe: true,
                    towards_b: tb,
                    is_mix: false,
                }));
            }
        }
        None
    }

    /// Exact 1-to-1 mirror of Lean 4.24.0 `UnifiedSafeRopeSoundness.lean` `tryDisjointHeadOn`
    /// including 14C Non-Tight Head-On Guards (Case 1 & Case 2), using zero-alloc scratch Vec!
    fn push_shift_desc(
        &mut self,
        st: &mut Vec<ShiftDesc>,
        pend: &mut Vec<ShiftDesc>,
        op: ShiftDesc,
    ) -> bool {
        pend.clear();
        pend.push(op);
        while let Some(cur) = pend.pop() {
            self.shift_ops += 1;
            let top = match st.last() {
                None => {
                    st.push(cur);
                    continue;
                }
                Some(&t) => t,
            };
            if top.towards_b && !cur.towards_b {
                if top.m == cur.m {
                    if top.all_safe || cur.all_safe {
                        self.safe_cancel_violations += 1;
                    }
                    if top.delta == cur.delta && top.lo == cur.lo {
                        st.pop();
                        continue;
                    }
                    return false;
                }
                if top.m < cur.lo {
                    let nm = (cur.m as i64) + top.delta;
                    let nlo = (cur.lo as i64) + top.delta;
                    // 14C Non-Tight Guard Case 1: `top.lo <= cur.lo + top.delta` (`nlo >= top.lo`)
                    if nm < 0 || nlo < (top.lo as i64) {
                        if nm >= 0 && nlo >= 0 {
                            self.headon_nontight_guard_blocks += 1;
                        }
                        return false;
                    }
                    st.pop();
                    pend.push(top);
                    if cur.delta != 0 {
                        pend.push(ShiftDesc {
                            m: nm as u64,
                            delta: cur.delta,
                            lo: nlo as u64,
                            all_safe: cur.all_safe,
                            towards_b: false,
                            is_mix: false,
                        });
                    }
                    continue;
                }
                if cur.m < top.lo {
                    let nm = (top.m as i64) + cur.delta;
                    let nlo = (top.lo as i64) + cur.delta;
                    // 14C Non-Tight Guard Case 2: `cur.lo <= top.lo + cur.delta` (`nlo >= cur.lo`)
                    if nm < 0 || nlo < (cur.lo as i64) {
                        if nm >= 0 && nlo >= 0 {
                            self.headon_nontight_guard_blocks += 1;
                        }
                        return false;
                    }
                    st.pop();
                    if top.delta != 0 {
                        pend.push(ShiftDesc {
                            m: nm as u64,
                            delta: top.delta,
                            lo: nlo as u64,
                            all_safe: top.all_safe,
                            towards_b: true,
                            is_mix: false,
                        });
                    }
                    pend.push(cur);
                    continue;
                }
                return false;
            }
            if top.towards_b == cur.towards_b {
                let merged = if top.towards_b {
                    self.collapse_same_desc(cur, top)
                } else {
                    self.collapse_same_desc(top, cur)
                };
                if let Some(m_opt) = merged {
                    st.pop();
                    if let Some(m_desc) = m_opt {
                        pend.push(m_desc);
                    }
                    continue;
                }
            }
            st.push(cur);
        }
        true
    }

    fn cat_mix_arcs(&mut self, na: Arc<GCSafeRope>, nb: Arc<GCSafeRope>) -> Rope {
        self.cat_mix_arcs_inner(na, nb, 4, 24)
    }

    fn cat_mix_arcs_inner(
        &mut self,
        na: Arc<GCSafeRope>,
        nb: Arc<GCSafeRope>,
        mirror_budget: u8,
        avl_budget: u8,
    ) -> Rope {
        if Self::is_mirror_arcs(&na, &nb) {
            self.mirror_cancels += 1;
            return Rope::Id;
        }
        // O(1) boundary mirror cancellation at Cat interfaces (exact group inverse!)
        if mirror_budget > 0 {
            if na.kind == RopeKind::Cat {
                let is_m = {
                    let (_, ax) = na.cat_children();
                    Self::is_mirror_arcs(ax, &nb)
                };
                if is_m {
                    let al = Arc::clone(na.cat_children().0);
                    drop(na);
                    drop(nb);
                    self.mirror_cancels += 1;
                    return Rope::Node(al);
                }
            }
            if nb.kind == RopeKind::Cat {
                let is_m = {
                    let (by, _) = nb.cat_children();
                    Self::is_mirror_arcs(&na, by)
                };
                if is_m {
                    let br = Arc::clone(nb.cat_children().1);
                    drop(na);
                    drop(nb);
                    self.mirror_cancels += 1;
                    return Rope::Node(br);
                }
            }
            if na.kind == RopeKind::Cat && nb.kind == RopeKind::Cat {
                let is_m = {
                    let (_, ax) = na.cat_children();
                    let (by, _) = nb.cat_children();
                    Self::is_mirror_arcs(ax, by)
                };
                if is_m {
                    let al = Arc::clone(na.cat_children().0);
                    let br = Arc::clone(nb.cat_children().1);
                    drop(na);
                    drop(nb);
                    self.mirror_cancels += 1;
                    return self.cat_mix_arcs_inner(al, br, mirror_budget - 1, avl_budget);
                }
            }
        }
        // Pure Single-Owner AVL (`Arc::strong_count == 1` + strict-progress guard; Sprint 18E!)
        if self.cfg.enable_single_owner_avl && avl_budget > 0 {
            let da = na.eff_depth();
            let db = nb.eff_depth();
            if da > db + 1 {
                if Self::is_so_splittable(&na) {
                    let (dl, dr, _, cr) = Self::peek_children_depths_and_split(&na);
                    if dr < dl || cr {
                        let (al, ar) = self.split_so_owned(na);
                        let nr = self.cat_mix_arcs_inner(ar, nb, mirror_budget, avl_budget - 1);
                        if let Some(nr_arc) = self.materialize(nr) {
                            if nr_arc.eff_depth() > al.eff_depth() + 1
                                && Self::is_so_splittable(&nr_arc)
                            {
                                let (nrl, nrr) = self.split_so_owned(nr_arc);
                                let left = self.mk_cat_arcs(al, nrl, PolClass::Mix);
                                let left_arc = self.materialize(left).unwrap();
                                return self.mk_cat_arcs(left_arc, nrr, PolClass::Mix);
                            }
                            return self.mk_cat_arcs(al, nr_arc, PolClass::Mix);
                        }
                        return Rope::Node(al);
                    }
                } else if na.kind == RopeKind::Cat
                    || (na.kind == RopeKind::Rev && na.rev_child().kind == RopeKind::Cat)
                {
                    self.shared_split_blocks += 1;
                }
            } else if db > da + 1 {
                if Self::is_so_splittable(&nb) {
                    let (dl, dr, cl, _) = Self::peek_children_depths_and_split(&nb);
                    if dl < dr || cl {
                        let (bl, br) = self.split_so_owned(nb);
                        let nl = self.cat_mix_arcs_inner(na, bl, mirror_budget, avl_budget - 1);
                        if let Some(nl_arc) = self.materialize(nl) {
                            if nl_arc.eff_depth() > br.eff_depth() + 1
                                && Self::is_so_splittable(&nl_arc)
                            {
                                let (nll, nlr) = self.split_so_owned(nl_arc);
                                let right = self.mk_cat_arcs(nlr, br, PolClass::Mix);
                                let right_arc = self.materialize(right).unwrap();
                                return self.mk_cat_arcs(nll, right_arc, PolClass::Mix);
                            }
                            return self.mk_cat_arcs(nl_arc, br, PolClass::Mix);
                        }
                        return Rope::Node(br);
                    }
                } else if nb.kind == RopeKind::Cat
                    || (nb.kind == RopeKind::Rev && nb.rev_child().kind == RopeKind::Cat)
                {
                    self.shared_split_blocks += 1;
                }
            }
        }
        self.mk_cat_arcs(na, nb, PolClass::Mix)
    }

    pub fn cat(&mut self, a: Rope, b: Rope) -> Rope {
        match (&a, &b) {
            (Rope::Id, _) => return b,
            (_, Rope::Id) => return a,
            _ => {}
        }
        self.ops += 1;

        // Ultra-fast zero-alloc path for `(InlineShift, InlineShift)`!
        if let (Rope::Shift(sa), Rope::Shift(sb)) = (&a, &b) {
            let (sa, sb) = (*sa, *sb);
            if sa.towards_b() != sb.towards_b()
                && sa.m == sb.m
                && sa.delta == sb.delta
                && sa.lo == sb.lo
            {
                if sa.towards_b() && !sb.towards_b() && (sa.all_safe() || sb.all_safe()) && self.cfg.enable_fast {
                    self.safe_cancel_violations += 1;
                }
                self.mirror_cancels += 1;
                return Rope::Id;
            }
            if self.cfg.enable_fast && !sa.is_mix() && !sb.is_mix() {
                self.shift_ops += 2;
                let da = ShiftDesc::from_inline(sa);
                let db = ShiftDesc::from_inline(sb);
                if sa.towards_b() == sb.towards_b() {
                    let merged = if sa.towards_b() {
                        self.collapse_same_desc(db, da)
                    } else {
                        self.collapse_same_desc(da, db)
                    };
                    if let Some(m_opt) = merged {
                        return match m_opt {
                            None => Rope::Id,
                            Some(d) => self.desc_to_rope(d, false),
                        };
                    }
                    return self.mk_cat_raw(a, b, sa.pol());
                } else if !sa.towards_b() && sb.towards_b() {
                    return self.mk_cat_raw(a, b, PolClass::LR);
                } else {
                    // sa.towards_b() && !sb.towards_b() -> head-on!
                    if da.m == db.m {
                        if da.all_safe || db.all_safe {
                            self.safe_cancel_violations += 1;
                        }
                        // delta/lo already differed (mirror handled above) -> fall through to mix
                    } else if da.m < db.lo {
                        let nm = (db.m as i64) + da.delta;
                        let nlo = (db.lo as i64) + da.delta;
                        if nm >= 0 && nlo >= (da.lo as i64) {
                            let nl = self.mk_shift(nm as u64, db.delta, nlo as u64, db.all_safe, false, false);
                            return self.mk_cat_raw(nl, a, PolClass::LR);
                        } else if nm >= 0 && nlo >= 0 {
                            self.headon_nontight_guard_blocks += 1;
                        }
                    } else if db.m < da.lo {
                        let nm = (da.m as i64) + db.delta;
                        let nlo = (da.lo as i64) + db.delta;
                        if nm >= 0 && nlo >= (db.lo as i64) {
                            let nr = self.mk_shift(nm as u64, da.delta, nlo as u64, da.all_safe, true, false);
                            return self.mk_cat_raw(b, nr, PolClass::LR);
                        } else if nm >= 0 && nlo >= 0 {
                            self.headon_nontight_guard_blocks += 1;
                        }
                    }
                    let na = self.materialize_shift(sa);
                    let nb = self.materialize_shift(sb);
                    return self.cat_mix_arcs(na, nb);
                }
            }
            let na = self.materialize_shift(sa);
            let nb = self.materialize_shift(sb);
            return self.cat_mix_arcs(na, nb);
        }

        // Zero-alloc inline-vs-Node mirror & boundary mirror check before materialization
        if let (Rope::Shift(sa), Rope::Node(nb)) = (&a, &b) {
            if sa.is_mix() || nb.pol == PolClass::Mix {
                if Self::is_mirror_inline_arc(*sa, nb) {
                    self.mirror_cancels += 1;
                    return Rope::Id;
                }
                if nb.kind == RopeKind::Cat {
                    let (by, br) = nb.cat_children();
                    if Self::is_mirror_inline_arc(*sa, by) {
                        let res = Rope::Node(Arc::clone(br));
                        self.mirror_cancels += 1;
                        return res;
                    }
                }
            }
        }
        if let (Rope::Node(na), Rope::Shift(sb)) = (&a, &b) {
            if na.pol == PolClass::Mix || sb.is_mix() {
                if Self::is_mirror_inline_arc(*sb, na) {
                    self.mirror_cancels += 1;
                    return Rope::Id;
                }
                if na.kind == RopeKind::Cat {
                    let (al, ax) = na.cat_children();
                    if Self::is_mirror_inline_arc(*sb, ax) {
                        let res = Rope::Node(Arc::clone(al));
                        self.mirror_cancels += 1;
                        return res;
                    }
                }
            }
        }

        if let (Rope::Node(na), Rope::Node(nb)) = (&a, &b) {
            if Self::is_mirror_arcs(na, nb) {
                if na.kind == RopeKind::Shift
                    && na.towards_b()
                    && !nb.towards_b()
                    && (na.all_safe() || nb.all_safe())
                    && self.cfg.enable_fast
                {
                    self.safe_cancel_violations += 1;
                }
                self.mirror_cancels += 1;
                return Rope::Id;
            }
        }

        if self.cfg.enable_fast && a.pol() != PolClass::Mix && b.pol() != PolClass::Mix {
            let mut st = std::mem::take(&mut self.scratch_st);
            let mut b_ops = std::mem::take(&mut self.scratch_b);
            let mut pend = std::mem::take(&mut self.scratch_pend);
            st.clear();
            b_ops.clear();
            self.flatten_into(&a, &mut st);
            self.flatten_into(&b, &mut b_ops);
            let mut ok = true;
            for &o in &b_ops {
                if !self.push_shift_desc(&mut st, &mut pend, o) {
                    ok = false;
                    break;
                }
            }
            if ok {
                let res = if st.is_empty() {
                    Rope::Id
                } else {
                    let is_pol =
                        st.iter().all(|o| o.all_safe) || st.len() <= self.cfg.fast_max_len;
                    let mut lefts = std::mem::take(&mut self.scratch_l);
                    let mut rights = std::mem::take(&mut self.scratch_r);
                    lefts.clear();
                    rights.clear();
                    for &o in &st {
                        if o.towards_b {
                            rights.push(o);
                        } else {
                            lefts.push(o);
                        }
                    }
                    let r_l = self.fold_descs(
                        &lefts,
                        if is_pol { PolClass::L } else { PolClass::Mix },
                    );
                    let r_r = self.fold_descs(
                        &rights,
                        if is_pol { PolClass::R } else { PolClass::Mix },
                    );
                    self.scratch_l = lefts;
                    self.scratch_r = rights;
                    match (r_l, r_r) {
                        (Rope::Id, rr) => rr,
                        (ll, Rope::Id) => ll,
                        (ll, rr) => self.mk_cat_raw(
                            ll,
                            rr,
                            if is_pol { PolClass::LR } else { PolClass::Mix },
                        ),
                    }
                };
                self.scratch_st = st;
                self.scratch_b = b_ops;
                self.scratch_pend = pend;
                return res;
            }
            self.scratch_st = st;
            self.scratch_b = b_ops;
            self.scratch_pend = pend;
        }

        let na = self.materialize(a).unwrap();
        let nb = self.materialize(b).unwrap();
        self.cat_mix_arcs(na, nb)
    }

    /// Zero-alloc fast-path push_through for a single `InlineShift`!
    #[inline]
    pub fn push_single_inline(
        &mut self,
        is_transparent: bool,
        is_dup: bool,
        is_app: bool,
        is_lam: bool,
        iv: &DyadicInterval,
        s: InlineShift,
    ) -> Result<(DyadicInterval, Rope, u64), String> {
        self.shift_ops += 2;
        if is_transparent {
            return Ok((DyadicInterval::NONE, Rope::Shift(s), 0));
        }
        debug_assert!(iv.is_pure_int());
        let mut slot = iv.slot as i64;
        if is_dup && (slot as u64) < (s.lo as u64) {
            return Ok((DyadicInterval::integer(slot as u64), Rope::Shift(s), 0));
        }
        if !((slot as u64) > (s.m as u64)) {
            return Err(format!(
                "Illegal shift ({}, {}) hitting slot {}",
                s.m, s.delta, slot
            ));
        }
        let safe_app = if s.all_safe() && is_app { 1 } else { 0 };
        slot += s.delta as i64;
        let out_s = if is_lam {
            InlineShift {
                flags: s.flags & !FLAG_ALL_SAFE,
                ..s
            }
        } else {
            s
        };
        Ok((DyadicInterval::integer(slot as u64), Rope::Shift(out_s), safe_app))
    }

    /// Zero-alloc polarized split + push_through for general polarized ropes.
    pub fn push_polarized_both(
        &mut self,
        w_ab: &Rope,
        a_trans: bool,
        a_dup: bool,
        a_app: bool,
        a_lam: bool,
        a_iv: &DyadicInterval,
        b_trans: bool,
        b_dup: bool,
        b_app: bool,
        b_lam: bool,
        b_iv: &DyadicInterval,
    ) -> Result<(DyadicInterval, Rope, DyadicInterval, Rope, u64), String> {
        match w_ab {
            Rope::Id => Ok((a_iv.clone(), Rope::Id, b_iv.clone(), Rope::Id, 0)),
            Rope::Shift(s) => {
                if !s.towards_b() {
                    let (iva, wea, sa) =
                        self.push_single_inline(a_trans, a_dup, a_app, a_lam, a_iv, *s)?;
                    Ok((iva, wea, b_iv.clone(), Rope::Id, sa))
                } else {
                    let (ivb, web, sb) =
                        self.push_single_inline(b_trans, b_dup, b_app, b_lam, b_iv, *s)?;
                    Ok((a_iv.clone(), Rope::Id, ivb, web, sb))
                }
            }
            Rope::Node(_) => {
                let mut ops_all = std::mem::take(&mut self.scratch_b);
                let mut ops_l = std::mem::take(&mut self.scratch_l);
                let mut ops_r = std::mem::take(&mut self.scratch_r);
                ops_all.clear();
                ops_l.clear();
                ops_r.clear();
                self.flatten_into(w_ab, &mut ops_all);
                for &o in &ops_all {
                    if o.towards_b {
                        ops_r.push(o);
                    } else {
                        ops_l.push(o);
                    }
                }
                let res_a = self.push_descs(a_trans, a_dup, a_app, a_lam, a_iv, &ops_l, false);
                let res_b = self.push_descs(b_trans, b_dup, b_app, b_lam, b_iv, &ops_r, true);
                self.scratch_b = ops_all;
                self.scratch_l = ops_l;
                self.scratch_r = ops_r;
                let (iva, wea, sa1) = res_a?;
                let (ivb, web, sa2) = res_b?;
                Ok((iva, wea, ivb, web, sa1 + sa2))
            }
        }
    }

    fn push_descs(
        &mut self,
        is_transparent: bool,
        is_dup: bool,
        is_app: bool,
        is_lam: bool,
        iv: &DyadicInterval,
        ops: &[ShiftDesc],
        is_right: bool,
    ) -> Result<(DyadicInterval, Rope, u64), String> {
        if ops.is_empty() {
            return Ok((iv.clone(), Rope::Id, 0));
        }
        self.shift_ops += ops.len() as u64;
        let pol = if is_right { PolClass::R } else { PolClass::L };
        if is_transparent {
            return Ok((DyadicInterval::NONE, self.fold_descs(ops, pol), 0));
        }
        debug_assert!(iv.is_pure_int());
        let mut slot = iv.slot as i64;
        let mut safe_app = 0u64;
        let mut out = std::mem::take(&mut self.scratch_out);
        out.clear();

        let iter_len = ops.len();
        for idx in 0..iter_len {
            let o = if is_right {
                ops[iter_len - 1 - idx]
            } else {
                ops[idx]
            };
            self.shift_ops += 1;
            if is_dup && (slot as u64) < o.lo {
                out.push(o);
            } else {
                if !((slot as u64) > o.m) {
                    self.scratch_out = out;
                    return Err(format!(
                        "Illegal shift ({}, {}) hitting slot {}",
                        o.m, o.delta, slot
                    ));
                }
                if o.all_safe && is_app {
                    safe_app += 1;
                }
                slot += o.delta;
                out.push(ShiftDesc {
                    all_safe: if is_lam { false } else { o.all_safe },
                    is_mix: false,
                    ..o
                });
            }
        }
        if is_right {
            out.reverse();
        }
        let folded = self.fold_descs(&out, pol);
        self.scratch_out = out;
        Ok((DyadicInterval::integer(slot as u64), folded, safe_app))
    }
}

// =============================================================================
// Inline Fixed-Width K-Slot Ring-Buffer FIFO Cache Evaluator (`K = 8` or `K = 16`)
// =============================================================================

pub struct FixedCacheRopeEval {
    pub cache_k: usize,
    pub enable_overflow_trie: bool,
    pub ops: u64,
    pub total_evals: u64,
    pub total_calls: u64,
    pub total_hits: u64,
    pub total_skips: u64,
    pub cache_lookups: u64,
    pub cache_misses: u64,
    pub cache_evictions: u64,
    pub overflow_promotions: u64,
    pub max_bit_len: u64,
    pub max_pop_len: u64,
    pub max_single_eval_calls: u64,
    pub timed_out: bool,
}

impl FixedCacheRopeEval {
    pub fn new(cache_k: usize) -> Self {
        Self::new_with_overflow(cache_k, false)
    }

    pub fn new_with_overflow(cache_k: usize, enable_overflow_trie: bool) -> Self {
        Self {
            cache_k,
            enable_overflow_trie,
            ops: 0,
            total_evals: 0,
            total_calls: 0,
            total_hits: 0,
            total_skips: 0,
            cache_lookups: 0,
            cache_misses: 0,
            cache_evictions: 0,
            overflow_promotions: 0,
            max_bit_len: 0,
            max_pop_len: 0,
            max_single_eval_calls: 0,
            timed_out: false,
        }
    }

    #[inline]
    fn make_key(rev: bool, s: u64) -> u64 {
        if rev {
            (1u64 << 63) | s
        } else {
            s
        }
    }

    fn lookup_in<const K: usize>(
        &mut self,
        bits: &mut LocalBitOps,
        cache: &CatCache<K>,
        key: u64,
        stk: &BitSlp,
    ) -> Option<(u64, BitSlp, BitSlp, BitSlp)> {
        self.cache_lookups += 1;
        self.ops += 1;
        cache.acquire();
        if let Some(ref tbl) = cache.overflow {
            let res = tbl.lookup(bits, key, stk, &mut self.ops);
            cache.release();
            if res.is_some() {
                self.total_hits += 1;
            } else {
                self.cache_misses += 1;
            }
            return res;
        }
        let count = cache.count as usize;
        if count == 0 {
            cache.release();
            self.cache_misses += 1;
            return None;
        }
        let head = cache.head as usize;

        for step in 0..count {
            let idx = if count < K {
                count - 1 - step
            } else {
                (head + K - 1 - step) % K
            };
            self.ops += 1;
            if cache.keys[idx] != key {
                continue;
            }
            let slot = &cache.slots[idx];
            let matched = match fast_is_prefix(stk, &slot.pop) {
                Some(m) => m,
                None => {
                    let pl = bit_len(&slot.pop);
                    let stk_len = bit_len(stk);
                    if stk_len < pl {
                        false
                    } else {
                        let plz = bit_lz(&slot.pop);
                        let stk_lz = bit_lz(stk);
                        if plz == pl {
                            stk_lz >= pl
                        } else if stk_lz != plz {
                            false
                        } else if pl == plz + 1 {
                            true
                        } else {
                            let pref = bits.take_bits(stk, pl);
                            bits.eq(&pref, &slot.pop)
                        }
                    }
                }
            };
            if matched {
                let pl = bit_len(&slot.pop);
                let s_out = slot.s_out;
                let push = slot.push.clone();
                let pop = slot.pop.clone();
                cache.release();
                let rem = if pl == 0 {
                    stk.clone()
                } else {
                    bits.drop_bits(stk, pl)
                };
                self.total_hits += 1;
                return Some((s_out, push, pop, rem));
            }
        }
        cache.release();
        self.cache_misses += 1;
        None
    }

    fn insert_in<const K: usize>(
        &mut self,
        bits: &mut LocalBitOps,
        cache: &mut CatCache<K>,
        key: u64,
        tot_pop: &BitSlp,
        s_out: u64,
        tot_push: &BitSlp,
    ) {
        self.ops += 1;
        let pl = bit_len(tot_pop);
        if pl > self.max_pop_len {
            self.max_pop_len = pl;
        }
        cache.acquire();
        if let Some(ref mut tbl) = cache.overflow {
            tbl.insert(bits, key, tot_pop.clone(), s_out, tot_push.clone(), &mut self.ops);
            cache.release();
            return;
        }
        let entry = CacheSlot {
            s_out,
            pop: tot_pop.clone(),
            push: tot_push.clone(),
        };
        let cnt = cache.count as usize;
        if cnt < K {
            cache.keys[cnt] = key;
            cache.slots[cnt] = entry;
            cache.count = (cnt + 1) as u16;
            if cnt + 1 == K {
                cache.head = 0;
            }
        } else if self.enable_overflow_trie {
            // Promote this hot Cat node (>K distinct entries) into zero-eviction Z-Node Patricia Trie!
            self.overflow_promotions += 1;
            let mut tbl = Box::new(ZOverflowTable::new());
            for i in 0..K {
                let k_i = std::mem::replace(&mut cache.keys[i], CACHE_EMPTY);
                let s = std::mem::replace(&mut cache.slots[i], CacheSlot::EMPTY);
                if k_i != CACHE_EMPTY {
                    tbl.insert(bits, k_i, s.pop, s.s_out, s.push, &mut self.ops);
                }
            }
            tbl.insert(bits, key, tot_pop.clone(), s_out, tot_push.clone(), &mut self.ops);
            cache.overflow = Some(tbl);
        } else {
            self.cache_evictions += 1;
            let h = cache.head as usize;
            cache.keys[h] = key;
            cache.slots[h] = entry;
            cache.head = ((h + 1) % K) as u16;
        }
        cache.release();
    }

    fn get_or_init_cache(&self, node: &GCSafeRope) -> *mut u8 {
        let ptr = node.cat_cache.load(Ordering::Acquire);
        if !ptr.is_null() {
            return ptr;
        }
        let is_k16 = (node.flags & FLAG_CACHE_K16) != 0;
        let fresh = if is_k16 {
            Box::into_raw(Box::new(CatCache16::new())) as *mut u8
        } else {
            Box::into_raw(Box::new(CatCache8::new())) as *mut u8
        };
        match node.cat_cache.compare_exchange(
            ptr::null_mut(),
            fresh,
            Ordering::AcqRel,
            Ordering::Acquire,
        ) {
            Ok(_) => fresh,
            Err(existing) => {
                unsafe {
                    if is_k16 {
                        drop(Box::from_raw(fresh as *mut CatCache16));
                    } else {
                        drop(Box::from_raw(fresh as *mut CatCache8));
                    }
                }
                existing
            }
        }
    }

    fn eval_shift_leaf(
        &mut self,
        bits: &mut LocalBitOps,
        m: u64,
        delta: i64,
        lo: u64,
        ts: i64,
        sh: i64,
        towards_b: bool,
        rev: bool,
        s: u64,
        stk: BitSlp,
    ) -> Result<(u64, BitSlp, BitSlp, BitSlp), String> {
        let (eff_lo, eff_ts, eff_sh) = if rev {
            (lo, ts + sh, -sh)
        } else {
            (lo, ts, sh)
        };
        if s < eff_lo || (s as i64) >= eff_ts {
            self.total_skips += 1;
            let out_s = if s < eff_lo {
                s
            } else {
                ((s as i64) + eff_sh) as u64
            };
            return Ok((out_s, BitSlp::EMPTY, BitSlp::EMPTY, stk));
        }
        if delta < 0 {
            return Err(format!(
                "Illegal pushforward Shift({}, {}, {}) at {}",
                m, delta, lo, s
            ));
        }
        let k = delta as u64;
        let eff_tb = if rev { !towards_b } else { towards_b };
        if eff_tb {
            let r = s - m;
            let push = if r == 0 {
                bits.mk_zeros(k)
            } else {
                let z = bits.mk_zeros(k - r);
                bits.cat(z, bit_1())
            };
            return Ok((m, push, BitSlp::EMPTY, stk));
        }
        let lz = bit_lz(&stk);
        if lz >= k {
            let pop = bits.mk_zeros(k);
            let rem = bits.drop_bits(&stk, k);
            return Ok((m, BitSlp::EMPTY, pop, rem));
        }
        if lz == bit_len(&stk) {
            return Err(format!(
                "Illegal pushforward Shift({}, +{}) on whole unit interval",
                m, k
            ));
        }
        let z = bits.mk_zeros(lz);
        let pop = bits.cat(z, bit_1());
        let rem = bits.drop_bits(&stk, lz + 1);
        Ok((m + k - lz, BitSlp::EMPTY, pop, rem))
    }

    fn eval_sub(
        &mut self,
        bits: &mut LocalBitOps,
        node: &GCSafeRope,
        rev: bool,
        s: u64,
        stk: BitSlp,
        cnt: &mut u64,
        deadline: Option<Instant>,
    ) -> Result<(u64, BitSlp, BitSlp, BitSlp), String> {
        self.total_calls += 1;
        self.ops += 1;
        *cnt += 1;
        if let Some(dl) = deadline {
            if (self.total_calls & 4095) == 0 && Instant::now() >= dl {
                self.timed_out = true;
                return Err("TIMEOUT".into());
            }
        }

        match node.kind {
            RopeKind::Id => Ok((s, BitSlp::EMPTY, BitSlp::EMPTY, stk)),
            RopeKind::Rev => self.eval_sub(bits, node.rev_child(), !rev, s, stk, cnt, deadline),
            RopeKind::Shift => {
                let sop = node.shift_op();
                self.eval_shift_leaf(
                    bits,
                    sop.m,
                    sop.delta,
                    node.lo,
                    node.ts,
                    node.sh,
                    node.towards_b(),
                    rev,
                    s,
                    stk,
                )
            }
            RopeKind::Cat => {
                let (lo, ts, sh) = if rev {
                    (node.lo, node.ts + node.sh, -node.sh)
                } else {
                    (node.lo, node.ts, node.sh)
                };
                if s < lo || (s as i64) >= ts {
                    self.total_skips += 1;
                    let out_s = if s < lo { s } else { ((s as i64) + sh) as u64 };
                    return Ok((out_s, BitSlp::EMPTY, BitSlp::EMPTY, stk));
                }

                let key = Self::make_key(rev, s);
                // With compact 272B SoA CatCache8 (8B BitSlp), cache all Cat nodes!
                let use_cache = self.cache_k > 0;
                if use_cache {
                    let cptr = node.cat_cache.load(Ordering::Acquire);
                    if !cptr.is_null() {
                        let hit = if (node.flags & FLAG_CACHE_K16) != 0 {
                            let cache = unsafe { &*(cptr as *const CatCache16) };
                            self.lookup_in(bits, cache, key, &stk)
                        } else {
                            let cache = unsafe { &*(cptr as *const CatCache8) };
                            self.lookup_in(bits, cache, key, &stk)
                        };
                        if let Some(h) = hit {
                            return Ok(h);
                        }
                    } else {
                        self.cache_lookups += 1;
                        self.cache_misses += 1;
                    }
                }

                let (cl, cr) = node.cat_children();
                let (u1, r1, u2, r2) = if rev {
                    (cr.as_ref(), true, cl.as_ref(), true)
                } else {
                    (cl.as_ref(), false, cr.as_ref(), false)
                };
                let (s1, p1, pop1, rem1) = self.eval_sub(bits, u1, r1, s, stk, cnt, deadline)?;
                let stk2 = bits.cat(p1.clone(), rem1.clone());
                let (s2, p2, pop2, rem2) = self.eval_sub(bits, u2, r2, s1, stk2, cnt, deadline)?;
                let l1 = bit_len(&p1);
                let l2 = bit_len(&pop2);
                let (tot_push, tot_pop, tot_rem) = if l2 <= l1 {
                    let d1 = bits.drop_bits(&p1, l2);
                    (bits.cat(p2, d1), pop1, rem1)
                } else {
                    let d2 = bits.drop_bits(&pop2, l1);
                    (p2, bits.cat(pop1, d2), rem2)
                };

                if use_cache {
                    let cptr = self.get_or_init_cache(node);
                    if (node.flags & FLAG_CACHE_K16) != 0 {
                        let cache = unsafe { &mut *(cptr as *mut CatCache16) };
                        self.insert_in(bits, cache, key, &tot_pop, s2, &tot_push);
                    } else {
                        let cache = unsafe { &mut *(cptr as *mut CatCache8) };
                        self.insert_in(bits, cache, key, &tot_pop, s2, &tot_push);
                    }
                }
                Ok((s2, tot_push, tot_pop, tot_rem))
            }
        }
    }

    pub fn eval_interval_dl(
        &mut self,
        bits: &mut LocalBitOps,
        rope: &Rope,
        iv: &DyadicInterval,
        deadline: Option<Instant>,
    ) -> Result<DyadicInterval, String> {
        self.total_evals += 1;
        match rope {
            Rope::Id => {
                self.ops += 1;
                Ok(iv.clone())
            }
            Rope::Shift(sh) => {
                self.total_calls += 1;
                self.ops += 1;
                let (lo, ts, delta_sh) = sh.bbox();
                let (s_out, push, _, rem) = self.eval_shift_leaf(
                    bits,
                    sh.m as u64,
                    sh.delta as i64,
                    lo,
                    ts,
                    delta_sh,
                    sh.towards_b(),
                    false,
                    iv.slot,
                    iv.bits.clone(),
                )?;
                let out_slp = bits.cat(push, rem);
                let bl = bit_len(&out_slp);
                if bl > self.max_bit_len {
                    self.max_bit_len = bl;
                }
                if 1 > self.max_single_eval_calls {
                    self.max_single_eval_calls = 1;
                }
                Ok(DyadicInterval::new(s_out, out_slp))
            }
            Rope::Node(node) => {
                let mut cnt = 0u64;
                let (s_out, push, _, rem) = self.eval_sub(
                    bits,
                    node.as_ref(),
                    false,
                    iv.slot,
                    iv.bits.clone(),
                    &mut cnt,
                    deadline,
                )?;
                let out_slp = bits.cat(push, rem);
                let bl = bit_len(&out_slp);
                if bl > self.max_bit_len {
                    self.max_bit_len = bl;
                }
                if cnt > self.max_single_eval_calls {
                    self.max_single_eval_calls = cnt;
                }
                Ok(DyadicInterval::new(s_out, out_slp))
            }
        }
    }

    pub fn eval_interval(
        &mut self,
        bits: &mut LocalBitOps,
        rope: &Rope,
        iv: &DyadicInterval,
    ) -> Result<DyadicInterval, String> {
        self.eval_interval_dl(bits, rope, iv, None)
    }
}

// =============================================================================
// Layer 2 Shared Safe-Eta Checker (Basic + Mirrored Polarized + Exact-Ptr POL_MIX)
// =============================================================================

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum EtaKind {
    Basic,
    MirroredPol,
    MirroredMix,
}

pub fn all_shifts_pos(r: &Rope) -> bool {
    match r {
        Rope::Id => true,
        Rope::Shift(s) => s.delta > 0,
        Rope::Node(root) => {
            let mut stk: Vec<&GCSafeRope> = vec![root.as_ref()];
            let mut seen: HashSet<usize> = HashSet::new();
            while let Some(cur) = stk.pop() {
                let addr = cur as *const GCSafeRope as usize;
                if !seen.insert(addr) {
                    continue;
                }
                match cur.kind {
                    RopeKind::Id => {}
                    RopeKind::Shift => {
                        if cur.shift_op().delta <= 0 {
                            return false;
                        }
                    }
                    RopeKind::Rev => stk.push(cur.rev_child().as_ref()),
                    RopeKind::Cat => {
                        let (l, rr) = cur.cat_children();
                        stk.push(l.as_ref());
                        stk.push(rr.as_ref());
                    }
                }
            }
            true
        }
    }
}

pub fn check_safe_eta_wire(
    rope_ops: &mut GCSafeRopeOps,
    bits: &mut LocalBitOps,
    iv_l: &DyadicInterval,
    iv_a: &DyadicInterval,
    w_body: &Rope,
    w_arg: &Rope,
    mirrored_eta: bool,
) -> Option<(Rope, EtaKind)> {
    if w_body.is_id() && w_arg.is_id() {
        if iv_l.slot == iv_a.slot && bits.eq(&iv_l.bits, &iv_a.bits) {
            return Some((Rope::Id, EtaKind::Basic));
        }
        return None;
    }
    if !mirrored_eta || w_body.is_id() || w_arg.is_id() {
        return None;
    }
    if w_body.pol() != PolClass::Mix
        && w_arg.pol() != PolClass::Mix
        && iv_l.bits.is_none()
        && iv_a.bits.is_none()
    {
        let mut ops_b = Vec::new();
        let mut ops_a = Vec::new();
        rope_ops.flatten_into(w_body, &mut ops_b);
        rope_ops.flatten_into(w_arg, &mut ops_a);
        if ops_b.len() != ops_a.len() {
            return None;
        }
        for (ob, oa) in ops_b.iter().zip(ops_a.iter()) {
            rope_ops.shift_ops += 1;
            if ob.m != oa.m || ob.delta != oa.delta || ob.lo != oa.lo || ob.towards_b != oa.towards_b {
                return None;
            }
        }
        let mut cur = iv_l.slot as i64;
        for o in &ops_b {
            rope_ops.shift_ops += 1;
            if o.delta > 0 {
                if !o.towards_b {
                    if !(cur > o.m as i64) {
                        return None;
                    }
                    cur += o.delta;
                } else {
                    if !(cur - o.delta > o.m as i64) {
                        return None;
                    }
                    cur -= o.delta;
                }
            } else if !o.towards_b {
                if !(cur > o.m as i64 && cur >= (o.lo as i64) - o.delta) {
                    return None;
                }
                cur += o.delta;
            } else {
                if !(cur >= o.lo as i64 && cur - o.delta > o.m as i64) {
                    return None;
                }
                cur -= o.delta;
            }
        }
        if cur != iv_a.slot as i64 {
            return None;
        }
        let mut merged_ops: Vec<ShiftDesc> = Vec::with_capacity(ops_b.len());
        let mut has_l = false;
        let mut has_r = false;
        for (ob, oa) in ops_b.iter().zip(ops_a.iter()) {
            if ob.towards_b {
                has_r = true;
            } else {
                has_l = true;
            }
            merged_ops.push(ShiftDesc {
                all_safe: ob.all_safe && oa.all_safe,
                is_mix: false,
                ..*ob
            });
        }
        let pol = if has_l && has_r {
            PolClass::LR
        } else if has_l {
            PolClass::L
        } else {
            PolClass::R
        };
        return Some((rope_ops.fold_descs(&merged_ops, pol), EtaKind::MirroredPol));
    }
    match (w_body, w_arg) {
        (Rope::Node(wb), Rope::Node(wa))
            if Arc::ptr_eq(wb, wa)
                && (iv_l.slot as i64) >= wb.ts
                && (iv_l.slot as i64) + wb.sh == (iv_a.slot as i64)
                && bits.eq(&iv_l.bits, &iv_a.bits)
                && all_shifts_pos(w_body) =>
        {
            Some((rope_ops.mark_heavy(w_body), EtaKind::MirroredMix))
        }
        (Rope::Shift(sb), Rope::Shift(sa)) if sb == sa => {
            let (_, ts, sh) = sb.bbox();
            if (iv_l.slot as i64) >= ts
                && (iv_l.slot as i64) + sh == (iv_a.slot as i64)
                && bits.eq(&iv_l.bits, &iv_a.bits)
                && sb.delta > 0
            {
                Some((rope_ops.mark_heavy(w_body), EtaKind::MirroredMix))
            } else {
                None
            }
        }
        _ => None,
    }
}
