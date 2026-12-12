//! Zero-global 5-kind Pure-$F^+$ Lambdascope `LSSafeRope` (`Id | BShift | Cat | Rev | Lift`, **72 bytes**)
//! with Zero-Allocation `InlineBShift` (16-byte `LSRope`), ZERO croissants, ZERO Branch B,
//! ZERO `all_safe`, total bijection `eval_bshift`, Pure Single-Owner AVL (`Arc::strong_count == 1`
//! + strict-progress guard), cycle-free `Arc`/`Weak` `_rev_ref`, and Two-Tier Per-`Cat` SoA Local Cache
//! (272B `CatCache8` / 528B `CatCache16` with 8B `BitSlp` + lazy `FxHash` Z-Node Patricia overflow trie).

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};
use std::mem::ManuallyDrop;
use std::ptr;
use std::sync::atomic::{AtomicIsize, AtomicPtr, AtomicU32, Ordering};
use std::sync::{Arc, Mutex, Weak};
use std::time::Instant;

use crate::bits::{fast_is_prefix, BitSlp, LSDyadicPoint, LocalBitOps};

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
pub enum LSRopeKind {
    Id = 0,
    BShift = 1,
    Cat = 2,
    Rev = 3,
    Lift = 4,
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
pub struct BShiftOp {
    pub m: u64,
    pub k: u64,
}

const FLAG_TOWARDS_B: u8 = 1 << 0;
const FLAG_IS_MIX: u8 = 1 << 1;
const FLAG_CACHE_K16: u8 = 1 << 2; // on LSSafeRope.flags

/// Zero-allocation inline BShift (`m: u32`, `k_signed: i32` where `k > 0` = `!towards_b`,
/// `k < 0` = `towards_b`, `flags: u8` for `is_mix`). Fits inside a 16-byte `LSRope`!
#[repr(C)]
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct InlineBShift {
    pub m: u32,
    pub k_signed: i32,
    pub flags: u8, // bit1 = is_mix
}

impl InlineBShift {
    #[inline]
    pub const fn new(m: u32, k: u32, towards_b: bool, is_mix: bool) -> Self {
        let k_signed = if towards_b { -(k as i32) } else { k as i32 };
        let flags = if is_mix { FLAG_IS_MIX } else { 0 };
        Self { m, k_signed, flags }
    }

    #[inline]
    pub const fn towards_b(self) -> bool {
        self.k_signed < 0
    }

    #[inline]
    pub const fn k_abs(self) -> u64 {
        self.k_signed.unsigned_abs() as u64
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
            m: self.m,
            k_signed: -self.k_signed,
            flags: self.flags,
        }
    }

    #[inline]
    pub const fn marked_heavy(self) -> Self {
        Self {
            m: self.m,
            k_signed: self.k_signed,
            flags: self.flags | FLAG_IS_MIX,
        }
    }

    #[inline]
    pub const fn bbox(self) -> (u64, i64, i64) {
        let m = self.m as i64;
        let k = self.k_abs() as i64;
        if self.towards_b() {
            (self.m as u64, m + k + 1, -k)
        } else {
            (self.m as u64, m + 1, k)
        }
    }
}

/// Compact 16-byte `LSRope` value: `Id` (0 heap), `BShift(InlineBShift)` (0 heap!),
/// or `Node(Arc<LSSafeRope>)` (for `Cat`, `Rev`, `Lift`, or >31-bit shifts).
#[derive(Clone)]
pub enum LSRope {
    Id,
    BShift(InlineBShift),
    Node(Arc<LSSafeRope>),
}

impl LSRope {
    #[inline]
    pub fn is_id(&self) -> bool {
        matches!(self, LSRope::Id)
    }

    #[inline]
    pub fn pol(&self) -> PolClass {
        match self {
            LSRope::Id => PolClass::Id,
            LSRope::BShift(s) => s.pol(),
            LSRope::Node(n) => n.pol,
        }
    }

    #[inline]
    pub fn ptr_or_val_eq(&self, other: &LSRope) -> bool {
        match (self, other) {
            (LSRope::Id, LSRope::Id) => true,
            (LSRope::BShift(a), LSRope::BShift(b)) => a.m == b.m && a.k_signed == b.k_signed,
            (LSRope::Node(a), LSRope::Node(b)) => Arc::ptr_eq(a, b),
            _ => false,
        }
    }
}

#[repr(C)]
pub union LSRopePayload {
    pub bshift: BShiftOp,
    pub cat: ManuallyDrop<(Arc<LSSafeRope>, Arc<LSSafeRope>)>,
    pub rev: ManuallyDrop<(Arc<LSSafeRope>, usize)>,
    pub lift: ManuallyDrop<(Arc<LSSafeRope>, u64)>,
}

/// One value slot in a `Cat` node's fixed-width K-slot SoA cache (**24 bytes** with 8B `BitSlp`!).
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

/// Check if `haystack` (with `haystack.len() >= needle.len()`) starts with `needle`.
#[inline]
fn prefix_matches(bits: &mut LocalBitOps, haystack: &BitSlp, needle: &BitSlp) -> bool {
    if let Some(m) = fast_is_prefix(haystack, needle) {
        return m;
    }
    let nl = needle.len();
    let nlz = needle.lead_zeros();
    let hlz = haystack.lead_zeros();
    if nlz == nl {
        hlz >= nl
    } else if hlz != nlz {
        false
    } else if nl == nlz + 1 {
        true
    } else {
        let pref = bits.take_bits(haystack, nl);
        bits.eq(&pref, needle)
    }
}

/// Pure-zeros leaf inside a `ZBranch`.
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

/// Per-`Cat` lazy Z-Node overflow trie with exact Pure-$F^+$ `1^∞` complemented prefix matching.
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
            let el = e.len();
            if el > 0 {
                let cl = cur.len();
                if cl >= el {
                    if !prefix_matches(bits, &cur, e) {
                        return None;
                    }
                    cur = bits.drop_bits(&cur, el);
                } else {
                    // Complemented `cur · 1^∞` matching against longer edge `e`
                    if e.trail_ones() < el - cl {
                        return None;
                    }
                    if cl > 0 && !prefix_matches(bits, e, &cur) {
                        return None;
                    }
                    cur = BitSlp::EMPTY;
                }
            }
            match node {
                ZTrieNode::Leaf {
                    s_out,
                    push,
                    full_pop,
                    ..
                } => return Some((*s_out, push.clone(), full_pop.clone(), cur)),
                ZTrieNode::Branch { zleaf, zmap, .. } => {
                    let lz = cur.lead_zeros();
                    if let Some(zl) = zleaf {
                        if lz >= zl.zero_len {
                            let rem = bits.drop_bits(&cur, zl.zero_len);
                            return Some((zl.s_out, zl.push.clone(), zl.full_pop.clone(), rem));
                        }
                    }
                    // In Pure-F+, even if `lz == cur.len()`, `cur · 1^∞` has a `1` at position `lz`!
                    node = zmap.get(&lz)?;
                    cur = if lz == cur.len() {
                        BitSlp::EMPTY
                    } else {
                        bits.drop_bits(&cur, lz + 1)
                    };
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
        let el = slot.edge().len();
        let lcp_len = if el == 0 {
            0
        } else {
            bits.lcp(slot.edge(), &rem)
        };
        if lcp_len < el {
            if lcp_len == rem.len() {
                *slot = ZTrieNode::Leaf {
                    edge: rem,
                    s_out,
                    push,
                    full_pop,
                };
                return;
            }
            let pref = bits.take_bits(slot.edge(), lcp_len);
            let cut = lcp_len - pref.trail_zeros();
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
            let oz = old_suf.lead_zeros();
            let nz = new_suf.lead_zeros();
            if oz == old_suf.len() {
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
            if nz == new_suf.len() {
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
                if rem2.is_empty() {
                    let e = edge.clone();
                    *slot = ZTrieNode::Leaf {
                        edge: e,
                        s_out,
                        push,
                        full_pop,
                    };
                    return;
                }
                let lz = rem2.lead_zeros();
                if lz == rem2.len() {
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
/// K = 8 -> **272 bytes** (-128B vs v2!); K = 16 -> **528 bytes** (-256B vs v2!).
#[repr(C)]
pub struct CatCache<const K: usize> {
    pub lock: AtomicU32,
    pub count: u16,
    pub head: u16,
    pub overflow: Option<Box<ZOverflowTable>>,
    pub keys: [u64; K],
    pub slots: [CacheSlot; K],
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

/// Global live `LSSafeRope` counter proving 0 `Arc` reference cycles on drop.
pub static LIVE_ROPES: AtomicIsize = AtomicIsize::new(0);

#[inline]
pub fn live_ropes_count() -> isize {
    LIVE_ROPES.load(Ordering::Relaxed)
}

/// Zero-global 5-kind Pure-$F^+$ `LSSafeRope` — compact **72-byte** payload (`x86_64` Windows; -8B vs v2!).
#[repr(C)]
pub struct LSSafeRope {
    pub lo: u64,                           // offset  0 (8B)
    pub ts: i64,                           // offset  8 (8B)
    pub sh: i64,                           // offset 16 (8B)
    pub payload: LSRopePayload,            // offset 24 (16B)
    pub rev_weak: Mutex<Weak<LSSafeRope>>, // offset 40 (16B on x86_64 Windows)
    pub cat_cache: AtomicPtr<u8>,          // offset 56 (8B) — null until POL_MIX Cat eval
    pub depth: u32,                        // offset 64 (4B)
    pub kind: LSRopeKind,                  // offset 68 (1B)
    pub pol: PolClass,                     // offset 69 (1B)
    pub flags: u8,                         // offset 70 (1B)
    pub _pad: u8,                          // offset 71 (1B) -> 72B exact!
}

unsafe impl Send for LSSafeRope {}
unsafe impl Sync for LSSafeRope {}

impl Drop for LSSafeRope {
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
            // Fast zero-alloc direct drop for 99.99%+ of balanced ropes!
            unsafe {
                match self.kind {
                    LSRopeKind::Cat => ManuallyDrop::drop(&mut self.payload.cat),
                    LSRopeKind::Rev => ManuallyDrop::drop(&mut self.payload.rev),
                    LSRopeKind::Lift => ManuallyDrop::drop(&mut self.payload.lift),
                    LSRopeKind::Id | LSRopeKind::BShift => {}
                }
            }
            return;
        }
        // Iterative drop fallback for pathologically deep rope chains (>64 depth): 100% stack-safe!
        let mut stack: Vec<Arc<LSSafeRope>> = Vec::with_capacity(64);
        unsafe {
            match self.kind {
                LSRopeKind::Cat => {
                    let (a, b) = ManuallyDrop::take(&mut self.payload.cat);
                    self.kind = LSRopeKind::Id;
                    if Arc::strong_count(&a) == 1 {
                        stack.push(a);
                    }
                    if Arc::strong_count(&b) == 1 {
                        stack.push(b);
                    }
                }
                LSRopeKind::Rev => {
                    let (a, _) = ManuallyDrop::take(&mut self.payload.rev);
                    self.kind = LSRopeKind::Id;
                    if Arc::strong_count(&a) == 1 {
                        stack.push(a);
                    }
                }
                LSRopeKind::Lift => {
                    let (a, _) = ManuallyDrop::take(&mut self.payload.lift);
                    self.kind = LSRopeKind::Id;
                    if Arc::strong_count(&a) == 1 {
                        stack.push(a);
                    }
                }
                LSRopeKind::Id | LSRopeKind::BShift => {}
            }
        }
        while let Some(arc) = stack.pop() {
            if let Ok(mut inner) = Arc::try_unwrap(arc) {
                unsafe {
                    match inner.kind {
                        LSRopeKind::Cat => {
                            let (a, b) = ManuallyDrop::take(&mut inner.payload.cat);
                            inner.kind = LSRopeKind::Id;
                            if Arc::strong_count(&a) == 1 {
                                stack.push(a);
                            }
                            if Arc::strong_count(&b) == 1 {
                                stack.push(b);
                            }
                        }
                        LSRopeKind::Rev => {
                            let (a, _) = ManuallyDrop::take(&mut inner.payload.rev);
                            inner.kind = LSRopeKind::Id;
                            if Arc::strong_count(&a) == 1 {
                                stack.push(a);
                            }
                        }
                        LSRopeKind::Lift => {
                            let (a, _) = ManuallyDrop::take(&mut inner.payload.lift);
                            inner.kind = LSRopeKind::Id;
                            if Arc::strong_count(&a) == 1 {
                                stack.push(a);
                            }
                        }
                        LSRopeKind::Id | LSRopeKind::BShift => {}
                    }
                }
                // `inner` now has `kind == LSRopeKind::Id`, so its Drop is O(1) non-recursive!
            }
        }
    }
}

impl LSSafeRope {
    #[inline]
    pub fn towards_b(&self) -> bool {
        (self.flags & FLAG_TOWARDS_B) != 0
    }

    #[inline]
    pub fn bshift_op(&self) -> BShiftOp {
        debug_assert_eq!(self.kind, LSRopeKind::BShift);
        unsafe { self.payload.bshift }
    }

    #[inline]
    pub fn cat_children(&self) -> (&Arc<LSSafeRope>, &Arc<LSSafeRope>) {
        debug_assert_eq!(self.kind, LSRopeKind::Cat);
        unsafe { (&self.payload.cat.0, &self.payload.cat.1) }
    }

    #[inline]
    pub fn rev_child(&self) -> &Arc<LSSafeRope> {
        debug_assert_eq!(self.kind, LSRopeKind::Rev);
        unsafe { &self.payload.rev.0 }
    }

    #[inline]
    pub fn lift_parts(&self) -> (&Arc<LSSafeRope>, u64) {
        debug_assert_eq!(self.kind, LSRopeKind::Lift);
        unsafe { (&self.payload.lift.0, self.payload.lift.1) }
    }

    #[inline]
    pub fn eff_depth(&self) -> u32 {
        let mut cur = self;
        loop {
            match cur.kind {
                LSRopeKind::Rev => cur = cur.rev_child(),
                LSRopeKind::Lift => cur = cur.lift_parts().0,
                _ => return cur.depth,
            }
        }
    }
}

/// Unboxed 24-byte BShift descriptor for zero-alloc scratch Vecs.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct BShiftDesc {
    pub m: u64,
    pub k: u64,
    pub towards_b: bool,
    pub is_mix: bool,
}

impl BShiftDesc {
    #[inline]
    pub fn from_inline(s: InlineBShift) -> Self {
        Self {
            m: s.m as u64,
            k: s.k_abs(),
            towards_b: s.towards_b(),
            is_mix: s.is_mix(),
        }
    }

    #[inline]
    pub fn from_node(n: &LSSafeRope) -> Self {
        let op = n.bshift_op();
        Self {
            m: op.m,
            k: op.k,
            towards_b: n.towards_b(),
            is_mix: n.pol == PolClass::Mix,
        }
    }
}

#[derive(Clone, Debug)]
pub struct LSRopeConfig {
    pub enable_fast: bool,
    pub ungated_zero_absorb: bool,
    pub enable_local_bg_absorb: bool,
    pub enable_single_owner_avl: bool,
    pub fast_max_len: usize,
    pub cache_k: usize,             // 8 (default), 16, or 0 (disabled)
    pub enable_overflow_trie: bool, // false = pure fixed-K FIFO ring; true = K-inline + Z-Node overflow
}

impl Default for LSRopeConfig {
    fn default() -> Self {
        Self {
            enable_fast: true,
            ungated_zero_absorb: true,
            enable_local_bg_absorb: true,
            enable_single_owner_avl: true,
            fast_max_len: 64,
            cache_k: 8,
            enable_overflow_trie: false,
        }
    }
}

pub struct LSSafeRopeOps {
    pub cfg: LSRopeConfig,
    pub ops: u64,
    pub shift_ops: u64,
    pub allocated: u64,
    pub mirror_cancels: u64,
    pub rev_weak_hits: u64,
    pub avl_rotations: u64,
    pub single_owner_rotations: u64,
    pub shared_split_blocks: u64,
    pub bg_mix_absorbs: u64,
    pub zero_absorbs: u64,

    // Reusable zero-alloc scratch buffers
    scratch_st: Vec<BShiftDesc>,
    scratch_b: Vec<BShiftDesc>,
    scratch_pend: Vec<BShiftDesc>,
    scratch_l: Vec<BShiftDesc>,
    scratch_r: Vec<BShiftDesc>,
}

impl LSSafeRopeOps {
    pub fn new(cfg: LSRopeConfig) -> Self {
        Self {
            cfg,
            ops: 0,
            shift_ops: 0,
            allocated: 0,
            mirror_cancels: 0,
            rev_weak_hits: 0,
            avl_rotations: 0,
            single_owner_rotations: 0,
            shared_split_blocks: 0,
            bg_mix_absorbs: 0,
            zero_absorbs: 0,
            scratch_st: Vec::with_capacity(32),
            scratch_b: Vec::with_capacity(16),
            scratch_pend: Vec::with_capacity(16),
            scratch_l: Vec::with_capacity(16),
            scratch_r: Vec::with_capacity(16),
        }
    }

    #[inline]
    fn alloc_rope(&mut self, r: LSSafeRope) -> Arc<LSSafeRope> {
        self.allocated += 1;
        LIVE_ROPES.fetch_add(1, Ordering::Relaxed);
        Arc::new(r)
    }

    #[inline]
    fn materialize_bshift(&mut self, s: InlineBShift) -> Arc<LSSafeRope> {
        let (lo, ts, sh) = s.bbox();
        let mut flags = 0u8;
        if s.towards_b() {
            flags |= FLAG_TOWARDS_B;
        }
        if self.cfg.cache_k == 16 {
            flags |= FLAG_CACHE_K16;
        }
        self.alloc_rope(LSSafeRope {
            lo,
            ts,
            sh,
            payload: LSRopePayload {
                bshift: BShiftOp {
                    m: s.m as u64,
                    k: s.k_abs(),
                },
            },
            rev_weak: Mutex::new(Weak::new()),
            cat_cache: AtomicPtr::new(ptr::null_mut()),
            depth: 1,
            kind: LSRopeKind::BShift,
            pol: s.pol(),
            flags,
            _pad: 0,
        })
    }

    #[inline]
    fn materialize(&mut self, r: LSRope) -> Option<Arc<LSSafeRope>> {
        match r {
            LSRope::Id => None,
            LSRope::BShift(s) => Some(self.materialize_bshift(s)),
            LSRope::Node(n) => Some(n),
        }
    }

    #[inline]
    pub fn mk_bshift(&mut self, m: u64, k: u64, towards_b: bool, force_mix: bool) -> LSRope {
        self.ops += 1;
        if k == 0 {
            return LSRope::Id;
        }
        let is_mix = force_mix || !self.cfg.enable_fast;
        if m <= u32::MAX as u64 && k <= i32::MAX as u64 {
            return LSRope::BShift(InlineBShift::new(m as u32, k as u32, towards_b, is_mix));
        }
        let (ts, sh) = if towards_b {
            ((m as i64) + (k as i64) + 1, -(k as i64))
        } else {
            ((m as i64) + 1, k as i64)
        };
        let pol = if is_mix {
            PolClass::Mix
        } else if towards_b {
            PolClass::R
        } else {
            PolClass::L
        };
        let mut flags = 0u8;
        if towards_b {
            flags |= FLAG_TOWARDS_B;
        }
        if self.cfg.cache_k == 16 {
            flags |= FLAG_CACHE_K16;
        }
        LSRope::Node(self.alloc_rope(LSSafeRope {
            lo: m,
            ts,
            sh,
            payload: LSRopePayload {
                bshift: BShiftOp { m, k },
            },
            rev_weak: Mutex::new(Weak::new()),
            cat_cache: AtomicPtr::new(ptr::null_mut()),
            depth: 1,
            kind: LSRopeKind::BShift,
            pol,
            flags,
            _pad: 0,
        }))
    }

    #[inline]
    fn desc_to_rope(&mut self, d: BShiftDesc, force_mix: bool) -> LSRope {
        self.mk_bshift(d.m, d.k, d.towards_b, force_mix || d.is_mix)
    }

    #[inline]
    pub fn mark_heavy(&mut self, r: LSRope) -> LSRope {
        match r {
            LSRope::Id => LSRope::Id,
            LSRope::BShift(s) => LSRope::BShift(s.marked_heavy()),
            LSRope::Node(n) => {
                if n.pol == PolClass::Mix {
                    return LSRope::Node(n);
                }
                match n.kind {
                    LSRopeKind::BShift => {
                        let op = n.bshift_op();
                        self.mk_bshift(op.m, op.k, n.towards_b(), true)
                    }
                    LSRopeKind::Cat => {
                        let (l, r) = n.cat_children();
                        self.mk_cat_arcs(Arc::clone(l), Arc::clone(r), PolClass::Mix)
                    }
                    _ => LSRope::Node(n),
                }
            }
        }
    }

    #[inline]
    fn mk_cat_arcs(&mut self, a: Arc<LSSafeRope>, b: Arc<LSSafeRope>, pol: PolClass) -> LSRope {
        self.ops += 1;
        let dep = a.depth.max(b.depth) + 1;
        let lo = a.lo.min(b.lo);
        let ts = a.ts.max(b.ts - a.sh);
        let sh = a.sh + b.sh;
        let flags = if self.cfg.cache_k == 16 {
            FLAG_CACHE_K16
        } else {
            0
        };
        LSRope::Node(self.alloc_rope(LSSafeRope {
            lo,
            ts,
            sh,
            payload: LSRopePayload {
                cat: ManuallyDrop::new((a, b)),
            },
            rev_weak: Mutex::new(Weak::new()),
            cat_cache: AtomicPtr::new(ptr::null_mut()),
            depth: dep,
            kind: LSRopeKind::Cat,
            pol,
            flags,
            _pad: 0,
        }))
    }

    #[inline]
    fn mk_cat_raw(&mut self, a: LSRope, b: LSRope, pol: PolClass) -> LSRope {
        match (a, b) {
            (LSRope::Id, b) => b,
            (a, LSRope::Id) => a,
            (a, b) => {
                let na = self.materialize(a).unwrap();
                let nb = self.materialize(b).unwrap();
                self.mk_cat_arcs(na, nb, pol)
            }
        }
    }

    fn fold_descs(&mut self, ops: &[BShiftDesc], pol: PolClass) -> LSRope {
        let force_mix = pol == PolClass::Mix;
        let mut res = LSRope::Id;
        for &o in ops {
            let s = self.desc_to_rope(o, force_mix);
            res = if res.is_id() {
                s
            } else {
                self.mk_cat_raw(res, s, pol)
            };
        }
        res
    }

    pub fn flatten_into(&mut self, r: &LSRope, out: &mut Vec<BShiftDesc>) {
        match r {
            LSRope::Id => {}
            LSRope::BShift(s) => {
                self.shift_ops += 1;
                out.push(BShiftDesc::from_inline(*s));
            }
            LSRope::Node(n) => self.flatten_arc_into(n, out),
        }
    }

    fn flatten_arc_into(&mut self, n: &LSSafeRope, out: &mut Vec<BShiftDesc>) {
        match n.kind {
            LSRopeKind::BShift => {
                self.shift_ops += 1;
                out.push(BShiftDesc::from_node(n));
            }
            LSRopeKind::Cat => {
                let (l, r) = n.cat_children();
                self.flatten_arc_into(l, out);
                self.flatten_arc_into(r, out);
            }
            _ => {}
        }
    }

    /// O(1) exact `lift(r, d)`: shifts delimiter domain by `+d` (inline on `BShift`, lazy `Lift` node on `POL_MIX`).
    pub fn lift(&mut self, r: LSRope, d: u64) -> LSRope {
        if d == 0 || r.is_id() {
            return r;
        }
        self.ops += 1;
        match r {
            LSRope::Id => LSRope::Id,
            LSRope::BShift(s) => {
                self.mk_bshift((s.m as u64) + d, s.k_abs(), s.towards_b(), s.is_mix())
            }
            LSRope::Node(n) => {
                if n.kind == LSRopeKind::BShift {
                    let op = n.bshift_op();
                    return self.mk_bshift(op.m + d, op.k, n.towards_b(), n.pol == PolClass::Mix);
                }
                if n.pol != PolClass::Mix {
                    let pol = n.pol;
                    let mut ops = std::mem::take(&mut self.scratch_b);
                    ops.clear();
                    self.flatten_arc_into(&n, &mut ops);
                    for o in ops.iter_mut() {
                        o.m += d;
                    }
                    let res = self.fold_descs(&ops, pol);
                    self.scratch_b = ops;
                    return res;
                }
                let (child, total_d) = if n.kind == LSRopeKind::Lift {
                    let (inner, d0) = n.lift_parts();
                    (Arc::clone(inner), d0 + d)
                } else {
                    (n, d)
                };
                let lo = child.lo + total_d;
                let ts = child.ts + (total_d as i64);
                let sh = child.sh;
                let depth = child.depth + 1;
                let flags = if self.cfg.cache_k == 16 {
                    FLAG_CACHE_K16
                } else {
                    0
                };
                LSRope::Node(self.alloc_rope(LSSafeRope {
                    lo,
                    ts,
                    sh,
                    payload: LSRopePayload {
                        lift: ManuallyDrop::new((child, total_d)),
                    },
                    rev_weak: Mutex::new(Weak::new()),
                    cat_cache: AtomicPtr::new(ptr::null_mut()),
                    depth,
                    kind: LSRopeKind::Lift,
                    pol: PolClass::Mix,
                    flags,
                    _pad: 0,
                }))
            }
        }
    }

    #[inline]
    fn is_mirror_arcs(mut a: &Arc<LSSafeRope>, mut b: &Arc<LSSafeRope>) -> bool {
        while a.kind == LSRopeKind::Lift && b.kind == LSRopeKind::Lift {
            let (ac, ad) = a.lift_parts();
            let (bc, bd) = b.lift_parts();
            if ad != bd {
                break;
            }
            a = ac;
            b = bc;
        }
        if (a.kind == LSRopeKind::Rev && Arc::ptr_eq(a.rev_child(), b))
            || (b.kind == LSRopeKind::Rev && Arc::ptr_eq(b.rev_child(), a))
        {
            return true;
        }
        if a.kind == LSRopeKind::BShift && b.kind == LSRopeKind::BShift {
            let oa = a.bshift_op();
            let ob = b.bshift_op();
            return a.towards_b() != b.towards_b() && oa.m == ob.m && oa.k == ob.k;
        }
        false
    }

    #[inline]
    fn is_mirror_inline_arc(s: InlineBShift, n: &LSSafeRope) -> bool {
        if n.kind == LSRopeKind::BShift {
            let ob = n.bshift_op();
            return s.towards_b() != n.towards_b() && (s.m as u64) == ob.m && s.k_abs() == ob.k;
        }
        false
    }

    #[inline]
    fn try_coalesce_same_m_arcs(&mut self, a: &LSSafeRope, b: &LSSafeRope) -> Option<LSRope> {
        if a.kind == LSRopeKind::BShift && b.kind == LSRopeKind::BShift {
            let oa = a.bshift_op();
            let ob = b.bshift_op();
            if oa.m == ob.m {
                self.shift_ops += 1;
                if a.towards_b() == b.towards_b() {
                    let sum = oa.k.checked_add(ob.k)?;
                    return Some(self.mk_bshift(oa.m, sum, a.towards_b(), true));
                } else if oa.k == ob.k {
                    return Some(LSRope::Id);
                } else if oa.k > ob.k {
                    return Some(self.mk_bshift(oa.m, oa.k - ob.k, a.towards_b(), true));
                } else {
                    return Some(self.mk_bshift(ob.m, ob.k - oa.k, b.towards_b(), true));
                }
            }
        }
        None
    }

    /// Pure Single-Owner (`Arc::strong_count == 1`) splittability check (Sprint 18E).
    /// Replaces DAG-Safe AVL completely (zero `unfolded_len` field, zero shared-DAG memo destruction!).
    #[inline]
    fn is_so_splittable(r: &Arc<LSSafeRope>) -> bool {
        if Arc::strong_count(r) != 1 {
            return false;
        }
        match r.kind {
            LSRopeKind::Cat => true,
            LSRopeKind::Rev => {
                let inn = r.rev_child();
                Arc::strong_count(inn) == 1 && inn.kind == LSRopeKind::Cat
            }
            LSRopeKind::Lift => {
                let (inn, _) = r.lift_parts();
                Arc::strong_count(inn) == 1 && inn.kind == LSRopeKind::Cat
            }
            _ => false,
        }
    }

    #[inline]
    fn peek_children_depths_and_split(r: &Arc<LSSafeRope>) -> (u32, u32, bool, bool) {
        match r.kind {
            LSRopeKind::Cat => {
                let (l, rr) = r.cat_children();
                (
                    l.eff_depth(),
                    rr.eff_depth(),
                    Self::is_so_splittable(l),
                    Self::is_so_splittable(rr),
                )
            }
            LSRopeKind::Rev => {
                let (il, ir) = r.rev_child().cat_children();
                (
                    ir.eff_depth(),
                    il.eff_depth(),
                    Self::is_so_splittable(ir),
                    Self::is_so_splittable(il),
                )
            }
            LSRopeKind::Lift => {
                let (inn, _) = r.lift_parts();
                let (il, ir) = inn.cat_children();
                (
                    il.eff_depth(),
                    ir.eff_depth(),
                    Self::is_so_splittable(il),
                    Self::is_so_splittable(ir),
                )
            }
            _ => (0, 0, false, false),
        }
    }

    fn split_so_owned(&mut self, r: Arc<LSSafeRope>) -> (Arc<LSSafeRope>, Arc<LSSafeRope>) {
        self.avl_rotations += 1;
        self.single_owner_rotations += 1;
        self.ops += 1;
        match r.kind {
            LSRopeKind::Cat => {
                let (l, rr) = {
                    let (a, b) = r.cat_children();
                    (Arc::clone(a), Arc::clone(b))
                };
                drop(r);
                (l, rr)
            }
            LSRopeKind::Rev => {
                let (il, ir) = {
                    let inn = r.rev_child();
                    let (a, b) = inn.cat_children();
                    (Arc::clone(a), Arc::clone(b))
                };
                drop(r);
                self.ops += 1;
                let nr = self.rev_owned(LSRope::Node(ir));
                let nl = self.rev_owned(LSRope::Node(il));
                let a = self.materialize(nr).unwrap();
                let b = self.materialize(nl).unwrap();
                (a, b)
            }
            LSRopeKind::Lift => {
                let (il, ir, ld) = {
                    let (inn, d) = r.lift_parts();
                    let (a, b) = inn.cat_children();
                    (Arc::clone(a), Arc::clone(b), d)
                };
                drop(r);
                self.ops += 1;
                let nl = self.lift(LSRope::Node(il), ld);
                let nr = self.lift(LSRope::Node(ir), ld);
                let a = self.materialize(nl).unwrap();
                let b = self.materialize(nr).unwrap();
                (a, b)
            }
            _ => unreachable!(),
        }
    }

    pub fn rev(&mut self, r: &LSRope) -> LSRope {
        match r {
            LSRope::Id => LSRope::Id,
            LSRope::BShift(s) => {
                self.ops += 1;
                LSRope::BShift(s.flipped())
            }
            LSRope::Node(n) => self.rev_arc(n),
        }
    }

    /// Owned reverse that unwraps `Rev(child)` by value and transfers single-owner `Cat` directly
    /// so `Arc::strong_count == 1` is preserved across rotations!
    #[inline]
    pub fn rev_owned(&mut self, r: LSRope) -> LSRope {
        match r {
            LSRope::Id => LSRope::Id,
            LSRope::BShift(s) => {
                self.ops += 1;
                LSRope::BShift(s.flipped())
            }
            LSRope::Node(n) => {
                if n.kind == LSRopeKind::Rev {
                    self.ops += 1;
                    let inner = Arc::clone(n.rev_child());
                    drop(n);
                    LSRope::Node(inner)
                } else if n.kind == LSRopeKind::Cat && n.pol == PolClass::Mix {
                    self.ops += 1;
                    {
                        let guard = n.rev_weak.lock().unwrap();
                        if let Some(existing) = guard.upgrade() {
                            self.rev_weak_hits += 1;
                            drop(guard);
                            drop(n);
                            return LSRope::Node(existing);
                        }
                    }
                    let lo = n.lo;
                    let ts = n.ts + n.sh;
                    let sh = -n.sh;
                    let depth = n.depth + 1;
                    let flags = if self.cfg.cache_k == 16 {
                        FLAG_CACHE_K16
                    } else {
                        0
                    };
                    let rv = self.alloc_rope(LSSafeRope {
                        lo,
                        ts,
                        sh,
                        payload: LSRopePayload {
                            rev: ManuallyDrop::new((n, 0)),
                        },
                        rev_weak: Mutex::new(Weak::new()),
                        cat_cache: AtomicPtr::new(ptr::null_mut()),
                        depth,
                        kind: LSRopeKind::Rev,
                        pol: PolClass::Mix,
                        flags,
                        _pad: 0,
                    });
                    {
                        let mut guard = rv.rev_child().rev_weak.lock().unwrap();
                        *guard = Arc::downgrade(&rv);
                    }
                    LSRope::Node(rv)
                } else {
                    let res = self.rev_arc(&n);
                    drop(n);
                    res
                }
            }
        }
    }

    fn rev_arc(&mut self, r: &Arc<LSSafeRope>) -> LSRope {
        self.ops += 1;
        if r.kind == LSRopeKind::Rev {
            return LSRope::Node(Arc::clone(r.rev_child()));
        }
        if r.kind == LSRopeKind::BShift {
            let op = r.bshift_op();
            return self.mk_bshift(op.m, op.k, !r.towards_b(), r.pol == PolClass::Mix);
        }
        if r.kind == LSRopeKind::Lift {
            let (child, d) = r.lift_parts();
            let rc = self.rev_arc(child);
            return self.lift(rc, d);
        }
        if r.pol != PolClass::Mix {
            let mut ops = std::mem::take(&mut self.scratch_b);
            ops.clear();
            self.flatten_arc_into(r, &mut ops);
            let mut res = LSRope::Id;
            for i in (0..ops.len()).rev() {
                let o = ops[i];
                let s = self.mk_bshift(o.m, o.k, !o.towards_b, false);
                res = if res.is_id() {
                    s
                } else {
                    let pol = if res.pol() != s.pol() {
                        PolClass::LR
                    } else {
                        res.pol()
                    };
                    self.mk_cat_raw(res, s, pol)
                };
            }
            self.scratch_b = ops;
            return res;
        }
        // POL_MIX Cat: cycle-free Weak `_rev_ref` memoization!
        {
            let guard = r.rev_weak.lock().unwrap();
            if let Some(existing) = guard.upgrade() {
                self.rev_weak_hits += 1;
                return LSRope::Node(existing);
            }
        }
        let flags = if self.cfg.cache_k == 16 {
            FLAG_CACHE_K16
        } else {
            0
        };
        let rv = self.alloc_rope(LSSafeRope {
            lo: r.lo,
            ts: r.ts + r.sh,
            sh: -r.sh,
            payload: LSRopePayload {
                rev: ManuallyDrop::new((Arc::clone(r), 0)),
            },
            rev_weak: Mutex::new(Weak::new()),
            cat_cache: AtomicPtr::new(ptr::null_mut()),
            depth: r.depth + 1,
            kind: LSRopeKind::Rev,
            pol: PolClass::Mix,
            flags,
            _pad: 0,
        });
        {
            let mut guard = r.rev_weak.lock().unwrap();
            *guard = Arc::downgrade(&rv);
        }
        LSRope::Node(rv)
    }

    /// Total Pure-$F^+$ `_push_shift` (ZERO croissants, ZERO Branch B, ZERO failure!).
    fn push_bshift_desc(
        &mut self,
        st: &mut Vec<BShiftDesc>,
        pend: &mut Vec<BShiftDesc>,
        op: BShiftDesc,
    ) {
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
                st.pop();
                if top.m == cur.m {
                    if top.k > cur.k {
                        pend.push(BShiftDesc {
                            m: top.m,
                            k: top.k - cur.k,
                            towards_b: true,
                            is_mix: false,
                        });
                    } else if cur.k > top.k {
                        pend.push(BShiftDesc {
                            m: cur.m,
                            k: cur.k - top.k,
                            towards_b: false,
                            is_mix: false,
                        });
                    }
                } else if top.m < cur.m {
                    pend.push(top);
                    pend.push(BShiftDesc {
                        m: cur.m + top.k,
                        k: cur.k,
                        towards_b: false,
                        is_mix: false,
                    });
                } else {
                    pend.push(BShiftDesc {
                        m: top.m + cur.k,
                        k: top.k,
                        towards_b: true,
                        is_mix: false,
                    });
                    pend.push(cur);
                }
                continue;
            }
            if top.towards_b == cur.towards_b {
                let (lo_op, up_op) = if top.towards_b { (cur, top) } else { (top, cur) };
                if lo_op.m == up_op.m {
                    st.pop();
                    pend.push(BShiftDesc {
                        m: lo_op.m,
                        k: lo_op.k + up_op.k,
                        towards_b: top.towards_b,
                        is_mix: false,
                    });
                    continue;
                }
                if self.cfg.ungated_zero_absorb && lo_op.m == 0 && up_op.m <= lo_op.k {
                    self.zero_absorbs += 1;
                    st.pop();
                    pend.push(BShiftDesc {
                        m: 0,
                        k: lo_op.k + up_op.k,
                        towards_b: top.towards_b,
                        is_mix: false,
                    });
                    continue;
                }
                // Exact Thompson-F Brown-Geoghegan normal-form sorting:
                // POL_L (!towards_b): keep strictly ascending `m` (`f_{m2}^{k2} · f_{m1}^{k1} = f_{m1}^{k1} · f_{m2+k1}^{k2}` for `m1 < m2`)
                if !top.towards_b && top.m > cur.m {
                    st.pop();
                    pend.push(BShiftDesc {
                        m: top.m + cur.k,
                        k: top.k,
                        towards_b: false,
                        is_mix: false,
                    });
                    pend.push(cur);
                    continue;
                }
                // POL_R (towards_b): keep strictly descending `m` (`f_{m1}^{-k1} · f_{m2}^{-k2} = f_{m2+k1}^{-k2} · f_{m1}^{-k1}` for `m1 < m2`)
                if top.towards_b && top.m < cur.m {
                    st.pop();
                    pend.push(top);
                    pend.push(BShiftDesc {
                        m: cur.m + top.k,
                        k: cur.k,
                        towards_b: true,
                        is_mix: false,
                    });
                    continue;
                }
            }
            st.push(cur);
        }
    }

    fn cat_mix_arcs(&mut self, na: Arc<LSSafeRope>, nb: Arc<LSSafeRope>) -> LSRope {
        self.cat_mix_arcs_inner(na, nb, 4, 24)
    }

    fn cat_mix_arcs_inner(
        &mut self,
        na: Arc<LSSafeRope>,
        nb: Arc<LSSafeRope>,
        absorb_budget: u8,
        avl_budget: u8,
    ) -> LSRope {
        if Self::is_mirror_arcs(&na, &nb) {
            self.mirror_cancels += 1;
            return LSRope::Id;
        }

        // Feature 2: Strictly non-expanding O(1) local Brown-Geoghegan absorption at Cat boundaries
        // (exact Thompson-F group identities valid on ALL dyadic points, including sub-unit!).
        if self.cfg.enable_local_bg_absorb && absorb_budget > 0 {
            if let Some(coalesced) = self.try_coalesce_same_m_arcs(&na, &nb) {
                self.bg_mix_absorbs += 1;
                return coalesced;
            }
            // Boundary mirror cancel: Cat(A, X) · Y == A if X · Y == Id
            if na.kind == LSRopeKind::Cat {
                let is_m = {
                    let (_, ax) = na.cat_children();
                    Self::is_mirror_arcs(ax, &nb)
                };
                if is_m {
                    let al = Arc::clone(na.cat_children().0);
                    drop(na);
                    drop(nb);
                    self.mirror_cancels += 1;
                    self.bg_mix_absorbs += 1;
                    return LSRope::Node(al);
                }
            }
            // Boundary mirror cancel: X · Cat(Y, B) == B if X · Y == Id
            if nb.kind == LSRopeKind::Cat {
                let is_m = {
                    let (by, _) = nb.cat_children();
                    Self::is_mirror_arcs(&na, by)
                };
                if is_m {
                    let br = Arc::clone(nb.cat_children().1);
                    drop(na);
                    drop(nb);
                    self.mirror_cancels += 1;
                    self.bg_mix_absorbs += 1;
                    return LSRope::Node(br);
                }
            }
            // Double-Cat boundary mirror cancel: Cat(A, X) · Cat(Y, B) == A · B if X · Y == Id
            if na.kind == LSRopeKind::Cat && nb.kind == LSRopeKind::Cat {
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
                    self.bg_mix_absorbs += 1;
                    return self.cat_mix_arcs_inner(al, br, absorb_budget - 1, avl_budget);
                }
            }
            // Boundary same-m BShift coalescing: Cat(A, BShift(m,k1)) · BShift(m,k2)
            if na.kind == LSRopeKind::Cat && nb.kind == LSRopeKind::BShift {
                let coal = {
                    let (_, ax) = na.cat_children();
                    self.try_coalesce_same_m_arcs(ax, &nb)
                };
                if let Some(z) = coal {
                    let al = Arc::clone(na.cat_children().0);
                    drop(na);
                    drop(nb);
                    self.bg_mix_absorbs += 1;
                    return match self.materialize(z) {
                        None => LSRope::Node(al),
                        Some(za) => self.cat_mix_arcs_inner(al, za, absorb_budget - 1, avl_budget),
                    };
                }
            }
            // Boundary same-m BShift coalescing: BShift(m,k1) · Cat(BShift(m,k2), B)
            if na.kind == LSRopeKind::BShift && nb.kind == LSRopeKind::Cat {
                let coal = {
                    let (by, _) = nb.cat_children();
                    self.try_coalesce_same_m_arcs(&na, by)
                };
                if let Some(z) = coal {
                    let br = Arc::clone(nb.cat_children().1);
                    drop(na);
                    drop(nb);
                    self.bg_mix_absorbs += 1;
                    return match self.materialize(z) {
                        None => LSRope::Node(br),
                        Some(za) => self.cat_mix_arcs_inner(za, br, absorb_budget - 1, avl_budget),
                    };
                }
            }
            // Single-owner Double-Cat same-m BShift coalescing (reclaims single-owner Cat immediately!)
            if na.kind == LSRopeKind::Cat
                && nb.kind == LSRopeKind::Cat
                && (Arc::strong_count(&na) == 1 || Arc::strong_count(&nb) == 1)
            {
                let coal = {
                    let (_, ax) = na.cat_children();
                    let (by, _) = nb.cat_children();
                    self.try_coalesce_same_m_arcs(ax, by)
                };
                if let Some(z) = coal {
                    let al = Arc::clone(na.cat_children().0);
                    let br = Arc::clone(nb.cat_children().1);
                    drop(na);
                    drop(nb);
                    self.bg_mix_absorbs += 1;
                    return match self.materialize(z) {
                        None => self.cat_mix_arcs_inner(al, br, absorb_budget - 1, avl_budget),
                        Some(za) => {
                            let left = self.cat_mix_arcs_inner(al, za, absorb_budget - 1, avl_budget);
                            match self.materialize(left) {
                                None => LSRope::Node(br),
                                Some(la) => {
                                    self.cat_mix_arcs_inner(la, br, absorb_budget - 1, avl_budget)
                                }
                            }
                        }
                    };
                }
            }
        }

        // Pure Single-Owner AVL (`Arc::strong_count == 1` + strict-progress guard; Sprint 18E!)
        if avl_budget > 0 && self.cfg.enable_single_owner_avl {
            let da = na.eff_depth();
            let db = nb.eff_depth();
            if da > db + 1 {
                if Self::is_so_splittable(&na) {
                    let (dl, dr, _, cr) = Self::peek_children_depths_and_split(&na);
                    if dr < dl || cr {
                        let (al, ar) = self.split_so_owned(na);
                        let nr = self.cat_mix_arcs_inner(ar, nb, absorb_budget, avl_budget - 1);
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
                        return LSRope::Node(al);
                    }
                } else if matches!(na.kind, LSRopeKind::Cat | LSRopeKind::Rev | LSRopeKind::Lift) {
                    self.shared_split_blocks += 1;
                }
            } else if db > da + 1 {
                if Self::is_so_splittable(&nb) {
                    let (dl, dr, cl, _) = Self::peek_children_depths_and_split(&nb);
                    if dl < dr || cl {
                        let (bl, br) = self.split_so_owned(nb);
                        let nl = self.cat_mix_arcs_inner(na, bl, absorb_budget, avl_budget - 1);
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
                        return LSRope::Node(br);
                    }
                } else if matches!(nb.kind, LSRopeKind::Cat | LSRopeKind::Rev | LSRopeKind::Lift) {
                    self.shared_split_blocks += 1;
                }
            }
        }
        self.mk_cat_arcs(na, nb, PolClass::Mix)
    }

    pub fn cat(&mut self, a: LSRope, b: LSRope) -> LSRope {
        match (&a, &b) {
            (LSRope::Id, _) => return b,
            (_, LSRope::Id) => return a,
            _ => {}
        }
        self.ops += 1;

        // Ultra-fast zero-alloc path for `(InlineBShift, InlineBShift)`!
        if let (LSRope::BShift(sa), LSRope::BShift(sb)) = (&a, &b) {
            let (sa, sb) = (*sa, *sb);
            if sa.m == sb.m && sa.k_signed == -sb.k_signed {
                self.mirror_cancels += 1;
                return LSRope::Id;
            }
            if self.cfg.enable_fast && !sa.is_mix() && !sb.is_mix() {
                self.shift_ops += 2;
                let ma = sa.m as u64;
                let ka = sa.k_abs();
                let mb = sb.m as u64;
                let kb = sb.k_abs();
                if sa.towards_b() == sb.towards_b() {
                    let (lo_m, lo_k, up_m, up_k) = if sa.towards_b() {
                        (mb, kb, ma, ka)
                    } else {
                        (ma, ka, mb, kb)
                    };
                    if lo_m == up_m {
                        return self.mk_bshift(lo_m, lo_k + up_k, sa.towards_b(), false);
                    }
                    if self.cfg.ungated_zero_absorb && lo_m == 0 && up_m <= lo_k {
                        self.zero_absorbs += 1;
                        return self.mk_bshift(0, lo_k + up_k, sa.towards_b(), false);
                    }
                    if !sa.towards_b() && ma > mb {
                        let n1 = self.mk_bshift(mb, kb, false, false);
                        let n2 = self.mk_bshift(ma + kb, ka, false, false);
                        return self.mk_cat_raw(n1, n2, PolClass::L);
                    }
                    if sa.towards_b() && ma < mb {
                        let n1 = self.mk_bshift(mb + ka, kb, true, false);
                        let n2 = self.mk_bshift(ma, ka, true, false);
                        return self.mk_cat_raw(n1, n2, PolClass::R);
                    }
                    return self.mk_cat_raw(a, b, sa.pol());
                } else if !sa.towards_b() && sb.towards_b() {
                    return self.mk_cat_raw(a, b, PolClass::LR);
                } else {
                    // sa.towards_b() && !sb.towards_b() -> total head-on commutation/partial cancel!
                    if ma == mb {
                        return if ka > kb {
                            self.mk_bshift(ma, ka - kb, true, false)
                        } else {
                            self.mk_bshift(mb, kb - ka, false, false)
                        };
                    } else if ma < mb {
                        let nl = self.mk_bshift(mb + ka, kb, false, false);
                        return self.mk_cat_raw(nl, a, PolClass::LR);
                    } else {
                        let nr = self.mk_bshift(ma + kb, ka, true, false);
                        return self.mk_cat_raw(b, nr, PolClass::LR);
                    }
                }
            }
            let na = self.materialize_bshift(sa);
            let nb = self.materialize_bshift(sb);
            return self.cat_mix_arcs(na, nb);
        }

        // Zero-alloc inline-vs-Node mirror & boundary mirror check before materialization
        if let (LSRope::BShift(sa), LSRope::Node(nb)) = (&a, &b) {
            if Self::is_mirror_inline_arc(*sa, nb) {
                self.mirror_cancels += 1;
                return LSRope::Id;
            }
            if self.cfg.enable_local_bg_absorb && nb.kind == LSRopeKind::Cat {
                let (by, br) = nb.cat_children();
                if Self::is_mirror_inline_arc(*sa, by) {
                    let res = LSRope::Node(Arc::clone(br));
                    self.mirror_cancels += 1;
                    self.bg_mix_absorbs += 1;
                    return res;
                }
            }
        }
        if let (LSRope::Node(na), LSRope::BShift(sb)) = (&a, &b) {
            if Self::is_mirror_inline_arc(*sb, na) {
                self.mirror_cancels += 1;
                return LSRope::Id;
            }
            if self.cfg.enable_local_bg_absorb && na.kind == LSRopeKind::Cat {
                let (al, ax) = na.cat_children();
                if Self::is_mirror_inline_arc(*sb, ax) {
                    let res = LSRope::Node(Arc::clone(al));
                    self.mirror_cancels += 1;
                    self.bg_mix_absorbs += 1;
                    return res;
                }
            }
        }

        if let (LSRope::Node(na), LSRope::Node(nb)) = (&a, &b) {
            if Self::is_mirror_arcs(na, nb) {
                self.mirror_cancels += 1;
                return LSRope::Id;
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
            for &o in &b_ops {
                self.push_bshift_desc(&mut st, &mut pend, o);
            }
            let res = if st.is_empty() {
                LSRope::Id
            } else {
                let is_pol = st.len() <= self.cfg.fast_max_len;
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
                let r_l = self.fold_descs(&lefts, if is_pol { PolClass::L } else { PolClass::Mix });
                let r_r =
                    self.fold_descs(&rights, if is_pol { PolClass::R } else { PolClass::Mix });
                self.scratch_l = lefts;
                self.scratch_r = rights;
                match (r_l, r_r) {
                    (LSRope::Id, rr) => rr,
                    (ll, LSRope::Id) => ll,
                    (ll, rr) => {
                        self.mk_cat_raw(ll, rr, if is_pol { PolClass::LR } else { PolClass::Mix })
                    }
                }
            };
            self.scratch_st = st;
            self.scratch_b = b_ops;
            self.scratch_pend = pend;
            return res;
        }

        let na = self.materialize(a).unwrap();
        let nb = self.materialize(b).unwrap();
        self.cat_mix_arcs(na, nb)
    }

    /// Split a polarized `LSRope` into `(ops_L, ops_R)` into reusable scratch slices,
    /// returning `(w_l, w_r)` or computing `push_dup` directly with ZERO heap allocations on `Id`/`BShift`!
    #[inline]
    pub fn split_polarized_into(
        &mut self,
        w: &LSRope,
        ops_l: &mut Vec<BShiftDesc>,
        ops_r: &mut Vec<BShiftDesc>,
    ) {
        ops_l.clear();
        ops_r.clear();
        match w {
            LSRope::Id => {}
            LSRope::BShift(s) => {
                self.shift_ops += 1;
                let d = BShiftDesc::from_inline(*s);
                if d.towards_b {
                    ops_r.push(d);
                } else {
                    ops_l.push(d);
                }
            }
            LSRope::Node(_) => {
                let mut all = std::mem::take(&mut self.scratch_b);
                all.clear();
                self.flatten_into(w, &mut all);
                for &o in &all {
                    if o.towards_b {
                        ops_r.push(o);
                    } else {
                        ops_l.push(o);
                    }
                }
                self.scratch_b = all;
            }
        }
    }

    /// Absorb any polarized `L`-shifts (`towards_b == false`) on the left of a wire exiting a closed component.
    /// Returns `(stripped_wire, absorbed_any)`. On `PolClass::Mix`, returns `(w, false)` unchanged!
    #[inline]
    pub fn absorb_closed_left(&mut self, w: LSRope) -> (LSRope, bool) {
        if !self.cfg.enable_fast {
            return (w, false);
        }
        match w {
            LSRope::Id => (LSRope::Id, false),
            LSRope::BShift(s) => {
                if !s.is_mix() && !s.towards_b() {
                    (LSRope::Id, true)
                } else {
                    (LSRope::BShift(s), false)
                }
            }
            LSRope::Node(n) => match n.pol {
                PolClass::Id => (LSRope::Id, false),
                PolClass::L => (LSRope::Id, true),
                PolClass::R | PolClass::Mix => (LSRope::Node(n), false),
                PolClass::LR => {
                    let mut all = std::mem::take(&mut self.scratch_b);
                    let mut rights = std::mem::take(&mut self.scratch_r);
                    all.clear();
                    rights.clear();
                    self.flatten_arc_into(&n, &mut all);
                    let mut had_l = false;
                    for &o in &all {
                        if o.towards_b {
                            rights.push(o);
                        } else {
                            had_l = true;
                        }
                    }
                    let res = self.fold_descs(&rights, PolClass::R);
                    self.scratch_b = all;
                    self.scratch_r = rights;
                    (res, had_l)
                }
            },
        }
    }

    /// Exact Pure-$F^+$ `push_dup(slot, ops, is_right)` for integer-slot `dup`.
    #[inline]
    pub fn push_dup_descs(
        &mut self,
        mut slot: u64,
        ops: &[BShiftDesc],
        is_right: bool,
    ) -> (LSDyadicPoint, LSRope) {
        if ops.is_empty() {
            return (LSDyadicPoint::integer(slot), LSRope::Id);
        }
        self.shift_ops += ops.len() as u64;
        let n = ops.len();
        for idx in 0..n {
            let o = if is_right { ops[n - 1 - idx] } else { ops[idx] };
            self.shift_ops += 1;
            if slot >= o.m {
                slot += o.k;
            }
        }
        let pol = if is_right { PolClass::R } else { PolClass::L };
        (LSDyadicPoint::integer(slot), self.fold_descs(ops, pol))
    }

    #[inline]
    pub fn fold_pol(&mut self, ops: &[BShiftDesc], pol: PolClass) -> LSRope {
        self.fold_descs(ops, pol)
    }

    #[inline]
    pub fn fold_lifted_left(&mut self, ops_l: &[BShiftDesc]) -> LSRope {
        if ops_l.is_empty() {
            return LSRope::Id;
        }
        let mut res = LSRope::Id;
        for &o in ops_l {
            let s = self.mk_bshift(o.m + 1, o.k, false, false);
            res = if res.is_id() {
                s
            } else {
                self.mk_cat_raw(res, s, PolClass::L)
            };
        }
        res
    }
}

// =============================================================================
// Two-Tier Per-`Cat` Evaluator: Inline K-Slot Ring-Buffer FIFO + Lazy Z-Node Overflow
// =============================================================================

pub struct LSRopeEval {
    pub cache_k: usize,
    pub enable_overflow_trie: bool,
    pub ops: u64,
    pub total_evals: u64,
    pub total_calls: u64,
    pub total_hits: u64,
    pub total_skips: u64,
    pub cache_lookups: u64,
    pub cache_hits: u64,
    pub cache_evictions: u64,
    pub max_bit_len: u64,
    pub timed_out: bool,
}

impl LSRopeEval {
    pub fn new(cache_k: usize) -> Self {
        Self::with_overflow(cache_k, false)
    }

    pub fn with_overflow(cache_k: usize, enable_overflow_trie: bool) -> Self {
        Self {
            cache_k,
            enable_overflow_trie,
            ops: 0,
            total_evals: 0,
            total_calls: 0,
            total_hits: 0,
            total_skips: 0,
            cache_lookups: 0,
            cache_hits: 0,
            cache_evictions: 0,
            max_bit_len: 0,
            timed_out: false,
        }
    }

    #[inline]
    fn get_or_init_cache<const K: usize>(node: &LSSafeRope) -> *mut CatCache<K> {
        let p = node.cat_cache.load(Ordering::Acquire);
        if !p.is_null() {
            return p as *mut CatCache<K>;
        }
        let boxed = Box::into_raw(Box::new(CatCache::<K>::new())) as *mut u8;
        match node
            .cat_cache
            .compare_exchange(ptr::null_mut(), boxed, Ordering::AcqRel, Ordering::Acquire)
        {
            Ok(_) => boxed as *mut CatCache<K>,
            Err(existing) => {
                unsafe {
                    drop(Box::from_raw(boxed as *mut CatCache<K>));
                }
                existing as *mut CatCache<K>
            }
        }
    }

    fn cache_lookup<const K: usize>(
        &mut self,
        bits: &mut LocalBitOps,
        node: &LSSafeRope,
        rev: bool,
        s: u64,
        stk: &BitSlp,
    ) -> Option<(u64, BitSlp, BitSlp, BitSlp)> {
        self.cache_lookups += 1;
        self.ops += 1;
        let ptr = node.cat_cache.load(Ordering::Acquire) as *mut CatCache<K>;
        if ptr.is_null() {
            return None;
        }
        let key = if rev { (1u64 << 63) | s } else { s };
        let sl = stk.len();
        let cache = unsafe { &*ptr };
        cache.acquire();

        if let Some(ref trie) = cache.overflow {
            let res = trie.lookup(bits, key, stk, &mut self.ops);
            cache.release();
            if res.is_some() {
                self.cache_hits += 1;
                self.total_hits += 1;
            }
            return res;
        }

        let n = cache.count as usize;
        let head = cache.head as usize;
        let mut found: Option<(u64, BitSlp, BitSlp, BitSlp)> = None;
        for step in 0..n {
            let idx = if n < K {
                n - 1 - step
            } else {
                (head + K - 1 - step) % K
            };
            self.ops += 1;
            if cache.keys[idx] != key {
                continue;
            }
            let slot = &cache.slots[idx];
            let pl = slot.pop.len();
            if pl == 0 {
                found = Some((slot.s_out, slot.push.clone(), slot.pop.clone(), stk.clone()));
                break;
            } else if sl >= pl {
                if prefix_matches(bits, stk, &slot.pop) {
                    let rem = bits.drop_bits(stk, pl);
                    found = Some((slot.s_out, slot.push.clone(), slot.pop.clone(), rem));
                    break;
                }
            } else {
                // Complemented `stk · 1^∞` matching against longer `slot.pop`
                if slot.pop.trail_ones() >= pl - sl
                    && (sl == 0 || prefix_matches(bits, &slot.pop, stk))
                {
                    found = Some((
                        slot.s_out,
                        slot.push.clone(),
                        slot.pop.clone(),
                        BitSlp::EMPTY,
                    ));
                    break;
                }
            }
        }
        cache.release();
        if found.is_some() {
            self.cache_hits += 1;
            self.total_hits += 1;
        }
        found
    }

    fn cache_insert<const K: usize>(
        &mut self,
        bits: &mut LocalBitOps,
        node: &LSSafeRope,
        rev: bool,
        s: u64,
        tot_pop: &BitSlp,
        s_out: u64,
        tot_push: &BitSlp,
    ) {
        self.ops += 1;
        let ptr = Self::get_or_init_cache::<K>(node);
        let key = if rev { (1u64 << 63) | s } else { s };
        let cache = unsafe { &mut *ptr };
        cache.acquire();

        if let Some(ref mut trie) = cache.overflow {
            trie.insert(
                bits,
                key,
                tot_pop.clone(),
                s_out,
                tot_push.clone(),
                &mut self.ops,
            );
            cache.release();
            return;
        }

        let entry = CacheSlot {
            s_out,
            pop: tot_pop.clone(),
            push: tot_push.clone(),
        };
        let n = cache.count as usize;
        if n < K {
            cache.keys[n] = key;
            cache.slots[n] = entry;
            cache.count = (n + 1) as u16;
            if n + 1 == K {
                cache.head = 0;
            }
        } else if self.enable_overflow_trie {
            let mut trie = Box::new(ZOverflowTable::new());
            for i in 0..K {
                let k_i = std::mem::replace(&mut cache.keys[i], CACHE_EMPTY);
                let sl = std::mem::replace(&mut cache.slots[i], CacheSlot::EMPTY);
                if k_i != CACHE_EMPTY {
                    trie.insert(bits, k_i, sl.pop, sl.s_out, sl.push, &mut self.ops);
                }
            }
            trie.insert(
                bits,
                key,
                tot_pop.clone(),
                s_out,
                tot_push.clone(),
                &mut self.ops,
            );
            cache.overflow = Some(trie);
        } else {
            self.cache_evictions += 1;
            let h = cache.head as usize;
            cache.keys[h] = key;
            cache.slots[h] = entry;
            cache.head = ((h + 1) % K) as u16;
        }
        cache.release();
    }

    #[inline]
    fn eval_bshift_prim(
        &mut self,
        bits: &mut LocalBitOps,
        m: u64,
        k: u64,
        eff_tb: bool,
        s: u64,
        stk: &BitSlp,
    ) -> (u64, BitSlp, BitSlp, BitSlp) {
        if eff_tb {
            let r = s - m;
            let push = if r == 0 {
                bits.mk_zeros(k)
            } else {
                let z = bits.mk_zeros(k - r);
                bits.cat(z, BitSlp::ONE)
            };
            (m, push, BitSlp::EMPTY, stk.clone())
        } else {
            let lz = stk.lead_zeros();
            if lz >= k {
                let pop = bits.mk_zeros(k);
                let rem = bits.drop_bits(stk, k);
                (m, BitSlp::EMPTY, pop, rem)
            } else {
                let rem = if lz == stk.len() {
                    BitSlp::EMPTY
                } else {
                    bits.drop_bits(stk, lz + 1)
                };
                let z = bits.mk_zeros(lz);
                let pop = bits.cat(z, BitSlp::ONE);
                (m + k - lz, BitSlp::EMPTY, pop, rem)
            }
        }
    }

    /// Iterative stack-safe rope evaluator (ZERO recursion — immune to stack overflow on arbitrary depth!).
    fn eval_sub(
        &mut self,
        bits: &mut LocalBitOps,
        root_node: &LSSafeRope,
        root_rev: bool,
        root_s: u64,
        root_stk: &BitSlp,
        deadline: Option<Instant>,
    ) -> Result<(u64, BitSlp, BitSlp, BitSlp), String> {
        enum EvalFrame<'a> {
            Eval(&'a LSSafeRope, bool, u64, BitSlp),
            AddLift(u64),
            CatMid {
                node: &'a LSSafeRope,
                rev: bool,
                s_in: u64,
                u2: &'a LSSafeRope,
                r2: bool,
            },
            CatFinish {
                node: &'a LSSafeRope,
                rev: bool,
                s_in: u64,
                p1: BitSlp,
                pop1: BitSlp,
                rem1: BitSlp,
            },
        }

        let mut frames: Vec<EvalFrame<'_>> = Vec::with_capacity(64);
        let mut vals: Vec<(u64, BitSlp, BitSlp, BitSlp)> = Vec::with_capacity(32);
        frames.push(EvalFrame::Eval(root_node, root_rev, root_s, root_stk.clone()));

        while let Some(frame) = frames.pop() {
            match frame {
                EvalFrame::AddLift(d) => {
                    let top = vals.last_mut().unwrap();
                    top.0 += d;
                }
                EvalFrame::CatMid {
                    node,
                    rev,
                    s_in,
                    u2,
                    r2,
                } => {
                    let (s1, p1, pop1, rem1) = vals.pop().unwrap();
                    let mid_stk = bits.cat(p1.clone(), rem1.clone());
                    frames.push(EvalFrame::CatFinish {
                        node,
                        rev,
                        s_in,
                        p1,
                        pop1,
                        rem1,
                    });
                    frames.push(EvalFrame::Eval(u2, r2, s1, mid_stk));
                }
                EvalFrame::CatFinish {
                    node,
                    rev,
                    s_in,
                    p1,
                    pop1,
                    rem1,
                } => {
                    let (s2, p2, pop2, rem2) = vals.pop().unwrap();
                    let l1 = p1.len();
                    let l2 = pop2.len();
                    let (tot_push, tot_pop, tot_rem) = if l2 <= l1 {
                        let dp1 = bits.drop_bits(&p1, l2);
                        (bits.cat(p2, dp1), pop1, rem1)
                    } else {
                        let dpop2 = bits.drop_bits(&pop2, l1);
                        (p2, bits.cat(pop1, dpop2), rem2)
                    };
                    if self.cache_k == 8 {
                        self.cache_insert::<8>(bits, node, rev, s_in, &tot_pop, s2, &tot_push);
                    } else if self.cache_k == 16 {
                        self.cache_insert::<16>(bits, node, rev, s_in, &tot_pop, s2, &tot_push);
                    }
                    vals.push((s2, tot_push, tot_pop, tot_rem));
                }
                EvalFrame::Eval(mut node, mut rev, mut s, stk) => {
                    loop {
                        self.total_calls += 1;
                        self.ops += 1;
                        if let Some(dl) = deadline {
                            if (self.total_calls & 4095) == 0 && Instant::now() >= dl {
                                self.timed_out = true;
                                return Err("TIMEOUT".into());
                            }
                        }
                        match node.kind {
                            LSRopeKind::Id => {
                                vals.push((s, BitSlp::EMPTY, BitSlp::EMPTY, stk));
                                break;
                            }
                            LSRopeKind::Rev => {
                                node = node.rev_child();
                                rev = !rev;
                                continue;
                            }
                            _ => {}
                        }

                        let (lo, ts, sh) = if rev {
                            (node.lo, node.ts + node.sh, -node.sh)
                        } else {
                            (node.lo, node.ts, node.sh)
                        };
                        let si = s as i64;
                        if s < lo || si >= ts {
                            self.total_skips += 1;
                            let out_s = if s < lo { s } else { (si + sh) as u64 };
                            vals.push((out_s, BitSlp::EMPTY, BitSlp::EMPTY, stk));
                            break;
                        }

                        if node.kind == LSRopeKind::Lift {
                            let (child, d) = node.lift_parts();
                            frames.push(EvalFrame::AddLift(d));
                            node = child;
                            s -= d;
                            continue;
                        }

                        if node.kind == LSRopeKind::BShift {
                            let op = node.bshift_op();
                            let eff_tb = node.towards_b() ^ rev;
                            vals.push(self.eval_bshift_prim(bits, op.m, op.k, eff_tb, s, &stk));
                            break;
                        }

                        // LSRopeKind::Cat — check per-Cat two-tier cache
                        if self.cache_k == 8 {
                            if let Some(hit) = self.cache_lookup::<8>(bits, node, rev, s, &stk) {
                                vals.push(hit);
                                break;
                            }
                        } else if self.cache_k == 16 {
                            if let Some(hit) = self.cache_lookup::<16>(bits, node, rev, s, &stk) {
                                vals.push(hit);
                                break;
                            }
                        }

                        let (l_child, r_child) = node.cat_children();
                        let (u1, r1, u2, r2) = if rev {
                            (r_child.as_ref(), true, l_child.as_ref(), true)
                        } else {
                            (l_child.as_ref(), false, r_child.as_ref(), false)
                        };
                        frames.push(EvalFrame::CatMid {
                            node,
                            rev,
                            s_in: s,
                            u2,
                            r2,
                        });
                        node = u1;
                        rev = r1;
                    }
                }
            }
        }
        Ok(vals.pop().unwrap())
    }

    pub fn eval_point_dl(
        &mut self,
        bits: &mut LocalBitOps,
        rope: &LSRope,
        pt: &LSDyadicPoint,
        deadline: Option<Instant>,
    ) -> Result<LSDyadicPoint, String> {
        self.total_evals += 1;
        match rope {
            LSRope::Id => {
                self.ops += 1;
                Ok(pt.clone())
            }
            LSRope::BShift(sb) => {
                self.total_calls += 1;
                self.ops += 1;
                let (lo, ts, sh) = sb.bbox();
                let s = pt.slot;
                let si = s as i64;
                if s < lo || si >= ts {
                    self.total_skips += 1;
                    let out_s = if s < lo { s } else { (si + sh) as u64 };
                    return Ok(LSDyadicPoint::new(out_s, pt.bits.clone()));
                }
                let (s_out, push, _, rem) =
                    self.eval_bshift_prim(bits, sb.m as u64, sb.k_abs(), sb.towards_b(), s, &pt.bits);
                let combined = bits.cat(push, rem);
                let out_slp = bits.strip_ones(combined);
                let bl = out_slp.len();
                if bl > self.max_bit_len {
                    self.max_bit_len = bl;
                }
                Ok(LSDyadicPoint::new(s_out, out_slp))
            }
            LSRope::Node(node) => {
                let (s_out, push, _, rem) =
                    self.eval_sub(bits, node, false, pt.slot, &pt.bits, deadline)?;
                let combined = bits.cat(push, rem);
                let out_slp = bits.strip_ones(combined);
                let bl = out_slp.len();
                if bl > self.max_bit_len {
                    self.max_bit_len = bl;
                }
                Ok(LSDyadicPoint::new(s_out, out_slp))
            }
        }
    }

    #[inline]
    pub fn eval_point(
        &mut self,
        bits: &mut LocalBitOps,
        rope: &LSRope,
        pt: &LSDyadicPoint,
    ) -> Result<LSDyadicPoint, String> {
        self.eval_point_dl(bits, rope, pt, None)
    }
}

// =============================================================================
// Layer 2: Pure-$F^+$ Mirrored Local Safe-Eta Checker (`beta`-commutation guard)
// =============================================================================

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum EtaKind {
    Basic,
    MirroredPol,
    MirroredMix,
}

/// Verify Basic or Mirrored Local `Safe-η` soundness on Pure-$F^+$ `(lam, app)` aux wires.
/// Condition: `w_body == w_arg` AND `eval(cat(rev(w_body), del0_fwd), (0, EMPTY)).slot == 0`.
/// Returns `Some((cat(del0_bwd, w_body), eta_kind))`.
pub fn check_ls_safe_eta_wire(
    rope_ops: &mut LSSafeRopeOps,
    evaluator: &mut LSRopeEval,
    bits: &mut LocalBitOps,
    w_body: &LSRope,
    w_arg: &LSRope,
    mirrored_eta: bool,
) -> Option<(LSRope, EtaKind)> {
    if w_body.is_id() && w_arg.is_id() {
        return Some((rope_ops.mk_bshift(0, 1, false, false), EtaKind::Basic));
    }
    if !mirrored_eta {
        return None;
    }
    if w_body.pol() != PolClass::Mix && w_arg.pol() != PolClass::Mix {
        let mut ops_b = Vec::with_capacity(8);
        let mut ops_a = Vec::with_capacity(8);
        rope_ops.flatten_into(w_body, &mut ops_b);
        rope_ops.flatten_into(w_arg, &mut ops_a);
        if ops_b.len() != ops_a.len() {
            return None;
        }
        for (ob, oa) in ops_b.iter().zip(ops_a.iter()) {
            rope_ops.shift_ops += 1;
            if ob.m != oa.m || ob.k != oa.k || ob.towards_b != oa.towards_b {
                return None;
            }
        }
        let rev_wb = rope_ops.rev(w_body);
        let del0_fwd = rope_ops.mk_bshift(0, 1, true, false);
        let u = rope_ops.cat(rev_wb, del0_fwd);
        let iv0 = evaluator
            .eval_point(bits, &u, &LSDyadicPoint::integer(0))
            .ok()?;
        if iv0.slot != 0 {
            return None;
        }
        let del0_bwd = rope_ops.mk_bshift(0, 1, false, false);
        return Some((
            rope_ops.cat(del0_bwd, w_body.clone()),
            EtaKind::MirroredPol,
        ));
    }
    if w_body.ptr_or_val_eq(w_arg) {
        let rev_wb = rope_ops.rev(w_body);
        let del0_fwd = rope_ops.mk_bshift(0, 1, true, false);
        let u = rope_ops.cat(rev_wb, del0_fwd);
        let iv0 = evaluator
            .eval_point(bits, &u, &LSDyadicPoint::integer(0))
            .ok()?;
        if iv0.slot != 0 {
            return None;
        }
        let del0_bwd = rope_ops.mk_bshift(0, 1, false, false);
        let heavy_wb = rope_ops.mark_heavy(w_body.clone());
        return Some((rope_ops.cat(del0_bwd, heavy_wb), EtaKind::MirroredMix));
    }
    None
}
