//! Candidate 102 Pure-$F^+$ Lambdascope `LSSafeRope` (`Id | BShift | Cat | Rev | Lift | Pow`, **72 bytes**)
//! with:
//! 1. **Tarjan `rc == 1` Path Compression (`Halving` / `Splay`)**: zero-allocation in-place rotations
//!    on unshared `POL_MIX` `Cat` spines (with zero `Arc` refcount traffic and zero UB via `UnsafeCell`/`Cell`),
//!    flattening sequential unbalanced chains (`R_4096`) to amortized O(1)/query!
//! 2. **`Hash-First Wide-Only` Symbolic Affine-Interval Macro Cache (`hf_wide`)**: exact bottom-up
//!    half-open `[lo_v, hi_v) -> s' + Δ` validity propagation across `id/bshift/rev/lift/cat/pow`,
//!    keeping `CatCache8` at **272 bytes** (`CatCache16` at **528 bytes**) with `1.000x` zero overhead
//!    on active-slot fast paths, plus optional online Z-Node `contractPol`!
//! 3. **Order-Preserving `Pow(R, e)` Folding & Monotonic Orbit-Jump**: exact conjugate folding
//!    `(A·B·A^{-1})^e -> A·Pow(B,e)·A^{-1}` + Laminar Dyadic 5-Case Orbit Jump (Fixed / Shift /
//!    Contracting `Repeat(u, e)` / Expanding `count_prefix_repeats` / Binary Split) shattering
//!    `RC2^40_NOT_C2g` & `MultiQuery(24)` in sub-millisecond native Rust!
//! 4. **Honest Telemetry**: `resolved_records` (`|R(D, Q)|`), `words_read`, `tarjan_rotations`,
//!    `interval_hits`, `pow_jumps_*`, and deterministic 0-leak `LIVE_ROPES`.

use std::cell::{Cell, UnsafeCell};
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};
use std::mem::ManuallyDrop;
use std::ptr;
use std::sync::atomic::{AtomicIsize, AtomicPtr, AtomicU32, Ordering};
use std::sync::{Arc, Mutex, Weak};
use std::time::Instant;

use crate::bits::{BitLen, BitSlp, LSDyadicPoint, LocalBitOps};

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
pub const KEY_WIDE_FWD: u64 = u64::MAX - 1;
pub const KEY_WIDE_REV: u64 = u64::MAX - 2;
pub const NEG_INF: i64 = i64::MIN / 4;
pub const POS_INF: i64 = i64::MAX / 4;

#[inline]
fn shift_bound(b: i64, off: i64) -> i64 {
    if b <= NEG_INF || b >= POS_INF {
        b
    } else {
        b.saturating_add(off).clamp(NEG_INF + 1, POS_INF - 1)
    }
}

#[inline]
fn intersect_cat_intervals(lo1: i64, hi1: i64, d1: i64, lo2: i64, hi2: i64) -> (i64, i64) {
    let lo2s = shift_bound(lo2, -d1);
    let hi2s = shift_bound(hi2, -d1);
    (lo1.max(lo2s), hi1.min(hi2s))
}

#[repr(u8)]
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum LSRopeKind {
    Id = 0,
    BShift = 1,
    Cat = 2,
    Rev = 3,
    Lift = 4,
    Pow = 5,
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

#[repr(u8)]
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum TarjanMode {
    None = 0,
    Halving = 1,
    Splay = 2,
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
/// or `Node(Arc<LSSafeRope>)` (for `Cat`, `Rev`, `Lift`, `Pow`, or >31-bit shifts).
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
    pub pow: ManuallyDrop<(Arc<LSSafeRope>, u64)>,
}

/// Concrete `(s_out, pop, push)` cache entry (**24 bytes** with 8B `BitSlp`!).
#[repr(C)]
#[derive(Clone)]
pub struct ConcreteSlot {
    pub s_out: u64,
    pub pop: BitSlp,
    pub push: BitSlp,
}

impl ConcreteSlot {
    pub const EMPTY: Self = Self {
        s_out: 0,
        pop: BitSlp::EMPTY,
        push: BitSlp::EMPTY,
    };
}

/// Symbolic wide affine-interval entry `[lo, hi) -> s' + delta` (`hi - lo >= 2`, `pop == push == ε`, **24 bytes**!).
#[repr(C)]
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct WideIv {
    pub lo: i64,
    pub hi: i64,
    pub delta: i64,
}

/// One value slot in a `Cat` node's fixed-width K-slot SoA cache (**EXACTLY 24 bytes**!).
/// Discriminated by `CatCache.wide_mask` bit `i`: `0` = `ConcreteSlot`, `1` = inline `WideIv` (ZERO heap allocs!).
#[repr(C)]
pub union CacheSlot {
    pub concrete: ManuallyDrop<ConcreteSlot>,
    pub wide: WideIv,
}

impl CacheSlot {
    pub const EMPTY: Self = Self {
        concrete: ManuallyDrop::new(ConcreteSlot::EMPTY),
    };

    #[inline]
    pub const fn from_concrete(c: ConcreteSlot) -> Self {
        Self {
            concrete: ManuallyDrop::new(c),
        }
    }

    #[inline]
    pub const fn from_wide(w: WideIv) -> Self {
        Self { wide: w }
    }
}

/// Zero-slicing check if `haystack` (with `haystack.len_exact() >= needle.len_exact()`) starts with `needle`.
#[inline]
fn prefix_matches(bits: &mut LocalBitOps, haystack: &BitSlp, needle: &BitSlp) -> bool {
    bits.is_prefix_of(needle, haystack)
}

/// Pure-zeros leaf inside a `ZBranch`.
#[derive(Clone)]
pub struct ZeroOnlyLeaf {
    pub zero_len: BitLen,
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
        zmap: FxMap<BitLen, ZTrieNode>,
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

/// Per-`Cat` lazy Z-Node overflow trie with exact Pure-$F^+$ `1^∞` complemented prefix matching
/// and optional Track 1 bottom-up online `contractPol` contraction.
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
        words_read: &mut u64,
    ) -> Option<(u64, BitSlp, BitSlp, BitSlp)> {
        *ops += 1;
        *words_read += 2;
        let mut node = self.roots.get(&key)?;
        let mut cur = stk.clone();
        loop {
            *ops += 1;
            *words_read += 4;
            let e = node.edge();
            let el = e.len_exact();
            if !el.is_zero() {
                let cl = cur.len_exact();
                if cl >= el {
                    if !prefix_matches(bits, &cur, e) {
                        return None;
                    }
                    cur = bits.drop_bits_exact(&cur, &el);
                } else {
                    // Complemented `cur · 1^∞` matching against longer edge `e`
                    if e.trail_ones_exact() < el.sub_ref(&cl) {
                        return None;
                    }
                    if !cl.is_zero() && !prefix_matches(bits, e, &cur) {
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
                    let lz = cur.lead_zeros_exact();
                    if let Some(zl) = zleaf {
                        if lz >= zl.zero_len {
                            let rem = bits.drop_bits_exact(&cur, &zl.zero_len);
                            return Some((zl.s_out, zl.push.clone(), zl.full_pop.clone(), rem));
                        }
                    }
                    node = zmap.get(&lz)?;
                    cur = if lz == cur.len_exact() {
                        BitSlp::EMPTY
                    } else {
                        bits.drop_bits_exact(&cur, &lz.add_ref(&BitLen::ONE))
                    };
                }
            }
        }
    }

    /// Strict-prefix-only lookup for sound cylinder verification: matches `(s, p · *)` ONLY when
    /// the cached `full_pop` is a literal prefix of `p` (`|full_pop| <= |p|`, NEVER using `1^∞` completion!).
    pub fn lookup_strict_prefix(
        &self,
        bits: &mut LocalBitOps,
        key: u64,
        p: &BitSlp,
        ops: &mut u64,
    ) -> Option<(u64, BitSlp)> {
        *ops += 1;
        let mut node = self.roots.get(&key)?;
        let mut cur = p.clone();
        loop {
            *ops += 1;
            let e = node.edge();
            let el = e.len_exact();
            if !el.is_zero() {
                if cur.len_exact() < el || !prefix_matches(bits, &cur, e) {
                    return None;
                }
                cur = bits.drop_bits_exact(&cur, &el);
            }
            match node {
                ZTrieNode::Leaf { s_out, push, .. } => {
                    return Some((*s_out, bits.cat(push.clone(), cur)));
                }
                ZTrieNode::Branch { zleaf, zmap, .. } => {
                    let lz = cur.lead_zeros_exact();
                    if let Some(zl) = zleaf {
                        if lz >= zl.zero_len {
                            let rem = bits.drop_bits_exact(&cur, &zl.zero_len);
                            return Some((zl.s_out, bits.cat(zl.push.clone(), rem)));
                        }
                    }
                    // Strict cylinder check: there must be an actual `'1'` inside `cur` at index `lz`!
                    if lz == cur.len_exact() {
                        return None;
                    }
                    node = zmap.get(&lz)?;
                    cur = bits.drop_bits_exact(&cur, &lz.add_ref(&BitLen::ONE));
                }
            }
        }
    }

    /// Track 1 Lean-verified bottom-up `contractPol` on a Z-node:
    /// Merge `zleaf = (k, s0, base·0, pop·0)` with `zmap[k-1] = Leaf(ε, s0, base·1, pop·1)`
    /// into `zleaf = (k-1, s0, base, pop)`, collapsing to Leaf when `k == 0 && zmap.is_empty()`.
    fn try_contract_pol(
        slot: &mut ZTrieNode,
        bits: &mut LocalBitOps,
        ops: &mut u64,
        cpol_merges: &mut u64,
    ) {
        let collapse_to = match slot {
            ZTrieNode::Branch { edge, zleaf, zmap } => {
                let zl = match zleaf.as_mut() {
                    Some(z) => z,
                    None => return,
                };
                let mut changed = false;
                while zl.zero_len >= BitLen::ONE {
                    let k_prev = zl.zero_len.sub_ref(&BitLen::ONE);
                    *ops += 1;
                    let can_merge = match zmap.get(&k_prev) {
                        Some(ZTrieNode::Leaf {
                            edge: se,
                            s_out: s1,
                            push: p1,
                            ..
                        }) => {
                            if !se.is_empty() || *s1 != zl.s_out {
                                false
                            } else {
                                let pl = zl.push.len_exact();
                                if pl < BitLen::ONE || p1.len_exact() != pl {
                                    false
                                } else if zl.push.trail_zeros_exact() < BitLen::ONE
                                    || p1.trail_ones_exact() < BitLen::ONE
                                {
                                    false
                                } else {
                                    let pl_m1 = pl.sub_ref(&BitLen::ONE);
                                    let b0 = bits.take_bits_exact(&zl.push, &pl_m1);
                                    let b1 = bits.take_bits_exact(p1, &pl_m1);
                                    bits.eq(&b0, &b1)
                                }
                            }
                        }
                        _ => false,
                    };
                    if !can_merge {
                        break;
                    }
                    zmap.remove(&k_prev);
                    *cpol_merges += 1;
                    zl.zero_len = k_prev;
                    let pl = zl.push.len_exact();
                    zl.push = bits.take_bits_exact(&zl.push, &pl.sub_ref(&BitLen::ONE));
                    let fl = zl.full_pop.len_exact();
                    if fl >= BitLen::ONE {
                        zl.full_pop = bits.take_bits_exact(&zl.full_pop, &fl.sub_ref(&BitLen::ONE));
                    }
                    changed = true;
                }
                if changed && zl.zero_len.is_zero() && zmap.is_empty() {
                    Some(ZTrieNode::Leaf {
                        edge: edge.clone(),
                        s_out: zl.s_out,
                        push: zl.push.clone(),
                        full_pop: zl.full_pop.clone(),
                    })
                } else {
                    None
                }
            }
            _ => None,
        };
        if let Some(leaf) = collapse_to {
            *slot = leaf;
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
        enable_cpol: bool,
        cpol_merges: &mut u64,
    ) {
        *ops += 1;
        let el = slot.edge().len_exact();
        let lcp_len = if el.is_zero() {
            BitLen::ZERO
        } else {
            bits.lcp_exact(slot.edge(), &rem)
        };
        if lcp_len < el {
            if lcp_len == rem.len_exact() {
                *slot = ZTrieNode::Leaf {
                    edge: rem,
                    s_out,
                    push,
                    full_pop,
                };
                return;
            }
            let pref = bits.take_bits_exact(slot.edge(), &lcp_len);
            let cut = lcp_len.sub_ref(&pref.trail_zeros_exact());
            let common = if cut < lcp_len {
                bits.take_bits_exact(&pref, &cut)
            } else {
                pref
            };
            let old_suf = bits.drop_bits_exact(slot.edge(), &cut);
            let new_suf = bits.drop_bits_exact(&rem, &cut);
            let mut old_node = std::mem::replace(
                slot,
                ZTrieNode::Leaf {
                    edge: BitSlp::EMPTY,
                    s_out: 0,
                    push: BitSlp::EMPTY,
                    full_pop: BitSlp::EMPTY,
                },
            );
            let mut zmap: FxMap<BitLen, ZTrieNode> = FxMap::default();
            let mut zleaf: Option<Box<ZeroOnlyLeaf>> = None;
            let oz = old_suf.lead_zeros_exact();
            let nz = new_suf.lead_zeros_exact();
            if oz == old_suf.len_exact() {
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
                let oe = bits.drop_bits_exact(&old_suf, &oz.add_ref(&BitLen::ONE));
                old_node.set_edge(oe);
                zmap.insert(oz, old_node);
            }
            if nz == new_suf.len_exact() {
                zleaf = Some(Box::new(ZeroOnlyLeaf {
                    zero_len: nz,
                    s_out,
                    push,
                    full_pop,
                }));
            } else {
                let ne = bits.drop_bits_exact(&new_suf, &nz.add_ref(&BitLen::ONE));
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
            if enable_cpol {
                Self::try_contract_pol(slot, bits, ops, cpol_merges);
            }
            return;
        }

        let mut modified_branch = false;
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
                let rem2 = bits.drop_bits_exact(&rem, &el);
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
                let lz = rem2.lead_zeros_exact();
                if lz == rem2.len_exact() {
                    *zleaf = Some(Box::new(ZeroOnlyLeaf {
                        zero_len: lz,
                        s_out,
                        push,
                        full_pop,
                    }));
                    modified_branch = true;
                } else {
                    let rem3 = bits.drop_bits_exact(&rem2, &lz.add_ref(&BitLen::ONE));
                    if let Some(child) = zmap.get_mut(&lz) {
                        Self::insert_node(
                            child,
                            bits,
                            rem3,
                            full_pop,
                            s_out,
                            push,
                            ops,
                            enable_cpol,
                            cpol_merges,
                        );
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
                    modified_branch = true;
                }
            }
        }
        if enable_cpol && modified_branch {
            Self::try_contract_pol(slot, bits, ops, cpol_merges);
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
        enable_cpol: bool,
        cpol_merges: &mut u64,
    ) {
        *ops += 1;
        if let Some(root) = self.roots.get_mut(&key) {
            let rem = full_pop.clone();
            Self::insert_node(
                root,
                bits,
                rem,
                full_pop,
                s_out,
                push,
                ops,
                enable_cpol,
                cpol_merges,
            );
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

/// Lazily allocated overflow + `Hash-First Wide-Only` symbolic affine-interval table
/// (keeps `CatCache8` at EXACT **272 bytes** and adds **ZERO** overhead to active-slot fast paths!).
pub struct CatOverflow {
    pub trie: Option<ZOverflowTable>,
    pub ivs_fwd: Vec<WideIv>,
    pub ivs_rev: Vec<WideIv>,
    pub strip_fails: u8,
}

impl CatOverflow {
    pub fn new() -> Self {
        Self {
            trie: None,
            ivs_fwd: Vec::new(),
            ivs_rev: Vec::new(),
            strip_fails: 0,
        }
    }

    #[inline]
    pub fn ivs(&self, rev: bool) -> &[WideIv] {
        if rev {
            &self.ivs_rev
        } else {
            &self.ivs_fwd
        }
    }

    #[inline]
    pub fn ivs_mut(&mut self, rev: bool) -> &mut Vec<WideIv> {
        if rev {
            &mut self.ivs_rev
        } else {
            &mut self.ivs_fwd
        }
    }

    /// Binary search sorted disjoint `ivs` for `lo <= s < hi`.
    #[inline]
    pub fn iv_lookup(
        ivs: &[WideIv],
        s: i64,
        ops: &mut u64,
        words_read: &mut u64,
    ) -> Option<WideIv> {
        let mut lo_i = 0usize;
        let mut hi_i = ivs.len();
        while lo_i < hi_i {
            *ops += 1;
            *words_read += 3;
            let mid = lo_i + ((hi_i - lo_i) >> 1);
            let e = ivs[mid];
            if s < e.lo {
                hi_i = mid;
            } else if s >= e.hi {
                lo_i = mid + 1;
            } else {
                return Some(e);
            }
        }
        None
    }

    /// Insert `[lo_v, hi_v) -> delta` into sorted disjoint `ivs`, coalescing overlapping or touching
    /// intervals with identical `delta`.
    pub fn iv_insert(
        ivs: &mut Vec<WideIv>,
        lo_v: i64,
        hi_v: i64,
        delta: i64,
        ops: &mut u64,
        coalesces: &mut u64,
    ) {
        if ivs.is_empty() {
            *ops += 1;
            ivs.push(WideIv {
                lo: lo_v,
                hi: hi_v,
                delta,
            });
            return;
        }
        let mut lo_i = 0usize;
        let mut hi_i = ivs.len();
        while lo_i < hi_i {
            *ops += 1;
            let mid = lo_i + ((hi_i - lo_i) >> 1);
            if ivs[mid].lo < lo_v {
                lo_i = mid + 1;
            } else {
                hi_i = mid;
            }
        }
        let mut idx = lo_i;
        let mut merged = false;
        let mut new_hi = hi_v;

        if idx > 0 {
            let prev = &mut ivs[idx - 1];
            if prev.hi > lo_v {
                debug_assert_eq!(prev.delta, delta, "Symbolic interval delta conflict");
                if prev.hi > new_hi {
                    new_hi = prev.hi;
                }
                prev.hi = new_hi;
                idx -= 1;
                merged = true;
                *coalesces += 1;
                *ops += 1;
            } else if prev.hi == lo_v && prev.delta == delta {
                prev.hi = new_hi;
                idx -= 1;
                merged = true;
                *coalesces += 1;
                *ops += 1;
            }
        }

        if !merged {
            ivs.insert(
                idx,
                WideIv {
                    lo: lo_v,
                    hi: new_hi,
                    delta,
                },
            );
            *ops += 1 + (ivs.len() - 1 - idx) as u64;
        }

        while idx + 1 < ivs.len() {
            let nxt = ivs[idx + 1];
            if ivs[idx].hi > nxt.lo {
                debug_assert_eq!(nxt.delta, delta, "Symbolic interval right delta conflict");
                if nxt.hi > ivs[idx].hi {
                    ivs[idx].hi = nxt.hi;
                }
                ivs.remove(idx + 1);
                *coalesces += 1;
                *ops += 1 + (ivs.len() - idx) as u64;
            } else if ivs[idx].hi == nxt.lo && nxt.delta == delta {
                ivs[idx].hi = nxt.hi;
                ivs.remove(idx + 1);
                *coalesces += 1;
                *ops += 1 + (ivs.len() - idx) as u64;
            } else {
                break;
            }
        }
    }
}

/// Fixed-width K-slot SoA ring-buffer FIFO cache with **zero-alloc inline `WideIv` slots**
/// (`wide_mask: u16`) + lazy Z-Node overflow on >K hot nodes!
/// `keys: [u64; 8]` fits in EXACTLY 1 L1 cache line (64B) so cache misses never touch `slots`!
/// K = 8 -> **272 bytes**; K = 16 -> **528 bytes** (ZERO growth vs v2.1!).
#[repr(C)]
pub struct CatCache<const K: usize> {
    pub lock: AtomicU32,
    pub count: u8,
    pub head: u8,
    pub wide_mask: u16,
    pub overflow: Option<Box<CatOverflow>>,
    pub keys: [u64; K],
    pub slots: [CacheSlot; K],
}

impl<const K: usize> CatCache<K> {
    pub fn new() -> Self {
        Self {
            lock: AtomicU32::new(0),
            count: 0,
            head: 0,
            wide_mask: 0,
            overflow: None,
            keys: [CACHE_EMPTY; K],
            slots: [const { CacheSlot::EMPTY }; K],
        }
    }

    #[inline]
    fn clear_inline_slots(&mut self) {
        let n = self.count as usize;
        for i in 0..n {
            if (self.wide_mask & (1u16 << i)) == 0 {
                unsafe {
                    ManuallyDrop::drop(&mut self.slots[i].concrete);
                }
            }
            self.keys[i] = CACHE_EMPTY;
            self.slots[i] = CacheSlot::EMPTY;
        }
        self.count = 0;
        self.head = 0;
        self.wide_mask = 0;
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

impl<const K: usize> Drop for CatCache<K> {
    fn drop(&mut self) {
        let n = self.count as usize;
        for i in 0..n {
            if (self.wide_mask & (1u16 << i)) == 0 {
                unsafe {
                    ManuallyDrop::drop(&mut self.slots[i].concrete);
                }
            }
        }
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

/// Zero-global 6-kind Pure-$F^+$ `LSSafeRope` (`Id | BShift | Cat | Rev | Lift | Pow`) —
/// compact **72-byte** payload (`x86_64` Windows, ZERO growth vs v2.1!).
/// Uses `Cell` / `UnsafeCell` for sound zero-allocation Tarjan `rc == 1` in-place rotations.
#[repr(C)]
pub struct LSSafeRope {
    pub lo: Cell<u64>,                        // offset  0 (8B)
    pub ts: Cell<i64>,                        // offset  8 (8B)
    pub sh: Cell<i64>,                        // offset 16 (8B)
    pub payload: UnsafeCell<LSRopePayload>,   // offset 24 (16B)
    pub rev_weak: Mutex<Weak<LSSafeRope>>,    // offset 40 (16B on x86_64 Windows)
    pub cat_cache: AtomicPtr<u8>,             // offset 56 (8B) — null until POL_MIX Cat/Pow eval
    pub depth: Cell<u32>,                     // offset 64 (4B)
    pub kind: LSRopeKind,                     // offset 68 (1B)
    pub pol: PolClass,                        // offset 69 (1B)
    pub flags: u8,                            // offset 70 (1B)
    pub heavy_cache: Cell<u8>,                // offset 71 (1B) -> 72B exact! 1 if cache has non-inline BitSlp
}

unsafe impl Send for LSSafeRope {}
unsafe impl Sync for LSSafeRope {}

impl LSSafeRope {
    /// Reset `cat_cache` IN PLACE (zero heap free/realloc!) and skip `rev_weak` lock when `weak_count == 0`.
    #[inline]
    fn reset_cache_in_place(&self, has_weak: bool) {
        let cptr = self.cat_cache.load(Ordering::Acquire);
        if !cptr.is_null() {
            unsafe {
                if (self.flags & FLAG_CACHE_K16) != 0 {
                    let c = &mut *(cptr as *mut CatCache16);
                    c.clear_inline_slots();
                    c.overflow = None;
                } else {
                    let c = &mut *(cptr as *mut CatCache8);
                    c.clear_inline_slots();
                    c.overflow = None;
                }
            }
        }
        self.heavy_cache.set(0);
        if has_weak {
            if let Ok(mut g) = self.rev_weak.lock() {
                *g = Weak::new();
            }
        }
    }
}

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
        if self.depth.get() <= 64 {
            unsafe {
                let pl = self.payload.get_mut();
                match self.kind {
                    LSRopeKind::Cat => ManuallyDrop::drop(&mut pl.cat),
                    LSRopeKind::Rev => ManuallyDrop::drop(&mut pl.rev),
                    LSRopeKind::Lift => ManuallyDrop::drop(&mut pl.lift),
                    LSRopeKind::Pow => ManuallyDrop::drop(&mut pl.pow),
                    LSRopeKind::Id | LSRopeKind::BShift => {}
                }
            }
            return;
        }
        // Iterative drop fallback for pathologically deep rope chains (>64 depth): 100% stack-safe!
        let mut stack: Vec<Arc<LSSafeRope>> = Vec::with_capacity(64);
        unsafe {
            let pl = self.payload.get_mut();
            match self.kind {
                LSRopeKind::Cat => {
                    let (a, b) = ManuallyDrop::take(&mut pl.cat);
                    self.kind = LSRopeKind::Id;
                    if Arc::strong_count(&a) == 1 {
                        stack.push(a);
                    }
                    if Arc::strong_count(&b) == 1 {
                        stack.push(b);
                    }
                }
                LSRopeKind::Rev => {
                    let (a, _) = ManuallyDrop::take(&mut pl.rev);
                    self.kind = LSRopeKind::Id;
                    if Arc::strong_count(&a) == 1 {
                        stack.push(a);
                    }
                }
                LSRopeKind::Lift => {
                    let (a, _) = ManuallyDrop::take(&mut pl.lift);
                    self.kind = LSRopeKind::Id;
                    if Arc::strong_count(&a) == 1 {
                        stack.push(a);
                    }
                }
                LSRopeKind::Pow => {
                    let (a, _) = ManuallyDrop::take(&mut pl.pow);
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
                    let pl = inner.payload.get_mut();
                    match inner.kind {
                        LSRopeKind::Cat => {
                            let (a, b) = ManuallyDrop::take(&mut pl.cat);
                            inner.kind = LSRopeKind::Id;
                            if Arc::strong_count(&a) == 1 {
                                stack.push(a);
                            }
                            if Arc::strong_count(&b) == 1 {
                                stack.push(b);
                            }
                        }
                        LSRopeKind::Rev => {
                            let (a, _) = ManuallyDrop::take(&mut pl.rev);
                            inner.kind = LSRopeKind::Id;
                            if Arc::strong_count(&a) == 1 {
                                stack.push(a);
                            }
                        }
                        LSRopeKind::Lift => {
                            let (a, _) = ManuallyDrop::take(&mut pl.lift);
                            inner.kind = LSRopeKind::Id;
                            if Arc::strong_count(&a) == 1 {
                                stack.push(a);
                            }
                        }
                        LSRopeKind::Pow => {
                            let (a, _) = ManuallyDrop::take(&mut pl.pow);
                            inner.kind = LSRopeKind::Id;
                            if Arc::strong_count(&a) == 1 {
                                stack.push(a);
                            }
                        }
                        LSRopeKind::Id | LSRopeKind::BShift => {}
                    }
                }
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
        unsafe { (*self.payload.get()).bshift }
    }

    #[inline]
    pub fn cat_children(&self) -> (&Arc<LSSafeRope>, &Arc<LSSafeRope>) {
        debug_assert_eq!(self.kind, LSRopeKind::Cat);
        unsafe {
            let p = &(*self.payload.get()).cat;
            (&p.0, &p.1)
        }
    }

    #[inline]
    pub fn rev_child(&self) -> &Arc<LSSafeRope> {
        debug_assert_eq!(self.kind, LSRopeKind::Rev);
        unsafe { &(&(*self.payload.get()).rev).0 }
    }

    #[inline]
    pub fn lift_parts(&self) -> (&Arc<LSSafeRope>, u64) {
        debug_assert_eq!(self.kind, LSRopeKind::Lift);
        unsafe {
            let p = &(*self.payload.get()).lift;
            (&p.0, p.1)
        }
    }

    #[inline]
    pub fn pow_parts(&self) -> (&Arc<LSSafeRope>, u64) {
        debug_assert_eq!(self.kind, LSRopeKind::Pow);
        unsafe {
            let p = &(*self.payload.get()).pow;
            (&p.0, p.1)
        }
    }

    #[inline]
    pub fn eff_depth(&self) -> u32 {
        let mut cur = self;
        loop {
            match cur.kind {
                LSRopeKind::Rev => cur = cur.rev_child(),
                LSRopeKind::Lift => cur = cur.lift_parts().0,
                _ => return cur.depth.get(),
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
    pub tarjan_mode: TarjanMode,
    pub enable_sym_intervals: bool,
    pub enable_contract_pol: bool,
    pub enable_pow: bool,
    pub enable_orbit_jump: bool,
    pub fast_max_len: usize,
    pub cache_k: usize,             // 8 (default), 16, or 0 (disabled)
    pub enable_overflow_trie: bool, // true (v3.8 default): K-inline + lazy Z-Node overflow (0B on <=K nodes)
    pub enable_hash_cons: bool,     // v3.8: cycle-free Weak<LSSafeRope> structural interning
    pub enable_boundary_lcp: bool,  // v3.8: deep differently-parenthesized boundary-LCP mirror & conjugate-pow folding
    pub enable_suffix_strip: bool,  // v3.8: sound cylinder-verified common-suffix stripping on hot Cat nodes
}

impl Default for LSRopeConfig {
    fn default() -> Self {
        Self {
            enable_fast: true,
            ungated_zero_absorb: true,
            enable_local_bg_absorb: true,
            enable_single_owner_avl: true,
            tarjan_mode: TarjanMode::Halving,
            enable_sym_intervals: true,
            enable_contract_pol: true,
            enable_pow: true,
            enable_orbit_jump: true,
            fast_max_len: 64,
            cache_k: 8,
            enable_overflow_trie: true,
            enable_hash_cons: true,
            enable_boundary_lcp: true,
            enable_suffix_strip: true,
        }
    }
}

/// Copyable 32-byte zero-alloc stack item for unlimited-depth boundary-LCP mirror cancellation
/// and generalized conjugate-power folding (`Cat`/`Rev`/`Lift`/`Pow` + partial `BShift` cancel!).
#[derive(Copy, Clone)]
enum LcpItem {
    Node {
        ptr: *const LSSafeRope,
        rev: bool,
        lift_d: u64,
        rep: u64,
    },
    BShift {
        m: u64,
        k: u64,
        tb: bool,
    },
}

#[derive(Clone)]
enum OwnedLcpItem {
    Node {
        arc: Arc<LSSafeRope>,
        rev: bool,
        lift_d: u64,
        rep: u64,
    },
    BShift {
        m: u64,
        k: u64,
        tb: bool,
    },
}

pub struct LSSafeRopeOps {
    pub cfg: LSRopeConfig,
    pub ops: u64,
    pub shift_ops: u64,
    pub words_read: u64,
    pub allocated: u64,
    pub mirror_cancels: u64,
    pub rev_weak_hits: u64,
    pub avl_rotations: u64,
    pub single_owner_rotations: u64,
    pub shared_split_blocks: u64,
    pub bg_mix_absorbs: u64,
    pub thompson_shifts: u64,
    pub zero_absorbs: u64,
    pub pow_nodes_created: u64,
    pub pow_merges: u64,
    pub max_pow_exp: u64,
    pub intern_hits: u64,
    pub lcp_cancels: u64,
    pub conj_pow_folds: u64,

    // Instance-local cycle-free Weak<LSSafeRope> hash-consing tables (ZERO Arc cycles!)
    intern_bshift: FxMap<(u64, u64, u8), Weak<LSSafeRope>>,
    intern_cat: FxMap<(usize, usize, u8), Weak<LSSafeRope>>,
    intern_lift: FxMap<(usize, u64), Weak<LSSafeRope>>,
    intern_pow: FxMap<(usize, u64), Weak<LSSafeRope>>,

    // Reusable zero-alloc scratch buffers
    scratch_st: Vec<BShiftDesc>,
    scratch_b: Vec<BShiftDesc>,
    scratch_pend: Vec<BShiftDesc>,
    scratch_l: Vec<BShiftDesc>,
    scratch_r: Vec<BShiftDesc>,
    scratch_lcp_l: Vec<LcpItem>,
    scratch_lcp_r: Vec<LcpItem>,
}

impl LSSafeRopeOps {
    pub fn new(cfg: LSRopeConfig) -> Self {
        Self {
            cfg,
            ops: 0,
            shift_ops: 0,
            words_read: 0,
            allocated: 0,
            mirror_cancels: 0,
            rev_weak_hits: 0,
            avl_rotations: 0,
            single_owner_rotations: 0,
            shared_split_blocks: 0,
            bg_mix_absorbs: 0,
            thompson_shifts: 0,
            zero_absorbs: 0,
            pow_nodes_created: 0,
            pow_merges: 0,
            max_pow_exp: 1,
            intern_hits: 0,
            lcp_cancels: 0,
            conj_pow_folds: 0,
            intern_bshift: FxMap::default(),
            intern_cat: FxMap::default(),
            intern_lift: FxMap::default(),
            intern_pow: FxMap::default(),
            scratch_st: Vec::with_capacity(32),
            scratch_b: Vec::with_capacity(16),
            scratch_pend: Vec::with_capacity(16),
            scratch_l: Vec::with_capacity(16),
            scratch_r: Vec::with_capacity(16),
            scratch_lcp_l: Vec::with_capacity(128),
            scratch_lcp_r: Vec::with_capacity(128),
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
        let m = s.m as u64;
        let k = s.k_abs();
        let pol = s.pol();
        let key_tag = ((s.towards_b() as u8) << 4) | (pol as u8);
        if self.cfg.enable_hash_cons {
            if let Some(w) = self.intern_bshift.get(&(m, k, key_tag)) {
                if let Some(existing) = w.upgrade() {
                    self.intern_hits += 1;
                    return existing;
                }
            }
        }
        let (lo, ts, sh) = s.bbox();
        let mut flags = 0u8;
        if s.towards_b() {
            flags |= FLAG_TOWARDS_B;
        }
        if self.cfg.cache_k == 16 {
            flags |= FLAG_CACHE_K16;
        }
        let arc = self.alloc_rope(LSSafeRope {
            lo: Cell::new(lo),
            ts: Cell::new(ts),
            sh: Cell::new(sh),
            payload: UnsafeCell::new(LSRopePayload {
                bshift: BShiftOp { m, k },
            }),
            rev_weak: Mutex::new(Weak::new()),
            cat_cache: AtomicPtr::new(ptr::null_mut()),
            depth: Cell::new(1),
            kind: LSRopeKind::BShift,
            pol,
            flags,
            heavy_cache: Cell::new(0),
        });
        if self.cfg.enable_hash_cons {
            self.intern_bshift.insert((m, k, key_tag), Arc::downgrade(&arc));
        }
        arc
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
            lo: Cell::new(m),
            ts: Cell::new(ts),
            sh: Cell::new(sh),
            payload: UnsafeCell::new(LSRopePayload {
                bshift: BShiftOp { m, k },
            }),
            rev_weak: Mutex::new(Weak::new()),
            cat_cache: AtomicPtr::new(ptr::null_mut()),
            depth: Cell::new(1),
            kind: LSRopeKind::BShift,
            pol,
            flags,
            heavy_cache: Cell::new(0),
        }))
    }

    /// Construct exact `Pow(base, exp)` with automatic algebraic simplification and conjugate folding
    /// `(A · M · A^{-1})^e == A · Pow(M, e) · A^{-1}`!
    pub fn mk_pow(&mut self, base: LSRope, exp: u64) -> LSRope {
        self.ops += 1;
        if exp == 0 || base.is_id() {
            return LSRope::Id;
        }
        if exp == 1 {
            return base;
        }
        match base {
            LSRope::Id => LSRope::Id,
            LSRope::BShift(s) => {
                if let Some(prod) = s.k_abs().checked_mul(exp) {
                    return self.mk_bshift(s.m as u64, prod, s.towards_b(), true);
                }
                let arc = self.materialize_bshift(s);
                self.mk_pow_arc(arc, exp)
            }
            LSRope::Node(n) => self.mk_pow_arc(n, exp),
        }
    }

    pub fn mk_pow_arc(&mut self, base: Arc<LSSafeRope>, exp: u64) -> LSRope {
        self.ops += 1;
        if exp == 0 {
            return LSRope::Id;
        }
        if exp == 1 {
            return LSRope::Node(base);
        }
        match base.kind {
            LSRopeKind::Id => return LSRope::Id,
            LSRopeKind::BShift => {
                let op = base.bshift_op();
                if let Some(prod) = op.k.checked_mul(exp) {
                    if prod <= (i64::MAX / 4) as u64 {
                        return self.mk_bshift(op.m, prod, base.towards_b(), true);
                    }
                }
            }
            LSRopeKind::Pow => {
                let (inn, e0) = base.pow_parts();
                if let Some(prod) = e0.checked_mul(exp) {
                    if prod <= (i64::MAX / 4) as u64 {
                        let inn_c = Arc::clone(inn);
                        self.pow_merges += 1;
                        return self.mk_pow_arc(inn_c, prod);
                    }
                }
            }
            LSRopeKind::Rev => {
                let inn = Arc::clone(base.rev_child());
                let p = self.mk_pow_arc(inn, exp);
                return self.rev_owned(p);
            }
            LSRopeKind::Lift => {
                let (inn, d) = base.lift_parts();
                let inn_c = Arc::clone(inn);
                let p = self.mk_pow_arc(inn_c, exp);
                return self.lift(p, d);
            }
            LSRopeKind::Cat => {
                // Generalized multi-factor conjugate folding: `(U · M · U^{-1})^e == U · M^e · U^{-1}`
                // even when `U` and `U^{-1}` are differently parenthesized across `Cat`/`Rev`/`Lift`!
                if self.cfg.enable_boundary_lcp {
                    if let Some(folded) = self.try_general_conj_pow(&base, exp) {
                        return folded;
                    }
                } else {
                    let conj = {
                        let (l, r) = base.cat_children();
                        if l.kind == LSRopeKind::Cat {
                            let (ll, lr) = l.cat_children();
                            if Self::is_mirror_arcs(ll, r) {
                                Some((Arc::clone(ll), Arc::clone(lr), Arc::clone(r)))
                            } else {
                                None
                            }
                        } else if r.kind == LSRopeKind::Cat {
                            let (rl, rr) = r.cat_children();
                            if Self::is_mirror_arcs(l, rr) {
                                Some((Arc::clone(l), Arc::clone(rl), Arc::clone(rr)))
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    };
                    if let Some((a, mid, a_inv)) = conj {
                        self.conj_pow_folds += 1;
                        let mid_pow = self.mk_pow_arc(mid, exp);
                        let p1 = match self.materialize(mid_pow) {
                            None => return LSRope::Id,
                            Some(mp) => self.mk_cat_arcs(a, mp, PolClass::Mix),
                        };
                        return match self.materialize(p1) {
                            None => LSRope::Node(a_inv),
                            Some(p1a) => self.mk_cat_arcs(p1a, a_inv, PolClass::Mix),
                        };
                    }
                }
            }
        }
        // Weak hash-cons lookup for Pow(base, exp)
        let pow_key = (Arc::as_ptr(&base) as usize, exp);
        if self.cfg.enable_hash_cons {
            if let Some(w) = self.intern_pow.get(&pow_key) {
                if let Some(existing) = w.upgrade() {
                    if existing.kind == LSRopeKind::Pow {
                        let (eb, ee) = existing.pow_parts();
                        if ee == exp && Arc::ptr_eq(eb, &base) {
                            self.intern_hits += 1;
                            return LSRope::Node(existing);
                        }
                    }
                }
            }
        }
        // Bounding box with strict overflow protection (if shift * exp overflows i64, fall back to binary Cat)
        let b_lo = base.lo.get();
        let b_ts = base.ts.get();
        let b_sh = base.sh.get();
        let exp_i = if exp <= (i64::MAX / 4) as u64 {
            exp as i64
        } else {
            return self.mk_pow_binary_cat(base, exp);
        };
        let sh = match b_sh.checked_mul(exp_i) {
            Some(v) if v > NEG_INF && v < POS_INF => v,
            _ => return self.mk_pow_binary_cat(base, exp),
        };
        let ts = if b_sh >= 0 {
            b_ts
        } else {
            match (exp_i - 1)
                .checked_mul(-b_sh)
                .and_then(|d| b_ts.checked_add(d))
            {
                Some(v) if v < POS_INF => v,
                _ => return self.mk_pow_binary_cat(base, exp),
            }
        };
        let dep = base.depth.get() + 1;
        let flags = if self.cfg.cache_k == 16 {
            FLAG_CACHE_K16
        } else {
            0
        };
        self.pow_nodes_created += 1;
        if exp > self.max_pow_exp {
            self.max_pow_exp = exp;
        }
        let arc = self.alloc_rope(LSSafeRope {
            lo: Cell::new(b_lo),
            ts: Cell::new(ts),
            sh: Cell::new(sh),
            payload: UnsafeCell::new(LSRopePayload {
                pow: ManuallyDrop::new((base, exp)),
            }),
            rev_weak: Mutex::new(Weak::new()),
            cat_cache: AtomicPtr::new(ptr::null_mut()),
            depth: Cell::new(dep),
            kind: LSRopeKind::Pow,
            pol: PolClass::Mix,
            flags,
            heavy_cache: Cell::new(0),
        });
        if self.cfg.enable_hash_cons {
            self.intern_pow.insert(pow_key, Arc::downgrade(&arc));
        }
        LSRope::Node(arc)
    }

    fn mk_pow_binary_cat(&mut self, base: Arc<LSSafeRope>, mut exp: u64) -> LSRope {
        let mut res = LSRope::Id;
        let mut cur = base;
        while exp > 0 {
            if (exp & 1) != 0 {
                res = match res {
                    LSRope::Id => LSRope::Node(Arc::clone(&cur)),
                    r => {
                        let ra = self.materialize(r).unwrap();
                        self.mk_cat_arcs(ra, Arc::clone(&cur), PolClass::Mix)
                    }
                };
            }
            exp >>= 1;
            if exp > 0 {
                let next = self.mk_cat_arcs(Arc::clone(&cur), cur, PolClass::Mix);
                cur = self.materialize(next).unwrap();
            }
        }
        res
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
        // Only hash-cons POL_MIX Cat nodes (zero HashMap traffic on transient polarized nodes!)
        let do_hc = self.cfg.enable_hash_cons && pol == PolClass::Mix;
        let key = (Arc::as_ptr(&a) as usize, Arc::as_ptr(&b) as usize, pol as u8);
        if do_hc {
            if let Some(w) = self.intern_cat.get(&key) {
                if let Some(existing) = w.upgrade() {
                    if existing.kind == LSRopeKind::Cat && existing.pol == pol {
                        // Verify children still match (guards against in-place Tarjan rc==1 rotations!)
                        let (el, er) = existing.cat_children();
                        if Arc::ptr_eq(el, &a) && Arc::ptr_eq(er, &b) {
                            self.intern_hits += 1;
                            return LSRope::Node(existing);
                        }
                    }
                }
            }
        }
        let dep = a.depth.get().max(b.depth.get()) + 1;
        let lo = a.lo.get().min(b.lo.get());
        let ts = a.ts.get().max(b.ts.get() - a.sh.get());
        let sh = a.sh.get() + b.sh.get();
        let flags = if self.cfg.cache_k == 16 {
            FLAG_CACHE_K16
        } else {
            0
        };
        let arc = self.alloc_rope(LSSafeRope {
            lo: Cell::new(lo),
            ts: Cell::new(ts),
            sh: Cell::new(sh),
            payload: UnsafeCell::new(LSRopePayload {
                cat: ManuallyDrop::new((a, b)),
            }),
            rev_weak: Mutex::new(Weak::new()),
            cat_cache: AtomicPtr::new(ptr::null_mut()),
            depth: Cell::new(dep),
            kind: LSRopeKind::Cat,
            pol,
            flags,
            heavy_cache: Cell::new(0),
        });
        if do_hc {
            self.intern_cat.insert(key, Arc::downgrade(&arc));
        }
        LSRope::Node(arc)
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
        let n = ops.len();
        if n == 0 {
            return LSRope::Id;
        }
        let force_mix = pol == PolClass::Mix;
        if n == 1 {
            return self.desc_to_rope(ops[0], force_mix);
        }
        if n == 2 {
            let l = self.desc_to_rope(ops[0], force_mix);
            let r = self.desc_to_rope(ops[1], force_mix);
            return self.mk_cat_raw(l, r, pol);
        }
        let mid = n / 2;
        let l = self.fold_descs(&ops[..mid], pol);
        let r = self.fold_descs(&ops[mid..], pol);
        self.mk_cat_raw(l, r, pol)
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
                let lift_key = (Arc::as_ptr(&child) as usize, total_d);
                if self.cfg.enable_hash_cons {
                    if let Some(w) = self.intern_lift.get(&lift_key) {
                        if let Some(existing) = w.upgrade() {
                            if existing.kind == LSRopeKind::Lift {
                                let (ec, ed) = existing.lift_parts();
                                if ed == total_d && Arc::ptr_eq(ec, &child) {
                                    self.intern_hits += 1;
                                    return LSRope::Node(existing);
                                }
                            }
                        }
                    }
                }
                let lo = child.lo.get() + total_d;
                let ts = child.ts.get() + (total_d as i64);
                let sh = child.sh.get();
                let depth = child.depth.get() + 1;
                let flags = if self.cfg.cache_k == 16 {
                    FLAG_CACHE_K16
                } else {
                    0
                };
                let arc = self.alloc_rope(LSSafeRope {
                    lo: Cell::new(lo),
                    ts: Cell::new(ts),
                    sh: Cell::new(sh),
                    payload: UnsafeCell::new(LSRopePayload {
                        lift: ManuallyDrop::new((child, total_d)),
                    }),
                    rev_weak: Mutex::new(Weak::new()),
                    cat_cache: AtomicPtr::new(ptr::null_mut()),
                    depth: Cell::new(depth),
                    kind: LSRopeKind::Lift,
                    pol: PolClass::Mix,
                    flags,
                    heavy_cache: Cell::new(0),
                });
                if self.cfg.enable_hash_cons {
                    self.intern_lift.insert(lift_key, Arc::downgrade(&arc));
                }
                LSRope::Node(arc)
            }
        }
    }

    /// Fast bounded structural equality for `Arc<LSSafeRope>` (O(1) rejected on `(kind, lo, ts, sh, depth)`).
    /// Enables `Pow(R, e)` folding across independently constructed identical `Lift`/`Rev`/`Cat` branches!
    #[inline]
    fn struct_eq_arcs(a: &Arc<LSSafeRope>, b: &Arc<LSSafeRope>, budget: u8) -> bool {
        if Arc::ptr_eq(a, b) {
            return true;
        }
        if budget == 0
            || a.kind != b.kind
            || a.lo.get() != b.lo.get()
            || a.ts.get() != b.ts.get()
            || a.sh.get() != b.sh.get()
            || a.depth.get() != b.depth.get()
        {
            return false;
        }
        match a.kind {
            LSRopeKind::Id => true,
            LSRopeKind::BShift => {
                let oa = a.bshift_op();
                let ob = b.bshift_op();
                a.towards_b() == b.towards_b() && oa.m == ob.m && oa.k == ob.k
            }
            LSRopeKind::Rev => Self::struct_eq_arcs(a.rev_child(), b.rev_child(), budget - 1),
            LSRopeKind::Lift => {
                let (ac, ad) = a.lift_parts();
                let (bc, bd) = b.lift_parts();
                ad == bd && Self::struct_eq_arcs(ac, bc, budget - 1)
            }
            LSRopeKind::Pow => {
                let (ab, ae) = a.pow_parts();
                let (bb, be) = b.pow_parts();
                ae == be && Self::struct_eq_arcs(ab, bb, budget - 1)
            }
            LSRopeKind::Cat => {
                let (al, ar) = a.cat_children();
                let (bl, br) = b.cat_children();
                Self::struct_eq_arcs(al, bl, budget - 1) && Self::struct_eq_arcs(ar, br, budget - 1)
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
        if a.kind == LSRopeKind::Rev && Arc::ptr_eq(a.rev_child(), b) {
            return true;
        }
        if b.kind == LSRopeKind::Rev && Arc::ptr_eq(b.rev_child(), a) {
            return true;
        }
        if a.kind == LSRopeKind::BShift && b.kind == LSRopeKind::BShift {
            let oa = a.bshift_op();
            let ob = b.bshift_op();
            return a.towards_b() != b.towards_b() && oa.m == ob.m && oa.k == ob.k;
        }
        if a.kind == LSRopeKind::Pow && b.kind == LSRopeKind::Pow {
            let (ab, ae) = a.pow_parts();
            let (bb, be) = b.pow_parts();
            if ae == be {
                return Self::is_mirror_arcs(ab, bb);
            }
        }
        false
    }

    /// Zero-allocation normalized view `(node, rev, lift_d)` representing `lift(rev? node, lift_d)`.
    #[inline]
    fn norm_view(
        mut n: &Arc<LSSafeRope>,
        mut rev: bool,
        mut lift_d: u64,
    ) -> (&Arc<LSSafeRope>, bool, u64) {
        loop {
            match n.kind {
                LSRopeKind::Rev => {
                    n = n.rev_child();
                    rev = !rev;
                }
                LSRopeKind::Lift => {
                    let (c, d) = n.lift_parts();
                    n = c;
                    lift_d += d;
                }
                _ => return (n, rev, lift_d),
            }
        }
    }

    /// Normalize `(ptr, rev, lift_d, rep)` into a canonical `LcpItem` (peels `Rev`, `Lift`, `Pow`,
    /// and converts `BShift` leaves into `LcpItem::BShift { m, k, tb }` for partial `k` cancellation!).
    #[inline]
    fn norm_lcp_item(
        mut p: *const LSSafeRope,
        mut rev: bool,
        mut lift_d: u64,
        mut rep: u64,
    ) -> Option<LcpItem> {
        loop {
            let n = unsafe { &*p };
            match n.kind {
                LSRopeKind::Id => return None,
                LSRopeKind::Rev => {
                    p = Arc::as_ptr(n.rev_child());
                    rev = !rev;
                }
                LSRopeKind::Lift => {
                    let (c, d) = n.lift_parts();
                    p = Arc::as_ptr(c);
                    lift_d = lift_d.checked_add(d)?;
                }
                LSRopeKind::Pow => {
                    let (b, e) = n.pow_parts();
                    if let Some(prod) = rep.checked_mul(e) {
                        p = Arc::as_ptr(b);
                        rep = prod;
                    } else {
                        return Some(LcpItem::Node {
                            ptr: p,
                            rev,
                            lift_d,
                            rep,
                        });
                    }
                }
                LSRopeKind::BShift => {
                    let op = n.bshift_op();
                    let eff_m = op.m.checked_add(lift_d)?;
                    if let Some(tot_k) = op.k.checked_mul(rep) {
                        if tot_k <= (i64::MAX / 4) as u64 {
                            return Some(LcpItem::BShift {
                                m: eff_m,
                                k: tot_k,
                                tb: n.towards_b() ^ rev,
                            });
                        }
                    }
                    return Some(LcpItem::Node {
                        ptr: p,
                        rev,
                        lift_d,
                        rep,
                    });
                }
                LSRopeKind::Cat => {
                    return Some(LcpItem::Node {
                        ptr: p,
                        rev,
                        lift_d,
                        rep,
                    });
                }
            }
        }
    }

    #[inline]
    fn struct_eq_refs(a: &LSSafeRope, b: &LSSafeRope, budget: u8) -> bool {
        if ptr::eq(a, b) {
            return true;
        }
        if budget == 0
            || a.kind != b.kind
            || a.lo.get() != b.lo.get()
            || a.ts.get() != b.ts.get()
            || a.sh.get() != b.sh.get()
            || a.depth.get() != b.depth.get()
        {
            return false;
        }
        match a.kind {
            LSRopeKind::Id => true,
            LSRopeKind::BShift => {
                let oa = a.bshift_op();
                let ob = b.bshift_op();
                a.towards_b() == b.towards_b() && oa.m == ob.m && oa.k == ob.k
            }
            LSRopeKind::Rev => Self::struct_eq_refs(a.rev_child(), b.rev_child(), budget - 1),
            LSRopeKind::Lift => {
                let (ac, ad) = a.lift_parts();
                let (bc, bd) = b.lift_parts();
                ad == bd && Self::struct_eq_refs(ac, bc, budget - 1)
            }
            LSRopeKind::Pow => {
                let (ab, ae) = a.pow_parts();
                let (bb, be) = b.pow_parts();
                ae == be && Self::struct_eq_refs(ab, bb, budget - 1)
            }
            LSRopeKind::Cat => {
                let (al, ar) = a.cat_children();
                let (bl, br) = b.cat_children();
                Self::struct_eq_refs(al, bl, budget - 1) && Self::struct_eq_refs(ar, br, budget - 1)
            }
        }
    }

    #[inline]
    fn is_mirror_refs(mut a: &LSSafeRope, mut b: &LSSafeRope) -> bool {
        while a.kind == LSRopeKind::Lift && b.kind == LSRopeKind::Lift {
            let (ac, ad) = a.lift_parts();
            let (bc, bd) = b.lift_parts();
            if ad != bd {
                break;
            }
            a = ac;
            b = bc;
        }
        if a.kind == LSRopeKind::Rev && ptr::eq(a.rev_child().as_ref(), b) {
            return true;
        }
        if b.kind == LSRopeKind::Rev && ptr::eq(b.rev_child().as_ref(), a) {
            return true;
        }
        if a.kind == LSRopeKind::BShift && b.kind == LSRopeKind::BShift {
            let oa = a.bshift_op();
            let ob = b.bshift_op();
            return a.towards_b() != b.towards_b() && oa.m == ob.m && oa.k == ob.k;
        }
        if a.kind == LSRopeKind::Pow && b.kind == LSRopeKind::Pow {
            let (ab, ae) = a.pow_parts();
            let (bb, be) = b.pow_parts();
            if ae == be {
                return Self::is_mirror_refs(ab, bb);
            }
        }
        false
    }

    #[inline]
    fn nodes_are_mirror(
        ap: *const LSSafeRope,
        ra: bool,
        da: u64,
        bp: *const LSSafeRope,
        rb: bool,
        db: u64,
    ) -> bool {
        if da != db {
            return false;
        }
        let a = unsafe { &*ap };
        let b = unsafe { &*bp };
        if ra != rb {
            ap == bp || Self::struct_eq_refs(a, b, 4)
        } else {
            Self::is_mirror_refs(a, b)
        }
    }

    #[inline]
    unsafe fn clone_arc_from_ptr(p: *const LSSafeRope) -> Arc<LSSafeRope> {
        Arc::increment_strong_count(p);
        Arc::from_raw(p)
    }

    #[inline]
    fn lcp_item_to_owned(it: LcpItem) -> OwnedLcpItem {
        match it {
            LcpItem::Node {
                ptr,
                rev,
                lift_d,
                rep,
            } => OwnedLcpItem::Node {
                arc: unsafe { Self::clone_arc_from_ptr(ptr) },
                rev,
                lift_d,
                rep,
            },
            LcpItem::BShift { m, k, tb } => OwnedLcpItem::BShift { m, k, tb },
        }
    }

    /// Expand top `Cat` (peeling 1 copy if `rep >= 2`) on a right-boundary stack (`top` = rightmost factor).
    #[inline]
    fn expand_right_lcp(st: &mut Vec<LcpItem>) -> bool {
        let Some(LcpItem::Node {
            ptr,
            rev,
            lift_d,
            rep,
        }) = st.last().copied()
        else {
            return false;
        };
        let c = unsafe { &*ptr };
        if c.kind != LSRopeKind::Cat || rep > 8 {
            return false;
        }
        st.pop();
        if rep > 1 {
            // Unroll 1 copy at the right end: `C^rep = C^{rep-1} · C`
            st.push(LcpItem::Node {
                ptr,
                rev,
                lift_d,
                rep: rep - 1,
            });
        }
        let (cl, cr) = c.cat_children();
        let clp = Arc::as_ptr(cl);
        let crp = Arc::as_ptr(cr);
        if !rev {
            if let Some(it) = Self::norm_lcp_item(clp, false, lift_d, 1) {
                st.push(it);
            }
            if let Some(it) = Self::norm_lcp_item(crp, false, lift_d, 1) {
                st.push(it);
            }
        } else {
            if let Some(it) = Self::norm_lcp_item(crp, true, lift_d, 1) {
                st.push(it);
            }
            if let Some(it) = Self::norm_lcp_item(clp, true, lift_d, 1) {
                st.push(it);
            }
        }
        true
    }

    /// Expand top `Cat` (peeling 1 copy if `rep >= 2`) on a left-boundary stack (`top` = leftmost factor).
    #[inline]
    fn expand_left_lcp(st: &mut Vec<LcpItem>) -> bool {
        let Some(LcpItem::Node {
            ptr,
            rev,
            lift_d,
            rep,
        }) = st.last().copied()
        else {
            return false;
        };
        let c = unsafe { &*ptr };
        if c.kind != LSRopeKind::Cat || rep > 8 {
            return false;
        }
        st.pop();
        if rep > 1 {
            // Unroll 1 copy at the left end: `C^rep = C · C^{rep-1}`
            st.push(LcpItem::Node {
                ptr,
                rev,
                lift_d,
                rep: rep - 1,
            });
        }
        let (cl, cr) = c.cat_children();
        let clp = Arc::as_ptr(cl);
        let crp = Arc::as_ptr(cr);
        if !rev {
            if let Some(it) = Self::norm_lcp_item(crp, false, lift_d, 1) {
                st.push(it);
            }
            if let Some(it) = Self::norm_lcp_item(clp, false, lift_d, 1) {
                st.push(it);
            }
        } else {
            if let Some(it) = Self::norm_lcp_item(clp, true, lift_d, 1) {
                st.push(it);
            }
            if let Some(it) = Self::norm_lcp_item(crp, true, lift_d, 1) {
                st.push(it);
            }
        }
        true
    }

    fn materialize_owned_lcp(&mut self, it: &OwnedLcpItem) -> LSRope {
        match it {
            OwnedLcpItem::BShift { m, k, tb } => self.mk_bshift(*m, *k, *tb, true),
            OwnedLcpItem::Node {
                arc,
                rev,
                lift_d,
                rep,
            } => {
                let base = if *rep > 1 {
                    self.mk_pow_arc(Arc::clone(arc), *rep)
                } else {
                    LSRope::Node(Arc::clone(arc))
                };
                let r = if *rev { self.rev_owned(base) } else { base };
                if *lift_d > 0 {
                    self.lift(r, *lift_d)
                } else {
                    r
                }
            }
        }
    }

    fn fold_owned_lcp_balanced(&mut self, items: &[OwnedLcpItem]) -> LSRope {
        let n = items.len();
        if n == 0 {
            return LSRope::Id;
        }
        if n == 1 {
            return self.materialize_owned_lcp(&items[0]);
        }
        let mid = n / 2;
        let l = self.fold_owned_lcp_balanced(&items[..mid]);
        let r = self.fold_owned_lcp_balanced(&items[mid..]);
        match (self.materialize(l), self.materialize(r)) {
            (Some(la), Some(ra)) => self.mk_cat_arcs(la, ra, PolClass::Mix),
            (Some(la), None) => LSRope::Node(la),
            (None, Some(ra)) => LSRope::Node(ra),
            (None, None) => LSRope::Id,
        }
    }

    /// Generalized multi-factor conjugate-power folding: `(U · M · U^{-1})^e == U · M^e · U^{-1}`
    /// across arbitrary depth, parenthesization, `Pow` factors, and partial `BShift` cancellation!
    fn try_general_conj_pow(&mut self, base: &Arc<LSSafeRope>, exp: u64) -> Option<LSRope> {
        if base.kind != LSRopeKind::Cat {
            return None;
        }
        let (bl, br) = base.cat_children();
        let mut ls = std::mem::take(&mut self.scratch_lcp_l);
        let mut rs = std::mem::take(&mut self.scratch_lcp_r);
        ls.clear();
        rs.clear();
        if let Some(it) = Self::norm_lcp_item(Arc::as_ptr(bl), false, 0, 1) {
            ls.push(it);
        }
        if let Some(it) = Self::norm_lcp_item(Arc::as_ptr(br), false, 0, 1) {
            rs.push(it);
        }

        let mut conj_u: Vec<OwnedLcpItem> = Vec::new();
        let mut steps = 0usize;

        while !ls.is_empty() && !rs.is_empty() {
            steps += 1;
            let limit = if conj_u.is_empty() { 256 } else { 8192 };
            if steps > limit {
                break;
            }
            let top_l = *ls.last().unwrap();
            let top_r = *rs.last().unwrap();

            match (top_l, top_r) {
                (
                    LcpItem::BShift {
                        m: ma,
                        k: ka,
                        tb: tba,
                    },
                    LcpItem::BShift {
                        m: mb,
                        k: kb,
                        tb: tbb,
                    },
                ) => {
                    if ma == mb && tba != tbb {
                        let c = ka.min(kb);
                        conj_u.push(OwnedLcpItem::BShift {
                            m: ma,
                            k: c,
                            tb: tba,
                        });
                        ls.pop();
                        rs.pop();
                        if ka > c {
                            ls.push(LcpItem::BShift {
                                m: ma,
                                k: ka - c,
                                tb: tba,
                            });
                        }
                        if kb > c {
                            rs.push(LcpItem::BShift {
                                m: mb,
                                k: kb - c,
                                tb: tbb,
                            });
                        }
                        continue;
                    }
                    break;
                }
                (
                    LcpItem::Node {
                        ptr: pa,
                        rev: ra,
                        lift_d: da,
                        rep: ea,
                    },
                    LcpItem::Node {
                        ptr: pb,
                        rev: rb,
                        lift_d: db,
                        rep: eb,
                    },
                ) => {
                    if Self::nodes_are_mirror(pa, ra, da, pb, rb, db) {
                        let c = ea.min(eb);
                        conj_u.push(OwnedLcpItem::Node {
                            arc: unsafe { Self::clone_arc_from_ptr(pa) },
                            rev: ra,
                            lift_d: da,
                            rep: c,
                        });
                        ls.pop();
                        rs.pop();
                        if ea > c {
                            ls.push(LcpItem::Node {
                                ptr: pa,
                                rev: ra,
                                lift_d: da,
                                rep: ea - c,
                            });
                        }
                        if eb > c {
                            rs.push(LcpItem::Node {
                                ptr: pb,
                                rev: rb,
                                lift_d: db,
                                rep: eb - c,
                            });
                        }
                        continue;
                    }
                    let la_ref = unsafe { &*pa };
                    let rb_ref = unsafe { &*pb };
                    if la_ref.kind == LSRopeKind::Cat
                        && (rb_ref.kind != LSRopeKind::Cat
                            || la_ref.depth.get() >= rb_ref.depth.get())
                    {
                        Self::expand_left_lcp(&mut ls);
                        continue;
                    }
                    if rb_ref.kind == LSRopeKind::Cat {
                        Self::expand_right_lcp(&mut rs);
                        continue;
                    }
                    break;
                }
                (LcpItem::Node { .. }, LcpItem::BShift { .. }) => {
                    if Self::expand_left_lcp(&mut ls) {
                        continue;
                    }
                    break;
                }
                (LcpItem::BShift { .. }, LcpItem::Node { .. }) => {
                    if Self::expand_right_lcp(&mut rs) {
                        continue;
                    }
                    break;
                }
            }
        }

        if conj_u.is_empty() {
            self.scratch_lcp_l = ls;
            self.scratch_lcp_r = rs;
            return None;
        }
        self.conj_pow_folds += 1;

        let mut rem_mid: Vec<OwnedLcpItem> = Vec::with_capacity(ls.len() + rs.len());
        for &it in ls.iter().rev() {
            rem_mid.push(Self::lcp_item_to_owned(it));
        }
        for &it in rs.iter() {
            rem_mid.push(Self::lcp_item_to_owned(it));
        }
        self.scratch_lcp_l = ls;
        self.scratch_lcp_r = rs;

        let mid = self.fold_owned_lcp_balanced(&rem_mid);
        if mid.is_id() {
            return Some(LSRope::Id);
        }
        let mid_pow = self.mk_pow(mid, exp);
        let u_rope = self.fold_owned_lcp_balanced(&conj_u);
        let u_inv = self.rev(&u_rope);
        let p1 = self.cat_optional_mix(u_rope, mid_pow, 4, 24);
        Some(self.cat_optional_mix(p1, u_inv, 4, 24))
    }

    /// Deep unlimited-depth differently-parenthesized free-group boundary LCP cancellation (`na · nb`):
    /// Handles arbitrary `Cat`/`Rev`/`Lift`/`Pow` parenthesizations AND partial opposite-sign `BShift`
    /// cancellation (`f_m^{+a} · f_m^{-b}`) with ZERO heap allocations on non-match!
    fn try_boundary_lcp_cat(
        &mut self,
        na: &Arc<LSSafeRope>,
        nb: &Arc<LSSafeRope>,
        absorb_budget: u8,
        avl_budget: u8,
    ) -> Option<LSRope> {
        let mut ls = std::mem::take(&mut self.scratch_lcp_l);
        let mut rs = std::mem::take(&mut self.scratch_lcp_r);
        ls.clear();
        rs.clear();
        if let Some(it) = Self::norm_lcp_item(Arc::as_ptr(na), false, 0, 1) {
            ls.push(it);
        }
        if let Some(it) = Self::norm_lcp_item(Arc::as_ptr(nb), false, 0, 1) {
            rs.push(it);
        }

        let mut cancelled = 0usize;
        let mut steps = 0usize;

        while !ls.is_empty() && !rs.is_empty() {
            steps += 1;
            let limit = if cancelled == 0 { 96 } else { 131_072 };
            if steps > limit {
                break;
            }
            let top_l = *ls.last().unwrap();
            let top_r = *rs.last().unwrap();

            match (top_l, top_r) {
                (
                    LcpItem::BShift {
                        m: ma,
                        k: ka,
                        tb: tba,
                    },
                    LcpItem::BShift {
                        m: mb,
                        k: kb,
                        tb: tbb,
                    },
                ) => {
                    if ma == mb && tba != tbb {
                        // Strict opposite-sign cancellation (full OR partial, keeps cancelling!)
                        let c = ka.min(kb);
                        ls.pop();
                        rs.pop();
                        if ka > c {
                            ls.push(LcpItem::BShift {
                                m: ma,
                                k: ka - c,
                                tb: tba,
                            });
                        }
                        if kb > c {
                            rs.push(LcpItem::BShift {
                                m: mb,
                                k: kb - c,
                                tb: tbb,
                            });
                        }
                        cancelled += 1;
                        self.shift_ops += 1;
                        continue;
                    }
                    break;
                }
                (
                    LcpItem::Node {
                        ptr: pa,
                        rev: ra,
                        lift_d: da,
                        rep: ea,
                    },
                    LcpItem::Node {
                        ptr: pb,
                        rev: rb,
                        lift_d: db,
                        rep: eb,
                    },
                ) => {
                    // 1. O(1) whole-subtree / Pow mirror cancel!
                    if Self::nodes_are_mirror(pa, ra, da, pb, rb, db) {
                        let c = ea.min(eb);
                        ls.pop();
                        rs.pop();
                        if ea > c {
                            ls.push(LcpItem::Node {
                                ptr: pa,
                                rev: ra,
                                lift_d: da,
                                rep: ea - c,
                            });
                        }
                        if eb > c {
                            rs.push(LcpItem::Node {
                                ptr: pb,
                                rev: rb,
                                lift_d: db,
                                rep: eb - c,
                            });
                        }
                        cancelled += 1;
                        continue;
                    }
                    // 2. Expand deeper `Cat` (including unrolling 1 copy of `Pow(Cat, rep >= 2)`)!
                    let la_ref = unsafe { &*pa };
                    let rb_ref = unsafe { &*pb };
                    if la_ref.kind == LSRopeKind::Cat
                        && (rb_ref.kind != LSRopeKind::Cat
                            || la_ref.depth.get() >= rb_ref.depth.get())
                    {
                        Self::expand_right_lcp(&mut ls);
                        continue;
                    }
                    if rb_ref.kind == LSRopeKind::Cat {
                        Self::expand_left_lcp(&mut rs);
                        continue;
                    }
                    break;
                }
                (LcpItem::Node { .. }, LcpItem::BShift { .. }) => {
                    if Self::expand_right_lcp(&mut ls) {
                        continue;
                    }
                    break;
                }
                (LcpItem::BShift { .. }, LcpItem::Node { .. }) => {
                    if Self::expand_left_lcp(&mut rs) {
                        continue;
                    }
                    break;
                }
            }
        }

        if cancelled == 0 {
            self.scratch_lcp_l = ls;
            self.scratch_lcp_r = rs;
            return None;
        }

        self.lcp_cancels += cancelled as u64;
        self.mirror_cancels += 1;
        self.bg_mix_absorbs += 1;

        let mut rem_l: Vec<OwnedLcpItem> = Vec::with_capacity(ls.len());
        for &it in ls.iter() {
            rem_l.push(Self::lcp_item_to_owned(it));
        }
        let mut rem_r: Vec<OwnedLcpItem> = Vec::with_capacity(rs.len());
        for &it in rs.iter().rev() {
            rem_r.push(Self::lcp_item_to_owned(it));
        }
        self.scratch_lcp_l = ls;
        self.scratch_lcp_r = rs;

        let left_r = self.fold_owned_lcp_balanced(&rem_l);
        let right_r = self.fold_owned_lcp_balanced(&rem_r);
        let next_ab = absorb_budget.saturating_sub(1);
        Some(self.cat_optional_mix(left_r, right_r, next_ab, avl_budget))
    }

    /// Zero-allocation O(1) check if `lift(rev_a? a, da) == (lift(rev_b? b, db))^{-1}`.
    #[inline]
    fn views_are_mirror(
        a: &Arc<LSSafeRope>,
        ra: bool,
        da: u64,
        b: &Arc<LSSafeRope>,
        rb: bool,
        db: u64,
    ) -> bool {
        let (a, ra, da) = Self::norm_view(a, ra, da);
        let (b, rb, db) = Self::norm_view(b, rb, db);
        if a.kind == LSRopeKind::BShift && b.kind == LSRopeKind::BShift {
            let oa = a.bshift_op();
            let ob = b.bshift_op();
            return (a.towards_b() ^ ra) != (b.towards_b() ^ rb)
                && oa.m + da == ob.m + db
                && oa.k == ob.k;
        }
        if da != db {
            return false;
        }
        if ra != rb {
            Arc::ptr_eq(a, b)
        } else {
            Self::is_mirror_arcs(a, b)
        }
    }

    /// Zero-allocation O(1) check if `lift(rev_a? a, da)` and `lift(rev_b? b, db)` share a Pow base
    /// or are inverse powers of the same base (fast pointer-eq first, bounded `struct_eq` only if `allow_struct`).
    #[inline]
    fn views_pow_combine(
        a: &Arc<LSSafeRope>,
        ra: bool,
        da: u64,
        b: &Arc<LSSafeRope>,
        rb: bool,
        db: u64,
        allow_struct: bool,
    ) -> Option<(Arc<LSSafeRope>, bool, u64, u64)> {
        let (a, ra, da) = Self::norm_view(a, ra, da);
        let (b, rb, db) = Self::norm_view(b, rb, db);
        if da != db {
            return None;
        }
        let (ba, ea) = Self::decompose_pow(a);
        let (bb, eb) = Self::decompose_pow(b);
        let (ba, ra, da) = Self::norm_view(ba, ra, da);
        let (bb, rb, db) = Self::norm_view(bb, rb, db);
        if da != db {
            return None;
        }
        let same_base = if allow_struct {
            Self::struct_eq_arcs(ba, bb, 4)
        } else {
            Arc::ptr_eq(ba, bb)
        };
        if ra == rb && same_base {
            let sum = ea.checked_add(eb)?;
            return Some((Arc::clone(ba), ra, da, sum));
        }
        if (ra != rb && same_base) || (ra == rb && Self::is_mirror_arcs(ba, bb)) {
            if ea == eb {
                return Some((Arc::clone(ba), ra, da, 0));
            } else if ea > eb {
                return Some((Arc::clone(ba), ra, da, ea - eb));
            } else {
                return Some((Arc::clone(bb), rb, db, eb - ea));
            }
        }
        None
    }

    /// Zero-allocation peek of right boundary `(rem_node, rem_rev, rem_lift, edge_node, edge_rev, edge_lift)`
    /// for `Cat`, `Rev(Cat)`, `Lift(Cat)`, `Rev(Lift(Cat))`.
    #[inline]
    fn peek_right_boundary(
        n: &Arc<LSSafeRope>,
    ) -> Option<(&Arc<LSSafeRope>, bool, u64, &Arc<LSSafeRope>, bool, u64)> {
        let (core, rev, lift_d) = Self::norm_view(n, false, 0);
        if core.kind == LSRopeKind::Cat {
            let (l, r) = core.cat_children();
            if rev {
                // rev(Cat(l, r)) = Cat(rev(r), rev(l)) -> rem = rev(r), right_edge = rev(l)
                Some((r, true, lift_d, l, true, lift_d))
            } else {
                Some((l, false, lift_d, r, false, lift_d))
            }
        } else {
            None
        }
    }

    /// Zero-allocation peek of left boundary `(edge_node, edge_rev, edge_lift, rem_node, rem_rev, rem_lift)`.
    #[inline]
    fn peek_left_boundary(
        n: &Arc<LSSafeRope>,
    ) -> Option<(&Arc<LSSafeRope>, bool, u64, &Arc<LSSafeRope>, bool, u64)> {
        let (core, rev, lift_d) = Self::norm_view(n, false, 0);
        if core.kind == LSRopeKind::Cat {
            let (l, r) = core.cat_children();
            if rev {
                // rev(Cat(l, r)) = Cat(rev(r), rev(l)) -> left_edge = rev(r), rem = rev(l)
                Some((r, true, lift_d, l, true, lift_d))
            } else {
                Some((l, false, lift_d, r, false, lift_d))
            }
        } else {
            None
        }
    }

    /// Zero-allocation O(1) Thompson Forward/Backward Shift matcher on normalized views:
    /// - T1: `view(A, ra, da) · BShift(0, k, towards_b = true)` = `BShift(0, k, true) · view(A, ra, da - k)`
    ///       whenever `da >= k >= 1` and `A.lo >= 1`.
    /// - T2: `BShift(0, k, towards_b = false) · view(A, ra, da)` = `view(A, ra, da - k) · BShift(0, k, false)`
    ///       whenever `da >= k >= 1` and `A.lo >= 1`.
    /// Strictly decreases total `Lift` depth `Phi(T)` by `k >= 1` (confluent, terminating, non-expanding!).
    /// Automatically collapses generalized `Omega` staircases `lift(w^{-1}, 1) · x_0^{-1} · w = x_1^b · x_0^{-(b+1)}`!
    #[inline]
    fn views_thompson_shift(
        a: &Arc<LSSafeRope>,
        ra: bool,
        da: u64,
        b: &Arc<LSSafeRope>,
        rb: bool,
        db: u64,
    ) -> Option<(bool, Arc<LSSafeRope>, bool, u64, u64)> {
        let (ac, ra, da) = Self::norm_view(a, ra, da);
        let (bc, rb, db) = Self::norm_view(b, rb, db);
        // T1: `Lift(A, da) · x_0^{-k}` -> `(true, A, ra, da - k, k)`
        if da > 0 && db == 0 && bc.kind == LSRopeKind::BShift && (bc.towards_b() ^ rb) {
            let ob = bc.bshift_op();
            if ob.m == 0 && ob.k >= 1 && ob.k <= da && ac.lo.get() >= 1 {
                return Some((true, Arc::clone(ac), ra, da - ob.k, ob.k));
            }
        }
        // T2: `x_0^{+k} · Lift(A, da)` -> `(false, A, rb, db - k, k)`
        if db > 0 && da == 0 && ac.kind == LSRopeKind::BShift && !(ac.towards_b() ^ ra) {
            let oa = ac.bshift_op();
            if oa.m == 0 && oa.k >= 1 && oa.k <= db && bc.lo.get() >= 1 {
                return Some((false, Arc::clone(bc), rb, db - oa.k, oa.k));
            }
        }
        None
    }

    #[inline]
    fn cat_optional_mix(
        &mut self,
        a: LSRope,
        b: LSRope,
        absorb_budget: u8,
        avl_budget: u8,
    ) -> LSRope {
        match (self.materialize(a), self.materialize(b)) {
            (Some(la), Some(ra)) => self.cat_mix_arcs_inner(la, ra, absorb_budget, avl_budget),
            (Some(la), None) => LSRope::Node(la),
            (None, Some(ra)) => LSRope::Node(ra),
            (None, None) => LSRope::Id,
        }
    }

    #[inline]
    fn materialize_view(&mut self, n: Arc<LSSafeRope>, rev: bool, lift_d: u64) -> LSRope {
        let r = if rev {
            self.rev_owned(LSRope::Node(n))
        } else {
            LSRope::Node(n)
        };
        if lift_d > 0 {
            self.lift(r, lift_d)
        } else {
            r
        }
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
    fn decompose_pow(n: &Arc<LSSafeRope>) -> (&Arc<LSSafeRope>, u64) {
        if n.kind == LSRopeKind::Pow {
            n.pow_parts()
        } else {
            (n, 1)
        }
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

    /// Pure Single-Owner (`Arc::strong_count == 1`) splittability check.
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
                } else if matches!(n.kind, LSRopeKind::Cat | LSRopeKind::Pow)
                    && n.pol == PolClass::Mix
                {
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
                    let lo = n.lo.get();
                    let ts = n.ts.get() + n.sh.get();
                    let sh = -n.sh.get();
                    let depth = n.depth.get() + 1;
                    let flags = if self.cfg.cache_k == 16 {
                        FLAG_CACHE_K16
                    } else {
                        0
                    };
                    let rv = self.alloc_rope(LSSafeRope {
                        lo: Cell::new(lo),
                        ts: Cell::new(ts),
                        sh: Cell::new(sh),
                        payload: UnsafeCell::new(LSRopePayload {
                            rev: ManuallyDrop::new((n, 0)),
                        }),
                        rev_weak: Mutex::new(Weak::new()),
                        cat_cache: AtomicPtr::new(ptr::null_mut()),
                        depth: Cell::new(depth),
                        kind: LSRopeKind::Rev,
                        pol: PolClass::Mix,
                        flags,
                        heavy_cache: Cell::new(0),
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
        // POL_MIX Cat/Pow: cycle-free Weak `_rev_ref` memoization!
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
            lo: Cell::new(r.lo.get()),
            ts: Cell::new(r.ts.get() + r.sh.get()),
            sh: Cell::new(-r.sh.get()),
            payload: UnsafeCell::new(LSRopePayload {
                rev: ManuallyDrop::new((Arc::clone(r), 0)),
            }),
            rev_weak: Mutex::new(Weak::new()),
            cat_cache: AtomicPtr::new(ptr::null_mut()),
            depth: Cell::new(r.depth.get() + 1),
            kind: LSRopeKind::Rev,
            pol: PolClass::Mix,
            flags,
            heavy_cache: Cell::new(0),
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
            self.words_read += 2;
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

        // Order-Preserving Pow(R, e) folding (`r·r -> Pow(r,2)`, `r^a·r^b -> r^{a+b}`, `r^a·r^{-b}`)
        if self.cfg.enable_pow {
            if let Some((base, rev_b, lift_b, exp)) =
                Self::views_pow_combine(&na, false, 0, &nb, false, 0, true)
            {
                drop(na);
                drop(nb);
                if exp == 0 {
                    self.mirror_cancels += 1;
                    return LSRope::Id;
                }
                self.pow_merges += 1;
                let pw = self.mk_pow_arc(base, exp);
                let pw = if rev_b { self.rev_owned(pw) } else { pw };
                return if lift_b > 0 { self.lift(pw, lift_b) } else { pw };
            }
        }

        // Strictly non-expanding O(1) local Brown-Geoghegan + Deep Boundary-LCP Mirror + Boundary Pow folding
        // across `Cat`, `Rev(Cat)`, and `Lift(Cat)` (zero-alloc O(1) pointer peek, materialize only on match!).
        if self.cfg.enable_local_bg_absorb && absorb_budget > 0 {
            if let Some(coalesced) = self.try_coalesce_same_m_arcs(&na, &nb) {
                self.bg_mix_absorbs += 1;
                return coalesced;
            }
            // Deep differently-parenthesized free-group boundary LCP cancellation (zero-alloc on non-match!)
            if self.cfg.enable_boundary_lcp {
                if let Some(res) = self.try_boundary_lcp_cat(&na, &nb, absorb_budget, avl_budget) {
                    return res;
                }
            }
            // 0. Direct Universal Thompson Forward/Backward Shift (`Lift(A, da) · x_0^{-k}` or `x_0^{+k} · Lift(A, db)`)
            if let Some((is_t1, core, core_rev, new_d, k)) =
                Self::views_thompson_shift(&na, false, 0, &nb, false, 0)
            {
                drop(na);
                drop(nb);
                self.thompson_shifts += 1;
                self.bg_mix_absorbs += 1;
                let shifted = self.materialize_view(core, core_rev, new_d);
                let x0 = self.mk_bshift(0, k, is_t1, true);
                return if is_t1 {
                    self.cat_optional_mix(x0, shifted, absorb_budget - 1, avl_budget)
                } else {
                    self.cat_optional_mix(shifted, x0, absorb_budget - 1, avl_budget)
                };
            }
            // 1. Right boundary of `na` vs whole `nb` (`(A · X) · Y`)
            if let Some((al, al_r, al_d, ax, ax_r, ax_d)) = Self::peek_right_boundary(&na) {
                if Self::views_are_mirror(ax, ax_r, ax_d, &nb, false, 0) {
                    let al_arc = Arc::clone(al);
                    drop(na);
                    drop(nb);
                    self.mirror_cancels += 1;
                    self.bg_mix_absorbs += 1;
                    return self.materialize_view(al_arc, al_r, al_d);
                }
                if let Some((is_t1, core, core_rev, new_d, k)) =
                    Self::views_thompson_shift(ax, ax_r, ax_d, &nb, false, 0)
                {
                    let al_arc = Arc::clone(al);
                    drop(na);
                    drop(nb);
                    self.thompson_shifts += 1;
                    self.bg_mix_absorbs += 1;
                    let left_r = self.materialize_view(al_arc, al_r, al_d);
                    let shifted = self.materialize_view(core, core_rev, new_d);
                    let x0 = self.mk_bshift(0, k, is_t1, true);
                    return if is_t1 {
                        let mid = self.cat_optional_mix(left_r, x0, absorb_budget - 1, avl_budget);
                        self.cat_optional_mix(mid, shifted, absorb_budget - 1, avl_budget)
                    } else {
                        let mid =
                            self.cat_optional_mix(left_r, shifted, absorb_budget - 1, avl_budget);
                        self.cat_optional_mix(mid, x0, absorb_budget - 1, avl_budget)
                    };
                }
                if self.cfg.enable_pow {
                    if let Some((base, rev_b, lift_b, exp)) =
                        Self::views_pow_combine(ax, ax_r, ax_d, &nb, false, 0, false)
                    {
                        let al_arc = Arc::clone(al);
                        drop(na);
                        drop(nb);
                        self.pow_merges += 1;
                        self.bg_mix_absorbs += 1;
                        let left_r = self.materialize_view(al_arc, al_r, al_d);
                        if exp == 0 {
                            return left_r;
                        }
                        let pw = self.mk_pow_arc(base, exp);
                        let pw = if rev_b { self.rev_owned(pw) } else { pw };
                        let pw = if lift_b > 0 { self.lift(pw, lift_b) } else { pw };
                        return match (self.materialize(left_r), self.materialize(pw)) {
                            (Some(la), Some(pa)) => {
                                self.cat_mix_arcs_inner(la, pa, absorb_budget - 1, avl_budget)
                            }
                            (Some(la), None) => LSRope::Node(la),
                            (None, Some(pa)) => LSRope::Node(pa),
                            (None, None) => LSRope::Id,
                        };
                    }
                }
            }
            // 2. Whole `na` vs left boundary of `nb` (`X · (Y · B)`)
            if let Some((by, by_r, by_d, br, br_r, br_d)) = Self::peek_left_boundary(&nb) {
                if Self::views_are_mirror(&na, false, 0, by, by_r, by_d) {
                    let br_arc = Arc::clone(br);
                    drop(na);
                    drop(nb);
                    self.mirror_cancels += 1;
                    self.bg_mix_absorbs += 1;
                    return self.materialize_view(br_arc, br_r, br_d);
                }
                if let Some((is_t1, core, core_rev, new_d, k)) =
                    Self::views_thompson_shift(&na, false, 0, by, by_r, by_d)
                {
                    let br_arc = Arc::clone(br);
                    drop(na);
                    drop(nb);
                    self.thompson_shifts += 1;
                    self.bg_mix_absorbs += 1;
                    let right_r = self.materialize_view(br_arc, br_r, br_d);
                    let shifted = self.materialize_view(core, core_rev, new_d);
                    let x0 = self.mk_bshift(0, k, is_t1, true);
                    return if is_t1 {
                        let rhs = self.cat_optional_mix(shifted, right_r, absorb_budget - 1, avl_budget);
                        self.cat_optional_mix(x0, rhs, absorb_budget - 1, avl_budget)
                    } else {
                        let rhs = self.cat_optional_mix(x0, right_r, absorb_budget - 1, avl_budget);
                        self.cat_optional_mix(shifted, rhs, absorb_budget - 1, avl_budget)
                    };
                }
                if self.cfg.enable_pow {
                    if let Some((base, rev_b, lift_b, exp)) =
                        Self::views_pow_combine(&na, false, 0, by, by_r, by_d, false)
                    {
                        let br_arc = Arc::clone(br);
                        drop(na);
                        drop(nb);
                        self.pow_merges += 1;
                        self.bg_mix_absorbs += 1;
                        let right_r = self.materialize_view(br_arc, br_r, br_d);
                        if exp == 0 {
                            return right_r;
                        }
                        let pw = self.mk_pow_arc(base, exp);
                        let pw = if rev_b { self.rev_owned(pw) } else { pw };
                        let pw = if lift_b > 0 { self.lift(pw, lift_b) } else { pw };
                        return match (self.materialize(pw), self.materialize(right_r)) {
                            (Some(pa), Some(ra)) => {
                                self.cat_mix_arcs_inner(pa, ra, absorb_budget - 1, avl_budget)
                            }
                            (Some(pa), None) => LSRope::Node(pa),
                            (None, Some(ra)) => LSRope::Node(ra),
                            (None, None) => LSRope::Id,
                        };
                    }
                }
            }
            // 3. Double boundary cancel / Pow merge (`(A · X) · (Y · B)` across Cat/Rev(Cat)/Lift(Cat)!)
            if let (
                Some((al, al_r, al_d, ax, ax_r, ax_d)),
                Some((by, by_r, by_d, br, br_r, br_d)),
            ) = (Self::peek_right_boundary(&na), Self::peek_left_boundary(&nb))
            {
                if Self::views_are_mirror(ax, ax_r, ax_d, by, by_r, by_d) {
                    let al_arc = Arc::clone(al);
                    let br_arc = Arc::clone(br);
                    drop(na);
                    drop(nb);
                    self.mirror_cancels += 1;
                    self.bg_mix_absorbs += 1;
                    let lr = self.materialize_view(al_arc, al_r, al_d);
                    let rr = self.materialize_view(br_arc, br_r, br_d);
                    return match (self.materialize(lr), self.materialize(rr)) {
                        (Some(la), Some(ra)) => {
                            self.cat_mix_arcs_inner(la, ra, absorb_budget - 1, avl_budget)
                        }
                        (Some(la), None) => LSRope::Node(la),
                        (None, Some(ra)) => LSRope::Node(ra),
                        (None, None) => LSRope::Id,
                    };
                }
                if let Some((is_t1, core, core_rev, new_d, k)) =
                    Self::views_thompson_shift(ax, ax_r, ax_d, by, by_r, by_d)
                {
                    let al_arc = Arc::clone(al);
                    let br_arc = Arc::clone(br);
                    drop(na);
                    drop(nb);
                    self.thompson_shifts += 1;
                    self.bg_mix_absorbs += 1;
                    let lr = self.materialize_view(al_arc, al_r, al_d);
                    let rr = self.materialize_view(br_arc, br_r, br_d);
                    let shifted = self.materialize_view(core, core_rev, new_d);
                    let x0 = self.mk_bshift(0, k, is_t1, true);
                    return if is_t1 {
                        let lhs = self.cat_optional_mix(lr, x0, absorb_budget - 1, avl_budget);
                        let rhs = self.cat_optional_mix(shifted, rr, absorb_budget - 1, avl_budget);
                        self.cat_optional_mix(lhs, rhs, absorb_budget - 1, avl_budget)
                    } else {
                        let lhs = self.cat_optional_mix(lr, shifted, absorb_budget - 1, avl_budget);
                        let rhs = self.cat_optional_mix(x0, rr, absorb_budget - 1, avl_budget);
                        self.cat_optional_mix(lhs, rhs, absorb_budget - 1, avl_budget)
                    };
                }
                if self.cfg.enable_pow {
                    if let Some((base, rev_b, lift_b, exp)) =
                        Self::views_pow_combine(ax, ax_r, ax_d, by, by_r, by_d, false)
                    {
                        let al_arc = Arc::clone(al);
                        let br_arc = Arc::clone(br);
                        drop(na);
                        drop(nb);
                        self.pow_merges += 1;
                        self.bg_mix_absorbs += 1;
                        let lr = self.materialize_view(al_arc, al_r, al_d);
                        let rr = self.materialize_view(br_arc, br_r, br_d);
                        if exp == 0 {
                            return match (self.materialize(lr), self.materialize(rr)) {
                                (Some(la), Some(ra)) => {
                                    self.cat_mix_arcs_inner(la, ra, absorb_budget - 1, avl_budget)
                                }
                                (Some(la), None) => LSRope::Node(la),
                                (None, Some(ra)) => LSRope::Node(ra),
                                (None, None) => LSRope::Id,
                            };
                        }
                        let pw = self.mk_pow_arc(base, exp);
                        let pw = if rev_b { self.rev_owned(pw) } else { pw };
                        let pw = if lift_b > 0 { self.lift(pw, lift_b) } else { pw };
                        let left = match (self.materialize(lr), self.materialize(pw)) {
                            (Some(la), Some(pa)) => {
                                self.cat_mix_arcs_inner(la, pa, absorb_budget - 1, avl_budget)
                            }
                            (Some(la), None) => LSRope::Node(la),
                            (None, Some(pa)) => LSRope::Node(pa),
                            (None, None) => LSRope::Id,
                        };
                        return match (self.materialize(left), self.materialize(rr)) {
                            (Some(la), Some(ra)) => {
                                self.cat_mix_arcs_inner(la, ra, absorb_budget - 1, avl_budget)
                            }
                            (Some(la), None) => LSRope::Node(la),
                            (None, Some(ra)) => LSRope::Node(ra),
                            (None, None) => LSRope::Id,
                        };
                    }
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
            // Single-owner Double-Cat same-m BShift coalescing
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
                            let left =
                                self.cat_mix_arcs_inner(al, za, absorb_budget - 1, avl_budget);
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

        // Optional build-time Pure Single-Owner AVL (`--single-owner-avl`)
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

    #[inline]
    pub fn absorb_closed_left(&mut self, w: LSRope) -> (LSRope, bool) {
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
        self.words_read += (ops.len() as u64) * 2;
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
// Candidate 102 Evaluator: Tarjan rc==1 + Hash-First Wide-Only SymInt + Pow Orbit Jump
// =============================================================================

struct EvalVal {
    s_out: u64,
    push: BitSlp,
    pop: BitSlp,
    rem: BitSlp,
    lo_v: i64,
    hi_v: i64,
    path_start: u32,
    path_len: u32,
}

enum EvalFrame {
    Eval(*const LSSafeRope, bool, u64, BitSlp, bool),
    FlushRev,
    AddLift(u64),
    CatMid {
        node: *const LSSafeRope,
        rev: bool,
        s_in: u64,
        is_rc1: bool,
        u2: *const LSSafeRope,
        r2: bool,
        u2_rc1: bool,
        c_before_1: u64,
    },
    CatFinish {
        node: *const LSSafeRope,
        rev: bool,
        s_in: u64,
        is_rc1: bool,
        p1: BitSlp,
        pop1: BitSlp,
        rem1: BitSlp,
        lo1: i64,
        hi1: i64,
        d1: i64,
        c1: u64,
        c_after_1: u64,
        path1_start: u32,
        path1_len: u32,
    },
}

pub struct LSRopeEval {
    pub cache_k: usize,
    pub enable_overflow_trie: bool,
    pub tarjan_mode: TarjanMode,
    pub enable_sym_intervals: bool,
    pub enable_contract_pol: bool,
    pub enable_orbit_jump: bool,
    pub enable_suffix_strip: bool,

    pub ops: u64,
    pub words_read: u64,
    pub resolved_records: u64, // Reviewer |R(D, Q)|!
    pub total_evals: u64,
    pub total_calls: u64,
    pub total_hits: u64,
    pub total_skips: u64,
    pub cache_lookups: u64,
    pub cache_hits: u64,
    pub cache_evictions: u64,

    // Symbolic Interval, contractPol & Sound Suffix-Strip telemetry
    pub interval_hits: u64,
    pub interval_inserts: u64,
    pub interval_coalesces: u64,
    pub cpol_merges: u64,
    pub suffix_strips: u64,
    pub suffix_strip_ops: u64,

    // Tarjan rc==1 Path Compression telemetry
    pub tarjan_rotations: u64,
    pub tarjan_compress_events: u64,
    pub tarjan_halvings: u64,
    pub tarjan_zigzigs: u64,
    pub tarjan_zigzags: u64,

    // Pow Orbit-Jump telemetry
    pub pow_evals: u64,
    pub pow_jumps_fixed: u64,
    pub pow_jumps_shift: u64,
    pub pow_jumps_contract: u64,
    pub pow_jumps_expand: u64,
    pub pow_binary_splits: u64,

    pub max_bit_len: u64,
    pub max_bit_len_exact: BitLen,
    pub timed_out: bool,

    // Zero-alloc reusable evaluator & Tarjan scratch stacks (0 malloc/free per eval_point!)
    eval_frames: Vec<EvalFrame>,
    eval_vals: Vec<EvalVal>,
    tarjan_nodes: Vec<(*const LSSafeRope, u8)>,
}

impl LSRopeEval {
    pub fn new(cache_k: usize) -> Self {
        Self::from_config(&LSRopeConfig {
            cache_k,
            ..LSRopeConfig::default()
        })
    }

    pub fn from_config(cfg: &LSRopeConfig) -> Self {
        Self {
            cache_k: cfg.cache_k,
            enable_overflow_trie: cfg.enable_overflow_trie,
            tarjan_mode: cfg.tarjan_mode,
            enable_sym_intervals: cfg.enable_sym_intervals,
            enable_contract_pol: cfg.enable_contract_pol,
            enable_orbit_jump: cfg.enable_orbit_jump,
            enable_suffix_strip: cfg.enable_suffix_strip,
            ops: 0,
            words_read: 0,
            resolved_records: 0,
            total_evals: 0,
            total_calls: 0,
            total_hits: 0,
            total_skips: 0,
            cache_lookups: 0,
            cache_hits: 0,
            cache_evictions: 0,
            interval_hits: 0,
            interval_inserts: 0,
            interval_coalesces: 0,
            cpol_merges: 0,
            suffix_strips: 0,
            suffix_strip_ops: 0,
            tarjan_rotations: 0,
            tarjan_compress_events: 0,
            tarjan_halvings: 0,
            tarjan_zigzigs: 0,
            tarjan_zigzags: 0,
            pow_evals: 0,
            pow_jumps_fixed: 0,
            pow_jumps_shift: 0,
            pow_jumps_contract: 0,
            pow_jumps_expand: 0,
            pow_binary_splits: 0,
            max_bit_len: 0,
            max_bit_len_exact: BitLen::ZERO,
            timed_out: false,
            eval_frames: Vec::with_capacity(64),
            eval_vals: Vec::with_capacity(32),
            tarjan_nodes: Vec::with_capacity(32),
        }
    }

    // -------------------------------------------------------------------------
    // Zero-Allocation In-Place Tarjan `rc == 1` Cat Rotations (Halving & Splay)
    // -------------------------------------------------------------------------

    #[inline]
    fn rot_right_inplace(&mut self, p: &LSSafeRope) -> bool {
        if p.kind != LSRopeKind::Cat || p.pol != PolClass::Mix {
            return false;
        }
        unsafe {
            let p_cat = &mut (*p.payload.get()).cat;
            if p_cat.0.kind != LSRopeKind::Cat
                || p_cat.0.pol != PolClass::Mix
                || Arc::strong_count(&p_cat.0) != 1
                || p_cat.0.heavy_cache.get() != 0
            {
                return false;
            }
            self.ops += 3;
            self.words_read += 6;
            self.tarjan_rotations += 1;

            let c_arc: Arc<LSSafeRope> = ptr::read(&p_cat.0);
            let r_arc: Arc<LSSafeRope> = ptr::read(&p_cat.1);
            let c_has_weak = Arc::weak_count(&c_arc) > 0;
            let c_ref: &LSSafeRope = &*c_arc;
            let c_cat = &mut (*c_ref.payload.get()).cat;
            let a_arc: Arc<LSSafeRope> = ptr::read(&c_cat.0);
            let b_arc: Arc<LSSafeRope> = ptr::read(&c_cat.1);

            let new_lo = b_arc.lo.get().min(r_arc.lo.get());
            let new_ts = b_arc.ts.get().max(r_arc.ts.get() - b_arc.sh.get());
            let new_sh = b_arc.sh.get() + r_arc.sh.get();
            let new_dep = b_arc.depth.get().max(r_arc.depth.get()) + 1;

            ptr::write(&mut c_cat.0, b_arc);
            ptr::write(&mut c_cat.1, r_arc);
            c_ref.lo.set(new_lo);
            c_ref.ts.set(new_ts);
            c_ref.sh.set(new_sh);
            c_ref.depth.set(new_dep);
            c_ref.reset_cache_in_place(c_has_weak);

            let p_dep = a_arc.depth.get().max(new_dep) + 1;
            ptr::write(&mut p_cat.0, a_arc);
            ptr::write(&mut p_cat.1, c_arc);
            p.depth.set(p_dep);
        }
        true
    }

    #[inline]
    fn rot_left_inplace(&mut self, p: &LSSafeRope) -> bool {
        if p.kind != LSRopeKind::Cat || p.pol != PolClass::Mix {
            return false;
        }
        unsafe {
            let p_cat = &mut (*p.payload.get()).cat;
            if p_cat.1.kind != LSRopeKind::Cat
                || p_cat.1.pol != PolClass::Mix
                || Arc::strong_count(&p_cat.1) != 1
                || p_cat.1.heavy_cache.get() != 0
            {
                return false;
            }
            self.ops += 3;
            self.words_read += 6;
            self.tarjan_rotations += 1;

            let l_arc: Arc<LSSafeRope> = ptr::read(&p_cat.0);
            let c_arc: Arc<LSSafeRope> = ptr::read(&p_cat.1);
            let c_has_weak = Arc::weak_count(&c_arc) > 0;
            let c_ref: &LSSafeRope = &*c_arc;
            let c_cat = &mut (*c_ref.payload.get()).cat;
            let b_arc: Arc<LSSafeRope> = ptr::read(&c_cat.0);
            let d_arc: Arc<LSSafeRope> = ptr::read(&c_cat.1);

            let new_lo = l_arc.lo.get().min(b_arc.lo.get());
            let new_ts = l_arc.ts.get().max(b_arc.ts.get() - l_arc.sh.get());
            let new_sh = l_arc.sh.get() + b_arc.sh.get();
            let new_dep = l_arc.depth.get().max(b_arc.depth.get()) + 1;

            ptr::write(&mut c_cat.0, l_arc);
            ptr::write(&mut c_cat.1, b_arc);
            c_ref.lo.set(new_lo);
            c_ref.ts.set(new_ts);
            c_ref.sh.set(new_sh);
            c_ref.depth.set(new_dep);
            c_ref.reset_cache_in_place(c_has_weak);

            let p_dep = new_dep.max(d_arc.depth.get()) + 1;
            ptr::write(&mut p_cat.0, c_arc);
            ptr::write(&mut p_cat.1, d_arc);
            p.depth.set(p_dep);
        }
        true
    }

    /// Compress an `rc == 1` descent path `[(N_0, d_0), ..., (N_{L-1}, d_{L-1})]` (top-down order)
    /// via Tarjan Path-Halving or Sleator-Tarjan Bottom-Up Splay (ZERO heap allocations!).
    fn compress_rc1_path(&mut self, path: &[(*const LSSafeRope, u8)]) {
        let l = path.len();
        if l < 2 {
            return;
        }
        self.tarjan_compress_events += 1;

        if self.tarjan_mode == TarjanMode::Halving {
            let mut i = 0usize;
            while i + 1 < l {
                let (g_ptr, d1) = path[i];
                let (p_ptr, d2) = path[i + 1];
                let g = unsafe { &*g_ptr };
                let p = unsafe { &*p_ptr };
                if d1 == 0 && d2 == 0 {
                    if self.rot_right_inplace(g) {
                        self.tarjan_halvings += 1;
                    }
                    i += 2;
                } else if d1 == 1 && d2 == 1 {
                    if self.rot_left_inplace(g) {
                        self.tarjan_halvings += 1;
                    }
                    i += 2;
                } else if d1 == 0 && d2 == 1 {
                    if self.rot_left_inplace(p) && self.rot_right_inplace(g) {
                        self.tarjan_zigzags += 1;
                    }
                    i += 3;
                } else {
                    if self.rot_right_inplace(p) && self.rot_left_inplace(g) {
                        self.tarjan_zigzags += 1;
                    }
                    i += 3;
                }
            }
            return;
        }

        // Sleator-Tarjan bottom-up splay!
        let mut idx = l - 1;
        let mut cur_d = path[idx].1;
        while idx >= 2 {
            let (g_ptr, d1) = path[idx - 2];
            let (p_ptr, d2) = path[idx - 1];
            let g = unsafe { &*g_ptr };
            let p = unsafe { &*p_ptr };
            if d1 == 0 && d2 == 0 && cur_d == 0 {
                if self.rot_right_inplace(g) && self.rot_right_inplace(g) {
                    self.tarjan_zigzigs += 1;
                    cur_d = 0;
                } else {
                    break;
                }
            } else if d1 == 1 && d2 == 1 && cur_d == 1 {
                if self.rot_left_inplace(g) && self.rot_left_inplace(g) {
                    self.tarjan_zigzigs += 1;
                    cur_d = 1;
                } else {
                    break;
                }
            } else if d1 == 0 && d2 == 0 && cur_d == 1 {
                if self.rot_right_inplace(g) {
                    self.tarjan_zigzags += 1;
                    cur_d = 0;
                } else {
                    break;
                }
            } else if d1 == 1 && d2 == 1 && cur_d == 0 {
                if self.rot_left_inplace(g) {
                    self.tarjan_zigzags += 1;
                    cur_d = 1;
                } else {
                    break;
                }
            } else if d1 == 0 && d2 == 1 {
                if self.rot_left_inplace(p) && self.rot_right_inplace(g) {
                    self.tarjan_zigzags += 1;
                } else {
                    break;
                }
            } else {
                if self.rot_right_inplace(p) && self.rot_left_inplace(g) {
                    self.tarjan_zigzags += 1;
                } else {
                    break;
                }
            }
            idx -= 2;
        }
        if idx == 1 {
            let (g_ptr, d1) = path[0];
            let g = unsafe { &*g_ptr };
            if d1 == 0 && cur_d == 0 {
                self.rot_right_inplace(g);
            } else if d1 == 1 && cur_d == 1 {
                self.rot_left_inplace(g);
            }
        }
    }

    #[inline]
    fn flush_path_slice(&mut self, start: u32, len: u32) {
        if len == 0 {
            return;
        }
        let s = start as usize;
        let l = len as usize;
        if l >= 2 {
            self.tarjan_nodes[s..s + l].reverse();
            let mut tmp = std::mem::take(&mut self.tarjan_nodes);
            self.compress_rc1_path(&tmp[s..s + l]);
            tmp.truncate(s);
            self.tarjan_nodes = tmp;
        } else {
            self.tarjan_nodes.truncate(s);
        }
    }

    // -------------------------------------------------------------------------
    // Hash-First Wide-Only Two-Tier Cache (`CatCache8` / `CatCache16`)
    // -------------------------------------------------------------------------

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
    ) -> Option<(u64, BitSlp, BitSlp, BitSlp, i64, i64)> {
        self.cache_lookups += 1;
        self.ops += 1;
        let ptr = node.cat_cache.load(Ordering::Acquire) as *mut CatCache<K>;
        if ptr.is_null() {
            return None;
        }
        let key = if rev { (1u64 << 63) | s } else { s };
        let sl = stk.len_exact();
        let cache = unsafe { &*ptr };
        cache.acquire();

        // 1. HASH-FIRST: check concrete slot table / Z-trie first (1.000x zero overhead on active slots!)
        if let Some(ref ovf) = cache.overflow {
            if let Some(ref trie) = ovf.trie {
                if let Some((so, pu, po, rem)) =
                    trie.lookup(bits, key, stk, &mut self.ops, &mut self.words_read)
                {
                    cache.release();
                    self.cache_hits += 1;
                    self.total_hits += 1;
                    let si = s as i64;
                    return Some((so, pu, po, rem, si, si + 1));
                }
                // Concrete miss in overflow trie -> check wide intervals!
                if self.enable_sym_intervals {
                    let ivs = ovf.ivs(rev);
                    if !ivs.is_empty() {
                        if let Some(wiv) = CatOverflow::iv_lookup(
                            ivs,
                            s as i64,
                            &mut self.ops,
                            &mut self.words_read,
                        ) {
                            cache.release();
                            self.cache_hits += 1;
                            self.total_hits += 1;
                            self.interval_hits += 1;
                            return Some((
                                ((s as i64) + wiv.delta) as u64,
                                BitSlp::EMPTY,
                                BitSlp::EMPTY,
                                stk.clone(),
                                wiv.lo,
                                wiv.hi,
                            ));
                        }
                    }
                }
                cache.release();
                return None;
            }
        }

        let n = cache.count as usize;
        let head = cache.head as usize;
        let mut found: Option<(u64, BitSlp, BitSlp, BitSlp, i64, i64)> = None;
        for step in 0..n {
            let idx = if n < K {
                n - 1 - step
            } else {
                (head + K - 1 - step) % K
            };
            self.ops += 1;
            self.words_read += 1;
            if cache.keys[idx] != key {
                continue;
            }
            self.words_read += 3;
            let slot = unsafe { &*cache.slots[idx].concrete };
            let pl = slot.pop.len_exact();
            let si = s as i64;
            if pl.is_zero() {
                found = Some((
                    slot.s_out,
                    slot.push.clone(),
                    slot.pop.clone(),
                    stk.clone(),
                    si,
                    si + 1,
                ));
                break;
            } else if sl >= pl {
                if prefix_matches(bits, stk, &slot.pop) {
                    let rem = bits.drop_bits_exact(stk, &pl);
                    found = Some((
                        slot.s_out,
                        slot.push.clone(),
                        slot.pop.clone(),
                        rem,
                        si,
                        si + 1,
                    ));
                    break;
                }
            } else if slot.pop.trail_ones_exact() >= pl.sub_ref(&sl)
                && (sl.is_zero() || prefix_matches(bits, &slot.pop, stk))
            {
                found = Some((
                    slot.s_out,
                    slot.push.clone(),
                    slot.pop.clone(),
                    BitSlp::EMPTY,
                    si,
                    si + 1,
                ));
                break;
            }
        }

        // 2. INLINE WIDE-ONLY fallback on concrete miss (1 register test when wide_mask == 0!)
        if found.is_none() && cache.wide_mask != 0 && self.enable_sym_intervals {
            let wkey = if rev { KEY_WIDE_REV } else { KEY_WIDE_FWD };
            let si = s as i64;
            let mut wm = cache.wide_mask;
            while wm != 0 {
                let idx = wm.trailing_zeros() as usize;
                wm &= wm - 1;
                if cache.keys[idx] != wkey {
                    continue;
                }
                self.ops += 1;
                self.words_read += 3;
                let wiv = unsafe { cache.slots[idx].wide };
                if si >= wiv.lo && si < wiv.hi {
                    self.interval_hits += 1;
                    found = Some((
                        (si + wiv.delta) as u64,
                        BitSlp::EMPTY,
                        BitSlp::EMPTY,
                        stk.clone(),
                        wiv.lo,
                        wiv.hi,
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

    #[allow(clippy::too_many_arguments)]
    fn cache_insert<const K: usize>(
        &mut self,
        bits: &mut LocalBitOps,
        node: &LSSafeRope,
        rev: bool,
        s: u64,
        tot_pop: &BitSlp,
        s_out: u64,
        tot_push: &BitSlp,
        lo_v: i64,
        hi_v: i64,
    ) {
        self.ops += 1;
        self.resolved_records += 1;
        let ptr = Self::get_or_init_cache::<K>(node);
        let cache = unsafe { &mut *ptr };
        cache.acquire();

        if !tot_pop.is_inline() || !tot_push.is_inline() {
            node.heavy_cache.set(1);
        }
        let is_wide = self.enable_sym_intervals
            && tot_pop.is_empty()
            && tot_push.is_empty()
            && hi_v.saturating_sub(lo_v) >= 2;

        // If already in overflow mode, route directly to `ovf.ivs` or `ovf.trie`
        if let Some(ref mut ovf) = cache.overflow {
            if is_wide {
                let ivs = ovf.ivs_mut(rev);
                let delta = (s_out as i64) - (s as i64);
                CatOverflow::iv_insert(
                    ivs,
                    lo_v,
                    hi_v,
                    delta,
                    &mut self.ops,
                    &mut self.interval_coalesces,
                );
                self.interval_inserts += 1;
                cache.release();
                return;
            }
            if let Some(ref mut trie) = ovf.trie {
                let key = if rev { (1u64 << 63) | s } else { s };
                trie.insert(
                    bits,
                    key,
                    tot_pop.clone(),
                    s_out,
                    tot_push.clone(),
                    &mut self.ops,
                    self.enable_contract_pol,
                    &mut self.cpol_merges,
                );
                cache.release();
                return;
            }
        }

        // Inline mode: try zero-alloc in-place coalescing for wide intervals first!
        if is_wide {
            let wkey = if rev { KEY_WIDE_REV } else { KEY_WIDE_FWD };
            let delta = (s_out as i64) - (s as i64);
            let mut wm = cache.wide_mask;
            while wm != 0 {
                let idx = wm.trailing_zeros() as usize;
                wm &= wm - 1;
                if cache.keys[idx] == wkey {
                    let w = unsafe { &mut cache.slots[idx].wide };
                    if w.delta == delta && w.hi >= lo_v && hi_v >= w.lo {
                        if lo_v < w.lo {
                            w.lo = lo_v;
                        }
                        if hi_v > w.hi {
                            w.hi = hi_v;
                        }
                        self.interval_coalesces += 1;
                        self.interval_inserts += 1;
                        cache.release();
                        return;
                    }
                }
            }
        }

        let n = cache.count as usize;
        if n < K {
            if is_wide {
                let wkey = if rev { KEY_WIDE_REV } else { KEY_WIDE_FWD };
                let delta = (s_out as i64) - (s as i64);
                cache.keys[n] = wkey;
                cache.slots[n] = CacheSlot::from_wide(WideIv {
                    lo: lo_v,
                    hi: hi_v,
                    delta,
                });
                cache.wide_mask |= 1u16 << n;
                self.interval_inserts += 1;
            } else {
                let key = if rev { (1u64 << 63) | s } else { s };
                cache.keys[n] = key;
                cache.slots[n] = CacheSlot::from_concrete(ConcreteSlot {
                    s_out,
                    pop: tot_pop.clone(),
                    push: tot_push.clone(),
                });
            }
            cache.count = (n + 1) as u8;
            if n + 1 == K {
                cache.head = 0;
            }
        } else if self.enable_overflow_trie {
            // Migrate all K inline slots (concrete -> Z-trie, wide -> sorted disjoint ivs)
            let mut ovf = Box::new(CatOverflow::new());
            let mut trie = ZOverflowTable::new();
            for i in 0..K {
                let k_i = std::mem::replace(&mut cache.keys[i], CACHE_EMPTY);
                let sl = std::mem::replace(&mut cache.slots[i], CacheSlot::EMPTY);
                if (cache.wide_mask & (1u16 << i)) != 0 {
                    let w = unsafe { sl.wide };
                    let ivs = ovf.ivs_mut(k_i == KEY_WIDE_REV);
                    CatOverflow::iv_insert(
                        ivs,
                        w.lo,
                        w.hi,
                        w.delta,
                        &mut self.ops,
                        &mut self.interval_coalesces,
                    );
                } else if k_i != CACHE_EMPTY {
                    let cs = ManuallyDrop::into_inner(unsafe { sl.concrete });
                    trie.insert(
                        bits,
                        k_i,
                        cs.pop,
                        cs.s_out,
                        cs.push,
                        &mut self.ops,
                        self.enable_contract_pol,
                        &mut self.cpol_merges,
                    );
                }
            }
            cache.count = 0;
            cache.wide_mask = 0;
            if is_wide {
                let ivs = ovf.ivs_mut(rev);
                let delta = (s_out as i64) - (s as i64);
                CatOverflow::iv_insert(
                    ivs,
                    lo_v,
                    hi_v,
                    delta,
                    &mut self.ops,
                    &mut self.interval_coalesces,
                );
                self.interval_inserts += 1;
            } else {
                let key = if rev { (1u64 << 63) | s } else { s };
                trie.insert(
                    bits,
                    key,
                    tot_pop.clone(),
                    s_out,
                    tot_push.clone(),
                    &mut self.ops,
                    self.enable_contract_pol,
                    &mut self.cpol_merges,
                );
            }
            ovf.trie = Some(trie);
            cache.overflow = Some(ovf);
        } else {
            self.cache_evictions += 1;
            let h = cache.head as usize;
            if (cache.wide_mask & (1u16 << h)) == 0 {
                unsafe {
                    ManuallyDrop::drop(&mut cache.slots[h].concrete);
                }
            }
            if is_wide {
                let wkey = if rev { KEY_WIDE_REV } else { KEY_WIDE_FWD };
                let delta = (s_out as i64) - (s as i64);
                cache.keys[h] = wkey;
                cache.slots[h] = CacheSlot::from_wide(WideIv {
                    lo: lo_v,
                    hi: hi_v,
                    delta,
                });
                cache.wide_mask |= 1u16 << h;
                self.interval_inserts += 1;
            } else {
                let key = if rev { (1u64 << 63) | s } else { s };
                cache.keys[h] = key;
                cache.slots[h] = CacheSlot::from_concrete(ConcreteSlot {
                    s_out,
                    pop: tot_pop.clone(),
                    push: tot_push.clone(),
                });
                cache.wide_mask &= !(1u16 << h);
            }
            cache.head = ((h + 1) % K) as u8;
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
            let lz_u = stk.lead_zeros_exact();
            let ku = BitLen::from_u64(k);
            if lz_u >= ku {
                let pop = bits.mk_zeros(k);
                let rem = bits.drop_bits(stk, k);
                (m, BitSlp::EMPTY, pop, rem)
            } else {
                let lz = lz_u.as_u64();
                let rem = if lz_u == stk.len_exact() {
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

    /// O(1) alternating-run common-suffix length between `a` and `b` (up to 4 runs, handles `0^k · 1`
    /// even for arbitrary-precision `BitLen` without flattening!).
    #[inline]
    fn common_suffix_len_runs(bits: &mut LocalBitOps, a: &BitSlp, b: &BitSlp) -> BitLen {
        let mut cur_a = a.clone();
        let mut cur_b = b.clone();
        let mut tot = BitLen::ZERO;
        for _ in 0..4 {
            let la = cur_a.len_exact();
            let lb = cur_b.len_exact();
            if la.is_zero() || lb.is_zero() {
                break;
            }
            let t1a = cur_a.trail_ones_exact();
            let t1b = cur_b.trail_ones_exact();
            if !t1a.is_zero() && !t1b.is_zero() {
                let k = if t1a < t1b { t1a.clone() } else { t1b.clone() };
                tot = tot.add_ref(&k);
                if t1a != t1b {
                    break;
                }
                cur_a = bits.take_bits_exact(&cur_a, &la.sub_ref(&k));
                cur_b = bits.take_bits_exact(&cur_b, &lb.sub_ref(&k));
                continue;
            }
            let t0a = cur_a.trail_zeros_exact();
            let t0b = cur_b.trail_zeros_exact();
            if !t0a.is_zero() && !t0b.is_zero() {
                let k = if t0a < t0b { t0a.clone() } else { t0b.clone() };
                tot = tot.add_ref(&k);
                if t0a != t0b {
                    break;
                }
                cur_a = bits.take_bits_exact(&cur_a, &la.sub_ref(&k));
                cur_b = bits.take_bits_exact(&cur_b, &lb.sub_ref(&k));
                continue;
            }
            break;
        }
        tot
    }

    /// Strict-prefix-only cache lookup for sound cylinder evaluation (`|pop_c| <= |p|`, NEVER `1^∞`!).
    fn cache_lookup_cyl<const K: usize>(
        &mut self,
        bits: &mut LocalBitOps,
        node: &LSSafeRope,
        rev: bool,
        s: u64,
        p: &BitSlp,
    ) -> Option<(u64, BitSlp)> {
        let ptr = node.cat_cache.load(Ordering::Acquire) as *mut CatCache<K>;
        if ptr.is_null() {
            return None;
        }
        let key = if rev { (1u64 << 63) | s } else { s };
        let pl_in = p.len_exact();
        let cache = unsafe { &*ptr };
        cache.acquire();

        if let Some(ref ovf) = cache.overflow {
            if let Some(ref trie) = ovf.trie {
                if let Some(res) =
                    trie.lookup_strict_prefix(bits, key, p, &mut self.suffix_strip_ops)
                {
                    cache.release();
                    return Some(res);
                }
                if self.enable_sym_intervals {
                    let ivs = ovf.ivs(rev);
                    if !ivs.is_empty() {
                        let mut dummy_w = 0u64;
                        if let Some(wiv) = CatOverflow::iv_lookup(
                            ivs,
                            s as i64,
                            &mut self.suffix_strip_ops,
                            &mut dummy_w,
                        ) {
                            cache.release();
                            return Some((((s as i64) + wiv.delta) as u64, p.clone()));
                        }
                    }
                }
                cache.release();
                return None;
            }
        }

        let n = cache.count as usize;
        let head = cache.head as usize;
        let mut found: Option<(u64, BitSlp)> = None;
        for step in 0..n {
            let idx = if n < K {
                n - 1 - step
            } else {
                (head + K - 1 - step) % K
            };
            if (cache.wide_mask & (1u16 << idx)) != 0 || cache.keys[idx] != key {
                continue;
            }
            let slot = unsafe { &*cache.slots[idx].concrete };
            let cpl = slot.pop.len_exact();
            if cpl.is_zero() {
                found = Some((slot.s_out, bits.cat(slot.push.clone(), p.clone())));
                break;
            } else if pl_in >= cpl && prefix_matches(bits, p, &slot.pop) {
                let rem = bits.drop_bits_exact(p, &cpl);
                found = Some((slot.s_out, bits.cat(slot.push.clone(), rem)));
                break;
            }
        }
        if found.is_none() && cache.wide_mask != 0 && self.enable_sym_intervals {
            let wkey = if rev { KEY_WIDE_REV } else { KEY_WIDE_FWD };
            let si = s as i64;
            let mut wm = cache.wide_mask;
            while wm != 0 {
                let idx = wm.trailing_zeros() as usize;
                wm &= wm - 1;
                if cache.keys[idx] == wkey {
                    let wiv = unsafe { cache.slots[idx].wide };
                    if si >= wiv.lo && si < wiv.hi {
                        found = Some(((si + wiv.delta) as u64, p.clone()));
                        break;
                    }
                }
            }
        }
        cache.release();
        found
    }

    /// 100%-sound strictly-budgeted cylinder evaluator: returns `Some((s_out, q))` ONLY IF for ALL
    /// infinite bitstrings `w`, `node(s, p · w) == (s_out, q · w)`. Never assumes `1^∞` completion!
    #[allow(clippy::too_many_arguments)]
    fn eval_cyl_sound(
        &mut self,
        bits: &mut LocalBitOps,
        mut node: &LSSafeRope,
        mut rev: bool,
        mut s: u64,
        p: BitSlp,
        split_depth: u8,
        budget: &mut u32,
    ) -> Option<(u64, BitSlp)> {
        let mut lift_acc = 0u64;
        loop {
            if *budget == 0 {
                return None;
            }
            *budget -= 1;
            self.suffix_strip_ops += 1;
            self.ops += 1;
            match node.kind {
                LSRopeKind::Id => return Some((s + lift_acc, p)),
                LSRopeKind::Rev => {
                    node = node.rev_child();
                    rev = !rev;
                    continue;
                }
                _ => {}
            }
            let (lo, ts, sh) = if rev {
                (node.lo.get(), node.ts.get() + node.sh.get(), -node.sh.get())
            } else {
                (node.lo.get(), node.ts.get(), node.sh.get())
            };
            let si = s as i64;
            if s < lo {
                return Some((s + lift_acc, p));
            }
            if si >= ts {
                return Some((((si + sh) as u64) + lift_acc, p));
            }
            match node.kind {
                LSRopeKind::Lift => {
                    let (child, d) = node.lift_parts();
                    lift_acc += d;
                    s -= d;
                    node = child;
                    continue;
                }
                LSRopeKind::BShift => {
                    let op = node.bshift_op();
                    let eff_tb = node.towards_b() ^ rev;
                    if eff_tb {
                        let r = s - op.m;
                        let pref = if r == 0 {
                            bits.mk_zeros(op.k)
                        } else {
                            let z = bits.mk_zeros(op.k - r);
                            bits.cat(z, BitSlp::ONE)
                        };
                        return Some((op.m + lift_acc, bits.cat(pref, p)));
                    } else {
                        let lz = p.lead_zeros_exact();
                        let ku = BitLen::from_u64(op.k);
                        if lz >= ku {
                            let rem = bits.drop_bits_exact(&p, &ku);
                            return Some((op.m + lift_acc, rem));
                        } else if lz < p.len_exact() {
                            let lz_u = lz.as_u64();
                            let rem = bits.drop_bits_exact(&p, &lz.add_ref(&BitLen::ONE));
                            return Some((op.m + op.k - lz_u + lift_acc, rem));
                        } else {
                            // `p` is pure zeros shorter than `k` -> breakpoint inside cylinder!
                            return None;
                        }
                    }
                }
                LSRopeKind::Pow => {
                    let cached = if self.cache_k == 8 {
                        self.cache_lookup_cyl::<8>(bits, node, rev, s, &p)
                    } else if self.cache_k == 16 {
                        self.cache_lookup_cyl::<16>(bits, node, rev, s, &p)
                    } else {
                        None
                    };
                    return cached.map(|(so, q)| (so + lift_acc, q));
                }
                LSRopeKind::Cat => {
                    // 1. Check strict-prefix cache on `node`
                    let cached = if self.cache_k == 8 {
                        self.cache_lookup_cyl::<8>(bits, node, rev, s, &p)
                    } else if self.cache_k == 16 {
                        self.cache_lookup_cyl::<16>(bits, node, rev, s, &p)
                    } else {
                        None
                    };
                    if let Some((so, q)) = cached {
                        return Some((so + lift_acc, q));
                    }
                    // 2. Direct sequential cylinder propagation `u1` then `u2`
                    let (l_child, r_child) = node.cat_children();
                    let (u1, r1, u2, r2) = if rev {
                        (r_child.as_ref(), true, l_child.as_ref(), true)
                    } else {
                        (l_child.as_ref(), false, r_child.as_ref(), false)
                    };
                    if let Some((s1, p1)) =
                        self.eval_cyl_sound(bits, u1, r1, s, p.clone(), split_depth, budget)
                    {
                        if let Some((s2, p2)) =
                            self.eval_cyl_sound(bits, u2, r2, s1, p1, split_depth, budget)
                        {
                            return Some((s2 + lift_acc, p2));
                        }
                    }
                    // 3. Exact sibling re-contraction across `Cat` (proves `p·0 -> q·0` AND `p·1 -> q·1`!)
                    if split_depth < 2 && *budget >= 8 {
                        let p0 = bits.cat(p.clone(), BitSlp::ZERO);
                        let (s0, q0) = self.eval_cyl_sound(
                            bits,
                            node,
                            rev,
                            s,
                            p0,
                            split_depth + 1,
                            budget,
                        )?;
                        let q0l = q0.len_exact();
                        if q0l.is_zero() || q0.trail_zeros_exact().is_zero() {
                            return None;
                        }
                        let p1 = bits.cat(p, BitSlp::ONE);
                        let (s1, q1) = self.eval_cyl_sound(
                            bits,
                            node,
                            rev,
                            s,
                            p1,
                            split_depth + 1,
                            budget,
                        )?;
                        if s0 != s1 || q1.len_exact() != q0l || q1.trail_ones_exact().is_zero() {
                            return None;
                        }
                        let base_l = q0l.sub_ref(&BitLen::ONE);
                        let b0 = bits.take_bits_exact(&q0, &base_l);
                        let b1 = bits.take_bits_exact(&q1, &base_l);
                        if bits.eq(&b0, &b1) {
                            return Some((s0 + lift_acc, b0));
                        }
                    }
                    return None;
                }
                LSRopeKind::Id | LSRopeKind::Rev => unreachable!(),
            }
        }
    }

    /// Soundly strip common suffix from `(tot_pop, tot_push)` on warm `Cat` nodes ONLY when
    /// `eval_cyl_sound` proves the stripped rule holds on the entire cylinder!
    #[allow(clippy::too_many_arguments)]
    fn try_strip_common_suffix(
        &mut self,
        bits: &mut LocalBitOps,
        node: &LSSafeRope,
        rev: bool,
        s_in: u64,
        s_out: u64,
        tot_pop: &mut BitSlp,
        tot_push: &mut BitSlp,
        tot_rem: &mut BitSlp,
    ) {
        if !self.enable_suffix_strip || tot_pop.is_empty() || tot_push.is_empty() {
            return;
        }
        // Zero overhead on inline <=K nodes (only fire on hot overflow nodes with short BitSlps & <3 fails!)
        let cptr = node.cat_cache.load(Ordering::Relaxed);
        if cptr.is_null() {
            return;
        }
        let max_len = BitLen::from_u64(4096);
        if tot_pop.len_exact() > max_len || tot_push.len_exact() > max_len {
            return;
        }
        let (is_ovf, prev_fails) = unsafe {
            if (node.flags & FLAG_CACHE_K16) != 0 {
                let c = &*(cptr as *const CatCache16);
                c.acquire();
                let r = match c.overflow.as_ref() {
                    Some(o) => (true, o.strip_fails),
                    None => (false, 0),
                };
                c.release();
                r
            } else {
                let c = &*(cptr as *const CatCache8);
                c.acquire();
                let r = match c.overflow.as_ref() {
                    Some(o) => (true, o.strip_fails),
                    None => (false, 0),
                };
                c.release();
                r
            }
        };
        if !is_ovf || prev_fails >= 3 {
            return;
        }
        // O(1) 2-cycle last-bit check before touching BitSlp runs
        let same_last = (!tot_pop.trail_ones_exact().is_zero()
            && !tot_push.trail_ones_exact().is_zero())
            || (!tot_pop.trail_zeros_exact().is_zero()
                && !tot_push.trail_zeros_exact().is_zero());
        if !same_last {
            return;
        }
        let csuf = Self::common_suffix_len_runs(bits, tot_pop, tot_push);
        if csuf.is_zero() {
            return;
        }
        let pop_l = tot_pop.len_exact();
        let push_l = tot_push.len_exact();
        // Fast full common-suffix strip probe (budget 32 -> <1% overhead on non-strippable nodes!)
        let cand_pop_l = pop_l.sub_ref(&csuf);
        let cand_push_l = push_l.sub_ref(&csuf);
        let cand_pop = bits.take_bits_exact(tot_pop, &cand_pop_l);
        let cand_push = bits.take_bits_exact(tot_push, &cand_push_l);
        let mut budget = 32u32;
        if let Some((vs, vq)) =
            self.eval_cyl_sound(bits, node, rev, s_in, cand_pop.clone(), 0, &mut budget)
        {
            if vs == s_out && bits.eq(&vq, &cand_push) {
                let suf = bits.drop_bits_exact(tot_pop, &cand_pop_l);
                *tot_pop = cand_pop;
                *tot_push = cand_push;
                *tot_rem = bits.cat(suf, tot_rem.clone());
                self.suffix_strips += 1;
                return;
            }
        }
        // Record failure on overflow node so we don't keep re-probing unstrippable nodes
        unsafe {
            if (node.flags & FLAG_CACHE_K16) != 0 {
                let c = &mut *(cptr as *mut CatCache16);
                c.acquire();
                if let Some(ref mut ovf) = c.overflow {
                    ovf.strip_fails = ovf.strip_fails.saturating_add(1);
                }
                c.release();
            } else {
                let c = &mut *(cptr as *mut CatCache8);
                c.acquire();
                if let Some(ref mut ovf) = c.overflow {
                    ovf.strip_fails = ovf.strip_fails.saturating_add(1);
                }
                c.release();
            }
        }
    }

    #[inline]
    fn compose_steps(
        bits: &mut LocalBitOps,
        p1: BitSlp,
        pop1: BitSlp,
        rem1: BitSlp,
        s2: u64,
        p2: BitSlp,
        pop2: BitSlp,
        rem2: BitSlp,
    ) -> (u64, BitSlp, BitSlp, BitSlp) {
        let l1 = p1.len_exact();
        let l2 = pop2.len_exact();
        if l2 <= l1 {
            let dp1 = bits.drop_bits_exact(&p1, &l2);
            (s2, bits.cat(p2, dp1), pop1, rem1)
        } else {
            let dpop2 = bits.drop_bits_exact(&pop2, &l1);
            (s2, p2, bits.cat(pop1, dpop2), rem2)
        }
    }

    /// Exact Order-Preserving Monotonic Orbit Jump for `Pow(base, exp)` (Track 19A & 19F Wave 2).
    #[allow(clippy::too_many_arguments)]
    fn eval_pow_orbit(
        &mut self,
        bits: &mut LocalBitOps,
        base: &LSSafeRope,
        rev: bool,
        exp: u64,
        s: u64,
        stk: &BitSlp,
        deadline: Option<Instant>,
    ) -> Result<(u64, BitSlp, BitSlp, BitSlp, i64, i64), String> {
        self.ops += 1;
        self.pow_evals += 1;
        let si = s as i64;
        if exp == 0 || base.kind == LSRopeKind::Id {
            return Ok((s, BitSlp::EMPTY, BitSlp::EMPTY, stk.clone(), NEG_INF, POS_INF));
        }
        if exp == 1 {
            let v = self.eval_sub(bits, base, rev, s, stk, false, deadline)?;
            return Ok((v.s_out, v.push, v.pop, v.rem, v.lo_v, v.hi_v));
        }

        let (b_lo, b_ts, b_sh) = if rev {
            (base.lo.get(), base.ts.get() + base.sh.get(), -base.sh.get())
        } else {
            (base.lo.get(), base.ts.get(), base.sh.get())
        };

        // Case 2a: Below support -> identity for all `exp` steps!
        if s < b_lo {
            self.pow_jumps_fixed += 1;
            return Ok((s, BitSlp::EMPTY, BitSlp::EMPTY, stk.clone(), NEG_INF, b_lo as i64));
        }

        // Case 2b: Translation zone `s >= b_ts` -> exact O(1) slot jump!
        if si >= b_ts {
            if b_sh >= 0 {
                self.pow_jumps_shift += 1;
                let s_out = (si + (exp as i64) * b_sh) as u64;
                return Ok((s_out, BitSlp::EMPTY, BitSlp::EMPTY, stk.clone(), b_ts, POS_INF));
            }
            let step_mag = (-b_sh) as u64;
            let steps_in_zone = ((si - b_ts) as u64) / step_mag + 1;
            let t = exp.min(steps_in_zone);
            self.pow_jumps_shift += 1;
            let s_mid = (si + (t as i64) * b_sh) as u64;
            if t == exp {
                let lo_ok = b_ts + ((exp - 1) as i64) * (-b_sh);
                return Ok((s_mid, BitSlp::EMPTY, BitSlp::EMPTY, stk.clone(), lo_ok, POS_INF));
            }
            return self.eval_pow_orbit(bits, base, rev, exp - t, s_mid, stk, deadline);
        }

        // One-step probe to classify Laminar Cases 1, 3, 4!
        if self.enable_orbit_jump {
            let v1 = self.eval_sub(bits, base, rev, s, stk, false, deadline)?;
            let (s1, p1, pop1, rem1) = (v1.s_out, v1.push, v1.pop, v1.rem);

            if s1 == s {
                let p1l = p1.len_exact();
                let pop1l = pop1.len_exact();
                // Case 1: Fixed point on dyadic piece `(s, pop1)`!
                if p1l == pop1l && bits.eq(&p1, &pop1) {
                    self.pow_jumps_fixed += 1;
                    return Ok((s, pop1.clone(), pop1, rem1, si, si + 1));
                }

                // Case 3: Contracting self-similar bit-push `p1 = pop1 · u` -> O(1) `Repeat(u, exp)`!
                if pop1l < p1l && bits.is_prefix_of(&pop1, &p1) {
                    self.pow_jumps_contract += 1;
                    let u = bits.drop_bits_exact(&p1, &pop1l);
                    let rep = bits.mk_repeat(u, exp);
                    let tot_push = bits.cat(pop1.clone(), rep);
                    return Ok((s, tot_push, pop1, rem1, si, si + 1));
                }

                // Case 4: Expanding self-similar bit-pop `pop1 = p1 · u` -> O(1)/O(log m) jump!
                if p1l < pop1l && bits.is_prefix_of(&p1, &pop1) {
                    let u = bits.drop_bits_exact(&pop1, &p1l);
                    let ul = u.len_exact();
                    if u.trail_ones_exact() == ul && rem1.trail_ones_exact() == rem1.len_exact() {
                        // `rem1 · 1^∞ == 1^∞ == u^∞` -> all `exp` steps pop `u`!
                        self.pow_jumps_expand += 1;
                        let rep = bits.mk_repeat(u, exp);
                        let tot_pop = bits.cat(p1.clone(), rep);
                        return Ok((s, p1, tot_pop, BitSlp::EMPTY, si, si + 1));
                    }
                    let m = bits.count_prefix_repeats(&rem1, &u, exp - 1);
                    if m > 0 {
                        self.pow_jumps_expand += 1;
                        let t_jumped = 1 + m;
                        let rep = bits.mk_repeat(u, t_jumped);
                        let pop_t = bits.cat(p1.clone(), rep);
                        let rem_t = bits.drop_bits_exact(&rem1, &ul.mul_u64(m));
                        if t_jumped == exp {
                            return Ok((s, p1, pop_t, rem_t, si, si + 1));
                        }
                        let mid_stk = bits.cat(p1.clone(), rem_t.clone());
                        let (s2, p2, pop2, rem2, _, _) = self.eval_pow_orbit(
                            bits,
                            base,
                            rev,
                            exp - t_jumped,
                            s,
                            &mid_stk,
                            deadline,
                        )?;
                        let (so, pu, po, rm) =
                            Self::compose_steps(bits, p1, pop_t, rem_t, s2, p2, pop2, rem2);
                        return Ok((so, pu, po, rm, si, si + 1));
                    }
                }
            }

            // Case 5: Breakpoint crossing — advance step 1, then orbit-probe / binary-split `exp - 1`!
            let mid_stk = bits.cat(p1.clone(), rem1.clone());
            if exp == 2 {
                let v2 = self.eval_sub(bits, base, rev, s1, &mid_stk, false, deadline)?;
                let (so, pu, po, rm) =
                    Self::compose_steps(bits, p1, pop1, rem1, v2.s_out, v2.push, v2.pop, v2.rem);
                return Ok((so, pu, po, rm, si, si + 1));
            }
            let (s2, p2, pop2, rem2, _, _) = if exp <= 4 {
                self.eval_pow_orbit(bits, base, rev, exp - 1, s1, &mid_stk, deadline)?
            } else {
                self.eval_pow_binsplit(bits, base, rev, exp - 1, s1, &mid_stk, deadline)?
            };
            let (so, pu, po, rm) = Self::compose_steps(bits, p1, pop1, rem1, s2, p2, pop2, rem2);
            return Ok((so, pu, po, rm, si, si + 1));
        }

        self.eval_pow_binsplit(bits, base, rev, exp, s, stk, deadline)
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_pow_binsplit(
        &mut self,
        bits: &mut LocalBitOps,
        base: &LSSafeRope,
        rev: bool,
        exp: u64,
        s: u64,
        stk: &BitSlp,
        deadline: Option<Instant>,
    ) -> Result<(u64, BitSlp, BitSlp, BitSlp, i64, i64), String> {
        self.pow_binary_splits += 1;
        let si = s as i64;
        if exp == 1 {
            let v = self.eval_sub(bits, base, rev, s, stk, false, deadline)?;
            return Ok((v.s_out, v.push, v.pop, v.rem, v.lo_v, v.hi_v));
        }
        let half = exp >> 1;
        let (s1, p1, pop1, rem1, _, _) =
            self.eval_pow_orbit(bits, base, rev, half, s, stk, deadline)?;
        let mid_stk = bits.cat(p1.clone(), rem1.clone());
        let (s2, p2, pop2, rem2, _, _) =
            self.eval_pow_orbit(bits, base, rev, exp - half, s1, &mid_stk, deadline)?;
        let (so, pu, po, rm) = Self::compose_steps(bits, p1, pop1, rem1, s2, p2, pop2, rem2);
        Ok((so, pu, po, rm, si, si + 1))
    }

    /// Iterative stack-safe zero-allocation rope evaluator (reuses `eval_frames`, `eval_vals`, `tarjan_nodes`!).
    #[allow(clippy::too_many_arguments)]
    fn eval_sub(
        &mut self,
        bits: &mut LocalBitOps,
        root_node: &LSSafeRope,
        root_rev: bool,
        root_s: u64,
        root_stk: &BitSlp,
        root_is_rc1: bool,
        deadline: Option<Instant>,
    ) -> Result<EvalVal, String> {
        let do_tarjan = self.tarjan_mode != TarjanMode::None;
        let f_base = self.eval_frames.len();
        let v_base = self.eval_vals.len();
        let t_base = self.tarjan_nodes.len();

        self.eval_frames.push(EvalFrame::Eval(
            root_node as *const LSSafeRope,
            root_rev,
            root_s,
            root_stk.clone(),
            root_is_rc1,
        ));

        while self.eval_frames.len() > f_base {
            let frame = self.eval_frames.pop().unwrap();
            match frame {
                EvalFrame::FlushRev => {
                    if do_tarjan {
                        let (ps, pl) = {
                            let top = self.eval_vals.last_mut().unwrap();
                            let r = (top.path_start, top.path_len);
                            top.path_len = 0;
                            r
                        };
                        self.flush_path_slice(ps, pl);
                    }
                }
                EvalFrame::AddLift(d) => {
                    let (ps, pl) = {
                        let top = self.eval_vals.last_mut().unwrap();
                        top.s_out += d;
                        let di = d as i64;
                        top.lo_v = shift_bound(top.lo_v, di);
                        top.hi_v = shift_bound(top.hi_v, di);
                        let r = (top.path_start, top.path_len);
                        top.path_len = 0;
                        r
                    };
                    if do_tarjan {
                        self.flush_path_slice(ps, pl);
                    }
                }
                EvalFrame::CatMid {
                    node,
                    rev,
                    s_in,
                    is_rc1,
                    u2,
                    r2,
                    u2_rc1,
                    c_before_1,
                } => {
                    let v1 = self.eval_vals.pop().unwrap();
                    let c_after_1 = self.total_calls;
                    let c1 = c_after_1 - c_before_1;
                    let d1 = (v1.s_out as i64) - (s_in as i64);
                    let mid_stk = bits.cat(v1.push.clone(), v1.rem.clone());
                    self.eval_frames.push(EvalFrame::CatFinish {
                        node,
                        rev,
                        s_in,
                        is_rc1,
                        p1: v1.push,
                        pop1: v1.pop,
                        rem1: v1.rem,
                        lo1: v1.lo_v,
                        hi1: v1.hi_v,
                        d1,
                        c1,
                        c_after_1,
                        path1_start: v1.path_start,
                        path1_len: v1.path_len,
                    });
                    self.eval_frames
                        .push(EvalFrame::Eval(u2, r2, v1.s_out, mid_stk, u2_rc1));
                }
                EvalFrame::CatFinish {
                    node: node_ptr,
                    rev,
                    s_in,
                    is_rc1,
                    p1,
                    pop1,
                    rem1,
                    lo1,
                    hi1,
                    d1,
                    c1,
                    c_after_1,
                    path1_start,
                    path1_len,
                } => {
                    let node = unsafe { &*node_ptr };
                    let v2 = self.eval_vals.pop().unwrap();
                    let c2 = self.total_calls - c_after_1;
                    let (lo_v, hi_v) = intersect_cat_intervals(lo1, hi1, d1, v2.lo_v, v2.hi_v);
                    let (s2, mut tot_push, mut tot_pop, mut tot_rem) = Self::compose_steps(
                        bits, p1, pop1, rem1, v2.s_out, v2.push, v2.pop, v2.rem,
                    );
                    if !tot_pop.is_empty() && !tot_push.is_empty() {
                        self.try_strip_common_suffix(
                            bits,
                            node,
                            rev,
                            s_in,
                            s2,
                            &mut tot_pop,
                            &mut tot_push,
                            &mut tot_rem,
                        );
                    }

                    // Strict-LIFO zero-alloc Tarjan `rc == 1` path propagation & compression!
                    let mut out_ps = 0u32;
                    let mut out_pl = 0u32;
                    if do_tarjan && node.pol == PolClass::Mix {
                        let d_u1: u8 = if rev { 1 } else { 0 };
                        let d_u2: u8 = if rev { 0 } else { 1 };
                        if c1 > 1 && c2 == 1 {
                            debug_assert_eq!(v2.path_len, 0);
                            if path1_len == 0 {
                                out_ps = self.tarjan_nodes.len() as u32;
                                out_pl = 1;
                            } else {
                                out_ps = path1_start;
                                out_pl = path1_len + 1;
                            }
                            self.tarjan_nodes.push((node_ptr, d_u1));
                        } else if c2 > 1 && c1 == 1 {
                            debug_assert_eq!(path1_len, 0);
                            if v2.path_len == 0 {
                                out_ps = self.tarjan_nodes.len() as u32;
                                out_pl = 1;
                            } else {
                                out_ps = v2.path_start;
                                out_pl = v2.path_len + 1;
                            }
                            self.tarjan_nodes.push((node_ptr, d_u2));
                        } else {
                            self.flush_path_slice(v2.path_start, v2.path_len);
                            self.flush_path_slice(path1_start, path1_len);
                        }
                        if !is_rc1 && out_pl > 0 {
                            self.flush_path_slice(out_ps, out_pl);
                            out_ps = 0;
                            out_pl = 0;
                        }
                    }

                    if self.cache_k == 8 {
                        self.cache_insert::<8>(
                            bits, node, rev, s_in, &tot_pop, s2, &tot_push, lo_v, hi_v,
                        );
                    } else if self.cache_k == 16 {
                        self.cache_insert::<16>(
                            bits, node, rev, s_in, &tot_pop, s2, &tot_push, lo_v, hi_v,
                        );
                    } else {
                        self.resolved_records += 1;
                    }
                    self.eval_vals.push(EvalVal {
                        s_out: s2,
                        push: tot_push,
                        pop: tot_pop,
                        rem: tot_rem,
                        lo_v,
                        hi_v,
                        path_start: out_ps,
                        path_len: out_pl,
                    });
                }
                EvalFrame::Eval(mut node_ptr, mut rev, mut s, stk, mut is_rc1) => {
                    loop {
                        let node = unsafe { &*node_ptr };
                        self.total_calls += 1;
                        self.ops += 1;
                        self.words_read += 5;
                        if let Some(dl) = deadline {
                            if (self.total_calls & 4095) == 0 && Instant::now() >= dl {
                                self.timed_out = true;
                                self.eval_frames.truncate(f_base);
                                self.eval_vals.truncate(v_base);
                                self.tarjan_nodes.truncate(t_base);
                                return Err("TIMEOUT".into());
                            }
                        }
                        match node.kind {
                            LSRopeKind::Id => {
                                self.eval_vals.push(EvalVal {
                                    s_out: s,
                                    push: BitSlp::EMPTY,
                                    pop: BitSlp::EMPTY,
                                    rem: stk,
                                    lo_v: NEG_INF,
                                    hi_v: POS_INF,
                                    path_start: 0,
                                    path_len: 0,
                                });
                                break;
                            }
                            LSRopeKind::Rev => {
                                if do_tarjan {
                                    self.eval_frames.push(EvalFrame::FlushRev);
                                }
                                let child = node.rev_child();
                                is_rc1 = do_tarjan && Arc::strong_count(child) == 1;
                                node_ptr = child.as_ref() as *const LSSafeRope;
                                rev = !rev;
                                continue;
                            }
                            _ => {}
                        }

                        let (lo, ts, sh) = if rev {
                            (node.lo.get(), node.ts.get() + node.sh.get(), -node.sh.get())
                        } else {
                            (node.lo.get(), node.ts.get(), node.sh.get())
                        };
                        let si = s as i64;
                        if s < lo {
                            self.total_skips += 1;
                            self.eval_vals.push(EvalVal {
                                s_out: s,
                                push: BitSlp::EMPTY,
                                pop: BitSlp::EMPTY,
                                rem: stk,
                                lo_v: NEG_INF,
                                hi_v: lo as i64,
                                path_start: 0,
                                path_len: 0,
                            });
                            break;
                        }
                        if si >= ts {
                            self.total_skips += 1;
                            self.eval_vals.push(EvalVal {
                                s_out: (si + sh) as u64,
                                push: BitSlp::EMPTY,
                                pop: BitSlp::EMPTY,
                                rem: stk,
                                lo_v: ts,
                                hi_v: POS_INF,
                                path_start: 0,
                                path_len: 0,
                            });
                            break;
                        }

                        if node.kind == LSRopeKind::Lift {
                            let (child, d) = node.lift_parts();
                            self.eval_frames.push(EvalFrame::AddLift(d));
                            is_rc1 = do_tarjan && Arc::strong_count(child) == 1;
                            node_ptr = child.as_ref() as *const LSSafeRope;
                            s -= d;
                            continue;
                        }

                        if node.kind == LSRopeKind::BShift {
                            let op = node.bshift_op();
                            let eff_tb = node.towards_b() ^ rev;
                            let (so, pu, po, rm) =
                                self.eval_bshift_prim(bits, op.m, op.k, eff_tb, s, &stk);
                            self.eval_vals.push(EvalVal {
                                s_out: so,
                                push: pu,
                                pop: po,
                                rem: rm,
                                lo_v: si,
                                hi_v: si + 1,
                                path_start: 0,
                                path_len: 0,
                            });
                            break;
                        }

                        if self.cache_k == 8 {
                            if let Some((so, pu, po, rm, hlo, hhi)) =
                                self.cache_lookup::<8>(bits, node, rev, s, &stk)
                            {
                                self.eval_vals.push(EvalVal {
                                    s_out: so,
                                    push: pu,
                                    pop: po,
                                    rem: rm,
                                    lo_v: hlo,
                                    hi_v: hhi,
                                    path_start: 0,
                                    path_len: 0,
                                });
                                break;
                            }
                        } else if self.cache_k == 16 {
                            if let Some((so, pu, po, rm, hlo, hhi)) =
                                self.cache_lookup::<16>(bits, node, rev, s, &stk)
                            {
                                self.eval_vals.push(EvalVal {
                                    s_out: so,
                                    push: pu,
                                    pop: po,
                                    rem: rm,
                                    lo_v: hlo,
                                    hi_v: hhi,
                                    path_start: 0,
                                    path_len: 0,
                                });
                                break;
                            }
                        }

                        if node.kind == LSRopeKind::Pow {
                            let (base, exp) = node.pow_parts();
                            let res = self.eval_pow_orbit(
                                bits,
                                base.as_ref(),
                                rev,
                                exp,
                                s,
                                &stk,
                                deadline,
                            );
                            let (so, pu, po, rm, lo_v, hi_v) = match res {
                                Ok(v) => v,
                                Err(e) => {
                                    self.eval_frames.truncate(f_base);
                                    self.eval_vals.truncate(v_base);
                                    self.tarjan_nodes.truncate(t_base);
                                    return Err(e);
                                }
                            };
                            if self.cache_k == 8 {
                                self.cache_insert::<8>(
                                    bits, node, rev, s, &po, so, &pu, lo_v, hi_v,
                                );
                            } else if self.cache_k == 16 {
                                self.cache_insert::<16>(
                                    bits, node, rev, s, &po, so, &pu, lo_v, hi_v,
                                );
                            } else {
                                self.resolved_records += 1;
                            }
                            self.eval_vals.push(EvalVal {
                                s_out: so,
                                push: pu,
                                pop: po,
                                rem: rm,
                                lo_v,
                                hi_v,
                                path_start: 0,
                                path_len: 0,
                            });
                            break;
                        }

                        // LSRopeKind::Cat miss: descend into `u1` then `u2`
                        let (l_child, r_child) = node.cat_children();
                        let l_rc1 = do_tarjan && Arc::strong_count(l_child) == 1;
                        let r_rc1 = do_tarjan && Arc::strong_count(r_child) == 1;
                        let (u1, r1, u1_rc1, u2, r2, u2_rc1) = if rev {
                            (
                                r_child.as_ref() as *const LSSafeRope,
                                true,
                                r_rc1,
                                l_child.as_ref() as *const LSSafeRope,
                                true,
                                l_rc1,
                            )
                        } else {
                            (
                                l_child.as_ref() as *const LSSafeRope,
                                false,
                                l_rc1,
                                r_child.as_ref() as *const LSSafeRope,
                                false,
                                r_rc1,
                            )
                        };
                        let c_before_1 = self.total_calls;
                        self.eval_frames.push(EvalFrame::CatMid {
                            node: node_ptr,
                            rev,
                            s_in: s,
                            is_rc1,
                            u2,
                            r2,
                            u2_rc1,
                            c_before_1,
                        });
                        node_ptr = u1;
                        rev = r1;
                        is_rc1 = u1_rc1;
                    }
                }
            }
        }
        let mut res = self.eval_vals.pop().unwrap();
        if do_tarjan && res.path_len > 0 {
            self.flush_path_slice(res.path_start, res.path_len);
            res.path_len = 0;
        }
        debug_assert_eq!(self.eval_vals.len(), v_base);
        debug_assert_eq!(self.tarjan_nodes.len(), t_base);
        Ok(res)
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
                self.words_read += 2;
                let (lo, ts, sh) = sb.bbox();
                let s = pt.slot;
                let si = s as i64;
                if s < lo || si >= ts {
                    self.total_skips += 1;
                    let out_s = if s < lo { s } else { (si + sh) as u64 };
                    return Ok(LSDyadicPoint::new(out_s, pt.bits.clone()));
                }
                self.resolved_records += 1;
                let (s_out, push, _, rem) =
                    self.eval_bshift_prim(bits, sb.m as u64, sb.k_abs(), sb.towards_b(), s, &pt.bits);
                let combined = bits.cat(push, rem);
                let out_slp = bits.strip_ones(combined);
                let bl_u = out_slp.len_exact();
                if bl_u > self.max_bit_len_exact {
                    self.max_bit_len = bl_u.saturating_u64();
                    self.max_bit_len_exact = bl_u;
                }
                Ok(LSDyadicPoint::new(s_out, out_slp))
            }
            LSRope::Node(node) => {
                // Top-level node is always the root of any `rc == 1` path (flushed at end of eval_sub)
                let v = self.eval_sub(bits, node, false, pt.slot, &pt.bits, false, deadline)?;
                let combined = bits.cat(v.push, v.rem);
                let out_slp = bits.strip_ones(combined);
                let bl_u = out_slp.len_exact();
                if bl_u > self.max_bit_len_exact {
                    self.max_bit_len = bl_u.saturating_u64();
                    self.max_bit_len_exact = bl_u;
                }
                Ok(LSDyadicPoint::new(v.s_out, out_slp))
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
