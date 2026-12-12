//! Zero-global-table immutable Bit-SLP (`BitSlp` = 8-byte tagged register value:
//! `Empty | Inline(1..=56 bits) | Zeros(u62) | Node(Arc<BitNode>)`)
//! with 64-byte L1-cache-line chunked-leaf AVL `BitNode` (`trail_run` + `last_bit` giving O(1)
//! `lead_zeros`, `trail_zeros`, `trail_ones`, `strip_ones` in ZERO extra bytes!),
//! branchless Mersenne `P1 = 2^61 - 1` dual Karp-Rabin hashing, deterministic structural equality,
//! binary-search LCP, and exact complemented dyadic-point total order (`Psi(s, stk · 1^∞)`).

use std::cmp::Ordering;
use std::collections::HashSet;
use std::mem::ManuallyDrop;
use std::sync::atomic::{AtomicIsize, Ordering as AtomicOrd};
use std::sync::{Arc, OnceLock};

pub const INLINE_MAX_LEN: u64 = 56;

pub const P1: u64 = (1u64 << 61) - 1;
pub const P2: u64 = 1_000_000_000_000_000_003;
pub const B1: u64 = 1_315_423_911;
pub const B2: u64 = 2_654_435_761;

/// Branchless Mersenne reduction modulo `P1 = 2^61 - 1` (zero u128 division!).
#[inline]
const fn mod_p1(x: u128) -> u64 {
    let lo = (x as u64) & P1;
    let hi = (x >> 61) as u64;
    let s = lo + hi;
    let s2 = (s & P1) + (s >> 61);
    if s2 >= P1 {
        s2 - P1
    } else {
        s2
    }
}

const fn build_pow_table(base: u64, modulus: u64) -> [u64; 64] {
    let mut tbl = [0u64; 64];
    let mut cur = (base as u128) % (modulus as u128);
    let m = modulus as u128;
    let mut i = 0;
    while i < 64 {
        tbl[i] = cur as u64;
        cur = (cur * cur) % m;
        i += 1;
    }
    tbl
}

const fn build_small_pow_table(base: u64, modulus: u64) -> [u64; 65] {
    let mut tbl = [0u64; 65];
    let m = modulus as u128;
    let mut cur = 1u128;
    let mut i = 0;
    while i <= 64 {
        tbl[i] = cur as u64;
        cur = (cur * (base as u128)) % m;
        i += 1;
    }
    tbl
}

const fn build_zero_hash_table(base: u64, modulus: u64) -> [u64; 65] {
    let mut tbl = [0u64; 65];
    let m = modulus as u128;
    let mut cur = 0u128;
    let mut i = 0;
    while i <= 64 {
        tbl[i] = cur as u64;
        cur = (cur * (base as u128) + 1) % m;
        i += 1;
    }
    tbl
}

const POW_B1: [u64; 64] = build_pow_table(B1, P1);
const POW_B2: [u64; 64] = build_pow_table(B2, P2);
const SMALL_POW_B1: [u64; 65] = build_small_pow_table(B1, P1);
const SMALL_POW_B2: [u64; 65] = build_small_pow_table(B2, P2);
const ZERO_H1: [u64; 65] = build_zero_hash_table(B1, P1);
const ZERO_H2: [u64; 65] = build_zero_hash_table(B2, P2);

#[inline]
fn pow_mod_b1(mut exp: u64) -> u64 {
    if exp <= 64 {
        return SMALL_POW_B1[exp as usize];
    }
    let mut res = 1u64;
    let mut bit = 0usize;
    while exp != 0 {
        if (exp & 1) != 0 {
            res = mod_p1((res as u128) * (POW_B1[bit] as u128));
        }
        exp >>= 1;
        bit += 1;
    }
    res
}

#[inline]
fn pow_mod_b2(mut exp: u64) -> u64 {
    if exp <= 64 {
        return SMALL_POW_B2[exp as usize];
    }
    let m = P2 as u128;
    let mut res = 1u128;
    let mut bit = 0usize;
    while exp != 0 {
        if (exp & 1) != 0 {
            res = (res * (POW_B2[bit] as u128)) % m;
        }
        exp >>= 1;
        bit += 1;
    }
    res as u64
}

#[inline]
fn inline_hashes(bits: u64, len: u8) -> (u64, u64) {
    let l = len as usize;
    let mut h1 = ZERO_H1[l];
    let mut h2 = ZERO_H2[l];
    let shift_base = 64 - l;
    let mut rem = bits;
    while rem != 0 {
        let tz = rem.trailing_zeros() as usize;
        let exp = tz - shift_base;
        h1 += SMALL_POW_B1[exp];
        if h1 >= P1 {
            h1 -= P1;
        }
        h2 += SMALL_POW_B2[exp];
        if h2 >= P2 {
            h2 -= P2;
        }
        rem &= rem - 1;
    }
    (h1, h2)
}

#[inline]
fn mask_high_bits(len: u8) -> u64 {
    debug_assert!((1..=64).contains(&len));
    if len == 64 {
        !0u64
    } else {
        !0u64 << (64 - len)
    }
}

/// Global live heap `BitNode` counter for deterministic GC / 0-leak verification.
pub static LIVE_BITS: AtomicIsize = AtomicIsize::new(0);

#[inline]
pub fn live_bits_count() -> isize {
    LIVE_BITS.load(AtomicOrd::Relaxed)
}

#[repr(C)]
pub union BitPayload {
    pub children: ManuallyDrop<(Arc<BitNode>, Arc<BitNode>)>,
    pub inline_bits: u64,
}

/// Zero-global immutable AVL Bit-SLP node — EXACTLY **64 bytes** (1 L1 cache line!).
/// `trail_run` + `last_bit` exploit the mutual exclusion of trailing `'0'`s and trailing `'1'`s
/// to deliver exact O(1) `trail_zeros()` and `trail_ones()` with ZERO extra struct bytes!
/// `leaf_bit`:
/// - `0`: static singleton `'0'` leaf (len = 1, height = 1)
/// - `1`: static singleton `'1'` leaf (len = 1, height = 1)
/// - `2`: heap-allocated internal node (len > 64, height >= 2, counted in `LIVE_BITS`)
/// - `3`: static immortal power-of-2 * 64 zero internal node (len >= 128, height >= 2, NOT counted in `LIVE_BITS`)
/// - `4`: heap-allocated 1..=64-bit inline chunk leaf (height = 1, counted in `LIVE_BITS`)
/// - `5`: static immortal 64-bit zero chunk leaf (len = 64, height = 1, NOT counted in `LIVE_BITS`)
#[repr(C)]
pub struct BitNode {
    pub payload: BitPayload, // offset  0 (16B)
    pub length: u64,         // offset 16 ( 8B)
    pub lead_zeros: u64,     // offset 24 ( 8B)
    pub trail_run: u64,      // offset 32 ( 8B) — trailing run length of `last_bit`
    pub h1: u64,             // offset 40 ( 8B)
    pub h2: u64,             // offset 48 ( 8B)
    pub height: u16,         // offset 56 ( 2B)
    pub leaf_bit: u8,        // offset 58 ( 1B)
    pub last_bit: u8,        // offset 59 ( 1B) — 0 or 1
    pub _pad: [u8; 4],       // offset 60 ( 4B) -> 64B exact!
}

unsafe impl Send for BitNode {}
unsafe impl Sync for BitNode {}

impl BitNode {
    #[inline]
    pub fn is_internal(&self) -> bool {
        self.leaf_bit == 2 || self.leaf_bit == 3
    }

    #[inline]
    pub fn children(&self) -> (&Arc<BitNode>, &Arc<BitNode>) {
        debug_assert!(self.is_internal());
        unsafe { (&self.payload.children.0, &self.payload.children.1) }
    }

    #[inline]
    pub fn chunk_bits(&self) -> u64 {
        debug_assert!(self.leaf_bit == 4 || self.leaf_bit == 5);
        unsafe { self.payload.inline_bits }
    }

    #[inline]
    pub fn trail_zeros(&self) -> u64 {
        if self.last_bit == 0 {
            self.trail_run
        } else {
            0
        }
    }

    #[inline]
    pub fn trail_ones(&self) -> u64 {
        if self.last_bit == 1 {
            self.trail_run
        } else {
            0
        }
    }
}

impl Drop for BitNode {
    #[inline]
    fn drop(&mut self) {
        match self.leaf_bit {
            2 => {
                LIVE_BITS.fetch_sub(1, AtomicOrd::Relaxed);
                unsafe {
                    ManuallyDrop::drop(&mut self.payload.children);
                }
            }
            3 => unsafe {
                ManuallyDrop::drop(&mut self.payload.children);
            },
            4 => {
                LIVE_BITS.fetch_sub(1, AtomicOrd::Relaxed);
            }
            _ => {}
        }
    }
}

/// Compact **8-byte** tagged Bit-SLP (1 single 64-bit register!) with strict 4-way canonical partition:
/// - `raw == 0`              <=> `Empty` (`len == 0`)
/// - `(raw & 3) == 0` (!= 0) <=> `Node(Arc<BitNode>)` (`len > 56`, mixed, 8-byte-aligned pointer)
/// - `(raw & 3) == 1`        <=> `Zeros(raw >> 2)` (`len > 56`, all zeros, zero heap allocs!)
/// - `(raw & 3) == 3`        <=> `Inline { bits: raw & !0xFF, len: (raw >> 2) & 0x3F }` (`1 <= len <= 56`)
#[repr(transparent)]
pub struct BitSlp(u64);

unsafe impl Send for BitSlp {}
unsafe impl Sync for BitSlp {}

#[derive(Copy, Clone)]
pub enum BitView<'a> {
    Empty,
    Inline { bits: u64, len: u8 },
    Zeros(u64),
    Node(&'a BitNode),
}

enum BitOwned {
    Empty,
    Inline { bits: u64, len: u8 },
    Zeros(u64),
    Node(Arc<BitNode>),
}

impl Clone for BitSlp {
    #[inline]
    fn clone(&self) -> Self {
        let raw = self.0;
        if raw != 0 && (raw & 3) == 0 {
            unsafe {
                Arc::increment_strong_count(raw as *const BitNode);
            }
        }
        BitSlp(raw)
    }
}

impl Drop for BitSlp {
    #[inline]
    fn drop(&mut self) {
        let raw = self.0;
        if raw != 0 && (raw & 3) == 0 {
            unsafe {
                drop(Arc::from_raw(raw as *const BitNode));
            }
        }
    }
}

impl BitSlp {
    pub const EMPTY: Self = BitSlp(0);
    pub const ZERO: Self = BitSlp::inline(0, 1);
    pub const ONE: Self = BitSlp::inline(1u64 << 63, 1);

    #[inline(always)]
    pub const fn inline(bits: u64, len: u8) -> Self {
        debug_assert!(len >= 1 && len <= 56);
        debug_assert!((bits & 0xFF) == 0);
        BitSlp(bits | ((len as u64) << 2) | 3)
    }

    #[inline(always)]
    pub const fn zeros(n: u64) -> Self {
        debug_assert!(n > INLINE_MAX_LEN);
        BitSlp((n << 2) | 1)
    }

    #[inline(always)]
    fn from_arc(arc: Arc<BitNode>) -> Self {
        let ptr = Arc::into_raw(arc) as u64;
        debug_assert!(ptr != 0 && (ptr & 3) == 0);
        BitSlp(ptr)
    }

    #[inline(always)]
    fn into_owned(self) -> BitOwned {
        let raw = self.0;
        std::mem::forget(self);
        if raw == 0 {
            BitOwned::Empty
        } else {
            match raw & 3 {
                0 => BitOwned::Node(unsafe { Arc::from_raw(raw as *const BitNode) }),
                1 => BitOwned::Zeros(raw >> 2),
                _ => BitOwned::Inline {
                    bits: raw & !0xFFu64,
                    len: ((raw >> 2) & 0x3F) as u8,
                },
            }
        }
    }

    #[inline(always)]
    fn clone_arc(&self) -> Arc<BitNode> {
        debug_assert!(self.0 != 0 && (self.0 & 3) == 0);
        unsafe {
            Arc::increment_strong_count(self.0 as *const BitNode);
            Arc::from_raw(self.0 as *const BitNode)
        }
    }

    #[inline(always)]
    pub fn view(&self) -> BitView<'_> {
        let raw = self.0;
        if raw == 0 {
            BitView::Empty
        } else {
            match raw & 3 {
                0 => BitView::Node(unsafe { &*(raw as *const BitNode) }),
                1 => BitView::Zeros(raw >> 2),
                _ => BitView::Inline {
                    bits: raw & !0xFFu64,
                    len: ((raw >> 2) & 0x3F) as u8,
                },
            }
        }
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.0 == 0
    }

    #[inline]
    pub fn len(&self) -> u64 {
        match self.view() {
            BitView::Empty => 0,
            BitView::Inline { len, .. } => len as u64,
            BitView::Zeros(n) => n,
            BitView::Node(n) => n.length,
        }
    }

    #[inline]
    pub fn lead_zeros(&self) -> u64 {
        match self.view() {
            BitView::Empty => 0,
            BitView::Inline { bits, len } => (bits.leading_zeros() as u64).min(len as u64),
            BitView::Zeros(n) => n,
            BitView::Node(n) => n.lead_zeros,
        }
    }

    #[inline]
    pub fn trail_zeros(&self) -> u64 {
        match self.view() {
            BitView::Empty => 0,
            BitView::Inline { bits, len } => {
                if bits == 0 {
                    len as u64
                } else {
                    (bits.trailing_zeros() as u64) - (64 - (len as u64))
                }
            }
            BitView::Zeros(n) => n,
            BitView::Node(n) => n.trail_zeros(),
        }
    }

    #[inline]
    pub fn trail_ones(&self) -> u64 {
        match self.view() {
            BitView::Empty | BitView::Zeros(_) => 0,
            BitView::Inline { bits, len } => {
                let shifted = bits >> (64 - len);
                (!shifted).trailing_zeros().min(len as u32) as u64
            }
            BitView::Node(n) => n.trail_ones(),
        }
    }

    #[inline]
    pub fn height(&self) -> u16 {
        match self.view() {
            BitView::Empty => 0,
            BitView::Inline { .. } | BitView::Zeros(_) => 1,
            BitView::Node(n) => n.height,
        }
    }
}

static BIT_0_LEAF: OnceLock<Arc<BitNode>> = OnceLock::new();
static BIT_1_LEAF: OnceLock<Arc<BitNode>> = OnceLock::new();
static ZERO_POW2: OnceLock<Vec<Arc<BitNode>>> = OnceLock::new();

#[inline]
fn leaf_bit_0() -> Arc<BitNode> {
    Arc::clone(BIT_0_LEAF.get_or_init(|| {
        Arc::new(BitNode {
            payload: BitPayload { inline_bits: 0 },
            length: 1,
            lead_zeros: 1,
            trail_run: 1,
            h1: 1,
            h2: 1,
            height: 1,
            leaf_bit: 0,
            last_bit: 0,
            _pad: [0; 4],
        })
    }))
}

#[inline]
fn leaf_bit_1() -> Arc<BitNode> {
    Arc::clone(BIT_1_LEAF.get_or_init(|| {
        Arc::new(BitNode {
            payload: BitPayload {
                inline_bits: 1u64 << 63,
            },
            length: 1,
            lead_zeros: 0,
            trail_run: 1,
            h1: 2,
            h2: 2,
            height: 1,
            leaf_bit: 1,
            last_bit: 1,
            _pad: [0; 4],
        })
    }))
}

/// Static table of immortal zero nodes of length `64 * 2^i` (`i = 0..56`).
#[inline]
fn zero_pow2_64_table() -> &'static [Arc<BitNode>] {
    ZERO_POW2
        .get_or_init(|| {
            let mut v: Vec<Arc<BitNode>> = Vec::with_capacity(56);
            let mut cur = Arc::new(BitNode {
                payload: BitPayload { inline_bits: 0 },
                length: 64,
                lead_zeros: 64,
                trail_run: 64,
                h1: ZERO_H1[64],
                h2: ZERO_H2[64],
                height: 1,
                leaf_bit: 5,
                last_bit: 0,
                _pad: [0; 4],
            });
            v.push(Arc::clone(&cur));
            for _ in 1..56 {
                let la = cur.length;
                let p1_pow = pow_mod_b1(la) as u128;
                let p2_pow = pow_mod_b2(la) as u128;
                let nh1 = mod_p1((cur.h1 as u128) * p1_pow + (cur.h1 as u128));
                let nh2 = (((cur.h2 as u128) * p2_pow + (cur.h2 as u128)) % (P2 as u128)) as u64;
                let next = Arc::new(BitNode {
                    payload: BitPayload {
                        children: ManuallyDrop::new((Arc::clone(&cur), Arc::clone(&cur))),
                    },
                    length: la + la,
                    lead_zeros: la + la,
                    trail_run: la + la,
                    h1: nh1,
                    h2: nh2,
                    height: cur.height + 1,
                    leaf_bit: 3,
                    last_bit: 0,
                    _pad: [0; 4],
                });
                v.push(Arc::clone(&next));
                cur = next;
            }
            v
        })
        .as_slice()
}

/// Extract `len` (`1..=64`) bits starting at `offset` from an AVL `BitNode` into an MSB-first `u64`
/// with zero heap allocations.
pub fn extract_inline_range(node: &BitNode, offset: u64, len: u8) -> u64 {
    debug_assert!((1..=64).contains(&len));
    debug_assert!(offset + (len as u64) <= node.length);
    if offset + (len as u64) <= node.lead_zeros || offset >= node.length - node.trail_zeros() {
        return 0;
    }
    if offset >= node.length - node.trail_ones() {
        return mask_high_bits(len);
    }
    match node.leaf_bit {
        0 | 5 => 0,
        1 => 1u64 << 63,
        4 => (node.chunk_bits() << offset) & mask_high_bits(len),
        _ => {
            let (l, r) = node.children();
            let ll = l.length;
            if offset + (len as u64) <= ll {
                extract_inline_range(l, offset, len)
            } else if offset >= ll {
                extract_inline_range(r, offset - ll, len)
            } else {
                let left_len = (ll - offset) as u8;
                let right_len = len - left_len;
                let lb = extract_inline_range(l, offset, left_len);
                let rb = extract_inline_range(r, 0, right_len);
                lb | (rb >> left_len)
            }
        }
    }
}

/// Fast zero-alloc prefix match (`needle` is prefix of `haystack`).
/// Returns `Some(true/false)` whenever either operand is not `Node`, or `None` if both are `Node`.
#[inline]
pub fn fast_is_prefix(haystack: &BitSlp, needle: &BitSlp) -> Option<bool> {
    match (haystack.view(), needle.view()) {
        (_, BitView::Empty) => Some(true),
        (BitView::Empty, _) => Some(false),
        (BitView::Inline { bits: sb, len: sl }, BitView::Inline { bits: pb, len: pl }) => {
            Some(sl >= pl && (sb ^ pb).leading_zeros() >= (pl as u32))
        }
        (BitView::Inline { .. }, BitView::Zeros(_) | BitView::Node(_)) => Some(false),
        (BitView::Zeros(_), BitView::Inline { bits: pb, .. }) => Some(pb == 0),
        (BitView::Zeros(sn), BitView::Zeros(pn)) => Some(sn >= pn),
        (BitView::Zeros(_), BitView::Node(_)) => Some(false),
        (BitView::Node(sn), BitView::Zeros(pn)) => Some(sn.lead_zeros >= pn),
        (BitView::Node(sn), BitView::Inline { bits: pb, len: pl }) => {
            let plz = (pb.leading_zeros() as u64).min(pl as u64);
            if plz == (pl as u64) {
                Some(sn.lead_zeros >= plz)
            } else if sn.lead_zeros != plz {
                Some(false)
            } else if (pl as u64) == plz + 1 {
                Some(true)
            } else {
                Some(extract_inline_range(sn, 0, pl) == pb)
            }
        }
        (BitView::Node(_), BitView::Node(_)) => None,
    }
}

/// Compact **16-byte** Pure-$F^+$ Lambdascope canonical complemented dyadic point `(slot, bits · 1^∞)`
/// with `bits.trail_ones() == 0`. `slot == u64::MAX` denotes `None` (non-dup cells).
#[repr(C)]
#[derive(Clone)]
pub struct LSDyadicPoint {
    pub slot: u64,
    pub bits: BitSlp,
}

impl LSDyadicPoint {
    pub const NONE: Self = Self {
        slot: u64::MAX,
        bits: BitSlp::EMPTY,
    };

    #[inline]
    pub const fn integer(slot: u64) -> Self {
        Self {
            slot,
            bits: BitSlp::EMPTY,
        }
    }

    #[inline]
    pub fn new(slot: u64, bits: BitSlp) -> Self {
        Self { slot, bits }
    }

    #[inline]
    pub fn is_none(&self) -> bool {
        self.slot == u64::MAX
    }

    #[inline]
    pub fn is_pure_int(&self) -> bool {
        self.slot != u64::MAX && self.bits.is_empty()
    }

    #[inline]
    pub fn is_sub_unit(&self) -> bool {
        self.slot == 0 && !self.bits.is_empty()
    }
}

#[derive(Default)]
pub struct LocalBitOps {
    pub ops: u64,
    pub allocated: u64,
    pub eq_det_calls: u64,
    pub lcp_calls: u64,
}

impl LocalBitOps {
    pub fn new() -> Self {
        Self::default()
    }

    #[inline]
    fn mk_inline_leaf(&mut self, bits: u64, len: u8) -> Arc<BitNode> {
        debug_assert!((1..=64).contains(&len));
        if len == 1 {
            return if bits == 0 {
                leaf_bit_0()
            } else {
                leaf_bit_1()
            };
        }
        if bits == 0 && len == 64 {
            return Arc::clone(&zero_pow2_64_table()[0]);
        }
        self.ops += 1;
        self.allocated += 1;
        LIVE_BITS.fetch_add(1, AtomicOrd::Relaxed);
        let lz = (bits.leading_zeros() as u64).min(len as u64);
        let shifted = bits >> (64 - len);
        let last_bit = (shifted & 1) as u8;
        let trail_run = if last_bit == 0 {
            if bits == 0 {
                len as u64
            } else {
                (bits.trailing_zeros() as u64) - (64 - (len as u64))
            }
        } else {
            (!shifted).trailing_zeros().min(len as u32) as u64
        };
        let (h1, h2) = inline_hashes(bits, len);
        Arc::new(BitNode {
            payload: BitPayload { inline_bits: bits },
            length: len as u64,
            lead_zeros: lz,
            trail_run,
            h1,
            h2,
            height: 1,
            leaf_bit: 4,
            last_bit,
            _pad: [0; 4],
        })
    }

    #[inline]
    fn mk_raw(&mut self, a: Arc<BitNode>, b: Arc<BitNode>) -> Arc<BitNode> {
        let la = a.length;
        let lb = b.length;
        if la + lb <= 64 {
            let ba = extract_inline_range(&a, 0, la as u8);
            let bb = extract_inline_range(&b, 0, lb as u8);
            return self.mk_inline_leaf(ba | (bb >> la), (la + lb) as u8);
        }
        self.ops += 1;
        self.allocated += 1;
        LIVE_BITS.fetch_add(1, AtomicOrd::Relaxed);
        let nh = a.height.max(b.height) + 1;
        let nlz = if a.lead_zeros == la {
            la + b.lead_zeros
        } else {
            a.lead_zeros
        };
        let last_bit = b.last_bit;
        let trail_run = if b.trail_run == lb && a.last_bit == b.last_bit {
            lb + a.trail_run
        } else {
            b.trail_run
        };
        let p1_pow = pow_mod_b1(lb) as u128;
        let p2_pow = pow_mod_b2(lb) as u128;
        let nh1 = mod_p1((a.h1 as u128) * p1_pow + (b.h1 as u128));
        let nh2 = (((a.h2 as u128) * p2_pow + (b.h2 as u128)) % (P2 as u128)) as u64;
        Arc::new(BitNode {
            payload: BitPayload {
                children: ManuallyDrop::new((a, b)),
            },
            length: la + lb,
            lead_zeros: nlz,
            trail_run,
            h1: nh1,
            h2: nh2,
            height: nh,
            leaf_bit: 2,
            last_bit,
            _pad: [0; 4],
        })
    }

    #[inline]
    fn bal(&mut self, a: Arc<BitNode>, b: Arc<BitNode>) -> Arc<BitNode> {
        let diff = (a.height as i32) - (b.height as i32);
        if (-1..=1).contains(&diff) {
            self.mk_raw(a, b)
        } else {
            self.cat_avl_nonempty(a, b)
        }
    }

    fn cat_avl_nonempty(&mut self, a: Arc<BitNode>, b: Arc<BitNode>) -> Arc<BitNode> {
        if a.length + b.length <= 64 {
            let la = a.length as u8;
            let lb = b.length as u8;
            let ba = extract_inline_range(&a, 0, la);
            let bb = extract_inline_range(&b, 0, lb);
            return self.mk_inline_leaf(ba | (bb >> la), la + lb);
        }
        let ha = a.height as i32;
        let hb = b.height as i32;
        if (-1..=1).contains(&(ha - hb)) {
            return self.mk_raw(a, b);
        }
        if ha > hb + 1 {
            let (al_r, ar_r) = a.children();
            let al = Arc::clone(al_r);
            let ar = Arc::clone(ar_r);
            if al.height >= ar.height {
                let nr = self.cat_avl_nonempty(ar, b);
                return self.bal(al, nr);
            }
            let (arl_r, arr_r) = ar.children();
            let arl = Arc::clone(arl_r);
            let arr = Arc::clone(arr_r);
            let nl = self.bal(al, arl);
            let nr = self.cat_avl_nonempty(arr, b);
            return self.bal(nl, nr);
        }
        let (bl_r, br_r) = b.children();
        let bl = Arc::clone(bl_r);
        let br = Arc::clone(br_r);
        if br.height >= bl.height {
            let nl = self.cat_avl_nonempty(a, bl);
            return self.bal(nl, br);
        }
        let (bll_r, blr_r) = bl.children();
        let bll = Arc::clone(bll_r);
        let blr = Arc::clone(blr_r);
        let nl = self.cat_avl_nonempty(a, bll);
        let nr = self.bal(blr, br);
        self.bal(nl, nr)
    }

    fn mk_zeros_node(&mut self, k: u64) -> Arc<BitNode> {
        debug_assert!(k >= 1);
        if k <= 64 {
            return self.mk_inline_leaf(0, k as u8);
        }
        let tbl = zero_pow2_64_table();
        let q = k >> 6;
        let rem64 = (k & 63) as u8;
        if rem64 == 0 && q.is_power_of_two() && (q.trailing_zeros() as usize) < tbl.len() {
            return Arc::clone(&tbl[q.trailing_zeros() as usize]);
        }
        let mut res: Option<Arc<BitNode>> = None;
        let mut rem_q = q;
        while rem_q != 0 {
            let tz = rem_q.trailing_zeros() as usize;
            let chunk = if tz < tbl.len() {
                Arc::clone(&tbl[tz])
            } else {
                let half = self.mk_zeros_node(1u64 << (tz + 5));
                self.mk_raw(Arc::clone(&half), half)
            };
            res = Some(match res {
                None => chunk,
                Some(r) => self.cat_avl_nonempty(chunk, r),
            });
            rem_q &= rem_q - 1;
        }
        if rem64 > 0 {
            let tail = self.mk_inline_leaf(0, rem64);
            res = Some(match res {
                None => tail,
                Some(r) => self.cat_avl_nonempty(r, tail),
            });
        }
        res.unwrap()
    }

    #[inline]
    fn wrap_node(&self, n: Arc<BitNode>) -> BitSlp {
        let ln = n.length;
        if ln == 0 {
            BitSlp::EMPTY
        } else if ln <= INLINE_MAX_LEN {
            BitSlp::inline(extract_inline_range(&n, 0, ln as u8), ln as u8)
        } else if n.lead_zeros == ln {
            BitSlp::zeros(ln)
        } else {
            BitSlp::from_arc(n)
        }
    }

    #[inline]
    pub fn mk_zeros(&mut self, k: u64) -> BitSlp {
        self.ops += 1;
        if k == 0 {
            BitSlp::EMPTY
        } else if k <= INLINE_MAX_LEN {
            BitSlp::inline(0, k as u8)
        } else {
            BitSlp::zeros(k)
        }
    }

    #[inline]
    pub fn cat(&mut self, a: BitSlp, b: BitSlp) -> BitSlp {
        self.ops += 1;
        match (a.into_owned(), b.into_owned()) {
            (BitOwned::Empty, b) => match b {
                BitOwned::Empty => BitSlp::EMPTY,
                BitOwned::Inline { bits, len } => BitSlp::inline(bits, len),
                BitOwned::Zeros(n) => BitSlp::zeros(n),
                BitOwned::Node(n) => BitSlp::from_arc(n),
            },
            (a, BitOwned::Empty) => match a {
                BitOwned::Empty => BitSlp::EMPTY,
                BitOwned::Inline { bits, len } => BitSlp::inline(bits, len),
                BitOwned::Zeros(n) => BitSlp::zeros(n),
                BitOwned::Node(n) => BitSlp::from_arc(n),
            },
            (BitOwned::Inline { bits: b1, len: l1 }, BitOwned::Inline { bits: b2, len: l2 }) => {
                let tot = (l1 as u64) + (l2 as u64);
                if tot <= INLINE_MAX_LEN {
                    BitSlp::inline(b1 | (b2 >> l1), tot as u8)
                } else if b1 == 0 && b2 == 0 {
                    BitSlp::zeros(tot)
                } else if tot <= 64 {
                    BitSlp::from_arc(self.mk_inline_leaf(b1 | (b2 >> l1), tot as u8))
                } else {
                    let na = self.mk_inline_leaf(b1, l1);
                    let nb = self.mk_inline_leaf(b2, l2);
                    BitSlp::from_arc(self.cat_avl_nonempty(na, nb))
                }
            }
            (BitOwned::Zeros(n1), BitOwned::Zeros(n2)) => BitSlp::zeros(n1 + n2),
            (BitOwned::Inline { bits: 0, len }, BitOwned::Zeros(n)) => {
                BitSlp::zeros((len as u64) + n)
            }
            (BitOwned::Zeros(n), BitOwned::Inline { bits: 0, len }) => {
                BitSlp::zeros(n + (len as u64))
            }
            (BitOwned::Inline { bits, len }, BitOwned::Zeros(n)) => {
                let na = self.mk_inline_leaf(bits, len);
                let nb = self.mk_zeros_node(n);
                BitSlp::from_arc(self.cat_avl_nonempty(na, nb))
            }
            (BitOwned::Zeros(n), BitOwned::Inline { bits, len }) => {
                let na = self.mk_zeros_node(n);
                let nb = self.mk_inline_leaf(bits, len);
                BitSlp::from_arc(self.cat_avl_nonempty(na, nb))
            }
            (BitOwned::Zeros(n), BitOwned::Node(nb)) => {
                let na = self.mk_zeros_node(n);
                BitSlp::from_arc(self.cat_avl_nonempty(na, nb))
            }
            (BitOwned::Node(na), BitOwned::Zeros(n)) => {
                let nb = self.mk_zeros_node(n);
                BitSlp::from_arc(self.cat_avl_nonempty(na, nb))
            }
            (BitOwned::Inline { bits, len }, BitOwned::Node(nb)) => {
                let na = self.mk_inline_leaf(bits, len);
                BitSlp::from_arc(self.cat_avl_nonempty(na, nb))
            }
            (BitOwned::Node(na), BitOwned::Inline { bits, len }) => {
                let nb = self.mk_inline_leaf(bits, len);
                BitSlp::from_arc(self.cat_avl_nonempty(na, nb))
            }
            (BitOwned::Node(na), BitOwned::Node(nb)) => {
                BitSlp::from_arc(self.cat_avl_nonempty(na, nb))
            }
        }
    }

    fn drop_node(&mut self, node: &Arc<BitNode>, k: u64) -> Arc<BitNode> {
        debug_assert!(k < node.length);
        if k == 0 {
            return Arc::clone(node);
        }
        let ln = node.length;
        if node.lead_zeros == ln || k >= ln - node.trail_zeros() {
            return self.mk_zeros_node(ln - k);
        }
        if node.leaf_bit == 4 {
            return self.mk_inline_leaf(node.chunk_bits() << k, (ln - k) as u8);
        }
        let (l, r) = node.children();
        let ll = l.length;
        if k < ll {
            let dl = self.drop_node(l, k);
            self.cat_avl_nonempty(dl, Arc::clone(r))
        } else if k == ll {
            Arc::clone(r)
        } else {
            self.drop_node(r, k - ll)
        }
    }

    fn take_node(&mut self, node: &Arc<BitNode>, k: u64) -> Arc<BitNode> {
        debug_assert!(k >= 1 && k <= node.length);
        let ln = node.length;
        if k == ln {
            return Arc::clone(node);
        }
        if k <= node.lead_zeros {
            return self.mk_zeros_node(k);
        }
        if node.leaf_bit == 4 {
            return self.mk_inline_leaf(node.chunk_bits() & mask_high_bits(k as u8), k as u8);
        }
        let (l, r) = node.children();
        let ll = l.length;
        if k < ll {
            self.take_node(l, k)
        } else if k == ll {
            Arc::clone(l)
        } else {
            let tr = self.take_node(r, k - ll);
            self.cat_avl_nonempty(Arc::clone(l), tr)
        }
    }

    #[inline]
    pub fn drop_bits(&mut self, s: &BitSlp, k: u64) -> BitSlp {
        self.ops += 1;
        if k == 0 {
            return s.clone();
        }
        match s.view() {
            BitView::Empty => panic!("drop_bits({}) on BIT_EMPTY", k),
            BitView::Inline { bits, len } => {
                let ln = len as u64;
                if k == ln {
                    BitSlp::EMPTY
                } else if k > ln {
                    panic!("drop_bits({}) > {}", k, ln);
                } else {
                    BitSlp::inline(bits << k, (ln - k) as u8)
                }
            }
            BitView::Zeros(n) => {
                if k == n {
                    BitSlp::EMPTY
                } else if k > n {
                    panic!("drop_bits({}) > {}", k, n);
                } else {
                    let rem = n - k;
                    if rem <= INLINE_MAX_LEN {
                        BitSlp::inline(0, rem as u8)
                    } else {
                        BitSlp::zeros(rem)
                    }
                }
            }
            BitView::Node(node) => {
                let ln = node.length;
                if k == ln {
                    return BitSlp::EMPTY;
                }
                if k > ln {
                    panic!("drop_bits({}) > {}", k, ln);
                }
                let rem = ln - k;
                if rem <= INLINE_MAX_LEN {
                    return BitSlp::inline(extract_inline_range(node, k, rem as u8), rem as u8);
                }
                if k >= ln - node.trail_zeros() {
                    return BitSlp::zeros(rem);
                }
                let arc = s.clone_arc();
                let dn = self.drop_node(&arc, k);
                self.wrap_node(dn)
            }
        }
    }

    #[inline]
    pub fn take_bits(&mut self, s: &BitSlp, k: u64) -> BitSlp {
        self.ops += 1;
        if k == 0 {
            return BitSlp::EMPTY;
        }
        match s.view() {
            BitView::Empty => BitSlp::EMPTY,
            BitView::Inline { bits, len } => {
                let ln = len as u64;
                if k >= ln {
                    BitSlp::inline(bits, len)
                } else {
                    let mask = !0u64 << (64 - k);
                    BitSlp::inline(bits & mask, k as u8)
                }
            }
            BitView::Zeros(n) => {
                let take = k.min(n);
                if take <= INLINE_MAX_LEN {
                    BitSlp::inline(0, take as u8)
                } else {
                    BitSlp::zeros(take)
                }
            }
            BitView::Node(node) => {
                let ln = node.length;
                if k >= ln {
                    return s.clone();
                }
                if k <= INLINE_MAX_LEN {
                    return BitSlp::inline(extract_inline_range(node, 0, k as u8), k as u8);
                }
                if k <= node.lead_zeros {
                    return BitSlp::zeros(k);
                }
                let arc = s.clone_arc();
                let tn = self.take_node(&arc, k);
                self.wrap_node(tn)
            }
        }
    }

    #[inline]
    pub fn strip_ones(&mut self, s: BitSlp) -> BitSlp {
        let to = s.trail_ones();
        if to == 0 {
            return s;
        }
        let keep = s.len() - to;
        self.take_bits(&s, keep)
    }

    #[inline]
    pub fn bit_at(&mut self, s: &BitSlp, idx: u64) -> u8 {
        self.ops += 1;
        match s.view() {
            BitView::Empty => panic!("bit_at on BIT_EMPTY"),
            BitView::Inline { bits, len } => {
                debug_assert!(idx < (len as u64));
                ((bits >> (63 - idx)) & 1) as u8
            }
            BitView::Zeros(n) => {
                debug_assert!(idx < n);
                0
            }
            BitView::Node(node) => {
                if idx < node.lead_zeros || idx >= node.length - node.trail_zeros() {
                    return 0;
                }
                if idx >= node.length - node.trail_ones() {
                    return 1;
                }
                let mut cur: &BitNode = node;
                let mut pos = idx;
                while cur.is_internal() {
                    self.ops += 1;
                    let (l, r) = cur.children();
                    if pos < l.length {
                        cur = l;
                    } else {
                        pos -= l.length;
                        cur = r;
                    }
                }
                match cur.leaf_bit {
                    0 | 5 => 0,
                    1 => 1,
                    4 => ((cur.chunk_bits() >> (63 - pos)) & 1) as u8,
                    _ => unreachable!(),
                }
            }
        }
    }

    #[inline]
    pub fn eq(&mut self, a: &BitSlp, b: &BitSlp) -> bool {
        self.ops += 1;
        if a.0 == b.0 {
            return true;
        }
        if a.0 != 0 && b.0 != 0 && (a.0 & 3) == 0 && (b.0 & 3) == 0 {
            let na = a.clone_arc();
            let nb = b.clone_arc();
            self.eq_nodes(&na, &nb, None)
        } else {
            false
        }
    }

    fn eq_nodes(
        &mut self,
        na: &Arc<BitNode>,
        nb: &Arc<BitNode>,
        mut seen: Option<&mut HashSet<(usize, usize)>>,
    ) -> bool {
        self.ops += 1;
        if Arc::ptr_eq(na, nb) {
            return true;
        }
        if na.length != nb.length
            || na.lead_zeros != nb.lead_zeros
            || na.trail_run != nb.trail_run
            || na.last_bit != nb.last_bit
        {
            return false;
        }
        if na.lead_zeros == na.length || (na.last_bit == 1 && na.trail_run == na.length) {
            return true;
        }
        if na.h1 != nb.h1 || na.h2 != nb.h2 {
            return false;
        }
        if na.length <= 64 {
            let ba = extract_inline_range(na, 0, na.length as u8);
            let bb = extract_inline_range(nb, 0, nb.length as u8);
            return ba == bb;
        }
        let ia = Arc::as_ptr(na) as usize;
        let ib = Arc::as_ptr(nb) as usize;
        let pair = if ia < ib { (ia, ib) } else { (ib, ia) };
        let mut local_seen: HashSet<(usize, usize)>;
        let seen_ref = match seen.as_deref_mut() {
            Some(s) => s,
            None => {
                local_seen = HashSet::new();
                &mut local_seen
            }
        };
        if seen_ref.contains(&pair) {
            return true;
        }
        self.eq_det_calls += 1;
        let (al, _) = na.children();
        let (bl, _) = nb.children();
        let m = al.length.min(bl.length);
        let ta = self.take_node(na, m);
        let tb = self.take_node(nb, m);
        if !self.eq_nodes(&ta, &tb, Some(seen_ref)) {
            return false;
        }
        let da = self.drop_node(na, m);
        let db = self.drop_node(nb, m);
        let ok = self.eq_nodes(&da, &db, Some(seen_ref));
        if ok {
            seen_ref.insert(pair);
        }
        ok
    }

    pub fn lcp(&mut self, a: &BitSlp, b: &BitSlp) -> u64 {
        self.ops += 1;
        self.lcp_calls += 1;
        match (a.view(), b.view()) {
            (BitView::Empty, _) | (_, BitView::Empty) => 0,
            (BitView::Inline { bits: b1, len: l1 }, BitView::Inline { bits: b2, len: l2 }) => {
                ((b1 ^ b2).leading_zeros() as u64).min(l1.min(l2) as u64)
            }
            (BitView::Zeros(n1), BitView::Zeros(n2)) => n1.min(n2),
            (BitView::Zeros(n), _) => b.lead_zeros().min(n),
            (_, BitView::Zeros(n)) => a.lead_zeros().min(n),
            (BitView::Inline { bits: b1, len: l1 }, BitView::Node(nb))
            | (BitView::Node(nb), BitView::Inline { bits: b1, len: l1 }) => {
                let b2 = extract_inline_range(nb, 0, l1);
                ((b1 ^ b2).leading_zeros() as u64).min(l1 as u64)
            }
            (BitView::Node(na_ref), BitView::Node(nb_ref)) => {
                if std::ptr::eq(na_ref, nb_ref) {
                    return na_ref.length;
                }
                let na = a.clone_arc();
                let nb = b.clone_arc();
                let la = na.length;
                let lb = nb.length;
                let ml = la.min(lb);
                if la == lb && self.eq_nodes(&na, &nb, None) {
                    return ml;
                }
                if la < lb {
                    let tb = self.take_node(&nb, la);
                    if self.eq_nodes(&na, &tb, None) {
                        return ml;
                    }
                } else if lb < la {
                    let ta = self.take_node(&na, lb);
                    if self.eq_nodes(&ta, &nb, None) {
                        return ml;
                    }
                }
                let lza = na.lead_zeros;
                let lzb = nb.lead_zeros;
                let lo0 = lza.min(lzb);
                if lza != lzb {
                    return lo0;
                }
                let mut lo = lo0.max(1);
                let mut hi = ml;
                while lo + 1 < hi {
                    self.ops += 1;
                    let mid = lo + ((hi - lo) >> 1);
                    let ta = self.take_bits(a, mid);
                    let tb = self.take_bits(b, mid);
                    if self.eq(&ta, &tb) {
                        lo = mid;
                    } else {
                        hi = mid;
                    }
                }
                lo
            }
        }
    }

    /// Exact total order on canonical complemented dyadic points `Psi(s, stk · 1^∞) ∈ Q_{>0}`.
    #[inline]
    pub fn cmp_point(&mut self, a: &LSDyadicPoint, b: &LSDyadicPoint) -> Ordering {
        if a.slot != b.slot {
            return a.slot.cmp(&b.slot);
        }
        if a.bits.0 == b.bits.0 {
            return Ordering::Equal;
        }
        match (a.bits.view(), b.bits.view()) {
            (BitView::Empty, BitView::Empty) => return Ordering::Equal,
            (BitView::Empty, _) => return Ordering::Greater,
            (_, BitView::Empty) => return Ordering::Less,
            (BitView::Inline { bits: ba, len: la }, BitView::Inline { bits: bb, len: lb }) => {
                let ml = la.min(lb) as u32;
                let diff = ba ^ bb;
                if diff.leading_zeros() >= ml {
                    return lb.cmp(&la); // shorter prefix is GREATER in `stk · 1^∞`
                }
                return ba.cmp(&bb);
            }
            (BitView::Zeros(na), BitView::Zeros(nb)) => return nb.cmp(&na),
            _ => {}
        }
        if self.eq(&a.bits, &b.bits) {
            return Ordering::Equal;
        }
        let la = a.bits.len();
        let lb = b.bits.len();
        let k = self.lcp(&a.bits, &b.bits);
        if k == la {
            // `a.bits` is a strict prefix of canonical `b.bits` -> `a · 1^∞ > b · 1^∞`
            return Ordering::Greater;
        }
        if k == lb {
            // `b.bits` is a strict prefix of canonical `a.bits` -> `a · 1^∞ < b · 1^∞`
            return Ordering::Less;
        }
        self.bit_at(&a.bits, k).cmp(&self.bit_at(&b.bits, k))
    }

    pub fn to_string(&self, s: &BitSlp) -> String {
        match s.view() {
            BitView::Empty => String::new(),
            BitView::Inline { bits, len } => {
                let mut out = String::with_capacity(len as usize);
                for i in 0..(len as u64) {
                    out.push(if ((bits >> (63 - i)) & 1) == 0 {
                        '0'
                    } else {
                        '1'
                    });
                }
                out
            }
            BitView::Zeros(n) => "0".repeat(n.min(1 << 20) as usize),
            BitView::Node(node) => {
                let mut out = String::with_capacity(node.length.min(1 << 20) as usize);
                let mut stk: Vec<&BitNode> = vec![node];
                while let Some(c) = stk.pop() {
                    match c.leaf_bit {
                        0 => out.push('0'),
                        1 => out.push('1'),
                        5 => {
                            for _ in 0..64 {
                                out.push('0');
                            }
                        }
                        4 => {
                            let bits = c.chunk_bits();
                            for i in 0..c.length {
                                out.push(if ((bits >> (63 - i)) & 1) == 0 {
                                    '0'
                                } else {
                                    '1'
                                });
                            }
                        }
                        _ => {
                            let (l, r) = c.children();
                            stk.push(r.as_ref());
                            stk.push(l.as_ref());
                        }
                    }
                }
                out
            }
        }
    }

    pub fn from_str(&mut self, text: &str) -> BitSlp {
        let bytes = text.as_bytes();
        if bytes.is_empty() {
            return BitSlp::EMPTY;
        }
        if (bytes.len() as u64) <= INLINE_MAX_LEN {
            let mut bits = 0u64;
            for (i, &ch) in bytes.iter().enumerate() {
                if ch == b'1' {
                    bits |= 1u64 << (63 - i);
                }
            }
            return BitSlp::inline(bits, bytes.len() as u8);
        }
        if bytes.iter().all(|&c| c == b'0') {
            return BitSlp::zeros(bytes.len() as u64);
        }
        let mut res = BitSlp::EMPTY;
        let mut idx = 0usize;
        while idx < bytes.len() {
            let chunk = (bytes.len() - idx).min(INLINE_MAX_LEN as usize);
            let mut bits = 0u64;
            for i in 0..chunk {
                if bytes[idx + i] == b'1' {
                    bits |= 1u64 << (63 - i);
                }
            }
            res = self.cat(res, BitSlp::inline(bits, chunk as u8));
            idx += chunk;
        }
        res
    }
}
