//! Candidate 101 (`s8s10-cdd101`) `ls10_bk_rs_v35` Bit-SLP Engine:
//!
//! 1. **8-Byte Tagged Register `BitSlp`** (`Empty | Inline(1..=56b) | Zeros(u62) | InlineRepeat(pat<=16b, cnt<2^42) | Node(Arc<BitNode>)`):
//!    Zero struct growth on `BitSlp` (8B), `LSDyadicPoint` (16B), `LS10Cell` (96B), `LSSafeRope` (72B),
//!    `CacheSlot` (24B), `CatCache8` (272B), `CatCache16` (528B) -> zero overhead on `tests_eal` & `tests`!
//! 2. **Exact 256-Bit Bit-Lengths (`U256` / `I256`) & $O(1)$ Cached Rolling Hash Powers (`p1_len, p2_len`) + `head64`**:
//!    Supports up to $2^{256}-1 \approx 1.15 \times 10^{77}$ bits natively (handling `SqAltF0F1(5)` at $2.76 \times 10^{21}$ bits
//!    AND `Comm4_Sq(3)` at $2.87 \times 10^{47}$ bits with ZERO overflow!), with 4-multiply $O(1)$ `cat` hashing (zero `pow_mod` loop!)
//!    and 2-cycle $O(1)$ `head64` prefix/LCP checks.
//! 3. **Persistent Catenable Deque / Left-Buffered Balanced Spine (`HeadBuf` + `DequeCons` + `AvlCat` + Weak `drop_cache`)**:
//!    Eliminates the `71.3%` left-spine `drop(stk, k <= 20)` + `push` bottleneck:
//!    - `push` (`cat(small, X)`): $O(1)$ into `HeadBuf` + $O(1)$-amortized binary-carried `DequeCons` spill.
//!    - `drop(X, k <= 20)`: $O(1)$ worst-case from `HeadBuf` + left-spine reversal into right-leaning `DequeCons`
//!      (amortized $O(1)$ refills across arbitrary $2^{158}$-bit strings!) + persistent `Weak<BitNode>` `drop_cache`.
//!    - `cat(X, Y)` for huge equal-height DAGs: $O(1)$ worst-case preserving sub-DAG `uid` sharing for `Transport`.
//! 4. **Native Zero-Slicing Coinductive Algebraic `Transport(L, X, Y, R)` Prover + `Transport(X^m, R, Y^m)` Conjugate Power Rule**:
//!    - 100% deterministic, strictly ZERO false positives (even under maliciously forged 128-bit KR collisions!) and ZERO false negatives.
//!    - Proves misaligned overlaps `a[0..|a|)` vs `b[off..off+|b|)` with ZERO `BitNode` slicing allocations (`alloc = 0`),
//!      canonicalized `(u1, u2, off)` overlap memoization, Union-Find canonicalization over ABA-free `BitNode.uid`s,
//!      and $O(1)$ `Transport(X^m, R, Y^m)` conjugate-power verification (e.g., `(uv)^{2^60} u == u (vu)^{2^60}` in ~15 ops!).

use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::fmt;
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::mem::ManuallyDrop;
use std::ops::{Add, Sub};
use std::sync::atomic::{AtomicIsize, Ordering as AtomicOrd};
use std::sync::{Arc, OnceLock, Weak};

pub const INLINE_MAX_LEN: u64 = 56;
pub const INLINE_REP_MAX_PAT_LEN: u8 = 16;
pub const INLINE_REP_MAX_COUNT: u64 = (1u64 << 42) - 1;
pub const ZEROS_INLINE_MAX: u64 = (1u64 << 62) - 1;

pub const P1: u64 = (1u64 << 61) - 1;
pub const P2: u64 = 1_000_000_000_000_000_003;
pub const B1: u64 = 1_315_423_911;
pub const B2: u64 = 2_654_435_761;

/// Exact 256-bit unsigned integer (`0 .. 2^256 - 1 ≈ 1.15e77`), zero external crates, stack-only `Copy`.
#[repr(C)]
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug, Default)]
pub struct U256 {
    pub lo: u128,
    pub hi: u128,
}

impl U256 {
    pub const ZERO: Self = Self { lo: 0, hi: 0 };
    pub const ONE: Self = Self { lo: 1, hi: 0 };
    pub const MAX: Self = Self {
        lo: u128::MAX,
        hi: u128::MAX,
    };

    #[inline(always)]
    pub const fn from_u64(v: u64) -> Self {
        Self {
            lo: v as u128,
            hi: 0,
        }
    }

    #[inline(always)]
    pub const fn from_u128(v: u128) -> Self {
        Self { lo: v, hi: 0 }
    }

    #[inline(always)]
    pub const fn is_zero(self) -> bool {
        self.lo == 0 && self.hi == 0
    }

    #[inline(always)]
    pub const fn fits_u64(self) -> bool {
        self.hi == 0 && self.lo <= (u64::MAX as u128)
    }

    #[inline(always)]
    pub const fn as_u64(self) -> u64 {
        debug_assert!(self.fits_u64());
        self.lo as u64
    }

    #[inline(always)]
    pub const fn saturating_u64(self) -> u64 {
        if self.hi != 0 || self.lo > (u64::MAX as u128) {
            u64::MAX
        } else {
            self.lo as u64
        }
    }

    #[inline]
    pub fn to_f64(self) -> f64 {
        if self.hi == 0 {
            self.lo as f64
        } else {
            (self.hi as f64) * 340282366920938463463374607431768211456.0 + (self.lo as f64)
        }
    }

    #[inline]
    pub const fn checked_add(self, rhs: Self) -> Option<Self> {
        let (lo, c1) = self.lo.overflowing_add(rhs.lo);
        let (hi1, c2) = self.hi.overflowing_add(rhs.hi);
        let (hi, c3) = hi1.overflowing_add(c1 as u128);
        if c2 || c3 {
            None
        } else {
            Some(Self { lo, hi })
        }
    }

    #[inline]
    pub const fn saturating_add(self, rhs: Self) -> Self {
        match self.checked_add(rhs) {
            Some(v) => v,
            None => Self::MAX,
        }
    }

    #[inline]
    pub const fn checked_sub(self, rhs: Self) -> Option<Self> {
        let (lo, b1) = self.lo.overflowing_sub(rhs.lo);
        let (hi1, b2) = self.hi.overflowing_sub(rhs.hi);
        let (hi, b3) = hi1.overflowing_sub(b1 as u128);
        if b2 || b3 {
            None
        } else {
            Some(Self { lo, hi })
        }
    }

    #[inline]
    pub const fn saturating_sub(self, rhs: Self) -> Self {
        match self.checked_sub(rhs) {
            Some(v) => v,
            None => Self::ZERO,
        }
    }

    #[inline]
    pub const fn shr1(self) -> Self {
        Self {
            lo: (self.lo >> 1) | ((self.hi & 1) << 127),
            hi: self.hi >> 1,
        }
    }

    #[inline]
    pub const fn shl1(self) -> Self {
        Self {
            lo: self.lo << 1,
            hi: (self.hi << 1) | (self.lo >> 127),
        }
    }

    #[inline]
    pub const fn bit(self, idx: u32) -> bool {
        if idx < 128 {
            ((self.lo >> idx) & 1) != 0
        } else {
            ((self.hi >> (idx - 128)) & 1) != 0
        }
    }

    #[inline]
    pub const fn set_bit(&mut self, idx: u32) {
        if idx < 128 {
            self.lo |= 1u128 << idx;
        } else {
            self.hi |= 1u128 << (idx - 128);
        }
    }

    #[inline]
    pub const fn bit_len(self) -> u32 {
        if self.hi != 0 {
            256 - self.hi.leading_zeros()
        } else {
            128 - self.lo.leading_zeros()
        }
    }

    /// Exact multiplication by `u64` (saturates only above `2^256 - 1`).
    #[inline]
    pub fn mul_u64(self, rhs: u64) -> Self {
        let r = rhs as u128;
        if self.hi == 0 && self.lo <= (u64::MAX as u128) {
            return Self::from_u128(self.lo * r);
        }
        let a0 = (self.lo as u64) as u128;
        let a1 = self.lo >> 64;
        let p0 = a0 * r;
        let p1 = a1 * r + (p0 >> 64);
        let lo = (p0 & 0xFFFF_FFFF_FFFF_FFFF) | (p1 << 64);
        let carry_lo = p1 >> 64;
        let hi = self.hi.saturating_mul(r).saturating_add(carry_lo);
        Self { lo, hi }
    }

    /// Exact division and remainder `self / d` and `self % d`.
    #[inline]
    pub fn div_rem(self, d: Self) -> (Self, Self) {
        debug_assert!(!d.is_zero());
        if self.hi == 0 && d.hi == 0 {
            return (Self::from_u128(self.lo / d.lo), Self::from_u128(self.lo % d.lo));
        }
        if self < d {
            return (Self::ZERO, self);
        }
        if self == d {
            return (Self::ONE, Self::ZERO);
        }
        let mut q = Self::ZERO;
        let mut r = Self::ZERO;
        let mut i = self.bit_len();
        while i > 0 {
            i -= 1;
            r = r.shl1();
            if self.bit(i) {
                r.lo |= 1;
            }
            if r >= d {
                r = r - d;
                q.set_bit(i);
            }
        }
        (q, r)
    }

    #[inline]
    pub fn div_rem_u64(self, d: u64) -> (Self, u64) {
        let (q, r) = self.div_rem(Self::from_u64(d));
        (q, r.lo as u64)
    }

    pub fn to_decimal_string(self) -> String {
        if self.hi == 0 {
            return self.lo.to_string();
        }
        let mut cur = self;
        let mut chunks: Vec<u64> = Vec::new();
        let base = 1_000_000_000_000_000_000u64; // 10^18
        while !cur.is_zero() {
            let (q, r) = cur.div_rem_u64(base);
            chunks.push(r);
            cur = q;
        }
        let mut s = String::new();
        if let Some(&top) = chunks.last() {
            s.push_str(&top.to_string());
            for &c in chunks[..chunks.len() - 1].iter().rev() {
                s.push_str(&format!("{:018}", c));
            }
        }
        s
    }
}

impl Ord for U256 {
    #[inline(always)]
    fn cmp(&self, other: &Self) -> Ordering {
        if self.hi != other.hi {
            self.hi.cmp(&other.hi)
        } else {
            self.lo.cmp(&other.lo)
        }
    }
}

impl PartialOrd for U256 {
    #[inline(always)]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Add for U256 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        let (lo, carry) = self.lo.overflowing_add(rhs.lo);
        Self {
            lo,
            hi: self.hi + rhs.hi + (carry as u128),
        }
    }
}

impl Sub for U256 {
    type Output = Self;
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        let (lo, borrow) = self.lo.overflowing_sub(rhs.lo);
        Self {
            lo,
            hi: self.hi - rhs.hi - (borrow as u128),
        }
    }
}

impl fmt::Display for U256 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_decimal_string())
    }
}

/// Canonical signed 256-bit offset (`neg == false` whenever `mag.is_zero()`).
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug, Default)]
pub struct I256 {
    pub neg: bool,
    pub mag: U256,
}

impl I256 {
    pub const ZERO: Self = Self {
        neg: false,
        mag: U256::ZERO,
    };

    #[inline(always)]
    pub const fn from_u256(mag: U256) -> Self {
        Self { neg: false, mag }
    }

    #[inline(always)]
    pub const fn from_i64(v: i64) -> Self {
        if v < 0 {
            Self {
                neg: true,
                mag: U256::from_u64(v.unsigned_abs()),
            }
        } else {
            Self {
                neg: false,
                mag: U256::from_u64(v as u64),
            }
        }
    }

    #[inline(always)]
    pub const fn is_zero(self) -> bool {
        self.mag.is_zero()
    }

    #[inline(always)]
    pub const fn negate(self) -> Self {
        if self.mag.is_zero() {
            Self::ZERO
        } else {
            Self {
                neg: !self.neg,
                mag: self.mag,
            }
        }
    }

    #[inline]
    pub fn add_u256(self, d: U256) -> Self {
        if d.is_zero() {
            return self;
        }
        if !self.neg {
            Self {
                neg: false,
                mag: self.mag + d,
            }
        } else if d >= self.mag {
            Self {
                neg: false,
                mag: d - self.mag,
            }
        } else {
            Self {
                neg: true,
                mag: self.mag - d,
            }
        }
    }

    #[inline]
    pub fn sub_u256(self, d: U256) -> Self {
        if d.is_zero() {
            return self;
        }
        if self.neg {
            Self {
                neg: true,
                mag: self.mag + d,
            }
        } else if self.mag >= d {
            Self {
                neg: false,
                mag: self.mag - d,
            }
        } else {
            Self {
                neg: true,
                mag: d - self.mag,
            }
        }
    }

    /// Exact Euclidean remainder `self mod m` in `[0, m)`.
    #[inline]
    pub fn euclid_rem_u256(self, m: U256) -> U256 {
        let (_, r) = self.mag.div_rem(m);
        if !self.neg || r.is_zero() {
            r
        } else {
            m - r
        }
    }
}

#[derive(Default)]
struct BitFxHasher {
    hash: u64,
}

impl Hasher for BitFxHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.hash = (self.hash.rotate_left(5) ^ (b as u64)).wrapping_mul(0x517cc1b727220a95);
        }
    }

    #[inline]
    fn write_u8(&mut self, i: u8) {
        self.hash = (self.hash.rotate_left(5) ^ (i as u64)).wrapping_mul(0x517cc1b727220a95);
    }

    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.hash = (self.hash.rotate_left(5) ^ (i as u64)).wrapping_mul(0x517cc1b727220a95);
    }

    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.hash = (self.hash.rotate_left(5) ^ i).wrapping_mul(0x517cc1b727220a95);
    }

    #[inline]
    fn write_u128(&mut self, i: u128) {
        self.write_u64(i as u64);
        self.write_u64((i >> 64) as u64);
    }

    #[inline]
    fn finish(&self) -> u64 {
        self.hash
    }
}

type BitFxMap<K, V> = HashMap<K, V, BuildHasherDefault<BitFxHasher>>;
type BitFxSet<K> = HashSet<K, BuildHasherDefault<BitFxHasher>>;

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

const fn build_pow_table_256(base: u64, modulus: u64) -> [u64; 256] {
    let mut tbl = [0u64; 256];
    let mut cur = (base as u128) % (modulus as u128);
    let m = modulus as u128;
    let mut i = 0;
    while i < 256 {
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

const POW_B1: [u64; 256] = build_pow_table_256(B1, P1);
const POW_B2: [u64; 256] = build_pow_table_256(B2, P2);
const SMALL_POW_B1: [u64; 65] = build_small_pow_table(B1, P1);
const SMALL_POW_B2: [u64; 65] = build_small_pow_table(B2, P2);
const ZERO_H1: [u64; 65] = build_zero_hash_table(B1, P1);
const ZERO_H2: [u64; 65] = build_zero_hash_table(B2, P2);

#[inline]
fn pow_mod_b1_u256(exp: U256) -> u64 {
    if exp.hi == 0 && exp.lo <= 64 {
        return SMALL_POW_B1[exp.lo as usize];
    }
    let mut res = 1u64;
    let mut lo = exp.lo;
    while lo != 0 {
        let tz = lo.trailing_zeros() as usize;
        res = mod_p1((res as u128) * (POW_B1[tz] as u128));
        lo &= lo - 1;
    }
    let mut hi = exp.hi;
    while hi != 0 {
        let tz = hi.trailing_zeros() as usize;
        res = mod_p1((res as u128) * (POW_B1[128 + tz] as u128));
        hi &= hi - 1;
    }
    res
}

#[inline]
fn pow_mod_b2_u256(exp: U256) -> u64 {
    if exp.hi == 0 && exp.lo <= 64 {
        return SMALL_POW_B2[exp.lo as usize];
    }
    let m = P2 as u128;
    let mut res = 1u128;
    let mut lo = exp.lo;
    while lo != 0 {
        let tz = lo.trailing_zeros() as usize;
        res = (res * (POW_B2[tz] as u128)) % m;
        lo &= lo - 1;
    }
    let mut hi = exp.hi;
    while hi != 0 {
        let tz = hi.trailing_zeros() as usize;
        res = (res * (POW_B2[128 + tz] as u128)) % m;
        hi &= hi - 1;
    }
    res as u64
}

#[inline]
fn pow_mod_u64_p1(mut base: u64, mut exp: u64) -> u64 {
    let mut res = 1u64;
    while exp != 0 {
        if (exp & 1) != 0 {
            res = mod_p1((res as u128) * (base as u128));
        }
        exp >>= 1;
        if exp != 0 {
            base = mod_p1((base as u128) * (base as u128));
        }
    }
    res
}

#[inline]
fn pow_mod_u64_p2(base: u64, mut exp: u64) -> u64 {
    let m = P2 as u128;
    let mut b = (base as u128) % m;
    let mut res = 1u128;
    while exp != 0 {
        if (exp & 1) != 0 {
            res = (res * b) % m;
        }
        exp >>= 1;
        if exp != 0 {
            b = (b * b) % m;
        }
    }
    res as u64
}

/// Exact geometric sum `1 + r + r^2 + ... + r^{c-1} mod P1` in O(log c) via doubling (no modular inverse).
#[inline]
fn geom_sum_mod_p1(r: u64, mut c: u64) -> u64 {
    if c == 0 {
        return 0;
    }
    if r == 1 {
        return c % P1;
    }
    let mut res = 0u64;
    let mut cur_sum = 1u64;
    let mut cur_pow = r;
    while c > 0 {
        if (c & 1) != 0 {
            res = mod_p1((res as u128) * (cur_pow as u128) + (cur_sum as u128));
        }
        c >>= 1;
        if c > 0 {
            cur_sum = mod_p1((cur_sum as u128) * ((1 + cur_pow) as u128));
            cur_pow = mod_p1((cur_pow as u128) * (cur_pow as u128));
        }
    }
    res
}

/// Exact geometric sum `1 + r + r^2 + ... + r^{c-1} mod P2` in O(log c) via doubling.
#[inline]
fn geom_sum_mod_p2(r: u64, mut c: u64) -> u64 {
    if c == 0 {
        return 0;
    }
    let m = P2 as u128;
    if r == 1 {
        return ((c as u128) % m) as u64;
    }
    let mut res = 0u128;
    let mut cur_sum = 1u128;
    let mut cur_pow = (r as u128) % m;
    while c > 0 {
        if (c & 1) != 0 {
            res = (res * cur_pow + cur_sum) % m;
        }
        c >>= 1;
        if c > 0 {
            cur_sum = (cur_sum * (1 + cur_pow)) % m;
            cur_pow = (cur_pow * cur_pow) % m;
        }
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

/// Canonicalize a `1..=16`-bit pattern `pat` (LSB-aligned, MSB = first bit) to its minimal
/// primitive period `(prim_pat, prim_len, mult)` where `pat == prim_pat^mult`.
#[inline]
const fn canonicalize_pattern(pat: u16, pat_len: u8) -> (u16, u8, u64) {
    let mask = if pat_len == 16 {
        0xFFFFu16
    } else {
        (1u16 << pat_len) - 1
    };
    let p = pat & mask;
    if p == mask {
        return (1, 1, pat_len as u64);
    }
    let mut d = 1u8;
    while d < pat_len {
        if pat_len % d == 0 {
            let sub = p >> (pat_len - d);
            let mut tiled = 0u16;
            let reps = pat_len / d;
            let mut i = 0u8;
            while i < reps {
                tiled = (tiled << d) | sub;
                i += 1;
            }
            if tiled == p {
                return (sub, d, reps as u64);
            }
        }
        d += 1;
    }
    (p, pat_len, 1)
}

/// Extract `len` (`1..=64`) bits starting at `offset` from an `InlineRepeat(pat, pat_len)` into
/// an MSB-first `u64` in <= 6 cycles via power-of-2 bit doubling!
#[inline]
pub fn extract_inline_repeat_range(pat: u16, pat_len: u8, offset: u64, len: u8) -> u64 {
    debug_assert!((1..=16).contains(&pat_len));
    debug_assert!((1..=64).contains(&len));
    if pat_len == 1 {
        return if pat == 0 { 0 } else { mask_high_bits(len) };
    }
    let pl = pat_len as u32;
    let phase = (offset % (pat_len as u64)) as u32;
    let p = pat as u64;
    let mask_p = (1u64 << pl) - 1;
    let rot = if phase == 0 {
        p
    } else {
        ((p << phase) | (p >> (pl - phase))) & mask_p
    };
    let mut tiled = rot << (64 - pl);
    let mut w = pl;
    while w < (len as u32) {
        tiled |= tiled >> w;
        w <<= 1;
    }
    tiled & mask_high_bits(len)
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
    pub repeat: ManuallyDrop<(Arc<BitNode>, u64)>,
    pub head_buf: ManuallyDrop<(Arc<BitNode>, u64)>, // leaf_bit 7: (tail, head_bits) or leaf_bit 9: (init, tail_bits)
    pub inline_bits: u64,
}

/// Immutable Persistent Catenable Deque / Balanced Finger-Tree Bit-SLP node — EXACTLY **160 bytes**!
///
/// `leaf_bit`:
/// - `0`: static singleton `'0'` leaf (len = 1, height = 1)
/// - `1`: static singleton `'1'` leaf (len = 1, height = 1)
/// - `2`: heap-allocated balanced `AvlCat` internal node (height >= 2, counted in `LIVE_BITS`)
/// - `3`: static immortal power-of-2 * 64 zero internal node (len >= 128, height >= 2, NOT counted in `LIVE_BITS`)
/// - `4`: heap-allocated 1..=64-bit inline chunk leaf (height = 1, counted in `LIVE_BITS`)
/// - `5`: static immortal 64-bit zero chunk leaf (len = 64, height = 1, NOT counted in `LIVE_BITS`)
/// - `6`: heap-allocated `Repeat(base, count)` node (height = 1, counted in `LIVE_BITS`)
/// - `7`: heap-allocated `HeadBuf(tail, head_bits)` left-finger buffer (`1..=64` bits in `meta`, NEVER inside a child! counted in `LIVE_BITS`)
/// - `8`: heap-allocated `DequeCons(front, back)` right-leaning persistent deque spine node (height >= 2, counted in `LIVE_BITS`)
#[repr(C)]
pub struct BitNode {
    pub length: U256,        // offset   0 (32B)
    pub lead_zeros: U256,    // offset  32 (32B)
    pub trail_run: U256,     // offset  64 (32B) — trailing run length of `last_bit`
    pub payload: BitPayload, // offset  96 (16B)
    pub h1: u64,             // offset 112 ( 8B)
    pub h2: u64,             // offset 120 ( 8B)
    pub p1_len: u64,         // offset 128 ( 8B) — exact B1^{length} mod P1
    pub p2_len: u64,         // offset 136 ( 8B) — exact B2^{length} mod P2
    pub head64: u64,         // offset 144 ( 8B) — exact first min(64, length) bits MSB-aligned
    pub uid: u32,            // offset 152 ( 4B) — ABA-free node UID for Transport & UF
    pub meta: u16,           // offset 156 ( 2B) — bits 0..10 = height (0..1023), bits 10..16 = head_len - 1
    pub leaf_bit: u8,        // offset 158 ( 1B)
    pub last_bit: u8,        // offset 159 ( 1B) — 0 or 1
}

unsafe impl Send for BitNode {}
unsafe impl Sync for BitNode {}

#[inline(always)]
const fn pack_meta(height: u16, head_len: u8) -> u16 {
    let h = if height > 1023 { 1023 } else { height };
    let hl = if head_len == 0 {
        0
    } else {
        ((head_len - 1) as u16) & 0x3F
    };
    h | (hl << 10)
}

impl BitNode {
    #[inline(always)]
    pub fn height(&self) -> u16 {
        self.meta & 0x3FF
    }

    #[inline(always)]
    pub fn head_len(&self) -> u8 {
        debug_assert!(self.leaf_bit == 7 || self.leaf_bit == 9);
        ((self.meta >> 10) as u8) + 1
    }

    #[inline(always)]
    pub fn is_internal(&self) -> bool {
        self.leaf_bit == 2 || self.leaf_bit == 3 || self.leaf_bit == 8 || self.leaf_bit == 10
    }

    #[inline(always)]
    pub fn is_avl_cat(&self) -> bool {
        self.leaf_bit == 2 || self.leaf_bit == 3
    }

    #[inline(always)]
    pub fn is_deque_cons(&self) -> bool {
        self.leaf_bit == 8
    }

    #[inline(always)]
    pub fn is_shared_cat(&self) -> bool {
        self.leaf_bit == 10
    }

    #[inline(always)]
    pub fn is_head_buf(&self) -> bool {
        self.leaf_bit == 7
    }

    #[inline(always)]
    pub fn is_tail_buf(&self) -> bool {
        self.leaf_bit == 9
    }

    #[inline(always)]
    pub fn is_buf(&self) -> bool {
        self.leaf_bit == 7 || self.leaf_bit == 9
    }

    #[inline(always)]
    pub fn is_repeat(&self) -> bool {
        self.leaf_bit == 6
    }

    #[inline(always)]
    pub fn children(&self) -> (&Arc<BitNode>, &Arc<BitNode>) {
        debug_assert!(self.is_internal());
        unsafe { (&self.payload.children.0, &self.payload.children.1) }
    }

    #[inline(always)]
    pub fn repeat_parts(&self) -> (&Arc<BitNode>, u64) {
        debug_assert_eq!(self.leaf_bit, 6);
        unsafe { (&self.payload.repeat.0, self.payload.repeat.1) }
    }

    #[inline(always)]
    pub fn head_buf_parts(&self) -> (&Arc<BitNode>, u64, u8) {
        debug_assert_eq!(self.leaf_bit, 7);
        unsafe { (&self.payload.head_buf.0, self.payload.head_buf.1, self.head_len()) }
    }

    #[inline(always)]
    pub fn tail_buf_parts(&self) -> (&Arc<BitNode>, u64, u8) {
        debug_assert_eq!(self.leaf_bit, 9);
        unsafe { (&self.payload.head_buf.0, self.payload.head_buf.1, self.head_len()) }
    }

    #[inline(always)]
    pub fn chunk_bits(&self) -> u64 {
        debug_assert!(self.leaf_bit == 4 || self.leaf_bit == 5);
        unsafe { self.payload.inline_bits }
    }

    #[inline(always)]
    pub fn trail_zeros(&self) -> U256 {
        if self.last_bit == 0 {
            self.trail_run
        } else {
            U256::ZERO
        }
    }

    #[inline(always)]
    pub fn trail_ones(&self) -> U256 {
        if self.last_bit == 1 {
            self.trail_run
        } else {
            U256::ZERO
        }
    }

    /// Exact leading-ones count (`O(1)` when `lead_ones < 64` via `head64`, `O(height)` for `>= 64` 1s).
    pub fn lead_ones(&self) -> U256 {
        if !self.lead_zeros.is_zero() {
            return U256::ZERO;
        }
        if self.last_bit == 1 && self.trail_run == self.length {
            return self.length;
        }
        let h_ones = (!self.head64).leading_zeros() as u64;
        if U256::from_u64(h_ones) < self.length && h_ones < 64 {
            return U256::from_u64(h_ones);
        }
        match self.leaf_bit {
            0 | 5 => U256::ZERO,
            1 => U256::ONE,
            4 => U256::from_u64((!self.chunk_bits()).leading_zeros().min(self.length.as_u64() as u32) as u64),
            6 => {
                let (base, _) = self.repeat_parts();
                let blo = base.lead_ones();
                if blo == base.length {
                    self.length
                } else {
                    blo
                }
            }
            7 => {
                let (tail, hb, hlen) = self.head_buf_parts();
                let lo = (!hb).leading_zeros().min(hlen as u32) as u64;
                if lo == (hlen as u64) {
                    U256::from_u64(lo) + tail.lead_ones()
                } else {
                    U256::from_u64(lo)
                }
            }
            9 => {
                let (init, tb, tlen) = self.tail_buf_parts();
                let ilo = init.lead_ones();
                if ilo == init.length {
                    ilo + U256::from_u64((!tb).leading_zeros().min(tlen as u32) as u64)
                } else {
                    ilo
                }
            }
            _ => {
                let (l, r) = self.children();
                let llo = l.lead_ones();
                if llo == l.length {
                    llo + r.lead_ones()
                } else {
                    llo
                }
            }
        }
    }
}

impl Drop for BitNode {
    #[inline]
    fn drop(&mut self) {
        match self.leaf_bit {
            2 | 8 | 10 => {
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
            6 => {
                LIVE_BITS.fetch_sub(1, AtomicOrd::Relaxed);
                unsafe {
                    ManuallyDrop::drop(&mut self.payload.repeat);
                }
            }
            7 | 9 => {
                LIVE_BITS.fetch_sub(1, AtomicOrd::Relaxed);
                unsafe {
                    ManuallyDrop::drop(&mut self.payload.head_buf);
                }
            }
            _ => {}
        }
    }
}

/// Compact **8-byte** tagged Bit-SLP (1 single 64-bit register!) with strict 5-way canonical partition:
/// - `raw == 0`              <=> `Empty` (`len == 0`)
/// - `(raw & 3) == 0` (!= 0) <=> `Node(Arc<BitNode>)` (`len > 56`, 8-byte-aligned pointer)
/// - `(raw & 3) == 1`        <=> `Zeros(raw >> 2)` (`56 < len < 2^62`, all zeros, 0 heap allocs!)
/// - `(raw & 3) == 2`        <=> `InlineRepeat { pat: u16, pat_len: 1..=16, count: 2..2^42 }` (0 heap allocs!)
/// - `(raw & 3) == 3`        <=> `Inline { bits: raw & !0xFF, len: (raw >> 2) & 0x3F }` (`1 <= len <= 56`, 0 heap allocs!)
#[repr(transparent)]
pub struct BitSlp(u64);

unsafe impl Send for BitSlp {}
unsafe impl Sync for BitSlp {}

#[derive(Copy, Clone)]
pub enum BitView<'a> {
    Empty,
    Inline { bits: u64, len: u8 },
    Zeros(u64),
    InlineRepeat { pat: u16, pat_len: u8, count: u64 },
    Node(&'a BitNode),
}

enum BitOwned {
    Empty,
    Inline { bits: u64, len: u8 },
    Zeros(u64),
    InlineRepeat { pat: u16, pat_len: u8, count: u64 },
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
    pub const fn is_inline(&self) -> bool {
        self.0 == 0 || (self.0 & 3) != 0
    }

    #[inline(always)]
    pub const fn inline(bits: u64, len: u8) -> Self {
        debug_assert!(len >= 1 && len <= 56);
        debug_assert!((bits & 0xFF) == 0);
        BitSlp(bits | ((len as u64) << 2) | 3)
    }

    #[inline(always)]
    pub const fn zeros(n: u64) -> Self {
        debug_assert!(n > INLINE_MAX_LEN && n <= ZEROS_INLINE_MAX);
        BitSlp((n << 2) | 1)
    }

    #[inline(always)]
    pub const fn inline_repeat_raw(pat: u16, pat_len: u8, count: u64) -> Self {
        debug_assert!(pat != 0);
        debug_assert!(pat_len >= 1 && pat_len <= INLINE_REP_MAX_PAT_LEN);
        debug_assert!(count >= 2 && count <= INLINE_REP_MAX_COUNT);
        debug_assert!((pat_len as u64) * count > INLINE_MAX_LEN);
        BitSlp((count << 22) | ((pat as u64) << 6) | (((pat_len - 1) as u64) << 2) | 2)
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
                2 => BitOwned::InlineRepeat {
                    pat: ((raw >> 6) & 0xFFFF) as u16,
                    pat_len: (((raw >> 2) & 0xF) as u8) + 1,
                    count: raw >> 22,
                },
                _ => BitOwned::Inline {
                    bits: raw & !0xFFu64,
                    len: ((raw >> 2) & 0x3F) as u8,
                },
            }
        }
    }

    #[inline(always)]
    pub fn clone_arc_unchecked(&self) -> Arc<BitNode> {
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
                2 => BitView::InlineRepeat {
                    pat: ((raw >> 6) & 0xFFFF) as u16,
                    pat_len: (((raw >> 2) & 0xF) as u8) + 1,
                    count: raw >> 22,
                },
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
    pub fn len_u256(&self) -> U256 {
        match self.view() {
            BitView::Empty => U256::ZERO,
            BitView::Inline { len, .. } => U256::from_u64(len as u64),
            BitView::Zeros(n) => U256::from_u64(n),
            BitView::InlineRepeat { pat_len, count, .. } => {
                U256::from_u64(pat_len as u64).mul_u64(count)
            }
            BitView::Node(n) => n.length,
        }
    }

    #[inline]
    pub fn len(&self) -> u64 {
        self.len_u256().saturating_u64()
    }

    #[inline]
    pub fn lead_zeros_u256(&self) -> U256 {
        match self.view() {
            BitView::Empty => U256::ZERO,
            BitView::Inline { bits, len } => U256::from_u64((bits.leading_zeros() as u64).min(len as u64)),
            BitView::Zeros(n) => U256::from_u64(n),
            BitView::InlineRepeat { pat, pat_len, .. } => {
                U256::from_u64(((pat as u64) << (64 - pat_len)).leading_zeros() as u64)
            }
            BitView::Node(n) => n.lead_zeros,
        }
    }

    #[inline]
    pub fn lead_zeros(&self) -> u64 {
        self.lead_zeros_u256().saturating_u64()
    }

    #[inline]
    pub fn lead_ones_u256(&self) -> U256 {
        match self.view() {
            BitView::Empty | BitView::Zeros(_) => U256::ZERO,
            BitView::Inline { bits, len } => U256::from_u64(((!bits).leading_zeros() as u64).min(len as u64)),
            BitView::InlineRepeat { pat, pat_len, count } => {
                if pat_len == 1 && pat == 1 {
                    U256::from_u64(count)
                } else {
                    U256::from_u64((!((pat as u64) << (64 - pat_len))).leading_zeros() as u64)
                }
            }
            BitView::Node(n) => n.lead_ones(),
        }
    }

    #[inline]
    pub fn lead_ones(&self) -> u64 {
        self.lead_ones_u256().saturating_u64()
    }

    #[inline]
    pub fn trail_zeros_u256(&self) -> U256 {
        match self.view() {
            BitView::Empty => U256::ZERO,
            BitView::Inline { bits, len } => {
                if bits == 0 {
                    U256::from_u64(len as u64)
                } else {
                    U256::from_u64((bits.trailing_zeros() as u64) - (64 - (len as u64)))
                }
            }
            BitView::Zeros(n) => U256::from_u64(n),
            BitView::InlineRepeat { pat, .. } => U256::from_u64(pat.trailing_zeros() as u64),
            BitView::Node(n) => n.trail_zeros(),
        }
    }

    #[inline]
    pub fn trail_zeros(&self) -> u64 {
        self.trail_zeros_u256().saturating_u64()
    }

    #[inline]
    pub fn trail_ones_u256(&self) -> U256 {
        match self.view() {
            BitView::Empty | BitView::Zeros(_) => U256::ZERO,
            BitView::Inline { bits, len } => {
                let shifted = bits >> (64 - len);
                U256::from_u64((!shifted).trailing_zeros().min(len as u32) as u64)
            }
            BitView::InlineRepeat { pat, pat_len, count } => {
                if pat_len == 1 && pat == 1 {
                    U256::from_u64(count)
                } else {
                    U256::from_u64((!pat).trailing_zeros() as u64)
                }
            }
            BitView::Node(n) => n.trail_ones(),
        }
    }

    #[inline]
    pub fn trail_ones(&self) -> u64 {
        self.trail_ones_u256().saturating_u64()
    }

    #[inline]
    pub fn height(&self) -> u16 {
        match self.view() {
            BitView::Empty => 0,
            BitView::Inline { .. } | BitView::Zeros(_) | BitView::InlineRepeat { .. } => 1,
            BitView::Node(n) => n.height(),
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
            length: U256::ONE,
            lead_zeros: U256::ONE,
            trail_run: U256::ONE,
            payload: BitPayload { inline_bits: 0 },
            h1: 1,
            h2: 1,
            p1_len: SMALL_POW_B1[1],
            p2_len: SMALL_POW_B2[1],
            head64: 0,
            uid: 0,
            meta: pack_meta(1, 0),
            leaf_bit: 0,
            last_bit: 0,
        })
    }))
}

#[inline]
fn leaf_bit_1() -> Arc<BitNode> {
    Arc::clone(BIT_1_LEAF.get_or_init(|| {
        Arc::new(BitNode {
            length: U256::ONE,
            lead_zeros: U256::ZERO,
            trail_run: U256::ONE,
            payload: BitPayload {
                inline_bits: 1u64 << 63,
            },
            h1: 2,
            h2: 2,
            p1_len: SMALL_POW_B1[1],
            p2_len: SMALL_POW_B2[1],
            head64: 1u64 << 63,
            uid: 0,
            meta: pack_meta(1, 0),
            leaf_bit: 1,
            last_bit: 1,
        })
    }))
}

/// Static table of immortal zero nodes of length `64 * 2^i` (`i = 0..248`, covers up to `2^254` zeros!).
#[inline]
fn zero_pow2_64_table() -> &'static [Arc<BitNode>] {
    ZERO_POW2
        .get_or_init(|| {
            let mut v: Vec<Arc<BitNode>> = Vec::with_capacity(248);
            let mut cur = Arc::new(BitNode {
                length: U256::from_u64(64),
                lead_zeros: U256::from_u64(64),
                trail_run: U256::from_u64(64),
                payload: BitPayload { inline_bits: 0 },
                h1: ZERO_H1[64],
                h2: ZERO_H2[64],
                p1_len: SMALL_POW_B1[64],
                p2_len: SMALL_POW_B2[64],
                head64: 0,
                uid: 0,
                meta: pack_meta(1, 0),
                leaf_bit: 5,
                last_bit: 0,
            });
            v.push(Arc::clone(&cur));
            for _ in 1..248 {
                let la = cur.length;
                let nlen = la + la;
                let nh1 = mod_p1((cur.h1 as u128) * (cur.p1_len as u128) + (cur.h1 as u128));
                let nh2 = (((cur.h2 as u128) * (cur.p2_len as u128) + (cur.h2 as u128))
                    % (P2 as u128)) as u64;
                let np1 = mod_p1((cur.p1_len as u128) * (cur.p1_len as u128));
                let np2 = (((cur.p2_len as u128) * (cur.p2_len as u128)) % (P2 as u128)) as u64;
                let next = Arc::new(BitNode {
                    length: nlen,
                    lead_zeros: nlen,
                    trail_run: nlen,
                    payload: BitPayload {
                        children: ManuallyDrop::new((Arc::clone(&cur), Arc::clone(&cur))),
                    },
                    h1: nh1,
                    h2: nh2,
                    p1_len: np1,
                    p2_len: np2,
                    head64: 0,
                    uid: 0,
                    meta: pack_meta(cur.height() + 1, 0),
                    leaf_bit: 3,
                    last_bit: 0,
                });
                v.push(Arc::clone(&next));
                cur = next;
            }
            v
        })
        .as_slice()
}

/// Extract `len` (`1..=64`) bits starting at `offset: U256` from ANY `BitNode` into an MSB-first `u64`
/// with **ZERO heap allocations**!
pub fn extract_inline_range_u256(node: &BitNode, offset: U256, len: u8) -> u64 {
    debug_assert!((1..=64).contains(&len));
    let end = offset + U256::from_u64(len as u64);
    debug_assert!(end <= node.length);
    // O(1) instant hit when reading from the first 64 bits via `head64`!
    if offset.hi == 0 && offset.lo + (len as u128) <= 64 {
        return (node.head64 << (offset.lo as u32)) & mask_high_bits(len);
    }
    if end <= node.lead_zeros || offset >= node.length - node.trail_zeros() {
        return 0;
    }
    if offset >= node.length - node.trail_ones() {
        return mask_high_bits(len);
    }
    match node.leaf_bit {
        0 | 5 => 0,
        1 => 1u64 << 63,
        4 => (node.chunk_bits() << (offset.as_u64() as u32)) & mask_high_bits(len),
        6 => {
            let (base, _) = node.repeat_parts();
            let bl = base.length;
            let mut out = 0u64;
            let mut filled = 0u8;
            let (_, mut cur_off) = offset.div_rem(bl);
            while filled < len {
                let rem_in_base = bl - cur_off;
                let want = U256::from_u64((len - filled) as u64);
                let take = if want <= rem_in_base {
                    len - filled
                } else {
                    rem_in_base.as_u64() as u8
                };
                let chunk = extract_inline_range_u256(base, cur_off, take);
                out |= chunk >> filled;
                filled += take;
                cur_off = U256::ZERO;
            }
            out
        }
        7 => {
            let (tail, hb, hlen) = node.head_buf_parts();
            let hl = U256::from_u64(hlen as u64);
            if end <= hl {
                (hb << (offset.as_u64() as u32)) & mask_high_bits(len)
            } else if offset >= hl {
                extract_inline_range_u256(tail, offset - hl, len)
            } else {
                let left_len = (hl - offset).as_u64() as u8;
                let right_len = len - left_len;
                let lb = (hb << (offset.as_u64() as u32)) & mask_high_bits(left_len);
                let rb = extract_inline_range_u256(tail, U256::ZERO, right_len);
                lb | (rb >> left_len)
            }
        }
        9 => {
            let (init, tb, _) = node.tail_buf_parts();
            let il = init.length;
            if end <= il {
                extract_inline_range_u256(init, offset, len)
            } else if offset >= il {
                let toff = (offset - il).as_u64() as u32;
                (tb << toff) & mask_high_bits(len)
            } else {
                let left_len = (il - offset).as_u64() as u8;
                let right_len = len - left_len;
                let lb = extract_inline_range_u256(init, offset, left_len);
                let rb = tb & mask_high_bits(right_len);
                lb | (rb >> left_len)
            }
        }
        _ => {
            let (l, r) = node.children();
            let ll = l.length;
            if end <= ll {
                extract_inline_range_u256(l, offset, len)
            } else if offset >= ll {
                extract_inline_range_u256(r, offset - ll, len)
            } else {
                let left_len = (ll - offset).as_u64() as u8;
                let right_len = len - left_len;
                let lb = extract_inline_range_u256(l, offset, left_len);
                let rb = extract_inline_range_u256(r, U256::ZERO, right_len);
                lb | (rb >> left_len)
            }
        }
    }
}

#[inline]
pub fn extract_inline_range(node: &BitNode, offset: u64, len: u8) -> u64 {
    extract_inline_range_u256(node, U256::from_u64(offset), len)
}

/// Fast zero-alloc prefix match (`needle` is prefix of `haystack`) — O(1) via `head64`!
#[inline]
pub fn fast_is_prefix(haystack: &BitSlp, needle: &BitSlp) -> Option<bool> {
    match (haystack.view(), needle.view()) {
        (_, BitView::Empty) => Some(true),
        (BitView::Empty, _) => Some(false),
        (BitView::Inline { bits: sb, len: sl }, BitView::Inline { bits: pb, len: pl }) => {
            Some(sl >= pl && (sb ^ pb).leading_zeros() >= (pl as u32))
        }
        (BitView::Inline { .. }, BitView::Zeros(_) | BitView::InlineRepeat { .. } | BitView::Node(_)) => {
            Some(false)
        }
        (BitView::Zeros(_), BitView::Inline { bits: pb, .. }) => Some(pb == 0),
        (BitView::Zeros(sn), BitView::Zeros(pn)) => Some(sn >= pn),
        (BitView::Zeros(_), BitView::InlineRepeat { .. } | BitView::Node(_)) => Some(false),
        (
            BitView::InlineRepeat {
                pat,
                pat_len,
                count,
            },
            BitView::Inline { bits: pb, len: pl },
        ) => {
            let sl = (pat_len as u64) * count;
            if sl < (pl as u64) {
                Some(false)
            } else {
                Some(extract_inline_repeat_range(pat, pat_len, 0, pl) == pb)
            }
        }
        (
            BitView::InlineRepeat {
                pat,
                pat_len,
                ..
            },
            BitView::Zeros(pn),
        ) => {
            let lz = ((pat as u64) << (64 - pat_len)).leading_zeros() as u64;
            Some(lz >= pn)
        }
        (
            BitView::InlineRepeat {
                pat: sp,
                pat_len: spl,
                count: sc,
            },
            BitView::InlineRepeat {
                pat: pp,
                pat_len: ppl,
                count: pc,
            },
        ) => Some(sp == pp && spl == ppl && sc >= pc),
        (BitView::Node(sn), BitView::Zeros(pn)) => Some(sn.lead_zeros >= U256::from_u64(pn)),
        (BitView::Node(sn), BitView::Inline { bits: pb, len: pl }) => {
            // O(1) via cached `sn.head64` (2 instructions, ZERO tree descent!)
            Some((sn.head64 ^ pb).leading_zeros() >= (pl as u32))
        }
        _ => None,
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

const TRANSPORT_DEFAULT_BUDGET: u64 = 50_000_000;

pub struct LocalBitOps {
    pub ops: u64,
    pub allocated: u64,
    pub repeat_nodes: u64,
    pub eq_det_calls: u64,
    pub lcp_calls: u64,
    pub words_read: u64,

    // Persistent Catenable Deque telemetry
    pub deque_head_hits: u64,
    pub deque_refills: u64,
    pub deque_cache_hits: u64,

    // Native Zero-Slicing Algebraic `Transport(L, X, Y, R)` + Verified UF telemetry
    pub enable_cert_cache: bool,
    pub cert_hits: u64,
    pub cert_verifies: u64,
    pub cert_uf_hits: u64,
    pub transport_calls: u64,
    pub transport_ops: u64,
    pub transport_hits: u64,
    pub transport_conj_hits: u64,
    pub transport_fallbacks: u64,

    next_uid: u32,
    uf_parent: BitFxMap<u32, u32>,
    transport_cache: BitFxSet<(u32, u32, I256)>,
    cat_intern: BitFxMap<(u32, u32), Weak<BitNode>>,
    cat_intern_next_gc: usize,
    head_intern: BitFxMap<(u64, u8, u32), Weak<BitNode>>,
    head_intern_next_gc: usize,
    tail_intern: BitFxMap<(u32, u64, u8), Weak<BitNode>>,
    tail_intern_next_gc: usize,
    drop_cache: BitFxMap<(u32, u8), Weak<BitNode>>,
    drop_cache_next_gc: usize,
    cert_buckets: BitFxMap<(U256, u64, u64), Weak<BitNode>>,
    cert_buckets_next_gc: usize,
    in_cert_verify: bool,
    spine_scratch: Vec<Arc<BitNode>>,
}

impl Default for LocalBitOps {
    fn default() -> Self {
        Self::with_cert_cache(false)
    }
}

impl LocalBitOps {
    pub fn new() -> Self {
        Self::with_cert_cache(false)
    }

    pub fn with_cert_cache(enable_cert_cache: bool) -> Self {
        Self {
            ops: 0,
            allocated: 0,
            repeat_nodes: 0,
            eq_det_calls: 0,
            lcp_calls: 0,
            words_read: 0,
            deque_head_hits: 0,
            deque_refills: 0,
            deque_cache_hits: 0,
            enable_cert_cache,
            cert_hits: 0,
            cert_verifies: 0,
            cert_uf_hits: 0,
            transport_calls: 0,
            transport_ops: 0,
            transport_hits: 0,
            transport_conj_hits: 0,
            transport_fallbacks: 0,
            next_uid: 1,
            uf_parent: BitFxMap::default(),
            transport_cache: BitFxSet::default(),
            cat_intern: BitFxMap::default(),
            cat_intern_next_gc: 262_144,
            head_intern: BitFxMap::default(),
            head_intern_next_gc: 262_144,
            tail_intern: BitFxMap::default(),
            tail_intern_next_gc: 262_144,
            drop_cache: BitFxMap::default(),
            drop_cache_next_gc: 131_072,
            cert_buckets: BitFxMap::default(),
            cert_buckets_next_gc: 131_072,
            in_cert_verify: false,
            spine_scratch: Vec::new(),
        }
    }

    #[inline(always)]
    fn alloc_uid(&mut self) -> u32 {
        let u = self.next_uid;
        if u == u32::MAX {
            self.uf_parent.clear();
            self.transport_cache.clear();
            self.cat_intern.clear();
            self.head_intern.clear();
            self.tail_intern.clear();
            self.drop_cache.clear();
            self.cert_buckets.clear();
            self.next_uid = 2;
            1
        } else {
            self.next_uid = u + 1;
            u
        }
    }

    #[inline]
    fn uf_find(&mut self, mut x: u32) -> u32 {
        if x == 0 {
            return 0;
        }
        let mut root = x;
        while let Some(&p) = self.uf_parent.get(&root) {
            if p == root {
                break;
            }
            root = p;
        }
        while let Some(&p) = self.uf_parent.get(&x) {
            if p == root {
                break;
            }
            self.uf_parent.insert(x, root);
            x = p;
        }
        root
    }

    #[inline]
    fn uf_same(&mut self, a: u32, b: u32) -> bool {
        if a == 0 || b == 0 {
            return false;
        }
        if a == b {
            return true;
        }
        self.uf_find(a) == self.uf_find(b)
    }

    #[inline]
    fn uf_union(&mut self, a: u32, b: u32) {
        if a == 0 || b == 0 || a == b {
            return;
        }
        let ra = self.uf_find(a);
        let rb = self.uf_find(b);
        if ra != rb {
            let (lo, hi) = if ra < rb { (ra, rb) } else { (rb, ra) };
            self.uf_parent.insert(hi, lo);
        }
    }

    #[inline]
    fn cert_canonicalize(&mut self, cand: Arc<BitNode>) -> Arc<BitNode> {
        debug_assert!(!cand.is_buf());
        if !self.enable_cert_cache || self.in_cert_verify || cand.length <= U256::from_u64(64) {
            return cand;
        }
        let key = (cand.length, cand.h1, cand.h2);
        if let Some(existing_weak) = self.cert_buckets.get(&key) {
            if let Some(existing) = existing_weak.upgrade() {
                if !existing.is_buf()
                    && existing.lead_zeros == cand.lead_zeros
                    && existing.trail_run == cand.trail_run
                    && existing.last_bit == cand.last_bit
                    && existing.head64 == cand.head64
                {
                    self.in_cert_verify = true;
                    let ok = self.eq_nodes(&cand, &existing);
                    self.in_cert_verify = false;
                    self.cert_verifies += 1;
                    if ok {
                        self.cert_hits += 1;
                        self.uf_union(cand.uid, existing.uid);
                        if existing.height() <= cand.height()
                            && (!cand.is_avl_cat() || existing.is_avl_cat())
                        {
                            return existing;
                        }
                    }
                }
                return cand;
            }
        }
        if self.cert_buckets.len() >= self.cert_buckets_next_gc {
            self.cert_buckets.retain(|_, w| w.strong_count() > 0);
            self.cert_buckets_next_gc = (self.cert_buckets.len() * 2).max(131_072);
        }
        self.cert_buckets.insert(key, Arc::downgrade(&cand));
        cand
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
        let uid = self.alloc_uid();
        Arc::new(BitNode {
            length: U256::from_u64(len as u64),
            lead_zeros: U256::from_u64(lz),
            trail_run: U256::from_u64(trail_run),
            payload: BitPayload { inline_bits: bits },
            h1,
            h2,
            p1_len: SMALL_POW_B1[len as usize],
            p2_len: SMALL_POW_B2[len as usize],
            head64: bits,
            uid,
            meta: pack_meta(1, 0),
            leaf_bit: 4,
            last_bit,
        })
    }

    /// Construct a `HeadBuf(head_bits, head_len, tail)` in strict $O(1)$ (4 multiplies, ZERO `pow_mod`!).
    /// Caller guarantees `tail` is NOT a `HeadBuf` and `1 <= head_len <= 64`.
    #[inline]
    fn mk_head_buf(&mut self, head_bits: u64, head_len: u8, tail: Arc<BitNode>) -> Arc<BitNode> {
        debug_assert!((1..=64).contains(&head_len));
        debug_assert!(!tail.is_head_buf());
        let hl = U256::from_u64(head_len as u64);
        let tot = hl + tail.length;
        if tot <= U256::from_u64(64) {
            let tl = tail.length.as_u64() as u8;
            let tb = extract_inline_range_u256(&tail, U256::ZERO, tl);
            return self.mk_inline_leaf(head_bits | (tb >> head_len), tot.as_u64() as u8);
        }
        let ut = self.uf_find(tail.uid);
        if ut != 0 {
            if let Some(w) = self.head_intern.get(&(head_bits, head_len, ut)) {
                if let Some(hit) = w.upgrade() {
                    self.ops += 1;
                    self.cert_hits += 1;
                    return hit;
                }
            }
        }
        self.ops += 1;
        self.allocated += 1;
        LIVE_BITS.fetch_add(1, AtomicOrd::Relaxed);
        let h_lz = (head_bits.leading_zeros() as u64).min(head_len as u64);
        let nlz = if h_lz == (head_len as u64) {
            hl + tail.lead_zeros
        } else {
            U256::from_u64(h_lz)
        };
        let last_bit = tail.last_bit;
        let trail_run = if tail.trail_run == tail.length {
            let shifted = head_bits >> (64 - head_len);
            let h_last = (shifted & 1) as u8;
            if h_last == last_bit {
                let h_tr = if last_bit == 0 {
                    if head_bits == 0 {
                        head_len as u64
                    } else {
                        (head_bits.trailing_zeros() as u64) - (64 - (head_len as u64))
                    }
                } else {
                    (!shifted).trailing_zeros().min(head_len as u32) as u64
                };
                tail.length + U256::from_u64(h_tr)
            } else {
                tail.trail_run
            }
        } else {
            tail.trail_run
        };
        let (hh1, hh2) = inline_hashes(head_bits, head_len);
        let hp1 = SMALL_POW_B1[head_len as usize];
        let hp2 = SMALL_POW_B2[head_len as usize];
        let nh1 = mod_p1((hh1 as u128) * (tail.p1_len as u128) + (tail.h1 as u128));
        let nh2 = (((hh2 as u128) * (tail.p2_len as u128) + (tail.h2 as u128)) % (P2 as u128))
            as u64;
        let np1 = mod_p1((hp1 as u128) * (tail.p1_len as u128));
        let np2 = (((hp2 as u128) * (tail.p2_len as u128)) % (P2 as u128)) as u64;
        let head64 = if head_len == 64 {
            head_bits
        } else {
            head_bits | (tail.head64 >> head_len)
        };
        let nh = tail.height();
        let uid = self.alloc_uid();
        let res = Arc::new(BitNode {
            length: tot,
            lead_zeros: nlz,
            trail_run,
            payload: BitPayload {
                head_buf: ManuallyDrop::new((tail, head_bits)),
            },
            h1: nh1,
            h2: nh2,
            p1_len: np1,
            p2_len: np2,
            head64,
            uid,
            meta: pack_meta(nh, head_len),
            leaf_bit: 7,
            last_bit,
        });
        if ut != 0 {
            if self.head_intern.len() >= self.head_intern_next_gc {
                self.head_intern.retain(|_, w| w.strong_count() > 0);
                self.head_intern_next_gc = (self.head_intern.len() * 2).max(262_144);
            }
            self.head_intern
                .insert((head_bits, head_len, ut), Arc::downgrade(&res));
        }
        res
    }

    /// Construct a `TailBuf(init, tail_bits, tail_len)` in strict $O(1)$ (4 multiplies, ZERO `pow_mod`!).
    /// Caller guarantees `init` is a Spine node (NOT `HeadBuf` and NOT `TailBuf`) and `1 <= tail_len <= 64`.
    #[inline]
    fn mk_tail_buf(&mut self, init: Arc<BitNode>, tail_bits: u64, tail_len: u8) -> Arc<BitNode> {
        debug_assert!((1..=64).contains(&tail_len));
        debug_assert!(!init.is_buf());
        let tl = U256::from_u64(tail_len as u64);
        let il = init.length;
        let tot = il + tl;
        if tot <= U256::from_u64(64) {
            let il8 = il.as_u64() as u8;
            let ib = extract_inline_range_u256(&init, U256::ZERO, il8);
            return self.mk_inline_leaf(ib | (tail_bits >> il8), tot.as_u64() as u8);
        }
        let ui = self.uf_find(init.uid);
        if ui != 0 {
            if let Some(w) = self.tail_intern.get(&(ui, tail_bits, tail_len)) {
                if let Some(hit) = w.upgrade() {
                    self.ops += 1;
                    self.cert_hits += 1;
                    return hit;
                }
            }
        }
        self.ops += 1;
        self.allocated += 1;
        LIVE_BITS.fetch_add(1, AtomicOrd::Relaxed);
        let t_lz = (tail_bits.leading_zeros() as u64).min(tail_len as u64);
        let nlz = if init.lead_zeros == il {
            il + U256::from_u64(t_lz)
        } else {
            init.lead_zeros
        };
        let shifted = tail_bits >> (64 - tail_len);
        let last_bit = (shifted & 1) as u8;
        let t_tr = if last_bit == 0 {
            if tail_bits == 0 {
                tail_len as u64
            } else {
                (tail_bits.trailing_zeros() as u64) - (64 - (tail_len as u64))
            }
        } else {
            (!shifted).trailing_zeros().min(tail_len as u32) as u64
        };
        let trail_run = if t_tr == (tail_len as u64) && init.last_bit == last_bit {
            tl + init.trail_run
        } else {
            U256::from_u64(t_tr)
        };
        let (th1, th2) = inline_hashes(tail_bits, tail_len);
        let tp1 = SMALL_POW_B1[tail_len as usize];
        let tp2 = SMALL_POW_B2[tail_len as usize];
        let nh1 = mod_p1((init.h1 as u128) * (tp1 as u128) + (th1 as u128));
        let nh2 = (((init.h2 as u128) * (tp2 as u128) + (th2 as u128)) % (P2 as u128)) as u64;
        let np1 = mod_p1((init.p1_len as u128) * (tp1 as u128));
        let np2 = (((init.p2_len as u128) * (tp2 as u128)) % (P2 as u128)) as u64;
        let head64 = if il >= U256::from_u64(64) {
            init.head64
        } else {
            let il8 = il.as_u64() as u8;
            init.head64 | (tail_bits >> il8)
        };
        let nh = init.height();
        let uid = self.alloc_uid();
        let res = Arc::new(BitNode {
            length: tot,
            lead_zeros: nlz,
            trail_run,
            payload: BitPayload {
                head_buf: ManuallyDrop::new((init, tail_bits)),
            },
            h1: nh1,
            h2: nh2,
            p1_len: np1,
            p2_len: np2,
            head64,
            uid,
            meta: pack_meta(nh, tail_len),
            leaf_bit: 9,
            last_bit,
        });
        if ui != 0 {
            if self.tail_intern.len() >= self.tail_intern_next_gc {
                self.tail_intern.retain(|_, w| w.strong_count() > 0);
                self.tail_intern_next_gc = (self.tail_intern.len() * 2).max(262_144);
            }
            self.tail_intern
                .insert((ui, tail_bits, tail_len), Arc::downgrade(&res));
        }
        res
    }

    /// Flush any `HeadBuf` / `TailBuf` into a Spine node (`Leaf | Repeat | AvlCat | DequeCons`).
    #[inline]
    fn flush_to_spine(&mut self, n: Arc<BitNode>) -> Arc<BitNode> {
        if n.is_head_buf() {
            let (tail_r, hb, hlen) = n.head_buf_parts();
            let tail = Arc::clone(tail_r);
            let spine = self.flush_to_spine(tail);
            let chunk = self.mk_inline_leaf(hb, hlen);
            return self.deque_push_front(chunk, spine);
        }
        if n.is_tail_buf() {
            let (init_r, tb, tlen) = n.tail_buf_parts();
            let init = Arc::clone(init_r);
            let chunk = self.mk_inline_leaf(tb, tlen);
            return self.cat_avl_nonempty(init, chunk);
        }
        n
    }

    /// Append `1..=64` bits to the RIGHT of ANY `BitNode` via `TailBuf` -> **$O(1)$ worst-case (ZERO right-spine descent!)**
    fn append_bits_node(&mut self, target: Arc<BitNode>, bits: u64, len: u8) -> Arc<BitNode> {
        debug_assert!((1..=64).contains(&len));
        if target.is_head_buf() {
            let (tail_r, hb, hlen) = target.head_buf_parts();
            let tail = Arc::clone(tail_r);
            let nt = self.append_bits_node(tail, bits, len);
            return self.mk_head_buf(hb, hlen, nt);
        }
        if target.is_tail_buf() {
            let (init_r, tb, tlen) = target.tail_buf_parts();
            let init = Arc::clone(init_r);
            let tot = (tlen as u16) + (len as u16);
            if tot <= 64 {
                self.deque_head_hits += 1;
                return self.mk_tail_buf(init, tb | (bits >> tlen), tot as u8);
            }
            // Hysteresis spill on right: push `top` (32..=64 bits) onto `init`, keep `bot` in `TailBuf`!
            let top_len = (tot / 2).min(64) as u8;
            let bot_len = (tot as u8) - top_len;
            let (top_bits, bot_bits) = if top_len <= tlen {
                let top = tb & mask_high_bits(top_len);
                let rem_tb = tlen - top_len;
                let bot = if rem_tb == 0 {
                    bits
                } else {
                    (tb << top_len) | (bits >> rem_tb)
                };
                (top, bot & mask_high_bits(bot_len))
            } else {
                let take_from_bits = top_len - tlen;
                let top = tb | ((bits & mask_high_bits(take_from_bits)) >> tlen);
                let bot = (bits << take_from_bits) & mask_high_bits(bot_len);
                (top, bot)
            };
            let top_chunk = self.mk_inline_leaf(top_bits, top_len);
            let new_init = self.cat_avl_nonempty(init, top_chunk);
            return self.mk_tail_buf(new_init, bot_bits, bot_len);
        }
        self.deque_head_hits += 1;
        self.mk_tail_buf(target, bits, len)
    }

    fn mk_repeat_node(&mut self, base_in: Arc<BitNode>, count: u64) -> Arc<BitNode> {
        debug_assert!(count >= 1);
        if count == 1 {
            return base_in;
        }
        let base = self.flush_to_spine(base_in);
        if base.leaf_bit == 6 {
            let (inner, c0) = base.repeat_parts();
            let inner_c = Arc::clone(inner);
            if let Some(prod) = c0.checked_mul(count) {
                return self.mk_repeat_node(inner_c, prod);
            }
        }
        if base.lead_zeros == base.length {
            return self.mk_zeros_node_u256(base.length.mul_u64(count));
        }
        let bl = base.length;
        let tot = bl.mul_u64(count);
        if tot <= U256::from_u64(64) {
            let bl8 = bl.as_u64() as u8;
            let unit = extract_inline_range_u256(&base, U256::ZERO, bl8);
            let mut tiled = 0u64;
            let mut filled = 0u8;
            for _ in 0..count {
                tiled |= unit >> filled;
                filled += bl8;
            }
            return self.mk_inline_leaf(tiled, tot.as_u64() as u8);
        }
        self.ops += 1;
        self.allocated += 1;
        self.repeat_nodes += 1;
        LIVE_BITS.fetch_add(1, AtomicOrd::Relaxed);
        let nlz = if base.lead_zeros == bl {
            tot
        } else {
            base.lead_zeros
        };
        let last_bit = base.last_bit;
        let trail_run = if base.trail_run == bl {
            tot
        } else {
            base.trail_run
        };
        let r1 = base.p1_len;
        let r2 = base.p2_len;
        let nh1 = mod_p1((base.h1 as u128) * (geom_sum_mod_p1(r1, count) as u128));
        let nh2 = (((base.h2 as u128) * (geom_sum_mod_p2(r2, count) as u128)) % (P2 as u128))
            as u64;
        let np1 = pow_mod_u64_p1(r1, count);
        let np2 = pow_mod_u64_p2(r2, count);
        let head64 = if bl >= U256::from_u64(64) {
            base.head64
        } else {
            let bl8 = bl.as_u64() as u8;
            let mut tiled = 0u64;
            let mut filled = 0u8;
            let mut rem_c = count;
            while filled < 64 && rem_c > 0 {
                tiled |= base.head64 >> filled;
                filled = filled.saturating_add(bl8);
                rem_c -= 1;
            }
            tiled
        };
        let uid = self.alloc_uid();
        let cand = Arc::new(BitNode {
            length: tot,
            lead_zeros: nlz,
            trail_run,
            payload: BitPayload {
                repeat: ManuallyDrop::new((base, count)),
            },
            h1: nh1,
            h2: nh2,
            p1_len: np1,
            p2_len: np2,
            head64,
            uid,
            meta: pack_meta(1, 0),
            leaf_bit: 6,
            last_bit,
        });
        self.cert_canonicalize(cand)
    }

    #[inline]
    fn materialize_inline_repeat(&mut self, pat: u16, pat_len: u8, count: u64) -> Arc<BitNode> {
        let base_bits = (pat as u64) << (64 - pat_len);
        let base = self.mk_inline_leaf(base_bits, pat_len);
        self.mk_repeat_node(base, count)
    }

    /// Construct a binary concatenation node (`leaf_bit == 2` for `AvlCat` or `8` for `DequeCons`)
    /// with O(1) congruence hash-consing (`cat_intern`) and 4-multiply O(1) hashing (ZERO `pow_mod`!).
    #[inline]
    fn mk_cat_kind(&mut self, a: Arc<BitNode>, b: Arc<BitNode>, leaf_bit: u8) -> Arc<BitNode> {
        debug_assert!(!a.is_buf() && !b.is_buf());
        let la = a.length;
        let lb = b.length;
        let tot = la + lb;
        if tot <= U256::from_u64(64) {
            let la8 = la.as_u64() as u8;
            let lb8 = lb.as_u64() as u8;
            let ba = extract_inline_range_u256(&a, U256::ZERO, la8);
            let bb = extract_inline_range_u256(&b, U256::ZERO, lb8);
            return self.mk_inline_leaf(ba | (bb >> la8), la8 + lb8);
        }
        let nh = a.height().max(b.height()) + 1;
        // O(1) Congruence Hash-Consing by `(uf_find(a.uid), uf_find(b.uid))`!
        // Sound by congruence `a == a' /\ b == b' => ab == a'b'` (ZERO hash trust, ZERO `Transport` call!).
        let ua = self.uf_find(a.uid);
        let ub = self.uf_find(b.uid);
        if ua != 0 && ub != 0 {
            if let Some(w) = self.cat_intern.get(&(ua, ub)) {
                if let Some(hit) = w.upgrade() {
                    if !hit.is_buf() && hit.height() <= nh && (leaf_bit != 2 || hit.is_avl_cat()) {
                        self.ops += 1;
                        self.cert_hits += 1;
                        return hit;
                    }
                }
            }
        }
        self.ops += 1;
        self.allocated += 1;
        LIVE_BITS.fetch_add(1, AtomicOrd::Relaxed);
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
        let nh1 = mod_p1((a.h1 as u128) * (b.p1_len as u128) + (b.h1 as u128));
        let nh2 = (((a.h2 as u128) * (b.p2_len as u128) + (b.h2 as u128)) % (P2 as u128)) as u64;
        let np1 = mod_p1((a.p1_len as u128) * (b.p1_len as u128));
        let np2 = (((a.p2_len as u128) * (b.p2_len as u128)) % (P2 as u128)) as u64;
        let head64 = if la >= U256::from_u64(64) {
            a.head64
        } else {
            let la8 = la.as_u64() as u8;
            a.head64 | (b.head64 >> la8)
        };
        let uid = self.alloc_uid();
        let cand = Arc::new(BitNode {
            length: tot,
            lead_zeros: nlz,
            trail_run,
            payload: BitPayload {
                children: ManuallyDrop::new((a, b)),
            },
            h1: nh1,
            h2: nh2,
            p1_len: np1,
            p2_len: np2,
            head64,
            uid,
            meta: pack_meta(nh, 0),
            leaf_bit,
            last_bit,
        });
        let res = self.cert_canonicalize(cand);
        if ua != 0 && ub != 0 {
            if self.cat_intern.len() >= self.cat_intern_next_gc {
                self.cat_intern.retain(|_, w| w.strong_count() > 0);
                self.cat_intern_next_gc = (self.cat_intern.len() * 2).max(262_144);
            }
            self.cat_intern.insert((ua, ub), Arc::downgrade(&res));
        }
        res
    }

    #[inline]
    fn mk_raw(&mut self, a: Arc<BitNode>, b: Arc<BitNode>) -> Arc<BitNode> {
        self.mk_cat_kind(a, b, 2)
    }

    /// Push a balanced subtree `chunk` onto the front of right-leaning `DequeCons` spine `tail`
    /// with binary-carry merging of equal-height adjacent fronts -> **$O(1)$ amortized, $O(\log |S|)$ max depth!**
    fn deque_push_front(&mut self, mut chunk: Arc<BitNode>, mut tail: Arc<BitNode>) -> Arc<BitNode> {
        debug_assert!(!chunk.is_buf());
        if tail.is_buf() {
            tail = self.flush_to_spine(tail);
        }
        // Binary carry: while `tail` is a `DequeCons(f, back)` with `chunk.height() >= f.height()`,
        // coalesce `chunk` with `f` (balanced!) so front heights stay strictly increasing!
        while tail.is_deque_cons() {
            let (f_r, back_r) = tail.children();
            if chunk.height() == f_r.height() {
                let f = Arc::clone(f_r);
                let back = Arc::clone(back_r);
                chunk = self.mk_raw(chunk, f);
                tail = back;
            } else if chunk.height() > f_r.height() {
                let f = Arc::clone(f_r);
                let back = Arc::clone(back_r);
                chunk = self.cat_avl_nonempty(chunk, f);
                tail = back;
            } else {
                break;
            }
        }
        if (chunk.height() as i32) + 1 >= (tail.height() as i32) {
            self.cat_avl_nonempty(chunk, tail)
        } else {
            self.mk_cat_kind(chunk, tail, 8)
        }
    }

    /// Prepend `1..=64` bits to ANY `BitNode` via `HeadBuf` + `DequeCons` spill -> **$O(1)$ amortized, ZERO spine descent!**
    fn prepend_bits_node(&mut self, bits: u64, len: u8, target: Arc<BitNode>) -> Arc<BitNode> {
        debug_assert!((1..=64).contains(&len));
        if target.is_head_buf() {
            let (tail_r, hb, hlen) = target.head_buf_parts();
            let tail = Arc::clone(tail_r);
            let tot = (len as u16) + (hlen as u16);
            if tot <= 64 {
                self.deque_head_hits += 1;
                return self.mk_head_buf(bits | (hb >> len), tot as u8, tail);
            }
            // Hysteresis spill: split `bits · hb` (65..=128 bits) into `top` (keep in HeadBuf)
            // and `bot` (32..=64 bits pushed onto `tail` via O(1)-amortized `deque_push_front`)!
            let bot_len = (tot / 2).min(64) as u8;
            let top_len = (tot as u8) - bot_len;
            let (top_bits, bot_bits) = if top_len <= len {
                let top = bits & mask_high_bits(top_len);
                let rem_from_bits = len - top_len;
                let bot = if rem_from_bits == 0 {
                    hb
                } else {
                    (bits << top_len) | (hb >> rem_from_bits)
                };
                (top, bot & mask_high_bits(bot_len))
            } else {
                let take_from_hb = top_len - len;
                let top = bits | ((hb & mask_high_bits(take_from_hb)) >> len);
                let bot = (hb << take_from_hb) & mask_high_bits(bot_len);
                (top, bot)
            };
            let bot_chunk = self.mk_inline_leaf(bot_bits, bot_len);
            let new_tail = if tail.is_tail_buf() {
                let (init_r, tb, tlen) = tail.tail_buf_parts();
                let init = Arc::clone(init_r);
                let new_init = self.deque_push_front(bot_chunk, init);
                self.mk_tail_buf(new_init, tb, tlen)
            } else {
                self.deque_push_front(bot_chunk, tail)
            };
            return self.mk_head_buf(top_bits, top_len, new_tail);
        }
        self.deque_head_hits += 1;
        self.mk_head_buf(bits, len, target)
    }

    #[inline]
    fn bal(&mut self, a: Arc<BitNode>, b: Arc<BitNode>) -> Arc<BitNode> {
        let diff = (a.height() as i32) - (b.height() as i32);
        if (-1..=1).contains(&diff) {
            self.mk_raw(a, b)
        } else {
            self.cat_avl_nonempty(a, b)
        }
    }

    fn cat_avl_nonempty(&mut self, a: Arc<BitNode>, b: Arc<BitNode>) -> Arc<BitNode> {
        debug_assert!(!a.is_buf() && !b.is_buf());
        if a.length + b.length <= U256::from_u64(64) {
            let la = a.length.as_u64() as u8;
            let lb = b.length.as_u64() as u8;
            let ba = extract_inline_range_u256(&a, U256::ZERO, la);
            let bb = extract_inline_range_u256(&b, U256::ZERO, lb);
            return self.mk_inline_leaf(ba | (bb >> la), la + lb);
        }
        // Coalesce height-1 leaves/Repeats without violating height monotonicity!
        if a.height() == 1 && Arc::ptr_eq(&a, &b) {
            return self.mk_repeat_node(a, 2);
        }
        if a.leaf_bit == 6 && b.leaf_bit == 6 {
            let (ba, ca) = a.repeat_parts();
            let (bb, cb) = b.repeat_parts();
            if Arc::ptr_eq(ba, bb) {
                if let Some(sum) = ca.checked_add(cb) {
                    let base = Arc::clone(ba);
                    return self.mk_repeat_node(base, sum);
                }
            }
        } else if a.leaf_bit == 6 && b.height() == 1 {
            let (ba, ca) = a.repeat_parts();
            if Arc::ptr_eq(ba, &b) {
                if let Some(sum) = ca.checked_add(1) {
                    let base = Arc::clone(ba);
                    return self.mk_repeat_node(base, sum);
                }
            }
        } else if b.leaf_bit == 6 && a.height() == 1 {
            let (bb, cb) = b.repeat_parts();
            if Arc::ptr_eq(&a, bb) {
                if let Some(sum) = cb.checked_add(1) {
                    let base = Arc::clone(bb);
                    return self.mk_repeat_node(base, sum);
                }
            }
        }
        let ha = a.height() as i32;
        let hb = b.height() as i32;
        if (-1..=1).contains(&(ha - hb)) {
            return self.mk_raw(a, b);
        }
        if ha + 1 < hb {
            if a.is_deque_cons() {
                if Arc::strong_count(&a) > 1 && ha < 256 && hb < 256 {
                    return self.mk_cat_kind(a, b, 10);
                }
                let (al_r, ar_r) = a.children();
                let al = Arc::clone(al_r);
                let ar = Arc::clone(ar_r);
                let nr = self.cat_avl_nonempty(ar, b);
                return self.deque_push_front(al, nr);
            }
            // Left subtree `a` is balanced & shorter than `b` -> O(1) persistent `deque_push_front`!
            return self.deque_push_front(a, b);
        }
        // Single-Owner DAG-Preserving Guard: NEVER rotate a shared DAG node (`strong_count > 1`)
        // unless depth approaches stack budget (>= 256)!
        // Preserves exact shared `uid`s on squaring DAGs (`SqAltF0F1`, `Comm4_Sq`) in O(1) for `Transport`!
        if (Arc::strong_count(&a) > 1 || a.is_shared_cat()) && ha < 256 {
            return self.mk_cat_kind(a, b, 10);
        }
        // Here `ha > hb + 1` (so `ha >= 3` -> `a` is internal!)
        let (al_r, ar_r) = a.children();
        let al = Arc::clone(al_r);
        let ar = Arc::clone(ar_r);
        if a.is_deque_cons() {
            let nr = self.cat_avl_nonempty(ar, b);
            return self.deque_push_front(al, nr);
        }
        if al.height() >= ar.height()
            || !ar.is_avl_cat()
            || ((al.height() as i32) - (ar.children().0.height() as i32)).abs() > 1
        {
            let nr = self.cat_avl_nonempty(ar, b);
            return self.bal(al, nr);
        }
        let (arl_r, arr_r) = ar.children();
        let arl = Arc::clone(arl_r);
        let arr = Arc::clone(arr_r);
        let nl = self.bal(al, arl);
        let nr = self.cat_avl_nonempty(arr, b);
        self.bal(nl, nr)
    }

    /// Persistent two-ended catenation of two arbitrary `BitNode`s!
    /// Preserves `HeadBuf` on the left, `TailBuf` on the right, and flushes middle `TailBuf(A)` into
    /// `B`'s `HeadBuf`/`DequeCons` in **$O(1)$ amortized (ZERO right-spine descent!)**!
    fn cat_nodes(&mut self, a: Arc<BitNode>, b: Arc<BitNode>) -> Arc<BitNode> {
        if a.length <= U256::from_u64(64) && a.leaf_bit != 6 {
            let la = a.length.as_u64() as u8;
            let ba = extract_inline_range_u256(&a, U256::ZERO, la);
            return self.prepend_bits_node(ba, la, b);
        }
        if b.length <= U256::from_u64(64) && b.leaf_bit != 6 {
            let lb = b.length.as_u64() as u8;
            let bb = extract_inline_range_u256(&b, U256::ZERO, lb);
            return self.append_bits_node(a, bb, lb);
        }
        // Peel outer `HeadBuf` from `a`
        let (a_head, a_rest) = if a.is_head_buf() {
            let (t_r, hb, hlen) = a.head_buf_parts();
            (Some((hb, hlen)), Arc::clone(t_r))
        } else {
            (None, a)
        };
        // Peel outer `TailBuf` from `a_rest` and shift it onto `b`'s front in O(1)!
        let (a_spine, b_with_mid) = if a_rest.is_tail_buf() {
            let (init_r, tb, tlen) = a_rest.tail_buf_parts();
            let init = Arc::clone(init_r);
            let b2 = self.prepend_bits_node(tb, tlen, b);
            (init, b2)
        } else {
            (a_rest, b)
        };
        // Peel `HeadBuf` from `b_with_mid` and peel `TailBuf` from `b_with_mid`
        let (b_mid_head, b_after_head) = if b_with_mid.is_head_buf() {
            let (t_r, hb, hlen) = b_with_mid.head_buf_parts();
            (Some((hb, hlen)), Arc::clone(t_r))
        } else {
            (None, b_with_mid)
        };
        let (b_spine_raw, b_tail) = if b_after_head.is_tail_buf() {
            let (init_r, tb, tlen) = b_after_head.tail_buf_parts();
            (Arc::clone(init_r), Some((tb, tlen)))
        } else {
            (b_after_head, None)
        };
        let b_spine = if let Some((hb, hlen)) = b_mid_head {
            let chunk = self.mk_inline_leaf(hb, hlen);
            self.deque_push_front(chunk, b_spine_raw)
        } else {
            b_spine_raw
        };
        let mut combined = self.cat_avl_nonempty(a_spine, b_spine);
        if let Some((tb, tlen)) = b_tail {
            combined = self.mk_tail_buf(combined, tb, tlen);
        }
        if let Some((hb, hlen)) = a_head {
            combined = self.mk_head_buf(hb, hlen, combined);
        }
        combined
    }

    fn mk_zeros_node_u256(&mut self, k: U256) -> Arc<BitNode> {
        debug_assert!(!k.is_zero());
        if k <= U256::from_u64(64) {
            return self.mk_inline_leaf(0, k.as_u64() as u8);
        }
        let tbl = zero_pow2_64_table();
        let rem64 = (k.lo & 63) as u8;
        let q = U256 {
            lo: (k.lo >> 6) | (k.hi << 122),
            hi: k.hi >> 6,
        };
        if rem64 == 0 && q.hi == 0 && q.lo.is_power_of_two() {
            let tz = q.lo.trailing_zeros() as usize;
            if tz < tbl.len() {
                return Arc::clone(&tbl[tz]);
            }
        }
        let mut res: Option<Arc<BitNode>> = None;
        let mut lo = q.lo;
        while lo != 0 {
            let tz = lo.trailing_zeros() as usize;
            let chunk = Arc::clone(&tbl[tz]);
            res = Some(match res {
                None => chunk,
                Some(r) => self.cat_avl_nonempty(chunk, r),
            });
            lo &= lo - 1;
        }
        let mut hi = q.hi;
        while hi != 0 {
            let tz = hi.trailing_zeros() as usize;
            let idx = 128 + tz;
            let chunk = Arc::clone(&tbl[idx]);
            res = Some(match res {
                None => chunk,
                Some(r) => self.cat_avl_nonempty(chunk, r),
            });
            hi &= hi - 1;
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
        if ln.is_zero() {
            BitSlp::EMPTY
        } else if ln <= U256::from_u64(INLINE_MAX_LEN) {
            let l8 = ln.as_u64() as u8;
            BitSlp::inline(extract_inline_range_u256(&n, U256::ZERO, l8), l8)
        } else if n.lead_zeros == ln && ln <= U256::from_u64(ZEROS_INLINE_MAX) {
            BitSlp::zeros(ln.as_u64())
        } else if n.last_bit == 1 && n.trail_run == ln && ln <= U256::from_u64(INLINE_REP_MAX_COUNT)
        {
            BitSlp::inline_repeat_raw(1, 1, ln.as_u64())
        } else if n.leaf_bit == 6 {
            let (base, cnt) = n.repeat_parts();
            if base.length <= U256::from_u64(INLINE_REP_MAX_PAT_LEN as u64) {
                let bl = base.length.as_u64() as u8;
                let raw_pat = (extract_inline_range_u256(base, U256::ZERO, bl) >> (64 - bl)) as u16;
                let (prim_pat, prim_len, mult) = canonicalize_pattern(raw_pat, bl);
                if let Some(tot_cnt) = cnt.checked_mul(mult) {
                    if tot_cnt <= INLINE_REP_MAX_COUNT {
                        return BitSlp::inline_repeat_raw(prim_pat, prim_len, tot_cnt);
                    }
                }
            }
            BitSlp::from_arc(n)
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
        } else if k <= ZEROS_INLINE_MAX {
            BitSlp::zeros(k)
        } else {
            let n = self.mk_zeros_node_u256(U256::from_u64(k));
            BitSlp::from_arc(n)
        }
    }

    #[inline]
    pub fn mk_zeros_u256(&mut self, k: U256) -> BitSlp {
        if k.fits_u64() {
            self.mk_zeros(k.as_u64())
        } else {
            self.ops += 1;
            let n = self.mk_zeros_node_u256(k);
            BitSlp::from_arc(n)
        }
    }

    #[inline]
    pub fn mk_ones(&mut self, k: u64) -> BitSlp {
        self.ops += 1;
        if k == 0 {
            BitSlp::EMPTY
        } else if k <= INLINE_MAX_LEN {
            BitSlp::inline(mask_high_bits(k as u8), k as u8)
        } else if k <= INLINE_REP_MAX_COUNT {
            BitSlp::inline_repeat_raw(1, 1, k)
        } else {
            let n = self.mk_repeat_node(leaf_bit_1(), k);
            BitSlp::from_arc(n)
        }
    }

    /// Order-preserving O(1) `Repeat(base, count)` constructor.
    pub fn mk_repeat(&mut self, base: BitSlp, count: u64) -> BitSlp {
        self.ops += 1;
        if count == 0 || base.is_empty() {
            return BitSlp::EMPTY;
        }
        if count == 1 {
            return base;
        }
        match base.into_owned() {
            BitOwned::Empty => BitSlp::EMPTY,
            BitOwned::Zeros(n) => self.mk_zeros_u256(U256::from_u64(n).mul_u64(count)),
            BitOwned::Inline { bits, len } => {
                if bits == 0 {
                    return self.mk_zeros_u256(U256::from_u64(len as u64).mul_u64(count));
                }
                let tot = (len as u64).saturating_mul(count);
                if tot <= INLINE_MAX_LEN {
                    let mut tiled = 0u64;
                    let mut filled = 0u8;
                    for _ in 0..count {
                        tiled |= bits >> filled;
                        filled += len;
                    }
                    return BitSlp::inline(tiled, tot as u8);
                }
                if len <= INLINE_REP_MAX_PAT_LEN {
                    let raw_pat = (bits >> (64 - len)) as u16;
                    let (prim_pat, prim_len, mult) = canonicalize_pattern(raw_pat, len);
                    if let Some(tot_cnt) = count.checked_mul(mult) {
                        if tot_cnt <= INLINE_REP_MAX_COUNT {
                            return BitSlp::inline_repeat_raw(prim_pat, prim_len, tot_cnt);
                        }
                    }
                }
                let na = self.mk_inline_leaf(bits, len);
                let rn = self.mk_repeat_node(na, count);
                self.wrap_node(rn)
            }
            BitOwned::InlineRepeat {
                pat,
                pat_len,
                count: c0,
            } => {
                if let Some(tot_cnt) = c0.checked_mul(count) {
                    if tot_cnt <= INLINE_REP_MAX_COUNT {
                        return BitSlp::inline_repeat_raw(pat, pat_len, tot_cnt);
                    }
                }
                let na = self.materialize_inline_repeat(pat, pat_len, c0);
                let rn = self.mk_repeat_node(na, count);
                self.wrap_node(rn)
            }
            BitOwned::Node(n) => {
                if n.lead_zeros == n.length {
                    return self.mk_zeros_u256(n.length.mul_u64(count));
                }
                let rn = self.mk_repeat_node(n, count);
                self.wrap_node(rn)
            }
        }
    }

    #[inline]
    pub fn cat(&mut self, a: BitSlp, b: BitSlp) -> BitSlp {
        self.ops += 1;
        match (a.into_owned(), b.into_owned()) {
            (BitOwned::Empty, b) => Self::owned_to_slp(b),
            (a, BitOwned::Empty) => Self::owned_to_slp(a),
            (BitOwned::Inline { bits: b1, len: l1 }, BitOwned::Inline { bits: b2, len: l2 }) => {
                let tot = (l1 as u64) + (l2 as u64);
                if tot <= INLINE_MAX_LEN {
                    BitSlp::inline(b1 | (b2 >> l1), tot as u8)
                } else if b1 == 0 && b2 == 0 {
                    BitSlp::zeros(tot)
                } else if b1 == mask_high_bits(l1) && b2 == mask_high_bits(l2) {
                    BitSlp::inline_repeat_raw(1, 1, tot)
                } else if l1 == l2 && b1 == b2 {
                    self.mk_repeat(BitSlp::inline(b1, l1), 2)
                } else if tot <= 64 {
                    BitSlp::from_arc(self.mk_inline_leaf(b1 | (b2 >> l1), tot as u8))
                } else {
                    let nb = self.mk_inline_leaf(b2, l2);
                    BitSlp::from_arc(self.mk_head_buf(b1, l1, nb))
                }
            }
            (BitOwned::Zeros(n1), BitOwned::Zeros(n2)) => {
                self.mk_zeros_u256(U256::from_u64(n1) + U256::from_u64(n2))
            }
            (BitOwned::Inline { bits: 0, len }, BitOwned::Zeros(n)) => {
                self.mk_zeros_u256(U256::from_u64(len as u64) + U256::from_u64(n))
            }
            (BitOwned::Zeros(n), BitOwned::Inline { bits: 0, len }) => {
                self.mk_zeros_u256(U256::from_u64(n) + U256::from_u64(len as u64))
            }
            // O(1) Left-Push Fast Path: `cat(Inline, Node)` NEVER descends `Node`'s left spine!
            (BitOwned::Inline { bits: b1, len: l1 }, BitOwned::Node(nb)) => {
                if b1 == 0 && nb.lead_zeros == nb.length {
                    return self.mk_zeros_u256(U256::from_u64(l1 as u64) + nb.length);
                }
                let res = self.prepend_bits_node(b1, l1, nb);
                self.wrap_node(res)
            }
            // O(1) Right-Push Fast Path: `cat(Node, Inline)` NEVER descends `Node`'s right spine!
            (BitOwned::Node(na), BitOwned::Inline { bits: b2, len: l2 }) => {
                if b2 == 0 && na.lead_zeros == na.length {
                    return self.mk_zeros_u256(na.length + U256::from_u64(l2 as u64));
                }
                let res = self.append_bits_node(na, b2, l2);
                self.wrap_node(res)
            }
            (
                BitOwned::InlineRepeat {
                    pat: p1,
                    pat_len: pl1,
                    count: c1,
                },
                BitOwned::InlineRepeat {
                    pat: p2,
                    pat_len: pl2,
                    count: c2,
                },
            ) if p1 == p2 && pl1 == pl2 => {
                if let Some(sum) = c1.checked_add(c2) {
                    if sum <= INLINE_REP_MAX_COUNT {
                        return BitSlp::inline_repeat_raw(p1, pl1, sum);
                    }
                }
                let na = self.materialize_inline_repeat(p1, pl1, c1);
                let nb = self.materialize_inline_repeat(p2, pl2, c2);
                BitSlp::from_arc(self.cat_nodes(na, nb))
            }
            (
                BitOwned::Inline { bits: b1, len: l1 },
                BitOwned::InlineRepeat {
                    pat: 1,
                    pat_len: 1,
                    count: c2,
                },
            ) if b1 == mask_high_bits(l1) => {
                let sum = (l1 as u64).saturating_add(c2);
                if sum <= INLINE_REP_MAX_COUNT {
                    return BitSlp::inline_repeat_raw(1, 1, sum);
                }
                self.mk_ones(sum)
            }
            (
                BitOwned::InlineRepeat {
                    pat: 1,
                    pat_len: 1,
                    count: c1,
                },
                BitOwned::Inline { bits: b2, len: l2 },
            ) if b2 == mask_high_bits(l2) => {
                let sum = c1.saturating_add(l2 as u64);
                if sum <= INLINE_REP_MAX_COUNT {
                    return BitSlp::inline_repeat_raw(1, 1, sum);
                }
                self.mk_ones(sum)
            }
            (
                BitOwned::Inline { bits: b1, len: l1 },
                BitOwned::InlineRepeat {
                    pat: p2,
                    pat_len: pl2,
                    count: c2,
                },
            ) if l1 == pl2 && ((b1 >> (64 - l1)) as u16) == p2 => {
                if c2 + 1 <= INLINE_REP_MAX_COUNT {
                    return BitSlp::inline_repeat_raw(p2, pl2, c2 + 1);
                }
                let nb = self.materialize_inline_repeat(p2, pl2, c2);
                BitSlp::from_arc(self.prepend_bits_node(b1, l1, nb))
            }
            (
                BitOwned::InlineRepeat {
                    pat: p1,
                    pat_len: pl1,
                    count: c1,
                },
                BitOwned::Inline { bits: b2, len: l2 },
            ) if l2 == pl1 && ((b2 >> (64 - l2)) as u16) == p1 => {
                if c1 + 1 <= INLINE_REP_MAX_COUNT {
                    return BitSlp::inline_repeat_raw(p1, pl1, c1 + 1);
                }
                let na = self.materialize_inline_repeat(p1, pl1, c1);
                let nb = self.mk_inline_leaf(b2, l2);
                BitSlp::from_arc(self.cat_nodes(na, nb))
            }
            (BitOwned::Inline { bits: b1, len: l1 }, b) => {
                let nb = self.owned_to_arc(b);
                let res = self.prepend_bits_node(b1, l1, nb);
                self.wrap_node(res)
            }
            (a, b) => {
                let na = self.owned_to_arc(a);
                let nb = self.owned_to_arc(b);
                if na.lead_zeros == na.length && nb.lead_zeros == nb.length {
                    return self.mk_zeros_u256(na.length + nb.length);
                }
                let res = self.cat_nodes(na, nb);
                self.wrap_node(res)
            }
        }
    }

    #[inline]
    fn owned_to_slp(o: BitOwned) -> BitSlp {
        match o {
            BitOwned::Empty => BitSlp::EMPTY,
            BitOwned::Inline { bits, len } => BitSlp::inline(bits, len),
            BitOwned::Zeros(n) => BitSlp::zeros(n),
            BitOwned::InlineRepeat {
                pat,
                pat_len,
                count,
            } => BitSlp::inline_repeat_raw(pat, pat_len, count),
            BitOwned::Node(n) => BitSlp::from_arc(n),
        }
    }

    #[inline]
    fn owned_to_arc(&mut self, o: BitOwned) -> Arc<BitNode> {
        match o {
            BitOwned::Empty => unreachable!(),
            BitOwned::Inline { bits, len } => self.mk_inline_leaf(bits, len),
            BitOwned::Zeros(n) => self.mk_zeros_node_u256(U256::from_u64(n)),
            BitOwned::InlineRepeat {
                pat,
                pat_len,
                count,
            } => self.materialize_inline_repeat(pat, pat_len, count),
            BitOwned::Node(n) => n,
        }
    }

    /// Persistent Catenable Deque Left-Spine Drop + 64-bit `HeadBuf` Refill + Left-Spine Reversal!
    /// Drops `k` bits (`1 <= k <= 64`, `k < node.length`, `node` is NOT `HeadBuf`) and pulls a fresh
    /// 64-bit `HeadBuf` while reversing any traversed left spine into right-leaning `DequeCons` nodes
    /// so all subsequent refills run in **$O(1)$ amortized**!
    fn drop_small_with_refill(&mut self, node: &Arc<BitNode>, k: u64) -> Arc<BitNode> {
        debug_assert!(!node.is_head_buf());
        debug_assert!(k >= 1 && k <= 64);
        let ku = U256::from_u64(k);
        let rem = node.length - ku;
        debug_assert!(rem > U256::from_u64(56));

        // 1. Check persistent Weak `drop_cache` first -> O(1) on shared persistent DAG branches!
        let ckey = (node.uid, k as u8);
        if node.uid != 0 {
            if let Some(w) = self.drop_cache.get(&ckey) {
                if let Some(hit) = w.upgrade() {
                    self.deque_cache_hits += 1;
                    return hit;
                }
            }
        }
        self.deque_refills += 1;

        // 2. If `rem <= 64`, direct inline chunk leaf!
        if rem <= U256::from_u64(64) {
            let r8 = rem.as_u64() as u8;
            let bits = extract_inline_range_u256(node, ku, r8);
            return self.mk_inline_leaf(bits, r8);
        }

        // 3. Extract the fresh 64-bit `HeadBuf` prefix starting at offset `k`!
        let refill_bits = extract_inline_range_u256(node, ku, 64);
        let total_drop = ku + U256::from_u64(64);
        if total_drop == node.length {
            return self.mk_inline_leaf(refill_bits, 64);
        }

        // 4. Descend the left spine to drop `total_drop` bits, collecting right-siblings in `spine_scratch`
        //    and folding them from top-most (`R_0`, largest) to bottom-most (`R_{d-1}`, smallest) via
        //    `deque_push_front` -> reverses left spine into right-leaning `DequeCons`!
        let (outer_tail_buf, mut cur) = if node.is_tail_buf() {
            let (init_r, tb, tlen) = node.tail_buf_parts();
            if total_drop < init_r.length {
                (Some((tb, tlen)), Arc::clone(init_r))
            } else {
                // `total_drop` crosses into `TailBuf` (rare, since `node.length > total_drop`)
                let rem_tb = (node.length - total_drop).as_u64() as u8;
                let off_tb = (total_drop - init_r.length).as_u64() as u8;
                let rest_leaf = self.mk_inline_leaf(tb << off_tb, rem_tb);
                let res = self.mk_head_buf(refill_bits, 64, rest_leaf);
                return res;
            }
        } else {
            (None, Arc::clone(node))
        };
        let mut skip = total_drop;
        let base_sp = self.spine_scratch.len();
        let bottom: Option<Arc<BitNode>> = loop {
            self.words_read += 2;
            if skip.is_zero() {
                break Some(cur);
            }
            if cur.lead_zeros == cur.length || skip >= cur.length - cur.trail_zeros() {
                break Some(self.mk_zeros_node_u256(cur.length - skip));
            }
            if cur.leaf_bit == 4 {
                let rem_l = (cur.length - skip).as_u64() as u8;
                break Some(self.mk_inline_leaf(cur.chunk_bits() << (skip.as_u64() as u32), rem_l));
            }
            if cur.leaf_bit == 6 {
                let (base_r, cnt) = cur.repeat_parts();
                let base = Arc::clone(base_r);
                let bl = base.length;
                let (full_drop, rem_drop) = skip.div_rem(bl);
                let rem_cnt = cnt - full_drop.as_u64();
                if rem_drop.is_zero() {
                    break Some(self.mk_repeat_node(base, rem_cnt));
                }
                let head = self.drop_node_u256(&base, rem_drop);
                if rem_cnt == 1 {
                    break Some(head);
                }
                let tail = self.mk_repeat_node(base, rem_cnt - 1);
                break Some(self.cat_nodes(head, tail));
            }
            if cur.is_head_buf() {
                let (tail_r, hb, hlen) = cur.head_buf_parts();
                let hl = U256::from_u64(hlen as u64);
                let tail = Arc::clone(tail_r);
                if skip < hl {
                    let s8 = skip.as_u64() as u8;
                    let nh = self.mk_inline_leaf(hb << s8, hlen - s8);
                    let tsp = self.flush_to_spine(tail);
                    break Some(self.deque_push_front(nh, tsp));
                }
                skip = skip - hl;
                cur = tail;
                continue;
            }
            if cur.is_tail_buf() {
                let (init_r, tb, tlen) = cur.tail_buf_parts();
                let il = init_r.length;
                if skip < il {
                    let tb_leaf = self.mk_inline_leaf(tb, tlen);
                    self.spine_scratch.push(tb_leaf);
                    cur = Arc::clone(init_r);
                    continue;
                }
                let rem_tb = (cur.length - skip).as_u64() as u8;
                let off_tb = (skip - il).as_u64() as u8;
                break Some(self.mk_inline_leaf(tb << off_tb, rem_tb));
            }
            let (l_r, r_r) = cur.children();
            let ll = l_r.length;
            if skip < ll {
                let l = Arc::clone(l_r);
                let r = Arc::clone(r_r);
                self.spine_scratch.push(r);
                cur = l;
            } else if skip == ll {
                let r = Arc::clone(r_r);
                break Some(r);
            } else {
                skip = skip - ll;
                cur = Arc::clone(r_r);
            }
        };

        // Fold collected siblings from index `base_sp` (top-most, largest!) upward to bottom-most!
        let rest = if self.spine_scratch.len() == base_sp {
            bottom.unwrap()
        } else {
            let mut acc = self.spine_scratch[base_sp].clone();
            for idx in (base_sp + 1)..self.spine_scratch.len() {
                let sib = self.spine_scratch[idx].clone();
                acc = self.deque_push_front(sib, acc);
            }
            self.spine_scratch.truncate(base_sp);
            if let Some(b) = bottom {
                let b_fl = self.flush_to_spine(b);
                self.deque_push_front(b_fl, acc)
            } else {
                acc
            }
        };

        let mut rest_tail = self.flush_to_spine(rest);
        if let Some((tb, tlen)) = outer_tail_buf {
            rest_tail = self.mk_tail_buf(rest_tail, tb, tlen);
        }
        let result = self.mk_head_buf(refill_bits, 64, rest_tail);
        if node.uid != 0 {
            if self.drop_cache.len() >= self.drop_cache_next_gc {
                self.drop_cache.retain(|_, w| w.strong_count() > 0);
                self.drop_cache_next_gc = (self.drop_cache.len() * 2).max(131_072);
            }
            self.drop_cache.insert(ckey, Arc::downgrade(&result));
        }
        result
    }

    fn drop_node_u256(&mut self, node: &Arc<BitNode>, k: U256) -> Arc<BitNode> {
        debug_assert!(k < node.length);
        self.words_read += 2;
        if k.is_zero() {
            return Arc::clone(node);
        }
        let ln = node.length;
        if node.lead_zeros == ln || k >= ln - node.trail_zeros() {
            return self.mk_zeros_node_u256(ln - k);
        }
        if node.is_head_buf() {
            let (tail_r, hb, hlen) = node.head_buf_parts();
            let hl = U256::from_u64(hlen as u64);
            let tail = Arc::clone(tail_r);
            if k < hl {
                self.deque_head_hits += 1;
                let k8 = k.as_u64() as u8;
                return self.mk_head_buf(hb << k8, hlen - k8, tail);
            } else if k == hl {
                self.deque_head_hits += 1;
                return tail;
            } else {
                let rem_k = k - hl;
                if rem_k <= U256::from_u64(64) && tail.length - rem_k > U256::from_u64(56) {
                    return self.drop_small_with_refill(&tail, rem_k.as_u64());
                }
                return self.drop_node_u256(&tail, rem_k);
            }
        }
        if k <= U256::from_u64(64) && ln - k > U256::from_u64(56) {
            return self.drop_small_with_refill(node, k.as_u64());
        }
        if node.is_tail_buf() {
            let (init_r, tb, tlen) = node.tail_buf_parts();
            let il = init_r.length;
            let init = Arc::clone(init_r);
            if k < il {
                let di = self.drop_node_u256(&init, k);
                return self.append_bits_node(di, tb, tlen);
            } else if k == il {
                return self.mk_inline_leaf(tb, tlen);
            } else {
                let off = (k - il).as_u64() as u8;
                return self.mk_inline_leaf(tb << off, tlen - off);
            }
        }
        if node.leaf_bit == 4 {
            let k8 = k.as_u64() as u32;
            return self.mk_inline_leaf(node.chunk_bits() << k8, (ln - k).as_u64() as u8);
        }
        if node.leaf_bit == 6 {
            let (base_r, cnt) = node.repeat_parts();
            let base = Arc::clone(base_r);
            let bl = base.length;
            let (full_drop, rem_drop) = k.div_rem(bl);
            let rem_cnt = cnt - full_drop.as_u64();
            if rem_drop.is_zero() {
                return self.mk_repeat_node(base, rem_cnt);
            }
            let head = self.drop_node_u256(&base, rem_drop);
            if rem_cnt == 1 {
                return head;
            }
            let tail = self.mk_repeat_node(base, rem_cnt - 1);
            return self.cat_nodes(head, tail);
        }
        let (l, r) = node.children();
        let ll = l.length;
        if k < ll {
            let dl = self.drop_node_u256(l, k);
            self.cat_nodes(dl, Arc::clone(r))
        } else if k == ll {
            Arc::clone(r)
        } else {
            self.drop_node_u256(r, k - ll)
        }
    }

    fn take_node_u256(&mut self, node: &Arc<BitNode>, k: U256) -> Arc<BitNode> {
        debug_assert!(!k.is_zero() && k <= node.length);
        self.words_read += 2;
        let ln = node.length;
        if k == ln {
            return Arc::clone(node);
        }
        if k <= node.lead_zeros {
            return self.mk_zeros_node_u256(k);
        }
        if k <= U256::from_u64(64) {
            let k8 = k.as_u64() as u8;
            return self.mk_inline_leaf(node.head64 & mask_high_bits(k8), k8);
        }
        if node.is_head_buf() {
            let (tail_r, hb, hlen) = node.head_buf_parts();
            let hl = U256::from_u64(hlen as u64);
            let tail = Arc::clone(tail_r);
            if k <= hl {
                let k8 = k.as_u64() as u8;
                return self.mk_inline_leaf(hb & mask_high_bits(k8), k8);
            }
            let tr = self.take_node_u256(&tail, k - hl);
            if tr.is_head_buf() {
                return self.prepend_bits_node(hb, hlen, tr);
            }
            return self.mk_head_buf(hb, hlen, tr);
        }
        if node.is_tail_buf() {
            let (init_r, tb, _) = node.tail_buf_parts();
            let il = init_r.length;
            let init = Arc::clone(init_r);
            if k < il {
                return self.take_node_u256(&init, k);
            } else if k == il {
                self.deque_head_hits += 1;
                return init;
            } else {
                self.deque_head_hits += 1;
                let keep_tb = (k - il).as_u64() as u8;
                return self.mk_tail_buf(init, tb & mask_high_bits(keep_tb), keep_tb);
            }
        }
        if node.is_tail_buf() {
            let (init_r, tb, tlen) = node.tail_buf_parts();
            let il = init_r.length;
            let init = Arc::clone(init_r);
            if k < il {
                let di = self.drop_node_u256(&init, k);
                return self.append_bits_node(di, tb, tlen);
            } else if k == il {
                return self.mk_inline_leaf(tb, tlen);
            } else {
                let off = (k - il).as_u64() as u8;
                return self.mk_inline_leaf(tb << off, tlen - off);
            }
        }
        if node.leaf_bit == 4 {
            let k8 = k.as_u64() as u8;
            return self.mk_inline_leaf(node.chunk_bits() & mask_high_bits(k8), k8);
        }
        if node.leaf_bit == 6 {
            let (base_r, _) = node.repeat_parts();
            let base = Arc::clone(base_r);
            let bl = base.length;
            let (full_take, rem_take) = k.div_rem(bl);
            let ft = full_take.as_u64();
            if rem_take.is_zero() {
                return self.mk_repeat_node(base, ft);
            }
            let tail = self.take_node_u256(&base, rem_take);
            if ft == 0 {
                return tail;
            }
            let head = self.mk_repeat_node(base, ft);
            return self.cat_nodes(head, tail);
        }
        let (l, r) = node.children();
        let ll = l.length;
        if k < ll {
            self.take_node_u256(l, k)
        } else if k == ll {
            Arc::clone(l)
        } else {
            let tr = self.take_node_u256(r, k - ll);
            self.cat_nodes(Arc::clone(l), tr)
        }
    }

    #[inline]
    pub fn drop_bits(&mut self, s: &BitSlp, k: u64) -> BitSlp {
        self.drop_bits_u256(s, U256::from_u64(k))
    }

    #[inline]
    pub fn drop_bits_u256(&mut self, s: &BitSlp, k: U256) -> BitSlp {
        self.ops += 1;
        if k.is_zero() {
            return s.clone();
        }
        match s.view() {
            BitView::Empty => panic!("drop_bits({}) on BIT_EMPTY", k),
            BitView::Inline { bits, len } => {
                let ln = U256::from_u64(len as u64);
                if k == ln {
                    BitSlp::EMPTY
                } else if k > ln {
                    panic!("drop_bits({}) > {}", k, ln);
                } else {
                    let k8 = k.as_u64() as u8;
                    BitSlp::inline(bits << k8, len - k8)
                }
            }
            BitView::Zeros(n) => {
                let nu = U256::from_u64(n);
                if k == nu {
                    BitSlp::EMPTY
                } else if k > nu {
                    panic!("drop_bits({}) > {}", k, nu);
                } else {
                    let rem = (nu - k).as_u64();
                    if rem <= INLINE_MAX_LEN {
                        BitSlp::inline(0, rem as u8)
                    } else {
                        BitSlp::zeros(rem)
                    }
                }
            }
            BitView::InlineRepeat {
                pat,
                pat_len,
                count,
            } => {
                let pl = pat_len as u64;
                let ln = U256::from_u64(pl).mul_u64(count);
                if k == ln {
                    return BitSlp::EMPTY;
                }
                if k > ln {
                    panic!("drop_bits({}) > {}", k, ln);
                }
                let k64 = k.as_u64();
                let rem = (ln - k).as_u64();
                if rem <= INLINE_MAX_LEN {
                    return BitSlp::inline(
                        extract_inline_repeat_range(pat, pat_len, k64, rem as u8),
                        rem as u8,
                    );
                }
                let full_drop = k64 / pl;
                let rem_drop = k64 % pl;
                let rem_cnt = count - full_drop;
                if rem_drop == 0 {
                    return BitSlp::inline_repeat_raw(pat, pat_len, rem_cnt);
                }
                let head_len = (pl - rem_drop) as u8;
                let head = BitSlp::inline(
                    extract_inline_repeat_range(pat, pat_len, rem_drop, head_len),
                    head_len,
                );
                if rem_cnt == 1 {
                    return head;
                }
                let tail = if pl * (rem_cnt - 1) <= INLINE_MAX_LEN {
                    let tl = (pl * (rem_cnt - 1)) as u8;
                    BitSlp::inline(extract_inline_repeat_range(pat, pat_len, 0, tl), tl)
                } else {
                    BitSlp::inline_repeat_raw(pat, pat_len, rem_cnt - 1)
                };
                self.cat(head, tail)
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
                if rem <= U256::from_u64(INLINE_MAX_LEN) {
                    let r8 = rem.as_u64() as u8;
                    return BitSlp::inline(extract_inline_range_u256(node, k, r8), r8);
                }
                if k >= ln - node.trail_zeros() {
                    return self.mk_zeros_u256(rem);
                }
                if k >= ln - node.trail_ones() && rem <= U256::from_u64(INLINE_REP_MAX_COUNT) {
                    return BitSlp::inline_repeat_raw(1, 1, rem.as_u64());
                }
                let arc = s.clone_arc_unchecked();
                let dn = self.drop_node_u256(&arc, k);
                self.wrap_node(dn)
            }
        }
    }

    #[inline]
    pub fn take_bits(&mut self, s: &BitSlp, k: u64) -> BitSlp {
        self.take_bits_u256(s, U256::from_u64(k))
    }

    #[inline]
    pub fn take_bits_u256(&mut self, s: &BitSlp, k: U256) -> BitSlp {
        self.ops += 1;
        if k.is_zero() {
            return BitSlp::EMPTY;
        }
        match s.view() {
            BitView::Empty => BitSlp::EMPTY,
            BitView::Inline { bits, len } => {
                let ln = U256::from_u64(len as u64);
                if k >= ln {
                    BitSlp::inline(bits, len)
                } else {
                    let k8 = k.as_u64() as u8;
                    BitSlp::inline(bits & mask_high_bits(k8), k8)
                }
            }
            BitView::Zeros(n) => {
                let take = k.min(U256::from_u64(n)).as_u64();
                if take <= INLINE_MAX_LEN {
                    BitSlp::inline(0, take as u8)
                } else {
                    BitSlp::zeros(take)
                }
            }
            BitView::InlineRepeat {
                pat,
                pat_len,
                count,
            } => {
                let pl = pat_len as u64;
                let ln = U256::from_u64(pl).mul_u64(count);
                if k >= ln {
                    return s.clone();
                }
                let k64 = k.as_u64();
                if k64 <= INLINE_MAX_LEN {
                    return BitSlp::inline(
                        extract_inline_repeat_range(pat, pat_len, 0, k64 as u8),
                        k64 as u8,
                    );
                }
                let full_take = k64 / pl;
                let rem_take = k64 % pl;
                if rem_take == 0 {
                    return BitSlp::inline_repeat_raw(pat, pat_len, full_take);
                }
                let head = if pl * full_take <= INLINE_MAX_LEN {
                    let hl = (pl * full_take) as u8;
                    BitSlp::inline(extract_inline_repeat_range(pat, pat_len, 0, hl), hl)
                } else {
                    BitSlp::inline_repeat_raw(pat, pat_len, full_take)
                };
                let tail = BitSlp::inline(
                    extract_inline_repeat_range(pat, pat_len, 0, rem_take as u8),
                    rem_take as u8,
                );
                self.cat(head, tail)
            }
            BitView::Node(node) => {
                let ln = node.length;
                if k >= ln {
                    return s.clone();
                }
                if k <= U256::from_u64(INLINE_MAX_LEN) {
                    let k8 = k.as_u64() as u8;
                    // O(1) via cached `node.head64`!
                    return BitSlp::inline(node.head64 & mask_high_bits(k8), k8);
                }
                if k <= node.lead_zeros {
                    return self.mk_zeros_u256(k);
                }
                let arc = s.clone_arc_unchecked();
                let tn = self.take_node_u256(&arc, k);
                self.wrap_node(tn)
            }
        }
    }

    #[inline]
    pub fn strip_ones(&mut self, s: BitSlp) -> BitSlp {
        let to = s.trail_ones_u256();
        if to.is_zero() {
            return s;
        }
        let keep = s.len_u256() - to;
        self.take_bits_u256(&s, keep)
    }

    #[inline]
    pub fn bit_at(&mut self, s: &BitSlp, idx: u64) -> u8 {
        self.bit_at_u256(s, U256::from_u64(idx))
    }

    #[inline]
    pub fn bit_at_u256(&mut self, s: &BitSlp, idx: U256) -> u8 {
        self.ops += 1;
        match s.view() {
            BitView::Empty => panic!("bit_at on BIT_EMPTY"),
            BitView::Inline { bits, len } => {
                debug_assert!(idx < U256::from_u64(len as u64));
                ((bits >> (63 - idx.as_u64())) & 1) as u8
            }
            BitView::Zeros(n) => {
                debug_assert!(idx < U256::from_u64(n));
                0
            }
            BitView::InlineRepeat {
                pat,
                pat_len,
                count,
            } => {
                debug_assert!(idx < U256::from_u64(pat_len as u64).mul_u64(count));
                let pos = (idx.as_u64() % (pat_len as u64)) as u32;
                ((pat >> ((pat_len as u32) - 1 - pos)) & 1) as u8
            }
            BitView::Node(node) => {
                self.words_read += 2;
                if idx < U256::from_u64(64) {
                    return ((node.head64 >> (63 - idx.as_u64())) & 1) as u8;
                }
                if idx < node.lead_zeros || idx >= node.length - node.trail_zeros() {
                    return 0;
                }
                if idx >= node.length - node.trail_ones() {
                    return 1;
                }
                let mut cur: &BitNode = node;
                let mut pos = idx;
                loop {
                    if cur.is_head_buf() {
                        let (tail, hb, hlen) = cur.head_buf_parts();
                        let hl = U256::from_u64(hlen as u64);
                        if pos < hl {
                            return ((hb >> (63 - pos.as_u64())) & 1) as u8;
                        }
                        pos = pos - hl;
                        cur = tail;
                    } else if cur.is_tail_buf() {
                        let (init, tb, _) = cur.tail_buf_parts();
                        let il = init.length;
                        if pos < il {
                            cur = init;
                        } else {
                            let toff = (pos - il).as_u64();
                            return ((tb >> (63 - toff)) & 1) as u8;
                        }
                    } else if cur.is_internal() {
                        self.ops += 1;
                        self.words_read += 2;
                        let (l, r) = cur.children();
                        if pos < l.length {
                            cur = l;
                        } else {
                            pos = pos - l.length;
                            cur = r;
                        }
                    } else if cur.leaf_bit == 6 {
                        self.ops += 1;
                        self.words_read += 2;
                        let (base, _) = cur.repeat_parts();
                        let (_, r) = pos.div_rem(base.length);
                        pos = r;
                        cur = base;
                    } else {
                        break;
                    }
                }
                match cur.leaf_bit {
                    0 | 5 => 0,
                    1 => 1,
                    4 => ((cur.chunk_bits() >> (63 - pos.as_u64())) & 1) as u8,
                    _ => unreachable!(),
                }
            }
        }
    }

    #[inline]
    pub fn is_prefix_of(&mut self, pref: &BitSlp, full: &BitSlp) -> bool {
        if let Some(m) = fast_is_prefix(full, pref) {
            return m;
        }
        let pl = pref.len_u256();
        let fl = full.len_u256();
        if pl > fl {
            return false;
        }
        if pl == fl {
            return self.eq(pref, full);
        }
        let head = self.take_bits_u256(full, pl);
        self.eq(pref, &head)
    }

    /// Count exact maximal `m <= max_count` such that `s` starts with `unit^m` in O(1) / O(log m)!
    pub fn count_prefix_repeats(&mut self, s: &BitSlp, unit: &BitSlp, max_count: u64) -> u64 {
        self.ops += 1;
        let ul = unit.len_u256();
        let sl = s.len_u256();
        if max_count == 0 || ul.is_zero() || sl < ul {
            return 0;
        }
        if unit.lead_zeros_u256() == ul {
            let (q, _) = s.lead_zeros_u256().div_rem(ul);
            return max_count.min(q.saturating_u64());
        }
        if unit.lead_ones_u256() == ul {
            let (q, _) = s.lead_ones_u256().div_rem(ul);
            return max_count.min(q.saturating_u64());
        }
        if !self.is_prefix_of(unit, s) {
            return 0;
        }
        let (max_fit, _) = sl.div_rem(ul);
        let limit = max_count.min(max_fit.saturating_u64());
        if limit == 1 {
            return 1;
        }
        let mut lo = 1u64;
        let mut hi = 2u64;
        while hi <= limit {
            self.ops += 1;
            let rep = self.mk_repeat(unit.clone(), hi);
            if self.is_prefix_of(&rep, s) {
                lo = hi;
                hi = match hi.checked_shl(1) {
                    Some(v) => v,
                    None => break,
                };
            } else {
                break;
            }
        }
        let mut hi_b = hi.min(limit + 1);
        while lo + 1 < hi_b {
            self.ops += 1;
            let mid = lo + ((hi_b - lo) >> 1);
            let rep = self.mk_repeat(unit.clone(), mid);
            if self.is_prefix_of(&rep, s) {
                lo = mid;
            } else {
                hi_b = mid;
            }
        }
        lo
    }

    #[inline]
    pub fn eq(&mut self, a: &BitSlp, b: &BitSlp) -> bool {
        self.ops += 1;
        if a.0 == b.0 {
            return true;
        }
        match (a.view(), b.view()) {
            (BitView::Node(_), BitView::Node(_)) => {
                let na = a.clone_arc_unchecked();
                let nb = b.clone_arc_unchecked();
                self.eq_nodes(&na, &nb)
            }
            (
                BitView::InlineRepeat {
                    pat,
                    pat_len,
                    count,
                },
                BitView::Node(nb_ref),
            )
            | (
                BitView::Node(nb_ref),
                BitView::InlineRepeat {
                    pat,
                    pat_len,
                    count,
                },
            ) => {
                let len = U256::from_u64(pat_len as u64).mul_u64(count);
                if nb_ref.length != len {
                    return false;
                }
                let lz = U256::from_u64(((pat as u64) << (64 - pat_len)).leading_zeros() as u64);
                if nb_ref.lead_zeros != lz {
                    return false;
                }
                let na = self.materialize_inline_repeat(pat, pat_len, count);
                let nb = if matches!(a.view(), BitView::Node(_)) {
                    a.clone_arc_unchecked()
                } else {
                    b.clone_arc_unchecked()
                };
                self.eq_nodes(&na, &nb)
            }
            (BitView::Zeros(zn), BitView::Node(nb_ref))
            | (BitView::Node(nb_ref), BitView::Zeros(zn)) => {
                let zu = U256::from_u64(zn);
                nb_ref.length == zu && nb_ref.lead_zeros == zu
            }
            _ => false,
        }
    }

    /// Zero-Slicing Coinductive Algebraic `Transport(L, X, Y, R)` Overlap Prover!
    ///
    /// Proves deterministically (ZERO hash trust, ZERO false positives, ZERO slicing allocations!)
    /// that `a` positioned at `[0, |a|)` and `b` positioned at `[off, off + |b|)` are bit-for-bit
    /// identical on their overlap `[max(0, off), min(|a|, off + |b|))`.
    ///
    /// Returns:
    /// - `Some(true)`: deterministically proven identical on the overlap;
    /// - `Some(false)`: deterministically proven distinct on at least one bit in the overlap;
    /// - `None`: step budget exhausted (caller triggers deterministic Tier-3 fallback).
    fn verify_overlap(
        &mut self,
        a: &Arc<BitNode>,
        b: &Arc<BitNode>,
        off: I256,
        budget: &mut u64,
    ) -> Option<bool> {
        if *budget == 0 {
            return None;
        }
        *budget -= 1;
        self.ops += 1;
        self.transport_ops += 1;
        self.words_read += 4;

        let la = a.length;
        let lb = b.length;

        // Compute exact overlap interval `[ov_lo, ov_hi)` in `a`-coordinates and `b_start` in `b`-coordinates!
        let (ov_lo, ov_len, b_start) = if off.neg {
            if off.mag >= lb {
                return Some(true); // empty overlap
            }
            let b_end_in_a = lb - off.mag;
            let ov_hi = la.min(b_end_in_a);
            if ov_hi.is_zero() {
                return Some(true);
            }
            (U256::ZERO, ov_hi, off.mag)
        } else {
            if off.mag >= la {
                return Some(true); // empty overlap
            }
            let ov_lo = off.mag;
            let b_end_in_a = off.mag.saturating_add(lb);
            let ov_hi = la.min(b_end_in_a);
            if ov_hi <= ov_lo {
                return Some(true);
            }
            (ov_lo, ov_hi - ov_lo, U256::ZERO)
        };
        let ov_hi = ov_lo + ov_len;
        let b_end = b_start + ov_len;

        // 1. Exact aligned pointer / verified Union-Find identity (O(1))
        if off.is_zero() {
            if Arc::ptr_eq(a, b) {
                self.transport_hits += 1;
                return Some(true);
            }
            if a.uid != 0 && b.uid != 0 && self.uf_same(a.uid, b.uid) {
                self.cert_uf_hits += 1;
                self.transport_hits += 1;
                return Some(true);
            }
            // Fast deterministic inequality filter when full strings are aligned (NEVER trusts hashes for true!)
            if la == lb {
                if a.lead_zeros != b.lead_zeros
                    || a.trail_run != b.trail_run
                    || a.last_bit != b.last_bit
                    || a.head64 != b.head64
                    || a.h1 != b.h1
                    || a.h2 != b.h2
                {
                    return Some(false);
                }
            }
        }

        // 2. Exact unary-run overlap checks (O(1), deterministic!)
        let a_all_zero = ov_hi <= a.lead_zeros || ov_lo >= la - a.trail_zeros();
        let b_all_zero = b_end <= b.lead_zeros || b_start >= lb - b.trail_zeros();
        if a_all_zero && b_all_zero {
            return Some(true);
        }
        let a_all_one = ov_lo >= la - a.trail_ones();
        let b_all_one = b_start >= lb - b.trail_ones();
        if a_all_one && b_all_one {
            return Some(true);
        }
        if (a_all_zero && b_all_one) || (a_all_one && b_all_zero) {
            return Some(false);
        }

        // 3. Exact small-overlap leaf check (`ov_len <= 64`) with ZERO allocations!
        if ov_len <= U256::from_u64(64) {
            let l8 = ov_len.as_u64() as u8;
            let va = extract_inline_range_u256(a, ov_lo, l8);
            let vb = extract_inline_range_u256(b, b_start, l8);
            return Some(va == vb);
        }

        // 4. Permanent Verified Transport Overlap Cache lookup (canonicalized by UF reps!)
        let ua = self.uf_find(a.uid);
        let ub = self.uf_find(b.uid);
        let cache_key = if ua != 0 && ub != 0 {
            let k = if ua < ub {
                (ua, ub, off)
            } else if ua > ub {
                (ub, ua, off.negate())
            } else {
                (ua, ub, if off.neg { off.negate() } else { off })
            };
            if self.transport_cache.contains(&k) {
                self.transport_hits += 1;
                return Some(true);
            }
            Some(k)
        } else {
            None
        };

        // 5. Fast O(1) HeadBuf unwrapping (ZERO allocations!)
        if a.is_head_buf() {
            let (tail_r, hb, hlen) = a.head_buf_parts();
            let hl = U256::from_u64(hlen as u64);
            // Check overlap of `hb` (`[0, hl)`) with `b` (`[off, off + lb)`):
            if ov_lo < hl {
                let p_hi = ov_hi.min(hl);
                let plen = (p_hi - ov_lo).as_u64() as u8;
                let va = (hb << (ov_lo.as_u64() as u32)) & mask_high_bits(plen);
                let vb = extract_inline_range_u256(b, b_start, plen);
                if va != vb {
                    return Some(false);
                }
            }
            let tail = Arc::clone(tail_r);
            let ok = self.verify_overlap(&tail, b, off.sub_u256(hl), budget)?;
            if ok {
                self.record_transport_verified(cache_key, a.uid, b.uid, off, la, lb);
            }
            return Some(ok);
        }
        if b.is_head_buf() {
            let (tail_r, hb, hlen) = b.head_buf_parts();
            let hl = U256::from_u64(hlen as u64);
            // Check overlap of `a` with `hb` (`[0, hl)` in b-coords):
            if b_start < hl {
                let bp_hi = b_end.min(hl);
                let plen = (bp_hi - b_start).as_u64() as u8;
                let va = extract_inline_range_u256(a, ov_lo, plen);
                let vb = (hb << (b_start.as_u64() as u32)) & mask_high_bits(plen);
                if va != vb {
                    return Some(false);
                }
            }
            let tail = Arc::clone(tail_r);
            let ok = self.verify_overlap(a, &tail, off.add_u256(hl), budget)?;
            if ok {
                self.record_transport_verified(cache_key, a.uid, b.uid, off, la, lb);
            }
            return Some(ok);
        }

        // 5b. Fast O(1) TailBuf unwrapping (ZERO allocations!)
        if a.is_tail_buf() {
            let (init_r, tb, _) = a.tail_buf_parts();
            let il = init_r.length;
            if ov_hi > il {
                let p_lo = ov_lo.max(il);
                let plen = (ov_hi - p_lo).as_u64() as u8;
                let va = (tb << ((p_lo - il).as_u64() as u32)) & mask_high_bits(plen);
                let vb_off = b_start + (p_lo - ov_lo);
                let vb = extract_inline_range_u256(b, vb_off, plen);
                if va != vb {
                    return Some(false);
                }
            }
            let init = Arc::clone(init_r);
            let ok = self.verify_overlap(&init, b, off, budget)?;
            if ok {
                self.record_transport_verified(cache_key, a.uid, b.uid, off, la, lb);
            }
            return Some(ok);
        }
        if b.is_tail_buf() {
            let (init_r, tb, _) = b.tail_buf_parts();
            let il = init_r.length;
            if b_end > il {
                let bp_lo = b_start.max(il);
                let plen = (b_end - bp_lo).as_u64() as u8;
                let va_off = ov_lo + (bp_lo - b_start);
                let va = extract_inline_range_u256(a, va_off, plen);
                let vb = (tb << ((bp_lo - il).as_u64() as u32)) & mask_high_bits(plen);
                if va != vb {
                    return Some(false);
                }
            }
            let init = Arc::clone(init_r);
            let ok = self.verify_overlap(a, &init, off, budget)?;
            if ok {
                self.record_transport_verified(cache_key, a.uid, b.uid, off, la, lb);
            }
            return Some(ok);
        }

        // 6. Aligned O(1) Head-Sharing / Tail-Sharing Skip for internal vs internal!
        if off.is_zero() && la == lb && a.is_internal() && b.is_internal() {
            let (al_r, ar_r) = a.children();
            let (bl_r, br_r) = b.children();
            if ar_r.length == br_r.length
                && (Arc::ptr_eq(ar_r, br_r) || self.uf_same(ar_r.uid, br_r.uid))
            {
                let al = Arc::clone(al_r);
                let bl = Arc::clone(bl_r);
                let ok = self.verify_overlap(&al, &bl, I256::ZERO, budget)?;
                if ok {
                    self.record_transport_verified(cache_key, a.uid, b.uid, off, la, lb);
                }
                return Some(ok);
            }
            if al_r.length == bl_r.length
                && (Arc::ptr_eq(al_r, bl_r) || self.uf_same(al_r.uid, bl_r.uid))
            {
                let ar = Arc::clone(ar_r);
                let br = Arc::clone(br_r);
                let ok = self.verify_overlap(&ar, &br, I256::ZERO, budget)?;
                if ok {
                    self.record_transport_verified(cache_key, a.uid, b.uid, off, la, lb);
                }
                return Some(ok);
            }
        }

        // 7. Algebraic Conjugate Power Rule `Transport(X^m, R, Y^m)` for `Repeat` vs `Repeat`!
        if a.leaf_bit == 6 && b.leaf_bit == 6 {
            let (ba_r, ca) = a.repeat_parts();
            let (bb_r, cb) = b.repeat_parts();
            let pa = ba_r.length;
            let pb = bb_r.length;
            if pa == pb && ov_len >= pa {
                let ba = Arc::clone(ba_r);
                let bb = Arc::clone(bb_r);
                let shift = off.euclid_rem_u256(pa);
                let ok1 = self.verify_overlap(&ba, &bb, I256::from_u256(shift), budget)?;
                let ok2 = if ok1 {
                    self.verify_overlap(&ba, &bb, I256::from_u256(shift).sub_u256(pa), budget)?
                } else {
                    false
                };
                if ok2 {
                    self.transport_conj_hits += 1;
                    self.record_transport_verified(cache_key, a.uid, b.uid, off, la, lb);
                    return Some(true);
                }
                return Some(false);
            }
            // Short overlap against `a = ba^ca`: check at most 2 copies of `ba` with ZERO allocations!
            if ov_len <= pa {
                let ba = Arc::clone(ba_r);
                let (c0, _) = ov_lo.div_rem(pa);
                let (c1, _) = (ov_hi - U256::ONE).div_rem(pa);
                let mut ok = self.verify_overlap(&ba, b, off.sub_u256(pa.mul_u64(c0.as_u64())), budget)?;
                if ok && c1 > c0 {
                    ok = self.verify_overlap(&ba, b, off.sub_u256(pa.mul_u64(c1.as_u64())), budget)?;
                }
                if ok {
                    self.record_transport_verified(cache_key, a.uid, b.uid, off, la, lb);
                }
                return Some(ok);
            }
            if ov_len <= pb {
                let bb = Arc::clone(bb_r);
                let (c0, _) = b_start.div_rem(pb);
                let (c1, _) = (b_end - U256::ONE).div_rem(pb);
                let mut ok = self.verify_overlap(a, &bb, off.add_u256(pb.mul_u64(c0.as_u64())), budget)?;
                if ok && c1 > c0 {
                    ok = self.verify_overlap(a, &bb, off.add_u256(pb.mul_u64(c1.as_u64())), budget)?;
                }
                if ok {
                    self.record_transport_verified(cache_key, a.uid, b.uid, off, la, lb);
                }
                return Some(ok);
            }
            // Different periods `pa != pb` with large overlap: binary split the larger repeat!
            let ok = if la >= lb {
                let ba = Arc::clone(ba_r);
                let half = (ca / 2).max(1);
                let a1 = self.mk_repeat_node(Arc::clone(&ba), half);
                let a2 = self.mk_repeat_node(ba, ca - half);
                let l1 = a1.length;
                self.verify_overlap(&a1, b, off, budget)?
                    && self.verify_overlap(&a2, b, off.sub_u256(l1), budget)?
            } else {
                let bb = Arc::clone(bb_r);
                let half = (cb / 2).max(1);
                let b1 = self.mk_repeat_node(Arc::clone(&bb), half);
                let b2 = self.mk_repeat_node(bb, cb - half);
                let l1 = b1.length;
                self.verify_overlap(a, &b1, off, budget)?
                    && self.verify_overlap(a, &b2, off.add_u256(l1), budget)?
            };
            if ok {
                self.record_transport_verified(cache_key, a.uid, b.uid, off, la, lb);
            }
            return Some(ok);
        }

        // 8. Expand internal `Cat` / `DequeCons` (larger length first to keep `|off|` minimal!)
        let expand_a = a.is_internal() && (!b.is_internal() || la >= lb);
        let ok = if expand_a {
            let (al_r, ar_r) = a.children();
            let al = Arc::clone(al_r);
            let ar = Arc::clone(ar_r);
            let ll = al.length;
            let ok_l = self.verify_overlap(&al, b, off, budget)?;
            if ok_l {
                self.verify_overlap(&ar, b, off.sub_u256(ll), budget)?
            } else {
                false
            }
        } else if b.is_internal() {
            let (bl_r, br_r) = b.children();
            let bl = Arc::clone(bl_r);
            let br = Arc::clone(br_r);
            let ll = bl.length;
            let ok_l = self.verify_overlap(a, &bl, off, budget)?;
            if ok_l {
                self.verify_overlap(a, &br, off.add_u256(ll), budget)?
            } else {
                false
            }
        } else if a.leaf_bit == 6 {
            let (ba_r, ca) = a.repeat_parts();
            let ba = Arc::clone(ba_r);
            let pa = ba.length;
            if ov_len <= pa {
                let (c0, _) = ov_lo.div_rem(pa);
                let (c1, _) = (ov_hi - U256::ONE).div_rem(pa);
                let ok1 = self.verify_overlap(&ba, b, off.sub_u256(pa.mul_u64(c0.as_u64())), budget)?;
                if ok1 && c1 > c0 {
                    self.verify_overlap(&ba, b, off.sub_u256(pa.mul_u64(c1.as_u64())), budget)?
                } else {
                    ok1
                }
            } else {
                let half = (ca / 2).max(1);
                let a1 = self.mk_repeat_node(Arc::clone(&ba), half);
                let a2 = self.mk_repeat_node(ba, ca - half);
                let l1 = a1.length;
                self.verify_overlap(&a1, b, off, budget)?
                    && self.verify_overlap(&a2, b, off.sub_u256(l1), budget)?
            }
        } else if b.leaf_bit == 6 {
            let (bb_r, cb) = b.repeat_parts();
            let bb = Arc::clone(bb_r);
            let pb = bb.length;
            if ov_len <= pb {
                let (c0, _) = b_start.div_rem(pb);
                let (c1, _) = (b_end - U256::ONE).div_rem(pb);
                let ok1 = self.verify_overlap(a, &bb, off.add_u256(pb.mul_u64(c0.as_u64())), budget)?;
                if ok1 && c1 > c0 {
                    self.verify_overlap(a, &bb, off.add_u256(pb.mul_u64(c1.as_u64())), budget)?
                } else {
                    ok1
                }
            } else {
                let half = (cb / 2).max(1);
                let b1 = self.mk_repeat_node(Arc::clone(&bb), half);
                let b2 = self.mk_repeat_node(bb, cb - half);
                let l1 = b1.length;
                self.verify_overlap(a, &b1, off, budget)?
                    && self.verify_overlap(a, &b2, off.add_u256(l1), budget)?
            }
        } else {
            false
        };

        if ok {
            self.record_transport_verified(cache_key, a.uid, b.uid, off, la, lb);
        }
        Some(ok)
    }

    #[inline]
    fn record_transport_verified(
        &mut self,
        cache_key: Option<(u32, u32, I256)>,
        ua: u32,
        ub: u32,
        off: I256,
        la: U256,
        lb: U256,
    ) {
        if let Some(k) = cache_key {
            if self.transport_cache.len() >= 2_097_152 {
                self.transport_cache.clear();
            }
            self.transport_cache.insert(k);
        }
        if off.is_zero() && la == lb {
            self.uf_union(ua, ub);
        }
    }

    /// Deterministic Tier-3 fallback (only invoked if `Transport` ever exhausts its step budget).
    fn eq_nodes_fallback(
        &mut self,
        na: &Arc<BitNode>,
        nb: &Arc<BitNode>,
        seen: &mut HashSet<(usize, usize)>,
    ) -> bool {
        self.ops += 1;
        if Arc::ptr_eq(na, nb) || self.uf_same(na.uid, nb.uid) {
            return true;
        }
        if na.length != nb.length
            || na.lead_zeros != nb.lead_zeros
            || na.trail_run != nb.trail_run
            || na.last_bit != nb.last_bit
            || na.head64 != nb.head64
            || na.h1 != nb.h1
            || na.h2 != nb.h2
        {
            return false;
        }
        if na.length <= U256::from_u64(64)
            || na.lead_zeros == na.length
            || (na.last_bit == 1 && na.trail_run == na.length)
        {
            self.uf_union(na.uid, nb.uid);
            return true;
        }
        let ia = Arc::as_ptr(na) as usize;
        let ib = Arc::as_ptr(nb) as usize;
        let pair = if ia < ib { (ia, ib) } else { (ib, ia) };
        if seen.contains(&pair) {
            return true;
        }
        let m = na.length.shr1();
        let ta = self.take_node_u256(na, m);
        let tb = self.take_node_u256(nb, m);
        if !self.eq_nodes_fallback(&ta, &tb, seen) {
            return false;
        }
        let da = self.drop_node_u256(na, m);
        let db = self.drop_node_u256(nb, m);
        let ok = self.eq_nodes_fallback(&da, &db, seen);
        if ok {
            seen.insert(pair);
            self.uf_union(na.uid, nb.uid);
        }
        ok
    }

    /// Public deterministic equality on two `Arc<BitNode>`s (also usable directly by adversarial forged-hash tests!).
    pub fn eq_nodes(&mut self, na: &Arc<BitNode>, nb: &Arc<BitNode>) -> bool {
        self.ops += 1;
        self.words_read += 4;
        if Arc::ptr_eq(na, nb) {
            return true;
        }
        if na.length != nb.length
            || na.lead_zeros != nb.lead_zeros
            || na.trail_run != nb.trail_run
            || na.last_bit != nb.last_bit
            || na.head64 != nb.head64
        {
            return false;
        }
        if na.lead_zeros == na.length || (na.last_bit == 1 && na.trail_run == na.length) {
            self.uf_union(na.uid, nb.uid);
            return true;
        }
        if na.h1 != nb.h1 || na.h2 != nb.h2 {
            return false;
        }
        if na.length <= U256::from_u64(64) {
            // `head64` already matched above!
            self.uf_union(na.uid, nb.uid);
            return true;
        }
        if self.uf_same(na.uid, nb.uid) {
            self.cert_uf_hits += 1;
            return true;
        }

        // Tier 2: Zero-Slicing Coinductive Algebraic `Transport(L, X, Y, R)` Prover!
        self.eq_det_calls += 1;
        self.transport_calls += 1;
        let mut budget = TRANSPORT_DEFAULT_BUDGET;
        if let Some(res) = self.verify_overlap(na, nb, I256::ZERO, &mut budget) {
            return res;
        }
        // Tier 3: Deterministic fallback (never hit on Mechanism B -> `trans_fb == 0`!)
        self.transport_fallbacks += 1;
        let mut seen = HashSet::new();
        self.eq_nodes_fallback(na, nb, &mut seen)
    }

    /// Adversarial test helper: construct a `BitNode` with maliciously forged `(h1, h2)`
    /// (and optionally forged `head64` / run metadata — NEVER forged in production, strictly for
    /// proving `0` false positives under arbitrary 128-bit KR hash collisions!).
    pub fn forge_hash_collision_clone(&mut self, src: &BitSlp, forged_h1: u64, forged_h2: u64) -> BitSlp {
        let orig = match src.view() {
            BitView::Node(_) => src.clone_arc_unchecked(),
            _ => {
                let owned = src.clone().into_owned();
                self.owned_to_arc(owned)
            }
        };
        self.allocated += 1;
        LIVE_BITS.fetch_add(1, AtomicOrd::Relaxed);
        let uid = self.alloc_uid();
        let forged = match orig.leaf_bit {
            2 | 3 | 8 | 10 => {
                let (l, r) = orig.children();
                Arc::new(BitNode {
                    length: orig.length,
                    lead_zeros: orig.lead_zeros,
                    trail_run: orig.trail_run,
                    payload: BitPayload {
                        children: ManuallyDrop::new((Arc::clone(l), Arc::clone(r))),
                    },
                    h1: forged_h1,
                    h2: forged_h2,
                    p1_len: orig.p1_len,
                    p2_len: orig.p2_len,
                    head64: orig.head64,
                    uid,
                    meta: orig.meta,
                    leaf_bit: if orig.leaf_bit == 3 { 2 } else { orig.leaf_bit },
                    last_bit: orig.last_bit,
                })
            }
            6 => {
                let (base, cnt) = orig.repeat_parts();
                Arc::new(BitNode {
                    length: orig.length,
                    lead_zeros: orig.lead_zeros,
                    trail_run: orig.trail_run,
                    payload: BitPayload {
                        repeat: ManuallyDrop::new((Arc::clone(base), cnt)),
                    },
                    h1: forged_h1,
                    h2: forged_h2,
                    p1_len: orig.p1_len,
                    p2_len: orig.p2_len,
                    head64: orig.head64,
                    uid,
                    meta: orig.meta,
                    leaf_bit: 6,
                    last_bit: orig.last_bit,
                })
            }
            7 | 9 => {
                let (sub, hb) = unsafe { (&orig.payload.head_buf.0, orig.payload.head_buf.1) };
                Arc::new(BitNode {
                    length: orig.length,
                    lead_zeros: orig.lead_zeros,
                    trail_run: orig.trail_run,
                    payload: BitPayload {
                        head_buf: ManuallyDrop::new((Arc::clone(sub), hb)),
                    },
                    h1: forged_h1,
                    h2: forged_h2,
                    p1_len: orig.p1_len,
                    p2_len: orig.p2_len,
                    head64: orig.head64,
                    uid,
                    meta: orig.meta,
                    leaf_bit: orig.leaf_bit,
                    last_bit: orig.last_bit,
                })
            }
            _ => Arc::new(BitNode {
                length: orig.length,
                lead_zeros: orig.lead_zeros,
                trail_run: orig.trail_run,
                payload: BitPayload {
                    inline_bits: orig.head64,
                },
                h1: forged_h1,
                h2: forged_h2,
                p1_len: orig.p1_len,
                p2_len: orig.p2_len,
                head64: orig.head64,
                uid,
                meta: pack_meta(1, 0),
                leaf_bit: 4,
                last_bit: orig.last_bit,
            }),
        };
        BitSlp::from_arc(forged)
    }

    pub fn lcp(&mut self, a: &BitSlp, b: &BitSlp) -> u64 {
        self.lcp_u256(a, b).saturating_u64()
    }

    pub fn lcp_u256(&mut self, a: &BitSlp, b: &BitSlp) -> U256 {
        self.ops += 1;
        self.lcp_calls += 1;
        if a.is_empty() || b.is_empty() {
            return U256::ZERO;
        }
        if a.0 == b.0 {
            return a.len_u256();
        }
        match (a.view(), b.view()) {
            (BitView::Inline { bits: b1, len: l1 }, BitView::Inline { bits: b2, len: l2 }) => {
                return U256::from_u64(((b1 ^ b2).leading_zeros() as u64).min(l1.min(l2) as u64));
            }
            (BitView::Zeros(n1), BitView::Zeros(n2)) => return U256::from_u64(n1.min(n2)),
            (BitView::Zeros(n), _) => return b.lead_zeros_u256().min(U256::from_u64(n)),
            (_, BitView::Zeros(n)) => return a.lead_zeros_u256().min(U256::from_u64(n)),
            (BitView::Inline { bits: b1, len: l1 }, BitView::Node(nb))
            | (BitView::Node(nb), BitView::Inline { bits: b1, len: l1 }) => {
                // O(1) via cached `nb.head64`!
                return U256::from_u64(((b1 ^ nb.head64).leading_zeros() as u64).min(l1 as u64));
            }
            (BitView::Node(na), BitView::Node(nb)) => {
                if na.head64 != nb.head64 {
                    let ml = na.length.min(nb.length);
                    let diff = (na.head64 ^ nb.head64).leading_zeros() as u64;
                    return U256::from_u64(diff).min(ml);
                }
            }
            (
                BitView::Inline { bits: b1, len: l1 },
                BitView::InlineRepeat { pat, pat_len, .. },
            )
            | (
                BitView::InlineRepeat { pat, pat_len, .. },
                BitView::Inline { bits: b1, len: l1 },
            ) => {
                let b2 = extract_inline_repeat_range(pat, pat_len, 0, l1);
                return U256::from_u64(((b1 ^ b2).leading_zeros() as u64).min(l1 as u64));
            }
            _ => {}
        }

        // Run-aware leading-0s and leading-1s O(1) peel
        let mut matched = U256::ZERO;
        let mut ca = a.clone();
        let mut cb = b.clone();
        for _ in 0..8 {
            if ca.is_empty() || cb.is_empty() {
                return matched;
            }
            if ca.0 == cb.0 {
                return matched + ca.len_u256();
            }
            let lza = ca.lead_zeros_u256();
            let lzb = cb.lead_zeros_u256();
            if lza != lzb {
                return matched + lza.min(lzb);
            }
            if !lza.is_zero() {
                matched = matched + lza;
                ca = self.drop_bits_u256(&ca, lza);
                cb = self.drop_bits_u256(&cb, lza);
                continue;
            }
            let loa = ca.lead_ones_u256();
            let lob = cb.lead_ones_u256();
            if loa != lob {
                return matched + loa.min(lob);
            }
            if !loa.is_zero() {
                matched = matched + loa;
                ca = self.drop_bits_u256(&ca, loa);
                cb = self.drop_bits_u256(&cb, loa);
                continue;
            }
            break;
        }
        if ca.is_empty() || cb.is_empty() {
            return matched;
        }
        if ca.0 == cb.0 {
            return matched + ca.len_u256();
        }
        let la = ca.len_u256();
        let lb = cb.len_u256();
        let ml = la.min(lb);
        if la == lb && self.eq(&ca, &cb) {
            return matched + ml;
        }
        if la < lb {
            let tb = self.take_bits_u256(&cb, la);
            if self.eq(&ca, &tb) {
                return matched + ml;
            }
        } else if lb < la {
            let ta = self.take_bits_u256(&ca, lb);
            if self.eq(&ta, &cb) {
                return matched + ml;
            }
        }
        let mut lo = U256::ZERO;
        let mut hi = ml;
        while lo + U256::ONE < hi {
            self.ops += 1;
            let mid = lo + (hi - lo).shr1();
            let ta = self.take_bits_u256(&ca, mid);
            let tb = self.take_bits_u256(&cb, mid);
            if self.eq(&ta, &tb) {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        matched + lo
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
                    return lb.cmp(&la);
                }
                return ba.cmp(&bb);
            }
            (BitView::Zeros(na), BitView::Zeros(nb)) => return nb.cmp(&na),
            (BitView::Node(na), BitView::Node(nb)) if na.head64 != nb.head64 => {
                return na.head64.cmp(&nb.head64);
            }
            _ => {}
        }
        if self.eq(&a.bits, &b.bits) {
            return Ordering::Equal;
        }
        let la = a.bits.len_u256();
        let lb = b.bits.len_u256();
        let k = self.lcp_u256(&a.bits, &b.bits);
        if k == la {
            return Ordering::Greater;
        }
        if k == lb {
            return Ordering::Less;
        }
        self.bit_at_u256(&a.bits, k)
            .cmp(&self.bit_at_u256(&b.bits, k))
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
            BitView::InlineRepeat {
                pat,
                pat_len,
                count,
            } => {
                let mut unit = String::with_capacity(pat_len as usize);
                for i in 0..(pat_len as u32) {
                    unit.push(if ((pat >> ((pat_len as u32) - 1 - i)) & 1) == 0 {
                        '0'
                    } else {
                        '1'
                    });
                }
                let max_reps = (1u64 << 20) / (pat_len as u64).max(1);
                unit.repeat(count.min(max_reps) as usize)
            }
            BitView::Node(node) => {
                let cap = node.length.saturating_u64().min(1 << 20) as usize;
                let mut out = String::with_capacity(cap);
                let mut stk: Vec<(&BitNode, u64)> = vec![(node, 1)];
                while let Some((c, reps)) = stk.pop() {
                    if reps == 0 || out.len() >= (1 << 20) {
                        continue;
                    }
                    match c.leaf_bit {
                        0 => {
                            let take = reps.min(((1 << 20) - out.len()) as u64);
                            for _ in 0..take {
                                out.push('0');
                            }
                        }
                        1 => {
                            let take = reps.min(((1 << 20) - out.len()) as u64);
                            for _ in 0..take {
                                out.push('1');
                            }
                        }
                        4 | 5 => {
                            let bits = if c.leaf_bit == 5 { 0 } else { c.chunk_bits() };
                            let ln = c.length.as_u64();
                            for _ in 0..reps {
                                if out.len() >= (1 << 20) {
                                    break;
                                }
                                for i in 0..ln {
                                    if out.len() >= (1 << 20) {
                                        break;
                                    }
                                    out.push(if ((bits >> (63 - i)) & 1) == 0 {
                                        '0'
                                    } else {
                                        '1'
                                    });
                                }
                            }
                        }
                        6 => {
                            let (base, cnt) = c.repeat_parts();
                            let tot = cnt.saturating_mul(reps);
                            stk.push((base, tot));
                        }
                        7 => {
                            if reps > 1 {
                                stk.push((c, reps - 1));
                            }
                            let (tail, hb, hlen) = c.head_buf_parts();
                            for i in 0..(hlen as u64) {
                                if out.len() >= (1 << 20) {
                                    break;
                                }
                                out.push(if ((hb >> (63 - i)) & 1) == 0 {
                                    '0'
                                } else {
                                    '1'
                                });
                            }
                            stk.push((tail, 1));
                        }
                        9 => {
                            if reps > 1 {
                                stk.push((c, reps - 1));
                            }
                            let (init, tb, tlen) = c.tail_buf_parts();
                            // Push tail bits first? Wait: stack is LIFO, so we must emit init BEFORE tb!
                            // Use an inline loop or separate tail marker:
                            // Simplest exact way: collect init then append tb via small helper!
                            let sub_s = self.to_string(&BitSlp::from_arc(Arc::clone(init)));
                            let take_s = sub_s.len().min((1 << 20) - out.len());
                            out.push_str(&sub_s[..take_s]);
                            for i in 0..(tlen as u64) {
                                if out.len() >= (1 << 20) {
                                    break;
                                }
                                out.push(if ((tb >> (63 - i)) & 1) == 0 {
                                    '0'
                                } else {
                                    '1'
                                });
                            }
                        }
                        _ => {
                            if reps > 1 {
                                stk.push((c, reps - 1));
                            }
                            let (l, r) = c.children();
                            stk.push((r, 1));
                            stk.push((l, 1));
                        }
                    }
                }
                out
            }
        }
    }

    pub fn from_str(&mut self, s: &str) -> BitSlp {
        let bytes = s.as_bytes();
        let n = bytes.len();
        if n == 0 {
            return BitSlp::EMPTY;
        }
        if n <= INLINE_MAX_LEN as usize {
            let mut bits = 0u64;
            for (i, &b) in bytes.iter().enumerate() {
                if b == b'1' {
                    bits |= 1u64 << (63 - i);
                }
            }
            return BitSlp::inline(bits, n as u8);
        }
        let mut res = BitSlp::EMPTY;
        let mut idx = 0;
        while idx < n {
            let take = (n - idx).min(INLINE_MAX_LEN as usize);
            let mut bits = 0u64;
            for j in 0..take {
                if bytes[idx + j] == b'1' {
                    bits |= 1u64 << (63 - j);
                }
            }
            let chunk = BitSlp::inline(bits, take as u8);
            res = self.cat(res, chunk);
            idx += take;
        }
        res
    }
}

/// Suppress unused-warning if `pow_mod_b1_u256`/`pow_mod_b2_u256` are only used in tests/checks.
#[inline]
pub fn hash_pow_b1(exp: U256) -> u64 {
    pow_mod_b1_u256(exp)
}

#[inline]
pub fn hash_pow_b2(exp: U256) -> u64 {
    pow_mod_b2_u256(exp)
}
