//! 100% Safe Hybrid Arbitrary-Precision `BitLen` (24B, 0 heap `< 2^128`) & `BitOff` (24B),
//! 1024-Bit Precomputed Zero-Alloc Karp-Rabin Tables, Fast `FxHash`, and Deterministic PRNG.
//!
//! Zero external crates, `#![forbid(unsafe_code)]`, tracked `LIVE_BIGS == 0` reclamation audit.

use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::fmt;
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::ops::{Add, Sub};
use std::sync::atomic::{AtomicIsize, Ordering as AtomicOrd};
use std::sync::Arc;

pub const P1: u64 = (1u64 << 61) - 1;
pub const P2: u64 = 1_000_000_000_000_000_003;
pub const B1: u64 = 1_315_423_911;
pub const B2: u64 = 2_654_435_761;

// =============================================================================
// Fast Non-Cryptographic FxHash & Deterministic SplitMix64 PRNG
// =============================================================================

#[derive(Default)]
pub struct FxHasher {
    hash: u64,
}

const FX_K: u64 = 0x517c_c1b7_2722_0a95;

impl FxHasher {
    #[inline(always)]
    fn add_to_hash(&mut self, i: u64) {
        self.hash = (self.hash.rotate_left(5) ^ i).wrapping_mul(FX_K);
    }
}

impl Hasher for FxHasher {
    #[inline(always)]
    fn write(&mut self, mut bytes: &[u8]) {
        while bytes.len() >= 8 {
            let v = u64::from_ne_bytes([
                bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
            ]);
            self.add_to_hash(v);
            bytes = &bytes[8..];
        }
        if bytes.len() >= 4 {
            let v = u32::from_ne_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]) as u64;
            self.add_to_hash(v);
            bytes = &bytes[4..];
        }
        if bytes.len() >= 2 {
            let v = u16::from_ne_bytes([bytes[0], bytes[1]]) as u64;
            self.add_to_hash(v);
            bytes = &bytes[2..];
        }
        if !bytes.is_empty() {
            self.add_to_hash(bytes[0] as u64);
        }
    }

    #[inline(always)]
    fn write_u8(&mut self, i: u8) {
        self.add_to_hash(i as u64);
    }
    #[inline(always)]
    fn write_u16(&mut self, i: u16) {
        self.add_to_hash(i as u64);
    }
    #[inline(always)]
    fn write_u32(&mut self, i: u32) {
        self.add_to_hash(i as u64);
    }
    #[inline(always)]
    fn write_u64(&mut self, i: u64) {
        self.add_to_hash(i);
    }
    #[inline(always)]
    fn write_u128(&mut self, i: u128) {
        self.add_to_hash(i as u64);
        self.add_to_hash((i >> 64) as u64);
    }
    #[inline(always)]
    fn write_usize(&mut self, i: usize) {
        self.add_to_hash(i as u64);
    }
    #[inline(always)]
    fn write_i64(&mut self, i: i64) {
        self.add_to_hash(i as u64);
    }
    #[inline(always)]
    fn finish(&self) -> u64 {
        self.hash
    }
}

pub type FxBuildHasher = BuildHasherDefault<FxHasher>;
pub type FxHashMap<K, V> = HashMap<K, V, FxBuildHasher>;
pub type FxHashSet<K> = HashSet<K, FxBuildHasher>;

#[inline]
pub fn fx_hash_u64(x: u64) -> u64 {
    x.wrapping_mul(FX_K) ^ (x >> 32)
}

#[derive(Clone, Debug)]
pub struct Rng64 {
    state: u64,
}

impl Rng64 {
    pub fn new(seed: u64) -> Self {
        Self {
            state: seed.wrapping_add(0x9e37_79b9_7f4a_7c15),
        }
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    #[inline]
    pub fn gen_range(&mut self, n: usize) -> usize {
        debug_assert!(n > 0);
        (self.next_u64() % (n as u64)) as usize
    }

    #[inline]
    pub fn gen_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }
}

// =============================================================================
// Safe Hybrid Arbitrary-Precision `BitLen` (24B) & `BitOff` (24B)
// =============================================================================

const BIG_INLINE_LIMBS: usize = 12; // 768 bits (> 1.5e231) with 0 secondary Vec alloc!

/// Global live heap `BigUInt` counter for deterministic 0-leak audit (`live_bigs == 0`).
pub static LIVE_BIGS: AtomicIsize = AtomicIsize::new(0);

#[inline]
pub fn live_bigs_count() -> isize {
    LIVE_BIGS.load(AtomicOrd::Relaxed)
}

/// Arbitrary-precision unsigned integer strictly `>= 2^128` (canonical: `len >= 3`, top limb != 0).
pub struct BigUInt {
    len: u32,
    bit_len: u32,
    hash63: u64,
    inline: [u64; BIG_INLINE_LIMBS],
    extra: Vec<u64>,
}

impl BigUInt {
    #[inline(always)]
    fn num_limbs(&self) -> usize {
        self.len as usize
    }

    #[inline(always)]
    fn limb(&self, idx: usize) -> u64 {
        if idx < BIG_INLINE_LIMBS {
            self.inline[idx]
        } else {
            self.extra[idx - BIG_INLINE_LIMBS]
        }
    }

    #[inline]
    fn limbs_eq(&self, other: &Self) -> bool {
        if self.hash63 != other.hash63 || self.len != other.len || self.bit_len != other.bit_len {
            return false;
        }
        let n = self.len as usize;
        let inl = n.min(BIG_INLINE_LIMBS);
        if self.inline[..inl] != other.inline[..inl] {
            return false;
        }
        if n > BIG_INLINE_LIMBS {
            self.extra == other.extra
        } else {
            true
        }
    }

    #[inline]
    fn limbs_cmp(&self, other: &Self) -> Ordering {
        if self.bit_len != other.bit_len {
            return self.bit_len.cmp(&other.bit_len);
        }
        let mut i = self.len as usize;
        while i > 0 {
            i -= 1;
            let a = self.limb(i);
            let b = other.limb(i);
            if a != b {
                return a.cmp(&b);
            }
        }
        Ordering::Equal
    }

    fn new_arc(limbs: &[u64]) -> Arc<Self> {
        let n = limbs.len();
        debug_assert!(n >= 3 && limbs[n - 1] != 0);
        let top = limbs[n - 1];
        let bit_len = ((n as u32) * 64) - top.leading_zeros();
        let mut inline = [0u64; BIG_INLINE_LIMBS];
        let inl = n.min(BIG_INLINE_LIMBS);
        inline[..inl].copy_from_slice(&limbs[..inl]);
        let extra = if n > BIG_INLINE_LIMBS {
            limbs[BIG_INLINE_LIMBS..].to_vec()
        } else {
            Vec::new()
        };
        let hash63 = hash_limbs_63(limbs);
        LIVE_BIGS.fetch_add(1, AtomicOrd::Relaxed);
        Arc::new(Self {
            len: n as u32,
            bit_len,
            hash63,
            inline,
            extra,
        })
    }
}

impl Drop for BigUInt {
    #[inline]
    fn drop(&mut self) {
        LIVE_BIGS.fetch_sub(1, AtomicOrd::Relaxed);
    }
}

#[inline]
fn hash_limbs_63(limbs: &[u64]) -> u64 {
    let mut h = (limbs.len() as u64).wrapping_mul(FX_K);
    for &w in limbs {
        h = (h.rotate_left(5) ^ w).wrapping_mul(FX_K);
    }
    h & !(1u64 << 63)
}

/// 100% safe hybrid arbitrary-precision unsigned bit length (`24B` on 64-bit, ZERO heap alloc `< 2^128`).
#[derive(Clone)]
pub enum BitLen {
    /// Zero-allocation inline 128-bit unsigned integer `(lo, hi)` representing `lo + (hi << 64)`.
    Inline(u64, u64),
    /// Heap-allocated arbitrary-precision integer strictly `>= 2^128`.
    Big(Arc<BigUInt>),
}

impl Default for BitLen {
    #[inline(always)]
    fn default() -> Self {
        Self::ZERO
    }
}

impl BitLen {
    pub const ZERO: Self = Self::Inline(0, 0);
    pub const ONE: Self = Self::Inline(1, 0);

    #[inline(always)]
    pub const fn from_u64(v: u64) -> Self {
        Self::Inline(v, 0)
    }

    #[inline(always)]
    pub const fn from_u128(v: u128) -> Self {
        Self::Inline(v as u64, (v >> 64) as u64)
    }

    #[inline(always)]
    pub const fn is_inline(&self) -> bool {
        matches!(self, Self::Inline(_, _))
    }

    #[inline(always)]
    pub const fn is_big(&self) -> bool {
        matches!(self, Self::Big(_))
    }

    #[inline(always)]
    pub const fn is_zero(&self) -> bool {
        matches!(self, Self::Inline(0, 0))
    }

    #[inline(always)]
    pub const fn is_one(&self) -> bool {
        matches!(self, Self::Inline(1, 0))
    }

    #[inline(always)]
    pub const fn fits_u64(&self) -> bool {
        matches!(self, Self::Inline(_, 0))
    }

    #[inline(always)]
    pub const fn as_u64(&self) -> u64 {
        match *self {
            Self::Inline(lo, 0) => lo,
            _ => {
                debug_assert!(false, "BitLen::as_u64 overflow");
                u64::MAX
            }
        }
    }

    #[inline(always)]
    pub const fn saturating_u64(&self) -> u64 {
        match *self {
            Self::Inline(lo, 0) => lo,
            _ => u64::MAX,
        }
    }

    #[inline(always)]
    pub const fn fits_u128(&self) -> bool {
        matches!(self, Self::Inline(_, _))
    }

    #[inline(always)]
    pub const fn as_u128(&self) -> u128 {
        match *self {
            Self::Inline(lo, hi) => ((hi as u128) << 64) | (lo as u128),
            Self::Big(_) => {
                debug_assert!(false, "BitLen::as_u128 overflow");
                u128::MAX
            }
        }
    }

    #[inline(always)]
    pub fn low_u64(&self) -> u64 {
        match self {
            Self::Inline(lo, _) => *lo,
            Self::Big(b) => b.inline[0],
        }
    }

    /// Construct canonical `BitLen` from little-endian 64-bit limbs.
    pub fn from_limbs(mut limbs: &[u64]) -> Self {
        while !limbs.is_empty() && limbs[limbs.len() - 1] == 0 {
            limbs = &limbs[..limbs.len() - 1];
        }
        match limbs.len() {
            0 => Self::ZERO,
            1 => Self::Inline(limbs[0], 0),
            2 => Self::Inline(limbs[0], limbs[1]),
            _ => Self::Big(BigUInt::new_arc(limbs)),
        }
    }

    #[inline]
    pub fn num_limbs(&self) -> usize {
        match self {
            Self::Inline(0, 0) => 0,
            Self::Inline(_, 0) => 1,
            Self::Inline(_, _) => 2,
            Self::Big(b) => b.num_limbs(),
        }
    }

    #[inline]
    pub fn limb(&self, idx: usize) -> u64 {
        match self {
            Self::Inline(lo, hi) => match idx {
                0 => *lo,
                1 => *hi,
                _ => 0,
            },
            Self::Big(b) => {
                if idx < b.num_limbs() {
                    b.limb(idx)
                } else {
                    0
                }
            }
        }
    }

    #[inline]
    pub fn bit_len(&self) -> u32 {
        match self {
            Self::Inline(lo, hi) => {
                if *hi != 0 {
                    128 - hi.leading_zeros()
                } else {
                    64 - lo.leading_zeros()
                }
            }
            Self::Big(b) => b.bit_len,
        }
    }

    #[inline]
    pub fn bit(&self, idx: u32) -> bool {
        let wi = (idx >> 6) as usize;
        let bi = idx & 63;
        ((self.limb(wi) >> bi) & 1) != 0
    }

    #[inline]
    pub fn trailing_zeros(&self) -> u32 {
        match self {
            Self::Inline(lo, hi) => {
                if *lo != 0 {
                    lo.trailing_zeros()
                } else if *hi != 0 {
                    64 + hi.trailing_zeros()
                } else {
                    0
                }
            }
            Self::Big(b) => {
                let n = b.num_limbs();
                for i in 0..n {
                    let w = b.limb(i);
                    if w != 0 {
                        return (i as u32) * 64 + w.trailing_zeros();
                    }
                }
                0
            }
        }
    }

    #[inline]
    pub fn to_f64(&self) -> f64 {
        match self {
            Self::Inline(lo, hi) => (((*hi as u128) << 64) | (*lo as u128)) as f64,
            Self::Big(b) => {
                let n = b.num_limbs();
                let mut acc = 0.0f64;
                let scale = 18446744073709551616.0f64;
                let mut i = n;
                while i > 0 {
                    i -= 1;
                    acc = acc * scale + (b.limb(i) as f64);
                }
                acc
            }
        }
    }

    #[inline]
    pub fn add_ref(&self, rhs: &Self) -> Self {
        if self.is_zero() {
            return rhs.clone();
        }
        if rhs.is_zero() {
            return self.clone();
        }
        if let (Self::Inline(a0, a1), Self::Inline(b0, b1)) = (self, rhs) {
            let a = ((*a1 as u128) << 64) | (*a0 as u128);
            let b = ((*b1 as u128) << 64) | (*b0 as u128);
            let (s, carry) = a.overflowing_add(b);
            if !carry {
                return Self::Inline(s as u64, (s >> 64) as u64);
            }
            return Self::from_limbs(&[s as u64, (s >> 64) as u64, 1]);
        }
        let na = self.num_limbs();
        let nb = rhs.num_limbs();
        let n = na.max(nb);
        if n + 1 <= 16 {
            let mut out = [0u64; 16];
            let mut carry = 0u64;
            for i in 0..n {
                let (s1, c1) = self.limb(i).overflowing_add(rhs.limb(i));
                let (s2, c2) = s1.overflowing_add(carry);
                out[i] = s2;
                carry = (c1 as u64) + (c2 as u64);
            }
            let len = if carry != 0 {
                out[n] = carry;
                n + 1
            } else {
                n
            };
            Self::from_limbs(&out[..len])
        } else {
            let mut out = Vec::with_capacity(n + 1);
            let mut carry = 0u64;
            for i in 0..n {
                let (s1, c1) = self.limb(i).overflowing_add(rhs.limb(i));
                let (s2, c2) = s1.overflowing_add(carry);
                out.push(s2);
                carry = (c1 as u64) + (c2 as u64);
            }
            if carry != 0 {
                out.push(carry);
            }
            Self::from_limbs(&out)
        }
    }

    #[inline]
    pub fn sub_ref(&self, rhs: &Self) -> Self {
        debug_assert!(self >= rhs, "BitLen underflow: {} - {}", self, rhs);
        if rhs.is_zero() {
            return self.clone();
        }
        if let (Self::Inline(a0, a1), Self::Inline(b0, b1)) = (self, rhs) {
            let a = ((*a1 as u128) << 64) | (*a0 as u128);
            let b = ((*b1 as u128) << 64) | (*b0 as u128);
            let d = a - b;
            return Self::Inline(d as u64, (d >> 64) as u64);
        }
        let na = self.num_limbs();
        if na <= 16 {
            let mut out = [0u64; 16];
            let mut borrow = 0u64;
            for i in 0..na {
                let (d1, b1) = self.limb(i).overflowing_sub(rhs.limb(i));
                let (d2, b2) = d1.overflowing_sub(borrow);
                out[i] = d2;
                borrow = (b1 as u64) + (b2 as u64);
            }
            debug_assert_eq!(borrow, 0);
            Self::from_limbs(&out[..na])
        } else {
            let mut out = Vec::with_capacity(na);
            let mut borrow = 0u64;
            for i in 0..na {
                let (d1, b1) = self.limb(i).overflowing_sub(rhs.limb(i));
                let (d2, b2) = d1.overflowing_sub(borrow);
                out.push(d2);
                borrow = (b1 as u64) + (b2 as u64);
            }
            debug_assert_eq!(borrow, 0);
            Self::from_limbs(&out)
        }
    }

    #[inline]
    pub fn saturating_sub(&self, rhs: &Self) -> Self {
        if self <= rhs {
            Self::ZERO
        } else {
            self.sub_ref(rhs)
        }
    }

    #[inline]
    pub fn shr1(&self) -> Self {
        self.shr_u32(1)
    }

    #[inline]
    pub fn shr_u32(&self, shift: u32) -> Self {
        if shift == 0 || self.is_zero() {
            return self.clone();
        }
        if let Self::Inline(lo, hi) = *self {
            if shift >= 128 {
                return Self::ZERO;
            }
            let v = (((hi as u128) << 64) | (lo as u128)) >> shift;
            return Self::Inline(v as u64, (v >> 64) as u64);
        }
        let n = self.num_limbs();
        let word_shift = (shift >> 6) as usize;
        if word_shift >= n {
            return Self::ZERO;
        }
        let bit_shift = shift & 63;
        let out_n = n - word_shift;
        if out_n <= 16 {
            let mut out = [0u64; 16];
            if bit_shift == 0 {
                for i in 0..out_n {
                    out[i] = self.limb(i + word_shift);
                }
            } else {
                let inv = 64 - bit_shift;
                for i in 0..out_n {
                    let lo = self.limb(i + word_shift) >> bit_shift;
                    let hi = if i + word_shift + 1 < n {
                        self.limb(i + word_shift + 1) << inv
                    } else {
                        0
                    };
                    out[i] = lo | hi;
                }
            }
            Self::from_limbs(&out[..out_n])
        } else {
            let mut out = Vec::with_capacity(out_n);
            if bit_shift == 0 {
                for i in 0..out_n {
                    out.push(self.limb(i + word_shift));
                }
            } else {
                let inv = 64 - bit_shift;
                for i in 0..out_n {
                    let lo = self.limb(i + word_shift) >> bit_shift;
                    let hi = if i + word_shift + 1 < n {
                        self.limb(i + word_shift + 1) << inv
                    } else {
                        0
                    };
                    out.push(lo | hi);
                }
            }
            Self::from_limbs(&out)
        }
    }

    #[inline]
    pub fn shl_u32(&self, shift: u32) -> Self {
        if shift == 0 || self.is_zero() {
            return self.clone();
        }
        let n = self.num_limbs();
        let word_shift = (shift >> 6) as usize;
        let bit_shift = shift & 63;
        let out_n = n + word_shift + 1;
        if out_n <= 16 {
            let mut out = [0u64; 16];
            if bit_shift == 0 {
                for i in 0..n {
                    out[i + word_shift] = self.limb(i);
                }
            } else {
                let inv = 64 - bit_shift;
                let mut carry = 0u64;
                for i in 0..n {
                    let w = self.limb(i);
                    out[i + word_shift] = (w << bit_shift) | carry;
                    carry = w >> inv;
                }
                out[n + word_shift] = carry;
            }
            Self::from_limbs(&out[..out_n])
        } else {
            let mut out = vec![0u64; out_n];
            if bit_shift == 0 {
                for i in 0..n {
                    out[i + word_shift] = self.limb(i);
                }
            } else {
                let inv = 64 - bit_shift;
                let mut carry = 0u64;
                for i in 0..n {
                    let w = self.limb(i);
                    out[i + word_shift] = (w << bit_shift) | carry;
                    carry = w >> inv;
                }
                out[n + word_shift] = carry;
            }
            Self::from_limbs(&out)
        }
    }

    #[inline]
    pub fn mul_u64(&self, rhs: u64) -> Self {
        if rhs == 0 || self.is_zero() {
            return Self::ZERO;
        }
        if rhs == 1 {
            return self.clone();
        }
        if let Self::Inline(lo, 0) = *self {
            let p = (lo as u128) * (rhs as u128);
            return Self::from_u128(p);
        }
        let n = self.num_limbs();
        let r = rhs as u128;
        if n + 1 <= 16 {
            let mut out = [0u64; 16];
            let mut carry = 0u128;
            for i in 0..n {
                let p = (self.limb(i) as u128) * r + carry;
                out[i] = p as u64;
                carry = p >> 64;
            }
            let len = if carry != 0 {
                out[n] = carry as u64;
                n + 1
            } else {
                n
            };
            Self::from_limbs(&out[..len])
        } else {
            let mut out = Vec::with_capacity(n + 1);
            let mut carry = 0u128;
            for i in 0..n {
                let p = (self.limb(i) as u128) * r + carry;
                out.push(p as u64);
                carry = p >> 64;
            }
            if carry != 0 {
                out.push(carry as u64);
            }
            Self::from_limbs(&out)
        }
    }

    /// Exact arbitrary-precision multiplication `self * rhs` (NEVER overflows!).
    #[inline]
    pub fn mul_ref(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::ZERO;
        }
        if rhs.fits_u64() {
            return self.mul_u64(rhs.as_u64());
        }
        if self.fits_u64() {
            return rhs.mul_u64(self.as_u64());
        }
        let na = self.num_limbs();
        let nb = rhs.num_limbs();
        let out_n = na + nb;
        if out_n <= 16 {
            let mut out = [0u64; 16];
            for i in 0..na {
                let ai = self.limb(i) as u128;
                if ai == 0 {
                    continue;
                }
                let mut carry = 0u128;
                for j in 0..nb {
                    let prod = ai * (rhs.limb(j) as u128) + (out[i + j] as u128) + carry;
                    out[i + j] = prod as u64;
                    carry = prod >> 64;
                }
                out[i + nb] = (out[i + nb] as u128 + carry) as u64;
            }
            Self::from_limbs(&out[..out_n])
        } else {
            let mut out = vec![0u64; out_n];
            for i in 0..na {
                let ai = self.limb(i) as u128;
                if ai == 0 {
                    continue;
                }
                let mut carry = 0u128;
                for j in 0..nb {
                    let prod = ai * (rhs.limb(j) as u128) + (out[i + j] as u128) + carry;
                    out[i + j] = prod as u64;
                    carry = prod >> 64;
                }
                out[i + nb] = (out[i + nb] as u128 + carry) as u64;
            }
            Self::from_limbs(&out)
        }
    }

    #[inline]
    pub fn div_rem_u64(&self, d: u64) -> (Self, u64) {
        debug_assert!(d != 0);
        if let Self::Inline(lo, hi) = *self {
            let v = ((hi as u128) << 64) | (lo as u128);
            let d128 = d as u128;
            return (Self::from_u128(v / d128), (v % d128) as u64);
        }
        let n = self.num_limbs();
        let d128 = d as u128;
        if n <= 16 {
            let mut q = [0u64; 16];
            let mut rem = 0u128;
            let mut i = n;
            while i > 0 {
                i -= 1;
                let cur = (rem << 64) | (self.limb(i) as u128);
                q[i] = (cur / d128) as u64;
                rem = cur % d128;
            }
            (Self::from_limbs(&q[..n]), rem as u64)
        } else {
            let mut q = vec![0u64; n];
            let mut rem = 0u128;
            let mut i = n;
            while i > 0 {
                i -= 1;
                let cur = (rem << 64) | (self.limb(i) as u128);
                q[i] = (cur / d128) as u64;
                rem = cur % d128;
            }
            (Self::from_limbs(&q), rem as u64)
        }
    }

    /// Exact arbitrary-precision division and remainder `(self / d, self % d)`.
    pub fn div_rem(&self, d: &Self) -> (Self, Self) {
        debug_assert!(!d.is_zero());
        if let (Self::Inline(a0, a1), Self::Inline(b0, b1)) = (self, d) {
            let a = ((*a1 as u128) << 64) | (*a0 as u128);
            let b = ((*b1 as u128) << 64) | (*b0 as u128);
            return (Self::from_u128(a / b), Self::from_u128(a % b));
        }
        if self < d {
            return (Self::ZERO, self.clone());
        }
        if self == d {
            return (Self::ONE, Self::ZERO);
        }
        if d.fits_u64() {
            let (q, r) = self.div_rem_u64(d.as_u64());
            return (q, Self::from_u64(r));
        }
        let na = self.num_limbs();
        let nd = d.num_limbs();
        let mut q = vec![0u64; na];
        let mut r = vec![0u64; nd + 1];
        let mut d_limbs = vec![0u64; nd];
        for i in 0..nd {
            d_limbs[i] = d.limb(i);
        }
        let mut i = self.bit_len();
        while i > 0 {
            i -= 1;
            let mut carry = u64::from(self.bit(i));
            for w in r.iter_mut() {
                let next_c = *w >> 63;
                *w = (*w << 1) | carry;
                carry = next_c;
            }
            let mut ge = r[nd] != 0;
            if !ge {
                let mut k = nd;
                ge = true;
                while k > 0 {
                    k -= 1;
                    if r[k] != d_limbs[k] {
                        ge = r[k] > d_limbs[k];
                        break;
                    }
                }
            }
            if ge {
                let mut borrow = 0u64;
                for k in 0..nd {
                    let (d1, b1) = r[k].overflowing_sub(d_limbs[k]);
                    let (d2, b2) = d1.overflowing_sub(borrow);
                    r[k] = d2;
                    borrow = (b1 as u64) + (b2 as u64);
                }
                r[nd] = r[nd].wrapping_sub(borrow);
                q[(i >> 6) as usize] |= 1u64 << (i & 63);
            }
        }
        (Self::from_limbs(&q), Self::from_limbs(&r))
    }

    /// Exact arbitrary-precision Binary Stein's GCD.
    pub fn gcd(a_in: &Self, b_in: &Self) -> Self {
        if a_in.is_zero() {
            return b_in.clone();
        }
        if b_in.is_zero() {
            return a_in.clone();
        }
        if let (Self::Inline(a0, a1), Self::Inline(b0, b1)) = (a_in, b_in) {
            let mut x = ((*a1 as u128) << 64) | (*a0 as u128);
            let mut y = ((*b1 as u128) << 64) | (*b0 as u128);
            while y != 0 {
                let r = x % y;
                x = y;
                y = r;
            }
            return Self::from_u128(x);
        }
        let mut a = a_in.clone();
        let mut b = b_in.clone();
        let shift = a.trailing_zeros().min(b.trailing_zeros());
        a = a.shr_u32(a.trailing_zeros());
        loop {
            let tz = b.trailing_zeros();
            if tz > 0 {
                b = b.shr_u32(tz);
            }
            if a > b {
                std::mem::swap(&mut a, &mut b);
            }
            b = b.sub_ref(&a);
            if b.is_zero() {
                return a.shl_u32(shift);
            }
        }
    }

    pub fn to_decimal_string(&self) -> String {
        if let Self::Inline(lo, hi) = *self {
            return (((hi as u128) << 64) | (lo as u128)).to_string();
        }
        let mut cur = self.clone();
        let mut chunks: Vec<u64> = Vec::new();
        let base = 1_000_000_000_000_000_000u64;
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

impl PartialEq for BitLen {
    #[inline(always)]
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Inline(a0, a1), Self::Inline(b0, b1)) => a0 == b0 && a1 == b1,
            (Self::Big(a), Self::Big(b)) => Arc::ptr_eq(a, b) || a.limbs_eq(b),
            _ => false,
        }
    }
}

impl Eq for BitLen {}

impl Ord for BitLen {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Inline(a0, a1), Self::Inline(b0, b1)) => {
                if a1 != b1 {
                    a1.cmp(b1)
                } else {
                    a0.cmp(b0)
                }
            }
            (Self::Inline(_, _), Self::Big(_)) => Ordering::Less,
            (Self::Big(_), Self::Inline(_, _)) => Ordering::Greater,
            (Self::Big(a), Self::Big(b)) => {
                if Arc::ptr_eq(a, b) {
                    Ordering::Equal
                } else {
                    a.limbs_cmp(b)
                }
            }
        }
    }
}

impl PartialOrd for BitLen {
    #[inline(always)]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Hash for BitLen {
    #[inline(always)]
    fn hash<H: Hasher>(&self, state: &mut H) {
        match self {
            Self::Inline(lo, hi) => {
                state.write_u64(*lo);
                state.write_u64(*hi);
            }
            Self::Big(b) => {
                state.write_u64(b.hash63 | (1u64 << 63));
            }
        }
    }
}

impl Add<&BitLen> for &BitLen {
    type Output = BitLen;
    #[inline(always)]
    fn add(self, rhs: &BitLen) -> BitLen {
        self.add_ref(rhs)
    }
}

impl Add<BitLen> for BitLen {
    type Output = BitLen;
    #[inline(always)]
    fn add(self, rhs: BitLen) -> BitLen {
        self.add_ref(&rhs)
    }
}

impl Sub<&BitLen> for &BitLen {
    type Output = BitLen;
    #[inline(always)]
    fn sub(self, rhs: &BitLen) -> BitLen {
        self.sub_ref(rhs)
    }
}

impl Sub<BitLen> for BitLen {
    type Output = BitLen;
    #[inline(always)]
    fn sub(self, rhs: BitLen) -> BitLen {
        self.sub_ref(&rhs)
    }
}

impl fmt::Debug for BitLen {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_decimal_string())
    }
}

impl fmt::Display for BitLen {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_decimal_string())
    }
}

/// 100% safe canonical arbitrary-precision signed offset (**EXACTLY 24 bytes**, zero `unsafe`!).
/// Invariant: `Neg(0, 0)` is never constructed (`0` is always `Pos(0, 0)`).
#[derive(Clone)]
pub enum BitOff {
    Pos(u64, u64),
    Neg(u64, u64),
    BigPos(Arc<BigUInt>),
    BigNeg(Arc<BigUInt>),
}

impl Default for BitOff {
    #[inline(always)]
    fn default() -> Self {
        Self::ZERO
    }
}

impl BitOff {
    pub const ZERO: Self = Self::Pos(0, 0);

    #[inline(always)]
    pub fn from_len(mag: &BitLen) -> Self {
        match mag {
            BitLen::Inline(lo, hi) => Self::Pos(*lo, *hi),
            BitLen::Big(b) => Self::BigPos(Arc::clone(b)),
        }
    }

    #[inline(always)]
    pub fn from_neg_len(mag: &BitLen) -> Self {
        match mag {
            BitLen::Inline(0, 0) => Self::ZERO,
            BitLen::Inline(lo, hi) => Self::Neg(*lo, *hi),
            BitLen::Big(b) => Self::BigNeg(Arc::clone(b)),
        }
    }

    #[inline(always)]
    pub const fn from_i64(v: i64) -> Self {
        if v < 0 {
            Self::Neg(v.unsigned_abs(), 0)
        } else {
            Self::Pos(v as u64, 0)
        }
    }

    #[inline(always)]
    pub fn from_diff(a: &BitLen, b: &BitLen) -> Self {
        if a >= b {
            Self::from_len(&a.sub_ref(b))
        } else {
            Self::from_neg_len(&b.sub_ref(a))
        }
    }

    #[inline(always)]
    pub const fn is_zero(&self) -> bool {
        matches!(self, Self::Pos(0, 0))
    }

    #[inline(always)]
    pub const fn is_neg(&self) -> bool {
        matches!(self, Self::Neg(_, _) | Self::BigNeg(_))
    }

    #[inline(always)]
    pub fn mag(&self) -> BitLen {
        match self {
            Self::Pos(lo, hi) | Self::Neg(lo, hi) => BitLen::Inline(*lo, *hi),
            Self::BigPos(b) | Self::BigNeg(b) => BitLen::Big(Arc::clone(b)),
        }
    }

    #[inline(always)]
    pub fn negate(&self) -> Self {
        match self {
            Self::Pos(0, 0) => Self::ZERO,
            Self::Pos(lo, hi) => Self::Neg(*lo, *hi),
            Self::Neg(lo, hi) => Self::Pos(*lo, *hi),
            Self::BigPos(b) => Self::BigNeg(Arc::clone(b)),
            Self::BigNeg(b) => Self::BigPos(Arc::clone(b)),
        }
    }

    #[inline]
    pub fn add_len(&self, d: &BitLen) -> Self {
        if d.is_zero() {
            return self.clone();
        }
        let m = self.mag();
        if !self.is_neg() {
            Self::from_len(&m.add_ref(d))
        } else if d >= &m {
            Self::from_len(&d.sub_ref(&m))
        } else {
            Self::from_neg_len(&m.sub_ref(d))
        }
    }

    #[inline]
    pub fn sub_len(&self, d: &BitLen) -> Self {
        if d.is_zero() {
            return self.clone();
        }
        let m = self.mag();
        if self.is_neg() {
            Self::from_neg_len(&m.add_ref(d))
        } else if &m >= d {
            Self::from_len(&m.sub_ref(d))
        } else {
            Self::from_neg_len(&d.sub_ref(&m))
        }
    }

    /// Exact Euclidean remainder `self mod m` in `[0, m)`.
    #[inline]
    pub fn euclid_rem(&self, m: &BitLen) -> BitLen {
        let (_, r) = self.mag().div_rem(m);
        if !self.is_neg() || r.is_zero() {
            r
        } else {
            m.sub_ref(&r)
        }
    }

    /// Compute maximal overlap `(ov_lo, ov_len, b_start)` of `a` at `[0, la)` and `b` at `[off, off + lb)`.
    /// Returns `None` if the overlap is empty.
    #[inline]
    pub fn overlap_bounds(&self, la: &BitLen, lb: &BitLen) -> Option<(BitLen, BitLen, BitLen)> {
        let m = self.mag();
        if self.is_neg() {
            if &m >= lb {
                return None;
            }
            let b_end_in_a = lb.sub_ref(&m);
            let ov_hi = if la <= &b_end_in_a {
                la.clone()
            } else {
                b_end_in_a
            };
            if ov_hi.is_zero() {
                return None;
            }
            Some((BitLen::ZERO, ov_hi, m))
        } else {
            if &m >= la {
                return None;
            }
            let b_end_in_a = m.add_ref(lb);
            let ov_hi = if la <= &b_end_in_a {
                la.clone()
            } else {
                b_end_in_a
            };
            if ov_hi <= m {
                return None;
            }
            let ov_len = ov_hi.sub_ref(&m);
            Some((m, ov_len, BitLen::ZERO))
        }
    }
}

impl PartialEq for BitOff {
    #[inline(always)]
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Pos(a0, a1), Self::Pos(b0, b1)) | (Self::Neg(a0, a1), Self::Neg(b0, b1)) => {
                a0 == b0 && a1 == b1
            }
            (Self::BigPos(a), Self::BigPos(b)) | (Self::BigNeg(a), Self::BigNeg(b)) => {
                Arc::ptr_eq(a, b) || a.limbs_eq(b)
            }
            _ => false,
        }
    }
}

impl Eq for BitOff {}

impl Hash for BitOff {
    #[inline(always)]
    fn hash<H: Hasher>(&self, state: &mut H) {
        match self {
            Self::Pos(lo, hi) => {
                state.write_u8(0);
                state.write_u64(*lo);
                state.write_u64(*hi);
            }
            Self::Neg(lo, hi) => {
                state.write_u8(1);
                state.write_u64(*lo);
                state.write_u64(*hi);
            }
            Self::BigPos(b) => {
                state.write_u8(2);
                state.write_u64(b.hash63);
            }
            Self::BigNeg(b) => {
                state.write_u8(3);
                state.write_u64(b.hash63);
            }
        }
    }
}

impl fmt::Debug for BitOff {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_neg() {
            write!(f, "-{}", self.mag())
        } else {
            write!(f, "{}", self.mag())
        }
    }
}

// =============================================================================
// Fast Karp-Rabin Modular Arithmetic & 1024-Bit Precomputed Zero Tables
// =============================================================================

#[inline(always)]
pub const fn mod_p1(x: u128) -> u64 {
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

#[inline(always)]
pub const fn mul_mod_p1(a: u64, b: u64) -> u64 {
    mod_p1((a as u128) * (b as u128))
}

#[inline(always)]
pub const fn add_mod_p1(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= P1 { s - P1 } else { s }
}

#[inline(always)]
pub const fn mul_mod_p2(a: u64, b: u64) -> u64 {
    (((a as u128) * (b as u128)) % (P2 as u128)) as u64
}

#[inline(always)]
pub const fn add_mod_p2(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= P2 { s - P2 } else { s }
}

pub const POW_TABLE_BITS: usize = 1024;

const fn build_pow_table_1024(base: u64, modulus: u64) -> [u64; POW_TABLE_BITS] {
    let mut tbl = [0u64; POW_TABLE_BITS];
    let mut cur = (base as u128) % (modulus as u128);
    let m = modulus as u128;
    let mut i = 0;
    while i < POW_TABLE_BITS {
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

const fn build_zero_pow2_hash_table(base: u64, modulus: u64) -> [u64; POW_TABLE_BITS] {
    let mut tbl = [0u64; POW_TABLE_BITS];
    let m = modulus as u128;
    let mut cur_p = (base as u128) % m;
    let mut cur_z = 1u128;
    let mut i = 0;
    while i < POW_TABLE_BITS {
        tbl[i] = cur_z as u64;
        cur_z = (cur_z * (cur_p + 1)) % m;
        cur_p = (cur_p * cur_p) % m;
        i += 1;
    }
    tbl
}

pub const POW_B1: [u64; POW_TABLE_BITS] = build_pow_table_1024(B1, P1);
pub const POW_B2: [u64; POW_TABLE_BITS] = build_pow_table_1024(B2, P2);
pub const ZERO_POW2_H1: [u64; POW_TABLE_BITS] = build_zero_pow2_hash_table(B1, P1);
pub const ZERO_POW2_H2: [u64; POW_TABLE_BITS] = build_zero_pow2_hash_table(B2, P2);
pub const SMALL_POW_B1: [u64; 65] = build_small_pow_table(B1, P1);
pub const SMALL_POW_B2: [u64; 65] = build_small_pow_table(B2, P2);
pub const ZERO_H1: [u64; 65] = build_zero_hash_table(B1, P1);
pub const ZERO_H2: [u64; 65] = build_zero_hash_table(B2, P2);

#[inline(always)]
pub const fn mask_high_bits(len: u8) -> u64 {
    if len == 0 {
        0
    } else if len >= 64 {
        !0u64
    } else {
        !0u64 << (64 - len)
    }
}

/// Compute exact `(h1, h2)` of an MSB-aligned `1..=64`-bit literal in O(popcount(bits))!
#[inline]
pub fn inline_hashes_msb(bits: u64, len: u8) -> (u64, u64) {
    let l = len as usize;
    let mut h1 = ZERO_H1[l];
    let mut h2 = ZERO_H2[l];
    let shift_base = 64 - l;
    let mut rem = bits & mask_high_bits(len);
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

/// Compute exact `(h1(0^k), h2(0^k), B1^k mod P1, B2^k mod P2)` in O(popcount(k)) with ZERO allocations!
#[inline]
pub fn zeros_hash_and_pow_len(k: &BitLen) -> (u64, u64, u64, u64) {
    if k.fits_u64() && k.as_u64() <= 64 {
        let idx = k.as_u64() as usize;
        return (ZERO_H1[idx], ZERO_H2[idx], SMALL_POW_B1[idx], SMALL_POW_B2[idx]);
    }
    let m2 = P2 as u128;
    let mut h1 = 0u64;
    let mut p1 = 1u64;
    let mut h2 = 0u128;
    let mut p2 = 1u128;
    let n = k.num_limbs();
    let table_limbs = POW_TABLE_BITS / 64;
    let fast_n = n.min(table_limbs);
    for wi in 0..fast_n {
        let mut w = k.limb(wi);
        let base_bit = wi * 64;
        while w != 0 {
            let tz = w.trailing_zeros() as usize;
            let bi = base_bit + tz;
            let pb1 = POW_B1[bi] as u128;
            let zh1 = ZERO_POW2_H1[bi] as u128;
            h1 = mod_p1((h1 as u128) * pb1 + zh1);
            p1 = mod_p1((p1 as u128) * pb1);
            let pb2 = POW_B2[bi] as u128;
            let zh2 = ZERO_POW2_H2[bi] as u128;
            h2 = (h2 * pb2 + zh2) % m2;
            p2 = (p2 * pb2) % m2;
            w &= w - 1;
        }
    }
    if n > table_limbs {
        let last_p1 = POW_B1[POW_TABLE_BITS - 1] as u128;
        let last_z1 = ZERO_POW2_H1[POW_TABLE_BITS - 1] as u128;
        let mut cur_z1 = mod_p1(last_z1 * (last_p1 + 1)) as u128;
        let mut cur_p1 = mod_p1(last_p1 * last_p1) as u128;
        let last_p2 = POW_B2[POW_TABLE_BITS - 1] as u128;
        let last_z2 = ZERO_POW2_H2[POW_TABLE_BITS - 1] as u128;
        let mut cur_z2 = (last_z2 * (last_p2 + 1)) % m2;
        let mut cur_p2 = (last_p2 * last_p2) % m2;
        for wi in table_limbs..n {
            let w = k.limb(wi);
            for bi in 0..64 {
                if ((w >> bi) & 1) != 0 {
                    h1 = mod_p1((h1 as u128) * cur_p1 + cur_z1);
                    p1 = mod_p1((p1 as u128) * cur_p1);
                    h2 = (h2 * cur_p2 + cur_z2) % m2;
                    p2 = (p2 * cur_p2) % m2;
                }
                cur_z1 = mod_p1(cur_z1 * (cur_p1 + 1)) as u128;
                cur_p1 = mod_p1(cur_p1 * cur_p1) as u128;
                cur_z2 = (cur_z2 * (cur_p2 + 1)) % m2;
                cur_p2 = (cur_p2 * cur_p2) % m2;
            }
        }
    }
    (h1, h2 as u64, p1, p2 as u64)
}

/// Compute exact `(h1(1^k), h2(1^k), B1^k mod P1, B2^k mod P2)` in O(popcount(k)) with ZERO allocations!
#[inline]
pub fn ones_hash_and_pow_len(k: &BitLen) -> (u64, u64, u64, u64) {
    let (zh1, zh2, p1, p2) = zeros_hash_and_pow_len(k);
    (add_mod_p1(zh1, zh1), add_mod_p2(zh2, zh2), p1, p2)
}

/// Zero-alloc `base^exp mod P1` for arbitrary-precision `BitLen`.
#[inline]
pub fn pow_mod_p1_len(mut base: u64, exp: &BitLen) -> u64 {
    let bl = exp.bit_len();
    let mut res = 1u64;
    for i in 0..bl {
        if exp.bit(i) {
            res = mul_mod_p1(res, base);
        }
        if i + 1 < bl {
            base = mul_mod_p1(base, base);
        }
    }
    res
}

/// Zero-alloc `base^exp mod P2` for arbitrary-precision `BitLen`.
#[inline]
pub fn pow_mod_p2_len(mut base: u64, exp: &BitLen) -> u64 {
    let bl = exp.bit_len();
    let mut res = 1u64;
    for i in 0..bl {
        if exp.bit(i) {
            res = mul_mod_p2(res, base);
        }
        if i + 1 < bl {
            base = mul_mod_p2(base, base);
        }
    }
    res
}

/// Zero-alloc geometric sum `1 + r + r^2 + ... + r^{c-1} mod P1` for arbitrary-precision `BitLen`.
#[inline]
pub fn geom_sum_mod_p1_len(r: u64, c: &BitLen) -> u64 {
    if c.is_zero() {
        return 0;
    }
    if r == 1 {
        let (_, rem) = c.div_rem_u64(P1);
        return rem;
    }
    let bl = c.bit_len();
    let mut res = 0u64;
    let mut cur_sum = 1u64;
    let mut cur_pow = r;
    for i in 0..bl {
        if c.bit(i) {
            res = add_mod_p1(mul_mod_p1(res, cur_pow), cur_sum);
        }
        if i + 1 < bl {
            cur_sum = mul_mod_p1(cur_sum, add_mod_p1(1, cur_pow));
            cur_pow = mul_mod_p1(cur_pow, cur_pow);
        }
    }
    res
}

/// Zero-alloc geometric sum `1 + r + r^2 + ... + r^{c-1} mod P2` for arbitrary-precision `BitLen`.
#[inline]
pub fn geom_sum_mod_p2_len(r: u64, c: &BitLen) -> u64 {
    if c.is_zero() {
        return 0;
    }
    if r == 1 {
        let (_, rem) = c.div_rem_u64(P2);
        return rem;
    }
    let bl = c.bit_len();
    let mut res = 0u64;
    let mut cur_sum = 1u64;
    let mut cur_pow = r;
    for i in 0..bl {
        if c.bit(i) {
            res = add_mod_p2(mul_mod_p2(res, cur_pow), cur_sum);
        }
        if i + 1 < bl {
            cur_sum = mul_mod_p2(cur_sum, add_mod_p2(1, cur_pow));
            cur_pow = mul_mod_p2(cur_pow, cur_pow);
        }
    }
    res
}
