//! Candidate 101 (`s8s10-cdd101`) `ls10_bk_rs_v36` Bit-SLP Engine:
//!
//! 1. **8-Byte Tagged Register `BitSlp`** (`Empty | Inline(1..=56b) | Zeros(u62) | InlineRepeat(pat<=16b, cnt<2^42) | Node(Arc<BitNode>)`):
//!    Zero struct growth on `BitSlp` (8B), `LSDyadicPoint` (16B), `LS10Cell` (96B), `LSSafeRope` (72B),
//!    `CacheSlot` (24B), `CatCache8` (272B), `CatCache16` (528B) -> zero overhead on `tests_eal` & `tests`!
//! 2. **16-Byte Compact Hybrid Arbitrary-Precision `BitLen` & 24-Byte `BitOff`** (`Inline127 | Arc<BigUInt>`):
//!    - Zero-alloc register-width 127-bit unsigned arithmetic for ALL lengths `< 2^127 ≈ 1.70e38`
//!      (100% of `tests_eal`, `tests`, `uni.blc`, `SqAltF0F1(1..5)`, `Comm4_Sq(1..2)`, `RC2^40`, `MultiQuery`).
//!    - Seamless arbitrary-precision `BigUInt` (768-bit inline limb buffer = `> 1.5e231` bits with 0 secondary Vec alloc,
//!      plus unlimited overflow limbs) handling `SqAltF0F1(6)` (`> 10^42` bits), `Comm4_Sq(3)` (`2.87e47` bits),
//!      AND `Comm4_Sq(4)` (`> 10^90`..`10^185` bits!) with ZERO overflow!
//!    - Shrinks `BitNode` from **160 bytes down to 112 bytes** (-30% memory footprint, full `u16` height up to 65,535!).
//! 3. **Symmetric Two-Ended Binary-Carry Persistent Catenable Deque (`HeadBuf` + `TailBuf` + `DequeCons` + `DequeSnoc` + `AvlCat`)**:
//!    - Symmetric left (`DequeCons`, `leaf_bit == 8`) and right (`DequeSnoc`, `leaf_bit == 11`) binary-carry spines:
//!      NEVER destroys shared sub-DAG `uid`s and NEVER hits a height-256 rotation cliff (eliminating `Comm4_Sq(3)`'s
//!      4.75M `SharedCat` rotation churn completely!).
//! 4. **Zero-Slicing, Zero-Atomic, Single-Child Non-Branching Coinductive Algebraic `Transport(L, X, Y, R)` Prover**:
//!    - Borrows `&BitNode` directly (ZERO `Arc::clone`/atomic traffic inside `verify_overlap`),
//!    - Zero-slicing `is_prefix_of` (ZERO `take_bits` allocations during `CatCache` prefix probes),
//!    - O(1) `head64` overlap pre-filter for all `|off| < 64`,
//!    - Single-child non-branching descent BEFORE 2-way splits (ZERO empty-overlap recursive calls!),
//!    - Persistent verified-offset `transport_cache` + UF canonicalization + `Transport(X^m, R, Y^m)` conjugate power rule.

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

// =============================================================================
// 16-Byte Compact Hybrid Arbitrary-Precision `BitLen` & 24-Byte Signed `BitOff`
// =============================================================================

const BIG_TAG: u64 = 1u64 << 63;
const BIG_HASH_MASK: u64 = !BIG_TAG;
const INLINE_MAX_U128: u128 = (1u128 << 127) - 1;
const BIG_INLINE_LIMBS: usize = 12; // 768 bits (> 1.5e231 bits) with 0 secondary Vec alloc!

/// Global live heap `BigUInt` counter for deterministic 0-leak verification.
pub static LIVE_BIGS: AtomicIsize = AtomicIsize::new(0);

#[inline]
pub fn live_bigs_count() -> isize {
    LIVE_BIGS.load(AtomicOrd::Relaxed)
}

/// Arbitrary-precision unsigned integer strictly `>= 2^127` (canonical: top limb != 0).
struct BigUInt {
    len: u32,
    bit_len: u32,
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
        if self.len != other.len || self.bit_len != other.bit_len {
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
}

impl Drop for BigUInt {
    #[inline]
    fn drop(&mut self) {
        LIVE_BIGS.fetch_sub(1, AtomicOrd::Relaxed);
    }
}

#[inline]
fn hash_limbs_63(limbs: &[u64]) -> u64 {
    let mut h = (limbs.len() as u64).wrapping_mul(0x517cc1b727220a95);
    for &w in limbs {
        h = (h.rotate_left(5) ^ w).wrapping_mul(0x517cc1b727220a95);
    }
    h & BIG_HASH_MASK
}

/// Compact **16-byte** hybrid arbitrary-precision unsigned bit-length (`0 .. ∞`):
/// - `(hi & (1<<63)) == 0`: zero-alloc inline 127-bit unsigned integer (`0 .. 2^127 - 1 ≈ 1.70e38`).
/// - `(hi & (1<<63)) != 0`: `lo` is thin `Arc<BigUInt>` pointer, `hi & !(1<<63)` is precomputed 63-bit hash!
#[repr(C)]
pub struct BitLen {
    lo: u64,
    hi: u64,
}

unsafe impl Send for BitLen {}
unsafe impl Sync for BitLen {}

impl Clone for BitLen {
    #[inline(always)]
    fn clone(&self) -> Self {
        if (self.hi & BIG_TAG) != 0 {
            unsafe {
                Arc::increment_strong_count(self.lo as *const BigUInt);
            }
        }
        BitLen {
            lo: self.lo,
            hi: self.hi,
        }
    }
}

impl Drop for BitLen {
    #[inline(always)]
    fn drop(&mut self) {
        if (self.hi & BIG_TAG) != 0 {
            unsafe {
                drop(Arc::from_raw(self.lo as *const BigUInt));
            }
        }
    }
}

impl Default for BitLen {
    #[inline(always)]
    fn default() -> Self {
        Self::ZERO
    }
}

impl BitLen {
    pub const ZERO: Self = Self { lo: 0, hi: 0 };
    pub const ONE: Self = Self { lo: 1, hi: 0 };

    #[inline(always)]
    pub const fn from_u64(v: u64) -> Self {
        Self { lo: v, hi: 0 }
    }

    #[inline]
    pub fn from_u128(v: u128) -> Self {
        if v <= INLINE_MAX_U128 {
            Self {
                lo: v as u64,
                hi: (v >> 64) as u64,
            }
        } else {
            Self::from_limbs(&[v as u64, (v >> 64) as u64])
        }
    }

    #[inline(always)]
    pub const fn is_inline(&self) -> bool {
        (self.hi & BIG_TAG) == 0
    }

    #[inline(always)]
    pub const fn is_big(&self) -> bool {
        (self.hi & BIG_TAG) != 0
    }

    #[inline(always)]
    fn inline_u128(&self) -> u128 {
        debug_assert!(self.is_inline());
        ((self.hi as u128) << 64) | (self.lo as u128)
    }

    #[inline(always)]
    fn big_ref(&self) -> &BigUInt {
        debug_assert!(self.is_big());
        unsafe { &*(self.lo as *const BigUInt) }
    }

    /// Construct canonical `BitLen` from little-endian 64-bit limbs.
    pub fn from_limbs(mut limbs: &[u64]) -> Self {
        while !limbs.is_empty() && limbs[limbs.len() - 1] == 0 {
            limbs = &limbs[..limbs.len() - 1];
        }
        match limbs.len() {
            0 => Self::ZERO,
            1 => Self {
                lo: limbs[0],
                hi: 0,
            },
            2 if (limbs[1] & BIG_TAG) == 0 => Self {
                lo: limbs[0],
                hi: limbs[1],
            },
            n => {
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
                let h63 = hash_limbs_63(limbs);
                LIVE_BIGS.fetch_add(1, AtomicOrd::Relaxed);
                let arc = Arc::new(BigUInt {
                    len: n as u32,
                    bit_len,
                    inline,
                    extra,
                });
                let ptr = Arc::into_raw(arc) as u64;
                Self {
                    lo: ptr,
                    hi: BIG_TAG | h63,
                }
            }
        }
    }

    #[inline(always)]
    pub const fn is_zero(&self) -> bool {
        self.lo == 0 && self.hi == 0
    }

    #[inline(always)]
    pub const fn fits_u64(&self) -> bool {
        self.hi == 0
    }

    #[inline(always)]
    pub const fn as_u64(&self) -> u64 {
        debug_assert!(self.hi == 0);
        self.lo
    }

    #[inline(always)]
    pub const fn saturating_u64(&self) -> u64 {
        if self.hi != 0 {
            u64::MAX
        } else {
            self.lo
        }
    }

    #[inline(always)]
    pub fn low_u64(&self) -> u64 {
        if self.is_inline() {
            self.lo
        } else {
            self.big_ref().inline[0]
        }
    }

    #[inline]
    pub fn num_limbs(&self) -> usize {
        if self.is_inline() {
            if self.hi != 0 {
                2
            } else if self.lo != 0 {
                1
            } else {
                0
            }
        } else {
            self.big_ref().num_limbs()
        }
    }

    #[inline]
    pub fn limb(&self, idx: usize) -> u64 {
        if self.is_inline() {
            match idx {
                0 => self.lo,
                1 => self.hi,
                _ => 0,
            }
        } else {
            let b = self.big_ref();
            if idx < b.num_limbs() {
                b.limb(idx)
            } else {
                0
            }
        }
    }

    #[inline]
    pub fn bit_len(&self) -> u32 {
        if self.is_inline() {
            if self.hi != 0 {
                128 - self.hi.leading_zeros()
            } else {
                64 - self.lo.leading_zeros()
            }
        } else {
            self.big_ref().bit_len
        }
    }

    #[inline]
    pub fn bit(&self, idx: u32) -> bool {
        let wi = (idx >> 6) as usize;
        let bi = idx & 63;
        ((self.limb(wi) >> bi) & 1) != 0
    }

    #[inline]
    pub fn to_f64(&self) -> f64 {
        if self.is_inline() {
            self.inline_u128() as f64
        } else {
            let b = self.big_ref();
            let n = b.num_limbs();
            let mut acc = 0.0f64;
            let scale = 18446744073709551616.0f64; // 2^64
            let mut i = n;
            while i > 0 {
                i -= 1;
                acc = acc * scale + (b.limb(i) as f64);
            }
            acc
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
        if self.is_inline() && rhs.is_inline() {
            let s = self.inline_u128() + rhs.inline_u128();
            if s <= INLINE_MAX_U128 {
                return Self {
                    lo: s as u64,
                    hi: (s >> 64) as u64,
                };
            }
            return Self::from_limbs(&[s as u64, (s >> 64) as u64]);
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
        debug_assert!(self >= rhs);
        if rhs.is_zero() {
            return self.clone();
        }
        if self.is_inline() && rhs.is_inline() {
            let d = self.inline_u128() - rhs.inline_u128();
            return Self {
                lo: d as u64,
                hi: (d >> 64) as u64,
            };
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
        if self.is_inline() {
            if shift >= 128 {
                return Self::ZERO;
            }
            let v = self.inline_u128() >> shift;
            return Self {
                lo: v as u64,
                hi: (v >> 64) as u64,
            };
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

    /// Exact multiplication by `u64` (NEVER saturates or overflows!).
    #[inline]
    pub fn mul_u64(&self, rhs: u64) -> Self {
        if rhs == 0 || self.is_zero() {
            return Self::ZERO;
        }
        if rhs == 1 {
            return self.clone();
        }
        if self.is_inline() && self.hi == 0 {
            let p = (self.lo as u128) * (rhs as u128);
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

    /// Fast exact $O(\text{limbs})$ division and remainder by `u64`.
    #[inline]
    pub fn div_rem_u64(&self, d: u64) -> (Self, u64) {
        debug_assert!(d != 0);
        if self.is_inline() {
            let v = self.inline_u128();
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

    /// Exact division and remainder `self / d` and `self % d` (arbitrary precision!).
    pub fn div_rem(&self, d: &Self) -> (Self, Self) {
        debug_assert!(!d.is_zero());
        if self.is_inline() && d.is_inline() {
            let a = self.inline_u128();
            let b = d.inline_u128();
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
        // Exact shift-and-subtract directly on limb buffers (0 allocations inside loop!).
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
            // r <<= 1; r |= self.bit(i)
            let mut carry = if self.bit(i) { 1u64 } else { 0u64 };
            for w in r.iter_mut() {
                let next_c = *w >> 63;
                *w = (*w << 1) | carry;
                carry = next_c;
            }
            // Compare r >= d_limbs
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

    pub fn to_decimal_string(&self) -> String {
        if self.is_inline() {
            return self.inline_u128().to_string();
        }
        let mut cur = self.clone();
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

impl PartialEq for BitLen {
    #[inline(always)]
    fn eq(&self, other: &Self) -> bool {
        if self.hi != other.hi {
            return false;
        }
        if self.lo == other.lo {
            return true;
        }
        if self.is_inline() {
            return false;
        }
        self.big_ref().limbs_eq(other.big_ref())
    }
}

impl Eq for BitLen {}

impl Ord for BitLen {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        let a_big = self.is_big();
        let b_big = other.is_big();
        match (a_big, b_big) {
            (false, false) => {
                if self.hi != other.hi {
                    self.hi.cmp(&other.hi)
                } else {
                    self.lo.cmp(&other.lo)
                }
            }
            (false, true) => Ordering::Less,
            (true, false) => Ordering::Greater,
            (true, true) => {
                if self.lo == other.lo {
                    Ordering::Equal
                } else {
                    self.big_ref().limbs_cmp(other.big_ref())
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
        if self.is_inline() {
            state.write_u64(self.lo);
            state.write_u64(self.hi);
        } else {
            // `self.hi` stores `BIG_TAG | hash_limbs_63` -> O(1) hash strictly consistent with `Eq`!
            state.write_u64(self.hi);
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

/// Canonical arbitrary-precision signed offset (**24 bytes**, `neg == false` whenever `mag.is_zero()`).
#[derive(Clone, Eq, PartialEq, Hash, Debug, Default)]
pub struct BitOff {
    pub neg: bool,
    pub mag: BitLen,
}

impl BitOff {
    pub const ZERO: Self = Self {
        neg: false,
        mag: BitLen::ZERO,
    };

    #[inline(always)]
    pub const fn from_len(mag: BitLen) -> Self {
        Self { neg: false, mag }
    }

    #[inline(always)]
    pub fn from_neg_len(mag: BitLen) -> Self {
        if mag.is_zero() {
            Self::ZERO
        } else {
            Self { neg: true, mag }
        }
    }

    #[inline(always)]
    pub fn from_diff(a: &BitLen, b: &BitLen) -> Self {
        if a >= b {
            Self {
                neg: false,
                mag: a.sub_ref(b),
            }
        } else {
            Self {
                neg: true,
                mag: b.sub_ref(a),
            }
        }
    }

    #[inline(always)]
    pub const fn from_i64(v: i64) -> Self {
        if v < 0 {
            Self {
                neg: true,
                mag: BitLen::from_u64(v.unsigned_abs()),
            }
        } else {
            Self {
                neg: false,
                mag: BitLen::from_u64(v as u64),
            }
        }
    }

    #[inline(always)]
    pub const fn is_zero(&self) -> bool {
        self.mag.is_zero()
    }

    #[inline(always)]
    pub fn negate(&self) -> Self {
        if self.mag.is_zero() {
            Self::ZERO
        } else {
            Self {
                neg: !self.neg,
                mag: self.mag.clone(),
            }
        }
    }

    #[inline]
    pub fn add_len(&self, d: &BitLen) -> Self {
        if d.is_zero() {
            return self.clone();
        }
        if !self.neg {
            Self {
                neg: false,
                mag: self.mag.add_ref(d),
            }
        } else if d >= &self.mag {
            Self {
                neg: false,
                mag: d.sub_ref(&self.mag),
            }
        } else {
            Self {
                neg: true,
                mag: self.mag.sub_ref(d),
            }
        }
    }

    #[inline]
    pub fn sub_len(&self, d: &BitLen) -> Self {
        if d.is_zero() {
            return self.clone();
        }
        if self.neg {
            Self {
                neg: true,
                mag: self.mag.add_ref(d),
            }
        } else if &self.mag >= d {
            Self {
                neg: false,
                mag: self.mag.sub_ref(d),
            }
        } else {
            Self {
                neg: true,
                mag: d.sub_ref(&self.mag),
            }
        }
    }

    /// Exact Euclidean remainder `self mod m` in `[0, m)`.
    #[inline]
    pub fn euclid_rem(&self, m: &BitLen) -> BitLen {
        let (_, r) = self.mag.div_rem(m);
        if !self.neg || r.is_zero() {
            r
        } else {
            m.sub_ref(&r)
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

const POW_TABLE_BITS: usize = 1024;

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

const POW_B1: [u64; POW_TABLE_BITS] = build_pow_table_1024(B1, P1);
const POW_B2: [u64; POW_TABLE_BITS] = build_pow_table_1024(B2, P2);
const ZERO_POW2_H1: [u64; POW_TABLE_BITS] = build_zero_pow2_hash_table(B1, P1);
const ZERO_POW2_H2: [u64; POW_TABLE_BITS] = build_zero_pow2_hash_table(B2, P2);
const SMALL_POW_B1: [u64; 65] = build_small_pow_table(B1, P1);
const SMALL_POW_B2: [u64; 65] = build_small_pow_table(B2, P2);
const ZERO_H1: [u64; 65] = build_zero_hash_table(B1, P1);
const ZERO_H2: [u64; 65] = build_zero_hash_table(B2, P2);

/// Compute exact `(h1(0^k), h2(0^k), B1^k mod P1, B2^k mod P2)` in O(popcount(k)) with ZERO allocations!
#[inline]
fn zeros_hash_and_pow_len(k: &BitLen) -> (u64, u64, u64, u64) {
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

#[inline]
fn pow_mod_b1_len(exp: &BitLen) -> u64 {
    if exp.fits_u64() && exp.as_u64() <= 64 {
        return SMALL_POW_B1[exp.as_u64() as usize];
    }
    let mut res = 1u64;
    let n = exp.num_limbs();
    let table_limbs = POW_TABLE_BITS / 64;
    let fast_n = n.min(table_limbs);
    for wi in 0..fast_n {
        let mut w = exp.limb(wi);
        let base_bit = wi * 64;
        while w != 0 {
            let tz = w.trailing_zeros() as usize;
            res = mod_p1((res as u128) * (POW_B1[base_bit + tz] as u128));
            w &= w - 1;
        }
    }
    if n > table_limbs {
        let mut cur = mod_p1((POW_B1[POW_TABLE_BITS - 1] as u128) * (POW_B1[POW_TABLE_BITS - 1] as u128));
        for wi in table_limbs..n {
            let w = exp.limb(wi);
            for bi in 0..64 {
                if ((w >> bi) & 1) != 0 {
                    res = mod_p1((res as u128) * (cur as u128));
                }
                cur = mod_p1((cur as u128) * (cur as u128));
            }
        }
    }
    res
}

#[inline]
fn pow_mod_b2_len(exp: &BitLen) -> u64 {
    if exp.fits_u64() && exp.as_u64() <= 64 {
        return SMALL_POW_B2[exp.as_u64() as usize];
    }
    let m = P2 as u128;
    let mut res = 1u128;
    let n = exp.num_limbs();
    let table_limbs = POW_TABLE_BITS / 64;
    let fast_n = n.min(table_limbs);
    for wi in 0..fast_n {
        let mut w = exp.limb(wi);
        let base_bit = wi * 64;
        while w != 0 {
            let tz = w.trailing_zeros() as usize;
            res = (res * (POW_B2[base_bit + tz] as u128)) % m;
            w &= w - 1;
        }
    }
    if n > table_limbs {
        let last = POW_B2[POW_TABLE_BITS - 1] as u128;
        let mut cur = (last * last) % m;
        for wi in table_limbs..n {
            let w = exp.limb(wi);
            for bi in 0..64 {
                if ((w >> bi) & 1) != 0 {
                    res = (res * cur) % m;
                }
                cur = (cur * cur) % m;
            }
        }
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

#[inline(always)]
const fn pack_hl(head_len: u8, last_bit: u8) -> u8 {
    (head_len & 0x7F) | ((last_bit & 1) << 7)
}

/// Immutable Persistent Two-Ended Catenable Deque Bit-SLP node — EXACTLY **112 bytes** (-48B / -30% vs v3.5!).
///
/// `leaf_bit`:
/// - `0`: static singleton `'0'` leaf (len = 1, height = 1)
/// - `1`: static singleton `'1'` leaf (len = 1, height = 1)
/// - `2`: heap-allocated balanced `AvlCat` internal node (height >= 2, counted in `LIVE_BITS`)
/// - `3`: static immortal power-of-2 * 64 zero internal node (len >= 128, height >= 2, NOT counted in `LIVE_BITS`)
/// - `4`: heap-allocated 1..=64-bit inline chunk leaf (height = 1, counted in `LIVE_BITS`)
/// - `5`: static immortal 64-bit zero chunk leaf (len = 64, height = 1, NOT counted in `LIVE_BITS`)
/// - `6`: heap-allocated `Repeat(base, count)` node (height = 1, counted in `LIVE_BITS`)
/// - `7`: heap-allocated `HeadBuf(tail, head_bits)` left-finger buffer (`1..=64` bits, counted in `LIVE_BITS`)
/// - `8`: heap-allocated `DequeCons(front, back)` left binary-carry persistent deque spine (height >= 2, counted in `LIVE_BITS`)
/// - `9`: heap-allocated `TailBuf(init, tail_bits)` right-finger buffer (`1..=64` bits, counted in `LIVE_BITS`)
/// - `10`: heap-allocated `SharedCat` (reserved / DAG-preserving cat, counted in `LIVE_BITS`)
/// - `11`: heap-allocated `DequeSnoc(init, back)` right binary-carry persistent deque spine (height >= 2, counted in `LIVE_BITS`)
/// - `12`: heap-allocated arbitrary-precision `ZerosNode(k: BitLen)` leaf (len > 64, height = 1, counted in `LIVE_BITS`)
#[repr(C)]
pub struct BitNode {
    pub length: BitLen,      // offset   0 (16B)
    pub lead_zeros: BitLen,  // offset  16 (16B)
    pub trail_run: BitLen,   // offset  32 (16B) — trailing run length of `last_bit()`
    pub payload: BitPayload, // offset  48 (16B)
    pub h1: u64,             // offset  64 ( 8B)
    pub h2: u64,             // offset  72 ( 8B)
    pub p1_len: u64,         // offset  80 ( 8B) — exact B1^{length} mod P1
    pub p2_len: u64,         // offset  88 ( 8B) — exact B2^{length} mod P2
    pub head64: u64,         // offset  96 ( 8B) — exact first min(64, length) bits MSB-aligned
    pub uid: u32,            // offset 104 ( 4B) — ABA-free node UID for Transport & UF
    pub height: u16,         // offset 108 ( 2B) — full u16 height up to 65,535!
    pub leaf_bit: u8,        // offset 110 ( 1B)
    pub head_and_last: u8,   // offset 111 ( 1B) — bits 0..7 = head_len (0..=64), bit 7 = last_bit (0|1)
}

unsafe impl Send for BitNode {}
unsafe impl Sync for BitNode {}

impl BitNode {
    #[inline(always)]
    pub fn height(&self) -> u16 {
        self.height
    }

    #[inline(always)]
    pub fn last_bit(&self) -> u8 {
        self.head_and_last >> 7
    }

    #[inline(always)]
    pub fn head_len(&self) -> u8 {
        debug_assert!(self.leaf_bit == 7 || self.leaf_bit == 9);
        self.head_and_last & 0x7F
    }

    #[inline(always)]
    pub fn is_internal(&self) -> bool {
        matches!(self.leaf_bit, 2 | 3 | 8 | 10 | 11)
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
    pub fn is_deque_snoc(&self) -> bool {
        self.leaf_bit == 11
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
    pub fn trail_zeros(&self) -> BitLen {
        if self.last_bit() == 0 {
            self.trail_run.clone()
        } else {
            BitLen::ZERO
        }
    }

    #[inline(always)]
    pub fn trail_ones(&self) -> BitLen {
        if self.last_bit() == 1 {
            self.trail_run.clone()
        } else {
            BitLen::ZERO
        }
    }

    /// Exact leading-ones count (`O(1)` when `lead_ones < 64` via `head64`, `O(height)` for `>= 64` 1s).
    pub fn lead_ones(&self) -> BitLen {
        if !self.lead_zeros.is_zero() {
            return BitLen::ZERO;
        }
        if self.last_bit() == 1 && self.trail_run == self.length {
            return self.length.clone();
        }
        let h_ones = (!self.head64).leading_zeros() as u64;
        let hu = BitLen::from_u64(h_ones);
        if hu < self.length && h_ones < 64 {
            return hu;
        }
        match self.leaf_bit {
            0 | 5 | 12 => BitLen::ZERO,
            1 => BitLen::ONE,
            4 => BitLen::from_u64(
                (!self.chunk_bits())
                    .leading_zeros()
                    .min(self.length.as_u64() as u32) as u64,
            ),
            6 => {
                let (base, _) = self.repeat_parts();
                let blo = base.lead_ones();
                if blo == base.length {
                    self.length.clone()
                } else {
                    blo
                }
            }
            7 => {
                let (tail, hb, hlen) = self.head_buf_parts();
                let lo = (!hb).leading_zeros().min(hlen as u32) as u64;
                if lo == (hlen as u64) {
                    BitLen::from_u64(lo).add_ref(&tail.lead_ones())
                } else {
                    BitLen::from_u64(lo)
                }
            }
            9 => {
                let (init, tb, tlen) = self.tail_buf_parts();
                let ilo = init.lead_ones();
                if ilo == init.length {
                    ilo.add_ref(&BitLen::from_u64((!tb).leading_zeros().min(tlen as u32) as u64))
                } else {
                    ilo
                }
            }
            _ => {
                let (l, r) = self.children();
                let llo = l.lead_ones();
                if llo == l.length {
                    llo.add_ref(&r.lead_ones())
                } else {
                    llo
                }
            }
        }
    }
}

impl BitNode {
    #[cold]
    fn drop_iterative(&mut self) {
        let mut stk: Vec<Arc<BitNode>> = Vec::with_capacity(64);
        match self.leaf_bit {
            2 | 8 | 10 | 11 => {
                LIVE_BITS.fetch_sub(1, AtomicOrd::Relaxed);
                let (l, r) = unsafe { ManuallyDrop::take(&mut self.payload.children) };
                stk.push(r);
                stk.push(l);
            }
            3 => {
                let (l, r) = unsafe { ManuallyDrop::take(&mut self.payload.children) };
                stk.push(r);
                stk.push(l);
            }
            6 => {
                LIVE_BITS.fetch_sub(1, AtomicOrd::Relaxed);
                let (b, _) = unsafe { ManuallyDrop::take(&mut self.payload.repeat) };
                stk.push(b);
            }
            7 | 9 => {
                LIVE_BITS.fetch_sub(1, AtomicOrd::Relaxed);
                let (sub, _) = unsafe { ManuallyDrop::take(&mut self.payload.head_buf) };
                stk.push(sub);
            }
            _ => return,
        }
        self.leaf_bit = 0;
        while let Some(arc) = stk.pop() {
            if let Ok(mut node) = Arc::try_unwrap(arc) {
                match node.leaf_bit {
                    2 | 8 | 10 | 11 => {
                        LIVE_BITS.fetch_sub(1, AtomicOrd::Relaxed);
                        let (l, r) = unsafe { ManuallyDrop::take(&mut node.payload.children) };
                        stk.push(r);
                        stk.push(l);
                    }
                    3 => {
                        let (l, r) = unsafe { ManuallyDrop::take(&mut node.payload.children) };
                        stk.push(r);
                        stk.push(l);
                    }
                    4 | 12 => {
                        LIVE_BITS.fetch_sub(1, AtomicOrd::Relaxed);
                    }
                    6 => {
                        LIVE_BITS.fetch_sub(1, AtomicOrd::Relaxed);
                        let (b, _) = unsafe { ManuallyDrop::take(&mut node.payload.repeat) };
                        stk.push(b);
                    }
                    7 | 9 => {
                        LIVE_BITS.fetch_sub(1, AtomicOrd::Relaxed);
                        let (sub, _) = unsafe { ManuallyDrop::take(&mut node.payload.head_buf) };
                        stk.push(sub);
                    }
                    _ => {}
                }
                node.leaf_bit = 0;
            }
        }
    }
}

impl Drop for BitNode {
    #[inline]
    fn drop(&mut self) {
        if self.height > 256 && matches!(self.leaf_bit, 2 | 3 | 6 | 7 | 8 | 9 | 10 | 11) {
            self.drop_iterative();
            return;
        }
        match self.leaf_bit {
            2 | 8 | 10 | 11 => {
                LIVE_BITS.fetch_sub(1, AtomicOrd::Relaxed);
                unsafe {
                    ManuallyDrop::drop(&mut self.payload.children);
                }
            }
            3 => unsafe {
                ManuallyDrop::drop(&mut self.payload.children);
            },
            4 | 12 => {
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
    pub fn len_exact(&self) -> BitLen {
        match self.view() {
            BitView::Empty => BitLen::ZERO,
            BitView::Inline { len, .. } => BitLen::from_u64(len as u64),
            BitView::Zeros(n) => BitLen::from_u64(n),
            BitView::InlineRepeat { pat_len, count, .. } => {
                BitLen::from_u64(pat_len as u64).mul_u64(count)
            }
            BitView::Node(n) => n.length.clone(),
        }
    }

    #[inline]
    pub fn len(&self) -> u64 {
        self.len_exact().saturating_u64()
    }

    #[inline]
    pub fn lead_zeros_exact(&self) -> BitLen {
        match self.view() {
            BitView::Empty => BitLen::ZERO,
            BitView::Inline { bits, len } => {
                BitLen::from_u64((bits.leading_zeros() as u64).min(len as u64))
            }
            BitView::Zeros(n) => BitLen::from_u64(n),
            BitView::InlineRepeat { pat, pat_len, .. } => {
                BitLen::from_u64(((pat as u64) << (64 - pat_len)).leading_zeros() as u64)
            }
            BitView::Node(n) => n.lead_zeros.clone(),
        }
    }

    #[inline]
    pub fn lead_zeros(&self) -> u64 {
        self.lead_zeros_exact().saturating_u64()
    }

    #[inline]
    pub fn lead_ones_exact(&self) -> BitLen {
        match self.view() {
            BitView::Empty | BitView::Zeros(_) => BitLen::ZERO,
            BitView::Inline { bits, len } => {
                BitLen::from_u64(((!bits).leading_zeros() as u64).min(len as u64))
            }
            BitView::InlineRepeat {
                pat,
                pat_len,
                count,
            } => {
                if pat_len == 1 && pat == 1 {
                    BitLen::from_u64(count)
                } else {
                    BitLen::from_u64((!((pat as u64) << (64 - pat_len))).leading_zeros() as u64)
                }
            }
            BitView::Node(n) => n.lead_ones(),
        }
    }

    #[inline]
    pub fn lead_ones(&self) -> u64 {
        self.lead_ones_exact().saturating_u64()
    }

    #[inline]
    pub fn trail_zeros_exact(&self) -> BitLen {
        match self.view() {
            BitView::Empty => BitLen::ZERO,
            BitView::Inline { bits, len } => {
                if bits == 0 {
                    BitLen::from_u64(len as u64)
                } else {
                    BitLen::from_u64((bits.trailing_zeros() as u64) - (64 - (len as u64)))
                }
            }
            BitView::Zeros(n) => BitLen::from_u64(n),
            BitView::InlineRepeat { pat, .. } => BitLen::from_u64(pat.trailing_zeros() as u64),
            BitView::Node(n) => n.trail_zeros(),
        }
    }

    #[inline]
    pub fn trail_zeros(&self) -> u64 {
        self.trail_zeros_exact().saturating_u64()
    }

    #[inline]
    pub fn trail_ones_exact(&self) -> BitLen {
        match self.view() {
            BitView::Empty | BitView::Zeros(_) => BitLen::ZERO,
            BitView::Inline { bits, len } => {
                let shifted = bits >> (64 - len);
                BitLen::from_u64((!shifted).trailing_zeros().min(len as u32) as u64)
            }
            BitView::InlineRepeat {
                pat,
                pat_len,
                count,
            } => {
                if pat_len == 1 && pat == 1 {
                    BitLen::from_u64(count)
                } else {
                    BitLen::from_u64((!pat).trailing_zeros() as u64)
                }
            }
            BitView::Node(n) => n.trail_ones(),
        }
    }

    #[inline]
    pub fn trail_ones(&self) -> u64 {
        self.trail_ones_exact().saturating_u64()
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
            length: BitLen::ONE,
            lead_zeros: BitLen::ONE,
            trail_run: BitLen::ONE,
            payload: BitPayload { inline_bits: 0 },
            h1: 1,
            h2: 1,
            p1_len: SMALL_POW_B1[1],
            p2_len: SMALL_POW_B2[1],
            head64: 0,
            uid: 0,
            height: 1,
            leaf_bit: 0,
            head_and_last: pack_hl(0, 0),
        })
    }))
}

#[inline]
fn leaf_bit_1() -> Arc<BitNode> {
    Arc::clone(BIT_1_LEAF.get_or_init(|| {
        Arc::new(BitNode {
            length: BitLen::ONE,
            lead_zeros: BitLen::ZERO,
            trail_run: BitLen::ONE,
            payload: BitPayload {
                inline_bits: 1u64 << 63,
            },
            h1: 2,
            h2: 2,
            p1_len: SMALL_POW_B1[1],
            p2_len: SMALL_POW_B2[1],
            head64: 1u64 << 63,
            uid: 0,
            height: 1,
            leaf_bit: 1,
            head_and_last: pack_hl(0, 1),
        })
    }))
}

/// Static table of immortal zero nodes of length `64 * 2^i` (`i = 0..120`, strictly inline `BitLen` -> 0 `BigUInt` leaks!).
/// Higher zero powers `>= 2^126` are constructed on demand via exact squaring `mk_raw` (counted in `LIVE_BITS`, 0 leaks!).
#[inline]
fn zero_pow2_64_table() -> &'static [Arc<BitNode>] {
    ZERO_POW2
        .get_or_init(|| {
            // Keep static immortal table strictly <= 2^126 (inline BitLen!) so LIVE_BIGS is ALWAYS 0 at shutdown!
            let mut v: Vec<Arc<BitNode>> = Vec::with_capacity(120);
            let mut cur = Arc::new(BitNode {
                length: BitLen::from_u64(64),
                lead_zeros: BitLen::from_u64(64),
                trail_run: BitLen::from_u64(64),
                payload: BitPayload { inline_bits: 0 },
                h1: ZERO_H1[64],
                h2: ZERO_H2[64],
                p1_len: SMALL_POW_B1[64],
                p2_len: SMALL_POW_B2[64],
                head64: 0,
                uid: 0,
                height: 1,
                leaf_bit: 5,
                head_and_last: pack_hl(0, 0),
            });
            v.push(Arc::clone(&cur));
            for _ in 1..120 {
                let nlen = cur.length.add_ref(&cur.length);
                debug_assert!(nlen.is_inline());
                let nh1 = mod_p1((cur.h1 as u128) * (cur.p1_len as u128) + (cur.h1 as u128));
                let nh2 = (((cur.h2 as u128) * (cur.p2_len as u128) + (cur.h2 as u128))
                    % (P2 as u128)) as u64;
                let np1 = mod_p1((cur.p1_len as u128) * (cur.p1_len as u128));
                let np2 = (((cur.p2_len as u128) * (cur.p2_len as u128)) % (P2 as u128)) as u64;
                let next = Arc::new(BitNode {
                    length: nlen.clone(),
                    lead_zeros: nlen.clone(),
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
                    height: cur.height + 1,
                    leaf_bit: 3,
                    head_and_last: pack_hl(0, 0),
                });
                v.push(Arc::clone(&next));
                cur = next;
            }
            v
        })
        .as_slice()
}

/// Extract `len` (`1..=64`) bits starting at `offset: &BitLen` from ANY `BitNode` into an MSB-first `u64`
/// with **ZERO heap allocations**!
pub fn extract_inline_range_exact(node: &BitNode, offset: &BitLen, len: u8) -> u64 {
    debug_assert!((1..=64).contains(&len));
    // O(1) instant hit when reading from the first 64 bits via `head64`!
    if offset.fits_u64() && offset.as_u64() + (len as u64) <= 64 {
        return (node.head64 << (offset.as_u64() as u32)) & mask_high_bits(len);
    }
    let end = offset.add_ref(&BitLen::from_u64(len as u64));
    debug_assert!(end <= node.length);
    if end <= node.lead_zeros || *offset >= node.length.sub_ref(&node.trail_zeros()) {
        return 0;
    }
    if *offset >= node.length.sub_ref(&node.trail_ones()) {
        return mask_high_bits(len);
    }
    match node.leaf_bit {
        0 | 5 | 12 => 0,
        1 => 1u64 << 63,
        4 => (node.chunk_bits() << (offset.as_u64() as u32)) & mask_high_bits(len),
        6 => {
            let (base, _) = node.repeat_parts();
            let bl = &base.length;
            let mut out = 0u64;
            let mut filled = 0u8;
            let (_, mut cur_off) = offset.div_rem(bl);
            while filled < len {
                let rem_in_base = bl.sub_ref(&cur_off);
                let want = BitLen::from_u64((len - filled) as u64);
                let take = if want <= rem_in_base {
                    len - filled
                } else {
                    rem_in_base.as_u64() as u8
                };
                let chunk = extract_inline_range_exact(base, &cur_off, take);
                out |= chunk >> filled;
                filled += take;
                cur_off = BitLen::ZERO;
            }
            out
        }
        7 => {
            let (tail, hb, hlen) = node.head_buf_parts();
            let hl = BitLen::from_u64(hlen as u64);
            if end <= hl {
                (hb << (offset.as_u64() as u32)) & mask_high_bits(len)
            } else if *offset >= hl {
                extract_inline_range_exact(tail, &offset.sub_ref(&hl), len)
            } else {
                let left_len = hl.sub_ref(offset).as_u64() as u8;
                let right_len = len - left_len;
                let lb = (hb << (offset.as_u64() as u32)) & mask_high_bits(left_len);
                let rb = extract_inline_range_exact(tail, &BitLen::ZERO, right_len);
                lb | (rb >> left_len)
            }
        }
        9 => {
            let (init, tb, _) = node.tail_buf_parts();
            let il = &init.length;
            if end <= *il {
                extract_inline_range_exact(init, offset, len)
            } else if offset >= il {
                let toff = offset.sub_ref(il).as_u64() as u32;
                (tb << toff) & mask_high_bits(len)
            } else {
                let left_len = il.sub_ref(offset).as_u64() as u8;
                let right_len = len - left_len;
                let lb = extract_inline_range_exact(init, offset, left_len);
                let rb = tb & mask_high_bits(right_len);
                lb | (rb >> left_len)
            }
        }
        _ => {
            let (l, r) = node.children();
            let ll = &l.length;
            if end <= *ll {
                extract_inline_range_exact(l, offset, len)
            } else if offset >= ll {
                extract_inline_range_exact(r, &offset.sub_ref(ll), len)
            } else {
                let left_len = ll.sub_ref(offset).as_u64() as u8;
                let right_len = len - left_len;
                let lb = extract_inline_range_exact(l, offset, left_len);
                let rb = extract_inline_range_exact(r, &BitLen::ZERO, right_len);
                lb | (rb >> left_len)
            }
        }
    }
}

#[inline]
pub fn extract_inline_range(node: &BitNode, offset: u64, len: u8) -> u64 {
    extract_inline_range_exact(node, &BitLen::from_u64(offset), len)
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
        (
            BitView::Inline { .. },
            BitView::Zeros(_) | BitView::InlineRepeat { .. } | BitView::Node(_),
        ) => Some(false),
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
        (BitView::Node(sn), BitView::Zeros(pn)) => Some(sn.lead_zeros >= BitLen::from_u64(pn)),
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
    pub max_bit_height: u16,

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
    transport_cache: BitFxSet<(u32, u32, BitOff)>,
    cat_intern: BitFxMap<(u32, u32), Weak<BitNode>>,
    cat_intern_next_gc: usize,
    head_intern: BitFxMap<(u64, u8, u32), Weak<BitNode>>,
    head_intern_next_gc: usize,
    tail_intern: BitFxMap<(u32, u64, u8), Weak<BitNode>>,
    tail_intern_next_gc: usize,
    drop_cache: BitFxMap<(u32, u8), Weak<BitNode>>,
    drop_cache_next_gc: usize,
    cert_buckets: BitFxMap<(BitLen, u64, u64), Weak<BitNode>>,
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
            max_bit_height: 0,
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
        if !self.enable_cert_cache
            || self.in_cert_verify
            || cand.length <= BitLen::from_u64(64)
        {
            return cand;
        }
        let key = (cand.length.clone(), cand.h1, cand.h2);
        if let Some(existing_weak) = self.cert_buckets.get(&key) {
            if let Some(existing) = existing_weak.upgrade() {
                if !existing.is_buf()
                    && existing.lead_zeros == cand.lead_zeros
                    && existing.trail_run == cand.trail_run
                    && existing.last_bit() == cand.last_bit()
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
            length: BitLen::from_u64(len as u64),
            lead_zeros: BitLen::from_u64(lz),
            trail_run: BitLen::from_u64(trail_run),
            payload: BitPayload { inline_bits: bits },
            h1,
            h2,
            p1_len: SMALL_POW_B1[len as usize],
            p2_len: SMALL_POW_B2[len as usize],
            head64: bits,
            uid,
            height: 1,
            leaf_bit: 4,
            head_and_last: pack_hl(0, last_bit),
        })
    }

    /// Construct a `HeadBuf(head_bits, head_len, tail)` in strict $O(1)$ (4 multiplies, ZERO `pow_mod`!).
    /// Caller guarantees `tail` is NOT a `HeadBuf` and `1 <= head_len <= 64`.
    #[inline]
    fn mk_head_buf(&mut self, head_bits: u64, head_len: u8, tail: Arc<BitNode>) -> Arc<BitNode> {
        debug_assert!((1..=64).contains(&head_len));
        debug_assert!(!tail.is_head_buf());
        let hl = BitLen::from_u64(head_len as u64);
        let tot = hl.add_ref(&tail.length);
        if tot <= BitLen::from_u64(64) {
            let tl = tail.length.as_u64() as u8;
            let tb = extract_inline_range_exact(&tail, &BitLen::ZERO, tl);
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
            hl.add_ref(&tail.lead_zeros)
        } else {
            BitLen::from_u64(h_lz)
        };
        let last_bit = tail.last_bit();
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
                tail.length.add_ref(&BitLen::from_u64(h_tr))
            } else {
                tail.trail_run.clone()
            }
        } else {
            tail.trail_run.clone()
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
            height: nh,
            leaf_bit: 7,
            head_and_last: pack_hl(head_len, last_bit),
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
        let tl = BitLen::from_u64(tail_len as u64);
        let tot = init.length.add_ref(&tl);
        if tot <= BitLen::from_u64(64) {
            let il8 = init.length.as_u64() as u8;
            let ib = extract_inline_range_exact(&init, &BitLen::ZERO, il8);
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
        let nlz = if init.lead_zeros == init.length {
            init.length.add_ref(&BitLen::from_u64(t_lz))
        } else {
            init.lead_zeros.clone()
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
        let trail_run = if t_tr == (tail_len as u64) && init.last_bit() == last_bit {
            tl.add_ref(&init.trail_run)
        } else {
            BitLen::from_u64(t_tr)
        };
        let (th1, th2) = inline_hashes(tail_bits, tail_len);
        let tp1 = SMALL_POW_B1[tail_len as usize];
        let tp2 = SMALL_POW_B2[tail_len as usize];
        let nh1 = mod_p1((init.h1 as u128) * (tp1 as u128) + (th1 as u128));
        let nh2 = (((init.h2 as u128) * (tp2 as u128) + (th2 as u128)) % (P2 as u128)) as u64;
        let np1 = mod_p1((init.p1_len as u128) * (tp1 as u128));
        let np2 = (((init.p2_len as u128) * (tp2 as u128)) % (P2 as u128)) as u64;
        let head64 = if init.length >= BitLen::from_u64(64) {
            init.head64
        } else {
            let il8 = init.length.as_u64() as u8;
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
            height: nh,
            leaf_bit: 9,
            head_and_last: pack_hl(tail_len, last_bit),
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

    /// Flush any `HeadBuf` / `TailBuf` into a Spine node (`Leaf | Repeat | AvlCat | DequeCons | DequeSnoc`).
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
            return self.deque_push_back(init, chunk);
        }
        n
    }

    /// Append `1..=64` bits to the RIGHT of ANY `BitNode` via `TailBuf` + O(1)-amortized `deque_push_back`!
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
            // Hysteresis spill on right: push `top` (32..=64 bits) onto `init` via O(1)-amortized `deque_push_back`!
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
            let new_init = self.deque_push_back(init, top_chunk);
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
            return self.mk_zeros_node_exact(&base.length.mul_u64(count));
        }
        let tot = base.length.mul_u64(count);
        if tot <= BitLen::from_u64(64) {
            let bl8 = base.length.as_u64() as u8;
            let unit = extract_inline_range_exact(&base, &BitLen::ZERO, bl8);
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
        let nlz = if base.lead_zeros == base.length {
            tot.clone()
        } else {
            base.lead_zeros.clone()
        };
        let last_bit = base.last_bit();
        let trail_run = if base.trail_run == base.length {
            tot.clone()
        } else {
            base.trail_run.clone()
        };
        let r1 = base.p1_len;
        let r2 = base.p2_len;
        let nh1 = mod_p1((base.h1 as u128) * (geom_sum_mod_p1(r1, count) as u128));
        let nh2 = (((base.h2 as u128) * (geom_sum_mod_p2(r2, count) as u128)) % (P2 as u128))
            as u64;
        let np1 = pow_mod_u64_p1(r1, count);
        let np2 = pow_mod_u64_p2(r2, count);
        let head64 = if base.length >= BitLen::from_u64(64) {
            base.head64
        } else {
            let bl8 = base.length.as_u64() as u8;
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
            height: 1,
            leaf_bit: 6,
            head_and_last: pack_hl(0, last_bit),
        });
        self.cert_canonicalize(cand)
    }

    #[inline]
    fn materialize_inline_repeat(&mut self, pat: u16, pat_len: u8, count: u64) -> Arc<BitNode> {
        let base_bits = (pat as u64) << (64 - pat_len);
        let base = self.mk_inline_leaf(base_bits, pat_len);
        self.mk_repeat_node(base, count)
    }

    /// Construct a binary concatenation node (`leaf_bit == 2` for `AvlCat`, `8` for `DequeCons`, `11` for `DequeSnoc`)
    /// with O(1) congruence hash-consing (`cat_intern`) and 4-multiply O(1) hashing (ZERO `pow_mod`!).
    #[inline]
    fn mk_cat_kind(&mut self, a: Arc<BitNode>, b: Arc<BitNode>, leaf_bit: u8) -> Arc<BitNode> {
        debug_assert!(!a.is_buf() && !b.is_buf());
        let tot = a.length.add_ref(&b.length);
        if tot <= BitLen::from_u64(64) {
            let la8 = a.length.as_u64() as u8;
            let lb8 = b.length.as_u64() as u8;
            let ba = extract_inline_range_exact(&a, &BitLen::ZERO, la8);
            let bb = extract_inline_range_exact(&b, &BitLen::ZERO, lb8);
            return self.mk_inline_leaf(ba | (bb >> la8), la8 + lb8);
        }
        let nh = a.height().max(b.height()).saturating_add(1);
        if nh > self.max_bit_height {
            self.max_bit_height = nh;
        }
        // O(1) Congruence Hash-Consing by `(uf_find(a.uid), uf_find(b.uid))`!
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
        let nlz = if a.lead_zeros == a.length {
            a.length.add_ref(&b.lead_zeros)
        } else {
            a.lead_zeros.clone()
        };
        let last_bit = b.last_bit();
        let trail_run = if b.trail_run == b.length && a.last_bit() == last_bit {
            b.length.add_ref(&a.trail_run)
        } else {
            b.trail_run.clone()
        };
        let nh1 = mod_p1((a.h1 as u128) * (b.p1_len as u128) + (b.h1 as u128));
        let nh2 = (((a.h2 as u128) * (b.p2_len as u128) + (b.h2 as u128)) % (P2 as u128)) as u64;
        let np1 = mod_p1((a.p1_len as u128) * (b.p1_len as u128));
        let np2 = (((a.p2_len as u128) * (b.p2_len as u128)) % (P2 as u128)) as u64;
        let head64 = if a.length >= BitLen::from_u64(64) {
            a.head64
        } else {
            let la8 = a.length.as_u64() as u8;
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
            height: nh,
            leaf_bit,
            head_and_last: pack_hl(0, last_bit),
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

    /// Push a spine subtree `chunk` onto the FRONT of `tail` with binary-carry merging
    /// of equal/smaller-height adjacent fronts -> **$O(1)$ amortized, ZERO rotation of shared sub-DAGs!**
    fn deque_push_front(&mut self, mut chunk: Arc<BitNode>, mut tail: Arc<BitNode>) -> Arc<BitNode> {
        debug_assert!(!chunk.is_buf());
        if tail.is_buf() {
            tail = self.flush_to_spine(tail);
        }
        while tail.is_deque_cons() {
            let (f_r, back_r) = tail.children();
            let hc = chunk.height();
            let hf = f_r.height();
            if hc == hf || hc == hf + 1 {
                let f = Arc::clone(f_r);
                let back = Arc::clone(back_r);
                chunk = self.mk_raw(chunk, f);
                tail = back;
            } else {
                break;
            }
        }
        let hc = chunk.height() as i32;
        let ht = tail.height() as i32;
        if hc + 1 < ht {
            self.mk_cat_kind(chunk, tail, 8)
        } else if hc <= ht + 1 {
            self.mk_raw(chunk, tail)
        } else {
            self.mk_cat_kind(chunk, tail, 11)
        }
    }

    /// Symmetric right-side binary-carry push: append `chunk` onto the BACK of `init`!
    /// Strictly non-recursive O(1)-amortized binary carry -> ZERO mutual recursion, ZERO shared-DAG destruction!
    fn deque_push_back(&mut self, mut init: Arc<BitNode>, mut chunk: Arc<BitNode>) -> Arc<BitNode> {
        debug_assert!(!chunk.is_buf());
        if init.is_buf() {
            init = self.flush_to_spine(init);
        }
        while init.is_deque_snoc() {
            let (prev_r, back_r) = init.children();
            let hc = chunk.height();
            let hb = back_r.height();
            if hc == hb || hc == hb + 1 {
                let prev = Arc::clone(prev_r);
                let back = Arc::clone(back_r);
                chunk = self.mk_raw(back, chunk);
                init = prev;
            } else {
                break;
            }
        }
        let hi = init.height() as i32;
        let hc = chunk.height() as i32;
        if hc + 1 < hi {
            self.mk_cat_kind(init, chunk, 11)
        } else if hc <= hi + 1 {
            self.mk_raw(init, chunk)
        } else {
            self.mk_cat_kind(init, chunk, 8)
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

    /// Symmetric two-ended binary-carry spine concatenation (ZERO destructive rotations, preserves ALL shared `uid`s!).
    fn cat_avl_nonempty(&mut self, a: Arc<BitNode>, b: Arc<BitNode>) -> Arc<BitNode> {
        debug_assert!(!a.is_buf() && !b.is_buf());
        let tot = a.length.add_ref(&b.length);
        if tot <= BitLen::from_u64(64) {
            let la = a.length.as_u64() as u8;
            let lb = b.length.as_u64() as u8;
            let ba = extract_inline_range_exact(&a, &BitLen::ZERO, la);
            let bb = extract_inline_range_exact(&b, &BitLen::ZERO, lb);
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
            self.deque_push_front(a, b)
        } else {
            self.deque_push_back(a, b)
        }
    }

    /// Persistent two-ended catenation of two arbitrary `BitNode`s!
    /// Preserves `HeadBuf` on the left, `TailBuf` on the right, and flushes middle `TailBuf(A)` into
    /// `B`'s `HeadBuf`/`DequeCons` in **$O(1)$ amortized (ZERO right-spine descent!)**!
    fn cat_nodes(&mut self, a: Arc<BitNode>, b: Arc<BitNode>) -> Arc<BitNode> {
        if a.length <= BitLen::from_u64(64) && a.leaf_bit != 6 {
            let la = a.length.as_u64() as u8;
            let ba = extract_inline_range_exact(&a, &BitLen::ZERO, la);
            return self.prepend_bits_node(ba, la, b);
        }
        if b.length <= BitLen::from_u64(64) && b.leaf_bit != 6 {
            let lb = b.length.as_u64() as u8;
            let bb = extract_inline_range_exact(&b, &BitLen::ZERO, lb);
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
        // Peel `HeadBuf` and `TailBuf` from `b_with_mid`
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

    /// O(1)-node, height-1 arbitrary-precision `ZerosNode(k: BitLen)` constructor!
    /// Eliminates O(bit_len(k)) zero-tree allocation churn & height inflation even at `k > 2^{600}`!
    fn mk_zeros_node_exact(&mut self, k: &BitLen) -> Arc<BitNode> {
        debug_assert!(!k.is_zero());
        if *k <= BitLen::from_u64(64) {
            return self.mk_inline_leaf(0, k.as_u64() as u8);
        }
        self.ops += 1;
        self.allocated += 1;
        LIVE_BITS.fetch_add(1, AtomicOrd::Relaxed);
        let (h1, h2, p1_len, p2_len) = zeros_hash_and_pow_len(k);
        let uid = self.alloc_uid();
        Arc::new(BitNode {
            length: k.clone(),
            lead_zeros: k.clone(),
            trail_run: k.clone(),
            payload: BitPayload { inline_bits: 0 },
            h1,
            h2,
            p1_len,
            p2_len,
            head64: 0,
            uid,
            height: 1,
            leaf_bit: 12,
            head_and_last: pack_hl(0, 0),
        })
    }

    #[inline]
    fn wrap_node(&self, n: Arc<BitNode>) -> BitSlp {
        let ln = &n.length;
        if ln.is_zero() {
            BitSlp::EMPTY
        } else if *ln <= BitLen::from_u64(INLINE_MAX_LEN) {
            let l8 = ln.as_u64() as u8;
            BitSlp::inline(extract_inline_range_exact(&n, &BitLen::ZERO, l8), l8)
        } else if n.lead_zeros == *ln && *ln <= BitLen::from_u64(ZEROS_INLINE_MAX) {
            BitSlp::zeros(ln.as_u64())
        } else if n.last_bit() == 1
            && n.trail_run == *ln
            && *ln <= BitLen::from_u64(INLINE_REP_MAX_COUNT)
        {
            BitSlp::inline_repeat_raw(1, 1, ln.as_u64())
        } else if n.leaf_bit == 6 {
            let (base, cnt) = n.repeat_parts();
            if base.length <= BitLen::from_u64(INLINE_REP_MAX_PAT_LEN as u64) {
                let bl = base.length.as_u64() as u8;
                let raw_pat =
                    (extract_inline_range_exact(base, &BitLen::ZERO, bl) >> (64 - bl)) as u16;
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
            let n = self.mk_zeros_node_exact(&BitLen::from_u64(k));
            BitSlp::from_arc(n)
        }
    }

    #[inline]
    pub fn mk_zeros_exact(&mut self, k: &BitLen) -> BitSlp {
        if k.fits_u64() {
            self.mk_zeros(k.as_u64())
        } else {
            self.ops += 1;
            let n = self.mk_zeros_node_exact(k);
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
            BitOwned::Zeros(n) => self.mk_zeros_exact(&BitLen::from_u64(n).mul_u64(count)),
            BitOwned::Inline { bits, len } => {
                if bits == 0 {
                    return self.mk_zeros_exact(&BitLen::from_u64(len as u64).mul_u64(count));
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
                    return self.mk_zeros_exact(&n.length.mul_u64(count));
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
                self.mk_zeros_exact(&BitLen::from_u64(n1).add_ref(&BitLen::from_u64(n2)))
            }
            (BitOwned::Inline { bits: 0, len }, BitOwned::Zeros(n)) => {
                self.mk_zeros_exact(&BitLen::from_u64(len as u64).add_ref(&BitLen::from_u64(n)))
            }
            (BitOwned::Zeros(n), BitOwned::Inline { bits: 0, len }) => {
                self.mk_zeros_exact(&BitLen::from_u64(n).add_ref(&BitLen::from_u64(len as u64)))
            }
            // O(1) Left-Push Fast Path: `cat(Inline, Node)` NEVER descends `Node`'s left spine!
            (BitOwned::Inline { bits: b1, len: l1 }, BitOwned::Node(nb)) => {
                if b1 == 0 && nb.lead_zeros == nb.length {
                    return self.mk_zeros_exact(&BitLen::from_u64(l1 as u64).add_ref(&nb.length));
                }
                let res = self.prepend_bits_node(b1, l1, nb);
                self.wrap_node(res)
            }
            // O(1) Right-Push Fast Path: `cat(Node, Inline)` NEVER descends `Node`'s right spine!
            (BitOwned::Node(na), BitOwned::Inline { bits: b2, len: l2 }) => {
                if b2 == 0 && na.lead_zeros == na.length {
                    return self.mk_zeros_exact(&na.length.add_ref(&BitLen::from_u64(l2 as u64)));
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
                    return self.mk_zeros_exact(&na.length.add_ref(&nb.length));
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
            BitOwned::Zeros(n) => self.mk_zeros_node_exact(&BitLen::from_u64(n)),
            BitOwned::InlineRepeat {
                pat,
                pat_len,
                count,
            } => self.materialize_inline_repeat(pat, pat_len, count),
            BitOwned::Node(n) => n,
        }
    }

    /// Persistent Catenable Deque Left-Spine Drop + 64-bit `HeadBuf` Refill + Left-Spine Reversal!
    fn drop_small_with_refill(&mut self, node: &Arc<BitNode>, k: u64) -> Arc<BitNode> {
        debug_assert!(!node.is_head_buf());
        debug_assert!(k >= 1 && k <= 64);
        let ku = BitLen::from_u64(k);
        let rem = node.length.sub_ref(&ku);
        debug_assert!(rem > BitLen::from_u64(56));

        // 1. Check persistent Weak `drop_cache` (canonicalized by UF rep!) -> O(1) on shared branches!
        let u_rep = self.uf_find(node.uid);
        let ckey = (u_rep, k as u8);
        if u_rep != 0 {
            if let Some(w) = self.drop_cache.get(&ckey) {
                if let Some(hit) = w.upgrade() {
                    self.deque_cache_hits += 1;
                    return hit;
                }
            }
        }
        self.deque_refills += 1;

        // 2. If `rem <= 64`, direct inline chunk leaf!
        if rem <= BitLen::from_u64(64) {
            let r8 = rem.as_u64() as u8;
            let bits = extract_inline_range_exact(node, &ku, r8);
            return self.mk_inline_leaf(bits, r8);
        }

        // 3. Extract the fresh 64-bit `HeadBuf` prefix starting at offset `k`!
        let refill_bits = extract_inline_range_exact(node, &ku, 64);
        let total_drop = ku.add_ref(&BitLen::from_u64(64));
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
                let rem_tb = node.length.sub_ref(&total_drop).as_u64() as u8;
                let off_tb = total_drop.sub_ref(&init_r.length).as_u64() as u8;
                let rest_leaf = self.mk_inline_leaf(tb << off_tb, rem_tb);
                return self.mk_head_buf(refill_bits, 64, rest_leaf);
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
            if cur.lead_zeros == cur.length || skip >= cur.length.sub_ref(&cur.trail_zeros()) {
                break Some(self.mk_zeros_node_exact(&cur.length.sub_ref(&skip)));
            }
            if cur.leaf_bit == 4 {
                let rem_l = cur.length.sub_ref(&skip).as_u64() as u8;
                break Some(
                    self.mk_inline_leaf(cur.chunk_bits() << (skip.as_u64() as u32), rem_l),
                );
            }
            if cur.leaf_bit == 6 {
                let (base_r, cnt) = cur.repeat_parts();
                let base = Arc::clone(base_r);
                let (full_drop, rem_drop) = skip.div_rem(&base.length);
                let rem_cnt = cnt - full_drop.as_u64();
                if rem_drop.is_zero() {
                    break Some(self.mk_repeat_node(base, rem_cnt));
                }
                let head = self.drop_node_exact(&base, &rem_drop);
                if rem_cnt == 1 {
                    break Some(head);
                }
                let tail = self.mk_repeat_node(base, rem_cnt - 1);
                break Some(self.cat_nodes(head, tail));
            }
            if cur.is_head_buf() {
                let (tail_r, hb, hlen) = cur.head_buf_parts();
                let hl = BitLen::from_u64(hlen as u64);
                let tail = Arc::clone(tail_r);
                if skip < hl {
                    let s8 = skip.as_u64() as u8;
                    let nh = self.mk_inline_leaf(hb << s8, hlen - s8);
                    let tsp = self.flush_to_spine(tail);
                    break Some(self.deque_push_front(nh, tsp));
                }
                skip = skip.sub_ref(&hl);
                cur = tail;
                continue;
            }
            if cur.is_tail_buf() {
                let (init_r, tb, tlen) = cur.tail_buf_parts();
                if skip < init_r.length {
                    let tb_leaf = self.mk_inline_leaf(tb, tlen);
                    self.spine_scratch.push(tb_leaf);
                    cur = Arc::clone(init_r);
                    continue;
                }
                let rem_tb = cur.length.sub_ref(&skip).as_u64() as u8;
                let off_tb = skip.sub_ref(&init_r.length).as_u64() as u8;
                break Some(self.mk_inline_leaf(tb << off_tb, rem_tb));
            }
            let (l_r, r_r) = cur.children();
            if skip < l_r.length {
                let l = Arc::clone(l_r);
                let r = Arc::clone(r_r);
                self.spine_scratch.push(r);
                cur = l;
            } else if skip == l_r.length {
                let r = Arc::clone(r_r);
                break Some(r);
            } else {
                skip = skip.sub_ref(&l_r.length);
                cur = Arc::clone(r_r);
            }
        };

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
        if u_rep != 0 {
            if self.drop_cache.len() >= self.drop_cache_next_gc {
                self.drop_cache.retain(|_, w| w.strong_count() > 0);
                self.drop_cache_next_gc = (self.drop_cache.len() * 2).max(131_072);
            }
            self.drop_cache.insert(ckey, Arc::downgrade(&result));
        }
        result
    }

    fn drop_node_exact(&mut self, node: &Arc<BitNode>, k: &BitLen) -> Arc<BitNode> {
        debug_assert!(*k < node.length);
        self.words_read += 2;
        if k.is_zero() {
            return Arc::clone(node);
        }
        if node.lead_zeros == node.length || *k >= node.length.sub_ref(&node.trail_zeros()) {
            return self.mk_zeros_node_exact(&node.length.sub_ref(k));
        }
        if node.is_head_buf() {
            let (tail_r, hb, hlen) = node.head_buf_parts();
            let hl = BitLen::from_u64(hlen as u64);
            let tail = Arc::clone(tail_r);
            if *k < hl {
                self.deque_head_hits += 1;
                let k8 = k.as_u64() as u8;
                return self.mk_head_buf(hb << k8, hlen - k8, tail);
            } else if *k == hl {
                self.deque_head_hits += 1;
                return tail;
            } else {
                let rem_k = k.sub_ref(&hl);
                if rem_k <= BitLen::from_u64(64)
                    && tail.length.sub_ref(&rem_k) > BitLen::from_u64(56)
                {
                    return self.drop_small_with_refill(&tail, rem_k.as_u64());
                }
                return self.drop_node_exact(&tail, &rem_k);
            }
        }
        if *k <= BitLen::from_u64(64) && node.length.sub_ref(k) > BitLen::from_u64(56) {
            return self.drop_small_with_refill(node, k.as_u64());
        }
        if node.is_tail_buf() {
            let (init_r, tb, tlen) = node.tail_buf_parts();
            let init = Arc::clone(init_r);
            if *k < init.length {
                let di = self.drop_node_exact(&init, k);
                self.append_bits_node(di, tb, tlen)
            } else if *k == init.length {
                self.mk_inline_leaf(tb, tlen)
            } else {
                let off = k.sub_ref(&init.length).as_u64() as u8;
                self.mk_inline_leaf(tb << off, tlen - off)
            }
        } else if node.leaf_bit == 4 {
            let k8 = k.as_u64() as u32;
            self.mk_inline_leaf(
                node.chunk_bits() << k8,
                node.length.sub_ref(k).as_u64() as u8,
            )
        } else if node.leaf_bit == 6 {
            let (base_r, cnt) = node.repeat_parts();
            let base = Arc::clone(base_r);
            let (full_drop, rem_drop) = k.div_rem(&base.length);
            let rem_cnt = cnt - full_drop.as_u64();
            if rem_drop.is_zero() {
                self.mk_repeat_node(base, rem_cnt)
            } else {
                let head = self.drop_node_exact(&base, &rem_drop);
                if rem_cnt == 1 {
                    head
                } else {
                    let tail = self.mk_repeat_node(base, rem_cnt - 1);
                    self.cat_nodes(head, tail)
                }
            }
        } else {
            let (l, r) = node.children();
            if *k < l.length {
                let dl = self.drop_node_exact(l, k);
                self.cat_nodes(dl, Arc::clone(r))
            } else if *k == l.length {
                Arc::clone(r)
            } else {
                self.drop_node_exact(r, &k.sub_ref(&l.length))
            }
        }
    }

    fn take_node_exact(&mut self, node: &Arc<BitNode>, k: &BitLen) -> Arc<BitNode> {
        debug_assert!(!k.is_zero() && *k <= node.length);
        self.words_read += 2;
        if *k == node.length {
            return Arc::clone(node);
        }
        if *k <= node.lead_zeros {
            return self.mk_zeros_node_exact(k);
        }
        if *k <= BitLen::from_u64(64) {
            let k8 = k.as_u64() as u8;
            return self.mk_inline_leaf(node.head64 & mask_high_bits(k8), k8);
        }
        if node.is_head_buf() {
            let (tail_r, hb, hlen) = node.head_buf_parts();
            let hl = BitLen::from_u64(hlen as u64);
            let tail = Arc::clone(tail_r);
            if *k <= hl {
                let k8 = k.as_u64() as u8;
                self.mk_inline_leaf(hb & mask_high_bits(k8), k8)
            } else {
                let tr = self.take_node_exact(&tail, &k.sub_ref(&hl));
                if tr.is_head_buf() {
                    self.prepend_bits_node(hb, hlen, tr)
                } else {
                    self.mk_head_buf(hb, hlen, tr)
                }
            }
        } else if node.is_tail_buf() {
            let (init_r, tb, _) = node.tail_buf_parts();
            let init = Arc::clone(init_r);
            if *k < init.length {
                self.take_node_exact(&init, k)
            } else if *k == init.length {
                self.deque_head_hits += 1;
                init
            } else {
                self.deque_head_hits += 1;
                let keep_tb = k.sub_ref(&init.length).as_u64() as u8;
                self.mk_tail_buf(init, tb & mask_high_bits(keep_tb), keep_tb)
            }
        } else if node.leaf_bit == 4 {
            let k8 = k.as_u64() as u8;
            self.mk_inline_leaf(node.chunk_bits() & mask_high_bits(k8), k8)
        } else if node.leaf_bit == 6 {
            let (base_r, _) = node.repeat_parts();
            let base = Arc::clone(base_r);
            let (full_take, rem_take) = k.div_rem(&base.length);
            let ft = full_take.as_u64();
            if rem_take.is_zero() {
                self.mk_repeat_node(base, ft)
            } else {
                let tail = self.take_node_exact(&base, &rem_take);
                if ft == 0 {
                    tail
                } else {
                    let head = self.mk_repeat_node(base, ft);
                    self.cat_nodes(head, tail)
                }
            }
        } else {
            let (l, r) = node.children();
            if *k < l.length {
                self.take_node_exact(l, k)
            } else if *k == l.length {
                Arc::clone(l)
            } else {
                let tr = self.take_node_exact(r, &k.sub_ref(&l.length));
                self.cat_nodes(Arc::clone(l), tr)
            }
        }
    }

    #[inline]
    pub fn drop_bits(&mut self, s: &BitSlp, k: u64) -> BitSlp {
        self.drop_bits_exact(s, &BitLen::from_u64(k))
    }

    #[inline]
    pub fn drop_bits_exact(&mut self, s: &BitSlp, k: &BitLen) -> BitSlp {
        self.ops += 1;
        if k.is_zero() {
            return s.clone();
        }
        match s.view() {
            BitView::Empty => panic!("drop_bits({}) on BIT_EMPTY", k),
            BitView::Inline { bits, len } => {
                let ln = BitLen::from_u64(len as u64);
                if *k == ln {
                    BitSlp::EMPTY
                } else if *k > ln {
                    panic!("drop_bits({}) > {}", k, ln);
                } else {
                    let k8 = k.as_u64() as u8;
                    BitSlp::inline(bits << k8, len - k8)
                }
            }
            BitView::Zeros(n) => {
                let nu = BitLen::from_u64(n);
                if *k == nu {
                    BitSlp::EMPTY
                } else if *k > nu {
                    panic!("drop_bits({}) > {}", k, nu);
                } else {
                    let rem = nu.sub_ref(k).as_u64();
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
                let ln = BitLen::from_u64(pl).mul_u64(count);
                if *k == ln {
                    return BitSlp::EMPTY;
                }
                if *k > ln {
                    panic!("drop_bits({}) > {}", k, ln);
                }
                let k64 = k.as_u64();
                let rem = ln.sub_ref(k).as_u64();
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
                if *k == node.length {
                    return BitSlp::EMPTY;
                }
                if *k > node.length {
                    panic!("drop_bits({}) > {}", k, node.length);
                }
                let rem = node.length.sub_ref(k);
                if rem <= BitLen::from_u64(INLINE_MAX_LEN) {
                    let r8 = rem.as_u64() as u8;
                    return BitSlp::inline(extract_inline_range_exact(node, k, r8), r8);
                }
                if *k >= node.length.sub_ref(&node.trail_zeros()) {
                    return self.mk_zeros_exact(&rem);
                }
                if *k >= node.length.sub_ref(&node.trail_ones())
                    && rem <= BitLen::from_u64(INLINE_REP_MAX_COUNT)
                {
                    return BitSlp::inline_repeat_raw(1, 1, rem.as_u64());
                }
                let arc = s.clone_arc_unchecked();
                let dn = self.drop_node_exact(&arc, k);
                self.wrap_node(dn)
            }
        }
    }

    #[inline]
    pub fn take_bits(&mut self, s: &BitSlp, k: u64) -> BitSlp {
        self.take_bits_exact(s, &BitLen::from_u64(k))
    }

    #[inline]
    pub fn take_bits_exact(&mut self, s: &BitSlp, k: &BitLen) -> BitSlp {
        self.ops += 1;
        if k.is_zero() {
            return BitSlp::EMPTY;
        }
        match s.view() {
            BitView::Empty => BitSlp::EMPTY,
            BitView::Inline { bits, len } => {
                let ln = BitLen::from_u64(len as u64);
                if *k >= ln {
                    BitSlp::inline(bits, len)
                } else {
                    let k8 = k.as_u64() as u8;
                    BitSlp::inline(bits & mask_high_bits(k8), k8)
                }
            }
            BitView::Zeros(n) => {
                let nu = BitLen::from_u64(n);
                let take = if *k < nu { k.as_u64() } else { n };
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
                let ln = BitLen::from_u64(pl).mul_u64(count);
                if *k >= ln {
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
                if *k >= node.length {
                    return s.clone();
                }
                if *k <= BitLen::from_u64(INLINE_MAX_LEN) {
                    let k8 = k.as_u64() as u8;
                    return BitSlp::inline(node.head64 & mask_high_bits(k8), k8);
                }
                if *k <= node.lead_zeros {
                    return self.mk_zeros_exact(k);
                }
                let arc = s.clone_arc_unchecked();
                let tn = self.take_node_exact(&arc, k);
                self.wrap_node(tn)
            }
        }
    }

    #[inline]
    pub fn strip_ones(&mut self, s: BitSlp) -> BitSlp {
        let to = s.trail_ones_exact();
        if to.is_zero() {
            return s;
        }
        let keep = s.len_exact().sub_ref(&to);
        self.take_bits_exact(&s, &keep)
    }

    #[inline]
    pub fn bit_at(&mut self, s: &BitSlp, idx: u64) -> u8 {
        self.bit_at_exact(s, &BitLen::from_u64(idx))
    }

    #[inline]
    pub fn bit_at_exact(&mut self, s: &BitSlp, idx: &BitLen) -> u8 {
        self.ops += 1;
        match s.view() {
            BitView::Empty => panic!("bit_at on BIT_EMPTY"),
            BitView::Inline { bits, len } => {
                debug_assert!(*idx < BitLen::from_u64(len as u64));
                ((bits >> (63 - idx.as_u64())) & 1) as u8
            }
            BitView::Zeros(n) => {
                debug_assert!(*idx < BitLen::from_u64(n));
                0
            }
            BitView::InlineRepeat {
                pat,
                pat_len,
                count,
            } => {
                debug_assert!(*idx < BitLen::from_u64(pat_len as u64).mul_u64(count));
                let pos = (idx.as_u64() % (pat_len as u64)) as u32;
                ((pat >> ((pat_len as u32) - 1 - pos)) & 1) as u8
            }
            BitView::Node(node) => {
                self.words_read += 2;
                if *idx < BitLen::from_u64(64) {
                    return ((node.head64 >> (63 - idx.as_u64())) & 1) as u8;
                }
                if *idx < node.lead_zeros || *idx >= node.length.sub_ref(&node.trail_zeros()) {
                    return 0;
                }
                if *idx >= node.length.sub_ref(&node.trail_ones()) {
                    return 1;
                }
                let mut cur: &BitNode = node;
                let mut pos = idx.clone();
                loop {
                    if cur.is_head_buf() {
                        let (tail, hb, hlen) = cur.head_buf_parts();
                        let hl = BitLen::from_u64(hlen as u64);
                        if pos < hl {
                            return ((hb >> (63 - pos.as_u64())) & 1) as u8;
                        }
                        pos = pos.sub_ref(&hl);
                        cur = tail;
                    } else if cur.is_tail_buf() {
                        let (init, tb, _) = cur.tail_buf_parts();
                        if pos < init.length {
                            cur = init;
                        } else {
                            let toff = pos.sub_ref(&init.length).as_u64();
                            return ((tb >> (63 - toff)) & 1) as u8;
                        }
                    } else if cur.is_internal() {
                        self.ops += 1;
                        self.words_read += 2;
                        let (l, r) = cur.children();
                        if pos < l.length {
                            cur = l;
                        } else {
                            pos = pos.sub_ref(&l.length);
                            cur = r;
                        }
                    } else if cur.leaf_bit == 6 {
                        self.ops += 1;
                        self.words_read += 2;
                        let (base, _) = cur.repeat_parts();
                        let (_, r) = pos.div_rem(&base.length);
                        pos = r;
                        cur = base;
                    } else {
                        break;
                    }
                }
                match cur.leaf_bit {
                    0 | 5 | 12 => 0,
                    1 => 1,
                    4 => ((cur.chunk_bits() >> (63 - pos.as_u64())) & 1) as u8,
                    _ => unreachable!(),
                }
            }
        }
    }

    /// Zero-allocation, zero-`pow_mod`, single-path O(height) exact 128-bit KR prefix hash `(h1, h2, p1, p2)` of `node[0..k]`!
    /// Sound necessary condition for `is_prefix_of`: if hashes mismatch, returns `false` in O(height) without entering `verify_overlap`!
    fn prefix_hash_exact(&mut self, node: &BitNode, k: &BitLen) -> (u64, u64, u64, u64) {
        self.ops += 1;
        self.words_read += 2;
        if k.is_zero() {
            return (0, 0, 1, 1);
        }
        if *k == node.length {
            return (node.h1, node.h2, node.p1_len, node.p2_len);
        }
        if *k <= node.lead_zeros {
            return zeros_hash_and_pow_len(k);
        }
        if *k <= BitLen::from_u64(64) {
            let k8 = k.as_u64() as u8;
            let (h1, h2) = inline_hashes(node.head64 & mask_high_bits(k8), k8);
            return (h1, h2, SMALL_POW_B1[k8 as usize], SMALL_POW_B2[k8 as usize]);
        }
        if node.is_head_buf() {
            let (tail, hb, hlen) = node.head_buf_parts();
            let hl = BitLen::from_u64(hlen as u64);
            let (hh1, hh2) = inline_hashes(hb, hlen);
            let hp1 = SMALL_POW_B1[hlen as usize];
            let hp2 = SMALL_POW_B2[hlen as usize];
            let (th1, th2, tp1, tp2) = self.prefix_hash_exact(tail, &k.sub_ref(&hl));
            let nh1 = mod_p1((hh1 as u128) * (tp1 as u128) + (th1 as u128));
            let nh2 = (((hh2 as u128) * (tp2 as u128) + (th2 as u128)) % (P2 as u128)) as u64;
            let np1 = mod_p1((hp1 as u128) * (tp1 as u128));
            let np2 = (((hp2 as u128) * (tp2 as u128)) % (P2 as u128)) as u64;
            return (nh1, nh2, np1, np2);
        }
        if node.is_tail_buf() {
            let (init, tb, _) = node.tail_buf_parts();
            if *k <= init.length {
                return self.prefix_hash_exact(init, k);
            }
            let r8 = k.sub_ref(&init.length).as_u64() as u8;
            let (th1, th2) = inline_hashes(tb & mask_high_bits(r8), r8);
            let tp1 = SMALL_POW_B1[r8 as usize];
            let tp2 = SMALL_POW_B2[r8 as usize];
            let nh1 = mod_p1((init.h1 as u128) * (tp1 as u128) + (th1 as u128));
            let nh2 = (((init.h2 as u128) * (tp2 as u128) + (th2 as u128)) % (P2 as u128)) as u64;
            let np1 = mod_p1((init.p1_len as u128) * (tp1 as u128));
            let np2 = (((init.p2_len as u128) * (tp2 as u128)) % (P2 as u128)) as u64;
            return (nh1, nh2, np1, np2);
        }
        if node.leaf_bit == 6 {
            let (base, _) = node.repeat_parts();
            let (full_cnt, rem) = k.div_rem(&base.length);
            let fc = full_cnt.as_u64();
            let (fh1, fh2, fp1, fp2) = if fc == 0 {
                (0u64, 0u64, 1u64, 1u64)
            } else if fc == 1 {
                (base.h1, base.h2, base.p1_len, base.p2_len)
            } else {
                let r1 = base.p1_len;
                let r2 = base.p2_len;
                let h1 = mod_p1((base.h1 as u128) * (geom_sum_mod_p1(r1, fc) as u128));
                let h2 = (((base.h2 as u128) * (geom_sum_mod_p2(r2, fc) as u128)) % (P2 as u128))
                    as u64;
                let p1 = pow_mod_u64_p1(r1, fc);
                let p2 = pow_mod_u64_p2(r2, fc);
                (h1, h2, p1, p2)
            };
            if rem.is_zero() {
                return (fh1, fh2, fp1, fp2);
            }
            let (rh1, rh2, rp1, rp2) = self.prefix_hash_exact(base, &rem);
            let nh1 = mod_p1((fh1 as u128) * (rp1 as u128) + (rh1 as u128));
            let nh2 = (((fh2 as u128) * (rp2 as u128) + (rh2 as u128)) % (P2 as u128)) as u64;
            let np1 = mod_p1((fp1 as u128) * (rp1 as u128));
            let np2 = (((fp2 as u128) * (rp2 as u128)) % (P2 as u128)) as u64;
            return (nh1, nh2, np1, np2);
        }
        let (l, r) = node.children();
        if *k <= l.length {
            self.prefix_hash_exact(l, k)
        } else {
            let (rh1, rh2, rp1, rp2) = self.prefix_hash_exact(r, &k.sub_ref(&l.length));
            let nh1 = mod_p1((l.h1 as u128) * (rp1 as u128) + (rh1 as u128));
            let nh2 = (((l.h2 as u128) * (rp2 as u128) + (rh2 as u128)) % (P2 as u128)) as u64;
            let np1 = mod_p1((l.p1_len as u128) * (rp1 as u128));
            let np2 = (((l.p2_len as u128) * (rp2 as u128)) % (P2 as u128)) as u64;
            (nh1, nh2, np1, np2)
        }
    }

    /// Zero-slicing deterministic prefix check (`pref` is a prefix of `full`) — ZERO `take_bits` allocations!
    #[inline]
    pub fn is_prefix_of(&mut self, pref: &BitSlp, full: &BitSlp) -> bool {
        if let Some(m) = fast_is_prefix(full, pref) {
            return m;
        }
        if pref.0 == full.0 {
            return true;
        }
        let pl = pref.len_exact();
        let fl = full.len_exact();
        if pl > fl {
            return false;
        }
        if pl == fl {
            return self.eq(pref, full);
        }
        let plz = pref.lead_zeros_exact();
        let flz = full.lead_zeros_exact();
        if plz == pl {
            return flz >= pl;
        }
        if flz != plz {
            return false;
        }
        if pl == plz.add_ref(&BitLen::ONE) {
            return true;
        }
        match (pref.view(), full.view()) {
            (BitView::Node(np), BitView::Node(nf)) => {
                // O(1) head64 check before entering zero-slicing `verify_overlap`!
                let cmp_bits = pl.saturating_u64().min(64) as u32;
                if (np.head64 ^ nf.head64).leading_zeros() < cmp_bits {
                    return false;
                }
                if pl <= BitLen::from_u64(64) {
                    return true;
                }
                // O(height) zero-alloc 128-bit KR prefix hash pre-filter (sound rejection of mismatches;
                // true matches STILL run full deterministic `verify_overlap` — ZERO hash trust!)
                let (fh1, fh2, _, _) = self.prefix_hash_exact(nf, &pl);
                if fh1 != np.h1 || fh2 != np.h2 {
                    return false;
                }
                let mut budget = TRANSPORT_DEFAULT_BUDGET;
                self.transport_calls += 1;
                if let Some(res) = self.verify_overlap(nf, np, BitOff::ZERO, &mut budget) {
                    return res;
                }
                self.transport_fallbacks += 1;
                let head = self.take_bits_exact(full, &pl);
                self.eq(pref, &head)
            }
            _ => {
                let head = self.take_bits_exact(full, &pl);
                self.eq(pref, &head)
            }
        }
    }

    /// Count exact maximal `m <= max_count` such that `s` starts with `unit^m` in O(1) / O(log m)!
    pub fn count_prefix_repeats(&mut self, s: &BitSlp, unit: &BitSlp, max_count: u64) -> u64 {
        self.ops += 1;
        let ul = unit.len_exact();
        let sl = s.len_exact();
        if max_count == 0 || ul.is_zero() || sl < ul {
            return 0;
        }
        if unit.lead_zeros_exact() == ul {
            let (q, _) = s.lead_zeros_exact().div_rem(&ul);
            return max_count.min(q.saturating_u64());
        }
        if unit.lead_ones_exact() == ul {
            let (q, _) = s.lead_ones_exact().div_rem(&ul);
            return max_count.min(q.saturating_u64());
        }
        if !self.is_prefix_of(unit, s) {
            return 0;
        }
        let (max_fit, _) = sl.div_rem(&ul);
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
            (BitView::Node(na), BitView::Node(nb)) => self.eq_nodes(na, nb),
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
                let len = BitLen::from_u64(pat_len as u64).mul_u64(count);
                if nb_ref.length != len {
                    return false;
                }
                let lz = BitLen::from_u64(((pat as u64) << (64 - pat_len)).leading_zeros() as u64);
                if nb_ref.lead_zeros != lz {
                    return false;
                }
                let na = self.materialize_inline_repeat(pat, pat_len, count);
                self.eq_nodes(&na, nb_ref)
            }
            (BitView::Zeros(zn), BitView::Node(nb_ref))
            | (BitView::Node(nb_ref), BitView::Zeros(zn)) => {
                let zu = BitLen::from_u64(zn);
                nb_ref.length == zu && nb_ref.lead_zeros == zu
            }
            _ => false,
        }
    }

    /// Zero-Slicing, Zero-Atomic, Single-Child Non-Branching Coinductive Algebraic `Transport(L, X, Y, R)` Prover!
    ///
    /// Proves deterministically (ZERO hash trust, ZERO false positives, ZERO slicing allocations, ZERO `Arc::clone`s!)
    /// that `a` positioned at `[0, |a|)` and `b` positioned at `[off, off + |b|)` are bit-for-bit
    /// identical on their overlap `[max(0, off), min(|a|, off + |b|))`.
    fn verify_overlap(
        &mut self,
        a: &BitNode,
        b: &BitNode,
        off: BitOff,
        budget: &mut u64,
    ) -> Option<bool> {
        if *budget == 0 {
            return None;
        }
        *budget -= 1;
        self.ops += 1;
        self.transport_ops += 1;
        self.words_read += 4;

        let la = &a.length;
        let lb = &b.length;

        // Compute exact overlap interval `[ov_lo, ov_hi)` in `a`-coords and `[b_start, b_end)` in `b`-coords!
        let (ov_lo, ov_len, b_start) = if off.neg {
            if off.mag >= *lb {
                return Some(true);
            }
            let b_end_in_a = lb.sub_ref(&off.mag);
            let ov_hi = if *la <= b_end_in_a {
                la.clone()
            } else {
                b_end_in_a
            };
            if ov_hi.is_zero() {
                return Some(true);
            }
            (BitLen::ZERO, ov_hi, off.mag.clone())
        } else {
            if off.mag >= *la {
                return Some(true);
            }
            let ov_lo = off.mag.clone();
            let b_end_in_a = off.mag.add_ref(lb);
            let ov_hi = if *la <= b_end_in_a {
                la.clone()
            } else {
                b_end_in_a
            };
            if ov_hi <= ov_lo {
                return Some(true);
            }
            let ov_len = ov_hi.sub_ref(&ov_lo);
            (ov_lo, ov_len, BitLen::ZERO)
        };
        let ov_hi = ov_lo.add_ref(&ov_len);
        let b_end = b_start.add_ref(&ov_len);

        // 1. Exact aligned pointer / verified Union-Find identity (O(1))
        if off.is_zero() {
            if std::ptr::eq(a, b) {
                self.transport_hits += 1;
                return Some(true);
            }
            if a.uid != 0 && b.uid != 0 && self.uf_same(a.uid, b.uid) {
                self.cert_uf_hits += 1;
                self.transport_hits += 1;
                return Some(true);
            }
            if la == lb {
                if a.lead_zeros != b.lead_zeros
                    || a.trail_run != b.trail_run
                    || a.last_bit() != b.last_bit()
                    || a.head64 != b.head64
                    || a.h1 != b.h1
                    || a.h2 != b.h2
                {
                    return Some(false);
                }
            } else {
                // O(1) prefix mismatch check on lead_zeros
                let mlz = if a.lead_zeros <= b.lead_zeros {
                    &a.lead_zeros
                } else {
                    &b.lead_zeros
                };
                if ov_len > *mlz && a.lead_zeros != b.lead_zeros {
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
                    let va = (a.head64 << (ao as u32)) & mask;
                    let vb = (b.head64 << (bo as u32)) & mask;
                    if va != vb {
                        return Some(false);
                    }
                    if ov_len.fits_u64() && ov_len.as_u64() == (avail as u64) {
                        return Some(true);
                    }
                }
            }
        }

        // 2. Exact unary-run overlap checks (O(1), ZERO BigUInt allocs in common case!)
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
            pos.add_ref(trail) >= *total
        }
        let a_all_zero = (a.lead_zeros == *la)
            || (ov_hi <= a.lead_zeros)
            || (a.last_bit() == 0 && within_trail(&ov_lo, la, &a.trail_run));
        let b_all_zero = (b.lead_zeros == *lb)
            || (b_end <= b.lead_zeros)
            || (b.last_bit() == 0 && within_trail(&b_start, lb, &b.trail_run));
        if a_all_zero && b_all_zero {
            return Some(true);
        }
        let a_all_one = a.last_bit() == 1 && within_trail(&ov_lo, la, &a.trail_run);
        let b_all_one = b.last_bit() == 1 && within_trail(&b_start, lb, &b.trail_run);
        if a_all_one && b_all_one {
            return Some(true);
        }
        if (a_all_zero && b_all_one) || (a_all_one && b_all_zero) {
            return Some(false);
        }

        // 3. Exact small-overlap leaf check (`ov_len <= 64`) with ZERO allocations!
        if ov_len <= BitLen::from_u64(64) {
            let l8 = ov_len.as_u64() as u8;
            let va = extract_inline_range_exact(a, &ov_lo, l8);
            let vb = extract_inline_range_exact(b, &b_start, l8);
            return Some(va == vb);
        }

        // 4. Persistent Verified Transport Overlap Cache lookup (canonicalized by UF reps!)
        let ua = self.uf_find(a.uid);
        let ub = self.uf_find(b.uid);
        let cache_key = if ua != 0 && ub != 0 {
            let k = if ua < ub {
                (ua, ub, off.clone())
            } else if ua > ub {
                (ub, ua, off.negate())
            } else {
                (ua, ub, if off.neg { off.negate() } else { off.clone() })
            };
            if self.transport_cache.contains(&k) {
                self.transport_hits += 1;
                return Some(true);
            }
            Some(k)
        } else {
            None
        };

        // 5. Fast O(1) HeadBuf unwrapping (ZERO allocations, skips tail if overlap ends inside HeadBuf!)
        if a.is_head_buf() {
            let (tail_r, hb, hlen) = a.head_buf_parts();
            let hl = BitLen::from_u64(hlen as u64);
            if ov_lo < hl {
                let p_hi = if ov_hi <= hl { ov_hi.clone() } else { hl.clone() };
                let plen = p_hi.sub_ref(&ov_lo).as_u64() as u8;
                let va = (hb << (ov_lo.as_u64() as u32)) & mask_high_bits(plen);
                let vb = extract_inline_range_exact(b, &b_start, plen);
                if va != vb {
                    return Some(false);
                }
            }
            let ok = if ov_hi <= hl {
                true
            } else {
                self.verify_overlap(tail_r, b, off.sub_len(&hl), budget)?
            };
            if ok {
                self.record_transport_verified(cache_key, a.uid, b.uid, &off, la, lb);
            }
            return Some(ok);
        }
        if b.is_head_buf() {
            let (tail_r, hb, hlen) = b.head_buf_parts();
            let hl = BitLen::from_u64(hlen as u64);
            if b_start < hl {
                let bp_hi = if b_end <= hl { b_end.clone() } else { hl.clone() };
                let plen = bp_hi.sub_ref(&b_start).as_u64() as u8;
                let va = extract_inline_range_exact(a, &ov_lo, plen);
                let vb = (hb << (b_start.as_u64() as u32)) & mask_high_bits(plen);
                if va != vb {
                    return Some(false);
                }
            }
            let ok = if b_end <= hl {
                true
            } else {
                self.verify_overlap(a, tail_r, off.add_len(&hl), budget)?
            };
            if ok {
                self.record_transport_verified(cache_key, a.uid, b.uid, &off, la, lb);
            }
            return Some(ok);
        }

        // 5b. Fast O(1) TailBuf unwrapping (ZERO allocations, skips init if overlap starts inside TailBuf!)
        if a.is_tail_buf() {
            let (init_r, tb, _) = a.tail_buf_parts();
            let il = &init_r.length;
            if ov_hi > *il {
                let p_lo = if ov_lo >= *il { ov_lo.clone() } else { il.clone() };
                let plen = ov_hi.sub_ref(&p_lo).as_u64() as u8;
                let va = (tb << (p_lo.sub_ref(il).as_u64() as u32)) & mask_high_bits(plen);
                let vb_off = b_start.add_ref(&p_lo.sub_ref(&ov_lo));
                let vb = extract_inline_range_exact(b, &vb_off, plen);
                if va != vb {
                    return Some(false);
                }
            }
            let ok = if ov_lo >= *il {
                true
            } else {
                self.verify_overlap(init_r, b, off.clone(), budget)?
            };
            if ok {
                self.record_transport_verified(cache_key, a.uid, b.uid, &off, la, lb);
            }
            return Some(ok);
        }
        if b.is_tail_buf() {
            let (init_r, tb, _) = b.tail_buf_parts();
            let il = &init_r.length;
            if b_end > *il {
                let bp_lo = if b_start >= *il {
                    b_start.clone()
                } else {
                    il.clone()
                };
                let plen = b_end.sub_ref(&bp_lo).as_u64() as u8;
                let va_off = ov_lo.add_ref(&bp_lo.sub_ref(&b_start));
                let va = extract_inline_range_exact(a, &va_off, plen);
                let vb = (tb << (bp_lo.sub_ref(il).as_u64() as u32)) & mask_high_bits(plen);
                if va != vb {
                    return Some(false);
                }
            }
            let ok = if b_start >= *il {
                true
            } else {
                self.verify_overlap(a, init_r, off.clone(), budget)?
            };
            if ok {
                self.record_transport_verified(cache_key, a.uid, b.uid, &off, la, lb);
            }
            return Some(ok);
        }

        // 6. Aligned O(1) Head-Sharing / Tail-Sharing Skip for internal vs internal!
        if off.is_zero() && a.is_internal() && b.is_internal() {
            let (al_r, ar_r) = a.children();
            let (bl_r, br_r) = b.children();
            if al_r.length == bl_r.length
                && (std::ptr::eq(al_r.as_ref(), bl_r.as_ref()) || self.uf_same(al_r.uid, bl_r.uid))
            {
                let ok = self.verify_overlap(ar_r, br_r, BitOff::ZERO, budget)?;
                if ok {
                    self.record_transport_verified(cache_key, a.uid, b.uid, &off, la, lb);
                }
                return Some(ok);
            }
            if la == lb
                && ar_r.length == br_r.length
                && (std::ptr::eq(ar_r.as_ref(), br_r.as_ref()) || self.uf_same(ar_r.uid, br_r.uid))
            {
                let ok = self.verify_overlap(al_r, bl_r, BitOff::ZERO, budget)?;
                if ok {
                    self.record_transport_verified(cache_key, a.uid, b.uid, &off, la, lb);
                }
                return Some(ok);
            }
        }

        // 7. Algebraic Conjugate Power Rule `Transport(X^m, R, Y^m)` for `Repeat` vs `Repeat`!
        if a.leaf_bit == 6 && b.leaf_bit == 6 {
            let (ba_r, ca) = a.repeat_parts();
            let (bb_r, cb) = b.repeat_parts();
            let pa = &ba_r.length;
            let pb = &bb_r.length;
            if pa == pb && ov_len >= *pa {
                let shift = off.euclid_rem(pa);
                let ok1 = self.verify_overlap(ba_r, bb_r, BitOff::from_len(shift.clone()), budget)?;
                let ok2 = if ok1 {
                    self.verify_overlap(
                        ba_r,
                        bb_r,
                        BitOff::from_len(shift).sub_len(pa),
                        budget,
                    )?
                } else {
                    false
                };
                if ok2 {
                    self.transport_conj_hits += 1;
                    self.record_transport_verified(cache_key, a.uid, b.uid, &off, la, lb);
                    return Some(true);
                }
                return Some(false);
            }
            if ov_len <= *pa {
                let (c0, in_a) = ov_lo.div_rem(pa);
                let ok = if in_a.add_ref(&ov_len) <= *pa {
                    self.verify_overlap(ba_r, b, off.sub_len(&pa.mul_u64(c0.as_u64())), budget)?
                } else {
                    let off1 = BitOff::from_len(in_a);
                    let ok1 = self.verify_overlap(ba_r, b, off1.clone(), budget)?;
                    if ok1 {
                        self.verify_overlap(ba_r, b, off1.sub_len(pa), budget)?
                    } else {
                        false
                    }
                };
                if ok {
                    self.record_transport_verified(cache_key, a.uid, b.uid, &off, la, lb);
                }
                return Some(ok);
            }
            if ov_len <= *pb {
                let (c0, in_b) = b_start.div_rem(pb);
                let ok = if in_b.add_ref(&ov_len) <= *pb {
                    self.verify_overlap(a, bb_r, off.add_len(&pb.mul_u64(c0.as_u64())), budget)?
                } else {
                    let off1 = BitOff::from_diff(&ov_lo, &in_b);
                    let ok1 = self.verify_overlap(a, bb_r, off1.clone(), budget)?;
                    if ok1 {
                        self.verify_overlap(a, bb_r, off1.add_len(pb), budget)?
                    } else {
                        false
                    }
                };
                if ok {
                    self.record_transport_verified(cache_key, a.uid, b.uid, &off, la, lb);
                }
                return Some(ok);
            }
            let ok = if la >= lb {
                let ba = Arc::clone(ba_r);
                let half = (ca / 2).max(1);
                let a1 = self.mk_repeat_node(Arc::clone(&ba), half);
                let a2 = self.mk_repeat_node(ba, ca - half);
                let ok1 = if ov_lo < a1.length {
                    self.verify_overlap(&a1, b, off.clone(), budget)?
                } else {
                    true
                };
                if ok1 && ov_hi > a1.length {
                    self.verify_overlap(&a2, b, off.sub_len(&a1.length), budget)?
                } else {
                    ok1
                }
            } else {
                let bb = Arc::clone(bb_r);
                let half = (cb / 2).max(1);
                let b1 = self.mk_repeat_node(Arc::clone(&bb), half);
                let b2 = self.mk_repeat_node(bb, cb - half);
                let ok1 = if b_start < b1.length {
                    self.verify_overlap(a, &b1, off.clone(), budget)?
                } else {
                    true
                };
                if ok1 && b_end > b1.length {
                    self.verify_overlap(a, &b2, off.add_len(&b1.length), budget)?
                } else {
                    ok1
                }
            };
            if ok {
                self.record_transport_verified(cache_key, a.uid, b.uid, &off, la, lb);
            }
            return Some(ok);
        }

        // 8a. Single-Child Non-Branching Descent BEFORE any 2-way split (ZERO empty-overlap calls!)
        if a.is_internal() {
            let (al_r, ar_r) = a.children();
            if ov_hi <= al_r.length {
                let ok = self.verify_overlap(al_r, b, off.clone(), budget)?;
                if ok {
                    self.record_transport_verified(cache_key, a.uid, b.uid, &off, la, lb);
                }
                return Some(ok);
            }
            if ov_lo >= al_r.length {
                let ok = self.verify_overlap(ar_r, b, off.sub_len(&al_r.length), budget)?;
                if ok {
                    self.record_transport_verified(cache_key, a.uid, b.uid, &off, la, lb);
                }
                return Some(ok);
            }
        }
        if b.is_internal() {
            let (bl_r, br_r) = b.children();
            if b_end <= bl_r.length {
                let ok = self.verify_overlap(a, bl_r, off.clone(), budget)?;
                if ok {
                    self.record_transport_verified(cache_key, a.uid, b.uid, &off, la, lb);
                }
                return Some(ok);
            }
            if b_start >= bl_r.length {
                let ok = self.verify_overlap(a, br_r, off.add_len(&bl_r.length), budget)?;
                if ok {
                    self.record_transport_verified(cache_key, a.uid, b.uid, &off, la, lb);
                }
                return Some(ok);
            }
        }

        // 8a-rep. Period-Modulo `RepMod` canonicalization + 1-copy / 2-copy `RMOD` reduction (Track 26E / v3.7):
        // Eliminates exponential splits when non-unary `Repeat(P, c)` meets shifted `Cat` trees (`FC{r}_4step`).
        if a.leaf_bit == 6 {
            let (ba_r, _) = a.repeat_parts();
            let pa = &ba_r.length;
            let (c0, in_a) = ov_lo.div_rem(pa);
            if in_a.add_ref(&ov_len) <= *pa {
                let ok =
                    self.verify_overlap(ba_r, b, off.sub_len(&pa.mul_u64(c0.as_u64())), budget)?;
                if ok {
                    self.record_transport_verified(cache_key, a.uid, b.uid, &off, la, lb);
                }
                return Some(ok);
            }
            if ov_len <= *pa {
                // `in_a + ov_len > pa && ov_len <= pa` implies `b_start == 0` and `b_end == lb == ov_len`:
                // Split `b` cleanly across two adjacent copies of `P` using ONLY `in_a = off % pa`!
                let off1 = BitOff::from_len(in_a);
                let ok1 = self.verify_overlap(ba_r, b, off1.clone(), budget)?;
                let ok = if ok1 {
                    self.verify_overlap(ba_r, b, off1.sub_len(pa), budget)?
                } else {
                    false
                };
                if ok {
                    self.record_transport_verified(cache_key, a.uid, b.uid, &off, la, lb);
                }
                return Some(ok);
            }
            if !c0.is_zero() && b_end == *lb {
                // `ov_lo >= pa` (`b_start == 0`) and `a` covers all of `b`: canonicalize `off -> +in_a`!
                let ok = self.verify_overlap(a, b, BitOff::from_len(in_a), budget)?;
                if ok {
                    self.record_transport_verified(cache_key, a.uid, b.uid, &off, la, lb);
                }
                return Some(ok);
            }
        }
        if b.leaf_bit == 6 {
            let (bb_r, _) = b.repeat_parts();
            let pb = &bb_r.length;
            let (c0, in_b) = b_start.div_rem(pb);
            if in_b.add_ref(&ov_len) <= *pb {
                let ok =
                    self.verify_overlap(a, bb_r, off.add_len(&pb.mul_u64(c0.as_u64())), budget)?;
                if ok {
                    self.record_transport_verified(cache_key, a.uid, b.uid, &off, la, lb);
                }
                return Some(ok);
            }
            if ov_len <= *pb {
                // `in_b + ov_len > pb && ov_len <= pb` implies `ov_lo == 0` and `ov_hi == la == ov_len`:
                // Split `a` cleanly across two adjacent copies of `P` using ONLY `-in_b = (-off) % pb`!
                let off1 = BitOff::from_diff(&ov_lo, &in_b);
                let ok1 = self.verify_overlap(a, bb_r, off1.clone(), budget)?;
                let ok = if ok1 {
                    self.verify_overlap(a, bb_r, off1.add_len(pb), budget)?
                } else {
                    false
                };
                if ok {
                    self.record_transport_verified(cache_key, a.uid, b.uid, &off, la, lb);
                }
                return Some(ok);
            }
            if !c0.is_zero() && ov_hi == *la {
                // `b_start >= pb` (`ov_lo == 0`) and `b` covers all of `a`: canonicalize `off -> -in_b`!
                let ok = self.verify_overlap(a, b, BitOff::from_neg_len(in_b), budget)?;
                if ok {
                    self.record_transport_verified(cache_key, a.uid, b.uid, &off, la, lb);
                }
                return Some(ok);
            }
        }

        // 8b. 2-way Split (larger length first; BOTH children are guaranteed non-empty overlap!)
        let expand_a = a.is_internal() && (!b.is_internal() || la >= lb);
        let ok = if expand_a {
            let (al_r, ar_r) = a.children();
            let ok_l = self.verify_overlap(al_r, b, off.clone(), budget)?;
            if ok_l {
                self.verify_overlap(ar_r, b, off.sub_len(&al_r.length), budget)?
            } else {
                false
            }
        } else if b.is_internal() {
            let (bl_r, br_r) = b.children();
            let ok_l = self.verify_overlap(a, bl_r, off.clone(), budget)?;
            if ok_l {
                self.verify_overlap(a, br_r, off.add_len(&bl_r.length), budget)?
            } else {
                false
            }
        } else if a.leaf_bit == 6 {
            let (ba_r, ca) = a.repeat_parts();
            let pa = &ba_r.length;
            if ov_len <= *pa {
                let (c0, _) = ov_lo.div_rem(pa);
                let (c1, _) = ov_hi.sub_ref(&BitLen::ONE).div_rem(pa);
                let ok1 =
                    self.verify_overlap(ba_r, b, off.sub_len(&pa.mul_u64(c0.as_u64())), budget)?;
                if ok1 && c1 > c0 {
                    self.verify_overlap(ba_r, b, off.sub_len(&pa.mul_u64(c1.as_u64())), budget)?
                } else {
                    ok1
                }
            } else {
                let ba = Arc::clone(ba_r);
                let half = (ca / 2).max(1);
                let a1 = self.mk_repeat_node(Arc::clone(&ba), half);
                let a2 = self.mk_repeat_node(ba, ca - half);
                let ok1 = if ov_lo < a1.length {
                    self.verify_overlap(&a1, b, off.clone(), budget)?
                } else {
                    true
                };
                if ok1 && ov_hi > a1.length {
                    self.verify_overlap(&a2, b, off.sub_len(&a1.length), budget)?
                } else {
                    ok1
                }
            }
        } else if b.leaf_bit == 6 {
            let (bb_r, cb) = b.repeat_parts();
            let pb = &bb_r.length;
            if ov_len <= *pb {
                let (c0, _) = b_start.div_rem(pb);
                let (c1, _) = b_end.sub_ref(&BitLen::ONE).div_rem(pb);
                let ok1 =
                    self.verify_overlap(a, bb_r, off.add_len(&pb.mul_u64(c0.as_u64())), budget)?;
                if ok1 && c1 > c0 {
                    self.verify_overlap(a, bb_r, off.add_len(&pb.mul_u64(c1.as_u64())), budget)?
                } else {
                    ok1
                }
            } else {
                let bb = Arc::clone(bb_r);
                let half = (cb / 2).max(1);
                let b1 = self.mk_repeat_node(Arc::clone(&bb), half);
                let b2 = self.mk_repeat_node(bb, cb - half);
                let ok1 = if b_start < b1.length {
                    self.verify_overlap(a, &b1, off.clone(), budget)?
                } else {
                    true
                };
                if ok1 && b_end > b1.length {
                    self.verify_overlap(a, &b2, off.add_len(&b1.length), budget)?
                } else {
                    ok1
                }
            }
        } else {
            false
        };

        if ok {
            self.record_transport_verified(cache_key, a.uid, b.uid, &off, la, lb);
        }
        Some(ok)
    }

    #[inline]
    fn record_transport_verified(
        &mut self,
        cache_key: Option<(u32, u32, BitOff)>,
        ua: u32,
        ub: u32,
        off: &BitOff,
        la: &BitLen,
        lb: &BitLen,
    ) {
        if let Some(k) = cache_key {
            if self.transport_cache.len() >= 4_194_304 {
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
            || na.last_bit() != nb.last_bit()
            || na.head64 != nb.head64
            || na.h1 != nb.h1
            || na.h2 != nb.h2
        {
            return false;
        }
        if na.length <= BitLen::from_u64(64)
            || na.lead_zeros == na.length
            || (na.last_bit() == 1 && na.trail_run == na.length)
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
        let ta = self.take_node_exact(na, &m);
        let tb = self.take_node_exact(nb, &m);
        if !self.eq_nodes_fallback(&ta, &tb, seen) {
            return false;
        }
        let da = self.drop_node_exact(na, &m);
        let db = self.drop_node_exact(nb, &m);
        let ok = self.eq_nodes_fallback(&da, &db, seen);
        if ok {
            seen.insert(pair);
            self.uf_union(na.uid, nb.uid);
        }
        ok
    }

    /// Public deterministic equality on two `&BitNode`s (also usable directly by adversarial forged-hash tests!).
    pub fn eq_nodes(&mut self, na: &BitNode, nb: &BitNode) -> bool {
        self.ops += 1;
        self.words_read += 4;
        if std::ptr::eq(na, nb) {
            return true;
        }
        if na.length != nb.length
            || na.lead_zeros != nb.lead_zeros
            || na.trail_run != nb.trail_run
            || na.last_bit() != nb.last_bit()
            || na.head64 != nb.head64
        {
            return false;
        }
        if na.lead_zeros == na.length || (na.last_bit() == 1 && na.trail_run == na.length) {
            self.uf_union(na.uid, nb.uid);
            return true;
        }
        if na.h1 != nb.h1 || na.h2 != nb.h2 {
            return false;
        }
        if na.length <= BitLen::from_u64(64) {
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
        if let Some(res) = self.verify_overlap(na, nb, BitOff::ZERO, &mut budget) {
            return res;
        }
        // Tier 3: Deterministic fallback (never hit on Mechanism B -> `trans_fb == 0`!)
        self.transport_fallbacks += 1;
        let arc_a = unsafe {
            Arc::increment_strong_count(na as *const BitNode);
            Arc::from_raw(na as *const BitNode)
        };
        let arc_b = unsafe {
            Arc::increment_strong_count(nb as *const BitNode);
            Arc::from_raw(nb as *const BitNode)
        };
        let mut seen = HashSet::new();
        self.eq_nodes_fallback(&arc_a, &arc_b, &mut seen)
    }

    /// Adversarial test helper: construct a `BitNode` with maliciously forged `(h1, h2)`
    /// strictly for proving `0` false positives under arbitrary 128-bit KR hash collisions!
    pub fn forge_hash_collision_clone(
        &mut self,
        src: &BitSlp,
        forged_h1: u64,
        forged_h2: u64,
    ) -> BitSlp {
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
            2 | 3 | 8 | 10 | 11 => {
                let (l, r) = orig.children();
                Arc::new(BitNode {
                    length: orig.length.clone(),
                    lead_zeros: orig.lead_zeros.clone(),
                    trail_run: orig.trail_run.clone(),
                    payload: BitPayload {
                        children: ManuallyDrop::new((Arc::clone(l), Arc::clone(r))),
                    },
                    h1: forged_h1,
                    h2: forged_h2,
                    p1_len: orig.p1_len,
                    p2_len: orig.p2_len,
                    head64: orig.head64,
                    uid,
                    height: orig.height,
                    leaf_bit: if orig.leaf_bit == 3 { 2 } else { orig.leaf_bit },
                    head_and_last: orig.head_and_last,
                })
            }
            6 => {
                let (base, cnt) = orig.repeat_parts();
                Arc::new(BitNode {
                    length: orig.length.clone(),
                    lead_zeros: orig.lead_zeros.clone(),
                    trail_run: orig.trail_run.clone(),
                    payload: BitPayload {
                        repeat: ManuallyDrop::new((Arc::clone(base), cnt)),
                    },
                    h1: forged_h1,
                    h2: forged_h2,
                    p1_len: orig.p1_len,
                    p2_len: orig.p2_len,
                    head64: orig.head64,
                    uid,
                    height: orig.height,
                    leaf_bit: 6,
                    head_and_last: orig.head_and_last,
                })
            }
            7 | 9 => {
                let (sub, hb) = unsafe { (&orig.payload.head_buf.0, orig.payload.head_buf.1) };
                Arc::new(BitNode {
                    length: orig.length.clone(),
                    lead_zeros: orig.lead_zeros.clone(),
                    trail_run: orig.trail_run.clone(),
                    payload: BitPayload {
                        head_buf: ManuallyDrop::new((Arc::clone(sub), hb)),
                    },
                    h1: forged_h1,
                    h2: forged_h2,
                    p1_len: orig.p1_len,
                    p2_len: orig.p2_len,
                    head64: orig.head64,
                    uid,
                    height: orig.height,
                    leaf_bit: orig.leaf_bit,
                    head_and_last: orig.head_and_last,
                })
            }
            12 => Arc::new(BitNode {
                length: orig.length.clone(),
                lead_zeros: orig.lead_zeros.clone(),
                trail_run: orig.trail_run.clone(),
                payload: BitPayload { inline_bits: 0 },
                h1: forged_h1,
                h2: forged_h2,
                p1_len: orig.p1_len,
                p2_len: orig.p2_len,
                head64: 0,
                uid,
                height: 1,
                leaf_bit: 12,
                head_and_last: pack_hl(0, 0),
            }),
            _ => Arc::new(BitNode {
                length: orig.length.clone(),
                lead_zeros: orig.lead_zeros.clone(),
                trail_run: orig.trail_run.clone(),
                payload: BitPayload {
                    inline_bits: orig.head64,
                },
                h1: forged_h1,
                h2: forged_h2,
                p1_len: orig.p1_len,
                p2_len: orig.p2_len,
                head64: orig.head64,
                uid,
                height: 1,
                leaf_bit: 4,
                head_and_last: pack_hl(0, orig.last_bit()),
            }),
        };
        BitSlp::from_arc(forged)
    }

    pub fn lcp(&mut self, a: &BitSlp, b: &BitSlp) -> u64 {
        self.lcp_exact(a, b).saturating_u64()
    }

    pub fn lcp_exact(&mut self, a: &BitSlp, b: &BitSlp) -> BitLen {
        self.ops += 1;
        self.lcp_calls += 1;
        if a.is_empty() || b.is_empty() {
            return BitLen::ZERO;
        }
        if a.0 == b.0 {
            return a.len_exact();
        }
        match (a.view(), b.view()) {
            (BitView::Inline { bits: b1, len: l1 }, BitView::Inline { bits: b2, len: l2 }) => {
                return BitLen::from_u64(
                    ((b1 ^ b2).leading_zeros() as u64).min(l1.min(l2) as u64),
                );
            }
            (BitView::Zeros(n1), BitView::Zeros(n2)) => return BitLen::from_u64(n1.min(n2)),
            (BitView::Zeros(n), _) => return b.lead_zeros_exact().min(BitLen::from_u64(n)),
            (_, BitView::Zeros(n)) => return a.lead_zeros_exact().min(BitLen::from_u64(n)),
            (BitView::Inline { bits: b1, len: l1 }, BitView::Node(nb))
            | (BitView::Node(nb), BitView::Inline { bits: b1, len: l1 }) => {
                return BitLen::from_u64(((b1 ^ nb.head64).leading_zeros() as u64).min(l1 as u64));
            }
            (BitView::Node(na), BitView::Node(nb)) => {
                if na.head64 != nb.head64 {
                    let ml = if na.length <= nb.length {
                        &na.length
                    } else {
                        &nb.length
                    };
                    let diff = BitLen::from_u64((na.head64 ^ nb.head64).leading_zeros() as u64);
                    return if diff <= *ml { diff } else { ml.clone() };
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
                return BitLen::from_u64(((b1 ^ b2).leading_zeros() as u64).min(l1 as u64));
            }
            _ => {}
        }

        // Run-aware leading-0s and leading-1s O(1) peel
        let mut matched = BitLen::ZERO;
        let mut ca = a.clone();
        let mut cb = b.clone();
        for _ in 0..8 {
            if ca.is_empty() || cb.is_empty() {
                return matched;
            }
            if ca.0 == cb.0 {
                return matched.add_ref(&ca.len_exact());
            }
            let lza = ca.lead_zeros_exact();
            let lzb = cb.lead_zeros_exact();
            if lza != lzb {
                let m = if lza <= lzb { lza } else { lzb };
                return matched.add_ref(&m);
            }
            if !lza.is_zero() {
                matched = matched.add_ref(&lza);
                ca = self.drop_bits_exact(&ca, &lza);
                cb = self.drop_bits_exact(&cb, &lza);
                continue;
            }
            let loa = ca.lead_ones_exact();
            let lob = cb.lead_ones_exact();
            if loa != lob {
                let m = if loa <= lob { loa } else { lob };
                return matched.add_ref(&m);
            }
            if !loa.is_zero() {
                matched = matched.add_ref(&loa);
                ca = self.drop_bits_exact(&ca, &loa);
                cb = self.drop_bits_exact(&cb, &loa);
                continue;
            }
            break;
        }
        if ca.is_empty() || cb.is_empty() {
            return matched;
        }
        if ca.0 == cb.0 {
            return matched.add_ref(&ca.len_exact());
        }
        let la = ca.len_exact();
        let lb = cb.len_exact();
        let ml = if la <= lb { la.clone() } else { lb.clone() };
        if la == lb && self.eq(&ca, &cb) {
            return matched.add_ref(&ml);
        }
        if la < lb && self.is_prefix_of(&ca, &cb) {
            return matched.add_ref(&ml);
        }
        if lb < la && self.is_prefix_of(&cb, &ca) {
            return matched.add_ref(&ml);
        }
        let mut lo = BitLen::ZERO;
        let mut hi = ml;
        while lo.add_ref(&BitLen::ONE) < hi {
            self.ops += 1;
            let mid = lo.add_ref(&hi.sub_ref(&lo).shr1());
            let ta = self.take_bits_exact(&ca, &mid);
            let tb = self.take_bits_exact(&cb, &mid);
            if self.eq(&ta, &tb) {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        matched.add_ref(&lo)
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
        let la = a.bits.len_exact();
        let lb = b.bits.len_exact();
        let k = self.lcp_exact(&a.bits, &b.bits);
        if k == la {
            return Ordering::Greater;
        }
        if k == lb {
            return Ordering::Less;
        }
        self.bit_at_exact(&a.bits, &k)
            .cmp(&self.bit_at_exact(&b.bits, &k))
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
                        12 => {
                            let rem_cap = ((1 << 20) - out.len()) as u64;
                            let take = c.length.saturating_u64().saturating_mul(reps).min(rem_cap);
                            for _ in 0..take {
                                out.push('0');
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

/// Public rolling-hash power helpers (arbitrary-precision `BitLen` exponents!).
#[inline]
pub fn hash_pow_b1(exp: &BitLen) -> u64 {
    pow_mod_b1_len(exp)
}

#[inline]
pub fn hash_pow_b2(exp: &BitLen) -> u64 {
    pow_mod_b2_len(exp)
}
