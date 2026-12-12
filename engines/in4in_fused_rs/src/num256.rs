//! Exact 256-bit unsigned/signed integer payloads (`U256`, `I256`), fast `FxHash`,
//! Karp-Rabin modular arithmetic, and deterministic PRNG (zero external crates).

use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::fmt;
use std::hash::{BuildHasherDefault, Hasher};
use std::ops::{Add, Sub};

pub const P1: u64 = (1u64 << 61) - 1;
pub const P2: u64 = 1_000_000_000_000_000_003;
pub const B1: u64 = 1_315_423_911;
pub const B2: u64 = 2_654_435_761;

/// Fast non-cryptographic FxHash for zero-dependency hash tables.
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

/// Deterministic fast SplitMix64 PRNG for seeded randomized schedules & differential tests.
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

/// Exact 256-bit unsigned integer (`0 .. 2^256 - 1 ≈ 1.15e77`), stack-only `Copy`.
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
    pub const fn is_one(self) -> bool {
        self.lo == 1 && self.hi == 0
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

    #[inline(always)]
    pub const fn shr1(self) -> Self {
        Self {
            lo: (self.lo >> 1) | ((self.hi & 1) << 127),
            hi: self.hi >> 1,
        }
    }

    #[inline(always)]
    pub const fn shl1(self) -> Self {
        Self {
            lo: self.lo << 1,
            hi: (self.hi << 1) | (self.lo >> 127),
        }
    }

    #[inline]
    pub const fn shr(self, shift: u32) -> Self {
        if shift == 0 {
            self
        } else if shift < 128 {
            Self {
                lo: (self.lo >> shift) | (self.hi << (128 - shift)),
                hi: self.hi >> shift,
            }
        } else if shift < 256 {
            Self {
                lo: self.hi >> (shift - 128),
                hi: 0,
            }
        } else {
            Self::ZERO
        }
    }

    #[inline]
    pub const fn shl(self, shift: u32) -> Self {
        if shift == 0 {
            self
        } else if shift < 128 {
            Self {
                lo: self.lo << shift,
                hi: (self.hi << shift) | (self.lo >> (128 - shift)),
            }
        } else if shift < 256 {
            Self {
                lo: 0,
                hi: self.lo << (shift - 128),
            }
        } else {
            Self::ZERO
        }
    }

    #[inline(always)]
    pub const fn trailing_zeros(self) -> u32 {
        if self.lo != 0 {
            self.lo.trailing_zeros()
        } else if self.hi != 0 {
            128 + self.hi.trailing_zeros()
        } else {
            256
        }
    }

    #[inline(always)]
    pub const fn bit(self, idx: u32) -> bool {
        if idx < 128 {
            ((self.lo >> idx) & 1) != 0
        } else {
            ((self.hi >> (idx - 128)) & 1) != 0
        }
    }

    #[inline(always)]
    pub const fn set_bit(&mut self, idx: u32) {
        if idx < 128 {
            self.lo |= 1u128 << idx;
        } else {
            self.hi |= 1u128 << (idx - 128);
        }
    }

    #[inline(always)]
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

    /// Exact multiplication of two `U256` values (saturating only above `2^256 - 1`).
    #[inline]
    pub fn mul(self, rhs: Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::ZERO;
        }
        if rhs.fits_u64() {
            return self.mul_u64(rhs.lo as u64);
        }
        if self.fits_u64() {
            return rhs.mul_u64(self.lo as u64);
        }
        let a = [
            (self.lo as u64) as u128,
            (self.lo >> 64) as u128,
            (self.hi as u64) as u128,
            (self.hi >> 64) as u128,
        ];
        let b = [
            (rhs.lo as u64) as u128,
            (rhs.lo >> 64) as u128,
            (rhs.hi as u64) as u128,
            (rhs.hi >> 64) as u128,
        ];
        let mut limbs = [0u128; 4];
        for i in 0..4 {
            if a[i] == 0 {
                continue;
            }
            let mut carry = 0u128;
            for j in 0..4 {
                if i + j >= 4 {
                    if b[j] != 0 || carry != 0 {
                        return Self::MAX;
                    }
                    continue;
                }
                let prod = a[i] * b[j] + limbs[i + j] + carry;
                limbs[i + j] = prod & 0xFFFF_FFFF_FFFF_FFFF;
                carry = prod >> 64;
            }
            if carry != 0 {
                return Self::MAX;
            }
        }
        Self {
            lo: limbs[0] | (limbs[1] << 64),
            hi: limbs[2] | (limbs[3] << 64),
        }
    }

    /// Exact division and remainder `(self / d, self % d)`.
    #[inline]
    pub fn div_rem(self, d: Self) -> (Self, Self) {
        debug_assert!(!d.is_zero());
        if self.hi == 0 && d.hi == 0 {
            return (
                Self::from_u128(self.lo / d.lo),
                Self::from_u128(self.lo % d.lo),
            );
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

    /// Binary Stein's GCD on `U256`.
    #[inline]
    pub fn gcd(mut a: Self, mut b: Self) -> Self {
        if a.is_zero() {
            return b;
        }
        if b.is_zero() {
            return a;
        }
        if a.hi == 0 && b.hi == 0 {
            let mut x = a.lo;
            let mut y = b.lo;
            while y != 0 {
                let r = x % y;
                x = y;
                y = r;
            }
            return Self::from_u128(x);
        }
        let shift = a.trailing_zeros().min(b.trailing_zeros());
        a = a.shr(a.trailing_zeros());
        loop {
            b = b.shr(b.trailing_zeros());
            if a > b {
                std::mem::swap(&mut a, &mut b);
            }
            b = b - a;
            if b.is_zero() {
                return a.shl(shift);
            }
        }
    }

    pub fn to_decimal_string(self) -> String {
        if self.hi == 0 {
            return self.lo.to_string();
        }
        let mut cur = self;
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
    pub fn from_diff(a: U256, b: U256) -> Self {
        if a >= b {
            Self {
                neg: false,
                mag: a - b,
            }
        } else {
            Self {
                neg: true,
                mag: b - a,
            }
        }
    }

    #[inline(always)]
    pub const fn negated(self) -> Self {
        if self.mag.is_zero() {
            Self::ZERO
        } else {
            Self {
                neg: !self.neg,
                mag: self.mag,
            }
        }
    }

    /// Compute maximal overlap `[ov_lo, ov_hi)` of `a` (len `la`) and `b` (len `lb`) shifted by `off = oa - ob`.
    #[inline]
    pub fn overlap_bounds(off: Self, la: U256, lb: U256) -> (U256, U256) {
        let ov_lo = if off.neg { U256::ZERO } else { off.mag };
        let end_b = if off.neg {
            lb.saturating_sub(off.mag)
        } else {
            off.mag.saturating_add(lb)
        };
        let ov_hi = if la <= end_b { la } else { end_b };
        (ov_lo, ov_hi)
    }
}

// =============================================================================
// Fast Karp-Rabin Modular Arithmetic (P1 = 2^61 - 1 Mersenne, P2 = 10^18 + 3)
// =============================================================================

#[inline(always)]
pub fn mul_mod_p1(a: u64, b: u64) -> u64 {
    let t = (a as u128) * (b as u128);
    let r = (t & (P1 as u128)) + (t >> 61);
    let r = (r & (P1 as u128)) + (r >> 61);
    let r = r as u64;
    if r >= P1 { r - P1 } else { r }
}

#[inline(always)]
pub fn add_mod_p1(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= P1 { s - P1 } else { s }
}

#[inline(always)]
pub fn mul_mod_p2(a: u64, b: u64) -> u64 {
    (((a as u128) * (b as u128)) % (P2 as u128)) as u64
}

#[inline(always)]
pub fn add_mod_p2(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= P2 { s - P2 } else { s }
}

#[inline]
pub fn pow_mod_p1_u256(mut base: u64, mut exp: U256) -> u64 {
    let mut res = 1u64;
    while !exp.is_zero() {
        if (exp.lo & 1) != 0 {
            res = mul_mod_p1(res, base);
        }
        exp = exp.shr1();
        if !exp.is_zero() {
            base = mul_mod_p1(base, base);
        }
    }
    res
}

#[inline]
pub fn pow_mod_p2_u256(mut base: u64, mut exp: U256) -> u64 {
    let mut res = 1u64;
    while !exp.is_zero() {
        if (exp.lo & 1) != 0 {
            res = mul_mod_p2(res, base);
        }
        exp = exp.shr1();
        if !exp.is_zero() {
            base = mul_mod_p2(base, base);
        }
    }
    res
}

/// Computes `1 + r + r^2 + ... + r^{c-1} (mod P1)` in `O(log c)` steps.
#[inline]
pub fn geom_sum_mod_p1_u256(r: u64, mut c: U256) -> u64 {
    if c.is_zero() {
        return 0;
    }
    if r == 1 {
        let (_, rem) = c.div_rem_u64(P1);
        return rem;
    }
    let mut res = 0u64;
    let mut cur_sum = 1u64;
    let mut cur_pow = r;
    while !c.is_zero() {
        if (c.lo & 1) != 0 {
            res = add_mod_p1(mul_mod_p1(res, cur_pow), cur_sum);
        }
        c = c.shr1();
        if !c.is_zero() {
            cur_sum = mul_mod_p1(cur_sum, add_mod_p1(1, cur_pow));
            cur_pow = mul_mod_p1(cur_pow, cur_pow);
        }
    }
    res
}

/// Computes `1 + r + r^2 + ... + r^{c-1} (mod P2)` in `O(log c)` steps.
#[inline]
pub fn geom_sum_mod_p2_u256(r: u64, mut c: U256) -> u64 {
    if c.is_zero() {
        return 0;
    }
    if r == 1 {
        let (_, rem) = c.div_rem_u64(P2);
        return rem;
    }
    let mut res = 0u64;
    let mut cur_sum = 1u64;
    let mut cur_pow = r;
    while !c.is_zero() {
        if (c.lo & 1) != 0 {
            res = add_mod_p2(mul_mod_p2(res, cur_pow), cur_sum);
        }
        c = c.shr1();
        if !c.is_zero() {
            cur_sum = mul_mod_p2(cur_sum, add_mod_p2(1, cur_pow));
            cur_pow = mul_mod_p2(cur_pow, cur_pow);
        }
    }
    res
}

/// Precomputed powers `B1^k mod P1` and `B2^k mod P2` for `k = 0..=64`.
pub const fn make_pow_table_p1() -> [u64; 65] {
    let mut t = [1u64; 65];
    let mut i = 1;
    while i <= 64 {
        let prod = (t[i - 1] as u128) * (B1 as u128);
        let r = (prod & (P1 as u128)) + (prod >> 61);
        let r = (r & (P1 as u128)) + (r >> 61);
        let r = r as u64;
        t[i] = if r >= P1 { r - P1 } else { r };
        i += 1;
    }
    t
}

pub const fn make_pow_table_p2() -> [u64; 65] {
    let mut t = [1u64; 65];
    let mut i = 1;
    while i <= 64 {
        t[i] = (((t[i - 1] as u128) * (B2 as u128)) % (P2 as u128)) as u64;
        i += 1;
    }
    t
}

pub static POW_B1_SMALL: [u64; 65] = make_pow_table_p1();
pub static POW_B2_SMALL: [u64; 65] = make_pow_table_p2();
