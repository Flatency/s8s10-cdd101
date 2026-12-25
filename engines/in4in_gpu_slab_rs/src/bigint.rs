//! Zero-Heap Stack-Allocated Arbitrary-Precision `FlatLen` / `FlatOff` (up to 1024-bit = > 10^308),
//! Fixed 64-Byte `BigLimbSlot` Slab Chain (for > 128-bit persisted lengths in `L1BitSlot`),
//! 1024-Bit Precomputed Zero-Alloc Karp-Rabin Tables, Fast `FxHash`, and `Rng64`.
//!
//! 100% Safe (`#![forbid(unsafe_code)]`), ZERO `Arc`, ZERO `Box`, ZERO `Vec` per integer!

use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::fmt;
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::sync::atomic::{AtomicU32, AtomicU64, AtomicUsize, Ordering as AtomicOrd};

pub const P1: u64 = (1u64 << 61) - 1;
pub const P2: u64 = 1_000_000_000_000_000_003;
pub const B1: u64 = 1_315_423_911;
pub const B2: u64 = 2_654_435_761;

/// Maximum stack limbs in `FlatLen` (16 * 64 = 1024 bits, > 1.79e308 — zero heap allocations!).
pub const FLAT_MAX_LIMBS: usize = 16;

// =============================================================================
// Fast Non-Cryptographic FxHash & SplitMix64 PRNG
// =============================================================================

#[derive(Default)]
pub struct FxHasher {
    hash: u64,
}

pub const FX_K: u64 = 0x517c_c1b7_2722_0a95;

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

#[inline(always)]
pub const fn fx_hash_u64(x: u64) -> u64 {
    x.wrapping_mul(FX_K) ^ (x >> 32)
}

#[inline(always)]
pub const fn mix64(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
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
        mix64(self.state)
    }

    #[inline]
    pub fn gen_range(&mut self, n: usize) -> usize {
        debug_assert!(n > 0);
        (self.next_u64() % (n as u64)) as usize
    }
}

// =============================================================================
// Fixed 64-Byte `BigLimbSlot` Flat Slab (GPU/ASIC Cache-Line Aligned!)
// =============================================================================

/// Fixed 64-byte (`#[repr(C)]`) slab slot storing 6 little-endian 64-bit limbs (384 bits per slot),
/// chained via `next_idx: u32` for arbitrary-precision bit lengths (`>= 2^128`, e.g., `10^{182}`+ bits)
/// with ZERO heap allocation per integer and atomic `RC` reclamation (`CTL_ERA`).
#[repr(C)]
pub struct BigLimbSlot {
    /// Atomic reference count (`0` = free/reclaiming, `>= 1` = live & immutable).
    pub rc: AtomicU32,
    /// When live: next `BigLimbSlot` index (`0` = end of chain).
    /// When free (`rc == 0`): next index in lock-free free-list!
    pub next_idx: AtomicU32,
    /// Low 16b = total_limbs in full integer, high 16b = limbs in this chunk (`1..=6`).
    pub meta: AtomicU32,
    /// Total bit length of the integer (`<= 1024` for `FlatLen`, unbounded in chain).
    pub bit_len: AtomicU32,
    /// 6 little-endian 64-bit limbs = 384 bits per 64B cache line!
    pub limbs: [AtomicU64; 6],
}

impl BigLimbSlot {
    fn new_empty() -> Self {
        Self {
            rc: AtomicU32::new(0),
            next_idx: AtomicU32::new(0),
            meta: AtomicU32::new(0),
            bit_len: AtomicU32::new(0),
            limbs: [
                AtomicU64::new(0),
                AtomicU64::new(0),
                AtomicU64::new(0),
                AtomicU64::new(0),
                AtomicU64::new(0),
                AtomicU64::new(0),
            ],
        }
    }
}

/// Lock-free preallocated flat slab of 64-byte `BigLimbSlot`s (index `0` reserved as NULL).
pub struct BigLimbSlab {
    slots: Vec<BigLimbSlot>,
    /// Tagged Treiber free-list head: `(tag: u32 << 32) | head_idx: u32`.
    free_head: AtomicU64,
    /// Bump pointer (`1..cap`).
    bump: AtomicU32,
    pub allocated: AtomicU64,
    pub reclaimed: AtomicU64,
    pub live: AtomicUsize,
    pub peak: AtomicUsize,
}

impl BigLimbSlab {
    pub fn new(capacity: usize) -> Self {
        let cap = capacity.max(64);
        let mut slots = Vec::with_capacity(cap);
        for _ in 0..cap {
            slots.push(BigLimbSlot::new_empty());
        }
        Self {
            slots,
            free_head: AtomicU64::new(0),
            bump: AtomicU32::new(1),
            allocated: AtomicU64::new(0),
            reclaimed: AtomicU64::new(0),
            live: AtomicUsize::new(0),
            peak: AtomicUsize::new(0),
        }
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.slots.capacity()
    }

    pub fn reset_if_empty(&self) {
        debug_assert_eq!(self.live.load(AtomicOrd::Relaxed), 0);
        self.free_head.store(0, AtomicOrd::Relaxed);
        self.bump.store(1, AtomicOrd::Relaxed);
        self.allocated.store(0, AtomicOrd::Relaxed);
        self.reclaimed.store(0, AtomicOrd::Relaxed);
        self.peak.store(0, AtomicOrd::Relaxed);
    }

    #[inline]
    fn record_peak(&self, v: usize) {
        let mut cur = self.peak.load(AtomicOrd::Relaxed);
        while v > cur {
            match self.peak.compare_exchange_weak(cur, v, AtomicOrd::Relaxed, AtomicOrd::Relaxed) {
                Ok(_) => break,
                Err(x) => cur = x,
            }
        }
    }

    fn alloc_raw(&self) -> u32 {
        loop {
            let head = self.free_head.load(AtomicOrd::Acquire);
            let idx = head as u32;
            if idx == 0 {
                let fresh = self.bump.fetch_add(1, AtomicOrd::Relaxed);
                assert!(
                    (fresh as usize) < self.slots.len(),
                    "BigLimbSlab exhausted (cap={})",
                    self.slots.len()
                );
                self.allocated.fetch_add(1, AtomicOrd::Relaxed);
                let lv = self.live.fetch_add(1, AtomicOrd::Relaxed) + 1;
                self.record_peak(lv);
                return fresh;
            }
            let tag = (head >> 32) as u32;
            let next = self.slots[idx as usize].next_idx.load(AtomicOrd::Relaxed);
            let new_head = ((tag.wrapping_add(1) as u64) << 32) | (next as u64);
            if self
                .free_head
                .compare_exchange_weak(head, new_head, AtomicOrd::AcqRel, AtomicOrd::Acquire)
                .is_ok()
            {
                self.allocated.fetch_add(1, AtomicOrd::Relaxed);
                let lv = self.live.fetch_add(1, AtomicOrd::Relaxed) + 1;
                self.record_peak(lv);
                return idx;
            }
        }
    }

    fn free_raw(&self, idx: u32) {
        debug_assert!(idx != 0);
        self.reclaimed.fetch_add(1, AtomicOrd::Relaxed);
        self.live.fetch_sub(1, AtomicOrd::Relaxed);
        loop {
            let head = self.free_head.load(AtomicOrd::Acquire);
            let old_idx = head as u32;
            let tag = (head >> 32) as u32;
            self.slots[idx as usize]
                .next_idx
                .store(old_idx, AtomicOrd::Relaxed);
            let new_head = ((tag.wrapping_add(1) as u64) << 32) | (idx as u64);
            if self
                .free_head
                .compare_exchange_weak(head, new_head, AtomicOrd::AcqRel, AtomicOrd::Acquire)
                .is_ok()
            {
                return;
            }
        }
    }

    /// Persist a `FlatLen` into a reference-counted chain of 64B `BigLimbSlot`s (`rc = 1`).
    pub fn store_len(&self, v: &FlatLen) -> u32 {
        let total = v.num_limbs();
        debug_assert!(total >= 1);
        let bit_len = v.bit_len();
        // Build chain from high chunk to low chunk so head slot holds limbs[0..6].
        let num_chunks = (total + 5) / 6;
        let mut next_idx = 0u32;
        for c in (0..num_chunks).rev() {
            let idx = self.alloc_raw();
            let slot = &self.slots[idx as usize];
            let base = c * 6;
            let chunk_n = (total - base).min(6);
            for j in 0..6 {
                let w = if j < chunk_n { v.limbs[base + j] } else { 0 };
                slot.limbs[j].store(w, AtomicOrd::Relaxed);
            }
            slot.next_idx.store(next_idx, AtomicOrd::Relaxed);
            slot.meta
                .store(((chunk_n as u32) << 16) | (total as u32), AtomicOrd::Relaxed);
            slot.bit_len.store(bit_len, AtomicOrd::Relaxed);
            slot.rc.store(1, AtomicOrd::Release);
            next_idx = idx;
        }
        next_idx
    }

    /// Read a `BigLimbSlot` chain into a stack-allocated `FlatLen` (ZERO heap allocations!).
    #[inline]
    pub fn load_len(&self, head_idx: u32) -> FlatLen {
        debug_assert!(head_idx != 0);
        let mut out = FlatLen::ZERO;
        let mut cur = head_idx;
        let mut pos = 0usize;
        while cur != 0 {
            let slot = &self.slots[cur as usize];
            let meta = slot.meta.load(AtomicOrd::Acquire);
            let chunk_n = (meta >> 16) as usize;
            for j in 0..chunk_n {
                if pos < FLAT_MAX_LIMBS {
                    out.limbs[pos] = slot.limbs[j].load(AtomicOrd::Relaxed);
                }
                pos += 1;
            }
            cur = slot.next_idx.load(AtomicOrd::Relaxed);
        }
        let mut n = pos.min(FLAT_MAX_LIMBS);
        while n > 0 && out.limbs[n - 1] == 0 {
            n -= 1;
        }
        out.len = n as u8;
        out
    }

    #[inline]
    pub fn retain(&self, idx: u32) {
        if idx != 0 {
            let prev = self.slots[idx as usize].rc.fetch_add(1, AtomicOrd::Relaxed);
            debug_assert!(prev >= 1, "BigLimbSlab::retain on dead slot {}", idx);
        }
    }

    /// Decrement `rc` on head slot; if `1 -> 0`, reclaim entire chain back to lock-free free-list!
    #[inline]
    pub fn release(&self, mut idx: u32) {
        while idx != 0 {
            let prev = self.slots[idx as usize].rc.fetch_sub(1, AtomicOrd::AcqRel);
            debug_assert!(prev >= 1, "BigLimbSlab::release underflow on slot {}", idx);
            if prev == 1 {
                let next = self.slots[idx as usize].next_idx.load(AtomicOrd::Relaxed);
                self.free_raw(idx);
                idx = next;
            } else {
                break;
            }
        }
    }
}

// =============================================================================
// Zero-Heap Stack-Allocated Arbitrary-Precision `FlatLen` (up to 1024-bit!)
// =============================================================================

/// 100% stack-allocated, `Copy`, zero-heap unsigned integer up to 1024 bits (`> 1.79 × 10^{308}`).
/// Canonical invariant: `limbs[len..] == 0` and if `len > 0`, `limbs[len - 1] != 0`.
#[derive(Copy, Clone)]
pub struct FlatLen {
    pub len: u8,
    pub limbs: [u64; FLAT_MAX_LIMBS],
}

impl Default for FlatLen {
    #[inline(always)]
    fn default() -> Self {
        Self::ZERO
    }
}

impl FlatLen {
    pub const ZERO: Self = Self {
        len: 0,
        limbs: [0; FLAT_MAX_LIMBS],
    };

    pub const ONE: Self = {
        let mut l = [0u64; FLAT_MAX_LIMBS];
        l[0] = 1;
        Self { len: 1, limbs: l }
    };

    #[inline(always)]
    pub const fn from_u64(v: u64) -> Self {
        if v == 0 {
            Self::ZERO
        } else {
            let mut l = [0u64; FLAT_MAX_LIMBS];
            l[0] = v;
            Self { len: 1, limbs: l }
        }
    }

    #[inline(always)]
    pub const fn from_u128(v: u128) -> Self {
        let lo = v as u64;
        let hi = (v >> 64) as u64;
        if hi != 0 {
            let mut l = [0u64; FLAT_MAX_LIMBS];
            l[0] = lo;
            l[1] = hi;
            Self { len: 2, limbs: l }
        } else {
            Self::from_u64(lo)
        }
    }

    #[inline(always)]
    pub const fn from_u128_parts(lo: u64, hi: u64) -> Self {
        if hi != 0 {
            let mut l = [0u64; FLAT_MAX_LIMBS];
            l[0] = lo;
            l[1] = hi;
            Self { len: 2, limbs: l }
        } else {
            Self::from_u64(lo)
        }
    }

    #[inline]
    pub fn from_limbs(src: &[u64]) -> Self {
        let mut n = src.len().min(FLAT_MAX_LIMBS);
        while n > 0 && src[n - 1] == 0 {
            n -= 1;
        }
        let mut out = Self::ZERO;
        out.len = n as u8;
        let mut i = 0;
        while i < n {
            out.limbs[i] = src[i];
            i += 1;
        }
        out
    }

    /// Construct exact power of two `2^k` (`k < FLAT_MAX_LIMBS * 64 = 1024`) with zero heap allocation.
    #[inline]
    pub const fn pow2(k: u32) -> Self {
        let limb_idx = (k / 64) as usize;
        let bit_idx = k % 64;
        if limb_idx >= FLAT_MAX_LIMBS {
            let mut l = [u64::MAX; FLAT_MAX_LIMBS];
            l[FLAT_MAX_LIMBS - 1] = u64::MAX;
            return Self {
                len: FLAT_MAX_LIMBS as u8,
                limbs: l,
            };
        }
        let mut l = [0u64; FLAT_MAX_LIMBS];
        l[limb_idx] = 1u64 << bit_idx;
        Self {
            len: (limb_idx + 1) as u8,
            limbs: l,
        }
    }

    #[inline(always)]
    pub const fn is_zero(&self) -> bool {
        self.len == 0
    }

    #[inline(always)]
    pub const fn is_one(&self) -> bool {
        self.len == 1 && self.limbs[0] == 1
    }

    #[inline(always)]
    pub const fn fits_u64(&self) -> bool {
        self.len <= 1
    }

    #[inline(always)]
    pub const fn fits_u128(&self) -> bool {
        self.len <= 2
    }

    #[inline(always)]
    pub const fn as_u64(&self) -> u64 {
        debug_assert!(self.len <= 1);
        self.limbs[0]
    }

    #[inline(always)]
    pub const fn saturating_u64(&self) -> u64 {
        if self.len <= 1 {
            self.limbs[0]
        } else {
            u64::MAX
        }
    }

    #[inline(always)]
    pub const fn as_u128(&self) -> u128 {
        debug_assert!(self.len <= 2);
        ((self.limbs[1] as u128) << 64) | (self.limbs[0] as u128)
    }

    #[inline(always)]
    pub const fn low_u64(&self) -> u64 {
        self.limbs[0]
    }

    #[inline(always)]
    pub const fn num_limbs(&self) -> usize {
        self.len as usize
    }

    #[inline(always)]
    pub const fn limb(&self, idx: usize) -> u64 {
        if idx < FLAT_MAX_LIMBS {
            self.limbs[idx]
        } else {
            0
        }
    }

    #[inline(always)]
    pub fn bit_len(&self) -> u32 {
        if self.len == 0 {
            return 0;
        }
        let n = self.len as usize;
        ((n as u32) * 64) - self.limbs[n - 1].leading_zeros()
    }

    #[inline(always)]
    pub fn bit(&self, idx: u32) -> bool {
        let wi = (idx >> 6) as usize;
        if wi >= self.len as usize {
            return false;
        }
        ((self.limbs[wi] >> (idx & 63)) & 1) != 0
    }

    #[inline]
    pub fn trailing_zeros(&self) -> u32 {
        let n = self.len as usize;
        for i in 0..n {
            let w = self.limbs[i];
            if w != 0 {
                return (i as u32) * 64 + w.trailing_zeros();
            }
        }
        0
    }

    #[inline]
    pub fn hash64(&self) -> u64 {
        let n = self.len as usize;
        let mut h = (n as u64).wrapping_mul(FX_K);
        for i in 0..n {
            h = (h.rotate_left(5) ^ self.limbs[i]).wrapping_mul(FX_K);
        }
        mix64(h)
    }

    #[inline]
    pub fn add_ref(&self, rhs: &Self) -> Self {
        if self.len == 0 {
            return *rhs;
        }
        if rhs.len == 0 {
            return *self;
        }
        if self.len <= 2 && rhs.len <= 2 {
            let a = self.as_u128();
            let b = rhs.as_u128();
            let (s, carry) = a.overflowing_add(b);
            if !carry {
                return Self::from_u128(s);
            }
            let mut out = Self::ZERO;
            out.limbs[0] = s as u64;
            out.limbs[1] = (s >> 64) as u64;
            out.limbs[2] = 1;
            out.len = 3;
            return out;
        }
        let n = (self.len as usize).max(rhs.len as usize);
        let mut out = Self::ZERO;
        let mut carry = 0u64;
        for i in 0..n {
            let (s1, c1) = self.limbs[i].overflowing_add(rhs.limbs[i]);
            let (s2, c2) = s1.overflowing_add(carry);
            out.limbs[i] = s2;
            carry = (c1 as u64) + (c2 as u64);
        }
        if carry != 0 {
            assert!(n < FLAT_MAX_LIMBS, "FlatLen addition overflow (> 1024 bits)");
            out.limbs[n] = carry;
            out.len = (n + 1) as u8;
        } else {
            out.len = n as u8;
        }
        out
    }

    #[inline]
    pub fn sub_ref(&self, rhs: &Self) -> Self {
        debug_assert!(self >= rhs, "FlatLen underflow");
        if rhs.len == 0 {
            return *self;
        }
        if self.len <= 2 && rhs.len <= 2 {
            return Self::from_u128(self.as_u128() - rhs.as_u128());
        }
        let na = self.len as usize;
        let mut out = Self::ZERO;
        let mut borrow = 0u64;
        for i in 0..na {
            let (d1, b1) = self.limbs[i].overflowing_sub(rhs.limbs[i]);
            let (d2, b2) = d1.overflowing_sub(borrow);
            out.limbs[i] = d2;
            borrow = (b1 as u64) + (b2 as u64);
        }
        debug_assert_eq!(borrow, 0);
        let mut n = na;
        while n > 0 && out.limbs[n - 1] == 0 {
            n -= 1;
        }
        out.len = n as u8;
        out
    }

    #[inline]
    pub fn shr_u32(&self, shift: u32) -> Self {
        if shift == 0 || self.len == 0 {
            return *self;
        }
        if self.len <= 2 {
            if shift >= 128 {
                return Self::ZERO;
            }
            return Self::from_u128(self.as_u128() >> shift);
        }
        let n = self.len as usize;
        let word_shift = (shift >> 6) as usize;
        if word_shift >= n {
            return Self::ZERO;
        }
        let bit_shift = shift & 63;
        let out_n = n - word_shift;
        let mut out = Self::ZERO;
        if bit_shift == 0 {
            for i in 0..out_n {
                out.limbs[i] = self.limbs[i + word_shift];
            }
        } else {
            let inv = 64 - bit_shift;
            for i in 0..out_n {
                let lo = self.limbs[i + word_shift] >> bit_shift;
                let hi = if i + word_shift + 1 < n {
                    self.limbs[i + word_shift + 1] << inv
                } else {
                    0
                };
                out.limbs[i] = lo | hi;
            }
        }
        let mut len = out_n;
        while len > 0 && out.limbs[len - 1] == 0 {
            len -= 1;
        }
        out.len = len as u8;
        out
    }

    #[inline]
    pub fn shl_u32(&self, shift: u32) -> Self {
        if shift == 0 || self.len == 0 {
            return *self;
        }
        let n = self.len as usize;
        let word_shift = (shift >> 6) as usize;
        let bit_shift = shift & 63;
        let mut out = Self::ZERO;
        let max_idx = n + word_shift + usize::from(bit_shift != 0);
        assert!(max_idx <= FLAT_MAX_LIMBS, "FlatLen shl overflow (> 1024 bits)");
        if bit_shift == 0 {
            for i in 0..n {
                out.limbs[i + word_shift] = self.limbs[i];
            }
            out.len = (n + word_shift) as u8;
        } else {
            let inv = 64 - bit_shift;
            let mut carry = 0u64;
            for i in 0..n {
                let w = self.limbs[i];
                out.limbs[i + word_shift] = (w << bit_shift) | carry;
                carry = w >> inv;
            }
            if carry != 0 {
                out.limbs[n + word_shift] = carry;
                out.len = (n + word_shift + 1) as u8;
            } else {
                out.len = (n + word_shift) as u8;
            }
        }
        out
    }

    #[inline]
    pub fn mul_u64(&self, rhs: u64) -> Self {
        if rhs == 0 || self.len == 0 {
            return Self::ZERO;
        }
        if rhs == 1 {
            return *self;
        }
        if self.len == 1 {
            return Self::from_u128((self.limbs[0] as u128) * (rhs as u128));
        }
        let n = self.len as usize;
        let r = rhs as u128;
        let mut out = Self::ZERO;
        let mut carry = 0u128;
        for i in 0..n {
            let p = (self.limbs[i] as u128) * r + carry;
            out.limbs[i] = p as u64;
            carry = p >> 64;
        }
        if carry != 0 {
            assert!(n < FLAT_MAX_LIMBS, "FlatLen mul_u64 overflow");
            out.limbs[n] = carry as u64;
            out.len = (n + 1) as u8;
        } else {
            out.len = n as u8;
        }
        out
    }

    #[inline]
    pub fn mul_ref(&self, rhs: &Self) -> Self {
        if self.len == 0 || rhs.len == 0 {
            return Self::ZERO;
        }
        if rhs.len == 1 {
            return self.mul_u64(rhs.limbs[0]);
        }
        if self.len == 1 {
            return rhs.mul_u64(self.limbs[0]);
        }
        let na = self.len as usize;
        let nb = rhs.len as usize;
        let out_n = na + nb;
        assert!(out_n <= FLAT_MAX_LIMBS, "FlatLen mul overflow (> 1024 bits)");
        let mut out = Self::ZERO;
        for i in 0..na {
            let ai = self.limbs[i] as u128;
            if ai == 0 {
                continue;
            }
            let mut carry = 0u128;
            for j in 0..nb {
                let prod = ai * (rhs.limbs[j] as u128) + (out.limbs[i + j] as u128) + carry;
                out.limbs[i + j] = prod as u64;
                carry = prod >> 64;
            }
            out.limbs[i + nb] = (out.limbs[i + nb] as u128 + carry) as u64;
        }
        let mut len = out_n;
        while len > 0 && out.limbs[len - 1] == 0 {
            len -= 1;
        }
        out.len = len as u8;
        out
    }

    #[inline]
    pub fn div_rem_u64(&self, d: u64) -> (Self, u64) {
        debug_assert!(d != 0);
        if self.len <= 2 {
            let v = self.as_u128();
            let d128 = d as u128;
            return (Self::from_u128(v / d128), (v % d128) as u64);
        }
        let n = self.len as usize;
        let d128 = d as u128;
        let mut q = Self::ZERO;
        let mut rem = 0u128;
        let mut i = n;
        while i > 0 {
            i -= 1;
            let cur = (rem << 64) | (self.limbs[i] as u128);
            q.limbs[i] = (cur / d128) as u64;
            rem = cur % d128;
        }
        let mut len = n;
        while len > 0 && q.limbs[len - 1] == 0 {
            len -= 1;
        }
        q.len = len as u8;
        (q, rem as u64)
    }

    pub fn div_rem(&self, d: &Self) -> (Self, Self) {
        debug_assert!(!d.is_zero());
        if self.len <= 2 && d.len <= 2 {
            let a = self.as_u128();
            let b = d.as_u128();
            return (Self::from_u128(a / b), Self::from_u128(a % b));
        }
        if self < d {
            return (Self::ZERO, *self);
        }
        if self == d {
            return (Self::ONE, Self::ZERO);
        }
        if d.len == 1 {
            let (q, r) = self.div_rem_u64(d.limbs[0]);
            return (q, Self::from_u64(r));
        }
        let nd = d.len as usize;
        let mut q = [0u64; FLAT_MAX_LIMBS];
        let mut r = [0u64; FLAT_MAX_LIMBS + 1];
        let mut i = self.bit_len();
        while i > 0 {
            i -= 1;
            let mut carry = u64::from(self.bit(i));
            for w in &mut r[..=nd] {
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
                    if r[k] != d.limbs[k] {
                        ge = r[k] > d.limbs[k];
                        break;
                    }
                }
            }
            if ge {
                let mut borrow = 0u64;
                for k in 0..nd {
                    let (d1, b1) = r[k].overflowing_sub(d.limbs[k]);
                    let (d2, b2) = d1.overflowing_sub(borrow);
                    r[k] = d2;
                    borrow = (b1 as u64) + (b2 as u64);
                }
                r[nd] = r[nd].wrapping_sub(borrow);
                q[(i >> 6) as usize] |= 1u64 << (i & 63);
            }
        }
        (Self::from_limbs(&q[..self.len as usize]), Self::from_limbs(&r[..nd]))
    }

    pub fn gcd(a_in: &Self, b_in: &Self) -> Self {
        if a_in.is_zero() {
            return *b_in;
        }
        if b_in.is_zero() {
            return *a_in;
        }
        if a_in.len <= 2 && b_in.len <= 2 {
            let mut x = a_in.as_u128();
            let mut y = b_in.as_u128();
            while y != 0 {
                let r = x % y;
                x = y;
                y = r;
            }
            return Self::from_u128(x);
        }
        let mut a = *a_in;
        let mut b = *b_in;
        let shift = a.trailing_zeros().min(b.trailing_zeros());
        a = a.shr_u32(a.trailing_zeros());
        loop {
            let tz = b.trailing_zeros();
            if tz > 0 {
                b = b.shr_u32(tz);
            }
            if a > b {
                core::mem::swap(&mut a, &mut b);
            }
            b = b.sub_ref(&a);
            if b.is_zero() {
                return a.shl_u32(shift);
            }
        }
    }

    pub fn to_decimal_string(&self) -> String {
        if self.len <= 2 {
            return self.as_u128().to_string();
        }
        let mut cur = *self;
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

impl PartialEq for FlatLen {
    #[inline(always)]
    fn eq(&self, other: &Self) -> bool {
        if self.len != other.len {
            return false;
        }
        let n = self.len as usize;
        for i in 0..n {
            if self.limbs[i] != other.limbs[i] {
                return false;
            }
        }
        true
    }
}

impl Eq for FlatLen {}

impl Ord for FlatLen {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        if self.len != other.len {
            return self.len.cmp(&other.len);
        }
        let mut i = self.len as usize;
        while i > 0 {
            i -= 1;
            if self.limbs[i] != other.limbs[i] {
                return self.limbs[i].cmp(&other.limbs[i]);
            }
        }
        Ordering::Equal
    }
}

impl PartialOrd for FlatLen {
    #[inline(always)]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Hash for FlatLen {
    #[inline(always)]
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.hash64());
    }
}

impl fmt::Debug for FlatLen {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_decimal_string())
    }
}

impl fmt::Display for FlatLen {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_decimal_string())
    }
}

// =============================================================================
// Zero-Heap Stack-Allocated Signed `FlatOff`
// =============================================================================

#[derive(Copy, Clone, Eq, PartialEq)]
pub struct FlatOff {
    pub neg: bool,
    pub mag: FlatLen,
}

impl Default for FlatOff {
    #[inline(always)]
    fn default() -> Self {
        Self::ZERO
    }
}

impl FlatOff {
    pub const ZERO: Self = Self {
        neg: false,
        mag: FlatLen::ZERO,
    };

    #[inline(always)]
    pub const fn from_len(mag: &FlatLen) -> Self {
        Self {
            neg: false,
            mag: *mag,
        }
    }

    #[inline(always)]
    pub const fn from_neg_len(mag: &FlatLen) -> Self {
        if mag.is_zero() {
            Self::ZERO
        } else {
            Self {
                neg: true,
                mag: *mag,
            }
        }
    }

    #[inline(always)]
    pub fn from_diff(a: &FlatLen, b: &FlatLen) -> Self {
        if a >= b {
            Self::from_len(&a.sub_ref(b))
        } else {
            Self::from_neg_len(&b.sub_ref(a))
        }
    }

    #[inline(always)]
    pub const fn is_zero(&self) -> bool {
        self.mag.is_zero()
    }

    #[inline(always)]
    pub const fn is_neg(&self) -> bool {
        self.neg
    }

    #[inline(always)]
    pub const fn negate(&self) -> Self {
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
    pub fn add_len(&self, d: &FlatLen) -> Self {
        if d.is_zero() {
            return *self;
        }
        if !self.neg {
            Self::from_len(&self.mag.add_ref(d))
        } else if d >= &self.mag {
            Self::from_len(&d.sub_ref(&self.mag))
        } else {
            Self::from_neg_len(&self.mag.sub_ref(d))
        }
    }

    #[inline]
    pub fn sub_len(&self, d: &FlatLen) -> Self {
        if d.is_zero() {
            return *self;
        }
        if self.neg {
            Self::from_neg_len(&self.mag.add_ref(d))
        } else if &self.mag >= d {
            Self::from_len(&self.mag.sub_ref(d))
        } else {
            Self::from_neg_len(&d.sub_ref(&self.mag))
        }
    }

    #[inline]
    pub fn euclid_rem(&self, m: &FlatLen) -> FlatLen {
        let (_, r) = self.mag.div_rem(m);
        if !self.neg || r.is_zero() {
            r
        } else {
            m.sub_ref(&r)
        }
    }

    #[inline]
    pub fn overlap_bounds(&self, la: &FlatLen, lb: &FlatLen) -> Option<(FlatLen, FlatLen, FlatLen)> {
        let m = &self.mag;
        if self.neg {
            if m >= lb {
                return None;
            }
            let b_end_in_a = lb.sub_ref(m);
            let ov_hi = if la <= &b_end_in_a { *la } else { b_end_in_a };
            if ov_hi.is_zero() {
                return None;
            }
            Some((FlatLen::ZERO, ov_hi, *m))
        } else {
            if m >= la {
                return None;
            }
            let b_end_in_a = m.add_ref(lb);
            let ov_hi = if la <= &b_end_in_a { *la } else { b_end_in_a };
            if &ov_hi <= m {
                return None;
            }
            let ov_len = ov_hi.sub_ref(m);
            Some((*m, ov_len, FlatLen::ZERO))
        }
    }

    #[inline]
    pub fn hash64(&self) -> u64 {
        mix64(self.mag.hash64() ^ if self.neg { 0x9e37_79b9_7f4a_7c15 } else { 0 })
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
    if s >= P1 {
        s - P1
    } else {
        s
    }
}

#[inline(always)]
pub const fn mul_mod_p2(a: u64, b: u64) -> u64 {
    (((a as u128) * (b as u128)) % (P2 as u128)) as u64
}

#[inline(always)]
pub const fn add_mod_p2(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= P2 {
        s - P2
    } else {
        s
    }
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

#[inline]
pub fn zeros_hash_and_pow_len(k: &FlatLen) -> (u64, u64, u64, u64) {
    if k.fits_u64() && k.as_u64() <= 64 {
        let idx = k.as_u64() as usize;
        return (
            ZERO_H1[idx],
            ZERO_H2[idx],
            SMALL_POW_B1[idx],
            SMALL_POW_B2[idx],
        );
    }
    let m2 = P2 as u128;
    let mut h1 = 0u64;
    let mut p1 = 1u64;
    let mut h2 = 0u128;
    let mut p2 = 1u128;
    let n = k.num_limbs();
    for wi in 0..n {
        let mut w = k.limbs[wi];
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
    (h1, h2 as u64, p1, p2 as u64)
}

#[inline]
pub fn ones_hash_and_pow_len(k: &FlatLen) -> (u64, u64, u64, u64) {
    let (zh1, zh2, p1, p2) = zeros_hash_and_pow_len(k);
    (add_mod_p1(zh1, zh1), add_mod_p2(zh2, zh2), p1, p2)
}

#[inline]
pub fn pow_mod_p1_len(mut base: u64, exp: &FlatLen) -> u64 {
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

#[inline]
pub fn pow_mod_p2_len(mut base: u64, exp: &FlatLen) -> u64 {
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

#[inline]
pub fn geom_sum_mod_p1_len(r: u64, c: &FlatLen) -> u64 {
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

#[inline]
pub fn geom_sum_mod_p2_len(r: u64, c: &FlatLen) -> u64 {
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
