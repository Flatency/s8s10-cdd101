//! Flat-Slab Layer-1 Rope Algebra & Lock-Free Worker (`layer1.rs`) for `IN4IN-HW` (`in4in_gpu_slab_rs`).
//!
//! 100% Safe (`#![forbid(unsafe_code)]`), ZERO `Arc`, ZERO `Box`, ZERO `Mutex`, ZERO `RwLock`,
//! ZERO `Condvar`, ZERO `HashMap`, ZERO heap allocation after slab initialization!
//!
//! Fixed-Width GPU/ASIC-Friendly Slabs:
//! - `L1RopeSlot` (`#[repr(C)]`, EXACTLY 64 bytes = 1 cache line)
//! - `ZEntrySlot` (`#[repr(C)]`, EXACTLY 32 bytes = lock-free CAS-prepend Z-Trie memo chain)
//! - `BasePtSlot` (`#[repr(C)]`, EXACTLY 8 bytes = lock-free write-once coalesced base point)

use std::sync::atomic::{AtomicI32, AtomicU32, AtomicU64, AtomicUsize, Ordering};

use crate::bigint::{mask_high_bits, mix64, FlatLen};
use crate::bits::{BitCtx, BitSlabStore, LocalL1Stats, PassIdx, BIT_EMPTY, BIT_ONE, BIT_ZERO};
use crate::slab::{
    CtlMemoTable, FlatEraRing, MemoProbeMatch, SlabConfig, ERA_TAG_BIT, ERA_TAG_ROPE,
    MEMO_UNINTERNED,
};

pub const INF_I32: i32 = 1_000_000_000;
pub const UNF_CAP_U32: u32 = 1_000_000_000;
pub const SHORTCUT_MIN_DEPTH: u32 = 6;
const SHORTCUT_PEEL_CAP: usize = 32;
const ZENTRY_MAX_CHAIN: usize = 4096;

/// Immortal constant `RopeIdx` handles (ZERO atomics, ZERO slab allocations!).
pub const ROPE_ID: u32 = 0;
pub const ROPE_X0: u32 = 1; // BShift(0, 1, false)
pub const ROPE_DEL0_FWD: u32 = 2; // BShift(0, 1, true)

const ROPE_FLAG_TOWARDS_B: u32 = 1 << 4;

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
#[repr(u8)]
pub enum RopeKind {
    Id = 0,
    BShift = 1,
    Lift = 2,
    Rev = 3,
    Cat = 4,
    Pow = 5,
}

impl RopeKind {
    #[inline(always)]
    pub const fn from_u32(v: u32) -> Self {
        match v & 0xF {
            1 => RopeKind::BShift,
            2 => RopeKind::Lift,
            3 => RopeKind::Rev,
            4 => RopeKind::Cat,
            5 => RopeKind::Pow,
            _ => RopeKind::Id,
        }
    }
}

// =============================================================================
// Fixed-Width POD Slab Structs (`L1RopeSlot` 64B, `ZEntrySlot` 32B, `BasePtSlot` 8B)
// =============================================================================

/// Layer-1 Rope Slab Slot (`#[repr(C)]`, EXACTLY 64 bytes = 1 cache line!).
#[repr(C)]
pub struct L1RopeSlot {
    /// bits 0..4: `RopeKind`, bit 4: `towards_b`, bits 8..32: `depth` (up to 16M).
    pub kind_depth: AtomicU32,
    /// When live: `left_idx` RopeIdx. When free (`rc == 0`): `next_free`!
    pub left_idx: AtomicU32,
    /// `right_idx` RopeIdx (`0` if unused).
    pub right_idx: AtomicU32,
    /// `m` for `BShift`, `d` for `Lift`.
    pub m_or_d: AtomicI32,
    /// `k` for `BShift`, `exp as u32` for `Pow`.
    pub k_or_exp_lo: AtomicU32,
    /// `(exp >> 32) as u32` for `Pow`; `unfolded_len` (clamped) for non-`Pow`.
    pub exp_hi_or_unf: AtomicU32,
    pub lo: AtomicI32,
    pub ts: AtomicI32,
    pub sh: AtomicI32,
    /// Atomic reference count (`0` = free, `>= 1` = live & immutable).
    pub rc: AtomicU32,
    /// Lock-free write-once interior shortcut: `0` = unset, `1` = none, `sc_idx + 2` = installed.
    pub shortcut_idx: AtomicU32,
    /// Lock-free write-once coalesced base point: `0` = unset, `1` = computing, `bp_idx + 2` = ready.
    pub base_pt_idx: AtomicU32,
    /// Head of lock-free Treiber CAS chain of `ZEntrySlot`s (`0` = empty).
    pub memo_head: AtomicU32,
    /// Bucket index in `CTL_MEMO` for O(1) clear on death (`MEMO_UNINTERNED` if uninterned).
    pub memo_bucket: AtomicU32,
    /// Deterministic 64-bit structural interning hash.
    pub hash: AtomicU64,
}

impl L1RopeSlot {
    fn new_empty() -> Self {
        Self {
            kind_depth: AtomicU32::new(0),
            left_idx: AtomicU32::new(0),
            right_idx: AtomicU32::new(0),
            m_or_d: AtomicI32::new(0),
            k_or_exp_lo: AtomicU32::new(0),
            exp_hi_or_unf: AtomicU32::new(0),
            lo: AtomicI32::new(INF_I32),
            ts: AtomicI32::new(0),
            sh: AtomicI32::new(0),
            rc: AtomicU32::new(0),
            shortcut_idx: AtomicU32::new(0),
            base_pt_idx: AtomicU32::new(0),
            memo_head: AtomicU32::new(0),
            memo_bucket: AtomicU32::new(MEMO_UNINTERNED),
            hash: AtomicU64::new(0),
        }
    }
}

/// Lock-free Treiber memo entry (`#[repr(C)]`, EXACTLY 32 bytes!).
#[repr(C)]
pub struct ZEntrySlot {
    pub next_idx: AtomicU32,
    pub s_in_rev: AtomicI32,
    pub s_out: AtomicI32,
    pub full_pop_bit: AtomicU32,
    pub push_bit: AtomicU32,
    pub pop_len_u32: AtomicU32,
    pub pop_head64: AtomicU64,
}

impl ZEntrySlot {
    fn new_empty() -> Self {
        Self {
            next_idx: AtomicU32::new(0),
            s_in_rev: AtomicI32::new(0),
            s_out: AtomicI32::new(0),
            full_pop_bit: AtomicU32::new(0),
            push_bit: AtomicU32::new(0),
            pop_len_u32: AtomicU32::new(0),
            pop_head64: AtomicU64::new(0),
        }
    }
}

/// Coalesced base-point cache slot (`#[repr(C)]`, EXACTLY 8 bytes!).
#[repr(C)]
pub struct BasePtSlot {
    pub s_out: AtomicI32,
    pub bit_idx: AtomicU32,
}

impl BasePtSlot {
    fn new_empty() -> Self {
        Self {
            s_out: AtomicI32::new(0),
            bit_idx: AtomicU32::new(0),
        }
    }
}

// =============================================================================
// Lock-Free Flat Slabs for `BasePtSlot` & `ZEntrySlot`
// =============================================================================

pub struct BasePtSlab {
    pub slots: Vec<BasePtSlot>,
    free_head: AtomicU64,
    bump: AtomicU32,
    pub live: AtomicUsize,
    pub peak: AtomicUsize,
}

impl BasePtSlab {
    pub fn new(cap: usize) -> Self {
        let cap = cap.max(64);
        let mut slots = Vec::with_capacity(cap);
        for _ in 0..cap {
            slots.push(BasePtSlot::new_empty());
        }
        Self {
            slots,
            free_head: AtomicU64::new(0),
            bump: AtomicU32::new(1),
            live: AtomicUsize::new(0),
            peak: AtomicUsize::new(0),
        }
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.slots.capacity()
    }

    pub fn alloc(&self, s_out: i32, bit_idx: u32) -> u32 {
        let idx = loop {
            let head = self.free_head.load(Ordering::Acquire);
            let cur = head as u32;
            if cur == 0 {
                let fresh = self.bump.fetch_add(1, Ordering::Relaxed);
                assert!(
                    (fresh as usize) < self.slots.len(),
                    "BasePtSlab exhausted (cap={})",
                    self.slots.len()
                );
                break fresh;
            }
            let tag = (head >> 32) as u32;
            let next = self.slots[cur as usize].bit_idx.load(Ordering::Relaxed);
            let nh = ((tag.wrapping_add(1) as u64) << 32) | (next as u64);
            if self
                .free_head
                .compare_exchange_weak(head, nh, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
            {
                break cur;
            }
        };
        self.slots[idx as usize].s_out.store(s_out, Ordering::Relaxed);
        self.slots[idx as usize].bit_idx.store(bit_idx, Ordering::Release);
        let lv = self.live.fetch_add(1, Ordering::Relaxed) + 1;
        let mut pk = self.peak.load(Ordering::Relaxed);
        while lv > pk {
            match self
                .peak
                .compare_exchange_weak(pk, lv, Ordering::Relaxed, Ordering::Relaxed)
            {
                Ok(_) => break,
                Err(x) => pk = x,
            }
        }
        idx
    }

    pub fn free(&self, idx: u32) {
        debug_assert!(idx != 0);
        self.live.fetch_sub(1, Ordering::Relaxed);
        loop {
            let head = self.free_head.load(Ordering::Acquire);
            let old = head as u32;
            let tag = (head >> 32) as u32;
            self.slots[idx as usize].bit_idx.store(old, Ordering::Relaxed);
            let nh = ((tag.wrapping_add(1) as u64) << 32) | (idx as u64);
            if self
                .free_head
                .compare_exchange_weak(head, nh, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
            {
                return;
            }
        }
    }
}

pub struct ZEntrySlab {
    pub slots: Vec<ZEntrySlot>,
    free_head: AtomicU64,
    bump: AtomicU32,
    pub live: AtomicUsize,
    pub peak: AtomicUsize,
}

impl ZEntrySlab {
    pub fn new(cap: usize) -> Self {
        let cap = cap.max(256);
        let mut slots = Vec::with_capacity(cap);
        for _ in 0..cap {
            slots.push(ZEntrySlot::new_empty());
        }
        Self {
            slots,
            free_head: AtomicU64::new(0),
            bump: AtomicU32::new(1),
            live: AtomicUsize::new(0),
            peak: AtomicUsize::new(0),
        }
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.slots.capacity()
    }

    pub fn alloc(&self) -> Option<u32> {
        let idx = loop {
            let head = self.free_head.load(Ordering::Acquire);
            let cur = head as u32;
            if cur == 0 {
                let fresh = self.bump.fetch_add(1, Ordering::Relaxed);
                if (fresh as usize) >= self.slots.len() {
                    self.bump.fetch_sub(1, Ordering::Relaxed);
                    return None;
                }
                break fresh;
            }
            let tag = (head >> 32) as u32;
            let next = self.slots[cur as usize].next_idx.load(Ordering::Relaxed);
            let nh = ((tag.wrapping_add(1) as u64) << 32) | (next as u64);
            if self
                .free_head
                .compare_exchange_weak(head, nh, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
            {
                break cur;
            }
        };
        let lv = self.live.fetch_add(1, Ordering::Relaxed) + 1;
        let mut pk = self.peak.load(Ordering::Relaxed);
        while lv > pk {
            match self
                .peak
                .compare_exchange_weak(pk, lv, Ordering::Relaxed, Ordering::Relaxed)
            {
                Ok(_) => break,
                Err(x) => pk = x,
            }
        }
        Some(idx)
    }

    pub fn free(&self, idx: u32) {
        debug_assert!(idx != 0);
        self.live.fetch_sub(1, Ordering::Relaxed);
        loop {
            let head = self.free_head.load(Ordering::Acquire);
            let old = head as u32;
            let tag = (head >> 32) as u32;
            self.slots[idx as usize].next_idx.store(old, Ordering::Relaxed);
            let nh = ((tag.wrapping_add(1) as u64) << 32) | (idx as u64);
            if self
                .free_head
                .compare_exchange_weak(head, nh, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
            {
                return;
            }
        }
    }
}

// =============================================================================
// Shared Lock-Free Layer-1 Flat-Slab Store (`L1SlabStore`)
// =============================================================================

pub struct L1SlabStore {
    pub ropes: Vec<L1RopeSlot>,
    pub rope_memo: CtlMemoTable,
    pub base_pts: BasePtSlab,
    pub zentries: ZEntrySlab,
    pub bits: BitSlabStore,
    rope_free_head: AtomicU64,
    rope_bump: AtomicU32,
    pub rope_allocated: AtomicU64,
    pub rope_reclaimed: AtomicU64,
    pub rope_live: AtomicUsize,
    pub rope_peak: AtomicUsize,
}

impl L1SlabStore {
    pub fn new(cfg: SlabConfig) -> Self {
        let rcap = cfg.rope_cap.max(256);
        let mut ropes = Vec::with_capacity(rcap);
        for _ in 0..rcap {
            ropes.push(L1RopeSlot::new_empty());
        }

        // Pre-populate immortal constant slots:
        // ROPE_X0 = 1: BShift(m=0, k=1, towards_b=false) -> lo=0, ts=1, sh=+1
        {
            let s = &ropes[ROPE_X0 as usize];
            s.kind_depth.store((RopeKind::BShift as u32) | (1u32 << 8), Ordering::Relaxed);
            s.m_or_d.store(0, Ordering::Relaxed);
            s.k_or_exp_lo.store(1, Ordering::Relaxed);
            s.exp_hi_or_unf.store(1, Ordering::Relaxed);
            s.lo.store(0, Ordering::Relaxed);
            s.ts.store(1, Ordering::Relaxed);
            s.sh.store(1, Ordering::Relaxed);
            s.rc.store(u32::MAX / 2, Ordering::Relaxed);
            s.hash.store(Self::hash_bshift(0, 1, false), Ordering::Relaxed);
        }
        // ROPE_DEL0_FWD = 2: BShift(m=0, k=1, towards_b=true) -> lo=0, ts=2, sh=-1
        {
            let s = &ropes[ROPE_DEL0_FWD as usize];
            s.kind_depth.store(
                (RopeKind::BShift as u32) | ROPE_FLAG_TOWARDS_B | (1u32 << 8),
                Ordering::Relaxed,
            );
            s.m_or_d.store(0, Ordering::Relaxed);
            s.k_or_exp_lo.store(1, Ordering::Relaxed);
            s.exp_hi_or_unf.store(1, Ordering::Relaxed);
            s.lo.store(0, Ordering::Relaxed);
            s.ts.store(2, Ordering::Relaxed);
            s.sh.store(-1, Ordering::Relaxed);
            s.rc.store(u32::MAX / 2, Ordering::Relaxed);
            s.hash.store(Self::hash_bshift(0, 1, true), Ordering::Relaxed);
        }

        Self {
            ropes,
            rope_memo: CtlMemoTable::new(cfg.rope_memo_cap),
            base_pts: BasePtSlab::new(cfg.base_pt_cap),
            zentries: ZEntrySlab::new(cfg.zentry_cap),
            bits: BitSlabStore::new(
                cfg.bit_cap,
                cfg.big_limb_cap,
                cfg.bit_memo_cap,
                cfg.trans_cap,
                cfg.drop_cache_cap,
            ),
            rope_free_head: AtomicU64::new(0),
            rope_bump: AtomicU32::new(3), // 0 = Id, 1 = X0, 2 = DEL0_FWD
            rope_allocated: AtomicU64::new(0),
            rope_reclaimed: AtomicU64::new(0),
            rope_live: AtomicUsize::new(0),
            rope_peak: AtomicUsize::new(0),
        }
    }

    pub fn capacity_signature(&self) -> [usize; 10] {
        let (bh, ba, bl, bm, bt, bd) = self.bits.capacities();
        [
            self.ropes.capacity(),
            self.rope_memo.capacity(),
            self.base_pts.capacity(),
            self.zentries.capacity(),
            bh,
            ba,
            bl,
            bm,
            bt,
            bd,
        ]
    }

    #[inline(always)]
    pub const fn hash_bshift(m: i32, k: u32, tb: bool) -> u64 {
        mix64(0xB501_0000 ^ ((m as u32) as u64) ^ ((k as u64) << 24) ^ (tb as u64))
    }

    #[inline(always)]
    pub const fn hash_lift(inner: u32, d: i32) -> u64 {
        mix64(0x11F7_0000 ^ ((inner as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)) ^ ((d as u32) as u64))
    }

    #[inline(always)]
    pub const fn hash_rev(inner: u32) -> u64 {
        mix64(0x2E00_0000 ^ ((inner as u64).wrapping_mul(0x55aa_55aa_55aa_55aa)))
    }

    #[inline(always)]
    pub const fn hash_cat(a: u32, b: u32) -> u64 {
        mix64(0xCA70_0000 ^ ((a as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)) ^ (b as u64))
    }

    #[inline(always)]
    pub const fn hash_pow(base: u32, exp: u64) -> u64 {
        mix64(0x9000_0000 ^ ((base as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)) ^ exp)
    }

    #[inline]
    fn record_rope_peak(&self, v: usize) {
        let mut cur = self.rope_peak.load(Ordering::Relaxed);
        while v > cur {
            match self
                .rope_peak
                .compare_exchange_weak(cur, v, Ordering::Relaxed, Ordering::Relaxed)
            {
                Ok(_) => break,
                Err(x) => cur = x,
            }
        }
    }

    fn alloc_rope_raw(&self) -> u32 {
        loop {
            let head = self.rope_free_head.load(Ordering::Acquire);
            let idx = head as u32;
            if idx == 0 {
                let fresh = self.rope_bump.fetch_add(1, Ordering::Relaxed);
                assert!(
                    (fresh as usize) < self.ropes.len(),
                    "RopeSlab exhausted (cap={})",
                    self.ropes.len()
                );
                self.rope_allocated.fetch_add(1, Ordering::Relaxed);
                let lv = self.rope_live.fetch_add(1, Ordering::Relaxed) + 1;
                self.record_rope_peak(lv);
                return fresh;
            }
            let tag = (head >> 32) as u32;
            let next = self.ropes[idx as usize].left_idx.load(Ordering::Relaxed);
            let nh = ((tag.wrapping_add(1) as u64) << 32) | (next as u64);
            if self
                .rope_free_head
                .compare_exchange_weak(head, nh, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
            {
                self.rope_allocated.fetch_add(1, Ordering::Relaxed);
                let lv = self.rope_live.fetch_add(1, Ordering::Relaxed) + 1;
                self.record_rope_peak(lv);
                return idx;
            }
        }
    }

    fn free_rope_raw(&self, idx: u32) {
        debug_assert!(idx >= 3);
        self.rope_reclaimed.fetch_add(1, Ordering::Relaxed);
        self.rope_live.fetch_sub(1, Ordering::Relaxed);
        loop {
            let head = self.rope_free_head.load(Ordering::Acquire);
            let old = head as u32;
            let tag = (head >> 32) as u32;
            self.ropes[idx as usize].left_idx.store(old, Ordering::Relaxed);
            let nh = ((tag.wrapping_add(1) as u64) << 32) | (idx as u64);
            if self
                .rope_free_head
                .compare_exchange_weak(head, nh, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
            {
                return;
            }
        }
    }

    #[inline(always)]
    pub fn retain_rope(&self, idx: u32) -> u32 {
        if idx >= 3 {
            let prev = self.ropes[idx as usize].rc.fetch_add(1, Ordering::Relaxed);
            debug_assert!(prev >= 1, "retain_rope on dead slot {}", idx);
        }
        idx
    }

    #[inline(always)]
    pub fn try_retain_rope(&self, idx: u32) -> bool {
        if idx < 3 {
            return true;
        }
        let rc = &self.ropes[idx as usize].rc;
        let mut cur = rc.load(Ordering::Acquire);
        loop {
            if cur == 0 {
                return false;
            }
            match rc.compare_exchange_weak(cur, cur + 1, Ordering::AcqRel, Ordering::Acquire) {
                Ok(_) => return true,
                Err(v) => cur = v,
            }
        }
    }

    /// Reclaim ONE `RopeIdx` reference via `CTL_ERA`.
    pub fn era_release_rope_one(&self, idx: u32, era: &mut FlatEraRing) {
        if idx < 3 {
            return;
        }
        let s = &self.ropes[idx as usize];
        let prev = s.rc.fetch_sub(1, Ordering::AcqRel);
        debug_assert!(prev >= 1, "era_release_rope_one underflow on {}", idx);
        if prev != 1 {
            return;
        }
        let bucket = s.memo_bucket.load(Ordering::Acquire);
        if bucket != MEMO_UNINTERNED {
            let h = s.hash.load(Ordering::Relaxed);
            self.rope_memo.clear_bucket(bucket, h, idx);
        }
        let left = s.left_idx.load(Ordering::Relaxed);
        let right = s.right_idx.load(Ordering::Relaxed);
        if left >= 3 {
            era.push_rope(left);
        }
        if right >= 3 {
            era.push_rope(right);
        }
        let sc = s.shortcut_idx.swap(0, Ordering::AcqRel);
        if sc >= 2 {
            era.push_rope(sc - 2);
        }
        let bp = s.base_pt_idx.swap(0, Ordering::AcqRel);
        if bp >= 2 {
            let bp_idx = bp - 2;
            let b = self.base_pts.slots[bp_idx as usize].bit_idx.load(Ordering::Relaxed);
            era.push_bit(b);
            self.base_pts.free(bp_idx);
        }
        let mut zcur = s.memo_head.swap(0, Ordering::AcqRel);
        while zcur != 0 {
            let zs = &self.zentries.slots[zcur as usize];
            let znext = zs.next_idx.load(Ordering::Relaxed);
            let fp = zs.full_pop_bit.load(Ordering::Relaxed);
            let pu = zs.push_bit.load(Ordering::Relaxed);
            era.push_bit(fp);
            era.push_bit(pu);
            self.zentries.free(zcur);
            zcur = znext;
        }
        s.memo_bucket.store(MEMO_UNINTERNED, Ordering::Relaxed);
        self.free_rope_raw(idx);
    }

    /// Drain iterative `CTL_ERA` ring until empty (ZERO recursion, ZERO heap!).
    #[inline]
    pub fn drain_era(&self, era: &mut FlatEraRing, stats: &mut LocalL1Stats) {
        while let Some((tag, idx)) = era.pop() {
            stats.l1_steps += 1;
            stats.era_steps += 1;
            if tag == ERA_TAG_ROPE {
                self.era_release_rope_one(idx, era);
            } else if tag == ERA_TAG_BIT {
                self.bits.era_release_one(idx, era);
            }
        }
    }

    // ---- Field Accessors ----

    #[inline(always)]
    pub fn kind(&self, idx: u32) -> RopeKind {
        if idx == ROPE_ID {
            RopeKind::Id
        } else {
            RopeKind::from_u32(self.ropes[idx as usize].kind_depth.load(Ordering::Relaxed))
        }
    }

    #[inline(always)]
    pub fn depth(&self, idx: u32) -> u32 {
        if idx == ROPE_ID {
            0
        } else {
            self.ropes[idx as usize].kind_depth.load(Ordering::Relaxed) >> 8
        }
    }

    #[inline(always)]
    pub fn towards_b(&self, idx: u32) -> bool {
        (self.ropes[idx as usize].kind_depth.load(Ordering::Relaxed) & ROPE_FLAG_TOWARDS_B) != 0
    }

    #[inline(always)]
    pub fn left(&self, idx: u32) -> u32 {
        self.ropes[idx as usize].left_idx.load(Ordering::Relaxed)
    }

    #[inline(always)]
    pub fn right(&self, idx: u32) -> u32 {
        self.ropes[idx as usize].right_idx.load(Ordering::Relaxed)
    }

    #[inline(always)]
    pub fn m_or_d(&self, idx: u32) -> i32 {
        self.ropes[idx as usize].m_or_d.load(Ordering::Relaxed)
    }

    #[inline(always)]
    pub fn bshift_k(&self, idx: u32) -> i32 {
        self.ropes[idx as usize].k_or_exp_lo.load(Ordering::Relaxed) as i32
    }

    #[inline(always)]
    pub fn pow_exp(&self, idx: u32) -> u64 {
        let s = &self.ropes[idx as usize];
        let lo = s.k_or_exp_lo.load(Ordering::Relaxed) as u64;
        let hi = s.exp_hi_or_unf.load(Ordering::Relaxed) as u64;
        (hi << 32) | lo
    }

    #[inline(always)]
    pub fn unfolded_len(&self, idx: u32) -> u32 {
        if idx == ROPE_ID {
            0
        } else if self.kind(idx) == RopeKind::Pow {
            UNF_CAP_U32
        } else {
            self.ropes[idx as usize].exp_hi_or_unf.load(Ordering::Relaxed)
        }
    }

    #[inline(always)]
    pub fn lo(&self, idx: u32) -> i32 {
        if idx == ROPE_ID {
            INF_I32
        } else {
            self.ropes[idx as usize].lo.load(Ordering::Relaxed)
        }
    }

    #[inline(always)]
    pub fn ts(&self, idx: u32) -> i32 {
        if idx == ROPE_ID {
            0
        } else {
            self.ropes[idx as usize].ts.load(Ordering::Relaxed)
        }
    }

    #[inline(always)]
    pub fn sh(&self, idx: u32) -> i32 {
        if idx == ROPE_ID {
            0
        } else {
            self.ropes[idx as usize].sh.load(Ordering::Relaxed)
        }
    }
}

// =============================================================================
// `RopeCtx`: Zero-Heap Rope Constructors + Thompson Shifts + Shortcuts + ZEntry
// =============================================================================

pub struct RopeCtx<'a> {
    pub store: &'a L1SlabStore,
    pub stats: &'a mut LocalL1Stats,
    pub era: &'a mut FlatEraRing,
}

impl<'a> RopeCtx<'a> {
    #[inline(always)]
    pub fn new(store: &'a L1SlabStore, stats: &'a mut LocalL1Stats, era: &'a mut FlatEraRing) -> Self {
        Self { store, stats, era }
    }

    #[inline(always)]
    pub fn bits(&mut self) -> BitCtx<'_> {
        BitCtx {
            store: &self.store.bits,
            stats: self.stats,
            era: self.era,
        }
    }

    #[inline(always)]
    pub fn emit_era_rope(&mut self, r: u32) {
        self.era.push_rope(r);
    }

    #[inline(always)]
    pub fn emit_era_bit(&mut self, b: u32) {
        self.era.push_bit(b);
    }

    #[inline(always)]
    pub fn release_rope_pass(&mut self, p: PassIdx) {
        if let PassIdx::Move(r) = p {
            self.era.push_rope(r);
        }
    }

    #[inline(always)]
    pub fn take_rope_pass(&mut self, p: PassIdx) -> u32 {
        match p {
            PassIdx::Move(r) => {
                if r >= 3 {
                    self.stats.linear_moves += 1;
                }
                r
            }
            PassIdx::Share(r) => self.store.retain_rope(r),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn alloc_rope_interned(
        &mut self,
        hash: u64,
        kind: RopeKind,
        towards_b: bool,
        depth: u32,
        left_idx: u32,
        right_idx: u32,
        m_or_d: i32,
        k_or_exp_lo: u32,
        exp_hi_or_unf: u32,
        lo: i32,
        ts: i32,
        sh: i32,
    ) -> u32 {
        self.stats.l1_slot_touches += 1;
        let matches = |sidx: u32| -> bool {
            let st = self.store;
            if st.kind(sidx) != kind {
                return false;
            }
            match kind {
                RopeKind::BShift => {
                    st.m_or_d(sidx) == m_or_d
                        && st.ropes[sidx as usize].k_or_exp_lo.load(Ordering::Relaxed) == k_or_exp_lo
                        && st.towards_b(sidx) == towards_b
                }
                RopeKind::Lift => st.left(sidx) == left_idx && st.m_or_d(sidx) == m_or_d,
                RopeKind::Rev => st.left(sidx) == left_idx,
                RopeKind::Cat => st.left(sidx) == left_idx && st.right(sidx) == right_idx,
                RopeKind::Pow => {
                    st.left(sidx) == left_idx
                        && st.ropes[sidx as usize].k_or_exp_lo.load(Ordering::Relaxed) == k_or_exp_lo
                        && st.ropes[sidx as usize].exp_hi_or_unf.load(Ordering::Relaxed) == exp_hi_or_unf
                }
                RopeKind::Id => true,
            }
        };

        let store = self.store;
        if let Some(hit) = store.rope_memo.lookup(hash, |sidx| {
            if !store.try_retain_rope(sidx) {
                return MemoProbeMatch::Dead;
            }
            if matches(sidx) {
                MemoProbeMatch::Hit(sidx)
            } else {
                self.era.push_rope(sidx);
                MemoProbeMatch::Mismatch
            }
        }) {
            self.era.push_rope(left_idx);
            self.era.push_rope(right_idx);
            return hit;
        }

        let idx = store.alloc_rope_raw();
        let s = &store.ropes[idx as usize];
        let kd = (kind as u32) | (if towards_b { ROPE_FLAG_TOWARDS_B } else { 0 }) | (depth << 8);
        s.kind_depth.store(kd, Ordering::Relaxed);
        s.left_idx.store(left_idx, Ordering::Relaxed);
        s.right_idx.store(right_idx, Ordering::Relaxed);
        s.m_or_d.store(m_or_d, Ordering::Relaxed);
        s.k_or_exp_lo.store(k_or_exp_lo, Ordering::Relaxed);
        s.exp_hi_or_unf.store(exp_hi_or_unf, Ordering::Relaxed);
        s.lo.store(lo, Ordering::Relaxed);
        s.ts.store(ts, Ordering::Relaxed);
        s.sh.store(sh, Ordering::Relaxed);
        s.shortcut_idx.store(0, Ordering::Relaxed);
        s.base_pt_idx.store(0, Ordering::Relaxed);
        s.memo_head.store(0, Ordering::Relaxed);
        s.memo_bucket.store(MEMO_UNINTERNED, Ordering::Relaxed);
        s.hash.store(hash, Ordering::Relaxed);
        s.rc.store(1, Ordering::Release);

        match store.rope_memo.insert_or_get(hash, idx, |sidx| {
            if !store.try_retain_rope(sidx) {
                return MemoProbeMatch::Dead;
            }
            if matches(sidx) {
                MemoProbeMatch::Hit(sidx)
            } else {
                self.era.push_rope(sidx);
                MemoProbeMatch::Mismatch
            }
        }) {
            Ok(bucket) => {
                s.memo_bucket.store(bucket, Ordering::Release);
                idx
            }
            Err(winner) => {
                self.era.push_rope(idx);
                winner
            }
        }
    }

    pub fn mk_bshift(&mut self, m: i32, k: i32, towards_b: bool) -> u32 {
        self.stats.l1_steps += 1;
        self.stats.ctor_steps += 1;
        if k <= 0 {
            return ROPE_ID;
        }
        if m == 0 && k == 1 {
            return if towards_b { ROPE_DEL0_FWD } else { ROPE_X0 };
        }
        let (ts, sh) = if towards_b {
            (m + k + 1, -k)
        } else {
            (m + 1, k)
        };
        let hash = L1SlabStore::hash_bshift(m, k as u32, towards_b);
        self.alloc_rope_interned(
            hash,
            RopeKind::BShift,
            towards_b,
            1,
            0,
            0,
            m,
            k as u32,
            1,
            m,
            ts,
            sh,
        )
    }

    pub fn mk_pow(&mut self, base: PassIdx, exp: u64) -> u32 {
        self.stats.l1_steps += 1;
        self.stats.ctor_steps += 1;
        let bi = base.idx();
        if exp == 0 || bi == ROPE_ID {
            self.release_rope_pass(base);
            return ROPE_ID;
        }
        if exp == 1 {
            return self.take_rope_pass(base);
        }
        match self.store.kind(bi) {
            RopeKind::Id => {
                self.release_rope_pass(base);
                return ROPE_ID;
            }
            RopeKind::BShift => {
                let k = self.store.bshift_k(bi) as u64;
                if let Some(nk) = k.checked_mul(exp).and_then(|v| i32::try_from(v).ok()) {
                    let m = self.store.m_or_d(bi);
                    let tb = self.store.towards_b(bi);
                    self.release_rope_pass(base);
                    return self.mk_bshift(m, nk, tb);
                }
            }
            RopeKind::Pow => {
                let inner = self.store.retain_rope(self.store.left(bi));
                let ie = self.store.pow_exp(bi);
                if let Some(ne) = ie.checked_mul(exp) {
                    self.release_rope_pass(base);
                    return self.mk_pow(PassIdx::Move(inner), ne);
                } else {
                    self.emit_era_rope(inner);
                }
            }
            RopeKind::Rev => {
                let inner = self.store.retain_rope(self.store.left(bi));
                self.release_rope_pass(base);
                let pw = self.mk_pow(PassIdx::Move(inner), exp);
                return self.mk_rev(PassIdx::Move(pw));
            }
            RopeKind::Lift => {
                let inner = self.store.retain_rope(self.store.left(bi));
                let dm = self.store.m_or_d(bi);
                self.release_rope_pass(base);
                let pw = self.mk_pow(PassIdx::Move(inner), exp);
                return self.mk_lift(PassIdx::Move(pw), dm);
            }
            RopeKind::Cat => {}
        }
        let b_sh = self.store.sh(bi);
        let b_ts = self.store.ts(bi);
        let b_lo = self.store.lo(bi);
        let exp_i64 = exp.min(INF_I32 as u64) as i64;
        let sh = ((b_sh as i64).saturating_mul(exp_i64)).clamp(-INF_I32 as i64, INF_I32 as i64) as i32;
        let ts = if b_sh >= 0 {
            b_ts
        } else {
            ((b_ts as i64).saturating_add((exp_i64 - 1).saturating_mul(-(b_sh as i64))))
                .min(INF_I32 as i64) as i32
        };
        if exp > self.stats.max_pow_exp {
            self.stats.max_pow_exp = exp;
        }
        self.stats.pow_nodes_created += 1;
        let depth = self.store.depth(bi) + 1;
        let owned = self.take_rope_pass(base);
        let hash = L1SlabStore::hash_pow(owned, exp);
        self.alloc_rope_interned(
            hash,
            RopeKind::Pow,
            false,
            depth,
            owned,
            0,
            0,
            exp as u32,
            (exp >> 32) as u32,
            b_lo,
            ts,
            sh,
        )
    }

    pub fn mk_lift(&mut self, r: PassIdx, d: i32) -> u32 {
        let ri = r.idx();
        if ri == ROPE_ID || d <= 0 {
            return self.take_rope_pass(r);
        }
        self.stats.l1_steps += 1;
        self.stats.ctor_steps += 1;
        let k = self.store.kind(ri);
        if k == RopeKind::BShift {
            let m = self.store.m_or_d(ri) + d;
            let bk = self.store.bshift_k(ri);
            let tb = self.store.towards_b(ri);
            self.release_rope_pass(r);
            return self.mk_bshift(m, bk, tb);
        }
        if k == RopeKind::Cat {
            let lc = self.store.left(ri);
            let rc = self.store.right(ri);
            if self.store.kind(lc) == RopeKind::BShift && self.store.kind(rc) == RopeKind::BShift {
                let (m1, k1, tb1) = (self.store.m_or_d(lc) + d, self.store.bshift_k(lc), self.store.towards_b(lc));
                let (m2, k2, tb2) = (self.store.m_or_d(rc) + d, self.store.bshift_k(rc), self.store.towards_b(rc));
                self.release_rope_pass(r);
                let b1 = self.mk_bshift(m1, k1, tb1);
                let b2 = self.mk_bshift(m2, k2, tb2);
                return self.mk_cat(PassIdx::Move(b1), PassIdx::Move(b2), 0);
            }
        }
        if k == RopeKind::Lift {
            let ch = self.store.retain_rope(self.store.left(ri));
            let d2 = d + self.store.m_or_d(ri);
            self.release_rope_pass(r);
            return self.mk_lift(PassIdx::Move(ch), d2);
        }
        let lo = self.store.lo(ri) + d;
        let ts = self.store.ts(ri) + d;
        let sh = self.store.sh(ri);
        let depth = self.store.depth(ri) + 1;
        let unf = self.store.unfolded_len(ri);
        let owned = self.take_rope_pass(r);
        let hash = L1SlabStore::hash_lift(owned, d);
        self.alloc_rope_interned(
            hash,
            RopeKind::Lift,
            false,
            depth,
            owned,
            0,
            d,
            0,
            unf,
            lo,
            ts,
            sh,
        )
    }

    pub fn mk_rev(&mut self, r: PassIdx) -> u32 {
        let ri = r.idx();
        if ri == ROPE_ID {
            self.release_rope_pass(r);
            return ROPE_ID;
        }
        self.stats.l1_steps += 1;
        self.stats.ctor_steps += 1;
        let k = self.store.kind(ri);
        if k == RopeKind::Rev {
            let inner = self.store.retain_rope(self.store.left(ri));
            self.release_rope_pass(r);
            return inner;
        }
        if k == RopeKind::BShift {
            let m = self.store.m_or_d(ri);
            let bk = self.store.bshift_k(ri);
            let tb = !self.store.towards_b(ri);
            self.release_rope_pass(r);
            return self.mk_bshift(m, bk, tb);
        }
        if k == RopeKind::Cat {
            let lc = self.store.left(ri);
            let rc = self.store.right(ri);
            if self.store.kind(lc) == RopeKind::BShift && self.store.kind(rc) == RopeKind::BShift {
                let (m1, k1, tb1) = (self.store.m_or_d(rc), self.store.bshift_k(rc), !self.store.towards_b(rc));
                let (m2, k2, tb2) = (self.store.m_or_d(lc), self.store.bshift_k(lc), !self.store.towards_b(lc));
                self.release_rope_pass(r);
                let b1 = self.mk_bshift(m1, k1, tb1);
                let b2 = self.mk_bshift(m2, k2, tb2);
                return self.mk_cat(PassIdx::Move(b1), PassIdx::Move(b2), 0);
            }
        }
        if k == RopeKind::Lift {
            let inner = self.store.retain_rope(self.store.left(ri));
            let dm = self.store.m_or_d(ri);
            self.release_rope_pass(r);
            let rl = self.mk_rev(PassIdx::Move(inner));
            return self.mk_lift(PassIdx::Move(rl), dm);
        }
        let lo = self.store.lo(ri);
        let ts = self.store.ts(ri) + self.store.sh(ri);
        let sh = -self.store.sh(ri);
        let depth = self.store.depth(ri) + 1;
        let unf = self.store.unfolded_len(ri);
        let owned = self.take_rope_pass(r);
        let hash = L1SlabStore::hash_rev(owned);
        self.alloc_rope_interned(
            hash,
            RopeKind::Rev,
            false,
            depth,
            owned,
            0,
            0,
            0,
            unf,
            lo,
            ts,
            sh,
        )
    }

    pub fn is_mirror(&self, mut a: u32, mut b: u32) -> bool {
        if a == ROPE_ID || b == ROPE_ID {
            return false;
        }
        let st = self.store;
        while st.kind(a) == RopeKind::Lift && st.kind(b) == RopeKind::Lift {
            if st.m_or_d(a) != st.m_or_d(b) {
                break;
            }
            a = st.left(a);
            b = st.left(b);
        }
        if st.kind(a) == RopeKind::Rev && st.left(a) == b {
            return true;
        }
        if st.kind(b) == RopeKind::Rev && st.left(b) == a {
            return true;
        }
        if st.kind(a) == RopeKind::BShift && st.kind(b) == RopeKind::BShift {
            return st.towards_b(a) != st.towards_b(b)
                && st.m_or_d(a) == st.m_or_d(b)
                && st.bshift_k(a) == st.bshift_k(b);
        }
        if st.kind(a) == RopeKind::Pow && st.kind(b) == RopeKind::Pow {
            if st.pow_exp(a) == st.pow_exp(b) {
                return self.is_mirror(st.left(a), st.left(b));
            }
        }
        false
    }

    fn mk_cat_raw(&mut self, a: PassIdx, b: PassIdx) -> u32 {
        self.stats.l1_steps += 1;
        self.stats.ctor_steps += 1;
        let ai = a.idx();
        let bi = b.idx();
        if ai == ROPE_ID {
            self.release_rope_pass(a);
            return self.take_rope_pass(b);
        }
        if bi == ROPE_ID {
            self.release_rope_pass(b);
            return self.take_rope_pass(a);
        }
        let dep = self.store.depth(ai).max(self.store.depth(bi)) + 1;
        let unf = self
            .store
            .unfolded_len(ai)
            .saturating_add(self.store.unfolded_len(bi))
            .min(UNF_CAP_U32);
        let lo = self.store.lo(ai).min(self.store.lo(bi));
        let ts = self.store.ts(ai).max(self.store.ts(bi) - self.store.sh(ai));
        let sh = self.store.sh(ai) + self.store.sh(bi);
        let oa = self.take_rope_pass(a);
        let ob = self.take_rope_pass(b);
        let hash = L1SlabStore::hash_cat(oa, ob);
        self.alloc_rope_interned(
            hash,
            RopeKind::Cat,
            false,
            dep,
            oa,
            ob,
            0,
            0,
            unf,
            lo,
            ts,
            sh,
        )
    }

    #[inline]
    fn match_universal_thompson(&self, a: u32, b: u32) -> Option<(bool, u32, i32, i32)> {
        let st = self.store;
        if st.kind(a) == RopeKind::Lift && st.kind(b) == RopeKind::BShift {
            let bm = st.m_or_d(b);
            let bk = st.bshift_k(b);
            let da = st.m_or_d(a);
            if bm == 0 && st.towards_b(b) && bk >= 1 && da >= bk {
                let inner = st.left(a);
                if st.lo(inner) >= 1 {
                    return Some((true, st.retain_rope(inner), da - bk, bk));
                }
            }
        }
        if st.kind(a) == RopeKind::BShift && st.kind(b) == RopeKind::Lift {
            let am = st.m_or_d(a);
            let ak = st.bshift_k(a);
            let db = st.m_or_d(b);
            if am == 0 && !st.towards_b(a) && ak >= 1 && db >= ak {
                let inner = st.left(b);
                if st.lo(inner) >= 1 {
                    return Some((false, st.retain_rope(inner), db - ak, ak));
                }
            }
        }
        None
    }

    #[inline]
    fn eff_depth(&self, mut r: u32) -> u32 {
        while matches!(self.store.kind(r), RopeKind::Rev | RopeKind::Lift) {
            r = self.store.left(r);
        }
        self.store.depth(r)
    }

    fn peel_cat(&mut self, r: u32) -> Option<(u32, u32)> {
        match self.store.kind(r) {
            RopeKind::Cat => Some((
                self.store.retain_rope(self.store.left(r)),
                self.store.retain_rope(self.store.right(r)),
            )),
            RopeKind::Rev => {
                let inner = self.store.left(r);
                if self.store.kind(inner) == RopeKind::Cat {
                    let l = self.mk_rev(PassIdx::Share(self.store.right(inner)));
                    let r2 = self.mk_rev(PassIdx::Share(self.store.left(inner)));
                    return Some((l, r2));
                }
                None
            }
            RopeKind::Lift => {
                let dm = self.store.m_or_d(r);
                let inner = self.store.left(r);
                if self.store.kind(inner) == RopeKind::Cat {
                    let l = self.mk_lift(PassIdx::Share(self.store.left(inner)), dm);
                    let r2 = self.mk_lift(PassIdx::Share(self.store.right(inner)), dm);
                    return Some((l, r2));
                }
                if self.store.kind(inner) == RopeKind::Rev {
                    let inn2 = self.store.left(inner);
                    if self.store.kind(inn2) == RopeKind::Cat {
                        let rr = self.mk_rev(PassIdx::Share(self.store.right(inn2)));
                        let rl = self.mk_rev(PassIdx::Share(self.store.left(inn2)));
                        let l = self.mk_lift(PassIdx::Move(rr), dm);
                        let r2 = self.mk_lift(PassIdx::Move(rl), dm);
                        return Some((l, r2));
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn split_linear(&mut self, r: u32) -> Option<(u32, u32)> {
        let d = self.eff_depth(r).max(1);
        if self.store.unfolded_len(r) > 4 * d {
            return None;
        }
        self.peel_cat(r)
    }

    #[inline]
    fn edge_bshift(&self, mut r: u32, mut want_right: bool) -> Option<(i32, i32, bool)> {
        let st = self.store;
        let mut lift_acc = 0i32;
        let mut rev_acc = false;
        for _ in 0..5 {
            match st.kind(r) {
                RopeKind::BShift => {
                    let m = st.m_or_d(r) + lift_acc;
                    let k = st.bshift_k(r);
                    let tb = if rev_acc { !st.towards_b(r) } else { st.towards_b(r) };
                    return Some((m, k, tb));
                }
                RopeKind::Lift => {
                    lift_acc += st.m_or_d(r);
                    r = st.left(r);
                }
                RopeKind::Rev => {
                    rev_acc = !rev_acc;
                    want_right = !want_right;
                    r = st.left(r);
                }
                RopeKind::Cat => {
                    r = if want_right { st.right(r) } else { st.left(r) };
                }
                _ => return None,
            }
        }
        None
    }

    #[inline]
    fn bshifts_interact(a: (i32, i32, bool), b: (i32, i32, bool)) -> bool {
        let (m1, _k1, tb1) = a;
        let (m2, k2, tb2) = b;
        if m1 == m2 {
            return true;
        }
        if !tb1 && !tb2 && m1 > m2 {
            return true;
        }
        if tb1 && tb2 && m1 >= m2 + k2 + 1 {
            return true;
        }
        if !tb1 && tb2 && m1 >= m2 + k2 + 1 {
            return true;
        }
        if tb1 && !tb2 && m1 >= m2 + 1 {
            return true;
        }
        false
    }

    #[inline]
    fn decompose_pow(&self, r: u32) -> (u32, u64) {
        if self.store.kind(r) == RopeKind::Pow {
            (self.store.left(r), self.store.pow_exp(r))
        } else {
            (r, 1)
        }
    }

    pub fn mk_cat(&mut self, a: PassIdx, b: PassIdx, cancel_depth: u8) -> u32 {
        let ai = a.idx();
        let bi = b.idx();
        if ai == ROPE_ID {
            self.release_rope_pass(a);
            return self.take_rope_pass(b);
        }
        if bi == ROPE_ID {
            self.release_rope_pass(b);
            return self.take_rope_pass(a);
        }
        self.stats.l1_steps += 1;
        self.stats.ctor_steps += 1;

        if self.is_mirror(ai, bi) {
            self.stats.mirror_cancels += 1;
            self.release_rope_pass(a);
            self.release_rope_pass(b);
            return ROPE_ID;
        }

        // Direct BShift · BShift merge, cancel, Thompson Forward Shifts
        if self.store.kind(ai) == RopeKind::BShift && self.store.kind(bi) == RopeKind::BShift {
            let (m1, k1, tb1) = (self.store.m_or_d(ai), self.store.bshift_k(ai), self.store.towards_b(ai));
            let (m2, k2, tb2) = (self.store.m_or_d(bi), self.store.bshift_k(bi), self.store.towards_b(bi));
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
                return ROPE_ID;
            }
            if !tb1 && !tb2 && m1 > m2 {
                self.stats.thompson_shifts += 1;
                self.release_rope_pass(a);
                let br = self.mk_bshift(m1 + k2, k1, false);
                return self.mk_cat_raw(b, PassIdx::Move(br));
            }
            if tb1 && tb2 && m1 >= m2 + k2 + 1 {
                self.stats.thompson_shifts += 1;
                self.release_rope_pass(a);
                let br = self.mk_bshift(m1 - k2, k1, true);
                return self.mk_cat_raw(b, PassIdx::Move(br));
            }
            if !tb1 && tb2 && m1 >= m2 + k2 + 1 {
                self.stats.thompson_shifts += 1;
                self.release_rope_pass(a);
                let br = self.mk_bshift(m1 - k2, k1, false);
                return self.mk_cat_raw(b, PassIdx::Move(br));
            }
            if tb1 && !tb2 && m1 >= m2 + 1 {
                self.stats.thompson_shifts += 1;
                self.release_rope_pass(a);
                let br = self.mk_bshift(m1 + k2, k1, true);
                return self.mk_cat_raw(b, PassIdx::Move(br));
            }
        }

        // Universal Thompson Forward/Backward Shift T1/T2
        if cancel_depth < 8 {
            if let Some((is_t1, inner, new_d, k)) = self.match_universal_thompson(ai, bi) {
                self.stats.thompson_shifts += 1;
                self.stats.thompson_lift_transports += 1;
                self.release_rope_pass(a);
                self.release_rope_pass(b);
                let shifted = self.mk_lift(PassIdx::Move(inner), new_d);
                let x0 = self.mk_bshift(0, k, is_t1);
                return if is_t1 {
                    self.mk_cat(PassIdx::Move(x0), PassIdx::Move(shifted), cancel_depth + 1)
                } else {
                    self.mk_cat(PassIdx::Move(shifted), PassIdx::Move(x0), cancel_depth + 1)
                };
            }
        }

        // Small local `Lift · BShift -> BShift · Lift`
        if self.store.kind(ai) == RopeKind::Lift
            && self.store.kind(bi) == RopeKind::BShift
            && self.store.unfolded_len(ai) <= 4
        {
            let d1 = self.store.m_or_d(ai);
            let (m2, k2, tb2) = (self.store.m_or_d(bi), self.store.bshift_k(bi), self.store.towards_b(bi));
            let new_d_opt = if !tb2 && d1 >= m2 + 1 {
                Some(d1 + k2)
            } else if tb2 && d1 >= m2 + k2 + 1 {
                Some(d1 - k2)
            } else {
                None
            };
            if let Some(new_d) = new_d_opt {
                let al = self.store.retain_rope(self.store.left(ai));
                self.stats.thompson_lift_transports += 1;
                self.release_rope_pass(a);
                let lifted = self.mk_lift(PassIdx::Move(al), new_d);
                return self.mk_cat(b, PassIdx::Move(lifted), cancel_depth + 1);
            }
        }

        // Small local `Lift · Lift` fusion
        if self.store.kind(ai) == RopeKind::Lift
            && self.store.kind(bi) == RopeKind::Lift
            && self.store.unfolded_len(ai) <= 4
            && self.store.unfolded_len(bi) <= 4
        {
            let al = self.store.retain_rope(self.store.left(ai));
            let d1 = self.store.m_or_d(ai);
            let bl = self.store.retain_rope(self.store.left(bi));
            let d2 = self.store.m_or_d(bi);
            self.stats.thompson_lift_transports += 1;
            self.release_rope_pass(a);
            self.release_rope_pass(b);
            if d1 == d2 {
                let inner = self.mk_cat(PassIdx::Move(al), PassIdx::Move(bl), cancel_depth + 1);
                return self.mk_lift(PassIdx::Move(inner), d1);
            }
            if d1 > d2 {
                let la = self.mk_lift(PassIdx::Move(al), d1 - d2);
                let inner = self.mk_cat(PassIdx::Move(la), PassIdx::Move(bl), cancel_depth + 1);
                return self.mk_lift(PassIdx::Move(inner), d2);
            }
            let lb = self.mk_lift(PassIdx::Move(bl), d2 - d1);
            let inner = self.mk_cat(PassIdx::Move(al), PassIdx::Move(lb), cancel_depth + 1);
            return self.mk_lift(PassIdx::Move(inner), d1);
        }

        // Pow folding & mirror cancel
        {
            let (ba, ea) = self.decompose_pow(ai);
            let (bb, eb) = self.decompose_pow(bi);
            if ba == bb {
                if let Some(ne) = ea.checked_add(eb) {
                    let base_c = self.store.retain_rope(ba);
                    self.release_rope_pass(a);
                    self.release_rope_pass(b);
                    return self.mk_pow(PassIdx::Move(base_c), ne);
                }
            } else if self.is_mirror(ba, bb) {
                self.stats.mirror_cancels += 1;
                if ea == eb {
                    self.release_rope_pass(a);
                    self.release_rope_pass(b);
                    return ROPE_ID;
                } else if ea > eb {
                    let base_c = self.store.retain_rope(ba);
                    self.release_rope_pass(a);
                    self.release_rope_pass(b);
                    return self.mk_pow(PassIdx::Move(base_c), ea - eb);
                } else {
                    let base_c = self.store.retain_rope(bb);
                    self.release_rope_pass(a);
                    self.release_rope_pass(b);
                    return self.mk_pow(PassIdx::Move(base_c), eb - ea);
                }
            }
        }

        // Boundary seam cancellation + Universal Thompson boundary peeling
        if cancel_depth < 8 {
            let pa = self.peel_cat(ai);
            let pb = self.peel_cat(bi);
            let small_seam = self.store.unfolded_len(ai) <= 4 && self.store.unfolded_len(bi) <= 4;
            let seam_interact = small_seam
                && match (self.edge_bshift(ai, true), self.edge_bshift(bi, false)) {
                    (Some(ra), Some(lb)) => Self::bshifts_interact(ra, lb),
                    _ => false,
                };
            let mut res: Option<u32> = None;

            if let Some((al, ar)) = pa {
                if self.is_mirror(ar, bi) {
                    self.stats.boundary_cancels += 1;
                    res = Some(self.store.retain_rope(al));
                } else if let Some((is_t1, inner, new_d, k)) = self.match_universal_thompson(ar, bi) {
                    self.stats.thompson_shifts += 1;
                    self.stats.boundary_cancels += 1;
                    let shifted = self.mk_lift(PassIdx::Move(inner), new_d);
                    let x0 = self.mk_bshift(0, k, is_t1);
                    let combined = if is_t1 {
                        let mid = self.mk_cat(PassIdx::Share(al), PassIdx::Move(x0), cancel_depth + 1);
                        self.mk_cat(PassIdx::Move(mid), PassIdx::Move(shifted), cancel_depth + 1)
                    } else {
                        let mid = self.mk_cat(PassIdx::Share(al), PassIdx::Move(shifted), cancel_depth + 1);
                        self.mk_cat(PassIdx::Move(mid), PassIdx::Move(x0), cancel_depth + 1)
                    };
                    res = Some(combined);
                } else if (self.store.kind(ar) == RopeKind::BShift
                    && self.store.kind(bi) == RopeKind::BShift
                    && self.store.m_or_d(ar) == self.store.m_or_d(bi))
                    || (seam_interact && self.store.kind(bi) == RopeKind::BShift)
                {
                    self.stats.boundary_cancels += 1;
                    let mid = self.mk_cat(PassIdx::Share(ar), PassIdx::Share(bi), cancel_depth + 1);
                    res = Some(self.mk_cat(PassIdx::Share(al), PassIdx::Move(mid), cancel_depth + 1));
                } else {
                    let (bar, ear) = self.decompose_pow(ar);
                    let (bb, eb) = self.decompose_pow(bi);
                    if bar == bb {
                        if let Some(ne) = ear.checked_add(eb) {
                            let pw = self.mk_pow(PassIdx::Share(bar), ne);
                            res = Some(self.mk_cat(PassIdx::Share(al), PassIdx::Move(pw), cancel_depth + 1));
                        }
                    } else if self.is_mirror(bar, bb) {
                        self.stats.boundary_cancels += 1;
                        if ear == eb {
                            res = Some(self.store.retain_rope(al));
                        } else {
                            let rem = if ear > eb {
                                self.mk_pow(PassIdx::Share(bar), ear - eb)
                            } else {
                                self.mk_pow(PassIdx::Share(bb), eb - ear)
                            };
                            res = Some(self.mk_cat(PassIdx::Share(al), PassIdx::Move(rem), cancel_depth + 1));
                        }
                    }
                }
            }

            if res.is_none() {
                if let Some((bl, br)) = pb {
                    if self.is_mirror(ai, bl) {
                        self.stats.boundary_cancels += 1;
                        res = Some(self.store.retain_rope(br));
                    } else if let Some((is_t1, inner, new_d, k)) = self.match_universal_thompson(ai, bl) {
                        self.stats.thompson_shifts += 1;
                        self.stats.boundary_cancels += 1;
                        let shifted = self.mk_lift(PassIdx::Move(inner), new_d);
                        let x0 = self.mk_bshift(0, k, is_t1);
                        let combined = if is_t1 {
                            let mid = self.mk_cat(PassIdx::Move(shifted), PassIdx::Share(br), cancel_depth + 1);
                            self.mk_cat(PassIdx::Move(x0), PassIdx::Move(mid), cancel_depth + 1)
                        } else {
                            let mid = self.mk_cat(PassIdx::Move(x0), PassIdx::Share(br), cancel_depth + 1);
                            self.mk_cat(PassIdx::Move(shifted), PassIdx::Move(mid), cancel_depth + 1)
                        };
                        res = Some(combined);
                    } else if (self.store.kind(ai) == RopeKind::BShift
                        && self.store.kind(bl) == RopeKind::BShift
                        && self.store.m_or_d(ai) == self.store.m_or_d(bl))
                        || (seam_interact && self.store.kind(ai) == RopeKind::BShift)
                    {
                        self.stats.boundary_cancels += 1;
                        let mid = self.mk_cat(PassIdx::Share(ai), PassIdx::Share(bl), cancel_depth + 1);
                        res = Some(self.mk_cat(PassIdx::Move(mid), PassIdx::Share(br), cancel_depth + 1));
                    } else {
                        let (ba, ea) = self.decompose_pow(ai);
                        let (bbl, ebl) = self.decompose_pow(bl);
                        if ba == bbl {
                            if let Some(ne) = ea.checked_add(ebl) {
                                let pw = self.mk_pow(PassIdx::Share(ba), ne);
                                res = Some(self.mk_cat(PassIdx::Move(pw), PassIdx::Share(br), cancel_depth + 1));
                            }
                        } else if self.is_mirror(ba, bbl) {
                            self.stats.boundary_cancels += 1;
                            if ea == ebl {
                                res = Some(self.store.retain_rope(br));
                            } else {
                                let rem = if ea > ebl {
                                    self.mk_pow(PassIdx::Share(ba), ea - ebl)
                                } else {
                                    self.mk_pow(PassIdx::Share(bbl), ebl - ea)
                                };
                                res = Some(self.mk_cat(PassIdx::Move(rem), PassIdx::Share(br), cancel_depth + 1));
                            }
                        }
                    }
                }
            }

            if res.is_none() {
                if let (Some((al, ar)), Some((bl, br))) = (pa, pb) {
                    if self.is_mirror(ar, bl) {
                        self.stats.boundary_cancels += 1;
                        res = Some(self.mk_cat(PassIdx::Share(al), PassIdx::Share(br), cancel_depth + 1));
                    } else if let Some((is_t1, inner, new_d, k)) = self.match_universal_thompson(ar, bl) {
                        self.stats.thompson_shifts += 1;
                        self.stats.boundary_cancels += 1;
                        let shifted = self.mk_lift(PassIdx::Move(inner), new_d);
                        let x0 = self.mk_bshift(0, k, is_t1);
                        let combined = if is_t1 {
                            let lhs = self.mk_cat(PassIdx::Share(al), PassIdx::Move(x0), cancel_depth + 1);
                            let rhs = self.mk_cat(PassIdx::Move(shifted), PassIdx::Share(br), cancel_depth + 1);
                            self.mk_cat(PassIdx::Move(lhs), PassIdx::Move(rhs), cancel_depth + 1)
                        } else {
                            let lhs = self.mk_cat(PassIdx::Share(al), PassIdx::Move(shifted), cancel_depth + 1);
                            let rhs = self.mk_cat(PassIdx::Move(x0), PassIdx::Share(br), cancel_depth + 1);
                            self.mk_cat(PassIdx::Move(lhs), PassIdx::Move(rhs), cancel_depth + 1)
                        };
                        res = Some(combined);
                    } else if (self.store.kind(ar) == RopeKind::BShift
                        && self.store.kind(bl) == RopeKind::BShift
                        && self.store.m_or_d(ar) == self.store.m_or_d(bl))
                        || seam_interact
                    {
                        self.stats.boundary_cancels += 1;
                        let mid = self.mk_cat(PassIdx::Share(ar), PassIdx::Share(bl), cancel_depth + 1);
                        let lhs = self.mk_cat(PassIdx::Share(al), PassIdx::Move(mid), cancel_depth + 1);
                        res = Some(self.mk_cat(PassIdx::Move(lhs), PassIdx::Share(br), cancel_depth + 1));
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
        if cancel_depth == 0 {
            let da = self.eff_depth(ai);
            let db = self.eff_depth(bi);
            if da > db + 1 {
                if let Some((al, ar)) = self.split_linear(ai) {
                    let nr = self.mk_cat(PassIdx::Move(ar), b, cancel_depth + 1);
                    if self.eff_depth(nr) > self.eff_depth(al) + 1 {
                        if let Some((nrl, nrr)) = self.split_linear(nr) {
                            let t = self.mk_cat_raw(PassIdx::Move(al), PassIdx::Move(nrl));
                            let res = self.mk_cat_raw(PassIdx::Move(t), PassIdx::Move(nrr));
                            self.emit_era_rope(nr);
                            self.release_rope_pass(a);
                            return res;
                        }
                    }
                    let res = self.mk_cat_raw(PassIdx::Move(al), PassIdx::Move(nr));
                    self.release_rope_pass(a);
                    return res;
                }
            }
            if db > da + 1 {
                if let Some((bl, br)) = self.split_linear(bi) {
                    let nl = self.mk_cat(a, PassIdx::Move(bl), cancel_depth + 1);
                    if self.eff_depth(nl) > self.eff_depth(br) + 1 {
                        if let Some((nll, nlr)) = self.split_linear(nl) {
                            let t = self.mk_cat_raw(PassIdx::Move(nlr), PassIdx::Move(br));
                            let res = self.mk_cat_raw(PassIdx::Move(nll), PassIdx::Move(t));
                            self.emit_era_rope(nl);
                            self.release_rope_pass(b);
                            return res;
                        }
                    }
                    let res = self.mk_cat_raw(PassIdx::Move(nl), PassIdx::Move(br));
                    self.release_rope_pass(b);
                    return res;
                }
            }
        }

        self.mk_cat_raw(a, b)
    }

    // =========================================================================
    // Zero-Heap Lock-Free Write-Once Interior Shortcut (`shortcut_idx: AtomicU32`)
    // =========================================================================

    fn fold_weighted_balanced(&mut self, pieces: &mut [u32]) -> u32 {
        let n = pieces.len();
        debug_assert!(n >= 1);
        if n == 1 {
            return pieces[0];
        }
        if n == 2 {
            return self.mk_cat_raw(PassIdx::Move(pieces[0]), PassIdx::Move(pieces[1]));
        }
        let mut tot_w: u128 = 0;
        for &p in pieces.iter() {
            tot_w += 1u128 << self.store.depth(p).min(60);
        }
        let half = tot_w / 2;
        let mut acc: u128 = 0;
        let mut split_idx = 1usize;
        for (i, &p) in pieces.iter().enumerate() {
            acc += 1u128 << self.store.depth(p).min(60);
            if acc >= half {
                split_idx = (i + 1).min(n - 1).max(1);
                break;
            }
        }
        let (left_sl, right_sl) = pieces.split_at_mut(split_idx);
        let l = self.fold_weighted_balanced(left_sl);
        let r = self.fold_weighted_balanced(right_sl);
        self.mk_cat_raw(PassIdx::Move(l), PassIdx::Move(r))
    }

    pub fn try_install_shortcut(&mut self, rope_idx: u32) {
        if rope_idx < 3 || self.store.kind(rope_idx) != RopeKind::Cat {
            return;
        }
        let c_depth = self.store.depth(rope_idx);
        if c_depth < SHORTCUT_MIN_DEPTH {
            return;
        }
        let slot = &self.store.ropes[rope_idx as usize];
        if slot.shortcut_idx.load(Ordering::Acquire) != 0 {
            return;
        }
        let dl0 = self.store.depth(self.store.left(rope_idx));
        let dr0 = self.store.depth(self.store.right(rope_idx));
        if !(dl0 > dr0 + 1 || dr0 > dl0 + 1) {
            let _ = slot
                .shortcut_idx
                .compare_exchange(0, 1, Ordering::AcqRel, Ordering::Acquire);
            return;
        }

        // Fixed-size stack buffers (ZERO heap allocations!)
        let mut left_buf = [0u32; SHORTCUT_PEEL_CAP + 2];
        let mut left_len = 0usize;
        let mut right_buf = [0u32; SHORTCUT_PEEL_CAP + 2];
        let mut right_len = 0usize;
        let mut cur = self.store.retain_rope(rope_idx);

        while left_len + right_len < SHORTCUT_PEEL_CAP {
            if self.store.kind(cur) != RopeKind::Cat {
                break;
            }
            if cur != rope_idx {
                let sc = self.store.ropes[cur as usize].shortcut_idx.load(Ordering::Acquire);
                if sc >= 2 {
                    let next_cur = self.store.retain_rope(sc - 2);
                    self.emit_era_rope(cur);
                    cur = next_cur;
                    continue;
                }
            }
            let l = self.store.left(cur);
            let r = self.store.right(cur);
            let dl = self.store.depth(l);
            let dr = self.store.depth(r);
            if dl > dr + 1 {
                let lc = self.store.retain_rope(l);
                let rc = self.store.retain_rope(r);
                self.emit_era_rope(cur);
                right_buf[right_len] = rc;
                right_len += 1;
                cur = lc;
            } else if dr > dl + 1 {
                let lc = self.store.retain_rope(l);
                let rc = self.store.retain_rope(r);
                self.emit_era_rope(cur);
                left_buf[left_len] = lc;
                left_len += 1;
                cur = rc;
            } else {
                break;
            }
        }

        left_buf[left_len] = cur;
        left_len += 1;
        while right_len > 0 {
            right_len -= 1;
            left_buf[left_len] = right_buf[right_len];
            left_len += 1;
        }

        if left_len < 2 {
            for &p in &left_buf[..left_len] {
                self.emit_era_rope(p);
            }
            let _ = slot
                .shortcut_idx
                .compare_exchange(0, 1, Ordering::AcqRel, Ordering::Acquire);
            return;
        }

        let cand = self.fold_weighted_balanced(&mut left_buf[..left_len]);
        if self.store.depth(cand) < c_depth && cand != rope_idx {
            if slot
                .shortcut_idx
                .compare_exchange(0, cand + 2, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
            {
                self.stats.shortcut_installs += 1;
            } else {
                self.emit_era_rope(cand);
            }
        } else {
            self.emit_era_rope(cand);
            let _ = slot
                .shortcut_idx
                .compare_exchange(0, 1, Ordering::AcqRel, Ordering::Acquire);
        }
    }

    // =========================================================================
    // Lock-Free `ZEntrySlot` Chain Lookup & CAS-Prepend Insert (ZERO RwLock!)
    // =========================================================================

    pub fn zentry_lookup(
        &mut self,
        rope_idx: u32,
        rev: bool,
        s: i32,
        stk: u32,
    ) -> Option<(i32, u32, u32, FlatLen)> {
        self.stats.l1_steps += 1;
        self.stats.memo_lookup_steps += 1;
        let mut cur = self.store.ropes[rope_idx as usize]
            .memo_head
            .load(Ordering::Acquire);
        if cur == 0 {
            return None;
        }
        let want_key = (s << 1) | (rev as i32);
        let stk_len = self.store.bits.length(stk);
        let stk_head64 = self.store.bits.head64(stk);

        while cur != 0 {
            let zs = &self.store.zentries.slots[cur as usize];
            if zs.s_in_rev.load(Ordering::Relaxed) == want_key {
                let fp = zs.full_pop_bit.load(Ordering::Relaxed);
                let fp_len = self.store.bits.length(fp);
                let matched_pos = if fp == BIT_EMPTY {
                    Some(FlatLen::ZERO)
                } else if stk_len >= fp_len {
                    let ph64 = zs.pop_head64.load(Ordering::Relaxed);
                    if fp_len.fits_u64() && fp_len.as_u64() <= 64 {
                        let l8 = fp_len.as_u64() as u8;
                        if ((stk_head64 ^ ph64) & mask_high_bits(l8)) == 0 {
                            Some(fp_len)
                        } else {
                            None
                        }
                    } else if stk_head64 == ph64
                        && self
                            .bits()
                            .transport_range_sync(fp, &FlatLen::ZERO, stk, &FlatLen::ZERO, &fp_len)
                    {
                        Some(fp_len)
                    } else {
                        None
                    }
                } else {
                    let missing = fp_len.sub_ref(&stk_len);
                    if self.store.bits.trail_ones(fp) >= missing
                        && (stk_len.is_zero()
                            || self.bits().transport_range_sync(
                                fp,
                                &FlatLen::ZERO,
                                stk,
                                &FlatLen::ZERO,
                                &stk_len,
                            ))
                    {
                        Some(stk_len)
                    } else {
                        None
                    }
                };
                if let Some(drop_pos) = matched_pos {
                    self.stats.memo_ztrie_hits += 1;
                    let s_out = zs.s_out.load(Ordering::Relaxed);
                    let push = self.store.bits.retain(zs.push_bit.load(Ordering::Relaxed));
                    let fp_ret = self.store.bits.retain(fp);
                    return Some((s_out, push, fp_ret, drop_pos));
                }
            }
            cur = zs.next_idx.load(Ordering::Relaxed);
        }
        None
    }

    pub fn zentry_insert(
        &mut self,
        rope_idx: u32,
        rev: bool,
        s: i32,
        full_pop: u32,
        s_out: i32,
        push: u32,
    ) {
        self.stats.l1_steps += 1;
        self.stats.memo_write_steps += 1;
        let want_key = (s << 1) | (rev as i32);
        let head_atom = &self.store.ropes[rope_idx as usize].memo_head;

        // Check duplicate / chain cap before allocating
        let mut cur = head_atom.load(Ordering::Acquire);
        let mut count = 0usize;
        while cur != 0 {
            let zs = &self.store.zentries.slots[cur as usize];
            if zs.s_in_rev.load(Ordering::Relaxed) == want_key
                && zs.full_pop_bit.load(Ordering::Relaxed) == full_pop
            {
                return;
            }
            count += 1;
            if count >= ZENTRY_MAX_CHAIN {
                return;
            }
            cur = zs.next_idx.load(Ordering::Relaxed);
        }

        let zidx = match self.store.zentries.alloc() {
            Some(i) => i,
            None => return,
        };
        let fp_ret = self.store.bits.retain(full_pop);
        let pu_ret = self.store.bits.retain(push);
        let fp_len = self.store.bits.length(fp_ret);
        let fp_len_u32 = if fp_len.fits_u64() && fp_len.as_u64() <= (u32::MAX as u64) {
            fp_len.as_u64() as u32
        } else {
            u32::MAX
        };
        let zs = &self.store.zentries.slots[zidx as usize];
        zs.s_in_rev.store(want_key, Ordering::Relaxed);
        zs.s_out.store(s_out, Ordering::Relaxed);
        zs.full_pop_bit.store(fp_ret, Ordering::Relaxed);
        zs.push_bit.store(pu_ret, Ordering::Relaxed);
        zs.pop_len_u32.store(fp_len_u32, Ordering::Relaxed);
        zs.pop_head64
            .store(self.store.bits.head64(fp_ret), Ordering::Relaxed);

        loop {
            let old = head_atom.load(Ordering::Acquire);
            zs.next_idx.store(old, Ordering::Relaxed);
            if head_atom
                .compare_exchange_weak(old, zidx, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
            {
                return;
            }
        }
    }

    pub fn compose_tuples(
        &mut self,
        t1: (i32, u32, u32, u32),
        t2: (i32, u32, u32, u32),
    ) -> (i32, u32, u32, u32) {
        let (_, p1, pop1, rem1) = t1;
        let (s2, p2, pop2, rem2) = t2;
        let l1 = self.store.bits.length(p1);
        let l2 = self.store.bits.length(pop2);
        if l2 <= l1 {
            let tot_push = if l2.is_zero() {
                if p2 == BIT_EMPTY {
                    p1
                } else if p1 == BIT_EMPTY {
                    p2
                } else {
                    self.bits().bit_cat(PassIdx::Move(p2), PassIdx::Move(p1))
                }
            } else if l2 == l1 {
                self.emit_era_bit(p1);
                p2
            } else {
                let dp = self.bits().bit_drop(PassIdx::Move(p1), &l2);
                if p2 == BIT_EMPTY {
                    dp
                } else {
                    self.bits().bit_cat(PassIdx::Move(p2), PassIdx::Move(dp))
                }
            };
            self.emit_era_bit(pop2);
            self.emit_era_bit(rem2);
            (s2, tot_push, pop1, rem1)
        } else {
            let tot_pop = if l1.is_zero() {
                if pop1 == BIT_EMPTY {
                    pop2
                } else {
                    self.bits().bit_cat(PassIdx::Move(pop1), PassIdx::Move(pop2))
                }
            } else {
                let dp = self.bits().bit_drop(PassIdx::Move(pop2), &l1);
                if pop1 == BIT_EMPTY {
                    dp
                } else {
                    self.bits().bit_cat(PassIdx::Move(pop1), PassIdx::Move(dp))
                }
            };
            self.emit_era_bit(p1);
            self.emit_era_bit(rem1);
            (s2, p2, tot_pop, rem2)
        }
    }
}

// =============================================================================
// Lock-Free Multi-Core / GPU-Warp Layer-1 Worker (`L1Worker`)
// =============================================================================

pub struct L1Worker<'a> {
    pub store: &'a L1SlabStore,
    pub stats: LocalL1Stats,
    pub era: FlatEraRing,
}

impl<'a> L1Worker<'a> {
    pub fn new(store: &'a L1SlabStore, era_cap: usize) -> Self {
        Self {
            store,
            stats: LocalL1Stats::default(),
            era: FlatEraRing::new(era_cap),
        }
    }

    #[inline(always)]
    pub fn ctx(&mut self) -> RopeCtx<'_> {
        RopeCtx::new(self.store, &mut self.stats, &mut self.era)
    }

    #[inline(always)]
    pub fn drain_era(&mut self) {
        self.store.drain_era(&mut self.era, &mut self.stats);
    }

    pub fn eval_point_sync(&mut self, rope: u32, s: i32, bits: u32) -> (i32, u32) {
        let stk = self.store.bits.retain(bits);
        let (s_out, push, pop, rem) = self.eval_bbox(rope, false, s, stk);
        let stripped = {
            let mut ctx = self.ctx();
            let cat_b = if rem == BIT_EMPTY {
                push
            } else if push == BIT_EMPTY {
                rem
            } else {
                ctx.bits().bit_cat(PassIdx::Move(push), PassIdx::Move(rem))
            };
            let st = ctx.bits().bit_strip_ones(PassIdx::Move(cat_b));
            ctx.emit_era_bit(pop);
            st
        };
        self.drain_era();
        (s_out, stripped)
    }

    pub fn eval_query_pair_post_stab(&mut self, p_ja: u32, p_b: u32) -> bool {
        let (s_a, b_a) = self.eval_base_mt(p_ja);
        let (s_b, b_b) = self.eval_base_mt(p_b);
        self.era.push_rope(p_ja);
        self.era.push_rope(p_b);

        self.stats.l1_steps += 2;
        self.stats.query_pair_steps += 2;
        let eq = if s_a != s_b || self.store.bits.length(b_a) != self.store.bits.length(b_b) {
            false
        } else if b_a == b_b {
            true
        } else if self.store.bits.h1(b_a) != self.store.bits.h1(b_b)
            || self.store.bits.h2(b_a) != self.store.bits.h2(b_b)
            || self.store.bits.head64(b_a) != self.store.bits.head64(b_b)
            || self.store.bits.lead_zeros(b_a) != self.store.bits.lead_zeros(b_b)
            || self.store.bits.trail_ones(b_a) != self.store.bits.trail_ones(b_b)
        {
            self.stats.transport_hash_rejects += 1;
            false
        } else {
            let lim = self.store.bits.length(b_a);
            self.ctx()
                .bits()
                .transport_range_sync(b_a, &FlatLen::ZERO, b_b, &FlatLen::ZERO, &lim)
        };
        self.era.push_bit(b_a);
        self.era.push_bit(b_b);
        self.drain_era();
        eq
    }

    pub fn eval_query_beta(&mut self, w_ab: u32) -> bool {
        self.stats.l1_steps += 1;
        self.stats.query_beta_steps += 1;
        if w_ab == ROPE_ID || self.store.lo(w_ab) > 0 {
            self.stats.beta_o1_skips += 1;
            self.era.push_rope(w_ab);
            self.drain_era();
            return true;
        }
        if self.store.ts(w_ab) == 0 {
            self.stats.beta_o1_skips += 1;
            let is_s0 = self.store.sh(w_ab) == 0;
            self.era.push_rope(w_ab);
            self.drain_era();
            return is_s0;
        }
        let (s_out, b_out) = self.eval_base_mt(w_ab);
        self.era.push_rope(w_ab);
        self.era.push_bit(b_out);
        self.stats.l1_steps += 1;
        self.stats.query_beta_steps += 1;
        self.drain_era();
        s_out == 0
    }

    /// Lock-free spin-coalesced `eval_base` using `L1RopeSlot.base_pt_idx: AtomicU32` (ZERO Mutex/Condvar!).
    pub fn eval_base_mt(&mut self, rope: u32) -> (i32, u32) {
        self.stats.l1_steps += 1;
        if rope == ROPE_ID {
            return (0, BIT_EMPTY);
        }
        if rope == ROPE_X0 {
            return (1, BIT_EMPTY);
        }
        if rope == ROPE_DEL0_FWD {
            return (0, BIT_ZERO);
        }
        let slot = &self.store.ropes[rope as usize];
        let mut st = slot.base_pt_idx.load(Ordering::Acquire);
        loop {
            if st >= 2 {
                self.stats.memo_base_hits += 1;
                let bp = &self.store.base_pts.slots[(st - 2) as usize];
                let s_c = bp.s_out.load(Ordering::Relaxed);
                let b_c = self.store.bits.retain(bp.bit_idx.load(Ordering::Relaxed));
                return (s_c, b_c);
            }
            if st == 0 {
                // Claim computation via CAS 0 -> 1 (lock-free coalescing!)
                match slot.base_pt_idx.compare_exchange(
                    0,
                    1,
                    Ordering::AcqRel,
                    Ordering::Acquire,
                ) {
                    Ok(_) => break,
                    Err(v) => st = v,
                }
            } else {
                // Another worker is computing this exact base_pt: brief spin-coalesce!
                self.stats.memo_base_coalesced += 1;
                let mut spins = 0u32;
                while st == 1 {
                    std::hint::spin_loop();
                    spins += 1;
                    if spins == 2048 {
                        std::thread::yield_now();
                        spins = 0;
                    }
                    st = slot.base_pt_idx.load(Ordering::Acquire);
                }
            }
        }

        self.stats.memo_misses += 1;
        let (s_out, push, pop, rem) = self.eval_bbox(rope, false, 0, BIT_EMPTY);
        self.stats.l1_steps += 1;
        self.stats.memo_write_steps += 1;
        let stripped = {
            let mut ctx = self.ctx();
            let cat_b = if rem == BIT_EMPTY {
                push
            } else if push == BIT_EMPTY {
                rem
            } else {
                ctx.bits().bit_cat(PassIdx::Move(push), PassIdx::Move(rem))
            };
            let st_b = ctx.bits().bit_strip_ones(PassIdx::Move(cat_b));
            ctx.emit_era_bit(pop);
            st_b
        };
        let slen = self.store.bits.length(stripped);
        if slen > self.stats.max_bit_len {
            self.stats.max_bit_len = slen;
        }
        if s_out > self.stats.max_slot {
            self.stats.max_slot = s_out;
        }
        let b_cached = self.store.bits.retain(stripped);
        let bp_idx = self.store.base_pts.alloc(s_out, b_cached);
        slot.base_pt_idx.store(bp_idx + 2, Ordering::Release);
        (s_out, stripped)
    }

    pub fn eval_bbox(
        &mut self,
        mut rope: u32,
        mut rev: bool,
        s: i32,
        stk: u32,
    ) -> (i32, u32, u32, u32) {
        if self.era.len() >= 1024 {
            self.drain_era();
        }
        loop {
            self.stats.l1_steps += 1;
            self.stats.bbox_steps += 1;
            match self.store.kind(rope) {
                RopeKind::Id => return (s, BIT_EMPTY, BIT_EMPTY, stk),
                RopeKind::Rev => {
                    rope = self.store.left(rope);
                    rev = !rev;
                    continue;
                }
                _ => {}
            }
            let (lo, ts, sh) = if rev {
                (
                    self.store.lo(rope),
                    self.store.ts(rope) + self.store.sh(rope),
                    -self.store.sh(rope),
                )
            } else {
                (self.store.lo(rope), self.store.ts(rope), self.store.sh(rope))
            };
            if s < lo || s >= ts {
                self.stats.bbox_skips += 1;
                let s_out = if s < lo { s } else { s + sh };
                return (s_out, BIT_EMPTY, BIT_EMPTY, stk);
            }
            let k = self.store.kind(rope);
            if k == RopeKind::Lift {
                let child = self.store.left(rope);
                let dm = self.store.m_or_d(rope);
                let (s1, p, pop, rem) = self.eval_bbox(child, rev, s - dm, stk);
                self.stats.l1_steps += 1;
                self.stats.bbox_steps += 1;
                return (s1 + dm, p, pop, rem);
            }
            if k == RopeKind::BShift {
                let m = self.store.m_or_d(rope);
                let bk = self.store.bshift_k(rope);
                let eff_bwd = if rev {
                    !self.store.towards_b(rope)
                } else {
                    self.store.towards_b(rope)
                };
                let r = s - m;
                if eff_bwd && r > 0 {
                    self.stats.l1_steps += 2;
                    self.stats.dpda_s1_steps += 1;
                    self.stats.dpda_s0_steps += 1;
                    let push = {
                        let mut ctx = self.ctx();
                        let zs = ctx.bits().mk_bit_zeros(&FlatLen::from_u64((bk - r) as u64));
                        ctx.bits().bit_cat(PassIdx::Move(zs), PassIdx::Share(BIT_ONE))
                    };
                    return (m, push, BIT_EMPTY, stk);
                }
                self.stats.l1_steps += 1;
                self.stats.dpda_s0_steps += 1;
                if eff_bwd {
                    let push = self.ctx().bits().mk_bit_zeros(&FlatLen::from_u64(bk as u64));
                    return (m, push, BIT_EMPTY, stk);
                }
                let lz = self.store.bits.lead_zeros(stk);
                let bk_u = FlatLen::from_u64(bk as u64);
                if lz >= bk_u {
                    let (pop, rem) = {
                        let mut ctx = self.ctx();
                        let pop = ctx.bits().mk_bit_zeros(&bk_u);
                        let rem = ctx.bits().bit_drop(PassIdx::Move(stk), &bk_u);
                        (pop, rem)
                    };
                    return (m, BIT_EMPTY, pop, rem);
                }
                self.stats.dpda_s1_steps += 1;
                let lz_i32 = lz.as_u64() as i32;
                let stk_len = self.store.bits.length(stk);
                let (pop, rem) = {
                    let mut ctx = self.ctx();
                    let zs = ctx.bits().mk_bit_zeros(&lz);
                    let pop = ctx.bits().bit_cat(PassIdx::Move(zs), PassIdx::Share(BIT_ONE));
                    let rem = if lz == stk_len {
                        ctx.emit_era_bit(stk);
                        BIT_EMPTY
                    } else {
                        let drop_n = lz.add_ref(&FlatLen::ONE);
                        ctx.bits().bit_drop(PassIdx::Move(stk), &drop_n)
                    };
                    (pop, rem)
                };
                return (m + bk - lz_i32, BIT_EMPTY, pop, rem);
            }

            // Lock-free write-once interior shortcut on deep imbalanced Cat!
            if k == RopeKind::Cat && self.store.depth(rope) >= SHORTCUT_MIN_DEPTH {
                let mut sc = self.store.ropes[rope as usize]
                    .shortcut_idx
                    .load(Ordering::Acquire);
                if sc == 0 {
                    self.ctx().try_install_shortcut(rope);
                    sc = self.store.ropes[rope as usize]
                        .shortcut_idx
                        .load(Ordering::Acquire);
                }
                if sc >= 2 {
                    self.stats.shortcut_hits += 1;
                    rope = sc - 2;
                    continue;
                }
            }

            // Lock-free ZEntry lookup
            if let Some((s_out, push, pop, drop_pos)) = self.ctx().zentry_lookup(rope, rev, s, stk) {
                let rem = self.ctx().bits().bit_drop(PassIdx::Move(stk), &drop_pos);
                return (s_out, push, pop, rem);
            }
            self.stats.memo_misses += 1;

            let res = if k == RopeKind::Pow {
                let base = self.store.left(rope);
                let exp = self.store.pow_exp(rope);
                self.eval_orb_jump(base, rev, exp, s, stk)
            } else {
                let (u1, r1, u2, r2) = if rev {
                    (self.store.right(rope), true, self.store.left(rope), true)
                } else {
                    (self.store.left(rope), false, self.store.right(rope), false)
                };
                let t1 = self.eval_bbox(u1, r1, s, stk);
                self.stats.l1_steps += 1;
                let stk1 = if t1.1 == BIT_EMPTY {
                    self.store.bits.retain(t1.3)
                } else if t1.3 == BIT_EMPTY {
                    self.store.bits.retain(t1.1)
                } else {
                    self.ctx()
                        .bits()
                        .bit_cat(PassIdx::Share(t1.1), PassIdx::Share(t1.3))
                };
                let t2 = self.eval_bbox(u2, r2, t1.0, stk1);
                self.stats.l1_steps += 1;
                self.ctx().compose_tuples(t1, t2)
            };

            self.ctx().zentry_insert(rope, rev, s, res.2, res.0, res.1);
            return res;
        }
    }

    fn eval_orb_jump(
        &mut self,
        base: u32,
        rev: bool,
        mut exp: u64,
        mut s: i32,
        stk: u32,
    ) -> (i32, u32, u32, u32) {
        loop {
            if self.era.len() >= 1024 {
                self.drain_era();
            }
            self.stats.l1_steps += 1;
            self.stats.orb_jump_steps += 1;
            if exp == 0 || base == ROPE_ID {
                return (s, BIT_EMPTY, BIT_EMPTY, stk);
            }
            if exp == 1 {
                return self.eval_bbox(base, rev, s, stk);
            }
            let (b_lo, b_ts, b_sh) = if rev {
                (
                    self.store.lo(base),
                    self.store.ts(base) + self.store.sh(base),
                    -self.store.sh(base),
                )
            } else {
                (self.store.lo(base), self.store.ts(base), self.store.sh(base))
            };
            if s < b_lo {
                self.stats.orb_jumps_fixed += 1;
                return (s, BIT_EMPTY, BIT_EMPTY, stk);
            }
            if s >= b_ts {
                self.stats.orb_jumps_shift += 1;
                if b_sh >= 0 {
                    let s_out = (s as i64 + (exp as i64) * (b_sh as i64)) as i32;
                    return (s_out, BIT_EMPTY, BIT_EMPTY, stk);
                }
                let steps_in_zone = ((s - b_ts) / (-b_sh) + 1) as u64;
                let t = exp.min(steps_in_zone);
                s += (t as i32) * b_sh;
                if t == exp {
                    return (s, BIT_EMPTY, BIT_EMPTY, stk);
                }
                exp -= t;
                continue;
            }
            let (s1, p1, pop1, rem1) = self.eval_bbox(base, rev, s, stk);
            self.stats.l1_steps += 1;
            self.stats.orb_jump_steps += 1;
            if s1 == s {
                let p1_len = self.store.bits.length(p1);
                let pop1_len = self.store.bits.length(pop1);
                if p1_len == pop1_len && self.ctx().bits().bit_eq_sync(p1, pop1) {
                    self.stats.orb_jumps_fixed += 1;
                    self.era.push_bit(p1);
                    let p_out = self.store.bits.retain(pop1);
                    return (s, p_out, pop1, rem1);
                }
                if pop1_len < p1_len && self.ctx().bits().bit_is_prefix_sync(pop1, p1) {
                    self.stats.orb_jumps_contract += 1;
                    let tot_push = {
                        let mut ctx = self.ctx();
                        let u = ctx.bits().bit_drop(PassIdx::Move(p1), &pop1_len);
                        let rep_u = ctx
                            .bits()
                            .mk_bit_repeat(PassIdx::Move(u), FlatLen::from_u64(exp));
                        ctx.bits().bit_cat(PassIdx::Share(pop1), PassIdx::Move(rep_u))
                    };
                    return (s, tot_push, pop1, rem1);
                }
                if p1_len < pop1_len && self.ctx().bits().bit_is_prefix_sync(p1, pop1) {
                    let u = self.ctx().bits().bit_drop(PassIdx::Share(pop1), &p1_len);
                    let ul = self.store.bits.length(u);
                    if self.store.bits.is_all_ones(u) && self.store.bits.is_all_ones(rem1) {
                        self.stats.orb_jumps_expand += 1;
                        let tot_pop = {
                            let mut ctx = self.ctx();
                            let rep_u = ctx
                                .bits()
                                .mk_bit_repeat(PassIdx::Move(u), FlatLen::from_u64(exp));
                            ctx.bits().bit_cat(PassIdx::Share(p1), PassIdx::Move(rep_u))
                        };
                        self.era.push_bit(pop1);
                        self.era.push_bit(rem1);
                        return (s, p1, tot_pop, BIT_EMPTY);
                    }
                    let max_m = FlatLen::from_u64(exp - 1);
                    let m = self
                        .ctx()
                        .bits()
                        .bit_count_prefix_repeats_sync(rem1, u, &max_m);
                    if !m.is_zero() {
                        self.stats.orb_jumps_expand += 1;
                        let t_jumped = FlatLen::ONE.add_ref(&m);
                        let (pop_t, rem_t) = {
                            let mut ctx = self.ctx();
                            let rep_u = ctx.bits().mk_bit_repeat(PassIdx::Move(u), t_jumped);
                            let pop_t = ctx
                                .bits()
                                .bit_cat(PassIdx::Share(p1), PassIdx::Move(rep_u));
                            let drop_n = m.mul_ref(&ul);
                            let rem_t = ctx.bits().bit_drop(PassIdx::Move(rem1), &drop_n);
                            (pop_t, rem_t)
                        };
                        self.era.push_bit(pop1);
                        let exp_len = FlatLen::from_u64(exp);
                        if t_jumped == exp_len {
                            return (s, p1, pop_t, rem_t);
                        }
                        let stk_next = self
                            .ctx()
                            .bits()
                            .bit_cat(PassIdx::Share(p1), PassIdx::Share(rem_t));
                        let t2 =
                            self.eval_orb_jump(base, rev, exp - t_jumped.as_u64(), s, stk_next);
                        self.stats.l1_steps += 1;
                        return self.ctx().compose_tuples((s, p1, pop_t, rem_t), t2);
                    }
                    self.era.push_bit(u);
                }
            }
            let stk1 = self
                .ctx()
                .bits()
                .bit_cat(PassIdx::Share(p1), PassIdx::Share(rem1));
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
        base: u32,
        rev: bool,
        exp: u64,
        s: i32,
        stk: u32,
    ) -> (i32, u32, u32, u32) {
        self.stats.orb_binary_splits += 1;
        if exp == 1 {
            return self.eval_bbox(base, rev, s, stk);
        }
        let half = exp >> 1;
        let t1 = self.eval_orb_jump(base, rev, half, s, stk);
        self.stats.l1_steps += 1;
        let stk1 = self
            .ctx()
            .bits()
            .bit_cat(PassIdx::Share(t1.1), PassIdx::Share(t1.3));
        let t2 = self.eval_orb_jump(base, rev, exp - half, t1.0, stk1);
        self.stats.l1_steps += 1;
        self.ctx().compose_tuples(t1, t2)
    }
}
