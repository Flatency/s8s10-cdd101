//! Flat-Slab Layer-1 Rope Algebra & Lock-Free Worker (`layer1.rs`) for `IN4IN-HW` (`in4in_gpu_slab_rs`).
//!
//! 100% Safe (`#![forbid(unsafe_code)]`), ZERO `Arc`, ZERO `Box`, ZERO `Mutex`, ZERO `RwLock`,
//! ZERO `Condvar`, ZERO `HashMap`, ZERO heap allocation after slab initialization!
//!
//! Fixed-Width GPU/ASIC-Friendly Slabs:
//! - `L1RopeSlot` (`#[repr(C)]`, EXACTLY 64 bytes = 1 cache line)
//! - `ZEntrySlot` (`#[repr(C)]`, EXACTLY 32 bytes = lock-free CAS-prepend Z-Trie memo chain)
//! - `BasePtSlot` (`#[repr(C)]`, EXACTLY 8 bytes = lock-free write-once coalesced base point)

use std::sync::atomic::{AtomicBool, AtomicI32, AtomicU32, AtomicU64, AtomicUsize, Ordering};
use std::time::Instant;

use crate::bigint::{mask_high_bits, mix64, FlatLen};
use crate::bits::{BitCtx, BitSlabStore, LocalL1Stats, PassIdx, BIT_EMPTY, BIT_ONE, BIT_ZERO};
use crate::slab::{
    CancelMemoVal, CtlBetaThreshTable, CtlCancelTable, CtlCoreJetTable, CtlLocalIdForwardTable,
    CtlMemoTable, CtlOrbitTable, CtlRevBasePtTable, CtlZMemoTable, FlatEraRing, MemoProbeMatch,
    SlabConfig, ERA_TAG_BIT, ERA_TAG_ROPE, FWD_KIND_LEFT_ID, MEMO_UNINTERNED,
};

pub const INF_I32: i32 = 1_000_000_000;
pub const UNF_CAP_U32: u32 = 1_000_000_000;
pub const SHORTCUT_MIN_DEPTH: u32 = 6;
const SHORTCUT_PEEL_CAP: usize = 32;
const ZENTRY_MAX_KEY_CHAIN: usize = 4096;
const ZLEAF_LZ_BUCKET: u32 = u32::MAX;

/// Track 33D `O(1)` leading-`0` affine skip metadata packed into spare bits of `64B` `L1RopeSlot`
/// (`(pop0 << 16) | push0`, `u32::MAX` = overflow/disabled).
pub const LEAD0_NONE: u32 = u32::MAX;

#[inline(always)]
pub const fn pack_lead0(pop0: u32, push0: u32) -> u32 {
    if pop0 >= 0xFFFF || push0 >= 0xFFFF {
        LEAD0_NONE
    } else {
        (pop0 << 16) | push0
    }
}

#[inline(always)]
pub const fn unpack_lead0(packed: u32) -> Option<(u32, u32)> {
    if packed == LEAD0_NONE {
        None
    } else {
        Some((packed >> 16, packed & 0xFFFF))
    }
}

/// Exact `O(1)` composition of left-boundary leading-`0` affine skips `(a1, b1) ∘ (a2, b2)`
/// (Track 33D machine-checked `composeLead0_fn_sound` / `composeLead0_rev_sound`).
#[inline(always)]
pub const fn compose_lead0(a1: u32, b1: u32, a2: u32, b2: u32) -> (u32, u32) {
    if a2 <= b1 {
        (a1, b2.saturating_add(b1 - a2))
    } else {
        (a1.saturating_add(a2 - b1), b2)
    }
}

/// Exact closed-form `O(1)` power of a leading-`0` affine skip `(a, b)^exp`.
#[inline(always)]
pub const fn pow_lead0(a: u32, b: u32, exp: u64) -> Option<(u32, u32)> {
    if exp == 0 {
        return Some((0, 0));
    }
    if a == b {
        return Some((a, b));
    }
    if b > a {
        let d = (b - a) as u64;
        if let Some(prod) = d.checked_mul(exp) {
            if let Some(tot) = (a as u64).checked_add(prod) {
                if tot < 0xFFFF {
                    return Some((a, tot as u32));
                }
            }
        }
        None
    } else {
        let d = (a - b) as u64;
        if let Some(prod) = d.checked_mul(exp) {
            if let Some(tot) = (b as u64).checked_add(prod) {
                if tot < 0xFFFF {
                    return Some((tot as u32, b));
                }
            }
        }
        None
    }
}

/// Immortal constant `RopeIdx` handles (ZERO atomics, ZERO slab allocations!).
pub const ROPE_ID: u32 = 0;
pub const ROPE_X0: u32 = 1; // BShift(0, 1, false)
pub const ROPE_DEL0_FWD: u32 = 2; // BShift(0, 1, true)

const ROPE_FLAG_TOWARDS_B: u32 = 1 << 4;
const ROPE_FLAG_HAS_POS: u32 = 1 << 5;
const ROPE_FLAG_HAS_NEG: u32 = 1 << 6;
const ROPE_POL_MASK: u32 = ROPE_FLAG_HAS_POS | ROPE_FLAG_HAS_NEG;
const ROPE_FLAG_STRIP_OFF: u32 = 1 << 7;
/// Bit 31 of `L1RopeSlot.kind_depth`: set iff `sh` saturated/clamped (preserves 64B slot width!).
const ROPE_FLAG_SH_CLAMPED: u32 = 1 << 31;
/// Bits 8..31 of `L1RopeSlot.kind_depth`: 23-bit DAG depth (up to 8,388,607).
const ROPE_DEPTH_MASK: u32 = 0x007F_FFFF;

// =============================================================================
// Track 35I Exact `DyadInt` Image-Interval Enclosure (100% Sound for ALL of F!)
// =============================================================================

/// Exact totally-ordered endpoint in `[0, +∞]` for `CanonPoint ≃ D_{>0}`:
/// `0 < ... < 2^{-2} < 2^{-1} < 1 < 2 < ... < +∞`.
/// `SubUnit(q)` represents `2^{-q}` for strictly positive `q >= 1` (`Int(1)` is `1`).
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum DyadEnd {
    Zero,
    SubUnit(u32),
    Int(i64),
    PosInf,
}

impl Ord for DyadEnd {
    #[inline]
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        use core::cmp::Ordering;
        match (*self, *other) {
            (DyadEnd::Zero, DyadEnd::Zero) => Ordering::Equal,
            (DyadEnd::Zero, _) => Ordering::Less,
            (_, DyadEnd::Zero) => Ordering::Greater,
            (DyadEnd::PosInf, DyadEnd::PosInf) => Ordering::Equal,
            (DyadEnd::PosInf, _) => Ordering::Greater,
            (_, DyadEnd::PosInf) => Ordering::Less,
            (DyadEnd::SubUnit(q1), DyadEnd::SubUnit(q2)) => q2.cmp(&q1),
            (DyadEnd::SubUnit(_), DyadEnd::Int(_)) => Ordering::Less,
            (DyadEnd::Int(_), DyadEnd::SubUnit(_)) => Ordering::Greater,
            (DyadEnd::Int(n1), DyadEnd::Int(n2)) => n1.cmp(&n2),
        }
    }
}

impl PartialOrd for DyadEnd {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// Exact sound `DyadInt` enclosure for a point `x ∈ (0, ∞)` (Track 35I).
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct DyadBound {
    pub lo: DyadEnd,
    pub lo_open: bool,
    pub hi: DyadEnd,
    pub hi_open: bool,
}

impl DyadBound {
    #[inline(always)]
    pub const fn point(e: DyadEnd) -> Self {
        Self {
            lo: e,
            lo_open: false,
            hi: e,
            hi_open: false,
        }
    }

    #[inline(always)]
    pub const fn all_pos() -> Self {
        Self {
            lo: DyadEnd::Zero,
            lo_open: true,
            hi: DyadEnd::PosInf,
            hi_open: true,
        }
    }

    #[inline(always)]
    pub fn exact_point(&self) -> Option<DyadEnd> {
        if !self.lo_open && !self.hi_open && self.lo == self.hi {
            Some(self.lo)
        } else {
            None
        }
    }

    /// Track 35I `early_beta_threshold_cert`:
    /// `(0, 1]` => `slot == 0` (`Some(true)`), `(1, ∞)` => `slot >= 1` (`Some(false)`).
    #[inline(always)]
    pub fn beta_decision(&self) -> Option<bool> {
        let one = DyadEnd::Int(1);
        if self.hi <= one {
            Some(true)
        } else if self.lo > one || (self.lo == one && self.lo_open) {
            Some(false)
        } else {
            None
        }
    }

    /// Tests whether `1` is proven equal to (`Some(true)`) or strictly outside (`Some(false)`) this bound.
    #[inline(always)]
    pub fn eq_one_decision(&self) -> Option<bool> {
        let one = DyadEnd::Int(1);
        if !self.lo_open && !self.hi_open && self.lo == one && self.hi == one {
            Some(true)
        } else if self.hi < one
            || (self.hi == one && self.hi_open)
            || self.lo > one
            || (self.lo == one && self.lo_open)
        {
            Some(false)
        } else {
            None
        }
    }

    /// Track 35I `early_comm_disjoint_image_cert`: returns `true` iff `self ∩ other == ∅`.
    #[inline(always)]
    pub fn disjoint(&self, other: &Self) -> bool {
        self.hi < other.lo
            || (self.hi == other.lo && (self.hi_open || other.lo_open))
            || other.hi < self.lo
            || (other.hi == self.lo && (other.hi_open || self.lo_open))
    }

    /// Three-way exact/disjoint comparison for `v0.8.0` directed group keys (`Less`/`Equal`/`Greater`).
    #[inline(always)]
    pub fn cmp_disjoint(&self, other: &Self) -> Option<core::cmp::Ordering> {
        use core::cmp::Ordering;
        if self.hi < other.lo || (self.hi == other.lo && (self.hi_open || other.lo_open)) {
            Some(Ordering::Less)
        } else if other.hi < self.lo || (other.hi == self.lo && (other.hi_open || self.lo_open)) {
            Some(Ordering::Greater)
        } else if let (Some(ea), Some(eb)) = (self.exact_point(), other.exact_point()) {
            Some(ea.cmp(&eb))
        } else {
            None
        }
    }

    /// Three-way comparison against canonical base point `1`.
    #[inline(always)]
    pub fn cmp_one(&self) -> Option<core::cmp::Ordering> {
        self.cmp_disjoint(&Self::point(DyadEnd::Int(1)))
    }

    /// Sound intersection of two enclosures of the same exact point.
    #[inline]
    pub fn intersect(self, other: Self) -> Self {
        let (lo, lo_open) = match self.lo.cmp(&other.lo) {
            core::cmp::Ordering::Greater => (self.lo, self.lo_open),
            core::cmp::Ordering::Less => (other.lo, other.lo_open),
            core::cmp::Ordering::Equal => (self.lo, self.lo_open || other.lo_open),
        };
        let (hi, hi_open) = match self.hi.cmp(&other.hi) {
            core::cmp::Ordering::Less => (self.hi, self.hi_open),
            core::cmp::Ordering::Greater => (other.hi, other.hi_open),
            core::cmp::Ordering::Equal => (self.hi, self.hi_open || other.hi_open),
        };
        if lo > hi || (lo == hi && (lo_open || hi_open)) {
            self
        } else {
            Self {
                lo,
                lo_open,
                hi,
                hi_open,
            }
        }
    }
}

// =============================================================================
// v0.8.0 `Cut64` (`L1B`): Zero-Allocation 64-Bit Register Exact + Sound Interval Cut
// =============================================================================

/// Exact up-to-64-bit dyadic point + 100%-sound monotone interval enclosure in `(0, +∞)`:
///   - Lower endpoint: `L = lo_s + lo_b * 2^{-64}` (`lo_b · 0^∞`), invariant `x >= L`.
///   - Upper endpoint: `H = hi_s + (hi_b + 1) * 2^{-64}` (`hi_b · 1^∞`), invariant `x <= H`.
///   - Exact point iff `L == H`, i.e., `(lo_s, lo_b) == hi_next(hi_s, hi_b)`!
/// Zero heap allocations, zero `BitSlab`/`ZEntry`/`BasePtSlab` touches, 100% sound for ALL of `F`!
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct Cut64 {
    pub lo_s: i32,
    pub lo_b: u64,
    pub hi_s: i32,
    pub hi_b: u64,
}

impl Cut64 {
    /// Exact canonical origin `o = 1 = (0, 1^∞)`: `L = (1, 0) = 1`, `H = (0, u64::MAX) = 1`.
    pub const ONE: Self = Self {
        lo_s: 1,
        lo_b: 0,
        hi_s: 0,
        hi_b: u64::MAX,
    };

    #[inline(always)]
    pub const fn hi_next(&self) -> (i32, u64) {
        if self.hi_b == u64::MAX {
            (self.hi_s.saturating_add(1), 0)
        } else {
            (self.hi_s, self.hi_b + 1)
        }
    }

    #[inline(always)]
    pub const fn is_exact(&self) -> bool {
        let (ns, nb) = self.hi_next();
        self.lo_s == ns && self.lo_b == nb
    }

    #[inline(always)]
    pub const fn exact_int(n: i32) -> Self {
        // Real value `n >= 1`: L = (n, 0), H = (n - 1, u64::MAX).
        Self {
            lo_s: n,
            lo_b: 0,
            hi_s: n - 1,
            hi_b: u64::MAX,
        }
    }

    #[inline(always)]
    pub fn cmp_disjoint(&self, other: &Self) -> Option<core::cmp::Ordering> {
        use core::cmp::Ordering;
        let la = (self.lo_s, self.lo_b);
        let ha = self.hi_next();
        let lb = (other.lo_s, other.lo_b);
        let hb = other.hi_next();
        if la == ha && lb == hb {
            Some(la.cmp(&lb))
        } else if la > hb {
            Some(Ordering::Greater)
        } else if lb > ha {
            Some(Ordering::Less)
        } else {
            None
        }
    }

    #[inline(always)]
    pub fn cmp_one(&self) -> Option<core::cmp::Ordering> {
        self.cmp_disjoint(&Self::ONE)
    }

    #[inline(always)]
    fn apply_bshift_lo(s: i32, b: u64, m: i32, k: i32, tb: bool) -> Option<(i32, u64)> {
        if s < m || k <= 0 {
            return Some((s, b));
        }
        if !tb {
            // x_m^{+k}
            if s > m {
                return Some((s.checked_add(k)?, b));
            }
            // s == m
            if b == 0 {
                return Some((m, 0));
            }
            let lz = b.leading_zeros() as i32; // 0..=63
            if k <= lz {
                Some((m, b << (k as u32)))
            } else {
                let ns = m.checked_add(k - lz)?;
                let nb = if lz == 63 { 0 } else { b << ((lz + 1) as u32) };
                Some((ns, nb))
            }
        } else {
            // x_m^{-k}
            if s > m.checked_add(k)? {
                return Some((s - k, b));
            }
            if s == m {
                let nb = if k >= 64 { 0 } else { b >> (k as u32) };
                return Some((m, nb));
            }
            // m + 1 <= s <= m + k
            let v = (1u64 << 63) | (b >> 1);
            let r = (m + k - s) as u32;
            let nb = if r >= 64 { 0 } else { v >> r };
            Some((m, nb))
        }
    }

    #[inline(always)]
    fn apply_bshift_hi(s: i32, b: u64, m: i32, k: i32, tb: bool) -> Option<(i32, u64)> {
        if s < m || k <= 0 {
            return Some((s, b));
        }
        if !tb {
            // x_m^{+k}
            if s > m {
                return Some((s.checked_add(k)?, b));
            }
            // s == m
            if b == 0 {
                return if k < 64 {
                    Some((m, (1u64 << (k as u32)) - 1))
                } else {
                    Some((m.checked_add(k - 64)?, u64::MAX))
                };
            }
            let lz = b.leading_zeros() as i32; // 0..=63
            if k <= lz {
                let sh = k as u32;
                let nb = (b << sh) | ((1u64 << sh) - 1);
                Some((m, nb))
            } else {
                let sh = lz as u32;
                let v = if sh == 0 {
                    b
                } else {
                    (b << sh) | ((1u64 << sh) - 1)
                };
                let ns = m.checked_add(k - lz)?;
                let nb = (v << 1) | 1;
                Some((ns, nb))
            }
        } else {
            // x_m^{-k}
            if s > m.checked_add(k)? {
                return Some((s - k, b));
            }
            if s == m {
                let nb = if k >= 64 { 0 } else { b >> (k as u32) };
                return Some((m, nb));
            }
            // m + 1 <= s <= m + k
            let v = (1u64 << 63) | (b >> 1);
            let r = (m + k - s) as u32;
            let nb = if r >= 64 { 0 } else { v >> r };
            Some((m, nb))
        }
    }

    #[inline(always)]
    pub fn apply_bshift(self, m: i32, k: i32, tb: bool) -> Option<Self> {
        let (lo_s, lo_b) = Self::apply_bshift_lo(self.lo_s, self.lo_b, m, k, tb)?;
        let (hi_s, hi_b) = Self::apply_bshift_hi(self.hi_s, self.hi_b, m, k, tb)?;
        Some(Self {
            lo_s,
            lo_b,
            hi_s,
            hi_b,
        })
    }

    #[inline(always)]
    pub fn shift_slots(self, delta: i32) -> Option<Self> {
        let lo_s = self.lo_s.checked_add(delta)?;
        let hi_s = self.hi_s.checked_add(delta)?;
        if lo_s < 0 || hi_s < 0 {
            return None;
        }
        Some(Self {
            lo_s,
            lo_b: self.lo_b,
            hi_s,
            hi_b: self.hi_b,
        })
    }
}

pub const DEFAULT_LCP_SCRATCH_CAP: usize = 8192;
const LCP_ACTIVE_PROBE_STEPS: usize = 256;
const LCP_CANCEL_MAX_STEPS: usize = 131_072;
const LCP_POW_UNROLL_CAP: u64 = 8;
const LCP_EXP_BIT_DISENGAGE_BITS: u32 = 24;

/// Runtime control for free-group boundary-LCP fusion (`Lazy` is the default flagship mode).
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
#[repr(u32)]
pub enum LcpMode {
    Off = 0,
    Lazy = 1,
    Always = 2,
}

/// Zero-heap flat `u32`-indexed stack item for unlimited-depth free-group boundary-LCP & conj-pow.
#[derive(Copy, Clone, Debug)]
pub enum LcpItem {
    Node {
        idx: u32,
        rev: bool,
        lift_d: i32,
        rep: u64,
    },
    BShift {
        m: i32,
        k: i32,
        tb: bool,
    },
}

/// Fixed-capacity preallocated scratch buffers for zero-runtime-heap-growth LCP & conj-pow walks.
pub struct LcpScratch {
    pub ls: Vec<LcpItem>,
    pub rs: Vec<LcpItem>,
    pub out_l: Vec<LcpItem>,
    pub out_r: Vec<LcpItem>,
    pub conj_u: Vec<LcpItem>,
    pub in_use: bool,
}

impl LcpScratch {
    pub fn new(cap: usize) -> Self {
        let cap = cap.max(256);
        Self {
            ls: Vec::with_capacity(cap),
            rs: Vec::with_capacity(cap),
            out_l: Vec::with_capacity(cap),
            out_r: Vec::with_capacity(cap),
            conj_u: Vec::with_capacity(cap),
            in_use: false,
        }
    }

    #[inline]
    pub fn reset(&mut self) {
        self.ls.clear();
        self.rs.clear();
        self.out_l.clear();
        self.out_r.clear();
        self.conj_u.clear();
        self.in_use = false;
    }

    #[inline]
    pub fn capacity_sum(&self) -> usize {
        self.ls.capacity()
            + self.rs.capacity()
            + self.out_l.capacity()
            + self.out_r.capacity()
            + self.conj_u.capacity()
    }
}

#[inline(always)]
fn push_bounded(buf: &mut Vec<LcpItem>, item: LcpItem) -> bool {
    if buf.len() >= buf.capacity() {
        return false;
    }
    buf.push(item);
    true
}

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
    /// `m` for `BShift`, `d` for `Lift`, or packed `v0.5.0` leading-`0` skip `(pop0 << 16) | push0` for `Cat`/`Rev`/`Pow`.
    pub m_or_d: AtomicI32,
    /// `k` for `BShift`, `exp as u32` for `Pow`, or packed `v0.5.0` leading-`0` skip for `Lift`.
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
    pub key_next_idx: AtomicU32,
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
            key_next_idx: AtomicU32::new(0),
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
    single_thread: AtomicBool,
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
            single_thread: AtomicBool::new(false),
        }
    }

    #[inline(always)]
    pub fn set_single_thread(&self, enable: bool) {
        self.single_thread.store(enable, Ordering::Release);
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.slots.capacity()
    }

    pub fn reset_if_empty(&self) {
        debug_assert_eq!(self.live.load(Ordering::Relaxed), 0);
        self.free_head.store(0, Ordering::Relaxed);
        self.bump.store(1, Ordering::Relaxed);
        self.peak.store(0, Ordering::Relaxed);
    }

    pub fn try_alloc(&self, s_out: i32, bit_idx: u32) -> Option<u32> {
        let cap = self.slots.len() as u32;
        if self.single_thread.load(Ordering::Relaxed) {
            let head = self.free_head.load(Ordering::Relaxed);
            let cur = head as u32;
            let idx = if cur == 0 {
                let cur_b = self.bump.load(Ordering::Relaxed);
                if cur_b >= cap {
                    return None;
                }
                self.bump.store(cur_b + 1, Ordering::Relaxed);
                cur_b
            } else {
                let tag = (head >> 32) as u32;
                let next = self.slots[cur as usize].bit_idx.load(Ordering::Relaxed);
                let nh = ((tag.wrapping_add(1) as u64) << 32) | (next as u64);
                self.free_head.store(nh, Ordering::Relaxed);
                cur
            };
            self.slots[idx as usize].s_out.store(s_out, Ordering::Relaxed);
            self.slots[idx as usize].bit_idx.store(bit_idx, Ordering::Relaxed);
            let lv = self.live.load(Ordering::Relaxed) + 1;
            self.live.store(lv, Ordering::Relaxed);
            if lv > self.peak.load(Ordering::Relaxed) {
                self.peak.store(lv, Ordering::Relaxed);
            }
            return Some(idx);
        }
        let idx = loop {
            let head = self.free_head.load(Ordering::Acquire);
            let cur = head as u32;
            if cur == 0 {
                let mut cur_b = self.bump.load(Ordering::Relaxed);
                loop {
                    if cur_b >= cap {
                        return None;
                    }
                    match self.bump.compare_exchange_weak(
                        cur_b,
                        cur_b + 1,
                        Ordering::Relaxed,
                        Ordering::Relaxed,
                    ) {
                        Ok(_) => break,
                        Err(x) => cur_b = x,
                    }
                }
                break cur_b;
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
        Some(idx)
    }

    pub fn alloc(&self, s_out: i32, bit_idx: u32) -> u32 {
        self.try_alloc(s_out, bit_idx).unwrap_or_else(|| {
            panic!("BasePtSlab exhausted (cap={})", self.slots.len())
        })
    }

    pub fn free(&self, idx: u32) {
        debug_assert!(idx != 0);
        if self.single_thread.load(Ordering::Relaxed) {
            self.live.store(self.live.load(Ordering::Relaxed) - 1, Ordering::Relaxed);
            let head = self.free_head.load(Ordering::Relaxed);
            let old = head as u32;
            let tag = (head >> 32) as u32;
            self.slots[idx as usize].bit_idx.store(old, Ordering::Relaxed);
            let nh = ((tag.wrapping_add(1) as u64) << 32) | (idx as u64);
            self.free_head.store(nh, Ordering::Relaxed);
            return;
        }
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
    single_thread: AtomicBool,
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
            single_thread: AtomicBool::new(false),
        }
    }

    #[inline(always)]
    pub fn set_single_thread(&self, enable: bool) {
        self.single_thread.store(enable, Ordering::Release);
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.slots.capacity()
    }

    pub fn reset_if_empty(&self) {
        debug_assert_eq!(self.live.load(Ordering::Relaxed), 0);
        self.free_head.store(0, Ordering::Relaxed);
        self.bump.store(1, Ordering::Relaxed);
        self.peak.store(0, Ordering::Relaxed);
    }

    pub fn alloc(&self) -> Option<u32> {
        if self.single_thread.load(Ordering::Relaxed) {
            let head = self.free_head.load(Ordering::Relaxed);
            let cur = head as u32;
            let idx = if cur == 0 {
                let fresh = self.bump.load(Ordering::Relaxed);
                if (fresh as usize) >= self.slots.len() {
                    return None;
                }
                self.bump.store(fresh + 1, Ordering::Relaxed);
                fresh
            } else {
                let tag = (head >> 32) as u32;
                let next = self.slots[cur as usize].next_idx.load(Ordering::Relaxed);
                let nh = ((tag.wrapping_add(1) as u64) << 32) | (next as u64);
                self.free_head.store(nh, Ordering::Relaxed);
                cur
            };
            let lv = self.live.load(Ordering::Relaxed) + 1;
            self.live.store(lv, Ordering::Relaxed);
            if lv > self.peak.load(Ordering::Relaxed) {
                self.peak.store(lv, Ordering::Relaxed);
            }
            return Some(idx);
        }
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
        if self.single_thread.load(Ordering::Relaxed) {
            self.live.store(self.live.load(Ordering::Relaxed) - 1, Ordering::Relaxed);
            let head = self.free_head.load(Ordering::Relaxed);
            let old = head as u32;
            let tag = (head >> 32) as u32;
            self.slots[idx as usize].next_idx.store(old, Ordering::Relaxed);
            let nh = ((tag.wrapping_add(1) as u64) << 32) | (idx as u64);
            self.free_head.store(nh, Ordering::Relaxed);
            return;
        }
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

#[repr(align(64))]
struct CachePadded<T>(T);

pub struct L1SlabStore {
    pub ropes: Vec<L1RopeSlot>,
    pub rope_uids: Vec<AtomicU64>,
    pub rope_memo: CtlMemoTable,
    pub zmemo: CtlZMemoTable,
    pub cancel_memo: CtlCancelTable,
    pub orbit_memo: CtlOrbitTable,
    pub core_jet_memo: CtlCoreJetTable,
    pub beta_thresh_memo: CtlBetaThreshTable,
    pub rev_base_pt_memo: CtlRevBasePtTable,
    pub local_id_fwd_memo: CtlLocalIdForwardTable,
    pub base_pts: BasePtSlab,
    pub zentries: ZEntrySlab,
    pub bits: BitSlabStore,
    rope_free_head: CachePadded<AtomicU64>,
    rope_bump: CachePadded<AtomicU32>,
    next_rope_uid: AtomicU64,
    pub rope_allocated: AtomicU64,
    pub rope_reclaimed: AtomicU64,
    pub rope_live: AtomicUsize,
    pub rope_peak: AtomicUsize,
    pub lcp_mode: AtomicU32,
    pub deep_lcp_active: AtomicBool,
    pub exp_bit_regime: AtomicBool,
    pub single_thread: AtomicBool,
}

impl L1SlabStore {
    pub fn new(cfg: SlabConfig) -> Self {
        let rcap = cfg.rope_cap.max(256);
        let mut ropes = Vec::with_capacity(rcap);
        let mut rope_uids = Vec::with_capacity(rcap);
        for i in 0..rcap {
            ropes.push(L1RopeSlot::new_empty());
            rope_uids.push(AtomicU64::new(if i < 3 { i as u64 } else { 0 }));
        }

        // Pre-populate immortal constant slots:
        // ROPE_X0 = 1: BShift(m=0, k=1, towards_b=false) -> lo=0, ts=1, sh=+1, HAS_POS
        {
            let s = &ropes[ROPE_X0 as usize];
            s.kind_depth.store(
                (RopeKind::BShift as u32) | ROPE_FLAG_HAS_POS | (1u32 << 8),
                Ordering::Relaxed,
            );
            s.m_or_d.store(0, Ordering::Relaxed);
            s.k_or_exp_lo.store(1, Ordering::Relaxed);
            s.exp_hi_or_unf.store(1, Ordering::Relaxed);
            s.lo.store(0, Ordering::Relaxed);
            s.ts.store(1, Ordering::Relaxed);
            s.sh.store(1, Ordering::Relaxed);
            s.rc.store(u32::MAX / 2, Ordering::Relaxed);
            s.hash.store(Self::hash_bshift(0, 1, false), Ordering::Relaxed);
        }
        // ROPE_DEL0_FWD = 2: BShift(m=0, k=1, towards_b=true) -> lo=0, ts=2, sh=-1, HAS_NEG
        {
            let s = &ropes[ROPE_DEL0_FWD as usize];
            s.kind_depth.store(
                (RopeKind::BShift as u32) | ROPE_FLAG_TOWARDS_B | ROPE_FLAG_HAS_NEG | (1u32 << 8),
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

        let cancel_cap = (cfg.rope_cap / 16).clamp(1024, 16_384);
        let orbit_cap = (cfg.zentry_cap / 16).clamp(4096, 65_536);
        let core_jet_cap = (cfg.zentry_cap / 16).clamp(4096, 65_536);
        let beta_thresh_cap = (cfg.rope_cap / 8).clamp(4096, 65_536);
        let rev_base_pt_cap = (cfg.rope_cap / 8).clamp(4096, 65_536);
        let local_id_fwd_cap = (cfg.zentry_cap / 8).clamp(4096, 131_072);
        Self {
            ropes,
            rope_uids,
            rope_memo: CtlMemoTable::new(cfg.rope_memo_cap),
            zmemo: CtlZMemoTable::new(cfg.zmemo_cap),
            cancel_memo: CtlCancelTable::new(cancel_cap),
            orbit_memo: CtlOrbitTable::new(orbit_cap),
            core_jet_memo: CtlCoreJetTable::new(core_jet_cap),
            beta_thresh_memo: CtlBetaThreshTable::new(beta_thresh_cap),
            rev_base_pt_memo: CtlRevBasePtTable::new(rev_base_pt_cap),
            local_id_fwd_memo: CtlLocalIdForwardTable::new(local_id_fwd_cap),
            base_pts: BasePtSlab::new(cfg.base_pt_cap),
            zentries: ZEntrySlab::new(cfg.zentry_cap),
            bits: BitSlabStore::new(
                cfg.bit_cap,
                cfg.big_limb_cap,
                cfg.bit_memo_cap,
                cfg.trans_cap,
                cfg.drop_cache_cap,
            ),
            rope_free_head: CachePadded(AtomicU64::new(0)),
            rope_bump: CachePadded(AtomicU32::new(3)), // 0 = Id, 1 = X0, 2 = DEL0_FWD
            next_rope_uid: AtomicU64::new(3),
            rope_allocated: AtomicU64::new(0),
            rope_reclaimed: AtomicU64::new(0),
            rope_live: AtomicUsize::new(0),
            rope_peak: AtomicUsize::new(0),
            lcp_mode: AtomicU32::new(LcpMode::Lazy as u32),
            deep_lcp_active: AtomicBool::new(false),
            exp_bit_regime: AtomicBool::new(false),
            single_thread: AtomicBool::new(false),
        }
    }

    /// `v0.8.7` (`59F`): toggle exclusive single-thread zero-atomic fast-path on `L1SlabStore`,
    /// `rope_memo`, and `BitSlabStore` (100% safe Rust; ONLY enabled while zero L1 worker threads exist!).
    #[inline(always)]
    pub fn set_single_thread(&self, enable: bool) {
        self.single_thread.store(enable, Ordering::Release);
        self.rope_memo.set_single_thread(enable);
        self.base_pts.set_single_thread(enable);
        self.zentries.set_single_thread(enable);
        self.bits.set_single_thread(enable);
    }

    #[inline(always)]
    pub fn set_lcp_mode(&self, mode: LcpMode) {
        self.lcp_mode.store(mode as u32, Ordering::Relaxed);
        if mode == LcpMode::Off {
            self.deep_lcp_active.store(false, Ordering::Relaxed);
        }
    }

    #[inline(always)]
    pub fn note_bit_len(&self, bit_len_bits: u32) {
        if bit_len_bits > LCP_EXP_BIT_DISENGAGE_BITS
            && !self.exp_bit_regime.load(Ordering::Relaxed)
        {
            self.exp_bit_regime.store(true, Ordering::Relaxed);
            if self.lcp_mode() == LcpMode::Lazy {
                self.deep_lcp_active.store(false, Ordering::Relaxed);
            }
        }
    }

    #[inline(always)]
    pub fn lcp_mode(&self) -> LcpMode {
        match self.lcp_mode.load(Ordering::Relaxed) {
            0 => LcpMode::Off,
            2 => LcpMode::Always,
            _ => LcpMode::Lazy,
        }
    }

    pub fn capacity_signature(&self) -> [usize; 19] {
        let (bh, ba, bsj, bl, bm, bt, bd) = self.bits.capacities();
        [
            self.ropes.capacity(),
            self.rope_uids.capacity(),
            self.rope_memo.capacity(),
            self.zmemo.capacity(),
            self.cancel_memo.capacity(),
            self.orbit_memo.capacity(),
            self.core_jet_memo.capacity(),
            self.beta_thresh_memo.capacity(),
            self.rev_base_pt_memo.capacity(),
            self.local_id_fwd_memo.capacity(),
            self.base_pts.capacity(),
            self.zentries.capacity(),
            bh,
            ba,
            bsj,
            bl,
            bm,
            bt,
            bd,
        ]
    }

    pub fn reset_if_empty(&self, clear_memo: bool) {
        debug_assert_eq!(self.rope_live.load(Ordering::Relaxed), 0);
        self.rope_free_head.0.store(0, Ordering::Relaxed);
        self.rope_bump.0.store(3, Ordering::Relaxed);
        self.rope_allocated.store(0, Ordering::Relaxed);
        self.rope_reclaimed.store(0, Ordering::Relaxed);
        self.rope_peak.store(0, Ordering::Relaxed);
        self.deep_lcp_active.store(false, Ordering::Relaxed);
        self.exp_bit_regime.store(false, Ordering::Relaxed);
        self.base_pts.reset_if_empty();
        self.zentries.reset_if_empty();
        self.bits.reset_if_empty(clear_memo);
        if clear_memo {
            self.rope_memo.clear();
            self.zmemo.clear();
            self.cancel_memo.clear();
            self.orbit_memo.clear();
            self.core_jet_memo.clear();
            self.beta_thresh_memo.clear();
            self.rev_base_pt_memo.clear();
            self.local_id_fwd_memo.clear();
        }
    }

    #[inline(always)]
    pub fn rope_uid(&self, idx: u32) -> u64 {
        self.rope_uids[idx as usize].load(Ordering::Relaxed)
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
        if self.single_thread.load(Ordering::Relaxed) {
            let head = self.rope_free_head.0.load(Ordering::Relaxed);
            let idx = head as u32;
            let out = if idx == 0 {
                let fresh = self.rope_bump.0.load(Ordering::Relaxed);
                self.rope_bump.0.store(fresh + 1, Ordering::Relaxed);
                assert!(
                    (fresh as usize) < self.ropes.len(),
                    "RopeSlab exhausted (cap={})",
                    self.ropes.len()
                );
                fresh
            } else {
                let tag = (head >> 32) as u32;
                let next = self.ropes[idx as usize].left_idx.load(Ordering::Relaxed);
                let nh = ((tag.wrapping_add(1) as u64) << 32) | (next as u64);
                self.rope_free_head.0.store(nh, Ordering::Relaxed);
                idx
            };
            self.rope_allocated.store(
                self.rope_allocated.load(Ordering::Relaxed) + 1,
                Ordering::Relaxed,
            );
            let lv = self.rope_live.load(Ordering::Relaxed) + 1;
            self.rope_live.store(lv, Ordering::Relaxed);
            if idx == 0 && lv == 16_385 && self.lcp_mode() == LcpMode::Lazy {
                self.deep_lcp_active.store(false, Ordering::Relaxed);
            }
            let uid = self.next_rope_uid.load(Ordering::Relaxed);
            self.next_rope_uid.store(uid + 1, Ordering::Relaxed);
            self.rope_uids[out as usize].store(uid, Ordering::Relaxed);
            if lv > self.rope_peak.load(Ordering::Relaxed) {
                self.rope_peak.store(lv, Ordering::Relaxed);
            }
            return out;
        }
        loop {
            let head = self.rope_free_head.0.load(Ordering::Acquire);
            let idx = head as u32;
            if idx == 0 {
                let fresh = self.rope_bump.0.fetch_add(1, Ordering::Relaxed);
                assert!(
                    (fresh as usize) < self.ropes.len(),
                    "RopeSlab exhausted (cap={})",
                    self.ropes.len()
                );
                self.rope_allocated.fetch_add(1, Ordering::Relaxed);
                let lv = self.rope_live.fetch_add(1, Ordering::Relaxed) + 1;
                if lv == 16_385 && self.lcp_mode() == LcpMode::Lazy {
                    self.deep_lcp_active.store(false, Ordering::Relaxed);
                }
                let uid = self.next_rope_uid.fetch_add(1, Ordering::Relaxed);
                self.rope_uids[fresh as usize].store(uid, Ordering::Relaxed);
                self.record_rope_peak(lv);
                return fresh;
            }
            let tag = (head >> 32) as u32;
            let next = self.ropes[idx as usize].left_idx.load(Ordering::Relaxed);
            let nh = ((tag.wrapping_add(1) as u64) << 32) | (next as u64);
            if self
                .rope_free_head
                .0
                .compare_exchange_weak(head, nh, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
            {
                self.rope_allocated.fetch_add(1, Ordering::Relaxed);
                let lv = self.rope_live.fetch_add(1, Ordering::Relaxed) + 1;
                let uid = self.next_rope_uid.fetch_add(1, Ordering::Relaxed);
                self.rope_uids[idx as usize].store(uid, Ordering::Relaxed);
                self.record_rope_peak(lv);
                return idx;
            }
        }
    }

    fn free_rope_raw(&self, idx: u32) {
        debug_assert!(idx >= 3);
        if self.single_thread.load(Ordering::Relaxed) {
            self.rope_reclaimed.store(
                self.rope_reclaimed.load(Ordering::Relaxed) + 1,
                Ordering::Relaxed,
            );
            self.rope_live
                .store(self.rope_live.load(Ordering::Relaxed) - 1, Ordering::Relaxed);
            let head = self.rope_free_head.0.load(Ordering::Relaxed);
            let old = head as u32;
            let tag = (head >> 32) as u32;
            self.ropes[idx as usize].left_idx.store(old, Ordering::Relaxed);
            let nh = ((tag.wrapping_add(1) as u64) << 32) | (idx as u64);
            self.rope_free_head.0.store(nh, Ordering::Relaxed);
            return;
        }
        self.rope_reclaimed.fetch_add(1, Ordering::Relaxed);
        self.rope_live.fetch_sub(1, Ordering::Relaxed);
        loop {
            let head = self.rope_free_head.0.load(Ordering::Acquire);
            let old = head as u32;
            let tag = (head >> 32) as u32;
            self.ropes[idx as usize].left_idx.store(old, Ordering::Relaxed);
            let nh = ((tag.wrapping_add(1) as u64) << 32) | (idx as u64);
            if self
                .rope_free_head
                .0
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
            if self.single_thread.load(Ordering::Relaxed) {
                let rc = &self.ropes[idx as usize].rc;
                let prev = rc.load(Ordering::Relaxed);
                debug_assert!(prev >= 1, "retain_rope on dead slot {}", idx);
                rc.store(prev + 1, Ordering::Relaxed);
            } else {
                let prev = self.ropes[idx as usize].rc.fetch_add(1, Ordering::Relaxed);
                debug_assert!(prev >= 1, "retain_rope on dead slot {}", idx);
            }
        }
        idx
    }

    #[inline(always)]
    pub fn try_retain_rope(&self, idx: u32) -> bool {
        if idx < 3 {
            return true;
        }
        let rc = &self.ropes[idx as usize].rc;
        if self.single_thread.load(Ordering::Relaxed) {
            let cur = rc.load(Ordering::Relaxed);
            if cur == 0 {
                return false;
            }
            rc.store(cur + 1, Ordering::Relaxed);
            return true;
        }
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

    #[inline(always)]
    pub fn zentry_lz_bucket(&self, fp: u32) -> u32 {
        if fp == BIT_EMPTY {
            return ZLEAF_LZ_BUCKET;
        }
        let lz = self.bits.lead_zeros(fp);
        let len = self.bits.length(fp);
        if lz == len {
            ZLEAF_LZ_BUCKET
        } else if lz.fits_u64() && lz.as_u64() < (ZLEAF_LZ_BUCKET as u64) {
            lz.as_u64() as u32
        } else {
            ZLEAF_LZ_BUCKET - 1
        }
    }

    /// Reclaim ONE `RopeIdx` reference via `CTL_ERA`.
    pub fn era_release_rope_one(&self, idx: u32, era: &mut FlatEraRing) {
        if idx < 3 {
            return;
        }
        let s = &self.ropes[idx as usize];
        let is_st = self.single_thread.load(Ordering::Relaxed);
        let prev = if is_st {
            let cur = s.rc.load(Ordering::Relaxed);
            debug_assert!(cur >= 1, "era_release_rope_one underflow on {}", idx);
            s.rc.store(cur - 1, Ordering::Relaxed);
            cur
        } else {
            let p = s.rc.fetch_sub(1, Ordering::AcqRel);
            debug_assert!(p >= 1, "era_release_rope_one underflow on {}", idx);
            p
        };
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
        // v0.8.8: zero-atomic fast-skip when unset AND zero `LOCK XCHG` in single-thread mode!
        // Safe because `rc` reached 0 (established happens-before in MT, exclusive owner in ST).
        let sc0 = s.shortcut_idx.load(Ordering::Relaxed);
        if sc0 != 0 {
            let sc = if is_st {
                s.shortcut_idx.store(0, Ordering::Relaxed);
                sc0
            } else {
                s.shortcut_idx.swap(0, Ordering::AcqRel)
            };
            if sc >= 2 {
                era.push_rope(sc - 2);
            }
        }
        let bp0 = s.base_pt_idx.load(Ordering::Relaxed);
        if bp0 != 0 {
            let bp = if is_st {
                s.base_pt_idx.store(0, Ordering::Relaxed);
                bp0
            } else {
                s.base_pt_idx.swap(0, Ordering::AcqRel)
            };
            if bp >= 2 {
                let bp_idx = bp - 2;
                let b = self.base_pts.slots[bp_idx as usize].bit_idx.load(Ordering::Relaxed);
                era.push_bit(b);
                self.base_pts.free(bp_idx);
            }
        }
        let mh0 = s.memo_head.load(Ordering::Relaxed);
        let mut zcur = if mh0 != 0 {
            if is_st {
                s.memo_head.store(0, Ordering::Relaxed);
                mh0
            } else {
                s.memo_head.swap(0, Ordering::AcqRel)
            }
        } else {
            0
        };
        while zcur != 0 {
            let zs = &self.zentries.slots[zcur as usize];
            let zkey = zs.s_in_rev.load(Ordering::Relaxed);
            let fp = zs.full_pop_bit.load(Ordering::Relaxed);
            let lz_b = self.zentry_lz_bucket(fp);
            self.zmemo.clear_rope_key(idx, zkey, lz_b);
            let znext = zs.next_idx.load(Ordering::Relaxed);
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
            (self.ropes[idx as usize].kind_depth.load(Ordering::Relaxed) >> 8) & ROPE_DEPTH_MASK
        }
    }

    #[inline(always)]
    pub fn sh_is_clamped(&self, idx: u32) -> bool {
        if idx < 3 {
            false
        } else {
            (self.ropes[idx as usize].kind_depth.load(Ordering::Relaxed) & ROPE_FLAG_SH_CLAMPED) != 0
        }
    }

    /// Exact non-saturated asymptotic shift `sh_∞(idx)` at `+∞` (`None` iff clamped/overflowed).
    #[inline(always)]
    pub fn sh_exact(&self, idx: u32) -> Option<i32> {
        match idx {
            ROPE_ID => Some(0),
            ROPE_X0 => Some(1),
            ROPE_DEL0_FWD => Some(-1),
            _ => {
                if self.sh_is_clamped(idx) {
                    None
                } else {
                    Some(self.ropes[idx as usize].sh.load(Ordering::Relaxed))
                }
            }
        }
    }

    /// Track 35H exact `O(1)` asymptotic-shift homology check:
    /// returns `true` iff `sh_∞(p_a) + sh_∞(w_ab) != sh_∞(p_b)` with all three exact (non-clamped).
    #[inline(always)]
    pub fn sh_inf_pair_nonzero(&self, p_a: u32, w_ab: u32, p_b: u32) -> bool {
        match (self.sh_exact(p_a), self.sh_exact(w_ab), self.sh_exact(p_b)) {
            (Some(sa), Some(sw), Some(sb)) => (sa as i64) + (sw as i64) != (sb as i64),
            _ => false,
        }
    }

    #[inline(always)]
    pub fn towards_b(&self, idx: u32) -> bool {
        (self.ropes[idx as usize].kind_depth.load(Ordering::Relaxed) & ROPE_FLAG_TOWARDS_B) != 0
    }

    #[inline(always)]
    pub fn pol_bits(&self, idx: u32) -> u32 {
        if idx == ROPE_ID {
            0
        } else {
            self.ropes[idx as usize].kind_depth.load(Ordering::Relaxed) & ROPE_POL_MASK
        }
    }

    #[inline(always)]
    pub fn flip_pol_bits(pol: u32) -> u32 {
        ((pol & ROPE_FLAG_HAS_POS) << 1) | ((pol & ROPE_FLAG_HAS_NEG) >> 1)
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

    /// Track 33D `O(1)` leading-`0` affine skip metadata `(pop0, push0)` at slot `s == lo(idx)` (forward direction).
    /// Read directly from spare bits inside the existing `64B` `L1RopeSlot` (ZERO byte increase!).
    #[inline(always)]
    pub fn lead0_pair(&self, idx: u32) -> Option<(u32, u32)> {
        match idx {
            ROPE_ID => Some((0, 0)),
            ROPE_X0 => Some((1, 0)),
            ROPE_DEL0_FWD => Some((0, 1)),
            _ => match self.kind(idx) {
                RopeKind::Id => Some((0, 0)),
                RopeKind::BShift => {
                    let k = self.bshift_k(idx) as u32;
                    if self.towards_b(idx) {
                        Some((0, k))
                    } else {
                        Some((k, 0))
                    }
                }
                RopeKind::Lift => {
                    unpack_lead0(self.ropes[idx as usize].k_or_exp_lo.load(Ordering::Relaxed))
                }
                RopeKind::Rev | RopeKind::Cat | RopeKind::Pow => {
                    unpack_lead0(self.ropes[idx as usize].m_or_d.load(Ordering::Relaxed) as u32)
                }
            },
        }
    }

    /// Directional `O(1)` leading-`0` affine skip `(pop0, push0)` at `s == lo(idx)` (`rev` swaps `(pop0, push0)`).
    #[inline(always)]
    pub fn lead0_pair_dir(&self, idx: u32, rev: bool) -> Option<(u32, u32)> {
        self.lead0_pair(idx)
            .map(|(p0, q0)| if rev { (q0, p0) } else { (p0, q0) })
    }

    /// O(1) lock-free lookup of a rope's cached base point `(s_out, bit_idx_borrowed, bp_idx_plus2)`.
    /// If `hint_bp >= 2` (from `L0BkSlot.w[5]`), reads `BasePtSlab` directly without touching `L1RopeSlot`!
    #[inline(always)]
    pub fn get_base_pt_cached(&self, rope: u32, hint_bp: u32) -> Option<(i32, u32, u32)> {
        if hint_bp >= 2 {
            let bp = &self.base_pts.slots[(hint_bp - 2) as usize];
            return Some((
                bp.s_out.load(Ordering::Relaxed),
                bp.bit_idx.load(Ordering::Relaxed),
                hint_bp,
            ));
        }
        if rope == ROPE_ID {
            return Some((0, BIT_EMPTY, 0));
        }
        if rope == ROPE_X0 {
            return Some((1, BIT_EMPTY, 0));
        }
        if rope == ROPE_DEL0_FWD {
            return Some((0, BIT_ZERO, 0));
        }
        let bp_val = self.ropes[rope as usize].base_pt_idx.load(Ordering::Acquire);
        if bp_val >= 2 {
            let bp = &self.base_pts.slots[(bp_val - 2) as usize];
            return Some((
                bp.s_out.load(Ordering::Relaxed),
                bp.bit_idx.load(Ordering::Relaxed),
                bp_val,
            ));
        }
        // Track 35I O(1) immortal-constant exact basepoints (ZERO BasePtSlab allocation!):
        let lo = self.lo(rope);
        if lo > 0 {
            return Some((0, BIT_EMPTY, 0));
        }
        if self.ts(rope) <= 1 {
            if let Some(sh) = self.sh_exact(rope) {
                if sh >= 0 {
                    return Some((sh, BIT_EMPTY, 0));
                }
            }
        }
        if lo == 0 {
            if let Some((0, q0)) = self.lead0_pair(rope) {
                if q0 <= 1 {
                    return Some((0, if q0 == 0 { BIT_EMPTY } else { BIT_ZERO }, 0));
                }
            }
        }
        None
    }

    /// Track 35I exact sound single-endpoint transport through strictly increasing bijection `rope^rev`.
    #[inline]
    fn map_dyad_end(
        &self,
        e: DyadEnd,
        open: bool,
        is_lower: bool,
        eff_lo: i32,
        eff_ts: i32,
        eff_sh: i32,
        finite_ts: bool,
        l0_opt: Option<(u32, u32)>,
    ) -> (DyadEnd, bool) {
        match e {
            DyadEnd::Zero => (DyadEnd::Zero, true),
            DyadEnd::PosInf => (DyadEnd::PosInf, true),
            DyadEnd::SubUnit(q) => {
                if eff_lo >= 1 {
                    return (DyadEnd::SubUnit(q), open);
                }
                if let Some((p0, q0)) = l0_opt {
                    if q >= p0 {
                        return match (q - p0).checked_add(q0) {
                            Some(0) => (DyadEnd::Int(1), open),
                            Some(nq) => (DyadEnd::SubUnit(nq), open),
                            None => {
                                if is_lower {
                                    (DyadEnd::Zero, true)
                                } else {
                                    (DyadEnd::SubUnit(u32::MAX), true)
                                }
                            }
                        };
                    } else if is_lower {
                        let lb = if q0 == 0 {
                            DyadEnd::Int(1)
                        } else {
                            DyadEnd::SubUnit(q0)
                        };
                        return (lb, true);
                    }
                }
                if is_lower {
                    (DyadEnd::Zero, true)
                } else if finite_ts && eff_ts >= 1 {
                    let end = (eff_ts as i64) + (eff_sh as i64);
                    if end >= 1 {
                        (DyadEnd::Int(end), true)
                    } else {
                        (DyadEnd::PosInf, true)
                    }
                } else {
                    (DyadEnd::PosInf, true)
                }
            }
            DyadEnd::Int(n) => {
                if n <= (eff_lo as i64) {
                    return (DyadEnd::Int(n), open);
                }
                if finite_ts && n >= (eff_ts as i64) {
                    let out = n + (eff_sh as i64);
                    if out >= 1 {
                        return (DyadEnd::Int(out), open);
                    }
                }
                if is_lower {
                    if eff_lo == 0 {
                        if let Some((p0, q0)) = l0_opt {
                            let lb = if q0 == 0 {
                                DyadEnd::Int(1)
                            } else {
                                DyadEnd::SubUnit(q0)
                            };
                            let lb_open = if p0 == 0 && n == 1 { open } else { true };
                            return (lb, lb_open);
                        }
                        (DyadEnd::Zero, true)
                    } else {
                        (DyadEnd::Int(eff_lo as i64), true)
                    }
                } else {
                    if eff_lo == 0 && n == 1 {
                        if let Some((0, q0)) = l0_opt {
                            let ub = if q0 == 0 {
                                DyadEnd::Int(1)
                            } else {
                                DyadEnd::SubUnit(q0)
                            };
                            return (ub, open);
                        }
                    }
                    if finite_ts && eff_ts >= 1 {
                        let end = (eff_ts as i64) + (eff_sh as i64);
                        if end >= 1 {
                            return (DyadEnd::Int(end), true);
                        }
                    }
                    (DyadEnd::PosInf, true)
                }
            }
        }
    }

    /// Track 35I exact sound `DyadInt` image bound of `b` under `rope^rev` using O(1) `BBox` + `lead0`.
    #[inline]
    pub fn apply_rope_to_dyad_bound(&self, rope: u32, rev: bool, b: DyadBound) -> DyadBound {
        if rope == ROPE_ID {
            return b;
        }
        let sh_opt = self.sh_exact(rope);
        let raw_lo = self.lo(rope);
        let raw_ts = self.ts(rope);
        let (eff_lo, eff_ts, eff_sh, finite_ts) = if let Some(sh) = sh_opt {
            if raw_ts < (INF_I32 / 2) {
                if rev {
                    let ts_r = raw_ts.saturating_add(sh);
                    (raw_lo, ts_r, -sh, ts_r >= 0 && ts_r < (INF_I32 / 2))
                } else {
                    (raw_lo, raw_ts, sh, raw_ts >= 0)
                }
            } else {
                (raw_lo, INF_I32, 0, false)
            }
        } else {
            (raw_lo, INF_I32, 0, false)
        };
        let l0_opt = if eff_lo == 0 {
            self.lead0_pair_dir(rope, rev)
        } else {
            None
        };
        let (lo, lo_open) = self.map_dyad_end(
            b.lo, b.lo_open, true, eff_lo, eff_ts, eff_sh, finite_ts, l0_opt,
        );
        let (hi, hi_open) = self.map_dyad_end(
            b.hi, b.hi_open, false, eff_lo, eff_ts, eff_sh, finite_ts, l0_opt,
        );
        DyadBound {
            lo,
            lo_open,
            hi,
            hi_open,
        }
    }

    /// Track 35I exact sound `DyadInt` enclosure of `rope^rev(b)` with bounded `Cat`/`Rev` refinement.
    /// 100% sound for ALL elements of Thompson's group `F` (zero heap allocations!).
    #[inline]
    pub fn eval_dyad_bound_rec(
        &self,
        mut rope: u32,
        mut rev: bool,
        b: DyadBound,
        budget: u8,
    ) -> DyadBound {
        loop {
            if rope == ROPE_ID {
                return b;
            }
            if self.kind(rope) == RopeKind::Rev {
                rope = self.left(rope);
                rev = !rev;
                continue;
            }
            // If querying exact basepoint `1` in forward direction and `base_pt` is cached, use it!
            let mut cur = self.apply_rope_to_dyad_bound(rope, rev, b);
            if !rev && b == DyadBound::point(DyadEnd::Int(1)) && rope >= 3 {
                let bp_val = self.ropes[rope as usize].base_pt_idx.load(Ordering::Acquire);
                if bp_val >= 2 {
                    let bp = &self.base_pts.slots[(bp_val - 2) as usize];
                    let s_out = bp.s_out.load(Ordering::Relaxed);
                    let bit_idx = bp.bit_idx.load(Ordering::Relaxed);
                    let bp_bound = if bit_idx == BIT_EMPTY {
                        DyadBound::point(DyadEnd::Int((s_out as i64) + 1))
                    } else {
                        DyadBound {
                            lo: if s_out == 0 {
                                DyadEnd::Zero
                            } else {
                                DyadEnd::Int(s_out as i64)
                            },
                            lo_open: true,
                            hi: DyadEnd::Int((s_out as i64) + 1),
                            hi_open: true,
                        }
                    };
                    cur = cur.intersect(bp_bound);
                }
            }
            if budget == 0 || cur.exact_point().is_some() {
                return cur;
            }
            if self.kind(rope) == RopeKind::Cat {
                let (u1, r1, u2, r2) = if rev {
                    (self.right(rope), true, self.left(rope), true)
                } else {
                    (self.left(rope), false, self.right(rope), false)
                };
                let b1 = self.eval_dyad_bound_rec(u1, r1, b, budget - 1);
                let b2 = self.eval_dyad_bound_rec(u2, r2, b1, budget - 1);
                return cur.intersect(b2);
            }
            return cur;
        }
    }

    /// Track 35I exact sound `DyadInt` enclosure for `rope(o) = rope(1)` (strictly O(1), budget = 1).
    #[inline]
    pub fn base_dyad_bounds(&self, rope: u32) -> DyadBound {
        match rope {
            ROPE_ID => DyadBound::point(DyadEnd::Int(1)),
            ROPE_X0 => DyadBound::point(DyadEnd::Int(2)),
            ROPE_DEL0_FWD => DyadBound::point(DyadEnd::SubUnit(1)),
            _ => self.eval_dyad_bound_rec(rope, false, DyadBound::point(DyadEnd::Int(1)), 1),
        }
    }

    /// Track 35I O(1) exact `DyadInt` `Beta` decision (`slot(w(o)) == 0`?):
    /// 100% sound for ALL of Thompson's group `F`!
    #[inline]
    pub fn dyad_beta_decide(&self, w_ab: u32) -> Option<bool> {
        self.base_dyad_bounds(w_ab).beta_decision()
    }

    /// Track 35I O(1) exact `DyadInt` `Pair` decision (`p_ja(o) == p_b(o)`?):
    /// returns `Some(false)` when image intervals are disjoint, `Some(true)` when both collapse to
    /// the same exact dyadic point, or `None` when intervals overlap. 100% sound for ALL of `F`!
    #[inline]
    pub fn dyad_pair_decide(&self, p_ja: u32, p_b: u32) -> Option<bool> {
        self.dyad_pair_decide_ord(p_ja, p_b)
            .map(|o| o == core::cmp::Ordering::Equal)
    }

    /// Three-way `DyadInt` `Pair` decision (`Less` / `Equal` / `Greater`) for `v0.8.0` directed group keys.
    #[inline]
    pub fn dyad_pair_decide_ord(&self, p_ja: u32, p_b: u32) -> Option<core::cmp::Ordering> {
        let ba = self.base_dyad_bounds(p_ja);
        let bb = self.base_dyad_bounds(p_b);
        ba.cmp_disjoint(&bb)
    }

    /// Convert a cached canonical `(s, bit_idx)` into a sound `Cut64` in O(1) (ZERO allocations!).
    #[inline]
    pub fn cut64_from_canon_pt(&self, s: i32, b: u32) -> Option<Cut64> {
        if s < 0 {
            return None;
        }
        if b == BIT_EMPTY {
            return Some(Cut64::exact_int(s.checked_add(1)?));
        }
        let len = self.bits.length(b);
        let h = self.bits.head64(b);
        if len.fits_u64() && len.as_u64() <= 64 {
            let l = len.as_u64() as u8;
            let mask = mask_high_bits(l);
            let hb = (h & mask) | !mask;
            let (lo_s, lo_b) = if hb == u64::MAX {
                (s.checked_add(1)?, 0)
            } else {
                (s, hb + 1)
            };
            Some(Cut64 {
                lo_s,
                lo_b,
                hi_s: s,
                hi_b: hb,
            })
        } else {
            // Canonical stream starts with 64-bit prefix `h`, followed by >0 bits ending in `1^∞`:
            // strictly in `(s + h/2^64, s + (h+1)/2^64]`, soundly enclosed by `[lo=(s,h), hi=(s,h)]`!
            Some(Cut64 {
                lo_s: s,
                lo_b: h,
                hi_s: s,
                hi_b: h,
            })
        }
    }

    /// `v0.8.7` (`58F`) Adaptive `Cut64` depth-gate: when `base_pt_idx` is unpopulated
    /// (e.g. `RangeTable_DAG` zero-`BitSlp` mode), deep ropes (`depth > 60`) exceed the
    /// 48-slot stack / 64-step budget and would thrash L1/L2 cache before falling through
    /// to `RangeTable_DAG`'s `O(1)` `zero_eval_memo`. Shallow & medium ropes (`depth <= 60`)
    /// and cached `base_pt_idx >= 2` retain 100% of `Cut64` hits!
    #[inline(always)]
    pub fn cut64_depth_gated(&self, rope: u32) -> bool {
        rope >= 3
            && self.depth(rope) > 60
            && self.ropes[rope as usize]
                .base_pt_idx
                .load(Ordering::Relaxed)
                < 2
    }

    /// `v0.8.1` (`47F` `L1B`) + `v0.8.7` (`58F` adaptive depth-gate) 100% stackless zero-allocation
    /// register-only Thompson-`F` `Cut64` evaluator.
    pub fn eval_cut64_stackless(
        &self,
        root_rope: u32,
        root_rev: bool,
        mut c: Cut64,
        budget: &mut u32,
    ) -> Option<Cut64> {
        if root_rope == ROPE_ID {
            return Some(c);
        }
        if root_rope >= 3 {
            let slot = &self.ropes[root_rope as usize];
            if ((slot.kind_depth.load(Ordering::Relaxed) >> 8) & ROPE_DEPTH_MASK) > 60
                && slot.base_pt_idx.load(Ordering::Relaxed) < 2
            {
                return None;
            }
        }
        #[derive(Copy, Clone)]
        enum Cut64Task {
            Eval { rope: u32, rev: bool },
            ShiftSlots { delta: i32 },
            StraddleEnd { d: i32, save_lo_s: i32, save_lo_b: u64 },
            PowRem { rope: u32, rev: bool, rem: u64 },
        }

        let mut stk = [Cut64Task::ShiftSlots { delta: 0 }; 48];
        let mut sp = 0usize;
        stk[sp] = Cut64Task::Eval {
            rope: root_rope,
            rev: root_rev,
        };
        sp += 1;

        while sp > 0 {
            sp -= 1;
            let (mut rope, mut rev) = match stk[sp] {
                Cut64Task::ShiftSlots { delta } => {
                    c = c.shift_slots(delta)?;
                    continue;
                }
                Cut64Task::StraddleEnd {
                    d,
                    save_lo_s,
                    save_lo_b,
                } => {
                    c = Cut64 {
                        lo_s: save_lo_s,
                        lo_b: save_lo_b,
                        hi_s: c.hi_s.checked_add(d)?,
                        hi_b: c.hi_b,
                    };
                    continue;
                }
                Cut64Task::PowRem { rope, rev, rem } => {
                    if rem == 0 {
                        continue;
                    }
                    if rem > 1 {
                        if sp >= 46 {
                            return None;
                        }
                        stk[sp] = Cut64Task::PowRem {
                            rope,
                            rev,
                            rem: rem - 1,
                        };
                        sp += 1;
                    }
                    (rope, rev)
                }
                Cut64Task::Eval { rope, rev } => (rope, rev),
            };

            loop {
                if rope == ROPE_ID {
                    break;
                }
                if *budget == 0 {
                    return None;
                }
                *budget -= 1;

                let k = self.kind(rope);
                if k == RopeKind::Id {
                    break;
                }
                if k == RopeKind::Rev {
                    rope = self.left(rope);
                    rev = !rev;
                    continue;
                }

                // O(1) cached `base_pt_idx` shortcut when querying canonical origin `1` forward!
                if !rev && c == Cut64::ONE && rope >= 3 {
                    let bp = self.ropes[rope as usize].base_pt_idx.load(Ordering::Acquire);
                    if bp >= 2 {
                        let slot = &self.base_pts.slots[(bp - 2) as usize];
                        let s_c = slot.s_out.load(Ordering::Relaxed);
                        let b_c = slot.bit_idx.load(Ordering::Relaxed);
                        c = self.cut64_from_canon_pt(s_c, b_c)?;
                        break;
                    }
                }

                // O(1) BBox region skips (identity below `lo`, pure shift above `ts`)!
                let raw_lo = self.lo(rope);
                if c.hi_s < raw_lo {
                    break;
                }
                if let Some(sh) = self.sh_exact(rope) {
                    let raw_ts = self.ts(rope);
                    if raw_ts < (INF_I32 / 2) {
                        let (eff_ts, eff_sh) = if rev {
                            (raw_ts.saturating_add(sh), -sh)
                        } else {
                            (raw_ts, sh)
                        };
                        if eff_ts >= 0 && eff_ts < (INF_I32 / 2) && c.lo_s >= eff_ts {
                            c = c.shift_slots(eff_sh)?;
                            break;
                        }
                    }
                }

                match k {
                    RopeKind::BShift => {
                        let m = self.m_or_d(rope);
                        let bk = self.bshift_k(rope);
                        let tb = self.towards_b(rope) ^ rev;
                        c = c.apply_bshift(m, bk, tb)?;
                        break;
                    }
                    RopeKind::Lift => {
                        let d = self.m_or_d(rope);
                        if d <= 0 {
                            rope = self.left(rope);
                            continue;
                        }
                        if c.hi_s < d {
                            break;
                        }
                        if sp >= 46 {
                            return None;
                        }
                        if c.lo_s >= d {
                            c = c.shift_slots(-d)?;
                            stk[sp] = Cut64Task::ShiftSlots { delta: d };
                            sp += 1;
                            rope = self.left(rope);
                            continue;
                        }
                        // Interval straddles `d`: lower part `<= d` is fixed; evaluate upper part `(d, hi]`.
                        stk[sp] = Cut64Task::StraddleEnd {
                            d,
                            save_lo_s: c.lo_s,
                            save_lo_b: c.lo_b,
                        };
                        sp += 1;
                        c = Cut64 {
                            lo_s: 0,
                            lo_b: 0,
                            hi_s: c.hi_s - d,
                            hi_b: c.hi_b,
                        };
                        rope = self.left(rope);
                        continue;
                    }
                    RopeKind::Cat => {
                        if sp >= 46 {
                            return None;
                        }
                        let (u1, r1, u2, r2) = if rev {
                            (self.right(rope), true, self.left(rope), true)
                        } else {
                            (self.left(rope), false, self.right(rope), false)
                        };
                        stk[sp] = Cut64Task::Eval { rope: u2, rev: r2 };
                        sp += 1;
                        rope = u1;
                        rev = r1;
                        continue;
                    }
                    RopeKind::Pow => {
                        let exp = self.pow_exp(rope);
                        let inner = self.left(rope);
                        if exp == 0 {
                            break;
                        }
                        if exp <= 8 {
                            if exp > 1 {
                                if sp >= 46 {
                                    return None;
                                }
                                stk[sp] = Cut64Task::PowRem {
                                    rope: inner,
                                    rev,
                                    rem: exp - 1,
                                };
                                sp += 1;
                            }
                            rope = inner;
                            continue;
                        }
                        return None;
                    }
                    RopeKind::Id | RopeKind::Rev => unreachable!(),
                }
            }
        }
        Some(c)
    }

    /// Backward-compatible alias forwarding directly to `eval_cut64_stackless`.
    #[inline(always)]
    pub fn eval_cut64_rec(
        &self,
        rope: u32,
        rev: bool,
        c: Cut64,
        budget: &mut u32,
    ) -> Option<Cut64> {
        self.eval_cut64_stackless(rope, rev, c, budget)
    }

    /// `v0.8.9` (`62F` / `61C`) `O(1)` dual `lift_peel` helper: detects `r(1) = 1 + q(1)`
    /// (`ROPE_X0` or `Cat(ROPE_X0, Lift(1, q))`).
    #[inline(always)]
    fn peel_l1_x0_lift1(&self, r: u32) -> Option<u32> {
        if r == ROPE_X0 {
            return Some(ROPE_ID);
        }
        if r >= 3 && self.kind(r) == RopeKind::Cat && self.left(r) == ROPE_X0 {
            let rr = self.right(r);
            if rr >= 3 && self.kind(rr) == RopeKind::Lift && self.m_or_d(rr) == 1 {
                return Some(self.left(rr));
            }
        }
        None
    }

    /// Out-of-line `v0.8.9` (`62F` / `61C`) dual `lift_peel` & right-suffix bijection cancellation
    /// for `Cut64` (keeps `cut64_apply_two_decide` hot path tiny with zero extra register pressure!).
    /// Returns `(direct_ord, did_peel)` so `cut64_apply_two_decide` NEVER re-runs `Cut64` if `!did_peel`!
    #[inline(never)]
    fn peel_cut64_pair(
        &self,
        a_traj: &mut u32,
        w_ab: &mut u32,
        b_traj: &mut u32,
    ) -> (Option<core::cmp::Ordering>, bool) {
        use core::cmp::Ordering;
        let mut peeled = false;
        if *w_ab != ROPE_ID {
            if *a_traj == ROPE_ID || self.lo(*a_traj) >= 1 {
                *a_traj = *w_ab;
                *w_ab = ROPE_ID;
                peeled = true;
            } else if *b_traj == *w_ab {
                *b_traj = ROPE_ID;
                *w_ab = ROPE_ID;
                peeled = true;
            } else if *b_traj >= 3
                && self.kind(*b_traj) == RopeKind::Cat
                && self.right(*b_traj) == *w_ab
            {
                *b_traj = self.left(*b_traj);
                *w_ab = ROPE_ID;
                peeled = true;
            }
        }
        if *w_ab == ROPE_ID {
            for _ in 0..8 {
                if *a_traj == *b_traj {
                    return (Some(Ordering::Equal), true);
                }
                let a_fix1 = *a_traj == ROPE_ID || self.lo(*a_traj) >= 1;
                let b_fix1 = *b_traj == ROPE_ID || self.lo(*b_traj) >= 1;
                if a_fix1 && b_fix1 {
                    return (Some(Ordering::Equal), true);
                }
                if *a_traj >= 3
                    && *b_traj >= 3
                    && self.kind(*a_traj) == RopeKind::Cat
                    && self.kind(*b_traj) == RopeKind::Cat
                    && self.right(*a_traj) == self.right(*b_traj)
                {
                    *a_traj = self.left(*a_traj);
                    *b_traj = self.left(*b_traj);
                    peeled = true;
                    continue;
                }
                let qa = self.peel_l1_x0_lift1(*a_traj);
                let qb = self.peel_l1_x0_lift1(*b_traj);
                match (qa, qb) {
                    (Some(na), Some(nb)) => {
                        *a_traj = na;
                        *b_traj = nb;
                        peeled = true;
                        continue;
                    }
                    (Some(_), None) if b_fix1 => return (Some(Ordering::Greater), true),
                    (None, Some(_)) if a_fix1 => return (Some(Ordering::Less), true),
                    _ => break,
                }
            }
        }
        (None, peeled)
    }

    /// `v0.8.1` (`47F` `L1B`) + `v0.8.7` (`58F` depth-gate) + `v0.8.9` (`62F` zero-cost fallback
    /// dual `lift_peel`, right-suffix cancellation, and `lo >= 1` fast-exits):
    /// zero-allocation 3-way `Cut64` comparison of `(a_traj · w_ab)(1)` vs `b_traj(1)` BEFORE allocating `p_ja`!
    #[inline]
    pub fn cut64_apply_two_decide(
        &self,
        mut a_traj: u32,
        mut w_ab: u32,
        mut b_traj: u32,
        budget_each: u32,
    ) -> Option<core::cmp::Ordering> {
        if w_ab == ROPE_ID && a_traj == b_traj {
            return Some(core::cmp::Ordering::Equal);
        }
        let mut b1 = budget_each;
        if let Some(ca0) = self.eval_cut64_stackless(a_traj, false, Cut64::ONE, &mut b1) {
            let ca_opt = if w_ab == ROPE_ID {
                Some(ca0)
            } else {
                self.eval_cut64_stackless(w_ab, false, ca0, &mut b1)
            };
            if let Some(ca) = ca_opt {
                let mut b2 = budget_each;
                if let Some(cb) = self.eval_cut64_stackless(b_traj, false, Cut64::ONE, &mut b2) {
                    if let Some(ord) = ca.cmp_disjoint(&cb) {
                        return Some(ord);
                    }
                }
            }
        }
        // Zero-cost rescue path ONLY when direct `Cut64` failed or intervals overlapped:
        // apply `62F` dual `lift_peel` & right-suffix bijection cancellation and retry ONLY if peeled!
        let (pord, peeled) = self.peel_cut64_pair(&mut a_traj, &mut w_ab, &mut b_traj);
        if pord.is_some() {
            return pord;
        }
        if !peeled {
            return None;
        }
        let mut b1 = budget_each;
        let ca0 = self.eval_cut64_stackless(a_traj, false, Cut64::ONE, &mut b1)?;
        let ca = if w_ab == ROPE_ID {
            ca0
        } else {
            self.eval_cut64_stackless(w_ab, false, ca0, &mut b1)?
        };
        let mut b2 = budget_each;
        let cb = self.eval_cut64_stackless(b_traj, false, Cut64::ONE, &mut b2)?;
        ca.cmp_disjoint(&cb)
    }

    /// `v0.8.0`/`v0.8.1` (`L1B`) + `v0.8.7` (`58F` depth-gate inside `eval_cut64_stackless`) zero-allocation 3-way `Cut64` comparison of `p_ja(1)` vs `p_b(1)`.
    #[inline]
    pub fn cut64_pair_decide(
        &self,
        p_ja: u32,
        p_b: u32,
        budget_each: u32,
    ) -> Option<core::cmp::Ordering> {
        self.cut64_apply_two_decide(p_ja, ROPE_ID, p_b, budget_each)
    }

    /// `v0.9.2` (`68B2` / `Germs` §3) Sound `O(1)` `FixesGeOne` certificate checked STRICTLY on slots `>= 1`:
    /// returns `true` iff `rope == ROPE_ID` or (`sh_exact(rope) == Some(0)` AND `ts(rope) <= 1`).
    /// Never evaluates slot `0`!
    #[inline(always)]
    pub fn is_certified_fixes_ge_one_o1(&self, rope: u32) -> bool {
        if rope == ROPE_ID {
            return true;
        }
        self.sh_exact(rope) == Some(0) && self.ts(rope) <= 1
    }

    /// `v0.8.0`/`v0.8.1` (`L1B`) + `v0.8.9` (`62F`/`61C` `theorem_dual_lift_peel_topSign`)
    /// zero-allocation 3-way `Cut64` comparison of `w_loop(1)` vs `1`, peeling outer `lo >= 1`
    /// (`lift`) factors from BOTH left (`(lift(v);u)(1) = u(1)`) and right (`TopSign(u;lift(v)) = TopSign(u)`)!
    #[inline]
    pub fn cut64_loop_decide(&self, mut w_loop: u32, budget: u32) -> Option<core::cmp::Ordering> {
        for _ in 0..8 {
            if w_loop == ROPE_ID || self.lo(w_loop) >= 1 {
                return Some(core::cmp::Ordering::Equal);
            }
            if w_loop >= 3 && self.kind(w_loop) == RopeKind::Cat {
                let wl = self.left(w_loop);
                let wr = self.right(w_loop);
                if wl == ROPE_ID || self.lo(wl) >= 1 {
                    w_loop = wr;
                    continue;
                }
                if wr == ROPE_ID || self.lo(wr) >= 1 {
                    w_loop = wl;
                    continue;
                }
            }
            break;
        }
        let mut b = budget;
        let cw = self.eval_cut64_stackless(w_loop, false, Cut64::ONE, &mut b)?;
        cw.cmp_one()
    }

    /// Track 35L shift-invariant structural hash for canonical small rope cores (`<= 16` nodes).
    #[inline]
    pub fn shift_canon_hash(&self, rope: u32) -> Option<u64> {
        let lo = self.lo(rope);
        if lo >= INF_I32 / 2 {
            return None;
        }
        let mut budget = 16u8;
        self.shift_canon_hash_rec(rope, -lo, &mut budget)
    }

    fn shift_canon_hash_rec(&self, mut r: u32, mut lift_off: i32, budget: &mut u8) -> Option<u64> {
        loop {
            if *budget == 0 {
                return None;
            }
            *budget -= 1;
            match self.kind(r) {
                RopeKind::Id => return Some(0x1D00_0000_0000_0001),
                RopeKind::Lift => {
                    lift_off = lift_off.checked_add(self.m_or_d(r))?;
                    r = self.left(r);
                }
                RopeKind::BShift => {
                    let m_rel = self.m_or_d(r).checked_add(lift_off)?;
                    let k = self.bshift_k(r) as u32;
                    let tb = self.towards_b(r);
                    return Some(Self::hash_bshift(m_rel, k, tb));
                }
                RopeKind::Rev => {
                    let ch = self.shift_canon_hash_rec(self.left(r), lift_off, budget)?;
                    return Some(mix64(0x2E00_55AA ^ ch));
                }
                RopeKind::Pow => {
                    let ch = self.shift_canon_hash_rec(self.left(r), lift_off, budget)?;
                    let exp = self.pow_exp(r);
                    return Some(mix64(0x9000_A55A ^ ch.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ exp));
                }
                RopeKind::Cat => {
                    let hl = self.shift_canon_hash_rec(self.left(r), lift_off, budget)?;
                    let hr = self.shift_canon_hash_rec(self.right(r), lift_off, budget)?;
                    return Some(mix64(
                        0xCA70_3511 ^ hl.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ hr,
                    ));
                }
            }
        }
    }

    /// Track 35L exact shift-equivalence verifier: returns `true` iff `Lift(a, la) == Lift(b, lb)`
    /// structurally within `budget` nodes (100% sound, ZERO hash-collision risk!).
    #[inline]
    pub fn shift_equiv_ropes(&self, a: u32, lo_a: i32, b: u32, lo_b: i32) -> bool {
        let (la, lb) = if lo_b >= lo_a {
            match lo_b.checked_sub(lo_a) {
                Some(d) => (d, 0),
                None => return false,
            }
        } else {
            match lo_a.checked_sub(lo_b) {
                Some(d) => (0, d),
                None => return false,
            }
        };
        let mut budget = 32u8;
        self.shift_equiv_rec(a, la, b, lb, &mut budget)
    }

    fn shift_equiv_rec(
        &self,
        mut a: u32,
        mut la: i32,
        mut b: u32,
        mut lb: i32,
        budget: &mut u8,
    ) -> bool {
        loop {
            if *budget == 0 {
                return false;
            }
            *budget -= 1;
            while self.kind(a) == RopeKind::Lift {
                match la.checked_add(self.m_or_d(a)) {
                    Some(v) => la = v,
                    None => return false,
                }
                a = self.left(a);
            }
            while self.kind(b) == RopeKind::Lift {
                match lb.checked_add(self.m_or_d(b)) {
                    Some(v) => lb = v,
                    None => return false,
                }
                b = self.left(b);
            }
            if a == b {
                return la == lb;
            }
            match (self.kind(a), self.kind(b)) {
                (RopeKind::Id, RopeKind::Id) => return true,
                (RopeKind::Rev, RopeKind::Rev) => {
                    a = self.left(a);
                    b = self.left(b);
                }
                (RopeKind::BShift, RopeKind::BShift) => {
                    return self.bshift_k(a) == self.bshift_k(b)
                        && self.towards_b(a) == self.towards_b(b)
                        && (self.m_or_d(a) as i64) + (la as i64)
                            == (self.m_or_d(b) as i64) + (lb as i64);
                }
                (RopeKind::Pow, RopeKind::Pow) => {
                    if self.pow_exp(a) != self.pow_exp(b) {
                        return false;
                    }
                    a = self.left(a);
                    b = self.left(b);
                }
                (RopeKind::Cat, RopeKind::Cat) => {
                    if !self.shift_equiv_rec(self.left(a), la, self.left(b), lb, budget) {
                        return false;
                    }
                    a = self.right(a);
                    b = self.right(b);
                }
                _ => return false,
            }
        }
    }

    /// O(1) comparison of two canonical (trailing-1-stripped) base points.
    /// Returns `Some(true)` if provably equal, `Some(false)` if provably unequal, `None` if deep bit equality needed.
    #[inline(always)]
    pub fn compare_base_pts_fast(&self, sa: i32, ba: u32, sb: i32, bb: u32) -> Option<bool> {
        if sa != sb {
            Some(false)
        } else if ba == bb {
            Some(true)
        } else {
            let la = self.bits.length(ba);
            let lb = self.bits.length(bb);
            if la != lb {
                Some(false)
            } else if la.fits_u64() && la.as_u64() <= 64 {
                Some(self.bits.head64(ba) == self.bits.head64(bb))
            } else if self.bits.h1(ba) != self.bits.h1(bb)
                || self.bits.h2(ba) != self.bits.h2(bb)
                || self.bits.head64(ba) != self.bits.head64(bb)
                || self.bits.lead_zeros(ba) != self.bits.lead_zeros(bb)
            {
                Some(false)
            } else {
                None
            }
        }
    }

    /// O(1) three-way exact comparison of two canonical (trailing-1-stripped) base points.
    #[inline(always)]
    pub fn compare_base_pts_fast_ord(
        &self,
        sa: i32,
        ba: u32,
        sb: i32,
        bb: u32,
    ) -> Option<core::cmp::Ordering> {
        use core::cmp::Ordering;
        if sa != sb {
            return Some(sa.cmp(&sb));
        }
        if ba == bb {
            return Some(Ordering::Equal);
        }
        if ba == BIT_EMPTY {
            return Some(Ordering::Greater);
        }
        if bb == BIT_EMPTY {
            return Some(Ordering::Less);
        }
        let lza = self.bits.lead_zeros(ba);
        let lzb = self.bits.lead_zeros(bb);
        if lza != lzb {
            return Some(if lza > lzb {
                Ordering::Less
            } else {
                Ordering::Greater
            });
        }
        let la = self.bits.length(ba);
        let lb = self.bits.length(bb);
        let min_l = if la <= lb { la } else { lb };
        let ha = self.bits.head64(ba);
        let hb = self.bits.head64(bb);
        if min_l.fits_u64() && min_l.as_u64() <= 64 {
            let m = mask_high_bits(min_l.as_u64() as u8);
            let ma = ha & m;
            let mb = hb & m;
            if ma != mb {
                return Some(ma.cmp(&mb));
            }
            return Some(lb.cmp(&la));
        }
        if ha != hb {
            return Some(ha.cmp(&hb));
        }
        None
    }
}

// =============================================================================
// `RopeCtx`: Zero-Heap Rope Constructors + Thompson Shifts + Shortcuts + ZEntry
// =============================================================================

pub struct RopeCtx<'a> {
    pub store: &'a L1SlabStore,
    pub stats: &'a mut LocalL1Stats,
    pub era: &'a mut FlatEraRing,
    pub scratch: &'a mut LcpScratch,
}

impl<'a> RopeCtx<'a> {
    #[inline(always)]
    pub fn new(
        store: &'a L1SlabStore,
        stats: &'a mut LocalL1Stats,
        era: &'a mut FlatEraRing,
        scratch: &'a mut LcpScratch,
    ) -> Self {
        Self {
            store,
            stats,
            era,
            scratch,
        }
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

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn alloc_rope_interned(
        &mut self,
        hash: u64,
        kind: RopeKind,
        towards_b: bool,
        pol_bits: u32,
        sh_clamped: bool,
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
        let is_st = store.single_thread.load(Ordering::Relaxed);
        let st_free_slot = if is_st {
            match store.rope_memo.lookup_or_free_st(hash, |sidx| {
                let rc = &store.ropes[sidx as usize].rc;
                let cur = rc.load(Ordering::Relaxed);
                if cur == 0 {
                    return MemoProbeMatch::Dead;
                }
                if matches(sidx) {
                    rc.store(cur + 1, Ordering::Relaxed);
                    MemoProbeMatch::Hit(sidx)
                } else {
                    MemoProbeMatch::Mismatch
                }
            }) {
                Ok(hit) => {
                    self.era.push_rope(left_idx);
                    self.era.push_rope(right_idx);
                    return hit;
                }
                Err(slot_opt) => slot_opt,
            }
        } else {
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
            MEMO_UNINTERNED
        };

        let idx = store.alloc_rope_raw();
        let s = &store.ropes[idx as usize];
        let kd = (kind as u32)
            | (if towards_b { ROPE_FLAG_TOWARDS_B } else { 0 })
            | (pol_bits & ROPE_POL_MASK)
            | (if sh_clamped { ROPE_FLAG_SH_CLAMPED } else { 0 })
            | ((depth.min(ROPE_DEPTH_MASK)) << 8);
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
        s.hash.store(hash, Ordering::Relaxed);
        if is_st {
            s.rc.store(1, Ordering::Relaxed);
            let bucket = store.rope_memo.insert_direct_st(st_free_slot, hash, idx);
            s.memo_bucket.store(bucket, Ordering::Relaxed);
            return idx;
        }
        s.memo_bucket.store(MEMO_UNINTERNED, Ordering::Relaxed);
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
        let pol = if towards_b {
            ROPE_FLAG_HAS_NEG
        } else {
            ROPE_FLAG_HAS_POS
        };
        let sh_clamped = k >= (INF_I32 / 2);
        self.alloc_rope_interned(
            hash,
            RopeKind::BShift,
            towards_b,
            pol,
            sh_clamped,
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
            RopeKind::Cat => {
                if self.store.lcp_mode() != LcpMode::Off
                    && self.store.pol_bits(bi) == ROPE_POL_MASK
                    && self.store.depth(bi) >= 2
                {
                    if let Some(folded) = self.try_general_conj_pow(bi, exp) {
                        self.release_rope_pass(base);
                        return folded;
                    }
                }
            }
        }
        let b_sh = self.store.sh(bi);
        let b_clamped = self.store.sh_is_clamped(bi);
        let b_ts = self.store.ts(bi);
        let b_lo = self.store.lo(bi);
        let pol = self.store.pol_bits(bi);
        let exp_i64 = exp.min(INF_I32 as u64) as i64;
        let (sh, sh_clamped) = if b_sh == 0 && !b_clamped {
            (0i32, false)
        } else if b_clamped {
            let s = ((b_sh as i64).saturating_mul(exp_i64))
                .clamp(-(INF_I32 as i64), INF_I32 as i64) as i32;
            (s, true)
        } else {
            match i64::try_from(exp)
                .ok()
                .and_then(|e| (b_sh as i64).checked_mul(e))
            {
                Some(prod) if prod.abs() < (INF_I32 as i64 / 2) => (prod as i32, false),
                _ => {
                    let s = ((b_sh as i64).saturating_mul(exp_i64))
                        .clamp(-(INF_I32 as i64), INF_I32 as i64) as i32;
                    (s, true)
                }
            }
        };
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
        let l0_packed = match self.store.lead0_pair(bi) {
            Some((a, b)) => match pow_lead0(a, b, exp) {
                Some((p0, q0)) => pack_lead0(p0, q0),
                None => LEAD0_NONE,
            },
            None => LEAD0_NONE,
        };
        let owned = self.take_rope_pass(base);
        let hash = L1SlabStore::hash_pow(owned, exp);
        self.alloc_rope_interned(
            hash,
            RopeKind::Pow,
            false,
            pol,
            sh_clamped,
            depth,
            owned,
            0,
            l0_packed as i32,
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
        let sh_clamped = self.store.sh_is_clamped(ri);
        let pol = self.store.pol_bits(ri);
        let depth = self.store.depth(ri) + 1;
        let unf = self.store.unfolded_len(ri);
        let l0_packed = match self.store.lead0_pair(ri) {
            Some((p0, q0)) => pack_lead0(p0, q0),
            None => LEAD0_NONE,
        };
        let owned = self.take_rope_pass(r);
        let hash = L1SlabStore::hash_lift(owned, d);
        self.alloc_rope_interned(
            hash,
            RopeKind::Lift,
            false,
            pol,
            sh_clamped,
            depth,
            owned,
            0,
            d,
            l0_packed,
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
        let sh_clamped = self.store.sh_is_clamped(ri);
        let pol = L1SlabStore::flip_pol_bits(self.store.pol_bits(ri));
        let depth = self.store.depth(ri) + 1;
        let unf = self.store.unfolded_len(ri);
        let l0_packed = match self.store.lead0_pair(ri) {
            Some((p0, q0)) => pack_lead0(q0, p0),
            None => LEAD0_NONE,
        };
        let owned = self.take_rope_pass(r);
        let hash = L1SlabStore::hash_rev(owned);
        self.alloc_rope_interned(
            hash,
            RopeKind::Rev,
            false,
            pol,
            sh_clamped,
            depth,
            owned,
            0,
            l0_packed as i32,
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

    /// Mirror-invariant unsigned key `(canon_pos_hash, is_neg)` for canonical `sym_mode` orientation:
    /// guarantees `unsigned_rope_key(r) == (h, neg)` iff `unsigned_rope_key(r^{-1}) == (h, !neg)`!
    #[inline]
    fn unsigned_rope_key(&self, mut r: u32) -> (u64, bool) {
        let st = self.store;
        let mut neg = false;
        let mut mix_acc = 0u64;
        for _ in 0..8 {
            if r == ROPE_ID {
                return (0, neg);
            }
            match st.kind(r) {
                RopeKind::Id => return (0, neg),
                RopeKind::Rev => {
                    neg = !neg;
                    r = st.left(r);
                }
                RopeKind::BShift => {
                    let h = L1SlabStore::hash_bshift(st.m_or_d(r), st.bshift_k(r) as u32, false);
                    return (
                        if mix_acc == 0 { h } else { mix64(h ^ mix_acc) },
                        neg ^ st.towards_b(r),
                    );
                }
                RopeKind::Lift => {
                    let d = st.m_or_d(r);
                    mix_acc = mix64(mix_acc ^ 0x11F7_0000 ^ ((d as u32) as u64));
                    r = st.left(r);
                }
                RopeKind::Pow => {
                    let e = st.pow_exp(r);
                    mix_acc = mix64(mix_acc ^ 0x9000_0000 ^ e);
                    r = st.left(r);
                }
                RopeKind::Cat => {
                    let h = st.ropes[r as usize].hash.load(Ordering::Relaxed);
                    return (if mix_acc == 0 { h } else { mix64(h ^ mix_acc) }, neg);
                }
            }
        }
        let h = st.ropes[r as usize].hash.load(Ordering::Relaxed);
        (if mix_acc == 0 { h } else { mix64(h ^ mix_acc) }, neg)
    }

    fn mk_cat_raw_noflip(&mut self, a: PassIdx, b: PassIdx) -> u32 {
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
        let lo_a = self.store.lo(ai);
        let lo_b = self.store.lo(bi);
        let lo = lo_a.min(lo_b);
        let l0_packed = {
            let lp = if lo_a == lo {
                self.store.lead0_pair(ai)
            } else {
                Some((0, 0))
            };
            let rp = if lo_b == lo {
                self.store.lead0_pair(bi)
            } else {
                Some((0, 0))
            };
            match (lp, rp) {
                (Some((a1, b1)), Some((a2, b2))) => {
                    let (cp, cq) = compose_lead0(a1, b1, a2, b2);
                    pack_lead0(cp, cq)
                }
                _ => LEAD0_NONE,
            }
        };
        let ts = self
            .store
            .ts(ai)
            .max(self.store.ts(bi).saturating_sub(self.store.sh(ai)));
        let sh_sum_i64 = (self.store.sh(ai) as i64) + (self.store.sh(bi) as i64);
        let sh_clamped = self.store.sh_is_clamped(ai)
            || self.store.sh_is_clamped(bi)
            || sh_sum_i64.abs() >= (INF_I32 as i64 / 2);
        let sh = sh_sum_i64.clamp(-(INF_I32 as i64), INF_I32 as i64) as i32;
        let pol = self.store.pol_bits(ai) | self.store.pol_bits(bi);
        let oa = self.take_rope_pass(a);
        let ob = self.take_rope_pass(b);
        let hash = L1SlabStore::hash_cat(oa, ob);
        self.alloc_rope_interned(
            hash,
            RopeKind::Cat,
            false,
            pol,
            sh_clamped,
            dep,
            oa,
            ob,
            l0_packed as i32,
            0,
            unf,
            lo,
            ts,
            sh,
        )
    }

    fn mk_cat_raw(&mut self, a: PassIdx, b: PassIdx) -> u32 {
        self.mk_cat_raw_noflip(a, b)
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
    fn decompose_pow(&self, r: u32) -> (u32, u64, bool) {
        match self.store.kind(r) {
            RopeKind::Pow => (self.store.left(r), self.store.pow_exp(r), false),
            RopeKind::Rev => {
                let inn = self.store.left(r);
                if self.store.kind(inn) == RopeKind::Pow {
                    (self.store.left(inn), self.store.pow_exp(inn), true)
                } else {
                    (inn, 1, true)
                }
            }
            _ => (r, 1, false),
        }
    }

    #[inline]
    fn mk_pow_signed(&mut self, base: PassIdx, exp: u64, rev: bool) -> u32 {
        let p = self.mk_pow(base, exp);
        if rev {
            self.mk_rev(PassIdx::Move(p))
        } else {
            p
        }
    }

    #[inline]
    fn try_fold_pow_pair(&mut self, a: u32, b: u32, allow_struct: bool) -> Option<u32> {
        let (ba, ea, ra) = self.decompose_pow(a);
        let (bb, eb, rb) = self.decompose_pow(b);
        let same_base = ba == bb
            || (allow_struct
                && self.store.ropes[ba as usize].hash.load(Ordering::Relaxed)
                    == self.store.ropes[bb as usize].hash.load(Ordering::Relaxed)
                && self.store.depth(ba) <= 6
                && self.struct_eq_ropes(ba, bb, 4));
        if same_base {
            if ra == rb {
                if let Some(ne) = ea.checked_add(eb) {
                    self.stats.pow_coalesces += 1;
                    return Some(self.mk_pow_signed(PassIdx::Share(ba), ne, ra));
                }
            } else {
                self.stats.mirror_cancels += 1;
                self.stats.pow_coalesces += 1;
                if ea == eb {
                    return Some(ROPE_ID);
                } else if ea > eb {
                    return Some(self.mk_pow_signed(PassIdx::Share(ba), ea - eb, ra));
                } else {
                    return Some(self.mk_pow_signed(PassIdx::Share(bb), eb - ea, rb));
                }
            }
        } else if !ra && !rb && self.is_mirror(ba, bb) {
            self.stats.mirror_cancels += 1;
            self.stats.pow_coalesces += 1;
            if ea == eb {
                return Some(ROPE_ID);
            } else if ea > eb {
                return Some(self.mk_pow(PassIdx::Share(ba), ea - eb));
            } else {
                return Some(self.mk_pow(PassIdx::Share(bb), eb - ea));
            }
        }
        None
    }

    // =========================================================================
    // Strictly-Lazy Zero-Heap Free-Group Boundary-LCP & Conjugate-Power Fusion
    // =========================================================================

    #[inline]
    fn struct_eq_ropes(&self, a: u32, b: u32, budget: u8) -> bool {
        if a == b {
            return true;
        }
        let st = self.store;
        if budget == 0
            || a == ROPE_ID
            || b == ROPE_ID
            || st.kind(a) != st.kind(b)
            || st.lo(a) != st.lo(b)
            || st.ts(a) != st.ts(b)
            || st.sh(a) != st.sh(b)
            || st.depth(a) != st.depth(b)
        {
            return false;
        }
        match st.kind(a) {
            RopeKind::Id => true,
            RopeKind::BShift => {
                st.towards_b(a) == st.towards_b(b)
                    && st.m_or_d(a) == st.m_or_d(b)
                    && st.bshift_k(a) == st.bshift_k(b)
            }
            RopeKind::Rev => self.struct_eq_ropes(st.left(a), st.left(b), budget - 1),
            RopeKind::Lift => {
                st.m_or_d(a) == st.m_or_d(b)
                    && self.struct_eq_ropes(st.left(a), st.left(b), budget - 1)
            }
            RopeKind::Pow => {
                st.pow_exp(a) == st.pow_exp(b)
                    && self.struct_eq_ropes(st.left(a), st.left(b), budget - 1)
            }
            RopeKind::Cat => {
                self.struct_eq_ropes(st.left(a), st.left(b), budget - 1)
                    && self.struct_eq_ropes(st.right(a), st.right(b), budget - 1)
            }
        }
    }

    #[inline(always)]
    fn nodes_are_mirror(
        &self,
        ia: u32,
        ra: bool,
        da: i32,
        ib: u32,
        rb: bool,
        db: i32,
    ) -> bool {
        let st = self.store;
        if da == db {
            if ra != rb {
                if ia == ib {
                    return true;
                }
                if st.ropes[ia as usize].hash.load(Ordering::Relaxed)
                    == st.ropes[ib as usize].hash.load(Ordering::Relaxed)
                    && self.struct_eq_ropes(ia, ib, 4)
                {
                    return true;
                }
            } else if self.is_mirror(ia, ib) {
                return true;
            }
        }
        st.cancel_memo
            .contains_id(st.rope_uid(ia), ra, da, st.rope_uid(ib), rb, db)
    }

    #[inline]
    fn norm_lcp_item(&self, mut idx: u32, mut rev: bool, mut lift_d: i32, mut rep: u64) -> Option<LcpItem> {
        let st = self.store;
        loop {
            if idx == ROPE_ID || rep == 0 {
                return None;
            }
            match st.kind(idx) {
                RopeKind::Id => return None,
                RopeKind::Rev => {
                    idx = st.left(idx);
                    rev = !rev;
                }
                RopeKind::Lift => {
                    let d = st.m_or_d(idx);
                    lift_d = lift_d.checked_add(d)?;
                    idx = st.left(idx);
                }
                RopeKind::Pow => {
                    let e = st.pow_exp(idx);
                    if let Some(prod) = rep.checked_mul(e) {
                        idx = st.left(idx);
                        rep = prod;
                    } else {
                        return Some(LcpItem::Node {
                            idx,
                            rev,
                            lift_d,
                            rep,
                        });
                    }
                }
                RopeKind::BShift => {
                    let eff_m = st.m_or_d(idx).checked_add(lift_d)?;
                    let bk = st.bshift_k(idx) as u64;
                    if let Some(tot_k) = bk.checked_mul(rep).and_then(|v| i32::try_from(v).ok()) {
                        return Some(LcpItem::BShift {
                            m: eff_m,
                            k: tot_k,
                            tb: st.towards_b(idx) ^ rev,
                        });
                    }
                    return Some(LcpItem::Node {
                        idx,
                        rev,
                        lift_d,
                        rep,
                    });
                }
                RopeKind::Cat => {
                    return Some(LcpItem::Node {
                        idx,
                        rev,
                        lift_d,
                        rep,
                    });
                }
            }
        }
    }

    /// Expand top `Cat` (peeling 1 copy if `rep >= 2`) on a right-boundary stack (`top` = rightmost factor).
    /// Returns `Some(true)` if expanded, `Some(false)` if not expandable, `None` if bounded stack full.
    #[inline]
    fn expand_right_lcp(&self, buf: &mut Vec<LcpItem>) -> Option<bool> {
        let Some(LcpItem::Node {
            idx,
            rev,
            lift_d,
            rep,
        }) = buf.last().copied()
        else {
            return Some(false);
        };
        let st = self.store;
        if st.kind(idx) != RopeKind::Cat || rep > LCP_POW_UNROLL_CAP {
            return Some(false);
        }
        if buf.len() + 2 > buf.capacity() {
            return None;
        }
        buf.pop();
        if rep > 1 {
            buf.push(LcpItem::Node {
                idx,
                rev,
                lift_d,
                rep: rep - 1,
            });
        }
        let cl = st.left(idx);
        let cr = st.right(idx);
        if !rev {
            if let Some(it) = self.norm_lcp_item(cl, false, lift_d, 1) {
                buf.push(it);
            }
            if let Some(it) = self.norm_lcp_item(cr, false, lift_d, 1) {
                buf.push(it);
            }
        } else {
            if let Some(it) = self.norm_lcp_item(cr, true, lift_d, 1) {
                buf.push(it);
            }
            if let Some(it) = self.norm_lcp_item(cl, true, lift_d, 1) {
                buf.push(it);
            }
        }
        Some(true)
    }

    /// Expand top `Cat` (peeling 1 copy if `rep >= 2`) on a left-boundary stack (`top` = leftmost factor).
    /// Returns `Some(true)` if expanded, `Some(false)` if not expandable, `None` if bounded stack full.
    #[inline]
    fn expand_left_lcp(&self, buf: &mut Vec<LcpItem>) -> Option<bool> {
        let Some(LcpItem::Node {
            idx,
            rev,
            lift_d,
            rep,
        }) = buf.last().copied()
        else {
            return Some(false);
        };
        let st = self.store;
        if st.kind(idx) != RopeKind::Cat || rep > LCP_POW_UNROLL_CAP {
            return Some(false);
        }
        if buf.len() + 2 > buf.capacity() {
            return None;
        }
        buf.pop();
        if rep > 1 {
            buf.push(LcpItem::Node {
                idx,
                rev,
                lift_d,
                rep: rep - 1,
            });
        }
        let cl = st.left(idx);
        let cr = st.right(idx);
        if !rev {
            if let Some(it) = self.norm_lcp_item(cr, false, lift_d, 1) {
                buf.push(it);
            }
            if let Some(it) = self.norm_lcp_item(cl, false, lift_d, 1) {
                buf.push(it);
            }
        } else {
            if let Some(it) = self.norm_lcp_item(cl, true, lift_d, 1) {
                buf.push(it);
            }
            if let Some(it) = self.norm_lcp_item(cr, true, lift_d, 1) {
                buf.push(it);
            }
        }
        Some(true)
    }

    #[inline]
    fn materialize_lcp_item(&mut self, it: LcpItem) -> u32 {
        match it {
            LcpItem::BShift { m, k, tb } => self.mk_bshift(m, k, tb),
            LcpItem::Node {
                idx,
                rev,
                lift_d,
                rep,
            } => {
                let base = if rep > 1 {
                    self.mk_pow(PassIdx::Share(idx), rep)
                } else {
                    self.store.retain_rope(idx)
                };
                let r = if rev {
                    self.mk_rev(PassIdx::Move(base))
                } else {
                    base
                };
                if lift_d > 0 {
                    self.mk_lift(PassIdx::Move(r), lift_d)
                } else {
                    r
                }
            }
        }
    }

    #[inline(always)]
    fn seam_prio(ha: u64, hb: u64) -> u64 {
        mix64(ha.wrapping_add(hb) ^ ha.wrapping_mul(hb | 1))
    }

    #[inline]
    fn edge_atom_sym_hash_lifted(&self, mut r: u32, mut want_right: bool, mut lift_acc: i32) -> u64 {
        let st = self.store;
        for _ in 0..64 {
            if r == ROPE_ID {
                return 0;
            }
            match st.kind(r) {
                RopeKind::Id => return 0,
                RopeKind::BShift => {
                    let eff_m = st.m_or_d(r).wrapping_add(lift_acc);
                    return L1SlabStore::hash_bshift(eff_m, st.bshift_k(r) as u32, false);
                }
                RopeKind::Lift => {
                    lift_acc = lift_acc.wrapping_add(st.m_or_d(r));
                    r = st.left(r);
                }
                RopeKind::Rev => {
                    want_right = !want_right;
                    r = st.left(r);
                }
                RopeKind::Cat => {
                    r = if want_right { st.right(r) } else { st.left(r) };
                }
                RopeKind::Pow => {
                    let (bh, _) = self.unsigned_rope_key(st.left(r));
                    let rep = st.pow_exp(r);
                    return mix64(
                        bh ^ ((lift_acc as u32) as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)
                            ^ rep.wrapping_mul(0xbf58_476d_1ce4_e5b9),
                    );
                }
            }
        }
        let (bh, _) = self.unsigned_rope_key(r);
        mix64(bh ^ ((lift_acc as u32) as u64))
    }

    #[inline]
    fn lcp_item_edge_sym_hash(&self, it: LcpItem, want_right: bool) -> u64 {
        match it {
            LcpItem::BShift { m, k, tb: _ } => L1SlabStore::hash_bshift(m, k as u32, false),
            LcpItem::Node {
                idx,
                rev,
                lift_d,
                rep,
            } => {
                if rep > 1 {
                    let (bh, _) = self.unsigned_rope_key(idx);
                    mix64(
                        bh ^ ((lift_d as u32) as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)
                            ^ rep.wrapping_mul(0xbf58_476d_1ce4_e5b9),
                    )
                } else {
                    self.edge_atom_sym_hash_lifted(idx, want_right ^ rev, lift_d)
                }
            }
        }
    }

    /// Mirror-invariant Cartesian-tree (seam-priority treap) folder:
    /// `fold([a_0, ..., a_{n-1}])` and `fold([a_{n-1}^{-1}, ..., a_0^{-1}])` produce
    /// EXACT mirror binary trees, which canonicalize via `mk_cat_raw` to `{X, Rev(X)}`!
    fn fold_lcp_buf(&mut self, which: u8, lo: usize, hi: usize) -> u32 {
        let n = hi - lo;
        if n == 0 {
            return ROPE_ID;
        }
        if n == 1 {
            let it = match which {
                0 => self.scratch.out_l[lo],
                1 => self.scratch.out_r[lo],
                _ => self.scratch.conj_u[lo],
            };
            return self.materialize_lcp_item(it);
        }
        if n == 2 {
            let (it0, it1) = match which {
                0 => (self.scratch.out_l[lo], self.scratch.out_l[lo + 1]),
                1 => (self.scratch.out_r[lo], self.scratch.out_r[lo + 1]),
                _ => (self.scratch.conj_u[lo], self.scratch.conj_u[lo + 1]),
            };
            let l = self.materialize_lcp_item(it0);
            let r = self.materialize_lcp_item(it1);
            return self.mk_cat_raw(PassIdx::Move(l), PassIdx::Move(r));
        }
        // Scan symmetric window around center to guarantee O(n) worst-case AND mirror-invariance!
        let num_seams = n - 1;
        let half_w = 32usize;
        let (scan_lo, scan_hi) = if num_seams <= 2 * half_w {
            (0, num_seams)
        } else {
            let trim = (num_seams - 2 * half_w) / 2;
            (trim, num_seams - trim)
        };
        let mut best_off = num_seams / 2;
        let mut best_key = (u64::MAX, usize::MAX);
        for off in scan_lo..scan_hi {
            let (a_it, b_it) = match which {
                0 => (self.scratch.out_l[lo + off], self.scratch.out_l[lo + off + 1]),
                1 => (self.scratch.out_r[lo + off], self.scratch.out_r[lo + off + 1]),
                _ => (self.scratch.conj_u[lo + off], self.scratch.conj_u[lo + off + 1]),
            };
            let ha = self.lcp_item_edge_sym_hash(a_it, true);
            let hb = self.lcp_item_edge_sym_hash(b_it, false);
            // Symmetric MIN-heap seam priority (matches `join_sym_treap`!):
            let prio = Self::seam_prio(ha, hb);
            let center_dist = off.min((num_seams - 1) - off);
            let key = (prio, usize::MAX - center_dist);
            if key < best_key {
                best_key = key;
                best_off = off;
            }
        }
        let mid = lo + best_off + 1;
        let l = self.fold_lcp_buf(which, lo, mid);
        let r = self.fold_lcp_buf(which, mid, hi);
        self.mk_cat_raw(PassIdx::Move(l), PassIdx::Move(r))
    }

    /// Generalized zero-heap multi-factor conjugate-power folding:
    /// `(U · M · U^{-1})^e == U · M^e · U^{-1}` across arbitrary depth & parenthesization!
    fn try_general_conj_pow(&mut self, base: u32, exp: u64) -> Option<u32> {
        if self.scratch.in_use || self.store.kind(base) != RopeKind::Cat {
            return None;
        }
        self.scratch.in_use = true;
        self.scratch.ls.clear();
        self.scratch.rs.clear();
        self.scratch.conj_u.clear();
        self.scratch.out_l.clear();

        let bl = self.store.left(base);
        let br = self.store.right(base);
        if let Some(it) = self.norm_lcp_item(bl, false, 0, 1) {
            if !push_bounded(&mut self.scratch.ls, it) {
                self.scratch.in_use = false;
                return None;
            }
        }
        if let Some(it) = self.norm_lcp_item(br, false, 0, 1) {
            if !push_bounded(&mut self.scratch.rs, it) {
                self.scratch.in_use = false;
                return None;
            }
        }

        let mut steps = 0usize;
        let mut aborted = false;

        while !self.scratch.ls.is_empty() && !self.scratch.rs.is_empty() {
            steps += 1;
            let limit = if self.scratch.conj_u.is_empty() {
                256
            } else {
                8192
            };
            if steps > limit {
                break;
            }
            let top_l = *self.scratch.ls.last().unwrap();
            let top_r = *self.scratch.rs.last().unwrap();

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
                        if !push_bounded(
                            &mut self.scratch.conj_u,
                            LcpItem::BShift {
                                m: ma,
                                k: c,
                                tb: tba,
                            },
                        ) {
                            aborted = true;
                            break;
                        }
                        self.scratch.ls.pop();
                        self.scratch.rs.pop();
                        if ka > c {
                            self.scratch.ls.push(LcpItem::BShift {
                                m: ma,
                                k: ka - c,
                                tb: tba,
                            });
                        }
                        if kb > c {
                            self.scratch.rs.push(LcpItem::BShift {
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
                        idx: ia,
                        rev: ra,
                        lift_d: da,
                        rep: ea,
                    },
                    LcpItem::Node {
                        idx: ib,
                        rev: rb,
                        lift_d: db,
                        rep: eb,
                    },
                ) => {
                    if self.nodes_are_mirror(ia, ra, da, ib, rb, db) {
                        let c = ea.min(eb);
                        if !push_bounded(
                            &mut self.scratch.conj_u,
                            LcpItem::Node {
                                idx: ia,
                                rev: ra,
                                lift_d: da,
                                rep: c,
                            },
                        ) {
                            aborted = true;
                            break;
                        }
                        self.scratch.ls.pop();
                        self.scratch.rs.pop();
                        if ea > c {
                            self.scratch.ls.push(LcpItem::Node {
                                idx: ia,
                                rev: ra,
                                lift_d: da,
                                rep: ea - c,
                            });
                        }
                        if eb > c {
                            self.scratch.rs.push(LcpItem::Node {
                                idx: ib,
                                rev: rb,
                                lift_d: db,
                                rep: eb - c,
                            });
                        }
                        continue;
                    }
                    let ka = self.store.kind(ia);
                    let kb = self.store.kind(ib);
                    if ka == RopeKind::Cat
                        && (kb != RopeKind::Cat || self.store.depth(ia) >= self.store.depth(ib))
                    {
                        let mut ls = std::mem::take(&mut self.scratch.ls);
                        let res = self.expand_left_lcp(&mut ls);
                        self.scratch.ls = ls;
                        match res {
                            Some(true) => continue,
                            Some(false) => {}
                            None => {
                                aborted = true;
                                break;
                            }
                        }
                    }
                    if kb == RopeKind::Cat {
                        let mut rs = std::mem::take(&mut self.scratch.rs);
                        let res = self.expand_right_lcp(&mut rs);
                        self.scratch.rs = rs;
                        match res {
                            Some(true) => continue,
                            Some(false) => {}
                            None => {
                                aborted = true;
                                break;
                            }
                        }
                    }
                    break;
                }
                (LcpItem::Node { .. }, LcpItem::BShift { .. }) => {
                    let mut ls = std::mem::take(&mut self.scratch.ls);
                    let res = self.expand_left_lcp(&mut ls);
                    self.scratch.ls = ls;
                    match res {
                        Some(true) => continue,
                        Some(false) => break,
                        None => {
                            aborted = true;
                            break;
                        }
                    }
                }
                (LcpItem::BShift { .. }, LcpItem::Node { .. }) => {
                    let mut rs = std::mem::take(&mut self.scratch.rs);
                    let res = self.expand_right_lcp(&mut rs);
                    self.scratch.rs = rs;
                    match res {
                        Some(true) => continue,
                        Some(false) => break,
                        None => {
                            aborted = true;
                            break;
                        }
                    }
                }
            }
        }

        if aborted || self.scratch.conj_u.is_empty() {
            self.scratch.in_use = false;
            return None;
        }
        let mid_need = self.scratch.ls.len() + self.scratch.rs.len();
        if mid_need > self.scratch.out_l.capacity() {
            self.scratch.in_use = false;
            return None;
        }
        for i in (0..self.scratch.ls.len()).rev() {
            let it = self.scratch.ls[i];
            self.scratch.out_l.push(it);
        }
        for i in 0..self.scratch.rs.len() {
            let it = self.scratch.rs[i];
            self.scratch.out_l.push(it);
        }

        self.stats.conj_pow_folds += 1;
        let mid_len = self.scratch.out_l.len();
        let conj_len = self.scratch.conj_u.len();
        if self.store.lcp_mode() == LcpMode::Lazy
            && !self.store.exp_bit_regime.load(Ordering::Relaxed)
            && self.store.rope_live.load(Ordering::Relaxed) < 4096
            && !self.store.deep_lcp_active.swap(true, Ordering::Relaxed)
        {
            self.stats.lazy_lcp_triggers += 1;
        }
        let mid = self.fold_lcp_buf(0, 0, mid_len);
        if mid == ROPE_ID {
            self.scratch.in_use = false;
            return Some(ROPE_ID);
        }
        let u_rope = self.fold_lcp_buf(2, 0, conj_len);
        self.scratch.in_use = false;

        let mid_pow = self.mk_pow(PassIdx::Move(mid), exp);
        let u_inv = self.mk_rev(PassIdx::Share(u_rope));
        let p1 = self.mk_cat(PassIdx::Move(u_rope), PassIdx::Move(mid_pow), 1);
        Some(self.mk_cat(PassIdx::Move(p1), PassIdx::Move(u_inv), 1))
    }

    /// Strictly-lazy, zero-heap, unlimited-depth differently-parenthesized free-group boundary-LCP
    /// cancellation (`ai · bi`), including Thompson-commuted 2-leaf inverse-pair cancellation!
    #[inline(never)]
    fn try_boundary_lcp_cat(
        &mut self,
        ai: u32,
        bi: u32,
        cancel_depth: u8,
        probe_limit: usize,
        latch_on_hit: bool,
    ) -> Option<u32> {
        if self.scratch.in_use {
            return None;
        }
        self.scratch.in_use = true;
        let mut ls = std::mem::take(&mut self.scratch.ls);
        let mut rs = std::mem::take(&mut self.scratch.rs);
        ls.clear();
        rs.clear();
        self.scratch.out_l.clear();
        self.scratch.out_r.clear();
        self.stats.lcp_calls += 1;

        if let Some(it) = self.norm_lcp_item(ai, false, 0, 1) {
            if !push_bounded(&mut ls, it) {
                self.scratch.ls = ls;
                self.scratch.rs = rs;
                self.scratch.in_use = false;
                return None;
            }
        }
        if let Some(it) = self.norm_lcp_item(bi, false, 0, 1) {
            if !push_bounded(&mut rs, it) {
                self.scratch.ls = ls;
                self.scratch.rs = rs;
                self.scratch.in_use = false;
                return None;
            }
        }

        #[inline]
        fn lcp_item_to_cancel_val(
            st: &L1SlabStore,
            it: LcpItem,
            from_right: bool,
        ) -> Option<CancelMemoVal> {
            match it {
                LcpItem::BShift { m, k, tb } => Some(CancelMemoVal::BShift {
                    m,
                    k,
                    tb,
                    from_right,
                }),
                LcpItem::Node {
                    idx,
                    rev,
                    lift_d,
                    rep,
                } => {
                    let uid = st.rope_uid(idx);
                    if uid == 0 && idx != ROPE_ID {
                        return None;
                    }
                    Some(CancelMemoVal::Node {
                        idx,
                        uid,
                        rev,
                        lift_d,
                        rep,
                        from_right,
                    })
                }
            }
        }

        #[derive(Copy, Clone)]
        struct CancelMark {
            ua: u64,
            ra: bool,
            da: i32,
            ub: u64,
            rb: bool,
            db: i32,
            ls_below: usize,
            rs_below: usize,
            canc_at_push: usize,
        }
        let mut marks = [CancelMark {
            ua: 0,
            ra: false,
            da: 0,
            ub: 0,
            rb: false,
            db: 0,
            ls_below: 0,
            rs_below: 0,
            canc_at_push: 0,
        }; 64];
        let mut marks_len = 0usize;
        let mut pinned_nodes = [0u32; 64];
        let mut pinned_len = 0usize;

        let mut cancelled = 0usize;
        let mut steps = 0usize;
        let mut aborted = false;

        while !ls.is_empty() && !rs.is_empty() {
            while marks_len > 0 {
                let mk = marks[marks_len - 1];
                if ls.len() == mk.ls_below && rs.len() == mk.rs_below {
                    if cancelled > mk.canc_at_push {
                        self.store.cancel_memo.insert_pair(
                            mk.ua,
                            mk.ra,
                            mk.da,
                            mk.ub,
                            mk.rb,
                            mk.db,
                            CancelMemoVal::Id,
                        );
                    }
                    marks_len -= 1;
                } else if ls.len() == mk.ls_below + 1 && rs.len() == mk.rs_below {
                    if cancelled > mk.canc_at_push {
                        if let Some(val) =
                            lcp_item_to_cancel_val(self.store, ls[mk.ls_below], false)
                        {
                            self.store.cancel_memo.insert_pair(
                                mk.ua, mk.ra, mk.da, mk.ub, mk.rb, mk.db, val,
                            );
                        }
                    }
                    marks_len -= 1;
                } else if ls.len() == mk.ls_below && rs.len() == mk.rs_below + 1 {
                    if cancelled > mk.canc_at_push {
                        if let Some(val) =
                            lcp_item_to_cancel_val(self.store, rs[mk.rs_below], true)
                        {
                            self.store.cancel_memo.insert_pair(
                                mk.ua, mk.ra, mk.da, mk.ub, mk.rb, mk.db, val,
                            );
                        }
                    }
                    marks_len -= 1;
                } else if ls.len() <= mk.ls_below || rs.len() <= mk.rs_below {
                    marks_len -= 1;
                } else {
                    break;
                }
            }
            steps += 1;
            let limit = if cancelled == 0 {
                probe_limit
            } else {
                LCP_CANCEL_MAX_STEPS
            };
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
                        self.stats.thompson_shifts += 1;
                        continue;
                    }
                    // 2-leaf Thompson-commuted inverse-pair cancellation:
                    if tba != tbb {
                        let mut thompson_cancelled = false;
                        if ls.len() >= 2 {
                            if let LcpItem::BShift {
                                m: mp,
                                k: kp,
                                tb: tbp,
                            } = ls[ls.len() - 2]
                            {
                                if mp == mb && tbp != tbb {
                                    let c = kp.min(kb);
                                    if (!tba && tbb && ma >= mb + c + 1) || (tba && !tbb && ma >= mb + 1) {
                                        let new_ma = if !tba { ma - c } else { ma + c };
                                        let touched_ls_idx = ls.len() - 2;
                                        while marks_len > 0 && marks[marks_len - 1].ls_below > touched_ls_idx {
                                            marks_len -= 1;
                                        }
                                        ls.pop();
                                        ls.pop();
                                        rs.pop();
                                        if kp > c {
                                            ls.push(LcpItem::BShift {
                                                m: mp,
                                                k: kp - c,
                                                tb: tbp,
                                            });
                                        }
                                        ls.push(LcpItem::BShift {
                                            m: new_ma,
                                            k: ka,
                                            tb: tba,
                                        });
                                        if kb > c {
                                            rs.push(LcpItem::BShift {
                                                m: mb,
                                                k: kb - c,
                                                tb: tbb,
                                            });
                                        }
                                        thompson_cancelled = true;
                                    }
                                }
                            }
                        }
                        if !thompson_cancelled && rs.len() >= 2 {
                            if let LcpItem::BShift {
                                m: mn,
                                k: kn,
                                tb: tbn,
                            } = rs[rs.len() - 2]
                            {
                                if tbn != tba {
                                    let c = ka.min(kn);
                                    let ok_neg = !tba && tbb && ma >= mb + kb + 1 && mn == ma - kb;
                                    let ok_pos = tba && !tbb && ma >= mb + 1 && mn == ma + kb;
                                    if ok_neg || ok_pos {
                                        let touched_rs_idx = rs.len() - 2;
                                        while marks_len > 0 && marks[marks_len - 1].rs_below > touched_rs_idx {
                                            marks_len -= 1;
                                        }
                                        ls.pop();
                                        rs.pop();
                                        rs.pop();
                                        if ka > c {
                                            ls.push(LcpItem::BShift {
                                                m: ma,
                                                k: ka - c,
                                                tb: tba,
                                            });
                                        }
                                        if kn > c {
                                            rs.push(LcpItem::BShift {
                                                m: mn,
                                                k: kn - c,
                                                tb: tbn,
                                            });
                                        }
                                        rs.push(LcpItem::BShift {
                                            m: mb,
                                            k: kb,
                                            tb: tbb,
                                        });
                                        thompson_cancelled = true;
                                    }
                                }
                            }
                        }
                        if thompson_cancelled {
                            cancelled += 1;
                            self.stats.thompson_shifts += 1;
                            continue;
                        }
                    }
                    break;
                }
                (
                    LcpItem::Node {
                        idx: ia,
                        rev: ra,
                        lift_d: da,
                        rep: ea,
                    },
                    LcpItem::Node {
                        idx: ib,
                        rev: rb,
                        lift_d: db,
                        rep: eb,
                    },
                ) => {
                    let st = self.store;
                    let kda = st.ropes[ia as usize].kind_depth.load(Ordering::Relaxed);
                    let kdb = st.ropes[ib as usize].kind_depth.load(Ordering::Relaxed);
                    let ka = RopeKind::from_u32(kda);
                    let kb = RopeKind::from_u32(kdb);
                    let ua = st.rope_uid(ia);
                    let ub = st.rope_uid(ib);
                    let mirrored = if da == db && ra != rb {
                        ia == ib
                            || (st.ropes[ia as usize].hash.load(Ordering::Relaxed)
                                == st.ropes[ib as usize].hash.load(Ordering::Relaxed)
                                && self.struct_eq_ropes(ia, ib, 4))
                    } else if da == db {
                        ka != RopeKind::Cat && kb != RopeKind::Cat && self.is_mirror(ia, ib)
                    } else {
                        false
                    };
                    if mirrored {
                        let c = ea.min(eb);
                        ls.pop();
                        rs.pop();
                        if ea > c {
                            ls.push(LcpItem::Node {
                                idx: ia,
                                rev: ra,
                                lift_d: da,
                                rep: ea - c,
                            });
                        }
                        if eb > c {
                            rs.push(LcpItem::Node {
                                idx: ib,
                                rev: rb,
                                lift_d: db,
                                rep: eb - c,
                            });
                        }
                        cancelled += 1;
                        continue;
                    }
                    // O(1) sub-DAG reduction cache hit (`A * B == Id` or `A * B == single item`)!
                    if let Some(mval) = st.cancel_memo.get(ua, ra, da, ub, rb, db) {
                        match mval {
                            CancelMemoVal::Id => {
                                let c = ea.min(eb);
                                ls.pop();
                                rs.pop();
                                if ea > c {
                                    ls.push(LcpItem::Node {
                                        idx: ia,
                                        rev: ra,
                                        lift_d: da,
                                        rep: ea - c,
                                    });
                                }
                                if eb > c {
                                    rs.push(LcpItem::Node {
                                        idx: ib,
                                        rev: rb,
                                        lift_d: db,
                                        rep: eb - c,
                                    });
                                }
                                cancelled += 1;
                                self.stats.sym_canon_folds += 1;
                                continue;
                            }
                            CancelMemoVal::BShift {
                                m,
                                k,
                                tb,
                                from_right,
                            } if ea == 1 && eb == 1 => {
                                ls.pop();
                                rs.pop();
                                let item = LcpItem::BShift { m, k, tb };
                                if from_right {
                                    rs.push(item);
                                } else {
                                    ls.push(item);
                                }
                                cancelled += 1;
                                self.stats.sym_canon_folds += 1;
                                continue;
                            }
                            CancelMemoVal::Node {
                                idx: ridx,
                                uid: ruid,
                                rev: rrev,
                                lift_d: rld,
                                rep: rrep,
                                from_right,
                            } if ea == 1 && eb == 1 && pinned_len < pinned_nodes.len() => {
                                if ridx < 3 {
                                    if ridx != ROPE_ID {
                                        ls.pop();
                                        rs.pop();
                                        if let Some(nit) =
                                            self.norm_lcp_item(ridx, rrev, rld, rrep)
                                        {
                                            if from_right {
                                                rs.push(nit);
                                            } else {
                                                ls.push(nit);
                                            }
                                        }
                                        cancelled += 1;
                                        self.stats.sym_canon_folds += 1;
                                        continue;
                                    }
                                } else if st.try_retain_rope(ridx) {
                                    if st.rope_uid(ridx) == ruid {
                                        pinned_nodes[pinned_len] = ridx;
                                        pinned_len += 1;
                                        ls.pop();
                                        rs.pop();
                                        if let Some(nit) =
                                            self.norm_lcp_item(ridx, rrev, rld, rrep)
                                        {
                                            if from_right {
                                                rs.push(nit);
                                            } else {
                                                ls.push(nit);
                                            }
                                        }
                                        cancelled += 1;
                                        self.stats.sym_canon_folds += 1;
                                        continue;
                                    } else {
                                        self.era.push_rope(ridx);
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    if ea == 1
                        && eb == 1
                        && (ka == RopeKind::Cat || kb == RopeKind::Cat)
                        && marks_len < marks.len()
                    {
                        let lb = ls.len() - 1;
                        let rb_len = rs.len() - 1;
                        let dup_mark = marks_len > 0
                            && marks[marks_len - 1].ls_below == lb
                            && marks[marks_len - 1].rs_below == rb_len;
                        if !dup_mark {
                            marks[marks_len] = CancelMark {
                                ua,
                                ra,
                                da,
                                ub,
                                rb,
                                db,
                                ls_below: lb,
                                rs_below: rb_len,
                                canc_at_push: cancelled,
                            };
                            marks_len += 1;
                        }
                    }
                    if ka == RopeKind::Cat && (kb != RopeKind::Cat || (kda >> 8) >= (kdb >> 8)) {
                        match self.expand_right_lcp(&mut ls) {
                            Some(true) => continue,
                            Some(false) => {}
                            None => {
                                aborted = true;
                                break;
                            }
                        }
                    }
                    if kb == RopeKind::Cat {
                        match self.expand_left_lcp(&mut rs) {
                            Some(true) => continue,
                            Some(false) => {}
                            None => {
                                aborted = true;
                                break;
                            }
                        }
                    }
                    break;
                }
                (LcpItem::Node { .. }, LcpItem::BShift { .. }) => {
                    match self.expand_right_lcp(&mut ls) {
                        Some(true) => continue,
                        Some(false) => break,
                        None => {
                            aborted = true;
                            break;
                        }
                    }
                }
                (LcpItem::BShift { .. }, LcpItem::Node { .. }) => {
                    match self.expand_left_lcp(&mut rs) {
                        Some(true) => continue,
                        Some(false) => break,
                        None => {
                            aborted = true;
                            break;
                        }
                    }
                }
            }
        }

        while marks_len > 0 {
            let mk = marks[marks_len - 1];
            if ls.len() == mk.ls_below && rs.len() == mk.rs_below {
                if cancelled > mk.canc_at_push {
                    self.store.cancel_memo.insert_pair(
                        mk.ua,
                        mk.ra,
                        mk.da,
                        mk.ub,
                        mk.rb,
                        mk.db,
                        CancelMemoVal::Id,
                    );
                }
                marks_len -= 1;
            } else if ls.len() == mk.ls_below + 1 && rs.len() == mk.rs_below {
                if cancelled > mk.canc_at_push {
                    if let Some(val) = lcp_item_to_cancel_val(self.store, ls[mk.ls_below], false) {
                        self.store.cancel_memo.insert_pair(
                            mk.ua, mk.ra, mk.da, mk.ub, mk.rb, mk.db, val,
                        );
                    }
                }
                marks_len -= 1;
            } else if ls.len() == mk.ls_below && rs.len() == mk.rs_below + 1 {
                if cancelled > mk.canc_at_push {
                    if let Some(val) = lcp_item_to_cancel_val(self.store, rs[mk.rs_below], true) {
                        self.store.cancel_memo.insert_pair(
                            mk.ua, mk.ra, mk.da, mk.ub, mk.rb, mk.db, val,
                        );
                    }
                }
                marks_len -= 1;
            } else if ls.len() <= mk.ls_below || rs.len() <= mk.rs_below {
                marks_len -= 1;
            } else {
                break;
            }
        }
        if !aborted && cancelled > 0 {
            let ua = self.store.rope_uid(ai);
            let ub = self.store.rope_uid(bi);
            if ls.is_empty() && rs.is_empty() {
                self.store
                    .cancel_memo
                    .insert_pair(ua, false, 0, ub, false, 0, CancelMemoVal::Id);
            } else if ls.len() == 1 && rs.is_empty() {
                if let Some(val) = lcp_item_to_cancel_val(self.store, ls[0], false) {
                    self.store
                        .cancel_memo
                        .insert_pair(ua, false, 0, ub, false, 0, val);
                }
            } else if ls.is_empty() && rs.len() == 1 {
                if let Some(val) = lcp_item_to_cancel_val(self.store, rs[0], true) {
                    self.store
                        .cancel_memo
                        .insert_pair(ua, false, 0, ub, false, 0, val);
                }
            }
        }

        if aborted || cancelled == 0 || ls.len() > self.scratch.out_l.capacity() || rs.len() > self.scratch.out_r.capacity() {
            for &p in &pinned_nodes[..pinned_len] {
                self.era.push_rope(p);
            }
            self.scratch.ls = ls;
            self.scratch.rs = rs;
            self.scratch.in_use = false;
            return None;
        }

        let _ = latch_on_hit;
        self.stats.lcp_cancels += cancelled as u64;
        self.stats.mirror_cancels += 1;
        self.stats.boundary_cancels += 1;

        // Post-cancel same-base power / same-sign BShift merge right at the exposed seam!
        while !ls.is_empty() && !rs.is_empty() {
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
                ) if ma == mb && tba == tbb => {
                    if let Some(nk) = ka.checked_add(kb) {
                        ls.pop();
                        rs.pop();
                        ls.push(LcpItem::BShift {
                            m: ma,
                            k: nk,
                            tb: tba,
                        });
                        continue;
                    }
                    break;
                }
                (
                    LcpItem::Node {
                        idx: ia,
                        rev: ra,
                        lift_d: da,
                        rep: ea,
                    },
                    LcpItem::Node {
                        idx: ib,
                        rev: rb,
                        lift_d: db,
                        rep: eb,
                    },
                ) if ra == rb
                    && da == db
                    && (ia == ib
                        || (self.store.ropes[ia as usize].hash.load(Ordering::Relaxed)
                            == self.store.ropes[ib as usize].hash.load(Ordering::Relaxed)
                            && self.store.depth(ia) <= 6
                            && self.struct_eq_ropes(ia, ib, 4))) =>
                {
                    if let Some(ne) = ea.checked_add(eb) {
                        ls.pop();
                        rs.pop();
                        ls.push(LcpItem::Node {
                            idx: ia,
                            rev: ra,
                            lift_d: da,
                            rep: ne,
                        });
                        self.stats.pow_coalesces += 1;
                        continue;
                    }
                    break;
                }
                _ => break,
            }
        }

        for &it in &ls {
            self.scratch.out_l.push(it);
        }
        for &it in rs.iter().rev() {
            self.scratch.out_r.push(it);
        }
        self.scratch.ls = ls;
        self.scratch.rs = rs;
        let nl = self.scratch.out_l.len();
        let nr = self.scratch.out_r.len();
        let left_r = self.fold_lcp_buf(0, 0, nl);
        let right_r = self.fold_lcp_buf(1, 0, nr);
        for &p in &pinned_nodes[..pinned_len] {
            self.era.push_rope(p);
        }
        self.scratch.in_use = false;

        if left_r == ROPE_ID {
            return Some(right_r);
        }
        if right_r == ROPE_ID {
            return Some(left_r);
        }
        Some(self.mk_cat(
            PassIdx::Move(left_r),
            PassIdx::Move(right_r),
            cancel_depth + 1,
        ))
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

        let lcp_mode = self.store.lcp_mode();
        let sym_mode = lcp_mode == LcpMode::Always
            || (lcp_mode == LcpMode::Lazy && self.store.deep_lcp_active.load(Ordering::Relaxed));

        if sym_mode {
            if let Some(mval) = self.store.cancel_memo.get(
                self.store.rope_uid(ai),
                false,
                0,
                self.store.rope_uid(bi),
                false,
                0,
            ) {
                match mval {
                    CancelMemoVal::Id => {
                        self.stats.mirror_cancels += 1;
                        self.stats.sym_canon_folds += 1;
                        self.release_rope_pass(a);
                        self.release_rope_pass(b);
                        return ROPE_ID;
                    }
                    CancelMemoVal::BShift {
                        m,
                        k,
                        tb,
                        from_right: _,
                    } => {
                        self.stats.mirror_cancels += 1;
                        self.stats.sym_canon_folds += 1;
                        self.release_rope_pass(a);
                        self.release_rope_pass(b);
                        return self.mk_bshift(m, k, tb);
                    }
                    CancelMemoVal::Node {
                        idx: ridx,
                        uid: ruid,
                        rev: rrev,
                        lift_d: rld,
                        rep: rrep,
                        from_right: _,
                    } => {
                        if ridx < 3 || self.store.try_retain_rope(ridx) {
                            if ridx < 3 || self.store.rope_uid(ridx) == ruid {
                                self.stats.mirror_cancels += 1;
                                self.stats.sym_canon_folds += 1;
                                self.release_rope_pass(a);
                                self.release_rope_pass(b);
                                let base = if rrep > 1 {
                                    self.mk_pow(PassIdx::Move(ridx), rrep)
                                } else {
                                    ridx
                                };
                                let r = if rrev {
                                    self.mk_rev(PassIdx::Move(base))
                                } else {
                                    base
                                };
                                return if rld > 0 {
                                    self.mk_lift(PassIdx::Move(r), rld)
                                } else {
                                    r
                                };
                            } else {
                                self.era.push_rope(ridx);
                            }
                        }
                    }
                }
            }
        }

        // Direct BShift · BShift merge, cancel, (and Thompson shifts when not in free-group symmetry mode)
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
            if !sym_mode {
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
        }

        // Pow folding & mirror cancel (handles Pow, Rev(Pow), and mirror pairs!)
        if let Some(folded) = self.try_fold_pow_pair(ai, bi, sym_mode) {
            self.release_rope_pass(a);
            self.release_rope_pass(b);
            return folded;
        }

        // In active free-group symmetry mode, run deep boundary-LCP BEFORE asymmetric Thompson rewrites!
        if sym_mode
            && cancel_depth < 4
            && ((self.store.pol_bits(ai) | self.store.pol_bits(bi)) == ROPE_POL_MASK)
            && self.store.depth(ai).max(self.store.depth(bi)) >= 2
        {
            if let Some(r_out) =
                self.try_boundary_lcp_cat(ai, bi, cancel_depth, LCP_ACTIVE_PROBE_STEPS, false)
            {
                self.release_rope_pass(a);
                self.release_rope_pass(b);
                return r_out;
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

        // General `Lift · BShift -> BShift · Lift` shift coalescing (avoiding T2 ping-pong!)
        if !sym_mode
            && self.store.kind(ai) == RopeKind::Lift
            && self.store.kind(bi) == RopeKind::BShift
            && cancel_depth < 8
        {
            let d1 = self.store.m_or_d(ai);
            let (m2, k2, tb2) = (self.store.m_or_d(bi), self.store.bshift_k(bi), self.store.towards_b(bi));
            let al_raw = self.store.left(ai);
            let t2_conflict = m2 == 0 && !tb2 && self.store.lo(al_raw) >= 1;
            let new_d_opt = if t2_conflict {
                None
            } else if !tb2 && d1 >= m2 + 1 {
                Some(d1 + k2)
            } else if tb2 && d1 >= m2 + k2 + 1 {
                Some(d1 - k2)
            } else {
                None
            };
            if let Some(new_d) = new_d_opt {
                let al = self.store.retain_rope(self.store.left(ai));
                self.stats.thompson_lift_transports += 1;
                self.stats.pow_coalesces += 1;
                self.release_rope_pass(a);
                let lifted = self.mk_lift(PassIdx::Move(al), new_d);
                return self.mk_cat(b, PassIdx::Move(lifted), cancel_depth + 1);
            }
        }

        // `Lift · Lift` fusion (small lifts OR same-d Pow/mirror coalescing!)
        if self.store.kind(ai) == RopeKind::Lift && self.store.kind(bi) == RopeKind::Lift {
            let d1 = self.store.m_or_d(ai);
            let d2 = self.store.m_or_d(bi);
            let al_raw = self.store.left(ai);
            let bl_raw = self.store.left(bi);
            let small = !sym_mode && self.store.unfolded_len(ai) <= 4 && self.store.unfolded_len(bi) <= 4;
            let same_d_coalesce = d1 == d2
                && cancel_depth < 8
                && (self.is_mirror(al_raw, bl_raw) || {
                    let (ba, _, _) = self.decompose_pow(al_raw);
                    let (bb, _, _) = self.decompose_pow(bl_raw);
                    ba == bb || self.is_mirror(ba, bb)
                });
            if small || same_d_coalesce {
                let al = self.store.retain_rope(al_raw);
                let bl = self.store.retain_rope(bl_raw);
                self.stats.thompson_lift_transports += 1;
                if same_d_coalesce {
                    self.stats.pow_coalesces += 1;
                }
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
        }

        // Boundary seam cancellation + Universal Thompson boundary peeling
        if cancel_depth < 8 {
            let pa = self.peel_cat(ai);
            let pb = self.peel_cat(bi);
            let small_seam = !sym_mode && self.store.unfolded_len(ai) <= 4 && self.store.unfolded_len(bi) <= 4;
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
                } else if let Some(mid) = self.try_fold_pow_pair(ar, bi, sym_mode) {
                    self.stats.boundary_cancels += 1;
                    res = Some(self.mk_cat(PassIdx::Share(al), PassIdx::Move(mid), cancel_depth + 1));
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
                    } else if let Some(mid) = self.try_fold_pow_pair(ai, bl, sym_mode) {
                        self.stats.boundary_cancels += 1;
                        res = Some(self.mk_cat(PassIdx::Move(mid), PassIdx::Share(br), cancel_depth + 1));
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
                    } else if let Some(mid) = self.try_fold_pow_pair(ar, bl, sym_mode) {
                        self.stats.boundary_cancels += 1;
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

        // DAG-safe AVL balancing (Note: when `!sym_mode`, mk_cat does ZERO LCP probes —
        // strictly lazy activation comes from explicit `try_general_conj_pow` or short-bit ZEntry thrashing!)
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

    #[inline]
    fn try_match_zentry(
        &mut self,
        zidx: u32,
        want_key: i32,
        stk: u32,
        stk_len: &FlatLen,
        stk_head64: u64,
    ) -> Option<(i32, u32, u32, FlatLen)> {
        let zs = &self.store.zentries.slots[zidx as usize];
        if zs.s_in_rev.load(Ordering::Relaxed) != want_key {
            return None;
        }
        let fp = zs.full_pop_bit.load(Ordering::Relaxed);
        let fp_len = self.store.bits.length(fp);
        let matched_pos = if fp == BIT_EMPTY {
            Some(FlatLen::ZERO)
        } else if fp == stk {
            Some(fp_len)
        } else if stk >= 3
            && self.store.bits.kind(stk) == crate::bits::BitKind::Cat
            && self.store.bits.left(stk) == fp
        {
            Some(fp_len)
        } else if *stk_len >= fp_len {
            let ph64 = zs.pop_head64.load(Ordering::Relaxed);
            if fp_len.fits_u64() && fp_len.as_u64() <= 64 {
                let l8 = fp_len.as_u64() as u8;
                if ((stk_head64 ^ ph64) & mask_high_bits(l8)) == 0 {
                    Some(fp_len)
                } else {
                    None
                }
            } else if stk_head64 == ph64 && {
                let lo_fp = self.store.bits.lead_ones(fp);
                let lo_stk = self.store.bits.lead_ones(stk);
                let lo_ok = if lo_fp < fp_len {
                    lo_stk == lo_fp
                } else {
                    lo_stk >= fp_len
                };
                let hash_ok = if !lo_ok {
                    false
                } else if *stk_len == fp_len {
                    self.store.bits.h1(fp) == self.store.bits.h1(stk)
                        && self.store.bits.h2(fp) == self.store.bits.h2(stk)
                        && self.store.bits.trail_ones(fp) == self.store.bits.trail_ones(stk)
                } else if stk >= 3
                    && self.store.bits.kind(stk) == crate::bits::BitKind::Cat
                    && self.store.bits.length(self.store.bits.left(stk)) == fp_len
                {
                    let sl = self.store.bits.left(stk);
                    self.store.bits.h1(fp) == self.store.bits.h1(sl)
                        && self.store.bits.h2(fp) == self.store.bits.h2(sl)
                } else {
                    true
                };
                hash_ok
                    && self.bits().transport_range_sync(
                        fp,
                        &FlatLen::ZERO,
                        stk,
                        &FlatLen::ZERO,
                        &fp_len,
                    )
            } {
                Some(fp_len)
            } else {
                None
            }
        } else {
            let missing = fp_len.sub_ref(stk_len);
            if self.store.bits.trail_ones(fp) >= missing
                && (stk_len.is_zero()
                    || if stk_len.fits_u64() && stk_len.as_u64() <= 64 {
                        let l8 = stk_len.as_u64() as u8;
                        let ph64 = zs.pop_head64.load(Ordering::Relaxed);
                        ((stk_head64 ^ ph64) & mask_high_bits(l8)) == 0
                    } else {
                        self.bits().transport_range_sync(
                            fp,
                            &FlatLen::ZERO,
                            stk,
                            &FlatLen::ZERO,
                            stk_len,
                        )
                    })
            {
                Some(*stk_len)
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
        None
    }

    pub fn zentry_lookup(
        &mut self,
        rope_idx: u32,
        rev: bool,
        s: i32,
        stk: u32,
    ) -> (Option<(i32, u32, u32, FlatLen)>, usize) {
        self.stats.l1_steps += 1;
        self.stats.memo_lookup_steps += 1;
        let head = self.store.ropes[rope_idx as usize]
            .memo_head
            .load(Ordering::Acquire);
        if head == 0 {
            return (None, 0);
        }
        let want_key = (s << 1) | (rev as i32);
        let zleaf_h = self.store.zmemo.get_head(rope_idx, want_key, ZLEAF_LZ_BUCKET);
        let stk_lz = self.store.bits.lead_zeros(stk);
        let stk_lz_b = if stk_lz.fits_u64() && stk_lz.as_u64() < (ZLEAF_LZ_BUCKET as u64) {
            stk_lz.as_u64() as u32
        } else {
            ZLEAF_LZ_BUCKET - 1
        };
        let lz_h = self.store.zmemo.get_head(rope_idx, want_key, stk_lz_b);
        if zleaf_h.is_none() && lz_h.is_none() {
            return (None, 0);
        }
        let stk_len = self.store.bits.length(stk);
        let stk_head64 = self.store.bits.head64(stk);
        let mut chain_len = 0usize;

        if let Some(mut cur) = zleaf_h {
            while cur != 0 {
                chain_len += 1;
                if let Some(hit) = self.try_match_zentry(cur, want_key, stk, &stk_len, stk_head64) {
                    self.stats.zmemo_hits += 1;
                    return (Some(hit), chain_len);
                }
                cur = self.store.zentries.slots[cur as usize]
                    .key_next_idx
                    .load(Ordering::Relaxed);
            }
        }
        if let Some(mut cur) = lz_h {
            while cur != 0 {
                chain_len += 1;
                if let Some(hit) = self.try_match_zentry(cur, want_key, stk, &stk_len, stk_head64) {
                    self.stats.zmemo_hits += 1;
                    return (Some(hit), chain_len);
                }
                cur = self.store.zentries.slots[cur as usize]
                    .key_next_idx
                    .load(Ordering::Relaxed);
            }
        }
        (None, chain_len)
    }

    /// Strict-prefix-only ZEntry lookup for sound cylinder verification:
    /// matches `(s, p · *)` ONLY when `|full_pop| <= |p|` and `full_pop` is a literal prefix of `p`
    /// (NEVER assumes `1^∞` completion!). Returns `Some((s_out, q_owned))`.
    pub fn zentry_lookup_cyl(
        &mut self,
        rope_idx: u32,
        rev: bool,
        s: i32,
        p: u32,
    ) -> Option<(i32, u32)> {
        let head = self.store.ropes[rope_idx as usize]
            .memo_head
            .load(Ordering::Acquire);
        if head == 0 {
            return None;
        }
        let want_key = (s << 1) | (rev as i32);
        let zleaf_h = self.store.zmemo.get_head(rope_idx, want_key, ZLEAF_LZ_BUCKET);
        let p_len = self.store.bits.length(p);
        let p_lz = self.store.bits.lead_zeros(p);
        // Only check the non-all-zero `p_lz` bucket when `p` actually contains a `'1'` at index `p_lz`!
        let lz_h = if p_lz < p_len {
            let p_lz_b = if p_lz.fits_u64() && p_lz.as_u64() < (ZLEAF_LZ_BUCKET as u64) {
                p_lz.as_u64() as u32
            } else {
                ZLEAF_LZ_BUCKET - 1
            };
            self.store.zmemo.get_head(rope_idx, want_key, p_lz_b)
        } else {
            None
        };
        if zleaf_h.is_none() && lz_h.is_none() {
            return None;
        }
        let p_head64 = self.store.bits.head64(p);

        for bucket_head in [zleaf_h, lz_h] {
            if let Some(mut cur) = bucket_head {
                while cur != 0 {
                    let zs = &self.store.zentries.slots[cur as usize];
                    if zs.s_in_rev.load(Ordering::Relaxed) == want_key {
                        let fp = zs.full_pop_bit.load(Ordering::Relaxed);
                        let fp_len = self.store.bits.length(fp);
                        let matched = if fp == BIT_EMPTY {
                            true
                        } else if p_len >= fp_len {
                            let ph64 = zs.pop_head64.load(Ordering::Relaxed);
                            if fp_len.fits_u64() && fp_len.as_u64() <= 64 {
                                let l8 = fp_len.as_u64() as u8;
                                ((p_head64 ^ ph64) & mask_high_bits(l8)) == 0
                            } else {
                                p_head64 == ph64
                                    && self.bits().transport_range_sync(
                                        fp,
                                        &FlatLen::ZERO,
                                        p,
                                        &FlatLen::ZERO,
                                        &fp_len,
                                    )
                            }
                        } else {
                            false
                        };
                        if matched {
                            let s_out = zs.s_out.load(Ordering::Relaxed);
                            let push = zs.push_bit.load(Ordering::Relaxed);
                            let rem = self.bits().bit_drop(PassIdx::Share(p), &fp_len);
                            let q = if push == BIT_EMPTY {
                                rem
                            } else if rem == BIT_EMPTY {
                                self.store.bits.retain(push)
                            } else {
                                self.bits().bit_cat(PassIdx::Share(push), PassIdx::Move(rem))
                            };
                            return Some((s_out, q));
                        }
                    }
                    cur = zs.key_next_idx.load(Ordering::Relaxed);
                }
            }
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
        let lz_b = self.store.zentry_lz_bucket(full_pop);

        // O(1) duplicate & per-bucket chain cap check via `CTL_ZMEMO`!
        if let Some(mut cur) = self.store.zmemo.get_head(rope_idx, want_key, lz_b) {
            let mut count = 0usize;
            while cur != 0 {
                let zs = &self.store.zentries.slots[cur as usize];
                if zs.full_pop_bit.load(Ordering::Relaxed) == full_pop {
                    return;
                }
                count += 1;
                if count >= ZENTRY_MAX_KEY_CHAIN {
                    return;
                }
                cur = zs.key_next_idx.load(Ordering::Relaxed);
            }
        }

        let zidx = match self.store.zentries.alloc() {
            Some(i) => i,
            None => return,
        };
        let fp_ret = self.store.bits.retain(full_pop);
        let pu_ret = self.store.bits.retain(push);
        let zs = &self.store.zentries.slots[zidx as usize];
        zs.s_in_rev.store(want_key, Ordering::Relaxed);
        zs.s_out.store(s_out, Ordering::Relaxed);
        zs.full_pop_bit.store(fp_ret, Ordering::Relaxed);
        zs.push_bit.store(pu_ret, Ordering::Relaxed);
        zs.key_next_idx.store(0, Ordering::Relaxed);
        zs.pop_head64
            .store(self.store.bits.head64(fp_ret), Ordering::Relaxed);

        // Publish into O(1) `CTL_ZMEMO` per-`(rope_idx, want_key, lz4)` chain!
        let inserted = self
            .store
            .zmemo
            .prepend_head(rope_idx, want_key, lz_b, zidx, |old_head| {
                zs.key_next_idx.store(old_head, Ordering::Relaxed);
            });
        if !inserted {
            self.emit_era_bit(fp_ret);
            self.emit_era_bit(pu_ret);
            self.store.zentries.free(zidx);
            return;
        }

        // Prepend to rope's ownership reclamation chain (`memo_head`) for 100% leak-free teardown.
        let head_atom = &self.store.ropes[rope_idx as usize].memo_head;
        loop {
            let old = head_atom.load(Ordering::Acquire);
            zs.next_idx.store(old, Ordering::Relaxed);
            if head_atom
                .compare_exchange_weak(old, zidx, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
            {
                break;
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

    /// Lock-free write-once installation of a canonical (trailing-1-stripped) base point onto `rope`.
    /// Consumes `bit_owned` (+1 RC) and returns `bp_idx + 2` (or `0` for immortal `rope < 3`).
    #[inline]
    pub fn try_install_base_pt(&mut self, rope: u32, s_out: i32, bit_owned: u32) -> u32 {
        if rope < 3 {
            self.emit_era_bit(bit_owned);
            return 0;
        }
        let slot = &self.store.ropes[rope as usize];
        let existing = slot.base_pt_idx.load(Ordering::Acquire);
        if existing >= 2 {
            self.emit_era_bit(bit_owned);
            return existing;
        }
        if existing != 0
            || self.store.base_pts.live.load(Ordering::Relaxed)
                >= self.store.base_pts.capacity() / 2
        {
            self.emit_era_bit(bit_owned);
            return 0;
        }
        if slot
            .base_pt_idx
            .compare_exchange(0, 1, Ordering::AcqRel, Ordering::Acquire)
            .is_err()
        {
            self.emit_era_bit(bit_owned);
            let now = slot.base_pt_idx.load(Ordering::Acquire);
            return if now >= 2 { now } else { 0 };
        }
        let stripped = self.bits().bit_strip_ones(PassIdx::Move(bit_owned));
        let slen = self.store.bits.length(stripped);
        let slen_bits = slen.bit_len();
        if slen_bits > LCP_EXP_BIT_DISENGAGE_BITS {
            self.store.note_bit_len(slen_bits);
        }
        if slen > self.stats.max_bit_len {
            self.stats.max_bit_len = slen;
        }
        if s_out > self.stats.max_slot {
            self.stats.max_slot = s_out;
        }
        if let Some(bp_idx) = self.store.base_pts.try_alloc(s_out, stripped) {
            let val = bp_idx + 2;
            slot.base_pt_idx.store(val, Ordering::Release);
            val
        } else {
            self.emit_era_bit(stripped);
            slot.base_pt_idx.store(0, Ordering::Release);
            0
        }
    }

    /// Bounded O(1) point evaluator for `L0BkSlot` `base_pt_idx` propagation (zero leaks!).
    /// Takes borrowed `bit_borrowed`; returns `Some((s_out, bit_out_owned_stripped))`.
    #[inline]
    pub fn try_apply_o1(
        &mut self,
        rope: u32,
        rev: bool,
        s: i32,
        bit_borrowed: u32,
    ) -> Option<(i32, u32)> {
        let mut budget = 32u8;
        self.try_apply_o1_inner(rope, rev, s, bit_borrowed, &mut budget)
    }

    #[inline(never)]
    fn try_apply_o1_inner(
        &mut self,
        mut rope: u32,
        mut rev: bool,
        mut s: i32,
        bit_borrowed: u32,
        budget: &mut u8,
    ) -> Option<(i32, u32)> {
        let mut lift_acc = 0i32;
        while *budget > 0 {
            *budget -= 1;
            match self.store.kind(rope) {
                RopeKind::Id => {
                    let b = self.store.bits.retain(bit_borrowed);
                    return Some((s + lift_acc, b));
                }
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
            if s < lo {
                let b = self.store.bits.retain(bit_borrowed);
                return Some((s + lift_acc, b));
            }
            if s >= ts {
                let b = self.store.bits.retain(bit_borrowed);
                return Some((s + sh + lift_acc, b));
            }
            let rk = self.store.kind(rope);
            if s == lo && (rk == RopeKind::Cat || rk == RopeKind::Pow) {
                if let Some((p0, q0)) = self.store.lead0_pair_dir(rope, rev) {
                    if self.store.bits.lead_zeros_ge_u32(bit_borrowed, p0) {
                        self.stats.lead0_skips += 1;
                        let out = if p0 == q0 {
                            self.store.bits.retain(bit_borrowed)
                        } else if q0 > p0 {
                            let diff = q0 - p0;
                            let zs = if diff == 1 {
                                BIT_ZERO
                            } else {
                                self.bits().mk_bit_zeros(&FlatLen::from_u64(diff as u64))
                            };
                            if bit_borrowed == BIT_EMPTY {
                                zs
                            } else {
                                let c = self
                                    .bits()
                                    .bit_cat(PassIdx::Move(zs), PassIdx::Share(bit_borrowed));
                                self.bits().bit_strip_ones(PassIdx::Move(c))
                            }
                        } else {
                            let diff = p0 - q0;
                            let rem = self.bits().bit_drop(
                                PassIdx::Share(bit_borrowed),
                                &FlatLen::from_u64(diff as u64),
                            );
                            self.bits().bit_strip_ones(PassIdx::Move(rem))
                        };
                        return Some((s + lift_acc, out));
                    }
                }
            }
            match rk {
                RopeKind::Lift => {
                    let dm = self.store.m_or_d(rope);
                    lift_acc += dm;
                    s -= dm;
                    rope = self.store.left(rope);
                }
                RopeKind::BShift => {
                    let m = self.store.m_or_d(rope);
                    let bk = self.store.bshift_k(rope);
                    let eff_bwd = self.store.towards_b(rope) ^ rev;
                    if eff_bwd {
                        let r = s - m;
                        let out = if r > 0 {
                            let zs = self
                                .bits()
                                .mk_bit_zeros(&FlatLen::from_u64((bk - r) as u64));
                            let pref = self
                                .bits()
                                .bit_cat(PassIdx::Move(zs), PassIdx::Share(BIT_ONE));
                            if bit_borrowed == BIT_EMPTY {
                                self.bits().bit_strip_ones(PassIdx::Move(pref))
                            } else {
                                let c = self
                                    .bits()
                                    .bit_cat(PassIdx::Move(pref), PassIdx::Share(bit_borrowed));
                                self.bits().bit_strip_ones(PassIdx::Move(c))
                            }
                        } else {
                            let zs = self.bits().mk_bit_zeros(&FlatLen::from_u64(bk as u64));
                            if bit_borrowed == BIT_EMPTY {
                                zs
                            } else {
                                let c = self
                                    .bits()
                                    .bit_cat(PassIdx::Move(zs), PassIdx::Share(bit_borrowed));
                                self.bits().bit_strip_ones(PassIdx::Move(c))
                            }
                        };
                        return Some((m + lift_acc, out));
                    } else {
                        let lz = self.store.bits.lead_zeros(bit_borrowed);
                        let bk_u = FlatLen::from_u64(bk as u64);
                        if lz >= bk_u {
                            let rem = self.bits().bit_drop(PassIdx::Share(bit_borrowed), &bk_u);
                            let out = self.bits().bit_strip_ones(PassIdx::Move(rem));
                            return Some((m + lift_acc, out));
                        } else {
                            let lz_i32 = lz.as_u64() as i32;
                            let blen = self.store.bits.length(bit_borrowed);
                            let out = if lz == blen {
                                BIT_EMPTY
                            } else {
                                let drop_n = lz.add_ref(&FlatLen::ONE);
                                let rem = self
                                    .bits()
                                    .bit_drop(PassIdx::Share(bit_borrowed), &drop_n);
                                self.bits().bit_strip_ones(PassIdx::Move(rem))
                            };
                            return Some((m + bk - lz_i32 + lift_acc, out));
                        }
                    }
                }
                RopeKind::Cat => {
                    let (z_hit, _) = self.zentry_lookup(rope, rev, s, bit_borrowed);
                    if let Some((s_out, push, pop, drop_pos)) = z_hit {
                        self.emit_era_bit(pop);
                        let blen = self.store.bits.length(bit_borrowed);
                        let rem = if drop_pos == blen {
                            BIT_EMPTY
                        } else if drop_pos.is_zero() {
                            self.store.bits.retain(bit_borrowed)
                        } else {
                            self.bits().bit_drop(PassIdx::Share(bit_borrowed), &drop_pos)
                        };
                        let cat_b = if rem == BIT_EMPTY {
                            push
                        } else if push == BIT_EMPTY {
                            rem
                        } else {
                            self.bits().bit_cat(PassIdx::Move(push), PassIdx::Move(rem))
                        };
                        let out = self.bits().bit_strip_ones(PassIdx::Move(cat_b));
                        return Some((s_out + lift_acc, out));
                    }
                    if *budget >= 2 {
                        let (u1, r1, u2, r2) = if rev {
                            (self.store.right(rope), true, self.store.left(rope), true)
                        } else {
                            (self.store.left(rope), false, self.store.right(rope), false)
                        };
                        let (s1, b1) =
                            self.try_apply_o1_inner(u1, r1, s, bit_borrowed, budget)?;
                        let res2 = self.try_apply_o1_inner(u2, r2, s1, b1, budget);
                        self.emit_era_bit(b1);
                        return res2.map(|(s2, b2)| (s2 + lift_acc, b2));
                    }
                    return None;
                }
                RopeKind::Pow => {
                    let (z_hit, _) = self.zentry_lookup(rope, rev, s, bit_borrowed);
                    if let Some((s_out, push, pop, drop_pos)) = z_hit {
                        self.emit_era_bit(pop);
                        let blen = self.store.bits.length(bit_borrowed);
                        let rem = if drop_pos == blen {
                            BIT_EMPTY
                        } else if drop_pos.is_zero() {
                            self.store.bits.retain(bit_borrowed)
                        } else {
                            self.bits().bit_drop(PassIdx::Share(bit_borrowed), &drop_pos)
                        };
                        let cat_b = if rem == BIT_EMPTY {
                            push
                        } else if push == BIT_EMPTY {
                            rem
                        } else {
                            self.bits().bit_cat(PassIdx::Move(push), PassIdx::Move(rem))
                        };
                        let out = self.bits().bit_strip_ones(PassIdx::Move(cat_b));
                        return Some((s_out + lift_acc, out));
                    }
                    return None;
                }
                RopeKind::Id | RopeKind::Rev => unreachable!(),
            }
        }
        None
    }
}

// =============================================================================
// Lock-Free Multi-Core / GPU-Warp Layer-1 Worker (`L1Worker`)
// =============================================================================

pub struct L1Worker<'a> {
    pub store: &'a L1SlabStore,
    pub stats: LocalL1Stats,
    pub era: FlatEraRing,
    pub lcp_scratch: LcpScratch,
    pub deadline: Option<Instant>,
    pub timed_out: bool,
}

impl<'a> L1Worker<'a> {
    pub fn new(store: &'a L1SlabStore, era_cap: usize) -> Self {
        Self {
            store,
            stats: LocalL1Stats::default(),
            era: FlatEraRing::new(era_cap),
            lcp_scratch: LcpScratch::new(1024),
            deadline: None,
            timed_out: false,
        }
    }

    #[inline(always)]
    pub fn ctx(&mut self) -> RopeCtx<'_> {
        RopeCtx::new(self.store, &mut self.stats, &mut self.era, &mut self.lcp_scratch)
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

    /// `v0.9.2` (`68B2` / `Germs` §3) Exact sound `O(r)` `FixesGeOne` certifier checked STRICTLY on
    /// slots `>= 1` (NEVER enters slot `0`!): certifies `∀ x >= 1, rope(x) = x` by verifying
    /// `sh_exact(rope) == Some(0)`, `ts(rope) <= max_r`, and for every `s in 1..ts(rope)`,
    /// `eval_bbox(rope, false, s, BIT_EMPTY)` returns `(s, BIT_EMPTY, BIT_EMPTY, BIT_EMPTY)`.
    pub fn is_certified_fixes_ge_one(&mut self, rope: u32, max_r: i32) -> bool {
        if self.store.is_certified_fixes_ge_one_o1(rope) {
            return true;
        }
        if self.store.sh_exact(rope) != Some(0) {
            return false;
        }
        let ts = self.store.ts(rope);
        if ts < 0 || ts > max_r {
            return false;
        }
        for s in 1..ts {
            let (s_out, push, pop, rem) = self.eval_bbox(rope, false, s, BIT_EMPTY);
            let ok = s_out == s && push == BIT_EMPTY && pop == BIT_EMPTY && rem == BIT_EMPTY;
            if push != BIT_EMPTY {
                self.era.push_bit(push);
            }
            if pop != BIT_EMPTY {
                self.era.push_bit(pop);
            }
            if rem != BIT_EMPTY {
                self.era.push_bit(rem);
            }
            self.drain_era();
            if !ok {
                return false;
            }
        }
        true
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

    /// Three-way exact comparison of `p_ja(1)` vs `p_b(1)`:
    /// returns `0` (`ANN`), `-1` (`COMM: p_ja < p_b`), or `+1` (`COMM: p_ja > p_b`).
    pub fn eval_query_pair_post_stab_ord(&mut self, p_ja: u32, p_b: u32) -> i8 {
        use core::cmp::Ordering;
        let (s_a, b_a) = self.eval_base_mt(p_ja);
        let (s_b, b_b) = self.eval_base_mt(p_b);
        self.era.push_rope(p_ja);
        self.era.push_rope(p_b);

        self.stats.l1_steps += 2;
        self.stats.query_pair_steps += 2;
        let ord = if let Some(o) = self.store.compare_base_pts_fast_ord(s_a, b_a, s_b, b_b) {
            if o != Ordering::Equal && s_a == s_b {
                self.stats.transport_hash_rejects += 1;
            }
            o
        } else {
            self.ctx().bits().cmp_canon_point(s_a, b_a, s_b, b_b)
        };
        self.era.push_bit(b_a);
        self.era.push_bit(b_b);
        self.drain_era();
        match ord {
            Ordering::Less => -1,
            Ordering::Equal => 0,
            Ordering::Greater => 1,
        }
    }

    /// Evaluates `(rope^rev)(0, ε)` (canonical base point `o = 1`), using `eval_base_mt` for
    /// forward ropes and `CtlRevBasePtTable` for reverse ropes (ZERO `mk_rev` allocations!).
    pub fn eval_base_dir(&mut self, mut rope: u32, mut rev: bool) -> (i32, u32) {
        while self.store.kind(rope) == RopeKind::Rev {
            rope = self.store.left(rope);
            rev = !rev;
        }
        if !rev {
            return self.eval_base_mt(rope);
        }
        self.stats.l1_steps += 1;
        if rope == ROPE_ID {
            return (0, BIT_EMPTY);
        }
        if rope == ROPE_X0 {
            return (0, BIT_ZERO);
        }
        if rope == ROPE_DEL0_FWD {
            return (1, BIT_EMPTY);
        }
        let r_lo = self.store.lo(rope);
        if r_lo > 0 {
            self.stats.bbox_skips += 1;
            return (0, BIT_EMPTY);
        }
        if let Some(sh) = self.store.sh_exact(rope) {
            let ts_rev = self.store.ts(rope).saturating_add(sh);
            if ts_rev <= 1 && -sh >= 0 {
                self.stats.bbox_skips += 1;
                return (-sh, BIT_EMPTY);
            }
        }
        if r_lo == 0 {
            if let Some((0, q0)) = self.store.lead0_pair_dir(rope, true) {
                if q0 <= 1 {
                    self.stats.lead0_skips += 1;
                    return (0, if q0 == 0 { BIT_EMPTY } else { BIT_ZERO });
                }
            }
        }
        let r_uid = self.store.rope_uid(rope);
        if let Some((s_c, b_i, b_u)) = self.store.rev_base_pt_memo.get(r_uid) {
            if self.try_retain_bit_uid(b_i, b_u) {
                self.stats.memo_base_hits += 1;
                return (s_c, b_i);
            }
        }
        let (so, push, pop, rem) = if self.store.kind(rope) == RopeKind::Cat {
            let r = self.store.right(rope);
            let l = self.store.left(rope);
            let r_uid_right = self.store.rope_uid(r);
            if let Some((sr, br_i, br_u)) = self.store.rev_base_pt_memo.get(r_uid_right) {
                if self.try_retain_bit_uid(br_i, br_u) {
                    self.stats.l0_bp_shortcut_hits += 1;
                    let (so2, push2, pop2, rem2) = self.eval_bbox(l, true, sr, br_i);
                    (so2, push2, pop2, rem2)
                } else {
                    self.eval_bbox(rope, true, 0, BIT_EMPTY)
                }
            } else {
                self.eval_bbox(rope, true, 0, BIT_EMPTY)
            }
        } else {
            self.eval_bbox(rope, true, 0, BIT_EMPTY)
        };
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
        if !self.timed_out {
            let slen = self.store.bits.length(stripped);
            let slen_bits = slen.bit_len();
            if slen_bits > LCP_EXP_BIT_DISENGAGE_BITS {
                self.store.note_bit_len(slen_bits);
            }
            if slen > self.stats.max_bit_len {
                self.stats.max_bit_len = slen;
            }
            if so > self.stats.max_slot {
                self.stats.max_slot = so;
            }
            self.store
                .rev_base_pt_memo
                .insert(r_uid, so, stripped, self.store.bits.uid(stripped));
        }
        (so, stripped)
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
        if self.store.lo(w_ab) == 0 {
            if let Some((0, _)) = self.store.lead0_pair_dir(w_ab, false) {
                self.stats.lead0_skips += 1;
                self.stats.beta_o1_skips += 1;
                self.era.push_rope(w_ab);
                self.drain_era();
                return true;
            }
        }
        // Track 35I exact DyadInt Beta early exit (`ts <= 1`, `ts + sh <= 1`, `p0 >= 1 && q0 == 0`, Cat bounds!):
        if let Some(ans) = self.store.dyad_beta_decide(w_ab) {
            self.stats.dyad_beta_exits += 1;
            self.stats.beta_o1_skips += 1;
            self.era.push_rope(w_ab);
            self.drain_era();
            return ans;
        }
        // Track 36G BetaQuery 1-jet threshold cache (`w.uid -> bool`), gated on `< 32_768` live ropes:
        let use_beta_cache = self.store.rope_live.load(Ordering::Relaxed) < 32_768;
        let w_uid = if use_beta_cache {
            self.store.rope_uid(w_ab)
        } else {
            0
        };
        if use_beta_cache {
            if let Some(ans) = self.store.beta_thresh_memo.get(w_uid) {
                self.stats.beta_thresh_hits += 1;
                self.stats.beta_o1_skips += 1;
                self.era.push_rope(w_ab);
                self.drain_era();
                return ans;
            }
        }

        // Track 36G Step 1: Exact O(1) trailing `lo >= 1` suffix stripping (ZERO rope allocations!):
        // Since any V with `lo(V) >= 1` fixes `(0, 1]`, `(U · V)(o) <= o <=> U(o) <= V^{-1}(o) = o`.
        let (mut cur, mut cur_rev) = (w_ab, false);
        for _ in 0..8 {
            while self.store.kind(cur) == RopeKind::Rev {
                cur = self.store.left(cur);
                cur_rev = !cur_rev;
            }
            if self.store.kind(cur) == RopeKind::Cat {
                let (u, ru, v) = if cur_rev {
                    (self.store.right(cur), true, self.store.left(cur))
                } else {
                    (self.store.left(cur), false, self.store.right(cur))
                };
                if self.store.lo(v) >= 1 {
                    self.stats.beta_lo_strips += 1;
                    cur = u;
                    cur_rev = ru;
                    while self.store.kind(cur) == RopeKind::Rev {
                        cur = self.store.left(cur);
                        cur_rev = !cur_rev;
                    }
                    if cur == ROPE_ID || self.store.lo(cur) > 0 {
                        self.store.beta_thresh_memo.insert(w_uid, true);
                        self.era.push_rope(w_ab);
                        self.drain_era();
                        return true;
                    }
                    if let Some(sh) = self.store.sh_exact(cur) {
                        let (ts_eff, sh_eff) = if cur_rev {
                            (self.store.ts(cur).saturating_add(sh), -sh)
                        } else {
                            (self.store.ts(cur), sh)
                        };
                        if ts_eff == 0 {
                            let ans0 = sh_eff == 0;
                            self.store.beta_thresh_memo.insert(w_uid, ans0);
                            self.era.push_rope(w_ab);
                            self.drain_era();
                            return ans0;
                        }
                    }
                    if !cur_rev {
                        if let Some(ans0) = self.store.dyad_beta_decide(cur) {
                            self.stats.dyad_beta_exits += 1;
                            self.store.beta_thresh_memo.insert(w_uid, ans0);
                            self.era.push_rope(w_ab);
                            self.drain_era();
                            return ans0;
                        }
                        if cur >= 3 {
                            let bp = self.store.ropes[cur as usize]
                                .base_pt_idx
                                .load(Ordering::Acquire);
                            if bp >= 2 {
                                let s_c = self.store.base_pts.slots[(bp - 2) as usize]
                                    .s_out
                                    .load(Ordering::Relaxed);
                                let ans0 = s_c == 0;
                                self.stats.memo_base_hits += 1;
                                self.store.beta_thresh_memo.insert(w_uid, ans0);
                                self.era.push_rope(w_ab);
                                self.drain_era();
                                return ans0;
                            }
                            if let Some(ans0) =
                                self.store.beta_thresh_memo.get(self.store.rope_uid(cur))
                            {
                                self.stats.beta_thresh_hits += 1;
                                self.store.beta_thresh_memo.insert(w_uid, ans0);
                                self.era.push_rope(w_ab);
                                self.drain_era();
                                return ans0;
                            }
                        }
                    }
                    continue;
                }
            }
            break;
        }
        while self.store.kind(cur) == RopeKind::Rev {
            cur = self.store.left(cur);
            cur_rev = !cur_rev;
        }

        // Track 36G Step 2: Exact `BetaQuery` Half-Space Dualization:
        //   `slot((U · V)(o)) == 0  <==>  (U · V)(o) <= o  <==>  U(o) <= V^{-1}(o)`!
        // Evaluates BOTH halves solely at the canonical origin `o = (0, ε)` so `base_pt` &
        // `rev_base_pt` caches stay maximally shared across all `BetaQuery` and `PairQuery` calls!
        // Gated on `use_beta_cache && !exp_bit_regime` so giant >32k-rope / exponential-bit runs
        // (`idx=884`, `Comm4_Sq(3..4)`) avoid cold reverse-direction ZEntry misses!
        if use_beta_cache
            && !self.store.exp_bit_regime.load(Ordering::Relaxed)
            && self.store.kind(cur) == RopeKind::Cat
        {
            let (u, ru, v, rv) = if cur_rev {
                (self.store.right(cur), true, self.store.left(cur), true)
            } else {
                (self.store.left(cur), false, self.store.right(cur), false)
            };
            if self.store.depth(v) >= 2 {
                self.stats.beta_dual_splits += 1;
                let (s_l, b_l) = self.eval_base_dir(u, ru);
                let (s_r, b_r) = self.eval_base_dir(v, !rv);
                let ans = self.ctx().bits().cmp_canon_point(s_l, b_l, s_r, b_r)
                    != core::cmp::Ordering::Greater;
                self.era.push_bit(b_l);
                self.era.push_bit(b_r);
                self.stats.l1_steps += 1;
                self.stats.query_beta_steps += 1;
                if !self.timed_out {
                    self.store.beta_thresh_memo.insert(w_uid, ans);
                    if !cur_rev && cur != w_ab {
                        self.store
                            .beta_thresh_memo
                            .insert(self.store.rope_uid(cur), ans);
                    }
                }
                self.era.push_rope(w_ab);
                self.drain_era();
                return ans;
            }
        }

        let (s_out, b_out) = self.eval_base_dir(cur, cur_rev);
        let ans = s_out == 0;
        if !self.timed_out {
            self.store.beta_thresh_memo.insert(w_uid, ans);
            if !cur_rev && cur != w_ab {
                self.store
                    .beta_thresh_memo
                    .insert(self.store.rope_uid(cur), ans);
            }
        }
        self.era.push_rope(w_ab);
        self.era.push_bit(b_out);
        self.stats.l1_steps += 1;
        self.stats.query_beta_steps += 1;
        self.drain_era();
        ans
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
        // Track 35I O(1) immortal-constant exact basepoints (ZERO BasePtSlab allocation!):
        let r_lo = self.store.lo(rope);
        if r_lo > 0 {
            self.stats.bbox_skips += 1;
            return (0, BIT_EMPTY);
        }
        if self.store.ts(rope) <= 1 {
            if let Some(sh) = self.store.sh_exact(rope) {
                if sh >= 0 {
                    self.stats.bbox_skips += 1;
                    return (sh, BIT_EMPTY);
                }
            }
        }
        if r_lo == 0 {
            if let Some((0, q0)) = self.store.lead0_pair(rope) {
                if q0 <= 1 {
                    self.stats.lead0_skips += 1;
                    return (0, if q0 == 0 { BIT_EMPTY } else { BIT_ZERO });
                }
            }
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
                        if let Some(dl) = self.deadline {
                            if Instant::now() >= dl {
                                self.timed_out = true;
                                return (0, BIT_EMPTY);
                            }
                        }
                        std::thread::yield_now();
                        spins = 0;
                    }
                    st = slot.base_pt_idx.load(Ordering::Acquire);
                }
            }
        }

        self.stats.memo_misses += 1;
        // Breakthrough 1: O(1) prefix-chaining in `eval_base_mt` (non-recursive / bounded stack!).
        let (s_out, stripped) = if self.store.kind(rope) == RopeKind::Cat {
            let l = self.store.left(rope);
            let r = self.store.right(rope);
            if l == ROPE_X0
                && self.store.kind(r) == RopeKind::Lift
                && self.store.m_or_d(r) == 1
            {
                let q = self.store.left(r);
                if let Some((sq, bq, _)) = self.store.get_base_pt_cached(q, 0) {
                    self.stats.l0_bp_shortcut_hits += 1;
                    (sq + 1, self.store.bits.retain(bq))
                } else {
                    let (so, push, pop, rem) = self.eval_bbox(q, false, 0, BIT_EMPTY);
                    self.stats.l1_steps += 1;
                    self.stats.memo_write_steps += 1;
                    let st_b = {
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
                    self.stats.l0_bp_shortcut_hits += 1;
                    (so + 1, st_b)
                }
            } else if let Some((sl, bl, _)) = self.store.get_base_pt_cached(l, 0) {
                self.stats.l0_bp_shortcut_hits += 1;
                self.eval_point_sync(r, sl, bl)
            } else {
                let (so, push, pop, rem) = self.eval_bbox(rope, false, 0, BIT_EMPTY);
                self.stats.l1_steps += 1;
                self.stats.memo_write_steps += 1;
                let st_b = {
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
                (so, st_b)
            }
        } else {
            let (so, push, pop, rem) = self.eval_bbox(rope, false, 0, BIT_EMPTY);
            self.stats.l1_steps += 1;
            self.stats.memo_write_steps += 1;
            let st_b = {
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
            (so, st_b)
        };
        if self.timed_out {
            slot.base_pt_idx.store(0, Ordering::Release);
            return (s_out, stripped);
        }
        let slen = self.store.bits.length(stripped);
        let slen_bits = slen.bit_len();
        if slen_bits > LCP_EXP_BIT_DISENGAGE_BITS {
            self.store.note_bit_len(slen_bits);
        }
        if slen > self.stats.max_bit_len {
            self.stats.max_bit_len = slen;
        }
        if s_out > self.stats.max_slot {
            self.stats.max_slot = s_out;
        }
        let b_cached = self.store.bits.retain(stripped);
        if let Some(bp_idx) = self.store.base_pts.try_alloc(s_out, b_cached) {
            slot.base_pt_idx.store(bp_idx + 2, Ordering::Release);
        } else {
            self.era.push_bit(b_cached);
            slot.base_pt_idx.store(0, Ordering::Release);
        }
        (s_out, stripped)
    }

    /// Exact `1^∞`-aware prefix match helper for `CtlCoreJetTable` (mirrors `try_match_zentry`).
    #[inline]
    fn match_pop_against_stk(
        &mut self,
        fp: u32,
        pop_head64: u64,
        stk: u32,
        stk_len: &FlatLen,
        stk_head64: u64,
    ) -> Option<FlatLen> {
        if fp == BIT_EMPTY {
            return Some(FlatLen::ZERO);
        }
        let fp_len = self.store.bits.length(fp);
        if fp_len <= *stk_len {
            if if fp_len.fits_u64() && fp_len.as_u64() <= 64 {
                let l8 = fp_len.as_u64() as u8;
                ((stk_head64 ^ pop_head64) & mask_high_bits(l8)) == 0
            } else {
                stk_head64 == pop_head64
                    && self.ctx().bits().transport_range_sync(
                        fp,
                        &FlatLen::ZERO,
                        stk,
                        &FlatLen::ZERO,
                        &fp_len,
                    )
            } {
                Some(fp_len)
            } else {
                None
            }
        } else {
            let missing = fp_len.sub_ref(stk_len);
            if self.store.bits.trail_ones(fp) >= missing
                && (stk_len.is_zero()
                    || if stk_len.fits_u64() && stk_len.as_u64() <= 64 {
                        let l8 = stk_len.as_u64() as u8;
                        ((stk_head64 ^ pop_head64) & mask_high_bits(l8)) == 0
                    } else {
                        self.ctx().bits().transport_range_sync(
                            fp,
                            &FlatLen::ZERO,
                            stk,
                            &FlatLen::ZERO,
                            stk_len,
                        )
                    })
            {
                Some(*stk_len)
            } else {
                None
            }
        }
    }

    pub fn eval_bbox(
        &mut self,
        mut rope: u32,
        mut rev: bool,
        mut s: i32,
        stk: u32,
    ) -> (i32, u32, u32, u32) {
        if self.era.len() >= 1024 {
            self.drain_era();
        }
        let stk_was_empty = stk == BIT_EMPTY;
        let mut out_shift_acc = 0i32;
        let mut cat_strips = 0u32;
        let mut orig_cat_rope = 0u32;
        let mut orig_cat_rev = false;
        let mut orig_cat_s = 0i32;
        let mut orig_cat_shift_base = 0i32;
        let mut min_guard_pop: u32 = BIT_EMPTY;
        let mut retained_fwd_rope: u32 = ROPE_ID;
        let (s_core, mut push, mut pop, mut rem) = loop {
            if self.timed_out {
                break (s, BIT_EMPTY, BIT_EMPTY, stk);
            }
            if let Some(dl) = self.deadline {
                if (self.stats.l1_steps & 4095) == 0 && Instant::now() >= dl {
                    self.timed_out = true;
                    break (s, BIT_EMPTY, BIT_EMPTY, stk);
                }
            }
            self.stats.l1_steps += 1;
            self.stats.bbox_steps += 1;
            match self.store.kind(rope) {
                RopeKind::Id => break (s, BIT_EMPTY, BIT_EMPTY, stk),
                RopeKind::Rev => {
                    rope = self.store.left(rope);
                    rev = !rev;
                    continue;
                }
                _ => {}
            }
            let sh_exact_cur = self.store.sh_exact(rope);
            let (lo, ts, sh) = if rev {
                (
                    self.store.lo(rope),
                    self.store.ts(rope).saturating_add(self.store.sh(rope)),
                    -self.store.sh(rope),
                )
            } else {
                (self.store.lo(rope), self.store.ts(rope), self.store.sh(rope))
            };
            if s < lo || (s >= ts && sh_exact_cur.is_some()) {
                self.stats.bbox_skips += 1;
                let s_out = if s < lo { s } else { s + sh };
                break (s_out, BIT_EMPTY, BIT_EMPTY, stk);
            }
            let k = self.store.kind(rope);
            if k == RopeKind::Lift {
                // Track 35L zero-recursion Lift stripping directly into canonical inner core!
                let dm = self.store.m_or_d(rope);
                out_shift_acc += dm;
                s -= dm;
                rope = self.store.left(rope);
                self.stats.inert_wrapper_strips += 1;
                continue;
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
                    break (m, push, BIT_EMPTY, stk);
                }
                self.stats.l1_steps += 1;
                self.stats.dpda_s0_steps += 1;
                if eff_bwd {
                    let push = self.ctx().bits().mk_bit_zeros(&FlatLen::from_u64(bk as u64));
                    break (m, push, BIT_EMPTY, stk);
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
                    break (m, BIT_EMPTY, pop, rem);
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
                break (m + bk - lz_i32, BIT_EMPTY, pop, rem);
            }

            // v0.5.0 Upgrade 1 (Track 33D): Zero-alloc O(1) Left-Boundary Leading-`0` fast-path
            // when `p0 == 0 && q0 <= 1` (immortal BIT_EMPTY/BIT_ZERO: 0 allocs, faster than orbit_memo!).
            let lead0_hit = if s == lo {
                self.store.lead0_pair_dir(rope, rev)
            } else {
                None
            };
            if let Some((0, q0)) = lead0_hit {
                if q0 <= 1 {
                    self.stats.lead0_skips += 1;
                    self.stats.bbox_skips += 1;
                    let push = if q0 == 0 { BIT_EMPTY } else { BIT_ZERO };
                    break (s, push, BIT_EMPTY, stk);
                }
            }

            // Breakthrough 2: O(1) flat-slab preallocated Transition-Memo (`CtlOrbitTable`)!
            // Checked BEFORE inert stripping & interior shortcut so hot states hit in O(1)!
            // Zero cold-miss overhead: if `memo_head == 0`, this rope has never been memoized!
            let has_memo = self.store.ropes[rope as usize]
                .memo_head
                .load(Ordering::Relaxed)
                != 0;
            let use_orbit = self.store.rope_live.load(Ordering::Relaxed) < 32_768;
            let mut rope_uid = 0u64;
            let mut stk_uid = 0u64;
            if has_memo && use_orbit {
                rope_uid = self.store.rope_uid(rope);
                stk_uid = self.store.bits.uid(stk);
                if let Some((s_out, pu_i, pu_u, po_i, po_u, rm_i, rm_u)) =
                    self.store.orbit_memo.get(rope_uid, rev, s, stk_uid)
                {
                    if self.try_retain_bit_uid(pu_i, pu_u) {
                        if self.try_retain_bit_uid(po_i, po_u) {
                            if self.try_retain_bit_uid(rm_i, rm_u) {
                                self.era.push_bit(stk);
                                self.stats.orbit_memo_hits += 1;
                                self.stats.memo_ztrie_hits += 1;
                                break (s_out, pu_i, po_i, rm_i);
                            }
                            self.era.push_bit(po_i);
                        }
                        self.era.push_bit(pu_i);
                    }
                }
            }

            // v0.5.0 Upgrade 1 (Track 33D): General O(1) Left-Boundary Leading-`0` Affine Skip at `s == lo`!
            if let Some((p0, q0)) = lead0_hit {
                if self.store.bits.lead_zeros_ge_u32(stk, p0) {
                    self.stats.lead0_skips += 1;
                    self.stats.bbox_skips += 1;
                    let (push, pop, rem) = {
                        let mut ctx = self.ctx();
                        let push = match q0 {
                            0 => BIT_EMPTY,
                            1 => BIT_ZERO,
                            _ => ctx.bits().mk_bit_zeros(&FlatLen::from_u64(q0 as u64)),
                        };
                        let (pop, rem) = if p0 == 0 {
                            (BIT_EMPTY, stk)
                        } else {
                            let pu = FlatLen::from_u64(p0 as u64);
                            let pop = if p0 == 1 {
                                BIT_ZERO
                            } else {
                                ctx.bits().mk_bit_zeros(&pu)
                            };
                            let rem = ctx.bits().bit_drop(PassIdx::Move(stk), &pu);
                            (pop, rem)
                        };
                        (push, pop, rem)
                    };
                    break (s, push, pop, rem);
                }
            }

            // Lock-free write-once interior shortcut on deep imbalanced Cat!
            // Track 30C discovery: re-parenthesizing mixed-polarity DAGs destroys hash-consed
            // sub-DAG `ZEntry` sharing (`2x` regression on `AltB68B0101_S1` / `Min_B68F0_Lin`),
            // so skip interior shortcuts on small mixed-polarity DAGs!
            if k == RopeKind::Cat
                && self.store.depth(rope) >= SHORTCUT_MIN_DEPTH
                && (self.store.depth(rope) >= 128
                    || !(self.store.pol_bits(rope) == ROPE_POL_MASK
                        && self.store.rope_live.load(Ordering::Relaxed) < 16_384))
            {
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

            // Lock-free ZEntry lookup (exact 1-level Flat-Slab Z-Trie via `CTL_ZMEMO`!)
            let (z_hit, chain_len) = if has_memo {
                self.ctx().zentry_lookup(rope, rev, s, stk)
            } else {
                (None, 0)
            };
            if let Some((s_out, push, pop, drop_pos)) = z_hit {
                let stk_len = self.store.bits.length(stk);
                let rem = if drop_pos.is_zero() {
                    stk
                } else if drop_pos == stk_len {
                    self.era.push_bit(stk);
                    BIT_EMPTY
                } else if stk >= 3
                    && self.store.bits.kind(stk) == crate::bits::BitKind::Cat
                    && self.store.bits.left(stk) == pop
                {
                    let r = self.store.bits.retain(self.store.bits.right(stk));
                    self.era.push_bit(stk);
                    r
                } else {
                    self.ctx().bits().bit_drop(PassIdx::Move(stk), &drop_pos)
                };
                if use_orbit && (chain_len >= 2 || self.store.depth(rope) >= 4) {
                    self.store.orbit_memo.insert(
                        rope_uid,
                        rev,
                        s,
                        stk_uid,
                        s_out,
                        push,
                        self.store.bits.uid(push),
                        pop,
                        self.store.bits.uid(pop),
                        rem,
                        self.store.bits.uid(rem),
                    );
                }
                break (s_out, push, pop, rem);
            }

            // v0.6.0 Upgrade 3A (Track 35L): Exact O(1) Inert-`Cat` Wrapper Stripping (on ZEntry miss)!
            // Checked AFTER O(1) orbit/lead0/zentry hits so hot memoized wrappers never re-peel,
            // while cold/one-shot wrappers peel inert children with 0 recursion and 0 compose_tuples!
            if k == RopeKind::Cat {
                let (u1, r1, u2, r2) = if rev {
                    (self.store.right(rope), true, self.store.left(rope), true)
                } else {
                    (self.store.left(rope), false, self.store.right(rope), false)
                };
                let sh1_exact = self.store.sh_exact(u1);
                let (lo1, ts1, sh1) = if r1 {
                    let raw_sh = self.store.sh(u1);
                    (
                        self.store.lo(u1),
                        self.store.ts(u1).saturating_add(raw_sh),
                        -raw_sh,
                    )
                } else {
                    (self.store.lo(u1), self.store.ts(u1), self.store.sh(u1))
                };
                if s < lo1 {
                    if cat_strips == 0 {
                        orig_cat_rope = rope;
                        orig_cat_rev = rev;
                        orig_cat_s = s;
                        orig_cat_shift_base = out_shift_acc;
                    }
                    cat_strips += 1;
                    rope = u2;
                    rev = r2;
                    self.stats.inert_wrapper_strips += 1;
                    self.stats.bbox_skips += 1;
                    continue;
                }
                // Track 36E: O(1) Sub-slot dyadic-prefix local-`id` stripping via packed `lead0`
                // (`p0 == q0` at `s == lo1` => `u1` is literal `id` on sub-slot `(lo1, 0^{p0}*)` = `(lo1, lo1 + 2^{-p0}]`)!
                if use_orbit && s == lo1 {
                    if let Some((p0, q0)) = self.store.lead0_pair_dir(u1, r1) {
                        if p0 == q0 && (p0 == 0 || self.store.bits.lead_zeros_ge_u32(stk, p0)) {
                            if cat_strips == 0 {
                                orig_cat_rope = rope;
                                orig_cat_rev = rev;
                                orig_cat_s = s;
                                orig_cat_shift_base = out_shift_acc;
                            }
                            cat_strips += 1;
                            if p0 > 0 {
                                let g_pop = if p0 == 1 {
                                    BIT_ZERO
                                } else {
                                    self.ctx()
                                        .bits()
                                        .mk_bit_zeros(&FlatLen::from_u64(p0 as u64))
                                };
                                if min_guard_pop == BIT_EMPTY
                                    || self.store.bits.length(g_pop)
                                        > self.store.bits.length(min_guard_pop)
                                {
                                    if min_guard_pop >= 3 {
                                        self.era.push_bit(min_guard_pop);
                                    }
                                    min_guard_pop = g_pop;
                                } else {
                                    self.era.push_bit(g_pop);
                                }
                            }
                            rope = u2;
                            rev = r2;
                            self.stats.lead0_skips += 1;
                            self.stats.inert_wrapper_strips += 1;
                            self.stats.bbox_skips += 1;
                            continue;
                        }
                    }
                }
                if sh1_exact.is_some() && s >= ts1 {
                    if cat_strips == 0 {
                        orig_cat_rope = rope;
                        orig_cat_rev = rev;
                        orig_cat_s = s;
                        orig_cat_shift_base = out_shift_acc;
                    }
                    cat_strips += 1;
                    s += sh1;
                    rope = u2;
                    rev = r2;
                    self.stats.inert_wrapper_strips += 1;
                    self.stats.bbox_skips += 1;
                    continue;
                }
                let sh2_exact = self.store.sh_exact(u2);
                let (lo2, ts2, sh2) = if r2 {
                    let raw_sh = self.store.sh(u2);
                    (
                        self.store.lo(u2),
                        self.store.ts(u2).saturating_add(raw_sh),
                        -raw_sh,
                    )
                } else {
                    (self.store.lo(u2), self.store.ts(u2), self.store.sh(u2))
                };
                if sh1_exact.is_some()
                    && ts1 < (INF_I32 / 2)
                    && (ts1 as i64) + (sh1 as i64) <= (lo2 as i64)
                {
                    if cat_strips == 0 {
                        orig_cat_rope = rope;
                        orig_cat_rev = rev;
                        orig_cat_s = s;
                        orig_cat_shift_base = out_shift_acc;
                    }
                    cat_strips += 1;
                    rope = u1;
                    rev = r1;
                    self.stats.inert_wrapper_strips += 1;
                    self.stats.bbox_skips += 1;
                    continue;
                }
                if sh2_exact.is_some() && lo1 >= ts2 {
                    if cat_strips == 0 {
                        orig_cat_rope = rope;
                        orig_cat_rev = rev;
                        orig_cat_s = s;
                        orig_cat_shift_base = out_shift_acc;
                    }
                    cat_strips += 1;
                    out_shift_acc += sh2;
                    rope = u1;
                    rev = r1;
                    self.stats.inert_wrapper_strips += 1;
                    self.stats.bbox_skips += 1;
                    continue;
                }
            }

            // v0.7.0 Upgrade 2 (Track 36E): Prefix-Guarded Online Local-`id` / Pure-Shift Core Forwarding
            // (`CtlLocalIdForwardTable`) with Path Compression!
            // Collapses `Θ(m)`-deep sub-slot local-`id` & pure-shift wrapper cascades `U_t · ... · U_1 · H`
            // straight to the shared active core `H` in O(1) with ZERO wasted speculative work!
            if k == RopeKind::Cat && rope >= 3 && use_orbit {
                let fwd_ruid = if rope_uid != 0 {
                    rope_uid
                } else {
                    let u = self.store.rope_uid(rope);
                    rope_uid = u;
                    u
                };
                let stk_lz = self.store.bits.lead_zeros(stk);
                let stk_lz_b = if stk_lz.fits_u64() && stk_lz.as_u64() < (ZLEAF_LZ_BUCKET as u64) {
                    stk_lz.as_u64() as u32
                } else {
                    ZLEAF_LZ_BUCKET - 1
                };
                let stk_len = self.store.bits.length(stk);
                let stk_head64 = self.store.bits.head64(stk);
                let probe_buckets = if stk_lz_b == ZLEAF_LZ_BUCKET {
                    [ZLEAF_LZ_BUCKET, ZLEAF_LZ_BUCKET]
                } else {
                    [stk_lz_b, ZLEAF_LZ_BUCKET]
                };
                let n_buckets = if stk_lz_b == ZLEAF_LZ_BUCKET { 1 } else { 2 };
                let mut left_fwd_hit: Option<(u32, bool, i32, i32, u32)> = None;
                'fwd_probe: for &lb in &probe_buckets[..n_buckets] {
                    let (ways, wlen) = self
                        .store
                        .local_id_fwd_memo
                        .get_ways(fwd_ruid, rev, s, lb);
                    for entry in &ways[..wlen] {
                        if entry.fwd_kind != FWD_KIND_LEFT_ID || entry.target_idx == rope {
                            continue;
                        }
                        if !self.try_retain_bit_uid(entry.guard_pop_idx, entry.guard_pop_uid) {
                            continue;
                        }
                        let matched = self
                            .match_pop_against_stk(
                                entry.guard_pop_idx,
                                entry.guard_pop_head64,
                                stk,
                                &stk_len,
                                stk_head64,
                            )
                            .is_some();
                        if !matched {
                            self.era.push_bit(entry.guard_pop_idx);
                            continue;
                        }
                        let tgt_ok = if entry.target_idx < 3 {
                            (entry.target_idx as u64) == entry.target_uid
                        } else if self.store.try_retain_rope(entry.target_idx) {
                            if self.store.rope_uid(entry.target_idx) == entry.target_uid {
                                true
                            } else {
                                self.era.push_rope(entry.target_idx);
                                false
                            }
                        } else {
                            false
                        };
                        if tgt_ok {
                            left_fwd_hit = Some((
                                entry.target_idx,
                                entry.target_rev,
                                entry.in_shift,
                                entry.out_shift_or_s,
                                entry.guard_pop_idx,
                            ));
                            break 'fwd_probe;
                        }
                        self.era.push_bit(entry.guard_pop_idx);
                    }
                }
                if let Some((tgt_idx, tgt_rev, in_sh, out_sh, g_pop)) = left_fwd_hit {
                    if cat_strips == 0 {
                        orig_cat_rope = rope;
                        orig_cat_rev = rev;
                        orig_cat_s = s;
                        orig_cat_shift_base = out_shift_acc;
                    }
                    cat_strips += 1;
                    if g_pop != BIT_EMPTY {
                        if min_guard_pop == BIT_EMPTY
                            || self.store.bits.length(g_pop)
                                > self.store.bits.length(min_guard_pop)
                        {
                            if min_guard_pop >= 3 {
                                self.era.push_bit(min_guard_pop);
                            }
                            min_guard_pop = g_pop;
                        } else {
                            self.era.push_bit(g_pop);
                        }
                    }
                    if retained_fwd_rope >= 3 {
                        self.era.push_rope(retained_fwd_rope);
                    }
                    retained_fwd_rope = if tgt_idx >= 3 { tgt_idx } else { ROPE_ID };
                    s += in_sh;
                    out_shift_acc += out_sh;
                    rope = tgt_idx;
                    rev = tgt_rev;
                    self.stats.local_id_fwd_hits += 1;
                    continue;
                }
            }

            // v0.6.0 Upgrade 3B (Track 35L): Flat-Slab Global Cross-Node Shift-Invariant Canonical-Core 1-Jet Cache!
            // Zero-overhead gate on large DAGs (`rope_live >= 16_384` exits in 1 relaxed load!).
            let rope_dep = self.store.depth(rope);
            let core_jet_eligible = rope >= 3
                && k == RopeKind::Cat
                && (2..=8).contains(&rope_dep)
                && self.store.unfolded_len(rope) <= 24
                && lo < (INF_I32 / 2)
                && self.store.rope_live.load(Ordering::Relaxed) < 16_384;
            let mut canon_hash_opt: Option<u64> = None;
            if core_jet_eligible {
                canon_hash_opt = self.store.shift_canon_hash(rope);
                if let Some(ch) = canon_hash_opt {
                    let s_rel = s - lo;
                    let stk_lz = self.store.bits.lead_zeros(stk);
                    let stk_lz_b = if stk_lz.fits_u64() && stk_lz.as_u64() < (ZLEAF_LZ_BUCKET as u64)
                    {
                        stk_lz.as_u64() as u32
                    } else {
                        ZLEAF_LZ_BUCKET - 1
                    };
                    let stk_len = self.store.bits.length(stk);
                    let stk_head64 = self.store.bits.head64(stk);
                    let mut cj_hit: Option<(i32, u32, u32, FlatLen)> = None;
                    let probe_buckets = if stk_lz_b == ZLEAF_LZ_BUCKET {
                        [ZLEAF_LZ_BUCKET, ZLEAF_LZ_BUCKET]
                    } else {
                        [stk_lz_b, ZLEAF_LZ_BUCKET]
                    };
                    let n_buckets = if stk_lz_b == ZLEAF_LZ_BUCKET { 1 } else { 2 };
                    'cj_probe: for &lb in &probe_buckets[..n_buckets] {
                        let (ways, wlen) = self.store.core_jet_memo.get_ways(ch, rev, s_rel, lb);
                        for entry in &ways[..wlen] {
                            if entry.rep_idx == rope {
                                continue;
                            }
                            if !self.try_retain_bit_uid(entry.pop_idx, entry.pop_uid) {
                                continue;
                            }
                            let drop_opt = self.match_pop_against_stk(
                                entry.pop_idx,
                                entry.pop_head64,
                                stk,
                                &stk_len,
                                stk_head64,
                            );
                            let Some(drop_pos) = drop_opt else {
                                self.era.push_bit(entry.pop_idx);
                                continue;
                            };
                            if !self.try_retain_bit_uid(entry.push_idx, entry.push_uid) {
                                self.era.push_bit(entry.pop_idx);
                                continue;
                            }
                            let rep_ok = self.store.try_retain_rope(entry.rep_idx);
                            if !rep_ok {
                                self.era.push_bit(entry.push_idx);
                                self.era.push_bit(entry.pop_idx);
                                continue;
                            }
                            let equiv = self.store.rope_uid(entry.rep_idx) == entry.rep_uid
                                && self.store.shift_equiv_ropes(
                                    entry.rep_idx,
                                    entry.rep_lo,
                                    rope,
                                    lo,
                                );
                            self.era.push_rope(entry.rep_idx);
                            if equiv {
                                cj_hit = Some((
                                    lo + entry.s_out_rel,
                                    entry.push_idx,
                                    entry.pop_idx,
                                    drop_pos,
                                ));
                                break 'cj_probe;
                            }
                            self.era.push_bit(entry.push_idx);
                            self.era.push_bit(entry.pop_idx);
                        }
                    }
                    if let Some((s_out, push, pop, drop_pos)) = cj_hit {
                        let rem = if drop_pos.is_zero() {
                            stk
                        } else if drop_pos == stk_len {
                            self.era.push_bit(stk);
                            BIT_EMPTY
                        } else {
                            self.ctx().bits().bit_drop(PassIdx::Move(stk), &drop_pos)
                        };
                        self.ctx().zentry_insert(rope, rev, s, pop, s_out, push);
                        self.stats.core_jet_hits += 1;
                        self.stats.memo_ztrie_hits += 1;
                        break (s_out, push, pop, rem);
                    }
                }
            }

            self.stats.memo_misses += 1;

            if use_orbit && !has_memo && (rope_dep >= 3 || k == RopeKind::Pow) {
                rope_uid = self.store.rope_uid(rope);
                stk_uid = self.store.bits.uid(stk);
            }
            let mut fwd_install_left: Option<(u32, bool, i32, u32)> = None;
            let mut res = if k == RopeKind::Pow {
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
                if !self.timed_out && use_orbit && rope >= 3 {
                    // Local-`id` (delta == 0) OR local pure slot-shift (pop == push, delta = t1.0 - s)!
                    let u1_pure_shift =
                        t1.1 == t1.2 || self.ctx().bits().bit_eq_sync(t1.1, t1.2);
                    if u1_pure_shift {
                        let g_pop = self.store.bits.retain(t1.2);
                        fwd_install_left = Some((u2, r2, t1.0 - s, g_pop));
                    }
                }
                self.ctx().compose_tuples(t1, t2)
            };

            if let Some((u2, r2, u1_delta, g_pop)) = fwd_install_left {
                let r_uid = if rope_uid != 0 {
                    rope_uid
                } else {
                    let u = self.store.rope_uid(rope);
                    rope_uid = u;
                    u
                };
                let mut tgt = u2;
                let mut tgt_rev = r2;
                let mut in_sh = u1_delta;
                let mut out_sh = 0i32;
                loop {
                    match self.store.kind(tgt) {
                        RopeKind::Rev => {
                            tgt = self.store.left(tgt);
                            tgt_rev = !tgt_rev;
                        }
                        RopeKind::Lift => {
                            let dm = self.store.m_or_d(tgt);
                            in_sh -= dm;
                            out_sh += dm;
                            tgt = self.store.left(tgt);
                        }
                        _ => break,
                    }
                }
                let mut final_guard = g_pop;
                // Path-compress through `tgt` if `tgt` itself already forwards via `LEFT_ID`!
                if tgt >= 3 {
                    let tgt_uid = self.store.rope_uid(tgt);
                    let res2_len = self.store.bits.length(res.2);
                    let res2_h64 = self.store.bits.head64(res.2);
                    let res2_lz = self.store.bits.lead_zeros(res.2);
                    let res2_lz_b =
                        if res2_lz.fits_u64() && res2_lz.as_u64() < (ZLEAF_LZ_BUCKET as u64) {
                            res2_lz.as_u64() as u32
                        } else {
                            ZLEAF_LZ_BUCKET - 1
                        };
                    let pb = if res2_lz_b == ZLEAF_LZ_BUCKET {
                        [ZLEAF_LZ_BUCKET, ZLEAF_LZ_BUCKET]
                    } else {
                        [res2_lz_b, ZLEAF_LZ_BUCKET]
                    };
                    let nb = if res2_lz_b == ZLEAF_LZ_BUCKET { 1 } else { 2 };
                    'pc_left: for &lb in &pb[..nb] {
                        let (ways, wlen) = self.store.local_id_fwd_memo.get_ways(
                            tgt_uid,
                            tgt_rev,
                            s + in_sh,
                            lb,
                        );
                        for sub in &ways[..wlen] {
                            if sub.fwd_kind != FWD_KIND_LEFT_ID || sub.target_idx == rope {
                                continue;
                            }
                            if !self.try_retain_bit_uid(sub.guard_pop_idx, sub.guard_pop_uid) {
                                continue;
                            }
                            let ok = self
                                .match_pop_against_stk(
                                    sub.guard_pop_idx,
                                    sub.guard_pop_head64,
                                    res.2,
                                    &res2_len,
                                    res2_h64,
                                )
                                .is_some();
                            if ok {
                                let tgt2_live = if sub.target_idx < 3 {
                                    (sub.target_idx as u64) == sub.target_uid
                                } else {
                                    self.store.rope_uid(sub.target_idx) == sub.target_uid
                                };
                                if tgt2_live {
                                    tgt = sub.target_idx;
                                    tgt_rev = sub.target_rev;
                                    in_sh += sub.in_shift;
                                    out_sh += sub.out_shift_or_s;
                                    if self.store.bits.length(sub.guard_pop_idx)
                                        > self.store.bits.length(final_guard)
                                    {
                                        self.era.push_bit(final_guard);
                                        final_guard = sub.guard_pop_idx;
                                    } else {
                                        self.era.push_bit(sub.guard_pop_idx);
                                    }
                                    break 'pc_left;
                                }
                            }
                            self.era.push_bit(sub.guard_pop_idx);
                        }
                    }
                }
                let tgt_uid = if tgt < 3 {
                    tgt as u64
                } else {
                    self.store.rope_uid(tgt)
                };
                let lz_b = self.store.zentry_lz_bucket(final_guard);
                self.store.local_id_fwd_memo.insert(
                    r_uid,
                    rev,
                    s,
                    lz_b,
                    FWD_KIND_LEFT_ID,
                    tgt,
                    tgt_uid,
                    tgt_rev,
                    in_sh,
                    out_sh,
                    final_guard,
                    self.store.bits.uid(final_guard),
                    self.store.bits.head64(final_guard),
                );
                self.stats.local_id_fwd_installs += 1;
                self.era.push_bit(final_guard);
            }

            if !self.timed_out {
                // Lazy hot-node trigger + 100%-sound cylinder common-suffix stripping ONLY when short-bit / LCP active!
                if k == RopeKind::Cat && chain_len >= 2 {
                    let lcp_m = self.store.lcp_mode();
                    let active = lcp_m == LcpMode::Always
                        || (lcp_m == LcpMode::Lazy
                            && self.store.deep_lcp_active.load(Ordering::Relaxed));
                    if !active
                        && lcp_m == LcpMode::Lazy
                        && !self.store.exp_bit_regime.load(Ordering::Relaxed)
                        && self.store.pol_bits(rope) == ROPE_POL_MASK
                    {
                        let short_l = FlatLen::from_u64(32);
                        let z_live = self.store.zentries.live.load(Ordering::Relaxed);
                        let r_live = self.store.rope_live.load(Ordering::Relaxed);
                        let hot_thrash = (chain_len >= 4 && r_live < 4096 && z_live >= 4 * r_live.max(32))
                            || (chain_len >= 2
                                && r_live < 1024
                                && z_live >= 2 * r_live.max(16)
                                && self.store.bits.length(res.2) <= FlatLen::from_u64(16)
                                && self.store.bits.length(res.1) <= FlatLen::from_u64(16));
                        if hot_thrash
                            && self.store.bits.length(res.2) <= short_l
                            && self.store.bits.length(res.1) <= short_l
                            && !self.store.deep_lcp_active.swap(true, Ordering::Relaxed)
                        {
                            self.stats.lazy_lcp_triggers += 1;
                        }
                    } else if active
                        && res.1 != BIT_EMPTY
                        && res.2 != BIT_EMPTY
                        && (self.store.ropes[rope as usize]
                            .kind_depth
                            .load(Ordering::Relaxed)
                            & ROPE_FLAG_STRIP_OFF)
                            == 0
                    {
                        self.try_strip_common_suffix(
                            rope,
                            rev,
                            s,
                            res.0,
                            &mut res.2,
                            &mut res.1,
                            &mut res.3,
                        );
                    }
                }
                self.ctx().zentry_insert(rope, rev, s, res.2, res.0, res.1);
                if !rev
                    && s == 0
                    && stk == BIT_EMPTY
                    && rope >= 3
                    && k == RopeKind::Cat
                    && self.store.ropes[rope as usize]
                        .base_pt_idx
                        .load(Ordering::Relaxed)
                        == 0
                    && self.store.base_pts.live.load(Ordering::Relaxed)
                        < self.store.base_pts.capacity() / 2
                    && self.store.bits.length(res.1) <= FlatLen::from_u64(4096)
                {
                    let b_push = self.store.bits.retain(res.1);
                    let _ = self.ctx().try_install_base_pt(rope, res.0, b_push);
                }
                if let Some(ch) = canon_hash_opt {
                    let lz_b = self.store.zentry_lz_bucket(res.2);
                    let r_uid = if rope_uid != 0 {
                        rope_uid
                    } else {
                        self.store.rope_uid(rope)
                    };
                    let push_uid = self.store.bits.uid(res.1);
                    let pop_uid = self.store.bits.uid(res.2);
                    self.store.core_jet_memo.insert(
                        ch,
                        rev,
                        s - lo,
                        lz_b,
                        res.0 - lo,
                        rope,
                        lo,
                        r_uid,
                        res.1,
                        push_uid,
                        res.2,
                        pop_uid,
                        self.store.bits.head64(res.2),
                    );
                    if k == RopeKind::Cat
                        && rope_dep >= 3
                        && self.store.pol_bits(rope) == ROPE_POL_MASK
                    {
                        let inv_lz_b = self.store.zentry_lz_bucket(res.1);
                        self.store.core_jet_memo.insert(
                            ch,
                            !rev,
                            res.0 - lo,
                            inv_lz_b,
                            s - lo,
                            rope,
                            lo,
                            r_uid,
                            res.2,
                            pop_uid,
                            res.1,
                            push_uid,
                            self.store.bits.head64(res.1),
                        );
                    }
                }
                // Breakthrough 2B: Bidirectional inverse ZEntry insertion for exact cylinder bijection
                // `(rope, rev, s, pop) -> (s_out, push)` <=> `(rope, !rev, s_out, push) -> (s, pop)`!
                if k == RopeKind::Cat
                    && rope_dep >= 3
                    && self.store.pol_bits(rope) == ROPE_POL_MASK
                    && self.store.rope_live.load(Ordering::Relaxed) < 16_384
                    && self.store.zentries.live.load(Ordering::Relaxed)
                        < self.store.zentries.capacity() / 2
                {
                    self.ctx().zentry_insert(rope, !rev, res.0, res.1, s, res.2);
                }
                if use_orbit && (rope_dep >= 3 || k == RopeKind::Pow) && rope_uid != 0 {
                    self.store.orbit_memo.insert(
                        rope_uid,
                        rev,
                        s,
                        stk_uid,
                        res.0,
                        res.1,
                        self.store.bits.uid(res.1),
                        res.2,
                        self.store.bits.uid(res.2),
                        res.3,
                        self.store.bits.uid(res.3),
                    );
                }
            }
            break res;
        };
        if retained_fwd_rope >= 3 {
            self.era.push_rope(retained_fwd_rope);
        }
        if min_guard_pop != BIT_EMPTY {
            let g_len = self.store.bits.length(min_guard_pop);
            let p_len = self.store.bits.length(pop);
            if g_len > p_len && !self.timed_out {
                let extra = g_len.sub_ref(&p_len);
                let ext = self
                    .ctx()
                    .bits()
                    .bit_drop(PassIdx::Share(min_guard_pop), &p_len);
                let new_push = if push == BIT_EMPTY {
                    ext
                } else if ext == BIT_EMPTY {
                    push
                } else {
                    self.ctx()
                        .bits()
                        .bit_cat(PassIdx::Move(push), PassIdx::Move(ext))
                };
                let rem_len = self.store.bits.length(rem);
                let new_rem = if extra >= rem_len {
                    self.era.push_bit(rem);
                    BIT_EMPTY
                } else {
                    self.ctx().bits().bit_drop(PassIdx::Move(rem), &extra)
                };
                self.era.push_bit(pop);
                pop = min_guard_pop;
                push = new_push;
                rem = new_rem;
            } else {
                self.era.push_bit(min_guard_pop);
            }
        }
        if cat_strips >= 1 && !self.timed_out {
            let s_orig_out = s_core + (out_shift_acc - orig_cat_shift_base);
            self.ctx()
                .zentry_insert(orig_cat_rope, orig_cat_rev, orig_cat_s, pop, s_orig_out, push);
            if !orig_cat_rev
                && orig_cat_s == 0
                && stk_was_empty
                && orig_cat_rope >= 3
                && self.store.ropes[orig_cat_rope as usize]
                    .base_pt_idx
                    .load(Ordering::Relaxed)
                    == 0
                && self.store.base_pts.live.load(Ordering::Relaxed)
                    < self.store.base_pts.capacity() / 2
                && self.store.bits.length(push) <= FlatLen::from_u64(4096)
            {
                let b_push = self.store.bits.retain(push);
                let _ = self.ctx().try_install_base_pt(orig_cat_rope, s_orig_out, b_push);
            }
        }
        (s_core + out_shift_acc, push, pop, rem)
    }

    #[inline(always)]
    fn try_retain_bit_uid(&mut self, idx: u32, want_uid: u64) -> bool {
        if idx < 3 {
            return (idx as u64) == want_uid;
        }
        if !self.store.bits.try_retain(idx) {
            return false;
        }
        if self.store.bits.uid(idx) == want_uid {
            true
        } else {
            self.era.push_bit(idx);
            false
        }
    }

    /// O(1) alternating-run common-suffix length between `a` and `b` (up to 4 runs, zero leaks).
    fn common_suffix_len_runs(&mut self, a: u32, b: u32) -> FlatLen {
        let mut cur_a = self.store.bits.retain(a);
        let mut cur_b = self.store.bits.retain(b);
        let mut tot = FlatLen::ZERO;
        for _ in 0..4 {
            let la = self.store.bits.length(cur_a);
            let lb = self.store.bits.length(cur_b);
            if la.is_zero() || lb.is_zero() {
                break;
            }
            let t1a = self.store.bits.trail_ones(cur_a);
            let t1b = self.store.bits.trail_ones(cur_b);
            if !t1a.is_zero() && !t1b.is_zero() {
                let k = if t1a < t1b { t1a } else { t1b };
                tot = tot.add_ref(&k);
                if t1a != t1b {
                    break;
                }
                let na = la.sub_ref(&k);
                let nb = lb.sub_ref(&k);
                let next_a = self.ctx().bits().bit_take(PassIdx::Move(cur_a), &na);
                let next_b = self.ctx().bits().bit_take(PassIdx::Move(cur_b), &nb);
                cur_a = next_a;
                cur_b = next_b;
                continue;
            }
            let t0a = self.store.bits.trail_zeros(cur_a);
            let t0b = self.store.bits.trail_zeros(cur_b);
            if !t0a.is_zero() && !t0b.is_zero() {
                let k = if t0a < t0b { t0a } else { t0b };
                tot = tot.add_ref(&k);
                if t0a != t0b {
                    break;
                }
                let na = la.sub_ref(&k);
                let nb = lb.sub_ref(&k);
                let next_a = self.ctx().bits().bit_take(PassIdx::Move(cur_a), &na);
                let next_b = self.ctx().bits().bit_take(PassIdx::Move(cur_b), &nb);
                cur_a = next_a;
                cur_b = next_b;
                continue;
            }
            break;
        }
        self.era.push_bit(cur_a);
        self.era.push_bit(cur_b);
        tot
    }

    /// 100%-sound strictly-budgeted cylinder evaluator: consumes `p` (+1 RC) and returns
    /// `Some((s_out, q_owned))` ONLY IF for ALL infinite bitstrings `w`,
    /// `rope(s, p · w) == (s_out, q · w)`. NEVER assumes `1^∞` completion!
    pub fn eval_cyl_sound(
        &mut self,
        mut rope: u32,
        mut rev: bool,
        mut s: i32,
        p: u32,
        split_depth: u8,
        budget: &mut u32,
    ) -> Option<(i32, u32)> {
        let mut lift_acc = 0i32;
        loop {
            if *budget == 0 {
                self.era.push_bit(p);
                return None;
            }
            *budget -= 1;
            self.stats.suffix_strip_ops += 1;
            self.stats.l1_steps += 1;
            match self.store.kind(rope) {
                RopeKind::Id => return Some((s + lift_acc, p)),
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
            if s < lo {
                return Some((s + lift_acc, p));
            }
            if s >= ts {
                return Some((s + sh + lift_acc, p));
            }
            let rk = self.store.kind(rope);
            if s == lo && (rk == RopeKind::Cat || rk == RopeKind::Pow) {
                if let Some((p0, q0)) = self.store.lead0_pair_dir(rope, rev) {
                    if self.store.bits.lead_zeros_ge_u32(p, p0) {
                        self.stats.lead0_skips += 1;
                        let q = if p0 == q0 {
                            p
                        } else if q0 > p0 {
                            let diff = q0 - p0;
                            let mut ctx = self.ctx();
                            let zs = if diff == 1 {
                                BIT_ZERO
                            } else {
                                ctx.bits().mk_bit_zeros(&FlatLen::from_u64(diff as u64))
                            };
                            if p == BIT_EMPTY {
                                zs
                            } else {
                                ctx.bits().bit_cat(PassIdx::Move(zs), PassIdx::Move(p))
                            }
                        } else {
                            let diff = p0 - q0;
                            self.ctx()
                                .bits()
                                .bit_drop(PassIdx::Move(p), &FlatLen::from_u64(diff as u64))
                        };
                        return Some((s + lift_acc, q));
                    }
                }
            }
            match rk {
                RopeKind::Lift => {
                    let dm = self.store.m_or_d(rope);
                    lift_acc += dm;
                    s -= dm;
                    rope = self.store.left(rope);
                    continue;
                }
                RopeKind::BShift => {
                    let m = self.store.m_or_d(rope);
                    let bk = self.store.bshift_k(rope);
                    let eff_bwd = self.store.towards_b(rope) ^ rev;
                    if eff_bwd {
                        let r = s - m;
                        let q = {
                            let mut ctx = self.ctx();
                            let pref = if r == 0 {
                                ctx.bits().mk_bit_zeros(&FlatLen::from_u64(bk as u64))
                            } else {
                                let z = ctx
                                    .bits()
                                    .mk_bit_zeros(&FlatLen::from_u64((bk - r) as u64));
                                ctx.bits().bit_cat(PassIdx::Move(z), PassIdx::Share(BIT_ONE))
                            };
                            ctx.bits().bit_cat(PassIdx::Move(pref), PassIdx::Move(p))
                        };
                        return Some((m + lift_acc, q));
                    } else {
                        let lz = self.store.bits.lead_zeros(p);
                        let p_len = self.store.bits.length(p);
                        let ku = FlatLen::from_u64(bk as u64);
                        if lz >= ku {
                            let rem = self.ctx().bits().bit_drop(PassIdx::Move(p), &ku);
                            return Some((m + lift_acc, rem));
                        } else if lz < p_len {
                            let lz_i32 = lz.as_u64() as i32;
                            let drop_n = lz.add_ref(&FlatLen::ONE);
                            let rem = self.ctx().bits().bit_drop(PassIdx::Move(p), &drop_n);
                            return Some((m + bk - lz_i32 + lift_acc, rem));
                        } else {
                            // `p` is pure zeros shorter than `bk` -> breakpoint inside cylinder!
                            self.era.push_bit(p);
                            return None;
                        }
                    }
                }
                RopeKind::Pow => {
                    let cached = self.ctx().zentry_lookup_cyl(rope, rev, s, p);
                    self.era.push_bit(p);
                    return cached.map(|(so, q)| (so + lift_acc, q));
                }
                RopeKind::Cat => {
                    if let Some((so, q)) = self.ctx().zentry_lookup_cyl(rope, rev, s, p) {
                        self.era.push_bit(p);
                        return Some((so + lift_acc, q));
                    }
                    let (u1, r1, u2, r2) = if rev {
                        (self.store.right(rope), true, self.store.left(rope), true)
                    } else {
                        (self.store.left(rope), false, self.store.right(rope), false)
                    };
                    let p_copy = self.store.bits.retain(p);
                    if let Some((s1, p1)) =
                        self.eval_cyl_sound(u1, r1, s, p_copy, split_depth, budget)
                    {
                        if let Some((s2, p2)) =
                            self.eval_cyl_sound(u2, r2, s1, p1, split_depth, budget)
                        {
                            self.era.push_bit(p);
                            return Some((s2 + lift_acc, p2));
                        }
                    }
                    // Exact sibling re-contraction across `Cat` (proves `p·0 -> q·0` AND `p·1 -> q·1`!)
                    if split_depth < 2 && *budget >= 8 {
                        let p0 = self
                            .ctx()
                            .bits()
                            .bit_cat(PassIdx::Share(p), PassIdx::Share(BIT_ZERO));
                        let Some((s0, q0)) =
                            self.eval_cyl_sound(rope, rev, s, p0, split_depth + 1, budget)
                        else {
                            self.era.push_bit(p);
                            return None;
                        };
                        let q0l = self.store.bits.length(q0);
                        if q0l.is_zero() || self.store.bits.trail_zeros(q0).is_zero() {
                            self.era.push_bit(q0);
                            self.era.push_bit(p);
                            return None;
                        }
                        let p1 = self
                            .ctx()
                            .bits()
                            .bit_cat(PassIdx::Move(p), PassIdx::Share(BIT_ONE));
                        let Some((s1, q1)) =
                            self.eval_cyl_sound(rope, rev, s, p1, split_depth + 1, budget)
                        else {
                            self.era.push_bit(q0);
                            return None;
                        };
                        if s0 != s1
                            || self.store.bits.length(q1) != q0l
                            || self.store.bits.trail_ones(q1).is_zero()
                        {
                            self.era.push_bit(q0);
                            self.era.push_bit(q1);
                            return None;
                        }
                        let base_l = q0l.sub_ref(&FlatLen::ONE);
                        let b0 = self.ctx().bits().bit_take(PassIdx::Move(q0), &base_l);
                        let b1 = self.ctx().bits().bit_take(PassIdx::Move(q1), &base_l);
                        let eq = self.ctx().bits().bit_eq_sync(b0, b1);
                        self.era.push_bit(b1);
                        if eq {
                            return Some((s0 + lift_acc, b0));
                        }
                        self.era.push_bit(b0);
                        return None;
                    }
                    self.era.push_bit(p);
                    return None;
                }
                RopeKind::Id | RopeKind::Rev => unreachable!(),
            }
        }
    }

    /// Soundly strip common suffix from `(tot_pop, tot_push)` on hot short-bit `Cat` nodes
    /// ONLY when `eval_cyl_sound` proves the stripped rule holds on the entire cylinder!
    #[allow(clippy::too_many_arguments)]
    #[inline(never)]
    fn try_strip_common_suffix(
        &mut self,
        rope: u32,
        rev: bool,
        s_in: i32,
        s_out: i32,
        tot_pop: &mut u32,
        tot_push: &mut u32,
        tot_rem: &mut u32,
    ) {
        let max_len = FlatLen::from_u64(4096);
        let pop_l = self.store.bits.length(*tot_pop);
        let push_l = self.store.bits.length(*tot_push);
        if pop_l > max_len || push_l > max_len {
            return;
        }
        let same_last = (!self.store.bits.trail_ones(*tot_pop).is_zero()
            && !self.store.bits.trail_ones(*tot_push).is_zero())
            || (!self.store.bits.trail_zeros(*tot_pop).is_zero()
                && !self.store.bits.trail_zeros(*tot_push).is_zero());
        if !same_last {
            return;
        }
        let csuf = self.common_suffix_len_runs(*tot_pop, *tot_push);
        if csuf.is_zero() {
            return;
        }
        let cand_pop_l = pop_l.sub_ref(&csuf);
        let cand_push_l = push_l.sub_ref(&csuf);
        let cand_pop = self
            .ctx()
            .bits()
            .bit_take(PassIdx::Share(*tot_pop), &cand_pop_l);
        let cand_push = self
            .ctx()
            .bits()
            .bit_take(PassIdx::Share(*tot_push), &cand_push_l);
        let cand_pop_probe = self.store.bits.retain(cand_pop);
        let mut budget = 128u32;
        if let Some((vs, vq)) =
            self.eval_cyl_sound(rope, rev, s_in, cand_pop_probe, 0, &mut budget)
        {
            let eq = vs == s_out && self.ctx().bits().bit_eq_sync(vq, cand_push);
            self.era.push_bit(vq);
            if eq {
                let suf = self
                    .ctx()
                    .bits()
                    .bit_drop(PassIdx::Move(*tot_pop), &cand_pop_l);
                self.era.push_bit(*tot_push);
                let new_rem = if *tot_rem == BIT_EMPTY {
                    suf
                } else {
                    self.ctx()
                        .bits()
                        .bit_cat(PassIdx::Move(suf), PassIdx::Move(*tot_rem))
                };
                *tot_pop = cand_pop;
                *tot_push = cand_push;
                *tot_rem = new_rem;
                self.stats.suffix_strips += 1;
                return;
            }
        }
        self.era.push_bit(cand_pop);
        self.era.push_bit(cand_push);
        // Disable further probes on this non-strippable node (zero wasted work!)
        self.store.ropes[rope as usize]
            .kind_depth
            .fetch_or(ROPE_FLAG_STRIP_OFF, Ordering::Relaxed);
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
