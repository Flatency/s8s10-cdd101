//! Track 49F (`in4in_gpu_slab_rs v0.8.2`):
//! Proved-Sound Conservative `max_ts + 1` `RankWordDAG` + `48C` `GramCut_Q`
//! (`O(1)` Invertible Affine Shifts `top_aff` / `z_aff`, Run-Length-Factored `ROPE_TAG_N1`
//! Skeletons, Exact Barrier Decomposition & Fast `DemandTail` + `Z(1..=128)` Direct LUT).
//!
//! Mathematical Soundness Grounding:
//! - Track 47C (`LocalRankSoundnessAndGramCut.lean`, Lean 4.24.0):
//!   `theorem_maxTs_beta_high_ray_exact`, `theorem_maxTs_ln_high_ray_exact`,
//!   `onlineRankReuse_preserves_all_PN_trichotomies`, `truncCutState_sound`,
//!   `theorem_hier_gramCut_trichotomy_sound`.
//! - Track 48C (`CanonicalQuotientGramCut.lean`, Lean 4.24.0):
//!   `topAffWord_append`, `topAffWord_inv`, `zAffWord_append`, `zAffWord_inv`,
//!   `theorem_top_affine_shift_exact`, `theorem_zero_run_affine_shift_exact`,
//!   `truncZeros_valid`, `truncZeros_le`, `truncZeros_mono`,
//!   `theorem_quotient_gramCut_trichotomy_exact`.
//!
//! Hardware & Engineering Invariants:
//! - `#![forbid(unsafe_code)]`, `0` external crates, `0` heap allocation during `run()`
//!   (all slabs & hash tables preallocated with fixed capacity + `O(1)` epoch-based reset!),
//! - `0` bytes added to ANY of the 10 GPU/ASIC POD structs!

use core::cmp::Ordering;

use crate::bigint::mix64;
use crate::rangetable_dag::{RangeTableDagEngine, DAG_RID_EMPTY, DAG_RID_ZERO};

/// Signed `RankWordId` constants (`w == 0` is `id`, `w > 0` is forward node `w`,
/// `w < 0 && w != i32::MIN` is inverse of node `-w`, `i32::MIN` is graceful unknown).
pub const RW_ID: i32 = 0;
pub const RW_X1: i32 = 1; // Atom(1) = X_1 (matches ROPE_DEL0_FWD)
pub const RW_SHIFT1: i32 = -1; // Inv(Atom(1)) = X_1^{-1} (matches ROPE_X0)
pub const RW_UNKNOWN: i32 = i32::MIN;

const HASH_MAX_PROBE: usize = 16;
const DEFAULT_EVAL_BUDGET: u64 = 65_536;
const MAX_BUDGET_FAILS_BEFORE_SATURATE: u32 = 3;
const MAX_SOFT_CLEARS: u32 = 2;

/// Overflow sentinel for `48C` `O(1)` affine shift monoids (`top_aff` / `z_aff`).
/// Upgraded in `v0.8.3` to `i64` (`AFF_LIMIT = 10^{18}`) so `RC2^40` (`2^{40} = 1.1 × 10^{12}`)
/// and deep ladders execute in `O(1)` without ever overflowing!
pub(crate) const AFF_OVF_I64: i64 = i64::MIN;
const AFF_LIMIT_I128: i128 = 1_000_000_000_000_000_000;

#[inline(always)]
pub const fn rw_inv(w: i32) -> i32 {
    if w == RW_UNKNOWN {
        RW_UNKNOWN
    } else {
        -w
    }
}

#[inline(always)]
const fn aff_comp(du: i64, pu: i64, dv: i64, pv: i64) -> (i64, i64) {
    if pu == AFF_OVF_I64 || pv == AFF_OVF_I64 {
        return (AFF_OVF_I64, AFF_OVF_I64);
    }
    let d = (du as i128) + (dv as i128);
    let p2 = (du as i128) + (pv as i128);
    let pu128 = pu as i128;
    let p = if pu128 <= p2 { pu128 } else { p2 };
    if d >= -AFF_LIMIT_I128 && d <= AFF_LIMIT_I128 && p >= -AFF_LIMIT_I128 && p <= AFF_LIMIT_I128 {
        (d as i64, p as i64)
    } else {
        (AFF_OVF_I64, AFF_OVF_I64)
    }
}

#[inline(always)]
const fn aff_inv(d: i64, p: i64) -> (i64, i64) {
    if p == AFF_OVF_I64 {
        return (AFF_OVF_I64, AFF_OVF_I64);
    }
    let id = -(d as i128);
    let ip = (p as i128) - (d as i128);
    if id >= -AFF_LIMIT_I128
        && id <= AFF_LIMIT_I128
        && ip >= -AFF_LIMIT_I128
        && ip <= AFF_LIMIT_I128
    {
        (id as i64, ip as i64)
    } else {
        (AFF_OVF_I64, AFF_OVF_I64)
    }
}

#[derive(Copy, Clone, Debug)]
pub(crate) enum RwKind {
    Id,
    Atom(u32),
    Pow1(u64),
    Cat(i32, i32),
}

// =============================================================================
// 1. Flat Preallocated Conservative `max_ts + 1` `RankWordDAG` + `48C` `top_aff` / `z_aff`
// =============================================================================

const RW_KIND_ID: u8 = 0;
const RW_KIND_ATOM: u8 = 1; // X_e (e = u as u32 >= 1)
const RW_KIND_POW1: u8 = 2; // X_1^{+k} (k = exp >= 2)
const RW_KIND_CAT: u8 = 3; // u ++ v

/// Zero-byte-overhead `RwAff` pre-filter flags packed into `RwNode.aff_flags` (keeps `RwNode == 16B`!):
/// eliminates useless `self.affs[w]` cache-line loads when affine bounds overflow or `1 + z_min < 1`!
pub(crate) const RW_FLAG_TOP_POS_OK: u8 = 1 << 0;
pub(crate) const RW_FLAG_TOP_NEG_OK: u8 = 1 << 1;
pub(crate) const RW_FLAG_Z_POS_OK: u8 = 1 << 2;
pub(crate) const RW_FLAG_Z_NEG_OK: u8 = 1 << 3;
pub(crate) const RW_FLAG_Z_POS_AT1: u8 = 1 << 4;
pub(crate) const RW_FLAG_Z_NEG_AT1: u8 = 1 << 5;
pub(crate) const RW_FLAG_TOP_POS_AT1: u8 = 1 << 6;
pub(crate) const RW_FLAG_TOP_NEG_AT1: u8 = 1 << 7;

/// Compact 16-byte `RankWordDAG` hot node (`4` nodes per 64B cache line!) so L0 `rw_cat`
/// lookups stay L1/L2-hot while `aff_flags` & `w_len` ride for free!
#[derive(Copy, Clone, Debug, Default)]
struct RwNode {
    kind: u8,
    aff_flags: u8,
    w_len: u16, // saturated concrete letter length (up to 65,535)
    max_idx: u32,
    uv_or_exp: u64, // ATOM: e as u64; POW1: exp; CAT: ((u as u32) as u64) | (((v as u32) as u64) << 32)
}

/// Parallel 32-byte `48C`/`51F` `i64` invertible affine shift metadata (`top_aff` + `z_aff`,
/// exact up to `±10^{18}`!), only touched on new DAG node allocation and when `top_sym == max_idx` or `0`!
#[derive(Copy, Clone, Debug, Default)]
struct RwAff {
    top_delta: i64,
    top_min: i64,
    z_delta: i64,
    z_min: i64,
}

const _: () = {
    assert!(core::mem::size_of::<RwNode>() == 16);
    assert!(core::mem::size_of::<RwAff>() == 32);
};

impl RwNode {
    #[inline(always)]
    const fn pack_cat(u: i32, v: i32) -> u64 {
        ((u as u32) as u64) | (((v as u32) as u64) << 32)
    }

    #[inline(always)]
    const fn atom_e(self) -> u32 {
        self.uv_or_exp as u32
    }

    #[inline(always)]
    const fn exp(self) -> u64 {
        self.uv_or_exp
    }

    #[inline(always)]
    const fn u(self) -> i32 {
        (self.uv_or_exp as u32) as i32
    }

    #[inline(always)]
    const fn v(self) -> i32 {
        ((self.uv_or_exp >> 32) as u32) as i32
    }

    #[inline(always)]
    const fn as_pow1_signed(self, neg: bool) -> Option<i64> {
        let k = if self.kind == RW_KIND_ATOM && self.atom_e() == 1 {
            1i64
        } else if self.kind == RW_KIND_POW1 {
            if self.uv_or_exp <= (i64::MAX as u64) {
                self.uv_or_exp as i64
            } else {
                return None;
            }
        } else {
            return None;
        };
        if neg {
            k.checked_neg()
        } else {
            Some(k)
        }
    }
}

impl RwAff {
    #[inline(always)]
    const fn pack_flags(self) -> u8 {
        let mut f = 0u8;
        if self.top_min != AFF_OVF_I64 {
            f |= RW_FLAG_TOP_POS_OK;
            if self.top_min >= 0 {
                f |= RW_FLAG_TOP_POS_AT1;
            }
            let (_, ip) = aff_inv(self.top_delta, self.top_min);
            if ip != AFF_OVF_I64 {
                f |= RW_FLAG_TOP_NEG_OK;
                if ip >= 0 {
                    f |= RW_FLAG_TOP_NEG_AT1;
                }
            }
        }
        if self.z_min != AFF_OVF_I64 {
            f |= RW_FLAG_Z_POS_OK;
            if self.z_min >= 0 {
                f |= RW_FLAG_Z_POS_AT1;
            }
            let (_, zp) = aff_inv(self.z_delta, self.z_min);
            if zp != AFF_OVF_I64 {
                f |= RW_FLAG_Z_NEG_OK;
                if zp >= 0 {
                    f |= RW_FLAG_Z_NEG_AT1;
                }
            }
        }
        f
    }

    #[inline(always)]
    const fn top_aff_dir(self, neg: bool) -> (i64, i64) {
        if neg {
            aff_inv(self.top_delta, self.top_min)
        } else {
            (self.top_delta, self.top_min)
        }
    }

    #[inline(always)]
    const fn z_aff_dir(self, neg: bool) -> (i64, i64) {
        if neg {
            aff_inv(self.z_delta, self.z_min)
        } else {
            (self.z_delta, self.z_min)
        }
    }
}

/// 8-byte epoch-stamped hash slot with 16-bit hash fingerprint:
/// rejects 99.998% of probe collisions in L1 cache without touching the payload slab!
#[derive(Copy, Clone, Debug, Default)]
pub(crate) struct EpochSlot {
    pub(crate) epoch: u16,
    pub(crate) fp16: u16,
    pub(crate) val: u32,
}

#[derive(Copy, Clone, Debug, Default)]
struct WordOrdSlot {
    epoch: u32,
    node_id: u32,
    ord: i8, // -1 (Less), 0 (Equal), +1 (Greater)
}

pub struct RankWordDAG {
    nodes: Vec<RwNode>,
    affs: Vec<RwAff>,
    len: usize,
    intern: Vec<EpochSlot>,
    intern_mask: usize,
    epoch: u16,
    pub max_sym_used: u32,
    pub overflowed: bool,
}

impl RankWordDAG {
    pub fn new(node_cap: usize) -> Self {
        let cap = node_cap.max(1024);
        let hcap = (cap * 2).next_power_of_two();
        let mut dag = Self {
            nodes: vec![RwNode::default(); cap],
            affs: vec![RwAff::default(); cap],
            len: 0,
            intern: vec![EpochSlot::default(); hcap],
            intern_mask: hcap - 1,
            epoch: 1,
            max_sym_used: 1,
            overflowed: false,
        };
        dag.init_base_nodes();
        dag
    }

    pub fn new_empty() -> Self {
        Self {
            nodes: Vec::new(),
            affs: Vec::new(),
            len: 0,
            intern: Vec::new(),
            intern_mask: 0,
            epoch: 1,
            max_sym_used: 1,
            overflowed: false,
        }
    }

    #[inline(always)]
    pub fn is_allocated(&self) -> bool {
        !self.nodes.is_empty()
    }

    #[inline(always)]
    pub fn capacity_sum(&self) -> usize {
        self.nodes.capacity() + self.affs.capacity() + self.intern.capacity()
    }

    #[inline(always)]
    pub fn node_count(&self) -> usize {
        self.len
    }

    fn init_base_nodes(&mut self) {
        if self.nodes.len() < 2 {
            return;
        }
        let aff0 = RwAff {
            top_delta: 0,
            top_min: 0,
            z_delta: 0,
            z_min: 0,
        };
        self.nodes[0] = RwNode {
            kind: RW_KIND_ID,
            aff_flags: aff0.pack_flags(),
            w_len: 0,
            max_idx: 0,
            uv_or_exp: 0,
        };
        self.affs[0] = aff0;
        let aff1 = RwAff {
            top_delta: 1,
            top_min: 0,
            z_delta: -1,
            z_min: -1,
        };
        self.nodes[1] = RwNode {
            kind: RW_KIND_ATOM,
            aff_flags: aff1.pack_flags(),
            w_len: 1,
            max_idx: 1,
            uv_or_exp: 1,
        };
        self.affs[1] = aff1;
        self.len = 2;
        self.max_sym_used = 1;
        self.overflowed = false;
        let h = Self::hash_node(RW_KIND_ATOM, 1);
        self.intern_insert_raw(h, 1);
    }

    /// Strictly `O(1)` reset between suite runs using generation epoch bump!
    pub fn reset(&mut self) {
        if self.nodes.is_empty() {
            return;
        }
        if self.epoch == u16::MAX {
            self.intern.fill(EpochSlot::default());
            self.epoch = 1;
        } else {
            self.epoch += 1;
        }
        self.init_base_nodes();
    }

    #[inline(always)]
    fn hash_node(kind: u8, uv_or_exp: u64) -> u64 {
        mix64(((kind as u64) << 56) ^ uv_or_exp.wrapping_mul(0x9e37_79b9_7f4a_7c15))
    }

    #[inline(always)]
    fn intern_insert_raw(&mut self, h: u64, idx: u32) {
        let ep = self.epoch;
        let fp = (h >> 48) as u16;
        let start = (h as usize) & self.intern_mask;
        for step in 0..HASH_MAX_PROBE {
            let bi = (start + step) & self.intern_mask;
            if self.intern[bi].epoch != ep {
                self.intern[bi] = EpochSlot {
                    epoch: ep,
                    fp16: fp,
                    val: idx,
                };
                return;
            }
        }
    }

    #[inline]
    fn intern_or_alloc_leaf(
        &mut self,
        kind: u8,
        w_len: u16,
        max_idx: u32,
        uv_or_exp: u64,
        aff: RwAff,
    ) -> i32 {
        if self.nodes.is_empty() {
            return RW_UNKNOWN;
        }
        let h = Self::hash_node(kind, uv_or_exp);
        let ep = self.epoch;
        let fp = (h >> 48) as u16;
        let start = (h as usize) & self.intern_mask;
        let mut free_bi = usize::MAX;
        for step in 0..HASH_MAX_PROBE {
            let bi = (start + step) & self.intern_mask;
            let sl = self.intern[bi];
            if sl.epoch != ep {
                free_bi = bi;
                break;
            }
            if sl.fp16 != fp {
                continue;
            }
            let n = self.nodes[sl.val as usize];
            if n.kind == kind && n.uv_or_exp == uv_or_exp {
                return sl.val as i32;
            }
        }
        if self.len >= self.nodes.len() || self.len >= (i32::MAX as usize) {
            self.overflowed = true;
            return RW_UNKNOWN;
        }
        let idx = self.len as u32;
        self.nodes[self.len] = RwNode {
            kind,
            aff_flags: aff.pack_flags(),
            w_len,
            max_idx,
            uv_or_exp,
        };
        self.affs[self.len] = aff;
        self.len += 1;
        if free_bi != usize::MAX {
            self.intern[free_bi] = EpochSlot {
                epoch: ep,
                fp16: fp,
                val: idx,
            };
        }
        if max_idx > self.max_sym_used {
            self.max_sym_used = max_idx;
        }
        idx as i32
    }

    #[inline(always)]
    pub fn max_idx(&self, w: i32) -> u32 {
        if w == RW_ID || w == RW_UNKNOWN {
            return 0;
        }
        self.nodes[w.unsigned_abs() as usize].max_idx
    }

    /// Single-load `RwNode` accessor returning `(RwKind, max_idx, aff_flags)` in ONE 16B load!
    #[inline(always)]
    pub(crate) fn node_info(&self, w: i32) -> (RwKind, u32, u8) {
        if w == RW_ID || w == RW_UNKNOWN {
            return (RwKind::Id, 0, 0);
        }
        let n = self.nodes[w.unsigned_abs() as usize];
        let k = match n.kind {
            RW_KIND_ATOM => RwKind::Atom(n.atom_e()),
            RW_KIND_POW1 => RwKind::Pow1(n.exp()),
            RW_KIND_CAT => RwKind::Cat(n.u(), n.v()),
            _ => RwKind::Id,
        };
        (k, n.max_idx, n.aff_flags)
    }

    #[inline(always)]
    pub(crate) fn top_aff_i64_raw(&self, w: i32) -> (i64, i64) {
        if w == RW_UNKNOWN {
            return (AFF_OVF_I64, AFF_OVF_I64);
        }
        if w == RW_ID {
            return (0, 0);
        }
        self.affs[w.unsigned_abs() as usize].top_aff_dir(w < 0)
    }

    #[inline(always)]
    pub(crate) fn z_aff_i64_raw(&self, w: i32) -> (i64, i64) {
        if w == RW_UNKNOWN {
            return (AFF_OVF_I64, AFF_OVF_I64);
        }
        if w == RW_ID {
            return (0, 0);
        }
        self.affs[w.unsigned_abs() as usize].z_aff_dir(w < 0)
    }

    /// Exact `48C` `top_aff(w) = (delta_m, min_pref_m)` for `m = max_idx(w)` (`None` if unknown/overflow).
    #[inline(always)]
    pub fn top_aff(&self, w: i32) -> Option<(i32, i32)> {
        let (d, p) = self.top_aff_i64_raw(w);
        if p == AFF_OVF_I64 {
            return None;
        }
        let d32 = i32::try_from(d).ok()?;
        let p32 = i32::try_from(p).ok()?;
        Some((d32, p32))
    }

    /// Exact `48C` `z_aff(w) = (delta_0, min_pref_0)` for leading zero runs (`None` if unknown/overflow).
    #[inline(always)]
    pub fn z_aff(&self, w: i32) -> Option<(i32, i32)> {
        let (d, p) = self.z_aff_i64_raw(w);
        if p == AFF_OVF_I64 {
            return None;
        }
        let d32 = i32::try_from(d).ok()?;
        let p32 = i32::try_from(p).ok()?;
        Some((d32, p32))
    }

    #[inline(always)]
    fn as_pow1_signed(&self, w: i32) -> Option<i64> {
        if w == RW_ID {
            return Some(0);
        }
        if w == RW_UNKNOWN {
            return None;
        }
        self.nodes[w.unsigned_abs() as usize].as_pow1_signed(w < 0)
    }

    #[inline(always)]
    pub fn atom(&mut self, e: u32) -> i32 {
        debug_assert!(e >= 1);
        if e == 1 {
            return RW_X1;
        }
        if e > (i32::MAX as u32) {
            self.overflowed = true;
            return RW_UNKNOWN;
        }
        self.intern_or_alloc_leaf(
            RW_KIND_ATOM,
            1,
            e,
            e as u64,
            RwAff {
                top_delta: 1,
                top_min: 0,
                z_delta: -1,
                z_min: -1,
            },
        )
    }

    #[inline(always)]
    pub fn pow1(&mut self, k: i64) -> i32 {
        if k == 0 {
            return RW_ID;
        }
        if k == 1 {
            return RW_X1;
        }
        if k == -1 {
            return RW_SHIFT1;
        }
        let ak = match k.checked_abs() {
            Some(v) => v as u64,
            None => {
                self.overflowed = true;
                return RW_UNKNOWN;
            }
        };
        let aff = if (ak as i128) <= AFF_LIMIT_I128 {
            let ai = ak as i64;
            RwAff {
                top_delta: ai,
                top_min: 0,
                z_delta: -ai,
                z_min: -ai,
            }
        } else {
            RwAff {
                top_delta: AFF_OVF_I64,
                top_min: AFF_OVF_I64,
                z_delta: AFF_OVF_I64,
                z_min: AFF_OVF_I64,
            }
        };
        let wl = ak.min(u16::MAX as u64) as u16;
        let wid = self.intern_or_alloc_leaf(RW_KIND_POW1, wl, 1, ak, aff);
        if wid == RW_UNKNOWN {
            RW_UNKNOWN
        } else if k < 0 {
            -wid
        } else {
            wid
        }
    }

    #[inline(always)]
    pub fn shift(&mut self, k: i32) -> i32 {
        self.pow1(-(k as i64))
    }

    /// Associative free-group concatenation with single-load O(1) bounded boundary cancellation
    /// and lazy `RwAff` computation (ONLY touches `self.affs` on brand-new DAG node creation!).
    pub fn cat(&mut self, mut u: i32, mut v: i32) -> i32 {
        if u == RW_UNKNOWN || v == RW_UNKNOWN {
            return RW_UNKNOWN;
        }
        for _ in 0..16 {
            if u == RW_ID {
                return v;
            }
            if v == RW_ID {
                return u;
            }
            if u == -v {
                return RW_ID;
            }
            let nu = self.nodes[u.unsigned_abs() as usize];
            let nv = self.nodes[v.unsigned_abs() as usize];
            let ku_opt = nu.as_pow1_signed(u < 0);
            let kv_opt = nv.as_pow1_signed(v < 0);
            if let (Some(ku), Some(kv)) = (ku_opt, kv_opt) {
                return match ku.checked_add(kv) {
                    Some(sum) => self.pow1(sum),
                    None => {
                        self.overflowed = true;
                        RW_UNKNOWN
                    }
                };
            }
            let su = if nu.kind == RW_KIND_CAT {
                Some(if u > 0 { (nu.u(), nu.v()) } else { (-nu.v(), -nu.u()) })
            } else {
                None
            };
            let sv = if nv.kind == RW_KIND_CAT {
                Some(if v > 0 { (nv.u(), nv.v()) } else { (-nv.v(), -nv.u()) })
            } else {
                None
            };
            match (su, sv) {
                (Some((ul, ur)), Some((vl, vr))) => {
                    if ur == -vl {
                        u = ul;
                        v = vr;
                        continue;
                    }
                    if let (Some(kur), Some(kvl)) =
                        (self.as_pow1_signed(ur), self.as_pow1_signed(vl))
                    {
                        if let Some(sum) = kur.checked_add(kvl) {
                            if sum == 0 {
                                u = ul;
                                v = vr;
                                continue;
                            }
                            let mid = self.pow1(sum);
                            if mid == RW_UNKNOWN {
                                return RW_UNKNOWN;
                            }
                            u = self.cat_raw(ul, mid);
                            v = vr;
                            if u == RW_UNKNOWN {
                                return RW_UNKNOWN;
                            }
                            continue;
                        }
                    }
                    return self.cat_raw_loaded(u, nu, v, nv);
                }
                (Some((ul, ur)), None) => {
                    if ur == -v {
                        return ul;
                    }
                    if let (Some(kur), Some(kv)) = (self.as_pow1_signed(ur), kv_opt) {
                        if let Some(sum) = kur.checked_add(kv) {
                            let merged = self.pow1(sum);
                            if merged == RW_UNKNOWN {
                                return RW_UNKNOWN;
                            }
                            u = ul;
                            v = merged;
                            continue;
                        }
                    }
                    return self.cat_raw_loaded(u, nu, v, nv);
                }
                (None, Some((vl, vr))) => {
                    if u == -vl {
                        return vr;
                    }
                    if let (Some(ku), Some(kvl)) = (ku_opt, self.as_pow1_signed(vl)) {
                        if let Some(sum) = ku.checked_add(kvl) {
                            let merged = self.pow1(sum);
                            if merged == RW_UNKNOWN {
                                return RW_UNKNOWN;
                            }
                            u = merged;
                            v = vr;
                            continue;
                        }
                    }
                    return self.cat_raw_loaded(u, nu, v, nv);
                }
                (None, None) => return self.cat_raw_loaded(u, nu, v, nv),
            }
        }
        self.cat_raw(u, v)
    }

    #[inline]
    fn cat_raw_loaded(&mut self, u: i32, nu: RwNode, v: i32, nv: RwNode) -> i32 {
        if self.nodes.is_empty() {
            return RW_UNKNOWN;
        }
        let (cu, cv, flip, mcu, mcv) = if (u, v) <= (-v, -u) {
            (u, v, false, nu.max_idx, nv.max_idx)
        } else {
            (-v, -u, true, nv.max_idx, nu.max_idx)
        };
        let packed = RwNode::pack_cat(cu, cv);
        let h = Self::hash_node(RW_KIND_CAT, packed);
        let ep = self.epoch;
        let fp = (h >> 48) as u16;
        let start = (h as usize) & self.intern_mask;
        let mut free_bi = usize::MAX;
        for step in 0..HASH_MAX_PROBE {
            let bi = (start + step) & self.intern_mask;
            let sl = self.intern[bi];
            if sl.epoch != ep {
                free_bi = bi;
                break;
            }
            if sl.fp16 != fp {
                continue;
            }
            let n = self.nodes[sl.val as usize];
            if n.kind == RW_KIND_CAT && n.uv_or_exp == packed {
                let wid = sl.val as i32;
                return if flip { -wid } else { wid };
            }
        }
        if self.len >= self.nodes.len() || self.len >= (i32::MAX as usize) {
            self.overflowed = true;
            return RW_UNKNOWN;
        }
        // Only compute `RwAff` on a cache miss (brand-new DAG node)!
        let acu = self.affs[cu.unsigned_abs() as usize];
        let acv = self.affs[cv.unsigned_abs() as usize];
        let (tdu, tpu) = acu.top_aff_dir(cu < 0);
        let (tdv, tpv) = acv.top_aff_dir(cv < 0);
        let (td, tp) = if mcu > mcv {
            (tdu, tpu)
        } else if mcu < mcv {
            (tdv, tpv)
        } else {
            aff_comp(tdu, tpu, tdv, tpv)
        };
        let (zdu, zpu) = acu.z_aff_dir(cu < 0);
        let (zdv, zpv) = acv.z_aff_dir(cv < 0);
        let (zd, zp) = aff_comp(zdu, zpu, zdv, zpv);

        let mx = if mcu >= mcv { mcu } else { mcv };
        let wl = nu.w_len.saturating_add(nv.w_len);
        let aff_new = RwAff {
            top_delta: td,
            top_min: tp,
            z_delta: zd,
            z_min: zp,
        };
        let idx = self.len as u32;
        self.nodes[self.len] = RwNode {
            kind: RW_KIND_CAT,
            aff_flags: aff_new.pack_flags(),
            w_len: wl,
            max_idx: mx,
            uv_or_exp: packed,
        };
        self.affs[self.len] = aff_new;
        self.len += 1;
        if free_bi != usize::MAX {
            self.intern[free_bi] = EpochSlot {
                epoch: ep,
                fp16: fp,
                val: idx,
            };
        }
        if mx > self.max_sym_used {
            self.max_sym_used = mx;
        }
        let wid = idx as i32;
        if flip { -wid } else { wid }
    }

    fn cat_raw(&mut self, u: i32, v: i32) -> i32 {
        if u == RW_UNKNOWN || v == RW_UNKNOWN {
            return RW_UNKNOWN;
        }
        if u == RW_ID {
            return v;
        }
        if v == RW_ID {
            return u;
        }
        if u == -v {
            return RW_ID;
        }
        let nu = self.nodes[u.unsigned_abs() as usize];
        let nv = self.nodes[v.unsigned_abs() as usize];
        self.cat_raw_loaded(u, nu, v, nv)
    }

    /// Conservative `46C`/`47C` `max_ts + 1` Beta bridge (`X_e · w`, machine-proved sound!).
    #[inline]
    pub fn alloc_beta_bridge(&mut self, w: i32) -> i32 {
        if w == RW_UNKNOWN {
            return RW_UNKNOWN;
        }
        if w == RW_ID {
            return RW_X1;
        }
        if let Some(k) = self.as_pow1_signed(w) {
            if k >= 0 {
                return match k.checked_add(1) {
                    Some(kp1) => self.pow1(kp1),
                    None => {
                        self.overflowed = true;
                        RW_UNKNOWN
                    }
                };
            }
        }
        let mx = self.max_idx(w);
        let e = match mx.max(1).checked_add(1) {
            Some(v) => v,
            None => {
                self.overflowed = true;
                return RW_UNKNOWN;
            }
        };
        let a = self.atom(e);
        self.cat(a, w)
    }

    /// Conservative `46C`/`47C` `max_ts + 1` `LN` fan address (`u · X_e^{-1}`, machine-proved sound!).
    #[inline]
    pub fn alloc_ln_addr(&mut self, u: i32) -> i32 {
        if u == RW_UNKNOWN {
            return RW_UNKNOWN;
        }
        let mx = self.max_idx(u);
        let e = match mx.max(1).checked_add(1) {
            Some(v) => v,
            None => {
                self.overflowed = true;
                return RW_UNKNOWN;
            }
        };
        let a = self.atom(e);
        if a == RW_UNKNOWN {
            return RW_UNKNOWN;
        }
        self.cat(u, -a)
    }

    /// `v0.8.9` (`62F` / `61C`) Pure read-only `O(1)` check: returns `Some(inner)` iff
    /// `w([0]) == 0 :: inner([0])`! Covers `-atom(e)` (`X_e^{-1}([0]) = [0, 0]`) and
    /// `cat(wl, -atom(e))` with `e > max_idx(wl)` (`alloc_ln_addr` lift!).
    /// Soundness: `ptLt_append_left [0]` (`IterMycE1SideAClosure.lean`).
    #[inline(always)]
    pub fn is_strict_lift_rw(&self, w: i32) -> Option<i32> {
        if w == RW_ID || w == RW_UNKNOWN {
            return None;
        }
        let nw = self.nodes[w.unsigned_abs() as usize];
        if w < 0 && nw.kind == RW_KIND_ATOM {
            return Some(RW_ID);
        }
        if nw.kind == RW_KIND_CAT {
            let (wl, wr) = if w > 0 {
                (nw.u(), nw.v())
            } else {
                (-nw.v(), -nw.u())
            };
            if wr < 0 && wl != RW_UNKNOWN {
                let nwr = self.nodes[wr.unsigned_abs() as usize];
                if nwr.kind == RW_KIND_ATOM {
                    let mx_wl = if wl == RW_ID {
                        0u32
                    } else {
                        self.nodes[wl.unsigned_abs() as usize].max_idx
                    };
                    if nwr.atom_e() > mx_wl {
                        return Some(wl);
                    }
                }
            }
        }
        None
    }

    /// `v0.8.9` (`62F` / `61C`) Lock-free, read-only `O(1)` dual `lift_peel` & right-suffix
    /// bijection cancellation! Preserves exact 3-way `ValidStack` order `cmp((a;w)([0]), b([0]))`:
    /// - `ar == br` (same trailing Thompson-F bijection): `(al;ar)([0]) cmp (bl;ar)([0]) <=> al([0]) cmp bl([0])`
    /// - Dual strict `lift` (`e_a != e_b` allowed!): `(0 :: a_inn([0])) cmp (0 :: b_inn([0])) <=> a_inn([0]) cmp b_inn([0])`
    /// - Root-vs-lift: `0 :: u([0]) > [0]` (`Greater`), `[0] < 0 :: v([0])` (`Less`).
    #[inline]
    pub fn peel_pair_rw(&self, a: &mut i32, w: &mut i32, b: &mut i32) -> (Option<Ordering>, bool) {
        let mut peeled = false;
        if *a == RW_ID && *w != RW_ID {
            *a = *w;
            *w = RW_ID;
            peeled = true;
        }
        for _ in 0..8 {
            if *w == RW_ID {
                break;
            }
            if *b == *w {
                *w = RW_ID;
                *b = RW_ID;
                peeled = true;
                break;
            }
            if *b == RW_ID {
                break;
            }
            let nb = self.nodes[(*b).unsigned_abs() as usize];
            if nb.kind != RW_KIND_CAT {
                break;
            }
            let (bl, br) = if *b > 0 {
                (nb.u(), nb.v())
            } else {
                (-nb.v(), -nb.u())
            };
            if br == *w {
                *w = RW_ID;
                *b = bl;
                peeled = true;
                break;
            }
            let nw = self.nodes[(*w).unsigned_abs() as usize];
            if nw.kind == RW_KIND_CAT {
                let (wl, wr) = if *w > 0 {
                    (nw.u(), nw.v())
                } else {
                    (-nw.v(), -nw.u())
                };
                if br == wr {
                    *w = wl;
                    *b = bl;
                    peeled = true;
                    continue;
                }
            }
            break;
        }
        if *w == RW_ID {
            for _ in 0..16 {
                if *a == *b {
                    return (Some(Ordering::Equal), peeled);
                }
                if *a == RW_ID || *b == RW_ID {
                    break;
                }
                let na = self.nodes[(*a).unsigned_abs() as usize];
                let nb = self.nodes[(*b).unsigned_abs() as usize];
                let mut a_cand_lift = *a < 0 && na.kind == RW_KIND_ATOM;
                let mut b_cand_lift = *b < 0 && nb.kind == RW_KIND_ATOM;
                if na.kind == RW_KIND_CAT && nb.kind == RW_KIND_CAT {
                    let (al, ar) = if *a > 0 {
                        (na.u(), na.v())
                    } else {
                        (-na.v(), -na.u())
                    };
                    let (bl, br) = if *b > 0 {
                        (nb.u(), nb.v())
                    } else {
                        (-nb.v(), -nb.u())
                    };
                    if ar == br {
                        *a = al;
                        *b = bl;
                        peeled = true;
                        continue;
                    }
                    a_cand_lift = ar < 0;
                    b_cand_lift = br < 0;
                } else {
                    if !a_cand_lift && na.kind == RW_KIND_CAT {
                        let ar = if *a > 0 { na.v() } else { -na.u() };
                        a_cand_lift = ar < 0;
                    }
                    if !b_cand_lift && nb.kind == RW_KIND_CAT {
                        let br = if *b > 0 { nb.v() } else { -nb.u() };
                        b_cand_lift = br < 0;
                    }
                }
                if a_cand_lift && b_cand_lift {
                    if let Some(a_inn) = self.is_strict_lift_rw(*a) {
                        if let Some(b_inn) = self.is_strict_lift_rw(*b) {
                            *a = a_inn;
                            *b = b_inn;
                            peeled = true;
                            continue;
                        }
                    }
                }
                break;
            }
            if *a == *b {
                return (Some(Ordering::Equal), peeled);
            }
            if *b == RW_ID && *a != RW_ID && self.is_strict_lift_rw(*a).is_some() {
                return (Some(Ordering::Greater), true);
            }
            if *a == RW_ID && *b != RW_ID && self.is_strict_lift_rw(*b).is_some() {
                return (Some(Ordering::Less), true);
            }
        }
        (None, peeled)
    }
}

// =============================================================================
// 2. Exact Barrier-Decomposed `GramRope` + `48C` `top_aff` / `z_aff` / `N1`
// =============================================================================

const ITEM_ID_MASK: u32 = (1u32 << 30) - 1;

const ROPE_TAG_EMPTY: u8 = 0;
const ROPE_TAG_Z: u8 = 1;
const ROPE_TAG_N: u8 = 2; // repeated segment: a = seg_id, b_or_cnt = rep >= 2
const ROPE_TAG_CAT: u8 = 3; // a = left_rid, b_or_cnt = right_rid
const ROPE_TAG_N1: u8 = 5; // run-length-factored singleton: top_sym = sym, a = tail_seg, b_or_cnt = top_cnt

/// Zero-allocation sentinel bit carried directly in bit 31 of the `u32` rope handle!
/// Eliminates ALL `CAT(pure, SENTINEL)` `RopeNode` allocations and `rope_intern` probes!
const SENT_BIT: u32 = 1u32 << 31;

/// Pre-populated direct LUT: `RID_EMPTY = 0`, `Z(1..=128) = 1..=128`, `RID_SENTINEL = SENT_BIT`!
/// Eliminates ALL `rope_intern` hash probes for `Z(1..=128)` and sentinel wrappers!
const RID_EMPTY: u32 = 0;
const RID_ONE: u32 = 1;
const Z_LUT_MAX: u64 = 128;
const RID_SENTINEL: u32 = RID_EMPTY | SENT_BIT;
const ROPE_BASE_LEN: usize = (Z_LUT_MAX as usize) + 1;

#[inline(always)]
const fn is_sent(rid: u32) -> bool {
    (rid & SENT_BIT) != 0
}

#[inline(always)]
const fn pure_rid(rid: u32) -> u32 {
    rid & !SENT_BIT
}

#[inline(always)]
const fn with_sent(rid: u32) -> u32 {
    rid | SENT_BIT
}
const SINGLE_N1_LUT_LEN: usize = 128;

const MAX_ROPE_DEPTH: usize = 128;
const TOP_CNT_MASK: u64 = (1u64 << 20) - 1;

/// Lightweight unpacked front item (`Z(cnt)` or `S1(sym, top_cnt, tail_seg)`).
#[derive(Copy, Clone, Eq, PartialEq, Debug, Default)]
struct UnpackedLeaf {
    sym: u32,      // 0 => Z(cnt), >0 => S1(sym, cnt, tail_seg)
    tail_seg: u32, // 0 for Z or trailing [0]
    cnt: u64,
}

impl UnpackedLeaf {
    #[inline(always)]
    const fn z(cnt: u64) -> Self {
        Self {
            sym: 0,
            tail_seg: 0,
            cnt,
        }
    }

    #[inline(always)]
    const fn s1(sym: u32, cnt: u64, tail_seg: u32) -> Self {
        Self { sym, tail_seg, cnt }
    }

    #[inline(always)]
    const fn is_z(self) -> bool {
        self.sym == 0
    }
}

#[derive(Copy, Clone, Debug, Default)]
struct SegNode {
    sym: u32,
    cnt: u64,
    nxt: u32,
    sym_len: u64,
}

/// 32-byte hash-consed persistent AVL-balanced `GramRope` node (exact half cache line!).
#[derive(Copy, Clone, Debug, Default)]
struct RopeNode {
    meta: u32,
    top_sym: u32,
    max_top: u32,
    a: u32,        // tail_seg for N1, seg_id for N, left_rid for Cat, 0 for Z
    b_or_cnt: u64, // right_rid as u64 for Cat, top_cnt for N1, rep for N, cnt for Z
    sym_len: u64,  // exact concrete symbol count (saturating at u64::MAX)
}

const _: () = {
    assert!(core::mem::size_of::<RopeNode>() == 32);
};

impl RopeNode {
    #[inline(always)]
    const fn pack_meta(tag: u8, has_sent: u8, depth: u16, top_cnt_lb: u32) -> u32 {
        ((tag as u32) & 7)
            | (((has_sent as u32) & 1) << 3)
            | (((depth as u32) & 0xFF) << 4)
            | ((top_cnt_lb & (TOP_CNT_MASK as u32)) << 12)
    }

    #[inline(always)]
    const fn tag(self) -> u8 {
        (self.meta & 7) as u8
    }

    #[inline(always)]
    const fn depth(self) -> u16 {
        ((self.meta >> 4) & 0xFF) as u16
    }

    #[inline(always)]
    const fn top_cnt_lb(self) -> u32 {
        self.meta >> 12
    }

    #[inline(always)]
    const fn right(self) -> u32 {
        self.b_or_cnt as u32
    }

    #[inline(always)]
    const fn cnt(self) -> u64 {
        self.b_or_cnt
    }
}

/// 32-byte exact slice-equality memo entry (`2` entries per cache line, ZERO false positives!).
#[derive(Copy, Clone, Debug, Default)]
struct EqMemoSlot {
    epoch: u32,
    a: u32,
    b: u32,
    _pad: u32,
    off_a: u64,
    off_b: u64,
    len: u64,
}

/// 16-byte cache-aligned memo entry (`4` entries = 1 cache line -> 4-way associative lookup!).
#[derive(Copy, Clone, Debug, Default)]
struct GramMemoSlot {
    epoch: u32,
    w: i32,
    in_rid: u32,
    out_rid: u32,
}

/// 24-byte `L1B k=1` blind-cut memo slot `(w, c, h) -> (out_c, out_h)`.
#[derive(Copy, Clone, Debug, Default)]
struct K1MemoSlot {
    epoch: u32,
    w: i32,
    in_c: u32,
    in_h: u32,
    out_c: u32,
    out_h: u32,
}

#[derive(Copy, Clone, Debug)]
enum RopeEvalFrame {
    Eval { w: i32, rid: u32, allow_strip: bool, skip_memo: bool },
    Second { v: i32 },
    Store { w: i32, in_rid: u32 },
    Reattach { w: i32, orig_rid: u32, prefix: u32, tail: u32 },
    DemandTail { w: i32, orig_rid: u32, stripped: u32, tail: u32, had_sent: bool },
}

#[derive(Copy, Clone, Debug)]
enum K1EvalFrame {
    Eval { w: i32, c: u32, h: u32 },
    Second { v: i32 },
    Store { w: i32, in_c: u32, in_h: u32 },
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum CutErr {
    Overflow,
    Budget,
    NeedMore,
    PoolFull,
}

pub struct RankGramCutEngine {
    pub dag: RankWordDAG,
    pub gramcut_q_enabled: bool,
    pub rangetable_dag_enabled: bool,
    /// `v0.8.3` (`50C` + `51F`) Proved-Sound Compressed `RangeTable_DAG` Engine!
    pub rt_dag: RangeTableDagEngine,
    // 0-segment cons-trie: seg_nodes[0] = (0, 1, u32::MAX, 1) sentinel [0]
    seg_nodes: Vec<SegNode>,
    seg_len: usize,
    seg_intern: Vec<EpochSlot>,
    seg_mask: usize,
    // L1-resident direct LUT for `N1(sym, 1, 0)` (`sym < 128`) — zero hash probes!
    single_n1_lut: [u32; SINGLE_N1_LUT_LEN],
    // Hash-consed persistent AVL `GramRope` DAG-SLP pool (exact ValidStacks, ZERO truncation!)
    ropes: Vec<RopeNode>,
    rope_len: usize,
    rope_intern: Vec<EpochSlot>,
    rope_mask: usize,
    // 4-way cache-aligned memo table `(w, prefix_rid) -> out_rid`
    gram_memo: Vec<GramMemoSlot>,
    gram_memo_mask: usize,
    // Fast `L1B k=1` blind-cut memo table `(w, c, h) -> (out_c, out_h)`
    k1_memo: Vec<K1MemoSlot>,
    k1_memo_mask: usize,
    // Decided word cache `abs(z) -> ord (-1 / 0 / +1)`
    word_ord_cache: Vec<WordOrdSlot>,
    word_ord_mask: usize,
    // Exact proved-equal slice memo cache for aligned `GramRope` comparison
    eq_memo: Vec<EqMemoSlot>,
    eq_memo_mask: usize,
    // Stackless evaluation frame stacks + zero-fill-free reusable left-spine scratch
    eval_stk: Vec<RopeEvalFrame>,
    k1_stk: Vec<K1EvalFrame>,
    spine_buf: [u32; MAX_ROPE_DEPTH],
    intern_epoch: u16, // O(1) epoch for fingerprinted intern tables
    memo_epoch: u32,   // O(1) epoch for memo tables
    saturated: bool,   // Graceful circuit-breaker on mega-titans
    budget_fails: u32,
    soft_clears: u32,
    total_ops: u64,
    max_total_ops: u64,
    // Diagnostic telemetry counters (zero POD overhead)
    pub diag_budget_hits: u64,
    pub diag_stk_ovf: u64,
    pub diag_seg_ovf: u64,
    pub diag_state_ovf: u64,
    pub diag_workbuf_ovf: u64,
    pub diag_trunc_ambig: u64,
    pub diag_unknown_rw: u64,
    pub diag_memo_hits: u64,
    pub diag_memo_misses: u64,
    pub diag_aff_top_hits: u64,
    pub diag_aff_z_hits: u64,
    pub diag_qcut_exact_hits: u64,
    pub diag_qcut_g_hits: u64,
    pub diag_rope_hits: u64,
    pub diag_lift_peels: u64,
}

impl RankGramCutEngine {
    pub fn new(rw_cap: usize, rule_cap: usize, memo_cap: usize) -> Self {
        let rcap = rule_cap.max(512);
        let seg_hcap = (rcap * 2).next_power_of_two();
        let rope_cap: usize = if memo_cap >= 262_144 {
            524_288
        } else if memo_cap >= 65_536 {
            262_144
        } else {
            32_768
        };
        let rope_hcap = (rope_cap * 2).next_power_of_two();
        let mcap = memo_cap.max(4096).next_power_of_two();
        let k1_cap = 16_384;
        let wcap = 4_096;
        let eq_cap = 32_768;

        let mut eng = Self {
            dag: RankWordDAG::new(rw_cap),
            gramcut_q_enabled: true,
            rangetable_dag_enabled: false,
            rt_dag: RangeTableDagEngine::new_empty(),
            seg_nodes: vec![SegNode::default(); rcap],
            seg_len: 0,
            seg_intern: vec![EpochSlot::default(); seg_hcap],
            seg_mask: seg_hcap - 1,
            single_n1_lut: [0u32; SINGLE_N1_LUT_LEN],
            ropes: vec![RopeNode::default(); rope_cap],
            rope_len: 0,
            rope_intern: vec![EpochSlot::default(); rope_hcap],
            rope_mask: rope_hcap - 1,
            gram_memo: vec![GramMemoSlot::default(); mcap],
            gram_memo_mask: mcap - 1,
            k1_memo: vec![K1MemoSlot::default(); k1_cap],
            k1_memo_mask: k1_cap - 1,
            word_ord_cache: vec![WordOrdSlot::default(); wcap],
            word_ord_mask: wcap - 1,
            eq_memo: vec![EqMemoSlot::default(); eq_cap],
            eq_memo_mask: eq_cap - 1,
            eval_stk: Vec::with_capacity(16_384),
            k1_stk: Vec::with_capacity(4096),
            spine_buf: [0u32; MAX_ROPE_DEPTH],
            intern_epoch: 1,
            memo_epoch: 1,
            saturated: false,
            budget_fails: 0,
            soft_clears: 0,
            total_ops: 0,
            max_total_ops: 1_500_000,
            diag_budget_hits: 0,
            diag_stk_ovf: 0,
            diag_seg_ovf: 0,
            diag_state_ovf: 0,
            diag_workbuf_ovf: 0,
            diag_trunc_ambig: 0,
            diag_unknown_rw: 0,
            diag_memo_hits: 0,
            diag_memo_misses: 0,
            diag_aff_top_hits: 0,
            diag_aff_z_hits: 0,
            diag_qcut_exact_hits: 0,
            diag_qcut_g_hits: 0,
            diag_rope_hits: 0,
            diag_lift_peels: 0,
        };
        eng.init_base_rules();
        eng
    }

    /// Flagship `v0.8.3` constructor: allocates ONLY `RankWordDAG` + `RangeTableDagEngine`
    /// (ZERO legacy `v0.8.2` `seg_nodes`/`ropes`/`gram_memo` RAM waste!).
    pub fn new_rangetable_dag(rw_cap: usize, rope_cap: usize, rec_cap: usize) -> Self {
        let k1_cap = 16_384;
        let wcap = 4_096;
        Self {
            dag: RankWordDAG::new(rw_cap),
            gramcut_q_enabled: true,
            rangetable_dag_enabled: true,
            rt_dag: RangeTableDagEngine::new(rw_cap, rope_cap, rec_cap),
            seg_nodes: Vec::new(),
            seg_len: 0,
            seg_intern: Vec::new(),
            seg_mask: 0,
            single_n1_lut: [0u32; SINGLE_N1_LUT_LEN],
            ropes: Vec::new(),
            rope_len: 0,
            rope_intern: Vec::new(),
            rope_mask: 0,
            gram_memo: Vec::new(),
            gram_memo_mask: 0,
            k1_memo: vec![K1MemoSlot::default(); k1_cap],
            k1_memo_mask: k1_cap - 1,
            word_ord_cache: vec![WordOrdSlot::default(); wcap],
            word_ord_mask: wcap - 1,
            eq_memo: Vec::new(),
            eq_memo_mask: 0,
            eval_stk: Vec::new(),
            k1_stk: Vec::with_capacity(4096),
            spine_buf: [0u32; MAX_ROPE_DEPTH],
            intern_epoch: 1,
            memo_epoch: 1,
            saturated: false,
            budget_fails: 0,
            soft_clears: 0,
            total_ops: 0,
            max_total_ops: 1_500_000,
            diag_budget_hits: 0,
            diag_stk_ovf: 0,
            diag_seg_ovf: 0,
            diag_state_ovf: 0,
            diag_workbuf_ovf: 0,
            diag_trunc_ambig: 0,
            diag_unknown_rw: 0,
            diag_memo_hits: 0,
            diag_memo_misses: 0,
            diag_aff_top_hits: 0,
            diag_aff_z_hits: 0,
            diag_qcut_exact_hits: 0,
            diag_qcut_g_hits: 0,
            diag_rope_hits: 0,
            diag_lift_peels: 0,
        }
    }

    pub fn new_empty() -> Self {
        Self {
            dag: RankWordDAG::new_empty(),
            gramcut_q_enabled: true,
            rangetable_dag_enabled: false,
            rt_dag: RangeTableDagEngine::new_empty(),
            seg_nodes: Vec::new(),
            seg_len: 0,
            seg_intern: Vec::new(),
            seg_mask: 0,
            single_n1_lut: [0u32; SINGLE_N1_LUT_LEN],
            ropes: Vec::new(),
            rope_len: 0,
            rope_intern: Vec::new(),
            rope_mask: 0,
            gram_memo: Vec::new(),
            gram_memo_mask: 0,
            k1_memo: Vec::new(),
            k1_memo_mask: 0,
            word_ord_cache: Vec::new(),
            word_ord_mask: 0,
            eq_memo: Vec::new(),
            eq_memo_mask: 0,
            eval_stk: Vec::new(),
            k1_stk: Vec::new(),
            spine_buf: [0u32; MAX_ROPE_DEPTH],
            intern_epoch: 1,
            memo_epoch: 1,
            saturated: false,
            budget_fails: 0,
            soft_clears: 0,
            total_ops: 0,
            max_total_ops: 1_500_000,
            diag_budget_hits: 0,
            diag_stk_ovf: 0,
            diag_seg_ovf: 0,
            diag_state_ovf: 0,
            diag_workbuf_ovf: 0,
            diag_trunc_ambig: 0,
            diag_unknown_rw: 0,
            diag_memo_hits: 0,
            diag_memo_misses: 0,
            diag_aff_top_hits: 0,
            diag_aff_z_hits: 0,
            diag_qcut_exact_hits: 0,
            diag_qcut_g_hits: 0,
            diag_rope_hits: 0,
            diag_lift_peels: 0,
        }
    }

    #[inline(always)]
    pub fn has_rangetable_dag(&self) -> bool {
        self.rt_dag.is_allocated()
    }

    #[inline(always)]
    pub fn has_legacy_gramrope(&self) -> bool {
        !self.ropes.is_empty()
    }

    #[inline(always)]
    pub fn aff_top_hits(&self) -> u64 {
        self.diag_aff_top_hits + self.rt_dag.diag_aff_top_hits
    }

    #[inline(always)]
    pub fn aff_z_hits(&self) -> u64 {
        self.diag_aff_z_hits + self.rt_dag.diag_aff_z_hits
    }

    #[inline(always)]
    pub fn is_allocated(&self) -> bool {
        self.dag.is_allocated()
    }

    #[inline(always)]
    pub fn is_saturated(&self) -> bool {
        self.saturated || self.dag.overflowed
    }

    #[inline(always)]
    pub fn set_max_total_ops(&mut self, cap: u64) {
        self.max_total_ops = cap;
    }

    #[inline(always)]
    pub fn set_gramcut_q_enabled(&mut self, en: bool) {
        self.gramcut_q_enabled = en;
    }

    pub fn capacity_sum(&self) -> usize {
        self.dag.capacity_sum()
            + self.rt_dag.capacity_sum()
            + self.seg_nodes.capacity()
            + self.seg_intern.capacity()
            + self.ropes.capacity()
            + self.rope_intern.capacity()
            + self.gram_memo.capacity()
            + self.k1_memo.capacity()
            + self.word_ord_cache.capacity()
            + self.eq_memo.capacity()
            + self.eval_stk.capacity()
            + self.k1_stk.capacity()
    }

    #[inline(always)]
    pub fn seg_rule_count(&self) -> usize {
        if self.rangetable_dag_enabled {
            self.rt_dag.rec_count()
        } else {
            self.seg_len
        }
    }

    #[inline(always)]
    pub fn block_rule_count(&self) -> usize {
        if self.rangetable_dag_enabled {
            self.rt_dag.rope_count()
        } else {
            self.rope_len
        }
    }

    fn init_rope_base(&mut self) {
        if self.ropes.len() < ROPE_BASE_LEN {
            return;
        }
        self.ropes[RID_EMPTY as usize] = RopeNode {
            meta: RopeNode::pack_meta(ROPE_TAG_EMPTY, 0, 0, 0),
            top_sym: 0,
            max_top: 0,
            a: 0,
            b_or_cnt: 0,
            sym_len: 0,
        };
        // Pre-populate `Z(1..=128)` at direct indices `1..=128` -> 0 hash probes on `mk_z(1..=128)`!
        for c in 1..=Z_LUT_MAX {
            self.ropes[c as usize] = RopeNode {
                meta: RopeNode::pack_meta(ROPE_TAG_Z, 0, 0, c as u32),
                top_sym: 0,
                max_top: 0,
                a: 0,
                b_or_cnt: c,
                sym_len: c,
            };
        }
        self.rope_len = ROPE_BASE_LEN;
        self.single_n1_lut = [0u32; SINGLE_N1_LUT_LEN];
    }

    fn init_base_rules(&mut self) {
        if self.seg_nodes.is_empty() || self.ropes.len() < ROPE_BASE_LEN {
            return;
        }
        self.seg_nodes[0] = SegNode {
            sym: 0,
            cnt: 1,
            nxt: u32::MAX,
            sym_len: 1,
        };
        self.seg_len = 1;
        self.init_rope_base();
    }

    /// Strictly `O(1)` reset via generation epoch bump!
    pub fn reset(&mut self) {
        if !self.dag.is_allocated() {
            return;
        }
        self.dag.reset();
        self.rt_dag.reset();
        if !self.seg_nodes.is_empty() {
            if self.intern_epoch == u16::MAX {
                self.seg_intern.fill(EpochSlot::default());
                self.rope_intern.fill(EpochSlot::default());
                self.intern_epoch = 1;
            } else {
                self.intern_epoch += 1;
            }
        }
        if self.memo_epoch == u32::MAX {
            self.gram_memo.fill(GramMemoSlot::default());
            self.k1_memo.fill(K1MemoSlot::default());
            self.word_ord_cache.fill(WordOrdSlot::default());
            self.eq_memo.fill(EqMemoSlot::default());
            self.memo_epoch = 1;
        } else {
            self.memo_epoch += 1;
        }
        self.eval_stk.clear();
        self.k1_stk.clear();
        self.saturated = false;
        self.budget_fails = 0;
        self.soft_clears = 0;
        self.total_ops = 0;
        self.diag_budget_hits = 0;
        self.diag_stk_ovf = 0;
        self.diag_seg_ovf = 0;
        self.diag_state_ovf = 0;
        self.diag_workbuf_ovf = 0;
        self.diag_trunc_ambig = 0;
        self.diag_unknown_rw = 0;
        self.diag_memo_hits = 0;
        self.diag_memo_misses = 0;
        self.diag_aff_top_hits = 0;
        self.diag_aff_z_hits = 0;
        self.diag_qcut_exact_hits = 0;
        self.diag_qcut_g_hits = 0;
        self.diag_rope_hits = 0;
        self.diag_lift_peels = 0;
        self.init_base_rules();
    }

    fn intern_seg(&mut self, sym: u32, cnt: u64, nxt: u32) -> Result<u32, CutErr> {
        let h = mix64(
            ((sym as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15))
                ^ cnt.wrapping_mul(0xbf58_476d_1ce4_e5b9)
                ^ ((nxt as u64).rotate_left(19)),
        );
        let ep = self.intern_epoch;
        let fp = (h >> 48) as u16;
        let start = (h as usize) & self.seg_mask;
        let mut free_bi = usize::MAX;
        for step in 0..HASH_MAX_PROBE {
            let bi = (start + step) & self.seg_mask;
            let sl = self.seg_intern[bi];
            if sl.epoch != ep {
                free_bi = bi;
                break;
            }
            if sl.fp16 != fp {
                continue;
            }
            let sn = self.seg_nodes[sl.val as usize];
            if sn.sym == sym && sn.cnt == cnt && sn.nxt == nxt {
                return Ok(sl.val);
            }
        }
        if self.seg_len >= self.seg_nodes.len() || self.seg_len >= (ITEM_ID_MASK as usize) {
            self.diag_seg_ovf += 1;
            self.saturated = true;
            return Err(CutErr::Overflow);
        }
        let id = self.seg_len as u32;
        let tail_len = if nxt == 0 {
            1u64
        } else {
            self.seg_nodes[nxt as usize].sym_len
        };
        let sym_len = cnt.saturating_add(tail_len);
        self.seg_nodes[self.seg_len] = SegNode {
            sym,
            cnt,
            nxt,
            sym_len,
        };
        self.seg_len += 1;
        if free_bi != usize::MAX {
            self.seg_intern[free_bi] = EpochSlot {
                epoch: ep,
                fp16: fp,
                val: id,
            };
        }
        Ok(id)
    }

    #[inline(always)]
    fn hash_rope(tag: u8, top_sym: u32, a: u32, b_or_cnt: u64) -> u64 {
        // Fast single-multiply-per-lane mix + final avalanching (2× lower ALU latency than double mix64!)
        let mut x = ((tag as u64) << 56)
            ^ ((top_sym as u64).wrapping_mul(0x94d0_49bb_1331_11eb))
            ^ ((a as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15))
            ^ b_or_cnt.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        x ^= x >> 31;
        x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^ (x >> 29)
    }

    #[allow(clippy::too_many_arguments)]
    fn intern_rope(
        &mut self,
        tag: u8,
        has_sent: u8,
        depth: u16,
        top_cnt_lb: u32,
        top_sym: u32,
        max_top: u32,
        a: u32,
        b_or_cnt: u64,
        sym_len: u64,
    ) -> Result<u32, CutErr> {
        let h = Self::hash_rope(tag, top_sym, a, b_or_cnt);
        let ep = self.intern_epoch;
        let fp = (h >> 48) as u16;
        let start = (h as usize) & self.rope_mask;
        let mut free_bi = usize::MAX;
        for step in 0..HASH_MAX_PROBE {
            let bi = (start + step) & self.rope_mask;
            let sl = self.rope_intern[bi];
            if sl.epoch != ep {
                free_bi = bi;
                break;
            }
            if sl.fp16 != fp {
                continue;
            }
            let rn = self.ropes[sl.val as usize];
            if rn.tag() == tag && rn.top_sym == top_sym && rn.a == a && rn.b_or_cnt == b_or_cnt {
                return Ok(sl.val);
            }
        }
        if self.rope_len >= self.ropes.len() {
            self.diag_state_ovf += 1;
            self.saturated = true;
            return Err(CutErr::Overflow);
        }
        let id = self.rope_len as u32;
        self.ropes[self.rope_len] = RopeNode {
            meta: RopeNode::pack_meta(tag, has_sent, depth, top_cnt_lb),
            top_sym,
            max_top,
            a,
            b_or_cnt,
            sym_len,
        };
        self.rope_len += 1;
        if free_bi != usize::MAX {
            self.rope_intern[free_bi] = EpochSlot {
                epoch: ep,
                fp16: fp,
                val: id,
            };
        }
        Ok(id)
    }

    #[inline(always)]
    fn mk_z(&mut self, cnt: u64) -> Result<u32, CutErr> {
        if cnt <= Z_LUT_MAX {
            return Ok(cnt as u32);
        }
        let lb = cnt.min(TOP_CNT_MASK) as u32;
        self.intern_rope(ROPE_TAG_Z, 0, 0, lb, 0, 0, 0, cnt, cnt)
    }

    #[inline(always)]
    fn mk_n1(&mut self, sym: u32, top_cnt: u64, tail_seg: u32) -> Result<u32, CutErr> {
        if tail_seg == 0 && top_cnt == 1 && (sym as usize) < SINGLE_N1_LUT_LEN {
            let cached = self.single_n1_lut[sym as usize];
            if cached != 0 {
                return Ok(cached);
            }
            let id = self.intern_rope(ROPE_TAG_N1, 0, 0, 1, sym, sym, 0, 1, 2)?;
            self.single_n1_lut[sym as usize] = id;
            return Ok(id);
        }
        let tail_len = if tail_seg == 0 {
            1u64
        } else {
            self.seg_nodes[tail_seg as usize].sym_len
        };
        let sl = top_cnt.saturating_add(tail_len);
        let lb = top_cnt.min(TOP_CNT_MASK) as u32;
        self.intern_rope(ROPE_TAG_N1, 0, 0, lb, sym, sym, tail_seg, top_cnt, sl)
    }

    #[inline(always)]
    fn mk_n(&mut self, seg_id: u32, rep: u64) -> Result<u32, CutErr> {
        let sn = self.seg_nodes[seg_id as usize];
        if rep == 1 {
            return self.mk_n1(sn.sym, sn.cnt, sn.nxt);
        }
        let sl = rep.saturating_mul(sn.sym_len);
        let lb = sn.cnt.min(TOP_CNT_MASK) as u32;
        self.intern_rope(ROPE_TAG_N, 0, 0, lb, sn.sym, sn.sym, seg_id, rep, sl)
    }

    #[inline(always)]
    fn hash_cat(l: u32, r: u32) -> u64 {
        let mut x = ((ROPE_TAG_CAT as u64) << 56)
            ^ ((l as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15))
            ^ ((r as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9));
        x ^= x >> 31;
        x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^ (x >> 29)
    }

    #[inline(always)]
    fn mk_cat_raw(&mut self, l: u32, r: u32) -> Result<u32, CutErr> {
        debug_assert!(!is_sent(l) && !is_sent(r));
        let h = Self::hash_cat(l, r);
        let ep = self.intern_epoch;
        let fp = (h >> 48) as u16;
        let start = (h as usize) & self.rope_mask;
        let mut free_bi = usize::MAX;
        let r64 = r as u64;
        for step in 0..HASH_MAX_PROBE {
            let bi = (start + step) & self.rope_mask;
            let sl = self.rope_intern[bi];
            if sl.epoch != ep {
                free_bi = bi;
                break;
            }
            if sl.fp16 != fp {
                continue;
            }
            let rn = self.ropes[sl.val as usize];
            if rn.tag() == ROPE_TAG_CAT && rn.a == l && rn.b_or_cnt == r64 {
                return Ok(sl.val);
            }
        }
        // Cache miss ONLY: load child nodes `l` and `r` to construct the new `CAT` node!
        if self.rope_len >= self.ropes.len() {
            self.diag_state_ovf += 1;
            self.saturated = true;
            return Err(CutErr::Overflow);
        }
        let nl = self.ropes[l as usize];
        let nr = self.ropes[r as usize];
        let depth = 1 + nl.depth().max(nr.depth());
        if (depth as usize) >= MAX_ROPE_DEPTH {
            self.diag_workbuf_ovf += 1;
            return Err(CutErr::Overflow);
        }
        let max_top = nl.max_top.max(nr.max_top);
        let sl = nl.sym_len.saturating_add(nr.sym_len);
        let id = self.rope_len as u32;
        self.ropes[self.rope_len] = RopeNode {
            meta: RopeNode::pack_meta(ROPE_TAG_CAT, 0, depth, nl.top_cnt_lb()),
            top_sym: nl.top_sym,
            max_top,
            a: l,
            b_or_cnt: r64,
            sym_len: sl,
        };
        self.rope_len += 1;
        if free_bi != usize::MAX {
            self.rope_intern[free_bi] = EpochSlot {
                epoch: ep,
                fp16: fp,
                val: id,
            };
        }
        Ok(id)
    }

    /// Persistent AVL-balanced concatenation preserving zero-allocation `SENT_BIT` tagging!
    fn join_balanced(&mut self, l: u32, r: u32) -> Result<u32, CutErr> {
        debug_assert!(!is_sent(l));
        if l == RID_EMPTY {
            return Ok(r);
        }
        let had_sent = is_sent(r);
        let rp = pure_rid(r);
        if rp == RID_EMPTY {
            return Ok(if had_sent { with_sent(l) } else { l });
        }
        let res = self.join_balanced_pure(l, rp)?;
        Ok(if had_sent { with_sent(res) } else { res })
    }

    fn join_balanced_pure(&mut self, l: u32, r: u32) -> Result<u32, CutErr> {
        let nl = self.ropes[l as usize];
        let nr = self.ropes[r as usize];
        let tl = nl.tag();
        let tr = nr.tag();
        if tl != ROPE_TAG_CAT && tr != ROPE_TAG_CAT {
            match (tl, tr) {
                (ROPE_TAG_Z, ROPE_TAG_Z) => {
                    let sum = nl.cnt().checked_add(nr.cnt()).ok_or(CutErr::Overflow)?;
                    return self.mk_z(sum);
                }
                (ROPE_TAG_N1, ROPE_TAG_N1)
                    if nl.top_sym == nr.top_sym && nl.a == nr.a && nl.cnt() == nr.cnt() =>
                {
                    let sid = self.intern_seg(nl.top_sym, nl.cnt(), nl.a)?;
                    return self.mk_n(sid, 2);
                }
                (ROPE_TAG_N1, ROPE_TAG_N) if nl.top_sym == nr.top_sym => {
                    let sn = self.seg_nodes[nr.a as usize];
                    if sn.cnt == nl.cnt() && sn.nxt == nl.a {
                        let sum = nr.cnt().checked_add(1).ok_or(CutErr::Overflow)?;
                        return self.mk_n(nr.a, sum);
                    }
                }
                (ROPE_TAG_N, ROPE_TAG_N1) if nl.top_sym == nr.top_sym => {
                    let sn = self.seg_nodes[nl.a as usize];
                    if sn.cnt == nr.cnt() && sn.nxt == nr.a {
                        let sum = nl.cnt().checked_add(1).ok_or(CutErr::Overflow)?;
                        return self.mk_n(nl.a, sum);
                    }
                }
                (ROPE_TAG_N, ROPE_TAG_N) if nl.a == nr.a => {
                    let sum = nl.cnt().checked_add(nr.cnt()).ok_or(CutErr::Overflow)?;
                    return self.mk_n(nl.a, sum);
                }
                _ => return self.mk_cat_raw(l, r),
            }
        }
        let dl = nl.depth();
        let dr = nr.depth();
        if dl > dr + 1 {
            let ll = nl.a;
            let lr = nl.right();
            let new_r = self.join_balanced_pure(lr, r)?;
            let dll = self.ropes[ll as usize].depth();
            let dnr = self.ropes[new_r as usize].depth();
            if dnr > dll + 1 {
                let nrr_node = self.ropes[new_r as usize];
                let nrl = nrr_node.a;
                let nrr = nrr_node.right();
                if self.ropes[nrr as usize].depth() >= self.ropes[nrl as usize].depth() {
                    let left = self.mk_cat_raw(ll, nrl)?;
                    self.mk_cat_raw(left, nrr)
                } else {
                    let mid = self.ropes[nrl as usize];
                    let left = self.mk_cat_raw(ll, mid.a)?;
                    let right = self.mk_cat_raw(mid.right(), nrr)?;
                    self.mk_cat_raw(left, right)
                }
            } else {
                self.mk_cat_raw(ll, new_r)
            }
        } else if dr > dl + 1 {
            let rl = nr.a;
            let rr = nr.right();
            let new_l = self.join_balanced_pure(l, rl)?;
            let dnl = self.ropes[new_l as usize].depth();
            let drr = self.ropes[rr as usize].depth();
            if dnl > drr + 1 {
                let nll_node = self.ropes[new_l as usize];
                let nll = nll_node.a;
                let nlr = nll_node.right();
                if self.ropes[nll as usize].depth() >= self.ropes[nlr as usize].depth() {
                    let right = self.mk_cat_raw(nlr, rr)?;
                    self.mk_cat_raw(nll, right)
                } else {
                    let mid = self.ropes[nlr as usize];
                    let left = self.mk_cat_raw(nll, mid.a)?;
                    let right = self.mk_cat_raw(mid.right(), rr)?;
                    self.mk_cat_raw(left, right)
                }
            } else {
                self.mk_cat_raw(new_l, rr)
            }
        } else {
            self.mk_cat_raw(l, r)
        }
    }

    #[inline(always)]
    fn prepend_z(&mut self, cnt: u64, rest: u32) -> Result<u32, CutErr> {
        let had_sent = is_sent(rest);
        let rp = pure_rid(rest);
        if rp == RID_EMPTY {
            let z = self.mk_z(cnt)?;
            return Ok(if had_sent { with_sent(z) } else { z });
        }
        let nr = self.ropes[rp as usize];
        if nr.tag() == ROPE_TAG_Z {
            let sum = cnt.checked_add(nr.cnt()).ok_or(CutErr::Overflow)?;
            let z = self.mk_z(sum)?;
            return Ok(if had_sent { with_sent(z) } else { z });
        }
        if nr.top_sym == 0 {
            let (first, tail) = self.unpack_front(rest)?;
            debug_assert!(first.is_z());
            let sum = cnt.checked_add(first.cnt).ok_or(CutErr::Overflow)?;
            let z = self.mk_z(sum)?;
            return self.join_balanced(z, tail);
        }
        let z = self.mk_z(cnt)?;
        self.join_balanced(z, rest)
    }

    #[inline(always)]
    fn prepend_n1(&mut self, sym: u32, top_cnt: u64, tail_seg: u32, rest: u32) -> Result<u32, CutErr> {
        let rp = pure_rid(rest);
        if rp == RID_EMPTY {
            let n = self.mk_n1(sym, top_cnt, tail_seg)?;
            return Ok(if is_sent(rest) { with_sent(n) } else { n });
        }
        let n = self.mk_n1(sym, top_cnt, tail_seg)?;
        self.join_balanced(n, rest)
    }

    fn unpack_front_single(&mut self, rid: u32) -> Result<(UnpackedLeaf, u32), CutErr> {
        let had_sent = is_sent(rid);
        let mut cur = pure_rid(rid);
        if cur == RID_EMPTY {
            return if had_sent {
                Err(CutErr::NeedMore)
            } else {
                Err(CutErr::Overflow)
            };
        }
        let mut rlen = 0usize;
        loop {
            let rn = self.ropes[cur as usize];
            match rn.tag() {
                ROPE_TAG_CAT => {
                    if rlen >= MAX_ROPE_DEPTH {
                        self.diag_workbuf_ovf += 1;
                        return Err(CutErr::Overflow);
                    }
                    self.spine_buf[rlen] = rn.right();
                    rlen += 1;
                    cur = rn.a;
                }
                ROPE_TAG_Z => {
                    let mut rest = RID_EMPTY;
                    while rlen > 0 {
                        rlen -= 1;
                        let r = self.spine_buf[rlen];
                        rest = self.join_balanced(rest, r)?;
                    }
                    let rest_out = if had_sent { with_sent(rest) } else { rest };
                    return Ok((UnpackedLeaf::z(rn.cnt()), rest_out));
                }
                ROPE_TAG_N1 => {
                    let mut rest = RID_EMPTY;
                    while rlen > 0 {
                        rlen -= 1;
                        let r = self.spine_buf[rlen];
                        rest = self.join_balanced(rest, r)?;
                    }
                    let rest_out = if had_sent { with_sent(rest) } else { rest };
                    return Ok((UnpackedLeaf::s1(rn.top_sym, rn.cnt(), rn.a), rest_out));
                }
                ROPE_TAG_N => {
                    let sn = self.seg_nodes[rn.a as usize];
                    let mut rest = if rn.cnt() > 1 {
                        self.mk_n(rn.a, rn.cnt() - 1)?
                    } else {
                        RID_EMPTY
                    };
                    while rlen > 0 {
                        rlen -= 1;
                        let r = self.spine_buf[rlen];
                        rest = self.join_balanced(rest, r)?;
                    }
                    let rest_out = if had_sent { with_sent(rest) } else { rest };
                    return Ok((UnpackedLeaf::s1(sn.sym, sn.cnt, sn.nxt), rest_out));
                }
                _ => return Err(CutErr::Overflow),
            }
        }
    }

    #[inline]
    fn unpack_front(&mut self, rid: u32) -> Result<(UnpackedLeaf, u32), CutErr> {
        let (mut atom, mut rest) = self.unpack_front_single(rid)?;
        if atom.is_z() {
            while pure_rid(rest) != RID_EMPTY
                && self.ropes[pure_rid(rest) as usize].top_sym == 0
            {
                let (next_z, next_rest) = self.unpack_front_single(rest)?;
                debug_assert!(next_z.is_z());
                atom.cnt = atom.cnt.checked_add(next_z.cnt).ok_or(CutErr::Overflow)?;
                rest = next_rest;
            }
        }
        Ok((atom, rest))
    }

    fn split_barrier(&mut self, rid: u32, mx: u32) -> Result<(u32, u32), CutErr> {
        if is_sent(rid) {
            let pure = pure_rid(rid);
            let (p, t) = self.split_barrier(pure, mx)?;
            return Ok((p, with_sent(t)));
        }
        let rn = self.ropes[rid as usize];
        if rn.top_sym > mx {
            return Ok((RID_EMPTY, rid));
        }
        if rn.max_top <= mx {
            return Ok((rid, RID_EMPTY));
        }
        let l = rn.a;
        let r = rn.right();
        if self.ropes[l as usize].max_top > mx {
            let (lp, lt) = self.split_barrier(l, mx)?;
            let tail = self.join_balanced(lt, r)?;
            Ok((lp, tail))
        } else if self.ropes[r as usize].top_sym > mx {
            Ok((l, r))
        } else {
            let (rp, rt) = self.split_barrier(r, mx)?;
            let pref = self.join_balanced(l, rp)?;
            Ok((pref, rt))
        }
    }

    #[inline]
    fn rebuild_left_spine_buf(
        &mut self,
        mut acc: u32,
        mut rlen: usize,
        had_sent: bool,
    ) -> Result<u32, CutErr> {
        while rlen > 0 {
            rlen -= 1;
            let r = self.spine_buf[rlen];
            acc = self.mk_cat_raw(acc, r)?;
        }
        Ok(if had_sent { with_sent(acc) } else { acc })
    }

    /// Applies exact `48C` `top_aff` shift `c -> c + dm` (`c + dm >= 1`) to the leftmost leaf
    /// of `rid` in `O(1)` for bare leaves and `O(depth)` left-spine walk for `CAT` ropes!
    #[inline]
    fn apply_top_aff_rope(&mut self, rid: u32, mx: u32, dm: i64) -> Result<u32, CutErr> {
        if dm == 0 {
            return Ok(rid);
        }
        let had_sent = is_sent(rid);
        let mut cur = pure_rid(rid);
        let rn0 = self.ropes[cur as usize];
        if rn0.tag() == ROPE_TAG_N1 {
            debug_assert_eq!(rn0.top_sym, mx);
            let nc128 = (rn0.cnt() as i128) + (dm as i128);
            if nc128 < 1 || nc128 > (u64::MAX as i128) {
                return Err(CutErr::Overflow);
            }
            let nl = self.mk_n1(mx, nc128 as u64, rn0.a)?;
            return Ok(if had_sent { with_sent(nl) } else { nl });
        }
        let mut rlen = 0usize;
        loop {
            let rn = self.ropes[cur as usize];
            match rn.tag() {
                ROPE_TAG_CAT => {
                    if rlen >= MAX_ROPE_DEPTH {
                        return Err(CutErr::Overflow);
                    }
                    self.spine_buf[rlen] = rn.right();
                    rlen += 1;
                    cur = rn.a;
                }
                ROPE_TAG_N1 => {
                    debug_assert_eq!(rn.top_sym, mx);
                    let nc128 = (rn.cnt() as i128) + (dm as i128);
                    if nc128 < 1 || nc128 > (u64::MAX as i128) {
                        return Err(CutErr::Overflow);
                    }
                    let nl = self.mk_n1(mx, nc128 as u64, rn.a)?;
                    return self.rebuild_left_spine_buf(nl, rlen, had_sent);
                }
                ROPE_TAG_N => {
                    let sn = self.seg_nodes[rn.a as usize];
                    debug_assert_eq!(sn.sym, mx);
                    let nc128 = (sn.cnt as i128) + (dm as i128);
                    if nc128 < 1 || nc128 > (u64::MAX as i128) {
                        return Err(CutErr::Overflow);
                    }
                    let nl1 = self.mk_n1(mx, nc128 as u64, sn.nxt)?;
                    let mut rest = self.mk_n(rn.a, rn.cnt() - 1)?;
                    while rlen > 0 {
                        rlen -= 1;
                        let r = self.spine_buf[rlen];
                        rest = self.join_balanced(rest, r)?;
                    }
                    let merged = self.join_balanced(nl1, rest)?;
                    return Ok(if had_sent { with_sent(merged) } else { merged });
                }
                _ => return Err(CutErr::Overflow),
            }
        }
    }

    /// Applies exact `48C` `z_aff` shift `n0 -> n0 + d0` (`n0 + d0 >= 1`) to the leftmost `Z` leaf
    /// of `rid` in `O(1)` (`1` integer add via `Z_LUT_MAX`) for bare `Z` leaves and `O(depth)` for `CAT` ropes!
    #[inline]
    fn apply_z_aff_rope(&mut self, rid: u32, d0: i64) -> Result<u32, CutErr> {
        if d0 == 0 {
            return Ok(rid);
        }
        let had_sent = is_sent(rid);
        let mut cur = pure_rid(rid);
        let rn0 = self.ropes[cur as usize];
        if rn0.tag() == ROPE_TAG_Z {
            let nc128 = (rn0.cnt() as i128) + (d0 as i128);
            if nc128 < 1 || nc128 > (u64::MAX as i128) {
                return Err(CutErr::Overflow);
            }
            let nl = self.mk_z(nc128 as u64)?;
            return Ok(if had_sent { with_sent(nl) } else { nl });
        }
        let mut rlen = 0usize;
        loop {
            let rn = self.ropes[cur as usize];
            match rn.tag() {
                ROPE_TAG_CAT => {
                    if rlen >= MAX_ROPE_DEPTH {
                        return Err(CutErr::Overflow);
                    }
                    self.spine_buf[rlen] = rn.right();
                    rlen += 1;
                    cur = rn.a;
                }
                ROPE_TAG_Z => {
                    let nc128 = (rn.cnt() as i128) + (d0 as i128);
                    if nc128 < 1 || nc128 > (u64::MAX as i128) {
                        return Err(CutErr::Overflow);
                    }
                    let nl = self.mk_z(nc128 as u64)?;
                    return self.rebuild_left_spine_buf(nl, rlen, had_sent);
                }
                _ => return Err(CutErr::Overflow),
            }
        }
    }

    fn step_pos_rope(&mut self, rid: u32, i: u32) -> Result<u32, CutErr> {
        if rid == RID_SENTINEL {
            return Err(CutErr::NeedMore);
        }
        let had_sent = is_sent(rid);
        let mut cur = pure_rid(rid);
        if self.ropes[cur as usize].top_sym > i {
            return Ok(rid);
        }
        {
            let mut rlen = 0usize;
            loop {
                let rn = self.ropes[cur as usize];
                match rn.tag() {
                    ROPE_TAG_CAT => {
                        if rlen >= MAX_ROPE_DEPTH {
                            break;
                        }
                        self.spine_buf[rlen] = rn.right();
                        rlen += 1;
                        cur = rn.a;
                    }
                    ROPE_TAG_N1 => {
                        if rn.top_sym > i {
                            return Ok(rid);
                        }
                        let nl = if rn.top_sym == i {
                            let nc = rn.cnt().checked_add(1).ok_or(CutErr::Overflow)?;
                            self.mk_n1(i, nc, rn.a)?
                        } else {
                            let sid = self.intern_seg(rn.top_sym, rn.cnt(), rn.a)?;
                            self.mk_n1(i, 1, sid)?
                        };
                        return self.rebuild_left_spine_buf(nl, rlen, had_sent);
                    }
                    ROPE_TAG_Z if rn.cnt() >= 2 => {
                        let nl = self.mk_z(rn.cnt() - 1)?;
                        return self.rebuild_left_spine_buf(nl, rlen, had_sent);
                    }
                    _ => break,
                }
            }
        }
        let (top, rest) = self.unpack_front(rid)?;
        if !top.is_z() {
            if top.sym > i {
                return Ok(rid);
            }
            return if top.sym == i {
                let nc = top.cnt.checked_add(1).ok_or(CutErr::Overflow)?;
                self.prepend_n1(i, nc, top.tail_seg, rest)
            } else {
                let sid = self.intern_seg(top.sym, top.cnt, top.tail_seg)?;
                self.prepend_n1(i, 1, sid, rest)
            };
        }
        let n0 = top.cnt;
        if n0 >= 2 {
            return self.prepend_z(n0 - 1, rest);
        }
        if rest == RID_EMPTY {
            return self.mk_n1(i, 1, 0);
        }
        let (second, rest2) = self.unpack_front(rest)?;
        if second.is_z() || second.sym < i {
            return Ok(rest);
        }
        if second.sym == i {
            let tail = if second.cnt >= 2 {
                self.prepend_n1(i, second.cnt - 1, second.tail_seg, rest2)?
            } else if second.tail_seg == 0 {
                self.prepend_z(1, rest2)?
            } else {
                let tn = self.seg_nodes[second.tail_seg as usize];
                self.prepend_n1(tn.sym, tn.cnt, tn.nxt, rest2)?
            };
            return self.prepend_n1(i, 1, 0, tail);
        }
        self.prepend_n1(i, 1, 0, rest)
    }

    fn step_neg_rope(&mut self, rid: u32, i: u32) -> Result<u32, CutErr> {
        if rid == RID_SENTINEL {
            return Err(CutErr::NeedMore);
        }
        let had_sent = is_sent(rid);
        let mut cur = pure_rid(rid);
        if self.ropes[cur as usize].top_sym > i {
            return Ok(rid);
        }
        {
            let mut rlen = 0usize;
            loop {
                let rn = self.ropes[cur as usize];
                match rn.tag() {
                    ROPE_TAG_CAT => {
                        if rlen >= MAX_ROPE_DEPTH {
                            break;
                        }
                        self.spine_buf[rlen] = rn.right();
                        rlen += 1;
                        cur = rn.a;
                    }
                    ROPE_TAG_Z => {
                        let nc = rn.cnt().checked_add(1).ok_or(CutErr::Overflow)?;
                        let nl = self.mk_z(nc)?;
                        return self.rebuild_left_spine_buf(nl, rlen, had_sent);
                    }
                    ROPE_TAG_N1 => {
                        if rn.top_sym > i {
                            return Ok(rid);
                        }
                        if rn.top_sym < i {
                            return self.join_balanced(RID_ONE, rid);
                        }
                        if rn.cnt() >= 2 {
                            let nl = self.mk_n1(i, rn.cnt() - 1, rn.a)?;
                            return self.rebuild_left_spine_buf(nl, rlen, had_sent);
                        }
                        if rn.a != 0 {
                            let tn = self.seg_nodes[rn.a as usize];
                            let nl = self.mk_n1(tn.sym, tn.cnt, tn.nxt)?;
                            return self.rebuild_left_spine_buf(nl, rlen, had_sent);
                        }
                        break;
                    }
                    _ => break,
                }
            }
        }
        let (top, rest) = self.unpack_front(rid)?;
        if top.is_z() {
            let nc = top.cnt.checked_add(1).ok_or(CutErr::Overflow)?;
            return self.prepend_z(nc, rest);
        }
        if top.sym > i {
            return Ok(rid);
        }
        if top.sym < i {
            return self.prepend_z(1, rid);
        }
        if top.cnt >= 2 {
            return self.prepend_n1(i, top.cnt - 1, top.tail_seg, rest);
        }
        if top.tail_seg != 0 {
            let tn = self.seg_nodes[top.tail_seg as usize];
            return self.prepend_n1(tn.sym, tn.cnt, tn.nxt, rest);
        }
        if rest == RID_EMPTY {
            return Ok(RID_ONE);
        }
        let (second, rest2) = self.unpack_front(rest)?;
        if second.is_z() {
            let tail = if second.cnt > 1 {
                self.prepend_z(second.cnt - 1, rest2)?
            } else {
                rest2
            };
            let mid = self.prepend_n1(i, 1, 0, tail)?;
            return self.prepend_z(1, mid);
        }
        if second.sym > i {
            return self.prepend_z(1, rest);
        }
        let mid = if second.sym == i {
            let nc = second.cnt.checked_add(1).ok_or(CutErr::Overflow)?;
            self.prepend_n1(i, nc, second.tail_seg, rest2)?
        } else {
            let sid2 = self.intern_seg(second.sym, second.cnt, second.tail_seg)?;
            self.prepend_n1(i, 1, sid2, rest2)?
        };
        self.prepend_z(1, mid)
    }

    fn step_pow1_rope(&mut self, rid: u32, k: i64) -> Result<u32, CutErr> {
        if k == 0 {
            return Ok(rid);
        }
        if rid == RID_SENTINEL {
            return Err(CutErr::NeedMore);
        }
        if self.ropes[pure_rid(rid) as usize].top_sym > 1 {
            return Ok(rid);
        }
        let (top, rest) = self.unpack_front(rid)?;
        if k < 0 {
            let m = k.unsigned_abs();
            if top.is_z() {
                let nc = top.cnt.checked_add(m).ok_or(CutErr::Overflow)?;
                return self.prepend_z(nc, rest);
            }
            if top.sym > 1 {
                return Ok(rid);
            }
            if m < top.cnt {
                return self.prepend_n1(1, top.cnt - m, 0, rest);
            }
            let rem = m - top.cnt;
            let pre = self.prepend_n1(1, 1, 0, rest)?;
            let mut cur = self.step_neg_rope(pre, 1)?;
            if rem > 0 {
                let (ct, cr) = self.unpack_front(cur)?;
                debug_assert!(ct.is_z());
                let nc = ct.cnt.checked_add(rem).ok_or(CutErr::Overflow)?;
                cur = self.prepend_z(nc, cr)?;
            }
            Ok(cur)
        } else {
            let m = k as u64;
            if !top.is_z() {
                if top.sym > 1 {
                    return Ok(rid);
                }
                let nc = top.cnt.checked_add(m).ok_or(CutErr::Overflow)?;
                return self.prepend_n1(1, nc, 0, rest);
            }
            let n0 = top.cnt;
            if m < n0 {
                return self.prepend_z(n0 - m, rest);
            }
            let rem = m - n0;
            let pre = self.prepend_z(1, rest)?;
            let mut cur = self.step_pos_rope(pre, 1)?;
            if rem > 0 {
                let (ct, cr) = self.unpack_front(cur)?;
                debug_assert_eq!(ct.sym, 1);
                let nc = ct.cnt.checked_add(rem).ok_or(CutErr::Overflow)?;
                cur = self.prepend_n1(1, nc, 0, cr)?;
            }
            Ok(cur)
        }
    }

    #[inline(always)]
    fn memo_bucket(w: i32, in_rid: u32, mask: usize) -> usize {
        let mut x = ((w as u32) as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)
            ^ ((in_rid as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9));
        x ^= x >> 31;
        x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
        (((x ^ (x >> 29)) as usize) & !3usize) & mask
    }

    #[inline(always)]
    fn memo_get(&self, w: i32, in_rid: u32) -> Option<u32> {
        let base = Self::memo_bucket(w, in_rid, self.gram_memo_mask);
        let ep = self.memo_epoch;
        for way in 0..4 {
            let sl = self.gram_memo[base + way];
            if sl.epoch == ep && sl.w == w && sl.in_rid == in_rid {
                return Some(sl.out_rid);
            }
        }
        None
    }

    #[inline(always)]
    fn memo_put(&mut self, w: i32, in_rid: u32, out_rid: u32) {
        let base = Self::memo_bucket(w, in_rid, self.gram_memo_mask);
        let ep = self.memo_epoch;
        for way in 0..4 {
            let sl = self.gram_memo[base + way];
            if sl.epoch != ep || (sl.w == w && sl.in_rid == in_rid) {
                self.gram_memo[base + way] = GramMemoSlot {
                    epoch: ep,
                    w,
                    in_rid,
                    out_rid,
                };
                return;
            }
        }
        let vic = (((w as u32) ^ in_rid.rotate_left(7)) & 3) as usize;
        self.gram_memo[base + vic] = GramMemoSlot {
            epoch: ep,
            w,
            in_rid,
            out_rid,
        };
    }

    #[inline(always)]
    pub fn seed_from_zero(&mut self, w: i32, out_rid: u32, _exact: bool) {
        if self.saturated || w == RW_ID || w == RW_UNKNOWN || out_rid == RID_EMPTY {
            return;
        }
        if self.rangetable_dag_enabled {
            self.rt_dag.zero_memo_put(w, out_rid);
        } else if !self.gram_memo.is_empty() {
            self.memo_put(w, RID_ONE, out_rid);
        }
    }

    #[inline(always)]
    fn word_ord_get(&self, z: i32) -> Option<Ordering> {
        let aid = z.unsigned_abs();
        let bi = (mix64(aid as u64) as usize) & self.word_ord_mask;
        let sl = self.word_ord_cache[bi];
        if sl.epoch == self.memo_epoch && sl.node_id == aid {
            let o = if z < 0 { -sl.ord } else { sl.ord };
            return Some(if o < 0 {
                Ordering::Less
            } else if o > 0 {
                Ordering::Greater
            } else {
                Ordering::Equal
            });
        }
        None
    }

    #[inline(always)]
    fn word_ord_put(&mut self, z: i32, ord: Ordering) {
        let aid = z.unsigned_abs();
        let bi = (mix64(aid as u64) as usize) & self.word_ord_mask;
        let mut s = match ord {
            Ordering::Less => -1i8,
            Ordering::Equal => 0i8,
            Ordering::Greater => 1i8,
        };
        if z < 0 {
            s = -s;
        }
        self.word_ord_cache[bi] = WordOrdSlot {
            epoch: self.memo_epoch,
            node_id: aid,
            ord: s,
        };
    }

    #[inline(always)]
    fn eq_slice_key(a: u32, off_a: u64, b: u32, off_b: u64) -> (u32, u64, u32, u64) {
        if (a, off_a) <= (b, off_b) {
            (a, off_a, b, off_b)
        } else {
            (b, off_b, a, off_a)
        }
    }

    #[inline(always)]
    fn eq_slice_bucket(&self, x: u32, ox: u64, y: u32, oy: u64, len: u64) -> usize {
        let mut h = (x as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)
            ^ (y as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9)
            ^ ox.rotate_left(13)
            ^ oy.rotate_left(29)
            ^ len.wrapping_mul(0x94d0_49bb_1331_11eb);
        h ^= h >> 31;
        h = h.wrapping_mul(0x94d0_49bb_1331_11eb);
        (((h ^ (h >> 29)) as usize) & !3usize) & self.eq_memo_mask
    }

    #[inline(always)]
    fn eq_memo_has(&self, a: u32, off_a: u64, b: u32, off_b: u64, len: u64) -> bool {
        if self.eq_memo.is_empty() {
            return false;
        }
        let (x, ox, y, oy) = Self::eq_slice_key(a, off_a, b, off_b);
        let base = self.eq_slice_bucket(x, ox, y, oy, len);
        let ep = self.memo_epoch;
        for way in 0..4 {
            let sl = self.eq_memo[base + way];
            if sl.epoch == ep
                && sl.a == x
                && sl.b == y
                && sl.off_a == ox
                && sl.off_b == oy
                && sl.len == len
            {
                return true;
            }
        }
        false
    }

    #[inline(always)]
    fn eq_memo_put(&mut self, a: u32, off_a: u64, b: u32, off_b: u64, len: u64) {
        if self.eq_memo.is_empty() || (a == b && off_a == off_b) {
            return;
        }
        let (x, ox, y, oy) = Self::eq_slice_key(a, off_a, b, off_b);
        let base = self.eq_slice_bucket(x, ox, y, oy, len);
        let ep = self.memo_epoch;
        for way in 0..4 {
            let sl = self.eq_memo[base + way];
            if sl.epoch != ep
                || (sl.a == x
                    && sl.b == y
                    && sl.off_a == ox
                    && sl.off_b == oy
                    && sl.len == len)
            {
                self.eq_memo[base + way] = EqMemoSlot {
                    epoch: ep,
                    a: x,
                    b: y,
                    _pad: 0,
                    off_a: ox,
                    off_b: oy,
                    len,
                };
                return;
            }
        }
        let vic = ((x ^ y.rotate_left(5) ^ (ox as u32)) & 3) as usize;
        self.eq_memo[base + vic] = EqMemoSlot {
            epoch: ep,
            a: x,
            b: y,
            _pad: 0,
            off_a: ox,
            off_b: oy,
            len,
        };
    }

    fn cmp_leaf_slices(
        &self,
        na: RopeNode,
        off_a: u64,
        nb: RopeNode,
        off_b: u64,
        mut rem: u64,
    ) -> Option<Ordering> {
        if na.tag() == ROPE_TAG_Z && nb.tag() == ROPE_TAG_Z {
            return Some(Ordering::Equal);
        }
        if na.tag() == ROPE_TAG_N && nb.tag() == ROPE_TAG_N && na.a == nb.a {
            let sl = self.seg_nodes[na.a as usize].sym_len;
            if sl > 0 && (off_a % sl) == (off_b % sl) {
                return Some(Ordering::Equal);
            }
        }
        if na.tag() == ROPE_TAG_N1
            && nb.tag() == ROPE_TAG_N1
            && na.top_sym == nb.top_sym
            && na.a == nb.a
            && na.cnt() == nb.cnt()
            && off_a == off_b
        {
            return Some(Ordering::Equal);
        }
        struct LeafCur {
            is_z: bool,
            seg_root: u32,
            cur_seg: u32,
            cur_sym: u32,
            cur_cnt: u64,
        }
        impl LeafCur {
            fn init(eng: &RankGramCutEngine, rn: RopeNode, off: u64) -> Self {
                if rn.tag() == ROPE_TAG_Z {
                    return Self {
                        is_z: true,
                        seg_root: 0,
                        cur_seg: u32::MAX,
                        cur_sym: 0,
                        cur_cnt: u64::MAX,
                    };
                }
                if rn.tag() == ROPE_TAG_N1 {
                    let mut skip = off;
                    if skip < rn.cnt() {
                        return Self {
                            is_z: false,
                            seg_root: u32::MAX,
                            cur_seg: rn.a,
                            cur_sym: rn.top_sym,
                            cur_cnt: rn.cnt() - skip,
                        };
                    }
                    skip -= rn.cnt();
                    let mut s = rn.a;
                    loop {
                        if s == 0 {
                            return Self {
                                is_z: false,
                                seg_root: u32::MAX,
                                cur_seg: u32::MAX,
                                cur_sym: 0,
                                cur_cnt: 1,
                            };
                        }
                        let sn = eng.seg_nodes[s as usize];
                        if skip < sn.cnt {
                            return Self {
                                is_z: false,
                                seg_root: u32::MAX,
                                cur_seg: sn.nxt,
                                cur_sym: sn.sym,
                                cur_cnt: sn.cnt - skip,
                            };
                        }
                        skip -= sn.cnt;
                        s = sn.nxt;
                    }
                }
                let root = rn.a;
                let sl = eng.seg_nodes[root as usize].sym_len;
                let mut skip = if sl > 0 { off % sl } else { 0 };
                let mut s = root;
                loop {
                    if s == 0 {
                        return Self {
                            is_z: false,
                            seg_root: root,
                            cur_seg: u32::MAX,
                            cur_sym: 0,
                            cur_cnt: 1,
                        };
                    }
                    let sn = eng.seg_nodes[s as usize];
                    if skip < sn.cnt {
                        return Self {
                            is_z: false,
                            seg_root: root,
                            cur_seg: sn.nxt,
                            cur_sym: sn.sym,
                            cur_cnt: sn.cnt - skip,
                        };
                    }
                    skip -= sn.cnt;
                    s = sn.nxt;
                }
            }

            #[inline(always)]
            fn refill(&mut self, eng: &RankGramCutEngine) {
                if self.cur_cnt > 0 || self.is_z {
                    return;
                }
                let s = if self.cur_seg == u32::MAX {
                    self.seg_root
                } else {
                    self.cur_seg
                };
                if s == 0 {
                    self.cur_sym = 0;
                    self.cur_cnt = 1;
                    self.cur_seg = u32::MAX;
                } else {
                    let sn = eng.seg_nodes[s as usize];
                    self.cur_sym = sn.sym;
                    self.cur_cnt = sn.cnt;
                    self.cur_seg = sn.nxt;
                }
            }
        }

        let mut ca = LeafCur::init(self, na, off_a);
        let mut cb = LeafCur::init(self, nb, off_b);
        for _ in 0..4096 {
            if rem == 0 {
                return Some(Ordering::Equal);
            }
            ca.refill(self);
            cb.refill(self);
            if ca.cur_sym != cb.cur_sym {
                return Some(cb.cur_sym.cmp(&ca.cur_sym));
            }
            let m = ca.cur_cnt.min(cb.cur_cnt).min(rem);
            if !ca.is_z {
                ca.cur_cnt -= m;
            }
            if !cb.is_z {
                cb.cur_cnt -= m;
            }
            rem -= m;
        }
        None
    }

    pub fn cmp_ropes_aligned(&mut self, rid_a: u32, rid_b: u32) -> Option<Ordering> {
        if rid_a == rid_b {
            return Some(Ordering::Equal);
        }
        let na = self.ropes[rid_a as usize];
        let nb = self.ropes[rid_b as usize];
        if na.top_sym != nb.top_sym {
            return Some(nb.top_sym.cmp(&na.top_sym));
        }
        if na.sym_len < u64::MAX && nb.sym_len < u64::MAX {
            let min_len = na.sym_len.min(nb.sym_len);
            if min_len == 0 {
                return Some(na.sym_len.cmp(&nb.sym_len));
            }
            let mut steps = 0u32;
            if let Some(o) = self.cmp_slices_rec(rid_a, 0, rid_b, 0, min_len, 0, &mut steps) {
                return Some(if o == Ordering::Equal {
                    na.sym_len.cmp(&nb.sym_len)
                } else {
                    o
                });
            }
        }
        self.cmp_exact_ropes(rid_a, rid_b)
    }

    #[allow(clippy::too_many_arguments)]
    fn cmp_slices_rec(
        &mut self,
        mut a: u32,
        mut off_a: u64,
        mut b: u32,
        mut off_b: u64,
        len: u64,
        depth: usize,
        steps: &mut u32,
    ) -> Option<Ordering> {
        if a == b && off_a == off_b {
            return Some(Ordering::Equal);
        }
        loop {
            let na = self.ropes[a as usize];
            if na.tag() != ROPE_TAG_CAT {
                break;
            }
            let ll = self.ropes[na.a as usize].sym_len;
            if off_a + len <= ll {
                a = na.a;
            } else if off_a >= ll {
                a = na.right();
                off_a -= ll;
            } else {
                break;
            }
        }
        loop {
            let nb = self.ropes[b as usize];
            if nb.tag() != ROPE_TAG_CAT {
                break;
            }
            let ll = self.ropes[nb.a as usize].sym_len;
            if off_b + len <= ll {
                b = nb.a;
            } else if off_b >= ll {
                b = nb.right();
                off_b -= ll;
            } else {
                break;
            }
        }
        if a == b && off_a == off_b {
            return Some(Ordering::Equal);
        }
        let na = self.ropes[a as usize];
        let nb = self.ropes[b as usize];
        if off_a == 0 && off_b == 0 && na.top_sym != nb.top_sym {
            return Some(nb.top_sym.cmp(&na.top_sym));
        }
        let has_cat = na.tag() == ROPE_TAG_CAT || nb.tag() == ROPE_TAG_CAT;
        if has_cat && self.eq_memo_has(a, off_a, b, off_b, len) {
            return Some(Ordering::Equal);
        }
        *steps += 1;
        if *steps > 65_536 || depth > 512 {
            return None;
        }
        if na.tag() == ROPE_TAG_CAT && nb.tag() == ROPE_TAG_CAT {
            let al = na.a;
            let bl = nb.a;
            let mid_a = self.ropes[al as usize].sym_len - off_a;
            let mid_b = self.ropes[bl as usize].sym_len - off_b;
            let ord = if mid_a == mid_b {
                let o1 = self.cmp_slices_rec(al, off_a, bl, off_b, mid_a, depth + 1, steps)?;
                if o1 != Ordering::Equal {
                    o1
                } else {
                    self.cmp_slices_rec(
                        na.right(),
                        0,
                        nb.right(),
                        0,
                        len - mid_a,
                        depth + 1,
                        steps,
                    )?
                }
            } else if mid_a < mid_b {
                let o1 = self.cmp_slices_rec(al, off_a, bl, off_b, mid_a, depth + 1, steps)?;
                if o1 != Ordering::Equal {
                    o1
                } else {
                    self.cmp_slices_rec(
                        na.right(),
                        0,
                        b,
                        off_b + mid_a,
                        len - mid_a,
                        depth + 1,
                        steps,
                    )?
                }
            } else {
                let o1 = self.cmp_slices_rec(al, off_a, bl, off_b, mid_b, depth + 1, steps)?;
                if o1 != Ordering::Equal {
                    o1
                } else {
                    self.cmp_slices_rec(
                        a,
                        off_a + mid_b,
                        nb.right(),
                        0,
                        len - mid_b,
                        depth + 1,
                        steps,
                    )?
                }
            };
            if ord == Ordering::Equal {
                self.eq_memo_put(a, off_a, b, off_b, len);
            }
            return Some(ord);
        }
        if na.tag() == ROPE_TAG_CAT {
            let al = na.a;
            let mid = self.ropes[al as usize].sym_len - off_a;
            let o1 = self.cmp_slices_rec(al, off_a, b, off_b, mid, depth + 1, steps)?;
            if o1 != Ordering::Equal {
                return Some(o1);
            }
            let o2 = self.cmp_slices_rec(
                na.right(),
                0,
                b,
                off_b + mid,
                len - mid,
                depth + 1,
                steps,
            )?;
            if o2 == Ordering::Equal {
                self.eq_memo_put(a, off_a, b, off_b, len);
            }
            return Some(o2);
        }
        if nb.tag() == ROPE_TAG_CAT {
            let bl = nb.a;
            let mid = self.ropes[bl as usize].sym_len - off_b;
            let o1 = self.cmp_slices_rec(a, off_a, bl, off_b, mid, depth + 1, steps)?;
            if o1 != Ordering::Equal {
                return Some(o1);
            }
            let o2 = self.cmp_slices_rec(
                a,
                off_a + mid,
                nb.right(),
                0,
                len - mid,
                depth + 1,
                steps,
            )?;
            if o2 == Ordering::Equal {
                self.eq_memo_put(a, off_a, b, off_b, len);
            }
            return Some(o2);
        }
        self.cmp_leaf_slices(na, off_a, nb, off_b, len)
    }

    pub fn cmp_exact_ropes(&self, rid_a: u32, rid_b: u32) -> Option<Ordering> {
        if rid_a == rid_b {
            return Some(Ordering::Equal);
        }
        struct Cursor {
            stk: [u32; MAX_ROPE_DEPTH],
            len: usize,
            cur_seg: u32,
            cur_n_seg: u32,
            cur_n_rem: u64,
            cur_sym: u32,
            cur_cnt: u64,
        }
        impl Cursor {
            #[inline(always)]
            fn new(rid: u32) -> Self {
                let mut c = Self {
                    stk: [0u32; MAX_ROPE_DEPTH],
                    len: 0,
                    cur_seg: u32::MAX,
                    cur_n_seg: 0,
                    cur_n_rem: 0,
                    cur_sym: 0,
                    cur_cnt: 0,
                };
                if rid != RID_EMPTY {
                    c.stk[0] = rid;
                    c.len = 1;
                }
                c
            }

            #[inline(always)]
            fn at_node_boundary(&self) -> bool {
                self.cur_cnt == 0 && self.cur_seg == u32::MAX && self.cur_n_rem == 0
            }

            fn refill(&mut self, eng: &RankGramCutEngine) -> Result<bool, ()> {
                while self.cur_cnt == 0 {
                    if self.cur_seg != u32::MAX {
                        if self.cur_seg == 0 {
                            self.cur_sym = 0;
                            self.cur_cnt = 1;
                            self.cur_seg = u32::MAX;
                            return Ok(true);
                        }
                        let sn = eng.seg_nodes[self.cur_seg as usize];
                        self.cur_sym = sn.sym;
                        self.cur_cnt = sn.cnt;
                        self.cur_seg = sn.nxt;
                        return Ok(true);
                    }
                    if self.cur_n_rem > 0 {
                        self.cur_n_rem -= 1;
                        self.cur_seg = self.cur_n_seg;
                        continue;
                    }
                    if self.len == 0 {
                        return Ok(false);
                    }
                    self.len -= 1;
                    let rid = self.stk[self.len];
                    let rn = eng.ropes[rid as usize];
                    match rn.tag() {
                        ROPE_TAG_Z => {
                            self.cur_sym = 0;
                            self.cur_cnt = rn.cnt();
                            return Ok(true);
                        }
                        ROPE_TAG_N1 => {
                            self.cur_sym = rn.top_sym;
                            self.cur_cnt = rn.cnt();
                            self.cur_seg = rn.a;
                            return Ok(true);
                        }
                        ROPE_TAG_N => {
                            self.cur_n_seg = rn.a;
                            self.cur_n_rem = rn.cnt() - 1;
                            self.cur_seg = rn.a;
                        }
                        ROPE_TAG_CAT => {
                            if self.len + 2 > MAX_ROPE_DEPTH {
                                return Err(());
                            }
                            self.stk[self.len] = rn.right();
                            self.stk[self.len + 1] = rn.a;
                            self.len += 2;
                        }
                        _ => {}
                    }
                }
                Ok(true)
            }
        }

        let mut ca = Cursor::new(rid_a);
        let mut cb = Cursor::new(rid_b);

        for _ in 0..4096 {
            if ca.at_node_boundary() && cb.at_node_boundary() {
                if ca.len == 0 && cb.len == 0 {
                    return Some(Ordering::Equal);
                }
                if ca.len == 0 {
                    return Some(Ordering::Less);
                }
                if cb.len == 0 {
                    return Some(Ordering::Greater);
                }
                let ra = ca.stk[ca.len - 1];
                let rb = cb.stk[cb.len - 1];
                if ra == rb {
                    ca.len -= 1;
                    cb.len -= 1;
                    continue;
                }
                let na = self.ropes[ra as usize];
                let nb = self.ropes[rb as usize];
                if na.top_sym != nb.top_sym {
                    return Some(nb.top_sym.cmp(&na.top_sym));
                }
            }
            let ha = ca.refill(self).ok()?;
            let hb = cb.refill(self).ok()?;
            match (ha, hb) {
                (false, false) => return Some(Ordering::Equal),
                (false, true) => return Some(Ordering::Less),
                (true, false) => return Some(Ordering::Greater),
                (true, true) => {
                    if ca.cur_sym != cb.cur_sym {
                        return Some(cb.cur_sym.cmp(&ca.cur_sym));
                    }
                    let m = ca.cur_cnt.min(cb.cur_cnt);
                    ca.cur_cnt -= m;
                    cb.cur_cnt -= m;
                }
            }
        }
        None
    }

    fn eval_rope_at(
        &mut self,
        wid: i32,
        in_rid: u32,
        work_budget: u64,
    ) -> Result<(u32, u64), CutErr> {
        debug_assert!(!is_sent(in_rid));
        if wid == RW_ID {
            return Ok((in_rid, 0));
        }
        if wid == RW_UNKNOWN {
            return Err(CutErr::Overflow);
        }
        let aid0 = wid.unsigned_abs() as usize;
        let node0 = self.dag.nodes[aid0];
        let mx0 = node0.max_idx;
        let rn0 = self.ropes[in_rid as usize];
        if rn0.top_sym > mx0 {
            return Ok((in_rid, 0));
        }
        // Fast O(1) entry check: zero-delta affine shifts + bare Z-LUT shifts BEFORE memo!
        let mut entry_aff_top: Option<i64> = None;
        let mut entry_aff_z: Option<i64> = None;
        if self.gramcut_q_enabled {
            if rn0.top_sym == mx0 && mx0 >= 1 {
                let (dm, pm) = self.dag.affs[aid0].top_aff_dir(wid < 0);
                if pm != AFF_OVF_I64 && (rn0.top_cnt_lb() as i128) + (pm as i128) >= 1 {
                    if dm == 0 {
                        self.diag_aff_top_hits += 1;
                        return Ok((in_rid, 0));
                    }
                    entry_aff_top = Some(dm);
                }
            } else if rn0.top_sym == 0 {
                let (d0, p0) = self.dag.affs[aid0].z_aff_dir(wid < 0);
                if p0 != AFF_OVF_I64 && (rn0.top_cnt_lb() as i128) + (p0 as i128) >= 1 {
                    if d0 == 0 {
                        self.diag_aff_z_hits += 1;
                        return Ok((in_rid, 0));
                    }
                    if rn0.tag() == ROPE_TAG_Z {
                        let nc = (rn0.cnt() as i128) + (d0 as i128);
                        if nc >= 1 && nc <= (Z_LUT_MAX as i128) {
                            self.diag_aff_z_hits += 1;
                            return Ok((nc as u32, 0));
                        }
                    }
                    entry_aff_z = Some(d0);
                }
            }
        }
        if let Some(hit) = self.memo_get(wid, in_rid) {
            if hit != RID_EMPTY {
                self.diag_memo_hits += 1;
                return Ok((hit, 1));
            }
        }
        if let Some(dm) = entry_aff_top {
            self.diag_aff_top_hits += 1;
            let out = self.apply_top_aff_rope(in_rid, mx0, dm)?;
            self.memo_put(wid, in_rid, out);
            return Ok((out, 1));
        }
        if let Some(d0) = entry_aff_z {
            self.diag_aff_z_hits += 1;
            let out = self.apply_z_aff_rope(in_rid, d0)?;
            self.memo_put(wid, in_rid, out);
            return Ok((out, 1));
        }
        self.eval_stk.clear();
        if self.eval_stk.capacity() < 32 {
            return Err(CutErr::Overflow);
        }
        self.eval_stk.push(RopeEvalFrame::Eval {
            w: wid,
            rid: in_rid,
            allow_strip: true,
            skip_memo: true,
        });
        let mut res_rid: u32 = in_rid;
        let mut ops: u64 = 0;

        while let Some(fr) = self.eval_stk.pop() {
            let mut need_more = false;
            match fr {
                RopeEvalFrame::Eval {
                    w,
                    rid,
                    allow_strip,
                    skip_memo,
                } => {
                    if w == RW_ID {
                        res_rid = rid;
                        continue;
                    }
                    let p = pure_rid(rid);
                    if p == RID_EMPTY {
                        need_more = true;
                    } else {
                        let rn = self.ropes[p as usize];
                        let aid = w.unsigned_abs() as usize;
                        let node = self.dag.nodes[aid];
                        let mx = node.max_idx;
                        // 1. Exact O(1) invisible-subword skip!
                        if rn.top_sym > mx {
                            res_rid = rid;
                            continue;
                        }
                        // 2. Exact `48C` O(1) `top_aff` / `z_aff` shift check!
                        let mut aff_hit = false;
                        let mut aff_nz_top: Option<i64> = None;
                        let mut aff_nz_z: Option<i64> = None;
                        if self.gramcut_q_enabled {
                            if rn.top_sym == mx && mx >= 1 {
                                let (dm, pm) = self.dag.affs[aid].top_aff_dir(w < 0);
                                if pm != AFF_OVF_I64 && (rn.top_cnt_lb() as i128) + (pm as i128) >= 1 {
                                    if dm == 0 {
                                        self.diag_aff_top_hits += 1;
                                        res_rid = rid;
                                        aff_hit = true;
                                    } else {
                                        aff_nz_top = Some(dm);
                                    }
                                }
                            } else if rn.top_sym == 0 {
                                let (d0, p0) = self.dag.affs[aid].z_aff_dir(w < 0);
                                if p0 != AFF_OVF_I64 && (rn.top_cnt_lb() as i128) + (p0 as i128) >= 1 {
                                    if d0 == 0 {
                                        self.diag_aff_z_hits += 1;
                                        res_rid = rid;
                                        aff_hit = true;
                                    } else if rn.tag() == ROPE_TAG_Z {
                                        let nc = (rn.cnt() as i128) + (d0 as i128);
                                        if nc >= 1 && nc <= (Z_LUT_MAX as i128) {
                                            self.diag_aff_z_hits += 1;
                                            res_rid = if is_sent(rid) {
                                                with_sent(nc as u32)
                                            } else {
                                                nc as u32
                                            };
                                            aff_hit = true;
                                        } else {
                                            aff_nz_z = Some(d0);
                                        }
                                    } else {
                                        aff_nz_z = Some(d0);
                                    }
                                }
                            }
                        }
                        if aff_hit {
                            continue;
                        }
                        // 3. 4-way memo lookup BEFORE barrier splitting / non-zero spine shift!
                        if !skip_memo {
                            if let Some(hit) = self.memo_get(w, rid) {
                                self.diag_memo_hits += 1;
                                if hit == RID_EMPTY {
                                    need_more = true;
                                } else {
                                    res_rid = hit;
                                    continue;
                                }
                            }
                        }
                        if !need_more {
                            if let Some(dm) = aff_nz_top {
                                self.diag_aff_top_hits += 1;
                                let out_rid = self.apply_top_aff_rope(rid, mx, dm)?;
                                self.memo_put(w, rid, out_rid);
                                res_rid = out_rid;
                                continue;
                            } else if let Some(d0) = aff_nz_z {
                                self.diag_aff_z_hits += 1;
                                let out_rid = self.apply_z_aff_rope(rid, d0)?;
                                self.memo_put(w, rid, out_rid);
                                res_rid = out_rid;
                                continue;
                            } else if rn.max_top > mx {
                                // 4. Exact Barrier Decomposition
                                let (prefix, tail) = self.split_barrier(rid, mx)?;
                                if self.eval_stk.len() + 2 > self.eval_stk.capacity() {
                                    self.diag_stk_ovf += 1;
                                    self.eval_stk.clear();
                                    return Err(CutErr::Overflow);
                                }
                                self.eval_stk.push(RopeEvalFrame::Reattach {
                                    w,
                                    orig_rid: rid,
                                    prefix,
                                    tail,
                                });
                                self.eval_stk.push(RopeEvalFrame::Eval {
                                    w,
                                    rid: prefix,
                                    allow_strip: true,
                                    skip_memo: false,
                                });
                                continue;
                            } else {
                                // 5. Zero-Allocation `SENT_BIT` Demand-Prefix Split!
                                let mut did_strip = false;
                                if allow_strip
                                    && node.kind == RW_KIND_CAT
                                    && rn.tag() == ROPE_TAG_CAT
                                    && rn.depth() >= 3
                                {
                                    let had_sent = is_sent(rid);
                                    let stripped = with_sent(rn.a); // 1 CPU instruction, 0 allocations!
                                    let tail = rn.right();
                                    match self.memo_get(w, stripped) {
                                        Some(RID_EMPTY) => {}
                                        Some(hit_s) => {
                                            self.diag_memo_hits += 1;
                                            let full_out = if hit_s == stripped {
                                                rid
                                            } else {
                                                let merged =
                                                    self.join_balanced(pure_rid(hit_s), tail)?;
                                                if had_sent {
                                                    with_sent(merged)
                                                } else {
                                                    merged
                                                }
                                            };
                                            self.memo_put(w, rid, full_out);
                                            res_rid = full_out;
                                            did_strip = true;
                                        }
                                        None => {
                                            if self.eval_stk.len() + 2 > self.eval_stk.capacity() {
                                                self.diag_stk_ovf += 1;
                                                self.eval_stk.clear();
                                                return Err(CutErr::Overflow);
                                            }
                                            self.eval_stk.push(RopeEvalFrame::DemandTail {
                                                w,
                                                orig_rid: rid,
                                                stripped,
                                                tail,
                                                had_sent,
                                            });
                                            self.eval_stk.push(RopeEvalFrame::Eval {
                                                w,
                                                rid: stripped,
                                                allow_strip: true,
                                                skip_memo: true,
                                            });
                                            did_strip = true;
                                        }
                                    }
                                }
                                if did_strip {
                                    continue;
                                }
                                self.diag_memo_misses += 1;
                                ops += 1;
                                if ops > work_budget {
                                    self.diag_budget_hits += 1;
                                    self.eval_stk.clear();
                                    return Err(CutErr::Budget);
                                }
                                let inv = w < 0;
                                match node.kind {
                                    RW_KIND_ATOM => {
                                        let e = node.atom_e();
                                        let step_res = if inv {
                                            self.step_neg_rope(rid, e)
                                        } else {
                                            self.step_pos_rope(rid, e)
                                        };
                                        match step_res {
                                            Ok(out_rid) => {
                                                self.memo_put(w, rid, out_rid);
                                                res_rid = out_rid;
                                            }
                                            Err(CutErr::NeedMore) => {
                                                self.memo_put(w, rid, RID_EMPTY);
                                                need_more = true;
                                            }
                                            Err(e) => {
                                                self.eval_stk.clear();
                                                return Err(e);
                                            }
                                        }
                                    }
                                    RW_KIND_POW1 => {
                                        let k_signed =
                                            i64::try_from(node.exp()).map_err(|_| CutErr::Overflow)?;
                                        let k = if inv { -k_signed } else { k_signed };
                                        match self.step_pow1_rope(rid, k) {
                                            Ok(out_rid) => {
                                                self.memo_put(w, rid, out_rid);
                                                res_rid = out_rid;
                                            }
                                            Err(CutErr::NeedMore) => {
                                                self.memo_put(w, rid, RID_EMPTY);
                                                need_more = true;
                                            }
                                            Err(e) => {
                                                self.eval_stk.clear();
                                                return Err(e);
                                            }
                                        }
                                    }
                                    RW_KIND_CAT => {
                                        let (u, v) = if inv {
                                            (-node.v(), -node.u())
                                        } else {
                                            (node.u(), node.v())
                                        };
                                        if self.eval_stk.len() + 3 > self.eval_stk.capacity() {
                                            self.diag_stk_ovf += 1;
                                            self.eval_stk.clear();
                                            return Err(CutErr::Overflow);
                                        }
                                        self.eval_stk.push(RopeEvalFrame::Store { w, in_rid: rid });
                                        self.eval_stk.push(RopeEvalFrame::Second { v });
                                        self.eval_stk.push(RopeEvalFrame::Eval {
                                            w: u,
                                            rid,
                                            allow_strip: true,
                                            skip_memo: false,
                                        });
                                    }
                                    _ => {
                                        res_rid = rid;
                                    }
                                }
                            }
                        }
                    }
                }
                RopeEvalFrame::Second { v } => {
                    if self.eval_stk.len() + 1 > self.eval_stk.capacity() {
                        self.diag_stk_ovf += 1;
                        self.eval_stk.clear();
                        return Err(CutErr::Overflow);
                    }
                    self.eval_stk.push(RopeEvalFrame::Eval {
                        w: v,
                        rid: res_rid,
                        allow_strip: true,
                        skip_memo: false,
                    });
                }
                RopeEvalFrame::Store { w, in_rid } => {
                    self.memo_put(w, in_rid, res_rid);
                }
                RopeEvalFrame::Reattach {
                    w,
                    orig_rid,
                    prefix,
                    tail,
                } => {
                    let full_out = if res_rid == prefix {
                        orig_rid
                    } else {
                        self.join_balanced(res_rid, tail)?
                    };
                    self.memo_put(w, orig_rid, full_out);
                    res_rid = full_out;
                }
                RopeEvalFrame::DemandTail {
                    w,
                    orig_rid,
                    stripped,
                    tail,
                    had_sent,
                } => {
                    debug_assert!(is_sent(res_rid));
                    let full_out = if res_rid == stripped {
                        orig_rid
                    } else {
                        let merged = self.join_balanced(pure_rid(res_rid), tail)?;
                        if had_sent {
                            with_sent(merged)
                        } else {
                            merged
                        }
                    };
                    self.memo_put(w, orig_rid, full_out);
                    res_rid = full_out;
                }
            }
            if need_more {
                let mut recovered = false;
                while let Some(ufr) = self.eval_stk.pop() {
                    match ufr {
                        RopeEvalFrame::Store { w: sw, in_rid: sr } => {
                            self.memo_put(sw, sr, RID_EMPTY);
                        }
                        RopeEvalFrame::DemandTail {
                            w: dw,
                            orig_rid,
                            stripped,
                            ..
                        } => {
                            self.memo_put(dw, stripped, RID_EMPTY);
                            self.eval_stk.push(RopeEvalFrame::Eval {
                                w: dw,
                                rid: orig_rid,
                                allow_strip: false,
                                skip_memo: true,
                            });
                            recovered = true;
                            break;
                        }
                        _ => {}
                    }
                }
                if !recovered {
                    return Err(CutErr::Overflow);
                }
            }
        }
        Ok((res_rid, ops))
    }

    // -------------------------------------------------------------------------
    // Fast `L1B k=1` Blind Cut `(c, h)` fallback (`OrderCuts/README.md §2`):
    // -------------------------------------------------------------------------
    #[inline(always)]
    fn step_k1_pos(c: u32, h: u32, i: u32) -> (u32, u32) {
        if c >= 2 {
            (c - 1, h)
        } else if c == 1 {
            (0, h.min(i))
        } else {
            (0, h.max(i))
        }
    }

    #[inline(always)]
    fn step_k1_neg(c: u32, h: u32, i: u32) -> (u32, u32) {
        if c >= 1 {
            (c.saturating_add(1), h)
        } else if h < i {
            (1, h)
        } else {
            (0, h)
        }
    }

    #[inline(always)]
    fn step_k1_pow1(c: u32, h: u32, k: i64) -> (u32, u32) {
        if k == 0 {
            return (c, h);
        }
        if k < 0 {
            if c >= 1 {
                let m = k.unsigned_abs().min(u32::MAX as u64) as u32;
                (c.saturating_add(m), h)
            } else {
                (0, h)
            }
        } else {
            let m = (k as u64).min(u32::MAX as u64) as u32;
            if c > m {
                (c - m, h)
            } else if c >= 1 {
                (0, 1)
            } else {
                (0, h.max(1))
            }
        }
    }

    fn eval_k1(&mut self, wid: i32, work_budget: u64) -> Result<(u32, u32, u64), CutErr> {
        if wid == RW_ID {
            return Ok((1, u32::MAX, 0));
        }
        if wid == RW_UNKNOWN || self.k1_memo.is_empty() {
            return Err(CutErr::Overflow);
        }
        self.k1_stk.clear();
        self.k1_stk.push(K1EvalFrame::Eval {
            w: wid,
            c: 1,
            h: u32::MAX,
        });
        let mut rc = 1u32;
        let mut rh = u32::MAX;
        let mut ops = 0u64;
        let ep = self.memo_epoch;
        while let Some(fr) = self.k1_stk.pop() {
            match fr {
                K1EvalFrame::Eval { w, c, h } => {
                    if w == RW_ID {
                        rc = c;
                        rh = h;
                        continue;
                    }
                    let node = self.dag.nodes[w.unsigned_abs() as usize];
                    let mx = node.max_idx;
                    if c == 0 && h > mx {
                        rc = 0;
                        rh = h;
                        continue;
                    }
                    let bi = (mix64(
                        ((w as u32) as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)
                            ^ ((c as u64) << 32)
                            ^ (h as u64),
                    ) as usize)
                        & self.k1_memo_mask;
                    let sl = self.k1_memo[bi];
                    if sl.epoch == ep && sl.w == w && sl.in_c == c && sl.in_h == h {
                        rc = sl.out_c;
                        rh = sl.out_h;
                        continue;
                    }
                    ops += 1;
                    if ops > work_budget {
                        self.k1_stk.clear();
                        return Err(CutErr::Budget);
                    }
                    let inv = w < 0;
                    match node.kind {
                        RW_KIND_ATOM => {
                            let e = node.atom_e();
                            let (oc, oh) = if inv {
                                Self::step_k1_neg(c, h, e)
                            } else {
                                Self::step_k1_pos(c, h, e)
                            };
                            self.k1_memo[bi] = K1MemoSlot {
                                epoch: ep,
                                w,
                                in_c: c,
                                in_h: h,
                                out_c: oc,
                                out_h: oh,
                            };
                            rc = oc;
                            rh = oh;
                        }
                        RW_KIND_POW1 => {
                            let k_signed = i64::try_from(node.exp()).map_err(|_| CutErr::Overflow)?;
                            let k = if inv { -k_signed } else { k_signed };
                            let (oc, oh) = Self::step_k1_pow1(c, h, k);
                            self.k1_memo[bi] = K1MemoSlot {
                                epoch: ep,
                                w,
                                in_c: c,
                                in_h: h,
                                out_c: oc,
                                out_h: oh,
                            };
                            rc = oc;
                            rh = oh;
                        }
                        RW_KIND_CAT => {
                            let (u, v) = if inv {
                                (-node.v(), -node.u())
                            } else {
                                (node.u(), node.v())
                            };
                            if self.k1_stk.len() + 3 > self.k1_stk.capacity() {
                                self.k1_stk.clear();
                                return Err(CutErr::Overflow);
                            }
                            self.k1_stk.push(K1EvalFrame::Store { w, in_c: c, in_h: h });
                            self.k1_stk.push(K1EvalFrame::Second { v });
                            self.k1_stk.push(K1EvalFrame::Eval { w: u, c, h });
                        }
                        _ => {
                            rc = c;
                            rh = h;
                        }
                    }
                }
                K1EvalFrame::Second { v } => {
                    self.k1_stk.push(K1EvalFrame::Eval { w: v, c: rc, h: rh });
                }
                K1EvalFrame::Store { w, in_c, in_h } => {
                    let bi = (mix64(
                        ((w as u32) as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)
                            ^ ((in_c as u64) << 32)
                            ^ (in_h as u64),
                    ) as usize)
                        & self.k1_memo_mask;
                    self.k1_memo[bi] = K1MemoSlot {
                        epoch: ep,
                        w,
                        in_c,
                        in_h,
                        out_c: rc,
                        out_h: rh,
                    };
                }
            }
        }
        Ok((rc, rh, ops))
    }

    #[inline(always)]
    fn rope_cmp_one(&self, rid: u32) -> Ordering {
        if rid == RID_ONE {
            return Ordering::Equal;
        }
        let rn = self.ropes[rid as usize];
        if rn.top_sym != 0 {
            Ordering::Less
        } else {
            Ordering::Greater
        }
    }

    /// Proved-sound 3-way trichotomy decider for `z([0])` vs `[0]`.
    pub fn decide_word_ord(
        &mut self,
        z: i32,
        verify_both_sides: bool,
    ) -> (Option<Ordering>, u64, u8) {
        if z == RW_UNKNOWN || !self.is_allocated() {
            return (None, 0, 0);
        }
        if z == RW_ID {
            return (Some(Ordering::Equal), 0, 0);
        }
        let nd = self.dag.nodes[z.unsigned_abs() as usize];
        if nd.kind == RW_KIND_ATOM || nd.kind == RW_KIND_POW1 {
            let ord = if z < 0 {
                Ordering::Greater
            } else {
                Ordering::Less
            };
            return (Some(ord), 0, 1);
        }
        if let Some(hit) = self.word_ord_get(z) {
            return (Some(hit), 1, 0);
        }
        if self.saturated {
            return (None, 0, 0);
        }

        if self.rangetable_dag_enabled {
            return self.decide_word_ord_rt(z, verify_both_sides);
        }

        let mut total_ops = 0u64;
        match self.eval_rope_at(z, RID_ONE, DEFAULT_EVAL_BUDGET) {
            Ok((rid, ops)) => {
                total_ops += ops;
                let ord = self.rope_cmp_one(rid);
                if verify_both_sides {
                    if let Ok((rid_b, ops_b)) = self.eval_rope_at(-z, RID_ONE, DEFAULT_EVAL_BUDGET) {
                        total_ops += ops_b;
                        let ord_b = self.rope_cmp_one(rid_b);
                        assert_eq!(ord, ord_b.reverse(), "GramRope inverse symmetry violation!");
                    }
                }
                self.word_ord_put(z, ord);
                self.diag_rope_hits += 1;
                let dep = (self.ropes[rid as usize].depth() as usize).min(255) as u8;
                return (Some(ord), total_ops, dep.max(1));
            }
            Err(CutErr::Budget) => {
                total_ops += DEFAULT_EVAL_BUDGET;
                self.budget_fails += 1;
                if self.budget_fails >= MAX_BUDGET_FAILS_BEFORE_SATURATE {
                    self.saturated = true;
                }
            }
            Err(CutErr::Overflow | CutErr::NeedMore | CutErr::PoolFull) => {}
        }

        let k1_f = self.eval_k1(z, 512).ok();
        let k1_b = self.eval_k1(-z, 512).ok();
        if let Some((cf, hf, opf)) = k1_f {
            total_ops += opf;
            if cf >= 2 || (cf == 1 && hf < u32::MAX) {
                self.word_ord_put(z, Ordering::Greater);
                return (Some(Ordering::Greater), total_ops, 1);
            }
        }
        if let Some((cb, hb, opb)) = k1_b {
            total_ops += opb;
            if cb >= 2 || (cb == 1 && hb < u32::MAX) {
                self.word_ord_put(z, Ordering::Less);
                return (Some(Ordering::Less), total_ops, 1);
            }
        }
        if let (Some((cf, _, _)), Some((cb, _, _))) = (k1_f, k1_b) {
            if cf >= 1 && cb >= 1 {
                self.word_ord_put(z, Ordering::Equal);
                return (Some(Ordering::Equal), total_ops, 1);
            }
        }
        (None, total_ops, 0)
    }

    /// Flagship `v0.8.3` `RangeTable_DAG` single-word decider with `O(1)` pool soft-clear retry.
    fn decide_word_ord_rt(
        &mut self,
        z: i32,
        verify_both_sides: bool,
    ) -> (Option<Ordering>, u64, u8) {
        let mut total_ops = 0u64;
        for _attempt in 0..2 {
            match self.rt_dag.eval_at(&self.dag, z, DAG_RID_ZERO, DEFAULT_EVAL_BUDGET) {
                Ok((rid, ops)) => {
                    total_ops += ops;
                    let ord = self.rt_dag.stack_cmp_one(rid);
                    if verify_both_sides {
                        if let Ok((rid_b, ops_b)) =
                            self.rt_dag.eval_at(&self.dag, -z, DAG_RID_ZERO, DEFAULT_EVAL_BUDGET)
                        {
                            total_ops += ops_b;
                            let ord_b = self.rt_dag.stack_cmp_one(rid_b);
                            assert_eq!(
                                ord,
                                ord_b.reverse(),
                                "RangeTable_DAG inverse symmetry violation!"
                            );
                        }
                    }
                    self.word_ord_put(z, ord);
                    self.diag_rope_hits += 1;
                    let h = self.rt_dag.rope_height(rid);
                    return (Some(ord), total_ops, h.max(1));
                }
                Err(CutErr::PoolFull) => {
                    if self.soft_clears < MAX_SOFT_CLEARS {
                        self.rt_dag.soft_clear_pools();
                        self.soft_clears += 1;
                        continue;
                    }
                    self.saturated = true;
                    break;
                }
                Err(CutErr::Budget) => {
                    total_ops += DEFAULT_EVAL_BUDGET;
                    self.budget_fails += 1;
                    if self.budget_fails >= MAX_BUDGET_FAILS_BEFORE_SATURATE {
                        self.saturated = true;
                    }
                    break;
                }
                Err(CutErr::Overflow | CutErr::NeedMore) => break,
            }
        }
        let k1_f = self.eval_k1(z, 512).ok();
        let k1_b = self.eval_k1(-z, 512).ok();
        if let Some((cf, hf, opf)) = k1_f {
            total_ops += opf;
            if cf >= 2 || (cf == 1 && hf < u32::MAX) {
                self.word_ord_put(z, Ordering::Greater);
                return (Some(Ordering::Greater), total_ops, 1);
            }
        }
        if let Some((cb, hb, opb)) = k1_b {
            total_ops += opb;
            if cb >= 2 || (cb == 1 && hb < u32::MAX) {
                self.word_ord_put(z, Ordering::Less);
                return (Some(Ordering::Less), total_ops, 1);
            }
        }
        if let (Some((cf, _, _)), Some((cb, _, _))) = (k1_f, k1_b) {
            if cf >= 1 && cb >= 1 {
                self.word_ord_put(z, Ordering::Equal);
                return (Some(Ordering::Equal), total_ops, 1);
            }
        }
        (None, total_ops, 0)
    }

    /// Flagship `v0.8.9` (`50C` + `51F` + `58F` + `62F`) `RangeTable_DAG` Pair Decider with:
    /// 1. Direct `zero_eval_memo` `O(1)` fast-path FIRST (ZERO `dag.nodes` loads on 90%+ hit streams!),
    /// 2. Lock-free read-only `O(1)` dual `lift_peel` + right-suffix bijection cancellation (`peel_pair_rw`)
    ///    on misses (plus post-peel `zero_eval_memo` re-probe!),
    /// 3. `O(1)` pool soft-clear and sound `p_ja_hint` suppression whenever `peeled == true`!
    fn decide_pair_ord_rt(
        &mut self,
        a_traj_in: i32,
        w_ab_in: i32,
        b_traj_in: i32,
        verify_both_sides: bool,
    ) -> (Option<Ordering>, u64, u8, Option<(u32, bool)>) {
        let mut a_traj = a_traj_in;
        let mut w_ab = w_ab_in;
        let mut b_traj = b_traj_in;

        // 1. v0.8.7 / v0.8.9 Direct `zero_eval_memo` O(1) fast-path FIRST when `w_ab == RW_ID`:
        //    retires cached `eval(a_traj, [0])` vs `eval(b_traj, [0])` with ZERO `dag.nodes` loads!
        let mut pre_za: Option<u32> = None;
        let mut pre_zb: Option<u32> = None;
        if w_ab == RW_ID && !verify_both_sides {
            pre_za = if a_traj == RW_ID {
                Some(DAG_RID_ZERO)
            } else {
                self.rt_dag.zero_memo_get(a_traj)
            };
            pre_zb = if b_traj == RW_ID {
                Some(DAG_RID_ZERO)
            } else {
                self.rt_dag.zero_memo_get(b_traj)
            };
            if let (Some(za), Some(zb)) = (pre_za, pre_zb) {
                let zm_ops = u64::from(a_traj != RW_ID) + u64::from(b_traj != RW_ID);
                self.rt_dag.diag_zero_memo_hits += zm_ops;
                self.total_ops += zm_ops;
                if self.max_total_ops > 0 && self.total_ops >= self.max_total_ops {
                    self.saturated = true;
                }
                if za == zb {
                    self.diag_rope_hits += 1;
                    return (Some(Ordering::Equal), zm_ops, 1, None);
                }
                if let Ok(ord) = self.rt_dag.cmp_stacks(za, zb) {
                    self.diag_rope_hits += 1;
                    return (Some(ord), zm_ops, 1, None);
                }
            }
        }

        // 2. v0.8.9 (`62F`) Lock-free read-only `O(1)` dual `lift_peel` & right-suffix cancellation
        //    on memo misses (or `w_ab != RW_ID`): zero overhead on 90%+ memo hits, 100% O(1) resolution
        //    on `Omega(100k)` / `SharedNestCant` / `SqC2_Cant` / `utDirectUA3KI3`!
        let (pord, peeled) = self.dag.peel_pair_rw(&mut a_traj, &mut w_ab, &mut b_traj);
        if peeled {
            self.diag_lift_peels += 1;
            if let Some(ord) = pord {
                self.diag_rope_hits += 1;
                return (Some(ord), 0, 1, None);
            }
            if w_ab == RW_ID && !verify_both_sides {
                pre_za = if a_traj == RW_ID {
                    Some(DAG_RID_ZERO)
                } else {
                    self.rt_dag.zero_memo_get(a_traj)
                };
                pre_zb = if b_traj == RW_ID {
                    Some(DAG_RID_ZERO)
                } else {
                    self.rt_dag.zero_memo_get(b_traj)
                };
                if let (Some(za), Some(zb)) = (pre_za, pre_zb) {
                    let zm_ops = u64::from(a_traj != RW_ID) + u64::from(b_traj != RW_ID);
                    self.rt_dag.diag_zero_memo_hits += zm_ops;
                    self.total_ops += zm_ops;
                    if self.max_total_ops > 0 && self.total_ops >= self.max_total_ops {
                        self.saturated = true;
                    }
                    if za == zb {
                        self.diag_rope_hits += 1;
                        return (Some(Ordering::Equal), zm_ops, 1, None);
                    }
                    if let Ok(ord) = self.rt_dag.cmp_stacks(za, zb) {
                        self.diag_rope_hits += 1;
                        return (Some(ord), zm_ops, 1, None);
                    }
                }
            } else {
                pre_za = None;
                pre_zb = None;
            }
        } else if let Some(ord) = pord {
            self.diag_rope_hits += 1;
            return (Some(ord), 0, 1, None);
        }

        let mut total_ops = 0u64;
        let mut p_ja_hint: Option<(u32, bool)> = None;

        for attempt in 0..2 {
            let mut pool_full = false;
            let ja_res = if attempt == 0 && pre_za.is_some() {
                if a_traj != RW_ID {
                    total_ops += 1;
                    self.rt_dag.diag_zero_memo_hits += 1;
                }
                pre_za
            } else {
                match self
                    .rt_dag
                    .eval_at(&self.dag, a_traj, DAG_RID_ZERO, DEFAULT_EVAL_BUDGET)
                {
                    Ok((rid_a, op1)) => {
                        total_ops += op1;
                        if w_ab == RW_ID {
                            Some(rid_a)
                        } else {
                            match self
                                .rt_dag
                                .eval_at(&self.dag, w_ab, rid_a, DEFAULT_EVAL_BUDGET)
                            {
                                Ok((rid_ja, op2)) => {
                                    total_ops += op2;
                                    Some(rid_ja)
                                }
                                Err(CutErr::PoolFull) => {
                                    pool_full = true;
                                    None
                                }
                                Err(CutErr::Budget) => {
                                    total_ops += DEFAULT_EVAL_BUDGET;
                                    self.budget_fails += 1;
                                    if self.budget_fails >= MAX_BUDGET_FAILS_BEFORE_SATURATE {
                                        self.saturated = true;
                                    }
                                    None
                                }
                                Err(_) => None,
                            }
                        }
                    }
                    Err(CutErr::PoolFull) => {
                        pool_full = true;
                        None
                    }
                    Err(CutErr::Budget) => {
                        total_ops += DEFAULT_EVAL_BUDGET;
                        self.budget_fails += 1;
                        if self.budget_fails >= MAX_BUDGET_FAILS_BEFORE_SATURATE {
                            self.saturated = true;
                        }
                        None
                    }
                    Err(_) => None,
                }
            };

            if pool_full {
                if self.soft_clears < MAX_SOFT_CLEARS {
                    self.rt_dag.soft_clear_pools();
                    self.soft_clears += 1;
                    p_ja_hint = None;
                    continue;
                }
                self.saturated = true;
                break;
            }

            if !peeled && w_ab != RW_ID {
                if let Some(rid_ja) = ja_res {
                    if rid_ja != DAG_RID_EMPTY {
                        p_ja_hint = Some((rid_ja, true));
                    }
                }
            }

            let b_res = if self.saturated {
                None
            } else if attempt == 0 && pre_zb.is_some() {
                if b_traj != RW_ID {
                    total_ops += 1;
                    self.rt_dag.diag_zero_memo_hits += 1;
                }
                pre_zb
            } else {
                match self
                    .rt_dag
                    .eval_at(&self.dag, b_traj, DAG_RID_ZERO, DEFAULT_EVAL_BUDGET)
                {
                    Ok((rid_b, op3)) => {
                        total_ops += op3;
                        Some(rid_b)
                    }
                    Err(CutErr::PoolFull) => {
                        pool_full = true;
                        None
                    }
                    Err(CutErr::Budget) => {
                        total_ops += DEFAULT_EVAL_BUDGET;
                        self.budget_fails += 1;
                        if self.budget_fails >= MAX_BUDGET_FAILS_BEFORE_SATURATE {
                            self.saturated = true;
                        }
                        None
                    }
                    Err(_) => None,
                }
            };

            if pool_full {
                if self.soft_clears < MAX_SOFT_CLEARS {
                    self.rt_dag.soft_clear_pools();
                    self.soft_clears += 1;
                    p_ja_hint = None;
                    continue;
                }
                self.saturated = true;
                break;
            }

            if let (Some(rid_ja), Some(rid_b)) = (ja_res, b_res) {
                self.total_ops += total_ops;
                if self.max_total_ops > 0 && self.total_ops >= self.max_total_ops {
                    self.saturated = true;
                }
                if !verify_both_sides && rid_ja == rid_b {
                    self.diag_rope_hits += 1;
                    return (Some(Ordering::Equal), total_ops, 1, p_ja_hint);
                }
                if let Ok(ord) = self.rt_dag.cmp_stacks(rid_ja, rid_b) {
                    if verify_both_sides {
                        let rev = self.rt_dag.cmp_stacks(rid_b, rid_ja).ok();
                        assert_eq!(
                            rev,
                            Some(ord.reverse()),
                            "RangeTable_DAG cmp_stacks antisymmetry violation!"
                        );
                    }
                    let peak_h = self
                        .rt_dag
                        .rope_height(rid_ja)
                        .max(self.rt_dag.rope_height(rid_b));
                    self.diag_rope_hits += 1;
                    return (Some(ord), total_ops, peak_h.max(1), p_ja_hint);
                }
            } else {
                self.total_ops += total_ops;
                if self.max_total_ops > 0 && self.total_ops >= self.max_total_ops {
                    self.saturated = true;
                }
            }
            break;
        }

        // Fast L1B k=1 blind cut fallback (512-op budget)
        self.diag_trunc_ambig += 1;
        if self.saturated {
            return (None, total_ops, 0, p_ja_hint);
        }
        let t1 = self.dag.cat(a_traj, w_ab);
        if !peeled {
            if let Some((rid_ja, _)) = p_ja_hint {
                self.seed_from_zero(t1, rid_ja, true);
            }
        }
        let z = self.dag.cat(t1, -b_traj);
        let k1_f = self.eval_k1(z, 512).ok();
        let k1_b = self.eval_k1(-z, 512).ok();
        if let Some((cf, hf, opf)) = k1_f {
            total_ops += opf;
            if cf >= 2 || (cf == 1 && hf < u32::MAX) {
                return (Some(Ordering::Greater), total_ops, 1, p_ja_hint);
            }
        }
        if let Some((cb, hb, opb)) = k1_b {
            total_ops += opb;
            if cb >= 2 || (cb == 1 && hb < u32::MAX) {
                return (Some(Ordering::Less), total_ops, 1, p_ja_hint);
            }
        }
        if let (Some((cf, _, _)), Some((cb, _, _))) = (k1_f, k1_b) {
            if cf >= 1 && cb >= 1 {
                return (Some(Ordering::Equal), total_ops, 1, p_ja_hint);
            }
        }
        (None, total_ops, 0, p_ja_hint)
    }

    /// Flagship `v0.8.2` / `v0.8.3` Proved-Sound Pair Decider!
    pub fn decide_pair_ord(
        &mut self,
        a_traj: i32,
        w_ab: i32,
        b_traj: i32,
        verify_both_sides: bool,
    ) -> (Option<Ordering>, u64, u8, Option<(u32, bool)>) {
        if a_traj == RW_UNKNOWN || w_ab == RW_UNKNOWN || b_traj == RW_UNKNOWN || !self.is_allocated()
        {
            self.diag_unknown_rw += 1;
            return (None, 0, 0, None);
        }
        if w_ab == RW_ID && a_traj == b_traj {
            return (Some(Ordering::Equal), 0, 1, None);
        }
        if self.saturated {
            return (None, 0, 0, None);
        }
        if self.rangetable_dag_enabled {
            return self.decide_pair_ord_rt(a_traj, w_ab, b_traj, verify_both_sides);
        }

        let mut total_ops = 0u64;
        let mut p_ja_hint: Option<(u32, bool)> = None;
        let ja_res = match self.eval_rope_at(a_traj, RID_ONE, DEFAULT_EVAL_BUDGET) {
            Ok((rid_a, op1)) => {
                total_ops += op1;
                if w_ab == RW_ID {
                    Some(rid_a)
                } else {
                    match self.eval_rope_at(w_ab, rid_a, DEFAULT_EVAL_BUDGET) {
                        Ok((rid_ja, op2)) => {
                            total_ops += op2;
                            Some(rid_ja)
                        }
                        Err(CutErr::Budget) => {
                            total_ops += DEFAULT_EVAL_BUDGET;
                            self.budget_fails += 1;
                            if self.budget_fails >= MAX_BUDGET_FAILS_BEFORE_SATURATE {
                                self.saturated = true;
                            }
                            None
                        }
                        Err(_) => None,
                    }
                }
            }
            Err(CutErr::Budget) => {
                total_ops += DEFAULT_EVAL_BUDGET;
                self.budget_fails += 1;
                if self.budget_fails >= MAX_BUDGET_FAILS_BEFORE_SATURATE {
                    self.saturated = true;
                }
                None
            }
            Err(_) => None,
        };
        if let Some(rid_ja) = ja_res {
            p_ja_hint = Some((rid_ja, true));
        }

        let b_res = if self.saturated {
            None
        } else {
            match self.eval_rope_at(b_traj, RID_ONE, DEFAULT_EVAL_BUDGET) {
                Ok((rid_b, op3)) => {
                    total_ops += op3;
                    Some(rid_b)
                }
                Err(CutErr::Budget) => {
                    total_ops += DEFAULT_EVAL_BUDGET;
                    self.budget_fails += 1;
                    if self.budget_fails >= MAX_BUDGET_FAILS_BEFORE_SATURATE {
                        self.saturated = true;
                    }
                    None
                }
                Err(_) => None,
            }
        };

        if let (Some(rid_ja), Some(rid_b)) = (ja_res, b_res) {
            self.total_ops += total_ops;
            if self.max_total_ops > 0 && self.total_ops >= self.max_total_ops {
                self.saturated = true;
            }
            let peak_d = self.ropes[rid_ja as usize]
                .depth()
                .max(self.ropes[rid_b as usize].depth())
                .min(255) as u8;
            if let Some(ord) = self.cmp_ropes_aligned(rid_ja, rid_b) {
                if verify_both_sides {
                    let rev = self.cmp_ropes_aligned(rid_b, rid_ja);
                    assert_eq!(rev, Some(ord.reverse()), "GramRope cmp antisymmetry violation!");
                }
                self.diag_rope_hits += 1;
                return (Some(ord), total_ops, peak_d.max(1), p_ja_hint);
            }
        } else {
            self.total_ops += total_ops;
            if self.max_total_ops > 0 && self.total_ops >= self.max_total_ops {
                self.saturated = true;
            }
        }

        // Fast L1B k=1 blind cut fallback (512-op budget)
        self.diag_trunc_ambig += 1;
        if self.saturated {
            return (None, total_ops, 0, p_ja_hint);
        }
        let t1 = self.dag.cat(a_traj, w_ab);
        if let Some((rid_ja, _)) = p_ja_hint {
            self.seed_from_zero(t1, rid_ja, true);
        }
        let z = self.dag.cat(t1, -b_traj);
        let k1_f = self.eval_k1(z, 512).ok();
        let k1_b = self.eval_k1(-z, 512).ok();
        if let Some((cf, hf, opf)) = k1_f {
            total_ops += opf;
            if cf >= 2 || (cf == 1 && hf < u32::MAX) {
                return (Some(Ordering::Greater), total_ops, 1, p_ja_hint);
            }
        }
        if let Some((cb, hb, opb)) = k1_b {
            total_ops += opb;
            if cb >= 2 || (cb == 1 && hb < u32::MAX) {
                return (Some(Ordering::Less), total_ops, 1, p_ja_hint);
            }
        }
        if let (Some((cf, _, _)), Some((cb, _, _))) = (k1_f, k1_b) {
            if cf >= 1 && cb >= 1 {
                return (Some(Ordering::Equal), total_ops, 1, p_ja_hint);
            }
        }
        (None, total_ops, 0, p_ja_hint)
    }

    /// Expands a `GramRope` node ID into a concrete `Vec<u32>` `ValidStack` (for verification unit tests!).
    pub fn expand_rope_concrete(&self, rid: u32) -> Vec<u32> {
        fn emit_seg(eng: &RankGramCutEngine, sid: u32, out: &mut Vec<u32>) {
            let mut cur = sid;
            while cur != 0 {
                let sn = eng.seg_nodes[cur as usize];
                for _ in 0..sn.cnt {
                    out.push(sn.sym);
                }
                cur = sn.nxt;
            }
            out.push(0);
        }
        fn emit_rope(eng: &RankGramCutEngine, rid: u32, out: &mut Vec<u32>) {
            if rid == RID_EMPTY {
                return;
            }
            let rn = eng.ropes[rid as usize];
            match rn.tag() {
                ROPE_TAG_Z => {
                    for _ in 0..rn.cnt() {
                        out.push(0);
                    }
                }
                ROPE_TAG_N1 => {
                    for _ in 0..rn.cnt() {
                        out.push(rn.top_sym);
                    }
                    emit_seg(eng, rn.a, out);
                }
                ROPE_TAG_N => {
                    for _ in 0..rn.cnt() {
                        emit_seg(eng, rn.a, out);
                    }
                }
                ROPE_TAG_CAT => {
                    emit_rope(eng, rn.a, out);
                    emit_rope(eng, rn.right(), out);
                }
                _ => {}
            }
        }
        let mut out = Vec::new();
        emit_rope(self, rid, &mut out);
        out
    }

    /// Single-step helper exposed for verification tests (`test_v081_rank_gramcut_*` & `test_v082_*`).
    pub fn debug_eval_rope(&mut self, wid: i32) -> Option<u32> {
        self.eval_rope_at(wid, RID_ONE, 100_000).ok().map(|(rid, _)| rid)
    }

    /// Evaluates `wid` starting from an arbitrary concrete `ValidStack` (encoded into a `GramRope`
    /// or `RangeTable_DAG` `DagRope`) so unit tests can directly verify `48C`/`50C` exactness!
    pub fn debug_eval_rope_from_stack(&mut self, wid: i32, stack: &[u32]) -> Option<Vec<u32>> {
        if self.rangetable_dag_enabled {
            let rid = self.rt_dag.encode_concrete_stack(stack).ok()?;
            let (out_rid, _) = self.rt_dag.eval_at(&self.dag, wid, rid, 100_000).ok()?;
            return Some(self.rt_dag.expand_concrete(out_rid));
        }
        // Encode concrete ValidStack into canonical `GramRope` leaves (`Z` and `N1`)
        let mut rid = RID_EMPTY;
        let mut i = 0usize;
        while i < stack.len() {
            if stack[i] == 0 {
                let mut c = 0u64;
                while i < stack.len() && stack[i] == 0 {
                    c += 1;
                    i += 1;
                }
                let leaf = self.mk_z(c).ok()?;
                rid = self.join_balanced(rid, leaf).ok()?;
            } else {
                // Parse one strictly-decreasing positive segment ending in a single `0`
                let mut runs: Vec<(u32, u64)> = Vec::new();
                while i < stack.len() && stack[i] != 0 {
                    let s = stack[i];
                    let mut c = 0u64;
                    while i < stack.len() && stack[i] == s {
                        c += 1;
                        i += 1;
                    }
                    runs.push((s, c));
                }
                if i < stack.len() && stack[i] == 0 {
                    i += 1;
                }
                let mut tail_seg = 0u32;
                for &(s, c) in runs[1..].iter().rev() {
                    tail_seg = self.intern_seg(s, c, tail_seg).ok()?;
                }
                let (s0, c0) = runs[0];
                let leaf = self.mk_n1(s0, c0, tail_seg).ok()?;
                rid = self.join_balanced(rid, leaf).ok()?;
            }
        }
        let (out_rid, _) = self.eval_rope_at(wid, rid, 100_000).ok()?;
        Some(self.expand_rope_concrete(out_rid))
    }
}

// =============================================================================
// 3. Exact Concrete `ValidStack` Reference Model (Direct Lean 4 Mirror for Tests)
// =============================================================================

/// Exact concrete `ValidStack` comparator mirroring `LocalRankSoundnessAndGramCut.lean::cmpStack`.
pub fn cmp_concrete_stack(a: &[u32], b: &[u32]) -> Ordering {
    let n = a.len().min(b.len());
    for i in 0..n {
        if a[i] != b[i] {
            return b[i].cmp(&a[i]);
        }
    }
    a.len().cmp(&b.len())
}

/// Exact concrete `actPos` mirroring `LocalRankSoundnessAndGramCut.lean::actPos`.
pub fn concrete_act_pos(e: u32, s: &[u32]) -> Vec<u32> {
    if s.is_empty() {
        return Vec::new();
    }
    if s[0] == 0 {
        if s.len() == 1 {
            return vec![e, 0];
        }
        let c = s[1];
        if c < e {
            return s[1..].to_vec();
        }
        if c == e {
            let mut out = Vec::with_capacity(s.len());
            out.push(e);
            out.push(0);
            out.extend_from_slice(&s[2..]);
            return out;
        }
        let mut out = Vec::with_capacity(s.len() + 1);
        out.push(e);
        out.extend_from_slice(s);
        return out;
    }
    let h = s[0];
    if e < h {
        return s.to_vec();
    }
    let mut out = Vec::with_capacity(s.len() + 1);
    out.push(e);
    out.extend_from_slice(s);
    out
}

/// Exact concrete `actNeg` mirroring `LocalRankSoundnessAndGramCut.lean::actNeg`.
pub fn concrete_act_neg(e: u32, s: &[u32]) -> Vec<u32> {
    if s.is_empty() {
        return Vec::new();
    }
    if s[0] == 0 {
        let mut out = Vec::with_capacity(s.len() + 1);
        out.push(0);
        out.extend_from_slice(s);
        return out;
    }
    let h = s[0];
    if e < h {
        return s.to_vec();
    }
    if h < e {
        let mut out = Vec::with_capacity(s.len() + 1);
        out.push(0);
        out.extend_from_slice(s);
        return out;
    }
    if s.len() == 1 {
        return Vec::new();
    }
    if s[1] == 0 {
        if s.len() == 2 {
            return vec![0];
        }
        let c = s[2];
        if e < c {
            let mut out = Vec::with_capacity(s.len() - 1);
            out.push(0);
            out.extend_from_slice(&s[2..]);
            return out;
        }
        let mut out = Vec::with_capacity(s.len());
        out.push(0);
        out.push(e);
        out.extend_from_slice(&s[2..]);
        return out;
    }
    s[1..].to_vec()
}

/// Evaluates a concrete signed letter slice (`+e` => `X_e`, `-e` => `X_e^{-1}`) on stack `s`.
pub fn concrete_eval_word(word: &[i32], init: &[u32]) -> Vec<u32> {
    let mut cur = init.to_vec();
    for &lit in word {
        if lit > 0 {
            cur = concrete_act_pos(lit as u32, &cur);
        } else if lit < 0 {
            cur = concrete_act_neg((-lit) as u32, &cur);
        }
    }
    cur
}
