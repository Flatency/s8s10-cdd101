//! Sprint 70 — Track 70F1 (`in4in_gpu_slab_rs v0.9.4`):
//! **HIGHWAY #6 (`BandSLP` Multi-Band Lift-Grammar & Exact Free-Group Cancellation Solver)**
//!
//! 100% Safe (`#![forbid(unsafe_code)]`), ZERO external dependencies, ZERO randomness, ZERO hashing,
//! `+0B` GPU/ASIC POD bloat!
//!
//! Direct safe-Rust port & extension of Track `69B6`'s `BandSLPSolver`, extending Highway #5 (`PieceSLP`)
//! with FOUR exact zero-randomness engines:
//! 1. **`ExactFGBandStore`**: `TurboDetLC`-backed exact free-group canonicalizer over `{±X, ±lift(u)}`
//!    maintaining THREE exact associative monoids on EVERY node:
//!    - `z_node[u] = (a, p)` (exact origin germ `2^a * x` on `(0, 2^p]`),
//!    - `top_node[u] = (d, r0)` (exact infinity germ `(slot + d, frac)` on `slot >= r0`),
//!    - `cost_node[u]` (exact nested primitive evaluation cost, `X^m`/`x_0^m` runs cost `1`),
//!    plus `sym_to_lift_wid` deep-lift delegation and `O(1)` free-group identity elimination (`cf == 0`)!
//! 2. **Multi-Band `BandNode` (`BandSupported R 0`, `s_lo >= 0`, `R >= 1`) + `lift^s` Normalization**:
//!    Deterministic structural interning (`nid`, ZERO hashing!) for `Base`, `Lift(s, sub)`, and `Comp`
//!    nodes with `O(1)` signed inversion and exact `z_lo`-tight (unit-band) + `top_aff` (`lift^d`)
//!    high-band commutation laws!
//! 3. **Open-Residual `BandForm` Algebra (`G = R_L ; C ; R_R` identically on ALL of `(0, ∞)`)**:
//!    All 5 composition & free-group boundary-split rules cancelling arbitrary open `lift`-towers across
//!    intermediate `R > 1` gates — collapsing `OpenBox2Lam_v3_I(k=2..7)` to constant `canon_fgl == 8`
//!    (`W_h6 <= 6`), `OpenBox2Lam_v1(k=2..10)` to `k + 1` DAG nodes (`W_h6 <= 20`), and `STR = 7`
//!    champions `dpn_f9_v5` / `dpn_f9_v9` (`W_M2 = 221..256 -> W_h6 <= 12`)!
//! 4. **Dual Canonical DAG-Memoized Orbit Automata (`traverse_band_nt` & `traverse_slot_band_nt`)**:
//!    - Unit-band `z`-orbit automaton (`traverse_band_nt`) crushing `OpenBox2Lam_v1`, `OpenBox2Lam_v3_B`,
//!      `dpn_f9_v5`, `dpn_f9_v9`, `dpn_f4_v7`, and all 5 `v0.9.3` Highway #5 breakers (`0` regression!),
//!    - Multi-band (`s_lo >= 1, R > 1`) slot-orbit automaton (`traverse_slot_band_nt`) solving symbolic
//!      `OpenBoxLiftTowerDAG(k = 1..=50)` (`2^{50}` lifted non-unit `R > 1` bands in `< 1 ms`, `W_h6 <= 4`!).

use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

use crate::bigint::FlatLen;
use crate::det_lc::{
    apply_fused_piece, comp_fused_pieces, lift_fused_piece, normalize_fused_piece,
    piece_fused_cap_x0_pow, piece_fused_x0_pow, zero_ray_to_cell, DetLCBitPoint,
    FusedDetLCRangeTable, FusedPiece, FusedTopSignResult, GateIntervalTree, S8Graph, S8Loc, S8Tag,
    TurboDetLC, WireOp, DETLC_KIND_BLK, DETLC_KIND_RUN, DETLC_KIND_SYM, DETLC_OWNER_BIT,
};
use crate::highway4::{
    i128_to_i64_safe, i128_to_u64_safe, z_comp, z_pow, ConjPowDesc, SymbolicCombSolver,
};
use crate::highway5::{PieceSLPSolver, SlpKind};
use crate::term::{TermArena, TermId};

// =============================================================================
// 1. Exact Associative `top_aff` Monoid & `ExactFGBandStore`
// =============================================================================

/// Exact associative monoid composition for infinity germs `(d, r0)`:
/// `∀ slot >= r0, w(slot, frac) = (slot + d, frac)`.
#[inline(always)]
pub fn top_comp(t1: (i128, i128), t2: (i128, i128)) -> (i128, i128) {
    let (d1, r1) = t1;
    let (d2, r2) = t2;
    (d1.saturating_add(d2), r1.max(r2.saturating_sub(d1)))
}

/// Exact `O(1)` monoid power of `(d, r0)` for `n >= 0`.
#[inline(always)]
pub fn top_pow(t: (i128, i128), n: FlatLen) -> (i128, i128) {
    if n.is_zero() {
        return (0, 0);
    }
    let (d, r) = t;
    if n.is_one() {
        return (d, r);
    }
    let ni: i128 = if n.fits_u128() {
        let u = n.as_u128();
        if u > (i128::MAX as u128 / 4) {
            i128::MAX / 4
        } else {
            u as i128
        }
    } else {
        i128::MAX / 4
    };
    if d >= 0 {
        (ni.saturating_mul(d), r)
    } else {
        (
            ni.saturating_mul(d),
            r.saturating_sub((ni - 1).saturating_mul(d)),
        )
    }
}

/// Zero-randomness `TurboDetLC` free-group canonicalizer over `{±X, ±lift(u)}` augmented with:
/// - `z_node[u] = (a, p)`: exact `O(1)` associative origin-germ monoid summary,
/// - `top_node[u] = (d, r0)`: exact `O(1)` associative infinity-germ monoid summary,
/// - `cost_node[u]`: exact `O(1)` nested primitive evaluation cost (`±X^m` runs cost `1`),
/// - `sym_to_lift` & `sym_to_lift_wid`: exact inverse & original-DAG delegation handles.
pub struct ExactFGBandStore {
    pub td: TurboDetLC,
    z_node: Vec<(i128, i128)>,
    top_node: Vec<(i128, i128)>,
    cost_node: Vec<u32>,
    sym_top: BTreeMap<u32, (i128, i128)>,
    sym_cost: BTreeMap<u32, u32>,
    lift_atoms: BTreeMap<u32, u32>,         // inner_fwd -> positive even sym (>= 4)
    sym_to_lift: BTreeMap<u32, (u32, u32)>, // even sym -> (inner_fwd, inner_inv)
    sym_to_lift_wid: BTreeMap<u32, i32>,    // even sym -> inner_wid
    next_lift_idx: u32,
    memo: BTreeMap<i32, (u32, u32)>, // wid -> (fwd_rope, inv_rope)
}

impl Default for ExactFGBandStore {
    fn default() -> Self {
        Self::new()
    }
}

impl ExactFGBandStore {
    pub const SYM_X_POS: u32 = 1;
    pub const SYM_X_NEG: u32 = 2;

    pub fn new() -> Self {
        let mut sym_top = BTreeMap::new();
        sym_top.insert(Self::SYM_X_POS, (-1i128, 2i128));
        sym_top.insert(Self::SYM_X_NEG, (1i128, 1i128));
        let mut sym_cost = BTreeMap::new();
        sym_cost.insert(Self::SYM_X_POS, 1u32);
        sym_cost.insert(Self::SYM_X_NEG, 1u32);
        let mut memo = BTreeMap::new();
        memo.insert(0, (0, 0));
        Self {
            td: TurboDetLC::new(),
            z_node: vec![(0, 0)],
            top_node: vec![(0, 0)],
            cost_node: vec![0],
            sym_top,
            sym_cost,
            lift_atoms: BTreeMap::new(),
            sym_to_lift: BTreeMap::new(),
            sym_to_lift_wid: BTreeMap::new(),
            next_lift_idx: 2,
            memo,
        }
    }

    #[inline(always)]
    fn sym_z(sym: u32) -> (i128, i128) {
        match sym {
            Self::SYM_X_POS => (-1, 1),
            Self::SYM_X_NEG => (1, 0),
            _ => (0, 0),
        }
    }

    /// Amortized `O(1)` topological sync of `z_node`, `top_node`, `cost_node`.
    #[inline]
    pub fn sync_nodes(&mut self) {
        let target = self.td.node_count();
        while self.z_node.len() < target {
            let nid = self.z_node.len() as u32;
            let (zv, tv, cv) = match self.td.node_kind(nid) {
                DETLC_KIND_SYM => {
                    let sym = self.td.node_a(nid);
                    (
                        Self::sym_z(sym),
                        self.sym_top.get(&sym).copied().unwrap_or((0, 0)),
                        self.sym_cost.get(&sym).copied().unwrap_or(1),
                    )
                }
                DETLC_KIND_RUN => {
                    let child = self.td.node_a(nid);
                    let cnt = self.td.node_b(nid);
                    let zv = z_pow(self.z_node[child as usize], cnt);
                    let tv = top_pow(self.top_node[child as usize], cnt);
                    let cv = if self.td.node_kind(child) == DETLC_KIND_SYM
                        && self.td.node_a(child) <= Self::SYM_X_NEG
                    {
                        1
                    } else {
                        let cnt_c = if cnt.fits_u64() {
                            cnt.as_u64().min(1000) as u32
                        } else {
                            1000u32
                        };
                        self.cost_node[child as usize]
                            .saturating_mul(cnt_c)
                            .min(1000)
                    };
                    (zv, tv, cv)
                }
                DETLC_KIND_BLK => {
                    let mut z_acc = (0i128, 0i128);
                    let mut t_acc = (0i128, 0i128);
                    let mut c_acc = 0u32;
                    for &c in self.td.node_children(nid) {
                        z_acc = z_comp(z_acc, self.z_node[c as usize]);
                        t_acc = top_comp(t_acc, self.top_node[c as usize]);
                        c_acc = c_acc.saturating_add(self.cost_node[c as usize]).min(1000);
                    }
                    (z_acc, t_acc, c_acc)
                }
                _ => ((0, 0), (0, 0), 0),
            };
            self.z_node.push(zv);
            self.top_node.push(tv);
            self.cost_node.push(cv);
        }
    }

    #[inline]
    pub fn z_of_node(&mut self, nid: u32) -> (i128, i128) {
        self.sync_nodes();
        self.z_node[nid as usize]
    }

    #[inline]
    pub fn top_of_node(&mut self, nid: u32) -> (i128, i128) {
        self.sync_nodes();
        self.top_node[nid as usize]
    }

    #[inline]
    pub fn cost_of_node(&mut self, nid: u32) -> u32 {
        self.sync_nodes();
        self.cost_node[nid as usize]
    }

    #[inline]
    pub fn fg_len_u64(&self, nid: u32) -> u64 {
        let l = self.td.length(nid);
        if l.fits_u64() {
            l.as_u64()
        } else {
            u64::MAX
        }
    }

    #[inline(always)]
    pub fn fg_inv(a: (u32, u32)) -> (u32, u32) {
        (a.1, a.0)
    }

    fn lift_sym_pair(&mut self, inner: (u32, u32), inner_wid: i32) -> u32 {
        let (inner_fwd, inner_inv) = inner;
        if let Some(&s) = self.lift_atoms.get(&inner_fwd) {
            if inner_wid != 0 && !self.sym_to_lift_wid.contains_key(&s) {
                self.sym_to_lift_wid.insert(s, inner_wid);
            }
            return s;
        }
        self.sync_nodes();
        let s = self.next_lift_idx * 2;
        self.next_lift_idx += 1;
        self.lift_atoms.insert(inner_fwd, s);
        self.sym_to_lift.insert(s, (inner_fwd, inner_inv));
        if inner_wid != 0 {
            self.sym_to_lift_wid.insert(s, inner_wid);
        }
        let (du, ru) = self.top_node[inner_fwd as usize];
        self.sym_top.insert(s, (du, ru.saturating_add(1)));
        self.sym_top
            .insert(s + 1, (-du, 1i128.max(ru.saturating_add(1).saturating_add(du))));
        let ic = 1000u32.min(1u32.saturating_add(self.cost_node[inner_fwd as usize]));
        self.sym_cost.insert(s, ic);
        self.sym_cost.insert(s + 1, ic);
        s
    }

    #[inline]
    pub fn fg_lift(&mut self, inner: (u32, u32), inner_wid: i32) -> (u32, u32) {
        if inner.0 == 0 {
            return (0, 0);
        }
        let s = self.lift_sym_pair(inner, inner_wid);
        (self.td.mk_run_u64(s, 1), self.td.mk_run_u64(s + 1, 1))
    }

    /// Exact free-group reduced concatenation via zero-alloc `TurboDetLC::lcp_with_hops`.
    pub fn fg_concat(&mut self, a: (u32, u32), b: (u32, u32)) -> (u32, u32) {
        let (af, ai) = a;
        let (bf, bi) = b;
        if af == 0 {
            return b;
        }
        if bf == 0 {
            return a;
        }
        let (c, _) = self.td.lcp_with_hops(ai, bf);
        if c.is_zero() {
            let f = self.td.concat(af, bf);
            let i = self.td.concat(bi, ai);
            return (f, i);
        }
        let la = self.td.length(af);
        let lb = self.td.length(bf);
        let af2 = if c < la {
            self.td.prefix(af, la.sub_ref(&c))
        } else {
            0
        };
        let ai2 = if c < la { self.td.suffix(ai, c) } else { 0 };
        let bf2 = if c < lb { self.td.suffix(bf, c) } else { 0 };
        let bi2 = if c < lb {
            self.td.prefix(bi, lb.sub_ref(&c))
        } else {
            0
        };
        let f = self.td.concat(af2, bf2);
        let i = self.td.concat(bi2, ai2);
        (f, i)
    }

    pub fn fg_concat_list(&mut self, words: &[WireOp], wids: &[i32]) -> (u32, u32) {
        let mut acc = (0u32, 0u32);
        for &w in wids {
            let cw = self.canon(words, w);
            acc = self.fg_concat(acc, cw);
        }
        acc
    }

    /// 100% iterative stack-safe free-group canonicalization of `words[wid0]`.
    pub fn canon(&mut self, words: &[WireOp], wid0: i32) -> (u32, u32) {
        if let Some(&hit) = self.memo.get(&wid0) {
            return hit;
        }
        let mut stk: Vec<(i32, bool)> = vec![(wid0, false)];
        while let Some((wid, post)) = stk.pop() {
            if self.memo.contains_key(&wid) {
                continue;
            }
            if wid < 0 {
                if !post {
                    stk.push((wid, true));
                    if !self.memo.contains_key(&(-wid)) {
                        stk.push((-wid, false));
                    }
                } else {
                    let pos = self.memo[&(-wid)];
                    self.memo.insert(wid, Self::fg_inv(pos));
                }
                continue;
            }
            match words[wid as usize] {
                WireOp::Id => {
                    self.memo.insert(wid, (0, 0));
                }
                WireOp::X => {
                    let f = self.td.mk_run_u64(Self::SYM_X_POS, 1);
                    let i = self.td.mk_run_u64(Self::SYM_X_NEG, 1);
                    self.memo.insert(wid, (f, i));
                }
                WireOp::Raise0(m) => {
                    let r = if m == 0 {
                        (0, 0)
                    } else {
                        (
                            self.td.mk_run_u64(Self::SYM_X_NEG, m),
                            self.td.mk_run_u64(Self::SYM_X_POS, m),
                        )
                    };
                    self.memo.insert(wid, r);
                }
                WireOp::Lift(u) => {
                    if !post {
                        stk.push((wid, true));
                        if !self.memo.contains_key(&u) {
                            stk.push((u, false));
                        }
                    } else {
                        let cu = self.memo[&u];
                        let r = self.fg_lift(cu, u);
                        self.memo.insert(wid, r);
                    }
                }
                WireOp::Bridge(u, b) => {
                    if !post {
                        stk.push((wid, true));
                        if !self.memo.contains_key(&u) {
                            stk.push((u, false));
                        }
                    } else {
                        let cu = self.memo[&u];
                        let x_tok = (
                            self.td.mk_run_u64(Self::SYM_X_POS, 1),
                            self.td.mk_run_u64(Self::SYM_X_NEG, 1),
                        );
                        let r = if b {
                            self.fg_concat(x_tok, cu)
                        } else {
                            let lu = self.fg_lift(cu, u);
                            self.fg_concat(lu, x_tok)
                        };
                        self.memo.insert(wid, r);
                    }
                }
                WireOp::Cat(u, v) => {
                    if !post {
                        stk.push((wid, true));
                        if !self.memo.contains_key(&v) {
                            stk.push((v, false));
                        }
                        if !self.memo.contains_key(&u) {
                            stk.push((u, false));
                        }
                    } else {
                        let cu = self.memo[&u];
                        let cv = self.memo[&v];
                        let r = self.fg_concat(cu, cv);
                        self.memo.insert(wid, r);
                    }
                }
            }
        }
        self.memo[&wid0]
    }
}

// =============================================================================
// 2. Multi-Band `BandNode` (`BandSupported R 0`) & Open-Residual `BandForm`
// =============================================================================

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum BandKey {
    Base(u32),
    Lift(u64, usize),
    Comp(Vec<(u64, usize)>),
}

#[derive(Clone, Debug)]
pub enum BandKind {
    Base { gate: i32 },
    Lift { lift_s: u64, sub: usize },
    Comp { children: Vec<(u64, usize)> },
}

/// 100% sound descriptor of a multi-band `R`-supported Thompson-`F` element `C`:
/// - `∀ slot < s_lo, C(slot, frac) = (slot, frac)` (identity on `(0, s_lo]`),
/// - `∀ slot >= r_hi, C(slot, frac) = (slot, frac)` (`BandSupported R 0`, identity on `(R, ∞)`),
/// - When `s_lo == 0 && r_hi == 1` (unit band): `C(0, f) = (0, f)` for `z < z_lo` and `z >= z_hi`.
/// Deterministic structural interning `nid` (ZERO hashing, ZERO randomness!).
#[derive(Clone, Debug)]
pub struct BandNode {
    pub kind: BandKind,
    pub nid: usize,
    pub s_lo: u64,
    pub r_hi: u64,
    pub z_lo: u64,
    pub z_hi: u64,
    pub depth: u32,
}

impl BandNode {
    #[inline(always)]
    pub const fn is_unit(&self) -> bool {
        self.s_lo == 0 && self.r_hi == 1
    }
}

/// Exact open-residual normal form `G = R_L ; C ; R_R` identically on ALL of `(0, ∞)`.
#[derive(Copy, Clone, Debug)]
pub struct BandForm {
    pub r_l: (u32, u32),
    pub c: Option<usize>,
    pub r_r: (u32, u32),
}

#[derive(Copy, Clone, Debug)]
struct BandTravEntry {
    t_c: u64,
    min_zi_rel: i128,
    min_zm_rel: i128,
    pc_rel: FusedPiece,
}

#[derive(Copy, Clone, Debug)]
struct SlotTravEntry {
    t_c: u64,
    min_si_rel: i128,
    min_sm_rel: i128,
    pc_rel: FusedPiece,
}

// =============================================================================
// 3. HIGHWAY #6: `BandSLPSolver`
// =============================================================================

/// **HIGHWAY #6: Multi-Band `BandSLP` Lift-Grammar & Open-Residual Solver (`BandSLPSolver`)**.
pub struct BandSLPSolver {
    pub h5: PieceSLPSolver,
    pub fg: ExactFGBandStore,
    band_pool: Vec<BandNode>,
    band_intern: BTreeMap<BandKey, usize>,
    band_inv_memo: BTreeMap<usize, usize>,
    bf_memo: BTreeMap<i32, Option<BandForm>>,
    bf_high_memo: BTreeMap<i32, Option<BandForm>>,
    bf_analyzing: BTreeSet<u32>,
    high_base_memo: BTreeMap<i32, Option<(u64, u64)>>,
    fg_cache: BTreeMap<u32, GateIntervalTree>,
    band_trav_cache: BTreeMap<(usize, u64, i64, i64), Vec<BandTravEntry>>,
    slot_trav_cache: BTreeMap<(usize, u64, i64, i64), Vec<SlotTravEntry>>,
    pow_memo6: BTreeMap<i32, Option<ConjPowDesc>>,
    raw_len_memo6: Vec<u64>,
    // Highway #6 telemetry
    pub h6_fg_id_hits: u64,
    pub h6_fg_eval_hits: u64,
    pub h6_band_forms: u64,
    pub h6_band_lift_nodes: u64,
    pub h6_band_route_hits: u64,
    pub h6_band_bypass_hits: u64,
    pub h6_band_trav_hits: u64,
    pub h6_slot_trav_hits: u64,
    pub h6_band_steps_skipped: u64,
}

impl Default for BandSLPSolver {
    fn default() -> Self {
        Self::new()
    }
}

impl BandSLPSolver {
    pub fn new() -> Self {
        Self {
            h5: PieceSLPSolver::new(),
            fg: ExactFGBandStore::new(),
            band_pool: Vec::new(),
            band_intern: BTreeMap::new(),
            band_inv_memo: BTreeMap::new(),
            bf_memo: BTreeMap::new(),
            bf_high_memo: BTreeMap::new(),
            bf_analyzing: BTreeSet::new(),
            high_base_memo: BTreeMap::new(),
            fg_cache: BTreeMap::new(),
            band_trav_cache: BTreeMap::new(),
            slot_trav_cache: BTreeMap::new(),
            pow_memo6: BTreeMap::new(),
            raw_len_memo6: Vec::new(),
            h6_fg_id_hits: 0,
            h6_fg_eval_hits: 0,
            h6_band_forms: 0,
            h6_band_lift_nodes: 0,
            h6_band_route_hits: 0,
            h6_band_bypass_hits: 0,
            h6_band_trav_hits: 0,
            h6_slot_trav_hits: 0,
            h6_band_steps_skipped: 0,
        }
    }

    pub fn max_table_width(&self) -> (usize, i32) {
        self.h5.max_table_width()
    }

    pub fn max_fg_width(&self) -> usize {
        self.fg_cache.values().map(|t| t.len()).max().unwrap_or(0)
    }

    pub fn total_steps_skipped(&self) -> u64 {
        self.h6_band_steps_skipped
            .saturating_add(self.h5.total_steps_skipped())
    }

    #[inline]
    fn raw_word_len(&mut self, words: &[WireOp], g: i32) -> u64 {
        let n = words.len();
        if self.raw_len_memo6.len() < n {
            let start = self.raw_len_memo6.len();
            self.raw_len_memo6.resize(n, 0);
            for i in start..n {
                self.raw_len_memo6[i] = match words[i] {
                    WireOp::Id => 0,
                    WireOp::X => 1,
                    WireOp::Raise0(m) => m,
                    WireOp::Lift(_) => 1,
                    WireOp::Bridge(_, _) => 2,
                    WireOp::Cat(u, v) => {
                        let lu = self.raw_len_memo6[u.unsigned_abs() as usize];
                        let lv = self.raw_len_memo6[v.unsigned_abs() as usize];
                        lu.saturating_add(lv)
                    }
                };
            }
        }
        self.raw_len_memo6[g.unsigned_abs() as usize]
    }

    #[inline]
    fn lift_piece_by(td: &mut TurboDetLC, pu: FusedPiece, s: u64) -> FusedPiece {
        if s == 0 {
            return pu;
        }
        match pu {
            FusedPiece::Ray { min_slot, shift } => FusedPiece::Ray {
                min_slot: min_slot.saturating_add(s),
                shift,
            },
            FusedPiece::ZeroRay { min_z, slope_sh } => {
                match zero_ray_to_cell(td, min_z, slope_sh) {
                    FusedPiece::Cell { s1, p1, s2, p2 } => FusedPiece::Cell {
                        s1: s1.saturating_add(s),
                        p1,
                        s2: s2.saturating_add(s),
                        p2,
                    },
                    _ => unreachable!(),
                }
            }
            FusedPiece::Cell { s1, p1, s2, p2 } => FusedPiece::Cell {
                s1: s1.saturating_add(s),
                p1,
                s2: s2.saturating_add(s),
                p2,
            },
        }
    }

    // -------------------------------------------------------------------------
    // A. Multi-Band `BandNode` Interning & Exact Inversion
    // -------------------------------------------------------------------------

    fn mk_base_band(
        &mut self,
        words: &[WireOp],
        gate: i32,
        s_lo: u64,
        r_hi: u64,
        z_lo: u64,
        z_hi: u64,
    ) -> usize {
        let cf = self.fg.canon(words, gate).0;
        let key = BandKey::Base(cf);
        if let Some(&nid) = self.band_intern.get(&key) {
            return nid;
        }
        let nid = self.band_pool.len();
        self.band_pool.push(BandNode {
            kind: BandKind::Base { gate },
            nid,
            s_lo,
            r_hi,
            z_lo,
            z_hi,
            depth: 0,
        });
        self.band_intern.insert(key, nid);
        nid
    }

    fn mk_lift_band(&mut self, s: u64, node_id: usize) -> usize {
        if s == 0 {
            return node_id;
        }
        if let BandKind::Lift { lift_s, sub } = self.band_pool[node_id].kind {
            let s_tot = s.saturating_add(lift_s);
            let key = BandKey::Lift(s_tot, sub);
            if let Some(&nid) = self.band_intern.get(&key) {
                return nid;
            }
            let sub_n = &self.band_pool[sub];
            let nid = self.band_pool.len();
            let node = BandNode {
                kind: BandKind::Lift { lift_s: s_tot, sub },
                nid,
                s_lo: sub_n.s_lo.saturating_add(s_tot),
                r_hi: sub_n.r_hi.saturating_add(s_tot),
                z_lo: 0,
                z_hi: 0,
                depth: sub_n.depth + 1,
            };
            self.band_pool.push(node);
            self.band_intern.insert(key, nid);
            self.h6_band_lift_nodes += 1;
            return nid;
        }
        let key = BandKey::Lift(s, node_id);
        if let Some(&nid) = self.band_intern.get(&key) {
            return nid;
        }
        let sub_n = &self.band_pool[node_id];
        let nid = self.band_pool.len();
        let node = BandNode {
            kind: BandKind::Lift {
                lift_s: s,
                sub: node_id,
            },
            nid,
            s_lo: sub_n.s_lo.saturating_add(s),
            r_hi: sub_n.r_hi.saturating_add(s),
            z_lo: 0,
            z_hi: 0,
            depth: sub_n.depth + 1,
        };
        self.band_pool.push(node);
        self.band_intern.insert(key, nid);
        self.h6_band_lift_nodes += 1;
        nid
    }

    fn shift_slot_band(&mut self, d: i128, node_id: usize) -> Option<usize> {
        if d == 0 {
            return Some(node_id);
        }
        if let BandKind::Lift { lift_s, sub } = self.band_pool[node_id].kind {
            let s_new = (lift_s as i128) + d;
            if s_new < 0 {
                return None;
            }
            let s_u = i128_to_u64_safe(s_new)?;
            return Some(if s_u == 0 {
                sub
            } else {
                self.mk_lift_band(s_u, sub)
            });
        }
        if d > 0 {
            let d_u = i128_to_u64_safe(d)?;
            return Some(self.mk_lift_band(d_u, node_id));
        }
        None
    }

    fn mk_comp_band(&mut self, raw_children: &[(u64, usize)]) -> usize {
        let mut flat: Vec<(u64, usize)> = Vec::with_capacity(raw_children.len());
        for &(c, ch_id) in raw_children {
            if let BandKind::Comp { ref children } = self.band_pool[ch_id].kind {
                if children.len() == 1 {
                    let (c2, sub) = children[0];
                    flat.push((c.saturating_add(c2), sub));
                    continue;
                }
            }
            flat.push((c, ch_id));
        }
        if flat.len() == 1 && flat[0].0 == 0 {
            return flat[0].1;
        }
        let key = BandKey::Comp(flat.clone());
        if let Some(&nid) = self.band_intern.get(&key) {
            return nid;
        }
        let mut s_lo = u64::MAX;
        let mut r_hi = 0u64;
        let mut max_dep = 0u32;
        for &(_, ch_id) in &flat {
            let ch = &self.band_pool[ch_id];
            s_lo = s_lo.min(ch.s_lo);
            r_hi = r_hi.max(ch.r_hi);
            max_dep = max_dep.max(ch.depth);
        }
        let (z_lo, z_hi) = if s_lo == 0 && r_hi == 1 {
            let mut zl = u64::MAX;
            let mut zh = 0u64;
            for &(c, ch_id) in &flat {
                let ch = &self.band_pool[ch_id];
                zl = zl.min(c.saturating_add(ch.z_lo));
                zh = zh.max(c.saturating_add(ch.z_hi));
            }
            (zl, zh)
        } else {
            (0, 0)
        };
        let nid = self.band_pool.len();
        self.band_pool.push(BandNode {
            kind: BandKind::Comp { children: flat },
            nid,
            s_lo,
            r_hi,
            z_lo,
            z_hi,
            depth: 1 + max_dep,
        });
        self.band_intern.insert(key, nid);
        nid
    }

    fn invert_band_node(&mut self, words: &[WireOp], node_id: usize) -> usize {
        if let Some(&hit) = self.band_inv_memo.get(&node_id) {
            return hit;
        }
        let s_lo = self.band_pool[node_id].s_lo;
        let r_hi = self.band_pool[node_id].r_hi;
        let z_lo = self.band_pool[node_id].z_lo;
        let z_hi = self.band_pool[node_id].z_hi;
        let inv = match self.band_pool[node_id].kind.clone() {
            BandKind::Base { gate } => self.mk_base_band(words, -gate, s_lo, r_hi, z_lo, z_hi),
            BandKind::Lift { lift_s, sub } => {
                let inv_sub = self.invert_band_node(words, sub);
                self.mk_lift_band(lift_s, inv_sub)
            }
            BandKind::Comp { children } => {
                let mut inv_ch = Vec::with_capacity(children.len());
                for &(c, ch_id) in children.iter().rev() {
                    inv_ch.push((c, self.invert_band_node(words, ch_id)));
                }
                self.mk_comp_band(&inv_ch)
            }
        };
        self.band_inv_memo.insert(node_id, inv);
        self.band_inv_memo.insert(inv, node_id);
        inv
    }

    fn invert_band_form(&mut self, words: &[WireOp], bf: BandForm) -> BandForm {
        let c_inv = bf.c.map(|cid| self.invert_band_node(words, cid));
        BandForm {
            r_l: ExactFGBandStore::fg_inv(bf.r_r),
            c: c_inv,
            r_r: ExactFGBandStore::fg_inv(bf.r_l),
        }
    }

    // -------------------------------------------------------------------------
    // B. Exact Generalized `z_lo`-Tight & High-Band `lift^d` Commutation Laws
    // -------------------------------------------------------------------------

    /// Exact conjugation `M ; C = C' ; M` identically on ALL of `(0, ∞)`.
    fn can_push_right(&mut self, m: (u32, u32), c_id: usize) -> Option<usize> {
        if m.0 == 0 {
            return Some(c_id);
        }
        let is_unit = self.band_pool[c_id].is_unit();
        let s_lo = self.band_pool[c_id].s_lo;
        let z_lo = self.band_pool[c_id].z_lo;
        if is_unit {
            let (a_inv, p_inv) = self.fg.z_of_node(m.1);
            if a_inv <= 0 && (z_lo as i128).saturating_add(p_inv) >= 0 {
                let c_sh = i128_to_u64_safe(-a_inv)?;
                return Some(if c_sh == 0 {
                    c_id
                } else {
                    self.mk_comp_band(&[(c_sh, c_id)])
                });
            }
        } else if s_lo >= 1 {
            let (d_inv, r_inv) = self.fg.top_of_node(m.1);
            if r_inv <= (s_lo as i128) && (s_lo as i128).saturating_add(d_inv) >= 1 {
                return self.shift_slot_band(d_inv, c_id);
            }
        }
        None
    }

    /// Exact conjugation `C ; M = M ; C'` identically on ALL of `(0, ∞)`.
    fn can_push_left(&mut self, c_id: usize, m: (u32, u32)) -> Option<usize> {
        if m.0 == 0 {
            return Some(c_id);
        }
        let is_unit = self.band_pool[c_id].is_unit();
        let s_lo = self.band_pool[c_id].s_lo;
        let z_lo = self.band_pool[c_id].z_lo;
        if is_unit {
            let (a_fwd, p_fwd) = self.fg.z_of_node(m.0);
            if a_fwd <= 0 && (z_lo as i128).saturating_add(p_fwd) >= 0 {
                let c_sh = i128_to_u64_safe(-a_fwd)?;
                return Some(if c_sh == 0 {
                    c_id
                } else {
                    self.mk_comp_band(&[(c_sh, c_id)])
                });
            }
        } else if s_lo >= 1 {
            let (d_fwd, r_fwd) = self.fg.top_of_node(m.0);
            if r_fwd <= (s_lo as i128) && (s_lo as i128).saturating_add(d_fwd) >= 1 {
                return self.shift_slot_band(d_fwd, c_id);
            }
        }
        None
    }

    fn normalize_band_form(&mut self, bf: BandForm) -> BandForm {
        let Some(cid) = bf.c else {
            if bf.r_r.0 == 0 {
                return bf;
            }
            return BandForm {
                r_l: self.fg.fg_concat(bf.r_l, bf.r_r),
                c: None,
                r_r: (0, 0),
            };
        };
        if bf.r_l.0 != 0 {
            if let Some(c2) = self.can_push_right(bf.r_l, cid) {
                return BandForm {
                    r_l: (0, 0),
                    c: Some(c2),
                    r_r: self.fg.fg_concat(bf.r_l, bf.r_r),
                };
            }
        }
        if bf.r_r.0 != 0 {
            if let Some(c1) = self.can_push_left(cid, bf.r_r) {
                return BandForm {
                    r_l: self.fg.fg_concat(bf.r_l, bf.r_r),
                    c: Some(c1),
                    r_r: (0, 0),
                };
            }
        }
        bf
    }

    fn compose_band_forms(&mut self, b1: BandForm, b2: BandForm) -> Option<BandForm> {
        let Some(c1_id) = b1.c else {
            let r1 = self.fg.fg_concat(b1.r_l, b1.r_r);
            let rl = self.fg.fg_concat(r1, b2.r_l);
            return Some(self.normalize_band_form(BandForm {
                r_l: rl,
                c: b2.c,
                r_r: b2.r_r,
            }));
        };
        let Some(c2_id) = b2.c else {
            let r2 = self.fg.fg_concat(b2.r_l, b2.r_r);
            let rr = self.fg.fg_concat(b1.r_r, r2);
            return Some(self.normalize_band_form(BandForm {
                r_l: b1.r_l,
                c: b1.c,
                r_r: rr,
            }));
        };

        let m = self.fg.fg_concat(b1.r_r, b2.r_l);
        // Rule 1: Exact middle cancellation `M == 1`
        if m.0 == 0 {
            let comp = self.mk_comp_band(&[(0, c1_id), (0, c2_id)]);
            return Some(self.normalize_band_form(BandForm {
                r_l: b1.r_l,
                c: Some(comp),
                r_r: b2.r_r,
            }));
        }

        // Rule 2: Push `M` right past `b2.C`
        if let Some(c2p) = self.can_push_right(m, c2_id) {
            let comp = self.mk_comp_band(&[(0, c1_id), (0, c2p)]);
            let rr = self.fg.fg_concat(m, b2.r_r);
            return Some(self.normalize_band_form(BandForm {
                r_l: b1.r_l,
                c: Some(comp),
                r_r: rr,
            }));
        }

        // Rule 3: Push `M` left past `b1.C`
        if let Some(c1p) = self.can_push_left(c1_id, m) {
            let comp = self.mk_comp_band(&[(0, c1p), (0, c2_id)]);
            let rl = self.fg.fg_concat(b1.r_l, m);
            return Some(self.normalize_band_form(BandForm {
                r_l: rl,
                c: Some(comp),
                r_r: b2.r_r,
            }));
        }

        // Rule 4: Free-group cancellation split at original `(b1.R_R, b2.R_L)` boundary
        let (c_lcp, _) = self.fg.td.lcp_with_hops(b1.r_r.1, b2.r_l.0);
        let la = self.fg.td.length(b1.r_r.0);
        let lb = self.fg.td.length(b2.r_l.0);
        let m1_fwd = if c_lcp < la {
            self.fg.td.prefix(b1.r_r.0, la.sub_ref(&c_lcp))
        } else {
            0
        };
        let m1_inv = if c_lcp < la {
            self.fg.td.suffix(b1.r_r.1, c_lcp)
        } else {
            0
        };
        let m2_fwd = if c_lcp < lb {
            self.fg.td.suffix(b2.r_l.0, c_lcp)
        } else {
            0
        };
        let m2_inv = if c_lcp < lb {
            self.fg.td.prefix(b2.r_l.1, lb.sub_ref(&c_lcp))
        } else {
            0
        };
        let m1 = (m1_fwd, m1_inv);
        let m2 = (m2_fwd, m2_inv);
        if let (Some(c1s), Some(c2s)) = (self.can_push_left(c1_id, m1), self.can_push_right(m2, c2_id))
        {
            let comp = self.mk_comp_band(&[(0, c1s), (0, c2s)]);
            let rl = self.fg.fg_concat(b1.r_l, m1);
            let rr = self.fg.fg_concat(m2, b2.r_r);
            return Some(self.normalize_band_form(BandForm {
                r_l: rl,
                c: Some(comp),
                r_r: rr,
            }));
        }

        // Rule 5: Outer-conjugate boundary split against `R_L1` and `R_R2`
        let len_m = self.fg.td.length(m.0);
        let (c1, _) = self.fg.td.lcp_with_hops(b1.r_l.1, m.0);
        let (c2, _) = self.fg.td.lcp_with_hops(m.1, b2.r_r.0);
        if !c1.is_zero() && !c2.is_zero() && c1.add_ref(&c2) == len_m {
            let p1_f = self.fg.td.prefix(m.0, c1);
            let p1_i = self.fg.td.suffix(m.1, len_m.sub_ref(&c1));
            let p2_f = self.fg.td.suffix(m.0, c1);
            let p2_i = self.fg.td.prefix(m.1, c2);
            if let (Some(c1b), Some(c2b)) = (
                self.can_push_left(c1_id, (p1_f, p1_i)),
                self.can_push_right((p2_f, p2_i), c2_id),
            ) {
                let comp = self.mk_comp_band(&[(0, c1b), (0, c2b)]);
                let rl = self.fg.fg_concat(b1.r_l, (p1_f, p1_i));
                let rr = self.fg.fg_concat((p2_f, p2_i), b2.r_r);
                return Some(self.normalize_band_form(BandForm {
                    r_l: rl,
                    c: Some(comp),
                    r_r: rr,
                }));
            }
        }

        None
    }

    /// Verifies exact minimal `[s_lo, r_hi)` support (`s_lo >= 1, r_hi > s_lo`) for a primitive
    /// non-unit high-band base bump (e.g. `bumpPos = lift(x_0 ; lift(X))` -> `(1, 3)`).
    fn verify_base_high_band_support(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        g: i32,
        ops: &mut u64,
        max_dag: &mut usize,
    ) -> Option<(u64, u64)> {
        if let Some(&hit) = self.high_base_memo.get(&g) {
            return hit;
        }
        let cf = self.fg.canon(words, g).0;
        if cf == 0 {
            self.high_base_memo.insert(g, None);
            return None;
        }
        let (ag, pg) = self.fg.z_of_node(cf);
        let (dt, rt) = self.fg.top_of_node(cf);
        if ag != 0 || pg < 0 || dt != 0 || rt < 2 || rt > 16 {
            self.high_base_memo.insert(g, None);
            return None;
        }
        let r_hi = rt as u64;
        let prev_flag = self.h5.h4.in_analysis;
        self.h5.h4.in_analysis = true;
        // `ag == 0 && pg >= 0` already guarantees `g(x) == x` on all of `(0, 1]` (`slot == 0`),
        // so `s_lo >= 1`. Scan `s = 1 .. r_hi` to find the tightest `s_lo`!
        let mut s_lo = 1u64;
        for s in 1..r_hi {
            let (pc, _, op_s, d_s) = self.h5.h4.base.eval_core(
                td,
                words,
                g,
                DetLCBitPoint { slot: s, frac: 0 },
            );
            *ops += op_s;
            *max_dag = (*max_dag).max(d_s);
            let is_id_slot = match pc {
                FusedPiece::Ray { min_slot, shift } => min_slot <= s && shift == 0,
                FusedPiece::Cell { s1, p1, s2, p2 } => s1 == s && p1 == 0 && s2 == s && p2 == 0,
                _ => false,
            };
            if is_id_slot {
                s_lo = s + 1;
            } else {
                break;
            }
        }
        self.h5.h4.in_analysis = prev_flag;
        let res = if s_lo < r_hi {
            Some((s_lo, r_hi))
        } else {
            None
        };
        self.high_base_memo.insert(g, res);
        res
    }

    pub(crate) fn get_band_form(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        g: i32,
        allow_high_base: bool,
        ops: &mut u64,
        max_dag: &mut usize,
    ) -> Option<BandForm> {
        {
            let memo = if allow_high_base {
                &self.bf_high_memo
            } else {
                &self.bf_memo
            };
            if let Some(&hit) = memo.get(&g) {
                return hit;
            }
            if let Some(&neg_hit) = memo.get(&(-g)) {
                let res = neg_hit.map(|bf| self.invert_band_form(words, bf));
                if allow_high_base {
                    self.bf_high_memo.insert(g, res);
                } else {
                    self.bf_memo.insert(g, res);
                }
                return res;
            }
        }
        let g_abs = g.unsigned_abs();
        if g == 0 || self.bf_analyzing.contains(&g_abs) {
            return None;
        }
        self.bf_analyzing.insert(g_abs);

        let result = (|| -> Option<BandForm> {
            let op = words[g_abs as usize];
            if matches!(op, WireOp::Id) {
                return Some(BandForm {
                    r_l: (0, 0),
                    c: None,
                    r_r: (0, 0),
                });
            }

            // Fast structural `Cat` composition for high-band towers (`allow_high_base`) or huge
            // symbolic DAGs (`raw_len > 100_000_000`) avoids materializing `2^{50}`-length
            // `TurboDetLC` ropes when `compose_band_forms` handles `C_j ; Lift^{2^j}(C_j)` in `O(1)`!
            if allow_high_base || self.raw_word_len(words, g) > 100_000_000 {
                if let WireOp::Cat(u0, v0) = op {
                    let (u, v) = if g < 0 { (-v0, -u0) } else { (u0, v0) };
                    let bu = self.get_band_form(td, words, u, allow_high_base, ops, max_dag);
                    let bv = self.get_band_form(td, words, v, allow_high_base, ops, max_dag);
                    if let (Some(bu_v), Some(bv_v)) = (bu, bv) {
                        if let Some(res) = self.compose_band_forms(bu_v, bv_v) {
                            if res.c.is_some() {
                                self.h6_band_forms += 1;
                                return Some(res);
                            }
                        }
                    }
                }
            }

            let cf = self.fg.canon(words, g);
            if cf.0 == 0 {
                return Some(BandForm {
                    r_l: (0, 0),
                    c: None,
                    r_r: (0, 0),
                });
            }
            if matches!(op, WireOp::X | WireOp::Raise0(_)) {
                return Some(BandForm {
                    r_l: cf,
                    c: None,
                    r_r: (0, 0),
                });
            }

            let fgl = self.fg.fg_len_u64(cf.0);
            let (ag, pg) = self.fg.z_of_node(cf.0);
            let (dt, rt) = self.fg.top_of_node(cf.0);

            // 1. Unit-band primitive base bump (`s_lo = 0, R = 1`)
            if ag == 0 && pg < 0 && dt == 0 && fgl <= 36 && (-pg) <= 10 && rt >= 0 && rt <= 24 {
                if let Some((zlo, zhi)) =
                    self.h5.h4.verify_base_unit_support(td, words, g, ops, max_dag)
                {
                    let bn = self.mk_base_band(words, g, 0, 1, zlo, zhi);
                    self.h6_band_forms += 1;
                    return Some(BandForm {
                        r_l: (0, 0),
                        c: Some(bn),
                        r_r: (0, 0),
                    });
                }
            }

            match op {
                WireOp::Lift(u) => {
                    let u_signed = if g < 0 { -u } else { u };
                    if let Some(bu) =
                        self.get_band_form(td, words, u_signed, allow_high_base, ops, max_dag)
                    {
                        if let Some(c_u) = bu.c {
                            let l_rl = self.fg.fg_lift(bu.r_l, 0);
                            let l_c = self.mk_lift_band(1, c_u);
                            let l_rr = self.fg.fg_lift(bu.r_r, 0);
                            return Some(self.normalize_band_form(BandForm {
                                r_l: l_rl,
                                c: Some(l_c),
                                r_r: l_rr,
                            }));
                        }
                    }
                    // High-band primitive base bump (`bumpPos = lift(x_0 ; lift(X))` -> `s_lo=1, R=3`)
                    if allow_high_base && fgl <= 24 && ag == 0 && pg >= 0 && dt == 0 && rt >= 2 && rt <= 16
                    {
                        if let Some((s_lo, r_hi)) =
                            self.verify_base_high_band_support(td, words, g, ops, max_dag)
                        {
                            let bn = self.mk_base_band(words, g, s_lo, r_hi, 0, 0);
                            self.h6_band_forms += 1;
                            return Some(BandForm {
                                r_l: (0, 0),
                                c: Some(bn),
                                r_r: (0, 0),
                            });
                        }
                    }
                    Some(BandForm {
                        r_l: cf,
                        c: None,
                        r_r: (0, 0),
                    })
                }
                WireOp::Bridge(u, b) => {
                    if let Some(bu) =
                        self.get_band_form(td, words, u, allow_high_base, ops, max_dag)
                    {
                        let x_tok = (
                            self.fg.td.mk_run_u64(ExactFGBandStore::SYM_X_POS, 1),
                            self.fg.td.mk_run_u64(ExactFGBandStore::SYM_X_NEG, 1),
                        );
                        let x_bf = BandForm {
                            r_l: x_tok,
                            c: None,
                            r_r: (0, 0),
                        };
                        let res_opt = if b {
                            self.compose_band_forms(x_bf, bu)
                        } else {
                            let lbu = BandForm {
                                r_l: self.fg.fg_lift(bu.r_l, 0),
                                c: bu.c.map(|cid| self.mk_lift_band(1, cid)),
                                r_r: self.fg.fg_lift(bu.r_r, 0),
                            };
                            self.compose_band_forms(lbu, x_bf)
                        };
                        if let Some(mut res) = res_opt {
                            if g < 0 {
                                res = self.invert_band_form(words, res);
                            }
                            return Some(res);
                        }
                    }
                    Some(BandForm {
                        r_l: cf,
                        c: None,
                        r_r: (0, 0),
                    })
                }
                WireOp::Cat(u0, v0) => {
                    let (u, v) = if g < 0 { (-v0, -u0) } else { (u0, v0) };
                    let bu = self.get_band_form(td, words, u, allow_high_base, ops, max_dag);
                    let bv = self.get_band_form(td, words, v, allow_high_base, ops, max_dag);
                    if let (Some(bu_v), Some(bv_v)) = (bu, bv) {
                        if let Some(res) = self.compose_band_forms(bu_v, bv_v) {
                            if res.c.is_some() {
                                self.h6_band_forms += 1;
                            }
                            return Some(res);
                        }
                    }
                    Some(BandForm {
                        r_l: cf,
                        c: None,
                        r_r: (0, 0),
                    })
                }
                _ => Some(BandForm {
                    r_l: cf,
                    c: None,
                    r_r: (0, 0),
                }),
            }
        })();

        self.bf_analyzing.remove(&g_abs);
        if allow_high_base {
            self.bf_high_memo.insert(g, result);
        } else {
            self.bf_memo.insert(g, result);
        }
        result
    }

    // -------------------------------------------------------------------------
    // C. Direct Exact `DetLC` Free-Group Rope Evaluation (with Deep-Lift Delegation!)
    // -------------------------------------------------------------------------

    fn fg_cache_insert(&mut self, td: &mut TurboDetLC, u: u32, pc: FusedPiece) {
        let merges = self.fg_cache.entry(u).or_default().insert_coalesce(td, pc);
        self.h5.h4.base.coalesce_merges += merges;
    }

    fn eval_fg_rope(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        u: u32,
        pt: DetLCBitPoint,
        ops: &mut u64,
        max_dag: &mut usize,
    ) -> (FusedPiece, DetLCBitPoint) {
        if u == 0 {
            return (
                FusedPiece::Ray {
                    min_slot: 0,
                    shift: 0,
                },
                pt,
            );
        }
        *ops += 1;

        if let Some((pc, y)) = self.fg_cache.get_mut(&u).and_then(|t| t.lookup(td, pt)) {
            *max_dag = (*max_dag)
                .max(td.dag_size(y.frac))
                .max(FusedDetLCRangeTable::piece_dag_size(td, pc));
            return (pc, y);
        }

        let (dt, rt) = self.fg.top_of_node(u);
        if rt >= 0
            && rt <= u64::MAX as i128
            && (pt.slot as i128) >= rt
            && dt >= i64::MIN as i128
            && dt <= i64::MAX as i128
        {
            let pc = FusedPiece::Ray {
                min_slot: rt as u64,
                shift: dt as i64,
            };
            let y = DetLCBitPoint {
                slot: (pt.slot as i128 + dt) as u64,
                frac: pt.frac,
            };
            self.fg_cache_insert(td, u, pc);
            return (pc, y);
        }

        if pt.slot == 0 {
            let (az, pz) = self.fg.z_of_node(u);
            let req_z = (-pz).max(0);
            if req_z <= u64::MAX as i128
                && az <= req_z
                && az >= i64::MIN as i128
                && az <= i64::MAX as i128
            {
                let req_u = req_z as u64;
                let ok_z = req_u == 0
                    || (pt.frac != 0
                        && td.first_sym(pt.frac) == 0
                        && td.first_cnt(pt.frac) >= FlatLen::from_u64(req_u));
                if ok_z {
                    let pc = FusedPiece::ZeroRay {
                        min_z: req_u,
                        slope_sh: az as i64,
                    };
                    let y = apply_fused_piece(td, pc, pt).unwrap();
                    self.fg_cache_insert(td, u, pc);
                    *max_dag = (*max_dag).max(td.dag_size(y.frac));
                    return (pc, y);
                }
            }
        }

        let knd = self.fg.td.node_kind(u);
        let (pc, y) = if knd == DETLC_KIND_SYM {
            let sym = self.fg.td.node_a(u);
            if sym == ExactFGBandStore::SYM_X_POS {
                let pc = piece_fused_cap_x0_pow(td, pt, 1);
                let y = apply_fused_piece(td, pc, pt).unwrap();
                (pc, y)
            } else if sym == ExactFGBandStore::SYM_X_NEG {
                let pc = piece_fused_x0_pow(td, pt, 1);
                let y = apply_fused_piece(td, pc, pt).unwrap();
                (pc, y)
            } else if pt.slot == 0 {
                (
                    FusedPiece::ZeroRay {
                        min_z: 0,
                        slope_sh: 0,
                    },
                    pt,
                )
            } else if sym % 2 == 0 {
                let (in_f, _) = self.fg.sym_to_lift[&sym];
                let wid = self.fg.sym_to_lift_wid.get(&sym).copied().unwrap_or(0);
                let sub_pt = DetLCBitPoint {
                    slot: pt.slot - 1,
                    frac: pt.frac,
                };
                let (pu, yu) = if wid != 0 && self.fg.cost_of_node(in_f) > 24 {
                    self.eval_core_inner(td, words, wid, sub_pt, false, ops, max_dag)
                } else {
                    self.eval_fg_rope(td, words, in_f, sub_pt, ops, max_dag)
                };
                (
                    Self::lift_piece_by(td, pu, 1),
                    DetLCBitPoint {
                        slot: yu.slot + 1,
                        frac: yu.frac,
                    },
                )
            } else {
                let pos_sym = sym - 1;
                let (_, in_i) = self.fg.sym_to_lift[&pos_sym];
                let wid = self.fg.sym_to_lift_wid.get(&pos_sym).copied().unwrap_or(0);
                let sub_pt = DetLCBitPoint {
                    slot: pt.slot - 1,
                    frac: pt.frac,
                };
                let (pu, yu) = if wid != 0 && self.fg.cost_of_node(in_i) > 24 {
                    self.eval_core_inner(td, words, -wid, sub_pt, false, ops, max_dag)
                } else {
                    self.eval_fg_rope(td, words, in_i, sub_pt, ops, max_dag)
                };
                (
                    Self::lift_piece_by(td, pu, 1),
                    DetLCBitPoint {
                        slot: yu.slot + 1,
                        frac: yu.frac,
                    },
                )
            }
        } else if knd == DETLC_KIND_RUN {
            let child = self.fg.td.node_a(u);
            let cnt_fl = self.fg.td.node_b(u);
            let cnt = cnt_fl.as_u64();
            if self.fg.td.node_kind(child) == DETLC_KIND_SYM {
                let sym = self.fg.td.node_a(child);
                if sym == ExactFGBandStore::SYM_X_POS {
                    let pc = piece_fused_cap_x0_pow(td, pt, cnt);
                    let y = apply_fused_piece(td, pc, pt).unwrap();
                    (pc, y)
                } else if sym == ExactFGBandStore::SYM_X_NEG {
                    let pc = piece_fused_x0_pow(td, pt, cnt);
                    let y = apply_fused_piece(td, pc, pt).unwrap();
                    (pc, y)
                } else if pt.slot == 0 {
                    (
                        FusedPiece::ZeroRay {
                            min_z: 0,
                            slope_sh: 0,
                        },
                        pt,
                    )
                } else {
                    let mut cur_pt = pt;
                    let mut pc_acc = FusedPiece::Ray {
                        min_slot: 0,
                        shift: 0,
                    };
                    for _ in 0..cnt {
                        let (p1, y1) =
                            self.eval_fg_rope(td, words, child, cur_pt, ops, max_dag);
                        pc_acc = comp_fused_pieces(td, pc_acc, p1);
                        cur_pt = y1;
                    }
                    (pc_acc, cur_pt)
                }
            } else {
                let mut cur_pt = pt;
                let mut pc_acc = FusedPiece::Ray {
                    min_slot: 0,
                    shift: 0,
                };
                for _ in 0..cnt {
                    let (p1, y1) = self.eval_fg_rope(td, words, child, cur_pt, ops, max_dag);
                    pc_acc = comp_fused_pieces(td, pc_acc, p1);
                    cur_pt = y1;
                }
                (pc_acc, cur_pt)
            }
        } else {
            let children: Vec<u32> = self.fg.td.node_children(u).to_vec();
            let mut cur_pt = pt;
            let mut pc_acc = FusedPiece::Ray {
                min_slot: 0,
                shift: 0,
            };
            for c in children {
                let (p1, y1) = self.eval_fg_rope(td, words, c, cur_pt, ops, max_dag);
                pc_acc = comp_fused_pieces(td, pc_acc, p1);
                cur_pt = y1;
            }
            (pc_acc, cur_pt)
        };

        self.fg_cache_insert(td, u, pc);
        *max_dag = (*max_dag)
            .max(td.dag_size(y.frac))
            .max(FusedDetLCRangeTable::piece_dag_size(td, pc));
        (pc, y)
    }

    // -------------------------------------------------------------------------
    // D. Exact `O(depth)` Multi-Band Evaluation of `BandNode`
    // -------------------------------------------------------------------------

    fn eval_band_unit_shifted(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        node_id: usize,
        acc_c: u64,
        cur_f: u32,
        ops: &mut u64,
        max_dag: &mut usize,
    ) -> Option<(FusedPiece, u32)> {
        let z = SymbolicCombSolver::z_count(td, cur_f)?;
        let lo = acc_c.checked_add(self.band_pool[node_id].z_lo)?;
        let hi = acc_c.checked_add(self.band_pool[node_id].z_hi)?;
        if z < lo {
            self.h6_band_bypass_hits += 1;
            let o = td.mk_run_u64(1, 1);
            let p_id = if z > 0 {
                let zr = td.mk_run_u64(0, z);
                td.concat(zr, o)
            } else {
                o
            };
            return Some((
                FusedPiece::Cell {
                    s1: 0,
                    p1: p_id,
                    s2: 0,
                    p2: p_id,
                },
                cur_f,
            ));
        }
        if z >= hi {
            self.h6_band_bypass_hits += 1;
            return Some((
                FusedPiece::ZeroRay {
                    min_z: hi,
                    slope_sh: 0,
                },
                cur_f,
            ));
        }

        match self.band_pool[node_id].kind.clone() {
            BandKind::Base { gate } => {
                self.h6_band_route_hits += 1;
                let loc_f = if acc_c > 0 {
                    PieceSLPSolver::shift_z_pos(td, cur_f, acc_c)
                } else {
                    cur_f
                };
                let (pc_loc, y_loc, op_b, d_b) = self.h5.h4.base.eval_core(
                    td,
                    words,
                    gate,
                    DetLCBitPoint {
                        slot: 0,
                        frac: loc_f,
                    },
                );
                *ops += op_b;
                *max_dag = (*max_dag).max(d_b);
                let out_f = if acc_c > 0 {
                    PieceSLPSolver::prepend_zeros_rope(td, y_loc.frac, acc_c)
                } else {
                    y_loc.frac
                };
                let pc_out = if acc_c > 0 {
                    PieceSLPSolver::shift_piece_pos_fast(td, pc_loc, acc_c)
                } else {
                    pc_loc
                };
                *max_dag = (*max_dag)
                    .max(td.dag_size(out_f))
                    .max(FusedDetLCRangeTable::piece_dag_size(td, pc_out));
                Some((pc_out, out_f))
            }
            BandKind::Comp { children } => {
                let mut f_now = cur_f;
                let mut pc_acc: Option<FusedPiece> = None;
                for (c, ch_id) in children {
                    let zc = SymbolicCombSolver::z_count(td, f_now)?;
                    let c_tot = acc_c.checked_add(c)?;
                    let ch_lo = c_tot.checked_add(self.band_pool[ch_id].z_lo)?;
                    let ch_hi = c_tot.checked_add(self.band_pool[ch_id].z_hi)?;
                    let pc_step = if zc < ch_lo {
                        self.h6_band_bypass_hits += 1;
                        let o = td.mk_run_u64(1, 1);
                        let p_id = if zc > 0 {
                            let zr = td.mk_run_u64(0, zc);
                            td.concat(zr, o)
                        } else {
                            o
                        };
                        FusedPiece::Cell {
                            s1: 0,
                            p1: p_id,
                            s2: 0,
                            p2: p_id,
                        }
                    } else if zc >= ch_hi {
                        self.h6_band_bypass_hits += 1;
                        FusedPiece::ZeroRay {
                            min_z: ch_hi,
                            slope_sh: 0,
                        }
                    } else {
                        let (ps, fnxt) = self.eval_band_unit_shifted(
                            td, words, ch_id, c_tot, f_now, ops, max_dag,
                        )?;
                        f_now = fnxt;
                        ps
                    };
                    pc_acc = Some(match pc_acc {
                        None => pc_step,
                        Some(prev) => comp_fused_pieces(td, prev, pc_step),
                    });
                }
                Some((pc_acc?, f_now))
            }
            BandKind::Lift { .. } => None,
        }
    }

    fn eval_band_node_shifted(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        node_id: usize,
        slot_off: u64,
        pt: DetLCBitPoint,
        ops: &mut u64,
        max_dag: &mut usize,
    ) -> Option<(FusedPiece, DetLCBitPoint)> {
        let s_lo = slot_off.checked_add(self.band_pool[node_id].s_lo)?;
        let r_hi = slot_off.checked_add(self.band_pool[node_id].r_hi)?;
        if pt.slot >= r_hi {
            self.h6_band_bypass_hits += 1;
            return Some((
                FusedPiece::Ray {
                    min_slot: r_hi,
                    shift: 0,
                },
                pt,
            ));
        }
        if pt.slot < s_lo {
            self.h6_band_bypass_hits += 1;
            let pc = if pt.slot == 0 {
                FusedPiece::ZeroRay {
                    min_z: 0,
                    slope_sh: 0,
                }
            } else {
                FusedPiece::Cell {
                    s1: pt.slot,
                    p1: 0,
                    s2: pt.slot,
                    p2: 0,
                }
            };
            return Some((pc, pt));
        }
        if slot_off == 0 && self.band_pool[node_id].is_unit() {
            let (pc, out_f) =
                self.eval_band_unit_shifted(td, words, node_id, 0, pt.frac, ops, max_dag)?;
            return Some((pc, DetLCBitPoint { slot: 0, frac: out_f }));
        }
        match self.band_pool[node_id].kind.clone() {
            BandKind::Lift { lift_s, sub } => {
                let new_off = slot_off.checked_add(lift_s)?;
                self.eval_band_node_shifted(td, words, sub, new_off, pt, ops, max_dag)
            }
            BandKind::Base { gate } => {
                self.h6_band_route_hits += 1;
                let loc_pt = DetLCBitPoint {
                    slot: pt.slot - slot_off,
                    frac: pt.frac,
                };
                let (pu, yu, op_b, d_b) = self.h5.h4.base.eval_core(td, words, gate, loc_pt);
                *ops += op_b;
                *max_dag = (*max_dag).max(d_b);
                Some((
                    Self::lift_piece_by(td, pu, slot_off),
                    DetLCBitPoint {
                        slot: yu.slot.saturating_add(slot_off),
                        frac: yu.frac,
                    },
                ))
            }
            BandKind::Comp { children } => {
                let mut cur_pt = pt;
                let mut pc_acc = FusedPiece::Ray {
                    min_slot: 0,
                    shift: 0,
                };
                for (z_sh, ch_id) in children {
                    let ch_slo = slot_off.checked_add(self.band_pool[ch_id].s_lo)?;
                    let ch_r = slot_off.checked_add(self.band_pool[ch_id].r_hi)?;
                    let pc_step = if cur_pt.slot >= ch_r {
                        self.h6_band_bypass_hits += 1;
                        FusedPiece::Ray {
                            min_slot: ch_r,
                            shift: 0,
                        }
                    } else if cur_pt.slot < ch_slo {
                        self.h6_band_bypass_hits += 1;
                        if cur_pt.slot == 0 {
                            FusedPiece::ZeroRay {
                                min_z: 0,
                                slope_sh: 0,
                            }
                        } else {
                            FusedPiece::Cell {
                                s1: cur_pt.slot,
                                p1: 0,
                                s2: cur_pt.slot,
                                p2: 0,
                            }
                        }
                    } else if slot_off == 0 && self.band_pool[ch_id].is_unit() {
                        let (ps, fnxt) = self.eval_band_unit_shifted(
                            td,
                            words,
                            ch_id,
                            z_sh,
                            cur_pt.frac,
                            ops,
                            max_dag,
                        )?;
                        cur_pt.frac = fnxt;
                        ps
                    } else {
                        let (ps, ynxt) = self.eval_band_node_shifted(
                            td, words, ch_id, slot_off, cur_pt, ops, max_dag,
                        )?;
                        cur_pt = ynxt;
                        ps
                    };
                    pc_acc = comp_fused_pieces(td, pc_acc, pc_step);
                }
                Some((pc_acc, cur_pt))
            }
        }
    }

    // -------------------------------------------------------------------------
    // E. Canonical DAG-Memoized Unit-Band Orbit Automaton (`traverse_band_nt`)
    // -------------------------------------------------------------------------

    #[allow(clippy::too_many_arguments)]
    fn traverse_band_nt(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        node_id: usize,
        base_shift: u64,
        cur_f: u32,
        rem: u64,
        a_pre: i64,
        req_pre: u64,
        a_post: i64,
        req_post: u64,
        ops: &mut u64,
        max_dag: &mut usize,
    ) -> (u64, FusedPiece, u32, i128, i128, bool) {
        let net_dz: i128 = -((a_pre as i128) + (a_post as i128));
        let Some(z_start) = SymbolicCombSolver::z_count(td, cur_f) else {
            return (
                0,
                FusedPiece::Ray {
                    min_slot: 0,
                    shift: 0,
                },
                cur_f,
                i128::MAX / 4,
                i128::MAX / 4,
                false,
            );
        };
        let nid = self.band_pool[node_id].nid;
        let rel_z_in_i: i128 = (z_start as i128) - (base_shift as i128);
        let l_abs: i128 = (base_shift as i128) + (self.band_pool[node_id].z_lo as i128);
        let r_abs: i128 = (base_shift as i128) + (self.band_pool[node_id].z_hi as i128);

        // 1. Canonical DAG-memoized relative block-transfer cache hit!
        if rel_z_in_i >= 0 {
            let tkey = (nid, rel_z_in_i as u64, a_pre, a_post);
            if let Some(entries) = self.band_trav_cache.get(&tkey).cloned() {
                let loc_f = if base_shift > 0 {
                    PieceSLPSolver::shift_z_pos(td, cur_f, base_shift)
                } else {
                    cur_f
                };
                for ent in entries {
                    if ent.t_c <= rem
                        && (ent.min_zi_rel + base_shift as i128) >= (req_pre as i128)
                        && (ent.min_zm_rel + base_shift as i128) >= (req_post as i128)
                    {
                        if let Some(y_rel) = apply_fused_piece(
                            td,
                            ent.pc_rel,
                            DetLCBitPoint {
                                slot: 0,
                                frac: loc_f,
                            },
                        ) {
                            if y_rel.slot == 0 {
                                let new_f = if base_shift > 0 {
                                    PieceSLPSolver::prepend_zeros_rope(td, y_rel.frac, base_shift)
                                } else {
                                    y_rel.frac
                                };
                                let pc_glob = if base_shift > 0 {
                                    PieceSLPSolver::shift_piece_pos_fast(td, ent.pc_rel, base_shift)
                                } else {
                                    ent.pc_rel
                                };
                                self.h6_band_trav_hits += 1;
                                self.h6_band_steps_skipped =
                                    self.h6_band_steps_skipped.saturating_add(ent.t_c);
                                return (
                                    ent.t_c,
                                    pc_glob,
                                    new_f,
                                    ent.min_zi_rel + base_shift as i128,
                                    ent.min_zm_rel + base_shift as i128,
                                    true,
                                );
                            }
                        }
                    }
                }
            }
        }

        let mut steps_used = 0u64;
        let mut pc_acc = FusedPiece::Ray {
            min_slot: 0,
            shift: 0,
        };
        let mut f_now = cur_f;
        let mut min_zi: i128 = i128::MAX / 4;
        let mut min_zm: i128 = i128::MAX / 4;
        let mut exited = false;

        if matches!(self.band_pool[node_id].kind, BandKind::Base { .. }) {
            while steps_used < rem {
                let Some(z_now) = SymbolicCombSolver::z_count(td, f_now) else {
                    break;
                };
                let z1 = (z_now as i128) - (a_pre as i128);
                if (net_dz > 0 && z1 >= r_abs) || (net_dz < 0 && z1 < l_abs) {
                    exited = true;
                    break;
                }
                if z_now < req_pre {
                    break;
                }
                let f1 = PieceSLPSolver::shift_z_signed(td, f_now, a_pre as i128);
                let Some((pc_c, f_mid)) =
                    self.eval_band_unit_shifted(td, words, node_id, base_shift, f1, ops, max_dag)
                else {
                    break;
                };
                let Some(z_mid) = SymbolicCombSolver::z_count(td, f_mid) else {
                    break;
                };
                if z_mid < req_post {
                    break;
                }
                let f_nxt = PieceSLPSolver::shift_z_signed(td, f_mid, a_post as i128);
                let mut pc_1 = pc_c;
                if a_pre != 0 || req_pre != 0 {
                    pc_1 = comp_fused_pieces(
                        td,
                        FusedPiece::ZeroRay {
                            min_z: req_pre,
                            slope_sh: a_pre,
                        },
                        pc_1,
                    );
                }
                if a_post != 0 || req_post != 0 {
                    pc_1 = comp_fused_pieces(
                        td,
                        pc_1,
                        FusedPiece::ZeroRay {
                            min_z: req_post,
                            slope_sh: a_post,
                        },
                    );
                }
                pc_acc = comp_fused_pieces(td, pc_acc, pc_1);
                min_zi = min_zi.min(z_now as i128);
                min_zm = min_zm.min(z_mid as i128);
                f_now = f_nxt;
                steps_used += 1;
            }
            if !exited {
                if let Some(z_end) = SymbolicCombSolver::z_count(td, f_now) {
                    let z1_end = (z_end as i128) - (a_pre as i128);
                    if (net_dz > 0 && z1_end >= r_abs) || (net_dz < 0 && z1_end < l_abs) {
                        exited = true;
                    }
                }
            }
            return (steps_used, pc_acc, f_now, min_zi, min_zm, exited);
        }

        let children = match self.band_pool[node_id].kind {
            BandKind::Comp { ref children } => children.clone(),
            _ => return (0, pc_acc, f_now, min_zi, min_zm, false),
        };

        while steps_used < rem {
            let Some(z_now) = SymbolicCombSolver::z_count(td, f_now) else {
                break;
            };
            let z1 = (z_now as i128) - (a_pre as i128);
            if (net_dz > 0 && z1 >= r_abs) || (net_dz < 0 && z1 < l_abs) {
                exited = true;
                break;
            }
            if z_now < req_pre {
                break;
            }

            let mut active: Vec<(u64, usize)> = Vec::new();
            for &(c, ch_id) in &children {
                let c_abs = (base_shift as i128) + (c as i128);
                let lo = c_abs + (self.band_pool[ch_id].z_lo as i128);
                let hi = c_abs + (self.band_pool[ch_id].z_hi as i128);
                if z1 >= lo && z1 < hi {
                    active.push((base_shift.saturating_add(c), ch_id));
                }
            }

            if active.is_empty() {
                let t_gap: u64 = if net_dz > 0 {
                    let mut z1_stop = r_abs;
                    for &(c, ch_id) in &children {
                        let lo = (base_shift as i128)
                            + (c as i128)
                            + (self.band_pool[ch_id].z_lo as i128);
                        if lo > z1 && lo < z1_stop {
                            z1_stop = lo;
                        }
                    }
                    if z1 >= (req_post as i128) {
                        let max_t = ((z1_stop - 1 - z1) / net_dz) + 1;
                        (rem - steps_used).min(max_t as u64)
                    } else {
                        0
                    }
                } else {
                    let mut z1_stop = l_abs;
                    for &(c, ch_id) in &children {
                        let hi = (base_shift as i128)
                            + (c as i128)
                            + (self.band_pool[ch_id].z_hi as i128);
                        if hi <= z1 && hi > z1_stop {
                            z1_stop = hi;
                        }
                    }
                    let z_floor = (req_pre as i128)
                        .max((req_post as i128) + (a_pre as i128))
                        .max(z1_stop + (a_pre as i128));
                    if (z_now as i128) >= z_floor {
                        let max_t = (((z_now as i128) - z_floor) / (-net_dz)) + 1;
                        (rem - steps_used).min(max_t as u64)
                    } else {
                        0
                    }
                };
                if t_gap >= 1 {
                    let delta = (t_gap as i128) * net_dz;
                    if let Some(z_out) = i128_to_u64_safe((z_now as i128) + delta) {
                        let o = td.mk_run_u64(1, 1);
                        let p_in = if z_now > 0 {
                            let zr = td.mk_run_u64(0, z_now);
                            td.concat(zr, o)
                        } else {
                            o
                        };
                        let p_out = if z_out > 0 {
                            let zr = td.mk_run_u64(0, z_out);
                            td.concat(zr, o)
                        } else {
                            o
                        };
                        let pc_g = normalize_fused_piece(
                            td,
                            FusedPiece::Cell {
                                s1: 0,
                                p1: p_in,
                                s2: 0,
                                p2: p_out,
                            },
                        );
                        pc_acc = comp_fused_pieces(td, pc_acc, pc_g);
                        let z_last = (z_now as i128) + ((t_gap - 1) as i128) * net_dz;
                        min_zi = min_zi.min(z_now as i128).min(z_last);
                        min_zm = min_zm.min(z1).min(z_last - (a_pre as i128));
                        f_now = PieceSLPSolver::shift_z_signed(td, f_now, -delta);
                        steps_used += t_gap;
                        if t_gap >= 2 {
                            self.h5.slp_gap_skips += 1;
                            self.h6_band_steps_skipped =
                                self.h6_band_steps_skipped.saturating_add(t_gap - 1);
                        }
                        continue;
                    }
                }
                break;
            } else if active.len() == 1 {
                let (c_act, ch_act) = active[0];
                let act_lo = (c_act as i128) + (self.band_pool[ch_act].z_lo as i128);
                let act_hi = (c_act as i128) + (self.band_pool[ch_act].z_hi as i128);
                let mut isolated = true;
                for &(c_o, ch_o) in &children {
                    if base_shift.saturating_add(c_o) == c_act && ch_o == ch_act {
                        continue;
                    }
                    let o_lo = (base_shift as i128)
                        + (c_o as i128)
                        + (self.band_pool[ch_o].z_lo as i128);
                    let o_hi = (base_shift as i128)
                        + (c_o as i128)
                        + (self.band_pool[ch_o].z_hi as i128);
                    if net_dz > 0 {
                        if o_lo < act_hi && o_hi > z1 {
                            isolated = false;
                            break;
                        }
                    } else if o_hi > act_lo && o_lo <= z1 {
                        isolated = false;
                        break;
                    }
                }
                if isolated {
                    let (t_sub, pc_sub, f_sub, mzi_s, mzm_s, _) = self.traverse_band_nt(
                        td,
                        words,
                        ch_act,
                        c_act,
                        f_now,
                        rem - steps_used,
                        a_pre,
                        req_pre,
                        a_post,
                        req_post,
                        ops,
                        max_dag,
                    );
                    if t_sub == 0 {
                        break;
                    }
                    pc_acc = comp_fused_pieces(td, pc_acc, pc_sub);
                    f_now = f_sub;
                    min_zi = min_zi.min(mzi_s);
                    min_zm = min_zm.min(mzm_s);
                    steps_used += t_sub;
                    continue;
                }
            }

            // Single overlapping step fallback
            let f1 = PieceSLPSolver::shift_z_signed(td, f_now, a_pre as i128);
            let Some((pc_c, f_mid)) =
                self.eval_band_unit_shifted(td, words, node_id, base_shift, f1, ops, max_dag)
            else {
                break;
            };
            let Some(z_mid) = SymbolicCombSolver::z_count(td, f_mid) else {
                break;
            };
            if z_mid < req_post {
                break;
            }
            let f_nxt = PieceSLPSolver::shift_z_signed(td, f_mid, a_post as i128);
            let mut pc_1 = pc_c;
            if a_pre != 0 || req_pre != 0 {
                pc_1 = comp_fused_pieces(
                    td,
                    FusedPiece::ZeroRay {
                        min_z: req_pre,
                        slope_sh: a_pre,
                    },
                    pc_1,
                );
            }
            if a_post != 0 || req_post != 0 {
                pc_1 = comp_fused_pieces(
                    td,
                    pc_1,
                    FusedPiece::ZeroRay {
                        min_z: req_post,
                        slope_sh: a_post,
                    },
                );
            }
            pc_acc = comp_fused_pieces(td, pc_acc, pc_1);
            min_zi = min_zi.min(z_now as i128);
            min_zm = min_zm.min(z_mid as i128);
            f_now = f_nxt;
            steps_used += 1;
        }
        if !exited {
            if let Some(z_end) = SymbolicCombSolver::z_count(td, f_now) {
                let z1_end = (z_end as i128) - (a_pre as i128);
                if (net_dz > 0 && z1_end >= r_abs) || (net_dz < 0 && z1_end < l_abs) {
                    exited = true;
                }
            }
        }

        if exited && steps_used >= 2 && rel_z_in_i >= 0 {
            if let FusedPiece::Cell {
                s1: 0,
                p1,
                s2: 0,
                p2,
            } = pc_acc
            {
                if let (Some(zp1), Some(zp2)) = (
                    SymbolicCombSolver::z_count(td, p1),
                    SymbolicCombSolver::z_count(td, p2),
                ) {
                    if zp1 >= base_shift && zp2 >= base_shift {
                        let p1_rel = if base_shift > 0 {
                            PieceSLPSolver::shift_z_pos(td, p1, base_shift)
                        } else {
                            p1
                        };
                        let p2_rel = if base_shift > 0 {
                            PieceSLPSolver::shift_z_pos(td, p2, base_shift)
                        } else {
                            p2
                        };
                        let pc_rel = normalize_fused_piece(
                            td,
                            FusedPiece::Cell {
                                s1: 0,
                                p1: p1_rel,
                                s2: 0,
                                p2: p2_rel,
                            },
                        );
                        let tkey = (nid, rel_z_in_i as u64, a_pre, a_post);
                        let lst = self.band_trav_cache.entry(tkey).or_default();
                        if lst.len() < 24 {
                            lst.push(BandTravEntry {
                                t_c: steps_used,
                                min_zi_rel: min_zi - (base_shift as i128),
                                min_zm_rel: min_zm - (base_shift as i128),
                                pc_rel,
                            });
                        }
                    }
                }
            }
        }

        (steps_used, pc_acc, f_now, min_zi, min_zm, exited)
    }

    // -------------------------------------------------------------------------
    // F. Canonical DAG-Memoized High-Band (`R > 1`) Slot-Orbit Automaton
    //    (Crushes `OpenBoxLiftTowerDAG(k = 1..=50)` — `2^{50}` bands in `< 1 ms`!)
    // -------------------------------------------------------------------------

    #[allow(clippy::too_many_arguments)]
    fn traverse_slot_band_nt(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        node_id: usize,
        base_s: u64,
        cur_pt: DetLCBitPoint,
        rem: u64,
        d_pre: i64,
        r_pre: u64,
        d_post: i64,
        r_post: u64,
        ops: &mut u64,
        max_dag: &mut usize,
    ) -> (u64, FusedPiece, DetLCBitPoint, i128, i128, bool) {
        // Lift nodes simply fold their shift into `base_s` with ZERO overhead!
        if let BandKind::Lift { lift_s, sub } = self.band_pool[node_id].kind {
            if let Some(new_base) = base_s.checked_add(lift_s) {
                return self.traverse_slot_band_nt(
                    td, words, sub, new_base, cur_pt, rem, d_pre, r_pre, d_post, r_post, ops,
                    max_dag,
                );
            }
        }

        let net_ds: i128 = (d_pre as i128) + (d_post as i128);
        let nid = self.band_pool[node_id].nid;
        let rel_s_in_i: i128 = (cur_pt.slot as i128) - (base_s as i128);
        let l_abs: i128 = (base_s as i128) + (self.band_pool[node_id].s_lo as i128);
        let r_abs: i128 = (base_s as i128) + (self.band_pool[node_id].r_hi as i128);

        // 1. Canonical DAG-memoized relative slot-band transfer cache hit!
        if rel_s_in_i >= 0 {
            let tkey = (nid, rel_s_in_i as u64, d_pre, d_post);
            if let Some(entries) = self.slot_trav_cache.get(&tkey).cloned() {
                let loc_pt = DetLCBitPoint {
                    slot: rel_s_in_i as u64,
                    frac: cur_pt.frac,
                };
                for ent in entries {
                    if ent.t_c <= rem
                        && (ent.min_si_rel + base_s as i128) >= (r_pre as i128)
                        && (ent.min_sm_rel + base_s as i128) >= (r_post as i128)
                    {
                        if let Some(y_rel) = apply_fused_piece(td, ent.pc_rel, loc_pt) {
                            let new_pt = DetLCBitPoint {
                                slot: y_rel.slot.saturating_add(base_s),
                                frac: y_rel.frac,
                            };
                            let pc_glob = Self::lift_piece_by(td, ent.pc_rel, base_s);
                            self.h6_slot_trav_hits += 1;
                            self.h6_band_steps_skipped =
                                self.h6_band_steps_skipped.saturating_add(ent.t_c);
                            return (
                                ent.t_c,
                                pc_glob,
                                new_pt,
                                ent.min_si_rel + base_s as i128,
                                ent.min_sm_rel + base_s as i128,
                                true,
                            );
                        }
                    }
                }
            }
        }

        let mut steps_used = 0u64;
        let mut pc_acc = FusedPiece::Ray {
            min_slot: 0,
            shift: 0,
        };
        let mut pt_now = cur_pt;
        let mut min_si: i128 = i128::MAX / 4;
        let mut min_sm: i128 = i128::MAX / 4;
        let mut exited = false;

        if matches!(self.band_pool[node_id].kind, BandKind::Base { .. }) {
            while steps_used < rem {
                let s_now = pt_now.slot;
                let s1 = (s_now as i128) + (d_pre as i128);
                if (net_ds > 0 && s1 >= r_abs) || (net_ds < 0 && s1 < l_abs) {
                    exited = true;
                    break;
                }
                if s_now < r_pre || s1 < 0 {
                    break;
                }
                let pt1 = DetLCBitPoint {
                    slot: s1 as u64,
                    frac: pt_now.frac,
                };
                let Some((pc_c, pt_mid)) =
                    self.eval_band_node_shifted(td, words, node_id, base_s, pt1, ops, max_dag)
                else {
                    break;
                };
                if pt_mid.slot < r_post {
                    break;
                }
                let s_nxt = (pt_mid.slot as i128) + (d_post as i128);
                if s_nxt < 0 {
                    break;
                }
                let pt_nxt = DetLCBitPoint {
                    slot: s_nxt as u64,
                    frac: pt_mid.frac,
                };
                let mut pc_1 = pc_c;
                if d_pre != 0 || r_pre != 0 {
                    pc_1 = comp_fused_pieces(
                        td,
                        FusedPiece::Ray {
                            min_slot: r_pre,
                            shift: d_pre,
                        },
                        pc_1,
                    );
                }
                if d_post != 0 || r_post != 0 {
                    pc_1 = comp_fused_pieces(
                        td,
                        pc_1,
                        FusedPiece::Ray {
                            min_slot: r_post,
                            shift: d_post,
                        },
                    );
                }
                pc_acc = comp_fused_pieces(td, pc_acc, pc_1);
                min_si = min_si.min(s_now as i128);
                min_sm = min_sm.min(pt_mid.slot as i128);
                pt_now = pt_nxt;
                steps_used += 1;
            }
            if !exited {
                let s1_end = (pt_now.slot as i128) + (d_pre as i128);
                if (net_ds > 0 && s1_end >= r_abs) || (net_ds < 0 && s1_end < l_abs) {
                    exited = true;
                }
            }
            return (steps_used, pc_acc, pt_now, min_si, min_sm, exited);
        }

        let children = match self.band_pool[node_id].kind {
            BandKind::Comp { ref children } => children.clone(),
            _ => return (0, pc_acc, pt_now, min_si, min_sm, false),
        };

        while steps_used < rem {
            let s_now = pt_now.slot;
            let s1 = (s_now as i128) + (d_pre as i128);
            if (net_ds > 0 && s1 >= r_abs) || (net_ds < 0 && s1 < l_abs) {
                exited = true;
                break;
            }
            if s_now < r_pre || s1 < 0 {
                break;
            }

            let mut active: Vec<usize> = Vec::new();
            for &(_, ch_id) in &children {
                let lo = (base_s as i128) + (self.band_pool[ch_id].s_lo as i128);
                let hi = (base_s as i128) + (self.band_pool[ch_id].r_hi as i128);
                if s1 >= lo && s1 < hi {
                    active.push(ch_id);
                }
            }

            if active.is_empty() {
                // O(1) empty slot-gap jump!
                let t_gap: u64 = if net_ds > 0 {
                    let mut s1_stop = r_abs;
                    for &(_, ch_id) in &children {
                        let lo = (base_s as i128) + (self.band_pool[ch_id].s_lo as i128);
                        if lo > s1 && lo < s1_stop {
                            s1_stop = lo;
                        }
                    }
                    if s1 >= (r_post as i128) {
                        let max_t = ((s1_stop - 1 - s1) / net_ds) + 1;
                        (rem - steps_used).min(max_t as u64)
                    } else {
                        0
                    }
                } else {
                    let mut s1_stop = l_abs;
                    for &(_, ch_id) in &children {
                        let hi = (base_s as i128) + (self.band_pool[ch_id].r_hi as i128);
                        if hi <= s1 && hi > s1_stop {
                            s1_stop = hi;
                        }
                    }
                    let s_floor = (r_pre as i128)
                        .max((r_post as i128) - (d_pre as i128))
                        .max(s1_stop - (d_pre as i128));
                    if (s_now as i128) >= s_floor {
                        let max_t = (((s_now as i128) - s_floor) / (-net_ds)) + 1;
                        (rem - steps_used).min(max_t as u64)
                    } else {
                        0
                    }
                };
                if t_gap >= 1 {
                    let delta = (t_gap as i128) * net_ds;
                    if let (Some(s_out), Some(d_i64)) = (
                        i128_to_u64_safe((s_now as i128) + delta),
                        i128_to_i64_safe(delta),
                    ) {
                        let pc_g = FusedPiece::Cell {
                            s1: s_now,
                            p1: 0,
                            s2: s_out,
                            p2: 0,
                        };
                        let _ = d_i64;
                        pc_acc = comp_fused_pieces(td, pc_acc, pc_g);
                        let s_last = (s_now as i128) + ((t_gap - 1) as i128) * net_ds;
                        min_si = min_si.min(s_now as i128).min(s_last);
                        min_sm = min_sm.min(s1).min(s_last + (d_pre as i128));
                        pt_now.slot = s_out;
                        steps_used += t_gap;
                        if t_gap >= 2 {
                            self.h6_band_steps_skipped =
                                self.h6_band_steps_skipped.saturating_add(t_gap - 1);
                        }
                        continue;
                    }
                }
                break;
            } else if active.len() == 1 {
                let ch_act = active[0];
                let act_lo = (base_s as i128) + (self.band_pool[ch_act].s_lo as i128);
                let act_hi = (base_s as i128) + (self.band_pool[ch_act].r_hi as i128);
                let mut isolated = true;
                for &(_, ch_o) in &children {
                    if ch_o == ch_act {
                        continue;
                    }
                    let o_lo = (base_s as i128) + (self.band_pool[ch_o].s_lo as i128);
                    let o_hi = (base_s as i128) + (self.band_pool[ch_o].r_hi as i128);
                    if net_ds > 0 {
                        if o_lo < act_hi && o_hi > s1 {
                            isolated = false;
                            break;
                        }
                    } else if o_hi > act_lo && o_lo <= s1 {
                        isolated = false;
                        break;
                    }
                }
                if isolated {
                    let (t_sub, pc_sub, pt_sub, msi_s, msm_s, _) = self.traverse_slot_band_nt(
                        td,
                        words,
                        ch_act,
                        base_s,
                        pt_now,
                        rem - steps_used,
                        d_pre,
                        r_pre,
                        d_post,
                        r_post,
                        ops,
                        max_dag,
                    );
                    if t_sub == 0 {
                        break;
                    }
                    pc_acc = comp_fused_pieces(td, pc_acc, pc_sub);
                    pt_now = pt_sub;
                    min_si = min_si.min(msi_s);
                    min_sm = min_sm.min(msm_s);
                    steps_used += t_sub;
                    continue;
                }
            }

            // Single overlapping step fallback
            let pt1 = DetLCBitPoint {
                slot: s1 as u64,
                frac: pt_now.frac,
            };
            let Some((pc_c, pt_mid)) =
                self.eval_band_node_shifted(td, words, node_id, base_s, pt1, ops, max_dag)
            else {
                break;
            };
            if pt_mid.slot < r_post {
                break;
            }
            let s_nxt = (pt_mid.slot as i128) + (d_post as i128);
            if s_nxt < 0 {
                break;
            }
            let pt_nxt = DetLCBitPoint {
                slot: s_nxt as u64,
                frac: pt_mid.frac,
            };
            let mut pc_1 = pc_c;
            if d_pre != 0 || r_pre != 0 {
                pc_1 = comp_fused_pieces(
                    td,
                    FusedPiece::Ray {
                        min_slot: r_pre,
                        shift: d_pre,
                    },
                    pc_1,
                );
            }
            if d_post != 0 || r_post != 0 {
                pc_1 = comp_fused_pieces(
                    td,
                    pc_1,
                    FusedPiece::Ray {
                        min_slot: r_post,
                        shift: d_post,
                    },
                );
            }
            pc_acc = comp_fused_pieces(td, pc_acc, pc_1);
            min_si = min_si.min(s_now as i128);
            min_sm = min_sm.min(pt_mid.slot as i128);
            pt_now = pt_nxt;
            steps_used += 1;
        }
        if !exited {
            let s1_end = (pt_now.slot as i128) + (d_pre as i128);
            if (net_ds > 0 && s1_end >= r_abs) || (net_ds < 0 && s1_end < l_abs) {
                exited = true;
            }
        }

        // Memoize relative slot-band transfer cell (`s1 >= base_s && s2 >= base_s`)!
        if exited && steps_used >= 2 && rel_s_in_i >= 0 {
            if let FusedPiece::Cell { s1, p1, s2, p2 } = pc_acc {
                if s1 >= base_s && s2 >= base_s {
                    let pc_rel = normalize_fused_piece(
                        td,
                        FusedPiece::Cell {
                            s1: s1 - base_s,
                            p1,
                            s2: s2 - base_s,
                            p2,
                        },
                    );
                    let tkey = (nid, rel_s_in_i as u64, d_pre, d_post);
                    let lst = self.slot_trav_cache.entry(tkey).or_default();
                    if lst.len() < 24 {
                        lst.push(SlotTravEntry {
                            t_c: steps_used,
                            min_si_rel: min_si - (base_s as i128),
                            min_sm_rel: min_sm - (base_s as i128),
                            pc_rel,
                        });
                    }
                }
            }
        }

        (steps_used, pc_acc, pt_now, min_si, min_sm, exited)
    }

    // -------------------------------------------------------------------------
    // G. Power-Tower Orbit Jumper (`eval_power_band_orbit`) & Core Dispatch
    // -------------------------------------------------------------------------

    fn eval_power_band_orbit(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        base_g: i32,
        total_steps: u64,
        pt0: DetLCBitPoint,
        ops: &mut u64,
        max_dag: &mut usize,
    ) -> (FusedPiece, DetLCBitPoint) {
        let huge_base = self.raw_word_len(words, base_g) > 100_000_000;
        let bf_opt = if huge_base {
            self.get_band_form(td, words, base_g, true, ops, max_dag)
        } else {
            self.get_band_form(td, words, base_g, false, ops, max_dag)
        };

        // 1. Unit-band `BandForm` orbit jump (crushes `OpenBox2Lam_v1`, `OpenBox2Lam_v3_B`, `dpn_f9_v5/v9`, H5 breakers!)
        if let Some(bf) = bf_opt {
            if let Some(bn_id) = bf.c {
                if self.band_pool[bn_id].is_unit() {
                    let z_l = self.fg.z_of_node(bf.r_l.0);
                    let z_r = self.fg.z_of_node(bf.r_r.0);
                    if PieceSLPSolver::is_usable_zray_val(z_l)
                        && PieceSLPSolver::is_usable_zray_val(z_r)
                    {
                        if let (Some(a_pre), Some(req_pre), Some(a_post), Some(req_post)) = (
                            i128_to_i64_safe(z_l.0),
                            SymbolicCombSolver::req_z_stay_unit(z_l),
                            i128_to_i64_safe(z_r.0),
                            SymbolicCombSolver::req_z_stay_unit(z_r),
                        ) {
                            let net_dz: i128 = -((a_pre as i128) + (a_post as i128));
                            let bn_z_lo = self.band_pool[bn_id].z_lo;
                            let bn_z_hi = self.band_pool[bn_id].z_hi;
                            let mut cur_pt = pt0;
                            let mut pc_total = FusedPiece::Ray {
                                min_slot: 0,
                                shift: 0,
                            };
                            let mut rem = total_steps;
                            while rem > 0 {
                                if cur_pt.slot == 0 {
                                    if let Some(z_cur) = SymbolicCombSolver::z_count(td, cur_pt.frac)
                                    {
                                        let z_cur_i = z_cur as i128;
                                        let z1 = z_cur_i - (a_pre as i128);

                                        if net_dz != 0
                                            && z_cur >= req_pre
                                            && z1 < (bn_z_lo as i128)
                                            && z1 >= (req_post as i128)
                                        {
                                            let t_skip: u64 = if net_dz > 0 {
                                                let max_t =
                                                    (((bn_z_lo as i128) - 1 - z1) / net_dz) + 1;
                                                rem.min(max_t as u64)
                                            } else {
                                                let z_floor = (req_pre as i128)
                                                    .max((req_post as i128) + (a_pre as i128));
                                                if z_cur_i >= z_floor {
                                                    let max_t =
                                                        ((z_cur_i - z_floor) / (-net_dz)) + 1;
                                                    rem.min(max_t as u64)
                                                } else {
                                                    0
                                                }
                                            };
                                            if t_skip >= 2 {
                                                let delta = (t_skip as i128) * net_dz;
                                                if let Some(z_out) =
                                                    i128_to_u64_safe(z_cur_i + delta)
                                                {
                                                    let o = td.mk_run_u64(1, 1);
                                                    let p_in = if z_cur > 0 {
                                                        let zr = td.mk_run_u64(0, z_cur);
                                                        td.concat(zr, o)
                                                    } else {
                                                        o
                                                    };
                                                    let p_out = if z_out > 0 {
                                                        let zr = td.mk_run_u64(0, z_out);
                                                        td.concat(zr, o)
                                                    } else {
                                                        o
                                                    };
                                                    let pc_jmp = normalize_fused_piece(
                                                        td,
                                                        FusedPiece::Cell {
                                                            s1: 0,
                                                            p1: p_in,
                                                            s2: 0,
                                                            p2: p_out,
                                                        },
                                                    );
                                                    cur_pt.frac = PieceSLPSolver::shift_z_signed(
                                                        td,
                                                        cur_pt.frac,
                                                        -delta,
                                                    );
                                                    pc_total =
                                                        comp_fused_pieces(td, pc_total, pc_jmp);
                                                    rem -= t_skip;
                                                    self.h5.h4.comb_orbit_jumps += 1;
                                                    self.h6_band_steps_skipped =
                                                        self.h6_band_steps_skipped
                                                            .saturating_add(t_skip);
                                                    continue;
                                                }
                                            }
                                        }

                                        if net_dz != 0
                                            && z_cur >= req_pre
                                            && z1 >= (bn_z_hi as i128)
                                            && z1 >= (req_post as i128)
                                        {
                                            let z_floor = (req_pre as i128)
                                                .max((req_post as i128) + (a_pre as i128))
                                                .max((bn_z_hi as i128) + (a_pre as i128));
                                            let t_skip: u64 = if net_dz > 0 {
                                                rem
                                            } else if z_cur_i >= z_floor {
                                                let max_t = ((z_cur_i - z_floor) / (-net_dz)) + 1;
                                                rem.min(max_t as u64)
                                            } else {
                                                0
                                            };
                                            if t_skip >= 2 {
                                                let delta = (t_skip as i128) * net_dz;
                                                let mut req_z_all = z_floor.max(0);
                                                if net_dz < 0 {
                                                    req_z_all = req_z_all.saturating_add(
                                                        ((t_skip - 1) as i128) * (-net_dz),
                                                    );
                                                }
                                                if let (Some(req_u), Some(sh_i64)) = (
                                                    i128_to_u64_safe(req_z_all),
                                                    i128_to_i64_safe(-delta),
                                                ) {
                                                    let pc_jmp = FusedPiece::ZeroRay {
                                                        min_z: req_u,
                                                        slope_sh: sh_i64,
                                                    };
                                                    cur_pt.frac = PieceSLPSolver::shift_z_signed(
                                                        td,
                                                        cur_pt.frac,
                                                        -delta,
                                                    );
                                                    pc_total =
                                                        comp_fused_pieces(td, pc_total, pc_jmp);
                                                    rem -= t_skip;
                                                    self.h5.h4.comb_orbit_jumps += 1;
                                                    self.h6_band_steps_skipped =
                                                        self.h6_band_steps_skipped
                                                            .saturating_add(t_skip);
                                                    continue;
                                                }
                                            }
                                        }

                                        if net_dz != 0
                                            && z_cur >= req_pre
                                            && z1 >= (bn_z_lo as i128)
                                            && z1 < (bn_z_hi as i128)
                                        {
                                            let (t_sub, pc_sub, f_sub, _, _, _) =
                                                self.traverse_band_nt(
                                                    td,
                                                    words,
                                                    bn_id,
                                                    0,
                                                    cur_pt.frac,
                                                    rem,
                                                    a_pre,
                                                    req_pre,
                                                    a_post,
                                                    req_post,
                                                    ops,
                                                    max_dag,
                                                );
                                            if t_sub >= 1 {
                                                pc_total = comp_fused_pieces(td, pc_total, pc_sub);
                                                cur_pt.frac = f_sub;
                                                rem -= t_sub;
                                                if t_sub >= 2 {
                                                    self.h5.h4.comb_orbit_jumps += 1;
                                                }
                                                continue;
                                            }
                                        }
                                    }
                                }

                                let (pc1, y1) = self.eval_core_inner(
                                    td, words, base_g, cur_pt, false, ops, max_dag,
                                );
                                if let Some((done_pc, done_pt, used)) =
                                    self.try_germ_jump_step(td, pc1, cur_pt, rem)
                                {
                                    pc_total = comp_fused_pieces(td, pc_total, done_pc);
                                    cur_pt = done_pt;
                                    rem -= used;
                                    if rem == 0 {
                                        break;
                                    }
                                    continue;
                                }
                                pc_total = comp_fused_pieces(td, pc_total, pc1);
                                cur_pt = y1;
                                rem -= 1;
                            }
                            return (pc_total, cur_pt);
                        }
                    }
                } else if self.band_pool[bn_id].s_lo >= 1 {
                    let (d_pre_i, r_pre_i) = self.fg.top_of_node(bf.r_l.0);
                    let (d_post_i, r_post_i) = self.fg.top_of_node(bf.r_r.0);
                    let net_ds = d_pre_i + d_post_i;
                    if net_ds != 0 {
                        if let (Some(d_pre), Some(r_pre), Some(d_post), Some(r_post)) = (
                            i128_to_i64_safe(d_pre_i),
                            i128_to_u64_safe(r_pre_i.max(0)),
                            i128_to_i64_safe(d_post_i),
                            i128_to_u64_safe(r_post_i.max(0)),
                        ) {
                            let bn_slo = self.band_pool[bn_id].s_lo;
                            let bn_rhi = self.band_pool[bn_id].r_hi;
                            let mut cur_pt = pt0;
                            let mut pc_total = FusedPiece::Ray {
                                min_slot: 0,
                                shift: 0,
                            };
                            let mut rem = total_steps;
                            while rem > 0 {
                                let s_cur = cur_pt.slot;
                                let s1 = (s_cur as i128) + (d_pre as i128);
                                if s_cur >= r_pre
                                    && s1 >= (bn_slo as i128)
                                    && s1 < (bn_rhi as i128)
                                {
                                    let (t_sub, pc_sub, pt_sub, _, _, _) =
                                        self.traverse_slot_band_nt(
                                            td, words, bn_id, 0, cur_pt, rem, d_pre, r_pre, d_post,
                                            r_post, ops, max_dag,
                                        );
                                    if t_sub >= 1 {
                                        pc_total = comp_fused_pieces(td, pc_total, pc_sub);
                                        cur_pt = pt_sub;
                                        rem -= t_sub;
                                        if t_sub >= 2 {
                                            self.h5.h4.comb_orbit_jumps += 1;
                                        }
                                        continue;
                                    }
                                }
                                let (p1, y1) = if bf.r_l.0 != 0 {
                                    self.eval_fg_rope(td, words, bf.r_l.0, cur_pt, ops, max_dag)
                                } else {
                                    (
                                        FusedPiece::Ray {
                                            min_slot: 0,
                                            shift: 0,
                                        },
                                        cur_pt,
                                    )
                                };
                                let (p2, y2) = self
                                    .eval_band_node_shifted(td, words, bn_id, 0, y1, ops, max_dag)
                                    .unwrap_or_else(|| {
                                        self.eval_core_inner(
                                            td, words, base_g, y1, false, ops, max_dag,
                                        )
                                    });
                                let (p3, y3) = if bf.r_r.0 != 0 {
                                    self.eval_fg_rope(td, words, bf.r_r.0, y2, ops, max_dag)
                                } else {
                                    (
                                        FusedPiece::Ray {
                                            min_slot: 0,
                                            shift: 0,
                                        },
                                        y2,
                                    )
                                };
                                let pm12 = comp_fused_pieces(td, p1, p2);
                                let pc1 = comp_fused_pieces(td, pm12, p3);
                                if let Some((done_pc, done_pt, used)) =
                                    self.try_germ_jump_step(td, pc1, cur_pt, rem)
                                {
                                    pc_total = comp_fused_pieces(td, pc_total, done_pc);
                                    cur_pt = done_pt;
                                    rem -= used;
                                    if rem == 0 {
                                        break;
                                    }
                                    continue;
                                }
                                pc_total = comp_fused_pieces(td, pc_total, pc1);
                                cur_pt = y3;
                                rem -= 1;
                            }
                            return (pc_total, cur_pt);
                        }
                    }
                }
            } else {
                // 2. High-band (`R > 1`) lift-tower check (`OpenBoxLiftTowerDAG(k = 1..=50)`!)
                //    Only when `base_g` did NOT collapse to a short FG word (`cost > 32`)!
                let cf_b = self.fg.canon(words, base_g).0;
                if self.fg.cost_of_node(cf_b) > 32 {
                    if let Some(bf_h) = self.get_band_form(td, words, base_g, true, ops, max_dag) {
                        if let Some(bn_h) = bf_h.c {
                            if self.band_pool[bn_h].s_lo >= 1 {
                                let (d_pre_i, r_pre_i) = self.fg.top_of_node(bf_h.r_l.0);
                                let (d_post_i, r_post_i) = self.fg.top_of_node(bf_h.r_r.0);
                                let net_ds = d_pre_i + d_post_i;
                                if net_ds != 0 {
                                    if let (
                                        Some(d_pre),
                                        Some(r_pre),
                                        Some(d_post),
                                        Some(r_post),
                                    ) = (
                                        i128_to_i64_safe(d_pre_i),
                                        i128_to_u64_safe(r_pre_i.max(0)),
                                        i128_to_i64_safe(d_post_i),
                                        i128_to_u64_safe(r_post_i.max(0)),
                                    ) {
                                        let bn_slo = self.band_pool[bn_h].s_lo;
                                        let bn_rhi = self.band_pool[bn_h].r_hi;
                                        let mut cur_pt = pt0;
                                        let mut pc_total = FusedPiece::Ray {
                                            min_slot: 0,
                                            shift: 0,
                                        };
                                        let mut rem = total_steps;
                                        while rem > 0 {
                                            let s_cur = cur_pt.slot;
                                            let s1 = (s_cur as i128) + (d_pre as i128);
                                            if s_cur >= r_pre
                                                && s1 >= (bn_slo as i128)
                                                && s1 < (bn_rhi as i128)
                                            {
                                                let (t_sub, pc_sub, pt_sub, _, _, _) =
                                                    self.traverse_slot_band_nt(
                                                        td, words, bn_h, 0, cur_pt, rem, d_pre,
                                                        r_pre, d_post, r_post, ops, max_dag,
                                                    );
                                                if t_sub >= 1 {
                                                    pc_total =
                                                        comp_fused_pieces(td, pc_total, pc_sub);
                                                    cur_pt = pt_sub;
                                                    rem -= t_sub;
                                                    if t_sub >= 2 {
                                                        self.h5.h4.comb_orbit_jumps += 1;
                                                    }
                                                    continue;
                                                }
                                            }
                                            // Single step via high-band `BandForm`
                                            let (p1, y1) = if bf_h.r_l.0 != 0 {
                                                self.eval_fg_rope(
                                                    td, words, bf_h.r_l.0, cur_pt, ops, max_dag,
                                                )
                                            } else {
                                                (
                                                    FusedPiece::Ray {
                                                        min_slot: 0,
                                                        shift: 0,
                                                    },
                                                    cur_pt,
                                                )
                                            };
                                            let (p2, y2) = self
                                                .eval_band_node_shifted(
                                                    td, words, bn_h, 0, y1, ops, max_dag,
                                                )
                                                .unwrap_or_else(|| {
                                                    self.eval_core_inner(
                                                        td, words, base_g, y1, false, ops, max_dag,
                                                    )
                                                });
                                            let (p3, y3) = if bf_h.r_r.0 != 0 {
                                                self.eval_fg_rope(
                                                    td, words, bf_h.r_r.0, y2, ops, max_dag,
                                                )
                                            } else {
                                                (
                                                    FusedPiece::Ray {
                                                        min_slot: 0,
                                                        shift: 0,
                                                    },
                                                    y2,
                                                )
                                            };
                                            let pm12 = comp_fused_pieces(td, p1, p2);
                                            let pc1 = comp_fused_pieces(td, pm12, p3);
                                            if let Some((done_pc, done_pt, used)) =
                                                self.try_germ_jump_step(td, pc1, cur_pt, rem)
                                            {
                                                pc_total =
                                                    comp_fused_pieces(td, pc_total, done_pc);
                                                cur_pt = done_pt;
                                                rem -= used;
                                                if rem == 0 {
                                                    break;
                                                }
                                                continue;
                                            }
                                            pc_total = comp_fused_pieces(td, pc_total, pc1);
                                            cur_pt = y3;
                                            rem -= 1;
                                        }
                                        return (pc_total, cur_pt);
                                    }
                                }
                            }
                        }
                    }
                }

                // 3. Pure bump-free short `fg` orbit jumper (crushes `OpenBox2Lam_v3_I` in O(1)!)
                let mut cur_pt = pt0;
                let mut pc_total = FusedPiece::Ray {
                    min_slot: 0,
                    shift: 0,
                };
                let mut rem = total_steps;
                while rem > 0 {
                    let (pc1, y1) =
                        self.eval_core_inner(td, words, base_g, cur_pt, false, ops, max_dag);
                    if let Some((done_pc, done_pt, used)) =
                        self.try_germ_jump_step(td, pc1, cur_pt, rem)
                    {
                        pc_total = comp_fused_pieces(td, pc_total, done_pc);
                        cur_pt = done_pt;
                        rem -= used;
                        if rem == 0 {
                            break;
                        }
                        continue;
                    }
                    pc_total = comp_fused_pieces(td, pc_total, pc1);
                    cur_pt = y1;
                    rem -= 1;
                }
                return (pc_total, cur_pt);
            }
        }

        self.h5
            .eval_power_comb_orbit(td, words, base_g, total_steps, pt0, ops, max_dag)
    }

    fn try_germ_jump_step(
        &mut self,
        td: &mut TurboDetLC,
        pc1: FusedPiece,
        cur_pt: DetLCBitPoint,
        rem: u64,
    ) -> Option<(FusedPiece, DetLCBitPoint, u64)> {
        if rem < 2 {
            return None;
        }
        match pc1 {
            FusedPiece::ZeroRay { min_z, slope_sh } if cur_pt.slot == 0 => {
                if slope_sh <= 0 {
                    let nsh = i128_to_i64_safe((slope_sh as i128) * (rem as i128))?;
                    let pc_jmp = FusedPiece::ZeroRay {
                        min_z,
                        slope_sh: nsh,
                    };
                    let y_j = apply_fused_piece(td, pc_jmp, cur_pt)?;
                    self.h5.h4.base.germ_jumps += 1;
                    self.h6_band_steps_skipped = self.h6_band_steps_skipped.saturating_add(rem);
                    return Some((pc_jmp, y_j, rem));
                } else {
                    let z_now = SymbolicCombSolver::z_count(td, cur_pt.frac)?;
                    let dz = slope_sh as u64;
                    if z_now >= min_z {
                        let t_skip = rem.min(((z_now - min_z) / dz) + 1);
                        if t_skip >= 2 {
                            let n_min = min_z.checked_add((t_skip - 1).checked_mul(dz)?)?;
                            let nsh = i128_to_i64_safe((slope_sh as i128) * (t_skip as i128))?;
                            let pc_jmp = FusedPiece::ZeroRay {
                                min_z: n_min,
                                slope_sh: nsh,
                            };
                            let y_j = apply_fused_piece(td, pc_jmp, cur_pt)?;
                            self.h5.h4.base.germ_jumps += 1;
                            self.h6_band_steps_skipped =
                                self.h6_band_steps_skipped.saturating_add(t_skip);
                            return Some((pc_jmp, y_j, t_skip));
                        }
                    }
                }
            }
            FusedPiece::Cell { s1, p1, s2, p2 } if s1 == s2 && p1 == p2 => {
                self.h5.h4.base.germ_jumps += 1;
                return Some((pc1, cur_pt, rem));
            }
            FusedPiece::Ray { min_slot, shift } if shift >= 0 && cur_pt.slot >= min_slot => {
                let nsh = i128_to_i64_safe((shift as i128) * (rem as i128))?;
                let pc_jmp = FusedPiece::Ray {
                    min_slot,
                    shift: nsh,
                };
                let new_s = i128_to_u64_safe((cur_pt.slot as i128) + (nsh as i128))?;
                self.h5.h4.base.germ_jumps += 1;
                return Some((
                    pc_jmp,
                    DetLCBitPoint {
                        slot: new_s,
                        frac: cur_pt.frac,
                    },
                    rem,
                ));
            }
            _ => {}
        }
        None
    }

    fn eval_chain(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        lst: &[i32],
        pt0: DetLCBitPoint,
        ops: &mut u64,
        max_dag: &mut usize,
    ) -> (FusedPiece, DetLCBitPoint) {
        let mut cur_pt = pt0;
        let mut pc_acc = FusedPiece::Ray {
            min_slot: 0,
            shift: 0,
        };
        for &w in lst {
            let (pc, y) = self.eval_core_inner(td, words, w, cur_pt, false, ops, max_dag);
            cur_pt = y;
            pc_acc = comp_fused_pieces(td, pc_acc, pc);
        }
        (pc_acc, cur_pt)
    }

    pub(crate) fn get_conj_pow_desc(&mut self, words: &[WireOp], g: i32) -> Option<ConjPowDesc> {
        if let Some(hit) = self.pow_memo6.get(&g) {
            return hit.clone();
        }
        if g == 0 || !matches!(words[g.unsigned_abs() as usize], WireOp::Cat(_, _)) {
            self.pow_memo6.insert(g, None);
            return None;
        }
        let mut cur = g;
        let mut power = 1u64;
        let mut l_acc: Vec<i32> = Vec::new();
        let mut r_acc: Vec<i32> = Vec::new();
        while power <= (1u64 << 61) {
            let WireOp::Cat(u0, v0) = words[cur.unsigned_abs() as usize] else {
                break;
            };
            if u0 == v0 && u0 != 0 {
                cur = if cur < 0 { -u0 } else { u0 };
                power *= 2;
                continue;
            }
            let Some((sub_g, l, m, r)) = self.h5.h4.detect_doubling(words, cur) else {
                break;
            };
            let mut m_red: Vec<i32> = Vec::with_capacity(m.len());
            for &w in &m {
                if w == 0 {
                    continue;
                }
                if m_red.last().copied() == Some(-w) {
                    m_red.pop();
                } else {
                    m_red.push(w);
                }
            }
            if !m_red.is_empty() {
                if m_red.iter().any(|&w| self.raw_word_len(words, w) > 1_000_000) {
                    break;
                }
                if self.fg.fg_concat_list(words, &m_red).0 != 0 {
                    break;
                }
            }
            if l.iter().any(|&w| self.raw_word_len(words, w) > 1_000_000)
                || r.iter().any(|&w| self.raw_word_len(words, w) > 1_000_000)
            {
                break;
            }
            let c_l = self.fg.fg_concat_list(words, &l);
            let c_r = self.fg.fg_concat_list(words, &r);
            let c_lr = self.fg.fg_concat(c_l, c_r);
            if power == 1 {
                l_acc.extend_from_slice(&l);
                let mut new_r = r;
                new_r.extend_from_slice(&r_acc);
                r_acc = new_r;
                cur = sub_g;
                power = 2;
            } else if c_lr.0 == 0 {
                l_acc.extend_from_slice(&l);
                let mut new_r = r;
                new_r.extend_from_slice(&r_acc);
                r_acc = new_r;
                cur = sub_g;
                power *= 2;
            } else {
                break;
            }
        }
        let res = if power >= 2 {
            Some(ConjPowDesc {
                base_g: cur,
                power,
                l_facs: l_acc,
                r_facs: r_acc,
            })
        } else {
            None
        };
        self.pow_memo6.insert(g, res.clone());
        res
    }

    fn eval_core_inner(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        k: i32,
        pt: DetLCBitPoint,
        is_top_level: bool,
        ops: &mut u64,
        max_dag: &mut usize,
    ) -> (FusedPiece, DetLCBitPoint) {
        if self.h5.h4.in_analysis || k == 0 {
            let (pc, y, op_b, d_b) = self.h5.h4.base.eval_core(td, words, k, pt);
            *ops += op_b;
            *max_dag = (*max_dag).max(d_b);
            return (pc, y);
        }

        *ops += 1;
        self.h5.h4.base.total_calls += 1;
        if is_top_level {
            self.h5.h4.base.top_level_eval_calls += 1;
        } else {
            self.h5.h4.base.recursive_eval_calls += 1;
        }
        *max_dag = (*max_dag).max(td.dag_size(pt.frac));

        // Fast path for huge symbolic power towers (`raw_word_len > 100_000_000`, e.g. `OpenBoxLiftTowerDAG(50)`):
        // check `get_conj_pow_desc` BEFORE calling `fg.canon` on a `2^{100}`-length rope!
        if self.raw_word_len(words, k) > 100_000_000 {
            if let Some(pdesc) = self.get_conj_pow_desc(words, k) {
                let (pc_l, pt1) = self.eval_chain(td, words, &pdesc.l_facs, pt, ops, max_dag);
                let (pc_pow, pt2) = self.eval_power_band_orbit(
                    td,
                    words,
                    pdesc.base_g,
                    pdesc.power,
                    pt1,
                    ops,
                    max_dag,
                );
                let (pc_r, y) = self.eval_chain(td, words, &pdesc.r_facs, pt2, ops, max_dag);
                let pm = comp_fused_pieces(td, pc_l, pc_pow);
                let pc = comp_fused_pieces(td, pm, pc_r);
                self.h5.h4.conj_pow_jumps += 1;
                self.h5.h4.base.cache_insert(td, k, pc, is_top_level);
                *max_dag = (*max_dag)
                    .max(td.dag_size(y.frac))
                    .max(FusedDetLCRangeTable::piece_dag_size(td, pc));
                return (pc, y);
            }
        }

        // 0. Exact `O(1)` free-group identity elimination!
        let cf = self.fg.canon(words, k).0;
        if cf == 0 {
            self.h6_fg_id_hits += 1;
            self.h5.h4.base.total_hits += 1;
            if is_top_level {
                self.h5.h4.base.top_level_hits += 1;
            } else {
                self.h5.h4.base.recursive_hits += 1;
            }
            return (
                FusedPiece::Ray {
                    min_slot: 0,
                    shift: 0,
                },
                pt,
            );
        }

        // 1. Flat `GateIntervalTree` cache hit
        let hit = self
            .h5
            .h4
            .base
            .cache
            .get_mut(&k)
            .and_then(|tree| tree.lookup(td, pt));
        if let Some((pc, y)) = hit {
            self.h5.h4.base.total_hits += 1;
            if is_top_level {
                self.h5.h4.base.top_level_hits += 1;
            } else {
                self.h5.h4.base.recursive_hits += 1;
            }
            *max_dag = (*max_dag)
                .max(td.dag_size(y.frac))
                .max(FusedDetLCRangeTable::piece_dag_size(td, pc));
            return (pc, y);
        }

        // 2. Exact `O(1)` free-group reduced `top_node` & `z_node` ray shortcuts!
        let (d_top, r_top) = self.fg.top_of_node(cf);
        if r_top >= 0
            && r_top <= u64::MAX as i128
            && (pt.slot as i128) >= r_top
            && d_top >= i64::MIN as i128
            && d_top <= i64::MAX as i128
        {
            let pc = FusedPiece::Ray {
                min_slot: r_top as u64,
                shift: d_top as i64,
            };
            let y = DetLCBitPoint {
                slot: (pt.slot as i128 + d_top) as u64,
                frac: pt.frac,
            };
            self.h5.h4.base.ray_shortcuts += 1;
            self.h5.h4.base.cache_insert(td, k, pc, is_top_level);
            return (pc, y);
        }
        if pt.slot == 0 {
            let (a_z, p_z) = self.fg.z_of_node(cf);
            let req_z = (-p_z).max(0);
            if req_z <= u64::MAX as i128
                && a_z <= req_z
                && a_z >= i64::MIN as i128
                && a_z <= i64::MAX as i128
            {
                let req_u = req_z as u64;
                let ok_z = req_u == 0
                    || (pt.frac != 0
                        && td.first_sym(pt.frac) == 0
                        && td.first_cnt(pt.frac) >= FlatLen::from_u64(req_u));
                if ok_z {
                    let pc = FusedPiece::ZeroRay {
                        min_z: req_u,
                        slope_sh: a_z as i64,
                    };
                    let y = apply_fused_piece(td, pc, pt).unwrap();
                    self.h5.h4.base.ray_shortcuts += 1;
                    self.h5.h4.base.cache_insert(td, k, pc, is_top_level);
                    *max_dag = (*max_dag).max(td.dag_size(y.frac));
                    return (pc, y);
                }
            }
        }

        // 3. WEAPON A: Conjugated Power Tower `H_s = W_L ; G^{2^s} ; W_R` + BandSLP Orbit Automaton!
        if let Some(pdesc) = self.get_conj_pow_desc(words, k) {
            let (pc_l, pt1) = self.eval_chain(td, words, &pdesc.l_facs, pt, ops, max_dag);
            let (pc_pow, pt2) = self.eval_power_band_orbit(
                td,
                words,
                pdesc.base_g,
                pdesc.power,
                pt1,
                ops,
                max_dag,
            );
            let (pc_r, y) = self.eval_chain(td, words, &pdesc.r_facs, pt2, ops, max_dag);
            let pm = comp_fused_pieces(td, pc_l, pc_pow);
            let pc = comp_fused_pieces(td, pm, pc_r);
            self.h5.h4.conj_pow_jumps += 1;
            self.h5.h4.base.cache_insert(td, k, pc, is_top_level);
            *max_dag = (*max_dag)
                .max(td.dag_size(y.frac))
                .max(FusedDetLCRangeTable::piece_dag_size(td, pc));
            return (pc, y);
        }

        // 4. WEAPON B (HIGHWAY #6): Short nested-cost free-group canonical word direct eval!
        if self.fg.cost_of_node(cf) <= 32
            && matches!(words[k.unsigned_abs() as usize], WireOp::Cat(_, _))
        {
            self.h6_fg_eval_hits += 1;
            return self.eval_fg_rope(td, words, cf, pt, ops, max_dag);
        }

        // 5. WEAPON C (HIGHWAY #6): Open-Residual `BandForm(R_L, C, R_R)` (ZERO cache pollution!)
        if let Some(bf) = self.get_band_form(td, words, k, false, ops, max_dag) {
            if let Some(bn_id) = bf.c {
                if self.fg.cost_of_node(bf.r_l.0) <= 48 && self.fg.cost_of_node(bf.r_r.0) <= 48 {
                    let (pc1, pt1) = if bf.r_l.0 != 0 {
                        self.eval_fg_rope(td, words, bf.r_l.0, pt, ops, max_dag)
                    } else {
                        (
                            FusedPiece::Ray {
                                min_slot: 0,
                                shift: 0,
                            },
                            pt,
                        )
                    };
                    if let Some((pc2, pt2)) =
                        self.eval_band_node_shifted(td, words, bn_id, 0, pt1, ops, max_dag)
                    {
                        let (pc3, y) = if bf.r_r.0 != 0 {
                            self.eval_fg_rope(td, words, bf.r_r.0, pt2, ops, max_dag)
                        } else {
                            (
                                FusedPiece::Ray {
                                    min_slot: 0,
                                    shift: 0,
                                },
                                pt2,
                            )
                        };
                        let pm = comp_fused_pieces(td, pc1, pc2);
                        let pc = comp_fused_pieces(td, pm, pc3);
                        *max_dag = (*max_dag)
                            .max(td.dag_size(y.frac))
                            .max(FusedDetLCRangeTable::piece_dag_size(td, pc));
                        return (pc, y);
                    }
                }
            }
        }

        // 6. Highway #5 (`PieceSLP`) Weapons (Multi-Nonterminal `SlpNode` & `SlpStepDesc`)!
        if let Some(slp_id) = self.h5.get_slp_node(td, words, k, ops, max_dag) {
            if self.h5.slp_pool[slp_id].kind == SlpKind::Comp {
                if let Some((pc, y)) = self.h5.eval_slp_node(td, words, slp_id, pt, ops, max_dag) {
                    return (pc, y);
                }
            }
        }
        if let Some(sdesc) = self.h5.get_slp_step_desc(td, words, k, ops, max_dag) {
            if let Some((pc, y, _, _)) =
                self.h5.eval_slp_step_once(td, words, sdesc, pt, ops, max_dag)
            {
                return (pc, y);
            }
        }

        // 7. Structural evaluation — MUST recurse into `self.eval_core_inner` (Highway #6!)
        //    so every sub-gate in `Cat`/`Lift`/`Bridge` triggers BandSLP + Exact FG cancellation!
        let inv = k < 0;
        let op = words[k.unsigned_abs() as usize];
        let (pc, y) = match op {
            WireOp::Id => (
                FusedPiece::Ray {
                    min_slot: 0,
                    shift: 0,
                },
                pt,
            ),
            WireOp::X => {
                let pc = if inv {
                    piece_fused_x0_pow(td, pt, 1)
                } else {
                    piece_fused_cap_x0_pow(td, pt, 1)
                };
                let y = apply_fused_piece(td, pc, pt).unwrap();
                (pc, y)
            }
            WireOp::Raise0(m) => {
                let pc = if inv {
                    piece_fused_cap_x0_pow(td, pt, m)
                } else {
                    piece_fused_x0_pow(td, pt, m)
                };
                let y = apply_fused_piece(td, pc, pt).unwrap();
                (pc, y)
            }
            WireOp::Lift(u) => {
                if pt.slot == 0 {
                    (
                        FusedPiece::ZeroRay {
                            min_z: 0,
                            slope_sh: 0,
                        },
                        pt,
                    )
                } else {
                    let (pc_u, y_u) = self.eval_core_inner(
                        td,
                        words,
                        if inv { -u } else { u },
                        DetLCBitPoint {
                            slot: pt.slot - 1,
                            frac: pt.frac,
                        },
                        false,
                        ops,
                        max_dag,
                    );
                    (
                        lift_fused_piece(td, pc_u),
                        DetLCBitPoint {
                            slot: y_u.slot + 1,
                            frac: y_u.frac,
                        },
                    )
                }
            }
            WireOp::Cat(u, v) => {
                let (first, second) = if inv { (-v, -u) } else { (u, v) };
                let (pu, y1) = self.eval_core_inner(td, words, first, pt, false, ops, max_dag);
                let (pv, y2) = self.eval_core_inner(td, words, second, y1, false, ops, max_dag);
                (comp_fused_pieces(td, pu, pv), y2)
            }
            WireOp::Bridge(u, b) => {
                if !inv {
                    if b {
                        let p1 = piece_fused_cap_x0_pow(td, pt, 1);
                        let y1 = apply_fused_piece(td, p1, pt).unwrap();
                        let (p2, y2) =
                            self.eval_core_inner(td, words, u, y1, false, ops, max_dag);
                        (comp_fused_pieces(td, p1, p2), y2)
                    } else if pt.slot == 0 {
                        let p1 = FusedPiece::ZeroRay {
                            min_z: 0,
                            slope_sh: 0,
                        };
                        let p2 = piece_fused_cap_x0_pow(td, pt, 1);
                        let y = apply_fused_piece(td, p2, pt).unwrap();
                        (comp_fused_pieces(td, p1, p2), y)
                    } else {
                        let (pc_u, y_u) = self.eval_core_inner(
                            td,
                            words,
                            u,
                            DetLCBitPoint {
                                slot: pt.slot - 1,
                                frac: pt.frac,
                            },
                            false,
                            ops,
                            max_dag,
                        );
                        let p1 = lift_fused_piece(td, pc_u);
                        let y1 = DetLCBitPoint {
                            slot: y_u.slot + 1,
                            frac: y_u.frac,
                        };
                        let p2 = piece_fused_cap_x0_pow(td, y1, 1);
                        let y = apply_fused_piece(td, p2, y1).unwrap();
                        (comp_fused_pieces(td, p1, p2), y)
                    }
                } else if b {
                    let (pc_u, y_u) =
                        self.eval_core_inner(td, words, -u, pt, false, ops, max_dag);
                    let p2 = piece_fused_x0_pow(td, y_u, 1);
                    let y = apply_fused_piece(td, p2, y_u).unwrap();
                    (comp_fused_pieces(td, pc_u, p2), y)
                } else {
                    let p1 = piece_fused_x0_pow(td, pt, 1);
                    let y1 = apply_fused_piece(td, p1, pt).unwrap();
                    if y1.slot == 0 {
                        let p2 = FusedPiece::ZeroRay {
                            min_z: 0,
                            slope_sh: 0,
                        };
                        (comp_fused_pieces(td, p1, p2), y1)
                    } else {
                        let (pc_u, y_u) = self.eval_core_inner(
                            td,
                            words,
                            -u,
                            DetLCBitPoint {
                                slot: y1.slot - 1,
                                frac: y1.frac,
                            },
                            false,
                            ops,
                            max_dag,
                        );
                        let p2 = lift_fused_piece(td, pc_u);
                        let y = DetLCBitPoint {
                            slot: y_u.slot + 1,
                            frac: y_u.frac,
                        };
                        (comp_fused_pieces(td, p1, p2), y)
                    }
                }
            }
        };
        *max_dag = (*max_dag)
            .max(td.dag_size(y.frac))
            .max(FusedDetLCRangeTable::piece_dag_size(td, pc));
        self.h5.h4.base.cache_insert(td, k, pc, is_top_level);
        (pc, y)
    }

    /// Evaluate `words[k]` at arbitrary dyadic point `pt` using Highway #6 (`BandSLPSolver`).
    pub fn eval_point_online(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        k: i32,
        pt: DetLCBitPoint,
    ) -> (FusedPiece, DetLCBitPoint, u64, usize) {
        self.h5.h4.base.sync_sq_info(words);
        self.h5.h4.base.total_queries += 1;
        let prev_owner = td.set_active_owner(DETLC_OWNER_BIT);
        let mut ops = 0u64;
        let mut max_dag = 0usize;
        let (pc, y) = self.eval_core_inner(td, words, k, pt, true, &mut ops, &mut max_dag);
        self.h5.h4.base.total_fused_ops += ops;
        self.h5.h4.base.check_bit_rope_clean(td, y.frac);
        td.set_active_owner(prev_owner);
        (pc, y, ops, max_dag)
    }

    /// Direct `O(depth)` single-query multi-band routing on a high-band (`R > 1`) `BandNode` DAG
    /// without power iteration (for `OpenBoxLiftTowerDAG` single-query verification!).
    pub fn eval_high_band_single_query(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        k: i32,
        pt: DetLCBitPoint,
    ) -> Option<(FusedPiece, DetLCBitPoint, u64)> {
        self.h5.h4.base.sync_sq_info(words);
        let prev_owner = td.set_active_owner(DETLC_OWNER_BIT);
        let mut ops = 0u64;
        let mut max_dag = 0usize;
        let bf = self.get_band_form(td, words, k, true, &mut ops, &mut max_dag)?;
        let bn_id = bf.c?;
        let (pc1, pt1) = if bf.r_l.0 != 0 {
            self.eval_fg_rope(td, words, bf.r_l.0, pt, &mut ops, &mut max_dag)
        } else {
            (
                FusedPiece::Ray {
                    min_slot: 0,
                    shift: 0,
                },
                pt,
            )
        };
        let (pc2, pt2) =
            self.eval_band_node_shifted(td, words, bn_id, 0, pt1, &mut ops, &mut max_dag)?;
        let (pc3, y) = if bf.r_r.0 != 0 {
            self.eval_fg_rope(td, words, bf.r_r.0, pt2, &mut ops, &mut max_dag)
        } else {
            (
                FusedPiece::Ray {
                    min_slot: 0,
                    shift: 0,
                },
                pt2,
            )
        };
        let pm12 = comp_fused_pieces(td, pc1, pc2);
        let pc = comp_fused_pieces(td, pm12, pc3);
        td.set_active_owner(prev_owner);
        Some((pc, y, ops))
    }

    /// Exact `TopSign(g) = cmp(g(1), 1)` with dual `lift`-peeling + Highway #6 (`BandSLPSolver`)!
    pub fn eval_topsign_online(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        k: i32,
    ) -> FusedTopSignResult {
        self.h5.h4.base.sync_sq_info(words);
        self.h5.h4.base.total_queries += 1;
        let prev_owner = td.set_active_owner(DETLC_OWNER_BIT);
        let facs = self.h5.h4.base.peel_topsign_factors(words, k);
        if facs.is_empty() {
            self.h5.h4.base.total_fused_ops += 1;
            td.set_active_owner(prev_owner);
            return FusedTopSignResult {
                sgn: 0,
                pt: DetLCBitPoint::ONE,
                fused_ops: 1,
                max_trace_dag_nodes: 0,
            };
        }
        let mut cur_pt = DetLCBitPoint::ONE;
        let mut tot_ops = 0u64;
        let mut max_dag = 0usize;
        for f in facs {
            let (_, y) =
                self.eval_core_inner(td, words, f, cur_pt, true, &mut tot_ops, &mut max_dag);
            cur_pt = y;
        }
        self.h5.h4.base.total_fused_ops += tot_ops;
        self.h5.h4.base.check_bit_rope_clean(td, cur_pt.frac);
        td.set_active_owner(prev_owner);
        let sgn = if cur_pt.slot > 0 {
            1
        } else if cur_pt.frac == 0 {
            0
        } else {
            -1
        };
        FusedTopSignResult {
            sgn,
            pt: cur_pt,
            fused_ops: tot_ops,
            max_trace_dag_nodes: max_dag,
        }
    }

    /// Count unique `BandNode` IDs and total leaf bump occurrences in a `BandNode` DAG.
    pub fn band_node_dag_stats(&self, root_id: usize) -> (usize, u64, u32) {
        let mut seen: BTreeSet<usize> = BTreeSet::new();
        let mut memo: BTreeMap<usize, u64> = BTreeMap::new();
        fn rec(
            pool: &[BandNode],
            id: usize,
            seen: &mut BTreeSet<usize>,
            memo: &mut BTreeMap<usize, u64>,
        ) -> u64 {
            seen.insert(id);
            if let Some(&v) = memo.get(&id) {
                return v;
            }
            let c = match &pool[id].kind {
                BandKind::Base { .. } => 1,
                BandKind::Lift { sub, .. } => rec(pool, *sub, seen, memo),
                BandKind::Comp { children } => {
                    let mut s = 0u64;
                    for &(_, cid) in children {
                        s = s.saturating_add(rec(pool, cid, seen, memo));
                    }
                    s
                }
            };
            memo.insert(id, c);
            c
        }
        let leaves = rec(&self.band_pool, root_id, &mut seen, &mut memo);
        (seen.len(), leaves, self.band_pool[root_id].depth)
    }
}

// =============================================================================
// 4. Schedules & Closed-UTLC Highway #6 Runner + Exact Anatomy Dissector
// =============================================================================

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum H6Sched {
    Fifo,
    Lifo,
    Outer,
    Inner,
    SeFifo,
    SeDpn,
    SeDpnLnpa,
}

impl H6Sched {
    pub fn as_str(self) -> &'static str {
        match self {
            H6Sched::Fifo => "fifo",
            H6Sched::Lifo => "lifo",
            H6Sched::Outer => "outer",
            H6Sched::Inner => "inner",
            H6Sched::SeFifo => "se_fifo",
            H6Sched::SeDpn => "se_dpn",
            H6Sched::SeDpnLnpa => "se_dpn_lnpa",
        }
    }
}

#[inline]
fn redex_tier_h6(g: &S8Graph, i: u32, j: u32, sched: H6Sched) -> u8 {
    let a = g.nodes[&i].tag;
    let b = g.nodes[&j].tag;
    if a == S8Tag::Ep || b == S8Tag::En || (a == S8Tag::H && b == S8Tag::K) {
        return 0;
    }
    if a == S8Tag::L && b == S8Tag::A {
        return 1;
    }
    if a == S8Tag::H || b == S8Tag::K {
        return 2;
    }
    match sched {
        H6Sched::SeFifo => {
            if a == S8Tag::P && b == S8Tag::N {
                3
            } else if a == S8Tag::P && b == S8Tag::A {
                4
            } else {
                5
            }
        }
        H6Sched::SeDpnLnpa => {
            if a == S8Tag::L && b == S8Tag::N {
                3
            } else if a == S8Tag::P && b == S8Tag::A {
                4
            } else {
                5
            }
        }
        _ => {
            if a == S8Tag::P && b == S8Tag::A {
                3
            } else if a == S8Tag::L && b == S8Tag::N {
                4
            } else {
                5
            }
        }
    }
}

pub fn move_selected_to_front_h6(g: &mut S8Graph, sched: H6Sched) {
    if g.todo.len() <= 1 || sched == H6Sched::Fifo {
        return;
    }
    let idx = match sched {
        H6Sched::Fifo => 0,
        H6Sched::Lifo => g.todo.len() - 1,
        H6Sched::Outer => {
            let mut bi = 0usize;
            let mut bk = u32::MAX;
            for (k, &(i, j)) in g.todo.iter().enumerate() {
                let m = i.min(j);
                if m < bk {
                    bk = m;
                    bi = k;
                }
            }
            bi
        }
        H6Sched::Inner => {
            let mut bi = 0usize;
            let mut bk = 0u32;
            for (k, &(i, j)) in g.todo.iter().enumerate() {
                let m = i.max(j);
                if m >= bk {
                    bk = m;
                    bi = k;
                }
            }
            bi
        }
        H6Sched::SeFifo | H6Sched::SeDpn | H6Sched::SeDpnLnpa => {
            let mut bi = 0usize;
            let mut bt = 255u8;
            for (k, &(i, j)) in g.todo.iter().enumerate() {
                let t = redex_tier_h6(g, i, j, sched);
                if t < bt {
                    bt = t;
                    bi = k;
                    if t == 0 {
                        break;
                    }
                }
            }
            bi
        }
    };
    if idx != 0 {
        if let Some(pair) = g.todo.remove(idx) {
            g.todo.push_front(pair);
        }
    }
}

#[derive(Clone, Debug)]
pub struct Highway6AnatomyResult {
    pub name: String,
    pub sched: String,
    pub ast_size: usize,
    pub found_base: bool,
    pub step_discovered: u64,
    pub base_gate: i32,
    pub power: u64,
    pub z_unred: (i128, i128),
    pub z_fg_canon: (i128, i128),
    pub top_unred: (i128, i128),
    pub top_fg_canon: (i128, i128),
    pub canon_fgl: u64,
    pub res_l_fgl: u64,
    pub res_r_fgl: u64,
    pub band_dag_nodes: Option<usize>,
    pub band_leaf_bumps: Option<u64>,
    pub band_depth: Option<u32>,
}

/// Exact `69B6` Phase-1 algebraic anatomy dissector: inspects the first `CONJ_POW(power >= 4)`
/// base gate `F_0` under `BandSLPSolver`!
pub fn dissect_highway6_base_tower(
    name: &str,
    arena: &TermArena,
    root: TermId,
    sched: H6Sched,
    max_steps: u64,
) -> Highway6AnatomyResult {
    let ast_size = arena.ast_size(root);
    let mut g = S8Graph::compile_colors_order(arena, root);
    let mut td = TurboDetLC::new();
    let mut h6 = BandSLPSolver::new();

    for st in 0..max_steps {
        if g.todo.is_empty() {
            break;
        }
        move_selected_to_front_h6(&mut g, sched);
        let &(i_p, j_p) = g.todo.front().unwrap();
        let ni = g.nodes[&i_p];
        let nj = g.nodes[&j_p];
        let mut pn_is_ann = false;
        if ni.tag == S8Tag::P && nj.tag == S8Tag::N {
            let mw = g.mates[&(S8Loc::Nd(i_p), 0)].1;
            let wa_w = g.words.cat(ni.fw, mw);
            let g_w = g.words.cat(wa_w, -nj.fw);
            if let Some(pd) = h6.get_conj_pow_desc(&g.words.ops, g_w) {
                if pd.power >= 4 {
                    let bg = pd.base_g.abs();
                    let cf = h6.fg.canon(&g.words.ops, bg).0;
                    let z_unred = h6.h5.h4.base.z_aff(&g.words.ops, bg);
                    let top_unred = h6.h5.h4.base.top_aff(&g.words.ops, bg);
                    let z_fg_canon = h6.fg.z_of_node(cf);
                    let top_fg_canon = h6.fg.top_of_node(cf);
                    let canon_fgl = h6.fg.fg_len_u64(cf);
                    let mut ops = 0u64;
                    let mut md = 0usize;
                    let bf = h6.get_band_form(&mut td, &g.words.ops, bg, false, &mut ops, &mut md);
                    let (res_l_fgl, res_r_fgl, band_dag_nodes, band_leaf_bumps, band_depth) =
                        match bf {
                            Some(b) => {
                                let rl = h6.fg.fg_len_u64(b.r_l.0);
                                let rr = h6.fg.fg_len_u64(b.r_r.0);
                                match b.c {
                                    Some(cid) => {
                                        let (dn, lb, dp) = h6.band_node_dag_stats(cid);
                                        (rl, rr, Some(dn), Some(lb), Some(dp))
                                    }
                                    None => (rl, rr, None, None, None),
                                }
                            }
                            None => (0, 0, None, None, None),
                        };
                    return Highway6AnatomyResult {
                        name: name.to_string(),
                        sched: sched.as_str().to_string(),
                        ast_size,
                        found_base: true,
                        step_discovered: st,
                        base_gate: bg,
                        power: pd.power,
                        z_unred,
                        z_fg_canon,
                        top_unred,
                        top_fg_canon,
                        canon_fgl,
                        res_l_fgl,
                        res_r_fgl,
                        band_dag_nodes,
                        band_leaf_bumps,
                        band_depth,
                    };
                }
            }
            let res = h6.eval_topsign_online(&mut td, &g.words.ops, g_w);
            pn_is_ann = res.sgn == 0;
        }
        if g.fire_step(pn_is_ann, false).is_none() {
            break;
        }
    }

    Highway6AnatomyResult {
        name: name.to_string(),
        sched: sched.as_str().to_string(),
        ast_size,
        found_base: false,
        step_discovered: 0,
        base_gate: 0,
        power: 0,
        z_unred: (0, 0),
        z_fg_canon: (0, 0),
        top_unred: (0, 0),
        top_fg_canon: (0, 0),
        canon_fgl: 0,
        res_l_fgl: 0,
        res_r_fgl: 0,
        band_dag_nodes: None,
        band_leaf_bumps: None,
        band_depth: None,
    }
}

#[derive(Clone, Debug)]
pub struct Highway6CaseResult {
    pub name: String,
    pub sched: String,
    pub mode: String,
    pub ast_size: usize,
    pub steps: u64,
    pub halted: bool,
    pub pn_queries: u64,
    pub ann: u64,
    pub comm: u64,
    pub w_highway6: usize,
    pub w_fg: usize,
    pub argmax_w_h6: i32,
    pub ops_highway6: u64,
    pub wall_h6_ms: f64,
    pub fg_id_hits: u64,
    pub fg_eval_hits: u64,
    pub band_forms: u64,
    pub band_lift_nodes: u64,
    pub band_route_hits: u64,
    pub band_bypass_hits: u64,
    pub band_trav_hits: u64,
    pub slot_trav_hits: u64,
    pub steps_skipped: u64,
    pub w_flat: Option<usize>,
    pub ops_flat: Option<u64>,
    pub wall_flat_ms: Option<f64>,
    pub flat_steps_checked: u64,
    pub flat_parity_exact: Option<bool>,
    pub mismatches: u64,
    pub leaks: u64,
}

/// Runs a closed-UTLC term under Highway #6 (`BandSLPSolver`) using exact `colors.Net`
/// post-order compilation (`S8Graph::compile_colors_order`), optionally cross-checking lockstep
/// against exact flat `FusedDetLCRangeTable` for `flat_check_steps` steps (`0` mismatches!).
pub fn run_highway6_closed_utlc_case(
    name: &str,
    arena: &TermArena,
    root: TermId,
    sched: H6Sched,
    max_steps: u64,
    beta_free: bool,
    flat_check_steps: u64,
) -> Highway6CaseResult {
    assert!(
        arena.is_closed(root),
        "Open term in run_highway6_closed_utlc_case: {}",
        name
    );
    let ast_size = arena.ast_size(root);
    let mode = if beta_free { "BF" } else { "NB" }.to_string();

    let t_h6 = Instant::now();
    let mut g_h6 = S8Graph::compile_colors_order(arena, root);
    let mut td_h6 = TurboDetLC::new();
    let mut h6 = BandSLPSolver::new();
    let mut h6_signs: Vec<i8> = Vec::new();
    let mut h6_ops = 0u64;
    let mut pn_queries = 0u64;
    let mut ann = 0u64;
    let mut comm = 0u64;
    let mut mismatches = 0u64;
    let mut steps = 0u64;

    while !g_h6.todo.is_empty() && steps < max_steps {
        move_selected_to_front_h6(&mut g_h6, sched);
        let &(i_p, j_p) = g_h6.todo.front().unwrap();
        let ni = g_h6.nodes[&i_p];
        let nj = g_h6.nodes[&j_p];
        let mut pn_is_ann = false;
        let mut la_bit = false;

        if ni.tag == S8Tag::P && nj.tag == S8Tag::N {
            pn_queries += 1;
            let mw = g_h6.mates[&(S8Loc::Nd(i_p), 0)].1;
            let wa_w = g_h6.words.cat(ni.fw, mw);
            let g_w = g_h6.words.cat(wa_w, -nj.fw);
            let res = h6.eval_topsign_online(&mut td_h6, &g_h6.words.ops, g_w);
            h6_ops += res.fused_ops;
            h6_signs.push(res.sgn);
            if ni.orig != nj.orig && res.sgn == 0 {
                mismatches += 1;
            }
            pn_is_ann = res.sgn == 0;
            if pn_is_ann {
                ann += 1;
            } else {
                comm += 1;
            }
        } else if !beta_free && ni.tag == S8Tag::L && nj.tag == S8Tag::A {
            let w_la = g_h6.mates[&(S8Loc::Nd(i_p), 0)].1;
            let res = h6.eval_topsign_online(&mut td_h6, &g_h6.words.ops, w_la);
            h6_ops += res.fused_ops;
            la_bit = res.sgn <= 0;
            h6_signs.push(res.sgn + 10);
        }

        if g_h6.fire_step(pn_is_ann, la_bit).is_none() {
            break;
        }
        steps += 1;
    }
    let wall_h6_ms = t_h6.elapsed().as_secs_f64() * 1000.0;
    let halted = g_h6.todo.is_empty();
    let (w_highway6, argmax_w_h6) = h6.max_table_width();
    let w_fg = h6.max_fg_width();
    let mut leaks = h6.h5.h4.base.leaks + td_h6.bitwidth_overflows();

    let mut w_flat = None;
    let mut ops_flat = None;
    let mut wall_flat_ms = None;
    let mut flat_parity_exact = None;
    let mut flat_steps_checked = 0u64;

    if flat_check_steps > 0 {
        let target_fl = steps.min(flat_check_steps);
        let t_fl = Instant::now();
        let mut g_fl = S8Graph::compile_colors_order(arena, root);
        let mut td_fl = TurboDetLC::new();
        let mut fl = FusedDetLCRangeTable::new();
        let mut fl_signs: Vec<i8> = Vec::with_capacity(h6_signs.len());
        let mut fl_ops = 0u64;
        let mut st_fl = 0u64;

        while !g_fl.todo.is_empty() && st_fl < target_fl {
            move_selected_to_front_h6(&mut g_fl, sched);
            let &(i_p, j_p) = g_fl.todo.front().unwrap();
            let ni = g_fl.nodes[&i_p];
            let nj = g_fl.nodes[&j_p];
            let mut pn_is_ann = false;
            let mut la_bit = false;

            if ni.tag == S8Tag::P && nj.tag == S8Tag::N {
                let mw = g_fl.mates[&(S8Loc::Nd(i_p), 0)].1;
                let wa_w = g_fl.words.cat(ni.fw, mw);
                let g_w = g_fl.words.cat(wa_w, -nj.fw);
                let res = fl.eval_topsign_online(&mut td_fl, &g_fl.words.ops, g_w);
                fl_ops += res.fused_ops;
                fl_signs.push(res.sgn);
                pn_is_ann = res.sgn == 0;
            } else if !beta_free && ni.tag == S8Tag::L && nj.tag == S8Tag::A {
                let w_la = g_fl.mates[&(S8Loc::Nd(i_p), 0)].1;
                let res = fl.eval_topsign_online(&mut td_fl, &g_fl.words.ops, w_la);
                fl_ops += res.fused_ops;
                la_bit = res.sgn <= 0;
                fl_signs.push(res.sgn + 10);
            }

            if g_fl.fire_step(pn_is_ann, la_bit).is_none() {
                break;
            }
            st_fl += 1;
        }
        let fl_ms = t_fl.elapsed().as_secs_f64() * 1000.0;
        let cmp_n = fl_signs.len();
        let parity =
            st_fl == target_fl && cmp_n <= h6_signs.len() && fl_signs[..] == h6_signs[..cmp_n];
        if !parity {
            mismatches += 1;
        }
        leaks += fl.leaks + td_fl.bitwidth_overflows();
        w_flat = Some(fl.max_fused_width());
        ops_flat = Some(fl_ops);
        wall_flat_ms = Some(fl_ms);
        flat_parity_exact = Some(parity);
        flat_steps_checked = st_fl;
    }

    Highway6CaseResult {
        name: name.to_string(),
        sched: sched.as_str().to_string(),
        mode,
        ast_size,
        steps,
        halted,
        pn_queries,
        ann,
        comm,
        w_highway6,
        w_fg,
        argmax_w_h6,
        ops_highway6: h6_ops,
        wall_h6_ms,
        fg_id_hits: h6.h6_fg_id_hits,
        fg_eval_hits: h6.h6_fg_eval_hits,
        band_forms: h6.h6_band_forms,
        band_lift_nodes: h6.h6_band_lift_nodes,
        band_route_hits: h6.h6_band_route_hits,
        band_bypass_hits: h6.h6_band_bypass_hits,
        band_trav_hits: h6.h6_band_trav_hits,
        slot_trav_hits: h6.h6_slot_trav_hits,
        steps_skipped: h6.total_steps_skipped(),
        w_flat,
        ops_flat,
        wall_flat_ms,
        flat_steps_checked,
        flat_parity_exact,
        mismatches,
        leaks,
    }
}

// =============================================================================
// 5. Symbolic `OpenBoxLiftTowerDAG(k = 1..=50)` (`2^{50}` Lifted `R > 1` Bands in `< 1 ms`!)
// =============================================================================

#[derive(Clone, Debug)]
pub struct SymbolicOpenBoxTowerRow {
    pub k: u32,
    pub total_bands: u64,
    pub band_r_hi: u64,
    pub dag_gates: usize,
    pub w_highway6: usize,
    pub ops_highway6: u64,
    pub wall_h6_ms: f64,
    pub slot_trav_hits: u64,
    pub steps_skipped: u64,
    pub single_query_ops: u64,
    pub single_query_ok: bool,
    pub w_flat: Option<usize>,
    pub ops_flat: Option<u64>,
    pub wall_flat_ms: Option<f64>,
    pub exact_oracle_match: bool,
    pub mismatches: u64,
}

/// Exact safe-Rust mirror of `69B6`'s Lean `openBoxLiftTowerDAG k`:
/// - `bumpPos = lift(x_0 ; lift(X))` (`MultiBandSupported 1 3`, `¬ FixesGeOne`),
/// - `openBoxGate = lift(bumpPos)` (`MultiBandSupported 2 4`, `¬ FixesGeOne`),
/// - `C_0 = openBoxGate`, `C_{j+1} = C_j ; (X^{2^{j+1}} ; C_j ; x_0^{2^{j+1}})` (`2^k` lifted bands on `(2, 2 + 2·2^k]`),
/// - `step_k = C_k ; x_0^2`, `iter_k = step_k^{2^k}`!
/// Returns `(words, C_k, iter_k)`.
pub fn build_openbox_lift_tower_dag(k: u32) -> (Vec<WireOp>, i32, i32) {
    assert!(k >= 1 && k <= 52);
    let mut ops = vec![WireOp::Id, WireOp::X];
    let mut add = |op: WireOp| -> i32 {
        let id = ops.len() as i32;
        ops.push(op);
        id
    };
    let lift_x = add(WireOp::Lift(1));
    let x0_lx = add(WireOp::Cat(-1, lift_x));
    let bump_pos = add(WireOp::Lift(x0_lx));
    let open_box_gate = add(WireOp::Lift(bump_pos));

    let x0_2 = add(WireOp::Cat(-1, -1)); // x_0^2 = Raise0(2)
    let cap_x_2 = add(WireOp::Cat(1, 1)); // X^2

    let mut x0_pows = vec![x0_2];
    let mut cap_x_pows = vec![cap_x_2];
    for _ in 1..(k as usize) {
        let p0 = *x0_pows.last().unwrap();
        let px = *cap_x_pows.last().unwrap();
        x0_pows.push(add(WireOp::Cat(p0, p0)));
        cap_x_pows.push(add(WireOp::Cat(px, px)));
    }

    let mut comb = open_box_gate;
    for j in 0..(k as usize) {
        let c1 = add(WireOp::Cat(cap_x_pows[j], comb));
        let c2 = add(WireOp::Cat(c1, x0_pows[j]));
        comb = add(WireOp::Cat(comb, c2));
    }

    let mut iter = add(WireOp::Cat(comb, x0_2));
    for _ in 0..k {
        iter = add(WireOp::Cat(iter, iter));
    }
    (ops, comb, iter)
}

/// Evaluates symbolic `OpenBoxLiftTowerDAG(k)` (`k = 1..=50`, `2^{50} = 1,125,899,906,842,624`
/// lifted non-unit `R > 1` bands!) in `< 1 ms` with:
/// 1. Exact closed-form orbit oracle: `(3, "0") = 7/2 -> (3 + 2·2^k, 1^{2^k} ++ 0)`,
/// 2. Exact `O(depth)` single-query multi-band routing on `C_k` at mid-band `m = 2^{k-1}`
///    (`(3 + 2·m, "0") -> (3 + 2·m, "10")`), out-of-band `(1, "0") -> (1, "0")`, and high-ray `(2 + 2·2^k, "0")`,
/// 3. Exact flat `FusedDetLCRangeTable` lockstep parity for `k <= 8`!
pub fn run_symbolic_openbox_lift_tower_dag(
    k: u32,
    check_flat_if_le_8: bool,
) -> SymbolicOpenBoxTowerRow {
    let (words, comb_id, root_id) = build_openbox_lift_tower_dag(k);
    let n_bands = 1u64 << k;
    let band_r_hi = 2u64 + 2 * n_bands;
    let exp_slot = 3u64 + 2 * n_bands;

    let mut td = TurboDetLC::new();
    let mut h6 = BandSLPSolver::new();
    let half_frac = td.mk_run_u64(0, 1); // "0" -> val = 1/2, so (3, "0") = 7/2!
    let pt_in = DetLCBitPoint {
        slot: 3,
        frac: half_frac,
    };
    let t0 = Instant::now();
    let (_, y_h6, ops_h6, _) = h6.eval_point_online(&mut td, &words, root_id, pt_in);
    let wall_h6_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let (w_h6, _) = h6.max_table_width();

    let r1 = td.mk_run_u64(1, n_bands);
    let r0 = td.mk_run_u64(0, 1);
    let exp_frac = td.concat(r1, r0);
    let orbit_ok = y_h6.slot == exp_slot && y_h6.frac == exp_frac;

    // Single-query `O(depth)` multi-band routing check on `C_k` (Lean Witness 6!)
    let mid_band = 1u64 << (k - 1);
    let mid_slot = 3 + 2 * mid_band;
    let one_zero = {
        let a = td.mk_run_u64(1, 1);
        let b = td.mk_run_u64(0, 1);
        td.concat(a, b)
    };
    let sq_mid = h6.eval_high_band_single_query(
        &mut td,
        &words,
        comb_id,
        DetLCBitPoint {
            slot: mid_slot,
            frac: half_frac,
        },
    );
    let sq_low = h6.eval_high_band_single_query(
        &mut td,
        &words,
        comb_id,
        DetLCBitPoint {
            slot: 1,
            frac: half_frac,
        },
    );
    let sq_high = h6.eval_high_band_single_query(
        &mut td,
        &words,
        comb_id,
        DetLCBitPoint {
            slot: band_r_hi,
            frac: half_frac,
        },
    );
    let (single_query_ok, single_query_ops) = match (sq_mid, sq_low, sq_high) {
        (Some((_, ym, om)), Some((_, yl, _)), Some((_, yh, _))) => (
            ym.slot == mid_slot
                && ym.frac == one_zero
                && yl.slot == 1
                && yl.frac == half_frac
                && yh.slot == band_r_hi
                && yh.frac == half_frac,
            om,
        ),
        _ => (false, 0),
    };

    let mut mismatches = if orbit_ok && single_query_ok { 0 } else { 1 };
    let mut w_flat = None;
    let mut ops_flat = None;
    let mut wall_flat_ms = None;

    if check_flat_if_le_8 && k <= 8 {
        let tf = Instant::now();
        let mut tdf = TurboDetLC::new();
        let mut fl = FusedDetLCRangeTable::new();
        let f_in = tdf.mk_run_u64(0, 1);
        let (y_fl, fl_ops, _) = fl.eval_point_online(
            &mut tdf,
            &words,
            root_id,
            DetLCBitPoint {
                slot: 3,
                frac: f_in,
            },
        );
        let fl_ms = tf.elapsed().as_secs_f64() * 1000.0;
        let er1 = tdf.mk_run_u64(1, n_bands);
        let er0 = tdf.mk_run_u64(0, 1);
        let ef = tdf.concat(er1, er0);
        if y_fl.slot != exp_slot || y_fl.frac != ef {
            mismatches += 1;
        }
        w_flat = Some(fl.max_fused_width());
        ops_flat = Some(fl_ops);
        wall_flat_ms = Some(fl_ms);
    }

    SymbolicOpenBoxTowerRow {
        k,
        total_bands: n_bands,
        band_r_hi,
        dag_gates: words.len(),
        w_highway6: w_h6,
        ops_highway6: ops_h6,
        wall_h6_ms,
        slot_trav_hits: h6.h6_slot_trav_hits,
        steps_skipped: h6.total_steps_skipped(),
        single_query_ops,
        single_query_ok,
        w_flat,
        ops_flat,
        wall_flat_ms,
        exact_oracle_match: orbit_ok && single_query_ok && mismatches == 0,
        mismatches,
    }
}
