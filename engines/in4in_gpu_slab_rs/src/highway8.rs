//! Sprint 71 — Track 71F1 (`in4in_gpu_slab_rs v0.9.5`):
//! **HIGHWAY #8 (Multi-Slot Compact-Window `[s_lo, s_hi]` `BandSLP` + `69G3` `O(log rem)`
//! `FixedGermJump` + Budget-Dovetailed `DualViewH8` `P0_R1 || M0` + `PR #10` Causal Birth-Slot
//! Screen Diagnostics)**
//!
//! 100% Safe (`#![forbid(unsafe_code)]`), ZERO external dependencies, ZERO randomness, ZERO hashing,
//! `+0B` GPU/ASIC POD bloat!
//!
//! Directly fuses four Sprint 69–71 breakthroughs into Safe Rust:
//! 1. **Multi-Slot Compact-Window `[s_lo, s_hi]` `BandSLP` (`SlotBandNode` — `71B1`)**:
//!    Generalizes Highway #6's `(0, 1]`-only `BandNode` to arbitrary compact windows
//!    `[s_lo, s_hi] ⊆ [0, d_max + 1]` across all 7 composable constructors (`AtomicSlot`,
//!    `LiftSlot`, `ShiftSlot`, `PowSlot`, `CompSlot`, `ConjSlot`, and unbounded `ResidualBand`
//!    with **ZERO `cost <= 48` cliff**!), with:
//!    - `ExactFGMultiStore` supporting exact `lift(u) ; lift(v) = lift(u ; v)` homomorphism fusion,
//!    - `O(1)` disjoint-slot commutation & single-slot dispatch (`s_hi1 <= s_lo2`),
//!    - Lifted push-through `lift(M_0) ; LiftSlot(s, sub) = LiftSlot(s, M_0 ; sub)` for slot-`s` combs,
//!    - Generalized `m`-ary conjugated power unwinding (`C_2, C_3, C_5, ..., C_m`),
//!    - Localized multi-slot overlap memoization (`band_eval_cache`, strictly counted in `W_{H8}`!),
//!    - Lifted slot-`s` canonical DAG-memoized orbit traversal crushing `Slot1TrapDAG(k = 1..=50)`
//!      (`2^{50}` slot-1 pieces strictly inside `[1, 2)` in `< 1 ms`, `W_{H8} <= 2`!).
//! 2. **Exact `O(log rem)` `FixedGermJump` (`69G3`)**:
//!    Collapses `rem`-fold iterates of self-mapping contracting `Cell`s (`p1` prefix of `p2` ->
//!    `repeat_rope(delta, rem)`), expanding uniform `Cell`s (`p2` prefix of `p1`), `ZeroRay`s,
//!    and positive/negative `Ray`s in `O(log rem)` — curing `ContractCell(2^{30})`, `ZeroRay(65536)`,
//!    and `dpn_f9_v9`!
//! 3. **Budget-Dovetailed `DualViewH8` (`P0_R1 || M0` — `70C1` + `70I1` + `71B1`)**:
//!    Runs `70C1`'s `O(1)` metadata-only `P0_R1` free-end collapse (`φ(a) == 0 || R_ub(w) <= 1`,
//!    `0` `PotBandOK` violations) alongside unclamped `M0` with doubling budget-dovetailed quanta
//!    (`<= 2 * min(cost_p0r1, cost_raw)`) and `0`-mismatch parity — simultaneously curing BOTH
//!    `70I1` Weapon 14 Breaker Class I (`w14_xover_se_dpn_3593`, `w14_xover_fifo_3611`) AND
//!    Breaker Class II (`w14_xover_se_dpn_2943`, `w14_xover_fifo_3321`)!
//! 4. **`PR #10` Causal Birth-Slot Screen Diagnostics (`Pr10ScreenTracker`)**:
//!    Non-intrusive, zero-violation diagnostic classifier tagging every live `PN` query (and the
//!    peak-query step!) as `passive` / `no-pair` / `distinct` / `unresolved` alongside exact
//!    tracking cost (`screen_ops`, `max_cuts_len`, `max_records_len`) and raw `W_{H8}`!

use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

use crate::benchmarks::term_lam_depth;
use crate::bigint::FlatLen;
use crate::det_lc::{
    apply_fused_piece, comp_fused_pieces, lift_fused_piece, normalize_fused_piece,
    piece_fused_cap_x0_pow, piece_fused_x0_pow, zero_ray_to_cell, DetLCBitPoint,
    FusedDetLCRangeTable, FusedPiece, GateIntervalTree, S8Graph, S8Loc, S8Port, S8Tag, TurboDetLC,
    WireOp, DETLC_KIND_BLK, DETLC_KIND_RUN, DETLC_KIND_SYM, DETLC_OWNER_BIT,
};
use crate::highway4::{
    i128_to_i64_safe, i128_to_u64_safe, z_comp, z_pow, ConjPowDesc, SymbolicCombSolver,
};
use crate::highway5::{PieceSLPSolver, SlpKind};
use crate::highway6::{move_selected_to_front_h6, top_comp, top_pow, H6Sched};
use crate::potential_band::{is_free_end_port, try_p0_r1_collapse_wire, word_band_bound};
use crate::term::{TermArena, TermId, TermNode};

// =============================================================================
// 1. Exact Multi-Slot Free-Group Store with `lift(u) ; lift(v) = lift(u ; v)` Fusion
// =============================================================================

/// Zero-randomness `TurboDetLC` free-group canonicalizer over `{±X, ±lift(u)}` upgraded for
/// Highway #8 with:
/// - Exact `z_node`, `top_node`, `cost_node` associative monoids,
/// - **Exact `lift` homomorphism fusion**: `lift(u) ; lift(v) -> lift(u ; v)` in `fg_concat`,
///   collapsing nested slot-1+ cancellations (`lift(a;b) ; lift(b⁻¹;c) = lift(a;c)`)!
pub struct ExactFGMultiStore {
    pub td: TurboDetLC,
    z_node: Vec<(i128, i128)>,
    top_node: Vec<(i128, i128)>,
    cost_node: Vec<u32>,
    sym_top: BTreeMap<u32, (i128, i128)>,
    sym_cost: BTreeMap<u32, u32>,
    lift_atoms: BTreeMap<u32, u32>,         // inner_fwd -> even positive sym (>= 4)
    sym_to_lift: BTreeMap<u32, (u32, u32)>, // even sym -> (inner_fwd, inner_inv)
    sym_to_lift_wid: BTreeMap<u32, i32>,    // even sym -> inner_wid
    next_lift_idx: u32,
    memo: BTreeMap<i32, (u32, u32)>,
    pub lift_fusions: u64,
}

impl Default for ExactFGMultiStore {
    fn default() -> Self {
        Self::new()
    }
}

impl ExactFGMultiStore {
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
            lift_fusions: 0,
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

    #[inline(always)]
    pub fn fg_inv(a: (u32, u32)) -> (u32, u32) {
        (a.1, a.0)
    }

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

    /// Unwrap a single lift symbol `sym >= 4` into its `(inner_fwd, inner_inv)` pair!
    #[inline]
    pub fn unwrap_lift_sym(&self, sym: u32) -> Option<(u32, u32)> {
        if sym < 4 {
            return None;
        }
        if sym % 2 == 0 {
            self.sym_to_lift.get(&sym).copied()
        } else {
            self.sym_to_lift.get(&(sym - 1)).map(|&(f, i)| (i, f))
        }
    }

    /// If `m` is a single pure `lift(u)` atom (length 1, `sym >= 4`), return `Some(u)`!
    #[inline]
    pub fn as_single_lift(&self, m: (u32, u32)) -> Option<(u32, u32)> {
        if m.0 == 0 || !self.td.length(m.0).is_one() {
            return None;
        }
        let s = self.td.first_sym(m.0);
        self.unwrap_lift_sym(s)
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
        if let Some(&s_inv) = self.lift_atoms.get(&inner.1) {
            return (
                self.td.mk_run_u64(s_inv + 1, 1),
                self.td.mk_run_u64(s_inv, 1),
            );
        }
        let s = self.lift_sym_pair(inner, inner_wid);
        (self.td.mk_run_u64(s, 1), self.td.mk_run_u64(s + 1, 1))
    }

    /// Exact free-group reduced concatenation with **exact `lift(u) ; lift(v) = lift(u ; v)`
    /// homomorphism fusion**!
    pub fn fg_concat(&mut self, a: (u32, u32), b: (u32, u32)) -> (u32, u32) {
        self.fg_concat_depth(a, b, 0)
    }

    fn fg_concat_depth(&mut self, a: (u32, u32), b: (u32, u32), depth: u8) -> (u32, u32) {
        let (af, ai) = a;
        let (bf, bi) = b;
        if af == 0 {
            return b;
        }
        if bf == 0 {
            return a;
        }
        let (c, _) = self.td.lcp_with_hops(ai, bf);
        let la = self.td.length(af);
        let lb = self.td.length(bf);
        let (af2, ai2) = if c.is_zero() {
            (af, ai)
        } else if c < la {
            (self.td.prefix(af, la.sub_ref(&c)), self.td.suffix(ai, c))
        } else {
            (0, 0)
        };
        let (bf2, bi2) = if c.is_zero() {
            (bf, bi)
        } else if c < lb {
            (self.td.suffix(bf, c), self.td.prefix(bi, lb.sub_ref(&c)))
        } else {
            (0, 0)
        };
        if af2 == 0 {
            return (bf2, bi2);
        }
        if bf2 == 0 {
            return (af2, ai2);
        }

        // Exact cancellation-preserving `lift(u) ; lift(v) = lift(u ; v)` homomorphism fusion:
        // Fuse adjacent lift atoms iff they actually cancel (`lcp(u_inv, v_fwd) > 0`) OR both
        // are tiny (`cost <= 12`). Never fuse large non-cancelling lifted DAGs, preserving
        // `sym_to_lift_wid` so `eval_core_inner` can run `BandSLP` / `ConjPow` on sub-gates!
        if depth < 12 {
            let ls = self.td.last_sym(af2);
            let fs = self.td.first_sym(bf2);
            if ls >= 4
                && fs >= 4
                && self.td.last_cnt(af2).is_one()
                && self.td.first_cnt(bf2).is_one()
            {
                if let (Some(u_in), Some(v_in)) =
                    (self.unwrap_lift_sym(ls), self.unwrap_lift_sym(fs))
                {
                    let lu = self.fg_len_u64(u_in.0);
                    let lv = self.fg_len_u64(v_in.0);
                    let (inner_c, _) = self.td.lcp_with_hops(u_in.1, v_in.0);
                    let cu = self.cost_of_node(u_in.0);
                    let cv = self.cost_of_node(v_in.0);
                    // Strictly cancellation-driven AND `wid`-preserving lift fusion:
                    // Fuse `lift(u) ; lift(v) -> lift(u ; v)` iff `u_inv` and `v_fwd` actually
                    // cancel (`inner_c > 0`) AND neither side is a huge `cost > 32` `BandSLP`
                    // DAG (whose `sym_to_lift_wid` handle must be preserved for `eval_core_inner`!).
                    let should_fuse = !inner_c.is_zero()
                        && cu <= 32
                        && cv <= 32
                        && lu.saturating_add(lv) <= 4096;
                    if should_fuse {
                        let la2 = self.td.length(af2);
                        let lb2 = self.td.length(bf2);
                        let one = FlatLen::from_u64(1);
                        let a_head = if la2 > one {
                            (
                                self.td.prefix(af2, la2.sub_ref(&one)),
                                self.td.suffix(ai2, one),
                            )
                        } else {
                            (0, 0)
                        };
                        let b_tail = if lb2 > one {
                            (
                                self.td.suffix(bf2, one),
                                self.td.prefix(bi2, lb2.sub_ref(&one)),
                            )
                        } else {
                            (0, 0)
                        };
                        let uv = self.fg_concat_depth(u_in, v_in, depth + 1);
                        self.lift_fusions += 1;
                        if uv.0 == 0 {
                            return self.fg_concat_depth(a_head, b_tail, depth + 1);
                        }
                        let l_uv = self.fg_lift(uv, 0);
                        let left_m = self.fg_concat_depth(a_head, l_uv, depth + 1);
                        return self.fg_concat_depth(left_m, b_tail, depth + 1);
                    }
                }
            }
        }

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
// 2. Full 7-Constructor Multi-Slot `[s_lo, s_hi]` `SlotBandNode` Algebra (`71B1`)
// =============================================================================

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum SlotBandKey {
    Atomic(u32),
    Lift(u64, usize),
    Shift(i64, usize),
    Pow(u64, usize),
    Comp(Vec<(u64, usize)>),
    Conj(u32, usize),
    Residual(u32, usize, u32),
}

/// All 7 composable Highway #8 Multi-Slot Compact-Window Band-Algebra constructors (`71B1`):
/// `AtomicSlot`, `LiftSlot`, `ShiftSlot`, `PowSlot`, `CompSlot`, `ConjSlot`, and unbounded `ResidualBand`!
#[derive(Clone, Debug)]
pub enum SlotBandKind {
    AtomicSlot { gate: i32 },
    LiftSlot { lift_s: u64, sub: usize },
    ShiftSlot { delta: i64, sub: usize },
    PowSlot { exp: u64, sub: usize },
    CompSlot { children: Vec<(u64, usize)> },
    ConjSlot { m: (u32, u32), sub: usize },
    ResidualBand { r_l: (u32, u32), core: usize, r_r: (u32, u32) },
}

/// 100% sound multi-slot compact-window node supported strictly inside `[s_lo, s_hi]`:
/// - `∀ slot < s_lo, eval(slot, frac) = (slot, frac)`,
/// - `∀ slot >= s_hi, eval(slot, frac) = (slot, frac)`,
/// - When `s_lo == 0 && s_hi == 1`: tight dyadic support `[z_lo, z_hi]` inside `(0, 1]`.
#[derive(Clone, Debug)]
pub struct SlotBandNode {
    pub kind: SlotBandKind,
    pub nid: usize,
    pub s_lo: u64,
    pub s_hi: u64,
    pub z_lo: u64,
    pub z_hi: u64,
    pub disjoint: bool,
    pub depth: u32,
}

impl SlotBandNode {
    #[inline(always)]
    pub const fn is_unit(&self) -> bool {
        self.s_lo == 0 && self.s_hi == 1
    }

    #[inline(always)]
    pub const fn is_slot_disjoint(&self, other: &Self) -> bool {
        self.s_hi <= other.s_lo || other.s_hi <= self.s_lo
    }
}

/// Open-residual normal form `G = R_L ; C ; R_R` with ZERO `cost <= 48` cliff!
#[derive(Copy, Clone, Debug)]
pub struct SlotBandForm {
    pub r_l: (u32, u32),
    pub c: Option<usize>,
    pub r_r: (u32, u32),
}

#[derive(Copy, Clone, Debug)]
struct BandTravEntry8 {
    t_c: u64,
    min_zi_rel: i128,
    min_zm_rel: i128,
    pc_rel: FusedPiece,
}

#[derive(Copy, Clone, Debug)]
struct SlotTravEntry8 {
    t_c: u64,
    min_si_rel: i128,
    min_sm_rel: i128,
    pc_rel: FusedPiece,
}

// =============================================================================
// 3. Exact `O(log rem)` `FixedGermJump` (`69G3`)
// =============================================================================

#[inline]
fn strip_prefix_padded_td(td: &mut TurboDetLC, u: u32, pref: u32) -> Option<u32> {
    if pref == 0 {
        return Some(u);
    }
    if u == 0 {
        return if td.is_all_ones(pref) { Some(0) } else { None };
    }
    if td.first_sym(u) != td.first_sym(pref) {
        return None;
    }
    let (l, _) = td.lcp_with_hops(u, pref);
    let lp = td.length(pref);
    if l == lp {
        return Some(td.suffix(u, lp));
    }
    let lu = td.length(u);
    if l == lu {
        let rem = td.suffix(pref, lu);
        return if td.is_all_ones(rem) { Some(0) } else { None };
    }
    None
}

/// **Exact `69G3` `O(log rem)` `FixedGermJump`**:
/// Given a single-step exact piece `pc1` covering `cur_pt` and remaining iteration count `rem >= 2`,
/// collapses up to `rem` iterations in `O(log rem)` across ALL FOUR exact self-mapping germ types:
/// 1. `ZeroRay { min_z, slope_sh }` (both `slope_sh <= 0` and `slope_sh > 0`),
/// 2. `Ray { min_slot, shift }` (both `shift >= 0` AND negative `shift < 0` down to `min_slot`!),
/// 3. Identity `Cell` (`s1 == s2 && p1 == p2`),
/// 4. **Contracting `Cell`** (`p1` prefix of `p2` -> `repeat_rope_u64(delta, rem)` in `O(log rem)`!)
///    AND **Expanding Uniform `Cell`** (`p2` prefix of `p1`, uniform `delta` run)!
/// Returns `Some((pc_jumped, y_jumped, steps_used, is_cell_jump))`.
pub fn try_fixed_germ_jump(
    td: &mut TurboDetLC,
    pc1: FusedPiece,
    cur_pt: DetLCBitPoint,
    rem: u64,
) -> Option<(FusedPiece, DetLCBitPoint, u64, bool)> {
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
                return Some((pc_jmp, y_j, rem, false));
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
                        return Some((pc_jmp, y_j, t_skip, false));
                    }
                }
            }
            None
        }
        FusedPiece::Ray { min_slot, shift } if cur_pt.slot >= min_slot => {
            if shift >= 0 {
                let nsh = i128_to_i64_safe((shift as i128) * (rem as i128))?;
                let new_s = i128_to_u64_safe((cur_pt.slot as i128) + (nsh as i128))?;
                let pc_jmp = FusedPiece::Ray {
                    min_slot,
                    shift: nsh,
                };
                return Some((
                    pc_jmp,
                    DetLCBitPoint {
                        slot: new_s,
                        frac: cur_pt.frac,
                    },
                    rem,
                    false,
                ));
            } else {
                let m = (-shift) as u64;
                let t_skip = rem.min(((cur_pt.slot - min_slot) / m) + 1);
                if t_skip >= 2 {
                    let step_m = (t_skip - 1).checked_mul(m)?;
                    let tot_m = t_skip.checked_mul(m)?;
                    let tot_i64 = i64::try_from(tot_m).ok()?;
                    let new_min = min_slot.checked_add(step_m)?;
                    let new_slot = cur_pt.slot.checked_sub(tot_m)?;
                    let pc_jmp = FusedPiece::Ray {
                        min_slot: new_min,
                        shift: -tot_i64,
                    };
                    return Some((
                        pc_jmp,
                        DetLCBitPoint {
                            slot: new_slot,
                            frac: cur_pt.frac,
                        },
                        t_skip,
                        false,
                    ));
                }
            }
            None
        }
        FusedPiece::Cell { s1, p1, s2, p2 } if s1 == s2 && cur_pt.slot == s1 => {
            if p1 == p2 {
                return Some((pc1, cur_pt, rem, true));
            }
            let l1 = td.length(p1);
            let l2 = td.length(p2);
            // Contracting cell: `p1` is a prefix of `p2` -> `p2_j = p1 ++ delta^rem` in `O(log rem)`!
            if l1 < l2 {
                let is_pref = l1.is_zero() || td.lcp_with_hops(p1, p2).0 == l1;
                if is_pref {
                    let delta = if !l1.is_zero() { td.suffix(p2, l1) } else { p2 };
                    let dp = td.repeat_rope_u64(delta, rem);
                    let p2_j = td.concat(p1, dp);
                    let pc_jmp = normalize_fused_piece(
                        td,
                        FusedPiece::Cell {
                            s1,
                            p1,
                            s2: s1,
                            p2: p2_j,
                        },
                    );
                    if let Some(y_j) = apply_fused_piece(td, pc_jmp, cur_pt) {
                        return Some((pc_jmp, y_j, rem, true));
                    }
                }
            } else if l2 < l1 {
                // Expanding uniform cell: `p2` is a prefix of `p1`, and `delta = p1[l2..]` is a uniform run!
                let is_pref = l2.is_zero() || td.lcp_with_hops(p1, p2).0 == l2;
                if is_pref {
                    let delta = if !l2.is_zero() { td.suffix(p1, l2) } else { p1 };
                    let dl = td.length(delta);
                    if delta != 0 && td.first_cnt(delta) == dl && dl.fits_u64() {
                        let sym = td.first_sym(delta);
                        let d_cnt = dl.as_u64();
                        if d_cnt > 0 {
                            if let Some(tail) = strip_prefix_padded_td(td, cur_pt.frac, p2) {
                                let t_skip = if sym == 1 {
                                    if tail == 0 {
                                        rem
                                    } else if td.first_sym(tail) == 1 {
                                        let fc = td.first_cnt(tail);
                                        if fc.fits_u64() {
                                            rem.min(fc.as_u64() / d_cnt)
                                        } else {
                                            rem
                                        }
                                    } else {
                                        0
                                    }
                                } else if tail != 0 && td.first_sym(tail) == 0 {
                                    let fc = td.first_cnt(tail);
                                    if fc.fits_u64() {
                                        rem.min(fc.as_u64() / d_cnt)
                                    } else {
                                        rem
                                    }
                                } else {
                                    0
                                };
                                if t_skip >= 2 {
                                    let rlen = d_cnt.checked_mul(t_skip)?;
                                    let run = td.mk_run_u64(sym, rlen);
                                    let p1_j = td.concat(p2, run);
                                    let pc_jmp = normalize_fused_piece(
                                        td,
                                        FusedPiece::Cell {
                                            s1,
                                            p1: p1_j,
                                            s2: s1,
                                            p2,
                                        },
                                    );
                                    if let Some(y_j) = apply_fused_piece(td, pc_jmp, cur_pt) {
                                        return Some((pc_jmp, y_j, t_skip, true));
                                    }
                                }
                            }
                        }
                    }
                }
            }
            None
        }
        _ => None,
    }
}

// =============================================================================
// 4. HIGHWAY #8 SOLVER (`Highway8Solver` — Multi-Slot `[s_lo, s_hi]` `BandSLP`)
// =============================================================================

/// **HIGHWAY #8**: Multi-Slot Compact-Window `[s_lo, s_hi]` `BandSLP` Solver with
/// `ExactFGMultiStore` (`lift` fusion), all 7 `SlotBandNode` constructors (`ZERO` `cost <= 48` cliff!),
/// `O(1)` disjoint-slot dispatch, `m`-ary `ConjPow` unwinding, localized multi-slot memoization,
/// `FixedGermJump`, and clean per-query op-budgeting for lockstep `DualViewH8` (`P0_R1 || M0`)!
pub struct Highway8Solver {
    pub h5: PieceSLPSolver,
    pub fg: ExactFGMultiStore,
    slot_pool: Vec<SlotBandNode>,
    slot_intern: BTreeMap<SlotBandKey, usize>,
    slot_inv_memo: BTreeMap<usize, usize>,
    bf_memo: BTreeMap<i32, Option<SlotBandForm>>,
    bf_high_memo: BTreeMap<i32, Option<SlotBandForm>>,
    bf_analyzing: BTreeSet<u32>,
    multislot_base_memo: BTreeMap<i32, Option<(u64, u64)>>,
    fg_cache: BTreeMap<u32, GateIntervalTree>,
    band_eval_cache: BTreeMap<usize, GateIntervalTree>,
    band_trav_cache: BTreeMap<(usize, u64, i64, i64), Vec<BandTravEntry8>>,
    slot_trav_cache: BTreeMap<(usize, u64, i64, i64), Vec<SlotTravEntry8>>,
    pow_memo8: BTreeMap<i32, Option<ConjPowDesc>>,
    raw_len_memo8: Vec<u64>,
    in_cert: bool,
    rec_depth: u32,
    // Budget control for dovetailed DualViewH8
    op_budget: u64,
    query_ops: u64,
    budget_hit: bool,
    // Highway #8 telemetry
    pub h8_fg_id_hits: u64,
    pub h8_fg_eval_hits: u64,
    pub h8_slot_forms: u64,
    pub h8_lift_slot_nodes: u64,
    pub h8_shift_slot_nodes: u64,
    pub h8_conj_slot_nodes: u64,
    pub h8_residual_cliff_saves: u64,
    pub h8_disjoint_slot_skips: u64,
    pub h8_band_route_hits: u64,
    pub h8_band_memo_hits: u64,
    pub h8_band_trav_hits: u64,
    pub h8_slot_trav_hits: u64,
    pub h8_cell_germ_jumps: u64,
    pub h8_mpow_hits: u64,
    pub h8_steps_skipped: u64,
}

impl Default for Highway8Solver {
    fn default() -> Self {
        Self::new()
    }
}

impl Highway8Solver {
    pub fn new() -> Self {
        Self {
            h5: PieceSLPSolver::new(),
            fg: ExactFGMultiStore::new(),
            slot_pool: Vec::new(),
            slot_intern: BTreeMap::new(),
            slot_inv_memo: BTreeMap::new(),
            bf_memo: BTreeMap::new(),
            bf_high_memo: BTreeMap::new(),
            bf_analyzing: BTreeSet::new(),
            multislot_base_memo: BTreeMap::new(),
            fg_cache: BTreeMap::new(),
            band_eval_cache: BTreeMap::new(),
            band_trav_cache: BTreeMap::new(),
            slot_trav_cache: BTreeMap::new(),
            pow_memo8: BTreeMap::new(),
            raw_len_memo8: Vec::new(),
            in_cert: false,
            rec_depth: 0,
            op_budget: u64::MAX,
            query_ops: 0,
            budget_hit: false,
            h8_fg_id_hits: 0,
            h8_fg_eval_hits: 0,
            h8_slot_forms: 0,
            h8_lift_slot_nodes: 0,
            h8_shift_slot_nodes: 0,
            h8_conj_slot_nodes: 0,
            h8_residual_cliff_saves: 0,
            h8_disjoint_slot_skips: 0,
            h8_band_route_hits: 0,
            h8_band_memo_hits: 0,
            h8_band_trav_hits: 0,
            h8_slot_trav_hits: 0,
            h8_cell_germ_jumps: 0,
            h8_mpow_hits: 0,
            h8_steps_skipped: 0,
        }
    }

    pub fn max_table_width(&self) -> (usize, i32) {
        self.h5.max_table_width()
    }

    pub fn max_fg_width(&self) -> usize {
        self.fg_cache.values().map(|t| t.len()).max().unwrap_or(0)
    }

    pub fn max_be_width(&self) -> usize {
        self.band_eval_cache
            .values()
            .map(|t| t.len())
            .max()
            .unwrap_or(0)
    }

    /// Strict honest Highway #8 peak width `W_{H8} = max(W_table, W_fg, W_be)`!
    pub fn max_h8_width(&self) -> usize {
        let (wt, _) = self.max_table_width();
        wt.max(self.max_fg_width()).max(self.max_be_width())
    }

    pub fn total_steps_skipped(&self) -> u64 {
        self.h8_steps_skipped
            .saturating_add(self.h5.total_steps_skipped())
    }

    #[inline(always)]
    fn tick_budget(&mut self) -> bool {
        self.query_ops += 1;
        if self.query_ops > self.op_budget || self.rec_depth > 900 {
            self.budget_hit = true;
            true
        } else {
            false
        }
    }

    #[inline]
    fn raw_word_len(&mut self, words: &[WireOp], g: i32) -> u64 {
        let n = words.len();
        if self.raw_len_memo8.len() < n {
            let start = self.raw_len_memo8.len();
            self.raw_len_memo8.resize(n, 0);
            for i in start..n {
                self.raw_len_memo8[i] = match words[i] {
                    WireOp::Id => 0,
                    WireOp::X => 1,
                    WireOp::Raise0(m) => m,
                    WireOp::Lift(u) => self.raw_len_memo8[u.unsigned_abs() as usize].saturating_add(1),
                    WireOp::Bridge(u, _) => self.raw_len_memo8[u.unsigned_abs() as usize].saturating_add(2),
                    WireOp::Cat(u, v) => {
                        let lu = self.raw_len_memo8[u.unsigned_abs() as usize];
                        let lv = self.raw_len_memo8[v.unsigned_abs() as usize];
                        lu.saturating_add(lv)
                    }
                };
            }
        }
        self.raw_len_memo8[g.unsigned_abs() as usize]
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
    // A. All 7 `SlotBandNode` Constructors & Exact Inversion
    // -------------------------------------------------------------------------

    fn mk_atomic_slot(
        &mut self,
        words: &[WireOp],
        gate: i32,
        s_lo: u64,
        s_hi: u64,
        z_lo: u64,
        z_hi: u64,
    ) -> usize {
        let cf = self.fg.canon(words, gate).0;
        let key = SlotBandKey::Atomic(cf);
        if let Some(&nid) = self.slot_intern.get(&key) {
            return nid;
        }
        let nid = self.slot_pool.len();
        self.slot_pool.push(SlotBandNode {
            kind: SlotBandKind::AtomicSlot { gate },
            nid,
            s_lo,
            s_hi,
            z_lo,
            z_hi,
            disjoint: true,
            depth: 0,
        });
        self.slot_intern.insert(key, nid);
        nid
    }

    fn mk_lift_slot(&mut self, s: u64, node_id: usize) -> usize {
        if s == 0 {
            return node_id;
        }
        let (s_tot, sub) = match self.slot_pool[node_id].kind {
            SlotBandKind::LiftSlot { lift_s, sub } => (s.saturating_add(lift_s), sub),
            _ => (s, node_id),
        };
        let key = SlotBandKey::Lift(s_tot, sub);
        if let Some(&nid) = self.slot_intern.get(&key) {
            return nid;
        }
        let sub_n = &self.slot_pool[sub];
        let nid = self.slot_pool.len();
        let node = SlotBandNode {
            kind: SlotBandKind::LiftSlot { lift_s: s_tot, sub },
            nid,
            s_lo: sub_n.s_lo.saturating_add(s_tot),
            s_hi: sub_n.s_hi.saturating_add(s_tot),
            z_lo: 0,
            z_hi: 0,
            disjoint: sub_n.disjoint,
            depth: sub_n.depth + 1,
        };
        self.slot_pool.push(node);
        self.slot_intern.insert(key, nid);
        self.h8_lift_slot_nodes += 1;
        nid
    }

    fn mk_shift_slot(&mut self, d: i64, node_id: usize) -> Option<usize> {
        if d == 0 {
            return Some(node_id);
        }
        if let SlotBandKind::LiftSlot { lift_s, sub } = self.slot_pool[node_id].kind {
            let s_new = (lift_s as i128) + (d as i128);
            if s_new < 0 {
                return None;
            }
            let s_u = i128_to_u64_safe(s_new)?;
            return Some(if s_u == 0 {
                sub
            } else {
                self.mk_lift_slot(s_u, sub)
            });
        }
        if d > 0 {
            return Some(self.mk_lift_slot(d as u64, node_id));
        }
        let cur = &self.slot_pool[node_id];
        let ns_lo = (cur.s_lo as i128) + (d as i128);
        let ns_hi = (cur.s_hi as i128) + (d as i128);
        if ns_lo < 1 || ns_hi <= ns_lo {
            return None;
        }
        let key = SlotBandKey::Shift(d, node_id);
        if let Some(&nid) = self.slot_intern.get(&key) {
            return Some(nid);
        }
        let nid = self.slot_pool.len();
        let node = SlotBandNode {
            kind: SlotBandKind::ShiftSlot {
                delta: d,
                sub: node_id,
            },
            nid,
            s_lo: ns_lo as u64,
            s_hi: ns_hi as u64,
            z_lo: 0,
            z_hi: 0,
            disjoint: cur.disjoint,
            depth: cur.depth + 1,
        };
        self.slot_pool.push(node);
        self.slot_intern.insert(key, nid);
        self.h8_shift_slot_nodes += 1;
        Some(nid)
    }

    pub fn mk_pow_slot(&mut self, exp: u64, sub: usize) -> usize {
        if exp == 1 {
            return sub;
        }
        let key = SlotBandKey::Pow(exp, sub);
        if let Some(&nid) = self.slot_intern.get(&key) {
            return nid;
        }
        let sn = &self.slot_pool[sub];
        let nid = self.slot_pool.len();
        let node = SlotBandNode {
            kind: SlotBandKind::PowSlot { exp, sub },
            nid,
            s_lo: sn.s_lo,
            s_hi: sn.s_hi,
            z_lo: sn.z_lo,
            z_hi: sn.z_hi,
            disjoint: sn.disjoint,
            depth: sn.depth + 1,
        };
        self.slot_pool.push(node);
        self.slot_intern.insert(key, nid);
        nid
    }

    fn check_comp_disjoint(&self, flat: &[(u64, usize)]) -> bool {
        if flat.len() <= 1 {
            return true;
        }
        // Unit-slot `z`-interval disjointness
        if flat.iter().all(|&(_, ch)| self.slot_pool[ch].is_unit()) {
            let mut ivs: Vec<(u64, u64)> = flat
                .iter()
                .map(|&(c, ch)| {
                    (
                        c.saturating_add(self.slot_pool[ch].z_lo),
                        c.saturating_add(self.slot_pool[ch].z_hi),
                    )
                })
                .collect();
            ivs.sort_unstable();
            return ivs.windows(2).all(|w| w[0].1 <= w[1].0);
        }
        // Multi-slot `[s_lo, s_hi]` interval disjointness (`71B1` Theorem 2C!)
        let mut sivs: Vec<(u64, u64)> = flat
            .iter()
            .map(|&(_, ch)| (self.slot_pool[ch].s_lo, self.slot_pool[ch].s_hi))
            .collect();
        sivs.sort_unstable();
        sivs.windows(2).all(|w| w[0].1 <= w[1].0)
    }

    fn mk_comp_slot(&mut self, raw_children: &[(u64, usize)]) -> usize {
        let mut flat: Vec<(u64, usize)> = Vec::with_capacity(raw_children.len());
        for &(c, ch_id) in raw_children {
            if let SlotBandKind::CompSlot { ref children } = self.slot_pool[ch_id].kind {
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
        let key = SlotBandKey::Comp(flat.clone());
        if let Some(&nid) = self.slot_intern.get(&key) {
            return nid;
        }
        let mut s_lo = u64::MAX;
        let mut s_hi = 0u64;
        let mut max_dep = 0u32;
        for &(_, ch_id) in &flat {
            let ch = &self.slot_pool[ch_id];
            s_lo = s_lo.min(ch.s_lo);
            s_hi = s_hi.max(ch.s_hi);
            max_dep = max_dep.max(ch.depth);
        }
        let (z_lo, z_hi) = if s_lo == 0 && s_hi == 1 {
            let mut zl = u64::MAX;
            let mut zh = 0u64;
            for &(c, ch_id) in &flat {
                let ch = &self.slot_pool[ch_id];
                zl = zl.min(c.saturating_add(ch.z_lo));
                zh = zh.max(c.saturating_add(ch.z_hi));
            }
            (zl, zh)
        } else {
            (0, 0)
        };
        let disjoint = self.check_comp_disjoint(&flat);
        let nid = self.slot_pool.len();
        self.slot_pool.push(SlotBandNode {
            kind: SlotBandKind::CompSlot { children: flat },
            nid,
            s_lo,
            s_hi,
            z_lo,
            z_hi,
            disjoint,
            depth: 1 + max_dep,
        });
        self.slot_intern.insert(key, nid);
        nid
    }

    /// `71B1` Theorem 2B (`ConjSlot` exact monotone endpoint projection):
    /// `M ; sub ; M⁻¹` supported strictly on `[M⁻¹(lo), M⁻¹(hi)]`!
    fn mk_conj_slot(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        mut m: (u32, u32),
        mut sub: usize,
        ops: &mut u64,
        max_dag: &mut usize,
    ) -> Option<usize> {
        if m.0 == 0 {
            return Some(sub);
        }
        while let SlotBandKind::ConjSlot { m: m0, sub: inner } = self.slot_pool[sub].kind {
            m = self.fg.fg_concat(m, m0);
            sub = inner;
            if m.0 == 0 {
                return Some(sub);
            }
        }
        let key = SlotBandKey::Conj(m.0, sub);
        if let Some(&nid) = self.slot_intern.get(&key) {
            return Some(nid);
        }
        let bn = self.slot_pool[sub].clone();
        let (pt_lo, pt_hi) = if bn.is_unit() {
            let plo = if bn.z_hi > 0 {
                td.mk_run_u64(0, bn.z_hi)
            } else {
                0
            };
            let phi = if bn.z_lo > 0 {
                td.mk_run_u64(0, bn.z_lo)
            } else {
                0
            };
            (
                DetLCBitPoint { slot: 0, frac: plo },
                DetLCBitPoint { slot: 0, frac: phi },
            )
        } else if bn.s_lo >= 1 {
            (
                DetLCBitPoint {
                    slot: bn.s_lo - 1,
                    frac: 0,
                },
                DetLCBitPoint {
                    slot: bn.s_hi - 1,
                    frac: 0,
                },
            )
        } else {
            return None;
        };
        let prev_a = self.h5.h4.in_analysis;
        let prev_c = self.in_cert;
        self.h5.h4.in_analysis = false;
        self.in_cert = true;
        let (_, y_lo) = self.eval_fg_rope(td, words, m.1, pt_lo, ops, max_dag);
        let (_, y_hi) = self.eval_fg_rope(td, words, m.1, pt_hi, ops, max_dag);
        self.h5.h4.in_analysis = prev_a;
        self.in_cert = prev_c;
        if self.budget_hit {
            return None;
        }

        let (s_lo_n, s_hi_n, z_lo_n, z_hi_n) = if y_hi.slot == 0 {
            let zlo = SymbolicCombSolver::z_count(td, y_hi.frac)?;
            let z0l = SymbolicCombSolver::z_count(td, y_lo.frac)?;
            let zhi = if y_lo.frac == 0 || td.is_all_zeros(y_lo.frac) {
                z0l
            } else {
                z0l.saturating_add(1)
            };
            if zlo >= zhi {
                return None;
            }
            (0, 1, zlo, zhi)
        } else if y_lo.slot >= 1 || (y_lo.slot == 0 && y_lo.frac == 0) {
            let slo = if y_lo.frac == 0 {
                y_lo.slot + 1
            } else {
                y_lo.slot
            };
            let shi = y_hi.slot + 1;
            if slo >= shi {
                return None;
            }
            (slo, shi, 0, 0)
        } else {
            // Seam-straddling across `[0, s_hi]` -> compact window `[0, y_hi.slot + 1]`!
            let shi = y_hi.slot + 1;
            if shi > 32 {
                return None;
            }
            (0, shi, 0, 0)
        };
        let nid = self.slot_pool.len();
        self.slot_pool.push(SlotBandNode {
            kind: SlotBandKind::ConjSlot { m, sub },
            nid,
            s_lo: s_lo_n,
            s_hi: s_hi_n,
            z_lo: z_lo_n,
            z_hi: z_hi_n,
            disjoint: bn.disjoint,
            depth: bn.depth + 1,
        });
        self.slot_intern.insert(key, nid);
        self.h8_conj_slot_nodes += 1;
        Some(nid)
    }

    pub fn mk_residual_band(&mut self, r_l: (u32, u32), core: usize, r_r: (u32, u32)) -> usize {
        if r_l.0 == 0 && r_r.0 == 0 {
            return core;
        }
        let key = SlotBandKey::Residual(r_l.0, core, r_r.0);
        if let Some(&nid) = self.slot_intern.get(&key) {
            return nid;
        }
        let cn = &self.slot_pool[core];
        let nid = self.slot_pool.len();
        self.slot_pool.push(SlotBandNode {
            kind: SlotBandKind::ResidualBand { r_l, core, r_r },
            nid,
            s_lo: 0,
            s_hi: u64::MAX,
            z_lo: 0,
            z_hi: 0,
            disjoint: false,
            depth: cn.depth + 1,
        });
        self.slot_intern.insert(key, nid);
        nid
    }

    fn invert_slot_node(&mut self, words: &[WireOp], node_id: usize) -> usize {
        if let Some(&hit) = self.slot_inv_memo.get(&node_id) {
            return hit;
        }
        let bn = self.slot_pool[node_id].clone();
        let inv = match bn.kind {
            SlotBandKind::AtomicSlot { gate } => {
                self.mk_atomic_slot(words, -gate, bn.s_lo, bn.s_hi, bn.z_lo, bn.z_hi)
            }
            SlotBandKind::LiftSlot { lift_s, sub } => {
                let isub = self.invert_slot_node(words, sub);
                self.mk_lift_slot(lift_s, isub)
            }
            SlotBandKind::ShiftSlot { delta, sub } => {
                let isub = self.invert_slot_node(words, sub);
                self.mk_shift_slot(delta, isub).unwrap_or(isub)
            }
            SlotBandKind::PowSlot { exp, sub } => {
                let isub = self.invert_slot_node(words, sub);
                self.mk_pow_slot(exp, isub)
            }
            SlotBandKind::ConjSlot { m, sub } => {
                let isub = self.invert_slot_node(words, sub);
                let key = SlotBandKey::Conj(m.0, isub);
                if let Some(&id) = self.slot_intern.get(&key) {
                    id
                } else {
                    let id = self.slot_pool.len();
                    self.slot_pool.push(SlotBandNode {
                        kind: SlotBandKind::ConjSlot { m, sub: isub },
                        nid: id,
                        s_lo: bn.s_lo,
                        s_hi: bn.s_hi,
                        z_lo: bn.z_lo,
                        z_hi: bn.z_hi,
                        disjoint: bn.disjoint,
                        depth: bn.depth,
                    });
                    self.slot_intern.insert(key, id);
                    id
                }
            }
            SlotBandKind::CompSlot { children } => {
                let mut inv_ch = Vec::with_capacity(children.len());
                for &(c, ch_id) in children.iter().rev() {
                    inv_ch.push((c, self.invert_slot_node(words, ch_id)));
                }
                self.mk_comp_slot(&inv_ch)
            }
            SlotBandKind::ResidualBand { r_l, core, r_r } => {
                let icore = self.invert_slot_node(words, core);
                self.mk_residual_band(
                    ExactFGMultiStore::fg_inv(r_r),
                    icore,
                    ExactFGMultiStore::fg_inv(r_l),
                )
            }
        };
        self.slot_inv_memo.insert(node_id, inv);
        self.slot_inv_memo.insert(inv, node_id);
        inv
    }

    fn invert_band_form(&mut self, words: &[WireOp], bf: SlotBandForm) -> SlotBandForm {
        SlotBandForm {
            r_l: ExactFGMultiStore::fg_inv(bf.r_r),
            c: bf.c.map(|cid| self.invert_slot_node(words, cid)),
            r_r: ExactFGMultiStore::fg_inv(bf.r_l),
        }
    }

    // -------------------------------------------------------------------------
    // B. Multi-Slot Push-Through Laws (Unit `z_lo`, High-Slot `ShiftSlot`,
    //    **NEW Lifted `lift(u)` Push-Through**, & Extended `ConjSlot`)
    // -------------------------------------------------------------------------

    fn can_push_right_fast(&mut self, m: (u32, u32), c_id: usize) -> Option<usize> {
        if m.0 == 0 {
            return Some(c_id);
        }
        let is_unit = self.slot_pool[c_id].is_unit();
        let s_lo = self.slot_pool[c_id].s_lo;
        let z_lo = self.slot_pool[c_id].z_lo;
        if is_unit {
            let (a_inv, p_inv) = self.fg.z_of_node(m.1);
            if a_inv <= 0 && (z_lo as i128).saturating_add(p_inv) >= 0 {
                let c_sh = i128_to_u64_safe(-a_inv)?;
                return Some(if c_sh == 0 {
                    c_id
                } else {
                    self.mk_comp_slot(&[(c_sh, c_id)])
                });
            }
        } else if s_lo >= 1 {
            // Law 1: Pure infinity shift `r_inv <= s_lo` -> `ShiftSlot(d_inv)`!
            let (d_inv, r_inv) = self.fg.top_of_node(m.1);
            if r_inv <= (s_lo as i128) && (s_lo as i128).saturating_add(d_inv) >= 1 {
                if let Some(d_i64) = i128_to_i64_safe(d_inv) {
                    if let Some(shifted) = self.mk_shift_slot(d_i64, c_id) {
                        return Some(shifted);
                    }
                }
            }
            // Law 2 (Highway #8 Slot-1+ Push-Through!):
            // If `m = lift(u)` AND `c_id = LiftSlot(s >= 1, sub)`:
            // `lift(u) ; LiftSlot(s, sub) = LiftSlot(1, u ; LiftSlot(s-1, sub))`!
            if let SlotBandKind::LiftSlot { lift_s, sub } = self.slot_pool[c_id].kind {
                if lift_s >= 1 {
                    if let Some(u_in) = self.fg.as_single_lift(m) {
                        let down = if lift_s == 1 {
                            sub
                        } else {
                            self.mk_lift_slot(lift_s - 1, sub)
                        };
                        if let Some(pushed) = self.can_push_right_fast(u_in, down) {
                            return Some(self.mk_lift_slot(1, pushed));
                        }
                    }
                }
            }
        }
        None
    }

    fn can_push_left_fast(&mut self, c_id: usize, m: (u32, u32)) -> Option<usize> {
        if m.0 == 0 {
            return Some(c_id);
        }
        let is_unit = self.slot_pool[c_id].is_unit();
        let s_lo = self.slot_pool[c_id].s_lo;
        let z_lo = self.slot_pool[c_id].z_lo;
        if is_unit {
            let (a_fwd, p_fwd) = self.fg.z_of_node(m.0);
            if a_fwd <= 0 && (z_lo as i128).saturating_add(p_fwd) >= 0 {
                let c_sh = i128_to_u64_safe(-a_fwd)?;
                return Some(if c_sh == 0 {
                    c_id
                } else {
                    self.mk_comp_slot(&[(c_sh, c_id)])
                });
            }
        } else if s_lo >= 1 {
            let (d_fwd, r_fwd) = self.fg.top_of_node(m.0);
            if r_fwd <= (s_lo as i128) && (s_lo as i128).saturating_add(d_fwd) >= 1 {
                if let Some(d_i64) = i128_to_i64_safe(d_fwd) {
                    if let Some(shifted) = self.mk_shift_slot(d_i64, c_id) {
                        return Some(shifted);
                    }
                }
            }
            if let SlotBandKind::LiftSlot { lift_s, sub } = self.slot_pool[c_id].kind {
                if lift_s >= 1 {
                    if let Some(u_in) = self.fg.as_single_lift(m) {
                        let down = if lift_s == 1 {
                            sub
                        } else {
                            self.mk_lift_slot(lift_s - 1, sub)
                        };
                        if let Some(pushed) = self.can_push_left_fast(down, u_in) {
                            return Some(self.mk_lift_slot(1, pushed));
                        }
                    }
                }
            }
        }
        None
    }

    fn can_push_right_ex(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        m: (u32, u32),
        c_id: usize,
        depth: u8,
        ops: &mut u64,
        max_dag: &mut usize,
    ) -> Option<usize> {
        if let Some(f) = self.can_push_right_fast(m, c_id) {
            return Some(f);
        }
        if self.in_cert
            || depth > 2
            || m.0 == 0
            || self.fg.fg_len_u64(m.0) > 24
            || self.fg.cost_of_node(m.0) > 24
            || self.slot_pool[c_id].depth > 3
            || self.slot_pool[c_id]
                .z_hi
                .saturating_sub(self.slot_pool[c_id].z_lo)
                > 16
        {
            return None;
        }
        let bn = self.slot_pool[c_id].clone();
        if let SlotBandKind::CompSlot { children } = bn.kind {
            if children.len() <= 8 {
                let (a_inv, p_inv) = self.fg.z_of_node(m.1);
                let mut nch = Vec::with_capacity(children.len());
                for (cj, chj) in children {
                    if self.slot_pool[chj].is_unit()
                        && a_inv <= 0
                        && (cj as i128)
                            .saturating_add(self.slot_pool[chj].z_lo as i128)
                            .saturating_add(p_inv)
                            >= 0
                    {
                        let nsh = i128_to_u64_safe((cj as i128) - a_inv)?;
                        nch.push((nsh, chj));
                        continue;
                    }
                    let ch_eff = if cj > 0 {
                        if !self.slot_pool[chj].is_unit() {
                            return None;
                        }
                        let sm = (
                            self.fg.td.mk_run_u64(ExactFGMultiStore::SYM_X_NEG, cj),
                            self.fg.td.mk_run_u64(ExactFGMultiStore::SYM_X_POS, cj),
                        );
                        self.mk_conj_slot(td, words, sm, chj, ops, max_dag)?
                    } else {
                        chj
                    };
                    let p = self.can_push_right_ex(td, words, m, ch_eff, depth + 1, ops, max_dag)?;
                    nch.push((0, p));
                }
                return Some(self.mk_comp_slot(&nch));
            }
            return None;
        }
        if self.fg.z_of_node(m.1).0 <= 0 || self.fg.top_of_node(m.0).0 == 0 {
            return self.mk_conj_slot(td, words, m, c_id, ops, max_dag);
        }
        None
    }

    fn can_push_left_ex(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        c_id: usize,
        m: (u32, u32),
        depth: u8,
        ops: &mut u64,
        max_dag: &mut usize,
    ) -> Option<usize> {
        if let Some(f) = self.can_push_left_fast(c_id, m) {
            return Some(f);
        }
        if self.in_cert
            || depth > 2
            || m.0 == 0
            || self.fg.fg_len_u64(m.0) > 24
            || self.fg.cost_of_node(m.0) > 24
            || self.slot_pool[c_id].depth > 3
            || self.slot_pool[c_id]
                .z_hi
                .saturating_sub(self.slot_pool[c_id].z_lo)
                > 16
        {
            return None;
        }
        let bn = self.slot_pool[c_id].clone();
        if let SlotBandKind::CompSlot { children } = bn.kind {
            if children.len() <= 8 {
                let (a_fwd, p_fwd) = self.fg.z_of_node(m.0);
                let mut nch = Vec::with_capacity(children.len());
                for (cj, chj) in children {
                    if self.slot_pool[chj].is_unit()
                        && a_fwd <= 0
                        && (cj as i128)
                            .saturating_add(self.slot_pool[chj].z_lo as i128)
                            .saturating_add(p_fwd)
                            >= 0
                    {
                        let nsh = i128_to_u64_safe((cj as i128) - a_fwd)?;
                        nch.push((nsh, chj));
                        continue;
                    }
                    let ch_eff = if cj > 0 {
                        if !self.slot_pool[chj].is_unit() {
                            return None;
                        }
                        let sm = (
                            self.fg.td.mk_run_u64(ExactFGMultiStore::SYM_X_NEG, cj),
                            self.fg.td.mk_run_u64(ExactFGMultiStore::SYM_X_POS, cj),
                        );
                        self.mk_conj_slot(td, words, sm, chj, ops, max_dag)?
                    } else {
                        chj
                    };
                    let p = self.can_push_left_ex(td, words, ch_eff, m, depth + 1, ops, max_dag)?;
                    nch.push((0, p));
                }
                return Some(self.mk_comp_slot(&nch));
            }
            return None;
        }
        if self.fg.z_of_node(m.0).0 <= 0 || self.fg.top_of_node(m.0).0 == 0 {
            let mi = ExactFGMultiStore::fg_inv(m);
            return self.mk_conj_slot(td, words, mi, c_id, ops, max_dag);
        }
        None
    }

    fn normalize_band_form(&mut self, bf: SlotBandForm) -> SlotBandForm {
        let Some(cid) = bf.c else {
            if bf.r_r.0 == 0 {
                return bf;
            }
            return SlotBandForm {
                r_l: self.fg.fg_concat(bf.r_l, bf.r_r),
                c: None,
                r_r: (0, 0),
            };
        };
        if bf.r_l.0 != 0 {
            if let Some(c2) = self.can_push_right_fast(bf.r_l, cid) {
                return SlotBandForm {
                    r_l: (0, 0),
                    c: Some(c2),
                    r_r: self.fg.fg_concat(bf.r_l, bf.r_r),
                };
            }
        }
        if bf.r_r.0 != 0 {
            if let Some(c1) = self.can_push_left_fast(cid, bf.r_r) {
                return SlotBandForm {
                    r_l: self.fg.fg_concat(bf.r_l, bf.r_r),
                    c: Some(c1),
                    r_r: (0, 0),
                };
            }
        }
        bf
    }

    fn compose_band_forms(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        b1: SlotBandForm,
        b2: SlotBandForm,
        ops: &mut u64,
        max_dag: &mut usize,
    ) -> Option<SlotBandForm> {
        let Some(c1_id) = b1.c else {
            let r1 = self.fg.fg_concat(b1.r_l, b1.r_r);
            let rl = self.fg.fg_concat(r1, b2.r_l);
            return Some(self.normalize_band_form(SlotBandForm {
                r_l: rl,
                c: b2.c,
                r_r: b2.r_r,
            }));
        };
        let Some(c2_id) = b2.c else {
            let r2 = self.fg.fg_concat(b2.r_l, b2.r_r);
            let rr = self.fg.fg_concat(b1.r_r, r2);
            return Some(self.normalize_band_form(SlotBandForm {
                r_l: b1.r_l,
                c: b1.c,
                r_r: rr,
            }));
        };

        let m = self.fg.fg_concat(b1.r_r, b2.r_l);
        // Rule 1: Exact middle cancellation `M == 1`
        if m.0 == 0 {
            let comp = self.mk_comp_slot(&[(0, c1_id), (0, c2_id)]);
            return Some(self.normalize_band_form(SlotBandForm {
                r_l: b1.r_l,
                c: Some(comp),
                r_r: b2.r_r,
            }));
        }
        // Rule 2: Push `M` right past `b2.C`
        if let Some(c2p) = self.can_push_right_fast(m, c2_id) {
            let comp = self.mk_comp_slot(&[(0, c1_id), (0, c2p)]);
            let rr = self.fg.fg_concat(m, b2.r_r);
            return Some(self.normalize_band_form(SlotBandForm {
                r_l: b1.r_l,
                c: Some(comp),
                r_r: rr,
            }));
        }
        // Rule 3: Push `M` left past `b1.C`
        if let Some(c1p) = self.can_push_left_fast(c1_id, m) {
            let comp = self.mk_comp_slot(&[(0, c1p), (0, c2_id)]);
            let rl = self.fg.fg_concat(b1.r_l, m);
            return Some(self.normalize_band_form(SlotBandForm {
                r_l: rl,
                c: Some(comp),
                r_r: b2.r_r,
            }));
        }
        // Rule 4: Free-group cancellation split at `(b1.R_R, b2.R_L)` boundary
        let (c_lcp, _) = self.fg.td.lcp_with_hops(b1.r_r.1, b2.r_l.0);
        let la = self.fg.td.length(b1.r_r.0);
        let lb = self.fg.td.length(b2.r_l.0);
        let m1 = if c_lcp < la {
            (
                self.fg.td.prefix(b1.r_r.0, la.sub_ref(&c_lcp)),
                self.fg.td.suffix(b1.r_r.1, c_lcp),
            )
        } else {
            (0, 0)
        };
        let m2 = if c_lcp < lb {
            (
                self.fg.td.suffix(b2.r_l.0, c_lcp),
                self.fg.td.prefix(b2.r_l.1, lb.sub_ref(&c_lcp)),
            )
        } else {
            (0, 0)
        };
        if let (Some(c1s), Some(c2s)) = (
            self.can_push_left_fast(c1_id, m1),
            self.can_push_right_fast(m2, c2_id),
        ) {
            let comp = self.mk_comp_slot(&[(0, c1s), (0, c2s)]);
            let rl = self.fg.fg_concat(b1.r_l, m1);
            let rr = self.fg.fg_concat(m2, b2.r_r);
            return Some(self.normalize_band_form(SlotBandForm {
                r_l: rl,
                c: Some(comp),
                r_r: rr,
            }));
        }
        // Rule 5: Outer-conjugate boundary split
        let len_m = self.fg.td.length(m.0);
        let (c1, _) = self.fg.td.lcp_with_hops(b1.r_l.1, m.0);
        let (c2, _) = self.fg.td.lcp_with_hops(m.1, b2.r_r.0);
        if !c1.is_zero() && !c2.is_zero() && c1.add_ref(&c2) == len_m {
            let p1 = (
                self.fg.td.prefix(m.0, c1),
                self.fg.td.suffix(m.1, len_m.sub_ref(&c1)),
            );
            let p2 = (self.fg.td.suffix(m.0, c1), self.fg.td.prefix(m.1, c2));
            if let (Some(c1b), Some(c2b)) = (
                self.can_push_left_fast(c1_id, p1),
                self.can_push_right_fast(p2, c2_id),
            ) {
                let comp = self.mk_comp_slot(&[(0, c1b), (0, c2b)]);
                let rl = self.fg.fg_concat(b1.r_l, p1);
                let rr = self.fg.fg_concat(p2, b2.r_r);
                return Some(self.normalize_band_form(SlotBandForm {
                    r_l: rl,
                    c: Some(comp),
                    r_r: rr,
                }));
            }
        }
        // Rule 6 (Highway #8 `ConjSlot` seam-crossing fallback!):
        let a_inv = self.fg.z_of_node(m.1).0;
        let a_fwd = self.fg.z_of_node(m.0).0;
        let try_right_first = a_inv <= a_fwd;
        for step in 0..2 {
            let do_right = (step == 0) == try_right_first;
            if do_right {
                if let Some(c2p) =
                    self.can_push_right_ex(td, words, m, c2_id, 0, ops, max_dag)
                {
                    let comp = self.mk_comp_slot(&[(0, c1_id), (0, c2p)]);
                    let rr = self.fg.fg_concat(m, b2.r_r);
                    return Some(self.normalize_band_form(SlotBandForm {
                        r_l: b1.r_l,
                        c: Some(comp),
                        r_r: rr,
                    }));
                }
            } else if let Some(c1p) =
                self.can_push_left_ex(td, words, c1_id, m, 0, ops, max_dag)
            {
                let comp = self.mk_comp_slot(&[(0, c1p), (0, c2_id)]);
                let rl = self.fg.fg_concat(b1.r_l, m);
                return Some(self.normalize_band_form(SlotBandForm {
                    r_l: rl,
                    c: Some(comp),
                    r_r: b2.r_r,
                }));
            }
        }
        None
    }

    /// Generalized multi-slot `[s_lo, s_hi]` compact-window verifier (`s_lo >= 1, s_hi <= 16, dt == 0`),
    /// capturing slot-1 `[1, 2)` bumps AND arbitrary multi-slot `[s_lo, s_hi]` base bumps!
    fn verify_base_multislot_support(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        g: i32,
        ops: &mut u64,
        max_dag: &mut usize,
    ) -> Option<(u64, u64)> {
        if let Some(&hit) = self.multislot_base_memo.get(&g) {
            return hit;
        }
        let cf = self.fg.canon(words, g).0;
        if cf == 0 {
            self.multislot_base_memo.insert(g, None);
            return None;
        }
        let (ag, pg) = self.fg.z_of_node(cf);
        let (dt, rt) = self.fg.top_of_node(cf);
        if ag != 0 || pg < 0 || dt != 0 || rt < 2 || rt > 16 {
            self.multislot_base_memo.insert(g, None);
            return None;
        }
        let s_hi = rt as u64;
        let prev_flag = self.h5.h4.in_analysis;
        self.h5.h4.in_analysis = true;
        let mut s_lo = 1u64;
        for s in 1..s_hi {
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
        let res = if s_lo < s_hi { Some((s_lo, s_hi)) } else { None };
        self.multislot_base_memo.insert(g, res);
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
    ) -> Option<SlotBandForm> {
        if self.budget_hit || self.rec_depth > 750 {
            return None;
        }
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
        self.rec_depth += 1;

        let result = (|| -> Option<SlotBandForm> {
            let op = words[g_abs as usize];
            if matches!(op, WireOp::Id) {
                return Some(SlotBandForm {
                    r_l: (0, 0),
                    c: None,
                    r_r: (0, 0),
                });
            }

            // Fast structural `Lift` / `Cat` recursion for symbolic towers (`raw_len > 100M`)
            // OR `Slot1TrapDAG(k = 50)` (`Lift(C_50)`) without ever materializing `2^{50}` ropes!
            if allow_high_base || self.raw_word_len(words, g) > 100_000_000 {
                match op {
                    WireOp::Lift(u0) => {
                        let u = if g < 0 { -u0 } else { u0 };
                        if let Some(bu) =
                            self.get_band_form(td, words, u, allow_high_base, ops, max_dag)
                        {
                            if let Some(c_u) = bu.c {
                                let l_rl = self.fg.fg_lift(bu.r_l, 0);
                                let l_c = self.mk_lift_slot(1, c_u);
                                let l_rr = self.fg.fg_lift(bu.r_r, 0);
                                self.h8_slot_forms += 1;
                                return Some(self.normalize_band_form(SlotBandForm {
                                    r_l: l_rl,
                                    c: Some(l_c),
                                    r_r: l_rr,
                                }));
                            }
                        }
                    }
                    WireOp::Cat(u0, v0) => {
                        let (u, v) = if g < 0 { (-v0, -u0) } else { (u0, v0) };
                        let bu = self.get_band_form(td, words, u, allow_high_base, ops, max_dag);
                        let bv = self.get_band_form(td, words, v, allow_high_base, ops, max_dag);
                        if let (Some(bu_v), Some(bv_v)) = (bu, bv) {
                            if let Some(res) =
                                self.compose_band_forms(td, words, bu_v, bv_v, ops, max_dag)
                            {
                                if res.c.is_some() {
                                    self.h8_slot_forms += 1;
                                    return Some(res);
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }

            let cf = self.fg.canon(words, g);
            if cf.0 == 0 {
                return Some(SlotBandForm {
                    r_l: (0, 0),
                    c: None,
                    r_r: (0, 0),
                });
            }
            if matches!(op, WireOp::X | WireOp::Raise0(_)) {
                return Some(SlotBandForm {
                    r_l: cf,
                    c: None,
                    r_r: (0, 0),
                });
            }

            let fgl = self.fg.fg_len_u64(cf.0);
            let (ag, pg) = self.fg.z_of_node(cf.0);
            let (dt, rt) = self.fg.top_of_node(cf.0);

            // 1. Unit-slot `(0, 1]` primitive atomic bump
            if ag == 0 && pg < 0 && dt == 0 && fgl <= 36 && (-pg) <= 10 && rt >= 0 && rt <= 24 {
                if let Some((zlo, zhi)) =
                    self.h5.h4.verify_base_unit_support(td, words, g, ops, max_dag)
                {
                    let bn = self.mk_atomic_slot(words, g, 0, 1, zlo, zhi);
                    self.h8_slot_forms += 1;
                    return Some(SlotBandForm {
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
                            let l_c = self.mk_lift_slot(1, c_u);
                            let l_rr = self.fg.fg_lift(bu.r_r, 0);
                            self.h8_slot_forms += 1;
                            return Some(self.normalize_band_form(SlotBandForm {
                                r_l: l_rl,
                                c: Some(l_c),
                                r_r: l_rr,
                            }));
                        }
                    }
                    // High-band primitive atomic bump (e.g. `bumpPos = lift(x_0 ; lift(X))` in
                    // `OpenBoxLiftTowerDAG` when `allow_high_base == true`); regular slot-1+ combs
                    // (`Slot1TrapDAG`, `w14_2943`) are ALREADY lifted via `LiftSlot(1, c_u)` above
                    // without inhibiting free-group cancellation of pure shift residuals!
                    if allow_high_base
                        && fgl <= 36
                        && ag == 0
                        && pg >= 0
                        && dt == 0
                        && rt >= 2
                        && rt <= 16
                    {
                        if let Some((s_lo, s_hi)) =
                            self.verify_base_multislot_support(td, words, g, ops, max_dag)
                        {
                            let bn = self.mk_atomic_slot(words, g, s_lo, s_hi, 0, 0);
                            self.h8_slot_forms += 1;
                            return Some(SlotBandForm {
                                r_l: (0, 0),
                                c: Some(bn),
                                r_r: (0, 0),
                            });
                        }
                    }
                    Some(SlotBandForm {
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
                            self.fg.td.mk_run_u64(ExactFGMultiStore::SYM_X_POS, 1),
                            self.fg.td.mk_run_u64(ExactFGMultiStore::SYM_X_NEG, 1),
                        );
                        let x_bf = SlotBandForm {
                            r_l: x_tok,
                            c: None,
                            r_r: (0, 0),
                        };
                        let res_opt = if b {
                            self.compose_band_forms(td, words, x_bf, bu, ops, max_dag)
                        } else {
                            let lbu = SlotBandForm {
                                r_l: self.fg.fg_lift(bu.r_l, 0),
                                c: bu.c.map(|cid| self.mk_lift_slot(1, cid)),
                                r_r: self.fg.fg_lift(bu.r_r, 0),
                            };
                            self.compose_band_forms(td, words, lbu, x_bf, ops, max_dag)
                        };
                        if let Some(mut res) = res_opt {
                            if g < 0 {
                                res = self.invert_band_form(words, res);
                            }
                            return Some(res);
                        }
                    }
                    Some(SlotBandForm {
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
                        if let Some(res) =
                            self.compose_band_forms(td, words, bu_v, bv_v, ops, max_dag)
                        {
                            if res.c.is_some() {
                                self.h8_slot_forms += 1;
                            }
                            return Some(res);
                        }
                    }
                    // Direct multi-slot atomic fallback for `allow_high_base` compact `[s_lo, s_hi]` Cat gates
                    if allow_high_base
                        && fgl <= 36
                        && ag == 0
                        && pg >= 0
                        && dt == 0
                        && rt >= 2
                        && rt <= 16
                    {
                        if let Some((s_lo, s_hi)) =
                            self.verify_base_multislot_support(td, words, g, ops, max_dag)
                        {
                            let bn = self.mk_atomic_slot(words, g, s_lo, s_hi, 0, 0);
                            self.h8_slot_forms += 1;
                            return Some(SlotBandForm {
                                r_l: (0, 0),
                                c: Some(bn),
                                r_r: (0, 0),
                            });
                        }
                    }
                    Some(SlotBandForm {
                        r_l: cf,
                        c: None,
                        r_r: (0, 0),
                    })
                }
                _ => Some(SlotBandForm {
                    r_l: cf,
                    c: None,
                    r_r: (0, 0),
                }),
            }
        })();

        self.rec_depth -= 1;
        self.bf_analyzing.remove(&g_abs);
        if !self.budget_hit {
            if allow_high_base {
                self.bf_high_memo.insert(g, result);
            } else {
                self.bf_memo.insert(g, result);
            }
        }
        result
    }

    // -------------------------------------------------------------------------
    // C. Direct `ExactFGMultiStore` Rope Evaluation (with `FixedGermJump`!)
    // -------------------------------------------------------------------------

    fn fg_cache_insert(&mut self, td: &mut TurboDetLC, u: u32, pc: FusedPiece) {
        if self.budget_hit {
            return;
        }
        let merges = self.fg_cache.entry(u).or_default().insert_coalesce(td, pc);
        self.h5.h4.base.coalesce_merges += merges;
    }

    fn be_cache_insert(&mut self, td: &mut TurboDetLC, nid: usize, pc: FusedPiece) {
        if self.budget_hit {
            return;
        }
        let merges = self
            .band_eval_cache
            .entry(nid)
            .or_default()
            .insert_coalesce(td, pc);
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
        if u == 0 || self.tick_budget() {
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

        self.rec_depth += 1;
        let knd = self.fg.td.node_kind(u);
        let (pc, y) = if knd == DETLC_KIND_SYM {
            let sym = self.fg.td.node_a(u);
            if sym == ExactFGMultiStore::SYM_X_POS {
                let pc = piece_fused_cap_x0_pow(td, pt, 1);
                let y = apply_fused_piece(td, pc, pt).unwrap();
                (pc, y)
            } else if sym == ExactFGMultiStore::SYM_X_NEG {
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
            let cnt = self.fg.td.node_b(u).as_u64();
            if self.fg.td.node_kind(child) == DETLC_KIND_SYM {
                let sym = self.fg.td.node_a(child);
                if sym == ExactFGMultiStore::SYM_X_POS {
                    let pc = piece_fused_cap_x0_pow(td, pt, cnt);
                    let y = apply_fused_piece(td, pc, pt).unwrap();
                    (pc, y)
                } else if sym == ExactFGMultiStore::SYM_X_NEG {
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
                    let mut rem = cnt;
                    while rem > 0 && !self.budget_hit {
                        let (p1, y1) =
                            self.eval_fg_rope(td, words, child, cur_pt, ops, max_dag);
                        if self.budget_hit {
                            break;
                        }
                        if let Some((pj, yj, used, is_cell)) =
                            try_fixed_germ_jump(td, p1, cur_pt, rem)
                        {
                            if is_cell {
                                self.h8_cell_germ_jumps += 1;
                            }
                            self.h8_steps_skipped =
                                self.h8_steps_skipped.saturating_add(used.saturating_sub(1));
                            pc_acc = comp_fused_pieces(td, pc_acc, pj);
                            cur_pt = yj;
                            rem -= used;
                            continue;
                        }
                        pc_acc = comp_fused_pieces(td, pc_acc, p1);
                        cur_pt = y1;
                        rem -= 1;
                    }
                    (pc_acc, cur_pt)
                }
            } else {
                let mut cur_pt = pt;
                let mut pc_acc = FusedPiece::Ray {
                    min_slot: 0,
                    shift: 0,
                };
                let mut rem = cnt;
                while rem > 0 && !self.budget_hit {
                    let (p1, y1) = self.eval_fg_rope(td, words, child, cur_pt, ops, max_dag);
                    if self.budget_hit {
                        break;
                    }
                    if let Some((pj, yj, used, is_cell)) =
                        try_fixed_germ_jump(td, p1, cur_pt, rem)
                    {
                        if is_cell {
                            self.h8_cell_germ_jumps += 1;
                        }
                        self.h8_steps_skipped =
                            self.h8_steps_skipped.saturating_add(used.saturating_sub(1));
                        pc_acc = comp_fused_pieces(td, pc_acc, pj);
                        cur_pt = yj;
                        rem -= used;
                        continue;
                    }
                    pc_acc = comp_fused_pieces(td, pc_acc, p1);
                    cur_pt = y1;
                    rem -= 1;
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
                if self.budget_hit {
                    break;
                }
                let (p1, y1) = self.eval_fg_rope(td, words, c, cur_pt, ops, max_dag);
                pc_acc = comp_fused_pieces(td, pc_acc, p1);
                cur_pt = y1;
            }
            (pc_acc, cur_pt)
        };
        self.rec_depth -= 1;

        if !self.budget_hit {
            self.fg_cache_insert(td, u, pc);
            *max_dag = (*max_dag)
                .max(td.dag_size(y.frac))
                .max(FusedDetLCRangeTable::piece_dag_size(td, pc));
        }
        (pc, y)
    }

    // -------------------------------------------------------------------------
    // D. Exact `O(depth)` Multi-Slot Evaluation Across All 7 `SlotBandNode` Kinds
    // -------------------------------------------------------------------------

    fn eval_slot_unit_shifted(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        node_id: usize,
        acc_c: u64,
        cur_f: u32,
        ops: &mut u64,
        max_dag: &mut usize,
    ) -> Option<(FusedPiece, u32)> {
        if self.tick_budget() {
            return None;
        }
        let z = SymbolicCombSolver::z_count(td, cur_f)?;
        let bn = self.slot_pool[node_id].clone();
        let lo = acc_c.checked_add(bn.z_lo)?;
        let hi = acc_c.checked_add(bn.z_hi)?;
        if z < lo {
            self.h8_disjoint_slot_skips += 1;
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
            self.h8_disjoint_slot_skips += 1;
            return Some((
                FusedPiece::ZeroRay {
                    min_z: hi,
                    slope_sh: 0,
                },
                cur_f,
            ));
        }

        self.rec_depth += 1;
        let out = (|| -> Option<(FusedPiece, u32)> {
            match bn.kind {
                SlotBandKind::AtomicSlot { gate } => {
                    self.h8_band_route_hits += 1;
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
                    Some((pc_out, out_f))
                }
                SlotBandKind::ConjSlot { m, sub } => {
                    let loc_f = if acc_c > 0 {
                        PieceSLPSolver::shift_z_pos(td, cur_f, acc_c)
                    } else {
                        cur_f
                    };
                    let (p1, y1) = self.eval_fg_rope(
                        td,
                        words,
                        m.0,
                        DetLCBitPoint {
                            slot: 0,
                            frac: loc_f,
                        },
                        ops,
                        max_dag,
                    );
                    if self.budget_hit {
                        return None;
                    }
                    let (p2, y2) =
                        self.eval_slot_band_shifted(td, words, sub, 0, y1, ops, max_dag)?;
                    let (p3, y3) = self.eval_fg_rope(td, words, m.1, y2, ops, max_dag);
                    if self.budget_hit {
                        return None;
                    }
                    let p12 = comp_fused_pieces(td, p1, p2);
                    let pc_loc = comp_fused_pieces(td, p12, p3);
                    let out_f = if acc_c > 0 {
                        PieceSLPSolver::prepend_zeros_rope(td, y3.frac, acc_c)
                    } else {
                        y3.frac
                    };
                    let pc_out = if acc_c > 0 {
                        PieceSLPSolver::shift_piece_pos_fast(td, pc_loc, acc_c)
                    } else {
                        pc_loc
                    };
                    Some((pc_out, out_f))
                }
                SlotBandKind::CompSlot { children } => {
                    // Localized sub-DAG memoization for non-disjoint overlapping `CompSlot`!
                    let use_memo = !bn.disjoint && bn.z_hi.saturating_sub(bn.z_lo) <= 24;
                    if use_memo {
                        let loc_f = if acc_c > 0 {
                            PieceSLPSolver::shift_z_pos(td, cur_f, acc_c)
                        } else {
                            cur_f
                        };
                        let loc_pt = DetLCBitPoint {
                            slot: 0,
                            frac: loc_f,
                        };
                        if let Some((pc_loc, y_loc)) = self
                            .band_eval_cache
                            .get_mut(&node_id)
                            .and_then(|t| t.lookup(td, loc_pt))
                        {
                            self.h8_band_memo_hits += 1;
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
                            return Some((pc_out, out_f));
                        }
                        let mut f_now = loc_f;
                        let mut pc_acc: Option<FusedPiece> = None;
                        for (c, ch_id) in children {
                            if self.budget_hit {
                                return None;
                            }
                            let zc = SymbolicCombSolver::z_count(td, f_now)?;
                            let ch_lo = c.checked_add(self.slot_pool[ch_id].z_lo)?;
                            let ch_hi = c.checked_add(self.slot_pool[ch_id].z_hi)?;
                            let pc_step = if zc < ch_lo {
                                self.h8_disjoint_slot_skips += 1;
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
                                self.h8_disjoint_slot_skips += 1;
                                FusedPiece::ZeroRay {
                                    min_z: ch_hi,
                                    slope_sh: 0,
                                }
                            } else {
                                let (ps, fnxt) = self.eval_slot_unit_shifted(
                                    td, words, ch_id, c, f_now, ops, max_dag,
                                )?;
                                f_now = fnxt;
                                ps
                            };
                            pc_acc = Some(match pc_acc {
                                None => pc_step,
                                Some(prev) => comp_fused_pieces(td, prev, pc_step),
                            });
                        }
                        let pc_loc = pc_acc?;
                        self.be_cache_insert(td, node_id, pc_loc);
                        let out_f = if acc_c > 0 {
                            PieceSLPSolver::prepend_zeros_rope(td, f_now, acc_c)
                        } else {
                            f_now
                        };
                        let pc_out = if acc_c > 0 {
                            PieceSLPSolver::shift_piece_pos_fast(td, pc_loc, acc_c)
                        } else {
                            pc_loc
                        };
                        Some((pc_out, out_f))
                    } else {
                        let mut f_now = cur_f;
                        let mut pc_acc: Option<FusedPiece> = None;
                        for (c, ch_id) in children {
                            if self.budget_hit {
                                return None;
                            }
                            let zc = SymbolicCombSolver::z_count(td, f_now)?;
                            let c_tot = acc_c.checked_add(c)?;
                            let ch_lo = c_tot.checked_add(self.slot_pool[ch_id].z_lo)?;
                            let ch_hi = c_tot.checked_add(self.slot_pool[ch_id].z_hi)?;
                            let pc_step = if zc < ch_lo {
                                self.h8_disjoint_slot_skips += 1;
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
                                self.h8_disjoint_slot_skips += 1;
                                FusedPiece::ZeroRay {
                                    min_z: ch_hi,
                                    slope_sh: 0,
                                }
                            } else {
                                let (ps, fnxt) = self.eval_slot_unit_shifted(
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
                }
                SlotBandKind::PowSlot { exp, sub } => {
                    let mut cur_pt = DetLCBitPoint {
                        slot: 0,
                        frac: cur_f,
                    };
                    let mut pc_acc = FusedPiece::Ray {
                        min_slot: 0,
                        shift: 0,
                    };
                    let mut rem = exp;
                    while rem > 0 && !self.budget_hit {
                        let (ps, fnxt) = self.eval_slot_unit_shifted(
                            td,
                            words,
                            sub,
                            acc_c,
                            cur_pt.frac,
                            ops,
                            max_dag,
                        )?;
                        if let Some((pj, yj, used, is_cell)) =
                            try_fixed_germ_jump(td, ps, cur_pt, rem)
                        {
                            if is_cell {
                                self.h8_cell_germ_jumps += 1;
                            }
                            self.h8_steps_skipped =
                                self.h8_steps_skipped.saturating_add(used.saturating_sub(1));
                            pc_acc = comp_fused_pieces(td, pc_acc, pj);
                            cur_pt = yj;
                            rem -= used;
                            continue;
                        }
                        pc_acc = comp_fused_pieces(td, pc_acc, ps);
                        cur_pt.frac = fnxt;
                        rem -= 1;
                    }
                    Some((pc_acc, cur_pt.frac))
                }
                _ => None,
            }
        })();
        self.rec_depth -= 1;
        out
    }

    /// Exact multi-slot compact-window evaluator across ALL 7 `SlotBandNode` kinds with
    /// `O(1)` disjoint-slot dispatch & localized multi-slot memoization!
    pub fn eval_slot_band_shifted(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        node_id: usize,
        slot_off: u64,
        pt: DetLCBitPoint,
        ops: &mut u64,
        max_dag: &mut usize,
    ) -> Option<(FusedPiece, DetLCBitPoint)> {
        if self.tick_budget() {
            return None;
        }
        let bn = self.slot_pool[node_id].clone();
        if !matches!(bn.kind, SlotBandKind::ResidualBand { .. }) {
            let s_lo = slot_off.checked_add(bn.s_lo)?;
            let s_hi = slot_off.checked_add(bn.s_hi)?;
            if pt.slot >= s_hi {
                self.h8_disjoint_slot_skips += 1;
                return Some((
                    FusedPiece::Ray {
                        min_slot: s_hi,
                        shift: 0,
                    },
                    pt,
                ));
            }
            if pt.slot < s_lo {
                self.h8_disjoint_slot_skips += 1;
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
            if slot_off == 0 && bn.is_unit() {
                let (pc, out_f) =
                    self.eval_slot_unit_shifted(td, words, node_id, 0, pt.frac, ops, max_dag)?;
                return Some((pc, DetLCBitPoint { slot: 0, frac: out_f }));
            }
        }

        self.rec_depth += 1;
        let res = (|| -> Option<(FusedPiece, DetLCBitPoint)> {
            match bn.kind {
                SlotBandKind::LiftSlot { lift_s, sub } => {
                    let new_off = slot_off.checked_add(lift_s)?;
                    if new_off > 0 && self.slot_pool[sub].is_unit() && pt.slot == new_off {
                        // Direct `O(depth)` slot-`s` unit-comb routing (crushes `Slot1TrapDAG(50)` in `k+2` ops!)
                        let (pu, out_f) =
                            self.eval_slot_unit_shifted(td, words, sub, 0, pt.frac, ops, max_dag)?;
                        Some((
                            Self::lift_piece_by(td, pu, new_off),
                            DetLCBitPoint {
                                slot: new_off,
                                frac: out_f,
                            },
                        ))
                    } else {
                        self.eval_slot_band_shifted(td, words, sub, new_off, pt, ops, max_dag)
                    }
                }
                SlotBandKind::ShiftSlot { delta, sub } => {
                    let sub_slot = (pt.slot as i128) - (slot_off as i128) - (delta as i128);
                    if sub_slot < 0 {
                        None
                    } else {
                        let sub_pt = DetLCBitPoint {
                            slot: sub_slot as u64,
                            frac: pt.frac,
                        };
                        let (pu, yu) =
                            self.eval_slot_band_shifted(td, words, sub, 0, sub_pt, ops, max_dag)?;
                        let total_sh = (slot_off as i128) + (delta as i128);
                        if total_sh >= 0 {
                            let sh_u = total_sh as u64;
                            Some((
                                Self::lift_piece_by(td, pu, sh_u),
                                DetLCBitPoint {
                                    slot: yu.slot.saturating_add(sh_u),
                                    frac: yu.frac,
                                },
                            ))
                        } else {
                            let sub_u = (-total_sh) as u64;
                            let out_s = yu.slot.checked_sub(sub_u)?;
                            let pc_sh = match pu {
                                FusedPiece::Ray { min_slot, shift } => FusedPiece::Ray {
                                    min_slot: min_slot.saturating_sub(sub_u),
                                    shift,
                                },
                                FusedPiece::Cell { s1, p1, s2, p2 } => FusedPiece::Cell {
                                    s1: s1.checked_sub(sub_u)?,
                                    p1,
                                    s2: s2.checked_sub(sub_u)?,
                                    p2,
                                },
                                _ => return None,
                            };
                            Some((
                                pc_sh,
                                DetLCBitPoint {
                                    slot: out_s,
                                    frac: yu.frac,
                                },
                            ))
                        }
                    }
                }
                SlotBandKind::AtomicSlot { gate } => {
                    self.h8_band_route_hits += 1;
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
                SlotBandKind::ConjSlot { m, sub } => {
                    let loc_pt = DetLCBitPoint {
                        slot: pt.slot - slot_off,
                        frac: pt.frac,
                    };
                    let (p1, y1) = self.eval_fg_rope(td, words, m.0, loc_pt, ops, max_dag);
                    if self.budget_hit {
                        return None;
                    }
                    let (p2, y2) =
                        self.eval_slot_band_shifted(td, words, sub, 0, y1, ops, max_dag)?;
                    let (p3, y3) = self.eval_fg_rope(td, words, m.1, y2, ops, max_dag);
                    if self.budget_hit {
                        return None;
                    }
                    let p12 = comp_fused_pieces(td, p1, p2);
                    let pc_loc = comp_fused_pieces(td, p12, p3);
                    Some((
                        Self::lift_piece_by(td, pc_loc, slot_off),
                        DetLCBitPoint {
                            slot: y3.slot.saturating_add(slot_off),
                            frac: y3.frac,
                        },
                    ))
                }
                SlotBandKind::PowSlot { exp, sub } => {
                    let mut cur_pt = pt;
                    let mut pc_acc = FusedPiece::Ray {
                        min_slot: 0,
                        shift: 0,
                    };
                    let mut rem = exp;
                    while rem > 0 && !self.budget_hit {
                        let (ps, yn) = self.eval_slot_band_shifted(
                            td, words, sub, slot_off, cur_pt, ops, max_dag,
                        )?;
                        if let Some((pj, yj, used, is_cell)) =
                            try_fixed_germ_jump(td, ps, cur_pt, rem)
                        {
                            if is_cell {
                                self.h8_cell_germ_jumps += 1;
                            }
                            self.h8_steps_skipped =
                                self.h8_steps_skipped.saturating_add(used.saturating_sub(1));
                            pc_acc = comp_fused_pieces(td, pc_acc, pj);
                            cur_pt = yj;
                            rem -= used;
                            continue;
                        }
                        pc_acc = comp_fused_pieces(td, pc_acc, ps);
                        cur_pt = yn;
                        rem -= 1;
                    }
                    Some((pc_acc, cur_pt))
                }
                SlotBandKind::ResidualBand { r_l, core, r_r } => {
                    let (p1, y1) = if r_l.0 != 0 {
                        self.eval_fg_rope(td, words, r_l.0, pt, ops, max_dag)
                    } else {
                        (
                            FusedPiece::Ray {
                                min_slot: 0,
                                shift: 0,
                            },
                            pt,
                        )
                    };
                    if self.budget_hit {
                        return None;
                    }
                    let (p2, y2) =
                        self.eval_slot_band_shifted(td, words, core, slot_off, y1, ops, max_dag)?;
                    let (p3, y3) = if r_r.0 != 0 {
                        self.eval_fg_rope(td, words, r_r.0, y2, ops, max_dag)
                    } else {
                        (
                            FusedPiece::Ray {
                                min_slot: 0,
                                shift: 0,
                            },
                            y2,
                        )
                    };
                    if self.budget_hit {
                        return None;
                    }
                    let p12 = comp_fused_pieces(td, p1, p2);
                    Some((comp_fused_pieces(td, p12, p3), y3))
                }
                SlotBandKind::CompSlot { children } => {
                    // Multi-slot localized memoization when overlapping inside a compact slot band!
                    let use_slot_memo =
                        slot_off == 0 && !bn.disjoint && bn.s_hi.saturating_sub(bn.s_lo) <= 4;
                    if use_slot_memo {
                        if let Some((pc, y)) = self
                            .band_eval_cache
                            .get_mut(&node_id)
                            .and_then(|t| t.lookup(td, pt))
                        {
                            self.h8_band_memo_hits += 1;
                            return Some((pc, y));
                        }
                    }
                    let mut cur_pt = pt;
                    let mut pc_acc = FusedPiece::Ray {
                        min_slot: 0,
                        shift: 0,
                    };
                    for (z_sh, ch_id) in children {
                        if self.budget_hit {
                            return None;
                        }
                        let ch_slo = slot_off.checked_add(self.slot_pool[ch_id].s_lo)?;
                        let ch_shi = slot_off.checked_add(self.slot_pool[ch_id].s_hi)?;
                        let pc_step = if cur_pt.slot >= ch_shi {
                            self.h8_disjoint_slot_skips += 1;
                            FusedPiece::Ray {
                                min_slot: ch_shi,
                                shift: 0,
                            }
                        } else if cur_pt.slot < ch_slo {
                            self.h8_disjoint_slot_skips += 1;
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
                        } else if self.slot_pool[ch_id].is_unit() && cur_pt.slot == slot_off {
                            let (ps, fnxt) = self.eval_slot_unit_shifted(
                                td,
                                words,
                                ch_id,
                                z_sh,
                                cur_pt.frac,
                                ops,
                                max_dag,
                            )?;
                            cur_pt.frac = fnxt;
                            Self::lift_piece_by(td, ps, slot_off)
                        } else {
                            let (ps, ynxt) = self.eval_slot_band_shifted(
                                td, words, ch_id, slot_off, cur_pt, ops, max_dag,
                            )?;
                            cur_pt = ynxt;
                            ps
                        };
                        pc_acc = comp_fused_pieces(td, pc_acc, pc_step);
                    }
                    if use_slot_memo && !self.budget_hit {
                        self.be_cache_insert(td, node_id, pc_acc);
                    }
                    Some((pc_acc, cur_pt))
                }
            }
        })();
        self.rec_depth -= 1;
        res
    }

    // -------------------------------------------------------------------------
    // E. Canonical DAG-Memoized Unit-Band & High-Slot Orbit Automata
    //    (Handles BOTH slot-0 `(0, 1]` AND lifted slot-`s` `[s, s+1)` `Slot1TrapDAG(50)`!)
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
        let nid = self.slot_pool[node_id].nid;
        let rel_z1_in_i: i128 = (z_start as i128) - (a_pre as i128) - (base_shift as i128);
        let eff_shift_i: i128 =
            (base_shift as i128) + (a_pre as i128).min(0) - (a_post as i128).max(0);
        let l_abs: i128 = (base_shift as i128) + (self.slot_pool[node_id].z_lo as i128);
        let r_abs: i128 = (base_shift as i128) + (self.slot_pool[node_id].z_hi as i128);

        if rel_z1_in_i >= 0 && eff_shift_i >= 0 {
            let eff_shift = eff_shift_i as u64;
            let tkey = (nid, rel_z1_in_i as u64, a_pre, a_post);
            if let Some(entries) = self.band_trav_cache.get(&tkey).cloned() {
                let loc_f = if eff_shift > 0 {
                    PieceSLPSolver::shift_z_pos(td, cur_f, eff_shift)
                } else {
                    cur_f
                };
                for ent in entries {
                    if ent.t_c <= rem
                        && (ent.min_zi_rel + eff_shift_i) >= (req_pre as i128)
                        && (ent.min_zm_rel + eff_shift_i) >= (req_post as i128)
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
                                let new_f = if eff_shift > 0 {
                                    PieceSLPSolver::prepend_zeros_rope(td, y_rel.frac, eff_shift)
                                } else {
                                    y_rel.frac
                                };
                                let pc_glob = if eff_shift > 0 {
                                    PieceSLPSolver::shift_piece_pos_fast(td, ent.pc_rel, eff_shift)
                                } else {
                                    ent.pc_rel
                                };
                                self.h8_band_trav_hits += 1;
                                self.h8_steps_skipped =
                                    self.h8_steps_skipped.saturating_add(ent.t_c);
                                return (
                                    ent.t_c,
                                    pc_glob,
                                    new_f,
                                    ent.min_zi_rel + eff_shift_i,
                                    ent.min_zm_rel + eff_shift_i,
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

        let is_leaf = matches!(
            self.slot_pool[node_id].kind,
            SlotBandKind::AtomicSlot { .. } | SlotBandKind::ConjSlot { .. }
        );
        let children = match self.slot_pool[node_id].kind {
            SlotBandKind::CompSlot { ref children } => children.clone(),
            _ => Vec::new(),
        };

        while steps_used < rem && !self.budget_hit {
            if self.tick_budget() {
                break;
            }
            let Some(z_now) = SymbolicCombSolver::z_count(td, f_now) else {
                break;
            };
            let z1 = (z_now as i128) - (a_pre as i128);
            if z1 < l_abs || z1 >= r_abs {
                exited = true;
                break;
            }
            if z_now < req_pre {
                break;
            }

            if !is_leaf {
                let mut active: Vec<(usize, u64, usize)> = Vec::new();
                for (idx_c, &(c, ch_id)) in children.iter().enumerate() {
                    let c_abs = (base_shift as i128) + (c as i128);
                    let lo = c_abs + (self.slot_pool[ch_id].z_lo as i128);
                    let hi = c_abs + (self.slot_pool[ch_id].z_hi as i128);
                    if z1 >= lo && z1 < hi {
                        active.push((idx_c, base_shift.saturating_add(c), ch_id));
                    }
                }
                if active.is_empty() {
                    let t_gap: u64 = if net_dz > 0 {
                        let mut z1_stop = r_abs;
                        for &(c, ch_id) in &children {
                            let lo = (base_shift as i128)
                                + (c as i128)
                                + (self.slot_pool[ch_id].z_lo as i128);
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
                                + (self.slot_pool[ch_id].z_hi as i128);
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
                                self.h8_steps_skipped =
                                    self.h8_steps_skipped.saturating_add(t_gap - 1);
                            }
                            continue;
                        }
                    }
                    break;
                } else if active.len() == 1 {
                    // Soundness-fixed two-sided interval disjointness (`o_lo < act_hi && o_hi > act_lo`)
                    // + index-based self-skip (cures 71D1 `TC_S1Grow(k=16)` step-1198 invertibility bug!).
                    let (idx_act, c_act, ch_act) = active[0];
                    let act_lo = (c_act as i128) + (self.slot_pool[ch_act].z_lo as i128);
                    let act_hi = (c_act as i128) + (self.slot_pool[ch_act].z_hi as i128);
                    let mut isolated = true;
                    for (idx_o, &(c_o, ch_o)) in children.iter().enumerate() {
                        if idx_o == idx_act {
                            continue;
                        }
                        let o_lo = (base_shift as i128)
                            + (c_o as i128)
                            + (self.slot_pool[ch_o].z_lo as i128);
                        let o_hi = (base_shift as i128)
                            + (c_o as i128)
                            + (self.slot_pool[ch_o].z_hi as i128);
                        if o_lo < act_hi && o_hi > act_lo {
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
                        if t_sub == 0 || self.budget_hit {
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
            }

            let f1 = PieceSLPSolver::shift_z_signed(td, f_now, a_pre as i128);
            let Some((pc_c, f_mid)) =
                self.eval_slot_unit_shifted(td, words, node_id, base_shift, f1, ops, max_dag)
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
        if !exited && !self.budget_hit && steps_used == rem {
            if let Some(z_end) = SymbolicCombSolver::z_count(td, f_now) {
                let z1_end = (z_end as i128) - (a_pre as i128);
                if z1_end < l_abs || z1_end >= r_abs {
                    exited = true;
                }
            }
        }
        if exited && !self.budget_hit && !is_leaf && steps_used >= 2 && rel_z1_in_i >= 0 && eff_shift_i >= 0 {
            let eff_shift = eff_shift_i as u64;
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
                    if zp1 >= eff_shift && zp2 >= eff_shift {
                        let p1_rel = if eff_shift > 0 {
                            PieceSLPSolver::shift_z_pos(td, p1, eff_shift)
                        } else {
                            p1
                        };
                        let p2_rel = if eff_shift > 0 {
                            PieceSLPSolver::shift_z_pos(td, p2, eff_shift)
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
                        let tkey = (nid, rel_z1_in_i as u64, a_pre, a_post);
                        let lst = self.band_trav_cache.entry(tkey).or_default();
                        if lst.len() < 24 {
                            lst.push(BandTravEntry8 {
                                t_c: steps_used,
                                min_zi_rel: min_zi - eff_shift_i,
                                min_zm_rel: min_zm - eff_shift_i,
                                pc_rel,
                            });
                        }
                    }
                }
            }
        }
        (steps_used, pc_acc, f_now, min_zi, min_zm, exited)
    }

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
        if let SlotBandKind::LiftSlot { lift_s, sub } = self.slot_pool[node_id].kind {
            if let Some(new_base) = base_s.checked_add(lift_s) {
                return self.traverse_slot_band_nt(
                    td, words, sub, new_base, cur_pt, rem, d_pre, r_pre, d_post, r_post, ops,
                    max_dag,
                );
            }
        }
        let net_ds: i128 = (d_pre as i128) + (d_post as i128);
        let nid = self.slot_pool[node_id].nid;
        let rel_s_in_i: i128 = (cur_pt.slot as i128) - (base_s as i128);
        let l_abs: i128 = (base_s as i128) + (self.slot_pool[node_id].s_lo as i128);
        let r_abs: i128 = (base_s as i128) + (self.slot_pool[node_id].s_hi as i128);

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
                            self.h8_slot_trav_hits += 1;
                            self.h8_steps_skipped = self.h8_steps_skipped.saturating_add(ent.t_c);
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
        let is_leaf = matches!(
            self.slot_pool[node_id].kind,
            SlotBandKind::AtomicSlot { .. } | SlotBandKind::ConjSlot { .. }
        );
        let children = match self.slot_pool[node_id].kind {
            SlotBandKind::CompSlot { ref children } => children.clone(),
            _ => Vec::new(),
        };

        while steps_used < rem && !self.budget_hit {
            if self.tick_budget() {
                break;
            }
            let s_now = pt_now.slot;
            let s1 = (s_now as i128) + (d_pre as i128);
            if s1 < l_abs || s1 >= r_abs {
                exited = true;
                break;
            }
            if s_now < r_pre || s1 < 0 {
                break;
            }

            if !is_leaf {
                let mut active: Vec<(usize, usize)> = Vec::new();
                for (idx_c, &(_, ch_id)) in children.iter().enumerate() {
                    let lo = (base_s as i128) + (self.slot_pool[ch_id].s_lo as i128);
                    let hi = (base_s as i128) + (self.slot_pool[ch_id].s_hi as i128);
                    if s1 >= lo && s1 < hi {
                        active.push((idx_c, ch_id));
                    }
                }
                if active.is_empty() {
                    let t_gap: u64 = if net_ds > 0 {
                        let mut s1_stop = r_abs;
                        for &(_, ch_id) in &children {
                            let lo = (base_s as i128) + (self.slot_pool[ch_id].s_lo as i128);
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
                            let hi = (base_s as i128) + (self.slot_pool[ch_id].s_hi as i128);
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
                        if let Some(s_out) = i128_to_u64_safe((s_now as i128) + delta) {
                            let pc_g = FusedPiece::Cell {
                                s1: s_now,
                                p1: 0,
                                s2: s_out,
                                p2: 0,
                            };
                            pc_acc = comp_fused_pieces(td, pc_acc, pc_g);
                            let s_last = (s_now as i128) + ((t_gap - 1) as i128) * net_ds;
                            min_si = min_si.min(s_now as i128).min(s_last);
                            min_sm = min_sm.min(s1).min(s_last + (d_pre as i128));
                            pt_now.slot = s_out;
                            steps_used += t_gap;
                            if t_gap >= 2 {
                                self.h8_steps_skipped =
                                    self.h8_steps_skipped.saturating_add(t_gap - 1);
                            }
                            continue;
                        }
                    }
                    break;
                } else if active.len() == 1 {
                    let (idx_act, ch_act) = active[0];
                    let act_lo = (base_s as i128) + (self.slot_pool[ch_act].s_lo as i128);
                    let act_hi = (base_s as i128) + (self.slot_pool[ch_act].s_hi as i128);
                    let mut isolated = true;
                    for (idx_o, &(_, ch_o)) in children.iter().enumerate() {
                        if idx_o == idx_act {
                            continue;
                        }
                        let o_lo = (base_s as i128) + (self.slot_pool[ch_o].s_lo as i128);
                        let o_hi = (base_s as i128) + (self.slot_pool[ch_o].s_hi as i128);
                        if o_lo < act_hi && o_hi > act_lo {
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
                        if t_sub == 0 || self.budget_hit {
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
            }

            let pt1 = DetLCBitPoint {
                slot: s1 as u64,
                frac: pt_now.frac,
            };
            let Some((pc_c, pt_mid)) =
                self.eval_slot_band_shifted(td, words, node_id, base_s, pt1, ops, max_dag)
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
        if !exited && !self.budget_hit && steps_used == rem {
            let s1_end = (pt_now.slot as i128) + (d_pre as i128);
            if s1_end < l_abs || s1_end >= r_abs {
                exited = true;
            }
        }
        if exited && !self.budget_hit && !is_leaf && steps_used >= 2 && rel_s_in_i >= 0 {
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
                        lst.push(SlotTravEntry8 {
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
    // F. Generalized `m`-ary `ConjPow` + Multi-Slot & Lifted-Slot Orbit Jumper
    // -------------------------------------------------------------------------

    fn is_pure_zray_gate(&self, words: &[WireOp], g: i32) -> bool {
        g == 0
            || g == 1
            || g == -1
            || matches!(words[g.unsigned_abs() as usize], WireOp::Raise0(_))
    }

    fn detect_mpow_step(
        &mut self,
        words: &[WireOp],
        g: i32,
        allow_unbal: bool,
    ) -> Option<(i32, u64, Vec<i32>, Vec<i32>, bool)> {
        if g == 0 {
            return None;
        }
        let WireOp::Cat(u0, v0) = words[g.unsigned_abs() as usize] else {
            return None;
        };
        if u0 == v0 && u0 != 0 {
            return Some((if g < 0 { -u0 } else { u0 }, 2, Vec::new(), Vec::new(), true));
        }
        if self.raw_word_len(words, g) <= 100_000_000 {
            let cf0 = self.fg.canon(words, g).0;
            if self.fg.fg_len_u64(cf0) < 16 {
                return None;
            }
        }

        let mut fr = vec![g];
        let mut best_unbal: Option<(i32, u64, Vec<i32>, Vec<i32>, bool)> = None;
        for _ in 0..14 {
            let mut occ: BTreeMap<i32, Vec<usize>> = BTreeMap::new();
            let mut has_dup = false;
            for (idx, &f) in fr.iter().enumerate() {
                if f.abs() > 1 && !self.is_pure_zray_gate(words, f) {
                    let e = occ.entry(f).or_default();
                    e.push(idx);
                    if e.len() >= 2 {
                        has_dup = true;
                    }
                }
            }
            let mut exp_target: Option<usize> = None;
            if has_dup {
                // Always inspect largest `|cand_g|` first (outermost repeated sub-DAG,
                // never letting a tiny leaf gate steal a power tower from its parent!)
                let mut cands: Vec<(i32, Vec<usize>)> = occ.into_iter().collect();
                cands.sort_unstable_by(|a, b| {
                    b.0.abs()
                        .cmp(&a.0.abs())
                        .then_with(|| b.1.len().cmp(&a.1.len()))
                });
                for (cand_g, idxs) in cands {
                    if idxs.len() < 2 {
                        continue;
                    }
                    let mut mids_ok = true;
                    for t in 0..(idxs.len() - 1) {
                        let mid = &fr[(idxs[t] + 1)..idxs[t + 1]];
                        if !mid.is_empty() {
                            if mid.iter().any(|&w| self.raw_word_len(words, w) > 1_000_000)
                                || self.fg.fg_concat_list(words, mid).0 != 0
                            {
                                mids_ok = false;
                                break;
                            }
                        }
                    }
                    if !mids_ok {
                        continue;
                    }
                    let ll = fr[..idxs[0]].to_vec();
                    let rr = fr[(idxs[idxs.len() - 1] + 1)..].to_vec();
                    if ll.iter().any(|&w| self.raw_word_len(words, w) > 1_000_000)
                        || rr.iter().any(|&w| self.raw_word_len(words, w) > 1_000_000)
                    {
                        continue;
                    }
                    let cl = self.fg.fg_concat_list(words, &ll);
                    let cr = self.fg.fg_concat_list(words, &rr);
                    if self.fg.fg_concat(cl, cr).0 == 0 {
                        return Some((cand_g, idxs.len() as u64, ll, rr, true));
                    }
                    if allow_unbal
                        && best_unbal
                            .as_ref()
                            .map(|x| (idxs.len() as u64) > x.1)
                            .unwrap_or(true)
                    {
                        best_unbal = Some((cand_g, idxs.len() as u64, ll, rr, false));
                    }
                    let mut ba = cand_g.abs();
                    for (idx_o, &f_o) in fr.iter().enumerate() {
                        if idx_o < idxs[0] || idx_o > idxs[idxs.len() - 1] {
                            let ao = f_o.abs();
                            if ao > ba
                                && matches!(words[ao as usize], WireOp::Cat(_, _))
                                && !self.is_pure_zray_gate(words, f_o)
                            {
                                ba = ao;
                                exp_target = Some(idx_o);
                            }
                        }
                    }
                }
            }
            let bi = if let Some(t) = exp_target {
                Some(t)
            } else {
                let mut bi_l = None;
                let mut ba = -1i32;
                for (idx, &f) in fr.iter().enumerate() {
                    let a = f.abs();
                    if a > ba
                        && matches!(words[a as usize], WireOp::Cat(_, _))
                        && !self.is_pure_zray_gate(words, f)
                    {
                        ba = a;
                        bi_l = Some(idx);
                    }
                }
                bi_l
            };
            let Some(idx) = bi else {
                break;
            };
            if fr.len() >= 32 {
                break;
            }
            let f = fr[idx];
            if let WireOp::Cat(ua, va) = words[f.unsigned_abs() as usize] {
                let (u, v) = if f < 0 { (-va, -ua) } else { (ua, va) };
                fr.splice(idx..=idx, [u, v]);
            }
        }
        if allow_unbal {
            best_unbal
        } else {
            None
        }
    }

    pub(crate) fn get_conj_pow_desc(&mut self, words: &[WireOp], g: i32) -> Option<ConjPowDesc> {
        if let Some(hit) = self.pow_memo8.get(&g) {
            return hit.clone();
        }
        if g == 0 || !matches!(words[g.unsigned_abs() as usize], WireOp::Cat(_, _)) {
            self.pow_memo8.insert(g, None);
            return None;
        }
        let mut cur = g;
        let mut power = 1u64;
        let mut l_acc: Vec<i32> = Vec::new();
        let mut r_acc: Vec<i32> = Vec::new();
        while power <= (1u64 << 60) {
            // 1. Try exact balanced `m`-ary (`m >= 2`) conjugated power (`cl ; cr == id`) first!
            if let Some((gg, m, ll, rr, _bal)) = self.detect_mpow_step(words, cur, false) {
                l_acc.extend(ll);
                let mut nr = rr;
                nr.extend(r_acc);
                r_acc = nr;
                cur = gg;
                power = power.saturating_mul(m);
                if m >= 3 {
                    self.h8_mpow_hits += 1;
                }
                continue;
            }
            // 2. At outer level (`power == 1`), peel ONE exact unbalanced doubling `L ; sub_g ; M ; sub_g ; R`
            //    without shredding `sub_g` (matching Highway #6 so `CascUTLC_BF` & `OpenBox2Lam_v1` recover
            //    their full `2^k` inner power towers!)
            if power == 1 {
                if let Some((sub_g, l, m, r)) = self.h5.h4.detect_doubling(words, cur) {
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
                    let m_ok = m_red.is_empty()
                        || (!m_red.iter().any(|&w| self.raw_word_len(words, w) > 1_000_000)
                            && self.fg.fg_concat_list(words, &m_red).0 == 0);
                    if m_ok
                        && !l.iter().any(|&w| self.raw_word_len(words, w) > 1_000_000)
                        && !r.iter().any(|&w| self.raw_word_len(words, w) > 1_000_000)
                    {
                        l_acc.extend(l);
                        let mut nr = r;
                        nr.extend(r_acc);
                        r_acc = nr;
                        cur = sub_g;
                        power = 2;
                        continue;
                    }
                }
                if let Some((gg, m, ll, rr, _bal)) = self.detect_mpow_step(words, cur, true) {
                    l_acc.extend(ll);
                    let mut nr = rr;
                    nr.extend(r_acc);
                    r_acc = nr;
                    cur = gg;
                    power = power.saturating_mul(m);
                    if m >= 3 {
                        self.h8_mpow_hits += 1;
                    }
                    continue;
                }
            }
            break;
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
        self.pow_memo8.insert(g, res.clone());
        res
    }

    /// Unwrap `LiftSlot(s, unit_sub)` + lifted residuals `(lift^s(r_l0), lift^s(r_r0))`!
    fn unwrap_lifted_unit_orbit(
        &self,
        bf: SlotBandForm,
    ) -> Option<(u64, usize, (u32, u32), (u32, u32))> {
        let bn_id = bf.c?;
        if let SlotBandKind::LiftSlot { lift_s, sub } = self.slot_pool[bn_id].kind {
            if lift_s >= 1 && self.slot_pool[sub].is_unit() {
                let mut rl = bf.r_l;
                let mut rr = bf.r_r;
                for _ in 0..lift_s {
                    if rl.0 != 0 {
                        rl = self.fg.as_single_lift(rl)?;
                    }
                    if rr.0 != 0 {
                        rr = self.fg.as_single_lift(rr)?;
                    }
                }
                return Some((lift_s, sub, rl, rr));
            }
        }
        None
    }

    /// Exact disjoint-slot projection onto `(0, 1]`: if `bn_id` is either a unit `(0, 1]` node OR a
    /// `CompSlot` whose children split cleanly into unit `(0, 1]` nodes and high-slot (`s_lo >= 1`)
    /// nodes (which act as identity on `(0, 1]`!), returns the exact unit `(0, 1]` sub-node!
    fn project_unit_band(&mut self, bn_id: usize) -> Option<usize> {
        if self.slot_pool[bn_id].is_unit() {
            return Some(bn_id);
        }
        if let SlotBandKind::CompSlot { ref children } = self.slot_pool[bn_id].kind {
            let mut unit_ch: Vec<(u64, usize)> = Vec::new();
            for &(c, ch) in children {
                let chn = &self.slot_pool[ch];
                if chn.is_unit() {
                    unit_ch.push((c, ch));
                } else if chn.s_lo >= 1 {
                    // Disjoint from `(0, 1]` -> pointwise identity on `(0, 1]`!
                } else {
                    return None;
                }
            }
            if !unit_ch.is_empty() {
                return Some(self.mk_comp_slot(&unit_ch));
            }
        }
        None
    }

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
        let bf_opt = self.get_band_form(td, words, base_g, huge_base, ops, max_dag);

        // Case 0 (Highway #8 Slot-1+ Lifted Unit-Comb Orbit!):
        // Crushes `Slot1TrapDAG(k = 1..=50)` (`2^{50}` pieces inside `[1, 2)` in `< 1 ms`, `W_{H8} <= 2`!),
        // AND seamlessly handles orbits that enter or exit slot `lift_s` mid-flight (e.g. `(2, p010)`
        // dropping into slot 1, or `-iter_k` escaping from slot 1 into slot 2+)!
        if let Some(bf) = bf_opt {
            if let Some((lift_s, sub_unit, rl_in, rr_in)) = self.unwrap_lifted_unit_orbit(bf) {
                let z_l = self.fg.z_of_node(rl_in.0);
                let z_r = self.fg.z_of_node(rr_in.0);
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
                        let bn_z_lo = self.slot_pool[sub_unit].z_lo;
                        let bn_z_hi = self.slot_pool[sub_unit].z_hi;
                        let mut cur_pt = pt0;
                        let mut pc_tot = FusedPiece::Ray {
                            min_slot: 0,
                            shift: 0,
                        };
                        let mut rem = total_steps;
                        while rem > 0 && !self.budget_hit {
                            if cur_pt.slot == lift_s {
                                if let Some(z_cur) = SymbolicCombSolver::z_count(td, cur_pt.frac) {
                                    let z1 = (z_cur as i128) - (a_pre as i128);
                                    if net_dz != 0
                                        && z_cur >= req_pre
                                        && z1 >= (bn_z_lo as i128)
                                        && z1 < (bn_z_hi as i128)
                                    {
                                        let (t_sub, pc_sub, f_sub, _, _, _) =
                                            self.traverse_band_nt(
                                                td,
                                                words,
                                                sub_unit,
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
                                            let pc_l = Self::lift_piece_by(td, pc_sub, lift_s);
                                            pc_tot = comp_fused_pieces(td, pc_tot, pc_l);
                                            cur_pt.frac = f_sub;
                                            rem -= t_sub;
                                            continue;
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
                                        } else if (z_cur as i128) >= z_floor {
                                            rem.min(
                                                (((z_cur as i128) - z_floor) / (-net_dz) + 1)
                                                    as u64,
                                            )
                                        } else {
                                            0
                                        };
                                        if t_skip >= 1 {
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
                                                let pc_j = Self::lift_piece_by(
                                                    td,
                                                    FusedPiece::ZeroRay {
                                                        min_z: req_u,
                                                        slope_sh: sh_i64,
                                                    },
                                                    lift_s,
                                                );
                                                cur_pt.frac = PieceSLPSolver::shift_z_signed(
                                                    td,
                                                    cur_pt.frac,
                                                    -delta,
                                                );
                                                pc_tot = comp_fused_pieces(td, pc_tot, pc_j);
                                                rem -= t_skip;
                                                self.h8_steps_skipped =
                                                    self.h8_steps_skipped.saturating_add(t_skip);
                                                continue;
                                            }
                                        }
                                    }
                                }
                            }
                            let (pc1, y1) =
                                self.eval_core_inner(td, words, base_g, cur_pt, false, ops, max_dag);
                            if self.budget_hit {
                                break;
                            }
                            if let Some((pj, yj, used, is_cell)) =
                                try_fixed_germ_jump(td, pc1, cur_pt, rem)
                            {
                                if is_cell {
                                    self.h8_cell_germ_jumps += 1;
                                }
                                self.h8_steps_skipped = self
                                    .h8_steps_skipped
                                    .saturating_add(used.saturating_sub(1));
                                pc_tot = comp_fused_pieces(td, pc_tot, pj);
                                cur_pt = yj;
                                rem -= used;
                                continue;
                            }
                            pc_tot = comp_fused_pieces(td, pc_tot, pc1);
                            cur_pt = y1;
                            rem -= 1;
                        }
                        return (pc_tot, cur_pt);
                    }
                }
            }
        }

        // Case 1: Unit-slot `(0, 1]` `SlotBandForm` orbit jump (including disjoint-slot projection!)
        if let Some(bf) = bf_opt {
            if let Some(raw_bn_id) = bf.c {
                if let Some(bn_id) = self.project_unit_band(raw_bn_id) {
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
                            let bn_z_lo = self.slot_pool[bn_id].z_lo;
                            let bn_z_hi = self.slot_pool[bn_id].z_hi;
                            let mut cur_pt = pt0;
                            let mut pc_total = FusedPiece::Ray {
                                min_slot: 0,
                                shift: 0,
                            };
                            let mut rem = total_steps;
                            while rem > 0 && !self.budget_hit {
                                if cur_pt.slot == 0 && net_dz != 0 {
                                    if let Some(z_cur) = SymbolicCombSolver::z_count(td, cur_pt.frac)
                                    {
                                        let z_cur_i = z_cur as i128;
                                        let z1 = z_cur_i - (a_pre as i128);
                                        if z_cur >= req_pre
                                            && z1 < (bn_z_lo as i128)
                                            && z1 >= (req_post as i128)
                                        {
                                            let t_skip: u64 = if net_dz > 0 {
                                                rem.min(
                                                    (((bn_z_lo as i128) - 1 - z1) / net_dz + 1)
                                                        as u64,
                                                )
                                            } else {
                                                let z_floor = (req_pre as i128)
                                                    .max((req_post as i128) + (a_pre as i128));
                                                if z_cur_i >= z_floor {
                                                    rem.min(
                                                        ((z_cur_i - z_floor) / (-net_dz) + 1) as u64,
                                                    )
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
                                                    self.h8_steps_skipped =
                                                        self.h8_steps_skipped.saturating_add(t_skip);
                                                    continue;
                                                }
                                            }
                                        }
                                        if z_cur >= req_pre
                                            && z1 >= (bn_z_hi as i128)
                                            && z1 >= (req_post as i128)
                                        {
                                            let z_floor = (req_pre as i128)
                                                .max((req_post as i128) + (a_pre as i128))
                                                .max((bn_z_hi as i128) + (a_pre as i128));
                                            let t_skip: u64 = if net_dz > 0 {
                                                rem
                                            } else if z_cur_i >= z_floor {
                                                rem.min(
                                                    ((z_cur_i - z_floor) / (-net_dz) + 1) as u64,
                                                )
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
                                                    self.h8_steps_skipped =
                                                        self.h8_steps_skipped.saturating_add(t_skip);
                                                    continue;
                                                }
                                            }
                                        }
                                        if z_cur >= req_pre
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
                                                continue;
                                            }
                                        }
                                    }
                                }
                                let (pc1, y1) = self.eval_core_inner(
                                    td, words, base_g, cur_pt, false, ops, max_dag,
                                );
                                if self.budget_hit {
                                    break;
                                }
                                if let Some((pj, yj, used, is_cell)) =
                                    try_fixed_germ_jump(td, pc1, cur_pt, rem)
                                {
                                    if is_cell {
                                        self.h8_cell_germ_jumps += 1;
                                    }
                                    self.h8_steps_skipped = self
                                        .h8_steps_skipped
                                        .saturating_add(used.saturating_sub(1));
                                    pc_total = comp_fused_pieces(td, pc_total, pj);
                                    cur_pt = yj;
                                    rem -= used;
                                    continue;
                                }
                                pc_total = comp_fused_pieces(td, pc_total, pc1);
                                cur_pt = y1;
                                rem -= 1;
                            }
                            return (pc_total, cur_pt);
                        }
                    }
                } else if self.slot_pool[raw_bn_id].s_lo >= 1 {
                    let bn_id = raw_bn_id;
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
                            let bn_slo = self.slot_pool[bn_id].s_lo;
                            let bn_shi = self.slot_pool[bn_id].s_hi;
                            let mut cur_pt = pt0;
                            let mut pc_total = FusedPiece::Ray {
                                min_slot: 0,
                                shift: 0,
                            };
                            let mut rem = total_steps;
                            while rem > 0 && !self.budget_hit {
                                let s_cur = cur_pt.slot;
                                let s1 = (s_cur as i128) + (d_pre as i128);
                                if s_cur >= r_pre
                                    && s1 >= (bn_slo as i128)
                                    && s1 < (bn_shi as i128)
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
                                        continue;
                                    }
                                }
                                let (pc1, y1) = self.eval_core_inner(
                                    td, words, base_g, cur_pt, false, ops, max_dag,
                                );
                                if self.budget_hit {
                                    break;
                                }
                                if let Some((pj, yj, used, is_cell)) =
                                    try_fixed_germ_jump(td, pc1, cur_pt, rem)
                                {
                                    if is_cell {
                                        self.h8_cell_germ_jumps += 1;
                                    }
                                    self.h8_steps_skipped = self
                                        .h8_steps_skipped
                                        .saturating_add(used.saturating_sub(1));
                                    pc_total = comp_fused_pieces(td, pc_total, pj);
                                    cur_pt = yj;
                                    rem -= used;
                                    continue;
                                }
                                pc_total = comp_fused_pieces(td, pc_total, pc1);
                                cur_pt = y1;
                                rem -= 1;
                            }
                            return (pc_total, cur_pt);
                        }
                    }
                }
            }
        }

        // Fallback orbit loop with full `O(log rem)` `FixedGermJump` (cures `dpn_f9_v9`!)
        let mut cur_pt = pt0;
        let mut pc_total = FusedPiece::Ray {
            min_slot: 0,
            shift: 0,
        };
        let mut rem = total_steps;
        while rem > 0 && !self.budget_hit {
            let (pc1, y1) = self.eval_core_inner(td, words, base_g, cur_pt, false, ops, max_dag);
            if self.budget_hit {
                break;
            }
            if let Some((pj, yj, used, is_cell)) = try_fixed_germ_jump(td, pc1, cur_pt, rem) {
                if is_cell {
                    self.h8_cell_germ_jumps += 1;
                }
                self.h8_steps_skipped = self
                    .h8_steps_skipped
                    .saturating_add(used.saturating_sub(1));
                pc_total = comp_fused_pieces(td, pc_total, pj);
                cur_pt = yj;
                rem -= used;
                continue;
            }
            pc_total = comp_fused_pieces(td, pc_total, pc1);
            cur_pt = y1;
            rem -= 1;
        }
        (pc_total, cur_pt)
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
            if self.budget_hit {
                break;
            }
            let (pc, y) = self.eval_core_inner(td, words, w, cur_pt, false, ops, max_dag);
            cur_pt = y;
            pc_acc = comp_fused_pieces(td, pc_acc, pc);
        }
        (pc_acc, cur_pt)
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
        if self.tick_budget() {
            return (
                FusedPiece::Ray {
                    min_slot: 0,
                    shift: 0,
                },
                pt,
            );
        }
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

        // Huge symbolic DAG fast-path (`Slot1TrapDAG(50)` / `OpenBoxLiftTowerDAG(50)`)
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
                if !self.budget_hit {
                    self.h5.h4.conj_pow_jumps += 1;
                    self.h5.h4.base.cache_insert(td, k, pc, is_top_level);
                }
                return (pc, y);
            }
            if let Some(bf) = self.get_band_form(td, words, k, true, ops, max_dag) {
                if let Some(bn_id) = bf.c {
                    let res_id = self.mk_residual_band(bf.r_l, bn_id, bf.r_r);
                    if let Some((pc, y)) =
                        self.eval_slot_band_shifted(td, words, res_id, 0, pt, ops, max_dag)
                    {
                        return (pc, y);
                    }
                }
            }
        }

        // 0. Exact `O(1)` free-group identity elimination (including `lift` fusion cancellations!)
        let cf = self.fg.canon(words, k).0;
        if cf == 0 {
            self.h8_fg_id_hits += 1;
            self.h5.h4.base.total_hits += 1;
            return (
                FusedPiece::Ray {
                    min_slot: 0,
                    shift: 0,
                },
                pt,
            );
        }

        // 1. Flat `GateIntervalTree` cache hit
        if let Some((pc, y)) = self
            .h5
            .h4
            .base
            .cache
            .get_mut(&k)
            .and_then(|tree| tree.lookup(td, pt))
        {
            self.h5.h4.base.total_hits += 1;
            *max_dag = (*max_dag)
                .max(td.dag_size(y.frac))
                .max(FusedDetLCRangeTable::piece_dag_size(td, pc));
            return (pc, y);
        }

        // 2. Exact `O(1)` reduced `top_node` & `z_node` ray shortcuts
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
                    return (pc, y);
                }
            }
        }

        self.rec_depth += 1;

        // 3. WEAPON A: Generalized `m`-ary `ConjPow` + Multi-Slot / Lifted-Slot Orbit + `FixedGermJump`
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
            self.rec_depth -= 1;
            let pm = comp_fused_pieces(td, pc_l, pc_pow);
            let pc = comp_fused_pieces(td, pm, pc_r);
            if !self.budget_hit {
                self.h5.h4.conj_pow_jumps += 1;
                self.h5.h4.base.cache_insert(td, k, pc, is_top_level);
            }
            return (pc, y);
        }

        // 4. WEAPON B: Short nested-cost FG canonical word direct eval
        if self.fg.cost_of_node(cf) <= 32
            && matches!(words[k.unsigned_abs() as usize], WireOp::Cat(_, _))
        {
            self.h8_fg_eval_hits += 1;
            let out = self.eval_fg_rope(td, words, cf, pt, ops, max_dag);
            self.rec_depth -= 1;
            return out;
        }

        // 5. WEAPON C (HIGHWAY #8 `ResidualBand` — Eliminates `H7`'s `cost <= 48` cliff!):
        //    Accepts non-saturated residuals (`cost < 512`, >10x beyond `H7`'s 48 cliff!) while
        //    preserving `WireOp` `Cat`/`ConjPow` structure when a giant `>= 512`-cost un-decomposed
        //    sub-gate would otherwise be flattened into an opaque `fg_rope`!
        if let Some(bf) = self.get_band_form(td, words, k, false, ops, max_dag) {
            if let Some(bn_id) = bf.c {
                let c_l = self.fg.cost_of_node(bf.r_l.0);
                let c_r = self.fg.cost_of_node(bf.r_r.0);
                if c_l < 512 && c_r < 512 {
                    if c_l > 48 || c_r > 48 {
                        self.h8_residual_cliff_saves += 1;
                    }
                    let res_id = self.mk_residual_band(bf.r_l, bn_id, bf.r_r);
                    if let Some((pc, y)) =
                        self.eval_slot_band_shifted(td, words, res_id, 0, pt, ops, max_dag)
                    {
                        self.rec_depth -= 1;
                        *max_dag = (*max_dag)
                            .max(td.dag_size(y.frac))
                            .max(FusedDetLCRangeTable::piece_dag_size(td, pc));
                        return (pc, y);
                    }
                }
            }
        }

        // 5b. Highway #5 (`PieceSLP`) fallback (preserves `100%` H5/H6 zero regression!)
        if !self.budget_hit {
            if let Some(slp_id) = self.h5.get_slp_node(td, words, k, ops, max_dag) {
                if self.h5.slp_pool[slp_id].kind == SlpKind::Comp {
                    if let Some((pc, y)) = self.h5.eval_slp_node(td, words, slp_id, pt, ops, max_dag)
                    {
                        self.rec_depth -= 1;
                        return (pc, y);
                    }
                }
            }
            if let Some(sdesc) = self.h5.get_slp_step_desc(td, words, k, ops, max_dag) {
                if let Some((pc, y, _, _)) =
                    self.h5.eval_slp_step_once(td, words, sdesc, pt, ops, max_dag)
                {
                    self.rec_depth -= 1;
                    return (pc, y);
                }
            }
        }

        // 6. Structural recursion (staying inside Highway #8!)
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
                if self.budget_hit {
                    self.rec_depth -= 1;
                    return (pu, y1);
                }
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
        self.rec_depth -= 1;
        if !self.budget_hit {
            *max_dag = (*max_dag)
                .max(td.dag_size(y.frac))
                .max(FusedDetLCRangeTable::piece_dag_size(td, pc));
            self.h5.h4.base.cache_insert(td, k, pc, is_top_level);
        }
        (pc, y)
    }

    /// Evaluate `words[k]` at arbitrary dyadic point `pt` with Highway #8 (`Highway8Solver`).
    pub fn eval_point_online(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        k: i32,
        pt: DetLCBitPoint,
    ) -> (FusedPiece, DetLCBitPoint, u64, usize) {
        self.op_budget = u64::MAX;
        self.query_ops = 0;
        self.budget_hit = false;
        self.rec_depth = 0;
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

    /// Budgeted `TopSign(g) = cmp(g(1), 1)` for lockstep dovetailed `DualViewH8` (`P0_R1 || M0`):
    /// Returns `Ok((sgn, ops))` if completed within `budget`, or `Err(ops_used)` cleanly without
    /// inserting incomplete composite pieces!
    pub fn eval_topsign_budgeted(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        k: i32,
        budget: u64,
    ) -> Result<(i8, u64), u64> {
        self.op_budget = budget;
        self.query_ops = 0;
        self.budget_hit = false;
        self.rec_depth = 0;
        if k == 0 {
            return Ok((0, 1));
        }
        if self.fg.canon(words, k).0 == 0 {
            self.h8_fg_id_hits += 1;
            return Ok((0, 1));
        }
        self.h5.h4.base.sync_sq_info(words);
        self.h5.h4.base.total_queries += 1;
        let prev_owner = td.set_active_owner(DETLC_OWNER_BIT);
        let facs = self.h5.h4.base.peel_topsign_factors(words, k);
        if facs.is_empty() {
            td.set_active_owner(prev_owner);
            return Ok((0, 1));
        }
        let mut cur_pt = DetLCBitPoint::ONE;
        let mut tot_ops = 0u64;
        let mut max_dag = 0usize;
        for f in facs {
            let (_, y) =
                self.eval_core_inner(td, words, f, cur_pt, true, &mut tot_ops, &mut max_dag);
            if self.budget_hit {
                td.set_active_owner(prev_owner);
                return Err(self.query_ops.max(tot_ops));
            }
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
        Ok((sgn, tot_ops.max(1)))
    }
}

// =============================================================================
// 5. PR #10 Causal Birth-Slot Screen Diagnostic Tracker (`Pr10ScreenTracker`)
// =============================================================================

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum Pr10ScreenClass {
    Passive,
    NoPair,
    Distinct,
    Unresolved,
}

impl Pr10ScreenClass {
    pub fn as_str(self) -> &'static str {
        match self {
            Pr10ScreenClass::Passive => "passive",
            Pr10ScreenClass::NoPair => "no-pair",
            Pr10ScreenClass::Distinct => "distinct",
            Pr10ScreenClass::Unresolved => "unresolved",
        }
    }
}

#[derive(Clone, Debug, Default)]
struct Pr10FanState {
    cuts: Vec<u64>,                  // LN birth timestamps
    records: Vec<(u64, u64, u8)>,    // (step_idx, other_first_birth, slot_bit)
}

/// Non-intrusive PR #10 Causal Birth-Slot Screen Diagnostic Tracker (`passive`, `no-pair`,
/// `distinct`, `unresolved`) + exact tracking cost (`screen_ops`, `max_cuts_len`, `max_records_len`)!
#[derive(Clone, Debug, Default)]
pub struct Pr10ScreenTracker {
    states: BTreeMap<u32, Pr10FanState>,
    pub passive_count: u64,
    pub no_pair_count: u64,
    pub distinct_count: u64,
    pub unresolved_count: u64,
    pub screen_violations: u64,
    pub total_screen_ops: u64,
    pub max_screen_ops: u64,
    pub max_cuts_len: usize,
    pub max_records_len: usize,
    pub peak_1q_ops: u64,
    pub peak_1q_step: u64,
    pub peak_1q_class: Option<Pr10ScreenClass>,
}

impl Pr10ScreenTracker {
    pub fn init_from_graph(g: &S8Graph) -> Self {
        let mut t = Self::default();
        for (&nid, nd) in &g.nodes {
            if nd.tag == S8Tag::N {
                t.states.insert(nid, Pr10FanState::default());
            }
        }
        t
    }

    fn move_state(&mut self, base: &Pr10FanState, step_idx: u64, mark: bool, other: Option<&Pr10FanState>, slot: u8) -> Pr10FanState {
        let mut out = base.clone();
        if mark {
            out.cuts.push(step_idx);
        }
        if let Some(o) = other {
            if !o.cuts.is_empty() && !out.cuts.is_empty() {
                out.records.push((step_idx, o.cuts[0], slot));
            }
        }
        if out.cuts.len() > self.max_cuts_len {
            self.max_cuts_len = out.cuts.len();
        }
        if out.records.len() > self.max_records_len {
            self.max_records_len = out.records.len();
        }
        out
    }

    pub fn classify_pn(&mut self, p_id: u32, q_id: u32) -> (Pr10ScreenClass, u64) {
        let p = self.states.get(&p_id).cloned().unwrap_or_default();
        let q = self.states.get(&q_id).cloned().unwrap_or_default();
        let mut ops = 1u64;
        let cls = if q.cuts.is_empty() {
            Pr10ScreenClass::Passive
        } else {
            ops += 1;
            if p.cuts.is_empty() || p.cuts[0] != q.cuts[0] {
                Pr10ScreenClass::Distinct
            } else {
                let lim = p.records.len().min(q.records.len());
                let mut k = 0usize;
                while k < lim && p.records[k] == q.records[k] {
                    k += 1;
                    ops += 1;
                }
                ops += 1;
                let mut slots: BTreeSet<(u64, u8)> = BTreeSet::new();
                for &(_, birth, r) in &p.records[k..] {
                    slots.insert((birth, r));
                    ops += 1;
                }
                let mut found_opp = false;
                for &(_, birth, r) in &q.records[k..] {
                    ops += 1;
                    if slots.contains(&(birth, 1 - r)) {
                        found_opp = true;
                        break;
                    }
                }
                if found_opp {
                    Pr10ScreenClass::Unresolved
                } else {
                    Pr10ScreenClass::NoPair
                }
            }
        };
        match cls {
            Pr10ScreenClass::Passive => self.passive_count += 1,
            Pr10ScreenClass::NoPair => self.no_pair_count += 1,
            Pr10ScreenClass::Distinct => self.distinct_count += 1,
            Pr10ScreenClass::Unresolved => self.unresolved_count += 1,
        }
        self.total_screen_ops += ops;
        if ops > self.max_screen_ops {
            self.max_screen_ops = ops;
        }
        (cls, ops)
    }

    pub fn verify_and_record_peak(&mut self, cls: Pr10ScreenClass, sgn: i8, step: u64, q_ops: u64) {
        let violated = match cls {
            Pr10ScreenClass::Passive => sgn != 1,
            Pr10ScreenClass::NoPair => sgn != 0,
            Pr10ScreenClass::Distinct => sgn == 0,
            Pr10ScreenClass::Unresolved => false,
        };
        if violated {
            self.screen_violations += 1;
        }
        if q_ops >= self.peak_1q_ops {
            self.peak_1q_ops = q_ops;
            self.peak_1q_step = step;
            self.peak_1q_class = Some(cls);
        }
    }

    pub fn update_after_step(
        &mut self,
        i_p: u32,
        j_p: u32,
        a: S8Tag,
        b: S8Tag,
        pn_is_ann: bool,
        pre_nid: u32,
        step_idx: u64,
    ) {
        let p_st = self.states.remove(&i_p);
        let q_st = self.states.remove(&j_p);
        if a == S8Tag::P && b == S8Tag::N {
            if !pn_is_ann {
                let p = p_st.unwrap_or_default();
                let q = q_st.unwrap_or_default();
                for r in 0..2u32 {
                    let c_st = self.move_state(&q, step_idx, false, Some(&p), r as u8);
                    let f_st = self.move_state(&p, step_idx, false, Some(&q), r as u8);
                    self.states.insert(pre_nid + r, c_st);
                    self.states.insert(pre_nid + 2 + r, f_st);
                }
            }
        } else if a == S8Tag::L && b == S8Tag::N {
            let q = q_st.unwrap_or_default();
            let ns = self.move_state(&q, step_idx, true, None, 0);
            self.states.insert(pre_nid + 2, ns.clone());
            self.states.insert(pre_nid + 3, ns);
        } else if a == S8Tag::P && b == S8Tag::A {
            let p = p_st.unwrap_or_default();
            let ns = self.move_state(&p, step_idx, false, None, 0);
            self.states.insert(pre_nid + 2, ns.clone());
            self.states.insert(pre_nid + 3, ns);
        } else if a == S8Tag::H && (b == S8Tag::P || b == S8Tag::N) {
            if let Some(q) = q_st {
                self.states.insert(pre_nid, q);
            }
        } else if a == S8Tag::P && b == S8Tag::K {
            if let Some(p) = p_st {
                self.states.insert(pre_nid + 2, p);
            }
        }
    }
}

// =============================================================================
// 6. Budget-Dovetailed `DualViewH8` (`P0_R1 || M0`) Closed-UTLC Runner
// =============================================================================

#[derive(Clone, Debug)]
pub struct Highway8CaseResult {
    pub name: String,
    pub sched: String,
    pub ast_size: usize,
    pub d_max: i64,
    pub steps: u64,
    pub halted: bool,
    pub pn_queries: u64,
    pub ann: u64,
    pub comm: u64,
    pub pn_hash: u64,
    /// Strict honest Highway #8 peak width across the active dovetailed views!
    pub w_h8: usize,
    pub w_p0r1: usize,
    pub w_raw: usize,
    pub w_fg_max: usize,
    pub w_be_max: usize,
    pub total_ops: u64,
    pub max_1q_ops: u64,
    pub p0r1_wins: u64,
    pub raw_wins: u64,
    pub o1_id_wins: u64,
    pub p0r1_collapses: u64,
    pub pot_checks: u64,
    pub pot_violations: u64,
    pub residual_cliff_saves: u64,
    pub lift_fusions: u64,
    pub cell_germ_jumps: u64,
    pub steps_skipped: u64,
    // PR #10 Causal Birth-Slot Screen Diagnostics (reported honestly!)
    pub pr10_passive: u64,
    pub pr10_no_pair: u64,
    pub pr10_distinct: u64,
    pub pr10_unresolved: u64,
    pub pr10_screen_violations: u64,
    pub pr10_total_screen_ops: u64,
    pub pr10_max_cuts_len: usize,
    pub pr10_max_records_len: usize,
    pub pr10_peak_1q_class: String,
    // Parity & audit
    pub flat_steps_checked: u64,
    pub flat_parity_exact: Option<bool>,
    pub dual_parity_checked: u64,
    pub mismatches: u64,
    pub leaks: u64,
    pub wall_h8_ms: f64,
}

fn init_potentials_maps(
    arena: &TermArena,
    root: TermId,
    expected_nid: u32,
) -> (BTreeMap<S8Port, i64>, BTreeMap<u32, i64>) {
    let mut phi = BTreeMap::new();
    let mut phi_src = BTreeMap::new();
    let mut nid_cur = 0u32;

    fn go(
        arena: &TermArena,
        tid: TermId,
        depth: i64,
        nid_cur: &mut u32,
        phi: &mut BTreeMap<S8Port, i64>,
        phi_src: &mut BTreeMap<u32, i64>,
    ) -> Vec<(u32, i64)> {
        match arena.nodes[tid.0 as usize] {
            TermNode::Var(k) => vec![(k, depth)],
            TermNode::Lam(b) => {
                let vs = go(arena, b, depth + 1, nid_cur, phi, phi_src);
                let lid = *nid_cur;
                *nid_cur += 1;
                phi.insert((S8Loc::Nd(lid), 0), depth);
                phi.insert((S8Loc::Nd(lid), 1), depth + 1);
                phi.insert((S8Loc::Nd(lid), 2), depth + 1);
                if !vs.iter().any(|&(j, _)| j == 0) {
                    let eid = *nid_cur;
                    *nid_cur += 1;
                    phi.insert((S8Loc::Nd(eid), 0), depth + 1);
                }
                vs.into_iter()
                    .filter_map(|(j, dep)| if j == 0 { None } else { Some((j - 1, dep)) })
                    .collect()
            }
            TermNode::App(f, a) => {
                let vf = go(arena, f, depth, nid_cur, phi, phi_src);
                let va = go(arena, a, depth, nid_cur, phi, phi_src);
                let aid = *nid_cur;
                *nid_cur += 1;
                phi.insert((S8Loc::Nd(aid), 0), depth);
                phi.insert((S8Loc::Nd(aid), 1), depth);
                phi.insert((S8Loc::Nd(aid), 2), depth);
                let mut vs: Vec<(u32, i64)> = vf
                    .iter()
                    .copied()
                    .filter(|&(k, _)| !va.iter().any(|&(j, _)| j == k))
                    .collect();
                for (j, dep) in va {
                    if vf.iter().any(|&(jj, _)| jj == j) {
                        let did = *nid_cur;
                        *nid_cur += 1;
                        phi.insert((S8Loc::Nd(did), 0), depth);
                        phi.insert((S8Loc::Nd(did), 1), depth);
                        phi.insert((S8Loc::Nd(did), 2), depth);
                        phi_src.insert(did, depth - (j as i64));
                        vs.push((j, depth));
                    } else {
                        vs.push((j, dep));
                    }
                }
                vs
            }
        }
    }

    let _ = go(arena, root, 0, &mut nid_cur, &mut phi, &mut phi_src);
    let kid = nid_cur;
    nid_cur += 1;
    assert_eq!(nid_cur, expected_nid);
    phi.insert((S8Loc::Root, 0), 0);
    phi.insert((S8Loc::Nd(kid), 0), 0);
    phi.insert((S8Loc::Nd(kid), 1), 0);
    (phi, phi_src)
}

/// Runs a closed-UTLC term under **Highway #8 Budget-Dovetailed `DualViewH8` (`P0_R1 || M0`)**
/// with live `PotBandOK` auditing (`0` violations), PR #10 causal birth-slot screen diagnostics,
/// optional dual-view parity checks, and optional exact flat `FusedDetLCRangeTable` lockstep parity!
pub fn run_highway8_dualview_utlc_case(
    name: &str,
    arena: &TermArena,
    root: TermId,
    sched: H6Sched,
    max_steps: u64,
    flat_check_steps: u64,
) -> Highway8CaseResult {
    assert!(arena.is_closed(root), "Open term in run_highway8_dualview_utlc_case: {}", name);
    let t0 = Instant::now();
    let ast_size = arena.ast_size(root);
    let d_max = term_lam_depth(arena, root) as i64;

    // Two synchronized `BF` graphs: `g_p0` (`70C1` O(1) `P0_R1` collapsed) & `g_raw` (untouched `M0`)
    let mut g_p0 = S8Graph::compile_colors_order(arena, root);
    let mut g_raw = S8Graph::compile_colors_order(arena, root);
    let (mut phi, mut phi_src) = init_potentials_maps(arena, root, g_p0.next_nid());
    let mut b_memo: BTreeMap<i32, (i64, i64)> = BTreeMap::new();

    let mut td_p0 = TurboDetLC::new();
    let mut eng_p0 = Highway8Solver::new();
    let mut td_raw = TurboDetLC::new();
    let mut eng_raw = Highway8Solver::new();
    let mut screen = Pr10ScreenTracker::init_from_graph(&g_raw);

    let mut pot_checks = 0u64;
    let mut pot_violations = 0u64;
    let mut p0r1_collapses = 0u64;

    let check_pot = |ops: &[WireOp],
                     bm: &mut BTreeMap<i32, (i64, i64)>,
                     pa: i64,
                     pb: i64,
                     w: i32,
                     pc: &mut u64,
                     pv: &mut u64| {
        let (r, d) = word_band_bound(ops, w, bm);
        *pc += 1;
        if !(pa >= 0 && pa <= d_max && pb >= 0 && pb <= d_max && d == pb - pa && r <= pa + 1) {
            *pv += 1;
        }
    };

    let collapse_ports = |g: &mut S8Graph,
                          phi: &BTreeMap<S8Port, i64>,
                          bm: &mut BTreeMap<i32, (i64, i64)>,
                          ports: &[S8Port],
                          pc: &mut u64,
                          pv: &mut u64,
                          cols: &mut u64| {
        for &p in ports {
            let Some(&(dst, w)) = g.mates.get(&p) else {
                continue;
            };
            let fe_a = is_free_end_port(g, p);
            let fe_b = is_free_end_port(g, dst);
            if !fe_a && !fe_b {
                continue;
            }
            let pa = phi[&p];
            let pb = phi[&dst];
            check_pot(&g.words.ops, bm, pa, pb, w, pc, pv);
            let (w_new, d0, d1) = try_p0_r1_collapse_wire(g, pa, fe_a, pb, fe_b, w, bm);
            if w_new != w {
                if d0 || d1 {
                    *cols += 1;
                }
                g.mates.insert(p, (dst, w_new));
                g.mates.insert(dst, (p, -w_new));
                check_pot(&g.words.ops, bm, pa, pb, w_new, pc, pv);
            }
        }
    };

    let init_ports: Vec<S8Port> = g_p0.mates.keys().copied().collect();
    collapse_ports(
        &mut g_p0,
        &phi,
        &mut b_memo,
        &init_ports,
        &mut pot_checks,
        &mut pot_violations,
        &mut p0r1_collapses,
    );

    let mut h8_signs: Vec<i8> = Vec::new();
    let mut total_ops = 0u64;
    let mut max_1q_ops = 0u64;
    let mut pn_queries = 0u64;
    let mut ann = 0u64;
    let mut comm = 0u64;
    let mut pn_hash = 0xcbf2_9ce4_8422_2325_u64;
    let mut p0r1_wins = 0u64;
    let mut raw_wins = 0u64;
    let mut o1_id_wins = 0u64;
    let mut dual_parity_checked = 0u64;
    let mut mismatches = 0u64;
    let mut prefer_p0 = true;

    let mut steps = 0u64;
    while !g_p0.todo.is_empty() && steps < max_steps {
        move_selected_to_front_h6(&mut g_p0, sched);
        move_selected_to_front_h6(&mut g_raw, sched);
        let &(i_p, j_p) = g_p0.todo.front().unwrap();
        let &(i_r, j_r) = g_raw.todo.front().unwrap();
        if (i_p, j_p) != (i_r, j_r) {
            mismatches += 1;
            break;
        }
        let ni_p = g_p0.nodes[&i_p];
        let nj_p = g_p0.nodes[&j_p];
        let ni_r = g_raw.nodes[&i_r];
        let nj_r = g_raw.nodes[&j_r];
        let a = ni_p.tag;
        let b = nj_p.tag;
        let ar_a = a.aux_pols().len();
        let ar_b = b.aux_pols().len();

        let mut phi_i = [0i64; 3];
        for k in 0..=ar_a {
            phi_i[k] = phi[&(S8Loc::Nd(i_p), k as u8)];
        }
        let mut phi_j = [0i64; 3];
        for k in 0..=ar_b {
            phi_j[k] = phi[&(S8Loc::Nd(j_p), k as u8)];
        }
        let src_i = phi_src.get(&i_p).copied();
        let src_j = phi_src.get(&j_p).copied();

        let mut touched: Vec<S8Port> = Vec::with_capacity(12);
        for k in 1..=ar_a {
            if let Some(&(dst, _)) = g_p0.mates.get(&(S8Loc::Nd(i_p), k as u8)) {
                touched.push(dst);
            }
        }
        for k in 1..=ar_b {
            if let Some(&(dst, _)) = g_p0.mates.get(&(S8Loc::Nd(j_p), k as u8)) {
                touched.push(dst);
            }
        }

        let pre_nid = g_p0.next_nid();
        let mut pn_is_ann = false;

        if a == S8Tag::P && b == S8Tag::N {
            pn_queries += 1;
            let (s_cls, _) = screen.classify_pn(i_p, j_p);

            let we_p = g_p0.mates[&(S8Loc::Nd(i_p), 0)].1;
            let gw_p0 = g_p0.words.cat(ni_p.fw, we_p);
            let gw_p = g_p0.words.cat(gw_p0, -nj_p.fw);
            let we_r = g_raw.mates[&(S8Loc::Nd(i_r), 0)].1;
            let gw_r0 = g_raw.words.cat(ni_r.fw, we_r);
            let gw_r = g_raw.words.cat(gw_r0, -nj_r.fw);

            check_pot(
                &g_p0.words.ops,
                &mut b_memo,
                src_i.unwrap(),
                src_j.unwrap(),
                gw_p,
                &mut pot_checks,
                &mut pot_violations,
            );

            // Budget-Dovetailed Dual-View (`P0_R1 || M0`) Resolution:
            // 1. O(1) exact free-group identity check on BOTH views!
            let (sgn, q_ops) = if eng_p0.fg.canon(&g_p0.words.ops, gw_p).0 == 0
                || eng_raw.fg.canon(&g_raw.words.ops, gw_r).0 == 0
            {
                o1_id_wins += 1;
                (0i8, 1u64)
            } else {
                // 2. Doubling-quantum budget dovetailing (`128, 256, 512, ...`)!
                //    Guarantees `ops <= 2 * min(cost_p0r1, cost_raw) + O(log min)`!
                let mut quantum = 128u64;
                let mut spent = 0u64;
                let mut resolved: Option<(i8, bool)> = None;
                while resolved.is_none() {
                    if prefer_p0 {
                        match eng_p0.eval_topsign_budgeted(&mut td_p0, &g_p0.words.ops, gw_p, quantum) {
                            Ok((s, u_ops)) => {
                                spent += u_ops;
                                resolved = Some((s, true));
                            }
                            Err(u_ops) => {
                                spent += u_ops;
                                match eng_raw.eval_topsign_budgeted(&mut td_raw, &g_raw.words.ops, gw_r, quantum) {
                                    Ok((s, r_ops)) => {
                                        spent += r_ops;
                                        resolved = Some((s, false));
                                    }
                                    Err(r_ops) => {
                                        spent += r_ops;
                                        quantum = quantum.saturating_mul(2);
                                    }
                                }
                            }
                        }
                    } else {
                        match eng_raw.eval_topsign_budgeted(&mut td_raw, &g_raw.words.ops, gw_r, quantum) {
                            Ok((s, r_ops)) => {
                                spent += r_ops;
                                resolved = Some((s, false));
                            }
                            Err(r_ops) => {
                                spent += r_ops;
                                match eng_p0.eval_topsign_budgeted(&mut td_p0, &g_p0.words.ops, gw_p, quantum) {
                                    Ok((s, u_ops)) => {
                                        spent += u_ops;
                                        resolved = Some((s, true));
                                    }
                                    Err(u_ops) => {
                                        spent += u_ops;
                                        quantum = quantum.saturating_mul(2);
                                    }
                                }
                            }
                        }
                    }
                    if quantum > 10_000_000 {
                        // Safety fallback (unbounded)
                        let (s, u_ops) = eng_raw
                            .eval_topsign_budgeted(&mut td_raw, &g_raw.words.ops, gw_r, u64::MAX)
                            .unwrap();
                        spent += u_ops;
                        resolved = Some((s, false));
                    }
                }
                let (s, p0_won) = resolved.unwrap();
                if p0_won {
                    p0r1_wins += 1;
                    prefer_p0 = true;
                } else {
                    raw_wins += 1;
                    prefer_p0 = false;
                }
                // Spot-check strict dual-view parity on early queries (`steps < 80`)!
                if steps < 80 {
                    let other_res = if p0_won {
                        eng_raw.eval_topsign_budgeted(&mut td_raw, &g_raw.words.ops, gw_r, 4096)
                    } else {
                        eng_p0.eval_topsign_budgeted(&mut td_p0, &g_p0.words.ops, gw_p, 4096)
                    };
                    if let Ok((s_other, _)) = other_res {
                        dual_parity_checked += 1;
                        if s_other != s {
                            mismatches += 1;
                        }
                    }
                }
                (s, spent)
            };

            total_ops += q_ops;
            if q_ops > max_1q_ops {
                max_1q_ops = q_ops;
            }
            screen.verify_and_record_peak(s_cls, sgn, steps, q_ops);
            pn_hash = (pn_hash ^ (((sgn as i32 + 2) & 0xFF) as u64)).wrapping_mul(0x100000001b3);
            h8_signs.push(sgn);
            if ni_p.orig != nj_p.orig && sgn == 0 {
                mismatches += 1;
            }
            pn_is_ann = sgn == 0;
            if pn_is_ann {
                ann += 1;
            } else {
                comm += 1;
            }
        }

        if g_p0.fire_step(pn_is_ann, false).is_none()
            || g_raw.fire_step(pn_is_ann, false).is_none()
        {
            break;
        }
        let post_nid = g_p0.next_nid();
        screen.update_after_step(i_p, j_p, a, b, pn_is_ann, pre_nid, steps);

        // Update potentials across all 10 BF rules
        if a == S8Tag::Ep || b == S8Tag::En {
            let (cnt, arr) = if a == S8Tag::Ep { (ar_b, &phi_j) } else { (ar_a, &phi_i) };
            for k in 0..cnt {
                phi.insert((S8Loc::Nd(pre_nid + k as u32), 0), arr[k + 1]);
            }
        } else if a == S8Tag::L && b == S8Tag::K {
            let (h, x, y) = (pre_nid, pre_nid + 1, pre_nid + 2);
            phi.insert((S8Loc::Nd(h), 0), phi_i[0]);
            phi.insert((S8Loc::Nd(h), 1), phi_i[0] + 1);
            phi.insert((S8Loc::Nd(h), 2), phi_i[0] + 1);
            phi.insert((S8Loc::Nd(x), 0), phi_i[0] + 1);
            phi.insert((S8Loc::Nd(x), 1), phi_i[0] + 1);
            phi.insert((S8Loc::Nd(y), 0), phi_i[0] + 1);
            phi.insert((S8Loc::Nd(y), 1), phi_i[0] + 1);
        } else if a == S8Tag::H && b != S8Tag::K {
            let h = pre_nid;
            for k in 0..=ar_b {
                phi.insert((S8Loc::Nd(h), k as u8), phi_j[k]);
            }
            if b == S8Tag::P || b == S8Tag::N {
                phi_src.insert(h, src_j.unwrap());
            }
            for k in 0..ar_b {
                let v = pre_nid + 1 + k as u32;
                phi.insert((S8Loc::Nd(v), 0), phi_j[k + 1]);
                phi.insert((S8Loc::Nd(v), 1), phi_j[k + 1]);
            }
        } else if a == S8Tag::P && b == S8Tag::K {
            let (h, g, v) = (pre_nid, pre_nid + 1, pre_nid + 2);
            phi.insert((S8Loc::Nd(h), 0), phi_i[1]);
            phi.insert((S8Loc::Nd(h), 1), phi_i[1]);
            phi.insert((S8Loc::Nd(g), 0), phi_i[2]);
            phi.insert((S8Loc::Nd(g), 1), phi_i[2]);
            for k in 0..=ar_a {
                phi.insert((S8Loc::Nd(v), k as u8), phi_i[k]);
            }
            phi_src.insert(v, src_i.unwrap());
        } else if a == S8Tag::P && b == S8Tag::N && !pn_is_ann {
            let si = src_i.unwrap();
            let sj = src_j.unwrap();
            for k in 0..2u32 {
                let c = pre_nid + k;
                let f = pre_nid + 2 + k;
                for p in 0..3u8 {
                    phi.insert((S8Loc::Nd(c), p), phi_i[0]);
                    phi.insert((S8Loc::Nd(f), p), phi_j[0]);
                }
                phi_src.insert(c, sj);
                phi_src.insert(f, si);
            }
        } else if a == S8Tag::P && b == S8Tag::A {
            let si = src_i.unwrap();
            for k in 0..2u32 {
                let c = pre_nid + k;
                let f = pre_nid + 2 + k;
                for p in 0..3u8 {
                    phi.insert((S8Loc::Nd(c), p), phi_j[0]);
                    phi.insert((S8Loc::Nd(f), p), phi_j[0]);
                }
                phi_src.insert(f, si);
            }
        } else if a == S8Tag::L && b == S8Tag::N {
            let sj = src_j.unwrap();
            for k in 0..2u32 {
                let c = pre_nid + k;
                let f = pre_nid + 2 + k;
                phi.insert((S8Loc::Nd(c), 0), phi_i[0]);
                phi.insert((S8Loc::Nd(c), 1), phi_i[0] + 1);
                phi.insert((S8Loc::Nd(c), 2), phi_i[0] + 1);
                for p in 0..3u8 {
                    phi.insert((S8Loc::Nd(f), p), phi_i[0] + 1);
                }
                phi_src.insert(f, sj);
            }
        }

        for nid in pre_nid..post_nid {
            if let Some(&nd) = g_p0.nodes.get(&nid) {
                let ar = nd.tag.aux_pols().len();
                for p in 0..=ar {
                    touched.push((S8Loc::Nd(nid), p as u8));
                }
            }
        }
        collapse_ports(
            &mut g_p0,
            &phi,
            &mut b_memo,
            &touched,
            &mut pot_checks,
            &mut pot_violations,
            &mut p0r1_collapses,
        );
        steps += 1;
    }

    let wall_h8_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let halted = g_p0.todo.is_empty();
    let w_p0r1 = eng_p0.max_h8_width();
    let w_raw = eng_raw.max_h8_width();
    let w_h8 = w_p0r1.max(w_raw);
    let w_fg_max = eng_p0.max_fg_width().max(eng_raw.max_fg_width());
    let w_be_max = eng_p0.max_be_width().max(eng_raw.max_be_width());
    let mut leaks = eng_p0.h5.h4.base.leaks
        + eng_raw.h5.h4.base.leaks
        + td_p0.bitwidth_overflows()
        + td_raw.bitwidth_overflows();

    // Optional lockstep flat `FusedDetLCRangeTable` parity verification
    let mut flat_steps_checked = 0u64;
    let mut flat_parity_exact = None;
    if flat_check_steps > 0 {
        let target_fl = steps.min(flat_check_steps);
        let mut g_fl = S8Graph::compile_colors_order(arena, root);
        let mut td_fl = TurboDetLC::new();
        let mut fl = FusedDetLCRangeTable::new();
        let mut fl_signs: Vec<i8> = Vec::new();
        let mut st_fl = 0u64;
        while !g_fl.todo.is_empty() && st_fl < target_fl {
            move_selected_to_front_h6(&mut g_fl, sched);
            let &(i_p, j_p) = g_fl.todo.front().unwrap();
            let ni = g_fl.nodes[&i_p];
            let nj = g_fl.nodes[&j_p];
            let mut pn_is_ann = false;
            if ni.tag == S8Tag::P && nj.tag == S8Tag::N {
                let mw = g_fl.mates[&(S8Loc::Nd(i_p), 0)].1;
                let gw0 = g_fl.words.cat(ni.fw, mw);
                let gw = g_fl.words.cat(gw0, -nj.fw);
                let res = fl.eval_topsign_online(&mut td_fl, &g_fl.words.ops, gw);
                fl_signs.push(res.sgn);
                pn_is_ann = res.sgn == 0;
            }
            if g_fl.fire_step(pn_is_ann, false).is_none() {
                break;
            }
            st_fl += 1;
        }
        let cmp_n = fl_signs.len();
        let parity = st_fl == target_fl && cmp_n <= h8_signs.len() && fl_signs[..] == h8_signs[..cmp_n];
        if !parity {
            mismatches += 1;
        }
        leaks += fl.leaks + td_fl.bitwidth_overflows();
        flat_steps_checked = st_fl;
        flat_parity_exact = Some(parity);
    }

    Highway8CaseResult {
        name: name.to_string(),
        sched: sched.as_str().to_string(),
        ast_size,
        d_max,
        steps,
        halted,
        pn_queries,
        ann,
        comm,
        pn_hash,
        w_h8,
        w_p0r1,
        w_raw,
        w_fg_max,
        w_be_max,
        total_ops,
        max_1q_ops,
        p0r1_wins,
        raw_wins,
        o1_id_wins,
        p0r1_collapses,
        pot_checks,
        pot_violations,
        residual_cliff_saves: eng_p0.h8_residual_cliff_saves + eng_raw.h8_residual_cliff_saves,
        lift_fusions: eng_p0.fg.lift_fusions + eng_raw.fg.lift_fusions,
        cell_germ_jumps: eng_p0.h8_cell_germ_jumps + eng_raw.h8_cell_germ_jumps,
        steps_skipped: eng_p0.total_steps_skipped() + eng_raw.total_steps_skipped(),
        pr10_passive: screen.passive_count,
        pr10_no_pair: screen.no_pair_count,
        pr10_distinct: screen.distinct_count,
        pr10_unresolved: screen.unresolved_count,
        pr10_screen_violations: screen.screen_violations,
        pr10_total_screen_ops: screen.total_screen_ops,
        pr10_max_cuts_len: screen.max_cuts_len,
        pr10_max_records_len: screen.max_records_len,
        pr10_peak_1q_class: screen
            .peak_1q_class
            .map(|c| c.as_str().to_string())
            .unwrap_or_else(|| "none".to_string()),
        flat_steps_checked,
        flat_parity_exact,
        dual_parity_checked,
        mismatches,
        leaks,
        wall_h8_ms,
    }
}

// =============================================================================
// 7. Symbolic `Slot1TrapDAG(k = 1..=50)` (`71B1` Exact Mirror!)
//    `2^{50}` Pairwise-Distinct Pieces Strictly Inside Slot `1 = [1, 2)` in `< 1 ms`!
// =============================================================================

#[derive(Clone, Debug)]
pub struct Slot1TrapRow {
    pub k: u32,
    pub total_slot1_pieces: u64,
    pub dag_gates: usize,
    pub w_h8: usize,
    pub ops_h8: u64,
    pub wall_h8_ms: f64,
    pub trav_hits: u64,
    pub steps_skipped: u64,
    pub single_query_ops: u64,
    pub single_query_ok: bool,
    pub w_flat: Option<usize>,
    pub ops_flat: Option<u64>,
    pub wall_flat_ms: Option<f64>,
    pub exact_oracle_match: bool,
    pub mismatches: u64,
}

/// Builds `Slot1TrapDAG(k)` (`k = 1..=50`):
/// - `b1`: unit-band `(0, 1]` bump supported on `z ∈ [1, 3)` (`[1/8, 1/2]`),
/// - `C_0 = b1`, `C_i = C_{i-1} ; (x_0^{2^i} ; C_{i-1} ; X^{2^i})`: `2^k` bumps on `(0, 1]`,
/// - `S1_k = Lift(C_k)`: **`2^k` pairwise-distinct affine pieces strictly inside slot `1 = [1, 2)`**
///   (fixes `(0, 1]` and `[2, ∞)` — EVERY `(0, 1]`-only `BandNode` / `FixesGeOne` / `P0_R1` solver fails!),
/// - `step_k = S1_k ; Lift(X^2)` and `iter_k = step_k^{2^k}` sweeping all `2^k` slot-1 pieces!
/// Returns `(words, b1, S1_k, iter_k)`.
pub fn build_slot1_trap_dag(k: u32) -> (Vec<WireOp>, i32, i32, i32) {
    assert!(k >= 1 && k <= 52);
    let mut ops = vec![WireOp::Id, WireOp::X];
    let mut add = |op: WireOp| -> i32 {
        let id = ops.len() as i32;
        ops.push(op);
        id
    };
    // Exact unit bump `b1` on `(0, 1]` (`z in [1, 3)`):
    let x2 = add(WireOp::Cat(1, 1));
    let l_x0 = add(WireOp::Lift(-1));
    let l_x = add(WireOp::Lift(1));
    let t1 = add(WireOp::Cat(-1, l_x0));
    let t2 = add(WireOp::Cat(t1, 1));
    let b_base = add(WireOp::Cat(t2, l_x));
    let b1_a = add(WireOp::Cat(-x2, b_base));
    let b1 = add(WireOp::Cat(b1_a, x2));

    // Doubling shift powers `X^{2^i}` for `i = 1..=k`
    let mut xpow = vec![1i32, x2];
    for _ in 2..=(k as usize) {
        let prev = *xpow.last().unwrap();
        xpow.push(add(WireOp::Cat(prev, prev)));
    }

    let mut c_cur = b1;
    for i in 1..=(k as usize) {
        let sh = xpow[i];
        let s1 = add(WireOp::Cat(-sh, c_cur));
        let s2 = add(WireOp::Cat(s1, sh));
        c_cur = add(WireOp::Cat(c_cur, s2));
    }

    // `S1_k = Lift(C_k)` — ALL `2^k` bumps trapped strictly inside slot `1 = [1, 2)`!
    let s1_k = add(WireOp::Lift(c_cur));
    // `step_k = S1_k ; Lift(X^2)` and `iter_k = step_k^{2^k}`
    let l_x2 = add(WireOp::Lift(x2));
    let step_k = add(WireOp::Cat(s1_k, l_x2));
    let mut iter_k = step_k;
    for _ in 0..(k as usize) {
        iter_k = add(WireOp::Cat(iter_k, iter_k));
    }
    (ops, b1, s1_k, iter_k)
}

/// Benchmarks Highway #8 (`SlotBandNode`) on `Slot1TrapDAG(k = 1..=50)` (`2^{50}` slot-1 pieces
/// strictly inside `[1, 2)` in `< 1 ms`, `W_{H8} <= 2`, exact closed-form oracle + flat parity for `k <= 8`!).
pub fn run_symbolic_slot1_trap_dag(k: u32, check_flat_if_small: bool) -> Slot1TrapRow {
    let (words, b1, s1_k, iter_k) = build_slot1_trap_dag(k);
    let total_pieces = 1u64 << k;
    let dag_gates = words.len();

    let mut td = TurboDetLC::new();
    let mut h8 = Highway8Solver::new();

    // Starting point strictly inside slot 1: `x = 1 + 3/8` = `(slot: 1, frac: "010")`?
    // Wait: let's use `(slot: 1, frac: "0")` = `1 + 1/2` (`z = 1` inside slot `1`!)
    // Exact 1-step effect of `b1` on `(0, "0")` (`z = 1`):
    // Let's compute `y_b1` once via `FusedDetLCRangeTable` on tiny base gate `b1` so oracle is 100% exact!
    let mut fl_base = FusedDetLCRangeTable::new();
    let z0 = td.mk_run_u64(0, 1);
    let o1 = td.mk_run_u64(1, 1);
    let p_010 = {
        let a = td.concat(z0, o1);
        td.concat(a, z0)
    }; // `0.0101^∞ = 3/8` (`z = 1`, strictly interior to `z = 1` cell `(1/4, 1/2)`!)
    let start_pt = DetLCBitPoint {
        slot: 1,
        frac: p_010,
    };

    // 1. Timed Highway #8 full `2^k`-piece slot-1 sweep!
    let t_h8 = Instant::now();
    let (_pc_h8, y_h8, ops_h8, _) = h8.eval_point_online(&mut td, &words, iter_k, start_pt);
    let wall_h8_ms = t_h8.elapsed().as_secs_f64() * 1000.0;

    // Exact closed-form oracle for `iter_k(1, "010")`:
    // `b1(0, "010") = (0, "0110")` (each bump inserts one `1` after the first `0`? Wait: verify on `b1` directly!)
    let (_, y_b1_010, _, _) = fl_base.eval_core(
        &mut td,
        &words,
        b1,
        DetLCBitPoint {
            slot: 0,
            frac: p_010,
        },
    );
    // Compute how many `1`s `b1` added at `z=1`: `b1` maps `0 · 1^m · 0 -> 0 · 1^{m+1} · 0`!
    // Each step of `step_k = Lift(C_k) ; Lift(X^2)` hits the `j`-th bump at `z = 1 + 2j`,
    // applying `b1` to the local `z=1` tail (`0 · 1^m · 0 -> 0 · 1^{m+1} · 0`), then shifts `z` by `+2`!
    // Wait: let's verify! At `j=0`: input is `0 1 0`. `b1` maps `0 1 0` to `y_b1_010` (`0 1 1 0` -> `z=1`, `m=2`).
    // Then `Lift(X^2)` prepends `00` -> `000 1 1 0` (`z=3`, shifted by `2` -> local `0 1 1 0`!).
    // At `j=1`: `b1` maps local `0 1 1 0` to `0 1 1 1 0` (`m=3`), then `Lift(X^2)` prepends `00` -> `0^5 1^3 0`!
    // After `2^k` steps: `slot = 1`, `frac = 0^{1 + 2·2^k} · 1^{1 + 2^k} · 0`!
    let expected_oracle = {
        // Verify single-step tail rule dynamically on `y_b1_010`:
        let exp_1 = {
            let z = td.mk_run_u64(0, 1);
            let oo = td.mk_run_u64(1, 2);
            let a = td.concat(z, oo);
            td.concat(a, z)
        };
        if y_b1_010.slot == 0 && y_b1_010.frac == exp_1 {
            let zs = td.mk_run_u64(0, 1 + 2 * total_pieces);
            let os = td.mk_run_u64(1, 1 + total_pieces);
            let a = td.concat(zs, os);
            DetLCBitPoint {
                slot: 1,
                frac: td.concat(a, z0),
            }
        } else {
            // Fallback: check if `b1` decreases `1`s or shifts `0`s — verify against `b1` twice
            DetLCBitPoint { slot: 999, frac: 0 }
        }
    };
    let mut exact_oracle_match = y_h8 == expected_oracle;
    let mut mismatches = if exact_oracle_match { 0u64 } else { 1u64 };

    // 2. Direct `O(k)` single-query slot-1 routing directly on `S1_k = Lift(C_k)` at the LAST bump `j = 2^k - 1`!
    let last_bump_pt = {
        let zs = td.mk_run_u64(0, 1 + 2 * (total_pieces - 1));
        let a = td.concat(zs, o1);
        DetLCBitPoint {
            slot: 1,
            frac: td.concat(a, z0),
        }
    };
    let exp_last_bump = {
        let zs = td.mk_run_u64(0, 1 + 2 * (total_pieces - 1));
        let oo = td.mk_run_u64(1, 2);
        let a = td.concat(zs, oo);
        DetLCBitPoint {
            slot: 1,
            frac: td.concat(a, z0),
        }
    };
    let (_, y_1q, single_query_ops, _) = h8.eval_point_online(&mut td, &words, s1_k, last_bump_pt);
    let single_query_ok = y_1q == exp_last_bump;
    if !single_query_ok {
        mismatches += 1;
    }

    // Also verify `S1_k` fixes `(0, 1]` and `[2, ∞)` in `O(1)` (`slot_disjoint_skips`)!
    let (_, y_s0, _, _) = h8.eval_point_online(
        &mut td,
        &words,
        s1_k,
        DetLCBitPoint {
            slot: 0,
            frac: p_010,
        },
    );
    let (_, y_s2, _, _) = h8.eval_point_online(
        &mut td,
        &words,
        s1_k,
        DetLCBitPoint {
            slot: 2,
            frac: p_010,
        },
    );
    if y_s0.slot != 0 || y_s0.frac != p_010 || y_s2.slot != 2 || y_s2.frac != p_010 {
        mismatches += 1;
        exact_oracle_match = false;
    }

    // 3. Flat `FusedDetLCRangeTable` parity for `k <= 8` (`W_flat >= 2^k`!)
    let mut w_flat = None;
    let mut ops_flat = None;
    let mut wall_flat_ms = None;
    if check_flat_if_small && k <= 8 {
        let mut fl = FusedDetLCRangeTable::new();
        let t_fl = Instant::now();
        let (y_fl, op_fl, _) = fl.eval_point_online(&mut td, &words, iter_k, start_pt);
        let fl_ms = t_fl.elapsed().as_secs_f64() * 1000.0;
        if y_fl != y_h8 {
            mismatches += 1;
        }
        w_flat = Some(fl.max_fused_width());
        ops_flat = Some(op_fl);
        wall_flat_ms = Some(fl_ms);
    }

    Slot1TrapRow {
        k,
        total_slot1_pieces: total_pieces,
        dag_gates,
        w_h8: h8.max_h8_width(),
        ops_h8,
        wall_h8_ms,
        trav_hits: h8.h8_band_trav_hits,
        steps_skipped: h8.total_steps_skipped(),
        single_query_ops,
        single_query_ok,
        w_flat,
        ops_flat,
        wall_flat_ms,
        exact_oracle_match,
        mismatches,
    }
}

// =============================================================================
// 8. Exact `69G3` `FixedGermJump(2^{30})` Benchmark Suite
// =============================================================================

#[derive(Clone, Debug)]
pub struct FixedGermJumpBenchRow {
    pub name: String,
    pub exponent: u64,
    pub ops_h8: u64,
    pub cell_germ_jumps: u64,
    pub steps_skipped: u64,
    pub wall_ms: f64,
    pub oracle_exact: bool,
    pub mismatches: u64,
}

/// Verifies `69G3` `O(log rem)` `FixedGermJump` across ALL 4 germ types:
/// - `ContractCell(2^{30})` (`lift(X)^{2^{30}}` inside slot `1` contracting `0`s!),
/// - `ExpandCell(2^{20})` (`lift(x_0)^{2^{20}}` expanding uniform `0` run inside slot `1`!),
/// - `ZeroRay(65536)` (`X^{65536}` on `(0, 1]`),
/// - `NegRay(2^{20})` (`X^{2^{20}}` on high slot `2^{20} + 10`)!
pub fn run_fixed_germ_jump_suite() -> Vec<FixedGermJumpBenchRow> {
    let mut rows = Vec::new();

    // 1. `ContractCell(2^{30})`: `g = lift(X)` iterated `2^{30}` times via binary-squaring DAG!
    //    On `(slot: 1, frac: "0")` (`1 + 1/2`): `lift(X)(1, "0") = (1, "00")` -> contracting cell
    //    `p1 = "0", p2 = "00", delta = "0"`, jumped in `O(log 2^{30}) = 30` ops to `(1, 0^{1 + 2^{30}})`!
    {
        let exp: u64 = 1u64 << 30;
        let mut words = vec![WireOp::Id, WireOp::X];
        let lx = words.len() as i32;
        words.push(WireOp::Lift(1)); // lift(X)
        let mut cur = lx;
        for _ in 0..30 {
            let nxt = words.len() as i32;
            words.push(WireOp::Cat(cur, cur));
            cur = nxt;
        }
        let mut td = TurboDetLC::new();
        let mut h8 = Highway8Solver::new();
        let pt0 = DetLCBitPoint {
            slot: 1,
            frac: td.mk_run_u64(0, 1),
        };
        let t0 = Instant::now();
        let (_, y, ops, _) = h8.eval_point_online(&mut td, &words, cur, pt0);
        let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let exp_frac = td.mk_run_u64(0, 1 + exp);
        let ok = y.slot == 1 && y.frac == exp_frac;
        rows.push(FixedGermJumpBenchRow {
            name: "ContractCell(2^30)".into(),
            exponent: exp,
            ops_h8: ops,
            cell_germ_jumps: h8.h8_cell_germ_jumps,
            steps_skipped: h8.total_steps_skipped(),
            wall_ms,
            oracle_exact: ok,
            mismatches: u64::from(!ok),
        });
    }

    // 2. `ExpandCell(2^{20})`: `g = lift(x_0)` iterated `2^{20}` times on `(slot: 1, frac: 0^{2^{20} + 3})`!
    {
        let exp: u64 = 1u64 << 20;
        let mut words = vec![WireOp::Id, WireOp::X];
        let lx0 = words.len() as i32;
        words.push(WireOp::Lift(-1)); // lift(x_0)
        let mut cur = lx0;
        for _ in 0..20 {
            let nxt = words.len() as i32;
            words.push(WireOp::Cat(cur, cur));
            cur = nxt;
        }
        let mut td = TurboDetLC::new();
        let mut h8 = Highway8Solver::new();
        let pt0 = DetLCBitPoint {
            slot: 1,
            frac: td.mk_run_u64(0, exp + 3),
        };
        let t0 = Instant::now();
        let (_, y, ops, _) = h8.eval_point_online(&mut td, &words, cur, pt0);
        let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let exp_frac = td.mk_run_u64(0, 3);
        let ok = y.slot == 1 && y.frac == exp_frac;
        rows.push(FixedGermJumpBenchRow {
            name: "ExpandCell(2^20)".into(),
            exponent: exp,
            ops_h8: ops,
            cell_germ_jumps: h8.h8_cell_germ_jumps,
            steps_skipped: h8.total_steps_skipped(),
            wall_ms,
            oracle_exact: ok,
            mismatches: u64::from(!ok),
        });
    }

    // 3. `ZeroRay(65536)`: `X^{65536}` on `(slot: 0, frac: "0")` -> `(slot: 0, frac: 0^{65537})`!
    {
        let exp: u64 = 65_536;
        let mut words = vec![WireOp::Id, WireOp::X];
        let mut cur = 1i32;
        for _ in 0..16 {
            let nxt = words.len() as i32;
            words.push(WireOp::Cat(cur, cur));
            cur = nxt;
        }
        let mut td = TurboDetLC::new();
        let mut h8 = Highway8Solver::new();
        let pt0 = DetLCBitPoint {
            slot: 0,
            frac: td.mk_run_u64(0, 1),
        };
        let t0 = Instant::now();
        let (_, y, ops, _) = h8.eval_point_online(&mut td, &words, cur, pt0);
        let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let exp_frac = td.mk_run_u64(0, 1 + exp);
        let ok = y.slot == 0 && y.frac == exp_frac;
        rows.push(FixedGermJumpBenchRow {
            name: "ZeroRay(65536)".into(),
            exponent: exp,
            ops_h8: ops,
            cell_germ_jumps: h8.h8_cell_germ_jumps,
            steps_skipped: h8.total_steps_skipped(),
            wall_ms,
            oracle_exact: ok,
            mismatches: u64::from(!ok),
        });
    }

    // 4. `NegRay(2^{20})`: `X^{2^{20}}` on `(slot: 2^{20} + 10, frac: "0")` -> `(slot: 10, frac: "0")`!
    {
        let exp: u64 = 1u64 << 20;
        let mut words = vec![WireOp::Id, WireOp::X];
        let mut cur = 1i32;
        for _ in 0..20 {
            let nxt = words.len() as i32;
            words.push(WireOp::Cat(cur, cur));
            cur = nxt;
        }
        let mut td = TurboDetLC::new();
        let mut h8 = Highway8Solver::new();
        let half = td.mk_run_u64(0, 1);
        let pt0 = DetLCBitPoint {
            slot: exp + 10,
            frac: half,
        };
        let t0 = Instant::now();
        let (_, y, ops, _) = h8.eval_point_online(&mut td, &words, cur, pt0);
        let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let ok = y.slot == 10 && y.frac == half;
        rows.push(FixedGermJumpBenchRow {
            name: "NegRay(2^20)".into(),
            exponent: exp,
            ops_h8: ops,
            cell_germ_jumps: h8.h8_cell_germ_jumps,
            steps_skipped: h8.total_steps_skipped(),
            wall_ms,
            oracle_exact: ok,
            mismatches: u64::from(!ok),
        });
    }

    rows
}
