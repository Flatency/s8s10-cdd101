//! Sprint 69 — Track 69B4 / 69F1 (`in4in_gpu_slab_rs v0.9.3`):
//! **HIGHWAY #5 (`PieceSLP` Multi-Nonterminal Affine-Shift Grammar Solver)**
//!
//! 100% Safe (`#![forbid(unsafe_code)]`), ZERO external dependencies, ZERO randomness, ZERO hashing,
//! `+0B` GPU/ASIC POD bloat!
//!
//! Direct safe-Rust port of Track `69B4`'s `PieceSLPSolver`, generalizing `68B3`'s 1-nonterminal
//! Highway #4 (`SymbolicCombSolver`) with THREE exact zero-randomness engines:
//! 1. **Exact Conjugate-Shift Support Decomposition (`SlpNode` / `SlpStepDesc`)**:
//!    For ANY unit-supported gates `X_1, ..., X_m` (`∀ x > 1, X_r(x) = x`) and wire segments
//!    `w_0, ..., w_m`, with prefix products `P_r = w_0 ; ... ; w_{r-1}` in `ExactFGCanonStore`,
//!    if `z_node[P_r^{-1}] = (-c_r, p_r)` with `c_r >= 0, p_r >= 0`, then identically on `(0, ∞)`:
//!      `w_0 ; X_1 ; w_1 ; ... ; X_m ; w_m = σ_{c_1}(X_1) ; ... ; σ_{c_m}(X_m) ; P_{m+1}`.
//!    Handles arbitrary mutually recursive multi-nonterminal DAGs (`ThueMorseComb_BF`, `FibComb_BF`,
//!    `BFLW_SignedComb_v1` with `O(1)` `-X` inversion, `SS_AltCasc`, `TinyChurchMixed_v0`)!
//! 2. **Single-Shift Leaf-Routed `O(depth)` Disjoint-Support Band Routing (`eval_slp_shifted`)**:
//!    Pushes cumulative integer shift `acc_c` all the way down to primitive `Base` leaves (1 DetLC
//!    seam shift per hit leaf instead of `O(depth)`), bypassing inactive children in `O(1)` with
//!    ZERO cache pollution on composite `SlpNode` gates!
//! 3. **Canonical DAG-Memoized Hierarchical Block-Transfer Orbit Automaton (`traverse_slp_nt`)**:
//!    Traverses `F_0^{2^s}` by caching exact relative `FusedPiece` block-transfer summaries keyed by
//!    canonical `fg.canon(node.gate).0` + entry phase `rel_z_in` + `(a_pre, a_post)` with `O(1)`
//!    empty-gap skips, crushing ALL 5 `69B1`/`69B4` Highway-#4 closed-UTLC breakers AND `k = 1..50`
//!    symbolic multi-nonterminal `ThueMorseCombDAG`, `FibCombDAG`, and `SignedBflwCombDAG`
//!    (`> 10^{15}` bumps in `< 1 ms`, `0` mismatches)!

use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

use crate::bigint::FlatLen;
use crate::det_lc::{
    apply_fused_piece, comp_fused_pieces, lift_fused_piece, normalize_fused_piece,
    piece_fused_cap_x0_pow, piece_fused_x0_pow, DetLCBitPoint, FusedDetLCRangeTable, FusedPiece,
    FusedTopSignResult, S8Graph, S8Loc, S8Tag, TurboDetLC, WireOp, DETLC_OWNER_BIT,
};
use crate::highway4::{
    i128_to_i64_safe, i128_to_u64_safe, CombKind, SymbolicCombSolver,
};
use crate::term::{TermArena, TermId};

// =============================================================================
// 1. Multi-Nonterminal `PieceSLP` Grammar Descriptors (`SlpNode`, `SlpStepDesc`)
// =============================================================================

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum SlpKind {
    Base,
    Comp,
}

/// 100% sound descriptor of a unit-supported gate `g` (`∀ x > 1, g(x) = x`,
/// `g(x) = x` on `z < z_lo` and `z >= z_hi`).
#[derive(Clone, Debug)]
pub struct SlpNode {
    pub kind: SlpKind,
    pub gate: i32,
    pub fg_id: u32,
    pub single_base_fg: Option<u32>,
    pub z_lo: u64,
    pub z_hi: u64,
    pub children: Vec<(u64, usize)>, // (shift_c, child_slp_id)
    pub disjoint: bool,
    pub depth: u32,
}

/// 100% sound descriptor of a step operator `F_0 = L_pre ; SlpNode ; R_post` on `slot = 0`.
#[derive(Copy, Clone, Debug)]
pub struct SlpStepDesc {
    pub gate: i32,
    pub slp_id: usize,
    pub a_pre: i64,
    pub req_pre: u64,
    pub a_post: i64,
    pub req_post: u64,
    pub net_dz: i64,
}

#[derive(Copy, Clone, Debug)]
struct TravCacheEntry {
    t_c: u64,
    min_zi_rel: i128,
    min_zm_rel: i128,
    pc_rel: FusedPiece,
}

// =============================================================================
// 2. HIGHWAY #5: `PieceSLPSolver`
// =============================================================================

/// **HIGHWAY #5: Multi-Nonterminal `PieceSLP` Solver (`PieceSLPSolver`)**.
pub struct PieceSLPSolver {
    pub h4: SymbolicCombSolver,
    pub(crate) slp_pool: Vec<SlpNode>,
    slp_memo: BTreeMap<i32, Option<usize>>,
    slp_step_memo: BTreeMap<i32, Option<SlpStepDesc>>,
    slp_canon_map: BTreeMap<Vec<(u64, u32)>, u32>,
    next_comp_canon: u32,
    raw_len_memo: Vec<u64>,
    pow_memo5: BTreeMap<i32, Option<crate::highway4::ConjPowDesc>>,
    trav_cache: BTreeMap<(u32, u64, i64, i64), Vec<TravCacheEntry>>,
    analyzing_set: BTreeSet<u32>,
    // Highway #5 telemetry
    pub slp_nodes_recognized: u64,
    pub slp_route_hits: u64,
    pub slp_bypass_hits: u64,
    pub slp_trav_cache_hits: u64,
    pub slp_trav_steps_skipped: u64,
    pub slp_gap_skips: u64,
}

impl Default for PieceSLPSolver {
    fn default() -> Self {
        Self::new()
    }
}

impl PieceSLPSolver {
    pub fn new() -> Self {
        Self {
            h4: SymbolicCombSolver::new(),
            slp_pool: Vec::new(),
            slp_memo: BTreeMap::new(),
            slp_step_memo: BTreeMap::new(),
            slp_canon_map: BTreeMap::new(),
            next_comp_canon: 0x8000_0000,
            raw_len_memo: Vec::new(),
            pow_memo5: BTreeMap::new(),
            trav_cache: BTreeMap::new(),
            analyzing_set: BTreeSet::new(),
            slp_nodes_recognized: 0,
            slp_route_hits: 0,
            slp_bypass_hits: 0,
            slp_trav_cache_hits: 0,
            slp_trav_steps_skipped: 0,
            slp_gap_skips: 0,
        }
    }

    pub fn max_table_width(&self) -> (usize, i32) {
        self.h4.max_table_width()
    }

    pub fn total_steps_skipped(&self) -> u64 {
        self.slp_trav_steps_skipped
            .saturating_add(self.h4.comb_orbit_steps_skipped)
    }

    /// Fast exact leading-zero rope prepending (avoids redundant DetLC seam re-parses!).
    #[inline]
    pub(crate) fn prepend_zeros_rope(td: &mut TurboDetLC, u: u32, c: u64) -> u32 {
        if c == 0 {
            return u;
        }
        if u == 0 {
            return td.mk_run_u64(0, c);
        }
        if td.first_sym(u) == 0 {
            let z0 = td.first_cnt(u);
            let total_z = z0.add_ref(&FlatLen::from_u64(c));
            let lu = td.length(u);
            let run = td.mk_run(0, total_z);
            if z0 < lu {
                let tail = td.suffix(u, z0);
                td.concat(run, tail)
            } else {
                run
            }
        } else {
            let run = td.mk_run_u64(0, c);
            td.concat(run, u)
        }
    }

    /// Exact positive `u64` left-shift (strips `d` leading zeros WITHOUT mutating trailing ones!
    /// Sound for BOTH canonical dyadic points and cell prefixes `p1, p2` that end in `1`!).
    #[inline]
    pub(crate) fn shift_z_pos(td: &mut TurboDetLC, frac: u32, d: u64) -> u32 {
        if d == 0 {
            return frac;
        }
        td.suffix(frac, FlatLen::from_u64(d))
    }

    /// Exact signed `i128` zero-count shift (`d < 0` prepends `|d|` zeros, `d > 0` strips `d` zeros).
    #[inline]
    pub(crate) fn shift_z_signed(td: &mut TurboDetLC, frac: u32, d: i128) -> u32 {
        if d == 0 {
            return frac;
        }
        if d < 0 {
            Self::prepend_zeros_rope(td, frac, d.unsigned_abs() as u64)
        } else {
            Self::shift_z_pos(td, frac, d as u64)
        }
    }

    /// Exact conjugation `σ_c(pc)` for `c >= 0` on `slot = 0` pieces in `O(1)` DetLC seam work!
    #[inline]
    pub(crate) fn shift_piece_pos_fast(td: &mut TurboDetLC, pc: FusedPiece, c: u64) -> FusedPiece {
        if c == 0 {
            return pc;
        }
        match pc {
            FusedPiece::ZeroRay { min_z, slope_sh } => FusedPiece::ZeroRay {
                min_z: min_z.saturating_add(c),
                slope_sh,
            },
            FusedPiece::Cell {
                s1: 0,
                p1,
                s2: 0,
                p2,
            } => {
                let np1 = Self::prepend_zeros_rope(td, p1, c);
                let np2 = Self::prepend_zeros_rope(td, p2, c);
                normalize_fused_piece(
                    td,
                    FusedPiece::Cell {
                        s1: 0,
                        p1: np1,
                        s2: 0,
                        p2: np2,
                    },
                )
            }
            _ => {
                let c_i64 = c as i64;
                let pc_in = FusedPiece::ZeroRay {
                    min_z: c,
                    slope_sh: c_i64,
                };
                let pc_out = FusedPiece::ZeroRay {
                    min_z: 0,
                    slope_sh: -c_i64,
                };
                let pm = comp_fused_pieces(td, pc_in, pc);
                comp_fused_pieces(td, pm, pc_out)
            }
        }
    }

    #[inline(always)]
    pub(crate) fn is_usable_zray_val(z: (i128, i128)) -> bool {
        let (a, p) = z;
        let req = 0i128.max(-p).max(a);
        req <= 24 && i128_to_i64_safe(a).is_some()
    }

    #[inline]
    fn raw_word_len(&mut self, words: &[WireOp], g: i32) -> u64 {
        let n = words.len();
        if self.raw_len_memo.len() < n {
            let start = self.raw_len_memo.len();
            self.raw_len_memo.resize(n, 0);
            for i in start..n {
                self.raw_len_memo[i] = match words[i] {
                    WireOp::Id => 0,
                    WireOp::X => 1,
                    WireOp::Raise0(m) => m,
                    WireOp::Lift(_) => 1,
                    WireOp::Bridge(_, _) => 2,
                    WireOp::Cat(u, v) => {
                        let lu = self.raw_len_memo[u.unsigned_abs() as usize];
                        let lv = self.raw_len_memo[v.unsigned_abs() as usize];
                        lu.saturating_add(lv)
                    }
                };
            }
        }
        self.raw_len_memo[g.unsigned_abs() as usize]
    }

    #[inline]
    fn alloc_slp(&mut self, node: SlpNode) -> usize {
        let id = self.slp_pool.len();
        self.slp_pool.push(node);
        id
    }

    // -------------------------------------------------------------------------
    // A. Multi-Nonterminal `PieceSLP` Grammar Recognition
    // -------------------------------------------------------------------------

    #[inline]
    fn intern_comp_canon(&mut self, children: &[(u64, usize)], disjoint: bool) -> u32 {
        if children.len() == 1 && children[0].0 == 0 {
            return self.slp_pool[children[0].1].fg_id;
        }
        let mut key: Vec<(u64, u32)> = children
            .iter()
            .map(|&(c, cid)| (c, self.slp_pool[cid].fg_id))
            .collect();
        if disjoint {
            key.sort_unstable();
        }
        if let Some(&id) = self.slp_canon_map.get(&key) {
            return id;
        }
        let id = self.next_comp_canon;
        self.next_comp_canon = self.next_comp_canon.wrapping_add(1);
        self.slp_canon_map.insert(key, id);
        id
    }

    fn invert_slp_node(&mut self, words: &[WireOp], node_id: usize) -> usize {
        let gate = self.slp_pool[node_id].gate;
        let neg_g = -gate;
        if let Some(Some(hit)) = self.slp_memo.get(&neg_g).copied() {
            return hit;
        }
        let kind = self.slp_pool[node_id].kind;
        let z_lo = self.slp_pool[node_id].z_lo;
        let z_hi = self.slp_pool[node_id].z_hi;
        let disjoint = self.slp_pool[node_id].disjoint;
        let depth = self.slp_pool[node_id].depth;
        if kind == SlpKind::Base {
            let neg_fg = self.h4.fg.canon(words, neg_g).0;
            let inv_id = self.alloc_slp(SlpNode {
                kind: SlpKind::Base,
                gate: neg_g,
                fg_id: neg_fg,
                single_base_fg: Some(neg_fg),
                z_lo,
                z_hi,
                children: Vec::new(),
                disjoint: true,
                depth: 0,
            });
            self.slp_memo.insert(neg_g, Some(inv_id));
            return inv_id;
        }
        let orig_ch = self.slp_pool[node_id].children.clone();
        let mut inv_ch = Vec::with_capacity(orig_ch.len());
        let mut single_base: Option<u32> = None;
        let mut single_ok = true;
        for &(c, ch_id) in orig_ch.iter().rev() {
            let inv_child = self.invert_slp_node(words, ch_id);
            match self.slp_pool[inv_child].single_base_fg {
                Some(bfg) => match single_base {
                    None => single_base = Some(bfg),
                    Some(prev) if prev == bfg => {}
                    _ => single_ok = false,
                },
                None => single_ok = false,
            }
            inv_ch.push((c, inv_child));
        }
        let neg_fg = self.intern_comp_canon(&inv_ch, disjoint);
        let inv_id = self.alloc_slp(SlpNode {
            kind: SlpKind::Comp,
            gate: neg_g,
            fg_id: neg_fg,
            single_base_fg: if single_ok { single_base } else { None },
            z_lo,
            z_hi,
            children: inv_ch,
            disjoint,
            depth,
        });
        self.slp_memo.insert(neg_g, Some(inv_id));
        inv_id
    }

    fn check_disjoint(&self, children: &[(u64, usize)]) -> bool {
        if children.len() <= 1 {
            return true;
        }
        let mut ivs: Vec<(u64, u64)> = children
            .iter()
            .map(|&(c, cid)| {
                let ch = &self.slp_pool[cid];
                (c.saturating_add(ch.z_lo), c.saturating_add(ch.z_hi))
            })
            .collect();
        ivs.sort_unstable();
        for idx in 0..(ivs.len() - 1) {
            if ivs[idx].1 > ivs[idx + 1].0 {
                return false;
            }
        }
        true
    }

    fn make_comp_slp(&mut self, _words: &[WireOp], gate: i32, raw_children: &[(u64, usize)]) -> usize {
        let mut flat: Vec<(u64, usize)> = Vec::with_capacity(raw_children.len());
        for &(c, ch_id) in raw_children {
            let ch = &self.slp_pool[ch_id];
            if ch.kind == SlpKind::Comp && ch.children.len() == 1 {
                let (c2, sub_id) = ch.children[0];
                flat.push((c.saturating_add(c2), sub_id));
            } else {
                flat.push((c, ch_id));
            }
        }
        let mut z_lo = u64::MAX;
        let mut z_hi = 0u64;
        let mut max_d = 0u32;
        let mut single_base: Option<u32> = None;
        let mut single_ok = true;
        for &(c, cid) in &flat {
            let ch = &self.slp_pool[cid];
            z_lo = z_lo.min(c.saturating_add(ch.z_lo));
            z_hi = z_hi.max(c.saturating_add(ch.z_hi));
            max_d = max_d.max(ch.depth);
            match ch.single_base_fg {
                Some(bfg) => match single_base {
                    None => single_base = Some(bfg),
                    Some(prev) if prev == bfg => {}
                    _ => single_ok = false,
                },
                None => single_ok = false,
            }
        }
        let disj = self.check_disjoint(&flat);
        let fg_id = self.intern_comp_canon(&flat, disj);
        self.alloc_slp(SlpNode {
            kind: SlpKind::Comp,
            gate,
            fg_id,
            single_base_fg: if single_ok { single_base } else { None },
            z_lo,
            z_hi,
            children: flat,
            disjoint: disj,
            depth: 1 + max_d,
        })
    }

    fn try_factor_frontier_as_slp(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        g: i32,
        require_zero_residual: bool,
        ops: &mut u64,
        max_dag: &mut usize,
    ) -> Option<(Vec<(u64, usize)>, (i128, i128), (i128, i128))> {
        if g == 0 {
            return None;
        }
        let WireOp::Cat(u_raw, v_raw) = words[g.unsigned_abs() as usize] else {
            return None;
        };
        let (u0, v0) = if g < 0 {
            (-v_raw, -u_raw)
        } else {
            (u_raw, v_raw)
        };
        let mut fr: Vec<i32> = vec![u0, v0];
        let mut resolved: BTreeMap<i32, Option<usize>> = BTreeMap::new();

        for _ in 0..32 {
            let mut all_ok = true;
            let mut expand_idx: Option<usize> = None;
            let mut expand_score: (u8, u32) = (0, 0);
            let mut slp_positions: Vec<(usize, usize)> = Vec::new();

            for (idx, &f) in fr.iter().enumerate() {
                if self.h4.is_pure_zray(words, f) {
                    continue;
                }
                let nd_opt = if let Some(&cached) = resolved.get(&f) {
                    cached
                } else {
                    let (af, pf) = self.h4.base.z_aff(words, f);
                    let res_f = if af != 0 || pf >= 0 {
                        None
                    } else {
                        let (dtf, _) = self.h4.base.top_aff(words, f);
                        if dtf != 0 {
                            None
                        } else {
                            self.get_slp_node(td, words, f, ops, max_dag)
                        }
                    };
                    resolved.insert(f, res_f);
                    res_f
                };
                if let Some(nd_id) = nd_opt {
                    slp_positions.push((idx, nd_id));
                    continue;
                }
                all_ok = false;
                let af_abs = f.unsigned_abs();
                if matches!(words[af_abs as usize], WireOp::Cat(_, _)) {
                    let af = self.h4.base.z_aff(words, f).0;
                    let dtf = self.h4.base.top_aff(words, f).0;
                    let prio = if af != 0 || dtf != 0 { 2u8 } else { 1u8 };
                    let sc = (prio, af_abs);
                    if expand_idx.is_none() || sc > expand_score {
                        expand_score = sc;
                        expand_idx = Some(idx);
                    }
                }
            }

            if all_ok && !slp_positions.is_empty() {
                let mut segs: Vec<Vec<i32>> = Vec::with_capacity(slp_positions.len() + 1);
                let mut nodes: Vec<usize> = Vec::with_capacity(slp_positions.len());
                let mut cur_seg: Vec<i32> = Vec::new();
                let slp_map: BTreeMap<usize, usize> = slp_positions.into_iter().collect();
                for (idx, &f) in fr.iter().enumerate() {
                    if let Some(&nd_id) = slp_map.get(&idx) {
                        segs.push(core::mem::take(&mut cur_seg));
                        nodes.push(nd_id);
                    } else {
                        cur_seg.push(f);
                    }
                }
                segs.push(cur_seg);

                let fg_segs: Vec<(u32, u32)> = segs
                    .iter()
                    .map(|s| self.h4.fg.fg_concat_list(words, s))
                    .collect();
                let mut p_list: Vec<(u32, u32)> = Vec::with_capacity(nodes.len());
                let mut acc_p = (0u32, 0u32);
                for r in 0..nodes.len() {
                    acc_p = self.h4.fg.fg_concat(acc_p, fg_segs[r]);
                    p_list.push(acc_p);
                }
                let p_tot = self.h4.fg.fg_concat(acc_p, fg_segs[nodes.len()]);

                // Case 1: Exact `P_tot == 0` -> 100% unit-supported on ALL of `(0, ∞)`!
                if p_tot.0 == 0 {
                    let mut children: Vec<(u64, usize)> = Vec::with_capacity(nodes.len());
                    let mut valid = true;
                    for (r, &nd_id) in nodes.iter().enumerate() {
                        let (a_inv, p_inv) = self.h4.fg.z_of_node(p_list[r].1);
                        if a_inv <= 0 && p_inv >= 0 {
                            if let Some(sh) = i128_to_u64_safe(-a_inv) {
                                children.push((sh, nd_id));
                                continue;
                            }
                        }
                        valid = false;
                        break;
                    }
                    if valid {
                        return Some((children, (0, 0), (0, 0)));
                    }
                }

                if !require_zero_residual {
                    let z_ptot = self.h4.fg.z_of_node(p_tot.0);
                    // Candidate 2A: `L_pre = id`, `R_post = P_tot`
                    if Self::is_usable_zray_val(z_ptot) {
                        let mut children_a: Vec<(u64, usize)> = Vec::with_capacity(nodes.len());
                        let mut valid_a = true;
                        for (r, &nd_id) in nodes.iter().enumerate() {
                            let (a_inv, p_inv) = self.h4.fg.z_of_node(p_list[r].1);
                            if a_inv <= 0 && p_inv >= 0 {
                                if let Some(sh) = i128_to_u64_safe(-a_inv) {
                                    children_a.push((sh, nd_id));
                                    continue;
                                }
                            }
                            valid_a = false;
                            break;
                        }
                        if valid_a {
                            return Some((children_a, (0, 0), z_ptot));
                        }
                    }

                    // Candidate 2B: `L_pre = P_tot`, `R_post = id`
                    if Self::is_usable_zray_val(z_ptot) {
                        let p_tot_inv = crate::highway4::ExactFGCanonStore::fg_inv(p_tot);
                        let mut children_b: Vec<(u64, usize)> = Vec::with_capacity(nodes.len());
                        let mut valid_b = true;
                        for (r, &nd_id) in nodes.iter().enumerate() {
                            let q_r = self.h4.fg.fg_concat(p_tot_inv, p_list[r]);
                            let (a_inv, p_inv) = self.h4.fg.z_of_node(q_r.1);
                            if a_inv <= 0 && p_inv >= 0 {
                                if let Some(sh) = i128_to_u64_safe(-a_inv) {
                                    children_b.push((sh, nd_id));
                                    continue;
                                }
                            }
                            valid_b = false;
                            break;
                        }
                        if valid_b {
                            return Some((children_b, z_ptot, (0, 0)));
                        }
                    }

                    // Candidate 2C: `L_pre = segs[0]`, `R_post = segs[1];...;segs[m]`
                    let z_l0 = self.h4.fg.z_of_node(fg_segs[0].0);
                    let mut acc_q = (0u32, 0u32);
                    let mut q_list: Vec<(u32, u32)> = Vec::with_capacity(nodes.len());
                    q_list.push((0, 0));
                    for r in 1..nodes.len() {
                        acc_q = self.h4.fg.fg_concat(acc_q, fg_segs[r]);
                        q_list.push(acc_q);
                    }
                    let q_tot = self.h4.fg.fg_concat(acc_q, fg_segs[nodes.len()]);
                    let z_qtot = self.h4.fg.z_of_node(q_tot.0);
                    if Self::is_usable_zray_val(z_l0) && Self::is_usable_zray_val(z_qtot) {
                        let mut children_c: Vec<(u64, usize)> = Vec::with_capacity(nodes.len());
                        let mut valid_c = true;
                        for (r, &nd_id) in nodes.iter().enumerate() {
                            let (a_inv, p_inv) = self.h4.fg.z_of_node(q_list[r].1);
                            if a_inv <= 0 && p_inv >= 0 {
                                if let Some(sh) = i128_to_u64_safe(-a_inv) {
                                    children_c.push((sh, nd_id));
                                    continue;
                                }
                            }
                            valid_c = false;
                            break;
                        }
                        if valid_c {
                            return Some((children_c, z_l0, z_qtot));
                        }
                    }

                    // Candidate 2D: 2-child exact boundary conjugate split
                    if nodes.len() == 2 {
                        if let Some((z_lp, zw1, zw2, z_rp)) =
                            self.h4.split_conjugate_pair(words, &segs[0], &segs[1], &segs[2])
                        {
                            if Self::is_usable_zray_val(z_lp) && Self::is_usable_zray_val(z_rp) {
                                if let (Some(c1), Some(c2)) =
                                    (i128_to_u64_safe(-zw1.0), i128_to_u64_safe(-zw2.0))
                                {
                                    return Some((vec![(c1, nodes[0]), (c2, nodes[1])], z_lp, z_rp));
                                }
                            }
                        }
                    }
                }
                break;
            }

            let Some(e_idx) = expand_idx else {
                break;
            };
            if fr.len() >= 40 {
                break;
            }
            let f = fr[e_idx];
            let WireOp::Cat(eu, ev) = words[f.unsigned_abs() as usize] else {
                break;
            };
            let (u, v) = if f < 0 { (-ev, -eu) } else { (eu, ev) };
            fr.splice(e_idx..=e_idx, [u, v]);
        }

        None
    }

    pub(crate) fn get_slp_node(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        g: i32,
        ops: &mut u64,
        max_dag: &mut usize,
    ) -> Option<usize> {
        if let Some(&hit) = self.slp_memo.get(&g) {
            return hit;
        }
        if let Some(&neg_hit) = self.slp_memo.get(&(-g)) {
            return match neg_hit {
                None => {
                    self.slp_memo.insert(g, None);
                    None
                }
                Some(neg_id) => Some(self.invert_slp_node(words, neg_id)),
            };
        }
        if g == 0 || self.analyzing_set.contains(&g.unsigned_abs()) {
            return None;
        }

        let (ag, pg) = self.h4.base.z_aff(words, g);
        if ag != 0 || pg >= 0 {
            self.slp_memo.insert(g, None);
            return None;
        }
        let (dt, rt) = self.h4.base.top_aff(words, g);
        if dt != 0 {
            self.slp_memo.insert(g, None);
            return None;
        }

        let g_abs = g.unsigned_abs();
        self.analyzing_set.insert(g_abs);

        let raw_len = self.raw_word_len(words, g);
        let mut found: Option<usize> = None;
        let mut cached_fg: Option<(u32, FlatLen)> = None;

        // 1. Small base bump (e.g., BUMP_BF_1, BUMP_BF_2, BUMP_BF_1^{-1}):
        // Gate `fg.canon` behind `raw_len <= 128` so giant `2^{50}` composite combs skip straight to Step 2 in O(1)!
        if raw_len <= 128 && (-pg) <= 8 && rt >= 0 && rt <= 24 {
            let (cf, _) = self.h4.fg.canon(words, g);
            let fg_len = self.h4.fg.td.length(cf);
            cached_fg = Some((cf, fg_len));
            if fg_len <= FlatLen::from_u64(32) {
                if let Some((zlo, zhi)) =
                    self.h4.verify_base_unit_support(td, words, g, ops, max_dag)
                {
                    let id = self.alloc_slp(SlpNode {
                        kind: SlpKind::Base,
                        gate: g,
                        fg_id: cf,
                        single_base_fg: Some(cf),
                        z_lo: zlo,
                        z_hi: zhi,
                        children: Vec::new(),
                        disjoint: true,
                        depth: 0,
                    });
                    self.slp_nodes_recognized += 1;
                    found = Some(id);
                }
            }
        }

        // 2. Composite multi-nonterminal SlpNode (NO `rt` cap, NO `fg.canon` on giant combs!)
        if found.is_none() {
            if let Some((children, _, _)) =
                self.try_factor_frontier_as_slp(td, words, g, true, ops, max_dag)
            {
                let id = self.make_comp_slp(words, g, &children);
                self.slp_nodes_recognized += 1;
                found = Some(id);
            }
        }

        // 3. Slightly larger or cancelled base bump (e.g., BFLW commutator `[U, V]`)
        if found.is_none() && raw_len <= 2048 && (-pg) <= 10 && rt >= 0 && rt <= 24 {
            let (cf, fg_len) = match cached_fg {
                Some(v) => v,
                None => {
                    let (c, _) = self.h4.fg.canon(words, g);
                    (c, self.h4.fg.td.length(c))
                }
            };
            if fg_len <= FlatLen::from_u64(48) {
                if let Some((zlo, zhi)) =
                    self.h4.verify_base_unit_support(td, words, g, ops, max_dag)
                {
                    let id = self.alloc_slp(SlpNode {
                        kind: SlpKind::Base,
                        gate: g,
                        fg_id: cf,
                        single_base_fg: Some(cf),
                        z_lo: zlo,
                        z_hi: zhi,
                        children: Vec::new(),
                        disjoint: true,
                        depth: 0,
                    });
                    self.slp_nodes_recognized += 1;
                    found = Some(id);
                }
            }
        }

        self.analyzing_set.remove(&g_abs);
        self.slp_memo.insert(g, found);
        found
    }

    pub(crate) fn get_slp_step_desc(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        g: i32,
        ops: &mut u64,
        max_dag: &mut usize,
    ) -> Option<SlpStepDesc> {
        if let Some(&hit) = self.slp_step_memo.get(&g) {
            return hit;
        }
        if g == 0
            || !matches!(words[g.unsigned_abs() as usize], WireOp::Cat(_, _))
            || self.analyzing_set.contains(&g.unsigned_abs())
        {
            self.slp_step_memo.insert(g, None);
            return None;
        }

        let g_abs = g.unsigned_abs();
        self.analyzing_set.insert(g_abs);
        let mut res: Option<SlpStepDesc> = None;
        if let Some((children, z_lp, z_rp)) =
            self.try_factor_frontier_as_slp(td, words, g, false, ops, max_dag)
        {
            if let (Some(a_pre), Some(req_pre), Some(a_post), Some(req_post)) = (
                i128_to_i64_safe(z_lp.0),
                SymbolicCombSolver::req_z_stay_unit(z_lp),
                i128_to_i64_safe(z_rp.0),
                SymbolicCombSolver::req_z_stay_unit(z_rp),
            ) {
                let slp_id = self.make_comp_slp(words, g, &children);
                res = Some(SlpStepDesc {
                    gate: g,
                    slp_id,
                    a_pre,
                    req_pre,
                    a_post,
                    req_post,
                    net_dz: -(a_pre + a_post),
                });
            }
        }
        self.analyzing_set.remove(&g_abs);
        self.slp_step_memo.insert(g, res);
        res
    }

    // -------------------------------------------------------------------------
    // B. Single-Shift Leaf-Routed `O(depth)` Evaluation (`eval_slp_shifted`)
    // -------------------------------------------------------------------------

    fn eval_slp_shifted(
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
        let kind = self.slp_pool[node_id].kind;
        let gate = self.slp_pool[node_id].gate;
        let lo = acc_c.checked_add(self.slp_pool[node_id].z_lo)?;
        let hi = acc_c.checked_add(self.slp_pool[node_id].z_hi)?;

        if z < lo {
            self.slp_bypass_hits += 1;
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
            self.slp_bypass_hits += 1;
            return Some((
                FusedPiece::ZeroRay {
                    min_z: hi,
                    slope_sh: 0,
                },
                cur_f,
            ));
        }

        if kind == SlpKind::Base {
            self.slp_route_hits += 1;
            let loc_f = if acc_c > 0 {
                Self::shift_z_pos(td, cur_f, acc_c)
            } else {
                cur_f
            };
            let (pc_loc, y_loc, op_b, d_b) = self.h4.base.eval_core(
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
                Self::prepend_zeros_rope(td, y_loc.frac, acc_c)
            } else {
                y_loc.frac
            };
            let pc_out = if acc_c > 0 {
                Self::shift_piece_pos_fast(td, pc_loc, acc_c)
            } else {
                pc_loc
            };
            *max_dag = (*max_dag)
                .max(td.dag_size(out_f))
                .max(FusedDetLCRangeTable::piece_dag_size(td, pc_out));
            return Some((pc_out, out_f));
        }

        // Composite: route ONLY into children whose shifted band contains `zc`!
        let n_ch = self.slp_pool[node_id].children.len();
        let mut f_now = cur_f;
        let mut pc_acc: Option<FusedPiece> = None;
        for ci in 0..n_ch {
            let (c, ch_id) = self.slp_pool[node_id].children[ci];
            let zc = SymbolicCombSolver::z_count(td, f_now)?;
            let c_tot = acc_c.checked_add(c)?;
            let ch_lo = c_tot.checked_add(self.slp_pool[ch_id].z_lo)?;
            let ch_hi = c_tot.checked_add(self.slp_pool[ch_id].z_hi)?;
            let pc_step = if zc < ch_lo {
                self.slp_bypass_hits += 1;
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
                self.slp_bypass_hits += 1;
                FusedPiece::ZeroRay {
                    min_z: ch_hi,
                    slope_sh: 0,
                }
            } else {
                let (ps, fnxt) =
                    self.eval_slp_shifted(td, words, ch_id, c_tot, f_now, ops, max_dag)?;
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

    pub(crate) fn eval_slp_node(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        node_id: usize,
        pt: DetLCBitPoint,
        ops: &mut u64,
        max_dag: &mut usize,
    ) -> Option<(FusedPiece, DetLCBitPoint)> {
        if pt.slot >= 1 {
            self.slp_bypass_hits += 1;
            return Some((
                FusedPiece::Ray {
                    min_slot: 1,
                    shift: 0,
                },
                pt,
            ));
        }
        let (pc, out_f) = self.eval_slp_shifted(td, words, node_id, 0, pt.frac, ops, max_dag)?;
        Some((pc, DetLCBitPoint { slot: 0, frac: out_f }))
    }

    pub(crate) fn eval_slp_step_once(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        sd: SlpStepDesc,
        pt: DetLCBitPoint,
        ops: &mut u64,
        max_dag: &mut usize,
    ) -> Option<(FusedPiece, DetLCBitPoint, u64, u64)> {
        if pt.slot != 0 {
            return None;
        }
        let z_in = SymbolicCombSolver::z_count(td, pt.frac)?;
        if z_in < sd.req_pre {
            return None;
        }
        let f1 = Self::shift_z_signed(td, pt.frac, sd.a_pre as i128);
        let (pc_c, f_mid) =
            self.eval_slp_shifted(td, words, sd.slp_id, 0, f1, ops, max_dag)?;
        let z_mid = SymbolicCombSolver::z_count(td, f_mid)?;
        if z_mid < sd.req_post {
            return None;
        }
        let f2 = Self::shift_z_signed(td, f_mid, sd.a_post as i128);
        let mut pc = pc_c;
        if sd.a_pre != 0 || sd.req_pre != 0 {
            pc = comp_fused_pieces(
                td,
                FusedPiece::ZeroRay {
                    min_z: sd.req_pre,
                    slope_sh: sd.a_pre,
                },
                pc,
            );
        }
        if sd.a_post != 0 || sd.req_post != 0 {
            pc = comp_fused_pieces(
                td,
                pc,
                FusedPiece::ZeroRay {
                    min_z: sd.req_post,
                    slope_sh: sd.a_post,
                },
            );
        }
        Some((pc, DetLCBitPoint { slot: 0, frac: f2 }, z_in, z_mid))
    }

    // -------------------------------------------------------------------------
    // C. Canonical DAG-Memoized Hierarchical Block-Transfer Orbit Automaton
    // -------------------------------------------------------------------------

    #[allow(clippy::too_many_arguments)]
    fn traverse_slp_nt(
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
        let fg_id = self.slp_pool[node_id].fg_id;
        let kind = self.slp_pool[node_id].kind;
        let l_abs: i128 = (base_shift as i128) + (self.slp_pool[node_id].z_lo as i128);
        let r_abs: i128 = (base_shift as i128) + (self.slp_pool[node_id].z_hi as i128);
        let rel_z_in_i: i128 = (z_start as i128) - (base_shift as i128);

        // 1. Check canonical DAG traversal cache (`node.fg_id` shares across ALL isomorphic copies!)
        if rel_z_in_i >= 0 {
            let tkey = (fg_id, rel_z_in_i as u64, a_pre, a_post);
            if let Some(entries) = self.trav_cache.get(&tkey).cloned() {
                let loc_f = if base_shift > 0 {
                    Self::shift_z_pos(td, cur_f, base_shift)
                } else {
                    cur_f
                };
                for ent in entries {
                    if ent.t_c <= rem
                        && (ent.min_zi_rel + (base_shift as i128)) >= (req_pre as i128)
                        && (ent.min_zm_rel + (base_shift as i128)) >= (req_post as i128)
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
                                    Self::prepend_zeros_rope(td, y_rel.frac, base_shift)
                                } else {
                                    y_rel.frac
                                };
                                let pc_glob = if base_shift > 0 {
                                    Self::shift_piece_pos_fast(td, ent.pc_rel, base_shift)
                                } else {
                                    ent.pc_rel
                                };
                                self.slp_trav_cache_hits += 1;
                                self.slp_trav_steps_skipped =
                                    self.slp_trav_steps_skipped.saturating_add(ent.t_c);
                                *max_dag = (*max_dag)
                                    .max(td.dag_size(new_f))
                                    .max(FusedDetLCRangeTable::piece_dag_size(td, pc_glob));
                                return (
                                    ent.t_c,
                                    pc_glob,
                                    new_f,
                                    ent.min_zi_rel + (base_shift as i128),
                                    ent.min_zm_rel + (base_shift as i128),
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

        if kind == SlpKind::Base {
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
                let f1 = Self::shift_z_signed(td, f_now, a_pre as i128);
                let Some((pc_c, f_mid)) =
                    self.eval_slp_shifted(td, words, node_id, base_shift, f1, ops, max_dag)
                else {
                    break;
                };
                let Some(z_mid) = SymbolicCombSolver::z_count(td, f_mid) else {
                    break;
                };
                if z_mid < req_post {
                    break;
                }
                let f_nxt = Self::shift_z_signed(td, f_mid, a_post as i128);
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

        // Composite `SlpNode` traversal with O(1) gap skips & recursive `traverse_slp_nt`!
        let n_ch = self.slp_pool[node_id].children.len();
        while steps_used < rem {
            let Some(z_now) = SymbolicCombSolver::z_count(td, f_now) else {
                break;
            };
            let z_now_i = z_now as i128;
            let z1 = z_now_i - (a_pre as i128);
            if (net_dz > 0 && z1 >= r_abs) || (net_dz < 0 && z1 < l_abs) {
                exited = true;
                break;
            }
            if z_now < req_pre {
                break;
            }

            let mut active: Vec<(usize, u64, usize)> = Vec::new();
            for ci in 0..n_ch {
                let (c, ch_id) = self.slp_pool[node_id].children[ci];
                let c_abs = base_shift.saturating_add(c);
                let ch_lo = (c_abs as i128) + (self.slp_pool[ch_id].z_lo as i128);
                let ch_hi = (c_abs as i128) + (self.slp_pool[ch_id].z_hi as i128);
                if ch_lo <= z1 && z1 < ch_hi {
                    active.push((ci, c_abs, ch_id));
                }
            }

            if active.is_empty() {
                let t_gap: u64 = if net_dz > 0 {
                    let mut z1_stop = r_abs;
                    for ci in 0..n_ch {
                        let (c, ch_id) = self.slp_pool[node_id].children[ci];
                        let ent = (base_shift as i128)
                            + (c as i128)
                            + (self.slp_pool[ch_id].z_lo as i128);
                        if ent > z1 && ent < z1_stop {
                            z1_stop = ent;
                        }
                    }
                    if z1 >= (req_post as i128) && z1_stop > z1 {
                        let max_t = ((z1_stop - 1 - z1) / net_dz) + 1;
                        (rem - steps_used).min(max_t as u64)
                    } else {
                        0
                    }
                } else {
                    let mut z1_stop = l_abs;
                    for ci in 0..n_ch {
                        let (c, ch_id) = self.slp_pool[node_id].children[ci];
                        let ex = (base_shift as i128)
                            + (c as i128)
                            + (self.slp_pool[ch_id].z_hi as i128);
                        if ex <= z1 && ex > z1_stop {
                            z1_stop = ex;
                        }
                    }
                    let z_floor = (req_pre as i128)
                        .max((req_post as i128) + (a_pre as i128))
                        .max(z1_stop + (a_pre as i128));
                    if z_now_i >= z_floor {
                        let max_t = ((z_now_i - z_floor) / (-net_dz)) + 1;
                        (rem - steps_used).min(max_t as u64)
                    } else {
                        0
                    }
                };

                if t_gap >= 1 {
                    let delta = (t_gap as i128) * net_dz;
                    let z_out_i = z_now_i + delta;
                    if let Some(z_out) = i128_to_u64_safe(z_out_i) {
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
                        let z_last = z_now_i + ((t_gap - 1) as i128) * net_dz;
                        min_zi = min_zi.min(z_now_i).min(z_last);
                        min_zm = min_zm.min(z1).min(z_last - (a_pre as i128));
                        f_now = Self::shift_z_signed(td, f_now, -delta);
                        steps_used += t_gap;
                        if t_gap >= 2 {
                            self.slp_gap_skips += 1;
                            self.slp_trav_steps_skipped =
                                self.slp_trav_steps_skipped.saturating_add(t_gap - 1);
                        }
                        continue;
                    }
                }
                break;
            } else if active.len() == 1 {
                let (act_idx, c_act, ch_act) = active[0];
                let act_lo = (c_act as i128) + (self.slp_pool[ch_act].z_lo as i128);
                let act_hi = (c_act as i128) + (self.slp_pool[ch_act].z_hi as i128);
                let mut isolated = true;
                for ci in 0..n_ch {
                    if ci == act_idx {
                        continue;
                    }
                    let (c_o, ch_o) = self.slp_pool[node_id].children[ci];
                    let o_lo = (base_shift as i128)
                        + (c_o as i128)
                        + (self.slp_pool[ch_o].z_lo as i128);
                    let o_hi = (base_shift as i128)
                        + (c_o as i128)
                        + (self.slp_pool[ch_o].z_hi as i128);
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
                    let (t_sub, pc_sub, f_sub, mzi_s, mzm_s, _) = self.traverse_slp_nt(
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

            // Overlapping cluster: 1 exact step!
            let f1 = Self::shift_z_signed(td, f_now, a_pre as i128);
            let Some((pc_c, f_mid)) =
                self.eval_slp_shifted(td, words, node_id, base_shift, f1, ops, max_dag)
            else {
                break;
            };
            let Some(z_mid) = SymbolicCombSolver::z_count(td, f_mid) else {
                break;
            };
            if z_mid < req_post {
                break;
            }
            let f_nxt = Self::shift_z_signed(td, f_mid, a_post as i128);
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
            min_zi = min_zi.min(z_now_i);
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
                            Self::shift_z_pos(td, p1, base_shift)
                        } else {
                            p1
                        };
                        let p2_rel = if base_shift > 0 {
                            Self::shift_z_pos(td, p2, base_shift)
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
                        let tkey = (fg_id, rel_z_in_i as u64, a_pre, a_post);
                        let lst = self.trav_cache.entry(tkey).or_default();
                        if lst.len() < 24 {
                            lst.push(TravCacheEntry {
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

    fn is_small_base_comb(&mut self, words: &[WireOp], comb_id: usize) -> bool {
        match self.h4.comb_pool[comb_id].kind {
            CombKind::Arith { base_g, .. } => {
                let (cf, _) = self.h4.fg.canon(words, base_g);
                self.h4.fg.td.length(cf) <= FlatLen::from_u64(48)
            }
            _ => false,
        }
    }

    pub(crate) fn eval_power_comb_orbit(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        base_g: i32,
        total_steps: u64,
        pt0: DetLCBitPoint,
        ops: &mut u64,
        max_dag: &mut usize,
    ) -> (FusedPiece, DetLCBitPoint) {
        let sd5_opt = self.get_slp_step_desc(td, words, base_g, ops, max_dag);
        if sd5_opt.is_none() {
            return self
                .h4
                .eval_power_comb_orbit(td, words, base_g, total_steps, pt0, ops, max_dag);
        }

        let sd5 = sd5_opt.unwrap();

        // If `base_g` IS ALSO a single-base uniform ArithComb with small base leaf (`CascUTLC_BF`
        // / `TinyChurchBF`), Highway #4's O(1) ArithComb jumper leaps `2^{50}` in 1 step!
        // Skip Highway #4's `get_comb_step_desc` whenever `sd5.slp_id` has >= 2 distinct base leaves
        // (multi-nonterminal combs like ThueMorse/Fib/SignedBflw) to avoid `fg.canon` on giant DAGs!
        if self.slp_pool[sd5.slp_id].single_base_fg.is_some() {
            if let Some(sd4) = self.h4.get_comb_step_desc(td, words, base_g, ops, max_dag) {
                if self.is_small_base_comb(words, sd4.comb_id) {
                    return self
                        .h4
                        .eval_power_comb_orbit(td, words, base_g, total_steps, pt0, ops, max_dag);
                }
            }
        }
        let slp_z_lo = self.slp_pool[sd5.slp_id].z_lo;
        let slp_z_hi = self.slp_pool[sd5.slp_id].z_hi;
        let net_dz: i128 = sd5.net_dz as i128;

        let mut cur_pt = pt0;
        let mut pc_total = FusedPiece::Ray {
            min_slot: 0,
            shift: 0,
        };
        let mut rem = total_steps;

        while rem > 0 {
            if cur_pt.slot == 0 {
                if let Some(z_cur) = SymbolicCombSolver::z_count(td, cur_pt.frac) {
                    let z_cur_i = z_cur as i128;
                    let z1 = z_cur_i - (sd5.a_pre as i128);

                    // SHORTCUT 1: Strictly BEFORE `slp.z_lo`
                    if net_dz != 0
                        && z_cur >= sd5.req_pre
                        && z1 < (slp_z_lo as i128)
                        && z1 >= (sd5.req_post as i128)
                    {
                        let t_skip: u64 = if net_dz > 0 {
                            let max_t = (((slp_z_lo as i128) - 1 - z1) / net_dz) + 1;
                            rem.min(max_t as u64)
                        } else {
                            let z_floor = (sd5.req_pre as i128)
                                .max((sd5.req_post as i128) + (sd5.a_pre as i128));
                            if z_cur_i >= z_floor {
                                let max_t = ((z_cur_i - z_floor) / (-net_dz)) + 1;
                                rem.min(max_t as u64)
                            } else {
                                0
                            }
                        };
                        if t_skip >= 2 {
                            let delta = (t_skip as i128) * net_dz;
                            if let Some(z_out) = i128_to_u64_safe(z_cur_i + delta) {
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
                                cur_pt.frac = Self::shift_z_signed(td, cur_pt.frac, -delta);
                                pc_total = comp_fused_pieces(td, pc_total, pc_jmp);
                                rem -= t_skip;
                                self.h4.comb_orbit_jumps += 1;
                                self.h4.comb_orbit_steps_skipped =
                                    self.h4.comb_orbit_steps_skipped.saturating_add(t_skip);
                                continue;
                            }
                        }
                    }

                    // SHORTCUT 2: Strictly AFTER `slp.z_hi`
                    if net_dz != 0
                        && z_cur >= sd5.req_pre
                        && z1 >= (slp_z_hi as i128)
                        && z1 >= (sd5.req_post as i128)
                    {
                        let z_floor = (sd5.req_pre as i128)
                            .max((sd5.req_post as i128) + (sd5.a_pre as i128))
                            .max((slp_z_hi as i128) + (sd5.a_pre as i128));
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
                                req_z_all =
                                    req_z_all.saturating_add(((t_skip - 1) as i128) * (-net_dz));
                            }
                            if let (Some(req_u), Some(sh_i64)) =
                                (i128_to_u64_safe(req_z_all), i128_to_i64_safe(-delta))
                            {
                                let pc_jmp = FusedPiece::ZeroRay {
                                    min_z: req_u,
                                    slope_sh: sh_i64,
                                };
                                cur_pt.frac = Self::shift_z_signed(td, cur_pt.frac, -delta);
                                pc_total = comp_fused_pieces(td, pc_total, pc_jmp);
                                rem -= t_skip;
                                self.h4.comb_orbit_jumps += 1;
                                self.h4.comb_orbit_steps_skipped =
                                    self.h4.comb_orbit_steps_skipped.saturating_add(t_skip);
                                continue;
                            }
                        }
                    }

                    // SHORTCUT 3: Inside `[slp.z_lo, slp.z_hi)` -> Canonical DAG-Memoized `traverse_slp_nt`!
                    if net_dz != 0
                        && z_cur >= sd5.req_pre
                        && z1 >= (slp_z_lo as i128)
                        && z1 < (slp_z_hi as i128)
                    {
                        let (t_sub, pc_sub, f_sub, _, _, _) = self.traverse_slp_nt(
                            td,
                            words,
                            sd5.slp_id,
                            0,
                            cur_pt.frac,
                            rem,
                            sd5.a_pre,
                            sd5.req_pre,
                            sd5.a_post,
                            sd5.req_post,
                            ops,
                            max_dag,
                        );
                        if t_sub >= 1 {
                            pc_total = comp_fused_pieces(td, pc_total, pc_sub);
                            cur_pt.frac = f_sub;
                            rem -= t_sub;
                            if t_sub >= 2 {
                                self.h4.comb_orbit_jumps += 1;
                            }
                            continue;
                        }
                    }

                    // Single step via `SlpStepDesc`
                    if let Some((pc1, y1, _, _)) =
                        self.eval_slp_step_once(td, words, sd5, cur_pt, ops, max_dag)
                    {
                        pc_total = comp_fused_pieces(td, pc_total, pc1);
                        cur_pt = y1;
                        rem -= 1;
                        continue;
                    }
                }
            }

            // Boundary fallback + FixedGermJump
            let (pc1, y1) = self.eval_core_inner(td, words, base_g, cur_pt, false, ops, max_dag);
            if rem >= 2 {
                match pc1 {
                    FusedPiece::Cell { s1, p1, s2, p2 } if s1 == s2 && p1 == p2 => {
                        pc_total = comp_fused_pieces(td, pc_total, pc1);
                        self.h4.base.germ_jumps += 1;
                        break;
                    }
                    FusedPiece::Ray { min_slot, shift } if shift >= 0 && cur_pt.slot >= min_slot => {
                        if let Some(nsh) = i128_to_i64_safe((shift as i128) * (rem as i128)) {
                            let pc_jmp = FusedPiece::Ray {
                                min_slot,
                                shift: nsh,
                            };
                            pc_total = comp_fused_pieces(td, pc_total, pc_jmp);
                            cur_pt.slot = (cur_pt.slot as i128 + nsh as i128) as u64;
                            self.h4.base.germ_jumps += 1;
                            break;
                        }
                    }
                    FusedPiece::ZeroRay { min_z, slope_sh } if slope_sh <= 0 => {
                        if let Some(nsh) = i128_to_i64_safe((slope_sh as i128) * (rem as i128)) {
                            let pc_jmp = FusedPiece::ZeroRay {
                                min_z,
                                slope_sh: nsh,
                            };
                            if let Some(y_j) = apply_fused_piece(td, pc_jmp, cur_pt) {
                                pc_total = comp_fused_pieces(td, pc_total, pc_jmp);
                                cur_pt = y_j;
                                self.h4.base.germ_jumps += 1;
                                break;
                            }
                        }
                    }
                    _ => {}
                }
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
            let (pc, y) = self.eval_core_inner(td, words, w, cur_pt, false, ops, max_dag);
            cur_pt = y;
            pc_acc = comp_fused_pieces(td, pc_acc, pc);
        }
        (pc_acc, cur_pt)
    }

    pub(crate) fn get_conj_pow_desc_fast(
        &mut self,
        words: &[WireOp],
        g: i32,
    ) -> Option<crate::highway4::ConjPowDesc> {
        if let Some(hit) = self.pow_memo5.get(&g) {
            return hit.clone();
        }
        if g == 0 || !matches!(words[g.unsigned_abs() as usize], WireOp::Cat(_, _)) {
            self.pow_memo5.insert(g, None);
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
            let Some((sub_g, l, m, r)) = self.h4.detect_doubling(words, cur) else {
                break;
            };
            // O(|m|) adjacent gate-ID cancellation BEFORE touching `ExactFGCanonStore`,
            // preventing `fg.canon` from materializing giant `2^{50}` composite combs in `m`!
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
                if m_red.iter().any(|&w| self.raw_word_len(words, w) > 4096) {
                    break;
                }
                if self.h4.fg.fg_concat_list(words, &m_red).0 != 0 {
                    break;
                }
            }
            if l.iter().any(|&w| self.raw_word_len(words, w) > 4096)
                || r.iter().any(|&w| self.raw_word_len(words, w) > 4096)
            {
                break;
            }
            let c_l = self.h4.fg.fg_concat_list(words, &l);
            let c_r = self.h4.fg.fg_concat_list(words, &r);
            let c_lr = self.h4.fg.fg_concat(c_l, c_r);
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
            Some(crate::highway4::ConjPowDesc {
                base_g: cur,
                power,
                l_facs: l_acc,
                r_facs: r_acc,
            })
        } else {
            None
        };
        self.pow_memo5.insert(g, res.clone());
        res
    }

    // -------------------------------------------------------------------------
    // D. Core Highway #5 Evaluation Dispatch (`PieceSLP` FIRST!)
    // -------------------------------------------------------------------------

    pub(crate) fn eval_core_inner(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        k: i32,
        pt: DetLCBitPoint,
        is_top_level: bool,
        ops: &mut u64,
        max_dag: &mut usize,
    ) -> (FusedPiece, DetLCBitPoint) {
        if self.h4.in_analysis {
            let (pc, y, op_b, d_b) = self.h4.base.eval_core(td, words, k, pt);
            *ops += op_b;
            *max_dag = (*max_dag).max(d_b);
            return (pc, y);
        }

        *ops += 1;
        self.h4.base.total_calls += 1;
        if is_top_level {
            self.h4.base.top_level_eval_calls += 1;
        } else {
            self.h4.base.recursive_eval_calls += 1;
        }
        *max_dag = (*max_dag).max(td.dag_size(pt.frac));

        if k == 0 {
            self.h4.base.total_hits += 1;
            if is_top_level {
                self.h4.base.top_level_hits += 1;
            } else {
                self.h4.base.recursive_hits += 1;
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
            .h4
            .base
            .cache
            .get_mut(&k)
            .and_then(|tree| tree.lookup(td, pt));
        if let Some((pc, y)) = hit {
            self.h4.base.total_hits += 1;
            if is_top_level {
                self.h4.base.top_level_hits += 1;
            } else {
                self.h4.base.recursive_hits += 1;
            }
            *max_dag = (*max_dag)
                .max(td.dag_size(y.frac))
                .max(FusedDetLCRangeTable::piece_dag_size(td, pc));
            return (pc, y);
        }

        // 2. Exact `O(1)` `top_aff` (`Ray`) & `z_aff` (`ZeroRay`) fast paths
        let (d_top, r_top) = self.h4.base.top_aff(words, k);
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
            self.h4.base.ray_shortcuts += 1;
            self.h4.base.cache_insert(td, k, pc, is_top_level);
            return (pc, y);
        }
        if pt.slot == 0 {
            let (a_z, p_z) = self.h4.base.z_aff(words, k);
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
                    self.h4.base.ray_shortcuts += 1;
                    self.h4.base.cache_insert(td, k, pc, is_top_level);
                    *max_dag = (*max_dag).max(td.dag_size(y.frac));
                    return (pc, y);
                }
            }
        }

        // 3. WEAPON A: Conjugated Power Tower `H_s = W_L ; G^{2^s} ; W_R` + Highway #5 Orbit Automaton!
        if let Some(pdesc) = self.get_conj_pow_desc_fast(words, k) {
            let (pc_l, pt1) = self.eval_chain(td, words, &pdesc.l_facs, pt, ops, max_dag);
            let (pc_pow, pt2) = self.eval_power_comb_orbit(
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
            self.h4.conj_pow_jumps += 1;
            self.h4.base.cache_insert(td, k, pc, is_top_level);
            *max_dag = (*max_dag)
                .max(td.dag_size(y.frac))
                .max(FusedDetLCRangeTable::piece_dag_size(td, pc));
            return (pc, y);
        }

        // 4. WEAPON B: Multi-Nonterminal `PieceSLP` (`O(depth)` Disjoint-Support Routing, ZERO cache pollution!)
        if let Some(slp_id) = self.get_slp_node(td, words, k, ops, max_dag) {
            if self.slp_pool[slp_id].kind == SlpKind::Comp {
                if let Some((pc, y)) = self.eval_slp_node(td, words, slp_id, pt, ops, max_dag) {
                    return (pc, y);
                }
            }
        }

        // 5. WEAPON C: Shifted `SlpStepDesc` (`F_0 = L_pre ; SlpNode ; R_post`) on `slot = 0`!
        if let Some(sdesc) = self.get_slp_step_desc(td, words, k, ops, max_dag) {
            if let Some((pc, y, _, _)) =
                self.eval_slp_step_once(td, words, sdesc, pt, ops, max_dag)
            {
                return (pc, y);
            }
        }

        // 6. Structural evaluation (dispatches sub-gates back into `PieceSLPSolver`!)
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
        self.h4.base.cache_insert(td, k, pc, is_top_level);
        (pc, y)
    }

    /// Evaluate `words[k]` at arbitrary dyadic point `pt` using Highway #5 (`PieceSLPSolver`).
    pub fn eval_point_online(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        k: i32,
        pt: DetLCBitPoint,
    ) -> (FusedPiece, DetLCBitPoint, u64, usize) {
        self.h4.base.sync_sq_info(words);
        self.h4.base.total_queries += 1;
        let prev_owner = td.set_active_owner(DETLC_OWNER_BIT);
        let mut ops = 0u64;
        let mut max_dag = 0usize;
        let (pc, y) = self.eval_core_inner(td, words, k, pt, true, &mut ops, &mut max_dag);
        self.h4.base.total_fused_ops += ops;
        self.h4.base.check_bit_rope_clean(td, y.frac);
        td.set_active_owner(prev_owner);
        (pc, y, ops, max_dag)
    }

    /// Exact `TopSign(g) = cmp(g(1), 1)` with dual `lift`-peeling + Highway #5 (`PieceSLPSolver`)!
    pub fn eval_topsign_online(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        k: i32,
    ) -> FusedTopSignResult {
        self.h4.base.sync_sq_info(words);
        self.h4.base.total_queries += 1;
        let prev_owner = td.set_active_owner(DETLC_OWNER_BIT);
        let facs = self.h4.base.peel_topsign_factors(words, k);
        if facs.is_empty() {
            self.h4.base.total_fused_ops += 1;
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
        self.h4.base.total_fused_ops += tot_ops;
        self.h4.base.check_bit_rope_clean(td, cur_pt.frac);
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
}

// =============================================================================
// 3. Closed-UTLC Head-to-Head Runner: Highway #5 (`PieceSLP`) vs Flat `RangeTable`
// =============================================================================

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum H5Sched {
    Fifo,
    Lifo,
    Outer,
    SeDpn,
}

impl H5Sched {
    pub fn as_str(self) -> &'static str {
        match self {
            H5Sched::Fifo => "fifo",
            H5Sched::Lifo => "lifo",
            H5Sched::Outer => "outer",
            H5Sched::SeDpn => "se_dpn",
        }
    }
}

#[inline]
fn redex_tier_se_dpn(g: &S8Graph, i: u32, j: u32) -> u8 {
    let a = g.nodes[&i].tag;
    let b = g.nodes[&j].tag;
    if a == S8Tag::Ep || b == S8Tag::En || (a == S8Tag::H && b == S8Tag::K) {
        0
    } else if a == S8Tag::L && b == S8Tag::A {
        1
    } else if a == S8Tag::H || b == S8Tag::K {
        2
    } else if a == S8Tag::P && b == S8Tag::A {
        3
    } else if a == S8Tag::L && b == S8Tag::N {
        4
    } else {
        5
    }
}

fn move_selected_to_front(g: &mut S8Graph, sched: H5Sched) {
    if g.todo.len() <= 1 || sched == H5Sched::Fifo {
        return;
    }
    let idx = match sched {
        H5Sched::Fifo => 0,
        H5Sched::Lifo => g.todo.len() - 1,
        H5Sched::Outer => {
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
        H5Sched::SeDpn => {
            let mut bi = 0usize;
            let mut bt = 255u8;
            for (k, &(i, j)) in g.todo.iter().enumerate() {
                let t = redex_tier_se_dpn(g, i, j);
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
pub struct Highway5CaseResult {
    pub name: String,
    pub sched: String,
    pub mode: String,
    pub ast_size: usize,
    pub steps: u64,
    pub halted: bool,
    pub pn_queries: u64,
    pub ann: u64,
    pub comm: u64,
    pub w_highway5: usize,
    pub argmax_w_h5: i32,
    pub ops_highway5: u64,
    pub wall_h5_ms: f64,
    pub slp_nodes_recognized: u64,
    pub slp_route_hits: u64,
    pub slp_bypass_hits: u64,
    pub slp_trav_cache_hits: u64,
    pub slp_gap_skips: u64,
    pub comb_orbit_jumps: u64,
    pub steps_skipped: u64,
    pub w_flat: Option<usize>,
    pub argmax_w_flat: Option<i32>,
    pub ops_flat: Option<u64>,
    pub wall_flat_ms: Option<f64>,
    pub flat_steps_checked: u64,
    pub flat_parity_exact: Option<bool>,
    pub mismatches: u64,
    pub leaks: u64,
}

/// Runs a closed-UTLC term under Highway #5 (`PieceSLPSolver`) using exact `colors.Net`
/// post-order compilation (`S8Graph::compile_colors_order`) and schedule `sched`, optionally
/// cross-checking against flat `FusedDetLCRangeTable` for `flat_check_steps` steps (0 = skip flat,
/// >= `max_steps` = full lockstep head-to-head!) with `0` mismatches!
pub fn run_highway5_closed_utlc_case(
    name: &str,
    arena: &TermArena,
    root: TermId,
    sched: H5Sched,
    max_steps: u64,
    beta_free: bool,
    flat_check_steps: u64,
) -> Highway5CaseResult {
    assert!(
        arena.is_closed(root),
        "Open term in run_highway5_closed_utlc_case: {}",
        name
    );
    let ast_size = arena.ast_size(root);
    let mode = if beta_free { "BF" } else { "NB" }.to_string();

    let t_h5 = Instant::now();
    let mut g_h5 = S8Graph::compile_colors_order(arena, root);
    let mut td_h5 = TurboDetLC::new();
    let mut h5 = PieceSLPSolver::new();
    let mut h5_signs: Vec<i8> = Vec::new();
    let mut h5_ops = 0u64;
    let mut pn_queries = 0u64;
    let mut ann = 0u64;
    let mut comm = 0u64;
    let mut mismatches = 0u64;
    let mut steps = 0u64;

    while !g_h5.todo.is_empty() && steps < max_steps {
        move_selected_to_front(&mut g_h5, sched);
        let &(i_p, j_p) = g_h5.todo.front().unwrap();
        let ni = g_h5.nodes[&i_p];
        let nj = g_h5.nodes[&j_p];
        let mut pn_is_ann = false;
        let mut la_bit = false;

        if ni.tag == S8Tag::P && nj.tag == S8Tag::N {
            pn_queries += 1;
            let mw = g_h5.mates[&(S8Loc::Nd(i_p), 0)].1;
            let wa_w = g_h5.words.cat(ni.fw, mw);
            let g_w = g_h5.words.cat(wa_w, -nj.fw);
            let res = h5.eval_topsign_online(&mut td_h5, &g_h5.words.ops, g_w);
            h5_ops += res.fused_ops;
            h5_signs.push(res.sgn);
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
            let w_la = g_h5.mates[&(S8Loc::Nd(i_p), 0)].1;
            let res = h5.eval_topsign_online(&mut td_h5, &g_h5.words.ops, w_la);
            h5_ops += res.fused_ops;
            la_bit = res.sgn <= 0;
            h5_signs.push(res.sgn + 10);
        }

        if g_h5.fire_step(pn_is_ann, la_bit).is_none() {
            break;
        }
        steps += 1;
    }
    let wall_h5_ms = t_h5.elapsed().as_secs_f64() * 1000.0;
    let halted = g_h5.todo.is_empty();
    let (w_highway5, argmax_w_h5) = h5.max_table_width();
    let mut leaks = h5.h4.base.leaks + td_h5.bitwidth_overflows();

    let mut w_flat = None;
    let mut argmax_w_flat = None;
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
        let mut fl_signs: Vec<i8> = Vec::with_capacity(h5_signs.len());
        let mut fl_ops = 0u64;
        let mut st_fl = 0u64;

        while !g_fl.todo.is_empty() && st_fl < target_fl {
            move_selected_to_front(&mut g_fl, sched);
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
        let parity = st_fl == target_fl && cmp_n <= h5_signs.len() && fl_signs[..] == h5_signs[..cmp_n];
        if !parity {
            mismatches += 1;
        }
        leaks += fl.leaks + td_fl.bitwidth_overflows();
        let mut wf = 0usize;
        let mut gf = 0i32;
        for (&g, tree) in &fl.cache {
            if tree.len() > wf {
                wf = tree.len();
                gf = g;
            }
        }
        w_flat = Some(wf);
        argmax_w_flat = Some(gf);
        ops_flat = Some(fl_ops);
        wall_flat_ms = Some(fl_ms);
        flat_parity_exact = Some(parity);
        flat_steps_checked = st_fl;
    }

    Highway5CaseResult {
        name: name.to_string(),
        sched: sched.as_str().to_string(),
        mode,
        ast_size,
        steps,
        halted,
        pn_queries,
        ann,
        comm,
        w_highway5,
        argmax_w_h5,
        ops_highway5: h5_ops,
        wall_h5_ms,
        slp_nodes_recognized: h5.slp_nodes_recognized,
        slp_route_hits: h5.slp_route_hits,
        slp_bypass_hits: h5.slp_bypass_hits,
        slp_trav_cache_hits: h5.slp_trav_cache_hits,
        slp_gap_skips: h5.slp_gap_skips,
        comb_orbit_jumps: h5.h4.comb_orbit_jumps,
        steps_skipped: h5.total_steps_skipped(),
        w_flat,
        argmax_w_flat,
        ops_flat,
        wall_flat_ms,
        flat_steps_checked,
        flat_parity_exact,
        mismatches,
        leaks,
    }
}

// =============================================================================
// 4. Symbolic Multi-Nonterminal Combs (`k = 1..=50+`, `> 10^{15}` Bumps in `< 1 ms`!)
// =============================================================================

#[derive(Clone, Debug)]
pub struct SymbolicMultiNtRow {
    pub family: String,
    pub k: u32,
    pub total_bumps: u64,
    pub orbit_steps: u64,
    pub dag_gates: usize,
    pub w_highway5: usize,
    pub ops_highway5: u64,
    pub wall_h5_ms: f64,
    pub slp_nodes_recognized: u64,
    pub slp_trav_cache_hits: u64,
    pub steps_skipped: u64,
    pub w_flat: Option<usize>,
    pub ops_flat: Option<u64>,
    pub wall_flat_ms: Option<f64>,
    pub exact_oracle_match: bool,
    pub mismatches: u64,
}

fn build_base_bumps(ops: &mut Vec<WireOp>) -> (i32, i32, i32) {
    // ops[0] = Id, ops[1] = X (-1 = x0)
    let mut add = |op: WireOp| -> i32 {
        let id = ops.len() as i32;
        ops.push(op);
        id
    };
    let x2 = add(WireOp::Cat(1, 1));
    let l_x0 = add(WireOp::Lift(-1));
    let l_x = add(WireOp::Lift(1));
    let t1 = add(WireOp::Cat(-1, l_x0));
    let t2 = add(WireOp::Cat(t1, 1));
    let b_base = add(WireOp::Cat(t2, l_x));
    // B_1 = x0^2 ; B_base ; X^2 (adds +1 one on z=1, supported on z in [1, 3))
    let b1_a = add(WireOp::Cat(-x2, b_base));
    let b1 = add(WireOp::Cat(b1_a, x2));
    // B_2 = B_1 ; B_1 (adds +2 ones on z=1, distinct fg_id, supported on z in [1, 3))
    let b2 = add(WireOp::Cat(b1, b1));
    (x2, b1, b2)
}

/// Builds `ThueMorseCombDAG(k)` (`k = 1..=50`, `2^k` bumps, `1,125,899,906,842,624` at `k = 50`!):
/// - `A_0 = B_1 (+1)`, `B_0 = B_2 (+2)`,
/// - `A_i = A_{i-1} ; σ_{2^i}(B_{i-1})`, `B_i = B_{i-1} ; σ_{2^i}(A_{i-1})`,
/// - `F_0 = A_k ; X^2`, `F_k = F_0^{2^k}`.
pub fn build_thue_morse_comb_dag(k: u32) -> (Vec<WireOp>, i32, i32) {
    assert!(k >= 1 && k <= 52);
    let mut ops = vec![WireOp::Id, WireOp::X];
    let (x2, b1, b2) = build_base_bumps(&mut ops);
    let mut add = |op: WireOp| -> i32 {
        let id = ops.len() as i32;
        ops.push(op);
        id
    };

    let mut xpow = vec![1i32, x2];
    for _ in 2..=(k as usize) {
        let prev = *xpow.last().unwrap();
        xpow.push(add(WireOp::Cat(prev, prev)));
    }

    let mut a_cur = b1;
    let mut b_cur = b2;
    for i in 1..=(k as usize) {
        let sh = xpow[i];
        let sb1 = add(WireOp::Cat(-sh, b_cur));
        let sb2 = add(WireOp::Cat(sb1, sh));
        let a_nxt = add(WireOp::Cat(a_cur, sb2));

        let sa1 = add(WireOp::Cat(-sh, a_cur));
        let sa2 = add(WireOp::Cat(sa1, sh));
        let b_nxt = add(WireOp::Cat(b_cur, sa2));

        a_cur = a_nxt;
        b_cur = b_nxt;
    }

    let mut f_cur = add(WireOp::Cat(a_cur, x2));
    for _ in 0..k {
        f_cur = add(WireOp::Cat(f_cur, f_cur));
    }
    (ops, a_cur, f_cur)
}

/// Evaluates `ThueMorseCombDAG(k)` (`k = 1..=50`) with exact closed-form oracle
/// `(0, 0^{1 + 2*2^k} ++ 1^{4 + 3*2^{k-1}} ++ 0)` and flat `RangeTable` parity for `k <= 8`!
pub fn run_symbolic_thue_morse_comb_dag(k: u32, check_flat_if_le_8: bool) -> SymbolicMultiNtRow {
    let (words, _comb_id, root_id) = build_thue_morse_comb_dag(k);
    let n_bumps = 1u64 << k;
    let init_ones = 4u64;
    let exp_z = 1 + 2 * n_bumps;
    let exp_ones = init_ones + 3 * (1u64 << (k - 1));

    let t0 = Instant::now();
    let mut td = TurboDetLC::new();
    let mut h5 = PieceSLPSolver::new();
    let r0 = td.mk_run_u64(0, 1);
    let r1 = td.mk_run_u64(1, init_ones);
    let tail = td.concat(r1, r0);
    let frac_in = td.concat(r0, tail);
    let (_, y_h5, ops_h5, _) = h5.eval_point_online(
        &mut td,
        &words,
        root_id,
        DetLCBitPoint {
            slot: 0,
            frac: frac_in,
        },
    );
    let wall_h5_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let (w_h5, _) = h5.max_table_width();

    let ez = td.mk_run_u64(0, exp_z);
    let eo = td.mk_run_u64(1, exp_ones);
    let e_end = td.mk_run_u64(0, 1);
    let e_tail = td.concat(eo, e_end);
    let exp_f = td.concat(ez, e_tail);
    let exact_ok = y_h5.slot == 0 && y_h5.frac == exp_f;
    let mut mismatches = if exact_ok { 0 } else { 1 };

    let mut w_flat = None;
    let mut ops_flat = None;
    let mut wall_flat_ms = None;
    if check_flat_if_le_8 && k <= 8 {
        let tf = Instant::now();
        let mut tdf = TurboDetLC::new();
        let mut fl = FusedDetLCRangeTable::new();
        let f0 = tdf.mk_run_u64(0, 1);
        let f1 = tdf.mk_run_u64(1, init_ones);
        let ft = tdf.concat(f1, f0);
        let fin = tdf.concat(f0, ft);
        let (y_fl, fl_ops, _) = fl.eval_point_online(
            &mut tdf,
            &words,
            root_id,
            DetLCBitPoint { slot: 0, frac: fin },
        );
        let fl_ms = tf.elapsed().as_secs_f64() * 1000.0;
        let ez2 = tdf.mk_run_u64(0, exp_z);
        let eo2 = tdf.mk_run_u64(1, exp_ones);
        let ee2 = tdf.mk_run_u64(0, 1);
        let et2 = tdf.concat(eo2, ee2);
        let ef2 = tdf.concat(ez2, et2);
        if y_fl.slot != 0 || y_fl.frac != ef2 {
            mismatches += 1;
        }
        w_flat = Some(fl.max_fused_width());
        ops_flat = Some(fl_ops);
        wall_flat_ms = Some(fl_ms);
    }

    SymbolicMultiNtRow {
        family: "ThueMorseCombDAG".to_string(),
        k,
        total_bumps: n_bumps,
        orbit_steps: n_bumps,
        dag_gates: words.len(),
        w_highway5: w_h5,
        ops_highway5: ops_h5,
        wall_h5_ms,
        slp_nodes_recognized: h5.slp_nodes_recognized,
        slp_trav_cache_hits: h5.slp_trav_cache_hits,
        steps_skipped: h5.total_steps_skipped(),
        w_flat,
        ops_flat,
        wall_flat_ms,
        exact_oracle_match: exact_ok && mismatches == 0,
        mismatches,
    }
}

/// Builds `SignedBflwCombDAG(k)` (`k = 1..=50`, `2^k` alternating `±B_1` bumps, `1.13×10^{15}` at `k = 50`!):
/// - `B_0 = B_1 (+1)`, `I_0 = -B_1 (-1)`,
/// - `B_i = B_{i-1} ; σ_{2^i}(I_{i-1})`, `I_i = I_{i-1} ; σ_{2^i}(B_{i-1})`,
/// - `F_0 = B_k ; X^2`, `F_k = F_0^{2^k}`.
pub fn build_signed_bflw_comb_dag(k: u32) -> (Vec<WireOp>, i32, i32) {
    assert!(k >= 1 && k <= 52);
    let mut ops = vec![WireOp::Id, WireOp::X];
    let (x2, b1, _b2) = build_base_bumps(&mut ops);
    let mut add = |op: WireOp| -> i32 {
        let id = ops.len() as i32;
        ops.push(op);
        id
    };

    let mut xpow = vec![1i32, x2];
    for _ in 2..=(k as usize) {
        let prev = *xpow.last().unwrap();
        xpow.push(add(WireOp::Cat(prev, prev)));
    }

    let mut b_cur = b1;
    let mut i_cur = -b1;
    for i in 1..=(k as usize) {
        let sh = xpow[i];
        let si1 = add(WireOp::Cat(-sh, i_cur));
        let si2 = add(WireOp::Cat(si1, sh));
        let b_nxt = add(WireOp::Cat(b_cur, si2));

        let sb1 = add(WireOp::Cat(-sh, b_cur));
        let sb2 = add(WireOp::Cat(sb1, sh));
        let i_nxt = add(WireOp::Cat(i_cur, sb2));

        b_cur = b_nxt;
        i_cur = i_nxt;
    }

    let mut f_cur = add(WireOp::Cat(b_cur, x2));
    for _ in 0..k {
        f_cur = add(WireOp::Cat(f_cur, f_cur));
    }
    (ops, b_cur, f_cur)
}

/// Evaluates `SignedBflwCombDAG(k)` (`k = 1..=50`) with exact closed-form oracle
/// `(0, 0^{1 + 2*2^k} ++ 1^6 ++ 0)` (every prefix sum in `{-1, 0, +1}`, total sum `0`!)
/// and flat `RangeTable` parity for `k <= 8`!
pub fn run_symbolic_signed_bflw_comb_dag(k: u32, check_flat_if_le_8: bool) -> SymbolicMultiNtRow {
    let (words, _comb_id, root_id) = build_signed_bflw_comb_dag(k);
    let n_bumps = 1u64 << k;
    let init_ones = 6u64;
    let exp_z = 1 + 2 * n_bumps;
    let exp_ones = init_ones;

    let t0 = Instant::now();
    let mut td = TurboDetLC::new();
    let mut h5 = PieceSLPSolver::new();
    let r0 = td.mk_run_u64(0, 1);
    let r1 = td.mk_run_u64(1, init_ones);
    let tail = td.concat(r1, r0);
    let frac_in = td.concat(r0, tail);
    let (_, y_h5, ops_h5, _) = h5.eval_point_online(
        &mut td,
        &words,
        root_id,
        DetLCBitPoint {
            slot: 0,
            frac: frac_in,
        },
    );
    let wall_h5_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let (w_h5, _) = h5.max_table_width();

    let ez = td.mk_run_u64(0, exp_z);
    let eo = td.mk_run_u64(1, exp_ones);
    let e_end = td.mk_run_u64(0, 1);
    let e_tail = td.concat(eo, e_end);
    let exp_f = td.concat(ez, e_tail);
    let exact_ok = y_h5.slot == 0 && y_h5.frac == exp_f;
    let mut mismatches = if exact_ok { 0 } else { 1 };

    let mut w_flat = None;
    let mut ops_flat = None;
    let mut wall_flat_ms = None;
    if check_flat_if_le_8 && k <= 8 {
        let tf = Instant::now();
        let mut tdf = TurboDetLC::new();
        let mut fl = FusedDetLCRangeTable::new();
        let f0 = tdf.mk_run_u64(0, 1);
        let f1 = tdf.mk_run_u64(1, init_ones);
        let ft = tdf.concat(f1, f0);
        let fin = tdf.concat(f0, ft);
        let (y_fl, fl_ops, _) = fl.eval_point_online(
            &mut tdf,
            &words,
            root_id,
            DetLCBitPoint { slot: 0, frac: fin },
        );
        let fl_ms = tf.elapsed().as_secs_f64() * 1000.0;
        let ez2 = tdf.mk_run_u64(0, exp_z);
        let eo2 = tdf.mk_run_u64(1, exp_ones);
        let ee2 = tdf.mk_run_u64(0, 1);
        let et2 = tdf.concat(eo2, ee2);
        let ef2 = tdf.concat(ez2, et2);
        if y_fl.slot != 0 || y_fl.frac != ef2 {
            mismatches += 1;
        }
        w_flat = Some(fl.max_fused_width());
        ops_flat = Some(fl_ops);
        wall_flat_ms = Some(fl_ms);
    }

    SymbolicMultiNtRow {
        family: "SignedBflwCombDAG".to_string(),
        k,
        total_bumps: n_bumps,
        orbit_steps: n_bumps,
        dag_gates: words.len(),
        w_highway5: w_h5,
        ops_highway5: ops_h5,
        wall_h5_ms,
        slp_nodes_recognized: h5.slp_nodes_recognized,
        slp_trav_cache_hits: h5.slp_trav_cache_hits,
        steps_skipped: h5.total_steps_skipped(),
        w_flat,
        ops_flat,
        wall_flat_ms,
        exact_oracle_match: exact_ok && mismatches == 0,
        mismatches,
    }
}

/// Builds `FibCombDAG(k)` (`k = 1..=74`, `Fib(k+1)` bumps — `20.37B` at `k = 50`, `2.11×10^{15}` at `k = 74`!):
/// - `G_0 = B_1 (+1)`, `G_1 = B_2 (+2)`, `S_0 = X^2`, `S_1 = X^2`,
/// - `G_i = G_{i-1} ; (-S_{i-1} ; G_{i-2} ; S_{i-1})`, `S_i = S_{i-1} ; S_{i-2}`,
/// - `F_0 = G_k ; X^2`, `F_root = F_0^{2^p}` where `2^p` is the smallest power of 2 `>= Fib(k+1)`.
/// Returns `(words, G_k, F_root, n1_bumps, n2_bumps, orbit_steps)`.
pub fn build_fib_comb_dag(k: u32) -> (Vec<WireOp>, i32, i32, u64, u64, u64) {
    assert!(k >= 1 && k <= 75);
    let mut ops = vec![WireOp::Id, WireOp::X];
    let (x2, b1, b2) = build_base_bumps(&mut ops);
    let mut add = |op: WireOp| -> i32 {
        let id = ops.len() as i32;
        ops.push(op);
        id
    };

    let mut g_vec = vec![b1, b2];
    let mut s_vec = vec![x2, x2];
    let mut n1_vec = vec![1u64, 0u64];
    let mut n2_vec = vec![0u64, 1u64];

    for i in 2..=(k as usize) {
        let sh = s_vec[i - 1];
        let c1 = add(WireOp::Cat(-sh, g_vec[i - 2]));
        let c2 = add(WireOp::Cat(c1, sh));
        let gi = add(WireOp::Cat(g_vec[i - 1], c2));
        let si = add(WireOp::Cat(s_vec[i - 1], s_vec[i - 2]));
        g_vec.push(gi);
        s_vec.push(si);
        n1_vec.push(n1_vec[i - 1] + n1_vec[i - 2]);
        n2_vec.push(n2_vec[i - 1] + n2_vec[i - 2]);
    }

    let gk = g_vec[k as usize];
    let n1 = n1_vec[k as usize];
    let n2 = n2_vec[k as usize];
    let total_bumps = n1 + n2;
    let mut p = 0u32;
    while (1u64 << p) < total_bumps {
        p += 1;
    }
    let orbit_steps = 1u64 << p;

    let mut f_cur = add(WireOp::Cat(gk, x2));
    for _ in 0..p {
        f_cur = add(WireOp::Cat(f_cur, f_cur));
    }
    (ops, gk, f_cur, n1, n2, orbit_steps)
}

/// Evaluates `FibCombDAG(k)` (`k = 1..=74`) with exact closed-form oracle
/// `(0, 0^{1 + 2*2^p} ++ 1^{4 + n1 + 2*n2} ++ 0)` and flat `RangeTable` parity for `k <= 12`!
pub fn run_symbolic_fib_comb_dag(k: u32, check_flat_if_le_12: bool) -> SymbolicMultiNtRow {
    let (words, _comb_id, root_id, n1, n2, orbit_steps) = build_fib_comb_dag(k);
    let total_bumps = n1 + n2;
    let init_ones = 4u64;
    let exp_z = 1 + 2 * orbit_steps;
    let exp_ones = init_ones + n1 + 2 * n2;

    let t0 = Instant::now();
    let mut td = TurboDetLC::new();
    let mut h5 = PieceSLPSolver::new();
    let r0 = td.mk_run_u64(0, 1);
    let r1 = td.mk_run_u64(1, init_ones);
    let tail = td.concat(r1, r0);
    let frac_in = td.concat(r0, tail);
    let (_, y_h5, ops_h5, _) = h5.eval_point_online(
        &mut td,
        &words,
        root_id,
        DetLCBitPoint {
            slot: 0,
            frac: frac_in,
        },
    );
    let wall_h5_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let (w_h5, _) = h5.max_table_width();

    let ez = td.mk_run_u64(0, exp_z);
    let eo = td.mk_run_u64(1, exp_ones);
    let e_end = td.mk_run_u64(0, 1);
    let e_tail = td.concat(eo, e_end);
    let exp_f = td.concat(ez, e_tail);
    let exact_ok = y_h5.slot == 0 && y_h5.frac == exp_f;
    let mut mismatches = if exact_ok { 0 } else { 1 };

    let mut w_flat = None;
    let mut ops_flat = None;
    let mut wall_flat_ms = None;
    if check_flat_if_le_12 && k <= 12 {
        let tf = Instant::now();
        let mut tdf = TurboDetLC::new();
        let mut fl = FusedDetLCRangeTable::new();
        let f0 = tdf.mk_run_u64(0, 1);
        let f1 = tdf.mk_run_u64(1, init_ones);
        let ft = tdf.concat(f1, f0);
        let fin = tdf.concat(f0, ft);
        let (y_fl, fl_ops, _) = fl.eval_point_online(
            &mut tdf,
            &words,
            root_id,
            DetLCBitPoint { slot: 0, frac: fin },
        );
        let fl_ms = tf.elapsed().as_secs_f64() * 1000.0;
        let ez2 = tdf.mk_run_u64(0, exp_z);
        let eo2 = tdf.mk_run_u64(1, exp_ones);
        let ee2 = tdf.mk_run_u64(0, 1);
        let et2 = tdf.concat(eo2, ee2);
        let ef2 = tdf.concat(ez2, et2);
        if y_fl.slot != 0 || y_fl.frac != ef2 {
            mismatches += 1;
        }
        w_flat = Some(fl.max_fused_width());
        ops_flat = Some(fl_ops);
        wall_flat_ms = Some(fl_ms);
    }

    SymbolicMultiNtRow {
        family: "FibCombDAG".to_string(),
        k,
        total_bumps,
        orbit_steps,
        dag_gates: words.len(),
        w_highway5: w_h5,
        ops_highway5: ops_h5,
        wall_h5_ms,
        slp_nodes_recognized: h5.slp_nodes_recognized,
        slp_trav_cache_hits: h5.slp_trav_cache_hits,
        steps_skipped: h5.total_steps_skipped(),
        w_flat,
        ops_flat,
        wall_flat_ms,
        exact_oracle_match: exact_ok && mismatches == 0,
        mismatches,
    }
}
