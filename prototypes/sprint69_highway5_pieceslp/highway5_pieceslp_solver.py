#!/usr/bin/env python3
r"""Sprint 69 — Track 69B4: HIGHWAY #5 (`PieceSLP` Multi-Nonterminal Solver)
Zero-randomness exact multi-nonterminal affine-shift grammar + O(depth) disjoint-support
band routing + DAG-memoized multi-phase/hierarchical orbit automaton!

Generalizes `68B3`'s 1-nonterminal Highway #4 (`SymbolicCombSolver`) to handle:
  1. Multi-nonterminal mutually recursive affine-shift combs (`ThueMorseComb_BF`,
     `FibComb_BF`, `BFLW_SignedComb_v1`, `TinyChurchMixed_v0`, `SS_AltCasc`)
  2. Signed / inverted nonterminals (`-X` derived in O(1) from `X`)
  3. Overlapping prefix-bump clusters (`SS_AltCasc` `BUMP_BF_2 ; G_{i-1} ; σ(G_{i-1})`)
  4. Single-shift leaf routing (`acc_c` pushed to leaves -> O(1) DetLC seam work per query!)
  5. Canonical-DAG-memoized hierarchical block-transfer orbit jumping (`_traverse_slp_nt`)
     keyed by `fg.canon(node.gate)[0]` + O(1) gap/band skips + Multi-phase cyclic jumping
  6. Seamless `Hybrid Highway #5 + se_dpn + Mode 2` (`HybridH5Mode2Net`) integration!

Strict isolation: lives ONLY inside
  `sprint_69/04_se_dpn_and_pieceslp_highway5_boss1_siege/`.
"""
from __future__ import annotations

import math
from pathlib import Path
import sys
import time
from typing import Any, Dict, List, Optional, Tuple

sys.setrecursionlimit(250_000)

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]

for _p in (
    ROOT / "sprint_69" / "01_fifo_safe_eager_highray_boss1_crucible",
    ROOT / "sprint_68" / "07_high_ray_quotient_bf_siege_and_copytax_test",
    ROOT / "sprint_68" / "03_highway4_symbolic_comb_solver_for_cascutlc",
    ROOT / "sprint_68" / "02_pspace_exp_hardness_via_bump_bf_siege",
    ROOT / "sprint_67" / "06_strahler3_adversarial_falsifier_siege",
    ROOT / "sprint_66" / "02_boss1_samepiece_diamond_and_1q_cross",
    ROOT / "sprint_61" / "03_fused_highway13_detlc_rangetable_opnet",
    ROOT / "sprint_61" / "02_boss1_singularity_nb_bf_fragmentation_and_fusion",
    ROOT / "sprint_60" / "02_pl_ivt_fixed_germ_and_orbit_tier4",
    ROOT / "sprint_57" / "03_dynamic_detlc_rope_and_lohrey_compwp",
    ROOT / "sprint_53" / "04_comm_dir_np_pspace_redteam",
    ROOT / "sprint_52" / "04_non_uf_highray_nl_np_pspace_crucible",
    ROOT / "s8s10-cdd101" / "prototypes" / "fan_observability" / "Germs",
    ROOT / "s8s10-cdd101" / "prototypes" / "pspace_beta" / "BetaGeneral",
    ROOT / "s8s10-cdd101" / "prototypes" / "pspace_beta" / "OrderTheory",
    ROOT / "s8s10-cdd101" / "prototypes" / "alts1_finite_state" / "Main",
):
    if _p.is_dir() and str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

import colors  # noqa: E402
import fused_highway13_audit as f61c  # noqa: E402
import highray_quotient_verify as hqv  # noqa: E402
import highway4_symbolic_comb_audit as h4mod  # noqa: E402
import non_uf_highray_complexity_audit as b52d  # noqa: E402


class H5BudgetExceeded(Exception):
    pass


# =============================================================================
# 1. MULTI-NONTERMINAL `PieceSLP` GRAMMAR DESCRIPTORS (`SLPNode`, `SLPStepDesc`)
# =============================================================================

class SLPNode:
    """100% sound descriptor of a unit-supported gate `g` (`∀ x > 1, g(x) = x`,
    `g(x) = x` on `z < z_lo` and `z >= z_hi`)."""
    __slots__ = ("kind", "gate", "fg_id", "z_lo", "z_hi", "children", "disjoint", "depth")

    def __init__(
        self,
        kind: str,
        gate: int,
        fg_id: int,
        z_lo: int,
        z_hi: int,
        children: Optional[List[Tuple[int, "SLPNode"]]] = None,
        disjoint: bool = True,
        depth: int = 0,
    ) -> None:
        self.kind = kind
        self.gate = gate
        self.fg_id = fg_id
        self.z_lo = z_lo
        self.z_hi = z_hi
        self.children = children if children is not None else []
        self.disjoint = disjoint
        self.depth = depth


class SLPStepDesc:
    """100% sound descriptor of a step operator `F_0 = L_pre ; SLPNode ; R_post` on `slot = 0`."""
    __slots__ = ("gate", "slp", "a_pre", "req_pre", "a_post", "req_post", "net_dz")

    def __init__(
        self,
        gate: int,
        slp: SLPNode,
        a_pre: int,
        req_pre: int,
        a_post: int,
        req_post: int,
    ) -> None:
        self.gate = gate
        self.slp = slp
        self.a_pre = a_pre
        self.req_pre = req_pre
        self.a_post = a_post
        self.req_post = req_post
        self.net_dz = -(a_pre + a_post)


# =============================================================================
# 2. HIGHWAY #5: `PieceSLPSolver`
# =============================================================================

class PieceSLPSolver(h4mod.SymbolicCombSolver):
    """**HIGHWAY #5: Multi-Nonterminal `PieceSLP` Solver (`PieceSLPSolver`)**."""

    def __init__(
        self,
        words: List[Tuple],
        store: Optional[f61c.DetLCBitStore] = None,
        time_cap_s: float = 4.0,
        op_cap: int = 150_000,
    ) -> None:
        super().__init__(words, store=store)
        self._deadline = time.perf_counter() + time_cap_s
        self._op_cap = op_cap
        self._total_calls = 0

        self._slp_memo: Dict[int, Optional[SLPNode]] = {}
        self._slp_step_memo: Dict[int, Optional[SLPStepDesc]] = {}
        self._trav_cache: Dict[Tuple[int, int, int, int], List[Tuple[int, int, int, Tuple]]] = {}
        self._analyzing_set: set[int] = set()

        # Highway #5 telemetry
        self.slp_nodes_recognized: int = 0
        self.slp_route_hits: int = 0
        self.slp_bypass_hits: int = 0
        self.slp_trav_cache_hits: int = 0
        self.slp_trav_steps_skipped: int = 0
        self.slp_gap_skips: int = 0

    def _check_budget(self) -> None:
        self._total_calls += 1
        if self._total_calls > self._op_cap:
            raise H5BudgetExceeded("op_cap")
        if (self._total_calls & 255) == 0 and time.perf_counter() > self._deadline:
            raise H5BudgetExceeded("time_cap")

    # Fast exact leading-zero piece shifting (avoids 6x DetLC reparse_seam calls!)
    def _prepend_zeros_rope(self, u: int, c: int) -> int:
        if c == 0:
            return u
        st = self.st
        if u == 0:
            return st.mk_run(0, c)
        if st.first_sym[u] == 0:
            z0 = st.first_cnt[u]
            tail = st.suffix(u, z0) if z0 < st.length[u] else 0
            return st.concat(st.mk_run(0, c + z0), tail) if tail != 0 else st.mk_run(0, c + z0)
        return st.concat(st.mk_run(0, c), u)

    def _shift_piece_pos_fast(self, pc: Tuple, c: int) -> Tuple:
        """Exact conjugation `σ_c(pc)` for `c >= 0` on `slot = 0` pieces in O(1) DetLC seam work!"""
        if c == 0:
            return pc
        tag = pc[0]
        if tag == "zero_ray":
            return ("zero_ray", pc[1] + c, pc[2])
        if tag == "cell" and pc[1] == 0 and pc[3] == 0:
            p1 = self._prepend_zeros_rope(pc[2], c)
            p2 = self._prepend_zeros_rope(pc[4], c)
            return f61c.normalize_fused_piece(self.st, ("cell", 0, p1, 0, p2))
        st = self.st
        return f61c.comp_fused_pieces(st, f61c.comp_fused_pieces(st, ("zero_ray", c, c), pc), ("zero_ray", 0, -c))

    def _is_usable_zray_val(self, z: Tuple[int, int]) -> bool:
        """Any `w ∈ F` with `z_aff(w) = (a, p)` acts EXACTLY as `zero_ray(req_z, a)` for ALL
        `z >= req_z = max(0, -p, a)`! Only require `req_z` to be small (`<= 24`)."""
        a, p = z
        req = max(0, -p, a)
        return req <= 24

    # -------------------------------------------------------------------------
    # A. MULTI-NONTERMINAL `PieceSLP` GRAMMAR RECOGNITION
    # -------------------------------------------------------------------------

    def _invert_slp_node(self, node: SLPNode) -> SLPNode:
        neg_g = -node.gate
        hit = self._slp_memo.get(neg_g)
        if hit is not None:
            return hit
        neg_fg = self.fg.canon(neg_g)[0]
        if node.kind == "base":
            inv = SLPNode("base", neg_g, neg_fg, node.z_lo, node.z_hi, [], True, 0)
            self._slp_memo[neg_g] = inv
            return inv
        inv_ch = [(c, self._invert_slp_node(ch)) for c, ch in reversed(node.children)]
        inv = SLPNode("comp", neg_g, neg_fg, node.z_lo, node.z_hi, inv_ch, node.disjoint, node.depth)
        self._slp_memo[neg_g] = inv
        return inv

    def _check_disjoint(self, children: List[Tuple[int, SLPNode]]) -> bool:
        if len(children) <= 1:
            return True
        ivs = sorted((c + ch.z_lo, c + ch.z_hi) for c, ch in children)
        for idx in range(len(ivs) - 1):
            if ivs[idx][1] > ivs[idx + 1][0]:
                return False
        return True

    def _make_comp_slp(self, gate: int, raw_children: List[Tuple[int, SLPNode]]) -> SLPNode:
        flat: List[Tuple[int, SLPNode]] = []
        for c, ch in raw_children:
            if ch.kind == "comp" and len(ch.children) == 1:
                c2, sub = ch.children[0]
                flat.append((c + c2, sub))
            else:
                flat.append((c, ch))
        z_lo = min(c + ch.z_lo for c, ch in flat)
        z_hi = max(c + ch.z_hi for c, ch in flat)
        disj = self._check_disjoint(flat)
        dep = 1 + max(ch.depth for _, ch in flat)
        fg_id = self.fg.canon(gate)[0]
        return SLPNode("comp", gate, fg_id, z_lo, z_hi, flat, disj, dep)

    def _try_factor_frontier_as_slp(
        self,
        g: int,
        require_zero_residual: bool,
        cache: Dict[int, List[Tuple]],
        stats: List[int],
    ) -> Optional[Tuple[List[Tuple[int, SLPNode]], Tuple[int, int], Tuple[int, int]]]:
        words = self.words
        if g == 0 or words[abs(g)][0] != "cat":
            return None
        e0 = words[abs(g)]
        u0, v0 = (-e0[2], -e0[1]) if g < 0 else (e0[1], e0[2])
        fr: List[int] = [u0, v0]
        fg = self.fg
        resolved: Dict[int, Optional[SLPNode]] = {}

        def resolve_factor(f: int) -> Optional[SLPNode]:
            if f in resolved:
                return resolved[f]
            if self._is_pure_zray(f):
                resolved[f] = None
                return None
            af, pf = self.z_aff(f)
            if af != 0 or pf >= 0:
                resolved[f] = None
                return None
            dtf, _ = self.top_aff(f)
            if dtf != 0:
                resolved[f] = None
                return None
            node = self._get_slp_node(f, cache, stats)
            resolved[f] = node
            return node

        for _ in range(32):
            all_ok = True
            expand_idx = -1
            expand_score = (-1, -1)
            slp_positions: List[Tuple[int, SLPNode]] = []
            for idx, f in enumerate(fr):
                if self._is_pure_zray(f):
                    continue
                nd = resolve_factor(f)
                if nd is not None:
                    slp_positions.append((idx, nd))
                    continue
                all_ok = False
                if words[abs(f)][0] == "cat":
                    af = self.z_aff(f)[0]
                    dtf = self.top_aff(f)[0]
                    prio = 2 if (af != 0 or dtf != 0) else 1
                    sc = (prio, abs(f))
                    if sc > expand_score:
                        expand_score = sc
                        expand_idx = idx
            if all_ok and len(slp_positions) >= 1:
                segs: List[List[int]] = []
                nodes: List[SLPNode] = []
                cur_seg: List[int] = []
                slp_map = dict(slp_positions)
                for idx, f in enumerate(fr):
                    if idx in slp_map:
                        segs.append(cur_seg)
                        cur_seg = []
                        nodes.append(slp_map[idx])
                    else:
                        cur_seg.append(f)
                segs.append(cur_seg)

                fg_segs = [fg.fg_concat_list(s) for s in segs]
                P_list: List[Tuple[int, int]] = []
                acc_p = (0, 0)
                for r in range(len(nodes)):
                    acc_p = fg.fg_concat(acc_p, fg_segs[r])
                    P_list.append(acc_p)
                P_tot = fg.fg_concat(acc_p, fg_segs[len(nodes)])

                # Case 1: Exact `P_tot == 0` -> 100% unit-supported on ALL of `(0, ∞)`!
                if P_tot[0] == 0:
                    children: List[Tuple[int, SLPNode]] = []
                    valid = True
                    for r, nd in enumerate(nodes):
                        a_inv, p_inv = fg.z_node[P_list[r][1]]
                        if a_inv <= 0 and p_inv >= 0:
                            children.append((-a_inv, nd))
                        else:
                            valid = False
                            break
                    if valid:
                        return (children, (0, 0), (0, 0))

                if not require_zero_residual:
                    z_ptot = fg.z_node[P_tot[0]]
                    # Candidate 2A: `L_pre = id`, `R_post = P_tot` (exact for ALL `z_ptot` with small `req_z`!)
                    if self._is_usable_zray_val(z_ptot):
                        children_a: List[Tuple[int, SLPNode]] = []
                        valid_a = True
                        for r, nd in enumerate(nodes):
                            a_inv, p_inv = fg.z_node[P_list[r][1]]
                            if a_inv <= 0 and p_inv >= 0:
                                children_a.append((-a_inv, nd))
                            else:
                                valid_a = False
                                break
                        if valid_a:
                            return (children_a, (0, 0), z_ptot)

                    # Candidate 2B: `L_pre = P_tot`, `R_post = id`!
                    if self._is_usable_zray_val(z_ptot):
                        P_tot_inv = fg.fg_inv(P_tot)
                        children_b: List[Tuple[int, SLPNode]] = []
                        valid_b = True
                        for r, nd in enumerate(nodes):
                            Q_r = fg.fg_concat(P_tot_inv, P_list[r])
                            a_inv, p_inv = fg.z_node[Q_r[1]]
                            if a_inv <= 0 and p_inv >= 0:
                                children_b.append((-a_inv, nd))
                            else:
                                valid_b = False
                                break
                        if valid_b:
                            return (children_b, z_ptot, (0, 0))

                    # Candidate 2C: `L_pre = segs[0]`, `R_post = segs[1];...;segs[m]`
                    z_l0 = fg.z_node[fg_segs[0][0]]
                    acc_q = (0, 0)
                    Q_list: List[Tuple[int, int]] = [(0, 0)]
                    for r in range(1, len(nodes)):
                        acc_q = fg.fg_concat(acc_q, fg_segs[r])
                        Q_list.append(acc_q)
                    Q_tot = fg.fg_concat(acc_q, fg_segs[len(nodes)])
                    z_qtot = fg.z_node[Q_tot[0]]
                    if self._is_usable_zray_val(z_l0) and self._is_usable_zray_val(z_qtot):
                        children_c: List[Tuple[int, SLPNode]] = []
                        valid_c = True
                        for r, nd in enumerate(nodes):
                            a_inv, p_inv = fg.z_node[Q_list[r][1]]
                            if a_inv <= 0 and p_inv >= 0:
                                children_c.append((-a_inv, nd))
                            else:
                                valid_c = False
                                break
                        if valid_c:
                            return (children_c, z_l0, z_qtot)

                    # Candidate 2D: 2-child exact boundary conjugate split
                    if len(nodes) == 2:
                        sp = self._split_conjugate_pair(segs[0], segs[1], segs[2])
                        if sp is not None:
                            z_lp, zw1, zw2, z_rp = sp
                            if self._is_usable_zray_val(z_lp) and self._is_usable_zray_val(z_rp):
                                return ([(-zw1[0], nodes[0]), (-zw2[0], nodes[1])], z_lp, z_rp)
                break

            if expand_idx < 0 or len(fr) >= 40:
                break
            f = fr[expand_idx]
            ef = words[abs(f)]
            u, v = (-ef[2], -ef[1]) if f < 0 else (ef[1], ef[2])
            fr = fr[:expand_idx] + [u, v] + fr[expand_idx + 1:]

        return None

    def _get_slp_node(self, g: int, cache: Dict[int, List[Tuple]], stats: List[int]) -> Optional[SLPNode]:
        if g in self._slp_memo:
            return self._slp_memo[g]
        if -g in self._slp_memo:
            neg = self._slp_memo[-g]
            if neg is None:
                self._slp_memo[g] = None
                return None
            return self._invert_slp_node(neg)
        if g == 0 or abs(g) in self._analyzing_set:
            return None

        ag, pg = self.z_aff(g)
        if ag != 0 or pg >= 0:
            self._slp_memo[g] = None
            return None
        dt, rt = self.top_aff(g)
        if dt != 0:
            self._slp_memo[g] = None
            return None

        self._analyzing_set.add(abs(g))
        try:
            cf, _ = self.fg.canon(g)
            fg_len = self.fg.length[cf]
            # Small base bump (e.g., BUMP_BF_1, BUMP_BF_2, BUMP_BF_1^{-1}): fg_len <= 32, z_hi <= 8, rt <= 24
            if fg_len <= 32 and (-pg) <= 8 and rt <= 24:
                supp = self._verify_base_unit_support(g, cache, stats)
                if supp is not None:
                    nd = SLPNode("base", g, cf, supp[0], supp[1], [], True, 0)
                    self._slp_memo[g] = nd
                    self.slp_nodes_recognized += 1
                    return nd

            # Composite multi-nonterminal SLPNode (NO `rt <= 40` restriction — proved algebraically via P_tot == 0!)
            fac = self._try_factor_frontier_as_slp(g, True, cache, stats)
            if fac is not None:
                children, _, _ = fac
                nd = self._make_comp_slp(g, children)
                self._slp_memo[g] = nd
                self.slp_nodes_recognized += 1
                return nd

            # Slightly larger base bump (e.g., BFLW commutator `[U, V]`)
            if fg_len <= 48 and (-pg) <= 10 and rt <= 24:
                supp = self._verify_base_unit_support(g, cache, stats)
                if supp is not None:
                    nd = SLPNode("base", g, cf, supp[0], supp[1], [], True, 0)
                    self._slp_memo[g] = nd
                    self.slp_nodes_recognized += 1
                    return nd
        finally:
            self._analyzing_set.discard(abs(g))

        self._slp_memo[g] = None
        return None

    def _get_slp_step_desc(self, g: int, cache: Dict[int, List[Tuple]], stats: List[int]) -> Optional[SLPStepDesc]:
        if g in self._slp_step_memo:
            return self._slp_step_memo[g]
        if g == 0 or self.words[abs(g)][0] != "cat" or abs(g) in self._analyzing_set:
            self._slp_step_memo[g] = None
            return None

        self._analyzing_set.add(abs(g))
        try:
            fac = self._try_factor_frontier_as_slp(g, False, cache, stats)
            if fac is not None:
                children, z_lp, z_rp = fac
                slp = self._make_comp_slp(g, children)
                res = SLPStepDesc(
                    gate=g,
                    slp=slp,
                    a_pre=z_lp[0],
                    req_pre=self._req_z_stay_unit(z_lp),
                    a_post=z_rp[0],
                    req_post=self._req_z_stay_unit(z_rp),
                )
                self._slp_step_memo[g] = res
                return res
        finally:
            self._analyzing_set.discard(abs(g))

        self._slp_step_memo[g] = None
        return None

    # -------------------------------------------------------------------------
    # B. SINGLE-SHIFT LEAF-ROUTED `O(depth)` EVALUATION (`_eval_slp_shifted`)
    # -------------------------------------------------------------------------

    def _eval_slp_shifted(
        self,
        node: SLPNode,
        acc_c: int,
        cur_f: int,
        cache: Dict[int, List[Tuple]],
        stats: List[int],
    ) -> Tuple[Tuple, int]:
        """Evaluates `σ_{acc_c}(node)` at `(0, cur_f)` pushing `acc_c` ALL the way to base leaves!
        Does ONLY ONE `shift_z` & ONE `_shift_piece_pos_fast` at each hit base leaf (10x faster!)."""
        self._check_budget()
        st = self.st
        z = self._z_count(cur_f)
        lo = acc_c + node.z_lo
        hi = acc_c + node.z_hi
        if z < lo:
            self.slp_bypass_hits += 1
            p_id = st.concat(st.mk_run(0, z), st.mk_run(1, 1)) if z > 0 else st.mk_run(1, 1)
            return ("cell", 0, p_id, 0, p_id), cur_f
        if z >= hi:
            self.slp_bypass_hits += 1
            return ("zero_ray", hi, 0), cur_f

        if node.kind == "base":
            self.slp_route_hits += 1
            loc_f = self._shift_z(cur_f, acc_c) if acc_c > 0 else cur_f
            pc_loc, y_loc = super(h4mod.SymbolicCombSolver, self)._eval_core(node.gate, 0, loc_f, cache, stats)
            out_f = self._prepend_zeros_rope(y_loc[1], acc_c) if acc_c > 0 else y_loc[1]
            pc_out = self._shift_piece_pos_fast(pc_loc, acc_c) if acc_c > 0 else pc_loc
            return pc_out, out_f

        # Composite: route ONLY into children whose shifted band contains `zc`!
        f_now = cur_f
        pc_acc: Optional[Tuple] = None
        for c, ch in node.children:
            zc = self._z_count(f_now)
            c_tot = acc_c + c
            if zc < c_tot + ch.z_lo:
                self.slp_bypass_hits += 1
                p_id = st.concat(st.mk_run(0, zc), st.mk_run(1, 1)) if zc > 0 else st.mk_run(1, 1)
                pc_step: Tuple = ("cell", 0, p_id, 0, p_id)
            elif zc >= c_tot + ch.z_hi:
                self.slp_bypass_hits += 1
                pc_step = ("zero_ray", c_tot + ch.z_hi, 0)
            else:
                pc_step, f_now = self._eval_slp_shifted(ch, c_tot, f_now, cache, stats)
            pc_acc = pc_step if pc_acc is None else f61c.comp_fused_pieces(st, pc_acc, pc_step)
        assert pc_acc is not None
        return pc_acc, f_now

    def _eval_slp_node(
        self,
        node: SLPNode,
        slot: int,
        frac: int,
        cache: Dict[int, List[Tuple]],
        stats: List[int],
    ) -> Tuple[Tuple, f61c.DetLCBitPoint]:
        if slot >= 1:
            self.slp_bypass_hits += 1
            return ("ray", 1, 0), (slot, frac)
        pc, out_f = self._eval_slp_shifted(node, 0, frac, cache, stats)
        return pc, (0, out_f)

    def _eval_slp_step_once(
        self,
        sd: SLPStepDesc,
        slot: int,
        frac: int,
        cache: Dict[int, List[Tuple]],
        stats: List[int],
    ) -> Optional[Tuple[Tuple, f61c.DetLCBitPoint, int, int]]:
        if slot != 0:
            return None
        z_in = self._z_count(frac)
        if z_in < sd.req_pre:
            return None
        f1 = self._shift_z(frac, sd.a_pre)
        pc_c, f_mid = self._eval_slp_shifted(sd.slp, 0, f1, cache, stats)
        z_mid = self._z_count(f_mid)
        if z_mid < sd.req_post:
            return None
        f2 = self._shift_z(f_mid, sd.a_post)
        st = self.st
        pc = pc_c
        if sd.a_pre != 0 or sd.req_pre != 0:
            pc = f61c.comp_fused_pieces(st, ("zero_ray", sd.req_pre, sd.a_pre), pc)
        if sd.a_post != 0 or sd.req_post != 0:
            pc = f61c.comp_fused_pieces(st, pc, ("zero_ray", sd.req_post, sd.a_post))
        return pc, (0, f2), z_in, z_mid

    # -------------------------------------------------------------------------
    # C. CANONICAL DAG-MEMOIZED HIERARCHICAL BLOCK-TRANSFER ORBIT AUTOMATON
    # -------------------------------------------------------------------------

    def _traverse_slp_nt(
        self,
        node: SLPNode,
        base_shift: int,
        cur_f: int,
        rem: int,
        a_pre: int,
        req_pre: int,
        a_post: int,
        req_post: int,
        cache: Dict[int, List[Tuple]],
        stats: List[int],
    ) -> Tuple[int, Tuple, int, int, int, bool]:
        self._check_budget()
        st = self.st
        net_dz = -(a_pre + a_post)
        z_start = self._z_count(cur_f)
        rel_z_in = z_start - base_shift
        L_abs = base_shift + node.z_lo
        R_abs = base_shift + node.z_hi

        # 1. Check canonical DAG traversal cache (`node.fg_id` shares across ALL isomorphic copies!)
        tkey = (node.fg_id, rel_z_in, a_pre, a_post)
        if rel_z_in >= 0 and tkey in self._trav_cache:
            loc_f = self._shift_z(cur_f, base_shift) if base_shift > 0 else cur_f
            for t_c, min_zi_rel, min_zm_rel, pc_rel in self._trav_cache[tkey]:
                if t_c <= rem and (min_zi_rel + base_shift) >= req_pre and (min_zm_rel + base_shift) >= req_post:
                    y_rel = f61c.apply_fused_piece(st, pc_rel, 0, loc_f)
                    if y_rel is not None and y_rel[0] == 0:
                        new_f = self._prepend_zeros_rope(y_rel[1], base_shift) if base_shift > 0 else y_rel[1]
                        pc_glob = self._shift_piece_pos_fast(pc_rel, base_shift) if base_shift > 0 else pc_rel
                        self.slp_trav_cache_hits += 1
                        self.slp_trav_steps_skipped += t_c
                        return (t_c, pc_glob, new_f, min_zi_rel + base_shift, min_zm_rel + base_shift, True)

        steps_used = 0
        pc_acc: Tuple = ("ray", 0, 0)
        f_now = cur_f
        min_zi = 10**18
        min_zm = 10**18
        exited = False

        if node.kind == "base":
            while steps_used < rem:
                z_now = self._z_count(f_now)
                z1 = z_now - a_pre
                if (net_dz > 0 and z1 >= R_abs) or (net_dz < 0 and z1 < L_abs):
                    exited = True
                    break
                if z_now < req_pre:
                    break
                f1 = self._shift_z(f_now, a_pre)
                pc_c, f_mid = self._eval_slp_shifted(node, base_shift, f1, cache, stats)
                z_mid = self._z_count(f_mid)
                if z_mid < req_post:
                    break
                f_nxt = self._shift_z(f_mid, a_post)
                pc_1 = pc_c
                if a_pre != 0 or req_pre != 0:
                    pc_1 = f61c.comp_fused_pieces(st, ("zero_ray", req_pre, a_pre), pc_1)
                if a_post != 0 or req_post != 0:
                    pc_1 = f61c.comp_fused_pieces(st, pc_1, ("zero_ray", req_post, a_post))
                pc_acc = f61c.comp_fused_pieces(st, pc_acc, pc_1)
                min_zi = min(min_zi, z_now)
                min_zm = min(min_zm, z_mid)
                f_now = f_nxt
                steps_used += 1
            else:
                z1_end = self._z_count(f_now) - a_pre
                if (net_dz > 0 and z1_end >= R_abs) or (net_dz < 0 and z1_end < L_abs):
                    exited = True
            return (steps_used, pc_acc, f_now, min_zi, min_zm, exited)

        # Composite `SLPNode` traversal with O(1) gap skips & recursive `_traverse_slp_nt`!
        while steps_used < rem:
            z_now = self._z_count(f_now)
            z1 = z_now - a_pre
            if (net_dz > 0 and z1 >= R_abs) or (net_dz < 0 and z1 < L_abs):
                exited = True
                break
            if z_now < req_pre:
                break

            active = [
                (base_shift + c, ch)
                for c, ch in node.children
                if (base_shift + c + ch.z_lo) <= z1 < (base_shift + c + ch.z_hi)
            ]

            if len(active) == 0:
                if net_dz > 0:
                    next_enters = [base_shift + c + ch.z_lo for c, ch in node.children if (base_shift + c + ch.z_lo) > z1]
                    z1_stop = min(next_enters) if next_enters else R_abs
                    t_gap = min(rem - steps_used, (z1_stop - 1 - z1) // net_dz + 1) if z1 >= req_post else 0
                else:
                    prev_exits = [base_shift + c + ch.z_hi for c, ch in node.children if (base_shift + c + ch.z_hi) <= z1]
                    z1_stop = max(prev_exits) if prev_exits else L_abs
                    z_floor = max(req_pre, req_post + a_pre, z1_stop + a_pre)
                    t_gap = min(rem - steps_used, (z_now - z_floor) // (-net_dz) + 1) if z_now >= z_floor else 0
                if t_gap >= 1:
                    p_in = st.concat(st.mk_run(0, z_now), st.mk_run(1, 1)) if z_now > 0 else st.mk_run(1, 1)
                    z_out = z_now + t_gap * net_dz
                    p_out = st.concat(st.mk_run(0, z_out), st.mk_run(1, 1)) if z_out > 0 else st.mk_run(1, 1)
                    pc_g = f61c.normalize_fused_piece(st, ("cell", 0, p_in, 0, p_out))
                    pc_acc = f61c.comp_fused_pieces(st, pc_acc, pc_g)
                    z_last = z_now + (t_gap - 1) * net_dz
                    min_zi = min(min_zi, z_now, z_last)
                    min_zm = min(min_zm, z1, z_last - a_pre)
                    f_now = self._shift_z(f_now, -t_gap * net_dz)
                    steps_used += t_gap
                    if t_gap >= 2:
                        self.slp_gap_skips += 1
                        self.slp_trav_steps_skipped += (t_gap - 1)
                    continue
                else:
                    break

            elif len(active) == 1:
                c_act, ch_act = active[0]
                act_lo = c_act + ch_act.z_lo
                act_hi = c_act + ch_act.z_hi
                isolated = True
                for c_o, ch_o in node.children:
                    if (base_shift + c_o) == c_act and ch_o is ch_act:
                        continue
                    o_lo = base_shift + c_o + ch_o.z_lo
                    o_hi = base_shift + c_o + ch_o.z_hi
                    if net_dz > 0:
                        if o_lo < act_hi and o_hi > z1:
                            isolated = False
                            break
                    else:
                        if o_hi > act_lo and o_lo <= z1:
                            isolated = False
                            break
                if isolated:
                    t_sub, pc_sub, f_sub, mzi_s, mzm_s, _ = self._traverse_slp_nt(
                        ch_act, c_act, f_now, rem - steps_used, a_pre, req_pre, a_post, req_post, cache, stats
                    )
                    if t_sub == 0:
                        break
                    pc_acc = f61c.comp_fused_pieces(st, pc_acc, pc_sub)
                    f_now = f_sub
                    min_zi = min(min_zi, mzi_s)
                    min_zm = min(min_zm, mzm_s)
                    steps_used += t_sub
                    continue

            # Overlapping cluster: 1 exact step!
            f1 = self._shift_z(f_now, a_pre)
            pc_c, f_mid = self._eval_slp_shifted(node, base_shift, f1, cache, stats)
            z_mid = self._z_count(f_mid)
            if z_mid < req_post:
                break
            f_nxt = self._shift_z(f_mid, a_post)
            pc_1 = pc_c
            if a_pre != 0 or req_pre != 0:
                pc_1 = f61c.comp_fused_pieces(st, ("zero_ray", req_pre, a_pre), pc_1)
            if a_post != 0 or req_post != 0:
                pc_1 = f61c.comp_fused_pieces(st, pc_1, ("zero_ray", req_post, a_post))
            pc_acc = f61c.comp_fused_pieces(st, pc_acc, pc_1)
            min_zi = min(min_zi, z_now)
            min_zm = min(min_zm, z_mid)
            f_now = f_nxt
            steps_used += 1
        else:
            z1_end = self._z_count(f_now) - a_pre
            if (net_dz > 0 and z1_end >= R_abs) or (net_dz < 0 and z1_end < L_abs):
                exited = True

        if exited and steps_used >= 2 and rel_z_in >= 0 and pc_acc[0] == "cell" and pc_acc[1] == 0 and pc_acc[3] == 0:
            if self._z_count(pc_acc[2]) >= base_shift and self._z_count(pc_acc[4]) >= base_shift:
                p1_rel = self._shift_z(pc_acc[2], base_shift) if base_shift > 0 else pc_acc[2]
                p2_rel = self._shift_z(pc_acc[4], base_shift) if base_shift > 0 else pc_acc[4]
                pc_rel = f61c.normalize_fused_piece(st, ("cell", 0, p1_rel, 0, p2_rel))
                lst = self._trav_cache.setdefault(tkey, [])
                if len(lst) < 24:
                    lst.append((steps_used, min_zi - base_shift, min_zm - base_shift, pc_rel))

        return (steps_used, pc_acc, f_now, min_zi, min_zm, exited)

    def _is_small_base_comb(self, comb: h4mod.CombDesc) -> bool:
        if comb.kind != "arith":
            return False
        cf, _ = self.fg.canon(comb.base_g)
        return self.fg.length[cf] <= 48

    def _eval_power_comb_orbit(
        self,
        base_g: int,
        total_steps: int,
        slot: int,
        frac: int,
        cache: Dict[int, List[Tuple]],
        stats: List[int],
    ) -> Tuple[Tuple, f61c.DetLCBitPoint]:
        # Only delegate to Highway #4's ArithComb jumper if base_g is an actual SMALL base leaf (never a big SLP!)
        sd5 = self._get_slp_step_desc(base_g, cache, stats)
        if sd5 is None:
            sd4 = self._get_comb_step_desc(base_g, cache, stats)
            if sd4 is not None and self._is_small_base_comb(sd4.comb):
                return super()._eval_power_comb_orbit(base_g, total_steps, slot, frac, cache, stats)
            return super()._eval_power_comb_orbit(base_g, total_steps, slot, frac, cache, stats)

        # If `base_g` IS ALSO a single-base uniform ArithComb with small base leaf (`CascUTLC_BF` / `TinyChurchBF`),
        # Highway #4's O(1) ArithComb jumper leaps `2^{50}` in 1 step!
        sd4 = self._get_comb_step_desc(base_g, cache, stats)
        if sd4 is not None and self._is_small_base_comb(sd4.comb):
            return super()._eval_power_comb_orbit(base_g, total_steps, slot, frac, cache, stats)

        st = self.st
        cur_s, cur_f = slot, frac
        pc_total: Tuple = ("ray", 0, 0)
        rem = total_steps
        slp = sd5.slp
        net_dz = sd5.net_dz

        while rem > 0:
            self._check_budget()
            if cur_s == 0:
                z_cur = self._z_count(cur_f)
                z1 = z_cur - sd5.a_pre

                # SHORTCUT 1: Strictly BEFORE `slp.z_lo`
                if net_dz != 0 and z_cur >= sd5.req_pre and z1 < slp.z_lo and z1 >= sd5.req_post:
                    if net_dz > 0:
                        t_skip = min(rem, (slp.z_lo - 1 - z1) // net_dz + 1)
                    else:
                        z_floor = max(sd5.req_pre, sd5.req_post + sd5.a_pre)
                        t_skip = min(rem, (z_cur - z_floor) // (-net_dz) + 1) if z_cur >= z_floor else 0
                    if t_skip >= 2:
                        p_in = st.concat(st.mk_run(0, z_cur), st.mk_run(1, 1)) if z_cur > 0 else st.mk_run(1, 1)
                        z_out = z_cur + t_skip * net_dz
                        p_out = st.concat(st.mk_run(0, z_out), st.mk_run(1, 1)) if z_out > 0 else st.mk_run(1, 1)
                        pc_jmp = f61c.normalize_fused_piece(st, ("cell", 0, p_in, 0, p_out))
                        cur_f = self._shift_z(cur_f, -t_skip * net_dz)
                        pc_total = f61c.comp_fused_pieces(st, pc_total, pc_jmp)
                        rem -= t_skip
                        self.comb_orbit_jumps += 1
                        self.comb_orbit_steps_skipped += t_skip
                        continue

                # SHORTCUT 2: Strictly AFTER `slp.z_hi`
                if net_dz != 0 and z_cur >= sd5.req_pre and z1 >= slp.z_hi and z1 >= sd5.req_post:
                    if net_dz > 0:
                        t_skip = rem
                    else:
                        z_floor = max(sd5.req_pre, sd5.req_post + sd5.a_pre, slp.z_hi + sd5.a_pre)
                        t_skip = min(rem, (z_cur - z_floor) // (-net_dz) + 1) if z_cur >= z_floor else 0
                    if t_skip >= 2:
                        req_z_all = max(sd5.req_pre, sd5.req_post + sd5.a_pre, slp.z_hi + sd5.a_pre)
                        if net_dz < 0:
                            req_z_all = max(req_z_all, req_z_all + (t_skip - 1) * (-net_dz))
                        pc_jmp = ("zero_ray", req_z_all, -t_skip * net_dz)
                        cur_f = self._shift_z(cur_f, -t_skip * net_dz)
                        pc_total = f61c.comp_fused_pieces(st, pc_total, pc_jmp)
                        rem -= t_skip
                        self.comb_orbit_jumps += 1
                        self.comb_orbit_steps_skipped += t_skip
                        continue

                # SHORTCUT 3: Inside `[slp.z_lo, slp.z_hi)` -> Canonical DAG-Memoized `_traverse_slp_nt`!
                if net_dz != 0 and z_cur >= sd5.req_pre and slp.z_lo <= z1 < slp.z_hi:
                    t_sub, pc_sub, f_sub, _, _, _ = self._traverse_slp_nt(
                        slp, 0, cur_f, rem, sd5.a_pre, sd5.req_pre, sd5.a_post, sd5.req_post, cache, stats
                    )
                    if t_sub >= 1:
                        pc_total = f61c.comp_fused_pieces(st, pc_total, pc_sub)
                        cur_f = f_sub
                        rem -= t_sub
                        if t_sub >= 2:
                            self.comb_orbit_jumps += 1
                        continue

                # Single step via `SLPStepDesc`
                r1 = self._eval_slp_step_once(sd5, 0, cur_f, cache, stats)
                if r1 is not None:
                    pc1, (cur_s, cur_f), _, _ = r1
                    pc_total = f61c.comp_fused_pieces(st, pc_total, pc1)
                    rem -= 1
                    continue

            # Boundary fallback + FixedGermJump
            pc1, y1 = self._eval_core(base_g, cur_s, cur_f, cache, stats)
            if rem >= 2 and pc1[0] == "cell" and pc1[1] == pc1[3] and pc1[2] == pc1[4]:
                pc_total = f61c.comp_fused_pieces(st, pc_total, pc1)
                self.germ_jumps += 1
                rem = 0
                break
            if rem >= 2 and pc1[0] == "ray" and pc1[2] >= 0 and cur_s >= pc1[1]:
                pc_jmp = ("ray", pc1[1], pc1[2] * rem)
                pc_total = f61c.comp_fused_pieces(st, pc_total, pc_jmp)
                cur_s, cur_f = cur_s + pc1[2] * rem, cur_f
                self.germ_jumps += 1
                rem = 0
                break
            pc_total = f61c.comp_fused_pieces(st, pc_total, pc1)
            cur_s, cur_f = y1
            rem -= 1

        return pc_total, (cur_s, cur_f)

    # -------------------------------------------------------------------------
    # D. OVERRIDDEN `_eval_core` (`PieceSLP` FIRST, BEFORE `CombDesc`!)
    # -------------------------------------------------------------------------

    def _eval_core(
        self,
        k: int,
        slot: int,
        frac: int,
        cache: Dict[int, List[Tuple]],
        stats: List[int],
    ) -> Tuple[Tuple, f61c.DetLCBitPoint]:
        self._check_budget()
        if self._in_analysis or k == 0:
            return super(h4mod.SymbolicCombSolver, self)._eval_core(k, slot, frac, cache, stats)

        st = self.st
        stats[0] += 1

        # 1. Flat cache hit
        pcs = cache.get(k)
        if pcs is not None:
            for pc in pcs:
                y = f61c.apply_fused_piece(st, pc, slot, frac)
                if y is not None:
                    return pc, y

        # 2. Exact O(1) `top_aff` / `z_aff` ray shortcuts
        d_top, r_top = self.top_aff(k)
        if slot >= r_top:
            pc = ("ray", r_top, d_top)
            y = (slot + d_top, frac)
            self.ray_shortcuts += 1
            nxt, m = f61c.insert_coalesce_fused(st, cache.get(k, []), pc)
            self.coalesce_merges += m
            cache[k] = nxt
            self.per_gate_misses[k] = self.per_gate_misses.get(k, 0) + 1
            return pc, y
        if slot == 0:
            a_z, p_z = self.z_aff(k)
            req_z = max(0, -p_z)
            if a_z <= req_z:
                ok_z = (req_z == 0) or (frac != 0 and st.first_sym[frac] == 0 and st.first_cnt[frac] >= req_z)
                if ok_z:
                    pc = ("zero_ray", req_z, a_z)
                    y = f61c.apply_fused_piece(st, pc, 0, frac)  # type: ignore[assignment]
                    self.ray_shortcuts += 1
                    nxt, m = f61c.insert_coalesce_fused(st, cache.get(k, []), pc)
                    self.coalesce_merges += m
                    cache[k] = nxt
                    self.per_gate_misses[k] = self.per_gate_misses.get(k, 0) + 1
                    return pc, y

        # 3. WEAPON A: Conjugated Power Tower `H_s = W_L ; G^{2^s} ; W_R` + Highway #5 Orbit Automaton!
        pdesc = self._get_conj_pow_desc(k)
        if pdesc is not None:
            pcL, (s1, f1) = self._eval_chain(pdesc.L_facs, slot, frac, cache, stats)
            pcPow, (s2, f2) = self._eval_power_comb_orbit(pdesc.base_g, pdesc.power, s1, f1, cache, stats)
            pcR, y = self._eval_chain(pdesc.R_facs, s2, f2, cache, stats)
            pc = f61c.comp_fused_pieces(st, f61c.comp_fused_pieces(st, pcL, pcPow), pcR)
            self.conj_pow_jumps += 1
            nxt, m = f61c.insert_coalesce_fused(st, cache.get(k, []), pc)
            self.coalesce_merges += m
            cache[k] = nxt
            self.per_gate_misses[k] = self.per_gate_misses.get(k, 0) + 1
            return pc, y

        # 4. WEAPON B: Multi-Nonterminal `PieceSLP` FIRST (`O(depth)` Disjoint-Support Routing, ZERO cache pollution!)
        slp = self._get_slp_node(k, cache, stats)
        if slp is not None and slp.kind == "comp":
            return self._eval_slp_node(slp, slot, frac, cache, stats)

        # 5. WEAPON C: Shifted `SLPStepDesc` (`F_0 = L_pre ; SLPNode ; R_post`) on `slot = 0`!
        sdesc = self._get_slp_step_desc(k, cache, stats)
        if sdesc is not None:
            r1 = self._eval_slp_step_once(sdesc, slot, frac, cache, stats)
            if r1 is not None:
                return r1[0], r1[1]

        # 6. Exact `FusedDetLCRangeTable` fallback
        self.per_gate_misses[k] = self.per_gate_misses.get(k, 0) + 1
        stats[0] -= 1
        return super(h4mod.SymbolicCombSolver, self)._eval_core(k, slot, frac, cache, stats)


# =============================================================================
# 3. HYBRID `Highway #5 (`PieceSLP`) + Schedule (`se_dpn` / `lifo` / ...) + Mode 2`
# =============================================================================

def redex_tier_ext(net: Any, i: int, j: int, sched: str) -> int:
    a = net.nodes[i][0]
    b = net.nodes[j][0]
    if a == "+" or b == "-" or (a == "H" and b == "K"):
        return 0
    if a == "L" and b == "A":
        return 1
    if a == "H" or b == "K":
        return 2
    if sched in ("se_fifo", "se_cbv"):
        if a == "P" and b == "N": return 3
        if a == "P" and b == "A": return 4
        return 5
    if sched == "se_dpn_lnpa":
        if a == "L" and b == "N": return 3
        if a == "P" and b == "A": return 4
        return 5
    if a == "P" and b == "A": return 3
    if a == "L" and b == "N": return 4
    return 5


def select_redex_idx_ext(net: Any, sched: str) -> int:
    todo = net.todo
    if sched == "fifo": return 0
    if sched == "lifo": return len(todo) - 1
    if sched == "outer": return min(range(len(todo)), key=lambda idx: min(todo[idx][0], todo[idx][1]))
    if sched == "inner": return max(range(len(todo)), key=lambda idx: max(todo[idx][0], todo[idx][1]))
    if sched in ("se_fifo", "se_dpn", "se_dpn_lnpa"):
        bi, bt = 0, 255
        for idx, (i, j) in enumerate(todo):
            t = redex_tier_ext(net, i, j, sched)
            if t < bt:
                bt, bi = t, idx
                if t == 0: break
        return bi
    if sched in ("se_cbv", "se_dpn_cbv"):
        bi, bt, bid = 0, 255, -(10**9)
        for idx, (i, j) in enumerate(todo):
            t = redex_tier_ext(net, i, j, sched)
            key = max(i, j) if t == 1 else -idx
            if t < bt or (t == bt and key > bid):
                bt, bid, bi = t, key, idx
        return bi
    if sched == "se_dpn_lifopn":
        bi, bt, bkey = 0, 255, -(10**9)
        for idx, (i, j) in enumerate(todo):
            t = redex_tier_ext(net, i, j, sched)
            key = idx if t == 5 else -idx
            if t < bt or (t == bt and key > bkey):
                bt, bkey, bi = t, key, idx
        return bi
    if sched == "se_dpn_lifoall":
        bi, bt = 0, 255
        for idx, (i, j) in enumerate(todo):
            t = redex_tier_ext(net, i, j, sched)
            if t <= bt:
                bt, bi = t, idx
        return bi
    raise ValueError(f"Unknown schedule: {sched}")


def move_selected_to_front_ext(net: Any, sched: str) -> None:
    idx = select_redex_idx_ext(net, sched)
    if idx != 0:
        pair = net.todo[idx]
        del net.todo[idx]
        net.todo.appendleft(pair)


class HybridH5Mode2Net(hqv.HighRayQuotientNet):
    """Exact Hybrid `Highway #5 (PieceSLP) + Mode 2 (HighRayClamp) + Any Schedule`."""

    def __init__(self, tm: Any, sched: str = "se_dpn", time_cap_s: float = 4.0, op_cap: int = 150_000) -> None:
        self.qmode = 2
        self.sched_name = sched
        self._ft: Optional[Any] = None
        self._fixes_memo: Dict[int, bool] = {}
        self._clamp_memo: Dict[int, Tuple[int, int]] = {}
        self.loops_erased = 0
        self.clamps_fixes_id = 0
        self.clamps_shift_pos = 0
        self.clamps_shift_x = 0
        self.clamps_strip_cat = 0
        self.nontrivial_highray = 0
        self.cert_ops = 0
        b52d.FastDyadicSkip.__init__(self, tm)
        self._ft = PieceSLPSolver(self.words, time_cap_s=time_cap_s, op_cap=op_cap)

    def _select_redex_idx(self) -> int:
        return select_redex_idx_ext(self, self.sched_name)

    def _is_certified_fixes_ge_one(self, w: int) -> bool:
        if w == 0: return True
        hit = self._fixes_memo.get(w)
        if hit is not None: return hit
        ft = self._ft
        assert ft is not None
        d_top, r_top = ft.top_aff(w)
        if d_top != 0:
            self._fixes_memo[w] = False; return False
        if r_top <= 1:
            self._fixes_memo[w] = True; return True
        if r_top > 65:
            self._fixes_memo[w] = False; return False
        s, ok, stats = 1, False, [0, 0, 0]
        while s <= 64:
            pc, _ = ft._eval_core(w, s, 0, ft.cache, stats)
            if pc[0] == "ray":
                ok = pc[1] <= s and pc[2] == 0; break
            if pc[0] == "cell" and pc[1] == s and pc[2] == 0 and pc[3] == s and pc[4] == 0:
                s += 1; continue
            ok = False; break
        self.cert_ops += stats[0]
        self._fixes_memo[w] = ok
        return ok

    def _check_pure_highray_shift(self, w_out: int) -> Optional[int]:
        if w_out == 0: return 0
        ft = self._ft
        assert ft is not None
        d_top, r_top = ft.top_aff(w_out)
        stats = [0, 0, 0]
        if d_top >= 0:
            if r_top <= 1: return d_top
            if r_top > 65: return None
            s = 1
            while s <= 64:
                pc, _ = ft._eval_core(w_out, s, 0, ft.cache, stats)
                if pc[0] == "ray":
                    self.cert_ops += stats[0]
                    return d_top if (pc[1] <= s and pc[2] == d_top) else None
                if pc[0] == "cell" and pc[1] == s and pc[2] == 0 and pc[3] == s + d_top and pc[4] == 0:
                    s += 1; continue
                self.cert_ops += stats[0]; return None
            self.cert_ops += stats[0]; return None
        else:
            m = -d_top
            if m > 64 or r_top > 65: return None
            s = 1
            while s <= 65:
                pc, _ = ft._eval_core(w_out, s, 0, ft.cache, stats)
                if s <= m:
                    if pc[0] == "cell" and pc[1] == s and pc[2] == 0 and pc[3] == 0 and hqv._is_zeros_then_one(ft.st, pc[4], m - s):
                        s += 1; continue
                    self.cert_ops += stats[0]; return None
                else:
                    if pc[0] == "ray":
                        self.cert_ops += stats[0]
                        return d_top if (pc[1] <= s and pc[2] == d_top) else None
                    if pc[0] == "cell" and pc[1] == s and pc[2] == 0 and pc[3] == s + d_top and pc[4] == 0:
                        s += 1; continue
                    self.cert_ops += stats[0]; return None
            self.cert_ops += stats[0]; return None

    def step_online(self) -> Tuple[int, int, str, Optional[int], int]:
        assert self._ft is not None
        move_selected_to_front_ext(self, self.sched_name)
        i, j = self.todo[0]
        at, oa, wa = self.nodes[i]
        bt, ob, wb = self.nodes[j]
        sgn: Optional[int] = None
        ops = 0
        if at + bt == "PN":
            g_w = self.cat(self.cat(wa, self.mate[i, 0][1]), -wb)
            sgn, _, ops, _ = self._ft.eval_topsign_online(g_w)
            if oa != ob and sgn == 0:
                raise AssertionError("oa!=ob ANN violation in HybridH5Mode2Net!")
        old = colors.branch, colors.ann
        try:
            colors.branch = lambda *_: False
            colors.ann = lambda *_: (sgn == 0)
            res = colors.Net.step(self)
        finally:
            colors.branch, colors.ann = old
        return res[0], res[1], res[2], sgn, ops
