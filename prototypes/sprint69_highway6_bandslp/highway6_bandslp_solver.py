#!/usr/bin/env python3
r"""Sprint 69 — Track 69B6: HIGHWAY #6 (`BandSLP` Multi-Band Lift-Grammar & Open-Residual Solver)
Zero-randomness, zero-hashing exact Thompson-`F` solver extending Highway #5 (`PieceSLP`) to:
  1. Exact associative `top_aff` (`top_node`) & nested primitive-op `cost_node` monoids on `ExactFGBandStore`,
     giving O(1) free-group identity elimination (`fg_canon == 0`), exponentially tighter `z_aff`/`top_aff`,
     and exact `O(eval_cost)` direct free-group rope evaluation (`_eval_fg_rope`) with deep-lift delegation!
  2. Multi-band `R`-supported nonterminals (`BandNode`: `BandSupported R 0`, `s_lo >= 0, R >= 1`,
     exact `lift^s(sub)` shift towers acting identically on `(0, s_lo]` and `[R, ∞)`, deterministic
     structural interning `nid` with ZERO hashing!).
  3. Exact Open-Residual `BandForm` Algebra (`G = R_L ; C ; R_R` identically on all of `(0, ∞)`):
     - Exact `O(1)` inversion & exact `lift(R_L ; C ; R_R) = lift(R_L) ; lift(C) ; lift(R_R)`,
     - Exact `z_lo`-tight zero-band shift conjugation (`C.z_lo + p_inv >= 0` / `C.z_lo + p_fwd >= 0`),
     - Exact high-band `lift^d` slot-shift conjugation (`r_inv <= C.s_lo` / `r_fwd <= C.s_lo`),
     - Exact free-group boundary splits (cancelling arbitrary open `lift`-towers across intermediate `R > 1` gates!),
     - Single-shift leaf-routed `O(depth)` evaluation + canonical DAG-memoized `_traverse_band_nt` orbit jumping!
  4. Seamless `HybridH6Mode2Net` (`Highway #6 + Mode 2 + Any Schedule`) integration!

Strict isolation: lives ONLY inside
  `sprint_69/08_highway6_bandslp_and_openbox_lift_tower_resolution/`.
"""
from __future__ import annotations

from pathlib import Path
import sys
import time
from typing import Any, Dict, List, Optional, Tuple

sys.setrecursionlimit(250_000)

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]

for _p in (
    ROOT / "sprint_69" / "04_se_dpn_and_pieceslp_highway5_boss1_siege",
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
import highway5_pieceslp_solver as h5mod  # noqa: E402
import non_uf_highray_complexity_audit as b52d  # noqa: E402


class H6BudgetExceeded(h5mod.H5BudgetExceeded):
    pass


# =============================================================================
# 1. EXACT ASSOCIATIVE `top_aff` MONOID & `ExactFGBandStore`
# =============================================================================

def top_comp(t1: Tuple[int, int], t2: Tuple[int, int]) -> Tuple[int, int]:
    """Exact associative monoid composition for infinity germs `(d, r0)`:
    `∀ slot >= r0, w(slot, frac) = (slot + d, frac)`."""
    d1, r1 = t1
    d2, r2 = t2
    return (d1 + d2, max(r1, r2 - d1))


def top_pow(t: Tuple[int, int], n: int) -> Tuple[int, int]:
    """Exact `O(1)` monoid power of `(d, r0)` for `n >= 0`."""
    if n <= 0:
        return (0, 0)
    d, r = t
    if n == 1:
        return (d, r)
    if d >= 0:
        return (n * d, r)
    return (n * d, r - (n - 1) * d)


class ExactFGBandStore(h4mod.ExactFGCanonStore):
    """Zero-randomness `DetLC` free-group canonicalizer over `{±X, ±lift(u)}` augmented with:
      - `top_node[u] = (d, r0)`: exact `O(1)` associative infinity-germ monoid summary,
      - `cost_node[u]`: exact `O(1)` nested primitive evaluation cost (`X^m`/`x_0^m` runs cost `1`),
      - `sym_to_lift_inv[s]` & `sym_to_lift_wid[s]`: exact inverse & original-DAG delegation handles."""

    def __init__(self, words: List[Tuple], bits: int = 64) -> None:
        self.sym_top: Dict[int, Tuple[int, int]] = {1: (-1, 2), -1: (1, 1)}
        self.top_node: List[Tuple[int, int]] = [(0, 0)]
        self.sym_cost: Dict[int, int] = {1: 1, -1: 1}
        self.cost_node: List[int] = [0]
        self.sym_to_lift_inv: Dict[int, int] = {}
        self.sym_to_lift_wid: Dict[int, int] = {}
        super().__init__(words, bits=bits)

    def _mk_sym(self, sym: int) -> int:
        prev_n = len(self.kind)
        nid = super()._mk_sym(sym)
        if len(self.kind) > prev_n:
            self.top_node.append(self.sym_top[sym])
            self.cost_node.append(self.sym_cost[sym])
        return nid

    def _mk_run_lvl(self, lvl: int, child: int, cnt: int) -> int:
        prev_n = len(self.kind)
        nid = super()._mk_run_lvl(lvl, child, cnt)
        if len(self.kind) > prev_n:
            self.top_node.append(top_pow(self.top_node[child], cnt))
            if self.kind[child] == 0 and abs(self.a[child]) == 1:
                self.cost_node.append(1)
            else:
                self.cost_node.append(min(1000, self.cost_node[child] * cnt))
        return nid

    def _mk_blk_lvl(self, lvl: int, children: Tuple[int, ...]) -> int:
        prev_n = len(self.kind)
        nid = super()._mk_blk_lvl(lvl, children)
        if len(self.kind) > prev_n:
            acc = (0, 0)
            cc = 0
            for c in children:
                acc = top_comp(acc, self.top_node[c])
                cc += self.cost_node[c]
            self.top_node.append(acc)
            self.cost_node.append(min(1000, cc))
        return nid

    def _lift_sym_pair(self, inner: Tuple[int, int], inner_wid: int = 0) -> int:
        inner_fwd, inner_inv = inner
        s = self.lift_atoms.get(inner_fwd)
        if s is None:
            s = self.next_sym
            self.next_sym += 1
            self.lift_atoms[inner_fwd] = s
            self.sym_to_lift[s] = inner_fwd
            self.sym_to_lift_inv[s] = inner_inv
            if inner_wid != 0:
                self.sym_to_lift_wid[s] = inner_wid
            self.sym_z[s] = (0, 0)
            self.sym_z[-s] = (0, 0)
            du, ru = self.top_node[inner_fwd]
            self.sym_top[s] = (du, ru + 1)
            self.sym_top[-s] = (-du, max(1, ru + 1 + du))
            ic = min(1000, 1 + self.cost_node[inner_fwd])
            self.sym_cost[s] = ic
            self.sym_cost[-s] = ic
        elif inner_wid != 0 and s not in self.sym_to_lift_wid:
            self.sym_to_lift_wid[s] = inner_wid
        return s

    def fg_lift(self, inner: Tuple[int, int], inner_wid: int = 0) -> Tuple[int, int]:
        if inner[0] == 0:
            return (0, 0)
        s = self._lift_sym_pair(inner, inner_wid=inner_wid)
        return (self.mk_run(s, 1), self.mk_run(-s, 1))

    def canon(self, wid: int) -> Tuple[int, int]:
        hit = self.memo.get(wid)
        if hit is not None:
            return hit
        if wid < 0:
            r = self.fg_inv(self.canon(-wid))
            self.memo[wid] = r
            return r
        e = self.words[wid]
        t = e[0]
        if t == "lift":
            cu = self.canon(e[1])
            r = self.fg_lift(cu, inner_wid=e[1])
            self.memo[wid] = r
            return r
        if t == "bridge":
            cu = self.canon(e[1])
            b = e[2]
            x_tok = (self.mk_run(1, 1), self.mk_run(-1, 1))
            if b:
                r = self.fg_concat(x_tok, cu)
            else:
                lu = self.fg_lift(cu, inner_wid=e[1])
                r = self.fg_concat(lu, x_tok)
            self.memo[wid] = r
            return r
        return super().canon(wid)


# =============================================================================
# 2. MULTI-BAND `BandNode` (`BandSupported R 0`) & OPEN-RESIDUAL `BandForm`
# =============================================================================

class BandNode:
    """100% sound descriptor of a multi-band `R`-supported Thompson-`F` element `C`:
      - `∀ slot < s_lo, C(slot, frac) = (slot, frac)` (identity on `(0, s_lo]`),
      - `∀ slot >= R, C(slot, frac) = (slot, frac)` (`BandSupported R 0`, identity on `(R, ∞)`),
      - When `s_lo == 0 and R == 1` (unit band): `C(0, f) = (0, f)` for `z < z_lo` and `z >= z_hi`.
    Carries deterministic structural interned ID `nid` (ZERO hashing, ZERO randomness)."""
    __slots__ = ("kind", "nid", "gate", "s_lo", "R", "z_lo", "z_hi", "lift_s", "sub", "children", "depth")

    def __init__(
        self,
        kind: str,
        nid: int,
        gate: int,
        s_lo: int,
        R: int,
        z_lo: int = 0,
        z_hi: int = 0,
        lift_s: int = 0,
        sub: Optional["BandNode"] = None,
        children: Optional[List[Tuple[int, "BandNode"]]] = None,
        depth: int = 0,
    ) -> None:
        self.kind = kind
        self.nid = nid
        self.gate = gate
        self.s_lo = s_lo
        self.R = R
        self.z_lo = z_lo
        self.z_hi = z_hi
        self.lift_s = lift_s
        self.sub = sub
        self.children = children if children is not None else []
        self.depth = depth

    @property
    def is_unit(self) -> bool:
        return self.s_lo == 0 and self.R == 1


class BandForm:
    """Exact open-residual normal form `G = R_L ; C ; R_R` identically on all of `(0, ∞)`."""
    __slots__ = ("R_L", "C", "R_R")

    def __init__(self, R_L: Tuple[int, int], C: Optional[BandNode], R_R: Tuple[int, int]) -> None:
        self.R_L = R_L
        self.C = C
        self.R_R = R_R


# =============================================================================
# 3. HIGHWAY #6: `BandSLPSolver`
# =============================================================================

class BandSLPSolver(h5mod.PieceSLPSolver):
    """**HIGHWAY #6: Multi-Band `BandSLP` Lift-Grammar & Open-Residual Solver**."""

    def __init__(
        self,
        words: List[Tuple],
        store: Optional[f61c.DetLCBitStore] = None,
        time_cap_s: float = 4.5,
        op_cap: int = 200_000,
    ) -> None:
        super().__init__(words, store=store, time_cap_s=time_cap_s, op_cap=op_cap)
        self.fg = ExactFGBandStore(words, bits=64)
        self._band_intern: Dict[Tuple, int] = {}
        self._band_next_id: int = 1
        self._band_inv_memo: Dict[int, BandNode] = {}
        self._bf_memo: Dict[int, Optional[BandForm]] = {}
        self._bf_analyzing: set[int] = set()
        self._fg_cache: Dict[int, List[Tuple]] = {}
        self._band_trav_cache: Dict[Tuple[int, int, int, int], List[Tuple[int, int, int, Tuple]]] = {}

        # Highway #6 telemetry
        self.h6_fg_id_hits: int = 0
        self.h6_fg_eval_hits: int = 0
        self.h6_band_forms: int = 0
        self.h6_band_lift_nodes: int = 0
        self.h6_band_route_hits: int = 0
        self.h6_band_bypass_hits: int = 0
        self.h6_band_trav_hits: int = 0
        self.h6_band_steps_skipped: int = 0

    def max_fg_width(self) -> int:
        return max((len(v) for v in self._fg_cache.values()), default=0)

    def _intern_band(self, key: Tuple) -> int:
        nid = self._band_intern.get(key)
        if nid is None:
            nid = self._band_next_id
            self._band_next_id += 1
            self._band_intern[key] = nid
        return nid

    def _mk_base_band(self, gate: int, s_lo: int, R: int, z_lo: int, z_hi: int) -> BandNode:
        cf = self.fg.canon(gate)[0]
        nid = self._intern_band(("base", cf))
        return BandNode("base", nid, gate, s_lo, R, z_lo=z_lo, z_hi=z_hi, depth=0)

    def _mk_lift_band(self, s: int, node: BandNode) -> BandNode:
        if s == 0:
            return node
        if node.kind == "lift":
            assert node.sub is not None
            s_tot = s + node.lift_s
            assert s_tot >= 0
            if s_tot == 0:
                return node.sub
            nid = self._intern_band(("lift", s_tot, node.sub.nid))
            self.h6_band_lift_nodes += 1
            return BandNode(
                "lift", nid, 0, node.sub.s_lo + s_tot, node.sub.R + s_tot,
                lift_s=s_tot, sub=node.sub, depth=node.sub.depth + 1,
            )
        assert s > 0
        nid = self._intern_band(("lift", s, node.nid))
        self.h6_band_lift_nodes += 1
        return BandNode(
            "lift", nid, 0, node.s_lo + s, node.R + s,
            lift_s=s, sub=node, depth=node.depth + 1,
        )

    def _shift_slot_band(self, d: int, node: BandNode) -> BandNode:
        if d == 0:
            return node
        if node.kind == "lift":
            assert node.sub is not None
            s_new = node.lift_s + d
            assert s_new >= 0
            return self._mk_lift_band(s_new, node.sub)
        if d > 0:
            return self._mk_lift_band(d, node)
        raise AssertionError(f"Negative slot shift on non-lift BandNode {node.kind}: d={d}")

    def _mk_comp_band(self, raw_children: List[Tuple[int, BandNode]]) -> BandNode:
        flat: List[Tuple[int, BandNode]] = []
        for c, ch in raw_children:
            if ch.kind == "comp" and len(ch.children) == 1:
                c2, sub = ch.children[0]
                flat.append((c + c2, sub))
            else:
                flat.append((c, ch))
        if len(flat) == 1 and flat[0][0] == 0:
            return flat[0][1]
        s_lo = min(ch.s_lo for _, ch in flat)
        R = max(ch.R for _, ch in flat)
        if s_lo == 0 and R == 1:
            z_lo = min(c + ch.z_lo for c, ch in flat)
            z_hi = max(c + ch.z_hi for c, ch in flat)
        else:
            z_lo, z_hi = 0, 0
        dep = 1 + max(ch.depth for _, ch in flat)
        key = ("comp", tuple((c, ch.nid) for c, ch in flat))
        nid = self._intern_band(key)
        return BandNode("comp", nid, 0, s_lo, R, z_lo=z_lo, z_hi=z_hi, children=flat, depth=dep)

    def _invert_band_node(self, node: BandNode) -> BandNode:
        hit = self._band_inv_memo.get(node.nid)
        if hit is not None:
            return hit
        if node.kind == "base":
            inv = self._mk_base_band(-node.gate, node.s_lo, node.R, node.z_lo, node.z_hi)
        elif node.kind == "lift":
            assert node.sub is not None
            inv = self._mk_lift_band(node.lift_s, self._invert_band_node(node.sub))
        else:
            inv_ch = [(c, self._invert_band_node(ch)) for c, ch in reversed(node.children)]
            inv = self._mk_comp_band(inv_ch)
        self._band_inv_memo[node.nid] = inv
        self._band_inv_memo[inv.nid] = node
        return inv

    def _invert_band_form(self, bf: BandForm) -> BandForm:
        fg = self.fg
        return BandForm(
            fg.fg_inv(bf.R_R),
            None if bf.C is None else self._invert_band_node(bf.C),
            fg.fg_inv(bf.R_L),
        )

    # --- Exact Generalized `z_lo`-Tight & High-Band `lift^d` Commutation Laws ---

    def _can_push_right(self, M: Tuple[int, int], C: BandNode) -> Optional[BandNode]:
        """Exact conjugation `M ; C = C' ; M` identically on ALL of `(0, ∞)`:
          - Unit band (`s_lo = 0, R = 1`): `z_aff(M^{-1}) = (-c, p_inv)` with `c >= 0` & `C.z_lo + p_inv >= 0` => `σ_c(C)`.
          - High band (`s_lo >= 1`): `top_aff(M^{-1}) = (d, r_inv)` with `r_inv <= C.s_lo` & `C.s_lo + d >= 1` => `lift^d(C)`."""
        fg = self.fg
        if M[0] == 0:
            return C
        if C.is_unit:
            a_inv, p_inv = fg.z_node[M[1]]
            if a_inv <= 0 and C.z_lo + p_inv >= 0:
                c = -a_inv
                return C if c == 0 else self._mk_comp_band([(c, C)])
        elif C.s_lo >= 1:
            d_inv, r_inv = fg.top_node[M[1]]
            if r_inv <= C.s_lo and C.s_lo + d_inv >= 1 and (d_inv >= 0 or (C.kind == "lift" and C.lift_s + d_inv >= 0)):
                return self._shift_slot_band(d_inv, C)
        return None

    def _can_push_left(self, C: BandNode, M: Tuple[int, int]) -> Optional[BandNode]:
        """Exact conjugation `C ; M = M ; C'` identically on ALL of `(0, ∞)`:
          - Unit band (`s_lo = 0, R = 1`): `z_aff(M) = (-c, p_fwd)` with `c >= 0` & `C.z_lo + p_fwd >= 0` => `σ_c(C)`.
          - High band (`s_lo >= 1`): `top_aff(M) = (d, r_fwd)` with `r_fwd <= C.s_lo` & `C.s_lo + d >= 1` => `lift^d(C)`."""
        fg = self.fg
        if M[0] == 0:
            return C
        if C.is_unit:
            a_fwd, p_fwd = fg.z_node[M[0]]
            if a_fwd <= 0 and C.z_lo + p_fwd >= 0:
                c = -a_fwd
                return C if c == 0 else self._mk_comp_band([(c, C)])
        elif C.s_lo >= 1:
            d_fwd, r_fwd = fg.top_node[M[0]]
            if r_fwd <= C.s_lo and C.s_lo + d_fwd >= 1 and (d_fwd >= 0 or (C.kind == "lift" and C.lift_s + d_fwd >= 0)):
                return self._shift_slot_band(d_fwd, C)
        return None

    def _normalize_band_form(self, bf: BandForm) -> BandForm:
        if bf.C is None:
            if bf.R_R[0] == 0:
                return bf
            return BandForm(self.fg.fg_concat(bf.R_L, bf.R_R), None, (0, 0))
        if bf.R_L[0] != 0:
            c2 = self._can_push_right(bf.R_L, bf.C)
            if c2 is not None:
                return BandForm((0, 0), c2, self.fg.fg_concat(bf.R_L, bf.R_R))
        if bf.R_R[0] != 0:
            c1 = self._can_push_left(bf.C, bf.R_R)
            if c1 is not None:
                return BandForm(self.fg.fg_concat(bf.R_L, bf.R_R), c1, (0, 0))
        return bf

    def _compose_band_forms(self, b1: BandForm, b2: BandForm) -> Optional[BandForm]:
        fg = self.fg
        if b1.C is None:
            rl = fg.fg_concat(fg.fg_concat(b1.R_L, b1.R_R), b2.R_L)
            return self._normalize_band_form(BandForm(rl, b2.C, b2.R_R))
        if b2.C is None:
            rr = fg.fg_concat(b1.R_R, fg.fg_concat(b2.R_L, b2.R_R))
            return self._normalize_band_form(BandForm(b1.R_L, b1.C, rr))

        M = fg.fg_concat(b1.R_R, b2.R_L)
        if M[0] == 0:
            return self._normalize_band_form(BandForm(b1.R_L, self._mk_comp_band([(0, b1.C), (0, b2.C)]), b2.R_R))

        # Rule 2: Push M right past b2.C
        c2p = self._can_push_right(M, b2.C)
        if c2p is not None:
            return self._normalize_band_form(BandForm(b1.R_L, self._mk_comp_band([(0, b1.C), (0, c2p)]), fg.fg_concat(M, b2.R_R)))

        # Rule 3: Push M left past b1.C
        c1p = self._can_push_left(b1.C, M)
        if c1p is not None:
            return self._normalize_band_form(BandForm(fg.fg_concat(b1.R_L, M), self._mk_comp_band([(0, c1p), (0, b2.C)]), b2.R_R))

        # Rule 4: Free-group cancellation split at original (b1.R_R, b2.R_L) boundary
        c_lcp, _ = fg.lcp_topdown(b1.R_R[1], b2.R_L[0])
        la = fg.length[b1.R_R[0]]
        lb = fg.length[b2.R_L[0]]
        m1_fwd = fg.prefix(b1.R_R[0], la - c_lcp) if c_lcp < la else 0
        m1_inv = fg.suffix(b1.R_R[1], c_lcp) if c_lcp < la else 0
        m2_fwd = fg.suffix(b2.R_L[0], c_lcp) if c_lcp < lb else 0
        m2_inv = fg.prefix(b2.R_L[1], lb - c_lcp) if c_lcp < lb else 0
        M1 = (m1_fwd, m1_inv)
        M2 = (m2_fwd, m2_inv)
        c1s = self._can_push_left(b1.C, M1)
        c2s = self._can_push_right(M2, b2.C)
        if c1s is not None and c2s is not None:
            return self._normalize_band_form(BandForm(fg.fg_concat(b1.R_L, M1), self._mk_comp_band([(0, c1s), (0, c2s)]), fg.fg_concat(M2, b2.R_R)))

        # Rule 5: Outer-conjugate boundary split against R_L1 and R_R2
        lenM = fg.length[M[0]]
        c1, _ = fg.lcp_topdown(b1.R_L[1], M[0])
        c2, _ = fg.lcp_topdown(M[1], b2.R_R[0])
        if c1 > 0 and c2 > 0 and c1 + c2 == lenM:
            p1_f = fg.prefix(M[0], c1)
            p1_i = fg.suffix(M[1], lenM - c1)
            p2_f = fg.suffix(M[0], c1)
            p2_i = fg.prefix(M[1], c2)
            c1b = self._can_push_left(b1.C, (p1_f, p1_i))
            c2b = self._can_push_right((p2_f, p2_i), b2.C)
            if c1b is not None and c2b is not None:
                return self._normalize_band_form(BandForm(fg.fg_concat(b1.R_L, (p1_f, p1_i)), self._mk_comp_band([(0, c1b), (0, c2b)]), fg.fg_concat((p2_f, p2_i), b2.R_R)))

        return None

    def _get_band_form(self, g: int, cache: Dict[int, List[Tuple]], stats: List[int]) -> Optional[BandForm]:
        if g in self._bf_memo:
            return self._bf_memo[g]
        if -g in self._bf_memo:
            neg = self._bf_memo[-g]
            res = None if neg is None else self._invert_band_form(neg)
            self._bf_memo[g] = res
            return res
        if g == 0 or abs(g) in self._bf_analyzing:
            return None

        self._bf_analyzing.add(abs(g))
        try:
            cf = self.fg.canon(g)
            if cf[0] == 0:
                bf = BandForm((0, 0), None, (0, 0))
                self._bf_memo[g] = bf
                return bf

            e = self.words[abs(g)]
            t = e[0]
            if t in ("id", "X", "raise0"):
                bf = BandForm(cf, None, (0, 0))
                self._bf_memo[g] = bf
                return bf

            fgl = self.fg.length[cf[0]]
            ag, pg = self.fg.z_node[cf[0]]
            dt, rt = self.fg.top_node[cf[0]]
            if ag == 0 and pg < 0 and dt == 0 and fgl <= 36 and (-pg) <= 10 and rt <= 24:
                supp = self._verify_base_unit_support(g, cache, stats)
                if supp is not None:
                    bn = self._mk_base_band(g, 0, 1, supp[0], supp[1])
                    bf = BandForm((0, 0), bn, (0, 0))
                    self._bf_memo[g] = bf
                    self.h6_band_forms += 1
                    return bf

            if t == "lift":
                u = -e[1] if g < 0 else e[1]
                bu = self._get_band_form(u, cache, stats)
                if bu is not None:
                    if bu.C is None:
                        bf = BandForm(cf, None, (0, 0))
                    else:
                        bf = self._normalize_band_form(
                            BandForm(self.fg.fg_lift(bu.R_L), self._mk_lift_band(1, bu.C), self.fg.fg_lift(bu.R_R))
                        )
                    self._bf_memo[g] = bf
                    return bf
                bf = BandForm(cf, None, (0, 0))
                self._bf_memo[g] = bf
                return bf

            if t == "bridge":
                u, b = e[1], e[2]
                bu = self._get_band_form(u, cache, stats)
                x_tok = (self.fg.mk_run(1, 1), self.fg.mk_run(-1, 1))
                x_bf = BandForm(x_tok, None, (0, 0))
                if bu is not None:
                    if b:
                        res = self._compose_band_forms(x_bf, bu)
                    else:
                        lbu = BandForm(
                            self.fg.fg_lift(bu.R_L),
                            None if bu.C is None else self._mk_lift_band(1, bu.C),
                            self.fg.fg_lift(bu.R_R),
                        )
                        res = self._compose_band_forms(lbu, x_bf)
                    if res is not None:
                        if g < 0:
                            res = self._invert_band_form(res)
                        self._bf_memo[g] = res
                        return res
                bf = BandForm(cf, None, (0, 0))
                self._bf_memo[g] = bf
                return bf

            if t == "cat":
                u, v = (-e[2], -e[1]) if g < 0 else (e[1], e[2])
                bu = self._get_band_form(u, cache, stats)
                bv = self._get_band_form(v, cache, stats)
                if bu is not None and bv is not None:
                    res = self._compose_band_forms(bu, bv)
                    if res is not None:
                        self._bf_memo[g] = res
                        if res.C is not None:
                            self.h6_band_forms += 1
                        return res
                bf = BandForm(cf, None, (0, 0))
                self._bf_memo[g] = bf
                return bf
        finally:
            self._bf_analyzing.discard(abs(g))

        self._bf_memo[g] = None
        return None

    # --- Direct Exact `DetLC` Free-Group Rope Evaluation (with Deep-Lift Delegation!) ---

    def _lift_piece(self, pu: Tuple, s: int) -> Tuple:
        if s == 0:
            return pu
        if pu[0] == "ray":
            return ("ray", pu[1] + s, pu[2])
        if pu[0] == "zero_ray":
            c_pu = f61c._zero_ray_to_cell(self.st, pu[1], pu[2])
            return ("cell", c_pu[1] + s, c_pu[2], c_pu[3] + s, c_pu[4])
        return ("cell", pu[1] + s, pu[2], pu[3] + s, pu[4])

    def _eval_fg_rope(self, u: int, slot: int, frac: int, stats: List[int]) -> Tuple[Tuple, f61c.DetLCBitPoint]:
        self._check_budget()
        if u == 0:
            return ("ray", 0, 0), (slot, frac)
        st = self.st
        fg = self.fg
        stats[0] += 1

        pcs = self._fg_cache.get(u)
        if pcs is not None:
            for pc in pcs:
                y = f61c.apply_fused_piece(st, pc, slot, frac)
                if y is not None:
                    return pc, y

        dt, rt = fg.top_node[u]
        if slot >= rt:
            pc = ("ray", rt, dt)
            y = (slot + dt, frac)
            nxt, m = f61c.insert_coalesce_fused(st, self._fg_cache.get(u, []), pc)
            self.coalesce_merges += m
            self._fg_cache[u] = nxt
            return pc, y
        if slot == 0:
            az, pz = fg.z_node[u]
            req_z = max(0, -pz)
            if az <= req_z:
                ok_z = (req_z == 0) or (frac != 0 and st.first_sym[frac] == 0 and st.first_cnt[frac] >= req_z)
                if ok_z:
                    pc = ("zero_ray", req_z, az)
                    y = f61c.apply_fused_piece(st, pc, 0, frac)  # type: ignore[assignment]
                    nxt, m = f61c.insert_coalesce_fused(st, self._fg_cache.get(u, []), pc)
                    self.coalesce_merges += m
                    self._fg_cache[u] = nxt
                    return pc, y

        knd = fg.kind[u]
        if knd == 0:
            sym = fg.a[u]
            if sym == 1:
                pc = f61c.piece_fused_X0_pow(st, slot, frac, 1)
                y = f61c.apply_fused_piece(st, pc, slot, frac)  # type: ignore[assignment]
            elif sym == -1:
                pc = f61c.piece_fused_x0_pow(st, slot, frac, 1)
                y = f61c.apply_fused_piece(st, pc, slot, frac)  # type: ignore[assignment]
            elif sym >= 2:
                if slot == 0:
                    pc, y = ("zero_ray", 0, 0), (0, frac)
                else:
                    in_f = fg.sym_to_lift[sym]
                    wid = fg.sym_to_lift_wid.get(sym, 0)
                    if wid != 0 and fg.cost_node[in_f] > 24:
                        pu, yu = self._eval_core(wid, slot - 1, frac, self.cache, stats)
                    else:
                        pu, yu = self._eval_fg_rope(in_f, slot - 1, frac, stats)
                    pc = self._lift_piece(pu, 1)
                    y = (yu[0] + 1, yu[1])
            else:
                if slot == 0:
                    pc, y = ("zero_ray", 0, 0), (0, frac)
                else:
                    in_i = fg.sym_to_lift_inv[-sym]
                    wid = fg.sym_to_lift_wid.get(-sym, 0)
                    if wid != 0 and fg.cost_node[in_i] > 24:
                        pu, yu = self._eval_core(-wid, slot - 1, frac, self.cache, stats)
                    else:
                        pu, yu = self._eval_fg_rope(in_i, slot - 1, frac, stats)
                    pc = self._lift_piece(pu, 1)
                    y = (yu[0] + 1, yu[1])
        elif knd == 1:
            child = fg.a[u]
            cnt = fg.b[u]
            if fg.kind[child] == 0:
                sym = fg.a[child]
                if sym == 1:
                    pc = f61c.piece_fused_X0_pow(st, slot, frac, cnt)
                    y = f61c.apply_fused_piece(st, pc, slot, frac)  # type: ignore[assignment]
                elif sym == -1:
                    pc = f61c.piece_fused_x0_pow(st, slot, frac, cnt)
                    y = f61c.apply_fused_piece(st, pc, slot, frac)  # type: ignore[assignment]
                elif slot == 0:
                    pc, y = ("zero_ray", 0, 0), (0, frac)
                else:
                    cur_s, cur_f = slot, frac
                    pc_acc: Tuple = ("ray", 0, 0)
                    for _ in range(cnt):
                        p1, (cur_s, cur_f) = self._eval_fg_rope(child, cur_s, cur_f, stats)
                        pc_acc = f61c.comp_fused_pieces(st, pc_acc, p1)
                    pc, y = pc_acc, (cur_s, cur_f)
            else:
                cur_s, cur_f = slot, frac
                pc_acc = ("ray", 0, 0)
                for _ in range(cnt):
                    p1, (cur_s, cur_f) = self._eval_fg_rope(child, cur_s, cur_f, stats)
                    pc_acc = f61c.comp_fused_pieces(st, pc_acc, p1)
                pc, y = pc_acc, (cur_s, cur_f)
        else:
            cur_s, cur_f = slot, frac
            pc_acc = ("ray", 0, 0)
            for c in fg.ch[u]:
                p1, (cur_s, cur_f) = self._eval_fg_rope(c, cur_s, cur_f, stats)
                pc_acc = f61c.comp_fused_pieces(st, pc_acc, p1)
            pc, y = pc_acc, (cur_s, cur_f)

        nxt, m = f61c.insert_coalesce_fused(st, self._fg_cache.get(u, []), pc)
        self.coalesce_merges += m
        self._fg_cache[u] = nxt
        return pc, y

    # --- Exact `O(depth)` Multi-Band Evaluation of `BandNode` ---

    def _eval_band_unit_shifted(
        self,
        node: BandNode,
        acc_c: int,
        cur_f: int,
        cache: Dict[int, List[Tuple]],
        stats: List[int],
    ) -> Tuple[Tuple, int]:
        self._check_budget()
        st = self.st
        z = self._z_count(cur_f)
        lo = acc_c + node.z_lo
        hi = acc_c + node.z_hi
        if z < lo:
            self.h6_band_bypass_hits += 1
            p_id = st.concat(st.mk_run(0, z), st.mk_run(1, 1)) if z > 0 else st.mk_run(1, 1)
            return ("cell", 0, p_id, 0, p_id), cur_f
        if z >= hi:
            self.h6_band_bypass_hits += 1
            return ("zero_ray", hi, 0), cur_f

        if node.kind == "base":
            self.h6_band_route_hits += 1
            loc_f = self._shift_z(cur_f, acc_c) if acc_c > 0 else cur_f
            pc_loc, y_loc = super(h4mod.SymbolicCombSolver, self)._eval_core(node.gate, 0, loc_f, cache, stats)
            out_f = self._prepend_zeros_rope(y_loc[1], acc_c) if acc_c > 0 else y_loc[1]
            pc_out = self._shift_piece_pos_fast(pc_loc, acc_c) if acc_c > 0 else pc_loc
            return pc_out, out_f

        f_now = cur_f
        pc_acc: Optional[Tuple] = None
        for c, ch in node.children:
            zc = self._z_count(f_now)
            c_tot = acc_c + c
            if zc < c_tot + ch.z_lo:
                self.h6_band_bypass_hits += 1
                p_id = st.concat(st.mk_run(0, zc), st.mk_run(1, 1)) if zc > 0 else st.mk_run(1, 1)
                pc_step: Tuple = ("cell", 0, p_id, 0, p_id)
            elif zc >= c_tot + ch.z_hi:
                self.h6_band_bypass_hits += 1
                pc_step = ("zero_ray", c_tot + ch.z_hi, 0)
            else:
                pc_step, f_now = self._eval_band_unit_shifted(ch, c_tot, f_now, cache, stats)
            pc_acc = pc_step if pc_acc is None else f61c.comp_fused_pieces(st, pc_acc, pc_step)
        assert pc_acc is not None
        return pc_acc, f_now

    def _eval_band_node(
        self,
        node: BandNode,
        slot: int,
        frac: int,
        cache: Dict[int, List[Tuple]],
        stats: List[int],
    ) -> Tuple[Tuple, f61c.DetLCBitPoint]:
        self._check_budget()
        if slot >= node.R:
            self.h6_band_bypass_hits += 1
            return ("ray", node.R, 0), (slot, frac)
        if slot < node.s_lo:
            self.h6_band_bypass_hits += 1
            return (("zero_ray", 0, 0) if slot == 0 else ("cell", slot, 0, slot, 0)), (slot, frac)
        if node.is_unit:
            pc, out_f = self._eval_band_unit_shifted(node, 0, frac, cache, stats)
            return pc, (0, out_f)
        if node.kind == "lift":
            assert node.sub is not None
            pu, yu = self._eval_band_node(node.sub, slot - node.lift_s, frac, cache, stats)
            return self._lift_piece(pu, node.lift_s), (yu[0] + node.lift_s, yu[1])
        if node.kind == "base":
            self.h6_band_route_hits += 1
            return super(h4mod.SymbolicCombSolver, self)._eval_core(node.gate, slot, frac, cache, stats)
        cur_s, cur_f = slot, frac
        pc_acc: Tuple = ("ray", 0, 0)
        for z_sh, ch in node.children:
            if cur_s >= ch.R:
                self.h6_band_bypass_hits += 1
                pc_step: Tuple = ("ray", ch.R, 0)
            elif cur_s < ch.s_lo:
                self.h6_band_bypass_hits += 1
                pc_step = ("zero_ray", 0, 0) if cur_s == 0 else ("cell", cur_s, 0, cur_s, 0)
            elif ch.is_unit:
                pc_step, cur_f = self._eval_band_unit_shifted(ch, z_sh, cur_f, cache, stats)
            else:
                pc_step, (cur_s, cur_f) = self._eval_band_node(ch, cur_s, cur_f, cache, stats)
            pc_acc = f61c.comp_fused_pieces(self.st, pc_acc, pc_step)
        return pc_acc, (cur_s, cur_f)

    # --- Canonical DAG-Memoized Hierarchical Block-Transfer Orbit Automaton (`_traverse_band_nt`) ---

    def _traverse_band_nt(
        self,
        node: BandNode,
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

        tkey = (node.nid, rel_z_in, a_pre, a_post)
        if rel_z_in >= 0 and tkey in self._band_trav_cache:
            loc_f = self._shift_z(cur_f, base_shift) if base_shift > 0 else cur_f
            for t_c, min_zi_rel, min_zm_rel, pc_rel in self._band_trav_cache[tkey]:
                if t_c <= rem and (min_zi_rel + base_shift) >= req_pre and (min_zm_rel + base_shift) >= req_post:
                    y_rel = f61c.apply_fused_piece(st, pc_rel, 0, loc_f)
                    if y_rel is not None and y_rel[0] == 0:
                        new_f = self._prepend_zeros_rope(y_rel[1], base_shift) if base_shift > 0 else y_rel[1]
                        pc_glob = self._shift_piece_pos_fast(pc_rel, base_shift) if base_shift > 0 else pc_rel
                        self.h6_band_trav_hits += 1
                        self.h6_band_steps_skipped += t_c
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
                pc_c, f_mid = self._eval_band_unit_shifted(node, base_shift, f1, cache, stats)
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
                        self.h6_band_steps_skipped += (t_gap - 1)
                    continue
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
                    t_sub, pc_sub, f_sub, mzi_s, mzm_s, _ = self._traverse_band_nt(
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
            f1 = self._shift_z(f_now, a_pre)
            pc_c, f_mid = self._eval_band_unit_shifted(node, base_shift, f1, cache, stats)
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
                p1_rel = (st.suffix(pc_acc[2], base_shift) if base_shift < st.length[pc_acc[2]] else 0) if base_shift > 0 else pc_acc[2]
                p2_rel = (st.suffix(pc_acc[4], base_shift) if base_shift < st.length[pc_acc[4]] else 0) if base_shift > 0 else pc_acc[4]
                pc_rel = f61c.normalize_fused_piece(st, ("cell", 0, p1_rel, 0, p2_rel))
                lst = self._band_trav_cache.setdefault(tkey, [])
                if len(lst) < 24:
                    lst.append((steps_used, min_zi - base_shift, min_zm - base_shift, pc_rel))
        return (steps_used, pc_acc, f_now, min_zi, min_zm, exited)

    def _eval_power_comb_orbit(
        self,
        base_g: int,
        total_steps: int,
        slot: int,
        frac: int,
        cache: Dict[int, List[Tuple]],
        stats: List[int],
    ) -> Tuple[Tuple, f61c.DetLCBitPoint]:
        bf = self._get_band_form(base_g, cache, stats)
        if bf is not None and bf.C is not None and bf.C.is_unit:
            zL = self.fg.z_node[bf.R_L[0]]
            zR = self.fg.z_node[bf.R_R[0]]
            if self._is_usable_zray_val(zL) and self._is_usable_zray_val(zR):
                a_pre, req_pre = zL[0], self._req_z_stay_unit(zL)
                a_post, req_post = zR[0], self._req_z_stay_unit(zR)
                net_dz = -(a_pre + a_post)
                st = self.st
                cur_s, cur_f = slot, frac
                pc_total: Tuple = ("ray", 0, 0)
                rem = total_steps
                bn = bf.C
                while rem > 0:
                    self._check_budget()
                    if cur_s == 0:
                        z_cur = self._z_count(cur_f)
                        z1 = z_cur - a_pre
                        if net_dz != 0 and z_cur >= req_pre and z1 < bn.z_lo and z1 >= req_post:
                            if net_dz > 0:
                                t_skip = min(rem, (bn.z_lo - 1 - z1) // net_dz + 1)
                            else:
                                z_floor = max(req_pre, req_post + a_pre)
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
                                self.h6_band_steps_skipped += t_skip
                                continue
                        if net_dz != 0 and z_cur >= req_pre and z1 >= bn.z_hi and z1 >= req_post:
                            if net_dz > 0:
                                t_skip = rem
                            else:
                                z_floor = max(req_pre, req_post + a_pre, bn.z_hi + a_pre)
                                t_skip = min(rem, (z_cur - z_floor) // (-net_dz) + 1) if z_cur >= z_floor else 0
                            if t_skip >= 2:
                                req_z_all = max(req_pre, req_post + a_pre, bn.z_hi + a_pre)
                                if net_dz < 0:
                                    req_z_all = max(req_z_all, req_z_all + (t_skip - 1) * (-net_dz))
                                pc_jmp = ("zero_ray", req_z_all, -t_skip * net_dz)
                                cur_f = self._shift_z(cur_f, -t_skip * net_dz)
                                pc_total = f61c.comp_fused_pieces(st, pc_total, pc_jmp)
                                rem -= t_skip
                                self.comb_orbit_jumps += 1
                                self.h6_band_steps_skipped += t_skip
                                continue
                        if net_dz != 0 and z_cur >= req_pre and bn.z_lo <= z1 < bn.z_hi:
                            t_sub, pc_sub, f_sub, _, _, _ = self._traverse_band_nt(
                                bn, 0, cur_f, rem, a_pre, req_pre, a_post, req_post, cache, stats
                            )
                            if t_sub >= 1:
                                pc_total = f61c.comp_fused_pieces(st, pc_total, pc_sub)
                                cur_f = f_sub
                                rem -= t_sub
                                if t_sub >= 2:
                                    self.comb_orbit_jumps += 1
                                continue
                    pc1, y1 = self._eval_core(base_g, cur_s, cur_f, cache, stats)
                    if rem >= 2 and pc1[0] == "zero_ray" and cur_s == 0:
                        min_z, d_z = pc1[1], pc1[2]
                        if d_z <= 0:
                            pc_jmp = ("zero_ray", min_z, d_z * rem)
                            y_j = f61c.apply_fused_piece(st, pc_jmp, 0, cur_f)
                            if y_j is not None:
                                pc_total = f61c.comp_fused_pieces(st, pc_total, pc_jmp)
                                cur_s, cur_f = y_j
                                self.germ_jumps += 1
                                self.h6_band_steps_skipped += rem
                                rem = 0
                                break
                        else:
                            z_now = self._z_count(cur_f)
                            if z_now >= min_z:
                                t_skip = min(rem, (z_now - min_z) // d_z + 1)
                                if t_skip >= 2:
                                    pc_jmp = ("zero_ray", min_z + (t_skip - 1) * d_z, d_z * t_skip)
                                    y_j = f61c.apply_fused_piece(st, pc_jmp, 0, cur_f)
                                    if y_j is not None:
                                        pc_total = f61c.comp_fused_pieces(st, pc_total, pc_jmp)
                                        cur_s, cur_f = y_j
                                        self.germ_jumps += 1
                                        self.h6_band_steps_skipped += t_skip
                                        rem -= t_skip
                                        continue
                    if rem >= 2 and pc1[0] == "cell" and pc1[1] == pc1[3] and pc1[2] == pc1[4]:
                        pc_total = f61c.comp_fused_pieces(st, pc_total, pc1)
                        self.germ_jumps += 1
                        rem = 0
                        break
                    if rem >= 2 and pc1[0] == "ray" and pc1[2] >= 0 and cur_s >= pc1[1]:
                        pc_jmp = ("ray", pc1[1], pc1[2] * rem)
                        pc_total = f61c.comp_fused_pieces(st, pc_total, pc_jmp)
                        cur_s = cur_s + pc1[2] * rem
                        self.germ_jumps += 1
                        rem = 0
                        break
                    pc_total = f61c.comp_fused_pieces(st, pc_total, pc1)
                    cur_s, cur_f = y1
                    rem -= 1
                return pc_total, (cur_s, cur_f)

        # Pure bump-free short `fg` orbit jumper (crushes `OpenBox2Lam_v3(I)` in O(1)!)
        if bf is not None and bf.C is None:
            st = self.st
            cur_s, cur_f = slot, frac
            pc_total = ("ray", 0, 0)
            rem = total_steps
            while rem > 0:
                self._check_budget()
                pc1, y1 = self._eval_core(base_g, cur_s, cur_f, cache, stats)
                if rem >= 2 and pc1[0] == "zero_ray" and cur_s == 0:
                    min_z, d_z = pc1[1], pc1[2]
                    if d_z <= 0:
                        pc_jmp = ("zero_ray", min_z, d_z * rem)
                        y_j = f61c.apply_fused_piece(st, pc_jmp, 0, cur_f)
                        if y_j is not None:
                            pc_total = f61c.comp_fused_pieces(st, pc_total, pc_jmp)
                            cur_s, cur_f = y_j
                            self.germ_jumps += 1
                            self.h6_band_steps_skipped += rem
                            rem = 0
                            break
                    else:
                        z_now = self._z_count(cur_f)
                        if z_now >= min_z:
                            t_skip = min(rem, (z_now - min_z) // d_z + 1)
                            if t_skip >= 2:
                                pc_jmp = ("zero_ray", min_z + (t_skip - 1) * d_z, d_z * t_skip)
                                y_j = f61c.apply_fused_piece(st, pc_jmp, 0, cur_f)
                                if y_j is not None:
                                    pc_total = f61c.comp_fused_pieces(st, pc_total, pc_jmp)
                                    cur_s, cur_f = y_j
                                    self.germ_jumps += 1
                                    self.h6_band_steps_skipped += t_skip
                                    rem -= t_skip
                                    continue
                if rem >= 2 and pc1[0] == "cell" and pc1[1] == pc1[3] and pc1[2] == pc1[4]:
                    pc_total = f61c.comp_fused_pieces(st, pc_total, pc1)
                    self.germ_jumps += 1
                    rem = 0
                    break
                if rem >= 2 and pc1[0] == "ray" and pc1[2] >= 0 and cur_s >= pc1[1]:
                    pc_jmp = ("ray", pc1[1], pc1[2] * rem)
                    pc_total = f61c.comp_fused_pieces(st, pc_total, pc_jmp)
                    cur_s = cur_s + pc1[2] * rem
                    self.germ_jumps += 1
                    rem = 0
                    break
                pc_total = f61c.comp_fused_pieces(st, pc_total, pc1)
                cur_s, cur_f = y1
                rem -= 1
            return pc_total, (cur_s, cur_f)

        return super()._eval_power_comb_orbit(base_g, total_steps, slot, frac, cache, stats)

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
        fg = self.fg
        stats[0] += 1

        # 0. Exact O(1) free-group identity elimination
        cf = fg.canon(k)[0]
        if cf == 0:
            self.h6_fg_id_hits += 1
            return ("ray", 0, 0), (slot, frac)

        # 1. Flat cache hit
        pcs = cache.get(k)
        if pcs is not None:
            for pc in pcs:
                y = f61c.apply_fused_piece(st, pc, slot, frac)
                if y is not None:
                    return pc, y

        # 2. Exact O(1) free-group reduced `top_node` / `z_node` ray shortcuts!
        d_top, r_top = fg.top_node[cf]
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
            a_z, p_z = fg.z_node[cf]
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

        # 3. WEAPON A: Conjugated Power Tower `H_s = W_L ; G^{2^s} ; W_R` + BandSLP Orbit Automaton!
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

        # 4. WEAPON B (HIGHWAY #6): Short nested-cost free-group canonical word direct eval!
        if fg.cost_node[cf] <= 32 and self.words[abs(k)][0] == "cat":
            self.h6_fg_eval_hits += 1
            return self._eval_fg_rope(cf, slot, frac, stats)

        # 5. WEAPON C (HIGHWAY #6): Open-Residual `BandForm(R_L, C, R_R)` (ZERO cache pollution!)
        bf = self._get_band_form(k, cache, stats)
        if bf is not None and bf.C is not None:
            if fg.cost_node[bf.R_L[0]] <= 48 and fg.cost_node[bf.R_R[0]] <= 48:
                pc1, (s1, f1) = self._eval_fg_rope(bf.R_L[0], slot, frac, stats) if bf.R_L[0] != 0 else (("ray", 0, 0), (slot, frac))
                pc2, (s2, f2) = self._eval_band_node(bf.C, s1, f1, cache, stats)
                pc3, y = self._eval_fg_rope(bf.R_R[0], s2, f2, stats) if bf.R_R[0] != 0 else (("ray", 0, 0), (s2, f2))
                pc = f61c.comp_fused_pieces(st, f61c.comp_fused_pieces(st, pc1, pc2), pc3)
                return pc, y

        # 6. Highway #5 + FusedDetLCRangeTable fallback
        stats[0] -= 1
        return super()._eval_core(k, slot, frac, cache, stats)


# =============================================================================
# 4. HYBRID `Highway #6 (`BandSLP`) + Mode 2 + Any Schedule` (`HybridH6Mode2Net`)
# =============================================================================

class HybridH6Mode2Net(h5mod.HybridH5Mode2Net):
    """Exact Hybrid `Highway #6 (BandSLP) + Mode 2 (HighRayClamp) + Any Schedule`."""

    def __init__(self, tm: Any, sched: str = "se_dpn", time_cap_s: float = 4.5, op_cap: int = 200_000) -> None:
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
        self._ft = BandSLPSolver(self.words, time_cap_s=time_cap_s, op_cap=op_cap)
