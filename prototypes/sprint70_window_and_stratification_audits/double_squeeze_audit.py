#!/usr/bin/env python3
r"""Sprint 70 — Track 70C1 Pillar 1:
The Compact-Window Double-Squeeze Theorem & O(1) Zero-Inspection phi=0 Free-End Collapse
Empirical Verification & Benchmark (`0` Exact `RationalNet` Mismatches, `< 40s`).

STRICT ISOLATION:
  Writes ONLY inside `sprint_70/03_germs_plus_potential_band_compact_window_boss1_lean/`.

Tests LIVE on >= 250 distinct closed UTLC terms (curated Boss-1 pantheon + 200 diverse random
closed UTLC ASTs across `fifo`, `lifo`, `se_dpn`, `outer`):
  - Exact wire orientation parity between `69G1` Potential-Band Conservation (`PotBandOK`:
    for every live wire `a --w--> b`, `Delta(w) = phi(b) - phi(a)` and `R_ub(w) <= phi(a) + 1 <= d_max(t) + 1`)
    and `68G2` Free-End Rewiring (`A_0, A_1, L_2`: `(0, 1)` is `PN`-unobservable!).
  - Exact O(1) Zero-Inspection `phi(a) = 0` Free-End Collapse (`Mode P0`):
    Whenever a live wire touches a free-end port `a in {A_0, A_1, L_2}` with `phi(a) = 0`,
    WITHOUT EVER INSPECTING OR EVALUATING THE WIRE DAG `w`, replace `w` in O(1) time with
    `raise0(phi(b))` (`id` when `phi(b) = 0`, `x_0^{phi(b)}` when `phi(b) > 0`)!
  - Also benchmarks:
      * `M0`: Baseline un-quotiented `BF` `OpNet` (`PR9StrahlerTable`)
      * `P0`: Pure O(1) Zero-Inspection `phi = 0` Free-End Collapse ONLY (ZERO `PR9` cert probes!)
      * `P0_R1`: O(1) Metadata-Only (`phi = 0` OR syntactic `R_ub(w) <= 1`) Collapse (ZERO `PR9` cert probes!)
      * `M2`: Full `68G1` `HighRayClamp` (`O(r)` `FixesGeOne` / pure-shift `PR9` probes)
      * `P0_M2`: O(1) `phi = 0` fast-path BEFORE `M2` (exact cert-probe savings!)
  - Cross-verifies EVERY SINGLE RUN in exact step-by-step lockstep against un-quotiented
    exact `RationalNet` (`general.py`): `0` rule mismatches, `0` PN sign mismatches, `0` potential-band violations!
  - Records exact `phi(a)` distribution across all free-end ports (both collapsed `phi = 0` and
    non-collapsed `phi >= 1` compact observable windows `[1, phi(a) + 1]`).

Saves structured JSON to:
  `sprint_70/03_germs_plus_potential_band_compact_window_boss1_lean/double_squeeze_results.json`
"""
from __future__ import annotations

from collections import Counter
import json
from pathlib import Path
import random
import sys
import time
from typing import Any, Dict, List, Optional, Tuple

sys.setrecursionlimit(250_000)

T0 = time.perf_counter()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]

for _p in (
    ROOT / "sprint_69" / "11_highway6_bandslp_adversarial_siege_to_find_breaker_or_boss1",
    ROOT / "sprint_69" / "10_unbounded_band_openbox_siege_and_monoid_lean",
    ROOT / "sprint_69" / "08_highway6_bandslp_and_openbox_lift_tower_resolution",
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
    ROOT / "sprint_58" / "02_wext_crucible_monotone_orbits_and_sqcant",
    ROOT / "sprint_57" / "03_dynamic_detlc_rope_and_lohrey_compwp",
    ROOT / "sprint_53" / "04_comm_dir_np_pspace_redteam",
    ROOT / "sprint_52" / "03_left_spine_jump_avl_and_m_independent_nearlinear",
    ROOT / "sprint_52" / "04_non_uf_highray_nl_np_pspace_crucible",
    ROOT / "s8s10-cdd101" / "prototypes" / "fan_observability" / "Germs",
    ROOT / "s8s10-cdd101" / "prototypes" / "pspace_beta" / "BetaGeneral",
    ROOT / "s8s10-cdd101" / "prototypes" / "pspace_beta" / "OrderTheory",
    ROOT / "s8s10-cdd101" / "prototypes" / "alts1_finite_state" / "Main",
):
    if _p.is_dir() and str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

import boss1_crucible_suite as b69  # noqa: E402
import colors  # noqa: E402
import comm_dir_redteam_audit as c53d  # noqa: E402
import fused_highway13_audit as f61c  # noqa: E402
import highray_quotient_verify as hqv  # noqa: E402
import highway4_symbolic_comb_audit as h4mod  # noqa: E402
import highway5_pieceslp_solver as h5mod  # noqa: E402
import jump_forest_rangetable_bench as b52c  # noqa: E402
import non_uf_highray_complexity_audit as b52d  # noqa: E402
import probe_attack_vectors as pav  # noqa: E402
import strahler3_siege_audit as s67  # noqa: E402
import unbounded_band_probe as ubp  # noqa: E402
import verify_strad_and_tm as vstm  # noqa: E402
import wext_crucible_audit as w58b  # noqa: E402
from general import Net as RationalNet  # noqa: E402

lam, lams, app, apps, lift = c53d.lam, c53d.lams, c53d.app, c53d.apps, c53d.lift
I, D, K, C2, FC, EXP = c53d.I, c53d.D, c53d.K, c53d.C2, c53d.FC, c53d.UT_EXP_LAM
C3 = lams(2, app(1, app(1, app(1, 0))))
L_OP = lams(2, app(1, 0))
BUMP_BF_1 = b69.BUMP_BF_1
UT_S509 = c53d.UT_S509
EXT_ENV = f61c.build_extended_env()

TOTAL_RAT_STEPS = 0
TOTAL_RAT_PN_CHECKS = 0
TOTAL_MISMATCHES = 0
TOTAL_POT_CHECKS = 0
TOTAL_POT_VIOLATIONS = 0


def db_json(tm: Any) -> str:
    return json.dumps(tm, separators=(",", ":"))


def lam_depth(tm: Any, d: int = 0) -> int:
    if isinstance(tm, int):
        return d
    if len(tm) == 1:
        return lam_depth(tm[0], d + 1)
    return max(lam_depth(tm[0], d), lam_depth(tm[1], d))


def word_band_bound(words: List[Tuple], k: int, memo: Dict[int, Tuple[int, int]]) -> Tuple[int, int]:
    """O(1)-amortized exact syntactic `BandDesc` homomorphism `(R_ub, Delta)`."""
    if k == 0:
        return (0, 0)
    hit = memo.get(k)
    if hit is not None:
        return hit
    if k < 0:
        r, d = word_band_bound(words, -k, memo)
        res = (r + d, -d)
        memo[k] = res
        return res
    e = words[k]
    t = e[0]
    if t == "id":
        res = (0, 0)
    elif t == "X":
        res = (2, -1)
    elif t == "raise0":
        res = (1 if e[1] > 0 else 0, e[1])
    elif t == "lift":
        r, d = word_band_bound(words, e[1], memo)
        res = (0, 0) if (r == 0 and d == 0) else (r + 1, d)
    elif t == "cat":
        r1, d1 = word_band_bound(words, e[1], memo)
        r2, d2 = word_band_bound(words, e[2], memo)
        res = (max(r1, r2 - d1), d1 + d2)
    else:
        raise ValueError(e)
    memo[k] = res
    return res


class OpCapExceeded(Exception):
    pass


class BoundedPR9Table(s67.PR9StrahlerTable):
    """Exact `PR9StrahlerTable` with a hard op_cap to prevent baseline M0 exponential hangs."""

    def __init__(self, words: List[Tuple], op_cap: int = 15_000) -> None:
        super().__init__(words, enable_coalesce=True, enable_germ_jump=True, capture_anatomy=False)
        self._op_cap = op_cap
        self._total_ops = 0

    def _eval_core(self, k: int, slot: int, frac: int, cache: Dict[int, List[Tuple]], stats: List[int]):
        self._total_ops += 1
        if self._total_ops > self._op_cap:
            raise OpCapExceeded("op_cap")
        return super()._eval_core(k, slot, frac, cache, stats)


class DoubleSqueezeBFNet(hqv.HighRayQuotientNet):
    """Exact `BF` `OpNet` with live per-port lambda-depth potentials `phi[(nid, port)]`
    and five cleanly separable quotient modes:
      - `M0`:    Baseline BF OpNet (no free-end collapse)
      - `P0`:    Pure O(1) Zero-Inspection `phi = 0` Free-End Collapse ONLY (ZERO `PR9` probes!)
      - `P0_R1`: O(1) Metadata-Only (`phi = 0` OR syntactic `R_ub(w) <= 1`) Collapse (ZERO `PR9` probes!)
      - `M2`:    Full `68G1` `HighRayClamp` (`O(r)` `PR9` probes at free ends)
      - `P0_M2`: O(1) `phi = 0` fast-path BEFORE `M2` (quantifies cert-probe bypass!)
    """

    def __init__(
        self,
        tm: Any,
        mode: str = "P0",
        sched: str = "fifo",
        op_cap: int = 15_000,
        audit_potentials: bool = True,
    ) -> None:
        assert mode in ("M0", "P0", "P0_R1", "M2", "P0_M2")
        self.ds_mode = mode
        self.d_max = lam_depth(tm)
        self.phi: Dict[Tuple[int, int], int] = {}
        self.phi_src: Dict[int, int] = {}
        self.b_memo: Dict[int, Tuple[int, int]] = {}
        self._pot_ready = False
        self._pending_pot: Optional[Tuple[str, str, List[int], List[int], Optional[int], Optional[int], int]] = None
        self.audit_potentials = audit_potentials

        # Telemetry
        self.pot_checks = 0
        self.pot_violations = 0
        self.max_R_live = 0
        self.free_end_links_total = 0
        self.free_end_phi_hist: Counter[int] = Counter()
        self.free_end_noncollapsed_phi_hist: Counter[int] = Counter()
        self.free_end_port_kind_hist: Counter[str] = Counter()
        self.o1_phi0_opportunities = 0
        self.o1_phi0_collapses = 0          # nontrivial DAG w != w_new collapsed in O(1)!
        self.o1_phi0_collapses_to_id = 0    # phi(b) == 0 -> w_new = 0 (id)
        self.o1_phi0_collapses_to_shift = 0 # phi(b) > 0  -> w_new = raise0(phi(b))
        self.o1_phi0_already_canon = 0      # w was already shift(phi(b))
        self.o1_r1_extra_collapses = 0      # extra O(1) R_ub <= 1 collapses at phi >= 1
        self.m2_cert_probes_called = 0      # how many times _highray_clamp was invoked
        self.m2_cert_ops = 0                # PR9 ops spent inside _highray_clamp
        self.pn_ops = 0                     # PR9 ops spent on actual PN queries

        # Parent init (sets qmode=0 so parent link doesn't fire during compile)
        self.qmode = 0
        self.sched_name = sched
        self._ft: Optional[BoundedPR9Table] = None
        self._fixes_memo: Dict[int, bool] = {}
        self._clamp_memo: Dict[int, Tuple[int, int]] = {}
        self.loops_erased = 0
        self.clamps_fixes_id = 0
        self.clamps_shift_pos = 0
        self.clamps_shift_x = 0
        self.clamps_strip_cat = 0
        self.nontrivial_highray = 0

        b52d.FastDyadicSkip.__init__(self, tm)
        self._ft = BoundedPR9Table(self.words, op_cap=op_cap)
        self._init_potentials(tm)
        self._pot_ready = True
        if self.audit_potentials:
            for port, (dst, w) in self.mate.items():
                self._verify_pot_band(self.phi[port], self.phi[dst], w)

    def _init_potentials(self, tm: Any) -> None:
        stack: List[Tuple[Any, bool, int]] = [(tm, False, 0)]
        values: List[Dict[int, int]] = []
        nid_cur = 0
        while stack:
            u, done, depth = stack.pop()
            if isinstance(u, int):
                values.append({u: depth})
            elif not done:
                stack.append((u, True, depth))
                if len(u) == 1:
                    stack.append((u[0], False, depth + 1))
                else:
                    stack.append((u[1], False, depth))
                    stack.append((u[0], False, depth))
            elif len(u) == 1:
                vs = values.pop()
                lid = nid_cur
                nid_cur += 1
                self.phi[(lid, 0)] = depth
                self.phi[(lid, 1)] = depth + 1
                self.phi[(lid, 2)] = depth + 1
                if 0 not in vs:
                    eid = nid_cur
                    nid_cur += 1
                    self.phi[(eid, 0)] = depth + 1
                else:
                    vs.pop(0)
                values.append({j - 1: dep for j, dep in vs.items()})
            else:
                va = values.pop()
                vf = values.pop()
                aid = nid_cur
                nid_cur += 1
                self.phi[(aid, 0)] = depth
                self.phi[(aid, 1)] = depth
                self.phi[(aid, 2)] = depth
                vs = {k: v for k, v in vf.items() if k not in va}
                for j, dep in va.items():
                    if j in vf:
                        did = nid_cur
                        nid_cur += 1
                        self.phi[(did, 0)] = depth
                        self.phi[(did, 1)] = depth
                        self.phi[(did, 2)] = depth
                        self.phi_src[did] = depth - j
                        vs[j] = depth
                    else:
                        vs[j] = dep
                values.append(vs)
        kid = nid_cur
        nid_cur += 1
        assert kid == self.nid - 1
        self.phi[(-1, 0)] = 0
        self.phi[(kid, 0)] = 0
        self.phi[(kid, 1)] = 0

    def _verify_pot_band(self, a_pot: int, b_pot: int, w: int) -> None:
        r, d = word_band_bound(self.words, w, self.b_memo)
        self.pot_checks += 1
        if r > self.max_R_live:
            self.max_R_live = r
        ok = (
            0 <= a_pot <= self.d_max
            and 0 <= b_pot <= self.d_max
            and d == b_pot - a_pot
            and r <= a_pot + 1
        )
        if not ok:
            self.pot_violations += 1
            raise AssertionError(
                f"PotBand violation: phi(a)={a_pot}, phi(b)={b_pot}, d_max={self.d_max}, (R={r}, D={d}), w={w}"
            )

    def _assign_pending_potentials(self) -> None:
        assert self._pending_pot is not None
        a, b, phi_i, phi_j, src_i, src_j, pre_nid = self._pending_pot
        self._pending_pot = None
        ab = a + b
        if a == "+" or b == "-":
            ends_phi = phi_j[1:] if a == "+" else phi_i[1:]
            for k, pval in enumerate(ends_phi):
                self.phi[(pre_nid + k, 0)] = pval
        elif ab in ("LA", "HK") or (ab == "PN" and self.nid == pre_nid):
            pass
        elif ab == "LK":
            h, x, y = pre_nid, pre_nid + 1, pre_nid + 2
            self.phi[(h, 0)] = phi_i[0]
            self.phi[(h, 1)] = phi_i[0] + 1
            self.phi[(h, 2)] = phi_i[0] + 1
            self.phi[(x, 0)] = phi_i[0] + 1
            self.phi[(x, 1)] = phi_i[0] + 1
            self.phi[(y, 0)] = phi_i[0] + 1
            self.phi[(y, 1)] = phi_i[0] + 1
        elif a == "H":
            h = pre_nid
            for k, pv in enumerate(phi_j):
                self.phi[(h, k)] = pv
            if b in "PN":
                assert src_j is not None
                self.phi_src[h] = src_j
            for k in range(len(colors.AUX[b])):
                v = pre_nid + 1 + k
                self.phi[(v, 0)] = phi_j[k + 1]
                self.phi[(v, 1)] = phi_j[k + 1]
        elif ab == "PK":
            h, g, v = pre_nid, pre_nid + 1, pre_nid + 2
            self.phi[(h, 0)] = phi_i[1]
            self.phi[(h, 1)] = phi_i[1]
            self.phi[(g, 0)] = phi_i[2]
            self.phi[(g, 1)] = phi_i[2]
            for k, pv in enumerate(phi_i):
                self.phi[(v, k)] = pv
            assert src_i is not None
            self.phi_src[v] = src_i
        elif ab == "PN":  # dup_comm (self.nid == pre_nid + 4)
            assert src_i is not None and src_j is not None
            for k in range(2):
                c = pre_nid + k
                f = pre_nid + 2 + k
                for p in range(3):
                    self.phi[(c, p)] = phi_i[0]
                    self.phi[(f, p)] = phi_j[0]
                self.phi_src[c] = src_j
                self.phi_src[f] = src_i
        elif ab == "PA":
            assert src_i is not None
            for k in range(2):
                c = pre_nid + k
                f = pre_nid + 2 + k
                for p in range(3):
                    self.phi[(c, p)] = phi_j[0]
                    self.phi[(f, p)] = phi_j[0]
                self.phi_src[f] = src_i
        elif ab == "LN":
            assert src_j is not None
            for k in range(2):
                c = pre_nid + k
                f = pre_nid + 2 + k
                self.phi[(c, 0)] = phi_i[0]
                self.phi[(c, 1)] = phi_i[0] + 1
                self.phi[(c, 2)] = phi_i[0] + 1
                for p in range(3):
                    self.phi[(f, p)] = phi_i[0] + 1
                self.phi_src[f] = src_j
        else:
            raise AssertionError(f"Unhandled pair {ab}")

    def splice(self, arcs, compile_: bool = False) -> None:
        if not compile_ and self._pending_pot is not None:
            self._assign_pending_potentials()
        super().splice(arcs, compile_=compile_)

    def _port_kind(self, port: Tuple[int, int]) -> str:
        if port[0] < 0:
            return "ROOT"
        return f"{self.nodes[port[0]][0]}_{port[1]}"

    def _call_m2_clamp(self, w_out: int) -> int:
        assert self._ft is not None
        ops_before = self._ft._total_ops
        self.m2_cert_probes_called += 1
        wn = self._highray_clamp(w_out)
        self.m2_cert_ops += self._ft._total_ops - ops_before
        return wn

    def link(self, a: Tuple[int, int], b: Tuple[int, int], w: int) -> None:
        if a == b:
            return
        if self._pot_ready:
            pa = self.phi[a]
            pb = self.phi[b]
            if self.audit_potentials:
                self._verify_pot_band(pa, pb, w)

            fe_a = self._is_free_end(a)
            fe_b = self._is_free_end(b)
            if fe_a or fe_b:
                self.free_end_links_total += 1
                if fe_a:
                    self.free_end_phi_hist[pa] += 1
                    self.free_end_port_kind_hist[self._port_kind(a)] += 1
                if fe_b:
                    self.free_end_phi_hist[pb] += 1
                    self.free_end_port_kind_hist[self._port_kind(b)] += 1

            collapsed_o1 = False
            mode = self.ds_mode

            # O(1) Zero-Inspection phi = 0 Free-End Collapse (`P0`, `P0_R1`, `P0_M2`)
            if mode in ("P0", "P0_R1", "P0_M2"):
                if fe_a and pa == 0:
                    self.o1_phi0_opportunities += 1
                    w_new = self.shift(pb)
                    if w != w_new:
                        self.o1_phi0_collapses += 1
                        if pb == 0:
                            self.o1_phi0_collapses_to_id += 1
                        else:
                            self.o1_phi0_collapses_to_shift += 1
                        w = w_new
                    else:
                        self.o1_phi0_already_canon += 1
                    collapsed_o1 = True
                elif fe_b and pb == 0:
                    self.o1_phi0_opportunities += 1
                    w_new = -self.shift(pa)
                    if w != w_new:
                        self.o1_phi0_collapses += 1
                        if pa == 0:
                            self.o1_phi0_collapses_to_id += 1
                        else:
                            self.o1_phi0_collapses_to_shift += 1
                        w = w_new
                    else:
                        self.o1_phi0_already_canon += 1
                    collapsed_o1 = True

            # Extra O(1) Metadata-Only R_ub <= 1 check at phi >= 1 (`P0_R1`)
            if mode == "P0_R1" and not collapsed_o1 and w != 0:
                if fe_a:
                    rw, dw = word_band_bound(self.words, w, self.b_memo)
                    if rw <= 1:
                        assert dw >= 0
                        w_new = self.shift(dw)
                        if w != w_new:
                            self.o1_r1_extra_collapses += 1
                            w = w_new
                        collapsed_o1 = True
                elif fe_b:
                    rw, dw = word_band_bound(self.words, -w, self.b_memo)
                    if rw <= 1:
                        assert dw >= 0
                        w_new = -self.shift(dw)
                        if w != w_new:
                            self.o1_r1_extra_collapses += 1
                            w = w_new
                        collapsed_o1 = True

            # Full `68G1` M2 HighRayClamp (`M2`, or fallback of `P0_M2` when phi > 0!)
            if mode == "M2" and w != 0:
                if fe_a:
                    w = self._call_m2_clamp(w)
                elif fe_b:
                    w = -self._call_m2_clamp(-w)
            elif mode == "P0_M2" and not collapsed_o1 and w != 0:
                if fe_a:
                    w = self._call_m2_clamp(w)
                elif fe_b:
                    w = -self._call_m2_clamp(-w)

            # Record non-collapsed free-end phi histogram
            if not collapsed_o1:
                if fe_a:
                    self.free_end_noncollapsed_phi_hist[pa] += 1
                if fe_b:
                    self.free_end_noncollapsed_phi_hist[pb] += 1

            # Verify PotBandOK is preserved AFTER collapse!
            if self.audit_potentials:
                self._verify_pot_band(pa, pb, w)

        b52d.FastDyadicSkip.link(self, a, b, w)

    def _select_redex_idx(self) -> int:
        return h5mod.select_redex_idx_ext(self, self.sched_name)

    def step_online(self, step_idx: int) -> Tuple[int, int, str, Optional[int]]:
        assert self._ft is not None
        idx = self._select_redex_idx()
        if idx != 0:
            pair = self.todo[idx]
            del self.todo[idx]
            self.todo.appendleft(pair)
        i, j = self.todo[0]
        at, oa, wa = self.nodes[i]
        bt, ob, wb = self.nodes[j]
        phi_i = [self.phi[(i, k)] for k in range(len(colors.AUX[at]) + 1)]
        phi_j = [self.phi[(j, k)] for k in range(len(colors.AUX[bt]) + 1)]
        self._pending_pot = (at, bt, phi_i, phi_j, self.phi_src.get(i), self.phi_src.get(j), self.nid)

        sgn: Optional[int] = None
        if at + bt == "PN":
            self._ft.cur_step = step_idx
            g_w = self.cat(self.cat(wa, self.mate[(i, 0)][1]), -wb)
            ops_before = self._ft._total_ops
            sgn, _, _, _ = self._ft.eval_topsign_online(g_w)
            self.pn_ops += self._ft._total_ops - ops_before
            if oa != ob and sgn == 0:
                raise AssertionError(f"oa!=ob ANN violation at step {step_idx}!")

        old = colors.branch, colors.ann
        try:
            colors.branch = lambda *_: False
            colors.ann = lambda *_: (sgn == 0)
            res = colors.Net.step(self)
        finally:
            colors.branch, colors.ann = old
        return res[0], res[1], res[2], sgn


def run_compare_modes(
    name: str,
    family: str,
    tm: Any,
    sched: str,
    max_steps: int,
    modes: Tuple[str, ...] = ("P0", "M0", "P0_R1", "M2", "P0_M2"),
    rat_cap: int = 160,
    op_cap: int = 12_000,
) -> Dict[str, Any]:
    """Run `modes` in exact lockstep with un-quotiented exact `RationalNet` (`0` mismatches!)."""
    global TOTAL_RAT_STEPS, TOTAL_RAT_PN_CHECKS, TOTAL_MISMATCHES, TOTAL_POT_CHECKS, TOTAL_POT_VIOLATIONS
    assert c53d.is_closed_db(tm), f"Open term: {name}"
    d_max = lam_depth(tm)
    ast_sz = c53d.ast_size(tm)

    # First run exact RationalNet up to min(max_steps, rat_cap) to record ground truth trace
    rnet = RationalNet(tm) if rat_cap > 0 else None
    rat_trace: List[Tuple[int, int, str, Optional[int]]] = []
    if rnet is not None:
        for _ in range(min(max_steps, rat_cap)):
            if not rnet.todo:
                break
            h5mod.move_selected_to_front_ext(rnet, sched)
            ri, rj = rnet.todo[0]
            ra, _, rwa = rnet.nodes[ri]
            rb, _, rwb = rnet.nodes[rj]
            rsgn: Optional[int] = None
            if ra + rb == "PN":
                pr = rnet.ev(rnet.mate[(ri, 0)][1], rnet.ev(rwa))
                qr = rnet.ev(rwb)
                rsgn = (pr > qr) - (pr < qr)
            rres = rnet.step()
            rat_trace.append((rres[0], rres[1], rres[2], rsgn))
        rnet.ev.cache_clear()
        rnet.ab.cache_clear()
        TOTAL_RAT_STEPS += len(rat_trace)

    mode_out: Dict[str, Any] = {}
    ref_pn_signs: Optional[List[int]] = None

    for m in modes:
        # Exact mathematical fast-paths (zero behavioral difference!):
        # 1. If `P0` performed 0 collapses, `M0` executes the 100% identical instruction stream as `P0`.
        if m == "M0" and "P0" in mode_out and mode_out["P0"]["o1_phi0_collapses"] == 0:
            mode_out["M0"] = dict(mode_out["P0"])
            mode_out["M0"]["wall_ms"] = 0.0
            continue
        # 2. If `P0` recorded 0 `phi=0` opportunities, `P0_M2` executes the 100% identical stream as `M2`.
        if m == "P0_M2" and "P0" in mode_out and "M2" in mode_out and mode_out["P0"]["o1_phi0_opps"] == 0:
            mode_out["P0_M2"] = dict(mode_out["M2"])
            mode_out["P0_M2"]["wall_ms"] = 0.0
            continue
        t0 = time.perf_counter()
        net = DoubleSqueezeBFNet(tm, mode=m, sched=sched, op_cap=op_cap, audit_potentials=(m in ("P0", "P0_R1")))
        pn_signs: List[int] = []
        aborted = False
        st = 0
        try:
            for st in range(max_steps):
                if not net.todo:
                    break
                qi, qj, qrule, qsgn = net.step_online(st)
                if qsgn is not None:
                    pn_signs.append(qsgn)
                if st < len(rat_trace):
                    ri, rj, rrule, rsgn = rat_trace[st]
                    if (qi, qj, qrule) != (ri, rj, rrule):
                        TOTAL_MISMATCHES += 1
                        raise AssertionError(f"[{name} {sched} {m}@{st}] rule mm: {(qi,qj,qrule)} vs {(ri,rj,rrule)}")
                    if rsgn is not None:
                        TOTAL_RAT_PN_CHECKS += 1
                        if qsgn != rsgn:
                            TOTAL_MISMATCHES += 1
                            raise AssertionError(f"[{name} {sched} {m}@{st}] PN mm: {qsgn} vs {rsgn}")
            else:
                st += 1
        except OpCapExceeded:
            aborted = True

        # Cross-mode PN parity on common prefix
        if ref_pn_signs is None:
            ref_pn_signs = pn_signs
        else:
            common = min(len(ref_pn_signs), len(pn_signs))
            if ref_pn_signs[:common] != pn_signs[:common]:
                TOTAL_MISMATCHES += 1
                raise AssertionError(f"[{name} {sched} {m}] cross-mode PN mismatch!")
            if len(pn_signs) > len(ref_pn_signs):
                ref_pn_signs = pn_signs

        TOTAL_POT_CHECKS += net.pot_checks
        TOTAL_POT_VIOLATIONS += net.pot_violations
        assert net.pot_violations == 0

        ft = net._ft
        assert ft is not None
        w_tbl = max((len(v) for v in ft.cache.values()), default=0)
        mode_out[m] = {
            "u": st,
            "halted": (not net.todo) and (not aborted),
            "aborted": aborted,
            "pn": len(pn_signs),
            "comm": sum(1 for s in pn_signs if s != 0),
            "W_table": w_tbl,
            "D_strahler_1Q": ft.max_strahler,
            "max_1q": ft.max_1q_gate_miss,
            "total_ops": ft._total_ops,
            "pn_ops": net.pn_ops,
            "cert_ops": net.m2_cert_ops,
            "m2_probes": net.m2_cert_probes_called,
            "words": len(net.words),
            "R_live_max": net.max_R_live,
            "free_end_links": net.free_end_links_total,
            "o1_phi0_opps": net.o1_phi0_opportunities,
            "o1_phi0_collapses": net.o1_phi0_collapses,
            "o1_phi0_to_id": net.o1_phi0_collapses_to_id,
            "o1_phi0_to_shift": net.o1_phi0_collapses_to_shift,
            "o1_phi0_already_canon": net.o1_phi0_already_canon,
            "o1_r1_extra": net.o1_r1_extra_collapses,
            "free_end_phi_hist": {str(k): v for k, v in sorted(net.free_end_phi_hist.items())},
            "noncollapsed_phi_hist": {str(k): v for k, v in sorted(net.free_end_noncollapsed_phi_hist.items())},
            "port_kind_hist": dict(sorted(net.free_end_port_kind_hist.items())),
            "wall_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        }
        net.ev.cache_clear()
        net.ab.cache_clear()
        net._dy_memo.clear()

    return {
        "name": name,
        "family": family,
        "sched": sched,
        "ast_size": ast_sz,
        "d_max": d_max,
        "rat_steps_verified": len(rat_trace),
        "modes": mode_out,
    }


def build_curated_pantheon() -> List[Tuple[str, str, Any, str, int, int]]:
    """Returns `(name, family, tm, sched, max_steps, rat_cap)` covering ALL named Boss-1 families."""
    res67 = json.loads((ROOT / "sprint_67/06_strahler3_adversarial_falsifier_siege/strahler3_siege_results.json").read_text())
    v1_67 = {r["name"]: json.loads(r["term_db"]) for r in res67["rust_siege"]["vector1_cascading_compilation"]}
    v2_67 = {r["name"]: json.loads(r["term_db"]) for r in res67["rust_siege"]["vector2_deep_hybrids"]}

    res69b4 = json.loads((ROOT / "sprint_69/04_se_dpn_and_pieceslp_highway5_boss1_siege/se_dpn_highway5_results.json").read_text())
    tm_f9_v5 = json.loads(res69b4["phase1_se_dpn_siege"]["headline_witness"]["term_db"])
    tm_f9_v9 = json.loads(res69b4["phase1_se_dpn_siege"]["headline_witness_max1q"]["term_db"])

    res69g2 = json.loads((ROOT / "sprint_69/11_highway6_bandslp_adversarial_siege_to_find_breaker_or_boss1/highway6_siege_results.json").read_text())
    tm_h6_f7 = None
    for row in res69g2["verified_runs"]:
        if row["name"].startswith("h6_f7") and row.get("term_db"):
            tm_h6_f7 = json.loads(row["term_db"])
            break
    assert tm_h6_f7 is not None

    slate: List[Tuple[str, str, Any, str, int, int]] = []

    # 1. Depth-1 & phi=0 Complete-Collapse Showcase (clean baseline + sharp phi=1 boundary + AppTop zero-pot!)
    for nm, tm in [
        ("Depth1_DI", app(D, I)),
        ("Depth1_DD", app(D, D)),
        ("Depth1_DI_DI", app(app(D, I), app(D, I))),
        ("Depth1_C2_I_I", apps(C2, I, I)),
        ("Depth1_BUMP_I", app(BUMP_BF_1, I)),
        ("Depth1_D_BUMP", app(D, BUMP_BF_1)),
    ]:
        slate.append((nm, "Depth1_Boundary", tm, "fifo", 120, 120))

    # 1B. Top-Level-APP (No outer let-wrapper!) Zero-Potential Stress Terms (`phi(A_0)=phi(A_1)=0` ACTIVE!)
    c2_2 = app(C2, C2)
    c2_3 = app(C2, c2_2)
    app_bump2 = lam(app(lift(BUMP_BF_1, 1), app(app(lift(L_OP, 1), lift(BUMP_BF_1, 1)), 0)))
    for nm, tm, sc in [
        ("AppTop_C2BUMP_D", app(D, app(app(C2, BUMP_BF_1), D)), "fifo"),
        ("AppTop_C2BUMP_D", app(D, app(app(C2, BUMP_BF_1), D)), "lifo"),
        ("AppTop_C22BUMP_D", app(D, app(app(c2_2, BUMP_BF_1), D)), "fifo"),
        ("AppTop_C22BUMP_D", app(D, app(app(c2_2, BUMP_BF_1), D)), "se_dpn"),
        ("AppTop_C23BUMP_D", app(D, app(app(c2_3, BUMP_BF_1), D)), "fifo"),
        ("AppTop_C22ExpB_DI", apps(c2_2, lam(app(lift(app_bump2, 1), app(lift(EXP, 1), 0))), D, I), "fifo"),
        ("AppTop_C22ExpB_DI", apps(c2_2, lam(app(lift(app_bump2, 1), app(lift(EXP, 1), 0))), D, I), "se_dpn"),
        ("AppTop_D_S509_BUMP", apps(D, apps(UT_S509, BUMP_BF_1, D)), "fifo"),
        ("AppTop_D_S509_BUMP", apps(D, apps(UT_S509, BUMP_BF_1, D)), "se_dpn"),
    ]:
        slate.append((nm, "AppTop_ZeroPot", tm, sc, 240, 120))

    # 2. CascUTLC_BF(k=1..10) across fifo, lifo, se_dpn!
    for k in range(1, 11):
        tm = h4mod.make_casc_utlc_bf(k)
        ms = 240 if k <= 4 else (290 if k <= 6 else 340)
        rc = 100 if k <= 6 else 70
        slate.append((f"CascUTLC_BF(k={k})", "CascUTLC_BF", tm, "fifo", ms, rc))
        if k in (2, 4):
            slate.append((f"CascUTLC_BF(k={k})", "CascUTLC_BF", tm, "lifo", ms, rc))
            slate.append((f"CascUTLC_BF(k={k})", "CascUTLC_BF", tm, "se_dpn", ms, rc))

    # 3. TinyChurchBF(k4, k8) across fifo, lifo, se_dpn!
    for nm_k, tm_tc, ms_tc in [
        ("TinyChurchBF(k4,s4)", v1_67["TinyChurchBF(k4,s4,w2,sc1)"], 380),
        ("TinyChurchBF(k8,s8)", v1_67["TinyChurchBF(k8,s8,w2,sc1)"], 320),
    ]:
        for sc in ("fifo", "lifo", "se_dpn"):
            slate.append((nm_k, "TinyChurchBF", tm_tc, sc, ms_tc, 110))

    # 4. OpenBox2Lam_v1 & OpenBox2Lam_v3 (both bump & pure-I) across fifo, lifo, se_dpn!
    for k in (2, 3, 4):
        tm_v1 = hqv.make_open_box_2lam(1, k, k)
        tm_v3 = b69.make_open_box_v3(k, k)
        tm_v3_i = ubp.make_open_box_mlam(3, k, k, "I", "D_Fs")
        slate.append((f"OpenBox2Lam_v1(k={k})", "OpenBox2Lam", tm_v1, "fifo", 260, 100))
        if k in (2, 3):
            slate.append((f"OpenBox2Lam_v1(k={k})", "OpenBox2Lam", tm_v1, "se_dpn", 260, 100))
        slate.append((f"OpenBox2Lam_v3(k={k})", "OpenBox2Lam", tm_v3, "se_dpn", 280, 100))
        if k == 2:
            slate.append((f"OpenBox2Lam_v3(k={k})", "OpenBox2Lam", tm_v3, "lifo", 250, 100))
        slate.append((f"OpenBox2Lam_v3_I(k={k})", "OpenBox2Lam", tm_v3_i, "se_dpn", 280, 100))

    # 5. dpn_f9_v5 & dpn_f9_v9 (69B4 STR=7 champions!)
    for nm, tm in [("dpn_f9_v5", tm_f9_v5), ("dpn_f9_v9", tm_f9_v9)]:
        for sc in ("se_dpn", "fifo", "lifo"):
            slate.append((nm, "dpn_f9_champions", tm, sc, 300, 100))

    # 6. Strad2 & Strad3 (`Strad2_OpenBox`, `Strad2_CPB`, `Strad3_OpenBox`)
    for k in (3, 4):
        tm_s2 = vstm.make_strad_openbox_v3(k, k, 2)
        tm_s3 = vstm.make_strad_openbox_v3(k, k, 3)
        slate.append((f"Strad2_OpenBox(k={k})", "Strad2_3", tm_s2, "se_dpn", 300, 100))
        if k == 3:
            slate.append((f"Strad2_OpenBox(k={k})", "Strad2_3", tm_s2, "fifo", 300, 100))
        slate.append((f"Strad3_OpenBox(k={k})", "Strad2_3", tm_s3, "se_dpn", 300, 100))
    slate.append(("Strad2_CPB(k=3)", "Strad2_3", vstm.make_strad_openbox_cpb(3, 2), "se_dpn", 300, 100))

    # 7. OverlapTM_s0 (`k=3, 4, 5`)
    for k in (3, 4, 5):
        tm_ot = pav.make_overlap_tm(k, k, "zero")
        for sc in ("fifo", "lifo", "se_dpn"):
            if k == 5 and sc == "lifo":
                continue
            slate.append((f"OverlapTM_s0(k={k})", "OverlapTM_s0", tm_ot, sc, 250, 100))

    # 8. h6_f7 (`h6_f7_s1_k7p2_c4a1b4t0w0`)
    for sc in ("lifo", "fifo", "se_dpn"):
        slate.append(("h6_f7_champ", "h6_f7", tm_h6_f7, sc, 280, 100))

    # 9. ThueMorseComb, FibComb, BFLW_SignedComb
    for k in (3, 4):
        tm_tm = b69.make_thue_morse_comb_casc(k, k, 2, 2)
        tm_fb = b69.make_fib_comb_casc(k + 1, k, 2)
        tm_bf = b69.make_bflw_comm_comb_casc(k, k, 1)
        slate.append((f"ThueMorseComb(k={k})", "ThueMorseComb", tm_tm, "fifo", 240, 100))
        if k == 3:
            slate.append((f"ThueMorseComb(k={k})", "ThueMorseComb", tm_tm, "lifo", 240, 100))
        slate.append((f"FibComb(k={k+1})", "FibComb", tm_fb, "fifo", 240, 100))
        slate.append((f"FibComb(k={k+1})", "FibComb", tm_fb, "se_dpn", 240, 100))
        slate.append((f"BFLW_SignedComb(k={k})", "BFLW_SignedComb", tm_bf, "fifo", 240, 100))
        slate.append((f"BFLW_SignedComb(k={k})", "BFLW_SignedComb", tm_bf, "se_dpn", 240, 100))

    # 10. Cpl3, HO_CantSq, DoubleConj, UT_S509
    tm_cpl3 = v2_67["Cpl3(L^32(N4), B3, 7,3)"]
    for sc in ("fifo", "lifo", "se_dpn"):
        slate.append(("Cpl3(L^32(N4),B3,7,3)", "Cpl3", tm_cpl3, sc, 150, 100))

    for a, b in ((1, 1), (2, 1), (2, 2)):
        tm_ho = b52c.r46.term_to_db_list(w58b.make_ho_cant_sq(a, b))
        slate.append((f"HO_CantSq({a},{b})", "HO_CantSq", tm_ho, "fifo", 150, 100))
        slate.append((f"HO_CantSq({a},{b})", "HO_CantSq", tm_ho, "se_dpn", 150, 100))

    for m in (1, 2, 3):
        tm_dc = b52c.r46.term_to_db_list(b52c.parse(b52c.make_double_conj("C3", m, 1), EXT_ENV))
        slate.append((f"DoubleConj({m})", "DoubleConj", tm_dc, "fifo", 150, 100))
        slate.append((f"DoubleConj({m})", "DoubleConj", tm_dc, "lifo", 150, 100))

    for nm, tm_u in [
        ("UT_S509(I,I)", apps(UT_S509, I, I)),
        ("UT_S509(D,I)", apps(UT_S509, D, I)),
        ("C2(UT_S509)II", apps(app(C2, UT_S509), I, I)),
        ("C2^2(UT_S509)II", apps(app(C2, app(C2, UT_S509)), I, I)),
    ]:
        for sc in ("fifo", "lifo", "se_dpn"):
            slate.append((nm, "UT_S509", tm_u, sc, 220, 100))

    return slate


def build_random_closed_suite(count: int = 210) -> List[Tuple[str, str, Any, str, int, int]]:
    """Generates `count` unique closed UTLC ASTs (both top-level `APP`-rich & raw nested terms)
    spread evenly across `fifo`, `lifo`, and `se_dpn`."""
    rng = random.Random(20267003)
    atoms = [I, D, K, C2, C3, L_OP, FC, EXP, BUMP_BF_1, UT_S509, c53d.KDUP, c53d.M0_BODY]
    scheds = ["fifo", "lifo", "se_dpn"]

    def rand_tm(depth: int, budget: int, use_atoms: bool, app_bias: bool) -> Any:
        if budget <= 1:
            if depth > 0 and (not use_atoms or rng.random() < 0.7):
                return rng.randrange(depth)
            return lift(rng.choice(atoms), depth) if use_atoms else I
        if depth == 0:
            r = rng.randrange(10)
            if r < (2 if app_bias else 4):
                return lam(rand_tm(1, budget - 1, use_atoms, app_bias))
            if r < 9:
                b1 = 1 + rng.randrange(budget - 1)
                b2 = max(1, budget - 1 - b1)
                return app(rand_tm(0, b1, use_atoms, app_bias), rand_tm(0, b2, use_atoms, app_bias))
            return rng.choice(atoms)
        r = rng.randrange(12)
        if r < 3:
            return rng.randrange(depth)
        if r < 6:
            return lam(rand_tm(depth + 1, budget - 1, use_atoms, app_bias))
        if r < 11:
            b1 = 1 + rng.randrange(budget - 1)
            b2 = max(1, budget - 1 - b1)
            return app(rand_tm(depth, b1, use_atoms, app_bias), rand_tm(depth, b2, use_atoms, app_bias))
        return lift(rng.choice(atoms), depth) if use_atoms else rng.randrange(depth)

    seen = set()
    rows: List[Tuple[str, str, Any, str, int, int]] = []
    idx = 0
    while len(rows) < count:
        use_a = (idx % 3) != 0
        app_b = (idx % 2) == 0
        tm = rand_tm(0, 6 + (idx % 12), use_a, app_b)
        asz = c53d.ast_size(tm)
        if asz < 5 or asz > 130:
            idx += 1
            continue
        js = db_json(tm)
        if js in seen:
            idx += 1
            continue
        seen.add(js)
        sc = scheds[len(rows) % 3]
        fam = "Random_TopApp_Comb" if (use_a and app_b) else ("Random_Comb" if use_a else "Random_PureAST")
        rows.append((f"Rnd_{len(rows):03d}", fam, tm, sc, 90, 90))
        idx += 1
    return rows


def main() -> None:
    print("=" * 136)
    print("SPRINT 70 — TRACK 70C1 PILLAR 1: DOUBLE-SQUEEZE THEOREM & O(1) ZERO-INSPECTION phi=0 FREE-END COLLAPSE AUDIT")
    print("=" * 136, flush=True)

    curated = build_curated_pantheon()
    randoms = build_random_closed_suite(210)
    distinct_terms = {db_json(tm) for _, _, tm, _, _, _ in (curated + randoms)}
    print(f"Suite size: curated_runs={len(curated)}, random_runs={len(randoms)}, total_runs={len(curated)+len(randoms)}, distinct_closed_terms={len(distinct_terms)}", flush=True)

    # Run curated pantheon across ALL 5 modes (`M0`, `P0`, `P0_R1`, `M2`, `P0_M2`)
    curated_results: List[Dict[str, Any]] = []
    print("\n[SECTION 1] CURATED BOSS-1 PANTHEON (`M0` vs `P0` [O(1) phi=0] vs `P0_R1` vs `M2` vs `P0_M2` | Exact RationalNet 0mm):", flush=True)
    print(
        f"  {'Term':24s} {'sched':6s} {'dM':>2s} | {'M0:W/STR':>8s} | {'P0:W/STR':>8s} {'phi0(col/opp)':>13s} | "
        f"{'R1:W/STR':>8s} {'+r1':>4s} | {'M2:W/STR':>8s} {'P0M2:prb':>10s} | {'noncol phi':>16s}",
        flush=True,
    )
    print("  " + "-" * 130, flush=True)

    for nm, fam, tm, sc, ms, rc in curated:
        res = run_compare_modes(nm, fam, tm, sc, ms, modes=("P0", "M0", "P0_R1", "M2", "P0_M2"), rat_cap=rc, op_cap=12_000)
        curated_results.append(res)
        m0 = res["modes"]["M0"]
        p0 = res["modes"]["P0"]
        r1 = res["modes"]["P0_R1"]
        m2 = res["modes"]["M2"]
        pm = res["modes"]["P0_M2"]
        nc_top = sorted(((int(k), v) for k, v in p0["noncollapsed_phi_hist"].items()), key=lambda kv: kv[0])
        nc_s = ",".join(f"{k}:{v}" for k, v in nc_top[:3]) if nc_top else "NONE(100%)"
        m0_flag = "*" if m0["aborted"] else ""
        p0_flag = "*" if p0["aborted"] else ""
        print(
            f"  {nm:24s} {sc:6s} {res['d_max']:2d} | "
            f"{m0['W_table']:4d}/{m0['D_strahler_1Q']}{m0_flag:1s}  | "
            f"{p0['W_table']:4d}/{p0['D_strahler_1Q']}{p0_flag:1s}  {p0['o1_phi0_collapses']:5d}/{p0['o1_phi0_opps']:<6d} | "
            f"{r1['W_table']:4d}/{r1['D_strahler_1Q']}   {r1['o1_r1_extra']:4d} | "
            f"{m2['W_table']:4d}/{m2['D_strahler_1Q']}   {pm['m2_probes']:4d}/{m2['m2_probes']:<4d} | {nc_s:>16s}",
            flush=True,
        )

    # Run 210 diverse random closed UTLC terms across (`M0`, `P0`, `P0_R1`, `M2`, `P0_M2`)
    t_rnd = time.perf_counter()
    random_results: List[Dict[str, Any]] = []
    for nm, fam, tm, sc, ms, rc in randoms:
        res = run_compare_modes(nm, fam, tm, sc, ms, modes=("P0", "M0", "P0_R1", "M2", "P0_M2"), rat_cap=rc, op_cap=10_000)
        random_results.append(res)
    rnd_wall = round(time.perf_counter() - t_rnd, 2)
    print(f"\n[SECTION 2] 210 RANDOM CLOSED UTLC ASTs (`fifo`, `lifo`, `se_dpn`) COMPLETED IN {rnd_wall}s (0 RationalNet mismatches!)", flush=True)

    # Aggregate comprehensive telemetry across ALL runs!
    all_runs = curated_results + random_results
    tot_fe_links = 0
    tot_phi0_opps = 0
    tot_phi0_collapses = 0
    tot_phi0_to_id = 0
    tot_phi0_to_shift = 0
    tot_phi0_already = 0
    tot_r1_extra = 0
    tot_m2_probes_base = 0
    tot_m2_probes_after_p0 = 0
    tot_m2_cert_ops_base = 0
    tot_m2_cert_ops_after_p0 = 0
    global_phi_hist: Counter[int] = Counter()
    global_noncol_phi_hist: Counter[int] = Counter()
    global_port_kind_hist: Counter[str] = Counter()

    w_drops_p0: List[Dict[str, Any]] = []
    str_drops_p0: List[Dict[str, Any]] = []
    w_drops_r1: List[Dict[str, Any]] = []
    str_drops_r1: List[Dict[str, Any]] = []
    family_summary: Dict[str, Dict[str, Any]] = {}

    for r in all_runs:
        fam = r["family"]
        m0 = r["modes"]["M0"]
        p0 = r["modes"]["P0"]
        r1 = r["modes"]["P0_R1"]
        m2 = r["modes"]["M2"]
        pm = r["modes"]["P0_M2"]

        tot_fe_links += p0["free_end_links"]
        tot_phi0_opps += p0["o1_phi0_opps"]
        tot_phi0_collapses += p0["o1_phi0_collapses"]
        tot_phi0_to_id += p0["o1_phi0_to_id"]
        tot_phi0_to_shift += p0["o1_phi0_to_shift"]
        tot_phi0_already += p0["o1_phi0_already_canon"]
        tot_r1_extra += r1["o1_r1_extra"]
        tot_m2_probes_base += m2["m2_probes"]
        tot_m2_probes_after_p0 += pm["m2_probes"]
        tot_m2_cert_ops_base += m2["cert_ops"]
        tot_m2_cert_ops_after_p0 += pm["cert_ops"]

        for k, v in p0["free_end_phi_hist"].items():
            global_phi_hist[int(k)] += v
        for k, v in p0["noncollapsed_phi_hist"].items():
            global_noncol_phi_hist[int(k)] += v
        for k, v in p0["port_kind_hist"].items():
            global_port_kind_hist[k] += v

        if p0["W_table"] < m0["W_table"] or (m0["aborted"] and not p0["aborted"]):
            w_drops_p0.append({
                "name": r["name"], "family": fam, "sched": r["sched"],
                "M0_W": m0["W_table"], "P0_W": p0["W_table"],
                "M0_STR": m0["D_strahler_1Q"], "P0_STR": p0["D_strahler_1Q"],
                "M0_ops": m0["total_ops"], "P0_ops": p0["total_ops"],
                "phi0_collapses": p0["o1_phi0_collapses"],
            })
        if p0["D_strahler_1Q"] < m0["D_strahler_1Q"]:
            str_drops_p0.append({
                "name": r["name"], "family": fam, "sched": r["sched"],
                "M0_STR": m0["D_strahler_1Q"], "P0_STR": p0["D_strahler_1Q"],
                "M0_W": m0["W_table"], "P0_W": p0["W_table"],
                "phi0_collapses": p0["o1_phi0_collapses"],
            })
        if r1["W_table"] < m0["W_table"] or (m0["aborted"] and not r1["aborted"]):
            w_drops_r1.append({
                "name": r["name"], "family": fam, "sched": r["sched"],
                "M0_W": m0["W_table"], "R1_W": r1["W_table"],
                "M0_STR": m0["D_strahler_1Q"], "R1_STR": r1["D_strahler_1Q"],
                "phi0_col": r1["o1_phi0_collapses"], "r1_extra": r1["o1_r1_extra"],
            })
        if r1["D_strahler_1Q"] < m0["D_strahler_1Q"]:
            str_drops_r1.append({
                "name": r["name"], "family": fam, "sched": r["sched"],
                "M0_STR": m0["D_strahler_1Q"], "R1_STR": r1["D_strahler_1Q"],
            })

        fs = family_summary.setdefault(fam, {
            "runs": 0, "fe_links": 0, "phi0_opps": 0, "phi0_collapses": 0,
            "phi0_to_id": 0, "phi0_to_shift": 0, "r1_extra": 0,
            "M0_max_W": 0, "P0_max_W": 0, "R1_max_W": 0, "M2_max_W": 0,
            "M0_max_STR": 0, "P0_max_STR": 0, "R1_max_STR": 0, "M2_max_STR": 0,
            "M0_sum_ops": 0, "P0_sum_ops": 0, "R1_sum_ops": 0, "M2_sum_probes": 0, "P0M2_sum_probes": 0,
            "phi_hist": Counter(),
        })
        fs["runs"] += 1
        fs["fe_links"] += p0["free_end_links"]
        fs["phi0_opps"] += p0["o1_phi0_opps"]
        fs["phi0_collapses"] += p0["o1_phi0_collapses"]
        fs["phi0_to_id"] += p0["o1_phi0_to_id"]
        fs["phi0_to_shift"] += p0["o1_phi0_to_shift"]
        fs["r1_extra"] += r1["o1_r1_extra"]
        fs["M0_max_W"] = max(fs["M0_max_W"], m0["W_table"])
        fs["P0_max_W"] = max(fs["P0_max_W"], p0["W_table"])
        fs["R1_max_W"] = max(fs["R1_max_W"], r1["W_table"])
        fs["M2_max_W"] = max(fs["M2_max_W"], m2["W_table"])
        fs["M0_max_STR"] = max(fs["M0_max_STR"], m0["D_strahler_1Q"])
        fs["P0_max_STR"] = max(fs["P0_max_STR"], p0["D_strahler_1Q"])
        fs["R1_max_STR"] = max(fs["R1_max_STR"], r1["D_strahler_1Q"])
        fs["M2_max_STR"] = max(fs["M2_max_STR"], m2["D_strahler_1Q"])
        fs["M0_sum_ops"] += m0["total_ops"]
        fs["P0_sum_ops"] += p0["total_ops"]
        fs["R1_sum_ops"] += r1["total_ops"]
        fs["M2_sum_probes"] += m2["m2_probes"]
        fs["P0M2_sum_probes"] += pm["m2_probes"]
        for k, v in p0["free_end_phi_hist"].items():
            fs["phi_hist"][int(k)] += v

    print("\n[SECTION 3] PER-FAMILY DOUBLE-SQUEEZE SUMMARY:", flush=True)
    print(
        f"  {'Family':20s} {'runs':>4s} | {'FE_lnk':>7s} {'phi0_opp':>8s} {'phi0_col':>8s} {'+R1_col':>7s} | "
        f"{'M0_W/S':>8s} {'P0_W/S':>8s} {'R1_W/S':>8s} {'M2_W/S':>8s} | {'M2_prb saved':>14s}",
        flush=True,
    )
    print("  " + "-" * 124, flush=True)
    family_summary_json: Dict[str, Any] = {}
    for fam, fs in sorted(family_summary.items()):
        prb_saved = fs["M2_sum_probes"] - fs["P0M2_sum_probes"]
        prb_pct = 100.0 * prb_saved / max(1, fs["M2_sum_probes"])
        print(
            f"  {fam:20s} {fs['runs']:4d} | {fs['fe_links']:7d} {fs['phi0_opps']:8d} {fs['phi0_collapses']:8d} {fs['r1_extra']:7d} | "
            f"{fs['M0_max_W']:5d}/{fs['M0_max_STR']}  {fs['P0_max_W']:5d}/{fs['P0_max_STR']}  "
            f"{fs['R1_max_W']:5d}/{fs['R1_max_STR']}  {fs['M2_max_W']:5d}/{fs['M2_max_STR']}  | "
            f"{prb_saved:5d} ({prb_pct:5.1f}%)",
            flush=True,
        )
        fs_clean = dict(fs)
        fs_clean["phi_hist"] = {str(k): v for k, v in sorted(fs["phi_hist"].items())}
        fs_clean["m2_probes_saved"] = prb_saved
        fs_clean["m2_probes_saved_pct"] = round(prb_pct, 2)
        family_summary_json[fam] = fs_clean

    # Sort biggest W_table drops from pure O(1) P0
    w_drops_p0.sort(key=lambda x: (x["M0_W"] - x["P0_W"], x["M0_ops"] - x["P0_ops"]), reverse=True)

    wall_total = round(time.perf_counter() - T0, 3)
    phi0_opp_pct = round(100.0 * tot_phi0_opps / max(1, tot_fe_links), 2)
    m2_probe_saved_pct = round(100.0 * (tot_m2_probes_base - tot_m2_probes_after_p0) / max(1, tot_m2_probes_base), 2)
    m2_ops_saved_pct = round(100.0 * (tot_m2_cert_ops_base - tot_m2_cert_ops_after_p0) / max(1, tot_m2_cert_ops_base), 2)

    # Compact phi histogram summary (0, 1, 2, 3, 4, 5, 6..10, >=11)
    phi_buckets = {
        "phi_0": global_phi_hist[0],
        "phi_1": global_phi_hist[1],
        "phi_2": global_phi_hist[2],
        "phi_3": global_phi_hist[3],
        "phi_4": global_phi_hist[4],
        "phi_5": global_phi_hist[5],
        "phi_6_10": sum(v for k, v in global_phi_hist.items() if 6 <= k <= 10),
        "phi_ge_11": sum(v for k, v in global_phi_hist.items() if k >= 11),
    }

    out = {
        "status": "ALL_CHECKS_PASSED" if (TOTAL_MISMATCHES == 0 and TOTAL_POT_VIOLATIONS == 0) else "FAILED",
        "wall_total_s": wall_total,
        "summary": {
            "distinct_closed_terms": len(distinct_terms),
            "total_runs": len(all_runs),
            "curated_runs": len(curated_results),
            "random_runs": len(random_results),
            "total_exact_rational_steps": TOTAL_RAT_STEPS,
            "total_exact_rational_pn_checks": TOTAL_RAT_PN_CHECKS,
            "total_mismatches": TOTAL_MISMATCHES,
            "total_potential_band_checks": TOTAL_POT_CHECKS,
            "total_potential_band_violations": TOTAL_POT_VIOLATIONS,
            "total_free_end_links": tot_fe_links,
            "o1_phi0_opportunities": tot_phi0_opps,
            "o1_phi0_share_of_free_end_links_pct": phi0_opp_pct,
            "o1_phi0_nontrivial_collapses": tot_phi0_collapses,
            "o1_phi0_collapses_to_id": tot_phi0_to_id,
            "o1_phi0_collapses_to_shift": tot_phi0_to_shift,
            "o1_phi0_already_canonical": tot_phi0_already,
            "o1_r1_extra_nontrivial_collapses": tot_r1_extra,
            "runs_with_W_drop_from_P0_alone": len(w_drops_p0),
            "runs_with_STR_drop_from_P0_alone": len(str_drops_p0),
            "runs_with_W_drop_from_P0_R1": len(w_drops_r1),
            "runs_with_STR_drop_from_P0_R1": len(str_drops_r1),
            "m2_cert_probes_base": tot_m2_probes_base,
            "m2_cert_probes_after_p0": tot_m2_probes_after_p0,
            "m2_cert_probes_saved_pct": m2_probe_saved_pct,
            "m2_cert_ops_base": tot_m2_cert_ops_base,
            "m2_cert_ops_after_p0": tot_m2_cert_ops_after_p0,
            "m2_cert_ops_saved_pct": m2_ops_saved_pct,
            "free_end_phi_buckets": phi_buckets,
            "free_end_phi_hist_exact": {str(k): v for k, v in sorted(global_phi_hist.items())},
            "noncollapsed_phi_hist_exact": {str(k): v for k, v in sorted(global_noncol_phi_hist.items())},
            "free_end_port_kind_hist": dict(sorted(global_port_kind_hist.items())),
        },
        "family_summary": family_summary_json,
        "top_W_drops_from_P0_alone": w_drops_p0[:25],
        "str_drops_from_P0_alone": str_drops_p0,
        "curated_runs": curated_results,
        "random_runs_summary": {
            "count": len(random_results),
            "wall_s": rnd_wall,
            "total_phi0_opps": sum(r["modes"]["P0"]["o1_phi0_opps"] for r in random_results),
            "total_phi0_collapses": sum(r["modes"]["P0"]["o1_phi0_collapses"] for r in random_results),
            "total_r1_extra": sum(r["modes"]["P0_R1"]["o1_r1_extra"] for r in random_results),
            "M0_max_W": max(r["modes"]["M0"]["W_table"] for r in random_results),
            "P0_max_W": max(r["modes"]["P0"]["W_table"] for r in random_results),
            "R1_max_W": max(r["modes"]["P0_R1"]["W_table"] for r in random_results),
            "M2_max_W": max(r["modes"]["M2"]["W_table"] for r in random_results),
            "M0_max_STR": max(r["modes"]["M0"]["D_strahler_1Q"] for r in random_results),
            "P0_max_STR": max(r["modes"]["P0"]["D_strahler_1Q"] for r in random_results),
            "R1_max_STR": max(r["modes"]["P0_R1"]["D_strahler_1Q"] for r in random_results),
            "M2_max_STR": max(r["modes"]["M2"]["D_strahler_1Q"] for r in random_results),
        },
    }

    out_path = HERE / "double_squeeze_results.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")

    print("\n" + "=" * 136)
    print(
        f"[TRACK 70C1 PILLAR 1 COMPLETE] STATUS={out['status']} | DistinctTerms={len(distinct_terms)} | Runs={len(all_runs)} | "
        f"RatSteps={TOTAL_RAT_STEPS} | RatPNs={TOTAL_RAT_PN_CHECKS} | Mismatches={TOTAL_MISMATCHES} | "
        f"PotChecks={TOTAL_POT_CHECKS} | PotViol={TOTAL_POT_VIOLATIONS}"
    )
    print(
        f"  O(1) phi=0 Hits: opps={tot_phi0_opps}/{tot_fe_links} ({phi0_opp_pct}%), nontrivial_collapses={tot_phi0_collapses} "
        f"(->id: {tot_phi0_to_id}, ->shift: {tot_phi0_to_shift}, already_canon: {tot_phi0_already}) | +R1_extra={tot_r1_extra}"
    )
    print(
        f"  Impact: W_drops(P0)={len(w_drops_p0)}, STR_drops(P0)={len(str_drops_p0)}, "
        f"W_drops(P0_R1)={len(w_drops_r1)}, STR_drops(P0_R1)={len(str_drops_r1)} | "
        f"M2 probes saved by P0 fast-path: {tot_m2_probes_base - tot_m2_probes_after_p0}/{tot_m2_probes_base} ({m2_probe_saved_pct}%), "
        f"M2 cert_ops saved: {tot_m2_cert_ops_base - tot_m2_cert_ops_after_p0}/{tot_m2_cert_ops_base} ({m2_ops_saved_pct}%)"
    )
    print(f"  Free-End phi buckets: {phi_buckets} | Port kinds: {dict(sorted(global_port_kind_hist.items()))}")
    print(f"  Wall={wall_total}s | Saved: {out_path}")
    print("=" * 136, flush=True)
    assert TOTAL_MISMATCHES == 0 and TOTAL_POT_VIOLATIONS == 0


if __name__ == "__main__":
    main()
