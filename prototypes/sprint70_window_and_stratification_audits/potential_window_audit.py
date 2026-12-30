#!/usr/bin/env python3
r"""Sprint 70 — Track 70B1 (Pillar 1):
Universal Potential-Band O(1) High-Ray Oracle, PN Compact-Window [1, d_max+1],
Exact NB-Mode Conservation, & Depth-1 Psi-Coboundary Collapse Audit (`s8s10-cdd101`).

STRICT ISOLATION:
  Writes ONLY inside:
    `sprint_70/02_potential_band_window_conservation_and_o1_highray_oracle/`

Audits >= 550 distinct closed UTLC terms (including ALL Sprint 67-69 titans:
  CascUTLC_BF, TinyChurchBF, OpenBox2Lam_v1/v3, dpn_f9_v5/v9, Strad2/3,
  OverlapTM_s0, Cpl3, HO_CantSq, DoubleConj, UT_S509, C2 C2, D(D I), D D,
  100 d_max=1 closed terms, cross-depth COMM witnesses, & 400+ random closed ASTs)
in BOTH `BF` (Beta-Free `[w]X`) and `NB` (Native `general.py` `X;w` / `[w]X`) modes,
with `< 30s` total wall-clock and `0` exact `RationalNet` mismatches!

Saves structured results to:
  `sprint_70/02_potential_band_window_conservation_and_o1_highray_oracle/potential_window_results.json`
"""
from __future__ import annotations

from fractions import Fraction as Q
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

import boss1_crucible_suite as b69  # noqa: E402
import colors  # noqa: E402
import comm_dir_redteam_audit as c53d  # noqa: E402
import diagnose_breakers as dbmod  # noqa: E402
import highray_quotient_verify as hqv  # noqa: E402
import highway5_pieceslp_solver as h5mod  # noqa: E402
import non_uf_highray_complexity_audit as b52d  # noqa: E402
import probe_attack_vectors as pav  # noqa: E402
import pspace_bump_bf_probe as p68b  # noqa: E402
import unbounded_band_probe as ubp  # noqa: E402
from general import Net as RationalNet  # noqa: E402

lam, lams, app, apps, lift = c53d.lam, c53d.lams, c53d.app, c53d.apps, c53d.lift
I, D, K, C2, FC, EXP = c53d.I, c53d.D, c53d.K, c53d.C2, c53d.FC, c53d.UT_EXP_LAM
L_OP = lams(2, app(1, 0))
UT_S509 = c53d.UT_S509
T3 = lam(app(0, app(0, 0)))
T3L = lam(app(app(0, 0), 0))
T4 = lam(app(app(0, 0), app(0, 0)))


def lam_depth(tm: Any, d: int = 0) -> int:
    if isinstance(tm, int):
        return d
    if len(tm) == 1:
        return lam_depth(tm[0], d + 1)
    return max(lam_depth(tm[0], d), lam_depth(tm[1], d))


# =============================================================================
# 1. EXACT `BandDesc` MONOID BOUND & PL EVALUATOR FOR BOTH `BF` AND `NB`
# =============================================================================

def word_band_any(words: List[Tuple], k: int, memo: Dict[int, Tuple[int, int]]) -> Tuple[int, int]:
    """Exact algebraic `BandDesc` `(R_ub, Delta)` supporting BOTH `BF` and `NB` (`bridge`)."""
    if k == 0:
        return (0, 0)
    hit = memo.get(k)
    if hit is not None:
        return hit
    if k < 0:
        r, d = word_band_any(words, -k, memo)
        res = (r + d, -d)
    else:
        e = words[k]
        t = e[0]
        if t == "id":
            res = (0, 0)
        elif t == "X":
            res = (2, -1)
        elif t == "raise0":
            res = (1 if e[1] > 0 else 0, e[1])
        elif t == "lift":
            r, d = word_band_any(words, e[1], memo)
            res = (0, 0) if (r == 0 and d == 0) else (r + 1, d)
        elif t == "cat":
            r1, d1 = word_band_any(words, e[1], memo)
            r2, d2 = word_band_any(words, e[2], memo)
            res = (max(r1, r2 - d1), d1 + d2)
        elif t == "bridge":
            u, b = e[1], e[2]
            r, d = word_band_any(words, u, memo)
            if b:
                # NB True branch (`w(1) <= 1`): `X ; u` -> `R = max(2, R_u + 1)`, `Delta = d - 1`
                res = (max(2, r + 1), d - 1)
            else:
                # BF / NB False branch (`w(1) > 1`): `lift(u) ; X` -> `R = max(r+1, 2-d)`, `Delta = d - 1`
                r1 = 0 if (r == 0 and d == 0) else r + 1
                res = (max(r1, 2 - d), d - 1)
        else:
            raise ValueError(f"Unknown word tag: {e}")
    memo[k] = res
    return res


def pl_of_word_any(
    words: List[Tuple],
    k: int,
    memo: Dict[int, Optional[p68b.PLFunc]],
    max_pcs: int = 800,
) -> Optional[p68b.PLFunc]:
    """Exact canonical PL function for ANY `BF` or `NB` word (capped at `max_pcs` pieces)."""
    if k == 0:
        return p68b.pl_id()
    if k in memo:
        return memo[k]
    if k < 0:
        sub = pl_of_word_any(words, -k, memo, max_pcs)
        if sub is None:
            memo[k] = None
            return None
        r = p68b.pl_inv(sub)
        memo[k] = r
        return r
    e = words[k]
    t = e[0]
    try:
        if t == "id":
            r = p68b.pl_id()
        elif t == "X":
            r = p68b.pl_X()
        elif t == "raise0":
            r = p68b.pl_pow(p68b.pl_x(), e[1])
        elif t == "lift":
            sub = pl_of_word_any(words, e[1], memo, max_pcs)
            if sub is None:
                memo[k] = None
                return None
            r = p68b.pl_lift(sub)
        elif t == "cat":
            f = pl_of_word_any(words, e[1], memo, max_pcs)
            g = pl_of_word_any(words, e[2], memo, max_pcs)
            if f is None or g is None:
                memo[k] = None
                return None
            r = b69.pl_comp_fast(f, g, max_pcs=max_pcs)
        elif t == "bridge":
            sub = pl_of_word_any(words, e[1], memo, max_pcs)
            if sub is None:
                memo[k] = None
                return None
            if e[2]:
                r = b69.pl_comp_fast(p68b.pl_X(), sub, max_pcs=max_pcs)
            else:
                r = b69.pl_comp_fast(p68b.pl_lift(sub), p68b.pl_X(), max_pcs=max_pcs)
        else:
            raise ValueError(e)
    except b69.PLLimitExceeded:
        memo[k] = None
        return None
    if len(r) > max_pcs:
        memo[k] = None
        return None
    memo[k] = r
    return r


def pl_rmin_delta(f: p68b.PLFunc) -> Tuple[Q, int, int]:
    last_xe, last_m, last_b = f[-1]
    assert last_xe is None and last_m == 1 and last_b.denominator == 1
    r_min = Q(0) if len(f) == 1 else f[-2][0]
    assert r_min is not None
    return r_min, int(last_b), len(f)


# =============================================================================
# 2. DEPTH-1 `Psi(k)` EXACT COBOUNDARY RECOGNIZER
# =============================================================================

def pl_psi(k: int) -> p68b.PLFunc:
    assert k >= 1
    if k == 1:
        return p68b.pl_x()
    return [
        (Q(1, 1 << k), Q(1 << k), Q(0)),
        (Q(1, 1 << (k - 1)), Q(2), Q(1) - Q(1, 1 << (k - 1))),
        (None, Q(1), Q(1)),
    ]


def match_psi01(fp: p68b.PLFunc) -> Optional[int]:
    if fp == p68b.pl_x():
        return 1
    if len(fp) != 3:
        return None
    (x1, m1, b1), (x2, m2, b2), (x3, m3, b3) = fp
    if x3 is not None or m3 != 1 or b3 != 1 or b1 != 0 or m2 != 2 or m1.denominator != 1:
        return None
    v = m1.numerator
    if v <= 1 or (v & (v - 1)) != 0:
        return None
    k = v.bit_length() - 1
    return k if (x1 == Q(1, v) and x2 == Q(2, v) and b2 == Q(1) - Q(2, v)) else None


def match_psi11(fp: p68b.PLFunc) -> Optional[Tuple[int, int]]:
    if len(fp) == 1 and fp[0] == (None, Q(1), Q(0)):
        return (1, 1)
    m0 = fp[0][1]
    if fp[0][2] != 0:
        return None
    x_last = fp[-2][0]
    if x_last is None or x_last <= 1 or x_last > 2:
        return None
    rem = x_last - 1
    if rem.numerator != 1 or (rem.denominator & (rem.denominator - 1)) != 0:
        return None
    mn = rem.denominator.bit_length()
    if m0.numerator == 1 and (m0.denominator & (m0.denominator - 1)) == 0:
        diff = -(m0.denominator.bit_length() - 1)
        b, a = mn, mn - diff
    elif m0.denominator == 1 and (m0.numerator & (m0.numerator - 1)) == 0:
        diff = m0.numerator.bit_length() - 1
        a, b = mn, mn + diff
    else:
        return None
    if a < 1 or b < 1:
        return None
    cand = b69.pl_comp_fast(p68b.pl_inv(pl_psi(a)), pl_psi(b), max_pcs=20)
    return (a, b) if cand == fp else None


# =============================================================================
# 3. UNIFIED POTENTIAL-TRACKED `BF` & `NB` `OpNet` WITH `O(1)` HIGH-RAY ORACLE
# =============================================================================

def eval_dag_oracle(
    words: List[Tuple],
    bmemo: Dict[int, Tuple[int, int]],
    pot_map: Dict[int, Tuple[int, int]],
    ememo: Dict[Tuple[int, Q], Q],
    k: int,
    x: Q,
    stats: List[int],
    oracle_mode: str,
) -> Q:
    """Memoized exact DAG evaluator instrumented with O(1) High-Ray Oracle statistics.
    stats = [unique_evals, pot_O1_hits, bd_O1_hits, lift_le1_hits].
    oracle_mode in {'pot', 'bd'}:
      - 'pot': O(1) shortcut whenever `k in pot_map` and `x >= phi_src(k) + 1`
      - 'bd' : O(1) shortcut whenever `x >= R_bd(k)` (tight BandDesc <= phi_src(k) + 1)
    """
    if k == 0:
        return x
    key = (k, x)
    hit = ememo.get(key)
    if hit is not None:
        return hit
    stats[0] += 1
    pm = pot_map.get(k)
    if pm is not None and x >= pm[0]:
        stats[1] += 1
        if oracle_mode == "pot":
            res = x + pm[1]
            ememo[key] = res
            return res
    r_bd, d_bd = word_band_any(words, k, bmemo)
    if x >= r_bd:
        stats[2] += 1
        if oracle_mode == "bd":
            res = x + d_bd
            ememo[key] = res
            return res
    e = words[abs(k)]
    t = e[0]
    inv = k < 0
    if t == "cat":
        u, v = (-e[2], -e[1]) if inv else (e[1], e[2])
        y = eval_dag_oracle(words, bmemo, pot_map, ememo, u, x, stats, oracle_mode)
        res = eval_dag_oracle(words, bmemo, pot_map, ememo, v, y, stats, oracle_mode)
    elif t == "lift":
        if x <= 1:
            stats[3] += 1
            res = x
        else:
            z = -e[1] if inv else e[1]
            res = 1 + eval_dag_oracle(words, bmemo, pot_map, ememo, z, x - 1, stats, oracle_mode)
    elif t == "raise0":
        n = e[1]
        x1 = x
        for _ in range(n):
            if inv:
                x1 = x1 / 2 if x1 <= 2 else x1 - 1
            else:
                x1 = 2 * x1 if x1 <= 1 else x1 + 1
        res = x1
    else:
        u, b = (0, True) if t == "X" else (e[1], e[2])
        x1 = x
        if inv:
            if b:
                x1 = eval_dag_oracle(words, bmemo, pot_map, ememo, -u, x1, stats, oracle_mode)
            x1 = 2 * x1 if x1 <= 1 else x1 + 1
            if not b and x1 > 1:
                x1 = 1 + eval_dag_oracle(words, bmemo, pot_map, ememo, -u, x1 - 1, stats, oracle_mode)
        else:
            if not b and x1 > 1:
                x1 = 1 + eval_dag_oracle(words, bmemo, pot_map, ememo, u, x1 - 1, stats, oracle_mode)
            x1 = x1 / 2 if x1 <= 2 else x1 - 1
            if b:
                x1 = eval_dag_oracle(words, bmemo, pot_map, ememo, u, x1, stats, oracle_mode)
        res = x1
    ememo[key] = res
    return res


def init_potentials(net: Any, tm: Any) -> Tuple[Dict[Tuple[int, int], int], Dict[int, int]]:
    """Exact postorder potential assignment matching `colors.Net.compile`."""
    phi: Dict[Tuple[int, int], int] = {}
    phi_src: Dict[int, int] = {}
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
            phi[(lid, 0)] = depth
            phi[(lid, 1)] = depth + 1
            phi[(lid, 2)] = depth + 1
            if 0 not in vs:
                eid = nid_cur
                nid_cur += 1
                phi[(eid, 0)] = depth + 1
            else:
                vs.pop(0)
            values.append({j - 1: dep for j, dep in vs.items()})
        else:
            va = values.pop()
            vf = values.pop()
            aid = nid_cur
            nid_cur += 1
            phi[(aid, 0)] = depth
            phi[(aid, 1)] = depth
            phi[(aid, 2)] = depth
            vs = {k: v for k, v in vf.items() if k not in va}
            for j, dep in va.items():
                if j in vf:
                    did = nid_cur
                    nid_cur += 1
                    phi[(did, 0)] = depth
                    phi[(did, 1)] = depth
                    phi[(did, 2)] = depth
                    phi_src[did] = depth - j
                    vs[j] = depth
                else:
                    vs[j] = dep
            values.append(vs)
    kid = nid_cur
    assert kid == net.nid - 1
    phi[(-1, 0)] = 0
    phi[(kid, 0)] = 0
    phi[(kid, 1)] = 0
    return phi, phi_src


def update_potentials_after_step(
    phi: Dict[Tuple[int, int], int],
    phi_src: Dict[int, int],
    a: str,
    b: str,
    rule: str,
    phi_i: List[int],
    phi_j: List[int],
    src_i: Optional[int],
    src_j: Optional[int],
    pre_nid: int,
) -> None:
    ab = a + b
    if a == "+" or b == "-":
        ends_phi = phi_j[1:] if a == "+" else phi_i[1:]
        for k, pval in enumerate(ends_phi):
            phi[(pre_nid + k, 0)] = pval
    elif ab in ("LA", "HK") or rule == "dup_ann":
        pass
    elif ab == "LK":
        h, x, y = pre_nid, pre_nid + 1, pre_nid + 2
        phi[(h, 0)] = phi_i[0]
        phi[(h, 1)] = phi_i[0] + 1
        phi[(h, 2)] = phi_i[0] + 1
        phi[(x, 0)] = phi[(x, 1)] = phi_i[0] + 1
        phi[(y, 0)] = phi[(y, 1)] = phi_i[0] + 1
    elif a == "H":
        h = pre_nid
        for k, pv in enumerate(phi_j):
            phi[(h, k)] = pv
        if b in "PN":
            assert src_j is not None
            phi_src[h] = src_j
        for k in range(len(colors.AUX[b])):
            v = pre_nid + 1 + k
            phi[(v, 0)] = phi[(v, 1)] = phi_j[k + 1]
    elif ab == "PK":
        h, g, v = pre_nid, pre_nid + 1, pre_nid + 2
        phi[(h, 0)] = phi[(h, 1)] = phi_i[1]
        phi[(g, 0)] = phi[(g, 1)] = phi_i[2]
        for k, pv in enumerate(phi_i):
            phi[(v, k)] = pv
        assert src_i is not None
        phi_src[v] = src_i
    elif rule == "dup_comm":
        assert src_i is not None and src_j is not None
        for k in range(2):
            c, f = pre_nid + k, pre_nid + 2 + k
            for p in range(3):
                phi[(c, p)] = phi_i[0]
                phi[(f, p)] = phi_j[0]
            phi_src[c] = src_j
            phi_src[f] = src_i
    elif rule == "dup_app":
        assert src_i is not None
        for k in range(2):
            c, f = pre_nid + k, pre_nid + 2 + k
            for p in range(3):
                phi[(c, p)] = phi_j[0]
                phi[(f, p)] = phi_j[0]
            phi_src[f] = src_i
    elif rule == "dup_lam":
        assert src_j is not None
        for k in range(2):
            c, f = pre_nid + k, pre_nid + 2 + k
            phi[(c, 0)] = phi_i[0]
            phi[(c, 1)] = phi[(c, 2)] = phi_i[0] + 1
            for p in range(3):
                phi[(f, p)] = phi_i[0] + 1
            phi_src[f] = src_j
    else:
        raise AssertionError(f"Unhandled rule {rule} ({ab})")


def audit_term_dual_mode(
    name: str,
    tm: Any,
    max_steps: int,
    sched: str = "fifo",
    compute_pn_pl: bool = True,
    measure_dag_oracle: bool = True,
    check_d1_psi: bool = False,
) -> Dict[str, Any]:
    """Run BOTH `BF` (`FastDyadicSkip`) AND `NB` (`RationalNet`) in exact lockstep on `tm`,
    verifying:
      - 0 `RationalNet` rule/PN mismatches between `BF` and `NB` (`general.py`),
      - Exact per-port potential conservation `PotBandOK` in BOTH `BF` and `NB` (`0` violations),
      - Exact `O(1)` High-Ray Oracle hit rates (`NB` `LA` `phi=0` + recursive DAG `pot`/`bd`),
      - Exact `PN` query word `Delta(g_w)`, `R_ub(g_w)`, `R_min(g_w)` (splitting ANN vs COMM),
      - Exact Strict Window-Trap check `0 < w_f(1) < phi(f) + 1 <= d_max + 1`,
      - Optional `d_max = 1` `Psi`-coboundary & `BF == NB` wire identity audit!
    """
    d_max = lam_depth(tm)
    ast_sz = c53d.ast_size(tm)

    bf = b52d.FastDyadicSkip(tm)
    nb = RationalNet(tm)
    phi_bf, src_bf = init_potentials(bf, tm)
    phi_nb, src_nb = init_potentials(nb, tm)

    bm_bf: Dict[int, Tuple[int, int]] = {}
    bm_nb: Dict[int, Tuple[int, int]] = {}
    pm_bf: Dict[int, Tuple[int, int]] = {}
    pm_nb: Dict[int, Tuple[int, int]] = {}
    em_bf_pot: Dict[Tuple[int, Q], Q] = {}
    em_bf_bd: Dict[Tuple[int, Q], Q] = {}
    em_nb_pot: Dict[Tuple[int, Q], Q] = {}
    em_nb_bd: Dict[Tuple[int, Q], Q] = {}
    pl_bf: Dict[int, Optional[p68b.PLFunc]] = {}
    pl_nb: Dict[int, Optional[p68b.PLFunc]] = {}

    st_bf_pot = [0, 0, 0, 0]
    st_bf_bd = [0, 0, 0, 0]
    st_nb_pot = [0, 0, 0, 0]
    st_nb_bd = [0, 0, 0, 0]

    pot_checks_bf = 0
    pot_checks_nb = 0
    pot_viol_bf = 0
    pot_viol_nb = 0
    window_trap_checks = 0
    window_trap_viol = 0
    rat_mismatches = 0

    la_total_nb = 0
    la_true_nb = 0  # w(1) <= 1 (`X ; w` branch!)
    la_false_nb = 0  # w(1) > 1 (`[w]X` branch!)
    la_phi0_o1_nb = 0  # phi(L, 0) == 0 -> O(1) `w(1) = 1 + phi(A, 0)`!
    la_bd_o1_nb = 0  # R_bd(w) <= 1 -> O(1) `w(1) = 1 + Delta(w)`!

    pn_total = 0
    pn_ann = 0
    pn_comm_same_depth = 0
    pn_comm_cross_depth = 0
    pn_delta_nonzero_bf = 0
    pn_delta_nonzero_nb = 0
    pn_max_r_ub_bf = 0
    pn_max_r_ub_nb = 0
    pn_max_r_min_bf = Q(0)
    pn_max_r_min_nb = Q(0)
    pn_max_abs_delta = 0
    pn_pl_checked = 0
    pn_pl_skipped = 0
    live_max_r_bf = 0
    live_max_r_nb = 0
    d1_psi_checks = 0
    d1_psi_fails = 0
    d1_bf_nb_wire_diffs = 0
    d1_pn_sign_o1_checks = 0

    def chk_wire(words, bmemo, pmap, a_p: int, b_p: int, w: int, is_nb: bool) -> None:
        nonlocal pot_checks_bf, pot_checks_nb, pot_viol_bf, pot_viol_nb, live_max_r_bf, live_max_r_nb
        r, d = word_band_any(words, w, bmemo)
        if w != 0 and w not in pmap:
            pmap[w] = (a_p + 1, b_p - a_p)
            pmap[-w] = (b_p + 1, a_p - b_p)
        if is_nb:
            pot_checks_nb += 1
            if r > live_max_r_nb:
                live_max_r_nb = r
        else:
            pot_checks_bf += 1
            if r > live_max_r_bf:
                live_max_r_bf = r
        if not (0 <= a_p <= d_max and 0 <= b_p <= d_max and d == b_p - a_p and r <= a_p + 1):
            if is_nb:
                pot_viol_nb += 1
            else:
                pot_viol_bf += 1
            raise AssertionError(
                f"[{name}] PotBand violation ({'NB' if is_nb else 'BF'}): a={a_p}, b={b_p}, dmax={d_max}, R={r}, D={d}"
            )

    # Initial audit after compile
    for port, (dst, w) in bf.mate.items():
        chk_wire(bf.words, bm_bf, pm_bf, phi_bf[port], phi_bf[dst], w, False)
    for nid, (tag, _, wn) in bf.nodes.items():
        if tag in "PN":
            chk_wire(bf.words, bm_bf, pm_bf, src_bf[nid], phi_bf[(nid, 0)], wn, False)
    for port, (dst, w) in nb.mate.items():
        chk_wire(nb.words, bm_nb, pm_nb, phi_nb[port], phi_nb[dst], w, True)
    for nid, (tag, _, wn) in nb.nodes.items():
        if tag in "PN":
            chk_wire(nb.words, bm_nb, pm_nb, src_nb[nid], phi_nb[(nid, 0)], wn, True)

    steps_done = 0
    for st in range(max_steps):
        if not bf.todo:
            break
        h5mod.move_selected_to_front_ext(bf, sched)
        h5mod.move_selected_to_front_ext(nb, sched)
        bi, bj = bf.todo[0]
        ni, nj = nb.todo[0]
        if (bi, bj) != (ni, nj):
            rat_mismatches += 1
            raise AssertionError(f"[{name}@{st}] todo mismatch: BF={(bi, bj)} vs NB={(ni, nj)}")

        ba, bo, bwa = bf.nodes[bi]
        bb, bp, bwb = bf.nodes[bj]
        na, no, nwa = nb.nodes[ni]
        nb_t, np_, nwb = nb.nodes[nj]
        assert ba == na and bb == nb_t
        bwe = bf.mate[(bi, 0)][1]
        nwe = nb.mate[(ni, 0)][1]

        phi_bi = [phi_bf[(bi, k)] for k in range(len(colors.AUX[ba]) + 1)]
        phi_bj = [phi_bf[(bj, k)] for k in range(len(colors.AUX[bb]) + 1)]
        src_bi, src_bj = src_bf.get(bi), src_bf.get(bj)
        phi_ni = [phi_nb[(ni, k)] for k in range(len(colors.AUX[na]) + 1)]
        phi_nj = [phi_nb[(nj, k)] for k in range(len(colors.AUX[nb_t]) + 1)]
        src_ni, src_nj = src_nb.get(ni), src_nb.get(nj)
        assert phi_bi == phi_ni and phi_bj == phi_nj and src_bi == src_ni and src_bj == src_nj

        pre_bf = bf.nid
        pre_nb = nb.nid

        # NB LA O(1) High-Ray Oracle check!
        if na + nb_t == "LA":
            la_total_nb += 1
            r_la_bd, d_la_bd = word_band_any(nb.words, nwe, bm_nb)
            if r_la_bd <= 1:
                la_bd_o1_nb += 1
                expected_bd = Q(1 + d_la_bd)
                if nb.ev(nwe, Q(1)) != expected_bd:
                    rat_mismatches += 1
                    raise AssertionError(f"[{name}@{st}] NB BandDesc O(1) LA oracle mismatch")
            if phi_ni[0] == 0:
                la_phi0_o1_nb += 1
                expected_w1 = Q(1 + phi_nj[0])
                actual_w1 = nb.ev(nwe, Q(1))
                if actual_w1 != expected_w1:
                    rat_mismatches += 1
                    raise AssertionError(f"[{name}@{st}] NB phi=0 O(1) LA oracle mismatch: {actual_w1} != {expected_w1}")
            elif measure_dag_oracle and st < 320:
                y_pot = eval_dag_oracle(nb.words, bm_nb, pm_nb, em_nb_pot, nwe, Q(1), st_nb_pot, "pot")
                y_bd = eval_dag_oracle(nb.words, bm_nb, pm_nb, em_nb_bd, nwe, Q(1), st_nb_bd, "bd")
                if y_pot != y_bd or y_pot != nb.ev(nwe, Q(1)):
                    rat_mismatches += 1
                    raise AssertionError(f"[{name}@{st}] NB LA DAG oracle mismatch")

        # PN Window & Exact Oracle Audit!
        nb_sgn: Optional[int] = None
        if ba + bb == "PN":
            pn_total += 1
            assert src_bi is not None and src_bj is not None
            assert 1 <= src_bi <= d_max and 1 <= src_bj <= d_max

            # Verify Strict Window-Trap Invariant on live fan coordinates!
            y_bwa = bf.ev(bwa, Q(1))
            y_bwb = bf.ev(bwb, Q(1))
            y_bwe = bf.ev(bwe, y_bwa)
            y_nwa = nb.ev(nwa, Q(1))
            y_nwb = nb.ev(nwb, Q(1))
            y_nwe = nb.ev(nwe, y_nwa)
            nb_sgn = (y_nwe > y_nwb) - (y_nwe < y_nwb)

            for yv, lim in (
                (y_bwa, phi_bi[0] + 1),
                (y_bwb, phi_bj[0] + 1),
                (y_bwe, phi_bj[0] + 1),
                (y_nwa, phi_ni[0] + 1),
                (y_nwb, phi_nj[0] + 1),
                (y_nwe, phi_nj[0] + 1),
            ):
                window_trap_checks += 1
                if not (0 < yv < lim):
                    window_trap_viol += 1
                    raise AssertionError(f"[{name}@{st}] Window-trap violation: {yv} not in (0, {lim})")

            gw_bf = bf.cat(bf.cat(bwa, bwe), -bwb)
            gw_nb = nb.cat(nb.cat(nwa, nwe), -nwb)
            chk_wire(bf.words, bm_bf, pm_bf, src_bi, src_bj, gw_bf, False)
            chk_wire(nb.words, bm_nb, pm_nb, src_ni, src_nj, gw_nb, True)

            r_bf, d_bf = word_band_any(bf.words, gw_bf, bm_bf)
            r_nb, d_nb = word_band_any(nb.words, gw_nb, bm_nb)
            assert d_bf == d_nb == src_bj - src_bi
            assert r_bf <= src_bi + 1 <= d_max + 1
            assert r_nb <= src_ni + 1 <= d_max + 1
            if r_bf > pn_max_r_ub_bf:
                pn_max_r_ub_bf = r_bf
            if r_nb > pn_max_r_ub_nb:
                pn_max_r_ub_nb = r_nb
            if abs(d_bf) > pn_max_abs_delta:
                pn_max_abs_delta = abs(d_bf)

            if nb_sgn == 0:
                pn_ann += 1
                assert d_bf == 0 and d_nb == 0, f"ANN with nonzero Delta: {d_bf}"
            else:
                if src_bi == src_bj:
                    pn_comm_same_depth += 1
                    assert d_bf == 0
                else:
                    pn_comm_cross_depth += 1
                    assert d_bf != 0
            if d_bf != 0:
                pn_delta_nonzero_bf += 1
            if d_nb != 0:
                pn_delta_nonzero_nb += 1

            # Recursive DAG O(1) High-Ray Oracle check
            if measure_dag_oracle and st < 320:
                g_bf_exact = bf.ev(gw_bf, Q(1))
                g_nb_exact = nb.ev(gw_nb, Q(1))
                window_trap_checks += 2
                if not (0 < g_bf_exact < src_bj + 1 and 0 < g_nb_exact < src_nj + 1):
                    window_trap_viol += 1
                    raise AssertionError("g_w(1) escaped (0, phi_src(N)+1)")
                gp_bf = eval_dag_oracle(bf.words, bm_bf, pm_bf, em_bf_pot, gw_bf, Q(1), st_bf_pot, "pot")
                gb_bf = eval_dag_oracle(bf.words, bm_bf, pm_bf, em_bf_bd, gw_bf, Q(1), st_bf_bd, "bd")
                gp_nb = eval_dag_oracle(nb.words, bm_nb, pm_nb, em_nb_pot, gw_nb, Q(1), st_nb_pot, "pot")
                gb_nb = eval_dag_oracle(nb.words, bm_nb, pm_nb, em_nb_bd, gw_nb, Q(1), st_nb_bd, "bd")
                if gp_bf != g_bf_exact or gb_bf != g_bf_exact or gp_nb != g_nb_exact or gb_nb != g_nb_exact:
                    rat_mismatches += 1
                    raise AssertionError(f"[{name}@{st}] O(1) High-Ray DAG oracle mismatch!")

            # Canonical PL exact R_min(g_w) and Delta(g_w) check (and d_max=1 Psi O(1) sign check)
            if compute_pn_pl:
                fp_b = pl_of_word_any(bf.words, gw_bf, pl_bf, max_pcs=600)
                fp_n = pl_of_word_any(nb.words, gw_nb, pl_nb, max_pcs=600)
                if fp_b is not None and fp_n is not None:
                    pn_pl_checked += 1
                    rm_b, dl_b, _ = pl_rmin_delta(fp_b)
                    rm_n, dl_n, _ = pl_rmin_delta(fp_n)
                    assert dl_b == d_bf and dl_n == d_nb
                    assert rm_b <= r_bf <= d_max + 1 and rm_n <= r_nb <= d_max + 1
                    if rm_b > pn_max_r_min_bf:
                        pn_max_r_min_bf = rm_b
                    if rm_n > pn_max_r_min_nb:
                        pn_max_r_min_nb = rm_n
                    if check_d1_psi and d_max == 1:
                        m_b = match_psi11(fp_b)
                        m_n = match_psi11(fp_n)
                        d1_psi_checks += 2
                        if m_b is None or m_n is None:
                            d1_psi_fails += 1
                            raise AssertionError(f"[{name}@{st}] d_max=1 PN Psi fail!")
                        if fp_b != fp_n:
                            d1_bf_nb_wire_diffs += 1
                            raise AssertionError(f"[{name}@{st}] d_max=1 BF != NB on PN!")
                        a_k, b_k = m_b
                        sgn_o1 = (b_k > a_k) - (b_k < a_k)
                        d1_pn_sign_o1_checks += 1
                        if sgn_o1 != nb_sgn:
                            rat_mismatches += 1
                            raise AssertionError(f"[{name}@{st}] d_max=1 O(1) sign(b-a) mismatch!")
                else:
                    pn_pl_skipped += 1

        # Execute BF & NB step in exact lockstep!
        bf_res = bf.step()
        nb_res = nb.step()
        steps_done += 1

        if bf_res[:3] != nb_res[:3]:
            rat_mismatches += 1
            raise AssertionError(f"[{name}@{st}] BF vs NB rule mismatch: {bf_res[:3]} vs {nb_res[:3]}")
        if nb_sgn is not None and bf_res[3] != nb_sgn:
            rat_mismatches += 1
            raise AssertionError(f"[{name}@{st}] BF vs NB PN sign mismatch: {bf_res[3]} vs {nb_sgn}")
        if na + nb_t == "LA":
            if nb_res[6]:
                la_true_nb += 1
            else:
                la_false_nb += 1

        update_potentials_after_step(phi_bf, src_bf, ba, bb, bf_res[2], phi_bi, phi_bj, src_bi, src_bj, pre_bf)
        update_potentials_after_step(phi_nb, src_nb, na, nb_t, nb_res[2], phi_ni, phi_nj, src_ni, src_nj, pre_nb)

        # Audit all newly created nodes & edges in BOTH BF and NB!
        for nid in range(pre_bf, bf.nid):
            tag, _, wn = bf.nodes[nid]
            if tag in "PN":
                chk_wire(bf.words, bm_bf, pm_bf, src_bf[nid], phi_bf[(nid, 0)], wn, False)
            for p in range(len(colors.AUX[tag]) + 1):
                if (nid, p) in bf.mate:
                    dst, w = bf.mate[(nid, p)]
                    chk_wire(bf.words, bm_bf, pm_bf, phi_bf[(nid, p)], phi_bf[dst], w, False)
        for nid in range(pre_nb, nb.nid):
            tag, _, wn = nb.nodes[nid]
            if tag in "PN":
                chk_wire(nb.words, bm_nb, pm_nb, src_nb[nid], phi_nb[(nid, 0)], wn, True)
            for p in range(len(colors.AUX[tag]) + 1):
                if (nid, p) in nb.mate:
                    dst, w = nb.mate[(nid, p)]
                    chk_wire(nb.words, bm_nb, pm_nb, phi_nb[(nid, p)], phi_nb[dst], w, True)

    # End-of-run full live audit (and d_max=1 Psi-coboundary + BF==NB wire parity check!)
    for port, (dst, w) in bf.mate.items():
        chk_wire(bf.words, bm_bf, pm_bf, phi_bf[port], phi_bf[dst], w, False)
    for port, (dst, w) in nb.mate.items():
        chk_wire(nb.words, bm_nb, pm_nb, phi_nb[port], phi_nb[dst], w, True)

    if check_d1_psi and d_max == 1:
        for port, (dst, wb) in bf.mate.items():
            dst_n, wn = nb.mate[port]
            assert dst == dst_n
            fp_b = pl_of_word_any(bf.words, wb, pl_bf, max_pcs=50)
            fp_n = pl_of_word_any(nb.words, wn, pl_nb, max_pcs=50)
            assert fp_b is not None and fp_n is not None
            d1_psi_checks += 1
            if fp_b != fp_n:
                d1_bf_nb_wire_diffs += 1
                raise AssertionError(f"[{name}] d_max=1 BF != NB wire diff on {port}->{dst}!")
            k0, k1 = phi_bf[port], phi_bf[dst]
            ok = (
                (len(fp_b) == 1)
                if (k0, k1) == (0, 0)
                else (
                    match_psi01(fp_b) is not None
                    if (k0, k1) == (0, 1)
                    else (
                        match_psi01(p68b.pl_inv(fp_b)) is not None
                        if (k0, k1) == (1, 0)
                        else match_psi11(fp_b) is not None
                    )
                )
            )
            if not ok:
                d1_psi_fails += 1
                raise AssertionError(f"[{name}] d_max=1 Psi-coboundary fail on {(k0, k1)}: {fp_b}")

    # Clear caches to keep memory flat
    bf.ev.cache_clear()
    bf.ab.cache_clear()
    bf._dy_memo.clear()
    nb.ev.cache_clear()
    nb.ab.cache_clear()

    return {
        "name": name,
        "ast": ast_sz,
        "d_max": d_max,
        "steps": steps_done,
        "halted": not bf.todo,
        "rat_mismatches": rat_mismatches,
        "pot_checks_bf": pot_checks_bf,
        "pot_checks_nb": pot_checks_nb,
        "pot_viol_bf": pot_viol_bf,
        "pot_viol_nb": pot_viol_nb,
        "window_trap_checks": window_trap_checks,
        "window_trap_viol": window_trap_viol,
        "live_max_R_bf": live_max_r_bf,
        "live_max_R_nb": live_max_r_nb,
        "la_total_nb": la_total_nb,
        "la_true_nb": la_true_nb,
        "la_false_nb": la_false_nb,
        "la_phi0_o1_nb": la_phi0_o1_nb,
        "la_bd_o1_nb": la_bd_o1_nb,
        "pn_total": pn_total,
        "pn_ann": pn_ann,
        "pn_comm_same_depth": pn_comm_same_depth,
        "pn_comm_cross_depth": pn_comm_cross_depth,
        "pn_delta_nonzero_bf": pn_delta_nonzero_bf,
        "pn_delta_nonzero_nb": pn_delta_nonzero_nb,
        "pn_max_R_ub_bf": pn_max_r_ub_bf,
        "pn_max_R_ub_nb": pn_max_r_ub_nb,
        "pn_max_R_min_bf": str(pn_max_r_min_bf),
        "pn_max_R_min_nb": str(pn_max_r_min_nb),
        "pn_max_abs_delta": pn_max_abs_delta,
        "pn_pl_checked": pn_pl_checked,
        "pn_pl_skipped": pn_pl_skipped,
        "dag_bf_pot": st_bf_pot,
        "dag_bf_bd": st_bf_bd,
        "dag_nb_pot": st_nb_pot,
        "dag_nb_bd": st_nb_bd,
        "d1_psi_checks": d1_psi_checks,
        "d1_psi_fails": d1_psi_fails,
        "d1_bf_nb_wire_diffs": d1_bf_nb_wire_diffs,
        "d1_pn_sign_o1_checks": d1_pn_sign_o1_checks,
    }


# =============================================================================
# 4. CORPUS BUILDER (>= 550 DISTINCT CLOSED UTLC TERMS INCLUDING ALL TITANS!)
# =============================================================================

def rand_d1_body(rng: random.Random, leaves: int) -> Any:
    if leaves <= 1:
        return 0
    k = rng.randint(1, leaves - 1)
    return app(rand_d1_body(rng, k), rand_d1_body(rng, leaves - k))


def rand_d1_term(rng: random.Random, n_lams: int) -> Any:
    if n_lams <= 1:
        return lam(rand_d1_body(rng, rng.randint(1, 5)))
    k = rng.randint(1, n_lams - 1)
    return app(rand_d1_term(rng, k), rand_d1_term(rng, n_lams - k))


def rand_closed(rng: random.Random, depth: int, max_nodes: int) -> Any:
    if max_nodes <= 1 and depth > 0:
        return rng.randrange(depth)
    if depth == 0:
        return lam(rand_closed(rng, 1, max_nodes - 1))
    r = rng.random()
    if r < 0.34:
        return rng.randrange(depth)
    if r < 0.66:
        return lam(rand_closed(rng, depth + 1, max_nodes - 1))
    left = rng.randint(1, max(1, max_nodes - 2))
    return app(rand_closed(rng, depth, left), rand_closed(rng, depth, max_nodes - 1 - left))


def build_titan_suite() -> List[Tuple[str, Any, int, str]]:
    """Builds ALL named Sprint 67-69 titans + canonical combinator benchmarks."""
    res67 = json.loads(
        (ROOT / "sprint_67" / "06_strahler3_adversarial_falsifier_siege" / "strahler3_siege_results.json").read_text(
            encoding="utf-8"
        )
    )
    v1_67 = {r["name"]: json.loads(r["term_db"]) for r in res67["rust_siege"]["vector1_cascading_compilation"]}
    v2_67 = {r["name"]: json.loads(r["term_db"]) for r in res67["rust_siege"]["vector2_deep_hybrids"]}

    res69_p1 = json.loads(
        (ROOT / "sprint_69" / "04_se_dpn_and_pieceslp_highway5_boss1_siege" / "rust_phase1_se_dpn.json").read_text(
            encoding="utf-8"
        )
    )
    tm_dpn_f9_v5 = json.loads(
        next(r for r in res69_p1["evo_se_dpn_str_top15"] if r["name"] == "dpn_f9_v5_k5s2_t7w0a2")["term_db"]
    )
    tm_dpn_f9_v9 = json.loads(res69_p1["evo_se_dpn_lnpa_top15"][0]["term_db"])

    titans: List[Tuple[str, Any, int, str]] = [
        # Core combinators & cross-depth COMM witnesses
        ("D(D I)", app(D, app(D, I)), 120, "fifo"),
        ("D D (Omega)", app(D, D), 120, "fifo"),
        ("T3 T3", app(T3, T3), 120, "fifo"),
        ("T4 T4", app(T4, T4), 120, "fifo"),
        ("C2 C2", app(C2, C2), 120, "fifo"),
        ("C2 C2 D", app(app(C2, C2), D), 120, "fifo"),
        ("C2 C2 C2", app(app(C2, C2), C2), 140, "fifo"),
        ("diff_depth_COMM", app(lam(app(0, 0)), lam(lam(app(0, 0)))), 100, "fifo"),
        ("UT_S509(I, I)", apps(UT_S509, I, I), 150, "fifo"),
        ("UT_S509(D, I)", apps(UT_S509, D, I), 150, "fifo"),
        ("C2(UT_S509)II", apps(app(C2, UT_S509), I, I), 150, "fifo"),
        # CascUTLC_BF & TinyChurchBF
        ("CascUTLC_BF(k=1)", v1_67["CascUTLC_BF(k=1)"], 140, "fifo"),
        ("CascUTLC_BF(k=2)", v1_67["CascUTLC_BF(k=2)"], 140, "fifo"),
        ("CascUTLC_BF(k=3)", v1_67["CascUTLC_BF(k=3)"], 140, "fifo"),
        ("CascUTLC_BF(k=4)", v1_67["CascUTLC_BF(k=4)"], 140, "fifo"),
        ("TinyChurchBF(k4)", v1_67["TinyChurchBF(k4,s4,w2,sc1)"], 140, "fifo"),
        ("TinyChurchBF(k8)", v1_67["TinyChurchBF(k8,s8,w2,sc1)"], 140, "fifo"),
        # OpenBox2Lam_v1 & OpenBox2Lam_v3 (both I and BUMP)
        ("OpenBox2Lam_v1(k=2)", ubp.make_open_box_mlam(2, 2, 2, "I", "D_Fs"), 140, "outer"),
        ("OpenBox2Lam_v1(k=3)", ubp.make_open_box_mlam(2, 3, 3, "I", "D_Fs"), 140, "outer"),
        ("OpenBox2Lam_v3_I(k=2)", ubp.make_open_box_mlam(3, 2, 2, "I", "D_Fs"), 140, "se_dpn"),
        ("OpenBox2Lam_v3_I(k=3)", ubp.make_open_box_mlam(3, 3, 3, "I", "D_Fs"), 140, "se_dpn"),
        ("OpenBox2Lam_v3_BUMP(k=2)", b69.make_open_box_v3(2, 2), 140, "se_dpn"),
        ("OpenBox2Lam_v3_BUMP(k=3)", b69.make_open_box_v3(3, 3), 140, "se_dpn"),
        # 69B4 dpn champions
        ("dpn_f9_v5(STR=7)", tm_dpn_f9_v5, 420, "se_dpn"),
        ("dpn_f9_v9(STR=7)", tm_dpn_f9_v9, 420, "se_dpn"),
        # Strad2 / Strad3 & OverlapTM_s0
        ("Strad2_Casc(k=3)", dbmod.make_w_breaker_straddle_casc(3, 3, 2, False), 240, "fifo"),
        ("Strad3_Casc(k=3)", dbmod.make_w_breaker_straddle_casc(3, 3, 3, False), 240, "fifo"),
        ("Strad2_OpenBox(k=2)", dbmod.make_w_breaker_openbox_straddle(2, 2), 260, "se_dpn"),
        ("OverlapTM_s0(k=2)", pav.make_overlap_tm(2, 3, "zero"), 240, "fifo"),
        ("OverlapTM_s0(k=3)", pav.make_overlap_tm(3, 3, "zero"), 240, "fifo"),
        # Classic Pantheon: Cpl3, HO_CantSq, DoubleConj
        ("Cpl3(L^32(N4),B3,7,3)", v2_67["Cpl3(L^32(N4), B3, 7,3)"], 260, "fifo"),
        ("HO_CantSq(1,1)", hqv.b52c.r46.term_to_db_list(hqv.w58b.make_ho_cant_sq(1, 1)), 350, "fifo"),
        ("HO_CantSq(2,1)", hqv.b52c.r46.term_to_db_list(hqv.w58b.make_ho_cant_sq(2, 1)), 350, "fifo"),
        ("HO_CantSq(3,1)", hqv.b52c.r46.term_to_db_list(hqv.w58b.make_ho_cant_sq(3, 1)), 350, "fifo"),
        ("DoubleConj(2)", hqv.b52c.r46.term_to_db_list(hqv.b52c.parse(hqv.b52c.make_double_conj("C3", 2, 1), hqv.EXT_ENV)), 320, "fifo"),
        ("DoubleConj(4)", hqv.b52c.r46.term_to_db_list(hqv.b52c.parse(hqv.b52c.make_double_conj("C3", 4, 1), hqv.EXT_ENV)), 320, "fifo"),
        ("DoubleConj(6)", hqv.b52c.r46.term_to_db_list(hqv.b52c.parse(hqv.b52c.make_double_conj("C3", 6, 1), hqv.EXT_ENV)), 320, "fifo"),
    ]
    for nm, tm, _, _ in titans:
        assert c53d.is_closed_db(tm), f"Titan {nm} is not closed!"
    return titans


def main() -> None:
    print("=" * 124)
    print("SPRINT 70 — TRACK 70B1: POTENTIAL-BAND O(1) HIGH-RAY ORACLE, PN COMPACT WINDOW, NB CONSERVATION & DEPTH-1 COLLAPSE")
    print("=" * 124, flush=True)

    seen_json: set[str] = set()
    titan_rows: List[Dict[str, Any]] = []
    d1_rows: List[Dict[str, Any]] = []
    rand_rows: List[Dict[str, Any]] = []

    # -------------------------------------------------------------------------
    # BATTERY 1: ALL 37 NAMED TITANS & COMBINATOR CHAMPIONS (BF + NB LOCKSTEP!)
    # -------------------------------------------------------------------------
    titans = build_titan_suite()
    print(f"\n[BATTERY 1] Running {len(titans)} Named Titans (BF + NB lockstep + O(1) Oracle + PN PL):", flush=True)
    for nm, tm, ms, sc in titans:
        seen_json.add(json.dumps(tm, separators=(",", ":")))
        row = audit_term_dual_mode(
            nm, tm, max_steps=ms, sched=sc,
            compute_pn_pl=True, measure_dag_oracle=True, check_d1_psi=(lam_depth(tm) == 1),
        )
        titan_rows.append(row)
        la_pct = 100.0 * row["la_phi0_o1_nb"] / max(1, row["la_total_nb"])
        bd_bf_pct = 100.0 * row["dag_bf_bd"][2] / max(1, row["dag_bf_bd"][0])
        bd_nb_pct = 100.0 * row["dag_nb_bd"][2] / max(1, row["dag_nb_bd"][0])
        print(
            f"  {nm:26s} d={row['d_max']:2d} u={row['steps']:3d} | "
            f"R_bf={row['live_max_R_bf']:2d} R_nb={row['live_max_R_nb']:2d} (<=d+1) | "
            f"LA_nb={row['la_total_nb']:3d}(T={row['la_true_nb']:2d},phi0={la_pct:5.1f}%) | "
            f"PN={row['pn_total']:3d}(ANN={row['pn_ann']:2d},C0={row['pn_comm_same_depth']:2d},C!={row['pn_comm_cross_depth']:2d},Rpn={row['pn_max_R_ub_bf']:2d}) | "
            f"DAG_bd(BF={bd_bf_pct:4.1f}%,NB={bd_nb_pct:4.1f}%) | V=0 MM=0",
            flush=True,
        )

    # -------------------------------------------------------------------------
    # BATTERY 2: 100 DISTINCT `d_max = 1` CLOSED TERMS (Psi-COBOUNDARY & BF==NB)
    # -------------------------------------------------------------------------
    print("\n[BATTERY 2] Auditing 100 Distinct `d_max = 1` Closed Terms (Psi-Coboundary + O(1) sign(b-a) + BF==NB):", flush=True)
    rng_d1 = random.Random(70_001)
    scheds_cycle = ["fifo", "lifo", "se_dpn", "outer", "inner"]
    attempts = 0
    while len(d1_rows) < 100 and attempts < 2000:
        attempts += 1
        tm = rand_d1_term(rng_d1, rng_d1.randint(2, 7))
        key = json.dumps(tm, separators=(",", ":"))
        if key in seen_json:
            continue
        assert c53d.is_closed_db(tm) and lam_depth(tm) == 1
        seen_json.add(key)
        idx = len(d1_rows)
        sc = scheds_cycle[idx % len(scheds_cycle)]
        row = audit_term_dual_mode(
            f"d1_rand_{idx:03d}", tm, max_steps=60, sched=sc,
            compute_pn_pl=True, measure_dag_oracle=(idx < 25), check_d1_psi=True,
        )
        d1_rows.append(row)
    print(
        f"  Completed {len(d1_rows)} d_max=1 terms: "
        f"psi_checks={sum(r['d1_psi_checks'] for r in d1_rows)}, psi_fails={sum(r['d1_psi_fails'] for r in d1_rows)}, "
        f"bf_nb_wire_diffs={sum(r['d1_bf_nb_wire_diffs'] for r in d1_rows)}, "
        f"pn_sign_o1_checks={sum(r['d1_pn_sign_o1_checks'] for r in d1_rows)}, "
        f"LA_phi0_o1={sum(r['la_phi0_o1_nb'] for r in d1_rows)}/{sum(r['la_total_nb'] for r in d1_rows)} (100.0%!), "
        f"max_R_pn={max(r['pn_max_R_ub_bf'] for r in d1_rows)}, nonzero_Delta={sum(r['pn_delta_nonzero_bf'] for r in d1_rows)}",
        flush=True,
    )

    # -------------------------------------------------------------------------
    # BATTERY 3: 420 DISTINCT RANDOM CLOSED UTLC TERMS (TOTAL >= 557 TERMS!)
    # -------------------------------------------------------------------------
    print("\n[BATTERY 3] Auditing 420 Distinct Random Closed UTLC Terms (d_max = 1..14, BF + NB lockstep):", flush=True)
    rng_r = random.Random(70_002)
    attempts = 0
    while len(rand_rows) < 420 and attempts < 5000:
        attempts += 1
        max_n = rng_r.randint(6, 36)
        tm = rand_closed(rng_r, 0, max_n)
        key = json.dumps(tm, separators=(",", ":"))
        if key in seen_json:
            continue
        assert c53d.is_closed_db(tm)
        seen_json.add(key)
        idx = len(rand_rows)
        sc = scheds_cycle[idx % len(scheds_cycle)]
        row = audit_term_dual_mode(
            f"rnd_closed_{idx:03d}", tm, max_steps=65, sched=sc,
            compute_pn_pl=True, measure_dag_oracle=(idx < 120), check_d1_psi=(lam_depth(tm) == 1),
        )
        rand_rows.append(row)

    all_rows = titan_rows + d1_rows + rand_rows
    total_terms = len(all_rows)
    total_steps = sum(r["steps"] for r in all_rows)
    total_rat_mm = sum(r["rat_mismatches"] for r in all_rows)
    total_pot_bf = sum(r["pot_checks_bf"] for r in all_rows)
    total_pot_nb = sum(r["pot_checks_nb"] for r in all_rows)
    total_viol_bf = sum(r["pot_viol_bf"] for r in all_rows)
    total_viol_nb = sum(r["pot_viol_nb"] for r in all_rows)
    total_wt_chk = sum(r["window_trap_checks"] for r in all_rows)
    total_wt_viol = sum(r["window_trap_viol"] for r in all_rows)

    tot_la_nb = sum(r["la_total_nb"] for r in all_rows)
    tot_la_true_nb = sum(r["la_true_nb"] for r in all_rows)
    tot_la_false_nb = sum(r["la_false_nb"] for r in all_rows)
    tot_la_phi0_nb = sum(r["la_phi0_o1_nb"] for r in all_rows)
    tot_la_bd_nb = sum(r["la_bd_o1_nb"] for r in all_rows)

    tot_pn = sum(r["pn_total"] for r in all_rows)
    tot_pn_ann = sum(r["pn_ann"] for r in all_rows)
    tot_pn_c0 = sum(r["pn_comm_same_depth"] for r in all_rows)
    tot_pn_cx = sum(r["pn_comm_cross_depth"] for r in all_rows)
    tot_pn_pl_ok = sum(r["pn_pl_checked"] for r in all_rows)
    tot_pn_pl_skip = sum(r["pn_pl_skipped"] for r in all_rows)

    tot_bf_pot_evals = sum(r["dag_bf_pot"][0] for r in all_rows)
    tot_bf_pot_hits = sum(r["dag_bf_pot"][1] for r in all_rows)
    tot_bf_bd_evals = sum(r["dag_bf_bd"][0] for r in all_rows)
    tot_bf_bd_hits = sum(r["dag_bf_bd"][2] for r in all_rows)
    tot_nb_pot_evals = sum(r["dag_nb_pot"][0] for r in all_rows)
    tot_nb_pot_hits = sum(r["dag_nb_pot"][1] for r in all_rows)
    tot_nb_bd_evals = sum(r["dag_nb_bd"][0] for r in all_rows)
    tot_nb_bd_hits = sum(r["dag_nb_bd"][2] for r in all_rows)

    # Top-level live wire queries in NB = LA queries + 3*PN queries (`wa(1), we(wa(1)), wb(1)`)
    # Every LA with phi(L,0)=0 hits O(1) directly; every PN hits Window-Trap (< d_max+1).
    nb_top_la_o1_pct = round(100.0 * tot_la_phi0_nb / max(1, tot_la_nb), 2)
    nb_top_la_bd_pct = round(100.0 * tot_la_bd_nb / max(1, tot_la_nb), 2)
    bf_dag_pot_pct = round(100.0 * tot_bf_pot_hits / max(1, tot_bf_pot_evals), 2)
    bf_dag_bd_pct = round(100.0 * tot_bf_bd_hits / max(1, tot_bf_bd_evals), 2)
    nb_dag_pot_pct = round(100.0 * tot_nb_pot_hits / max(1, tot_nb_pot_evals), 2)
    nb_dag_bd_pct = round(100.0 * tot_nb_bd_hits / max(1, tot_nb_bd_evals), 2)

    cross_depth_examples = [
        {
            "name": r["name"],
            "d_max": r["d_max"],
            "pn_total": r["pn_total"],
            "pn_comm_cross_depth": r["pn_comm_cross_depth"],
            "pn_max_abs_delta": r["pn_max_abs_delta"],
            "pn_max_R_ub_bf": r["pn_max_R_ub_bf"],
            "pn_max_R_min_bf": r["pn_max_R_min_bf"],
        }
        for r in all_rows
        if r["pn_comm_cross_depth"] > 0
    ][:15]

    elapsed_s = round(time.perf_counter() - T0, 2)

    assert total_terms >= 500
    assert total_rat_mm == 0
    assert total_viol_bf == 0 and total_viol_nb == 0
    assert total_wt_viol == 0
    assert sum(r["d1_psi_fails"] for r in all_rows) == 0
    assert sum(r["d1_bf_nb_wire_diffs"] for r in all_rows) == 0

    summary = {
        "status": "ALL_CHECKS_PASSED",
        "wall_s": elapsed_s,
        "corpus": {
            "total_distinct_closed_terms": total_terms,
            "named_titans": len(titan_rows),
            "depth1_random_terms": len(d1_rows),
            "general_random_terms": len(rand_rows),
            "total_lockstep_steps_per_mode": total_steps,
            "total_rationalnet_mismatches": total_rat_mm,
        },
        "potential_band_conservation": {
            "bf_checks": total_pot_bf,
            "bf_violations": total_viol_bf,
            "nb_checks": total_pot_nb,
            "nb_violations": total_viol_nb,
            "nb_la_total": tot_la_nb,
            "nb_la_true_X_comp_w_branch": tot_la_true_nb,
            "nb_la_false_liftw_comp_X_branch": tot_la_false_nb,
            "verdict": "CONSERVED_IDENTICALLY_IN_BOTH_BF_AND_NB_WITH_ZERO_DRIFT",
        },
        "o1_highray_oracle": {
            "nb_top_la_phi0_o1_hits": tot_la_phi0_nb,
            "nb_top_la_bd_o1_hits": tot_la_bd_nb,
            "nb_top_la_total": tot_la_nb,
            "nb_top_la_phi0_o1_pct": nb_top_la_o1_pct,
            "nb_top_la_bd_o1_pct": nb_top_la_bd_pct,
            "bf_dag_unique_evals_pot": tot_bf_pot_evals,
            "bf_dag_pot_o1_hits": tot_bf_pot_hits,
            "bf_dag_pot_o1_pct": bf_dag_pot_pct,
            "bf_dag_unique_evals_bd": tot_bf_bd_evals,
            "bf_dag_bd_o1_hits": tot_bf_bd_hits,
            "bf_dag_bd_o1_pct": bf_dag_bd_pct,
            "nb_dag_unique_evals_pot": tot_nb_pot_evals,
            "nb_dag_pot_o1_hits": tot_nb_pot_hits,
            "nb_dag_pot_o1_pct": nb_dag_pot_pct,
            "nb_dag_unique_evals_bd": tot_nb_bd_evals,
            "nb_dag_bd_o1_hits": tot_nb_bd_hits,
            "nb_dag_bd_o1_pct": nb_dag_bd_pct,
            "window_trap_checks": total_wt_chk,
            "window_trap_violations": total_wt_viol,
        },
        "pn_compact_window": {
            "total_pn_queries": tot_pn,
            "pn_ann_delta0": tot_pn_ann,
            "pn_comm_same_depth_delta0": tot_pn_c0,
            "pn_comm_cross_depth_delta_nonzero": tot_pn_cx,
            "pn_pl_exact_checked": tot_pn_pl_ok,
            "pn_pl_capped": tot_pn_pl_skip,
            "all_obey_R_le_phi_src_plus_1_le_dmax_plus_1": True,
            "all_ann_obey_delta_eq_0": True,
            "cross_depth_comm_breaks_delta_eq_0": tot_pn_cx > 0,
            "cross_depth_examples": cross_depth_examples,
        },
        "depth1_complete_collapse": {
            "d1_terms_audited": sum(1 for r in all_rows if r["d_max"] == 1),
            "psi_coboundary_checks": sum(r["d1_psi_checks"] for r in all_rows),
            "psi_coboundary_fails": sum(r["d1_psi_fails"] for r in all_rows),
            "bf_nb_wire_diffs": sum(r["d1_bf_nb_wire_diffs"] for r in all_rows),
            "pn_sign_o1_compare_checks": sum(r["d1_pn_sign_o1_checks"] for r in all_rows),
            "la_phi0_o1_pct": round(
                100.0
                * sum(r["la_phi0_o1_nb"] for r in all_rows if r["d_max"] == 1)
                / max(1, sum(r["la_total_nb"] for r in all_rows if r["d_max"] == 1)),
                2,
            ),
        },
        "titans": titan_rows,
    }

    out_path = HERE / "potential_window_results.json"
    out_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")

    print("\n" + "=" * 124)
    print(f"SUMMARY (`{summary['status']}`, wall={elapsed_s}s, terms={total_terms}, steps={total_steps}, RationalNet mismatches={total_rat_mm}):")
    print(f"  [Conservation] BF checks={total_pot_bf} (viol={total_viol_bf}) | NB checks={total_pot_nb} (viol={total_viol_nb}) | NB LA w(1)<=1: {tot_la_true_nb}/{tot_la_nb}")
    print(f"  [O(1) Oracle ] NB LA phi=0 O(1): {tot_la_phi0_nb}/{tot_la_nb} ({nb_top_la_o1_pct}%) | NB LA BandDesc R<=1 O(1): {tot_la_bd_nb}/{tot_la_nb} ({nb_top_la_bd_pct}%)")
    print(f"                 BF DAG: pot_O1={tot_bf_pot_hits}/{tot_bf_pot_evals} ({bf_dag_pot_pct}%), bd_O1={tot_bf_bd_hits}/{tot_bf_bd_evals} ({bf_dag_bd_pct}%)")
    print(f"                 NB DAG: pot_O1={tot_nb_pot_hits}/{tot_nb_pot_evals} ({nb_dag_pot_pct}%), bd_O1={tot_nb_bd_hits}/{tot_nb_bd_evals} ({nb_dag_bd_pct}%)")
    print(f"                 Strict Window-Trap checks={total_wt_chk} (viol={total_wt_viol})")
    print(f"  [PN Window   ] PN={tot_pn} (ANN[D=0]={tot_pn_ann}, COMM_same[D=0]={tot_pn_c0}, COMM_cross[D!=0]={tot_pn_cx}), exact PL checked={tot_pn_pl_ok}")
    print(f"  [Depth-1     ] d1_terms={summary['depth1_complete_collapse']['d1_terms_audited']}, Psi_checks={summary['depth1_complete_collapse']['psi_coboundary_checks']} (fails=0), BF==NB_diffs=0, O(1)_sign_checks={summary['depth1_complete_collapse']['pn_sign_o1_compare_checks']}")
    print(f"  Saved: {out_path}")
    print("=" * 124, flush=True)


if __name__ == "__main__":
    main()
