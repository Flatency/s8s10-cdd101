#!/usr/bin/env python3
r"""Sprint 70 — Track 70H1 (Pillar 1):
Exact `d_max(t) = 2` Complexity Phase-Transition & Inductive Window-`[1, 3]` Boss-1 Audit (`s8s10-cdd101`).

STRICT ISOLATION:
  Writes ONLY inside:
    `sprint_70/07_depth2_exact_threshold_boss1_phase_transition/`

Audits >= 600 distinct closed `d_max(t) = 2` UTLC terms across 3 batteries:
  1. Exhaustive Minimal-Witness Census: ALL closed `d_max = 2` terms with `ast <= 9` (plus `diffDepthTerm` at `ast = 10`)
     in exact `BF` + `NB` lockstep against `RationalNet`, proving exact minimal AST sizes for:
       - `R_min = 3 > 2` (`K I`, `ast = 6`),
       - Downward `(1, 1)` non-`Psi`-coboundary escape (`λx. (λy. y x)(λz. x)`, `ast = 8`),
       - Non-`id` `(0, 0)` `[F, F]` unit-interval bump & `BF != NB` wire divergence (`K I I`, `ast = 9`),
       - Cross-depth `PN` `Delta(g_w) = +1 != 0` (`diffDepthTerm`, `ast = 10`).
  2. Curated `d_max = 2` Titans & Exponential Piece-Explosion Ladders (`C2^k(L_OP) I D`, `C2^k(L_OP) D D`,
     `C2^k(L_OP) C2 I`, `C2^k(L_OP) (K I I) D`, `K I I`, `T I (K I)`, `D (λx. x (λy. y x))`,
     `tm_d2`, `casc_d2`, `nest_d2`, `self_d2`, `multi_c2_d2`, `strad_d2`), measuring:
       - Exact canonical PL piece explosion `2^{k-1} + 3` (`we = B^{2^{k-1}-1}` with `2^{k-1} + 2` pieces!),
       - Exact `PR9` (`FusedDetLC`), `Hybrid H6`, and `Hybrid H7` widths across ALL 4 schedules
         (`se_dpn`, `fifo`, `lifo`, `outer`),
       - Exact `d_max` stratification table of Sprint 67-69 titans (`OpenBox2Lam_v1/v3`, `CascUTLC`, `BUMP_BF_1`, `EXP`, `FC`).
  3. 350+ Random & Evolutionary `d_max = 2` Closed Terms (synthetic + applicative + evolutionary stress-hunters)
     hunting for max `W_table` (`PR9`), max `W_h6`, max `W_h7` across ALL 4 schedules, max canonical pieces,
     `BF != NB` wire/PN-value/PN-decision divergences, and downward `(0,0)`/`(0,1)`/`(1,1)` escapes.

Verifies `0` `RationalNet` mismatches and `0` `PotBandOK` violations across every step!
Saves structured telemetry to `depth2_anatomy_results.json`.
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
    ROOT / "sprint_70" / "02_potential_band_window_conservation_and_o1_highray_oracle",
    ROOT / "sprint_69" / "13_hybrid_h7_conjpow_highray_and_overlap_bypass_crucible",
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
import fused_highway13_audit as f61c  # noqa: E402
import highway5_pieceslp_solver as h5mod  # noqa: E402
import highway6_bandslp_solver as h6mod  # noqa: E402
import hybrid_h7_solver as h7mod  # noqa: E402
import non_uf_highray_complexity_audit as b52d  # noqa: E402
import potential_window_audit as pwa  # noqa: E402
import pspace_bump_bf_probe as p68b  # noqa: E402
import unbounded_band_probe as ubp  # noqa: E402
from general import Net as RationalNet  # noqa: E402

lam, lams, app, apps = c53d.lam, c53d.lams, c53d.app, c53d.apps
I, D, K, C2 = c53d.I, c53d.D, c53d.K, c53d.C2
KI = lams(2, 0)
L_OP = lams(2, app(1, 0))
C3 = lams(2, app(1, app(1, app(1, 0))))
T_COM = lams(2, app(0, 1))
W_COM = lams(2, app(app(1, 0), 0))
G_KII = apps(K, I, I)
G_WKI = apps(W_COM, K, I)
G_K2 = apps(K, app(K, I), I, I)
G_TKI = apps(T_COM, I, app(K, I))
M_LOOP1 = lam(app(0, lam(app(0, 1))))
DIFF_DEPTH = app(D, lams(2, app(0, 0)))

ALL_SCHEDS = ("se_dpn", "fifo", "lifo", "outer")


def c2_pow(k: int, f: Any) -> Any:
    t = f
    for _ in range(k):
        t = app(C2, t)
    return t


def enumerate_closed_d2(max_size: int) -> List[Tuple[int, Any]]:
    """Exhaustive enumeration of ALL closed de Bruijn terms with `d_max(t) = 2` and `ast <= max_size`."""
    memo: Dict[Tuple[int, int], List[Any]] = {}

    def rec(sz: int, d: int) -> List[Any]:
        key = (sz, d)
        hit = memo.get(key)
        if hit is not None:
            return hit
        res: List[Any] = []
        if sz == 1:
            for v in range(d):
                res.append(v)
        if sz >= 2 and d < 2:
            for body in rec(sz - 1, d + 1):
                res.append([body])
        if sz >= 3:
            for s1 in range(1, sz - 1):
                s2 = sz - 1 - s1
                t1s = rec(s1, d)
                if not t1s:
                    continue
                t2s = rec(s2, d)
                for a in t1s:
                    for b in t2s:
                        res.append([a, b])
        memo[key] = res
        return res

    out: List[Tuple[int, Any]] = []
    for sz in range(1, max_size + 1):
        for tm in rec(sz, 0):
            if pwa.lam_depth(tm) == 2:
                out.append((sz, tm))
    return out


# =============================================================================
# CORE LOCKSTEP `BF` + `NB` + 9-CLASS `PotBandOK` + `Ψ`-ESCAPE ANATOMY KERNEL
# =============================================================================

def audit_d2_lockstep(
    name: str,
    tm: Any,
    max_steps: int = 120,
    sched: str = "fifo",
    scan_every: int = 1,
    max_pcs: int = 1000,
    check_bf_nb_wires: bool = True,
) -> Dict[str, Any]:
    """Exact lockstep `BF` (`FastDyadicSkip`) vs `NB` (`RationalNet`) audit strictly at `d_max = 2`."""
    assert c53d.is_closed_db(tm), f"Term {name} is not closed!"
    d_max = pwa.lam_depth(tm)
    assert d_max == 2, f"Expected d_max=2 for {name}, got {d_max}"
    ast_sz = c53d.ast_size(tm)

    bf = b52d.FastDyadicSkip(tm)
    nb = RationalNet(tm)
    phi_bf, src_bf = pwa.init_potentials(bf, tm)
    phi_nb, src_nb = pwa.init_potentials(nb, tm)
    bm_bf: Dict[int, Tuple[int, int]] = {}
    bm_nb: Dict[int, Tuple[int, int]] = {}
    pl_bf: Dict[int, Optional[p68b.PLFunc]] = {}
    pl_nb: Dict[int, Optional[p68b.PLFunc]] = {}

    pot_checks = 0
    pot_viol = 0
    rat_mismatches = 0
    class_counts = {(a, b): 0 for a in range(3) for b in range(3)}
    class_max_pcs = {(a, b): 0 for a in range(3) for b in range(3)}
    class_max_rmin = {(a, b): Q(0) for a in range(3) for b in range(3)}

    non_id00 = 0
    non_psi01 = 0
    non_psi11 = 0
    r_gt2_hits = 0
    bf_nb_wire_diffs = 0
    pn_total = 0
    pn_ann = 0
    pn_comm_same = 0
    pn_comm_cross = 0
    pn_val_diffs = 0
    pn_sign_flips = 0
    pn_max_pcs = 0
    pn_max_rmin = Q(0)
    live_max_pcs = 1
    first_non_id00 = None
    first_non_psi01 = None
    first_non_psi11 = None
    first_wire_diff = None
    first_r_gt2 = None
    first_cross_pn = None
    first_pn_val_diff = None

    def chk_pot(words: List[Tuple], bmemo: Dict[int, Tuple[int, int]], a_p: int, b_p: int, w: int) -> None:
        nonlocal pot_checks, pot_viol
        r, d = pwa.word_band_any(words, w, bmemo)
        pot_checks += 1
        if not (0 <= a_p <= 2 and 0 <= b_p <= 2 and d == b_p - a_p and r <= a_p + 1):
            pot_viol += 1
            raise AssertionError(f"[{name}] PotBandOK violation: a={a_p}, b={b_p}, R={r}, D={d}")

    def scan_live(step: int) -> None:
        nonlocal non_id00, non_psi01, non_psi11, r_gt2_hits, bf_nb_wire_diffs, live_max_pcs
        nonlocal first_non_id00, first_non_psi01, first_non_psi11, first_wire_diff, first_r_gt2
        for port, (dst, wb) in bf.mate.items():
            a_p, b_p = phi_bf[port], phi_bf[dst]
            chk_pot(bf.words, bm_bf, a_p, b_p, wb)
            wn = nb.mate[port][1]
            chk_pot(nb.words, bm_nb, phi_nb[port], phi_nb[dst], wn)
            class_counts[(a_p, b_p)] += 1
            fp_b = pwa.pl_of_word_any(bf.words, wb, pl_bf, max_pcs=max_pcs)
            if fp_b is None:
                live_max_pcs = max(live_max_pcs, max_pcs + 1)
                class_max_pcs[(a_p, b_p)] = max(class_max_pcs[(a_p, b_p)], max_pcs + 1)
                continue
            rm, dl, pcs = pwa.pl_rmin_delta(fp_b)
            assert dl == b_p - a_p and rm <= a_p + 1
            if pcs > live_max_pcs:
                live_max_pcs = pcs
            if pcs > class_max_pcs[(a_p, b_p)]:
                class_max_pcs[(a_p, b_p)] = pcs
            if rm > class_max_rmin[(a_p, b_p)]:
                class_max_rmin[(a_p, b_p)] = rm
            if rm > 2:
                r_gt2_hits += 1
                if first_r_gt2 is None:
                    first_r_gt2 = {"step": step, "cls": [a_p, b_p], "R_min": str(rm), "pcs": pcs, "Delta": dl}
            if (a_p, b_p) == (0, 0) and pcs > 1:
                non_id00 += 1
                if first_non_id00 is None:
                    first_non_id00 = {"step": step, "pcs": pcs, "R_min": str(rm)}
            if (a_p, b_p) == (0, 1) and pwa.match_psi01(fp_b) is None:
                non_psi01 += 1
                if first_non_psi01 is None:
                    first_non_psi01 = {"step": step, "pcs": pcs, "R_min": str(rm)}
            if (a_p, b_p) == (1, 1) and pwa.match_psi11(fp_b) is None:
                non_psi11 += 1
                if first_non_psi11 is None:
                    first_non_psi11 = {"step": step, "pcs": pcs, "R_min": str(rm)}
            if check_bf_nb_wires:
                fp_n = pwa.pl_of_word_any(nb.words, wn, pl_nb, max_pcs=max_pcs)
                if fp_n is not None and fp_b != fp_n:
                    bf_nb_wire_diffs += 1
                    if first_wire_diff is None:
                        first_wire_diff = {
                            "step": step, "cls": [a_p, b_p],
                            "bf_pcs": pcs, "nb_pcs": len(fp_n),
                        }

    steps = 0
    for st in range(max_steps):
        if not bf.todo:
            break
        h5mod.move_selected_to_front_ext(bf, sched)
        h5mod.move_selected_to_front_ext(nb, sched)
        bi, bj = bf.todo[0]
        ni, nj = nb.todo[0]
        if (bi, bj) != (ni, nj):
            rat_mismatches += 1
            raise AssertionError(f"[{name}@{st}] todo mismatch BF={(bi, bj)} vs NB={(ni, nj)}")
        ba, _, bwa = bf.nodes[bi]
        bb, _, bwb = bf.nodes[bj]
        na, _, nwa = nb.nodes[ni]
        nb_t, _, nwb = nb.nodes[nj]
        bwe = bf.mate[(bi, 0)][1]
        nwe = nb.mate[(ni, 0)][1]

        phi_bi = [phi_bf[(bi, k)] for k in range(len(colors.AUX[ba]) + 1)]
        phi_bj = [phi_bf[(bj, k)] for k in range(len(colors.AUX[bb]) + 1)]
        src_bi, src_bj = src_bf.get(bi), src_bf.get(bj)
        phi_ni = [phi_nb[(ni, k)] for k in range(len(colors.AUX[na]) + 1)]
        phi_nj = [phi_nb[(nj, k)] for k in range(len(colors.AUX[nb_t]) + 1)]
        src_ni, src_nj = src_nb.get(ni), src_nb.get(nj)
        assert phi_bi == phi_ni and phi_bj == phi_nj and src_bi == src_ni and src_bj == src_nj

        if ba + bb == "PN":
            pn_total += 1
            assert src_bi is not None and src_bj is not None
            gwb = bf.cat(bf.cat(bwa, bwe), -bwb)
            gwn = nb.cat(nb.cat(nwa, nwe), -nwb)
            chk_pot(bf.words, bm_bf, src_bi, src_bj, gwb)
            chk_pot(nb.words, bm_nb, src_ni, src_nj, gwn)
            vb = bf.ev(gwb, Q(1))
            vn = nb.ev(gwn, Q(1))
            sb = (vb > 1) - (vb < 1)
            sn = (vn > 1) - (vn < 1)
            if sb == 0:
                pn_ann += 1
                assert src_bi == src_bj
            elif src_bi == src_bj:
                pn_comm_same += 1
            else:
                pn_comm_cross += 1
                if first_cross_pn is None:
                    first_cross_pn = {"step": st, "srcP": src_bi, "srcN": src_bj, "Delta": src_bj - src_bi}
            if vb != vn:
                pn_val_diffs += 1
                if first_pn_val_diff is None:
                    first_pn_val_diff = {"step": st, "bf_val": str(vb), "nb_val": str(vn), "bf_sgn": sb, "nb_sgn": sn}
            if sb != sn:
                pn_sign_flips += 1
            fp_gw = pwa.pl_of_word_any(bf.words, gwb, pl_bf, max_pcs=max_pcs)
            if fp_gw is not None:
                rm, dl, pcs = pwa.pl_rmin_delta(fp_gw)
                assert dl == src_bj - src_bi and rm <= src_bi + 1 <= 3
                if pcs > pn_max_pcs:
                    pn_max_pcs = pcs
                if rm > pn_max_rmin:
                    pn_max_rmin = rm
            else:
                pn_max_pcs = max(pn_max_pcs, max_pcs + 1)

        pre_bf, pre_nb = bf.nid, nb.nid
        br = bf.step()
        nr = nb.step()
        if br[:3] != nr[:3]:
            rat_mismatches += 1
            raise AssertionError(f"[{name}@{st}] Rule mismatch BF={br[:3]} vs NB={nr[:3]}")
        pwa.update_potentials_after_step(phi_bf, src_bf, ba, bb, br[2], phi_bi, phi_bj, src_bi, src_bj, pre_bf)
        pwa.update_potentials_after_step(phi_nb, src_nb, na, nb_t, nr[2], phi_ni, phi_nj, src_ni, src_nj, pre_nb)
        steps += 1
        if scan_every == 1 or steps % scan_every == 0 or not bf.todo:
            scan_live(steps)

    scan_live(steps)
    bf.ev.cache_clear()
    bf.ab.cache_clear()
    bf._dy_memo.clear()
    nb.ev.cache_clear()
    nb.ab.cache_clear()

    return {
        "name": name,
        "ast": ast_sz,
        "d_max": 2,
        "sched": sched,
        "steps": steps,
        "halted": not bf.todo,
        "pot_checks": pot_checks,
        "pot_viol": pot_viol,
        "rat_mismatches": rat_mismatches,
        "live_max_pcs": live_max_pcs,
        "pn_total": pn_total,
        "pn_ann": pn_ann,
        "pn_comm_same": pn_comm_same,
        "pn_comm_cross": pn_comm_cross,
        "pn_val_diffs": pn_val_diffs,
        "pn_sign_flips": pn_sign_flips,
        "pn_max_pcs": pn_max_pcs,
        "pn_max_rmin": str(pn_max_rmin),
        "non_id00": non_id00,
        "non_psi01": non_psi01,
        "non_psi11": non_psi11,
        "r_gt2_hits": r_gt2_hits,
        "bf_nb_wire_diffs": bf_nb_wire_diffs,
        "class_max_pcs": {f"{a},{b}": v for (a, b), v in class_max_pcs.items() if v > 0},
        "class_max_rmin": {f"{a},{b}": str(v) for (a, b), v in class_max_rmin.items() if v > 0},
        "first_non_id00": first_non_id00,
        "first_non_psi01": first_non_psi01,
        "first_non_psi11": first_non_psi11,
        "first_wire_diff": first_wire_diff,
        "first_r_gt2": first_r_gt2,
        "first_cross_pn": first_cross_pn,
        "first_pn_val_diff": first_pn_val_diff,
    }


def audit_solvers_4sched(
    tm: Any,
    max_steps: int = 240,
    scheds: Tuple[str, ...] = ALL_SCHEDS,
    verify_rat_steps: int = 80,
) -> Dict[str, Any]:
    """Measure `PR9` (`FusedDetLC`), `Hybrid H6`, and `Hybrid H7` across requested schedules with RationalNet check."""
    out: Dict[str, Any] = {}
    for sc in scheds:
        # 1. Bare PR9 FusedDetLC
        bf = b52d.FastDyadicSkip(tm)
        ft_pr9 = f61c.FusedDetLCRangeTable(bf.words)
        st_p, q1_p, pn_p = 0, 0, 0
        while bf.todo and st_p < max_steps:
            h5mod.move_selected_to_front_ext(bf, sc)
            i, j = bf.todo[0]
            a, _, wa = bf.nodes[i]
            b, _, wb = bf.nodes[j]
            if a + b == "PN":
                pn_p += 1
                gw = bf.cat(bf.cat(wa, bf.mate[(i, 0)][1]), -wb)
                rp = ft_pr9.eval_topsign_online(gw)
                qo = rp[2] if isinstance(rp[2], int) else 0
                if qo > q1_p:
                    q1_p = qo
            bf.step()
            st_p += 1
        wt_pr9 = ft_pr9.max_fused_width()
        bf.ev.cache_clear()
        bf.ab.cache_clear()
        bf._dy_memo.clear()

        # 2. Hybrid H6 (Mode 2)
        net6 = h6mod.HybridH6Mode2Net(tm, sched=sc, time_cap_s=0.45, op_cap=50_000)
        st6, to6 = 0, False
        try:
            while net6.todo and st6 < max_steps:
                net6.step_online()
                st6 += 1
        except h5mod.H5BudgetExceeded:
            to6 = True
        wt6, _ = net6._ft.max_table_width()
        wfg6 = net6._ft.max_fg_width()
        wh6 = max(wt6, wfg6)
        net6.ev.cache_clear()
        net6.ab.cache_clear()
        net6._dy_memo.clear()

        # 3. Hybrid H7 (Mode 2) + RationalNet verification!
        net7 = h7mod.HybridH7Net(tm, sched=sc, time_cap_s=0.45, op_cap=50_000, qmode=2)
        rnet = RationalNet(tm) if verify_rat_steps > 0 else None
        st7, q1_7, to7, rat_ok = 0, 0, False, 0
        try:
            while net7.todo and st7 < max_steps:
                if rnet is not None and rat_ok < verify_rat_steps:
                    h5mod.move_selected_to_front_ext(rnet, sc)
                    ri, rj = rnet.todo[0]
                    ra, _, rwa = rnet.nodes[ri]
                    rb, _, rwb = rnet.nodes[rj]
                    rsgn = None
                    if ra + rb == "PN":
                        pr = rnet.ev(rnet.mate[ri, 0][1], rnet.ev(rwa))
                        qr = rnet.ev(rwb)
                        rsgn = (pr > qr) - (pr < qr)
                    rres = rnet.step()
                else:
                    rres, rsgn = None, None
                qi, qj, qrule, qsgn, qops = net7.step_online()
                if qsgn is not None and qops > q1_7:
                    q1_7 = qops
                if rres is not None:
                    assert (qi, qj, qrule) == rres[:3] and qsgn == rsgn, (
                        f"H7 vs RationalNet mismatch [{sc}@{st7}]: {(qi, qj, qrule, qsgn)} vs {(rres[:3], rsgn)}"
                    )
                    rat_ok += 1
                st7 += 1
        except h5mod.H5BudgetExceeded:
            to7 = True
        wh7, wt7, wfg7, wbe7 = net7._ft.max_h7_width()
        net7.ev.cache_clear()
        net7.ab.cache_clear()
        net7._dy_memo.clear()
        if rnet is not None:
            rnet.ev.cache_clear()
            rnet.ab.cache_clear()

        out[sc] = {
            "u": st7,
            "pn": pn_p,
            "PR9_Wt": wt_pr9,
            "PR9_q1": q1_p,
            "W_h6": wh6,
            "W_h6_t": wt6,
            "W_h7": wh7,
            "W_h7_t": wt7,
            "W_h7_fg": wfg7,
            "W_h7_be": wbe7,
            "H7_q1": q1_7,
            "timeout": to6 or to7,
            "rat_ok": rat_ok,
        }
    return out


# =============================================================================
# STRUCTURED `d_max = 2` STRESS GENERATORS
# =============================================================================

def make_tm_d2(k: int) -> Any:
    t = app(C2, L_OP)
    for j in range(k):
        t = app(app(C2, t), app(W_COM, C2) if j % 2 == 0 else app(T_COM, L_OP))
    return app(t, D)


def make_casc_d2(k: int) -> Any:
    t = C2
    for j in range(k):
        t = app(app(C2, L_OP), app(t, G_KII if j % 2 == 0 else G_WKI))
    return apps(t, C2, D)


def make_nest_d2(k: int) -> Any:
    return apps(c2_pow(k, L_OP), c2_pow(k, C2), D)


def make_self_d2(k: int) -> Any:
    return apps(c2_pow(k, L_OP), app(D, M_LOOP1), C2)


def make_multi_c2_d2(k: int) -> Any:
    return apps(c2_pow(k, W_COM), c2_pow(k, L_OP), G_KII, D)


def make_strad_d2(k: int) -> Any:
    t = app(T_COM, G_KII)
    ops = [C2, C3, W_COM, L_OP, T_COM]
    for j in range(k):
        t = app(ops[j % 5], t)
    return apps(t, C2, W_COM, D)


ATOMS_D2 = [
    I, D, K, KI, C2, C3, L_OP, T_COM, W_COM,
    G_KII, G_WKI, G_K2, G_TKI, M_LOOP1,
    lams(2, app(0, 0)), lams(2, app(1, 1)),
    lams(2, app(app(1, 0), 1)), lams(2, app(app(0, 1), 0)),
    lams(2, app(1, app(0, 1))), lams(2, app(0, app(1, 0))),
    lam(app(0, lam(app(1, 0)))), lam(app(lam(app(0, 1)), 0)),
    lam(app(app(0, 0), lam(app(0, 1)))),
    app(C2, L_OP), app(C2, C2), app(C2, K), app(C2, W_COM), app(C2, T_COM),
    app(C3, L_OP), app(K, D), app(K, C2), app(W_COM, C2), app(T_COM, C2),
]


def rand_app_d2(rng: random.Random, n_leaves: int) -> Any:
    if n_leaves <= 1:
        return rng.choice(ATOMS_D2)
    k = rng.randint(1, n_leaves - 1)
    return app(rand_app_d2(rng, k), rand_app_d2(rng, n_leaves - k))


def rand_syn_d2(rng: random.Random, d: int, budget: int) -> Any:
    if budget <= 1 and d > 0:
        return rng.randrange(d)
    if d == 0:
        if rng.random() < 0.55 and budget >= 4:
            l = rng.randint(2, budget - 2)
            return [rand_syn_d2(rng, 0, l), rand_syn_d2(rng, 0, budget - 1 - l)]
        return [rand_syn_d2(rng, 1, budget - 1)]
    if d == 2:
        if budget <= 2 or rng.random() < 0.45:
            return rng.randrange(2)
        l = rng.randint(1, budget - 2)
        return [rand_syn_d2(rng, 2, l), rand_syn_d2(rng, 2, budget - 1 - l)]
    r = rng.random()
    if r < 0.20:
        return 0
    if r < 0.55:
        return [rand_syn_d2(rng, 2, budget - 1)]
    l = rng.randint(1, max(1, budget - 2))
    return [rand_syn_d2(rng, 1, l), rand_syn_d2(rng, 1, budget - 1 - l)]


def mutate_d2(rng: random.Random, tm: Any) -> Any:
    r = rng.random()
    if r < 0.25:
        return app(rng.choice(ATOMS_D2), tm)
    if r < 0.50:
        return app(tm, rng.choice(ATOMS_D2))
    if isinstance(tm, list) and len(tm) == 2:
        if rng.random() < 0.5:
            return [mutate_d2(rng, tm[0]), tm[1]]
        return [tm[0], mutate_d2(rng, tm[1])]
    return rng.choice(ATOMS_D2)


def main() -> None:
    print("=" * 124)
    print("SPRINT 70 — TRACK 70H1: EXACT d_max(t) = 2 PHASE-TRANSITION, EXPONENTIAL PIECE EXPLOSION & BOSS-1 AUDIT")
    print("=" * 124, flush=True)

    seen_json: set[str] = set()
    tot_pot_checks = 0
    tot_pot_viol = 0
    tot_rat_mm = 0
    tot_lockstep_steps = 0
    tot_pns = 0
    tot_pn_cross = 0
    tot_pn_val_diffs = 0
    tot_pn_sign_flips = 0
    tot_bf_nb_wire_diffs = 0
    tot_non_id00 = 0
    tot_non_psi01 = 0
    tot_non_psi11 = 0

    global_max_pr9 = {sc: 0 for sc in ALL_SCHEDS}
    global_max_h6 = {sc: 0 for sc in ALL_SCHEDS}
    global_max_h7 = {sc: 0 for sc in ALL_SCHEDS}
    global_max_h7_t = {sc: 0 for sc in ALL_SCHEDS}
    global_max_q1 = {sc: 0 for sc in ALL_SCHEDS}
    global_timeouts = 0
    global_h7_rat_steps = 0

    # -------------------------------------------------------------------------
    # 0. EXACT `d_max` STRATIFICATION OF SPRINT 67-69 TITANS
    # -------------------------------------------------------------------------
    res67 = json.loads(
        (ROOT / "sprint_67" / "06_strahler3_adversarial_falsifier_siege" / "strahler3_siege_results.json").read_text(
            encoding="utf-8"
        )
    )
    v1_67 = {r["name"]: json.loads(r["term_db"]) for r in res67["rust_siege"]["vector1_cascading_compilation"]}
    titan_depths = {}
    for nm, tm in [
        ("I", I), ("D", D), ("D D (Omega)", app(D, D)),
        ("K", K), ("C2", C2), ("L_OP", L_OP), ("W", W_COM), ("T", T_COM),
        ("K I", app(K, I)), ("K I I", G_KII), ("diffDepthTerm", DIFF_DEPTH),
        ("C2^k(L_OP) I D (k=8)", apps(c2_pow(8, L_OP), I, D)),
        ("FC", c53d.FC), ("EXP", c53d.UT_EXP_LAM), ("UT_S509", c53d.UT_S509),
        ("BUMP_BF_1", b69.BUMP_BF_1), ("BUMP_BF_2", b69.BUMP_BF_2),
        ("CascUTLC_BF(k=1)", v1_67["CascUTLC_BF(k=1)"]),
        ("CascUTLC_BF(k=4)", v1_67["CascUTLC_BF(k=4)"]),
        ("OpenBox2Lam_v1(k=2)", ubp.make_open_box_mlam(2, 2, 2, "I", "D_Fs")),
        ("OpenBox2Lam_v3_BUMP(k=2)", b69.make_open_box_v3(2, 2)),
    ]:
        titan_depths[nm] = {"d_max": pwa.lam_depth(tm), "ast": c53d.ast_size(tm)}
    print("\n[0] Exact d_max stratification of classic combinators & Sprint 67-69 titans:")
    for nm, info in titan_depths.items():
        print(f"  {nm:26s}: d_max={info['d_max']:2d}  ast={info['ast']:3d}")

    # -------------------------------------------------------------------------
    # BATTERY 1: EXHAUSTIVE MINIMAL-WITNESS CENSUS (ALL closed d_max = 2, ast <= 9 + ast = 10 diffDepth)
    # -------------------------------------------------------------------------
    print("\n[BATTERY 1] Exhaustive census of ALL closed d_max = 2 terms (ast <= 9, plus diffDepth ast=10):", flush=True)
    smalls = enumerate_closed_d2(9)
    smalls.append((10, DIFF_DEPTH))
    min_witnesses: Dict[str, Optional[Dict[str, Any]]] = {
        "R_gt2": None,
        "non_psi11": None,
        "non_id00": None,
        "bf_nb_wire_diff": None,
        "cross_depth_delta": None,
    }
    b1_count = 0
    for idx, (sz, tm) in enumerate(smalls):
        s_key = json.dumps(tm, separators=(",", ":"))
        if s_key in seen_json:
            continue
        seen_json.add(s_key)
        b1_count += 1
        r = audit_d2_lockstep(f"small_{sz}_{idx}", tm, max_steps=60, sched="fifo", scan_every=1, max_pcs=200)
        tot_pot_checks += r["pot_checks"]
        tot_pot_viol += r["pot_viol"]
        tot_rat_mm += r["rat_mismatches"]
        tot_lockstep_steps += r["steps"]
        tot_pns += r["pn_total"]
        tot_pn_cross += r["pn_comm_cross"]
        tot_pn_val_diffs += r["pn_val_diffs"]
        tot_pn_sign_flips += r["pn_sign_flips"]
        tot_bf_nb_wire_diffs += r["bf_nb_wire_diffs"]
        tot_non_id00 += r["non_id00"]
        tot_non_psi01 += r["non_psi01"]
        tot_non_psi11 += r["non_psi11"]
        if r["first_r_gt2"] and min_witnesses["R_gt2"] is None:
            min_witnesses["R_gt2"] = {"ast": sz, "term_db": tm, "detail": r["first_r_gt2"]}
        if r["first_non_psi11"] and min_witnesses["non_psi11"] is None:
            min_witnesses["non_psi11"] = {"ast": sz, "term_db": tm, "detail": r["first_non_psi11"]}
        if r["first_non_id00"] and min_witnesses["non_id00"] is None:
            min_witnesses["non_id00"] = {"ast": sz, "term_db": tm, "detail": r["first_non_id00"]}
        if r["first_wire_diff"] and min_witnesses["bf_nb_wire_diff"] is None:
            min_witnesses["bf_nb_wire_diff"] = {"ast": sz, "term_db": tm, "detail": r["first_wire_diff"]}
        if r["first_cross_pn"] and min_witnesses["cross_depth_delta"] is None:
            min_witnesses["cross_depth_delta"] = {"ast": sz, "term_db": tm, "detail": r["first_cross_pn"]}

    print(f"  Audited {b1_count} exhaustive small closed d_max=2 terms (ast <= 9 + diffDepth):")
    for k_nm, winfo in min_witnesses.items():
        print(f"    MIN {k_nm:18s}: {winfo}")

    # -------------------------------------------------------------------------
    # BATTERY 2: CURATED `d_max = 2` TITANS & EXPONENTIAL PIECE-EXPLOSION LADDERS (ALL 4 SCHEDULES!)
    # -------------------------------------------------------------------------
    print("\n[BATTERY 2] Curated d_max = 2 titans, exponential piece ladders (2^{k-1}+3), & 4-schedule H6/H7 audit:", flush=True)
    curated: List[Tuple[str, Any, int, str]] = [
        ("K I", app(K, I), 60, "fifo"),
        ("K I I", G_KII, 60, "fifo"),
        ("T I I", apps(T_COM, I, I), 60, "fifo"),
        ("T I (K I)", G_TKI, 60, "fifo"),
        ("W K I", G_WKI, 60, "fifo"),
        ("K (K I) I I", G_K2, 60, "fifo"),
        ("Downward11_min8", lam(app(lam(app(0, 1)), lam(1))), 60, "fifo"),
        ("diffDepthTerm", DIFF_DEPTH, 60, "fifo"),
        ("C2 C2", app(C2, C2), 100, "fifo"),
        ("C2 C2 C2", apps(C2, C2, C2), 120, "fifo"),
        ("C2 C2 C2 C2", apps(C2, C2, C2, C2), 200, "fifo"),
        ("C2 C2 D", apps(C2, C2, D), 100, "fifo"),
        ("C2 L_OP I", apps(C2, L_OP, I), 100, "fifo"),
        ("D M_LOOP1 (u=400)", app(D, M_LOOP1), 400, "fifo"),
    ]
    for k in range(1, 9):
        curated.append((f"C2^{k}(L_OP) I D", apps(c2_pow(k, L_OP), I, D), 220, "lifo"))
    for k in range(1, 7):
        curated.append((f"C2^{k}(L_OP) D D", apps(c2_pow(k, L_OP), D, D), 220, "lifo"))
    for k in range(1, 7):
        curated.append((f"C2^{k}(L_OP) C2 I", apps(c2_pow(k, L_OP), C2, I), 220, "lifo"))
    for k in (1, 2, 3, 4, 5, 6):
        curated.append((f"C2^{k}(L_OP) (K I I) D", apps(c2_pow(k, L_OP), G_KII, D), 220, "lifo"))
    for k in (2, 4, 6):
        curated.append((f"tm_d2({k})", make_tm_d2(k), 280, "fifo"))
        curated.append((f"casc_d2({k})", make_casc_d2(k), 260, "lifo"))
        curated.append((f"nest_d2({k})", make_nest_d2(k), 260, "lifo"))
        curated.append((f"self_d2({k})", make_self_d2(k), 260, "fifo"))
        curated.append((f"multi_c2_d2({k})", make_multi_c2_d2(k), 260, "lifo"))
        curated.append((f"strad_d2({k})", make_strad_d2(k), 260, "fifo"))

    curated_rows: List[Dict[str, Any]] = []
    for nm, tm, ms, sc in curated:
        seen_json.add(json.dumps(tm, separators=(",", ":")))
        r = audit_d2_lockstep(nm, tm, max_steps=ms, sched=sc, scan_every=8 if ms > 100 else 1, max_pcs=2000)
        sol = audit_solvers_4sched(tm, max_steps=min(ms, 260), scheds=ALL_SCHEDS, verify_rat_steps=80)
        r["solvers_4sched"] = sol
        curated_rows.append(r)

        tot_pot_checks += r["pot_checks"]
        tot_pot_viol += r["pot_viol"]
        tot_rat_mm += r["rat_mismatches"]
        tot_lockstep_steps += r["steps"]
        tot_pns += r["pn_total"]
        tot_pn_cross += r["pn_comm_cross"]
        tot_pn_val_diffs += r["pn_val_diffs"]
        tot_pn_sign_flips += r["pn_sign_flips"]
        tot_bf_nb_wire_diffs += r["bf_nb_wire_diffs"]
        tot_non_id00 += r["non_id00"]
        tot_non_psi01 += r["non_psi01"]
        tot_non_psi11 += r["non_psi11"]
        for s_nm, sd in sol.items():
            global_max_pr9[s_nm] = max(global_max_pr9[s_nm], sd["PR9_Wt"])
            global_max_h6[s_nm] = max(global_max_h6[s_nm], sd["W_h6"])
            global_max_h7[s_nm] = max(global_max_h7[s_nm], sd["W_h7"])
            global_max_h7_t[s_nm] = max(global_max_h7_t[s_nm], sd["W_h7_t"])
            global_max_q1[s_nm] = max(global_max_q1[s_nm], sd["H7_q1"])
            global_h7_rat_steps += sd["rat_ok"]
            if sd["timeout"]:
                global_timeouts += 1

        max_h7_all = max(sd["W_h7"] for sd in sol.values())
        max_h6_all = max(sd["W_h6"] for sd in sol.values())
        max_pr9_all = max(sd["PR9_Wt"] for sd in sol.values())
        print(
            f"  {nm:24s} ast={r['ast']:3d} u={r['steps']:3d} livePcs={r['live_max_pcs']:4d} pnPcs={r['pn_max_pcs']:3d} "
            f"| 00!={r['non_id00']:2d} 11!={r['non_psi11']:2d} wDiff={r['bf_nb_wire_diffs']:3d} pnV={r['pn_val_diffs']:2d} "
            f"| PR9={max_pr9_all:2d} H6={max_h6_all:2d} H7={max_h7_all:2d}",
            flush=True,
        )

    # -------------------------------------------------------------------------
    # BATTERY 3: 360+ RANDOM & EVOLUTIONARY `d_max = 2` CLOSED TERMS
    # -------------------------------------------------------------------------
    print("\n[BATTERY 3] Auditing 360+ random & evolutionary d_max = 2 closed terms (4-schedule H6/H7 on elites + all randoms):", flush=True)
    rng = random.Random(20267007)
    rand_pool: List[Tuple[str, Any]] = []
    # 120 random applicative combinations of d_max=2 atoms
    tries = 0
    while len(rand_pool) < 120 and tries < 2000:
        tries += 1
        tm = rand_app_d2(rng, rng.randint(3, 9))
        if pwa.lam_depth(tm) != 2 or c53d.ast_size(tm) > 120:
            continue
        sk = json.dumps(tm, separators=(",", ":"))
        if sk not in seen_json:
            seen_json.add(sk)
            rand_pool.append((f"rnd_app_{len(rand_pool)}", tm))

    # 120 random syntactic d_max=2 closed ASTs
    tries = 0
    while len(rand_pool) < 240 and tries < 2000:
        tries += 1
        tm = rand_syn_d2(rng, 0, rng.randint(10, 32))
        if pwa.lam_depth(tm) != 2:
            continue
        sk = json.dumps(tm, separators=(",", ":"))
        if sk not in seen_json:
            seen_json.add(sk)
            rand_pool.append((f"rnd_syn_{len(rand_pool)-120}", tm))

    # 130 evolutionary stress-hunters specifically evolving from highest-width / highest-piece parents!
    evo_parents = [
        make_tm_d2(4), make_nest_d2(4), make_self_d2(4),
        apps(c2_pow(4, L_OP), G_KII, D), app(D, M_LOOP1),
    ] + [tm for _, tm in rand_pool[:20]]
    evo_pool: List[Tuple[str, Any]] = []
    tries = 0
    while len(evo_pool) < 130 and tries < 3000:
        tries += 1
        p = rng.choice(evo_parents)
        tm = mutate_d2(rng, p)
        if pwa.lam_depth(tm) != 2 or c53d.ast_size(tm) > 150:
            continue
        sk = json.dumps(tm, separators=(",", ":"))
        if sk not in seen_json:
            seen_json.add(sk)
            evo_pool.append((f"evo_d2_{len(evo_pool)}", tm))

    b3_all = rand_pool + evo_pool
    b3_summary = {
        "count": len(b3_all),
        "terms_with_non_id00": 0,
        "terms_with_non_psi01": 0,
        "terms_with_non_psi11": 0,
        "terms_with_bf_nb_wire_diff": 0,
        "terms_with_pn_val_diff": 0,
        "terms_with_pn_sign_flip": 0,
        "terms_with_cross_pn": 0,
        "terms_with_r_gt2": 0,
        "max_live_pcs": 0,
        "max_pn_pcs": 0,
        "top_solver_stress": [],
    }
    stress_heap: List[Tuple[int, int, str, Any, Dict[str, Any]]] = []

    for idx, (nm, tm) in enumerate(b3_all):
        sc = ALL_SCHEDS[idx % 4]
        r = audit_d2_lockstep(nm, tm, max_steps=80, sched=sc, scan_every=10, max_pcs=400, check_bf_nb_wires=True)
        tot_pot_checks += r["pot_checks"]
        tot_pot_viol += r["pot_viol"]
        tot_rat_mm += r["rat_mismatches"]
        tot_lockstep_steps += r["steps"]
        tot_pns += r["pn_total"]
        tot_pn_cross += r["pn_comm_cross"]
        tot_pn_val_diffs += r["pn_val_diffs"]
        tot_pn_sign_flips += r["pn_sign_flips"]
        tot_bf_nb_wire_diffs += r["bf_nb_wire_diffs"]
        tot_non_id00 += r["non_id00"]
        tot_non_psi01 += r["non_psi01"]
        tot_non_psi11 += r["non_psi11"]

        if r["non_id00"] > 0:
            b3_summary["terms_with_non_id00"] += 1
        if r["non_psi01"] > 0:
            b3_summary["terms_with_non_psi01"] += 1
        if r["non_psi11"] > 0:
            b3_summary["terms_with_non_psi11"] += 1
        if r["bf_nb_wire_diffs"] > 0:
            b3_summary["terms_with_bf_nb_wire_diff"] += 1
        if r["pn_val_diffs"] > 0:
            b3_summary["terms_with_pn_val_diff"] += 1
        if r["pn_sign_flips"] > 0:
            b3_summary["terms_with_pn_sign_flip"] += 1
        if r["pn_comm_cross"] > 0:
            b3_summary["terms_with_cross_pn"] += 1
        if r["r_gt2_hits"] > 0:
            b3_summary["terms_with_r_gt2"] += 1
        if r["live_max_pcs"] > b3_summary["max_live_pcs"]:
            b3_summary["max_live_pcs"] = r["live_max_pcs"]
        if r["pn_max_pcs"] > b3_summary["max_pn_pcs"]:
            b3_summary["max_pn_pcs"] = r["pn_max_pcs"]

        # Run H6 + H7 + PR9 on every Battery 3 term (rotating schedule for speed, all 4 schedules on top 20!)
        sol1 = audit_solvers_4sched(tm, max_steps=110, scheds=(sc,), verify_rat_steps=40)
        sd = sol1[sc]
        global_max_pr9[sc] = max(global_max_pr9[sc], sd["PR9_Wt"])
        global_max_h6[sc] = max(global_max_h6[sc], sd["W_h6"])
        global_max_h7[sc] = max(global_max_h7[sc], sd["W_h7"])
        global_max_h7_t[sc] = max(global_max_h7_t[sc], sd["W_h7_t"])
        global_max_q1[sc] = max(global_max_q1[sc], sd["H7_q1"])
        global_h7_rat_steps += sd["rat_ok"]
        if sd["timeout"]:
            global_timeouts += 1
        score = max(sd["W_h7"], sd["W_h6"], sd["PR9_Wt"]) * 100 + sd["H7_q1"]
        stress_heap.append((score, sd["W_h7"], nm, tm, sd))

    # Re-run ALL 4 schedules for 240 steps on the top 15 Battery-3 stress terms!
    stress_heap.sort(key=lambda x: -x[0])
    for _, _, nm, tm, _ in stress_heap[:15]:
        sol4 = audit_solvers_4sched(tm, max_steps=240, scheds=ALL_SCHEDS, verify_rat_steps=80)
        for s_nm, sd in sol4.items():
            global_max_pr9[s_nm] = max(global_max_pr9[s_nm], sd["PR9_Wt"])
            global_max_h6[s_nm] = max(global_max_h6[s_nm], sd["W_h6"])
            global_max_h7[s_nm] = max(global_max_h7[s_nm], sd["W_h7"])
            global_max_h7_t[s_nm] = max(global_max_h7_t[s_nm], sd["W_h7_t"])
            global_max_q1[s_nm] = max(global_max_q1[s_nm], sd["H7_q1"])
            global_h7_rat_steps += sd["rat_ok"]
            if sd["timeout"]:
                global_timeouts += 1
        b3_summary["top_solver_stress"].append({"name": nm, "ast": c53d.ast_size(tm), "solvers_4sched": sol4})

    wall_s = round(time.perf_counter() - T0, 2)
    total_distinct_terms = len(seen_json)
    assert tot_pot_viol == 0 and tot_rat_mm == 0 and global_timeouts == 0

    results = {
        "status": "ALL_CHECKS_PASSED",
        "wall_seconds": wall_s,
        "total_distinct_d2_terms": total_distinct_terms,
        "battery_counts": {
            "battery1_exhaustive_small": b1_count,
            "battery2_curated_and_ladders": len(curated_rows),
            "battery3_random_and_evo": len(b3_all),
        },
        "totals": {
            "lockstep_bf_nb_steps": tot_lockstep_steps,
            "h7_rat_verified_steps": global_h7_rat_steps,
            "pot_band_checks": tot_pot_checks,
            "pot_band_violations": tot_pot_viol,
            "rationalnet_mismatches": tot_rat_mm,
            "pn_total": tot_pns,
            "pn_comm_cross_depth": tot_pn_cross,
            "pn_bf_nb_val_diffs": tot_pn_val_diffs,
            "pn_bf_nb_sign_flips": tot_pn_sign_flips,
            "bf_nb_wire_diffs": tot_bf_nb_wire_diffs,
            "non_id_00_hits": tot_non_id00,
            "non_psi_01_hits": tot_non_psi01,
            "non_psi_11_hits": tot_non_psi11,
            "timeouts": global_timeouts,
        },
        "solver_maxima_by_schedule": {
            sc: {
                "max_PR9_Wt": global_max_pr9[sc],
                "max_W_h6": global_max_h6[sc],
                "max_W_h7": global_max_h7[sc],
                "max_W_h7_table": global_max_h7_t[sc],
                "max_H7_1q_ops": global_max_q1[sc],
            }
            for sc in ALL_SCHEDS
        },
        "titan_dmax_stratification": titan_depths,
        "exhaustive_minimal_witnesses": min_witnesses,
        "curated_and_ladders": curated_rows,
        "battery3_summary": b3_summary,
    }

    out_path = HERE / "depth2_anatomy_results.json"
    out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")

    print("\n" + "=" * 124)
    print(f"FINAL SUMMARY — STATUS={results['status']} | wall={wall_s}s | distinct d_max=2 terms={total_distinct_terms}")
    print(f"  Lockstep BF+NB steps={tot_lockstep_steps} | H7 RatNet steps={global_h7_rat_steps} | Mismatches={tot_rat_mm}")
    print(f"  PotBandOK checks={tot_pot_checks} | Violations={tot_pot_viol} | Timeouts={global_timeouts}")
    print(f"  PN total={tot_pns} | cross-depth={tot_pn_cross} | BF!=NB val_diffs={tot_pn_val_diffs} | sign_flips={tot_pn_sign_flips}")
    print(f"  Escapes: non_id(0,0)={tot_non_id00} | non_psi(0,1)={tot_non_psi01} | non_psi(1,1)={tot_non_psi11} | BF!=NB wire_diffs={tot_bf_nb_wire_diffs}")
    for sc in ALL_SCHEDS:
        m = results["solver_maxima_by_schedule"][sc]
        print(f"  [{sc:6s}] max_PR9_Wt={m['max_PR9_Wt']:2d} | max_W_h6={m['max_W_h6']:2d} | max_W_h7={m['max_W_h7']:2d} (t={m['max_W_h7_table']:2d}) | max_1q={m['max_H7_1q_ops']:4d}")
    print(f"  Saved: {out_path}")
    print("=" * 124, flush=True)


if __name__ == "__main__":
    main()
