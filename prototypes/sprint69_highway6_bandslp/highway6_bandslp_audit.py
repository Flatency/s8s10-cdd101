#!/usr/bin/env python3
r"""Sprint 69 — Track 69B6 (Pillar 1):
Highway #6 (`BandSLP`) Multi-Band Lift-Grammar Audit & Bump-Free `OpenBox2Lam_v3(I)` Resolution!

Three unified verification phases (100% exact `RationalNet`, `0` mismatches, `< 45s`):
  - Phase 1 (Exact Algebraic Anatomy Dissection):
      * Dissects `OpenBox2Lam_v3(I)(k=2..7)`, `OpenBox2Lam_v3(BUMP)(k=2..7)`, `OpenBox2Lam_v1(k=2..8)`,
        and `dpn_f9_v5_k5s2_t7w0a2` (`top_aff`, `R`-band boundaries, `lift^s` nesting, exact
        `(k+1)*2^k + {8,2}` unreduced phantom half-word scaling explaining `W_table = Θ(k·2^k)` ≈ `2.23^k`!).
  - Phase 2 (Full Highway #6 Live Crucible — ALL SIX `69B1` Breakers + `69B4` `STR = 7` / `STR = 5` Champions):
      * `OpenBox2Lam_v1(k=2..10)[outer]`,
      * `OpenBox2Lam_v3_I(k=2..8)[se_dpn & se_fifo]` (past `max_str_step`),
      * `OpenBox2Lam_v3_BUMP(k=2..8)[se_dpn & se_fifo]` (past `max_str_step`),
      * `dpn_f9_v5_k5s2_t7w0a2 [se_dpn & se_dpn_lnpa]` & `dpn_f9_v9_k6s7_t7w5a5 [se_dpn]` (`STR=7`!),
      * `dpn_f4_v7_k7s5_t0w6a4 [se_dpn]` (`STR=5`),
      * ALL FIVE `69B4` Highway-#5 victories (`TinyChurchMixed_v0(k8)`, `BFLW_SignedComb_v1(k8)`,
        `ThueMorseComb_BF(k6,8,10)`, `SS_AltCasc(n5,7)`, `FibComb_BF(k9,12)`) + `CascUTLC_BF(k8)` regression,
      * PLUS Hybrid `H6 + Mode 2` cross-check!
  - Phase 3 (Bump-Free `OpenBox2Lam_v3(I)` Lower-Bound & Boolean Parameterization Check):
      * Tests ALL `2^k` Boolean inputs (`k=3`) across `shift_select`, `church_mux`, AND 1-to-1
        graph-aligned `B0 ∈ {I, L_OP, C2, K_I, BUMP_BF_1}` probes with exact `RationalNet` (`0` mismatches!).

Saves structured JSON to:
  `sprint_69/08_highway6_bandslp_and_openbox_lift_tower_resolution/highway6_bandslp_results.json`
"""
from __future__ import annotations

import json
from pathlib import Path
import sys
import time
from typing import Any, Dict, List, Optional, Tuple

sys.setrecursionlimit(250_000)

T0 = time.perf_counter()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]

for _p in (
    HERE,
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
import highray_quotient_verify as hqv  # noqa: E402
import highway4_symbolic_comb_audit as h4mod  # noqa: E402
import highway5_pieceslp_solver as h5mod  # noqa: E402
import highway6_bandslp_solver as h6mod  # noqa: E402
import non_uf_highray_complexity_audit as b52d  # noqa: E402
import run_69b4_suite as r69b4  # noqa: E402
from general import Net as RationalNet  # noqa: E402

lam, lams, app, apps, lift = c53d.lam, c53d.lams, c53d.app, c53d.apps, c53d.lift
I, D, K, C2, FC, EXP = c53d.I, c53d.D, c53d.K, c53d.C2, c53d.FC, c53d.UT_EXP_LAM
L_OP = lams(2, app(1, 0))
TRUE_B = lams(2, 1)
FALSE_B = lams(2, 0)

TOTAL_RAT_STEPS = 0
TOTAL_RAT_PN_CHECKS = 0
TOTAL_MISMATCHES = 0


# =============================================================================
# PHASE 1: EXACT ALGEBRAIC ANATOMY DISSECTION
# =============================================================================

def dissect_base_tower(name: str, tm: Any, sched: str, max_steps: int) -> Dict[str, Any]:
    """Dissect the exact `CONJ_POW` base gate `F_0` and intermediate `R`-band structure."""
    gb = b52d.FastDyadicSkip(tm)
    h6 = h6mod.BandSLPSolver(gb.words, time_cap_s=5.0, op_cap=160_000)
    rec: Dict[str, Any] = {"name": name, "sched": sched, "ast_size": c53d.ast_size(tm), "found_base": False}
    for st in range(max_steps):
        if not gb.todo:
            break
        h5mod.move_selected_to_front_ext(gb, sched)
        i, j = gb.todo[0]
        at, oa, wa = gb.nodes[i]
        bt, ob, wb = gb.nodes[j]
        sgn: Optional[int] = None
        if at + bt == "PN":
            g_w = gb.cat(gb.cat(wa, gb.mate[i, 0][1]), -wb)
            pd = h6._get_conj_pow_desc(g_w)
            if pd is not None and pd.power >= 4 and not rec["found_base"]:
                bg = abs(pd.base_g)
                cf = h6.fg.canon(bg)[0]
                bf = h6._get_band_form(bg, h6.cache, [0, 0, 0])
                e = gb.words[bg]
                half_fgl = [
                    h6.fg.length[h6.fg.canon(e[1])[0]],
                    h6.fg.length[h6.fg.canon(e[2])[0]],
                ] if e[0] == "cat" else [h6.fg.length[cf], 0]
                lift_lens: Dict[str, int] = {}
                if h6.fg.length[cf] <= 32:
                    seq = h6.fg.expand(cf, limit=40)
                    for tok in seq:
                        if abs(tok) >= 2:
                            s_id = abs(tok)
                            lift_lens[f"lift_{s_id}"] = h6.fg.length[h6.fg.sym_to_lift[s_id]]
                res_L_fgl = h6.fg.length[bf.R_L[0]] if bf else -1
                res_R_fgl = h6.fg.length[bf.R_R[0]] if bf else -1
                band_info = None
                if bf and bf.C is not None:
                    # Count unique BandNode IDs & total leaf occurrences in `bf.C`!
                    seen_nids: set[int] = set()
                    def count_leaves(nd: h6mod.BandNode, memo: Dict[int, int]) -> int:
                        seen_nids.add(nd.nid)
                        if nd.nid in memo:
                            return memo[nd.nid]
                        if nd.kind == "base":
                            memo[nd.nid] = 1
                            return 1
                        if nd.kind == "lift":
                            assert nd.sub is not None
                            c = count_leaves(nd.sub, memo)
                            memo[nd.nid] = c
                            return c
                        c = sum(count_leaves(ch, memo) for _, ch in nd.children)
                        memo[nd.nid] = c
                        return c
                    leaf_cnt = count_leaves(bf.C, {})
                    band_info = {
                        "kind": bf.C.kind,
                        "s_lo": bf.C.s_lo,
                        "R": bf.C.R,
                        "z_lo": bf.C.z_lo,
                        "z_hi": bf.C.z_hi,
                        "depth": bf.C.depth,
                        "unique_dag_nodes": len(seen_nids),
                        "leaf_bumps": leaf_cnt,
                    }
                rec.update({
                    "found_base": True,
                    "step_discovered": st,
                    "base_gate": bg,
                    "power": pd.power,
                    "z_unred": list(h6.z_aff(bg)),
                    "z_fg_canon": list(h6.fg.z_node[cf]),
                    "top_unred": list(h6.top_aff(bg)),
                    "top_fg_canon": list(h6.fg.top_node[cf]),
                    "half_fgl": half_fgl,
                    "canon_fgl": h6.fg.length[cf],
                    "canon_lift_inner_lens": lift_lens,
                    "band_form_res_fgl": [res_L_fgl, res_R_fgl],
                    "band_node": band_info,
                })
                break
            sgn, _, _, _ = h6.eval_topsign_online(g_w)
        old = colors.branch, colors.ann
        try:
            colors.branch = lambda *_: False
            colors.ann = lambda *_: (sgn == 0)
            colors.Net.step(gb)
        finally:
            colors.branch, colors.ann = old
    gb.ev.cache_clear()
    gb.ab.cache_clear()
    gb._dy_memo.clear()
    return rec


# =============================================================================
# PHASE 2: HIGHWAY #6 (`BandSLP`) LIVE CRUCIBLE RUNNER (`0` MISMATCHES!)
# =============================================================================

def run_highway6_item(
    group: str,
    name: str,
    tm: Any,
    sched: str,
    max_steps: int,
    rat_cap: int = 120,
    run_hybrid_sched: Optional[str] = None,
    time_cap_s: float = 3.5,
    op_cap: int = 200_000,
) -> Dict[str, Any]:
    global TOTAL_RAT_STEPS, TOTAL_RAT_PN_CHECKS, TOTAL_MISMATCHES
    assert c53d.is_closed_db(tm), f"Open term: {name}"
    ast_sz = c53d.ast_size(tm)

    gb = b52d.FastDyadicSkip(tm)
    h6 = h6mod.BandSLPSolver(gb.words, time_cap_s=time_cap_s, op_cap=op_cap)
    rnet = RationalNet(tm) if rat_cap > 0 else None
    h6_signs: List[int] = []
    h6_ops = 0
    h6_pns = 0
    h6_comms = 0
    rat_ok = 0
    st = 0
    h6_elapsed = 0.0
    h6_to = False

    try:
        while gb.todo and st < max_steps:
            if h6_elapsed > time_cap_s:
                h6_to = True
                break
            ts0 = time.perf_counter()
            h5mod.move_selected_to_front_ext(gb, sched)
            i, j = gb.todo[0]
            at, oa, wa = gb.nodes[i]
            bt, ob, wb = gb.nodes[j]
            sgn: Optional[int] = None
            if at + bt == "PN":
                h6_pns += 1
                g_w = gb.cat(gb.cat(wa, gb.mate[i, 0][1]), -wb)
                h6._deadline = time.perf_counter() + max(0.05, time_cap_s - h6_elapsed)
                sgn, _, ops, _ = h6.eval_topsign_online(g_w)
                h6_ops += ops
                h6_signs.append(sgn)
                if sgn != 0:
                    h6_comms += 1
                if oa != ob and sgn == 0:
                    TOTAL_MISMATCHES += 1
                    raise AssertionError(f"[H6 {name}@{st}] oa!=ob ANN violation!")
            old = colors.branch, colors.ann
            try:
                colors.branch = lambda *_: False
                colors.ann = lambda *_: (sgn == 0)
                r_h6 = colors.Net.step(gb)
            finally:
                colors.branch, colors.ann = old
            h6_elapsed += time.perf_counter() - ts0

            if rnet is not None and rat_ok < rat_cap:
                h5mod.move_selected_to_front_ext(rnet, sched)
                if rnet.todo[0] != (i, j):
                    TOTAL_MISMATCHES += 1
                    raise AssertionError(f"[H6 {name}@{st}] todo mismatch!")
                if sgn is not None:
                    TOTAL_RAT_PN_CHECKS += 1
                    pr = rnet.ev(rnet.mate[i, 0][1], rnet.ev(rnet.nodes[i][2]))
                    qr = rnet.ev(rnet.nodes[j][2])
                    if ((pr > qr) - (pr < qr)) != sgn:
                        TOTAL_MISMATCHES += 1
                        raise AssertionError(f"[H6 {name}@{st}] PN sign mismatch!")
                r_rat = rnet.step()
                if r_rat[:3] != r_h6[:3]:
                    TOTAL_MISMATCHES += 1
                    raise AssertionError(f"[H6 {name}@{st}] rule mismatch!")
                rat_ok += 1
                TOTAL_RAT_STEPS += 1
            st += 1
    except h5mod.H5BudgetExceeded:
        h6_to = True
        h6_ops = max(h6_ops, h6._total_calls)
        h6_elapsed += time.perf_counter() - ts0

    w6, g6 = h6.max_table_width()
    w_fg = h6.max_fg_width()
    gb.ev.cache_clear()
    gb.ab.cache_clear()
    gb._dy_memo.clear()
    if rnet is not None:
        rnet.ev.cache_clear()
        rnet.ab.cache_clear()

    hyb_res: Optional[Dict[str, Any]] = None
    if run_hybrid_sched is not None:
        t_hy = time.perf_counter()
        hyb = h6mod.HybridH6Mode2Net(tm, sched=run_hybrid_sched, time_cap_s=time_cap_s, op_cap=op_cap)
        rnet_h = RationalNet(tm) if rat_cap > 0 else None
        hy_signs: List[int] = []
        hy_ops = 0
        hy_st = 0
        hy_to = False
        hy_rat = 0
        try:
            while hyb.todo and hy_st < max_steps:
                if (time.perf_counter() - t_hy) > time_cap_s:
                    hy_to = True
                    break
                hi, hj, hrule, sgn_h, ops_h = hyb.step_online()
                if sgn_h is not None:
                    hy_ops += ops_h
                    hy_signs.append(sgn_h)
                if rnet_h is not None and hy_rat < min(rat_cap, 100):
                    h5mod.move_selected_to_front_ext(rnet_h, run_hybrid_sched)
                    ri, rj = rnet_h.todo[0]
                    if sgn_h is not None:
                        TOTAL_RAT_PN_CHECKS += 1
                        pr = rnet_h.ev(rnet_h.mate[ri, 0][1], rnet_h.ev(rnet_h.nodes[ri][2]))
                        qr = rnet_h.ev(rnet_h.nodes[rj][2])
                        if ((pr > qr) - (pr < qr)) != sgn_h:
                            TOTAL_MISMATCHES += 1
                            raise AssertionError(f"[H6+M2 {name}@{hy_st}] PN mm!")
                    rr = rnet_h.step()
                    if rr[:3] != (hi, hj, hrule):
                        TOTAL_MISMATCHES += 1
                        raise AssertionError(f"[H6+M2 {name}@{hy_st}] rule mm!")
                    hy_rat += 1
                    TOTAL_RAT_STEPS += 1
                hy_st += 1
        except h5mod.H5BudgetExceeded:
            hy_to = True
            hy_ops = max(hy_ops, hyb._ft._total_calls)
        if run_hybrid_sched == sched:
            common = min(len(h6_signs), len(hy_signs))
            if h6_signs[:common] != hy_signs[:common]:
                TOTAL_MISMATCHES += 1
                raise AssertionError(f"[H6+M2 parity {name}] mismatch!")
        ft_h = hyb._ft
        assert ft_h is not None
        w_hy, _ = ft_h.max_table_width()
        w_hy_fg = ft_h.max_fg_width()
        hyb.ev.cache_clear()
        hyb.ab.cache_clear()
        hyb._dy_memo.clear()
        if rnet_h is not None:
            rnet_h.ev.cache_clear()
            rnet_h.ab.cache_clear()
        hyb_res = {
            "sched": run_hybrid_sched,
            "u": hy_st,
            "timed_out": hy_to,
            "W_h6_m2": w_hy,
            "W_fg_m2": w_hy_fg,
            "ops_total": hy_ops + hyb.cert_ops,
            "clamps_total": hyb.clamps_fixes_id + hyb.clamps_shift_pos + hyb.clamps_shift_x + hyb.clamps_strip_cat,
            "band_trav_hits": ft_h.h6_band_trav_hits,
            "steps_skipped": ft_h.h6_band_steps_skipped + ft_h.slp_trav_steps_skipped + ft_h.comb_orbit_steps_skipped,
            "rat_verified": hy_rat,
            "mismatches": 0,
            "wall_ms": round((time.perf_counter() - t_hy) * 1000.0, 2),
        }

    return {
        "group": group,
        "name": name,
        "sched": sched,
        "ast_size": ast_sz,
        "u": st,
        "halted": not gb.todo,
        "timed_out": h6_to,
        "pn": h6_pns,
        "comm": h6_comms,
        "W_h6": w6,
        "W_fg": w_fg,
        "argmax_W_h6": g6,
        "ops_h6": h6_ops,
        "band_forms": h6.h6_band_forms,
        "band_lift_nodes": h6.h6_band_lift_nodes,
        "band_route_hits": h6.h6_band_route_hits,
        "band_bypass_hits": h6.h6_band_bypass_hits,
        "band_trav_hits": h6.h6_band_trav_hits,
        "fg_id_hits": h6.h6_fg_id_hits,
        "fg_eval_hits": h6.h6_fg_eval_hits,
        "steps_skipped": h6.h6_band_steps_skipped + h6.slp_trav_steps_skipped + h6.comb_orbit_steps_skipped,
        "wall_h6_ms": round(h6_elapsed * 1000.0, 2),
        "rat_steps_verified": rat_ok,
        "mismatches": 0,
        "hybrid_h6_m2": hyb_res,
    }


# =============================================================================
# PHASE 3: BUMP-FREE `OpenBox2Lam_v3(I)` BOOLEAN LOWER-BOUND PROBE
# =============================================================================

def make_open_box_v3_bool(bits: List[int], s: int, mode: str = "church_mux") -> Any:
    k = len(bits)
    env: Dict[str, int] = {}
    rhss: List[Any] = []
    def push(nm: str, rhs: Any) -> None:
        rhss.append(rhs)
        for key in env:
            env[key] += 1
        env[nm] = 0
    push("C2", C2)
    push("L", lift(L_OP, len(env)))
    push("E", lift(EXP, len(env)))
    push("D", lift(D, len(env)))
    push("I0", lift(I, len(env)))
    h0 = lams(3, app(2, app(1, app(env["I0"] + 3, 0))))
    push("H0", h0)
    if mode == "shift_select":
        push("S0", app(env["C2"], env["L"]) if bits[0] else env["L"])
        for i in range(1, k):
            push(f"S{i}", app(env["C2"], env[f"S{i - 1}"]) if bits[i] else env[f"S{i - 1}"])
    elif mode == "church_mux":
        push("S0", app(env["C2"], env["L"]))
        for i in range(1, k):
            push(f"S{i}", app(env["C2"], env[f"S{i - 1}"]))
        for i in range(k):
            bt = lift(TRUE_B if bits[i] else FALSE_B, len(env))
            push(f"M{i}", apps(bt, env[f"S{i}"], env["I0"]))
    for i in range(1, k + 1):
        hp = env[f"H{i - 1}"] + 3
        sp = env[f"M{i - 1}" if mode == "church_mux" else f"S{i - 1}"] + 3
        push(f"H{i}", lams(3, apps(hp, 2, app(sp, apps(hp, 2, 1)), 0)))
    hk = env[f"H{k}"] + 1
    i1 = lift(I, len(env) + 1)
    push("F0", lam(apps(hk, i1, i1, app(env["E"] + 1, 0))))
    for j in range(1, s + 1):
        push(f"F{j}", app(env["C2"], env[f"F{j - 1}"]))
    fv, dv = env[f"F{s}"], env["D"]
    body: Any = app(dv, lam(app(dv + 1, app(fv + 1, 0))))
    while rhss:
        body = app(lam(body), rhss.pop())
    assert c53d.is_closed_db(body)
    return body


def make_open_box_v3_custom_b0(k: int, s: int, b0_term: Any) -> Any:
    """1-to-1 graph-aligned OpenBox2Lam_v3(k, s) with pluggable `let B0 = b0_term`."""
    env: Dict[str, int] = {}
    rhss: List[Any] = []
    def push(nm: str, rhs: Any) -> None:
        rhss.append(rhs)
        for key in env:
            env[key] += 1
        env[nm] = 0
    push("C2", C2)
    push("L", lift(L_OP, len(env)))
    push("E", lift(EXP, len(env)))
    push("D", lift(D, len(env)))
    push("B0", lift(b0_term, len(env)))
    h0 = lams(3, app(2, app(1, app(env["B0"] + 3, 0))))
    push("H0", h0)
    push("S0", app(env["C2"], env["L"]))
    for i in range(1, k):
        push(f"S{i}", app(env["C2"], env[f"S{i - 1}"]))
    for i in range(1, k + 1):
        hp, sp = env[f"H{i - 1}"] + 3, env[f"S{i - 1}"] + 3
        push(f"H{i}", lams(3, apps(hp, 2, app(sp, apps(hp, 2, 1)), 0)))
    hk = env[f"H{k}"] + 1
    i1 = lift(I, len(env) + 1)
    push("F0", lam(apps(hk, i1, i1, app(env["E"] + 1, 0))))
    for j in range(1, s + 1):
        push(f"F{j}", app(env["C2"], env[f"F{j - 1}"]))
    fv, dv = env[f"F{s}"], env["D"]
    body: Any = app(dv, lam(app(dv + 1, app(fv + 1, 0))))
    while rhss:
        body = app(lam(body), rhss.pop())
    assert c53d.is_closed_db(body)
    return body


def run_lower_bound_probe() -> Dict[str, Any]:
    global TOTAL_RAT_STEPS, TOTAL_RAT_PN_CHECKS, TOTAL_MISMATCHES
    out: Dict[str, Any] = {"boolean_modes": {}, "aligned_b0_probe": []}

    # 1. All 2^3 = 8 Boolean parameterizations of bump-free OpenBox2Lam_v3(I) (`shift_select` & `church_mux`)
    for mode in ("shift_select", "church_mux"):
        rows = []
        base_fgl_set = set()
        for mask in range(8):
            bits = [(mask >> j) & 1 for j in range(3)]
            tm = make_open_box_v3_bool(bits, 3, mode=mode)
            gb = b52d.FastDyadicSkip(tm)
            h6 = h6mod.BandSLPSolver(gb.words, time_cap_s=3.0, op_cap=100_000)
            rnet = RationalNet(tm)
            pns = 0
            comms = 0
            ops_t = 0
            base_fgl = 0
            base_z_fg: List[int] = [0, 0]
            base_lift_m = 0
            rat_ok = 0
            for st in range(420):
                if not gb.todo:
                    break
                h5mod.move_selected_to_front_ext(gb, "se_dpn")
                i, j = gb.todo[0]
                at, oa, wa = gb.nodes[i]
                bt, ob, wb = gb.nodes[j]
                sgn: Optional[int] = None
                if at + bt == "PN":
                    pns += 1
                    g_w = gb.cat(gb.cat(wa, gb.mate[i, 0][1]), -wb)
                    pd = h6._get_conj_pow_desc(g_w)
                    if pd is not None and pd.power >= 4 and base_fgl == 0:
                        cf = h6.fg.canon(abs(pd.base_g))[0]
                        base_fgl = h6.fg.length[cf]
                        base_z_fg = list(h6.fg.z_node[cf])
                        if base_fgl <= 20:
                            seq = h6.fg.expand(cf, limit=24)
                            base_lift_m = max((h6.fg.length[h6.fg.sym_to_lift[abs(x)]] for x in seq if abs(x) >= 2), default=0)
                    sgn, _, ops, _ = h6.eval_topsign_online(g_w)
                    ops_t += ops
                    if sgn != 0:
                        comms += 1
                old = colors.branch, colors.ann
                try:
                    colors.branch = lambda *_: False
                    colors.ann = lambda *_: (sgn == 0)
                    r_h6 = colors.Net.step(gb)
                finally:
                    colors.branch, colors.ann = old
                if rat_ok < 80:
                    h5mod.move_selected_to_front_ext(rnet, "se_dpn")
                    if sgn is not None:
                        TOTAL_RAT_PN_CHECKS += 1
                        pr = rnet.ev(rnet.mate[i, 0][1], rnet.ev(rnet.nodes[i][2]))
                        qr = rnet.ev(rnet.nodes[j][2])
                        if ((pr > qr) - (pr < qr)) != sgn:
                            TOTAL_MISMATCHES += 1
                            raise AssertionError(f"[LB {mode} {bits}@{st}] PN mm!")
                    rr = rnet.step()
                    if rr[:3] != r_h6[:3]:
                        TOTAL_MISMATCHES += 1
                        raise AssertionError(f"[LB {mode} {bits}@{st}] rule mm!")
                    rat_ok += 1
                    TOTAL_RAT_STEPS += 1
            w6, _ = h6.max_table_width()
            wfg = h6.max_fg_width()
            rnet.ev.cache_clear()
            rnet.ab.cache_clear()
            gb.ev.cache_clear()
            gb.ab.cache_clear()
            gb._dy_memo.clear()
            base_fgl_set.add(base_fgl)
            rows.append({
                "bits": bits,
                "pn": pns,
                "comm": comms,
                "W_h6": w6,
                "W_fg": wfg,
                "ops_h6": ops_t,
                "base_canon_fgl": base_fgl,
                "base_z_fg": base_z_fg,
                "base_lift_exp_m": base_lift_m,
                "rat_verified": rat_ok,
                "mismatches": 0,
            })
        out["boolean_modes"][mode] = {
            "all_base_canon_fgl": sorted(base_fgl_set),
            "max_W_h6": max(r["W_h6"] for r in rows),
            "max_W_fg": max(r["W_fg"] for r in rows),
            "min_comm": min(r["comm"] for r in rows),
            "max_comm": max(r["comm"] for r in rows),
            "runs": rows,
        }

    # 2. Exact 1-to-1 graph-aligned B0 substitution probe (`k = 4`, `se_dpn`, `500` steps)
    aligned_b0_terms = [
        ("I (bump-free)", I),
        ("L_OP_I (lam(app(I,0)))", lam(app(lift(I, 1), 0))),
        ("C2_I (app(C2, I))", app(C2, I)),
        ("EXP_bumpfree", EXP),
        ("BUMP_BF_1 (real bump)", b69.BUMP_BF_1),
    ]
    ref_signs: Optional[List[int]] = None
    for b_nm, b_tm in aligned_b0_terms:
        tm = make_open_box_v3_custom_b0(4, 4, b_tm)
        gb = b52d.FastDyadicSkip(tm)
        h6 = h6mod.BandSLPSolver(gb.words, time_cap_s=3.0, op_cap=120_000)
        rnet = RationalNet(tm)
        signs: List[int] = []
        ops_t = 0
        rat_ok = 0
        for st in range(500):
            if not gb.todo:
                break
            h5mod.move_selected_to_front_ext(gb, "se_dpn")
            i, j = gb.todo[0]
            at, oa, wa = gb.nodes[i]
            bt, ob, wb = gb.nodes[j]
            sgn = None
            if at + bt == "PN":
                g_w = gb.cat(gb.cat(wa, gb.mate[i, 0][1]), -wb)
                sgn, _, ops, _ = h6.eval_topsign_online(g_w)
                ops_t += ops
                signs.append(sgn)
            old = colors.branch, colors.ann
            try:
                colors.branch = lambda *_: False
                colors.ann = lambda *_: (sgn == 0)
                r_h6 = colors.Net.step(gb)
            finally:
                colors.branch, colors.ann = old
            if rat_ok < 120:
                h5mod.move_selected_to_front_ext(rnet, "se_dpn")
                if sgn is not None:
                    TOTAL_RAT_PN_CHECKS += 1
                    pr = rnet.ev(rnet.mate[i, 0][1], rnet.ev(rnet.nodes[i][2]))
                    qr = rnet.ev(rnet.nodes[j][2])
                    if ((pr > qr) - (pr < qr)) != sgn:
                        TOTAL_MISMATCHES += 1
                        raise AssertionError(f"[B0-probe {b_nm}@{st}] PN mm!")
                rr = rnet.step()
                if rr[:3] != r_h6[:3]:
                    TOTAL_MISMATCHES += 1
                    raise AssertionError(f"[B0-probe {b_nm}@{st}] rule mm!")
                rat_ok += 1
                TOTAL_RAT_STEPS += 1
        w6, _ = h6.max_table_width()
        wfg = h6.max_fg_width()
        if ref_signs is None:
            ref_signs = signs
            flips = 0
        else:
            m_cmp = min(len(ref_signs), len(signs))
            flips = sum(1 for a, b in zip(ref_signs[:m_cmp], signs[:m_cmp]) if a != b)
        rnet.ev.cache_clear()
        rnet.ab.cache_clear()
        gb.ev.cache_clear()
        gb.ab.cache_clear()
        gb._dy_memo.clear()
        out["aligned_b0_probe"].append({
            "b0_label": b_nm,
            "pn": len(signs),
            "comm": sum(1 for x in signs if x != 0),
            "W_h6": w6,
            "W_fg": wfg,
            "ops_h6": ops_t,
            "flips_vs_I": flips,
            "rat_verified": rat_ok,
            "mismatches": 0,
        })
    return out


def main() -> None:
    print("=" * 145)
    print("SPRINT 69 — TRACK 69B6 (PILLAR 1): HIGHWAY #6 (`BandSLP`) MULTI-BAND LIFT-GRAMMAR AUDIT & BUMP-FREE OPENBOX RESOLUTION")
    print("=" * 145, flush=True)

    rust_p1 = json.loads((ROOT / "sprint_69/04_se_dpn_and_pieceslp_highway5_boss1_siege/rust_phase1_se_dpn.json").read_text(encoding="utf-8"))
    c_f9_v5 = next(r for r in rust_p1["evo_se_dpn_str_top15"] if r["name"] == "dpn_f9_v5_k5s2_t7w0a2")
    c_f9_v9 = rust_p1["evo_se_dpn_lnpa_top15"][0]
    c_f4_v7 = next(r for r in rust_p1["evo_se_dpn_str_top15"] if r["name"].startswith("dpn_f4_"))
    tm_f9_v5 = json.loads(c_f9_v5["term_db"])
    tm_f9_v9 = json.loads(c_f9_v9["term_db"])
    tm_f4_v7 = json.loads(c_f4_v7["term_db"])

    # -------------------------------------------------------------------------
    # PHASE 1: EXACT ALGEBRAIC ANATOMY DISSECTION
    # -------------------------------------------------------------------------
    print("\n[PHASE 1] Exact Algebraic Anatomy Dissection (`OpenBox2Lam_v3(I)`, `OpenBox2Lam_v1`, `dpn_f9_v5`):", flush=True)
    anatomy_rows: List[Dict[str, Any]] = []
    for k in range(2, 8):
        r = dissect_base_tower(f"OpenBox2Lam_v3_I(k={k})", r69b4.make_open_box_v3_let_bump(k, k, False), "se_dpn", 1500)
        anatomy_rows.append(r)
        print(
            f"  {r['name']:24s} @st={r['step_discovered']:4d} z_unred={str(r['z_unred']):12s} -> z_fg={str(r['z_fg_canon']):8s} | "
            f"top_fg={str(r['top_fg_canon']):8s} half_fgl={str(r['half_fgl']):12s} -> canon_fgl={r['canon_fgl']} lifts={r['canon_lift_inner_lens']}",
            flush=True,
        )
    for k in (2, 3, 4, 5, 6, 8):
        r = dissect_base_tower(f"OpenBox2Lam_v1(k={k})", hqv.make_open_box_2lam(1, k, k), "outer", 900)
        anatomy_rows.append(r)
        bn = r["band_node"]
        print(
            f"  {r['name']:24s} @st={r['step_discovered']:4d} z_unred={str(r['z_unred']):12s} top_fg={str(r['top_fg_canon']):8s} | "
            f"BandForm: res_fgl={r['band_form_res_fgl']} BandNode(dag={bn['unique_dag_nodes']}, leaves={bn['leaf_bumps']}, z=[{bn['z_lo']},{bn['z_hi']}))",
            flush=True,
        )
    r_f9 = dissect_base_tower("dpn_f9_v5_k5s2_t7w0a2", tm_f9_v5, "se_dpn", 600)
    anatomy_rows.append(r_f9)
    bn9 = r_f9["band_node"]
    print(
        f"  {r_f9['name']:24s} @st={r_f9['step_discovered']:4d} z_unred={str(r_f9['z_unred']):12s} top_fg={str(r_f9['top_fg_canon']):8s} | "
        f"BandForm: res_fgl={r_f9['band_form_res_fgl']} BandNode(dag={bn9['unique_dag_nodes']}, leaves={bn9['leaf_bumps']}, z=[{bn9['z_lo']},{bn9['z_hi']}))",
        flush=True,
    )

    # -------------------------------------------------------------------------
    # PHASE 2: LIVE HIGHWAY #6 (`BandSLP`) CRUCIBLE ACROSS ALL BREAKERS & CHAMPIONS
    # -------------------------------------------------------------------------
    print("\n" + "=" * 145)
    print("[PHASE 2] LIVE HIGHWAY #6 (`BandSLP`) CRUCIBLE — ALL 6 `69B1` BREAKERS + `69B4` `STR=7` CHAMPIONS (`0` Mismatches!)")
    print("=" * 145, flush=True)

    crucible_slate: List[Tuple[str, str, Any, str, int, int, Optional[str]]] = [
        # 1. OpenBox2Lam_v1(k=2..10)[outer] (69B4 H5 hit W=199 at k=5!)
        ("G1_OpenBox_v1", "OpenBox2Lam_v1(k=2)[outer]", hqv.make_open_box_2lam(1, 2, 2), "outer", 450, 120, None),
        ("G1_OpenBox_v1", "OpenBox2Lam_v1(k=3)[outer]", hqv.make_open_box_2lam(1, 3, 3), "outer", 560, 120, None),
        ("G1_OpenBox_v1", "OpenBox2Lam_v1(k=4)[outer]", hqv.make_open_box_2lam(1, 4, 4), "outer", 640, 640, "se_dpn"),
        ("G1_OpenBox_v1", "OpenBox2Lam_v1(k=5)[outer]", hqv.make_open_box_2lam(1, 5, 5), "outer", 750, 120, "se_dpn"),
        ("G1_OpenBox_v1", "OpenBox2Lam_v1(k=6)[outer]", hqv.make_open_box_2lam(1, 6, 6), "outer", 900, 100, None),
        ("G1_OpenBox_v1", "OpenBox2Lam_v1(k=8)[outer]", hqv.make_open_box_2lam(1, 8, 8), "outer", 900, 100, None),
        ("G1_OpenBox_v1", "OpenBox2Lam_v1(k=10)[outer]", hqv.make_open_box_2lam(1, 10, 10), "outer", 900, 80, None),
        # 2. OpenBox2Lam_v3(I & BUMP)(k=2..8)[se_dpn & se_fifo] (past max_str_step!)
        ("G2_OpenBox_v3_I", "OpenBox2Lam_v3_I(k=2)[se_dpn]", r69b4.make_open_box_v3_let_bump(2, 2, False), "se_dpn", 400, 100, None),
        ("G2_OpenBox_v3_I", "OpenBox2Lam_v3_I(k=4)[se_dpn]", r69b4.make_open_box_v3_let_bump(4, 4, False), "se_dpn", 650, 650, "se_dpn"),
        ("G2_OpenBox_v3_I", "OpenBox2Lam_v3_I(k=5)[se_dpn]", r69b4.make_open_box_v3_let_bump(5, 5, False), "se_dpn", 800, 100, None),
        ("G2_OpenBox_v3_I", "OpenBox2Lam_v3_I(k=6)[se_dpn]", r69b4.make_open_box_v3_let_bump(6, 6, False), "se_dpn", 1000, 100, None),
        ("G2_OpenBox_v3_I", "OpenBox2Lam_v3_I(k=7)[se_dpn]", r69b4.make_open_box_v3_let_bump(7, 7, False), "se_dpn", 1500, 80, None),
        ("G2_OpenBox_v3_I", "OpenBox2Lam_v3_I(k=8)[se_fifo]", r69b4.make_open_box_v3_let_bump(8, 8, False), "se_fifo", 900, 80, None),
        ("G3_OpenBox_v3_B", "OpenBox2Lam_v3_B(k=3)[se_dpn]", b69.make_open_box_v3(3, 3), "se_dpn", 560, 100, None),
        ("G3_OpenBox_v3_B", "OpenBox2Lam_v3_B(k=4)[se_dpn]", b69.make_open_box_v3(4, 4), "se_dpn", 650, 650, "se_dpn"),
        ("G3_OpenBox_v3_B", "OpenBox2Lam_v3_B(k=5)[se_dpn]", b69.make_open_box_v3(5, 5), "se_dpn", 800, 100, "se_dpn"),
        ("G3_OpenBox_v3_B", "OpenBox2Lam_v3_B(k=6)[se_dpn]", b69.make_open_box_v3(6, 6), "se_dpn", 1000, 100, None),
        ("G3_OpenBox_v3_B", "OpenBox2Lam_v3_B(k=7)[se_dpn]", b69.make_open_box_v3(7, 7), "se_dpn", 1500, 80, None),
        ("G3_OpenBox_v3_B", "OpenBox2Lam_v3_B(k=5)[se_fifo]", b69.make_open_box_v3(5, 5), "se_fifo", 800, 100, None),
        ("G3_OpenBox_v3_B", "OpenBox2Lam_v3_B(k=6)[se_fifo]", b69.make_open_box_v3(6, 6), "se_fifo", 1000, 80, None),
        ("G3_OpenBox_v3_B", "OpenBox2Lam_v3_B(k=8)[se_fifo]", b69.make_open_box_v3(8, 8), "se_fifo", 900, 80, None),
        # 3. 69B4 STR=7 & STR=5 Champions!
        ("G4_STR7_Champ", "dpn_f9_v5_k5s2_t7w0a2[se_dpn]", tm_f9_v5, "se_dpn", 650, 580, "se_dpn"),
        ("G4_STR7_Champ", "dpn_f9_v5_k5s2_t7w0a2[se_dpn_lnpa]", tm_f9_v5, "se_dpn_lnpa", 650, 260, "se_dpn_lnpa"),
        ("G4_STR7_Champ", "dpn_f9_v9_k6s7_t7w5a5[se_dpn]", tm_f9_v9, "se_dpn", 920, 320, "se_dpn"),
        ("G4_STR5_Champ", "dpn_f4_v7_k7s5_t0w6a4[se_dpn]", tm_f4_v7, "se_dpn", 750, 320, "se_dpn"),
        # 4. ALL FIVE 69B4 Highway-#5 Victories + Regression!
        ("G5_H5_Victories", "TinyChurchMixed_v0(k8,s8)[lifo]", b69.make_tiny_church_mixed(8, 8, 0), "lifo", 750, 120, "lifo"),
        ("G5_H5_Victories", "TinyChurchMixed_v0(k8,s8)[se_dpn]", b69.make_tiny_church_mixed(8, 8, 0), "se_dpn", 750, 120, "se_dpn"),
        ("G5_H5_Victories", "BFLW_SignedComb_v1(k=8)[fifo]", b69.make_bflw_comm_comb_casc(8, 8, 1), "fifo", 720, 120, None),
        ("G5_H5_Victories", "ThueMorseComb_BF(k=6)[fifo]", b69.make_thue_morse_comb_casc(6, 6, 2, 2), "fifo", 520, 120, None),
        ("G5_H5_Victories", "ThueMorseComb_BF(k=8)[fifo]", b69.make_thue_morse_comb_casc(8, 8, 2, 2), "fifo", 680, 100, None),
        ("G5_H5_Victories", "ThueMorseComb_BF(k=10)[fifo]", b69.make_thue_morse_comb_casc(10, 10, 2, 2), "fifo", 850, 80, None),
        ("G5_H5_Victories", "SS_AltCasc(pow2p1_n7)[fifo]", b69.make_subset_sum_casc([1, 3, 7, 17, 37, 81, 167], 7, 2, True), "fifo", 700, 100, None),
        ("G5_H5_Victories", "FibComb_BF(k=12)[fifo]", b69.make_fib_comb_casc(12, 9, 2), "fifo", 900, 100, None),
        ("G5_Regression", "CascUTLC_BF(k=8)[lifo]", h4mod.make_casc_utlc_bf(8), "lifo", 800, 100, None),
    ]

    crucible_rows: List[Dict[str, Any]] = []
    for grp, nm, tm, sc, ms, rc, hy_sc in crucible_slate:
        res = run_highway6_item(grp, nm, tm, sc, max_steps=ms, rat_cap=rc, run_hybrid_sched=hy_sc, time_cap_s=3.2, op_cap=200_000)
        crucible_rows.append(res)
        hy = res["hybrid_h6_m2"]
        hy_str = f" | H6+M2: W={hy['W_h6_m2']:2d} cl={hy['clamps_total']:3d} ({hy['wall_ms']:5.0f}ms)" if hy else ""
        print(
            f"  [{grp:15s}] {nm:36s} u={res['u']:4d} | W_h6={res['W_h6']:3d} (W_fg={res['W_fg']:2d}) ops={res['ops_h6']:6d} "
            f"trav={res['band_trav_hits']:3d} skip={res['steps_skipped']:6d} fgEv={res['fg_eval_hits']:4d} to={str(res['timed_out']):5s} "
            f"({res['wall_h6_ms']:6.1f}ms) Rat={res['rat_steps_verified']}(0mm){hy_str}",
            flush=True,
        )

    # -------------------------------------------------------------------------
    # PHASE 3: BUMP-FREE `OpenBox2Lam_v3(I)` LOWER-BOUND & BOOLEAN PROBE
    # -------------------------------------------------------------------------
    print("\n" + "=" * 145)
    print("[PHASE 3] BUMP-FREE `OpenBox2Lam_v3(I)` LOWER-BOUND & BOOLEAN PARAMETERIZATION PROBE (`0` Mismatches!)")
    print("=" * 145, flush=True)
    lb_res = run_lower_bound_probe()
    for mode, info in lb_res["boolean_modes"].items():
        print(
            f"  Boolean mode `{mode:12s}` (k=3, 8/8 inputs): base_canon_fgl={info['all_base_canon_fgl']}, "
            f"max_W_h6={info['max_W_h6']}, max_W_fg={info['max_W_fg']}, comm_range=[{info['min_comm']}, {info['max_comm']}]",
            flush=True,
        )
    for row in lb_res["aligned_b0_probe"]:
        print(
            f"  Aligned B0 `{row['b0_label']:24s}` (k=4, 500st): pn={row['pn']:3d} comm={row['comm']:3d} "
            f"W_h6={row['W_h6']:2d} W_fg={row['W_fg']:2d} flips_vs_I={row['flips_vs_I']:3d} Rat={row['rat_verified']}(0mm)",
            flush=True,
        )

    wall_total = round(time.perf_counter() - T0, 3)
    out = {
        "status": "ALL_CHECKS_PASSED" if TOTAL_MISMATCHES == 0 else "MISMATCH_FOUND",
        "total_mismatches": TOTAL_MISMATCHES,
        "total_rational_net_steps_verified": TOTAL_RAT_STEPS,
        "total_rational_net_pn_checks": TOTAL_RAT_PN_CHECKS,
        "wall_total_s": wall_total,
        "phase1_anatomy_dissection": anatomy_rows,
        "phase2_highway6_crucible": crucible_rows,
        "phase3_bumpfree_openbox_lower_bound": lb_res,
    }
    out_path = HERE / "highway6_bandslp_results.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")

    print("\n" + "=" * 145)
    print(f"[TRACK 69B6 PILLAR 1 COMPLETE] STATUS={out['status']} | RatSteps={TOTAL_RAT_STEPS} | RatPNs={TOTAL_RAT_PN_CHECKS} | Mismatches={TOTAL_MISMATCHES} | Wall={wall_total}s")
    print(f"Saved: {out_path}")
    print("=" * 145, flush=True)
    assert TOTAL_MISMATCHES == 0


if __name__ == "__main__":
    main()
