#!/usr/bin/env python3
"""Sprint 19 Track 19B — Experiments 1 & 2:
Symbolic Affine-Interval Macros + Online `contractPol` on AG98 (`Proto 6.1`) & Pure-F+ (`LS10`),
with 4-way Cold-Miss Autopsy and Exact Asymptotic Scaling Fits.
"""
from __future__ import annotations

import json
import math
import os
import sys
import time
from typing import Any, Dict, List, Optional, Tuple

THIS_DIR = os.path.dirname(os.path.abspath(__file__))
if THIS_DIR not in sys.path:
    sys.path.insert(0, THIS_DIR)

from symbolic_interval_tarjan import (  # noqa: E402
    SymIntLSEval,
    SymIntProto61Eval,
    make_ag98_net,
    make_ls10_net,
)
import proto61_s8s10 as p61  # noqa: E402
import ls10_fused_proto as ls10  # noqa: E402
import single_owner_balance as sob  # noqa: E402
from lambda_term import App, Term, church  # noqa: E402
from run_proto61_frozen_suite import (  # noqa: E402
    EVO_1034,
    make_G_L,
    make_dist_k,
    make_sq_alt_f0f1,
    make_unsafe_ls_btree_v1,
)
from run_srt_suite import load_test_file, parse_blc, to_blc  # noqa: E402


def make_church_tower(k: int) -> Term:
    cur = church(2)
    for _ in range(k - 1):
        cur = App(cur, church(2))
    return cur


def fit_log_linear(xs: List[float], ys: List[float]) -> Dict[str, float]:
    """Fit `y = a + b * log2(x)` via least squares."""
    if len(xs) < 2:
        return {"a": 0.0, "b": 0.0, "r2": 0.0}
    lx = [math.log2(x) for x in xs]
    mx = sum(lx) / len(lx)
    my = sum(ys) / len(ys)
    sxx = sum((v - mx) ** 2 for v in lx)
    sxy = sum((u - mx) * (v - my) for u, v in zip(lx, ys))
    b = sxy / sxx if sxx > 0 else 0.0
    a = my - b * mx
    ss_tot = sum((v - my) ** 2 for v in ys)
    ss_res = sum((v - (a + b * u)) ** 2 for u, v in zip(lx, ys))
    r2 = 1.0 - (ss_res / ss_tot) if ss_tot > 0 else 1.0
    return {"a": round(a, 4), "b": round(b, 4), "r2": round(r2, 5)}


def fit_power_law(xs: List[float], ys: List[float]) -> Dict[str, float]:
    """Fit `log(y) = c + alpha * log(x)` via least squares."""
    if len(xs) < 2 or any(x <= 0 or y <= 0 for x, y in zip(xs, ys)):
        return {"alpha": 0.0, "r2": 0.0}
    lx = [math.log(x) for x in xs]
    ly = [math.log(y) for y in ys]
    mx = sum(lx) / len(lx)
    my = sum(ly) / len(ly)
    sxx = sum((v - mx) ** 2 for v in lx)
    sxy = sum((u - mx) * (v - my) for u, v in zip(lx, ly))
    alpha = sxy / sxx if sxx > 0 else 0.0
    c = my - alpha * mx
    ss_tot = sum((v - my) ** 2 for v in ly)
    ss_res = sum((v - (c + alpha * u)) ** 2 for u, v in zip(lx, ly))
    r2 = 1.0 - (ss_res / ss_tot) if ss_tot > 0 else 1.0
    return {"alpha": round(alpha, 4), "r2": round(r2, 5)}


def run_ag98_case(
    term: Term,
    max_steps: int,
    schedule: str = "fifo",
    enable_fast: bool = True,
    balance_mode: str = "single_owner",
    mode: str = "base",
    diagnostic: bool = False,
) -> Dict[str, Any]:
    """Run one AG98 configuration:
      `base`: frozen `Proto61RopeEval`
      `symint`: Symbolic Affine-Interval Macros only
      `cpol`: Concrete slots + online `contractPol`
      `symint_cpol`: Symbolic Affine-Interval Macros + online `contractPol`
    """
    use_base = (mode == "base")
    iv_on = mode in ("symint", "symint_cpol")
    cpol_on = mode in ("cpol", "symint_cpol")
    t0 = time.perf_counter()
    net = make_ag98_net(
        balance_mode=balance_mode,
        enable_fast=enable_fast,
        enable_intervals=iv_on,
        enable_contract_pol=cpol_on,
        tarjan_mode="none",
        diagnostic=diagnostic,
        use_baseline_eval=use_base,
    )
    net.compile_term(term, placement="allAPP", root_demand="nfrc")
    st = net.run(schedule=schedule, max_steps=max_steps)
    wall = time.perf_counter() - t0
    ev = net.evaluator
    rec: Dict[str, Any] = {
        "u": st.u_commits,
        "halted": st.halted,
        "beta": st.beta_commits,
        "dup_ann": st.dup_ann,
        "dup_comm": st.dup_comm,
        "eval_commits": st.eval_commits,
        "strict_ram_ops": st.strict_ram_ops,
        "ram_per_u": round(st.strict_ram_ops / max(1, st.u_commits), 3),
        "eval_trie_ops": st.eval_trie_ops,
        "bit_slp_ops": st.bit_slp_ops,
        "rope_ops": st.rope_ops,
        "shift_ops": st.shift_ops,
        "a3p_evals": ev.total_evals,
        "a3p_calls": ev.total_calls,
        "calls_per_u": round(ev.total_calls / max(1, st.u_commits), 3),
        "a3p_hits": ev.total_hits,
        "a3p_skips": ev.total_skips,
        "mEval": ev.max_single_eval_calls,
        "total_leaves": ev.total_leaves,
        "max_pop_len": ev.max_pop_len,
        "max_depth": net.rope_ops.max_depth_seen,
        "wall_s": round(wall, 3),
    }
    if not use_base:
        assert isinstance(ev, SymIntProto61Eval)
        rec.update({
            "iv_hits": ev.interval_hits,
            "iv_wide_hits": ev.interval_wide_hits,
            "iv_gen_hits": ev.interval_gen_hits,
            "iv_inserts": ev.interval_inserts,
            "iv_wide_inserts": ev.interval_wide_inserts,
            "iv_coalesces": ev.interval_coalesces,
            "max_iv_per_node": ev.max_intervals_per_node,
            "z_hits": ev.z_trie_hits,
            "z_inserts": ev.z_trie_inserts,
            "cpol_merges": ev.contract_pol_merges,
            "cpol_collapses": ev.contract_pol_collapses,
            "cpol_promotions": ev.contract_pol_promotions,
        })
        if diagnostic:
            rec["autopsy"] = {
                "total_misses": ev.total_misses,
                "first_visit_node": ev.miss_first_visit_node,
                "new_slot_gap": ev.miss_new_slot_gap,
                "new_slot_active": ev.miss_new_slot_active,
                "same_slot_new_pop": ev.miss_same_slot_new_pop,
                "max_finite_iv_width": ev._diag_max_interval_width,
            }
    net.clear_net()
    return rec


def run_ls10_case(
    term: Term,
    max_steps: int,
    schedule: str = "fifo",
    enable_fast: bool = True,
    mode: str = "base",
    diagnostic: bool = False,
) -> Dict[str, Any]:
    use_base = (mode == "base")
    iv_on = mode in ("symint", "symint_cpol")
    cpol_on = mode in ("cpol", "symint_cpol")
    t0 = time.perf_counter()
    net = make_ls10_net(
        enable_fast=enable_fast,
        enable_dag_safe_avl=True,
        enable_intervals=iv_on,
        enable_contract_pol=cpol_on,
        diagnostic=diagnostic,
        use_baseline_eval=use_base,
    )
    net.compile_term(term, placement="allAPP", root_demand="nfrc")
    st = net.run(schedule=schedule, max_steps=max_steps)
    wall = time.perf_counter() - t0
    ev = net.evaluator
    rec: Dict[str, Any] = {
        "u": st.u_commits,
        "halted": st.halted,
        "beta": st.beta_commits,
        "dup_ann": st.dup_ann,
        "dup_comm": st.dup_comm,
        "eval_commits": st.eval_commits,
        "strict_ram_ops": st.strict_ram_ops,
        "ram_per_u": round(st.strict_ram_ops / max(1, st.u_commits), 3),
        "eval_trie_ops": st.eval_trie_ops,
        "bit_slp_ops": st.bit_slp_ops,
        "rope_ops": st.rope_ops,
        "shift_ops": st.shift_ops,
        "a3p_evals": ev.total_evals,
        "a3p_calls": ev.total_calls,
        "calls_per_u": round(ev.total_calls / max(1, st.u_commits), 3),
        "a3p_hits": ev.total_hits,
        "a3p_skips": ev.total_skips,
        "mEval": ev.max_single_eval_calls,
        "total_leaves": ev.total_leaves,
        "max_pop_len": ev.max_pop_len,
        "wall_s": round(wall, 3),
    }
    if not use_base:
        assert isinstance(ev, SymIntLSEval)
        rec.update({
            "iv_hits": ev.interval_hits,
            "iv_wide_hits": ev.interval_wide_hits,
            "iv_gen_hits": ev.interval_gen_hits,
            "iv_inserts": ev.interval_inserts,
            "iv_wide_inserts": ev.interval_wide_inserts,
            "iv_coalesces": ev.interval_coalesces,
            "max_iv_per_node": ev.max_intervals_per_node,
            "z_hits": ev.z_trie_hits,
            "z_inserts": ev.z_trie_inserts,
            "cpol_merges": ev.contract_pol_merges,
            "cpol_collapses": ev.contract_pol_collapses,
            "cpol_promotions": ev.contract_pol_promotions,
        })
        if diagnostic:
            rec["autopsy"] = {
                "total_misses": ev.total_misses,
                "first_visit_node": ev.miss_first_visit_node,
                "new_slot_gap": ev.miss_new_slot_gap,
                "new_slot_active": ev.miss_new_slot_active,
                "same_slot_new_pop": ev.miss_same_slot_new_pop,
                "max_finite_iv_width": ev._diag_max_interval_width,
            }
    return rec


def _assert_lockstep(a: Dict[str, Any], b: Dict[str, Any], label: str) -> None:
    sa = (a["u"], a["halted"], a["beta"], a["dup_ann"], a["dup_comm"])
    sb = (b["u"], b["halted"], b["beta"], b["dup_ann"], b["dup_comm"])
    assert sa == sb, f"Lockstep mismatch on {label}: {sa} vs {sb}"


# =============================================================================
# Exp 1A: `evo_1034` Scaling (u = 5k, 10k, 25k, 50k, 100k, 200k)
# =============================================================================

def run_exp_1a_evo1034() -> Dict[str, Any]:
    print("\n=== EXP 1A: evo_1034 SCALING (AG98 u=5k..200k & Pure-F+ LS10 u=5k..100k) ===", flush=True)
    ag_us = [5_000, 10_000, 25_000, 50_000, 100_000, 200_000]
    ag_rows: Dict[str, Any] = {}
    for u_lim in ag_us:
        modes = ["base", "symint", "cpol", "symint_cpol"] if u_lim <= 100_000 else ["base", "symint_cpol"]
        row: Dict[str, Any] = {}
        for m in modes:
            row[m] = run_ag98_case(EVO_1034, u_lim, mode=m, diagnostic=(m == "symint_cpol"))
            if m != "base":
                _assert_lockstep(row["base"], row[m], f"AG98 evo_1034 u={u_lim} {m}")
        ag_rows[str(u_lim)] = row
        b, sc = row["base"], row["symint_cpol"]
        aut = sc.get("autopsy", {})
        print(
            f"  [AG98 evo_1034 u={u_lim:>7d}] base={b['ram_per_u']:>6.2f}/u (calls={b['a3p_calls']:>8d}) | "
            f"symint+cpol={sc['ram_per_u']:>6.2f}/u (calls={sc['a3p_calls']:>8d}, "
            f"ratio={sc['strict_ram_ops']/b['strict_ram_ops']:.4f}x) | "
            f"iv_hits={sc['iv_hits']} (wide={sc['iv_wide_hits']}, gen={sc['iv_gen_hits']}) "
            f"cpol_m={sc['cpol_merges']} | "
            f"miss_autopsy(1st={aut.get('first_visit_node',0)}, gap={aut.get('new_slot_gap',0)}, "
            f"act={aut.get('new_slot_active',0)}, pop={aut.get('same_slot_new_pop',0)})",
            flush=True,
        )

    ls_us = [5_000, 10_000, 25_000, 50_000, 100_000]
    ls_rows: Dict[str, Any] = {}
    for u_lim in ls_us:
        row = {}
        for m in ("base", "symint", "cpol", "symint_cpol"):
            row[m] = run_ls10_case(EVO_1034, u_lim, enable_fast=True, mode=m, diagnostic=(m == "symint_cpol"))
            if m != "base":
                _assert_lockstep(row["base"], row[m], f"LS10 evo_1034 u={u_lim} {m}")
        ls_rows[str(u_lim)] = row
        b, sc = row["base"], row["symint_cpol"]
        aut = sc.get("autopsy", {})
        print(
            f"  [LS10 evo_1034 u={u_lim:>7d}] base={b['ram_per_u']:>6.2f}/u (calls={b['a3p_calls']:>8d}) | "
            f"symint+cpol={sc['ram_per_u']:>6.2f}/u (calls={sc['a3p_calls']:>8d}, "
            f"ratio={sc['strict_ram_ops']/b['strict_ram_ops']:.4f}x) | "
            f"iv_hits={sc['iv_hits']} (wide={sc['iv_wide_hits']}, gen={sc['iv_gen_hits']}) "
            f"cpol_m={sc['cpol_merges']} | "
            f"miss_autopsy(1st={aut.get('first_visit_node',0)}, gap={aut.get('new_slot_gap',0)}, "
            f"act={aut.get('new_slot_active',0)}, pop={aut.get('same_slot_new_pop',0)})",
            flush=True,
        )

    # Also LS10 Fast=False at 25k to see Pure-Heavy behavior!
    ls_ph = {}
    for m in ("base", "symint", "cpol", "symint_cpol"):
        ls_ph[m] = run_ls10_case(EVO_1034, 25_000, enable_fast=False, mode=m, diagnostic=(m == "symint_cpol"))
        if m != "base":
            _assert_lockstep(ls_ph["base"], ls_ph[m], f"LS10_PH evo_1034 u=25k {m}")
    print(
        f"  [LS10 PH 25k ] base={ls_ph['base']['ram_per_u']:.2f}/u | "
        f"symint+cpol={ls_ph['symint_cpol']['ram_per_u']:.2f}/u "
        f"(ratio={ls_ph['symint_cpol']['strict_ram_ops']/ls_ph['base']['strict_ram_ops']:.4f}x) "
        f"iv_hits={ls_ph['symint_cpol']['iv_hits']} (gen={ls_ph['symint_cpol']['iv_gen_hits']}) "
        f"cpol_m={ls_ph['symint_cpol']['cpol_merges']}",
        flush=True,
    )

    fits = {
        "ag98_base_loglin": fit_log_linear([float(u) for u in ag_us], [ag_rows[str(u)]["base"]["ram_per_u"] for u in ag_us]),
        "ag98_symint_cpol_loglin": fit_log_linear([float(u) for u in ag_us], [ag_rows[str(u)]["symint_cpol"]["ram_per_u"] for u in ag_us]),
        "ag98_base_calls_loglin": fit_log_linear([float(u) for u in ag_us], [ag_rows[str(u)]["base"]["calls_per_u"] for u in ag_us]),
        "ag98_symint_cpol_calls_loglin": fit_log_linear([float(u) for u in ag_us], [ag_rows[str(u)]["symint_cpol"]["calls_per_u"] for u in ag_us]),
        "ls10_base_loglin": fit_log_linear([float(u) for u in ls_us], [ls_rows[str(u)]["base"]["ram_per_u"] for u in ls_us]),
        "ls10_symint_cpol_loglin": fit_log_linear([float(u) for u in ls_us], [ls_rows[str(u)]["symint_cpol"]["ram_per_u"] for u in ls_us]),
    }
    print(f"  [FITS] AG98 RAM/u vs log2(u): base={fits['ag98_base_loglin']} | symint+cpol={fits['ag98_symint_cpol_loglin']}", flush=True)
    print(f"  [FITS] LS10 RAM/u vs log2(u): base={fits['ls10_base_loglin']} | symint+cpol={fits['ls10_symint_cpol_loglin']}", flush=True)
    return {"ag98": ag_rows, "ls10": ls_rows, "ls10_ph_25k": ls_ph, "fits": fits}


# =============================================================================
# Exp 1B: `unsafe_LS_btree_v1(k = 8..40)` Scaling (AG98 & Pure-F+ LS10)
# =============================================================================

def run_exp_1b_unsafe_ls_btree() -> Dict[str, Any]:
    print("\n=== EXP 1B: unsafe_LS_btree_v1(k = 8..40) SCALING (AG98 & PURE-F+ LS10) ===", flush=True)
    ks = [8, 12, 16, 20, 24, 28, 32, 36, 40]
    ag_rows: Dict[str, Any] = {}
    ls_rows: Dict[str, Any] = {}

    for k in ks:
        t = make_unsafe_ls_btree_v1(k)
        ar: Dict[str, Any] = {}
        for m in ("base", "symint", "cpol", "symint_cpol"):
            ar[m] = run_ag98_case(t, 100_000, mode=m, diagnostic=(m == "symint_cpol"))
            if m != "base":
                _assert_lockstep(ar["base"], ar[m], f"AG98 btree({k}) {m}")
        ag_rows[str(k)] = ar

        lr: Dict[str, Any] = {}
        for m in ("base", "symint", "cpol", "symint_cpol"):
            lr[m] = run_ls10_case(t, 100_000, enable_fast=True, mode=m, diagnostic=(m == "symint_cpol"))
            if m != "base":
                _assert_lockstep(lr["base"], lr[m], f"LS10 btree({k}) {m}")
        ls_rows[str(k)] = lr

        ab, asc = ar["base"], ar["symint_cpol"]
        lb, lsc = lr["base"], lr["symint_cpol"]
        a_aut = asc["autopsy"]
        print(
            f"  k={k:>2d} (u={ab['u']:>4d}) | AG98: base={ab['ram_per_u']:>6.2f}/u -> sc={asc['ram_per_u']:>6.2f}/u "
            f"({asc['strict_ram_ops']/ab['strict_ram_ops']:.3f}x, calls {ab['a3p_calls']}->{asc['a3p_calls']}, "
            f"iv_gen={asc['iv_gen_hits']}, cpol={asc['cpol_merges']}, aut=1st:{a_aut['first_visit_node']}/g:{a_aut['new_slot_gap']}/a:{a_aut['new_slot_active']}/p:{a_aut['same_slot_new_pop']}) | "
            f"LS10: base={lb['ram_per_u']:>6.2f}/u -> sc={lsc['ram_per_u']:>6.2f}/u ({lsc['strict_ram_ops']/lb['strict_ram_ops']:.3f}x, iv_gen={lsc['iv_gen_hits']})",
            flush=True,
        )

    ag_us = [float(ag_rows[str(k)]["base"]["u"]) for k in ks]
    ls_us = [float(ls_rows[str(k)]["base"]["u"]) for k in ks]
    fits = {
        "ag98_base_ram_exp": fit_power_law(ag_us, [float(ag_rows[str(k)]["base"]["strict_ram_ops"]) for k in ks]),
        "ag98_sc_ram_exp": fit_power_law(ag_us, [float(ag_rows[str(k)]["symint_cpol"]["strict_ram_ops"]) for k in ks]),
        "ag98_base_calls_exp": fit_power_law(ag_us, [float(ag_rows[str(k)]["base"]["a3p_calls"]) for k in ks]),
        "ag98_sc_calls_exp": fit_power_law(ag_us, [float(ag_rows[str(k)]["symint_cpol"]["a3p_calls"]) for k in ks]),
        "ls10_base_ram_exp": fit_power_law(ls_us, [float(ls_rows[str(k)]["base"]["strict_ram_ops"]) for k in ks]),
        "ls10_sc_ram_exp": fit_power_law(ls_us, [float(ls_rows[str(k)]["symint_cpol"]["strict_ram_ops"]) for k in ks]),
        "ls10_base_calls_exp": fit_power_law(ls_us, [float(ls_rows[str(k)]["base"]["a3p_calls"]) for k in ks]),
        "ls10_sc_calls_exp": fit_power_law(ls_us, [float(ls_rows[str(k)]["symint_cpol"]["a3p_calls"]) for k in ks]),
    }
    print(f"  [EXPONENTS] AG98 RAM: base={fits['ag98_base_ram_exp']} -> sc={fits['ag98_sc_ram_exp']} | calls: base={fits['ag98_base_calls_exp']} -> sc={fits['ag98_sc_calls_exp']}", flush=True)
    print(f"  [EXPONENTS] LS10 RAM: base={fits['ls10_base_ram_exp']} -> sc={fits['ls10_sc_ram_exp']} | calls: base={fits['ls10_base_calls_exp']} -> sc={fits['ls10_sc_calls_exp']}", flush=True)
    return {"ag98": ag_rows, "ls10": ls_rows, "fits": fits}


# =============================================================================
# Exp 1C: `dist_1..12`, `G_15`, `C2^5`, `L_C2^6_lifo`, `SqAltF0F1(2..4)`
# =============================================================================

def run_exp_1c_killers() -> Dict[str, Any]:
    print("\n=== EXP 1C: FULL KILLER MATRIX (dist_1..12, G_15, C2^5, L_C2^6_lifo, SqAltF0F1) ===", flush=True)
    specs: List[Tuple[str, Term, str, int, bool]] = [
        # (name, term, sched, max_steps, fast)
        ("dist_1_FastT",      make_dist_k(1),         "fifo", 20_000, True),
        ("dist_2_FastT",      make_dist_k(2),         "fifo", 20_000, True),
        ("dist_4_FastT",      make_dist_k(4),         "fifo", 20_000, True),
        ("dist_8_FastT",      make_dist_k(8),         "fifo", 20_000, True),
        ("dist_12_FastT",     make_dist_k(12),        "fifo", 20_000, True),
        ("dist_1_FastF",      make_dist_k(1),         "fifo", 20_000, False),
        ("dist_4_FastF",      make_dist_k(4),         "fifo", 20_000, False),
        ("dist_8_FastF",      make_dist_k(8),         "fifo", 20_000, False),
        ("dist_12_FastF",     make_dist_k(12),        "fifo", 20_000, False),
        ("G_15_15k_FastT",    make_G_L(15),           "fifo", 15_000, True),
        ("G_15_15k_FastF",    make_G_L(15),           "fifo", 15_000, False),
        ("C2^5_fifo",         make_church_tower(5),   "fifo", 20_000, True),
        ("C2^5_lifo",         make_church_tower(5),   "lifo", 20_000, True),
        ("L_C2^6_lifo_15k",   make_church_tower(6),   "lifo", 15_000, True),
        ("L_C2^6_lifo_PH",    make_church_tower(6),   "lifo", 15_000, False),
        ("SqAltF0F1_d2_FastT", make_sq_alt_f0f1(2),   "fifo", 20_000, True),
        ("SqAltF0F1_d3_FastT", make_sq_alt_f0f1(3),   "fifo", 20_000, True),
        ("SqAltF0F1_d4_FastT", make_sq_alt_f0f1(4),   "fifo", 20_000, True),
        ("SqAltF0F1_d3_FastF", make_sq_alt_f0f1(3),   "fifo", 20_000, False),
        ("SqAltF0F1_d4_FastF", make_sq_alt_f0f1(4),   "fifo", 20_000, False),
    ]
    out: Dict[str, Any] = {}
    for name, term, sched, ms, fast in specs:
        ag_b = run_ag98_case(term, ms, schedule=sched, enable_fast=fast, mode="base")
        ag_sc = run_ag98_case(term, ms, schedule=sched, enable_fast=fast, mode="symint_cpol", diagnostic=True)
        ag_cp = run_ag98_case(term, ms, schedule=sched, enable_fast=fast, mode="cpol")
        _assert_lockstep(ag_b, ag_sc, f"AG98 {name} symint_cpol")
        _assert_lockstep(ag_b, ag_cp, f"AG98 {name} cpol")

        ls_b = run_ls10_case(term, ms, schedule=sched, enable_fast=fast, mode="base")
        ls_sc = run_ls10_case(term, ms, schedule=sched, enable_fast=fast, mode="symint_cpol", diagnostic=True)
        ls_cp = run_ls10_case(term, ms, schedule=sched, enable_fast=fast, mode="cpol")
        _assert_lockstep(ls_b, ls_sc, f"LS10 {name} symint_cpol")
        _assert_lockstep(ls_b, ls_cp, f"LS10 {name} cpol")

        out[name] = {
            "ag98": {"base": ag_b, "cpol": ag_cp, "symint_cpol": ag_sc},
            "ls10": {"base": ls_b, "cpol": ls_cp, "symint_cpol": ls_sc},
        }
        print(
            f"  {name:<19s} | AG98: {ag_b['ram_per_u']:>6.2f}->{ag_sc['ram_per_u']:>6.2f}/u "
            f"({ag_sc['strict_ram_ops']/max(1,ag_b['strict_ram_ops']):.3f}x, iv_gen={ag_sc['iv_gen_hits']:>5d}, cpol={ag_sc['cpol_merges']:>3d}) | "
            f"LS10: {ls_b['ram_per_u']:>6.2f}->{ls_sc['ram_per_u']:>6.2f}/u "
            f"({ls_sc['strict_ram_ops']/max(1,ls_b['strict_ram_ops']):.3f}x, iv_gen={ls_sc['iv_gen_hits']:>5d}, cpol={ls_sc['cpol_merges']:>3d})",
            flush=True,
        )
    return out


# =============================================================================
# Exp 1D: Hard SRT Tests (`#874`, `#987`, `#989`, `#1167`, `#1192`, `#1074`, `#1162`)
# =============================================================================

def run_exp_1d_srt_hard() -> Dict[str, Any]:
    print("\n=== EXP 1D: HARD STRONG-REDUCTION-TESTS (DemandWalk, AG98) ===", flush=True)
    repo = sob.resolve_srt_repo()
    tests_dir = repo / "tests"
    srt_specs = [
        (874, 60_000, 12.0),
        (987, 25_000, 10.0),
        (989, 25_000, 10.0),
        (1167, 40_000, 10.0),
        (1192, 40_000, 10.0),
        (1074, 40_000, 10.0),
        (1162, 40_000, 10.0),
    ]
    out: Dict[str, Any] = {}
    for tid, max_steps, tout in srt_specs:
        fp = tests_dir / f"{tid}.txt"
        if not fp.exists():
            continue
        inp_bits, exp_bits, label = load_test_file(fp)
        term = parse_blc(inp_bits)
        row: Dict[str, Any] = {"label": label}
        ref_nf_blc: Optional[str] = None
        for m in ("base", "symint_cpol"):
            use_base = (m == "base")
            t0 = time.perf_counter()
            net = make_ag98_net(
                balance_mode="single_owner",
                enable_fast=True,
                enable_intervals=(not use_base),
                enable_contract_pol=(not use_base),
                tarjan_mode="none",
                diagnostic=(not use_base),
                use_baseline_eval=use_base,
            )
            net.compile_term(term, placement="allLAPP", root_demand="none")
            nf, timed_out = net.run_demand_walk(max_steps=max_steps, timeout_s=tout)
            wall = time.perf_counter() - t0
            st = net.stats
            ev = net.evaluator
            nf_ok = None
            if nf is not None:
                got_blc = to_blc(nf)
                nf_ok = (got_blc == exp_bits)
                assert nf_ok, f"SRT#{tid} {m} NF mismatch vs expected!"
                if ref_nf_blc is None:
                    ref_nf_blc = got_blc
                else:
                    assert got_blc == ref_nf_blc
            rec: Dict[str, Any] = {
                "u": st.u_commits,
                "halted": (nf is not None),
                "timed_out": timed_out,
                "nf_ok": nf_ok,
                "strict_ram_ops": st.strict_ram_ops,
                "ram_per_u": round(st.strict_ram_ops / max(1, st.u_commits), 3),
                "a3p_calls": ev.total_calls,
                "a3p_hits": ev.total_hits,
                "mEval": ev.max_single_eval_calls,
                "wall_s": round(wall, 3),
            }
            if not use_base:
                assert isinstance(ev, SymIntProto61Eval)
                rec.update({
                    "iv_hits": ev.interval_hits,
                    "iv_wide_hits": ev.interval_wide_hits,
                    "iv_gen_hits": ev.interval_gen_hits,
                    "cpol_merges": ev.contract_pol_merges,
                    "autopsy": {
                        "total_misses": ev.total_misses,
                        "first_visit_node": ev.miss_first_visit_node,
                        "new_slot_gap": ev.miss_new_slot_gap,
                        "new_slot_active": ev.miss_new_slot_active,
                        "same_slot_new_pop": ev.miss_same_slot_new_pop,
                    },
                })
            net.clear_net()
            row[m] = rec
        b, sc = row["base"], row["symint_cpol"]
        out[f"SRT#{tid}"] = row
        print(
            f"  SRT#{tid:<4d} (u={b['u']:>5d}, h={int(b['halted'])}) | "
            f"base={b['ram_per_u']:>6.2f}/u (calls={b['a3p_calls']:>7d}) -> "
            f"sc={sc['ram_per_u']:>6.2f}/u (calls={sc['a3p_calls']:>7d}, "
            f"ratio={sc['strict_ram_ops']/max(1,b['strict_ram_ops']):.3f}x, "
            f"iv_gen={sc['iv_gen_hits']}, cpol={sc['cpol_merges']})",
            flush=True,
        )
    return out


def main() -> None:
    t0 = time.perf_counter()
    res = {
        "exp_1a_evo1034": run_exp_1a_evo1034(),
        "exp_1b_unsafe_ls_btree": run_exp_1b_unsafe_ls_btree(),
        "exp_1c_killers": run_exp_1c_killers(),
        "exp_1d_srt_hard": run_exp_1d_srt_hard(),
        "elapsed_s": 0.0,
    }
    res["elapsed_s"] = round(time.perf_counter() - t0, 2)
    out_path = os.path.join(THIS_DIR, "results_symint_cpol.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(res, f, indent=2)
    print(f"\nSaved {out_path} in {res['elapsed_s']}s!", flush=True)


if __name__ == "__main__":
    main()
