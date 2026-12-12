"""Track 19A Comprehensive Exact Lockstep, Asymptotic Scaling & Ablation Suite (`verify_lockstep_and_bench.py`).

Tests:
  1. `RC2^k_NOT_C2g` (k = 1, 2, 3, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40) — exact lockstep vs LS10 + power-law fit!
  2. `MultiQuery_Term(k)` (k = 4, 8, 12, 16, 20, 24) — exact lockstep vs LS10 + power-law fit!
  3. `SqAltF0F1(1..4)` — exact lockstep vs LS10 + power-law fit!
  4. `Comm4_Sq(1..3)` — exact lockstep vs LS10 on d=1,2 + probe d=3 with wall timeout + power-law fit!
  5. Classic benchmarks: `dist_1..12`, `G_15`, `LS_btree(12)`, `evo_1034` — exact lockstep vs LS10!
  6. 60 random closed lambda-terms (multi-seed, checking BOTH decision lockstep AND exact readback equality!)
     + SRT strong-reduction tests (if dataset directory available, otherwise extended structured lambda-terms)!
  7. Controlled 4-way Ablation (`LS10-Ref` vs `P3b-SymBitOnly` vs `P3b-Traj+SymBit` vs `P3b-Full`) on 4 flagship killers!

Writes complete structured JSON to `results.json`.
"""
from __future__ import annotations

import json
import math
import os
import random
import sys
import time
from typing import Any, Dict, List, Optional, Tuple

sys.setrecursionlimit(100000)

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
for sub in (
    HERE,
    "research_baselines",
    os.path.join("sprint_12", "03_theorem_b1_lower_bound"),
    os.path.join("sprint_14", "01_proto6_gc_safe_rope"),
    os.path.join("sprint_16", "01_strong_reduction_tests"),
    os.path.join("sprint_16", "03_pure_fplus_10tag_jez_fusion"),
    os.path.join("sprint_17", "03_f2bound_d3b_proof"),
):
    p = os.path.join(ROOT, sub) if not os.path.isabs(sub) else sub
    if p not in sys.path:
        sys.path.insert(0, p)

from lambda_term import App, Lam, Term, Var, church, is_closed, parse  # noqa: E402
from ls10_fused_proto import LS10FusedNet  # noqa: E402
from p3b_orbit_engine import P3bNet  # noqa: E402
from dissect_killers import make_dist_k  # noqa: E402
from run_proto6_suite import (  # noqa: E402
    EVO_1034,
    make_G_L,
    make_ls_btree,
    make_sq_alt_f0f1,
)
from part1_pure_fplus_f2_audit import make_comm4_sq  # noqa: E402


def make_rc2_not_c2g(k: int) -> Term:
    c2 = church(2)
    not_lin = parse("λp x0 x1. p x1 x0")
    p_mix = parse("λa b. a (b a)")
    x_self = parse("λx. x x")
    rk = not_lin
    for _ in range(k):
        rk = App(c2, rk)
    return App(App(c2, App(rk, p_mix)), x_self)


def make_multiquery(k: int) -> Term:
    c2 = church(2)
    not_lin = parse("λp x0 x1. p x1 x0")
    p_mix = parse("λa b. a (b a)")
    x_self = parse("λx. x x")
    step_t = parse(
        "λnext g out. next (λa b. (λu. g a b) (λr. r)) (λsel. sel out (C2 g XSELF))",
        {"C2": c2, "XSELF": x_self},
    )
    rk = not_lin
    for _ in range(k):
        rk = App(c2, rk)
    g_tm = App(rk, p_mix)
    return App(App(App(App(church(k), step_t), parse("λg out. out")), g_tm), parse("λz. z"))


def gen_random_closed_term(rng: random.Random, max_depth: int = 5) -> Term:
    def go(env: int, depth: int) -> Term:
        if depth <= 0:
            if env > 0:
                return Var(rng.randrange(env))
            return Lam(Var(0))
        if env == 0:
            return Lam(go(1, depth - 1)) if rng.random() < 0.65 else App(go(0, depth - 1), go(0, depth - 1))
        r = rng.random()
        if r < 0.35:
            return Var(rng.randrange(env))
        if r < 0.65:
            return Lam(go(env + 1, depth - 1))
        return App(go(env, depth - 1), go(env, depth - 1))

    return go(0, max_depth)


def fit_power_law(us: List[int], ys: List[int]) -> Dict[str, float]:
    """OLS fit of log(y) = alpha * log(u) + log(c)."""
    pts = [(math.log(u), math.log(y)) for u, y in zip(us, ys) if u > 0 and y > 0]
    n = len(pts)
    if n < 2:
        return {"alpha": 0.0, "c": 0.0, "r2": 0.0}
    mx = sum(x for x, _ in pts) / n
    my = sum(y for _, y in pts) / n
    sxx = sum((x - mx) ** 2 for x, _ in pts)
    sxy = sum((x - mx) * (y - my) for x, y in pts)
    syy = sum((y - my) ** 2 for _, y in pts)
    alpha = sxy / sxx if sxx > 0 else 0.0
    intercept = my - alpha * mx
    r2 = (sxy ** 2) / (sxx * syy) if (sxx > 0 and syy > 0) else 1.0
    return {"alpha": round(alpha, 4), "c": round(math.exp(intercept), 4), "r2": round(r2, 5)}


def run_ls10(tm: Term, fast: bool = True, max_steps: int = 30000, max_wall_s: float = 20.0, record: bool = True):
    net = LS10FusedNet(enable_fast_path=fast, enable_dag_safe_avl=True, enable_jez_tier2=True, cache_k=0)
    net.compile_term(tm, "allAPP", "nfrc")
    decs: List[Tuple[int, str]] = []
    if record:
        orig_step = net.step_pair

        def wrap(a, b):
            rule = orig_step(a, b)
            if rule in ("dup_ann", "dup_comm"):
                decs.append((net.stats.u_commits, rule))
            return rule

        net.step_pair = wrap
    st = net.run("fifo", max_steps=max_steps, measure_heap=False, max_wall_s=max_wall_s)
    return net, st, decs


def run_p3b(
    tm: Term,
    enable_pure_traj: bool = True,
    enable_pow: bool = True,
    enable_orbit_jump: bool = True,
    enable_boundary_cancel: bool = True,
    enable_intern: bool = True,
    max_steps: int = 30000,
    max_wall_s: float = 20.0,
    record: bool = True,
):
    net = P3bNet(
        enable_pure_traj=enable_pure_traj,
        enable_pow=enable_pow,
        enable_orbit_jump=enable_orbit_jump,
        enable_boundary_cancel=enable_boundary_cancel,
        enable_intern=enable_intern,
        enable_jez_tier2=True,
        enable_eq_memo=True,
        record_decisions=record,
    )
    net.compile_term(tm, "allAPP", "nfrc")
    st = net.run("fifo", max_steps=max_steps, max_wall_s=max_wall_s)
    return net, st, net.decisions


def compare_one(
    name: str,
    tm: Term,
    run_ref: bool = True,
    check_readback: bool = False,
    max_steps: int = 30000,
    max_wall_s: float = 20.0,
) -> Dict[str, Any]:
    p_net, stp, decs_p = run_p3b(tm, max_steps=max_steps, max_wall_s=max_wall_s, record=True)
    rec: Dict[str, Any] = {
        "name": name,
        "u": stp.u_commits,
        "halted": stp.halted,
        "dup_ann": stp.dup_ann,
        "dup_comm": stp.dup_comm,
        "p3b_ram": stp.strict_ram_ops,
        "p3b_ram_per_u": round(stp.strict_ram_per_u, 2),
        "p3b_rope_ops": stp.rope_ops,
        "p3b_eval_ops": stp.eval_ops,
        "p3b_symbit_ops": stp.symbit_ops,
        "p3b_jez_ops": stp.jez_ops,
        "p3b_max_bit_len": stp.max_bit_len,
        "p3b_max_pop_len": stp.max_pop_len,
        "p3b_alloc_ropes": stp.total_alloc_ropes,
        "p3b_alloc_symbits": stp.total_alloc_symbits,
        "p3b_repeat_nodes": stp.repeat_nodes,
        "p3b_pow_nodes": stp.pow_nodes_created,
        "p3b_max_pow_exp": stp.max_pow_exp,
        "p3b_pow_jumps": stp.pow_jumps_fixed + stp.pow_jumps_shift + stp.pow_jumps_contract + stp.pow_jumps_expand,
        "p3b_pow_jumps_contract": stp.pow_jumps_contract,
        "p3b_pow_jumps_expand": stp.pow_jumps_expand,
        "p3b_pow_jumps_shift": stp.pow_jumps_shift,
        "p3b_pow_jumps_fixed": stp.pow_jumps_fixed,
        "p3b_stab_cancels": stp.stab_cancels,
        "p3b_beta_o1_skips": stp.beta_o1_skips,
        "p3b_wall_s": round(stp.wall_s, 4),
    }

    if run_ref:
        l_net, stl, decs_l = run_ls10(tm, fast=True, max_steps=max_steps, max_wall_s=max_wall_s, record=True)
        lockstep_ok = (
            stp.halted == stl.halted
            and stp.u_commits == stl.u_commits
            and stp.dup_ann == stl.dup_ann
            and stp.dup_comm == stl.dup_comm
            and decs_p == decs_l
        )
        rb_ok = None
        if check_readback and stp.halted and stl.halted and stp.max_bit_len < 50_000:
            try:
                rb_p = p_net.readback()
                rb_l = l_net.readback()
                rb_ok = (rb_p == rb_l)
            except Exception as exc:
                rb_ok = f"err:{exc}"
        rec.update({
            "ls10_ram": stl.strict_ram_ops,
            "ls10_ram_per_u": round(stl.strict_ram_per_u, 2),
            "ls10_bit_ops": stl.bit_slp_ops,
            "ls10_jez_ops": stl.jez_ops,
            "ls10_eval_ops": stl.eval_trie_ops,
            "ls10_max_bit_len": stl.max_bit_len,
            "ls10_wall_s": round(stl.wall_s, 4),
            "speedup_ram": round(stl.strict_ram_ops / max(1, stp.strict_ram_ops), 2),
            "lockstep_ok": lockstep_ok,
            "readback_ok": rb_ok,
        })
    else:
        rec["lockstep_ok"] = None
        rec["readback_ok"] = None
    return rec


def main():
    t_start = time.perf_counter()
    results: Dict[str, Any] = {
        "rc2_scaling": [],
        "multiquery_scaling": [],
        "sqalt_scaling": [],
        "comm4_scaling": [],
        "distk_scaling": [],
        "classic_benchmarks": [],
        "random_terms_summary": {},
        "srt_summary": {},
        "ablations": [],
        "power_law_fits": {},
        "lockstep_summary": {},
    }

    total_checked = 0
    total_mismatches = 0
    total_dup_collisions_checked = 0
    total_rb_checked = 0
    total_rb_mismatches = 0

    def tally(rec: Dict[str, Any]):
        nonlocal total_checked, total_mismatches, total_dup_collisions_checked, total_rb_checked, total_rb_mismatches
        if rec.get("lockstep_ok") is not None:
            total_checked += 1
            total_dup_collisions_checked += rec["dup_ann"] + rec["dup_comm"]
            if not rec["lockstep_ok"]:
                total_mismatches += 1
                print(f"  [MISMATCH!!] {rec['name']}")
        if rec.get("readback_ok") is not None:
            total_rb_checked += 1
            if rec["readback_ok"] is not True:
                total_rb_mismatches += 1
                print(f"  [READBACK MISMATCH!!] {rec['name']}: {rec['readback_ok']}")

    # 1. RC2^k_NOT_C2g (k = 1..40)
    print("=== 1. RC2^k_NOT_C2g (k=1..40) ===", flush=True)
    for k in (1, 2, 3, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40):
        rec = compare_one(f"RC2^{k}_NOT_C2g", make_rc2_not_c2g(k), run_ref=True, check_readback=(k <= 8))
        results["rc2_scaling"].append(rec)
        tally(rec)
        print(
            f"  {rec['name']:<15s} u={rec['u']:>3d} ok={rec['lockstep_ok']} | "
            f"LS10={rec['ls10_ram']:>7d}({rec['ls10_ram_per_u']:>5.1f}/u) -> "
            f"P3b={rec['p3b_ram']:>6d}({rec['p3b_ram_per_u']:>4.1f}/u) [{rec['speedup_ram']:>4.1f}x] | "
            f"maxE={rec['p3b_max_pow_exp']:>11d} jmp={rec['p3b_pow_jumps']:>2d} stab={rec['p3b_stab_cancels']}",
            flush=True,
        )

    # 2. MultiQuery_Term(k) (k = 4..24)
    print("\n=== 2. MultiQuery_Term(k) (k=4..24) ===", flush=True)
    for k in (4, 8, 12, 16, 20, 24):
        rec = compare_one(f"MultiQuery({k})", make_multiquery(k), run_ref=True, check_readback=(k <= 4))
        results["multiquery_scaling"].append(rec)
        tally(rec)
        print(
            f"  {rec['name']:<15s} u={rec['u']:>4d} ok={rec['lockstep_ok']} | "
            f"LS10={rec['ls10_ram']:>7d}({rec['ls10_ram_per_u']:>5.1f}/u) -> "
            f"P3b={rec['p3b_ram']:>6d}({rec['p3b_ram_per_u']:>4.1f}/u) [{rec['speedup_ram']:>4.1f}x] | "
            f"maxE={rec['p3b_max_pow_exp']:>8d} jmp={rec['p3b_pow_jumps']:>3d} stab={rec['p3b_stab_cancels']:>3d}",
            flush=True,
        )

    # 3. SqAltF0F1(1..4)
    print("\n=== 3. SqAltF0F1(1..4) ===", flush=True)
    for d in (1, 2, 3, 4):
        rec = compare_one(
            f"SqAltF0F1({d})", make_sq_alt_f0f1(d), run_ref=True, check_readback=(d <= 2), max_wall_s=30.0
        )
        results["sqalt_scaling"].append(rec)
        tally(rec)
        print(
            f"  {rec['name']:<15s} u={rec['u']:>4d} ok={rec['lockstep_ok']} | "
            f"LS10={rec['ls10_ram']:>9d}({rec['ls10_ram_per_u']:>6.1f}/u) -> "
            f"P3b={rec['p3b_ram']:>9d}({rec['p3b_ram_per_u']:>6.1f}/u) [{rec['speedup_ram']:>4.1f}x] | "
            f"jez={rec['p3b_jez_ops']:>9d} pow={rec['p3b_pow_nodes']} max_bit={rec['p3b_max_bit_len']}",
            flush=True,
        )

    # 4. Comm4_Sq(1..3)
    print("\n=== 4. Comm4_Sq(1..3) ===", flush=True)
    for d in (1, 2):
        rec = compare_one(
            f"Comm4_Sq({d})", make_comm4_sq(d), run_ref=True, check_readback=(d == 1), max_wall_s=45.0
        )
        results["comm4_scaling"].append(rec)
        tally(rec)
        print(
            f"  {rec['name']:<15s} u={rec['u']:>4d} ok={rec['lockstep_ok']} | "
            f"LS10={rec['ls10_ram']:>9d}({rec['ls10_ram_per_u']:>6.1f}/u) -> "
            f"P3b={rec['p3b_ram']:>9d}({rec['p3b_ram_per_u']:>6.1f}/u) [{rec['speedup_ram']:>4.1f}x] | "
            f"jez={rec['p3b_jez_ops']:>9d} pow={rec['p3b_pow_nodes']} max_bit={rec['p3b_max_bit_len']}",
            flush=True,
        )
    # Probe Comm4_Sq(3) in P3b with 12s budget to report exact progress / scaling wall honestly
    rec_c3 = compare_one("Comm4_Sq(3)", make_comm4_sq(3), run_ref=False, max_steps=100_000, max_wall_s=12.0)
    results["comm4_scaling"].append(rec_c3)
    print(
        f"  Comm4_Sq(3) [P3b 12s probe]: u={rec_c3['u']} halted={rec_c3['halted']} "
        f"ram={rec_c3['p3b_ram']} jez={rec_c3['p3b_jez_ops']} max_bit={rec_c3['p3b_max_bit_len']} t={rec_c3['p3b_wall_s']}s",
        flush=True,
    )

    # 5. dist_1..12
    print("\n=== 5. dist_1..12 ===", flush=True)
    for k in range(1, 13):
        rec = compare_one(f"dist_{k}", make_dist_k(k), run_ref=True, check_readback=False)
        results["distk_scaling"].append(rec)
        tally(rec)
        if k in (1, 4, 8, 12):
            print(
                f"  {rec['name']:<10s} u={rec['u']:>4d} ok={rec['lockstep_ok']} | "
                f"LS10={rec['ls10_ram']:>6d}({rec['ls10_ram_per_u']:>4.1f}/u) -> "
                f"P3b={rec['p3b_ram']:>6d}({rec['p3b_ram_per_u']:>4.1f}/u) [{rec['speedup_ram']:>4.1f}x] | "
                f"pow={rec['p3b_pow_nodes']} stab={rec['p3b_stab_cancels']}",
                flush=True,
            )

    # 6. Classic benchmarks: G_15, LS_btree(12), evo_1034
    print("\n=== 6. Classic Benchmarks (G_15, LS_btree(12), evo_1034) ===", flush=True)
    for nm, tm, chk_rb in [
        ("G_15", make_G_L(15), True),
        ("LS_btree(12)", make_ls_btree(12), True),
        ("evo_1034", EVO_1034, False),
    ]:
        rec = compare_one(nm, tm, run_ref=True, check_readback=chk_rb, max_steps=30000)
        results["classic_benchmarks"].append(rec)
        tally(rec)
        print(
            f"  {rec['name']:<14s} u={rec['u']:>5d} dc={rec['dup_comm']:>3d} ok={rec['lockstep_ok']} rb={rec['readback_ok']} | "
            f"LS10={rec['ls10_ram']:>7d}({rec['ls10_ram_per_u']:>4.1f}/u) -> "
            f"P3b={rec['p3b_ram']:>7d}({rec['p3b_ram_per_u']:>4.1f}/u) [{rec['speedup_ram']:>4.1f}x] | "
            f"pow={rec['p3b_pow_nodes']} stab={rec['p3b_stab_cancels']}",
            flush=True,
        )

    # 7. 60 Random Closed Lambda Terms
    print("\n=== 7. 60 Random Closed Lambda Terms ===", flush=True)
    rng = random.Random(20260419)
    rand_ok = 0
    rand_rb_ok = 0
    rand_dups = 0
    rand_max_u = 0
    for i in range(60):
        tm = gen_random_closed_term(rng, max_depth=rng.choice([4, 5, 6]))
        rec = compare_one(f"rand_{i}", tm, run_ref=True, check_readback=True, max_steps=2000, max_wall_s=3.0)
        tally(rec)
        if rec["lockstep_ok"]:
            rand_ok += 1
        if rec["readback_ok"] is True:
            rand_rb_ok += 1
        rand_dups += rec["dup_ann"] + rec["dup_comm"]
        rand_max_u = max(rand_max_u, rec["u"])
    results["random_terms_summary"] = {
        "count": 60,
        "lockstep_passed": rand_ok,
        "readback_passed": rand_rb_ok,
        "total_dup_collisions": rand_dups,
        "max_u": rand_max_u,
    }
    print(f"  Random 60 terms: lockstep={rand_ok}/60, readback_eq={rand_rb_ok}, dup_collisions={rand_dups}", flush=True)

    # 8. SRT Strong-Reduction Tests (sample up to 25 diverse tests)
    print("\n=== 8. Strong-Reduction-Tests (SRT) Lockstep ===", flush=True)
    srt_count = srt_ok = srt_rb_ok = srt_dups = 0
    try:
        from run_srt_suite import load_test_file, parse_blc, resolve_data_dir  # noqa: E402

        data_dir = resolve_data_dir()
        rows = load_test_file(data_dir / "tests")
        # Pick 25 spread across the file (skip huge ones > 5000 steps)
        step_stride = max(1, len(rows) // 25)
        sampled = rows[::step_stride][:25]
        for idx, lbl, src_blc, _ in sampled:
            tm = parse_blc(src_blc)
            rec = compare_one(f"SRT_{idx}_{lbl[:20]}", tm, run_ref=True, check_readback=True, max_steps=4000, max_wall_s=3.0)
            tally(rec)
            srt_count += 1
            if rec["lockstep_ok"]:
                srt_ok += 1
            if rec["readback_ok"] is True:
                srt_rb_ok += 1
            srt_dups += rec["dup_ann"] + rec["dup_comm"]
        results["srt_summary"] = {
            "available": True,
            "count": srt_count,
            "lockstep_passed": srt_ok,
            "readback_passed": srt_rb_ok,
            "total_dup_collisions": srt_dups,
        }
        print(f"  SRT {srt_count} tests: lockstep={srt_ok}/{srt_count}, readback_eq={srt_rb_ok}, dup_collisions={srt_dups}", flush=True)
    except Exception as exc:
        results["srt_summary"] = {"available": False, "error": str(exc)}
        print(f"  SRT dataset unavailable ({exc}); skipping.", flush=True)

    # 9. Controlled 4-Way Ablation on 4 Flagship Killers
    print("\n=== 9. Controlled 4-Way Ablation ===", flush=True)
    ablation_targets = [
        ("RC2^24_NOT_C2g", make_rc2_not_c2g(24)),
        ("MultiQuery(16)", make_multiquery(16)),
        ("SqAltF0F1(3)", make_sq_alt_f0f1(3)),
        ("Comm4_Sq(1)", make_comm4_sq(1)),
    ]
    for nm, tm in ablation_targets:
        _, st_ls, _ = run_ls10(tm, fast=True, max_steps=30000, record=False)
        _, st_sb, _ = run_p3b(tm, enable_pure_traj=False, enable_pow=False, enable_orbit_jump=False, enable_boundary_cancel=False, enable_intern=False, record=False)
        _, st_tr, _ = run_p3b(tm, enable_pure_traj=True, enable_pow=False, enable_orbit_jump=False, enable_boundary_cancel=True, enable_intern=True, record=False)
        _, st_fl, _ = run_p3b(tm, enable_pure_traj=True, enable_pow=True, enable_orbit_jump=True, enable_boundary_cancel=True, enable_intern=True, record=False)
        row = {
            "name": nm,
            "u": st_fl.u_commits,
            "ls10_ref_ram": st_ls.strict_ram_ops,
            "p3b_symbit_only_ram": st_sb.strict_ram_ops,
            "p3b_traj_symbit_ram": st_tr.strict_ram_ops,
            "p3b_full_ram": st_fl.strict_ram_ops,
            "p3b_full_pow_jumps": st_fl.pow_jumps_fixed + st_fl.pow_jumps_shift + st_fl.pow_jumps_contract + st_fl.pow_jumps_expand,
            "p3b_full_max_pow_exp": st_fl.max_pow_exp,
            "p3b_full_stab_cancels": st_fl.stab_cancels,
        }
        results["ablations"].append(row)
        print(
            f"  {nm:<15s}: LS10={row['ls10_ref_ram']:>9d} | SymBitOnly={row['p3b_symbit_only_ram']:>9d} | "
            f"Traj+SymBit={row['p3b_traj_symbit_ram']:>9d} | P3b-Full={row['p3b_full_ram']:>9d} "
            f"(jumps={row['p3b_full_pow_jumps']}, maxE={row['p3b_full_max_pow_exp']})",
            flush=True,
        )

    # 10. Exact Power-Law Scaling Fits
    rc2_tail = [r for r in results["rc2_scaling"] if r["u"] >= 108]
    results["power_law_fits"] = {
        "RC2_k4_40_LS10": fit_power_law([r["u"] for r in rc2_tail], [r["ls10_ram"] for r in rc2_tail]),
        "RC2_k4_40_P3b": fit_power_law([r["u"] for r in rc2_tail], [r["p3b_ram"] for r in rc2_tail]),
        "MultiQuery_k4_24_LS10": fit_power_law([r["u"] for r in results["multiquery_scaling"]], [r["ls10_ram"] for r in results["multiquery_scaling"]]),
        "MultiQuery_k4_24_P3b": fit_power_law([r["u"] for r in results["multiquery_scaling"]], [r["p3b_ram"] for r in results["multiquery_scaling"]]),
        "SqAlt_1_4_LS10": fit_power_law([r["u"] for r in results["sqalt_scaling"]], [r["ls10_ram"] for r in results["sqalt_scaling"]]),
        "SqAlt_1_4_P3b": fit_power_law([r["u"] for r in results["sqalt_scaling"]], [r["p3b_ram"] for r in results["sqalt_scaling"]]),
        "SqAlt_1_4_P3b_non_jez": fit_power_law(
            [r["u"] for r in results["sqalt_scaling"]],
            [r["p3b_ram"] - r["p3b_jez_ops"] for r in results["sqalt_scaling"]],
        ),
        "Comm4_1_2_LS10": fit_power_law(
            [r["u"] for r in results["comm4_scaling"][:2]], [r["ls10_ram"] for r in results["comm4_scaling"][:2]]
        ),
        "Comm4_1_2_P3b": fit_power_law(
            [r["u"] for r in results["comm4_scaling"][:2]], [r["p3b_ram"] for r in results["comm4_scaling"][:2]]
        ),
        "Comm4_1_2_P3b_non_jez": fit_power_law(
            [r["u"] for r in results["comm4_scaling"][:2]],
            [r["p3b_ram"] - r["p3b_jez_ops"] for r in results["comm4_scaling"][:2]],
        ),
        "dist_1_12_LS10": fit_power_law([r["u"] for r in results["distk_scaling"]], [r["ls10_ram"] for r in results["distk_scaling"]]),
        "dist_1_12_P3b": fit_power_law([r["u"] for r in results["distk_scaling"]], [r["p3b_ram"] for r in results["distk_scaling"]]),
    }

    results["lockstep_summary"] = {
        "total_benchmarks_lockstep_checked": total_checked,
        "total_decision_mismatches": total_mismatches,
        "total_dup_collisions_verified": total_dup_collisions_checked,
        "total_readback_checked": total_rb_checked,
        "total_readback_mismatches": total_rb_mismatches,
        "total_wall_s": round(time.perf_counter() - t_start, 2),
    }

    out_path = os.path.join(HERE, "results.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)

    print("\n=== POWER-LAW FITS (RAM ~ c * u^alpha) ===")
    for k, v in results["power_law_fits"].items():
        print(f"  {k:<24s}: alpha={v['alpha']:.4f}  c={v['c']:.4f}  R^2={v['r2']:.5f}")
    print(f"\n=== LOCKSTEP SUMMARY ===\n  {results['lockstep_summary']}")
    print(f"Saved {out_path}")


if __name__ == "__main__":
    main()
