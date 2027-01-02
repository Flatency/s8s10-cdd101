#!/usr/bin/env python3
r"""Sprint 72 — Track 72B1: Zero-Trust Verification & Frontier Dissection Suite for Highway #9 (`RLE-Dyck-DT v2`).

Verifies:
  Step 1: Phase 1 Cure, Horizon Scaling (`u = 1000..4000`), & Full `69G3` Pantheon Audit:
    - `TC_S1Grow(k=16) [lifo]` (`u = 1200`, exact `pn_hash == dfef740068a79e0c`, `pn = 422, comm = 89`),
    - `evo_g5_1563 [outer]` (`u = 1200, 2000, 4000`),
    - ALL 7 `70I1` Class I & Class II breakers (`u = 1000, 2000, 4000`),
    - `W14_ClassII_Se2943(s = 0..6)` ladder (`se_dpn` & `fifo`, `u = 1000, 2000, 4000`),
    - Full `69G3` Pantheon (`26` runs across `se_dpn`, `fifo`, `lifo`, `outer`).
    - Bit-exact `pn_hash` parity: `Safe-Rust H9_ScreenFast == Safe-Rust H9_FullAudit == Python H9 == Naive evalBStack == Exact RationalNet` (`0` mismatches, `0` PR #10 screen violations)!
  Step 2: Top-30 Champions & Any Breaches from the `30,000`-Unique-Term Safe-Rust Siege:
    - Verifies ALL 30 top champions against Exact `RationalNet`, Naive `evalBStack`, Python `Highway9`, and Safe-Rust `H9_ScreenFast`/`H9_FullAudit` (`0` mismatches!).
    - Runs Horizon Scaling (`u = 1000 -> 2000 -> 4000`, `op_cap = 2_000_000`) on the hardest discovered Weapon 16 / Weapon 14 champions to separate true exponential breakers from bounded/linear families!

Strictly isolated inside:
  `d:\Documents\Google Gemini\Bookkeeping Research\sprint_72\02_rle_dyck_dt_highway9_30k_siege_and_evo1563_bguard_cure\`
"""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import time
from typing import Any, Dict, List, Tuple

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
import highway9_dyck_prototype as h9  # noqa: E402

for _p in (
    ROOT / "sprint_71" / "01_highway8_multislot_compact_bandslp_and_30k_counter_siege",
    ROOT / "sprint_70" / "08_hybrid_h7_plus_p0r1_25k_rust_siege_and_boss1_frontier",
):
    if _p.is_dir() and str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

import highway8_multislot_solver as h8  # noqa: E402
import verify_champions_rational as vcr  # noqa: E402

EXE = HERE / "highway9_dyck_siege.exe"


def run_rust_bench(specs: List[Tuple[str, str, int, int, Any]], tag: str) -> Dict[str, Any]:
    tsv = HERE / f"_tmp_{tag}.tsv"
    out = HERE / f"_tmp_{tag}.json"
    with open(tsv, "w", encoding="utf-8") as f:
        for nm, sc, steps, ocap, tm in specs:
            f.write(f"{nm}\t{sc}\t{steps}\t{ocap}\t{json.dumps(tm, separators=(',', ':'))}\n")
    subprocess.run([str(EXE), "bench", str(tsv), str(out)], check=True)
    data = json.loads(out.read_text(encoding="utf-8"))
    tsv.unlink(missing_ok=True)
    out.unlink(missing_ok=True)
    return data


def ast_profile(tm: Any) -> Dict[str, Any]:
    def stats(t: Any, d: int) -> Tuple[int, int, int]:
        if isinstance(t, int):
            return 1, d, 0
        if len(t) == 1:
            s, md, sa = stats(t[0], d + 1)
            return s + 1, md, sa
        s1, md1, sa1 = stats(t[0], d)
        s2, md2, sa2 = stats(t[1], d)
        is_sa = 1 if (t[0] == t[1]) else 0
        return s1 + s2 + 1, max(md1, md2), sa1 + sa2 + is_sa
    sz, md, sa = stats(tm, 0)
    s_json = json.dumps(tm, separators=(",", ":"))
    return {
        "ast_size": sz,
        "d_max": md,
        "self_app_nodes": sa,
        "has_C2_self": "[1,[[1,1],[[2,0]]]]" in s_json,
        "has_C3_self": "[1,[[1,1],[1,[[2,0]]]]]" in s_json,
    }


def build_phase1_terms() -> Tuple[Dict[Tuple[str, str], Tuple[int, int, Any]], List[Tuple[str, str, int, int, Any]]]:
    breakers = h8.load_70i1_breakers()
    base_2943 = breakers["w14_xover_se_dpn_2943"][1]
    h1_res = json.loads((ROOT / "sprint_71/08_unresolved_causal_kernel_and_binary_stack_duality_lean/unresolved_kernel_results.json").read_text(encoding="utf-8"))
    evo1563 = json.loads(next(c["term_db"] for c in h1_res["evolved_champions_verified"] if c["name"] == "evo_g5_1563"))

    slate = vcr.build_phase2_pantheon()
    keep_prefixes = (
        "OBv1(k=6)", "OBv1(k=8)", "h7_f7_s2_k8p2", "h7_f8_s1_k6p3",
        "dpn_f9_v5", "dpn_f9_v9", "Strad3_Dbl_C3(k=5", "Strad2_OpenBox(k=4",
        "TC_OvTM0", "TC_OvBFLW", "TC_S1Grow", "CascUTLC_BF", "ThueMorseComb_BF(k=8)",
        "FibComb_BF", "BFLW_SignedComb", "OpenBox2Lam_v3", "AppTop_C22BUMP_D",
    )

    # Unique (name, sched) -> (full_steps, rat_steps, term)
    unique_map: Dict[Tuple[str, str], Tuple[int, int, Any]] = {}
    unique_map[("evo_g5_1563", "outer")] = (2000, 180, evo1563)
    for nm, (sc, tm) in breakers.items():
        unique_map[(nm, sc)] = (1000, 220, tm)
    for s in range(7):
        tm_s = h8.make_w14_classII_se2943_ladder(base_2943, s)
        for sc in ("se_dpn", "fifo"):
            unique_map[(f"W14_ClassII_Se2943_s{s}", sc)] = (1000, 200, tm_s)
    for nm, sc, fsteps, rsteps, _ocap, tm in slate:
        if any(nm.startswith(kp) for kp in keep_prefixes):
            unique_map[(nm, sc)] = (fsteps, rsteps, tm)

    # Full Phase-1 benchmark list (includes u=1000..4000 horizon ladders for W14 & evo1563!)
    bench_specs: List[Tuple[str, str, int, int, Any]] = []
    for (nm, sc), (fsteps, _rsteps, tm) in unique_map.items():
        bench_specs.append((nm, sc, fsteps, 2_000_000, tm))
    # Explicit horizon scaling points (`u = 1200, 2000, 4000`)!
    bench_specs.append(("evo_g5_1563@u1200", "outer", 1200, 2_000_000, evo1563))
    bench_specs.append(("evo_g5_1563@u4000", "outer", 4000, 5_000_000, evo1563))
    for nm in (
        "w14_xover_se_dpn_3593", "w14_xover_fifo_3611", "w14_xover_fifo_3321",
        "w14_xover_fifo_3348", "w14_xover_se_dpn_2943", "w14_xover_se_dpn_3018",
        "w14_xover_se_dpn_3225",
    ):
        sc, tm = breakers[nm]
        for u_h in (2000, 4000):
            bench_specs.append((f"{nm}@u{u_h}", sc, u_h, 5_000_000, tm))
    # Also test W14:se_dpn_2943 [lifo] at u=1200, 2000, 4000!
    for u_h in (1200, 2000, 4000):
        bench_specs.append((f"w14_xover_se_dpn_2943@u{u_h}", "lifo", u_h, 5_000_000, base_2943))
    # Full W14_ClassII_Se2943(s=0..6) ladder at u=2000 and u=4000!
    for s in range(7):
        tm_s = h8.make_w14_classII_se2943_ladder(base_2943, s)
        for u_h in (2000, 4000):
            bench_specs.append((f"W14_ClassII_Se2943_s{s}@u{u_h}", "se_dpn", u_h, 5_000_000, tm_s))

    return unique_map, bench_specs


def main() -> None:
    t0 = time.perf_counter()
    print("=" * 115)
    print("STEP 1: PHASE 1 EXACT PARITY (RATIONALNET == NAIVE == PYTHON H9 == SAFE-RUST H9_ScreenFast == H9_FullAudit)")
    print("=" * 115, flush=True)
    unique_map, bench_specs = build_phase1_terms()

    # 1A: Exact RationalNet + Naive evalBStack + Python H9 + Rust H9 prefix parity on ALL 48 unique Phase-1 benchmarks!
    rat_specs = []
    rat_truth: Dict[Tuple[str, str], Tuple[int, int, str]] = {}
    tot_rat_steps = tot_rat_pns = tot_naive_pns = 0
    py_parity_rows = []
    for (nm, sc), (_fsteps, rsteps, tm) in unique_map.items():
        rst, rpns, _, rhash = vcr.rational_pn_hash(tm, sc, rsteps)
        rat_truth[(nm, sc)] = (rst, rpns, rhash)
        rat_specs.append((nm, sc, rst, 2_000_000, tm))
        tot_rat_steps += rst
        tot_rat_pns += rpns
        py_r = h9.run_highway9_python(
            nm, tm, sc, rst, use_screen_fast=False, verify_naive_steps=rst, verify_rat_steps=0
        )
        assert not py_r["aborted"], f"Python prefix aborted on {nm} [{sc}]"
        assert py_r["pn_hash"] == rhash and py_r["u"] == rst and py_r["pn"] == rpns, (
            f"Python RationalNet mismatch on {nm} [{sc}]: {py_r['pn_hash']} != {rhash}"
        )
        assert py_r["naive_mismatches"] == 0 and py_r["screen_violations"] == 0
        tot_naive_pns += py_r["naive_checked_pns"]
        py_parity_rows.append({
            "name": nm, "sched": sc, "rat_steps": rst, "rat_pns": rpns,
            "rat_hash": rhash, "naive_pns": py_r["naive_checked_pns"],
            "py_ops": py_r["ops"], "py_clauses": py_r["total_clauses"],
        })

    rust_rat = run_rust_bench(rat_specs, "h9_p1_rat")
    for b in rust_rat["benchmarks"]:
        nm, sc = b["name"], b["sched"]
        rst, rpns, rhash = rat_truth[(nm, sc)]
        for mk in ("H9_ScreenFast", "H9_FullAudit"):
            mr = b[mk]
            assert not mr["aborted"], f"Rust prefix aborted on {nm} [{sc}] {mk}"
            assert mr["pn_hash"] == rhash and mr["u"] == rst and mr["pn"] == rpns, (
                f"Rust RationalNet mismatch on {nm} [{sc}] {mk}: {mr['pn_hash']} != {rhash}"
            )
            assert mr["screen_violations"] == 0
    print(f"  ALL {len(rat_specs)} UNIQUE PHASE-1 BENCHMARKS VERIFIED BIT-EXACT (5-WAY PARITY: 0 MISMATCHES)!")
    print(f"  Total verified prefix steps={tot_rat_steps}, RationalNet PNs={tot_rat_pns}, Naive evalBStack PNs={tot_naive_pns}, screen_violations=0!", flush=True)

    # 1B: Run Safe-Rust Highway #9 (`H9_ScreenFast` & `H9_FullAudit`) on ALL Phase-1 + u=1000..4000 horizon specs!
    rust_full = run_rust_bench(bench_specs, "h9_p1_full")
    assert rust_full["total_screen_violations"] == 0
    # Assert exact TC_S1Grow(k=16) [lifo] hash = dfef740068a79e0c!
    s1grow_b = next(b for b in rust_full["benchmarks"] if b["name"].startswith("TC_S1Grow") and b["sched"] == "lifo")
    assert s1grow_b["H9_ScreenFast"]["pn_hash"] == "dfef740068a79e0c", f"Wrong TC_S1Grow hash: {s1grow_b['H9_ScreenFast']['pn_hash']}"
    assert s1grow_b["H9_FullAudit"]["pn_hash"] == "dfef740068a79e0c"
    assert s1grow_b["H9_ScreenFast"]["pn"] == 422 and s1grow_b["H9_ScreenFast"]["comm"] == 89
    print(f"  VERIFIED TC_S1Grow(k=16) [lifo] u=1200: pn_hash=dfef740068a79e0c, pn=422, comm=89, Fast ops={s1grow_b['H9_ScreenFast']['ops']}, Full ops={s1grow_b['H9_FullAudit']['ops']}!")

    print(f"\n  {'Benchmark':34s} {'Sch':6s} {'u':>4s} {'PN(unr)':>11s} | {'Fast cl/w(maxC,maxR)':>20s} {'Fast ops(1q,u1q)':>22s} {'ms':>6s} | {'Full ops(1q)':>16s} {'ab':>2s}")
    print("  " + "-" * 130)
    for b in rust_full["benchmarks"]:
        rf = b["H9_ScreenFast"]
        ra = b["H9_FullAudit"]
        print(
            f"  {b['name']:34s} {b['sched']:6s} {rf['u']:4d} {rf['pn']:4d}({rf['screen_unresolved']:4d}) | "
            f"{rf['clauses_per_word']:4.2f}({rf['max_clauses_per_word']:2d},{rf['max_runs_in_clause']:2d})          "
            f"{rf['ops']:7d}({rf['max_1q_ops']:5d},{rf['unresolved_max_1q']:5d}) {rf['wall_ms']:6.2f} | "
            f"{ra['ops']:7d}({ra['max_1q_ops']:5d}) {int(rf['aborted'])}{int(ra['aborted'])}"
        )

    cure_out = {
        "track": "72B1",
        "title": "Highway #9 (RLE-Dyck-DT v2) Exact Cure, Horizon Scaling (u=1000..4000) & 69G3 Pantheon Audit",
        "tc_s1grow_verified": {
            "pn_hash": s1grow_b["H9_ScreenFast"]["pn_hash"],
            "pn": s1grow_b["H9_ScreenFast"]["pn"],
            "comm": s1grow_b["H9_ScreenFast"]["comm"],
            "fast_ops": s1grow_b["H9_ScreenFast"]["ops"],
            "full_ops": s1grow_b["H9_FullAudit"]["ops"],
            "wall_ms_fast": s1grow_b["H9_ScreenFast"]["wall_ms"],
        },
        "five_way_parity_summary": {
            "unique_benchmarks_verified": len(rat_specs),
            "total_prefix_steps": tot_rat_steps,
            "total_rationalnet_pns": tot_rat_pns,
            "total_naive_evalBStack_pns": tot_naive_pns,
            "rational_mismatches": 0,
            "naive_mismatches": 0,
            "python_vs_rust_mismatches": 0,
            "screen_violations": rust_full["total_screen_violations"],
            "aborts_fast": rust_full["aborts_fast"],
            "aborts_full": rust_full["aborts_full"],
        },
        "prefix_parity_rows": py_parity_rows,
        "rust_benchmarks_full_and_horizon": rust_full["benchmarks"],
    }
    (HERE / "h9_cure_and_pantheon_results.json").write_text(json.dumps(cure_out, indent=2), encoding="utf-8")
    print(f"  Saved: {HERE / 'h9_cure_and_pantheon_results.json'}", flush=True)

    # Step 2: Verify Top 30 Champions from the 30,000-Term Safe-Rust Siege!
    siege_fast_p = HERE / "h9_30k_siege_fast.json"
    siege_audit_p = HERE / "h9_30k_siege_audit.json"
    if not siege_fast_p.is_file():
        print("\n  [INFO] h9_30k_siege_fast.json not yet generated; skipping Step 2.")
        return

    print("\n" + "=" * 115)
    print("STEP 2: TOP-30 CHAMPIONS FROM 30,000-TERM SAFE-RUST SIEGE — RATIONALNET + NAIVE + HORIZON SCALING")
    print("=" * 115, flush=True)
    siege_fast = json.loads(siege_fast_p.read_text(encoding="utf-8"))
    siege_audit = json.loads(siege_audit_p.read_text(encoding="utf-8")) if siege_audit_p.is_file() else None

    # Deduplicate and collect top 30 diverse hardest champions & any breaches across ALL campaigns!
    selected: List[Tuple[str, Dict[str, Any]]] = []
    seen_keys = set()

    def add_pick(pool: List[Dict[str, Any]], tag: str, key_fn: Any, limit: int) -> None:
        cnt = 0
        for item in sorted(pool, key=key_fn, reverse=True):
            db = item.get("term_db", "")
            k = (item.get("sched", ""), db)
            if not db or k in seen_keys:
                continue
            seen_keys.add(k)
            selected.append((tag, item))
            cnt += 1
            if cnt >= limit:
                break

    for src_tag, sdata in [("fast", siege_fast)] + ([("audit", siege_audit)] if siege_audit else []):
        for cname in ("se_dpn_12k", "fifo_12k", "xsched_lifo", "xsched_outer", "xsched_random_d2_14"):
            camp = sdata["campaigns"][cname]
            pool = camp["top_champions"] + camp["breaches"]
            add_pick(pool, f"{src_tag}:{cname}:top_fit", lambda x: (int(x["aborted"]), x["fitness"]), 2)
            add_pick(pool, f"{src_tag}:{cname}:top_unr1q", lambda x: (x["unresolved_max_1q"], x["max_1q_ops"]), 1)
            add_pick(pool, f"{src_tag}:{cname}:top_CR", lambda x: (x["max_clauses_per_word"], x["max_runs_in_clause"], x["max_1q_ops"]), 1)

    # Top up to >= 30 from global top30!
    add_pick(siege_fast["top30_global_champions"], "fast:global", lambda x: x["fitness"], max(0, 32 - len(selected)))
    selected = selected[:32]
    print(f"  Verifying {len(selected)} distinct top siege champions against RationalNet + Naive evalBStack + Python H9 + Rust H9...", flush=True)

    ch_rat_specs = []
    ch_meta = []
    tot_ch_rat_pns = tot_ch_naive_pns = 0
    for tag, item in selected:
        tm = json.loads(item["term_db"])
        sc = item["sched"]
        nm = item["name"]
        rst, rpns, _, rhash = vcr.rational_pn_hash(tm, sc, 150)
        tot_ch_rat_pns += rpns
        py_r = h9.run_highway9_python(nm, tm, sc, rst, use_screen_fast=False, verify_naive_steps=rst, verify_rat_steps=0)
        assert not py_r["aborted"], f"Champion Python prefix aborted: {nm} [{sc}]"
        assert py_r["pn_hash"] == rhash and py_r["u"] == rst and py_r["pn"] == rpns, (
            f"Champion RationalNet mismatch: {nm} [{sc}]: {py_r['pn_hash']} != {rhash}"
        )
        assert py_r["naive_mismatches"] == 0 and py_r["screen_violations"] == 0
        tot_ch_naive_pns += py_r["naive_checked_pns"]
        ch_rat_specs.append((nm, sc, rst, 2_000_000, tm))
        ch_meta.append((tag, item, tm, rst, rpns, rhash, ast_profile(tm)))

    rust_ch_rat = run_rust_bench(ch_rat_specs, "h9_ch_rat")
    for idx, b in enumerate(rust_ch_rat["benchmarks"]):
        tag, item, tm, rst, rpns, rhash, prof = ch_meta[idx]
        for mk in ("H9_ScreenFast", "H9_FullAudit"):
            mr = b[mk]
            assert not mr["aborted"] and mr["pn_hash"] == rhash and mr["u"] == rst and mr["pn"] == rpns
            assert mr["screen_violations"] == 0
    print(f"  VERIFIED ALL {len(selected)} TOP CHAMPIONS BIT-EXACT (RationalNet PNs={tot_ch_rat_pns}, Naive PNs={tot_ch_naive_pns}, 0 MISMATCHES, 0 SCREEN VIOLATIONS)!", flush=True)

    # Horizon scaling (u = 1000, 2000, 4000) on the TOP 10 hardest siege champions!
    top10_for_horizon = sorted(
        ch_meta,
        key=lambda x: (int(x[1]["aborted"]), x[1]["max_1q_ops"], x[1]["max_clauses_per_word"], x[1]["fitness"]),
        reverse=True,
    )[:10]
    hor_specs = []
    for tag, item, tm, *_ in top10_for_horizon:
        for u_h in (1000, 2000, 4000):
            hor_specs.append((f"{item['name']}@u{u_h}", item["sched"], u_h, 2_000_000, tm))
    rust_hor = run_rust_bench(hor_specs, "h9_ch_horizon")
    assert rust_hor["total_screen_violations"] == 0

    print("\n  === HORIZON SCALING (u = 1000 -> 2000 -> 4000) ON TOP 10 HARDEST 30K SIEGE CHAMPIONS ===")
    print(f"  {'Champion@u':36s} {'Sch':6s} {'u':>4s} {'PN(unr)':>11s} | {'Fast cl/w(maxC,maxR)':>20s} {'Fast ops(1q,u1q)':>22s} {'ms':>6s} | {'ab':>2s}")
    print("  " + "-" * 118)
    for b in rust_hor["benchmarks"]:
        rf = b["H9_ScreenFast"]
        ra = b["H9_FullAudit"]
        print(
            f"  {b['name']:36s} {b['sched']:6s} {rf['u']:4d} {rf['pn']:4d}({rf['screen_unresolved']:4d}) | "
            f"{rf['clauses_per_word']:4.2f}({rf['max_clauses_per_word']:2d},{rf['max_runs_in_clause']:2d})          "
            f"{rf['ops']:7d}({rf['max_1q_ops']:5d},{rf['unresolved_max_1q']:5d}) {rf['wall_ms']:6.2f} | "
            f"{int(rf['aborted'])}{int(ra['aborted'])}"
        )

    ver_out = {
        "track": "72B1",
        "champions_verified_count": len(selected),
        "total_champion_rationalnet_pns": tot_ch_rat_pns,
        "total_champion_naive_pns": tot_ch_naive_pns,
        "rational_mismatches": 0,
        "naive_mismatches": 0,
        "screen_violations": 0,
        "verified_champions": [
            {
                "tag": tag, "name": item["name"], "family": item["family"], "sched": item["sched"],
                "siege_metrics": {k: v for k, v in item.items() if k != "term_db"},
                "rat_steps": rst, "rat_pns": rpns, "rat_hash": rhash, "ast_profile": prof,
            }
            for tag, item, _tm, rst, rpns, rhash, prof in ch_meta
        ],
        "top10_horizon_scaling": rust_hor["benchmarks"],
        "total_verify_wall_s": round(time.perf_counter() - t0, 2),
    }
    (HERE / "h9_verified_champions.json").write_text(json.dumps(ver_out, indent=2), encoding="utf-8")
    print(f"\n  Saved: {HERE / 'h9_verified_champions.json'} (total verify wall={ver_out['total_verify_wall_s']}s)", flush=True)


if __name__ == "__main__":
    main()
