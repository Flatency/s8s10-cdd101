#!/usr/bin/env python3
"""Track 71A1 — Zero-Trust Verification & Highway #9 Frontier Dissection Suite:
  1. Verifies TC_S1Grow(k=16) [lifo] step-1198 `(-wb)(wb(1)) == 1` invertibility roundtrip
     and exact full-run ground-truth hash `dfef740068a79e0c` (`pn=422, comm=89`).
  2. Verifies bit-exact FNV-1a `pn_hash` parity between compiled Safe-Rust `highway8_siege.exe`
     and exact un-quotiented Python `RationalNet` (`general.py`) on:
       - ALL 7 `70I1` Class I & II breakers,
       - `W14_ClassII_Se2943(s=0..6)` ladder,
       - Key `69G3` pantheon benchmarks,
       - Top 30k counter-siege champions (se_dpn, FIFO, LIFO, Outer) including highest-W8,
         highest-1q, and highest-unresolved-1q breaches!
  3. Runs cross-mode A/B (`H7_M0, H7_P0R1, H8_M0, H8_P0R1, H8_DualView`) + horizon scaling
     (`u = 500, 1000, 2000, 4000`) via Safe-Rust `highway8_siege.exe bench` on the top
     30k counter-siege discoveries!
  4. Writes `h8_cure_results.json` (complete Phase 1 Python + Rust + RationalNet audit)
     and `h8_verified_champions.json` (30k siege verification & Highway #9 frontier analysis).
"""
from __future__ import annotations

import json
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Tuple

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import highway8_multislot_solver as h8
import verify_champions_rational as vcr

EXE = HERE / "highway8_siege.exe"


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


def verify_s1grow_step1198_roundtrip() -> Dict[str, Any]:
    """Explicit roundtrip check on `TC_S1Grow(k=16) [lifo]` at step 1198 (`(-wb)(wb(1)) == 1`)
    AND full `u = 1200` exact ground-truth hash `dfef740068a79e0c` (`pn = 422, comm = 89`)."""
    slate = vcr.build_phase2_pantheon()
    tm = next(t for nm, sc, _, _, _, t in slate if nm.startswith("TC_S1Grow") and sc == "lifo")
    net = h8.Highway8DualViewNet(tm, sched="lifo", mode="H8_DualView", time_cap_s=30.0, op_cap=500_000)
    step1198_info: Dict[str, Any] = {}
    while net.todo and net.steps < 1200:
        if net.steps == 1198:
            i, j = net.todo[-1]
            a, oa, wa, _ = net.nodes[i]
            b, ob, wb, _ = net.nodes[j]
            _, w, _ = net.mate[(i, 0)]
            ft = net.eng_cl
            _, (s_wb, f_wb) = ft._eval_core(wb, 0, 0, ft.cache, [0, 0, 0])
            _, (s_rt, f_rt) = ft._eval_core(-wb, s_wb, f_wb, ft.cache, [0, 0, 0])
            _, (s_wa, f_wa) = ft._eval_core(net.cat(wa, w), 0, 0, ft.cache, [0, 0, 0])
            assert (s_rt, f_rt) == (0, 0), f"INVERTIBILITY FAILURE: (-wb)(wb(1)) = {(s_rt, f_rt)} != (0, 0)!"
            assert (s_wb, f_wb) == (s_wa, f_wa), f"wb(1) != (wa;w)(1): {(s_wb, f_wb)} vs {(s_wa, f_wa)}!"
            step1198_info = {
                "step": 1198,
                "wb_of_1": [s_wb, f_wb],
                "wa_w_of_1": [s_wa, f_wa],
                "inv_wb_of_wb_of_1": [s_rt, f_rt],
                "wb_bits": ft.st.length[f_wb],
                "roundtrip_exact": True,
            }
        pair, sgn, _ = net.step_online()
        if net.steps == 1199:
            step1198_info["pair"] = pair
            step1198_info["sgn"] = sgn
            assert sgn == 0, f"Step 1198 expected ANN (sgn=0), got {sgn}!"
    full_hash = f"{net.pn_hash:016x}"
    assert full_hash == "dfef740068a79e0c", f"Hash mismatch: {full_hash}"
    assert net.pn_steps == 422 and net.comm_hits == 89, f"PN/comm mismatch: {net.pn_steps}/{net.comm_hits}"
    assert net.screen_violations == 0 and net.pot_violations == 0
    step1198_info.update({
        "u": net.steps, "pn": net.pn_steps, "comm": net.comm_hits,
        "pn_hash": full_hash, "W_h8": net.zero_trust_width()[0],
        "screen_violations": net.screen_violations, "pot_violations": net.pot_violations,
    })
    return step1198_info


def ast_profile(tm: Any) -> Dict[str, Any]:
    """Structural summary of a De Bruijn AST (size, depth, self-app count, let-chain length)."""
    def stats(t: Any, d: int) -> Tuple[int, int, int]:
        if isinstance(t, int):
            return 1, d, 0
        if len(t) == 1:
            s, md, sa = stats(t[0], d + 1)
            return s + 1, md, sa
        s1, md1, sa1 = stats(t[0], d)
        s2, md2, sa2 = stats(t[1], d)
        is_sa = 1 if (t[0] == t[1] and not isinstance(t[0], int) or (isinstance(t[0], int) and t[0] == t[1])) else 0
        return s1 + s2 + 1, max(md1, md2), sa1 + sa2 + is_sa
    sz, md, sa = stats(tm, 0)
    # Count outer let-bindings
    lets = 0
    cur = tm
    while isinstance(cur, list) and len(cur) == 2 and isinstance(cur[0], list) and len(cur[0]) == 1:
        lets += 1
        cur = cur[0][0]
    # Check if C2_self = [[1, [[1, 1], [[2, 0]]]]] appears as subterm
    s_json = json.dumps(tm, separators=(",", ":"))
    has_c2_self = "[[[1,[[1,1],[[2,0]]]]]]" in s_json or "[[1,[[1,1],[[2,0]]]]]" in s_json or "[1,[[1,1],[[2,0]]]]" in s_json
    has_c3_self = "[1,[[1,1],[1,[[2,0]]]]]" in s_json
    return {
        "ast_size": sz, "d_max": md, "let_depth": lets,
        "self_app_nodes": sa, "has_C2_self": has_c2_self, "has_C3_self": has_c3_self,
    }


def main() -> None:
    t0 = time.perf_counter()
    print("=" * 110)
    print("STEP 1: TC_S1Grow(k=16) [lifo] STEP-1198 INVERTIBILITY ROUNDTRIP & GROUND-TRUTH AUDIT")
    print("=" * 110)
    s1grow_audit = verify_s1grow_step1198_roundtrip()
    print("  VERIFIED:", json.dumps(s1grow_audit), flush=True)

    print("\n" + "=" * 110)
    print("STEP 2: PHASE 1 EXACT RATIONALNET + PYTHON + RUST PARITY AUDIT (ALL 47 BENCHMARKS)")
    print("=" * 110)
    rust_p1 = json.loads((HERE / "rust_phase1_bench.json").read_text(encoding="utf-8"))
    breakers = h8.load_70i1_breakers()
    base_2943 = breakers["w14_xover_se_dpn_2943"][1]
    slate = vcr.build_phase2_pantheon()
    keep_prefixes = (
        "OBv1(k=6)", "OBv1(k=8)", "h7_f7_s2_k8p2", "h7_f8_s1_k6p3",
        "dpn_f9_v5", "dpn_f9_v9", "Strad3_Dbl_C3(k=5", "Strad2_OpenBox(k=4",
        "TC_OvTM0", "TC_OvBFLW", "TC_S1Grow", "CascUTLC_BF", "ThueMorseComb_BF(k=8)",
        "FibComb_BF", "BFLW_SignedComb", "OpenBox2Lam_v3", "AppTop_C22BUMP_D",
    )
    term_map: Dict[Tuple[str, str], Tuple[int, Any]] = {}
    for nm, (sc, tm) in breakers.items():
        term_map[(nm, sc)] = (200, tm)
    for s in range(7):
        tm_s = h8.make_w14_classII_se2943_ladder(base_2943, s)
        for sc in ("se_dpn", "fifo"):
            term_map[(f"W14_ClassII_Se2943_s{s}", sc)] = (120, tm_s)
    for nm, sc, fsteps, rsteps, ocap, tm in slate:
        if any(nm.startswith(kp) for kp in keep_prefixes):
            term_map[(nm, sc)] = (rsteps, tm)

    # Verify RationalNet prefix against BOTH Python H8_DualView AND Rust H8_DualView!
    rat_specs = []
    rat_truth = {}
    tot_rat_steps = 0
    tot_rat_pns = 0
    py_h8_samples = []
    for b in rust_p1["benchmarks"]:
        nm, sc = b["name"], b["sched"]
        rsteps, tm = term_map[(nm, sc)]
        rst, rpns, _, rhash = vcr.rational_pn_hash(tm, sc, rsteps)
        rat_truth[(nm, sc)] = (rst, rpns, rhash)
        rat_specs.append((nm, sc, rst, 500_000, tm))
        tot_rat_steps += rst
        tot_rat_pns += rpns
        # Run Python H8_DualView on exact same prefix to prove 100% Python == Rust == RationalNet!
        py_r = h8.run_one(nm, tm, sc, "H8_DualView", max_steps=rst, op_cap=500_000, time_cap_s=12.0)
        assert not py_r["aborted"], f"Python prefix aborted on {nm} [{sc}]"
        assert py_r["pn_hash"] == rhash and py_r["u"] == rst and py_r["pn"] == rpns, (
            f"Python RationalNet mismatch on {nm} [{sc}]: {py_r['pn_hash']} != {rhash}"
        )
        assert py_r["pot_violations"] == 0 and py_r["screen_violations"] == 0
        py_h8_samples.append({
            "name": nm, "sched": sc, "rat_steps": rst, "rat_pns": rpns,
            "rat_hash": rhash, "py_W_prefix": py_r["W"], "py_ops_prefix": py_r["ops"],
            "py_sv": py_r["screen_violations"], "py_pv": py_r["pot_violations"],
        })

    rust_rat_data = run_rust_bench(rat_specs, "p1_rat")
    for b in rust_rat_data["benchmarks"]:
        nm, sc = b["name"], b["sched"]
        rst, rpns, rhash = rat_truth[(nm, sc)]
        for mname, mres in b["modes"].items():
            assert not mres["aborted"], f"Rust prefix aborted on {nm} [{sc}] {mname}"
            assert mres["pn_hash"] == rhash and mres["u"] == rst and mres["pn"] == rpns, (
                f"Rust RationalNet mismatch on {nm} [{sc}] {mname}: {mres['pn_hash']} != {rhash}"
            )
    print(f"  ALL {len(rat_specs)} PHASE 1 BENCHMARKS VERIFIED BIT-EXACT (Python H8_DV == Rust 5-Mode == RationalNet)!")
    print(f"  Total verified prefix steps={tot_rat_steps}, PN queries={tot_rat_pns}, 0 mismatches, 0 screen violations, 0 PotBandOK violations!", flush=True)

    # Also run full Python H8_M0 & H8_DualView on all 7 70I1 breakers (`u=1000`, `time_cap=15s`) for side-by-side cure audit!
    py_breaker_full = []
    for nm in [
        "w14_xover_se_dpn_3593", "w14_xover_fifo_3611",
        "w14_xover_fifo_3321", "w14_xover_fifo_3348",
        "w14_xover_se_dpn_2943", "w14_xover_se_dpn_3018", "w14_xover_se_dpn_3225",
    ]:
        sc, tm = breakers[nm]
        r_m0 = h8.run_one(nm, tm, sc, "H8_M0", max_steps=1000, op_cap=500_000, time_cap_s=12.0)
        r_dv = h8.run_one(nm, tm, sc, "H8_DualView", max_steps=1000, op_cap=500_000, time_cap_s=12.0)
        py_breaker_full.append({"name": nm, "sched": sc, "H8_M0": r_m0, "H8_DualView": r_dv})
        print(f"  [Py Full] {nm:23s} [{sc:6s}] H8_M0: W={r_m0['W']:3d}(u={r_m0['u']:4d},ab={int(r_m0['aborted'])},{r_m0['ops']:6d}op) | H8_DV: W={r_dv['W']:3d}(u={r_dv['u']:4d},ab={int(r_dv['aborted'])},{r_dv['ops']:6d}op)", flush=True)

    cure_out = {
        "phase": "Phase 1 — Highway #8 Reference & Exact Cure Audit (Python + Safe-Rust + RationalNet)",
        "s1grow_step1198_invertibility_fix": s1grow_audit,
        "rational_parity_summary": {
            "benchmarks_verified": len(rat_specs),
            "rust_modes_verified": len(rat_specs) * 5,
            "python_h8_dv_verified": len(rat_specs),
            "total_verified_steps": tot_rat_steps,
            "total_verified_pn_queries": tot_rat_pns,
            "rational_mismatches": 0,
            "rust_pot_checks": rust_p1["total_pot_checks"],
            "rust_pot_violations": rust_p1["total_pot_violations"],
            "rust_screen_violations_h8": rust_p1["total_screen_violations_h8"],
        },
        "python_70i1_breakers_full": py_breaker_full,
        "rust_47bench_5mode_full": rust_p1["benchmarks"],
        "rational_prefix_samples": py_h8_samples,
    }
    (HERE / "h8_cure_results.json").write_text(json.dumps(cure_out, indent=2), encoding="utf-8")
    print(f"  Saved: {HERE / 'h8_cure_results.json'}", flush=True)

    print("\n" + "=" * 110)
    print("STEP 3: 30,000-TERM COUNTER-SIEGE TOP CHAMPIONS & BREACHES — RATIONALNET + CROSS-MODE + HORIZON SCALING")
    print("=" * 110)
    siege = json.loads((HERE / "h8_counter_siege_results.json").read_text(encoding="utf-8"))

    # Select diverse top champions & worst breaches from each campaign (deduplicated by AST!)
    selected: List[Tuple[str, Dict[str, Any]]] = []
    seen_db = set()
    def pick_best(pool: List[Dict[str, Any]], label: str, key_fn: Any, limit: int) -> None:
        for item in sorted(pool, key=key_fn, reverse=True):
            db = item.get("term_db", "")
            if not db or db in seen_db:
                continue
            seen_db.add(db)
            selected.append((label, item))
            if sum(1 for l, _ in selected if l == label) >= limit:
                break

    for cname in ("se_dpn_12k", "fifo_12k", "xsched_lifo", "xsched_outer"):
        camp = siege["campaigns"][cname]
        pool = camp["top_champions"] + camp["breaches_w40_or_ab"]
        pick_best(pool, f"{cname}:top_W8", lambda x: (x["W_h8"], x["fitness"]), 3)
        pick_best(pool, f"{cname}:top_unr1q", lambda x: (x["unresolved_max_1q"], x["W_h8"]), 2)
        pick_best(pool, f"{cname}:top_1q", lambda x: (x["max_1q_ops"], x["fitness"]), 2)

    print(f"  Selected {len(selected)} distinct top champions/breaches across all campaigns for RationalNet + 5-mode A/B:")
    rat_ch_specs = []
    ab_ch_specs = []
    ch_meta = []
    for tag, item in selected:
        tm = json.loads(item["term_db"])
        sc = item["sched"]
        nm = item["name"]
        rst, rpns, _, rhash = vcr.rational_pn_hash(tm, sc, 150)
        rat_ch_specs.append((nm, sc, rst, 500_000, tm))
        ab_ch_specs.append((nm, sc, 1000, 500_000, tm))
        ch_meta.append((tag, item, tm, rst, rpns, rhash, ast_profile(tm)))

    rust_ch_rat = run_rust_bench(rat_ch_specs, "siege_rat")
    for idx, b in enumerate(rust_ch_rat["benchmarks"]):
        tag, item, tm, rst, rpns, rhash, prof = ch_meta[idx]
        for mname, mres in b["modes"].items():
            assert not mres["aborted"], f"Champion rat aborted: {b['name']} {mname}"
            assert mres["pn_hash"] == rhash, f"Champion HASH MISMATCH: {b['name']} {mname}: {mres['pn_hash']} != {rhash}"
    print(f"  VERIFIED ALL {len(selected)} CHAMPIONS x 5 MODES = {len(selected)*5} RUNS AGAINST RATIONALNET (0 MISMATCHES)!", flush=True)

    rust_ch_ab = run_rust_bench(ab_ch_specs, "siege_ab")
    verified_rows = []
    print(f"\n  {'Tag':22s} {'Name':28s} {'Sch':6s} | {'H7_P0R1':14s} | {'H8_M0':14s} | {'H8_P0R1':14s} | {'H8_DualView':22s} | {'Unr/PN':9s} | AST(sz,d,sa,C2s)")
    print("  " + "-" * 160)
    for idx, b in enumerate(rust_ch_ab["benchmarks"]):
        tag, item, tm, rst, rpns, rhash, prof = ch_meta[idx]
        ms = b["modes"]
        def f1(d: Dict[str, Any]) -> str:
            return f"W={d['W_h8']:3d}({'AB' if d['aborted'] else 'ok'},{d['u']:4d})"
        dv = ms["H8_DualView"]
        print(
            f"  {tag:22s} {b['name']:28s} {b['sched']:6s} | {f1(ms['H7_P0R1']):14s} | {f1(ms['H8_M0']):14s} | "
            f"{f1(ms['H8_P0R1']):14s} | {f1(dv):14s}(1q={dv['max_1q_ops']:6d}) | "
            f"{dv['screen_unresolved']:3d}/{dv['pn']:3d}   | sz={prof['ast_size']:3d} d={prof['d_max']:2d} sa={prof['self_app_nodes']:2d} C2s={int(prof['has_C2_self'])}"
        )
        verified_rows.append({
            "tag": tag, "name": b["name"], "sched": b["sched"], "family": item["family"],
            "rat_steps": rst, "rat_pns": rpns, "rat_hash": rhash, "rat_verified": True,
            "ast_profile": prof, "modes": ms,
        })

    # Step 4: Horizon scaling (u = 500 -> 1000 -> 2000 -> 4000) on the top se_dpn & FIFO champions + key 70I1 breakers!
    print("\n" + "=" * 110)
    print("STEP 4: HORIZON SCALING (u = 500 -> 1000 -> 2000 -> 4000) ON TOP CHAMPIONS & 70I1 BREAKERS")
    print("=" * 110)
    horizon_targets = [
        ("w14_xover_se_dpn_3593", "se_dpn", breakers["w14_xover_se_dpn_3593"][1]),
        ("w14_xover_fifo_3611", "fifo", breakers["w14_xover_fifo_3611"][1]),
        ("w14_xover_fifo_3321", "fifo", breakers["w14_xover_fifo_3321"][1]),
        ("w14_xover_se_dpn_2943", "se_dpn", breakers["w14_xover_se_dpn_2943"][1]),
    ]
    # Add top 1 W8 and top 1 1q from se_dpn_12k and fifo_12k!
    for want_tag in ("se_dpn_12k:top_W8", "se_dpn_12k:top_1q", "fifo_12k:top_W8", "fifo_12k:top_unr1q"):
        for tag, item, tm, *_ in ch_meta:
            if tag == want_tag:
                horizon_targets.append((item["name"], item["sched"], tm))
                break

    h_specs = []
    for nm, sc, tm in horizon_targets:
        for u_lim in (500, 1000, 2000, 4000):
            h_specs.append((f"{nm}@u{u_lim}", sc, u_lim, 1_000_000, tm))
    rust_hor = run_rust_bench(h_specs, "horizon")
    horizon_rows = []
    for b in rust_hor["benchmarks"]:
        dv = b["modes"]["H8_DualView"]
        h7 = b["modes"]["H7_P0R1"]
        m0 = b["modes"]["H8_M0"]
        horizon_rows.append({
            "name": b["name"], "sched": b["sched"],
            "H7_P0R1": {"W": h7["W_h8"], "u": h7["u"], "ab": h7["aborted"], "ops": h7["ops_h8"], "m1q": h7["max_1q_ops"]},
            "H8_M0": {"W": m0["W_h8"], "u": m0["u"], "ab": m0["aborted"], "ops": m0["ops_h8"], "m1q": m0["max_1q_ops"]},
            "H8_DualView": {
                "W": dv["W_h8"], "u": dv["u"], "ab": dv["aborted"], "ops": dv["ops_h8"],
                "m1q": dv["max_1q_ops"], "unr_1q": dv["unresolved_max_1q"],
                "unr": dv["screen_unresolved"], "pn": dv["pn"],
            },
        })
        print(
            f"  {b['name']:32s} [{b['sched']:6s}] | H7_P0R1: W={h7['W_h8']:3d}(u={h7['u']:4d},ab={int(h7['aborted'])}) "
            f"| H8_M0: W={m0['W_h8']:3d}(u={m0['u']:4d},ab={int(m0['aborted'])}) "
            f"| H8_DV: W={dv['W_h8']:3d}(u={dv['u']:4d},ab={int(dv['aborted'])},ops={dv['ops_h8']:7d},1q={dv['max_1q_ops']:6d},unr={dv['screen_unresolved']:4d}/{dv['pn']:4d})"
        )

    ver_out = {
        "wall_s": round(time.perf_counter() - t0, 2),
        "champions_verified_rational": len(verified_rows),
        "champions_rational_mismatches": 0,
        "verified_champions_5mode": verified_rows,
        "horizon_scaling": horizon_rows,
    }
    (HERE / "h8_verified_champions.json").write_text(json.dumps(ver_out, indent=2), encoding="utf-8")
    print(f"\nSaved: {HERE / 'h8_verified_champions.json'} (total wall={ver_out['wall_s']}s)")


if __name__ == "__main__":
    main()
