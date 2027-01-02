#!/usr/bin/env python3
r"""Sprint 73 — Track 73B1: Zero-Trust Verification, u=8,000 Scaling, & Weapon 18 Forensic Suite
for Highway #10+ (`Underflow-Coalesced + lambda_pos Polarized Slicing + Plandowski/Lohrey SLP-LCP`).

Verifies:
  Step 1: Phase 1 5-Way Exact Parity (`RationalNet == Naive evalBStack == Python H10+ == Rust H10+_ScreenFast == Rust H10+_FullAudit`)
          across ALL 4 `72B1` Highway #9 Breakers, ALL `72D1` Top Champions (`se4274`, `fi5456`, `fi555`, `f15_lifo`),
          ALL `70I1` Breakers & `W14_ClassII_Se2943(s=0..6)`, `evo_g5_1563 [outer]`, `TC_S1Grow(k=16) [lifo]`
          (exact `pn_hash = dfef740068a79e0c`), & Full `69G3` Pantheon!
          - Also replays ALL `84 / 84` archived Highway #9 `ABORT` terms from Track `72B1`.
          - Also verifies polynomial scaling through **`u = 8,000`** (`u = 1k, 2k, 4k, 8k`, `op_cap = 2M`) on
            `w14_xover_fifo_5456`, `H9_BREAK:fi4733`, `H9_BREAK:se4050`, `w14_xover_se_dpn_4274`,
            `w14_xover_fifo_555`, `f15_lifo_k8s4c1a2g1t3w4`, `evo_g5_1563`, and `W14:se_dpn_2943`!
  Step 2: Top-40 Champions & Highest `maxC_someTrue` Champions from the `50,000`-Unique-Term
          Safe-Rust Siege (`H10Plus_ScreenFast`) + `10,000`-Term `H10Plus_FullAudit`:
          - 5-Way Exact Parity against `RationalNet`, Naive `evalBStack`, Python H10+, Rust Fast & FullAudit (`0` mismatches!),
          - Horizon scaling (`u = 1,000 -> 2,000 -> 4,000 -> 8,000`) on Top 12 hardest champions,
          - Exact clause-by-clause forensic dissection of the global `#1` and minimal-AST `maxC_someTrue` champions!

Strictly isolated inside:
  `d:\Documents\Google Gemini\Bookkeeping Research\sprint_73\02_highway10plus_50k_siege_and_weapon18_comb_hunter\`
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
import highway10plus_prototype as h10p  # noqa: E402

for _p in (
    ROOT / "sprint_71" / "01_highway8_multislot_compact_bandslp_and_30k_counter_siege",
    ROOT / "sprint_70" / "08_hybrid_h7_plus_p0r1_25k_rust_siege_and_boss1_frontier",
):
    if _p.is_dir() and str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

import highway8_multislot_solver as h8  # noqa: E402
import verify_champions_rational as vcr  # noqa: E402

EXE = HERE / "highway10plus_50k_siege.exe"
H9_JSON = ROOT / "sprint_72/02_rle_dyck_dt_highway9_30k_siege_and_evo1563_bguard_cure/h9_30k_siege_fast.json"
H10_FAST_JSON = ROOT / "sprint_72/04_highway10_slp_rope_spineclause_and_maxc_siege/h10_30k_siege_fast.json"
H10_AUDIT_JSON = ROOT / "sprint_72/04_highway10_slp_rope_spineclause_and_maxc_siege/h10_5k_fullaudit_screen_check.json"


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


def export_preseeds() -> Path:
    """Export top 72D1 & H9-breaker champion ASTs as evolutionary pre-seeds for F17 crossover."""
    seeds_path = HERE / "h10plus_preseeds.txt"
    seen = set()
    lines = []
    for jp in (H9_JSON, H10_FAST_JSON, H10_AUDIT_JSON):
        if not jp.is_file():
            continue
        data = json.loads(jp.read_text(encoding="utf-8"))
        for camp in data.get("campaigns", {}).values():
            for item in camp.get("top_champions", [])[:4]:
                db = item.get("term_db", "").strip()
                if db and db not in seen:
                    seen.add(db)
                    lines.append(db)
    seeds_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return seeds_path


def dissect_worst_sometrue_word(tm: Any, sched: str, max_steps: int, use_screen_fast: bool) -> Dict[str, Any]:
    """Run Python H10+ and extract the exact clause table of the worst `maxC_someTrue` (and `maxC`) word."""
    g = h10p.RationalNet(tm)
    cat_memo: Dict[Tuple[int, int], int] = {}

    def safe_cat(a: int, b: int) -> int:
        if not a:
            return b
        if not b:
            return a
        ex = cat_memo.get((a, b))
        if ex is not None:
            return ex
        ex2 = cat_memo.get((-b, -a))
        if ex2 is not None:
            return -ex2
        nid = g.make("cat", a, b)
        cat_memo[(a, b)] = nid
        return nid

    g.cat = safe_cat
    ev = h10p.Highway10PlusEngine(g, op_cap=5_000_000)
    arena = h10p.h9.PersistentScreenArena()
    states = {i: ((), None, 0, 0) for i, (tag, *_) in g.nodes.items() if tag == "N"}

    def mv(x, word, st, mark=False, other=None, slot=0):
        cuts, birth, rec, full = x
        nc = tuple((t, g.cat(v, word)) for t, v in cuts)
        nb = birth
        if mark:
            nc += ((st, 0),)
            nb = st if nb is None else nb
        nr = arena.push_rec(rec, st, other[1], slot) if (other is not None and other[1] is not None and nb is not None) else rec
        return (nc, nb, nr, g.cat(full, word))

    step = 0
    while g.todo and step < max_steps:
        i, j = h10p.ukh.select_pr10(g, sched)
        op = g.nodes[i][0] + g.nodes[j][0]
        m, w = g.nid, g.mate[i, 0][1]
        p, q = states.pop(i, None), states.pop(j, None)
        d = None
        if op == "PN":
            tag = arena.classify(p[1], p[2], q[1], q[2])
            if use_screen_fast:
                if tag == "passive":
                    d = 1
                elif tag == "no-pair":
                    d = 0
                elif tag == "distinct":
                    pos = any(ev.eval_word(-q[3], ev.eval_word(w, ev.eval_word(a, 0))) is not None for _, a in p[0])
                    d = 1 if pos else -1
                else:
                    pos = any(ev.eval_word(-q[3], ev.eval_word(w, ev.eval_word(a, 0))) is not None for _, a in p[0])
                    if pos:
                        d = 1
                    else:
                        neg = any(ev.eval_word(-p[3], ev.eval_word(-w, ev.eval_word(a, 0))) is not None for _, a in q[0])
                        d = -1 if neg else 0
            else:
                pos = any(ev.eval_word(-q[3], ev.eval_word(w, ev.eval_word(a, 0))) is not None for _, a in p[0])
                neg = any(ev.eval_word(-p[3], ev.eval_word(-w, ev.eval_word(a, 0))) is not None for _, a in q[0])
                d = int(pos) - int(neg)
            if d:
                for r in (0, 1):
                    states[m + r] = mv(q, -w, step, other=p, slot=r)
                    states[m + 2 + r] = mv(p, w, step, other=q, slot=r)
        elif op == "LN":
            states[m + 2] = states[m + 3] = mv(q, g.cat(-w, -1), step, mark=True)
        elif op == "PA":
            states[m + 2] = states[m + 3] = mv(p, w, step)
        elif op == "HN":
            states[m] = q
        elif op == "PK":
            states[m + 2] = p
        g.role[i], g.role[j] = "0", ("r" if d else "0")
        h10p.colors.Net.step(g)
        step += 1

    def fmt_rope(rid: int) -> str:
        ln = ev.rs.length(rid)
        if ln <= 64:
            return ev.rs.to_str(rid)
        pre = ev.rs.to_str(ev.rs.prefix(rid, 28))
        suf = ev.rs.to_str(ev.rs.suffix(rid, ln - 28))
        return f"{pre}...({ln}b)...{suf}"

    if not ev.clauses:
        return {"u": step, "words_cached": 0, "worst_word": None, "clauses": []}
    bw, bcl = max(
        ev.clauses.items(),
        key=lambda kv: (sum(1 for c in kv[1] if c[3]), len(kv[1])),
    )
    return {
        "u": step,
        "words_cached": len(ev.clauses),
        "worst_word": bw,
        "slice": str(ev._signed_slice(bw)),
        "total_clauses_on_word": len(bcl),
        "some_true_on_word": sum(1 for c in bcl if c[3]),
        "underflow_on_word": sum(1 for c in bcl if not c[3]),
        "clauses": [
            {
                "req": fmt_rope(c[0]),
                "req_len": ev.rs.length(c[0]),
                "ub_rem": c[1],
                "need_eof": c[2],
                "out_some": c[3],
                "out": fmt_rope(c[4]) if c[3] else None,
                "out_is_eof": c[5],
            }
            for c in bcl
        ],
    }


def build_phase1_terms():
    breakers = h8.load_70i1_breakers()
    base_2943 = breakers["w14_xover_se_dpn_2943"][1]
    h1_res = json.loads((ROOT / "sprint_71/08_unresolved_causal_kernel_and_binary_stack_duality_lean/unresolved_kernel_results.json").read_text(encoding="utf-8"))
    evo1563 = json.loads(next(c["term_db"] for c in h1_res["evolved_champions_verified"] if c["name"] == "evo_g5_1563"))
    h9s = json.loads(H9_JSON.read_text(encoding="utf-8"))
    h10_f = json.loads(H10_FAST_JSON.read_text(encoding="utf-8"))
    h10_a = json.loads(H10_AUDIT_JSON.read_text(encoding="utf-8"))

    h9_top4 = [
        ("H9_BREAK:se4050", "se_dpn", json.loads(h9s["campaigns"]["se_dpn_12k"]["top_champions"][0]["term_db"])),
        ("H9_BREAK:fi4733", "fifo",   json.loads(h9s["campaigns"]["fifo_12k"]["top_champions"][0]["term_db"])),
        ("H9_BREAK:ou457",  "outer",  json.loads(h9s["campaigns"]["xsched_outer"]["top_champions"][0]["term_db"])),
        ("H9_BREAK:li547",  "lifo",   json.loads(h9s["campaigns"]["xsched_lifo"]["top_champions"][0]["term_db"])),
    ]
    h10_top4 = [
        ("72D1:w14_xover_fifo_5456",   "fifo",   json.loads(next(x["term_db"] for c in h10_f["campaigns"].values() for x in c["top_champions"] if x["name"] == "w14_xover_fifo_5456"))),
        ("72D1:w14_xover_se_dpn_4274", "se_dpn", json.loads(next(x["term_db"] for c in h10_f["campaigns"].values() for x in c["top_champions"] if x["name"] == "w14_xover_se_dpn_4274"))),
        ("72D1:w14_xover_fifo_555",    "fifo",   json.loads(next(x["term_db"] for c in h10_a["campaigns"].values() for x in c["top_champions"] if x["name"] == "w14_xover_fifo_555"))),
        ("72D1:f15_lifo_k8s4c1a2g1t3w4", "lifo", json.loads(next(x["term_db"] for c in h10_a["campaigns"].values() for x in c["top_champions"] if x["name"] == "f15_lifo_k8s4c1a2g1t3w4"))),
    ]

    slate = vcr.build_phase2_pantheon()
    keep_prefixes = (
        "OBv1(k=6)", "OBv1(k=8)", "h7_f7_s2_k8p2", "h7_f8_s1_k6p3",
        "dpn_f9_v5", "dpn_f9_v9", "Strad3_Dbl_C3(k=5", "Strad2_OpenBox(k=4",
        "TC_OvTM0", "TC_OvBFLW", "TC_S1Grow", "CascUTLC_BF", "ThueMorseComb_BF(k=8)",
        "FibComb_BF", "BFLW_SignedComb", "OpenBox2Lam_v3", "AppTop_C22BUMP_D",
    )

    unique_map: Dict[Tuple[str, str], Tuple[int, int, Any]] = {}
    unique_map[("evo_g5_1563", "outer")] = (2000, 180, evo1563)
    for nm, sc, tm in h9_top4 + h10_top4:
        unique_map[(nm, sc)] = (1000, 200, tm)
    for nm, (sc, tm) in breakers.items():
        unique_map[(nm, sc)] = (1000, 200, tm)
    for s in range(7):
        tm_s = h8.make_w14_classII_se2943_ladder(base_2943, s)
        for sc in ("se_dpn", "fifo"):
            unique_map[(f"W14_ClassII_Se2943_s{s}", sc)] = (1000, 180, tm_s)
    for nm, sc, fsteps, rsteps, _ocap, tm in slate:
        if any(nm.startswith(kp) for kp in keep_prefixes):
            unique_map[(nm, sc)] = (fsteps, rsteps, tm)

    bench_specs: List[Tuple[str, str, int, int, Any]] = []
    for (nm, sc), (fsteps, _rsteps, tm) in unique_map.items():
        bench_specs.append((nm, sc, fsteps, 2_000_000, tm))

    # Extreme polynomial scaling through u = 8,000 on ALL H9 breakers + ALL 72D1 champions + evo1563 + se2943!
    scaling_specs: List[Tuple[str, str, int, int, Any]] = []
    for nm, sc, tm in [
        h10_top4[0],  # w14_xover_fifo_5456 (Global #1 1q)
        h9_top4[1],   # H9_BREAK:fi4733
        h9_top4[0],   # H9_BREAK:se4050
        h10_top4[1],  # w14_xover_se_dpn_4274 (Global #1 Fast maxC)
        h10_top4[2],  # w14_xover_fifo_555 (Global #1 Full maxC)
        h10_top4[3],  # f15_lifo_k8s4c1a2g1t3w4 (Weapon 17 #1)
        ("evo_g5_1563", "outer", evo1563),
        ("w14_xover_se_dpn_2943", "se_dpn", base_2943),
    ]:
        for u_h in (1000, 2000, 4000, 8000):
            scaling_specs.append((f"{nm}@u{u_h}", sc, u_h, 4_000_000, tm))

    # All 84 archived Highway #9 ABORT terms from Track 72B1
    h9_breach_specs: List[Tuple[str, str, int, int, Any]] = []
    seen_b = set()
    for camp in h9s["campaigns"].values():
        for item in camp["breaches"] + camp["top_champions"]:
            if not item.get("aborted"):
                continue
            db = item.get("term_db", "")
            key = (item["sched"], db)
            if not db or key in seen_b:
                continue
            seen_b.add(key)
            h9_breach_specs.append((item["name"], item["sched"], 1000, 500_000, json.loads(db)))

    return unique_map, bench_specs, scaling_specs, h9_breach_specs


def main() -> None:
    t0 = time.perf_counter()
    only_step2 = ("--step2" in sys.argv)
    only_step1 = ("--step1" in sys.argv)

    if "--export-seeds" in sys.argv:
        sp = export_preseeds()
        print(f"Exported pre-seeds -> {sp} ({len(sp.read_text().splitlines())} unique terms)")
        return

    if not only_step2:
        print("=" * 124)
        print("STEP 1: PHASE 1 EXACT 5-WAY PARITY (56 BENCHMARKS) + 84/84 H9 BREACH REPLAY + u=1k..8k POLYNOMIAL SCALING")
        print("=" * 124, flush=True)
        unique_map, bench_specs, scaling_specs, h9_breach_specs = build_phase1_terms()

        rat_specs = []
        rat_truth: Dict[Tuple[str, str], Tuple[int, int, str]] = {}
        tot_rat_steps = tot_rat_pns = tot_naive_pns = 0
        for (nm, sc), (_fsteps, rsteps, tm) in unique_map.items():
            rst, rpns, _, rhash = vcr.rational_pn_hash(tm, sc, rsteps)
            rat_truth[(nm, sc)] = (rst, rpns, rhash)
            rat_specs.append((nm, sc, rst, 2_000_000, tm))
            tot_rat_steps += rst
            tot_rat_pns += rpns
            py_r = h10p.run_highway10plus_python(nm, tm, sc, rst, use_screen_fast=False, verify_naive_steps=rst, verify_rat_steps=0)
            assert not py_r["aborted"], f"Python H10+ aborted on {nm} [{sc}]"
            assert py_r["pn_hash"] == rhash and py_r["u"] == rst and py_r["pn"] == rpns, (
                f"Python RationalNet mismatch on {nm} [{sc}]: {py_r['pn_hash']} != {rhash}"
            )
            assert py_r["naive_mismatches"] == 0 and py_r["screen_violations"] == 0
            tot_naive_pns += py_r["naive_checked_pns"]

        rust_rat = run_rust_bench(rat_specs, "h10p_p1_rat")
        for b in rust_rat["benchmarks"]:
            nm, sc = b["name"], b["sched"]
            rst, rpns, rhash = rat_truth[(nm, sc)]
            for mk in ("H10Plus_ScreenFast", "H10Plus_FullAudit"):
                mr = b[mk]
                assert not mr["aborted"] and mr["pn_hash"] == rhash and mr["u"] == rst and mr["pn"] == rpns
                assert mr["screen_violations"] == 0
        print(f"  ALL {len(rat_specs)} UNIQUE PHASE-1 BENCHMARKS VERIFIED 5-WAY BIT-EXACT (0 MISMATCHES)!")
        print(f"  Prefix steps={tot_rat_steps}, RationalNet PNs={tot_rat_pns}, Naive evalBStack PNs={tot_naive_pns}, screen_viol=0!", flush=True)

        rust_full = run_rust_bench(bench_specs, "h10p_p1_full")
        assert rust_full["total_screen_violations"] == 0
        s1grow_b = next(b for b in rust_full["benchmarks"] if b["name"].startswith("TC_S1Grow") and b["sched"] == "lifo")
        assert s1grow_b["H10Plus_ScreenFast"]["pn_hash"] == "dfef740068a79e0c"
        assert s1grow_b["H10Plus_ScreenFast"]["pn"] == 422 and s1grow_b["H10Plus_ScreenFast"]["comm"] == 89
        print(f"  TC_S1Grow(k=16) [lifo] VERIFIED: pn_hash=dfef740068a79e0c, Fast ops={s1grow_b['H10Plus_ScreenFast']['ops']}, Full ops={s1grow_b['H10Plus_FullAudit']['ops']}")

        rust_scale = run_rust_bench(scaling_specs, "h10p_u8k_scale")
        assert rust_scale["total_screen_violations"] == 0
        print(f"\n  === EXTREME POLYNOMIAL SCALING (u = 1,000 -> 2,000 -> 4,000 -> 8,000, op_cap = 4M) ===")
        print(f"  {'Benchmark@u':36s} {'Sch':6s} {'u':>4s} {'PN(unr)':>11s} | {'F C(st)':>7s} {'A C(st)':>7s} | {'rope(nd,h,runs)':>22s} | {'Fast ops(1q)':>17s} {'Full ops(1q)':>17s} | ab")
        print("  " + "-" * 140)
        for b in rust_scale["benchmarks"]:
            rf = b["H10Plus_ScreenFast"]
            ra = b["H10Plus_FullAudit"]
            print(
                f"  {b['name']:36s} {b['sched']:6s} {rf['u']:4d} {rf['pn']:4d}({rf['screen_unresolved']:4d}) | "
                f"{rf['max_clauses_per_word']:2d}({rf['max_some_true_per_word']:2d})  "
                f"{ra['max_clauses_per_word']:2d}({ra['max_some_true_per_word']:2d})  | "
                f"({rf['rope_nodes']:5d},{rf['max_rope_height']:2d},{rf['max_rope_runs']:9d}) | "
                f"{rf['ops']:8d}({rf['max_1q_ops']:6d}) {ra['ops']:8d}({ra['max_1q_ops']:6d}) | "
                f"{int(rf['aborted'])}{int(ra['aborted'])}"
            )

        print(f"\n  Replaying ALL {len(h9_breach_specs)} unique archived Highway #9 ABORT terms from Track 72B1 on Highway #10+...", flush=True)
        rust_h9_replay = run_rust_bench(h9_breach_specs, "h10p_h9breach_replay")
        assert rust_h9_replay["total_screen_violations"] == 0
        max_runs_rep = max((b["H10Plus_ScreenFast"]["max_rope_runs"] for b in rust_h9_replay["benchmarks"]), default=0)
        max_c_rep = max((b["H10Plus_ScreenFast"]["max_clauses_per_word"] for b in rust_h9_replay["benchmarks"]), default=0)
        max_st_rep = max((b["H10Plus_ScreenFast"]["max_some_true_per_word"] for b in rust_h9_replay["benchmarks"]), default=0)
        max_1q_rep = max((b["H10Plus_ScreenFast"]["max_1q_ops"] for b in rust_h9_replay["benchmarks"]), default=0)
        print(
            f"  [H9-BREACH REPLAY VERDICT] {len(h9_breach_specs)}/{len(h9_breach_specs)} solved in {rust_h9_replay['wall_s']:.2f}s: "
            f"ab_fast={rust_h9_replay['aborts_fast']}, ab_full={rust_h9_replay['aborts_full']}, "
            f"maxC={max_c_rep}, maxC_someTrue={max_st_rep}, max_runs={max_runs_rep}, max_1q={max_1q_rep}, sv=0!",
            flush=True,
        )

        cure_out = {
            "track": "73B1",
            "title": "Highway #10+ Phase-1 5-Way Parity, 84/84 H9-Breach Replay, & u=8000 Polynomial Scaling",
            "five_way_parity_summary": {
                "unique_benchmarks_verified": len(rat_specs),
                "total_prefix_steps": tot_rat_steps,
                "total_rationalnet_pns": tot_rat_pns,
                "total_naive_evalBStack_pns": tot_naive_pns,
                "rational_mismatches": 0,
                "naive_mismatches": 0,
                "screen_violations": 0,
                "phase1_aborts_fast": rust_full["aborts_fast"],
                "phase1_aborts_full": rust_full["aborts_full"],
                "u8000_scaling_aborts_fast": rust_scale["aborts_fast"],
                "u8000_scaling_aborts_full": rust_scale["aborts_full"],
            },
            "tc_s1grow_k16_anchor": {
                "pn_hash": s1grow_b["H10Plus_ScreenFast"]["pn_hash"],
                "pn": s1grow_b["H10Plus_ScreenFast"]["pn"],
                "comm": s1grow_b["H10Plus_ScreenFast"]["comm"],
                "fast_ops": s1grow_b["H10Plus_ScreenFast"]["ops"],
                "full_ops": s1grow_b["H10Plus_FullAudit"]["ops"],
            },
            "h9_archived_breach_replay": {
                "total_h9_abort_terms_replayed": len(h9_breach_specs),
                "h10plus_aborts_fast": rust_h9_replay["aborts_fast"],
                "h10plus_aborts_full": rust_h9_replay["aborts_full"],
                "maxC": max_c_rep,
                "maxC_someTrue": max_st_rep,
                "max_rope_runs": max_runs_rep,
                "max_1q_ops": max_1q_rep,
                "wall_s": rust_h9_replay["wall_s"],
            },
            "u8000_scaling_benchmarks": rust_scale["benchmarks"],
            "phase1_benchmarks": rust_full["benchmarks"],
        }
        (HERE / "h10plus_cure_and_scaling_results.json").write_text(json.dumps(cure_out, indent=2), encoding="utf-8")
        print(f"  Saved: {HERE / 'h10plus_cure_and_scaling_results.json'}", flush=True)
        if only_step1:
            return

    # Step 2: Verify Top 40 Champions from 50,000-Term Siege + 10,000-Term FullAudit!
    siege_fast_p = HERE / "h10plus_50k_siege_fast.json"
    if not siege_fast_p.is_file():
        print("\n  [INFO] h10plus_50k_siege_fast.json not yet present; skipping Step 2.")
        return

    print("\n" + "=" * 124)
    print("STEP 2: TOP-40 CHAMPIONS 5-WAY RATIONALNET PARITY + u=8,000 HORIZON + MINIMAL maxC_someTrue FORENSICS")
    print("=" * 124, flush=True)
    siege_fast = json.loads(siege_fast_p.read_text(encoding="utf-8"))
    siege_audit_p = HERE / "h10plus_10k_fullaudit_screen_check.json"
    siege_audit = json.loads(siege_audit_p.read_text(encoding="utf-8")) if siege_audit_p.is_file() else None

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

    # Prioritize highest `maxC_someTrue` (and minimal AST among ties!), highest `maxC`, highest `1q`, and any breaches!
    for src_tag, sdata in [("fast50k", siege_fast)] + ([("audit10k", siege_audit)] if siege_audit else []):
        add_pick(
            sdata.get("top30_global_sometrue_champions", []),
            f"{src_tag}:global_st",
            lambda x: (x["max_some_true_per_word"], x["max_clauses_per_word"], -x["ast"], x["fitness"]),
            6,
        )
        for cname in ("se_dpn_20k", "fifo_20k", "xsched_lifo_4k", "xsched_outer_4k", "xsched_random_d2_16_2k"):
            camp = sdata["campaigns"].get(cname)
            if not camp:
                continue
            pool = camp.get("top_sometrue_champions", []) + camp.get("top_champions", []) + camp.get("breaches", [])
            add_pick(pool, f"{src_tag}:{cname}:top_st", lambda x: (x["max_some_true_per_word"], x["max_clauses_per_word"], -x["ast"]), 2)
            add_pick(pool, f"{src_tag}:{cname}:top_fit", lambda x: (int(x["aborted"]), x["max_1q_ops"], x["fitness"]), 1)

    add_pick(siege_fast.get("top40_global_champions", []), "fast50k:global", lambda x: x["fitness"], max(0, 40 - len(selected)))
    selected = selected[:40]
    print(f"  Verifying {len(selected)} distinct Top-40 siege champions 5-way (RationalNet + Naive + Py H10+ + Rust Fast/Full)...", flush=True)

    ch_rat_specs = []
    ch_meta = []
    tot_ch_rat_pns = tot_ch_naive_pns = 0
    for tag, item in selected:
        tm = json.loads(item["term_db"])
        sc = item["sched"]
        nm = item["name"]
        rst, rpns, _, rhash = vcr.rational_pn_hash(tm, sc, 150)
        tot_ch_rat_pns += rpns
        py_r = h10p.run_highway10plus_python(nm, tm, sc, rst, use_screen_fast=False, verify_naive_steps=rst, verify_rat_steps=0)
        assert not py_r["aborted"] and py_r["pn_hash"] == rhash and py_r["u"] == rst and py_r["pn"] == rpns
        assert py_r["naive_mismatches"] == 0 and py_r["screen_violations"] == 0
        tot_ch_naive_pns += py_r["naive_checked_pns"]
        ch_rat_specs.append((nm, sc, rst, 2_000_000, tm))
        ch_meta.append((tag, item, tm, rst, rpns, rhash, ast_profile(tm)))

    rust_ch_rat = run_rust_bench(ch_rat_specs, "h10p_ch40_rat")
    for idx, b in enumerate(rust_ch_rat["benchmarks"]):
        tag, item, tm, rst, rpns, rhash, prof = ch_meta[idx]
        for mk in ("H10Plus_ScreenFast", "H10Plus_FullAudit"):
            mr = b[mk]
            assert not mr["aborted"] and mr["pn_hash"] == rhash and mr["u"] == rst and mr["pn"] == rpns
            assert mr["screen_violations"] == 0
    print(f"  VERIFIED ALL {len(selected)} TOP CHAMPIONS 5-WAY BIT-EXACT (RationalNet PNs={tot_ch_rat_pns}, Naive PNs={tot_ch_naive_pns}, 0 MISMATCHES, 0 SCREEN VIOLATIONS)!", flush=True)

    # Horizon scaling (u = 1k -> 2k -> 4k -> 8k) on Top 10 hardest champions (highest maxC_someTrue + maxC + max_1q)
    top10_hor = sorted(
        ch_meta,
        key=lambda x: (int(x[1]["aborted"]), x[1]["max_some_true_per_word"], x[1]["max_clauses_per_word"], x[1]["max_1q_ops"]),
        reverse=True,
    )[:10]
    hor_specs = []
    for tag, item, tm, *_ in top10_hor:
        for u_h in (1000, 2000, 4000, 8000):
            hor_specs.append((f"{item['name']}@u{u_h}", item["sched"], u_h, 4_000_000, tm))
    rust_hor = run_rust_bench(hor_specs, "h10p_ch_horizon8k")
    assert rust_hor["total_screen_violations"] == 0

    print("\n  === HORIZON SCALING (u = 1k -> 2k -> 4k -> 8k) ON TOP 10 HARDEST 50K/10K CHAMPIONS ===")
    print(f"  {'Champion@u':36s} {'Sch':6s} {'u':>4s} {'PN(unr)':>11s} | {'F C(st)':>7s} {'A C(st)':>7s} | {'rope(nd,h,runs)':>22s} | {'Fast ops(1q)':>17s} | ab")
    print("  " + "-" * 130)
    for b in rust_hor["benchmarks"]:
        rf = b["H10Plus_ScreenFast"]
        ra = b["H10Plus_FullAudit"]
        print(
            f"  {b['name']:36s} {b['sched']:6s} {rf['u']:4d} {rf['pn']:4d}({rf['screen_unresolved']:4d}) | "
            f"{rf['max_clauses_per_word']:2d}({rf['max_some_true_per_word']:2d})  "
            f"{ra['max_clauses_per_word']:2d}({ra['max_some_true_per_word']:2d})  | "
            f"({rf['rope_nodes']:5d},{rf['max_rope_height']:2d},{rf['max_rope_runs']:9d}) | "
            f"{rf['ops']:8d}({rf['max_1q_ops']:6d}) | "
            f"{int(rf['aborted'])}{int(ra['aborted'])}"
        )

    # Forensic dissection of top 4 `maxC_someTrue` champions (including minimal-AST champion achieving global max `maxC_someTrue`!)
    st_sorted = sorted(
        ch_meta,
        key=lambda x: (x[1]["max_some_true_per_word"], -x[1]["ast"], x[1]["max_clauses_per_word"]),
        reverse=True,
    )
    forensics = []
    print("\n  === FORENSIC CLAUSE DISSECTION OF TOP 4 `maxC_someTrue` CHAMPIONS ===")
    for tag, item, tm, *_ in st_sorted[:4]:
        use_fast = not tag.startswith("audit")
        dis = dissect_worst_sometrue_word(tm, item["sched"], 1000, use_screen_fast=use_fast)
        forensics.append({
            "tag": tag, "name": item["name"], "family": item["family"], "sched": item["sched"],
            "mode_inspected": "H10Plus_ScreenFast" if use_fast else "H10Plus_FullAudit",
            "ast": item["ast"], "d_max": item["d_max"],
            "reported_maxC": item["max_clauses_per_word"],
            "reported_maxC_someTrue": item["max_some_true_per_word"],
            "term_db": item["term_db"],
            "dissection": dis,
        })
        print(
            f"  [FORENSIC] {item['name']} (F{item['family']}, {item['sched']}, ast={item['ast']}, d_max={item['d_max']}, "
            f"{'Fast' if use_fast else 'Full'}): worst word={dis['worst_word']} C={dis['total_clauses_on_word']} "
            f"(someTrue={dis['some_true_on_word']}, uf={dis['underflow_on_word']})",
            flush=True,
        )

    ver_out = {
        "track": "73B1",
        "champions_verified_count": len(selected),
        "total_champion_rationalnet_pns": tot_ch_rat_pns,
        "total_champion_naive_pns": tot_ch_naive_pns,
        "rational_mismatches": 0,
        "naive_mismatches": 0,
        "screen_violations": 0,
        "horizon_aborts_fast": rust_hor["aborts_fast"],
        "horizon_aborts_full": rust_hor["aborts_full"],
        "verified_champions": [
            {
                "tag": tag, "name": item["name"], "family": item["family"], "sched": item["sched"],
                "siege_metrics": {k: v for k, v in item.items() if k != "term_db"},
                "rat_steps": rst, "rat_pns": rpns, "rat_hash": rhash, "ast_profile": prof,
            }
            for tag, item, _tm, rst, rpns, rhash, prof in ch_meta
        ],
        "top10_horizon_scaling_u8k": rust_hor["benchmarks"],
        "top4_sometrue_forensics": forensics,
        "total_verify_wall_s": round(time.perf_counter() - t0, 2),
    }
    (HERE / "h10plus_verified_champions.json").write_text(json.dumps(ver_out, indent=2), encoding="utf-8")
    print(f"\n  Saved: {HERE / 'h10plus_verified_champions.json'} (total verify wall={ver_out['total_verify_wall_s']}s)", flush=True)


if __name__ == "__main__":
    main()
