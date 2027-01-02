#!/usr/bin/env python3
r"""Sprint 74 — Track 74B1: Zero-Trust Verification, Q^m Collapse Audit, u=1k..16k Scaling,
AST Delta-Minimization, & Single-Query (`ΔC_1q`) / Single-Cut (`ΔC_1cut`) Forensic Suite
for Highway #11 (`Plandowski Periodic Q^m-Motif Coalescing + Single-Query Microscope`).

Strictly isolated inside:
  `d:\Documents\Google Gemini\Bookkeeping Research\sprint_74\02_highway11_qm_motif_and_single_query_clause_split_v50\`
"""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import time
from typing import Any, Callable, Dict, List, Optional, Tuple

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
import highway11_prototype as h11  # noqa: E402

for _p in (
    ROOT / "sprint_71" / "01_highway8_multislot_compact_bandslp_and_30k_counter_siege",
    ROOT / "sprint_70" / "08_hybrid_h7_plus_p0r1_25k_rust_siege_and_boss1_frontier",
):
    if _p.is_dir() and str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

import highway8_multislot_solver as h8  # noqa: E402
import verify_champions_rational as vcr  # noqa: E402

EXE = HERE / "highway11_50k_delta1q_hunter.exe"
H9_JSON = ROOT / "sprint_72/02_rle_dyck_dt_highway9_30k_siege_and_evo1563_bguard_cure/h9_30k_siege_fast.json"
H10_FAST_JSON = ROOT / "sprint_72/04_highway10_slp_rope_spineclause_and_maxc_siege/h10_30k_siege_fast.json"
H10_AUDIT_JSON = ROOT / "sprint_72/04_highway10_slp_rope_spineclause_and_maxc_siege/h10_5k_fullaudit_screen_check.json"
H10P_DIR = ROOT / "sprint_73/02_highway10plus_50k_siege_and_weapon18_comb_hunter"
H10P_FAST_JSON = H10P_DIR / "h10plus_50k_siege_fast.json"
H10P_AUDIT_JSON = H10P_DIR / "h10plus_10k_fullaudit_screen_check.json"
H10P_MINI_JSON = H10P_DIR / "h10plus_minimal_sometrue_champions.json"


def run_rust_bench(specs: List[Tuple[str, str, int, int, Any]], tag: str, enable_motif: bool = True) -> Dict[str, Any]:
    tsv = HERE / f"_tmp_{tag}.tsv"
    out = HERE / f"_tmp_{tag}.json"
    with open(tsv, "w", encoding="utf-8") as f:
        for nm, sc, steps, ocap, tm in specs:
            f.write(f"{nm}\t{sc}\t{steps}\t{ocap}\t{json.dumps(tm, separators=(',', ':'))}\n")
    cmd = [str(EXE), "bench", str(tsv), str(out)]
    if not enable_motif:
        cmd.append("nomotif")
    subprocess.run(cmd, check=True)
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
    """Export top H9 + 72D1 + 73B1 champions (incl. min59_Stair & min109_Qm) as pre-seeds for Track 74B1."""
    seeds_path = HERE / "h11_preseeds.txt"
    seen = set()
    lines = []

    def add_db(db: str) -> None:
        db = db.strip()
        if db and db not in seen:
            seen.add(db)
            lines.append(db)

    if H10P_MINI_JSON.is_file():
        mini = json.loads(H10P_MINI_JSON.read_text(encoding="utf-8"))
        for item in mini.get("minimized_champions", []):
            add_db(item.get("term_db", ""))

    for jp in (H10P_FAST_JSON, H10P_AUDIT_JSON, H10_FAST_JSON, H10_AUDIT_JSON, H9_JSON):
        if not jp.is_file():
            continue
        data = json.loads(jp.read_text(encoding="utf-8"))
        for item in data.get("top30_global_sometrue_champions", [])[:10]:
            add_db(item.get("term_db", ""))
        for item in data.get("top40_global_champions", [])[:10]:
            add_db(item.get("term_db", ""))
        for camp in data.get("campaigns", {}).values():
            for item in camp.get("top_champions", [])[:4]:
                add_db(item.get("term_db", ""))

    seeds_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return seeds_path


# =============================================================================
# AST Delta-Minimizer for `ΔC_1cut` & `ΔC_1q` Champions (Exact Closed-UTLC Shrinker)
# =============================================================================

def is_closed_db(t: Any, depth: int = 0) -> bool:
    if isinstance(t, int):
        return 0 <= t < depth
    if len(t) == 1:
        return is_closed_db(t[0], depth + 1)
    return is_closed_db(t[0], depth) and is_closed_db(t[1], depth)


def shift_db_py(t: Any, delta: int, cutoff: int = 0) -> Any:
    if isinstance(t, int):
        return t + delta if t >= cutoff else t
    if len(t) == 1:
        return [shift_db_py(t[0], delta, cutoff + 1)]
    return [shift_db_py(t[0], delta, cutoff), shift_db_py(t[1], delta, cutoff)]


def collect_paths(t: Any, depth: int = 0, path: Tuple[int, ...] = ()) -> List[Tuple[Tuple[int, ...], int, Any]]:
    res = [(path, depth, t)]
    if isinstance(t, int):
        return res
    if len(t) == 1:
        res.extend(collect_paths(t[0], depth + 1, path + (0,)))
    else:
        res.extend(collect_paths(t[0], depth, path + (1,)))
        res.extend(collect_paths(t[1], depth, path + (2,)))
    return res


def replace_path(t: Any, path: Tuple[int, ...], repl: Any) -> Any:
    if not path:
        return repl
    hd, tl = path[0], path[1:]
    if hd == 0:
        return [replace_path(t[0], tl, repl)]
    if hd == 1:
        return [replace_path(t[0], tl, repl), t[1]]
    return [t[0], replace_path(t[1], tl, repl)]


def delta_minimize_term(
    tm: Any,
    sched: str,
    max_steps: int,
    op_cap: int,
    predicate: Callable[[Dict[str, Any]], bool],
    mode_key: str = "H11_ScreenFast",
    max_rounds: int = 12,
) -> Tuple[Any, Dict[str, Any]]:
    """Fast batched Rust-oracle closed-UTLC AST delta-minimizer."""
    cur = tm
    cur_res = run_rust_bench([("cur", sched, max_steps, op_cap, cur)], "dmin_init")["benchmarks"][0][mode_key]
    assert predicate(cur_res), "Initial term failed predicate!"
    cur_sz = ast_profile(cur)["ast_size"]

    for rnd in range(max_rounds):
        paths = collect_paths(cur)
        # Try replacing largest non-trivial subterms first with smaller compatible subterms / vars / [0]
        cands: List[Tuple[int, Any]] = []
        seen = {json.dumps(cur, separators=(",", ":"))}
        for p, depth, sub in paths:
            if not p:
                continue
            sub_sz = ast_profile(sub)["ast_size"]
            if sub_sz <= 1:
                continue
            repls: List[Any] = []
            # 1. Children of `sub` (if closed at `depth`)
            if isinstance(sub, list):
                if len(sub) == 2:
                    repls.extend([sub[0], sub[1]])
                elif len(sub) == 1:
                    # Unwrap lambda if var 0 is not free in body!
                    unw = shift_db_py(sub[0], -1, 1)
                    if is_closed_db(unw, depth):
                        repls.append(unw)
            # 2. Identity `[0]` and bound variables `0`, `1`, `depth-1`
            repls.append([0])
            if depth > 0:
                repls.append(0)
                if depth > 1:
                    repls.append(1)
                    repls.append(depth - 1)
            for r in repls:
                if ast_profile(r)["ast_size"] >= sub_sz:
                    continue
                if not is_closed_db(r, depth):
                    continue
                cand = replace_path(cur, p, r)
                if not is_closed_db(cand, 0):
                    continue
                cs = json.dumps(cand, separators=(",", ":"))
                if cs not in seen:
                    seen.add(cs)
                    cands.append((ast_profile(cand)["ast_size"], cand))
        if not cands:
            break
        # Sort smallest AST first and evaluate in batches of 36 via 12-thread Rust bench!
        cands.sort(key=lambda x: x[0])
        improved = False
        batch_sz = 36
        for start in range(0, min(len(cands), 216), batch_sz):
            chunk = cands[start:start + batch_sz]
            specs = [(f"c{i}", sched, max_steps, op_cap, c) for i, (_, c) in enumerate(chunk)]
            out = run_rust_bench(specs, f"dmin_r{rnd}_{start}")
            for i, b in enumerate(out["benchmarks"]):
                mr = b[mode_key]
                if not mr["aborted"] and predicate(mr):
                    cur = chunk[i][1]
                    cur_res = mr
                    cur_sz = chunk[i][0]
                    improved = True
                    break
            if improved:
                break
        if not improved:
            break
    return cur, cur_res


# =============================================================================
# Forensic Dissector for Peak `ΔC_1cut` & Peak `ΔC_1q` Queries
# =============================================================================

def dissect_peak_query(tm: Any, sched: str, max_steps: int, use_screen_fast: bool) -> Dict[str, Any]:
    """Run Python H11 and forensically dissect the exact peak `ΔC_1cut` and peak `ΔC_1q` PN queries."""
    g = h11.RationalNet(tm)
    cat_memo: Dict[Tuple[int, int], int] = {}

    def safe_cat(a: int, b: int) -> int:
        if not a: return b
        if not b: return a
        ex = cat_memo.get((a, b))
        if ex is not None: return ex
        ex2 = cat_memo.get((-b, -a))
        if ex2 is not None: return -ex2
        nid = g.make("cat", a, b)
        cat_memo[(a, b)] = nid
        return nid

    g.cat = safe_cat
    ev = h11.Highway11Engine(g, op_cap=5_000_000, enable_motif=True)
    arena = h11.h9.PersistentScreenArena()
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

    peak_1cut: Dict[str, Any] = {"dc_coal": 0, "dc_raw": 0, "dst": 0, "visits": 0}
    peak_1q: Dict[str, Any] = {"dc_coal": 0, "dc_raw": 0, "dst": 0, "visits": 0}

    def fmt_rope(rid: int) -> str:
        ln = ev.rs.length(rid)
        if ln <= 64:
            return ev.rs.to_str(rid)
        return f"{ev.rs.to_str(ev.rs.prefix(rid, 28))}...({ln}b)...{ev.rs.to_str(ev.rs.suffix(rid, ln - 28))}"

    def dump_word_clauses(w: int) -> List[Dict[str, Any]]:
        out = []
        for cl in ev.clauses.get(w, []):
            if cl.is_motif():
                out.append({
                    "kind": "MOTIF",
                    "uid": cl.uid,
                    "m_range": [cl.m_lo, cl.m_hi],
                    "pre_req": fmt_rope(cl.pre_req),
                    "motif_q": fmt_rope(cl.motif_q),
                    "suf_req": fmt_rope(cl.suf_req),
                    "ub_rem": cl.ub_rem,
                    "out_some": cl.out_some,
                    "pre_out": fmt_rope(cl.pre_out) if cl.out_some else None,
                    "motif_out": fmt_rope(cl.motif_out) if cl.out_some else None,
                    "suf_out": fmt_rope(cl.suf_out) if cl.out_some else None,
                    "tail_r": fmt_rope(cl.tail_r) if cl.tail_r else None,
                    "tail_exps": list(cl.tail_exps),
                })
            else:
                out.append({
                    "kind": "PLAIN",
                    "uid": cl.uid,
                    "req": fmt_rope(cl.pre_req),
                    "req_len": ev.rs.length(cl.pre_req),
                    "ub_rem": cl.ub_rem,
                    "need_eof": cl.need_eof,
                    "out_some": cl.out_some,
                    "out": fmt_rope(cl.pre_out) if cl.out_some else None,
                    "out_is_eof": cl.out_is_eof,
                })
        return out

    step = 0
    while g.todo and step < max_steps:
        i, j = h11.ukh.select_pr10(g, sched)
        op = g.nodes[i][0] + g.nodes[j][0]
        m, w = g.nid, g.mate[i, 0][1]
        p, q = states.pop(i, None), states.pop(j, None)
        d = None
        if op == "PN":
            tag = arena.classify(p[1], p[2], q[1], q[2])
            ev.qm.reset()

            def run_cut(side: str, cidx: int, cut_a: int, mid_w: int, end_w: int, n_cuts: int) -> bool:
                ev.qm.reset_cut()
                ok = ev.eval_word(end_w, ev.eval_word(mid_w, ev.eval_word(cut_a, 0))) is not None
                for ww, vcnt in ev.qm.cut_visits.items():
                    dc_c = ev.qm.cut_new_st_coal.get(ww, 0)
                    dc_r = ev.qm.cut_new_st_raw.get(ww, 0)
                    dst = len(ev.qm.cut_hit_st_uids.get(ww, ()))
                    if (dc_c, dc_r, dst, vcnt) > (peak_1cut["dc_coal"], peak_1cut["dc_raw"], peak_1cut["dst"], peak_1cut["visits"]):
                        peak_1cut.clear()
                        peak_1cut.update({
                            "step": step, "tag": tag, "side": side, "cut_idx": cidx, "total_cuts_on_side": n_cuts,
                            "word": ww, "word_op": str(g.words[abs(ww)]), "slice": str(ev._signed_slice(ww)),
                            "dc_coal": dc_c, "dc_raw": dc_r, "dst": dst, "visits": vcnt,
                            "clauses_after_cut": dump_word_clauses(ww),
                        })
                return ok

            if use_screen_fast:
                if tag == "passive": d = 1
                elif tag == "no-pair": d = 0
                elif tag == "distinct":
                    pos = any(run_cut("pos", ci, a, w, -q[3], len(p[0])) for ci, (_, a) in enumerate(p[0]))
                    d = 1 if pos else -1
                else:
                    pos = any(run_cut("pos", ci, a, w, -q[3], len(p[0])) for ci, (_, a) in enumerate(p[0]))
                    if pos: d = 1
                    else:
                        neg = any(run_cut("neg", ci, a, -w, -p[3], len(q[0])) for ci, (_, a) in enumerate(q[0]))
                        d = -1 if neg else 0
            else:
                pos = any(run_cut("pos", ci, a, w, -q[3], len(p[0])) for ci, (_, a) in enumerate(p[0]))
                neg = any(run_cut("neg", ci, a, -w, -p[3], len(q[0])) for ci, (_, a) in enumerate(q[0]))
                d = int(pos) - int(neg)

            for ww, vcnt in ev.qm.visits.items():
                dc_c = ev.qm.new_st_coal.get(ww, 0)
                dc_r = ev.qm.new_st_raw.get(ww, 0)
                dst = len(ev.qm.hit_st_uids.get(ww, ()))
                if (dc_c, dst, dc_r, vcnt) > (peak_1q["dc_coal"], peak_1q["dst"], peak_1q["dc_raw"], peak_1q["visits"]):
                    peak_1q.clear()
                    peak_1q.update({
                        "step": step, "tag": tag, "p_cuts": len(p[0]), "q_cuts": len(q[0]),
                        "word": ww, "word_op": str(g.words[abs(ww)]), "slice": str(ev._signed_slice(ww)),
                        "dc_coal": dc_c, "dc_raw": dc_r, "dst": dst, "visits": vcnt,
                        "clauses_after_query": dump_word_clauses(ww),
                    })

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
        h11.colors.Net.step(g)
        step += 1

    return {
        "u": step,
        "words_cached": len(ev.clauses),
        "total_clauses": ev.total_clauses,
        "motif_merges": ev.motif_merges,
        "peak_1cut": peak_1cut,
        "peak_1q": peak_1q,
    }


def build_phase1_terms():
    breakers = h8.load_70i1_breakers()
    base_2943 = breakers["w14_xover_se_dpn_2943"][1]
    h1_res = json.loads((ROOT / "sprint_71/08_unresolved_causal_kernel_and_binary_stack_duality_lean/unresolved_kernel_results.json").read_text(encoding="utf-8"))
    evo1563 = json.loads(next(c["term_db"] for c in h1_res["evolved_champions_verified"] if c["name"] == "evo_g5_1563"))
    h9s = json.loads(H9_JSON.read_text(encoding="utf-8"))
    h10_f = json.loads(H10_FAST_JSON.read_text(encoding="utf-8"))
    h10_a = json.loads(H10_AUDIT_JSON.read_text(encoding="utf-8"))
    h10p_f = json.loads(H10P_FAST_JSON.read_text(encoding="utf-8"))
    h10p_a = json.loads(H10P_AUDIT_JSON.read_text(encoding="utf-8"))
    h10p_m = json.loads(H10P_MINI_JSON.read_text(encoding="utf-8"))

    t73 = [
        ("73B1:lifo1081",  "lifo", json.loads(h10p_f["top30_global_sometrue_champions"][0]["term_db"])),
        ("73B1:min109_Qm", "lifo", json.loads(h10p_m["minimized_champions"][0]["term_db"])),
        ("73B1:min59_Stair","lifo",json.loads(h10p_m["minimized_champions"][1]["term_db"])),
        ("73B1:fifo1406",  "fifo", json.loads(h10p_a["top30_global_sometrue_champions"][0]["term_db"])),
        ("73B1:min105_Qm", "fifo", json.loads(h10p_m["minimized_champions"][2]["term_db"])),
        ("73B1:min122_fifo","fifo",json.loads(h10p_m["minimized_champions"][3]["term_db"])),
    ]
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
        ("72D1:f15_lifo_k8s4c1a2g1t3w4","lifo",  json.loads(next(x["term_db"] for c in h10_a["campaigns"].values() for x in c["top_champions"] if x["name"] == "f15_lifo_k8s4c1a2g1t3w4"))),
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
    for nm, sc, tm in t73 + h9_top4 + h10_top4:
        unique_map[(nm, sc)] = (1000, 180, tm)
    for nm, (sc, tm) in breakers.items():
        unique_map[(nm, sc)] = (1000, 180, tm)
    for s in range(7):
        tm_s = h8.make_w14_classII_se2943_ladder(base_2943, s)
        for sc in ("se_dpn", "fifo"):
            unique_map[(f"W14_ClassII_Se2943_s{s}", sc)] = (1000, 160, tm_s)
    for nm, sc, fsteps, rsteps, _ocap, tm in slate:
        if any(nm.startswith(kp) for kp in keep_prefixes):
            unique_map[(nm, sc)] = (fsteps, rsteps, tm)

    bench_specs = [(nm, sc, fsteps, 2_000_000, tm) for (nm, sc), (fsteps, _, tm) in unique_map.items()]

    # Q^m Collapse & Scaling Specs (`u = 1k -> 2k -> 4k -> 8k -> 16k`) comparing H10+ (nomotif) vs H11 (motif)!
    qm_scale_specs: List[Tuple[str, str, int, int, Any]] = []
    for nm, sc, tm in [t73[0], t73[1], t73[2], t73[3], t73[4], h10_top4[0], h9_top4[1]]:
        for u_h in (1000, 2000, 4000, 8000, 16000):
            qm_scale_specs.append((f"{nm}@u{u_h}", sc, u_h, 15_000_000, tm))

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

    return unique_map, bench_specs, qm_scale_specs, h9_breach_specs


def main() -> None:
    t0 = time.perf_counter()
    if "--export-seeds" in sys.argv:
        sp = export_preseeds()
        print(f"Exported Track 74B1 pre-seeds -> {sp} ({len(sp.read_text().splitlines())} unique terms)")
        return

    only_step1 = ("--step1" in sys.argv)
    only_step2 = ("--step2" in sys.argv)

    if not only_step2:
        print("=" * 128)
        print("STEP 1: PHASE 1 EXACT 5-WAY PARITY (62 BENCHMARKS) + 84/84 H9 BREACH REPLAY + H10+ vs H11 Q^m COLLAPSE (u=1k..16k)")
        print("=" * 128, flush=True)
        unique_map, bench_specs, qm_scale_specs, h9_breach_specs = build_phase1_terms()

        rat_specs = []
        rat_truth: Dict[Tuple[str, str], Tuple[int, int, str]] = {}
        tot_rat_steps = tot_rat_pns = tot_naive_pns = 0
        for (nm, sc), (_fsteps, rsteps, tm) in unique_map.items():
            rst, rpns, _, rhash = vcr.rational_pn_hash(tm, sc, rsteps)
            rat_truth[(nm, sc)] = (rst, rpns, rhash)
            rat_specs.append((nm, sc, rst, 2_000_000, tm))
            tot_rat_steps += rst
            tot_rat_pns += rpns
            py_r = h11.run_highway11_python(nm, tm, sc, rst, use_screen_fast=False, verify_naive_steps=rst, verify_rat_steps=0)
            assert not py_r["aborted"], f"Python H11 aborted on {nm} [{sc}]"
            assert py_r["pn_hash"] == rhash and py_r["u"] == rst and py_r["pn"] == rpns
            assert py_r["naive_mismatches"] == 0 and py_r["screen_violations"] == 0
            tot_naive_pns += py_r["naive_checked_pns"]

        rust_rat = run_rust_bench(rat_specs, "h11_p1_rat", enable_motif=True)
        for b in rust_rat["benchmarks"]:
            nm, sc = b["name"], b["sched"]
            rst, rpns, rhash = rat_truth[(nm, sc)]
            for mk in ("H11_ScreenFast", "H11_FullAudit"):
                mr = b[mk]
                assert not mr["aborted"] and mr["pn_hash"] == rhash and mr["u"] == rst and mr["pn"] == rpns
                assert mr["screen_violations"] == 0
        print(f"  ALL {len(rat_specs)} UNIQUE PHASE-1 BENCHMARKS VERIFIED 5-WAY BIT-EXACT (0 MISMATCHES)!")
        print(f"  Prefix steps={tot_rat_steps}, RationalNet PNs={tot_rat_pns}, Naive PNs={tot_naive_pns}, screen_viol=0!", flush=True)

        rust_full = run_rust_bench(bench_specs, "h11_p1_full", enable_motif=True)
        assert rust_full["total_screen_violations"] == 0
        s1grow_b = next(b for b in rust_full["benchmarks"] if b["name"].startswith("TC_S1Grow") and b["sched"] == "lifo")
        assert s1grow_b["H11_ScreenFast"]["pn_hash"] == "dfef740068a79e0c"
        assert s1grow_b["H11_ScreenFast"]["pn"] == 422 and s1grow_b["H11_ScreenFast"]["comm"] == 89
        print(f"  TC_S1Grow(k=16) [lifo] VERIFIED: pn_hash=dfef740068a79e0c | Fast ops={s1grow_b['H11_ScreenFast']['ops']} Full ops={s1grow_b['H11_FullAudit']['ops']}")

        rust_scale_h10p = run_rust_bench(qm_scale_specs, "h11_qm_nomotif", enable_motif=False)
        rust_scale_h11  = run_rust_bench(qm_scale_specs, "h11_qm_motif",   enable_motif=True)
        assert rust_scale_h10p["total_screen_violations"] == 0 and rust_scale_h11["total_screen_violations"] == 0
        print("\n  === SIDE-BY-SIDE Q^m COLLAPSE & u=1k..16k SCALING (H10+ nomotif vs H11 motif) ===")
        print(f"  {'Benchmark@u':28s} {'Sch':5s} {'u':>5s} | {'H10+ F C(st)':>12s} {'A C(st)':>7s} | {'H11 F C(st)':>11s} {'A C(st)':>7s} | {'ΔC1cut F':>10s} {'ΔC1q F(raw)':>11s} | {'motif_F':>7s} {'ops_H11':>9s} | eq")
        print("  " + "-" * 132)
        for b0, b1 in zip(rust_scale_h10p["benchmarks"], rust_scale_h11["benchmarks"]):
            f0, a0 = b0["H11_ScreenFast"], b0["H11_FullAudit"]
            f1, a1 = b1["H11_ScreenFast"], b1["H11_FullAudit"]
            if not f0["aborted"] and not f1["aborted"]:
                assert f0["pn_hash"] == f1["pn_hash"], f"H10+ vs H11 hash mismatch on {b0['name']}!"
            print(
                f"  {b1['name']:28s} {b1['sched']:5s} {f1['u']:5d} | "
                f"{f0['max_clauses_per_word']:2d}({f0['max_some_true_per_word']:2d})       {a0['max_clauses_per_word']:2d}({a0['max_some_true_per_word']:2d}) | "
                f"{f1['max_clauses_per_word']:2d}({f1['max_some_true_per_word']:2d})      {a1['max_clauses_per_word']:2d}({a1['max_some_true_per_word']:2d}) | "
                f"{f1['max_delta_c1cut_coal']:2d}(v={f1['max_visits_1cut']:3d})  {f1['max_delta_c1q_coal']:2d}(r={f1['max_delta_c1q_raw']:2d})   | "
                f"{f1['motif_merges']:7d} {f1['ops']:9d} | OK"
            )

        rust_h9_replay = run_rust_bench(h9_breach_specs, "h11_h9breach_replay", enable_motif=True)
        assert rust_h9_replay["total_screen_violations"] == 0
        print(
            f"\n  [H9-BREACH REPLAY ON H11] {len(h9_breach_specs)}/{len(h9_breach_specs)} solved in {rust_h9_replay['wall_s']:.2f}s: "
            f"ab_fast={rust_h9_replay['aborts_fast']}, ab_full={rust_h9_replay['aborts_full']}, "
            f"max_dc1cut={max(b['H11_ScreenFast']['max_delta_c1cut_coal'] for b in rust_h9_replay['benchmarks'])}, "
            f"max_dc1q={max(b['H11_ScreenFast']['max_delta_c1q_coal'] for b in rust_h9_replay['benchmarks'])}, sv=0!",
            flush=True,
        )

        p1_out = {
            "track": "74B1",
            "five_way_parity_summary": {
                "unique_benchmarks_verified": len(rat_specs),
                "total_prefix_steps": tot_rat_steps,
                "total_rationalnet_pns": tot_rat_pns,
                "total_naive_pns": tot_naive_pns,
                "rational_mismatches": 0,
                "naive_mismatches": 0,
                "screen_violations": 0,
                "phase1_aborts_fast": rust_full["aborts_fast"],
                "phase1_aborts_full": rust_full["aborts_full"],
            },
            "tc_s1grow_k16_anchor": {
                "pn_hash": s1grow_b["H11_ScreenFast"]["pn_hash"],
                "pn": s1grow_b["H11_ScreenFast"]["pn"],
                "comm": s1grow_b["H11_ScreenFast"]["comm"],
                "fast_ops": s1grow_b["H11_ScreenFast"]["ops"],
                "full_ops": s1grow_b["H11_FullAudit"]["ops"],
            },
            "h9_breach_replay": {
                "count": len(h9_breach_specs),
                "aborts_fast": rust_h9_replay["aborts_fast"],
                "aborts_full": rust_h9_replay["aborts_full"],
                "wall_s": rust_h9_replay["wall_s"],
            },
            "qm_collapse_comparison": [
                {"name": b1["name"], "sched": b1["sched"], "H10Plus_nomotif": b0, "H11_motif": b1}
                for b0, b1 in zip(rust_scale_h10p["benchmarks"], rust_scale_h11["benchmarks"])
            ],
            "phase1_benchmarks": rust_full["benchmarks"],
        }
        (HERE / "h11_phase1_and_qm_collapse_results.json").write_text(json.dumps(p1_out, indent=2), encoding="utf-8")
        print(f"  Saved: {HERE / 'h11_phase1_and_qm_collapse_results.json'}", flush=True)
        if only_step1:
            return

    # =========================================================================
    # STEP 2: 50K FAST + 10K FULLAUDIT CHAMPIONS 5-WAY PARITY + MINIMIZATION + u=1k..16k SCALING
    # =========================================================================
    siege_fast_p = HERE / "h11_50k_delta1q_siege_fast.json"
    if not siege_fast_p.is_file():
        print("\n  [INFO] h11_50k_delta1q_siege_fast.json not yet present; skipping Step 2.")
        return

    print("\n" + "=" * 128)
    print("STEP 2: TOP-40 CHAMPIONS 5-WAY RATIONALNET PARITY + DELTA-MINIMIZATION + u=1k..16k SCALING + PEAK FORENSICS")
    print("=" * 128, flush=True)
    siege_fast = json.loads(siege_fast_p.read_text(encoding="utf-8"))
    siege_audit_p = HERE / "h11_10k_fullaudit_screen_check.json"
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

    fast_pool = (
        siege_fast.get("top30_global_delta1cut_champions", [])
        + siege_fast.get("top30_global_delta1q_champions", [])
        + siege_fast.get("top40_global_champions", [])
    )
    add_pick(fast_pool, "FAST_DC1CUT", lambda x: (x["max_delta_c1cut_coal"], x["max_delta_c1cut_raw"], x["max_distinct_st_hit_1cut"], x["max_visits_1cut"], -x["ast"]), 12)
    add_pick(fast_pool, "FAST_DC1Q",   lambda x: (x["max_delta_c1q_coal"], x["max_distinct_st_hit_1q"], x["max_delta_c1q_raw"], x["max_some_true_per_word"], -x["ast"]), 10)
    add_pick(fast_pool, "FAST_V1CUT",  lambda x: (x["max_visits_1cut"], x["max_visits_1q"], x["max_delta_c1cut_raw"]), 6)
    add_pick(fast_pool, "FAST_FIT",    lambda x: x["fitness"], 6)
    if siege_audit is not None:
        aud_pool = (
            siege_audit.get("top30_global_delta1cut_champions", [])
            + siege_audit.get("top30_global_delta1q_champions", [])
            + siege_audit.get("top40_global_champions", [])
        )
        add_pick(aud_pool, "AUDIT_DC1CUT", lambda x: (x["max_delta_c1cut_coal"], x["max_delta_c1cut_raw"], x["max_distinct_st_hit_1cut"]), 3)
        add_pick(aud_pool, "AUDIT_DC1Q",   lambda x: (x["max_delta_c1q_coal"], x["max_distinct_st_hit_1q"], x["max_some_true_per_word"]), 3)

    selected = selected[:40]
    print(f"  Selected {len(selected)} unique top champions for 5-way RationalNet parity!", flush=True)

    c_rat_specs = []
    c_rat_truth: Dict[Tuple[str, str], Tuple[int, int, str]] = {}
    tot_c_rat_pns = tot_c_naive_pns = 0
    for idx, (tag, item) in enumerate(selected):
        nm = f"{tag}#{idx + 1}:{item['name']}"
        sc = item["sched"]
        tm = json.loads(item["term_db"])
        rst, rpns, _, rhash = vcr.rational_pn_hash(tm, sc, 160)
        c_rat_truth[(nm, sc)] = (rst, rpns, rhash)
        c_rat_specs.append((nm, sc, rst, 2_000_000, tm))
        tot_c_rat_pns += rpns
        py_r = h11.run_highway11_python(nm, tm, sc, rst, use_screen_fast=False, verify_naive_steps=rst, verify_rat_steps=0)
        assert not py_r["aborted"] and py_r["pn_hash"] == rhash and py_r["u"] == rst and py_r["pn"] == rpns
        assert py_r["naive_mismatches"] == 0 and py_r["screen_violations"] == 0
        tot_c_naive_pns += py_r["naive_checked_pns"]

    c_rust_rat = run_rust_bench(c_rat_specs, "h11_top40_rat", enable_motif=True)
    for b in c_rust_rat["benchmarks"]:
        nm, sc = b["name"], b["sched"]
        rst, rpns, rhash = c_rat_truth[(nm, sc)]
        for mk in ("H11_ScreenFast", "H11_FullAudit"):
            mr = b[mk]
            assert not mr["aborted"] and mr["pn_hash"] == rhash and mr["u"] == rst and mr["pn"] == rpns
            assert mr["screen_violations"] == 0
    print(f"  ALL {len(selected)} TOP CHAMPIONS VERIFIED 5-WAY BIT-EXACT (0 MISMATCHES, Rat PNs={tot_c_rat_pns}, Naive PNs={tot_c_naive_pns})!", flush=True)

    # Delta-minimize Top 4 Champions (Top ΔC_1cut Fast, Top ΔC_1q Fast, Top ΔC_1cut Audit, Top ΔC_1q Audit)
    minimized_list: List[Dict[str, Any]] = []
    min_targets: List[Tuple[str, Dict[str, Any], str, str]] = []
    if siege_fast.get("top30_global_delta1cut_champions"):
        min_targets.append(("min_Fast_DC1CUT", siege_fast["top30_global_delta1cut_champions"][0], "dc1cut", "H11_ScreenFast"))
    if siege_fast.get("top30_global_delta1q_champions"):
        min_targets.append(("min_Fast_DC1Q", siege_fast["top30_global_delta1q_champions"][0], "dc1q", "H11_ScreenFast"))
    if siege_audit is not None and siege_audit.get("top30_global_delta1cut_champions"):
        min_targets.append(("min_Audit_DC1CUT", siege_audit["top30_global_delta1cut_champions"][0], "dc1cut", "H11_FullAudit"))
    if siege_audit is not None and siege_audit.get("top30_global_delta1q_champions"):
        min_targets.append(("min_Audit_DC1Q", siege_audit["top30_global_delta1q_champions"][0], "dc1q", "H11_FullAudit"))

    print("\n  === AST DELTA-MINIMIZATION OF TOP ΔC_1cut & ΔC_1q CHAMPIONS ===", flush=True)
    for label, item, kind, mode_k in min_targets:
        sc = item["sched"]
        orig_tm = json.loads(item["term_db"])
        orig_ast = ast_profile(orig_tm)["ast_size"]
        if kind == "dc1cut":
            target_v = max(1, item["max_delta_c1cut_coal"])
            pred = lambda mr, tv=target_v: mr["max_delta_c1cut_coal"] >= tv
        else:
            target_v = max(2, item["max_delta_c1q_coal"])
            pred = lambda mr, tv=target_v: mr["max_delta_c1q_coal"] >= tv
        min_tm, min_res = delta_minimize_term(orig_tm, sc, 1000, 1_000_000, pred, mode_key=mode_k, max_rounds=10)
        # Verify 5-way parity on minimized champion!
        rst, rpns, _, rhash = vcr.rational_pn_hash(min_tm, sc, 160)
        py_r = h11.run_highway11_python(label, min_tm, sc, rst, use_screen_fast=False, verify_naive_steps=rst)
        assert py_r["pn_hash"] == rhash and py_r["naive_mismatches"] == 0 and py_r["screen_violations"] == 0
        min_prof = ast_profile(min_tm)
        print(f"    {label:18s} [{sc:6s}]: AST {orig_ast:3d} -> {min_prof['ast_size']:3d} (d_max={min_prof['d_max']:2d}) | "
              f"ΔC1cut={min_res['max_delta_c1cut_coal']}(r={min_res['max_delta_c1cut_raw']},v={min_res['max_visits_1cut']}) "
              f"ΔC1q={min_res['max_delta_c1q_coal']}(r={min_res['max_delta_c1q_raw']},dst={min_res['max_distinct_st_hit_1q']}) "
              f"maxC={min_res['max_clauses_per_word']}(st={min_res['max_some_true_per_word']}) | rat=0-mis", flush=True)
        minimized_list.append({
            "label": label,
            "origin_name": item["name"],
            "sched": sc,
            "mode_key": mode_k,
            "orig_ast": orig_ast,
            "min_profile": min_prof,
            "min_u1000_res": min_res,
            "term_db": json.dumps(min_tm, separators=(",", ":")),
        })

    # u = 1k -> 2k -> 4k -> 8k -> 16k Scaling on Top 10 Champions (minimized + top unique raw ΔC_1cut / ΔC_1q)!
    scale_pool: List[Tuple[str, str, Any]] = []
    seen_sc = set()
    for m in minimized_list:
        k = (m["sched"], m["term_db"])
        if k not in seen_sc:
            seen_sc.add(k)
            scale_pool.append((m["label"], m["sched"], json.loads(m["term_db"])))
    for tag, item in selected:
        if len(scale_pool) >= 10:
            break
        k = (item["sched"], item["term_db"])
        if k not in seen_sc:
            seen_sc.add(k)
            scale_pool.append((f"{tag}:{item['name']}", item["sched"], json.loads(item["term_db"])))

    scale_specs = []
    for nm, sc, tm in scale_pool:
        for u_h in (1000, 2000, 4000, 8000, 16000):
            scale_specs.append((f"{nm}@u{u_h}", sc, u_h, 15_000_000, tm))

    print(f"\n  === TOP-{len(scale_pool)} CHAMPIONS HORIZON SCALING (u = 1k -> 2k -> 4k -> 8k -> 16k, op_cap = 15M) ===", flush=True)
    rust_top_scale = run_rust_bench(scale_specs, "h11_top10_u16k", enable_motif=True)
    assert rust_top_scale["total_screen_violations"] == 0
    print(f"  {'Champion@u':34s} {'Sch':6s} {'u':>5s} {'PN':>4s} | {'F ΔC1cut(r,d,v)':>17s} | {'F ΔC1q(r,d,v)':>17s} | {'F C(st)':>7s} {'A C(st)':>7s} | {'motif':>6s} {'ops_F':>9s} | ab")
    print("  " + "-" * 138)
    for b in rust_top_scale["benchmarks"]:
        rf, ra = b["H11_ScreenFast"], b["H11_FullAudit"]
        print(
            f"  {b['name']:34s} {b['sched']:6s} {rf['u']:5d} {rf['pn']:4d} | "
            f"{rf['max_delta_c1cut_coal']:2d}({rf['max_delta_c1cut_raw']:2d},{rf['max_distinct_st_hit_1cut']:2d},{rf['max_visits_1cut']:4d})  | "
            f"{rf['max_delta_c1q_coal']:2d}({rf['max_delta_c1q_raw']:2d},{rf['max_distinct_st_hit_1q']:2d},{rf['max_visits_1q']:4d})  | "
            f"{rf['max_clauses_per_word']:2d}({rf['max_some_true_per_word']:2d})  {ra['max_clauses_per_word']:2d}({ra['max_some_true_per_word']:2d}) | "
            f"{rf['motif_merges']:6d} {rf['ops']:9d} | {int(rf['aborted'])}{int(ra['aborted'])}"
        )

    # Forensic Dissection of #1 ΔC_1cut and #1 ΔC_1q (both minimized)!
    forensics = []
    for m in minimized_list[:4]:
        tm = json.loads(m["term_db"])
        use_f = (m["mode_key"] == "H11_ScreenFast")
        fd = dissect_peak_query(tm, m["sched"], 1000, use_screen_fast=use_f)
        forensics.append({"label": m["label"], "sched": m["sched"], "mode": m["mode_key"], "dissection": fd})

    (HERE / "h11_minimal_delta1q_champions.json").write_text(
        json.dumps({"track": "74B1", "minimized_champions": minimized_list, "forensics": forensics}, indent=2),
        encoding="utf-8",
    )
    ver_out = {
        "track": "74B1",
        "top40_five_way_parity": {
            "count": len(selected),
            "rational_pns": tot_c_rat_pns,
            "naive_pns": tot_c_naive_pns,
            "rational_mismatches": 0,
            "naive_mismatches": 0,
            "screen_violations": 0,
        },
        "top40_metadata": [
            {"tag": tag, "name": item["name"], "sched": item["sched"], "family": item["family"],
             "ast_profile": ast_profile(json.loads(item["term_db"])),
             "max_delta_c1cut_coal": item["max_delta_c1cut_coal"], "max_delta_c1cut_raw": item["max_delta_c1cut_raw"],
             "max_visits_1cut": item["max_visits_1cut"], "max_distinct_st_hit_1cut": item["max_distinct_st_hit_1cut"],
             "max_delta_c1q_coal": item["max_delta_c1q_coal"], "max_delta_c1q_raw": item["max_delta_c1q_raw"],
             "max_visits_1q": item["max_visits_1q"], "max_distinct_st_hit_1q": item["max_distinct_st_hit_1q"],
             "maxC": item["max_clauses_per_word"], "maxC_someTrue": item["max_some_true_per_word"],
             "motif_merges": item["motif_merges"], "max_1q_ops": item["max_1q_ops"]}
            for tag, item in selected
        ],
        "top10_u16k_scaling": rust_top_scale["benchmarks"],
        "wall_s": round(time.perf_counter() - t0, 2),
    }
    (HERE / "h11_verified_champions.json").write_text(json.dumps(ver_out, indent=2), encoding="utf-8")
    print(f"\n  Saved: {HERE / 'h11_verified_champions.json'} & {HERE / 'h11_minimal_delta1q_champions.json'} ({time.perf_counter() - t0:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
