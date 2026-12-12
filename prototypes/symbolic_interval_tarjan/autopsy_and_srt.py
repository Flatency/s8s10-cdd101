#!/usr/bin/env python3
"""Sprint 19 Track 19B — Final Deep Autopsy, Hash-First Wide-Only SymInt Benchmark,
Hard SRT Suite (`#874, #987, #989, #1167, #1192, #1074, #1162`), and Unified `results.json` Builder.
"""
from __future__ import annotations

import gc
import json
import os
import sys
import time
from collections import defaultdict
from typing import Any, Dict, List, Tuple

THIS_DIR = os.path.dirname(os.path.abspath(__file__))
if THIS_DIR not in sys.path:
    sys.path.insert(0, THIS_DIR)

from symbolic_interval_tarjan import (  # noqa: E402
    INF,
    NEG_INF,
    SymIntLSEval,
    SymIntProto61Eval,
    make_ag98_net,
    make_ls10_net,
)
import single_owner_balance as sob  # noqa: E402
from run_proto61_frozen_suite import (  # noqa: E402
    EVO_1034,
    make_unsafe_ls_btree_v1,
)
from run_srt_suite import load_test_file, parse_blc, to_blc  # noqa: E402


# =============================================================================
# 1. Hash-First Wide-Only SymInt Benchmark (`evo_1034` & `unsafe_LS_btree_v1`)
# =============================================================================

def run_hash_first_wide_only() -> Dict[str, Any]:
    print("=== PART 1: HASH-FIRST WIDE-ONLY SYMINT (`hf_wide`) VS BASE ===", flush=True)
    out: Dict[str, Any] = {"evo1034_ag98": {}, "evo1034_ls10": {}, "btree_ag98": {}}

    for u_lim in (5_000, 10_000, 25_000, 50_000, 100_000, 200_000):
        b = make_ag98_net(balance_mode="single_owner", use_baseline_eval=True)
        b.compile_term(EVO_1034, placement="allAPP", root_demand="nfrc")
        bst = b.run(schedule="fifo", max_steps=u_lim)
        b_ram, b_calls = bst.strict_ram_ops, b.evaluator.total_calls
        b.clear_net()

        h = make_ag98_net(
            balance_mode="single_owner",
            enable_intervals=True,
            enable_contract_pol=False,
            hash_first_wide_only=True,
            diagnostic=True,
        )
        h.compile_term(EVO_1034, placement="allAPP", root_demand="nfrc")
        hst = h.run(schedule="fifo", max_steps=u_lim)
        assert (hst.u_commits, hst.beta_commits, hst.dup_ann, hst.dup_comm) == (
            bst.u_commits, bst.beta_commits, bst.dup_ann, bst.dup_comm
        )
        ev = h.evaluator
        assert isinstance(ev, SymIntProto61Eval)
        out["evo1034_ag98"][str(u_lim)] = {
            "base_ram_per_u": round(b_ram / u_lim, 3),
            "hf_wide_ram_per_u": round(hst.strict_ram_ops / u_lim, 3),
            "ram_ratio": round(hst.strict_ram_ops / b_ram, 4),
            "base_calls": b_calls,
            "hf_wide_calls": ev.total_calls,
            "calls_ratio": round(ev.total_calls / b_calls, 4),
            "iv_hits": ev.interval_hits,
            "iv_gen_hits": ev.interval_gen_hits,
            "total_leaves": ev.total_leaves,
        }
        h.clear_net()
        r = out["evo1034_ag98"][str(u_lim)]
        print(
            f"  [AG98 evo_1034 u={u_lim:>6d}] base={r['base_ram_per_u']:6.2f}/u -> hf_wide={r['hf_wide_ram_per_u']:6.2f}/u "
            f"({r['ram_ratio']:.4f}x) | calls {r['base_calls']}->{r['hf_wide_calls']} ({r['calls_ratio']:.4f}x) | "
            f"iv_gen={r['iv_gen_hits']}",
            flush=True,
        )

    for u_lim in (10_000, 25_000, 50_000):
        b = make_ls10_net(enable_fast=True, use_baseline_eval=True)
        b.compile_term(EVO_1034, placement="allAPP", root_demand="nfrc")
        bst = b.run(schedule="fifo", max_steps=u_lim)

        h = make_ls10_net(enable_fast=True, enable_intervals=True, enable_contract_pol=False, hash_first_wide_only=True, diagnostic=True)
        h.compile_term(EVO_1034, placement="allAPP", root_demand="nfrc")
        hst = h.run(schedule="fifo", max_steps=u_lim)
        assert (hst.u_commits, hst.beta_commits, hst.dup_ann, hst.dup_comm) == (
            bst.u_commits, bst.beta_commits, bst.dup_ann, bst.dup_comm
        )
        ev = h.evaluator
        assert isinstance(ev, SymIntLSEval)
        out["evo1034_ls10"][str(u_lim)] = {
            "base_ram_per_u": round(bst.strict_ram_ops / u_lim, 3),
            "hf_wide_ram_per_u": round(hst.strict_ram_ops / u_lim, 3),
            "ram_ratio": round(hst.strict_ram_ops / bst.strict_ram_ops, 4),
            "base_calls": b.evaluator.total_calls,
            "hf_wide_calls": ev.total_calls,
            "calls_ratio": round(ev.total_calls / b.evaluator.total_calls, 4),
            "iv_gen_hits": ev.interval_gen_hits,
        }
        r = out["evo1034_ls10"][str(u_lim)]
        print(
            f"  [LS10 evo_1034 u={u_lim:>6d}] base={r['base_ram_per_u']:6.2f}/u -> hf_wide={r['hf_wide_ram_per_u']:6.2f}/u "
            f"({r['ram_ratio']:.4f}x) | calls {r['base_calls']}->{r['hf_wide_calls']} ({r['calls_ratio']:.4f}x) | "
            f"iv_gen={r['iv_gen_hits']}",
            flush=True,
        )

    for k in (16, 24, 32, 40):
        t = make_unsafe_ls_btree_v1(k)
        b = make_ag98_net(balance_mode="single_owner", use_baseline_eval=True)
        b.compile_term(t, placement="allAPP", root_demand="nfrc")
        bst = b.run(schedule="fifo", max_steps=100_000)
        b_ram, b_calls = bst.strict_ram_ops, b.evaluator.total_calls
        b.clear_net()

        h = make_ag98_net(
            balance_mode="single_owner",
            enable_intervals=True,
            enable_contract_pol=False,
            hash_first_wide_only=True,
            diagnostic=True,
        )
        h.compile_term(t, placement="allAPP", root_demand="nfrc")
        hst = h.run(schedule="fifo", max_steps=100_000)
        assert (hst.u_commits, hst.beta_commits, hst.dup_ann, hst.dup_comm) == (
            bst.u_commits, bst.beta_commits, bst.dup_ann, bst.dup_comm
        )
        ev = h.evaluator
        assert isinstance(ev, SymIntProto61Eval)
        out["btree_ag98"][str(k)] = {
            "u": bst.u_commits,
            "base_ram_per_u": round(b_ram / bst.u_commits, 3),
            "hf_wide_ram_per_u": round(hst.strict_ram_ops / bst.u_commits, 3),
            "ram_ratio": round(hst.strict_ram_ops / b_ram, 4),
            "base_calls": b_calls,
            "hf_wide_calls": ev.total_calls,
            "iv_gen_hits": ev.interval_gen_hits,
        }
        h.clear_net()
        r = out["btree_ag98"][str(k)]
        print(
            f"  [AG98 btree({k:>2d}) u={r['u']:>4d}] base={r['base_ram_per_u']:6.2f}/u -> hf_wide={r['hf_wide_ram_per_u']:6.2f}/u "
            f"({r['ram_ratio']:.4f}x) | calls {r['base_calls']}->{r['hf_wide_calls']}",
            flush=True,
        )
    return out


# =============================================================================
# 2. Surgical Gap & Query-Sequence Autopsy (`unsafe_LS_btree_v1(24)` & `evo_1034(25k)`)
# =============================================================================

class AutopsyEval(SymIntProto61Eval):
    """Records exact `(s, lo_v, hi_v, delta, pop_len, push_len)` on every Cat miss per node."""

    def __init__(self, bits: Any) -> None:
        super().__init__(bits, enable_intervals=True, enable_contract_pol=False, diagnostic=True)
        self.node_events: Dict[Tuple[int, bool], List[Tuple[int, int, int, int, int, int]]] = defaultdict(list)

    def _eval_sub(self, node, rev, s, stk, cnt):
        was_cat = (node.kind == "cat")
        c_before = self.total_misses
        res = super()._eval_sub(node, rev, s, stk, cnt)
        if was_cat and self.total_misses > c_before:
            s_out, push, pop, _, lo_v, hi_v, _ = res
            self.node_events[(id(node), rev)].append((s, lo_v, hi_v, s_out - s, pop.length, push.length))
        return res


def run_surgical_autopsy() -> Dict[str, Any]:
    print("\n=== PART 2: SURGICAL COLD-MISS & GAP AUTOPSY ===", flush=True)
    out: Dict[str, Any] = {}
    for label, term, ms in [
        ("unsafe_LS_btree_24", make_unsafe_ls_btree_v1(24), 50_000),
        ("evo_1034_25k",       EVO_1034,                    25_000),
    ]:
        net = make_ag98_net(balance_mode="single_owner", enable_fast=True)
        ev = AutopsyEval(net.bits)
        net.evaluator = ev
        net.compile_term(term, placement="allAPP", root_demand="nfrc")
        net.run(schedule="fifo", max_steps=ms)

        # Summarize top 5 nodes with most misses
        top = sorted(ev.node_events.items(), key=lambda kv: len(kv[1]), reverse=True)[:5]
        wide_hi_inf = 0
        wide_lo_neginf = 0
        wide_finite = 0
        wide_mono_dec = 0
        wide_mono_inc = 0
        nodes_with_multi_wide = 0
        for nk, evs in ev.node_events.items():
            w_slots = []
            for s, lo_v, hi_v, d, pl, psl in evs:
                if hi_v - lo_v >= 2 and pl == 0 and psl == 0:
                    w_slots.append((s, lo_v, hi_v))
                    if hi_v >= INF:
                        wide_hi_inf += 1
                    elif lo_v <= NEG_INF:
                        wide_lo_neginf += 1
                    else:
                        wide_finite += 1
            if len(w_slots) >= 2:
                nodes_with_multi_wide += 1
                ss = [x[0] for x in w_slots]
                if all(ss[i] > ss[i + 1] for i in range(len(ss) - 1)):
                    wide_mono_dec += 1
                elif all(ss[i] < ss[i + 1] for i in range(len(ss) - 1)):
                    wide_mono_inc += 1

        samples = []
        for nk, evs in top[:3]:
            samples.append({
                "total_misses_on_node": len(evs),
                "first_12_events": [
                    {"s": s, "lo": ("-INF" if lo <= NEG_INF else lo), "hi": ("+INF" if hi >= INF else hi), "d": d, "pop": pl, "push": psl}
                    for s, lo, hi, d, pl, psl in evs[:12]
                ],
            })
        top_wide = sorted(
            [(nk, [e for e in evs if e[2] - e[1] >= 2 and e[4] == 0 and e[5] == 0]) for nk, evs in ev.node_events.items()],
            key=lambda kv: len(kv[1]),
            reverse=True,
        )[:3]
        wide_samples = [
            {
                "wide_misses_on_node": len(wevs),
                "first_10_wide": [
                    {"s": s, "lo": ("-INF" if lo <= NEG_INF else lo), "hi": ("+INF" if hi >= INF else hi), "d": d}
                    for s, lo, hi, d, _, _ in wevs[:10]
                ],
            }
            for _, wevs in top_wide if wevs
        ]
        out[label] = {
            "total_misses": ev.total_misses,
            "first_visit_node": ev.miss_first_visit_node,
            "new_slot_gap": ev.miss_new_slot_gap,
            "new_slot_active": ev.miss_new_slot_active,
            "same_slot_new_pop": ev.miss_same_slot_new_pop,
            "iv_gen_hits": ev.interval_gen_hits,
            "wide_miss_breakdown": {
                "hi_is_inf": wide_hi_inf,
                "lo_is_neginf": wide_lo_neginf,
                "finite_gap": wide_finite,
            },
            "nodes_with_2plus_wide_misses": nodes_with_multi_wide,
            "strictly_decreasing_wide_nodes": wide_mono_dec,
            "strictly_increasing_wide_nodes": wide_mono_inc,
            "top_nodes": samples,
            "top_wide_nodes": wide_samples,
        }
        net.clear_net()
        print(
            f"  [{label}] misses={ev.total_misses} | wide(hi=+INF:{wide_hi_inf}, lo=-INF:{wide_lo_neginf}, finite:{wide_finite}) | "
            f"multi_wide_nodes={nodes_with_multi_wide} (dec={wide_mono_dec}, inc={wide_mono_inc})",
            flush=True,
        )
        print(f"    sample top node ({samples[0]['total_misses_on_node']} misses): {samples[0]['first_12_events'][:6]}", flush=True)
        if wide_samples:
            print(f"    sample top WIDE node ({wide_samples[0]['wide_misses_on_node']} wide): {wide_samples[0]['first_10_wide'][:6]}", flush=True)
    return out


# =============================================================================
# 3. Hard SRT Suite (`#874, #987, #989, #1167, #1192, #1074, #1162`)
# =============================================================================

def run_srt_hard_suite() -> Dict[str, Any]:
    print("\n=== PART 3: HARD SRT SUITE (DemandWalk, AG98: NB / SO-AVL / SO+HF-Wide / Halv / Splay / SCold) ===", flush=True)
    repo = sob.resolve_srt_repo()
    all_tests = load_test_file(repo / "tests")
    srt_specs = [
        (874, 60_000, 12.0),
        (987, 25_000, 8.0),
        (989, 25_000, 8.0),
        (1167, 40_000, 8.0),
        (1192, 40_000, 8.0),
        (1074, 40_000, 8.0),
        (1162, 40_000, 8.0),
    ]
    modes = [
        ("no_balance",     "no_balance",   True,  False, False, False, "none"),
        ("single_owner",   "single_owner", True,  False, False, False, "none"),
        ("so_hf_wide",     "single_owner", False, True,  False, True,  "none"),
        ("so_symint_cpol", "single_owner", False, True,  True,  False, "none"),
        ("tarjan_halving", "no_balance",   False, False, False, False, "halving"),
        ("tarjan_splay",   "no_balance",   False, False, False, False, "splay"),
        ("tarjan_scold",   "no_balance",   False, False, False, False, "splay_cold"),
    ]
    out: Dict[str, Any] = {}
    for tid, max_st, tout in srt_specs:
        _, lbl, src_blc, nf_blc = all_tests[tid - 1]
        term = parse_blc(src_blc)
        key = f"SRT#{tid}"
        row: Dict[str, Any] = {"label": lbl[:40], "modes": {}}
        for mname, bmode, use_base, iv_on, cpol_on, hfw, tmode in modes:
            t0 = time.perf_counter()
            net = make_ag98_net(
                balance_mode=bmode,
                enable_fast=True,
                enable_intervals=iv_on,
                enable_contract_pol=cpol_on,
                hash_first_wide_only=hfw,
                tarjan_mode=tmode,
                diagnostic=(mname in ("so_hf_wide", "so_symint_cpol")),
                track_weakrefs=True,
                use_baseline_eval=use_base,
            )
            net.compile_term(term, placement="allLAPP", root_demand="none")
            nf, timed_out = net.run_demand_walk(max_steps=max_st, timeout_s=tout)
            wall = time.perf_counter() - t0
            _, rc_mm = net.audit_refcounts()
            assert rc_mm == 0, f"RC mismatch on {key} {mname}: {rc_mm}"
            nf_ok = (to_blc(nf) == nf_blc) if nf is not None else None
            assert nf_ok is not False, f"NF mismatch on {key} {mname}!"
            st = net.stats
            ev = net.evaluator
            rec: Dict[str, Any] = {
                "u": st.u_commits,
                "halted": (nf is not None),
                "timed_out": timed_out,
                "nf_ok": nf_ok,
                "strict_ram_ops": st.strict_ram_ops,
                "ram_per_u": round(st.strict_ram_ops / max(1, st.u_commits), 3),
                "a3p_calls": ev.total_calls,
                "mEval": ev.max_single_eval_calls,
                "max_depth": net.rope_ops.max_depth_seen,
                "wall_s": round(wall, 3),
            }
            if not use_base:
                assert isinstance(ev, SymIntProto61Eval)
                rec["iv_hits"] = ev.interval_hits
                rec["iv_gen_hits"] = ev.interval_gen_hits
                rec["cpol_merges"] = ev.contract_pol_merges
                rec["tarjan_rots"] = ev.tarjan_rotations
            wt = net.rope_ops.weak_tracker
            net.clear_net()
            del net
            gc.collect()
            assert wt is not None and len(wt) == 0, f"GC leak on {key} {mname}: {len(wt)}"
            row["modes"][mname] = rec
        out[key] = row
        m = row["modes"]
        print(
            f"  {key:<8s} (u={m['no_balance']['u']:>5d}, h={int(m['no_balance']['halted'])}) | "
            f"NB={m['no_balance']['ram_per_u']:5.2f} SO={m['single_owner']['ram_per_u']:5.2f} "
            f"HFw={m['so_hf_wide']['ram_per_u']:5.2f}(gen={m['so_hf_wide']['iv_gen_hits']}) "
            f"Halv={m['tarjan_halving']['ram_per_u']:5.2f} Splay={m['tarjan_splay']['ram_per_u']:5.2f} "
            f"SCold={m['tarjan_scold']['ram_per_u']:5.2f}",
            flush=True,
        )
    return out


def main() -> None:
    t0 = time.perf_counter()
    res = {
        "hash_first_wide_only": run_hash_first_wide_only(),
        "surgical_autopsy": run_surgical_autopsy(),
        "srt_hard_suite": run_srt_hard_suite(),
        "elapsed_s": 0.0,
    }
    res["elapsed_s"] = round(time.perf_counter() - t0, 2)
    aux_path = os.path.join(THIS_DIR, "results_autopsy_srt.json")
    with open(aux_path, "w", encoding="utf-8") as f:
        json.dump(res, f, indent=2)

    # Assemble single unified results.json
    unified: Dict[str, Any] = {}
    for key, fname in [
        ("soundness", "soundness_results.json"),
        ("symint_and_contract_pol", "results_symint_cpol.json"),
        ("tarjan_vs_avl", "results_tarjan.json"),
        ("autopsy_hfwide_and_srt", "results_autopsy_srt.json"),
    ]:
        p = os.path.join(THIS_DIR, fname)
        if os.path.exists(p):
            with open(p, "r", encoding="utf-8") as f:
                unified[key] = json.load(f)
    unified_path = os.path.join(THIS_DIR, "results.json")
    with open(unified_path, "w", encoding="utf-8") as f:
        json.dump(unified, f, indent=2)
    print(f"\nAssembled unified {unified_path} in {res['elapsed_s']}s!", flush=True)


if __name__ == "__main__":
    main()
