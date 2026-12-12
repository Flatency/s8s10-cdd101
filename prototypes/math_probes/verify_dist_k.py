"""Verify exact soundness (readback) and schedule-independence of the exponential dist_k killer!"""
from __future__ import annotations

import sys
sys.path.insert(0, r"d:\Documents\Google Gemini\Bookkeeping Research\research_baselines")
from lambda_term import normalize, parse, term_size

from forest_dag import DagProfiler, PairTree, LCombTree, RCombTree, VAR, EMPTY, forest_dag_size
from sim_dag import encode_lambdascope_dag, step_dag_net, DagScheduler, run_dag


def make_dist_k(k: int):
    inner_expr = (
        "((λv2.λv3.λv4.v2 (v3 v4)) v0 v0 "
        "((λv2.v2 ((λv3.v3 (λv4.(λv5.λv6.v5 (λv7.v5 (v7 v6))) v2 (v1 v4))) (v0 v2))) (v0 v1)))"
    )
    body = inner_expr
    for _ in range(k):
        body = f"(v0 {body})"
    s = (
        f"(λv0.λv1.{body}) "
        "(λv0.λv1.λv2.v0 (v0 v1) (λv3.v0 v2 v3)) (λv0.λv1.v0 v1) "
        "(λv0.(λv1.λv2.v1 (v1 (v1 v2))) (v0 (v0 v0)) v0)"
    )
    return parse(s)


def describe_tree(t, depth=4):
    if depth == 0:
        return f"..(v={t.vars})"
    if t is VAR:
        return "V"
    if t is EMPTY:
        return "E"
    if isinstance(t, PairTree):
        return f"P({describe_tree(t.left, depth-1)},{describe_tree(t.right, depth-1)})"
    if isinstance(t, LCombTree):
        return f"LC({describe_tree(t.base, depth-1)},{describe_tree(t.rep, depth-1)},{t.k})"
    if isinstance(t, RCombTree):
        return f"RC({describe_tree(t.rep, depth-1)},{describe_tree(t.base, depth-1)},{t.k})"
    return str(t)


def main():
    print("=== 1. EXACT READBACK VERIFICATION OF dist_1 ===")
    t1 = make_dist_k(1)
    nf, bsteps = normalize(t1, max_steps=50_000, max_size=50_000)
    print(f"dist_1: term_size={term_size(t1)}, beta_normalizes={nf is not None}, beta_steps={bsteps}, nf_size={term_size(nf) if nf else None}")
    if nf is not None:
        for mode, ce in (("lambdascope", False), ("ag98", False)):
            m = run_dag(t1, "dist_1", mode=mode, schedule="fifo", max_steps=5000, collapse_empty=ce, expected_nf=nf, do_readback=True, sample_dag_every=0)
            assert m.halted and m.readback_ok, f"Readback failed {mode}: {m.readback_error}"
            print(f"  PASS {mode} exact readback! u={m.u_native}")

    print("\n=== 2. INSPECTING THE 108-RUN CANTOR FOREST IN dist_2 (LAMBDASCOPE_HC) ===")
    t2 = make_dist_k(2)
    prof = DagProfiler(collapse_empty=False, use_rle_combs=True, hash_cons=True, max_single_op_work=500_000)
    net = encode_lambdascope_dag(t2, prof)
    sched = DagScheduler("dup_first")
    best_f = None
    best_step = 0
    for step in range(1, 1000):
        pair = sched.pick(net)
        if pair is None:
            break
        step_dag_net(net, pair[0], pair[1])
        for nd in net.nodes.values():
            for f in nd.labels:
                if best_f is None or len(f.runs) > len(best_f.runs):
                    best_f = f
                    best_step = step
    print(f"Peak forest at step={best_step}: runs={len(best_f.runs)}, total_slots={best_f.total_slots}, dag={forest_dag_size(best_f)}")
    print("First 24 runs:", [(describe_tree(tr, 3), c) for tr, c in best_f.runs[:24]])

    print("\n=== 3. SCHEDULE-INDEPENDENCE CHECK ON dist_4 (u=519) ACROSS ALL SCHEDULES ===")
    t4 = make_dist_k(4)
    for mode, ce in (("lambdascope", False), ("ag98", True)):
        for sched_name in ("fifo", "lifo", "old", "new", "dup_first", "beta_first", "manager_last", "manager_first", "rperm", "random"):
            m = run_dag(
                t4, "dist_4", mode=mode, schedule=sched_name, seed=7,
                max_steps=3000, collapse_empty=ce, use_rle_combs=True, hash_cons=True,
                sample_dag_every=0, max_ram_ops=1_500_000,
            )
            print(
                f"  {m.system:14s} [{m.schedule:13s}]: u={m.u_native:4d} halt={str(m.halted):5s} ram={m.total_ram_ops:7d} "
                f"ram/u={m.ram_ops_per_u:6.1f} mComp={m.max_single_compose_work:6d} mCross={m.max_single_cross_work:6d} "
                f"mRuns={m.max_runs:4d} mDist={m.max_distinct_top_trees:3d}"
            )


if __name__ == "__main__":
    main()
