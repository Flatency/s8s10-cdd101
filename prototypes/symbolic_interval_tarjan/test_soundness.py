#!/usr/bin/env python3
"""Sprint 19 Track 19B — Strict Soundness Verification Suite (`test_soundness.py`).

Verifies 0 mismatches, 0 refcount errors, 0 WeakSet GC leaks across:
  1. 200 random AG98 SafeRope DAGs (including gaps, overlaps, rev, shared sub-DAGs):
     - Direct interval soundness check (`[lo_v, hi_v)` probed across multiple slots & random suffixes!)
     - Lockstep output parity vs frozen `Proto61RopeEval` for:
       * `SymInt + contractPol`
       * `SymInt + contractPol + tarjan_halving`
       * `SymInt + contractPol + tarjan_splay`
       * `SymInt + contractPol + tarjan_splay_cold`
  2. 200 random Pure-F+ LSSafeRope DAGs (including `lift`, `rev`, `bshift`, `cat`):
     - Direct interval soundness check + 100% output parity vs frozen `LSRopeEval`.
  3. 250 random closed λ-terms on AG98 (`Proto 6.1`, `Fast=True` & `Fast=False`, `fifo` & `lifo`)
     with 100% lockstep `(u, beta, dup_ann, dup_comm, halted)` + readback NF parity +
     `audit_refcounts() == 0` + `WeakSet GC leaks == 0`!
  4. 250 random closed λ-terms on Pure-F+ (`LS10FusedNet`, `Fast=True` & `Fast=False`)
     with 100% lockstep `(u, beta, dup_ann, dup_comm, halted)` + readback NF parity!
"""
from __future__ import annotations

import gc
import json
import os
import random
import sys
import time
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
import proto61_s8s10 as p61  # noqa: E402
import ls10_fused_proto as ls10  # noqa: E402
import single_owner_balance as sob  # noqa: E402
from run_proto61_frozen_suite import random_closed_term  # noqa: E402


def _rand_bitstr(rng: random.Random, min_len: int = 0, max_len: int = 8) -> str:
    n = rng.randint(min_len, max_len)
    return "".join(rng.choice("01") for _ in range(n))


def test_random_ag98_dags(n_dags: int = 200, seed: int = 190201) -> Dict[str, Any]:
    print(f"=== SOUNDNESS 1: {n_dags} RANDOM AG98 SAFEROPE DAGS ===", flush=True)
    rng = random.Random(seed)
    total_queries = 0
    interval_probes = 0
    mismatches = 0
    gc_leaks = 0
    total_iv_hits = 0
    total_cpol_merges = 0
    total_tarjan_rots = 0

    for idx in range(n_dags):
        # Build a random DAG of positive shifts (so pushforward is always total on non-empty bitstrings)
        bits_ref = p61.LocalBitOps()
        rops_ref = sob.OwnedRopeOps(balance_mode="no_balance", enable_fast=False)
        ev_ref = p61.Proto61RopeEval(bits_ref)

        # Generate recipe so all modes build isomorphic DAGs
        n_steps = rng.randint(5, 24)
        recipe: List[Tuple[Any, ...]] = []
        pool_len = 0
        for step in range(n_steps):
            if pool_len < 2 or rng.random() < 0.45:
                m = rng.choice([0, 1, 2, 3, 5, 8, 12, 20])
                k = rng.randint(1, 3)
                tb = rng.choice([True, False])
                recipe.append(("shift", m, k, tb))
                pool_len += 1
            elif rng.random() < 0.25:
                a = rng.randrange(pool_len)
                recipe.append(("rev", a))
                pool_len += 1
            else:
                a = rng.randrange(pool_len)
                b = rng.randrange(pool_len)
                recipe.append(("cat", a, b))
                pool_len += 1

        def build(rops: sob.OwnedRopeOps) -> Tuple[sob.OwnedGCSafeRope, List[sob.OwnedGCSafeRope]]:
            pool: List[sob.OwnedGCSafeRope] = []
            for op in recipe:
                if op[0] == "shift":
                    _, m, k, tb = op
                    pool.append(rops.mk_shift(m, k, m, False, tb, force_mix=True))
                elif op[0] == "rev":
                    pool.append(rops.rev_owned(rops.clone_ref(pool[op[1]])))
                else:
                    pool.append(rops.cat_owned(rops.clone_ref(pool[op[1]]), rops.clone_ref(pool[op[2]])))
            root = rops.clone_ref(pool[-1])
            # Drop all intermediate pool refs on half the DAGs to exercise rc==1 chains!
            if idx % 2 == 0:
                for nd in pool:
                    rops.drop_ref(nd)
                pool.clear()
            return root, pool

        root_ref, pool_ref = build(rops_ref)
        # Generate queries (with enough suffix bits so bwd shifts don't hit whole unit interval)
        queries: List[Tuple[int, str]] = []
        for _ in range(30):
            s = rng.randint(0, 26)
            b = _rand_bitstr(rng, 4, 10) + "1"  # ensure at least one '1' so AG98 bwd never underflows
            queries.append((s, b))
        # Also include gap sweeps & sibling pairs (0 vs 1) to trigger interval hits & contractPol!
        base_s = rng.randint(0, 15)
        for ds in range(8):
            queries.append((base_s + ds, "01011"))
        pref = _rand_bitstr(rng, 0, 3)
        queries.append((base_s, pref + "0101"))
        queries.append((base_s, pref + "1101"))

        ref_outs: List[Tuple[int, str]] = []
        for s, bstr in queries:
            try:
                iv, _, _ = ev_ref.eval_interval(root_ref, (s, bits_ref.from_str(bstr)))
                ref_outs.append((iv[0], bits_ref.to_str(iv[1])))
            except p61.Proto61Error:
                ref_outs.append((-1, "ERR"))

        for tmode in ("none", "halving", "splay", "splay_cold"):
            bits_t = p61.LocalBitOps()
            rops_t = sob.OwnedRopeOps(balance_mode="no_balance", enable_fast=False, track_weakrefs=True)
            ev_t = SymIntProto61Eval(
                bits_t,
                enable_intervals=True,
                enable_contract_pol=True,
                enable_coalesce=True,
                tarjan_mode=tmode,
                diagnostic=False,
            )
            root_t, pool_t = build(rops_t)
            for (s, bstr), expected in zip(queries, ref_outs):
                total_queries += 1
                try:
                    if tmode == "none":
                        # Also probe returned validity interval directly!
                        stk = bits_t.from_str(bstr)
                        s_out, push, pop, rem, lo_v, hi_v, _ = ev_t._eval_sub(root_t, False, s, stk, [0])
                        got = (s_out, bits_t.to_str(bits_t.cat(push, rem)))
                        if got != expected:
                            mismatches += 1
                        if expected[0] != -1 and hi_v - lo_v >= 2:
                            delta = s_out - s
                            probe_lo = max(0, lo_v)
                            probe_hi = min(28, hi_v)
                            for sp in range(probe_lo, min(probe_lo + 4, probe_hi)):
                                interval_probes += 1
                                riv, _, _ = ev_ref.eval_interval(root_ref, (sp, bits_ref.from_str(bstr)))
                                if riv[0] != sp + delta or bits_ref.to_str(riv[1]) != bstr:
                                    mismatches += 1
                    else:
                        iv, _, _ = ev_t.eval_interval(root_t, (s, bits_t.from_str(bstr)))
                        got = (iv[0], bits_t.to_str(iv[1]))
                        if got != expected:
                            mismatches += 1
                except p61.Proto61Error:
                    if expected[0] != -1:
                        mismatches += 1

            total_iv_hits += ev_t.interval_hits
            total_cpol_merges += ev_t.contract_pol_merges
            total_tarjan_rots += ev_t.tarjan_rotations

            wt = rops_t.weak_tracker
            rops_t.drop_ref(root_t)
            while pool_t:
                rops_t.drop_ref(pool_t.pop())
            del root_t, pool_t
            gc.collect()
            assert wt is not None
            if len(wt) != 0:
                gc_leaks += len(wt)

        rops_ref.drop_ref(root_ref)
        for nd in pool_ref:
            rops_ref.drop_ref(nd)

    print(
        f"  AG98 DAGs={n_dags} queries={total_queries} iv_probes={interval_probes} "
        f"mismatches={mismatches} gc_leaks={gc_leaks} iv_hits={total_iv_hits} "
        f"cpol_merges={total_cpol_merges} tarjan_rots={total_tarjan_rots}",
        flush=True,
    )
    assert mismatches == 0 and gc_leaks == 0
    return {
        "dags": n_dags,
        "queries": total_queries,
        "interval_probes": interval_probes,
        "mismatches": mismatches,
        "gc_leaks": gc_leaks,
        "interval_hits": total_iv_hits,
        "contract_pol_merges": total_cpol_merges,
        "tarjan_rotations": total_tarjan_rots,
    }


def test_random_ls10_dags(n_dags: int = 200, seed: int = 190202) -> Dict[str, Any]:
    print(f"=== SOUNDNESS 2: {n_dags} RANDOM PURE-F+ (LS10) DAGS ===", flush=True)
    rng = random.Random(seed)
    total_queries = 0
    interval_probes = 0
    mismatches = 0
    total_iv_hits = 0
    total_cpol_merges = 0
    total_cpol_promos = 0

    for _ in range(n_dags):
        bits_ref = ls10.LocalBitOps()
        rops_ref = ls10.LSSafeRopeOps(enable_fast=False, enable_dag_safe_avl=False)
        ev_ref = ls10.LSRopeEval(bits_ref, cache_k=0)

        bits_t = ls10.LocalBitOps()
        rops_t = ls10.LSSafeRopeOps(enable_fast=False, enable_dag_safe_avl=False)
        ev_t = SymIntLSEval(bits_t, enable_intervals=True, enable_contract_pol=True, enable_coalesce=True)

        n_steps = rng.randint(5, 24)
        pool_r: List[ls10.LSSafeRope] = []
        pool_t: List[ls10.LSSafeRope] = []
        for _ in range(n_steps):
            r = rng.random()
            if len(pool_r) < 2 or r < 0.40:
                m = rng.choice([0, 1, 2, 3, 5, 8, 12, 18])
                k = rng.randint(1, 3)
                tb = rng.choice([True, False])
                pool_r.append(rops_ref.mk_bshift(m, k, tb, force_mix=True))
                pool_t.append(rops_t.mk_bshift(m, k, tb, force_mix=True))
            elif r < 0.55:
                a = rng.randrange(len(pool_r))
                d = rng.randint(1, 4)
                pool_r.append(rops_ref.lift(pool_r[a], d))
                pool_t.append(rops_t.lift(pool_t[a], d))
            elif r < 0.72:
                a = rng.randrange(len(pool_r))
                pool_r.append(rops_ref.rev(pool_r[a]))
                pool_t.append(rops_t.rev(pool_t[a]))
            else:
                a = rng.randrange(len(pool_r))
                b = rng.randrange(len(pool_r))
                pool_r.append(rops_ref.cat(pool_r[a], pool_r[b]))
                pool_t.append(rops_t.cat(pool_t[a], pool_t[b]))

        root_r, root_t = pool_r[-1], pool_t[-1]
        queries: List[Tuple[int, str]] = []
        for _ in range(30):
            queries.append((rng.randint(0, 26), _rand_bitstr(rng, 0, 8)))
        base_s = rng.randint(0, 14)
        for ds in range(8):
            queries.append((base_s + ds, "010"))
        pref = _rand_bitstr(rng, 0, 3)
        queries.append((base_s, pref + "0"))
        queries.append((base_s, pref + "1"))
        queries.append((base_s, pref))

        for s, bstr in queries:
            total_queries += 1
            ref_pt, _, _ = ev_ref.eval_point(root_r, (s, bits_ref.strip_ones(bits_ref.from_str(bstr))))
            t_pt, _, _ = ev_t.eval_point(root_t, (s, bits_t.strip_ones(bits_t.from_str(bstr))))
            if ref_pt[0] != t_pt[0] or bits_ref.to_str(ref_pt[1]) != bits_t.to_str(t_pt[1]):
                mismatches += 1
            # Probe exact interval soundness
            stk_t = bits_t.strip_ones(bits_t.from_str(bstr))
            s_out, push, pop, rem, lo_v, hi_v = ev_t._eval_sub(root_t, False, s, stk_t, [0])
            if hi_v - lo_v >= 2:
                delta = s_out - s
                probe_lo = max(0, lo_v)
                probe_hi = min(28, hi_v)
                for sp in range(probe_lo, min(probe_lo + 4, probe_hi)):
                    interval_probes += 1
                    rpt, _, _ = ev_ref.eval_point(root_r, (sp, bits_ref.strip_ones(bits_ref.from_str(bstr))))
                    if rpt[0] != sp + delta or bits_ref.to_str(rpt[1]) != bits_ref.to_str(bits_ref.strip_ones(bits_ref.from_str(bstr))):
                        mismatches += 1

        total_iv_hits += ev_t.interval_hits
        total_cpol_merges += ev_t.contract_pol_merges
        total_cpol_promos += ev_t.contract_pol_promotions

    print(
        f"  LS10 DAGs={n_dags} queries={total_queries} iv_probes={interval_probes} "
        f"mismatches={mismatches} iv_hits={total_iv_hits} "
        f"cpol_merges={total_cpol_merges} cpol_promos={total_cpol_promos}",
        flush=True,
    )
    assert mismatches == 0
    return {
        "dags": n_dags,
        "queries": total_queries,
        "interval_probes": interval_probes,
        "mismatches": mismatches,
        "interval_hits": total_iv_hits,
        "contract_pol_merges": total_cpol_merges,
        "contract_pol_promotions": total_cpol_promos,
    }


def test_random_lambda_terms(n_terms: int = 250, seed: int = 190203) -> Dict[str, Any]:
    print(f"=== SOUNDNESS 3: {n_terms} RANDOM CLOSED LAMBDA TERMS (AG98 & PURE-F+ LS10) ===", flush=True)
    rng = random.Random(seed)
    terms = [random_closed_term(rng, max_depth=rng.choice([4, 5]), env_depth=0) for _ in range(n_terms)]

    # AG98 configs tested against frozen Proto61Net
    ag98_configs = [
        ("symint_cpol_so",        "single_owner", True,  True, True, "none"),
        ("symint_cpol_nb_splay",  "no_balance",   False, True, True, "splay"),
        ("symint_cpol_nb_halv",   "no_balance",   False, True, True, "halving"),
        ("symint_cpol_nb_scold",  "no_balance",   False, True, True, "splay_cold"),
    ]
    ag98_res: Dict[str, Any] = {}
    for cname, bmode, fast, iv_on, cpol_on, tmode in ag98_configs:
        lockstep_ok = nf_ok = lockstep_mis = nf_mis = rc_err = gc_leaks = 0
        for idx, t in enumerate(terms):
            sched = "fifo" if idx % 2 == 0 else "lifo"
            ref = p61.Proto61Net(enable_fast_path=fast, enable_orig_bypass=True)
            ref.compile_term(t, placement="allAPP", root_demand="nfrc")
            rst = ref.run(schedule=sched, max_steps=1200)

            net = make_ag98_net(
                balance_mode=bmode,
                enable_fast=fast,
                enable_intervals=iv_on,
                enable_contract_pol=cpol_on,
                tarjan_mode=tmode,
                track_weakrefs=True,
            )
            net.compile_term(t, placement="allAPP", root_demand="nfrc")
            st = net.run(schedule=sched, max_steps=1200)
            _, mm = net.audit_refcounts()
            rc_err += mm

            sig_ref = (rst.u_commits, rst.beta_commits, rst.dup_ann, rst.dup_comm, rst.halted)
            sig_got = (st.u_commits, st.beta_commits, st.dup_ann, st.dup_comm, st.halted)
            if sig_ref == sig_got:
                lockstep_ok += 1
            else:
                lockstep_mis += 1

            if rst.halted and st.halted:
                rnf = ref.readback(fuel=50_000)
                gnf = net.readback(fuel=50_000)
                if rnf == gnf:
                    nf_ok += 1
                else:
                    nf_mis += 1

            wt = net.rope_ops.weak_tracker
            net.clear_net()
            del net
            gc.collect()
            assert wt is not None
            if len(wt) != 0:
                gc_leaks += len(wt)

        ag98_res[cname] = {
            "terms": n_terms,
            "lockstep_ok": lockstep_ok,
            "lockstep_mismatches": lockstep_mis,
            "nf_ok": nf_ok,
            "nf_mismatches": nf_mis,
            "rc_errors": rc_err,
            "gc_leaks": gc_leaks,
        }
        print(
            f"  [AG98 {cname:<21s}] lockstep={lockstep_ok}/{n_terms} (mis={lockstep_mis}) "
            f"nf_ok={nf_ok} (mis={nf_mis}) rc_err={rc_err} gc_leaks={gc_leaks}",
            flush=True,
        )
        assert lockstep_mis == 0 and nf_mis == 0 and rc_err == 0 and gc_leaks == 0

    # Pure-F+ LS10 configs tested against frozen LS10FusedNet
    ls10_res: Dict[str, Any] = {}
    for cname, fast in [("ls10_symint_cpol_fastT", True), ("ls10_symint_cpol_fastF", False)]:
        lockstep_ok = nf_ok = lockstep_mis = nf_mis = 0
        for idx, t in enumerate(terms):
            sched = "fifo" if idx % 2 == 0 else "lifo"
            ref = ls10.LS10FusedNet(enable_fast_path=fast, enable_orig_bypass=True, cache_k=0)
            ref.compile_term(t, placement="allAPP", root_demand="nfrc")
            rst = ref.run(schedule=sched, max_steps=1200)

            net = make_ls10_net(enable_fast=fast, enable_intervals=True, enable_contract_pol=True)
            net.compile_term(t, placement="allAPP", root_demand="nfrc")
            st = net.run(schedule=sched, max_steps=1200)

            sig_ref = (rst.u_commits, rst.beta_commits, rst.dup_ann, rst.dup_comm, rst.halted)
            sig_got = (st.u_commits, st.beta_commits, st.dup_ann, st.dup_comm, st.halted)
            if sig_ref == sig_got:
                lockstep_ok += 1
            else:
                lockstep_mis += 1

            if rst.halted and st.halted:
                rnf = ref.readback(fuel=50_000)
                gnf = net.readback(fuel=50_000)
                if rnf == gnf:
                    nf_ok += 1
                else:
                    nf_mis += 1

        ls10_res[cname] = {
            "terms": n_terms,
            "lockstep_ok": lockstep_ok,
            "lockstep_mismatches": lockstep_mis,
            "nf_ok": nf_ok,
            "nf_mismatches": nf_mis,
        }
        print(
            f"  [LS10 {cname:<21s}] lockstep={lockstep_ok}/{n_terms} (mis={lockstep_mis}) "
            f"nf_ok={nf_ok} (mis={nf_mis})",
            flush=True,
        )
        assert lockstep_mis == 0 and nf_mis == 0

    return {"ag98": ag98_res, "ls10": ls10_res}


def main() -> None:
    t0 = time.perf_counter()
    out = {
        "ag98_random_dags": test_random_ag98_dags(200),
        "ls10_random_dags": test_random_ls10_dags(200),
        "random_lambda_terms": test_random_lambda_terms(250),
        "elapsed_s": 0.0,
    }
    out["elapsed_s"] = round(time.perf_counter() - t0, 2)
    path = os.path.join(THIS_DIR, "soundness_results.json")
    with open(path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"\nALL SOUNDNESS CHECKS PASSED (0 mismatches, 0 rc errors, 0 gc leaks) in {out['elapsed_s']}s!", flush=True)


if __name__ == "__main__":
    main()
