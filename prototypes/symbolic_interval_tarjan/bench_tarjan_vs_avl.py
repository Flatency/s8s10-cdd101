#!/usr/bin/env python3
"""Sprint 19 Track 19B — Experiment 3:
Tarjan Path Compression (`rc == 1`: Splay / Halving / Cold-Splay) vs Single-Owner AVL vs No-Balance
on synthetic chains (`R_64..R_4096`, `R_512_shared_base`, `R_4096_shared_base`, random order, sparse gaps)
and real killers (`evo_1034`, `unsafe_LS_btree_v1`, `SqAltF0F1`, `dist_8`, `SRT#874`, `SRT#987`).
"""
from __future__ import annotations

import gc
import json
import os
import random
import sys
import time
from typing import Any, Dict, List, Optional, Tuple

THIS_DIR = os.path.dirname(os.path.abspath(__file__))
if THIS_DIR not in sys.path:
    sys.path.insert(0, THIS_DIR)

from symbolic_interval_tarjan import (  # noqa: E402
    SymIntProto61Eval,
    make_ag98_net,
)
import proto61_s8s10 as p61  # noqa: E402
import single_owner_balance as sob  # noqa: E402
from lambda_term import Term  # noqa: E402
from run_proto61_frozen_suite import (  # noqa: E402
    EVO_1034,
    make_dist_k,
    make_sq_alt_f0f1,
    make_unsafe_ls_btree_v1,
)
from run_srt_suite import load_test_file, parse_blc, to_blc  # noqa: E402


def _build_sparse_gap_chain(rops: sob.OwnedRopeOps, k: int, stride: int = 10) -> Tuple[sob.OwnedGCSafeRope, List[sob.OwnedGCSafeRope]]:
    """Left-leaning chain of `k` shifts at sparse slots `m = stride * j` (`j = 1..k`), creating
    size-(stride-2) pure-affine gaps between every pair of consecutive shifts."""
    cur = sob.OWNED_ID
    for j in range(1, k + 1):
        m = stride * j
        s = rops.mk_shift(m, 1, m, False, True, force_mix=True)
        cur = rops.cat_owned(cur, s)
    return cur, []


def run_exp_3a_synthetic_chains() -> Dict[str, Any]:
    print("\n=== EXP 3A: TARJAN PATH COMPRESSION (rc==1) VS SINGLE-OWNER AVL ON SYNTHETIC CHAINS ===", flush=True)
    # (name, k, shape, query_mode, skip_nb)
    configs: List[Tuple[str, int, str, str, bool]] = [
        ("R_64_left",           64,   "left",        "seq",    False),
        ("R_128_left",          128,  "left",        "seq",    False),
        ("R_256_left",          256,  "left",        "seq",    False),
        ("R_512_left",          512,  "left",        "seq",    False),
        ("R_1024_left",         1024, "left",        "seq",    False),
        ("R_4096_left",         4096, "left",        "seq",    True),
        ("R_512_right",         512,  "right",       "seq",    False),
        ("R_4096_right",        4096, "right",       "seq",    True),
        ("R_512_zigzag",        512,  "zigzag",      "seq",    False),
        ("R_4096_zigzag",       4096, "zigzag",      "seq",    True),
        ("R_512_shared_base",   512,  "shared_base", "seq",    False),
        ("R_4096_shared_base",  4096, "shared_base", "seq",    True),
        ("R_512_left_rand",     512,  "left",        "rand",   False),
        ("R_512_sparse_gaps",   512,  "sparse",      "gaps",   False),
    ]

    # (mode_name, balance_mode, use_base_eval, iv_on, cpol_on, tarjan_mode)
    mode_specs = [
        ("no_balance",          "no_balance",   True,  False, False, "none"),
        ("single_owner",        "single_owner", True,  False, False, "none"),
        ("tarjan_halving",      "no_balance",   False, False, False, "halving"),
        ("tarjan_splay",        "no_balance",   False, False, False, "splay"),
        ("tarjan_splay_cold",   "no_balance",   False, False, False, "splay_cold"),
        ("single_owner_symint", "single_owner", False, True,  True,  "none"),
        ("tarjan_splay_symint", "no_balance",   False, True,  True,  "splay"),
    ]

    out: Dict[str, Any] = {}
    for cname, k, shape, qmode, skip_nb in configs:
        out[cname] = {}
        if qmode == "seq":
            qslots = list(range(2, k + 2))
        elif qmode == "rand":
            rng = random.Random(190301)
            qslots = list(range(2, k + 2))
            rng.shuffle(qslots)
        elif qmode == "gaps":
            # Query 4 points inside every stride-10 gap across 1..5120
            qslots = [10 * j + off for j in range(1, k + 1) for off in (0, 1, 4, 7)]
        else:
            raise ValueError(qmode)

        ref_outs: Optional[List[Tuple[int, str]]] = None
        for mname, bmode, use_base, iv_on, cpol_on, tmode in mode_specs:
            if skip_nb and mname == "no_balance":
                continue
            t0 = time.perf_counter()
            bits = p61.LocalBitOps()
            rops = sob.OwnedRopeOps(balance_mode=bmode, enable_fast=False, track_weakrefs=True)
            if use_base:
                ev: Any = p61.Proto61RopeEval(bits)
            else:
                ev = SymIntProto61Eval(
                    bits,
                    enable_intervals=iv_on,
                    enable_contract_pol=cpol_on,
                    enable_coalesce=True,
                    tarjan_mode=tmode,
                )
            if shape == "sparse":
                root, extra = _build_sparse_gap_chain(rops, k, stride=10)
            else:
                root, extra = sob._build_synthetic_chain(rops, k, shape)
            init_depth = root.depth
            outs: List[Tuple[int, str]] = []
            for s in qslots:
                iv, _, _ = ev.eval_interval(root, (s, p61.BIT_EMPTY))
                outs.append((iv[0], bits.to_str(iv[1])))
            final_depth = root.depth
            wall = time.perf_counter() - t0
            if ref_outs is None:
                ref_outs = outs
            else:
                assert outs == ref_outs, f"Semantic mismatch on {cname} {mname}!"

            tot_strict = rops.ops + bits.ops + ev.ops
            wt = rops.weak_tracker
            rops.drop_ref(root)
            while extra:
                rops.drop_ref(extra.pop())
            del root, extra
            gc.collect()
            assert wt is not None and len(wt) == 0, f"GC leak on {cname} {mname}: {len(wt)}"

            rec: Dict[str, Any] = {
                "n_queries": len(qslots),
                "init_depth": init_depth,
                "final_depth": final_depth,
                "a3p_calls": ev.total_calls,
                "calls_per_q": round(ev.total_calls / len(qslots), 3),
                "mEval": ev.max_single_eval_calls,
                "strict_ram_ops": tot_strict,
                "ram_per_q": round(tot_strict / len(qslots), 3),
                "rope_ops": rops.ops,
                "avl_rotations": rops.avl_rotations,
                "wall_s": round(wall, 3),
                "gc_leaks": 0,
            }
            if not use_base:
                rec.update({
                    "tarjan_rots": ev.tarjan_rotations,
                    "tarjan_zigzigs": ev.tarjan_zigzigs,
                    "tarjan_zigzags": ev.tarjan_zigzags,
                    "tarjan_halvings": ev.tarjan_halvings,
                    "iv_hits": ev.interval_hits,
                    "iv_wide_hits": ev.interval_wide_hits,
                })
            out[cname][mname] = rec

        so = out[cname]["single_owner"]
        ts = out[cname]["tarjan_splay"]
        th = out[cname]["tarjan_halving"]
        ts_iv = out[cname]["tarjan_splay_symint"]
        nb_str = f"NB={out[cname]['no_balance']['calls_per_q']:.1f}c/q" if "no_balance" in out[cname] else "NB=skipped"
        print(
            f"  {cname:<19s} | {nb_str:<13s} | SO-AVL={so['calls_per_q']:>5.2f}c/q ({so['ram_per_q']:>6.1f}r/q) | "
            f"Halv={th['calls_per_q']:>5.2f}c/q ({th['ram_per_q']:>6.1f}r/q) | "
            f"Splay={ts['calls_per_q']:>5.2f}c/q ({ts['ram_per_q']:>6.1f}r/q, vs SO={so['strict_ram_ops']/ts['strict_ram_ops']:.2f}x) | "
            f"Splay+IV={ts_iv['calls_per_q']:>5.2f}c/q ({ts_iv['ram_per_q']:>6.1f}r/q, vs SO={so['strict_ram_ops']/ts_iv['strict_ram_ops']:.2f}x)",
            flush=True,
        )
    return out


def run_exp_3b_real_killers() -> Dict[str, Any]:
    print("\n=== EXP 3B: TARJAN PATH COMPRESSION VS SINGLE-OWNER AVL ON REAL KILLERS & SRT ===", flush=True)
    mode_specs = [
        ("no_balance",           "no_balance",   True,  False, False, "none"),
        ("single_owner",         "single_owner", True,  False, False, "none"),
        ("tarjan_halving",       "no_balance",   False, False, False, "halving"),
        ("tarjan_splay",         "no_balance",   False, False, False, "splay"),
        ("tarjan_splay_cold",    "no_balance",   False, False, False, "splay_cold"),
        ("so_symint_cpol",       "single_owner", False, True,  True,  "none"),
        ("scold_symint_cpol",    "no_balance",   False, True,  True,  "splay_cold"),
    ]
    killers: List[Tuple[str, Term, int, bool]] = [
        ("evo_1034_10k",         EVO_1034,                  10_000, True),
        ("evo_1034_25k",         EVO_1034,                  25_000, True),
        ("evo_1034_50k",         EVO_1034,                  50_000, True),
        ("unsafe_LS_btree_16",   make_unsafe_ls_btree_v1(16), 50_000, True),
        ("unsafe_LS_btree_24",   make_unsafe_ls_btree_v1(24), 50_000, True),
        ("unsafe_LS_btree_32",   make_unsafe_ls_btree_v1(32), 50_000, True),
        ("SqAltF0F1_3",          make_sq_alt_f0f1(3),       20_000, True),
        ("dist_8_FastF",         make_dist_k(8),            20_000, False),
    ]
    out: Dict[str, Any] = {}
    for kname, term, ms, fast in killers:
        out[kname] = {}
        ref_sig: Optional[Tuple[int, bool, int, int, int]] = None
        for mname, bmode, use_base, iv_on, cpol_on, tmode in mode_specs:
            t0 = time.perf_counter()
            net = make_ag98_net(
                balance_mode=bmode,
                enable_fast=fast,
                enable_intervals=iv_on,
                enable_contract_pol=cpol_on,
                tarjan_mode=tmode,
                track_weakrefs=True,
                use_baseline_eval=use_base,
            )
            net.compile_term(term, placement="allAPP", root_demand="nfrc")
            st = net.run(schedule="fifo", max_steps=ms)
            wall = time.perf_counter() - t0
            _, rc_mm = net.audit_refcounts()
            assert rc_mm == 0, f"RC mismatch on {kname} {mname}: {rc_mm}"
            sig = (st.u_commits, st.halted, st.beta_commits, st.dup_ann, st.dup_comm)
            if ref_sig is None:
                ref_sig = sig
            else:
                assert sig == ref_sig, f"Lockstep mismatch on {kname} {mname}: {sig} vs {ref_sig}"
            ev = net.evaluator
            rec: Dict[str, Any] = {
                "u": st.u_commits,
                "halted": st.halted,
                "strict_ram_ops": st.strict_ram_ops,
                "ram_per_u": round(st.strict_ram_ops / max(1, st.u_commits), 3),
                "a3p_calls": ev.total_calls,
                "mEval": ev.max_single_eval_calls,
                "max_depth": net.rope_ops.max_depth_seen,
                "avl_rots": net.rope_ops.avl_rotations,
                "wall_s": round(wall, 3),
            }
            if not use_base:
                assert isinstance(ev, SymIntProto61Eval)
                rec.update({
                    "tarjan_rots": ev.tarjan_rotations,
                    "tarjan_events": ev.tarjan_compress_events,
                    "iv_hits": ev.interval_hits,
                    "cpol_merges": ev.contract_pol_merges,
                })
            wt = net.rope_ops.weak_tracker
            net.clear_net()
            del net
            gc.collect()
            assert wt is not None and len(wt) == 0, f"GC leak on {kname} {mname}: {len(wt)}"
            out[kname][mname] = rec

        nb = out[kname]["no_balance"]
        so = out[kname]["single_owner"]
        th = out[kname]["tarjan_halving"]
        ts = out[kname]["tarjan_splay"]
        tc = out[kname]["tarjan_splay_cold"]
        so_iv = out[kname]["so_symint_cpol"]
        print(
            f"  {kname:<19s} (u={nb['u']:>5d}) | NB={nb['ram_per_u']:>6.2f} SO={so['ram_per_u']:>6.2f} "
            f"Halv={th['ram_per_u']:>6.2f} Splay={ts['ram_per_u']:>6.2f} SCold={tc['ram_per_u']:>6.2f} "
            f"SO+IV={so_iv['ram_per_u']:>6.2f} | t_rots(splay={ts['tarjan_rots']}, scold={tc['tarjan_rots']})",
            flush=True,
        )

    # SRT #874 and #987 under DemandWalk
    repo = sob.resolve_srt_repo()
    tests_dir = repo / "tests"
    for tid, max_steps, tout in [(874, 60_000, 12.0), (987, 25_000, 10.0)]:
        fp = tests_dir / f"{tid}.txt"
        if not fp.exists():
            continue
        inp_bits, exp_bits, label = load_test_file(fp)
        term = parse_blc(inp_bits)
        kname = f"SRT#{tid}"
        out[kname] = {}
        for mname, bmode, use_base, iv_on, cpol_on, tmode in mode_specs:
            t0 = time.perf_counter()
            net = make_ag98_net(
                balance_mode=bmode,
                enable_fast=True,
                enable_intervals=iv_on,
                enable_contract_pol=cpol_on,
                tarjan_mode=tmode,
                track_weakrefs=True,
                use_baseline_eval=use_base,
            )
            net.compile_term(term, placement="allLAPP", root_demand="none")
            nf, timed_out = net.run_demand_walk(max_steps=max_steps, timeout_s=tout)
            wall = time.perf_counter() - t0
            _, rc_mm = net.audit_refcounts()
            assert rc_mm == 0, f"RC mismatch on {kname} {mname}: {rc_mm}"
            if nf is not None:
                assert to_blc(nf) == exp_bits, f"NF mismatch on {kname} {mname}"
            st = net.stats
            ev = net.evaluator
            rec = {
                "u": st.u_commits,
                "halted": (nf is not None),
                "strict_ram_ops": st.strict_ram_ops,
                "ram_per_u": round(st.strict_ram_ops / max(1, st.u_commits), 3),
                "a3p_calls": ev.total_calls,
                "mEval": ev.max_single_eval_calls,
                "max_depth": net.rope_ops.max_depth_seen,
                "wall_s": round(wall, 3),
            }
            if not use_base:
                assert isinstance(ev, SymIntProto61Eval)
                rec["tarjan_rots"] = ev.tarjan_rotations
                rec["iv_hits"] = ev.interval_hits
            wt = net.rope_ops.weak_tracker
            net.clear_net()
            del net
            gc.collect()
            assert wt is not None and len(wt) == 0
            out[kname][mname] = rec
        nb = out[kname]["no_balance"]
        so = out[kname]["single_owner"]
        ts = out[kname]["tarjan_splay"]
        tc = out[kname]["tarjan_splay_cold"]
        so_iv = out[kname]["so_symint_cpol"]
        print(
            f"  {kname:<19s} (u={nb['u']:>5d}) | NB={nb['ram_per_u']:>6.2f} SO={so['ram_per_u']:>6.2f} "
            f"Splay={ts['ram_per_u']:>6.2f} SCold={tc['ram_per_u']:>6.2f} SO+IV={so_iv['ram_per_u']:>6.2f} | "
            f"t_rots(splay={ts['tarjan_rots']}, scold={tc['tarjan_rots']})",
            flush=True,
        )
    return out


def main() -> None:
    t0 = time.perf_counter()
    res = {
        "exp_3a_synthetic_chains": run_exp_3a_synthetic_chains(),
        "exp_3b_real_killers": run_exp_3b_real_killers(),
        "elapsed_s": 0.0,
    }
    res["elapsed_s"] = round(time.perf_counter() - t0, 2)
    out_path = os.path.join(THIS_DIR, "results_tarjan.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(res, f, indent=2)
    print(f"\nSaved {out_path} in {res['elapsed_s']}s!", flush=True)


if __name__ == "__main__":
    main()
