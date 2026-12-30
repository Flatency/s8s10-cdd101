#!/usr/bin/env python3
"""Verify top Rust H7 siege champions against Python HybridH7Net + exact RationalNet (0 mismatches)
and test exact FNV-1a PN-trace hash parity + cross-schedule collapse (fifo/se_dpn vs lifo/outer)!"""
from __future__ import annotations
import json, sys, time
from pathlib import Path

sys.setrecursionlimit(250_000)
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import test_phase1_h7 as t1
import hybrid_h7_solver as h7mod
import highway5_pieceslp_solver as h5mod
from general import Net as RationalNet

def fnv1a_step(h: int, qi: int, qj: int, qsgn: int) -> int:
    # Matches Rust: h ^= ((i as u64)<<32) ^ ((j as u64)<<8) ^ ((sgn+2) as u64); h *= 0x100000001b3
    v = ((qi & 0xFFFFFFFF) << 32) ^ ((qj & 0xFFFFFFFF) << 8) ^ ((qsgn + 2) & 0xFF)
    h = ((h ^ v) * 0x100000001b3) & 0xFFFFFFFFFFFFFFFF
    return h

def verify_champion(label: str, tm, sched: str, max_steps: int, rust_hash: str | None = None, rat_cap: int = 160, use_strip_cat: bool = False):
    t0 = time.perf_counter()
    net = h7mod.HybridH7Net(tm, sched=sched, time_cap_s=3.5, op_cap=250_000, qmode=2, use_strip_cat=use_strip_cat)
    rnet = RationalNet(tm) if rat_cap > 0 else None
    ops_tot = 0; max_1q = 0; pns = 0; rat_ok = 0; st = 0; to = False
    ph = 0xcbf29ce484222325
    try:
        while net.todo and st < max_steps:
            if (time.perf_counter() - t0) > 3.5:
                to = True; break
            net._ft._deadline = time.perf_counter() + max(0.05, 3.5 - (time.perf_counter() - t0))
            if rnet is not None and rat_ok < rat_cap:
                h5mod.move_selected_to_front_ext(rnet, sched)
                ri, rj = rnet.todo[0]
                ra, _, rwa = rnet.nodes[ri]; rb, _, rwb = rnet.nodes[rj]
                rsgn = None
                if ra + rb == "PN":
                    pr = rnet.ev(rnet.mate[ri, 0][1], rnet.ev(rwa))
                    qr = rnet.ev(rwb)
                    rsgn = (pr > qr) - (pr < qr)
                rres = rnet.step()
            else:
                rres = None; rsgn = None

            qi, qj, qrule, qsgn, qops = net.step_online()
            if qsgn is not None:
                pns += 1; ops_tot += qops
                if qops > max_1q: max_1q = qops
                ph = fnv1a_step(ph, qi, qj, qsgn)
            if rres is not None:
                if (qi, qj, qrule) != rres[:3] or qsgn != rsgn:
                    raise AssertionError(f"MISMATCH {label}[{sched}@{st}]: got={(qi,qj,qrule,qsgn)} rat={(rres[:3],rsgn)}")
                rat_ok += 1
            st += 1
    except h5mod.H5BudgetExceeded:
        to = True
    ms = round((time.perf_counter() - t0) * 1000.0, 1)
    wh7, wt, wfg, wbe = net._ft.max_h7_width()
    hhex = f"{ph:016x}"
    hmatch = (hhex == rust_hash) if rust_hash else None
    print(f"  {label:30s} [{sched:6s}] strip={int(use_strip_cat)}: u={st:3d} pn={pns:3d} W7={wh7:3d}(t={wt:3d},fg={wfg:2d},be={wbe:2d}) ops={ops_tot+net.cert_ops:6d} q1={max_1q:5d} cnj={net._ft.h7_conj_nodes:2d} mp={net._ft.h7_mpow_jumps:2d} cg={net._ft.h7_cell_germ_jumps:2d} mm={net._ft.h7_band_memo_hits:3d} to={str(to):5s} {ms:6.1f}ms rat={rat_ok:3d} hash_ok={hmatch}")
    net.ev.cache_clear(); net.ab.cache_clear(); net._dy_memo.clear()
    if rnet is not None: rnet.ev.cache_clear(); rnet.ab.cache_clear()
    return dict(u=st, pn=pns, W7=wh7, Wt=wt, Wfg=wfg, Wbe=wbe, ops=ops_tot+net.cert_ops, q1=max_1q, to=to, ms=ms, rat=rat_ok, hhex=hhex, hmatch=hmatch)

def main():
    d = json.loads((HERE / "rust_h7_evo_siege.json").read_text(encoding="utf-8"))
    champs = [
        ("topW_fifo", d["per_sched_top_W"]["fifo"]),
        ("topW_se_dpn", d["per_sched_top_W"]["se_dpn"]),
        ("topW_lifo", d["per_sched_top_W"]["lifo"]),
        ("topW_outer", d["per_sched_top_W"]["outer"]),
        ("top1q_fifo", d["per_sched_top_1q"]["fifo"]),
        ("top1q_se_dpn", d["per_sched_top_1q"]["se_dpn"]),
        ("top1q_outer", d["per_sched_top_1q"]["outer"]),
        ("topOpsU_lifo", d["top15_by_ops_per_u"][0]),
    ]
    print("=== 1. Rust vs Python HybridH7Net Exact Parity + RationalNet (0 mismatches) ===")
    for tag, r in champs:
        tm = json.loads(r["term_db"])
        print(f"[Rust] {tag:14s} {r['name']:26s} [{r['sched']:6s}] u={r['u']} W7={r['W_h7']}(t={r['W_table']},fg={r['W_fg']},be={r['W_be']}) q1={r['max_1q_ops']} fgl={r['max_canon_fgl']} hash={r['pn_hash']}")
        verify_champion(f"{tag}:{r['name']}", tm, r["sched"], r["u"], r["pn_hash"], rat_cap=160, use_strip_cat=False)

    print("\n=== 2. Cross-Schedule Test on LIFO & Outer Champions (do fifo/se_dpn crush them?!) ===")
    for tag in ("topW_lifo", "topW_outer", "top1q_outer"):
        r = dict(champs)[tag]
        tm = json.loads(r["term_db"])
        for sc in ("fifo", "se_dpn", "lifo", "outer"):
            verify_champion(f"XSched {tag}", tm, sc, 800, None, rat_cap=120, use_strip_cat=False)

if __name__ == "__main__":
    main()
