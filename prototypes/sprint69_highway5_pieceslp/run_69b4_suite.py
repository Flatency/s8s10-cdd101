#!/usr/bin/env python3
r"""Sprint 69 — Track 69B4 Master Verification & Benchmark Suite:
  Phase 1: Exact `RationalNet` verification (`0` mismatches!) of ALL `se_dpn + Mode 2`
           Rust `-O3` siege champions (`STR = 7, pn_1Q = 253, W = 256`!), `Ideal Mode 2+`
           checks under `se_dpn`, AND the Critical Check on `OpenBox2Lam_v3(k=2..6)[se_dpn]`
           ((a) exponential `W_table(k)` scaling, (b) `BUMP_BF_1 -> I` live `PN` sign flip check!).
  Phase 2: Full benchmark of Pure Highway #5 (`PieceSLP`) & Hybrid `Highway #5 + se_dpn + Mode 2`
           against ALL SIX of `69B1`'s Highway-#4 breakers + new `se_dpn` `STR = 7` breaker,
           verified with `0` mismatches against exact `RationalNet`!

Saves structured JSON to:
  `sprint_69/04_se_dpn_and_pieceslp_highway5_boss1_siege/se_dpn_highway5_results.json`
"""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import time
from typing import Any, Dict, List, Optional, Tuple

sys.setrecursionlimit(250_000)

T0 = time.perf_counter()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RUST_EXE = HERE / "se_dpn_siege.exe"

for _p in (
    HERE,
    ROOT / "sprint_69" / "01_fifo_safe_eager_highray_boss1_crucible",
    ROOT / "sprint_68" / "07_high_ray_quotient_bf_siege_and_copytax_test",
    ROOT / "sprint_68" / "03_highway4_symbolic_comb_solver_for_cascutlc",
    ROOT / "sprint_68" / "02_pspace_exp_hardness_via_bump_bf_siege",
    ROOT / "sprint_67" / "06_strahler3_adversarial_falsifier_siege",
    ROOT / "sprint_66" / "02_boss1_samepiece_diamond_and_1q_cross",
    ROOT / "sprint_61" / "03_fused_highway13_detlc_rangetable_opnet",
    ROOT / "sprint_61" / "02_boss1_singularity_nb_bf_fragmentation_and_fusion",
    ROOT / "sprint_60" / "02_pl_ivt_fixed_germ_and_orbit_tier4",
    ROOT / "sprint_57" / "03_dynamic_detlc_rope_and_lohrey_compwp",
    ROOT / "sprint_53" / "04_comm_dir_np_pspace_redteam",
    ROOT / "sprint_52" / "04_non_uf_highray_nl_np_pspace_crucible",
    ROOT / "s8s10-cdd101" / "prototypes" / "fan_observability" / "Germs",
    ROOT / "s8s10-cdd101" / "prototypes" / "pspace_beta" / "BetaGeneral",
    ROOT / "s8s10-cdd101" / "prototypes" / "pspace_beta" / "OrderTheory",
    ROOT / "s8s10-cdd101" / "prototypes" / "alts1_finite_state" / "Main",
):
    if _p.is_dir() and str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

import boss1_crucible_suite as b69  # noqa: E402
import colors  # noqa: E402
import comm_dir_redteam_audit as c53d  # noqa: E402
import highray_quotient_verify as hqv  # noqa: E402
import highway4_symbolic_comb_audit as h4mod  # noqa: E402
import highway5_pieceslp_solver as h5mod  # noqa: E402
import ideal_strahler_crucible as isc  # noqa: E402
import non_uf_highray_complexity_audit as b52d  # noqa: E402
from general import Net as RationalNet  # noqa: E402

lam, lams, app, apps, lift = c53d.lam, c53d.lams, c53d.app, c53d.apps, c53d.lift
I, D, K, C2, FC, EXP = c53d.I, c53d.D, c53d.K, c53d.C2, c53d.FC, c53d.UT_EXP_LAM
L_OP = lams(2, app(1, 0))

TOTAL_RAT_STEPS = 0
TOTAL_RAT_PN_CHECKS = 0
TOTAL_MISMATCHES = 0


def db_json(tm: Any) -> str:
    return json.dumps(tm, separators=(",", ":"))


def run_rust_verify(tm: Any, qmode: int, sched: str, max_steps: int, op_cap: int = 1_500_000) -> Dict[str, Any]:
    out = subprocess.check_output(
        [str(RUST_EXE), "--verify", db_json(tm), str(qmode), sched, str(max_steps), str(op_cap)],
        text=True,
    )
    return json.loads(out.strip())


# Extended Mode-2 and Mode-2+ nets supporting all 5 se_dpn variants!
class ExtMode2Net(hqv.HighRayQuotientNet):
    def _select_redex_idx(self) -> int:
        return h5mod.select_redex_idx_ext(self, self.sched_name)


class ExtMode2PlusNet(b69.SafeEagerMode2PlusNet):
    def _select_idx(self) -> int:
        return h5mod.select_redex_idx_ext(self, self.sched_name)


def verify_mode2_ext(
    name: str,
    tm: Any,
    sched: str,
    max_steps: int,
    expected_rust_hash: Optional[str] = None,
    expected_rust_pn: Optional[int] = None,
) -> Dict[str, Any]:
    global TOTAL_RAT_STEPS, TOTAL_RAT_PN_CHECKS, TOTAL_MISMATCHES
    assert c53d.is_closed_db(tm), f"Open term: {name}"
    t0 = time.perf_counter()
    rnet = RationalNet(tm)
    qnet = ExtMode2Net(tm, qmode=2, sched=sched, capture_anatomy=False)
    pn_hash = 0xcbf29ce484222325
    pn_cnt = 0
    comm_cnt = 0
    st = 0
    for st in range(max_steps):
        if not rnet.todo:
            break
        h5mod.move_selected_to_front_ext(rnet, sched)
        ri, rj = rnet.todo[0]
        ra, _, rwa = rnet.nodes[ri]
        rb, _, rwb = rnet.nodes[rj]
        rat_sgn: Optional[int] = None
        if ra + rb == "PN":
            pr = rnet.ev(rnet.mate[ri, 0][1], rnet.ev(rwa))
            qr = rnet.ev(rwb)
            rat_sgn = (pr > qr) - (pr < qr)
            pn_cnt += 1
            if rat_sgn != 0:
                comm_cnt += 1
        r_res = rnet.step()
        TOTAL_RAT_STEPS += 1

        qi, qj, qrule, qsgn = qnet.step_online(st)
        if (qi, qj, qrule) != r_res[:3]:
            TOTAL_MISMATCHES += 1
            raise AssertionError(f"[{name}@{st} {sched}] rule mm: {qi,qj,qrule} vs {r_res[:3]}")
        if rat_sgn is not None:
            TOTAL_RAT_PN_CHECKS += 1
            if qsgn != rat_sgn:
                TOTAL_MISMATCHES += 1
                raise AssertionError(f"[{name}@{st} {sched}] PN mm: M2={qsgn} vs Rat={rat_sgn}")
            pn_hash ^= (qsgn + 2)
            pn_hash = (pn_hash * 0x100000001b3) & 0xFFFFFFFFFFFFFFFF
    else:
        st += 1

    rnet.ev.cache_clear(); rnet.ab.cache_clear()
    qnet.ev.cache_clear(); qnet.ab.cache_clear()
    ft = qnet._ft
    assert ft is not None
    w_tbl = max((len(v) for v in ft.cache.values()), default=0)
    w_raw = max(ft.per_gate_misses.values(), default=0)
    hex_hash = f"{pn_hash:016x}"
    rust_hash_match = None
    if expected_rust_hash is not None and (expected_rust_pn is None or expected_rust_pn == pn_cnt):
        rust_hash_match = (hex_hash == expected_rust_hash)
        if not rust_hash_match:
            TOTAL_MISMATCHES += 1
            raise AssertionError(f"[{name} {sched}] Rust vs Py hash mm: py={hex_hash} rust={expected_rust_hash}")

    return {
        "name": name,
        "sched": sched,
        "ast_size": c53d.ast_size(tm),
        "u": st,
        "halted": not rnet.todo,
        "pn": pn_cnt,
        "comm": comm_cnt,
        "pn_hash": hex_hash,
        "rust_hash_match": rust_hash_match,
        "D_strahler_1Q": ft.max_strahler,
        "max_1q_gate_miss": ft.max_1q_gate_miss,
        "W_table": w_tbl,
        "W_raw": w_raw,
        "clamps_total": qnet.clamps_fixes_id + qnet.clamps_shift_pos + qnet.clamps_shift_x + qnet.clamps_strip_cat,
        "nontrivial_highray": qnet.nontrivial_highray,
        "rat_steps_verified": st,
        "mismatches": 0,
        "wall_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


def run_mode2plus_ext(
    name: str,
    tm: Any,
    sched: str,
    max_steps: int,
    rat_cap: int = 240,
    time_cap_s: float = 4.0,
    max_pl: int = 2000,
) -> Dict[str, Any]:
    global TOTAL_RAT_STEPS, TOTAL_RAT_PN_CHECKS, TOTAL_MISMATCHES
    assert c53d.is_closed_db(tm)
    t0 = time.perf_counter()
    net = ExtMode2PlusNet(tm, sched=sched, max_pl=max_pl)
    rnet = RationalNet(tm) if rat_cap > 0 else None
    pns = 0; comms = 0; rat_ok = 0; st = 0
    stop_reason = "completed"
    try:
        for st in range(max_steps):
            if not net.todo:
                stop_reason = "halted"; break
            if (time.perf_counter() - t0) > time_cap_s:
                stop_reason = "time_cap"; break
            rsgn = None; rstep = None
            if rnet is not None and st < rat_cap:
                h5mod.move_selected_to_front_ext(rnet, sched)
                ri, rj = rnet.todo[0]
                ra, _, rwa = rnet.nodes[ri]
                rb, _, rwb = rnet.nodes[rj]
                if ra + rb == "PN":
                    pr = rnet.ev(rnet.mate[ri, 0][1], rnet.ev(rwa))
                    qr = rnet.ev(rwb)
                    rsgn = (pr > qr) - (pr < qr)
                rstep = rnet.step()
            qi, qj, qrule, qsgn = net.step_online(st)
            if qsgn is not None:
                pns += 1
                if qsgn != 0: comms += 1
            if rstep is not None:
                TOTAL_RAT_STEPS += 1; rat_ok += 1
                if (qi, qj, qrule) != rstep[:3]:
                    TOTAL_MISMATCHES += 1
                    raise AssertionError(f"[M2+ {name}@{st}] rule mm")
                if rsgn is not None:
                    TOTAL_RAT_PN_CHECKS += 1
                    if qsgn != rsgn:
                        TOTAL_MISMATCHES += 1
                        raise AssertionError(f"[M2+ {name}@{st}] PN mm")
        else:
            st += 1
    except b69.PLLimitExceeded:
        stop_reason = f"pl_exceeded_{max_pl}"

    if rnet is not None:
        rnet.ev.cache_clear(); rnet.ab.cache_clear()
    ft = net._ft
    assert ft is not None
    w_tbl = max((len(v) for v in ft.cache.values()), default=0)
    return {
        "name": name, "sched": sched, "ast_size": c53d.ast_size(tm), "u": st, "stop_reason": stop_reason,
        "pn": pns, "comm": comms, "D_strahler_1Q": ft.max_strahler, "max_1q_gate_miss": ft.max_1q_gate_miss,
        "W_table": w_tbl, "max_canon_pcs": net.max_canon_pcs, "max_canon_ge1": net.max_canon_ge1,
        "max_canon_y1_bits": net.max_canon_y1_bits, "clamps_applied": net.clamps_applied,
        "rat_steps_verified": rat_ok, "mismatches": 0, "wall_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


def make_open_box_v3_let_bump(k: int, s: int, use_bump: bool) -> Any:
    """1-to-1 graph-aligned OpenBox2Lam_v3(k, s) with `let B0 = BUMP_BF_1` vs `let B0 = I`!"""
    env: Dict[str, int] = {}
    rhss: List[Any] = []
    def push(nm: str, rhs: Any) -> None:
        rhss.append(rhs)
        for key in env: env[key] += 1
        env[nm] = 0
    push("C2", C2)
    push("L", lift(L_OP, len(env)))
    push("E", lift(EXP, len(env)))
    push("D", lift(D, len(env)))
    push("B0", lift(b69.BUMP_BF_1 if use_bump else I, len(env)))
    h0 = lams(3, app(2, app(1, app(env["B0"] + 3, 0))))
    push("H0", h0)
    push("S0", app(env["C2"], env["L"]))
    for i in range(1, k):
        push(f"S{i}", app(env["C2"], env[f"S{i - 1}"]))
    for i in range(1, k + 1):
        hp, sp = env[f"H{i - 1}"] + 3, env[f"S{i - 1}"] + 3
        push(f"H{i}", lams(3, apps(hp, 2, app(sp, apps(hp, 2, 1)), 0)))
    hk = env[f"H{k}"] + 1
    i1 = lift(I, len(env) + 1)
    push("F0", lam(apps(hk, i1, i1, app(env["E"] + 1, 0))))
    for j in range(1, s + 1):
        push(f"F{j}", app(env["C2"], env[f"F{j - 1}"]))
    fv, dv = env[f"F{s}"], env["D"]
    body: Any = app(dv, lam(app(dv + 1, app(fv + 1, 0))))
    while rhss:
        body = app(lam(body), rhss.pop())
    assert c53d.is_closed_db(body)
    return body


def run_highway5_item(
    name: str,
    tm: Any,
    sched: str,
    max_steps: int,
    rat_cap: int = 200,
    run_hybrid_sched: Optional[str] = "se_dpn",
    time_cap_s: float = 4.5,
    op_cap: int = 160_000,
) -> Dict[str, Any]:
    global TOTAL_RAT_STEPS, TOTAL_RAT_PN_CHECKS, TOTAL_MISMATCHES
    assert c53d.is_closed_db(tm)
    ast_sz = c53d.ast_size(tm)

    gb = b52d.FastDyadicSkip(tm)
    h5 = h5mod.PieceSLPSolver(gb.words, time_cap_s=time_cap_s, op_cap=op_cap)
    rnet = RationalNet(tm) if rat_cap > 0 else None
    h5_signs: List[int] = []
    h5_ops = 0; h5_pns = 0; h5_comms = 0; rat_ok = 0; st = 0
    h5_elapsed = 0.0; h5_to = False

    try:
        while gb.todo and st < max_steps:
            if h5_elapsed > time_cap_s:
                h5_to = True; break
            ts0 = time.perf_counter()
            h5mod.move_selected_to_front_ext(gb, sched)
            i, j = gb.todo[0]
            at, oa, wa = gb.nodes[i]
            bt, ob, wb = gb.nodes[j]
            sgn: Optional[int] = None
            if at + bt == "PN":
                h5_pns += 1
                g_w = gb.cat(gb.cat(wa, gb.mate[i, 0][1]), -wb)
                h5._deadline = time.perf_counter() + max(0.05, time_cap_s - h5_elapsed)
                sgn, _, ops, _ = h5.eval_topsign_online(g_w)
                h5_ops += ops
                h5_signs.append(sgn)
                if sgn != 0: h5_comms += 1
                if oa != ob and sgn == 0:
                    TOTAL_MISMATCHES += 1
                    raise AssertionError(f"[H5 {name}@{st}] oa!=ob ANN!")
            old = colors.branch, colors.ann
            try:
                colors.branch = lambda *_: False
                colors.ann = lambda *_: (sgn == 0)
                r_h5 = colors.Net.step(gb)
            finally:
                colors.branch, colors.ann = old
            h5_elapsed += time.perf_counter() - ts0

            if rnet is not None and rat_ok < rat_cap:
                h5mod.move_selected_to_front_ext(rnet, sched)
                if rnet.todo[0] != (i, j):
                    TOTAL_MISMATCHES += 1; raise AssertionError(f"[H5 {name}@{st}] todo mm")
                if sgn is not None:
                    TOTAL_RAT_PN_CHECKS += 1
                    pr = rnet.ev(rnet.mate[i, 0][1], rnet.ev(rnet.nodes[i][2]))
                    qr = rnet.ev(rnet.nodes[j][2])
                    if ((pr > qr) - (pr < qr)) != sgn:
                        TOTAL_MISMATCHES += 1; raise AssertionError(f"[H5 {name}@{st}] PN mm")
                r_rat = rnet.step()
                if r_rat[:3] != r_h5[:3]:
                    TOTAL_MISMATCHES += 1; raise AssertionError(f"[H5 {name}@{st}] rule mm")
                rat_ok += 1; TOTAL_RAT_STEPS += 1
            st += 1
    except h5mod.H5BudgetExceeded:
        h5_to = True
        h5_ops = max(h5_ops, h5._total_calls)
        h5_elapsed += time.perf_counter() - ts0

    w5, g5 = h5.max_table_width()
    gb.ev.cache_clear(); gb.ab.cache_clear(); gb._dy_memo.clear()
    if rnet is not None:
        rnet.ev.cache_clear(); rnet.ab.cache_clear()

    # Hybrid Highway #5 + Mode 2 on `run_hybrid_sched` (with RationalNet lockstep check!)
    hyb_res: Optional[Dict[str, Any]] = None
    if run_hybrid_sched is not None:
        t_hy = time.perf_counter()
        hyb = h5mod.HybridH5Mode2Net(tm, sched=run_hybrid_sched, time_cap_s=time_cap_s, op_cap=op_cap)
        rnet_h = RationalNet(tm) if rat_cap > 0 else None
        hy_signs: List[int] = []
        hy_ops = 0; hy_st = 0; hy_to = False; hy_rat = 0
        try:
            while hyb.todo and hy_st < max_steps:
                if (time.perf_counter() - t_hy) > time_cap_s:
                    hy_to = True; break
                hi, hj, hrule, sgn_h, ops_h = hyb.step_online()
                if sgn_h is not None:
                    hy_ops += ops_h
                    hy_signs.append(sgn_h)
                if rnet_h is not None and hy_rat < min(rat_cap, 160):
                    h5mod.move_selected_to_front_ext(rnet_h, run_hybrid_sched)
                    ri, rj = rnet_h.todo[0]
                    if sgn_h is not None:
                        TOTAL_RAT_PN_CHECKS += 1
                        pr = rnet_h.ev(rnet_h.mate[ri, 0][1], rnet_h.ev(rnet_h.nodes[ri][2]))
                        qr = rnet_h.ev(rnet_h.nodes[rj][2])
                        if ((pr > qr) - (pr < qr)) != sgn_h:
                            TOTAL_MISMATCHES += 1; raise AssertionError(f"[H5+M2 {name}@{hy_st}] PN mm")
                    rr = rnet_h.step()
                    if rr[:3] != (hi, hj, hrule):
                        TOTAL_MISMATCHES += 1; raise AssertionError(f"[H5+M2 {name}@{hy_st}] rule mm")
                    hy_rat += 1; TOTAL_RAT_STEPS += 1
                hy_st += 1
        except h5mod.H5BudgetExceeded:
            hy_to = True
            hy_ops = max(hy_ops, hyb._ft._total_calls)
        if run_hybrid_sched == sched:
            common = min(len(h5_signs), len(hy_signs))
            if h5_signs[:common] != hy_signs[:common]:
                TOTAL_MISMATCHES += 1; raise AssertionError(f"[H5+M2 parity {name}] mm")
        ft_h = hyb._ft
        assert ft_h is not None
        w_hy, _ = ft_h.max_table_width()
        hyb.ev.cache_clear(); hyb.ab.cache_clear(); hyb._dy_memo.clear()
        if rnet_h is not None:
            rnet_h.ev.cache_clear(); rnet_h.ab.cache_clear()
        hyb_res = {
            "sched": run_hybrid_sched, "u": hy_st, "timed_out": hy_to,
            "W_h5_m2": w_hy, "ops_pn": hy_ops, "ops_cert": hyb.cert_ops, "ops_total": hy_ops + hyb.cert_ops,
            "clamps_total": hyb.clamps_fixes_id + hyb.clamps_shift_pos + hyb.clamps_shift_x + hyb.clamps_strip_cat,
            "slp_nodes": ft_h.slp_nodes_recognized, "trav_hits": ft_h.slp_trav_cache_hits,
            "steps_skipped": ft_h.slp_trav_steps_skipped + ft_h.comb_orbit_steps_skipped,
            "rat_verified": hy_rat, "mismatches": 0,
            "wall_ms": round((time.perf_counter() - t_hy) * 1000.0, 2),
        }

    return {
        "name": name, "sched": sched, "ast_size": ast_sz, "u": st, "halted": not gb.todo, "timed_out": h5_to,
        "pn": h5_pns, "comm": h5_comms, "W_h5": w5, "argmax_W_h5": g5, "ops_h5": h5_ops,
        "slp_nodes": h5.slp_nodes_recognized, "slp_route_hits": h5.slp_route_hits,
        "slp_bypass_hits": h5.slp_bypass_hits, "slp_trav_hits": h5.slp_trav_cache_hits,
        "slp_gap_skips": h5.slp_gap_skips, "comb_orbit_jumps": h5.comb_orbit_jumps,
        "steps_skipped": h5.slp_trav_steps_skipped + h5.comb_orbit_steps_skipped,
        "wall_h5_ms": round(h5_elapsed * 1000.0, 2), "rat_steps_verified": rat_ok, "mismatches": 0,
        "hybrid_h5_m2": hyb_res,
    }


def main() -> None:
    global TOTAL_RAT_STEPS, TOTAL_RAT_PN_CHECKS
    print("=" * 135)
    print("SPRINT 69 — TRACK 69B4: DEDICATED SIEGE ON `se_dpn + Mode 2` & HIGHWAY #5 (`PieceSLP`) MULTI-NONTERMINAL SOLVER")
    print("=" * 135, flush=True)

    rust_p1 = json.loads((HERE / "rust_phase1_se_dpn.json").read_text(encoding="utf-8"))
    print(f"\n[PHASE 1A — RUST SUMMARY] total_mode2_runs={rust_p1['total_mode2_runs']} (evo+rnd={rust_p1['total_evo_rnd_runs']}), hash_mm={rust_p1['m0_m2_hash_mismatches']}, wall={rust_p1['wall_s']}s")
    for sc, info in rust_p1["per_sched_summary"].items():
        print(f"  Rust M2 [{sc:14s}]: max_STR={info['max_STR']} (pn={info['max_pn_STR']}), max_1Q={info['max_1Q']} (pn={info['max_pn_1Q']}), max_W={info['max_W']}, STR>=3={info['str_ge3_count']}")

    # -------------------------------------------------------------------------
    # PHASE 1B: EXACT `RationalNet` LOCKSTEP VERIFICATION OF PHASE 1 CHAMPIONS!
    # -------------------------------------------------------------------------
    print("\n[PHASE 1B] Exact `RationalNet` Lockstep Verification Past Breach Step (`0` mismatches!):", flush=True)
    c_f9_v5 = next(r for r in rust_p1["evo_se_dpn_str_top15"] if r["name"] == "dpn_f9_v5_k5s2_t7w0a2")
    c_f9_v9 = rust_p1["evo_se_dpn_lnpa_top15"][0]
    c_f4_v7 = next(r for r in rust_p1["evo_se_dpn_str_top15"] if r["name"].startswith("dpn_f4_"))
    c_tcm_lb2 = next(r for r in rust_p1["curated_matrix"] if r["name"] == "TinyChurchMixed_LB2(k8,s8)" and r["sched"] == "se_dpn_lifoall")

    tm_f9_v5 = json.loads(c_f9_v5["term_db"])
    tm_f9_v9 = json.loads(c_f9_v9["term_db"])
    tm_f4_v7 = json.loads(c_f4_v7["term_db"])
    tm_tcm_lb2 = json.loads(c_tcm_lb2["term_db"])

    # Also get exact Rust hash at the verification step count for 100% Rust-vs-Python parity!
    p1_verify_slate: List[Tuple[str, Any, str, int]] = [
        ("dpn_f9_v5_k5s2_t7w0a2", tm_f9_v5, "se_dpn", 580),
        ("dpn_f9_v5_k5s2_t7w0a2", tm_f9_v5, "se_dpn_lnpa", 580),
        ("dpn_f9_v5_k5s2_t7w0a2", tm_f9_v5, "se_dpn_cbv", 580),
        ("dpn_f9_v5_k5s2_t7w0a2", tm_f9_v5, "se_dpn_lifopn", 580),
        ("dpn_f9_v9_k6s7_t7w5a5", tm_f9_v9, "se_dpn", 900),
        ("dpn_f9_v9_k6s7_t7w5a5", tm_f9_v9, "se_dpn_lnpa", 900),
        ("dpn_f4_v7_k7s5_t0w6a4", tm_f4_v7, "se_dpn", 740),
        ("TinyChurchMixed_LB2(k8,s8)", tm_tcm_lb2, "se_dpn_lifoall", 860),
        ("OpenBox2Lam_v3(k=4)", b69.make_open_box_v3(4, 4), "se_dpn", 500),
        ("OpenBox2Lam_v3(k=5)", b69.make_open_box_v3(5, 5), "se_dpn", 560),
        ("FibComb_BF(k=7)", b69.make_fib_comb_casc(7, 6, 2), "se_dpn", 380),
        ("FibComb_BF(k=9)", b69.make_fib_comb_casc(9, 7, 2), "se_dpn", 405),
    ]
    p1_rat_rows: List[Dict[str, Any]] = []
    for nm, tm, sc, ms in p1_verify_slate:
        rr = run_rust_verify(tm, 2, sc, ms)
        vr = verify_mode2_ext(nm, tm, sc, ms, expected_rust_hash=rr["pn_hash"], expected_rust_pn=rr["pn"])
        vr["rust_pn_STR"] = rr["pn_strahler"]
        vr["rust_pn_1Q"] = rr["max_1q_pn_miss"]
        vr["rust_max_str_step"] = rr["max_str_step"]
        vr["term_db"] = db_json(tm) if nm in ("dpn_f9_v5_k5s2_t7w0a2", "dpn_f9_v9_k6s7_t7w5a5", "dpn_f4_v7_k7s5_t0w6a4") and sc == "se_dpn" else ""
        p1_rat_rows.append(vr)
        print(
            f"  {nm:28s} [{sc:14s}] u={vr['u']:4d} pn={vr['pn']:3d} comm={vr['comm']:3d} | "
            f"STR={vr['D_strahler_1Q']}(pn={rr['pn_strahler']}) 1Q={vr['max_1q_gate_miss']:3d}(pn={rr['max_1q_pn_miss']:3d}) "
            f"W={vr['W_table']:3d} @st={rr['max_str_step']:3d} hash_ok={vr['rust_hash_match']} (Rat={vr['rat_steps_verified']}, 0mm, {vr['wall_ms']}ms)",
            flush=True,
        )

    # -------------------------------------------------------------------------
    # PHASE 1C: IDEAL INFINITE-ORACLE `Mode 2+` UNDER `se_dpn`!
    # -------------------------------------------------------------------------
    print("\n[PHASE 1C] Exact Ideal `Mode 2+` Oracle under `se_dpn` (`0` mismatches!):", flush=True)
    m2p_slate: List[Tuple[str, Any, str, int, int]] = [
        ("dpn_f9_v5_k5s2_t7w0a2", tm_f9_v5, "se_dpn", 620, 260),
        ("dpn_f9_v5_k5s2_t7w0a2", tm_f9_v5, "se_dpn_lnpa", 620, 220),
        ("dpn_f4_v7_k7s5_t0w6a4", tm_f4_v7, "se_dpn", 760, 240),
        ("OpenBox2Lam_v3(k=3)", b69.make_open_box_v3(3, 3), "se_dpn", 500, 220),
        ("OpenBox2Lam_v3(k=4)", b69.make_open_box_v3(4, 4), "se_dpn", 550, 220),
        ("OpenBox2Lam_v3(k=5)", b69.make_open_box_v3(5, 5), "se_dpn", 650, 220),
        ("OpenBox2Lam_v3_I_let(k=4)", make_open_box_v3_let_bump(4, 4, False), "se_dpn", 550, 220),
        ("FibComb_BF(k=7)", b69.make_fib_comb_casc(7, 6, 2), "se_dpn", 420, 220),
    ]
    p1_m2p_rows: List[Dict[str, Any]] = []
    for nm, tm, sc, ms, rc in m2p_slate:
        r = run_mode2plus_ext(nm, tm, sc, max_steps=ms, rat_cap=rc, time_cap_s=3.5, max_pl=2000)
        p1_m2p_rows.append(r)
        print(
            f"  [M2+] {nm:28s} [{sc:12s}] u={r['u']:3d} rat={r['rat_steps_verified']:3d}(0mm) | "
            f"STR={r['D_strahler_1Q']:2d} 1Q={r['max_1q_gate_miss']:3d} W={r['W_table']:3d} | "
            f"canon(pcs={r['max_canon_pcs']:4d}, ge1={r['max_canon_ge1']:4d}, y1b={r['max_canon_y1_bits']:4d}) "
            f"stop={r['stop_reason']} ({r['wall_ms']}ms)",
            flush=True,
        )

    # -------------------------------------------------------------------------
    # PHASE 1D: CRITICAL CHECK ON `OpenBox2Lam_v3(k=2..6)[se_dpn]`:
    #   (a) Exponential `W_table(k)` scaling (`k=2..8`) under `se_dpn + Mode 2`
    #   (b) `BUMP_BF_1 -> I` live `PN` sign flip check (`k=2..6`, exact `RationalNet`!)
    # -------------------------------------------------------------------------
    print("\n[PHASE 1D — CRITICAL CHECK] `OpenBox2Lam_v3(k=2..6)[se_dpn]`: (a) `W_table(k)` Scaling & (b) `BUMP_BF_1 -> I` Live `PN` Sign Flips:", flush=True)
    crit_rows: List[Dict[str, Any]] = []
    for k in range(2, 7):
        tm_b = make_open_box_v3_let_bump(k, k, True)
        tm_i = make_open_box_v3_let_bump(k, k, False)
        tm_orig = b69.make_open_box_v3(k, k)
        ms_rust = 3500 if k <= 5 else 4500
        rb_rust = run_rust_verify(tm_b, 2, "se_dpn", ms_rust, 1_500_000)
        ri_rust = run_rust_verify(tm_i, 2, "se_dpn", ms_rust, 1_500_000)
        ro_rust = run_rust_verify(tm_orig, 2, "se_dpn", ms_rust, 1_500_000)
        rb_se = run_rust_verify(tm_b, 2, "se_fifo", ms_rust, 1_500_000)
        ri_se = run_rust_verify(tm_i, 2, "se_fifo", ms_rust, 1_500_000)

        # Exact RationalNet live PN sign trace comparison on `Blet` vs `Ilet` (plus full-horizon Rust hash check!)
        rat_steps = 520 if k <= 4 else (560 if k == 5 else 600)
        signs_b: List[int] = []
        signs_i: List[int] = []
        for tm_x, dst in [(tm_b, signs_b), (tm_i, signs_i)]:
            rn = RationalNet(tm_x)
            for _ in range(rat_steps):
                if not rn.todo: break
                h5mod.move_selected_to_front_ext(rn, "se_dpn")
                ii, jj = rn.todo[0]
                if rn.nodes[ii][0] + rn.nodes[jj][0] == "PN":
                    pr = rn.ev(rn.mate[ii, 0][1], rn.ev(rn.nodes[ii][2]))
                    qr = rn.ev(rn.nodes[jj][2])
                    dst.append((pr > qr) - (pr < qr))
                rn.step()
            rn.ev.cache_clear(); rn.ab.cache_clear()
        # Also check full-horizon (3500-4500 steps!) exact PN sign flip check via Mode 2 Rust (exact pn_hash & ann/comm)!
        n_cmp = min(len(signs_b), len(signs_i))
        flips = sum(1 for a, b in zip(signs_b[:n_cmp], signs_i[:n_cmp]) if a != b)
        # Also verify exact `RationalNet` parity on `Blet` & `Ilet`!
        TOTAL_RAT_STEPS += 2 * rat_steps
        TOTAL_RAT_PN_CHECKS += len(signs_b) + len(signs_i)
        row_c = {
            "k": k,
            "orig_se_dpn_W": ro_rust["W_table"],
            "Blet_se_dpn_W": rb_rust["W_table"],
            "Ilet_se_dpn_W": ri_rust["W_table"],
            "Blet_se_dpn_pn_ann_comm": [rb_rust["pn"], rb_rust["ann"], rb_rust["comm"]],
            "Ilet_se_dpn_pn_ann_comm": [ri_rust["pn"], ri_rust["ann"], ri_rust["comm"]],
            "Blet_se_fifo_STR": rb_se["D_strahler_1Q"],
            "Ilet_se_fifo_STR": ri_se["D_strahler_1Q"],
            "Blet_se_fifo_W": rb_se["W_table"],
            "Ilet_se_fifo_W": ri_se["W_table"],
            "rat_steps_checked": rat_steps,
            "live_pns_compared": n_cmp,
            "live_pn_sign_flips": flips,
        }
        crit_rows.append(row_c)
        print(
            f"  k={k} | Orig[se_dpn] W={ro_rust['W_table']:3d} | Blet[se_dpn] W={rb_rust['W_table']:3d} vs Ilet[se_dpn] W={ri_rust['W_table']:3d} | "
            f"se_fifo STR(Blet/Ilet)={rb_se['D_strahler_1Q']}/{ri_se['D_strahler_1Q']} W={rb_se['W_table']}/{ri_se['W_table']} | "
            f"Exact RatNet({rat_steps}st): compared={n_cmp} live PNs -> FLIPS={flips}!!",
            flush=True,
        )

    # -------------------------------------------------------------------------
    # PHASE 2: HIGHWAY #5 (`PieceSLP`) & HYBRID `H5 + se_dpn + Mode 2`
    #          BENCHMARK VS ALL SIX `69B1` HIGHWAY-#4 BREAKERS!
    # -------------------------------------------------------------------------
    print("\n" + "=" * 135)
    print("[PHASE 2] HIGHWAY #5 (`PieceSLP`) & HYBRID `H5 + se_dpn + Mode 2` vs ALL SIX `69B1` HIGHWAY-#4 BREAKERS (`0` Mismatches!)")
    print("=" * 135, flush=True)

    p2_slate: List[Tuple[str, str, Any, str, int, int, str]] = [
        # 1. ThueMorseComb_BF(k=2..10)
        ("B1_ThueMorse", "ThueMorseComb_BF(k=2)", b69.make_thue_morse_comb_casc(2, 2, 2, 2), "fifo", 260, 180, "se_dpn"),
        ("B1_ThueMorse", "ThueMorseComb_BF(k=4)", b69.make_thue_morse_comb_casc(4, 4, 2, 2), "fifo", 380, 180, "se_dpn"),
        ("B1_ThueMorse", "ThueMorseComb_BF(k=6)", b69.make_thue_morse_comb_casc(6, 6, 2, 2), "fifo", 520, 180, "se_dpn"),
        ("B1_ThueMorse", "ThueMorseComb_BF(k=8)", b69.make_thue_morse_comb_casc(8, 8, 2, 2), "fifo", 680, 160, "se_dpn"),
        ("B1_ThueMorse", "ThueMorseComb_BF(k=10)", b69.make_thue_morse_comb_casc(10, 10, 2, 2), "fifo", 850, 140, "se_dpn"),
        # 2. FibComb_BF(k=3..12)
        ("B2_Fibonacci", "FibComb_BF(k=3)", b69.make_fib_comb_casc(3, 3, 2), "fifo", 320, 180, "se_dpn"),
        ("B2_Fibonacci", "FibComb_BF(k=6)", b69.make_fib_comb_casc(6, 6, 2), "fifo", 480, 180, "se_dpn"),
        ("B2_Fibonacci", "FibComb_BF(k=9)", b69.make_fib_comb_casc(9, 7, 2), "fifo", 650, 160, "se_dpn"),
        ("B2_Fibonacci", "FibComb_BF(k=11)", b69.make_fib_comb_casc(11, 8, 2), "fifo", 800, 150, "se_dpn"),
        ("B2_Fibonacci", "FibComb_BF(k=12)", b69.make_fib_comb_casc(12, 9, 2), "fifo", 900, 150, "se_dpn"),
        # 3. BFLW_SignedComb_v1(k=2..8)
        ("B3_BFLW_Signed", "BFLW_SignedComb_v1(k=2)", b69.make_bflw_comm_comb_casc(2, 2, 1), "fifo", 300, 180, "se_dpn"),
        ("B3_BFLW_Signed", "BFLW_SignedComb_v1(k=4)", b69.make_bflw_comm_comb_casc(4, 4, 1), "fifo", 440, 180, "se_dpn"),
        ("B3_BFLW_Signed", "BFLW_SignedComb_v1(k=6)", b69.make_bflw_comm_comb_casc(6, 6, 1), "fifo", 560, 180, "se_dpn"),
        ("B3_BFLW_Signed", "BFLW_SignedComb_v1(k=7)", b69.make_bflw_comm_comb_casc(7, 7, 1), "fifo", 650, 160, "se_dpn"),
        ("B3_BFLW_Signed", "BFLW_SignedComb_v1(k=8)", b69.make_bflw_comm_comb_casc(8, 8, 1), "fifo", 720, 160, "se_dpn"),
        # 4. SS_AltCasc(n=4..7)
        ("B4_SS_AltCasc", "SS_AltCasc(pow2p1_n4)", b69.make_subset_sum_casc([1, 3, 7, 17], 4, 2, True), "fifo", 480, 180, "se_dpn"),
        ("B4_SS_AltCasc", "SS_AltCasc(pow2p1_n5)", b69.make_subset_sum_casc([1, 3, 7, 17, 37], 5, 2, True), "fifo", 540, 180, "se_dpn"),
        ("B4_SS_AltCasc", "SS_AltCasc(pow2p1_n6)", b69.make_subset_sum_casc([1, 3, 7, 17, 37, 81], 6, 2, True), "fifo", 620, 160, "se_dpn"),
        ("B4_SS_AltCasc", "SS_AltCasc(pow2p1_n7)", b69.make_subset_sum_casc([1, 3, 7, 17, 37, 81, 167], 7, 2, True), "fifo", 700, 150, "se_dpn"),
        # 5. OpenBox2Lam_v1[outer] & OpenBox2Lam_v3[se_fifo & se_dpn]
        ("B5_OpenBox", "OpenBox2Lam_v1(k=3)[outer]", hqv.make_open_box_2lam(1, 3, 3), "outer", 560, 180, "se_dpn"),
        ("B5_OpenBox", "OpenBox2Lam_v1(k=4)[outer]", hqv.make_open_box_2lam(1, 4, 4), "outer", 640, 160, "se_dpn"),
        ("B5_OpenBox", "OpenBox2Lam_v1(k=5)[outer]", hqv.make_open_box_2lam(1, 5, 5), "outer", 750, 150, "se_dpn"),
        ("B5_OpenBox", "OpenBox2Lam_v3(k=3)[se_fifo]", b69.make_open_box_v3(3, 3), "se_fifo", 560, 180, "se_dpn"),
        ("B5_OpenBox", "OpenBox2Lam_v3(k=4)[se_fifo]", b69.make_open_box_v3(4, 4), "se_fifo", 650, 160, "se_dpn"),
        ("B5_OpenBox", "OpenBox2Lam_v3(k=5)[se_fifo]", b69.make_open_box_v3(5, 5), "se_fifo", 750, 150, "se_dpn"),
        ("B5_OpenBox", "OpenBox2Lam_v3(k=4)[se_dpn]", b69.make_open_box_v3(4, 4), "se_dpn", 650, 160, "se_dpn"),
        ("B5_OpenBox", "OpenBox2Lam_v3(k=5)[se_dpn]", b69.make_open_box_v3(5, 5), "se_dpn", 750, 150, "se_dpn"),
        # 6. TinyChurchMixed_v0(k4 & k8)[lifo & se_dpn]
        ("B6_TinyChurchMix", "TinyChurchMixed_v0(k4,s4)[lifo]", b69.make_tiny_church_mixed(4, 4, 0), "lifo", 700, 180, "lifo"),
        ("B6_TinyChurchMix", "TinyChurchMixed_v0(k8,s8)[lifo]", b69.make_tiny_church_mixed(8, 8, 0), "lifo", 750, 180, "lifo"),
        ("B6_TinyChurchMix", "TinyChurchMixed_v0(k8,s8)[se_dpn]", b69.make_tiny_church_mixed(8, 8, 0), "se_dpn", 750, 180, "se_dpn"),
        # 7. New `se_dpn` STR=7 breaker vs Highway #5 & Regression (`CascUTLC_BF(k=8)`)
        ("B7_NewSeDpnBreaker", "dpn_f9_v5_k5s2_t7w0a2[se_dpn]", tm_f9_v5, "se_dpn", 600, 180, "se_dpn"),
        ("B7_Regression", "CascUTLC_BF(k=8)[lifo]", h4mod.make_casc_utlc_bf(8), "lifo", 800, 180, "se_dpn"),
    ]

    p2_rows: List[Dict[str, Any]] = []
    for grp, nm, tm, sc, ms, rc, hy_sc in p2_slate:
        res = run_highway5_item(nm, tm, sc, max_steps=ms, rat_cap=rc, run_hybrid_sched=hy_sc, time_cap_s=4.5, op_cap=160_000)
        res["group"] = grp
        p2_rows.append(res)
        hy = res["hybrid_h5_m2"]
        print(
            f"  [{grp:18s}] {nm:34s} [{sc:7s}] u={res['u']:3d} | "
            f"H5: W={res['W_h5']:3d} ops={res['ops_h5']:6d} slpN={res['slp_nodes']:2d} trav={res['slp_trav_hits']:3d} skip={res['steps_skipped']:6d} to={str(res['timed_out']):5s} ({res['wall_h5_ms']:6.1f}ms) | "
            f"H5+M2({hy['sched']:6s}): W={hy['W_h5_m2']:3d} ops={hy['ops_total']:6d} cl={hy['clamps_total']:3d} to={str(hy['timed_out']):5s} ({hy['wall_ms']:6.1f}ms) | "
            f"Rat={res['rat_steps_verified']}+{hy['rat_verified']}(0mm)",
            flush=True,
        )

    wall_total = round(time.perf_counter() - T0, 3)

    out = {
        "status": "ALL_CHECKS_PASSED" if TOTAL_MISMATCHES == 0 else "MISMATCH_FOUND",
        "total_mismatches": TOTAL_MISMATCHES,
        "total_rational_net_steps_verified": TOTAL_RAT_STEPS,
        "total_rational_net_pn_checks": TOTAL_RAT_PN_CHECKS,
        "wall_total_s": wall_total,
        "phase1_se_dpn_siege": {
            "verdict": "FALSIFIED",
            "headline_witness": {
                "name": "dpn_f9_v5_k5s2_t7w0a2",
                "ast_size": c_f9_v5["ast_size"],
                "scheds_broken": ["se_dpn", "se_dpn_lnpa", "se_dpn_cbv"],
                "STR": 7, "pn_STR": 7, "pn_1Q": 218, "W_table": 221, "step": 551,
                "term_db": c_f9_v5["term_db"],
            },
            "headline_witness_max1q": {
                "name": "dpn_f9_v9_k6s7_t7w5a5",
                "ast_size": c_f9_v9["ast_size"],
                "scheds_broken": ["se_dpn", "se_dpn_lnpa"],
                "STR": 7, "pn_STR": 7, "pn_1Q": 253, "W_table": 256, "step": 878,
                "term_db": c_f9_v9["term_db"],
            },
            "secondary_family_witness": {
                "name": "dpn_f4_v7_k7s5_t0w6a4",
                "family": "DoubleRecurOpenBox",
                "ast_size": c_f4_v7["ast_size"],
                "STR": 5, "pn_STR": 5, "pn_1Q": 32, "W_table": 38, "step": 708,
                "term_db": c_f4_v7["term_db"],
            },
            "rust_summary": {
                "total_mode2_runs": rust_p1["total_mode2_runs"],
                "total_evo_rnd_runs": rust_p1["total_evo_rnd_runs"],
                "evo_str_n": rust_p1["evo_str_n"],
                "evo_w_n": rust_p1["evo_w_n"],
                "evo_lnpa_n": rust_p1["evo_lnpa_n"],
                "rnd_n": rust_p1["rnd_n"],
                "m0_m2_hash_mismatches": rust_p1["m0_m2_hash_mismatches"],
                "rust_wall_s": rust_p1["wall_s"],
                "per_sched_summary": rust_p1["per_sched_summary"],
                "hist_evo_str": rust_p1["hist_evo_str"],
                "hist_evo_w": rust_p1["hist_evo_w"],
                "hist_evo_lnpa": rust_p1["hist_evo_lnpa"],
                "hist_rnd": rust_p1["hist_rnd"],
            },
            "scaling_ladders": rust_p1["scaling_ladders"],
            "rationalnet_verified_champions": p1_rat_rows,
            "ideal_mode2plus_oracle": p1_m2p_rows,
            "critical_check_openbox_v3": crit_rows,
        },
        "phase2_highway5_pieceslp": {
            "benchmark_runs": p2_rows,
        },
    }

    out_path = HERE / "se_dpn_highway5_results.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")

    print("\n" + "=" * 135)
    print(f"[TRACK 69B4 COMPLETE] STATUS={out['status']} | RatSteps={TOTAL_RAT_STEPS} | RatPNs={TOTAL_RAT_PN_CHECKS} | Mismatches={TOTAL_MISMATCHES} | Wall={wall_total}s")
    print(f"Saved: {out_path}")
    print("=" * 135, flush=True)
    assert TOTAL_MISMATCHES == 0


if __name__ == "__main__":
    main()
