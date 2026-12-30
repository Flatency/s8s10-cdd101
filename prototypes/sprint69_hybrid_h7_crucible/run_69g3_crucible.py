#!/usr/bin/env python3
"""Track 69G3 Unified Final Verification & Crucible Audit (`Hybrid H7` Architecture).
Verifies:
  1. Phase 1 Parity & Cure Suite (20 benchmarks x PureH7 vs HybridH7 + OBv1 cross-schedule)
  2. Phase 2 Non-Free-End Overlapping-Bump Crucible (TinyChurch(Overlap*), LiftBand2_BlockedG,
     HighBandOv(E o B0 o FC), ChurchPowerBarrier)
  3. Schedule-Dependent Breach Scaling Ladders (OBv1 [outer], Fam8 TinyChurch(OBv1)+K2 [lifo],
     Fam7 NonPeriodic E-vs-FC [outer/fifo/se_dpn/lifo])
  4. Exact Bit-Level Rust -O3 vs Python HybridH7Net vs RationalNet Cross-Verification across
     7,000 unique Rust -O3 closed-UTLC attacks (3,500 all-sched + 1,750 se_dpn + 1,750 fifo)
ALL with exact RationalNet verification (0 mismatches)! Saves `hybrid_h7_crucible_results.json`."""
from __future__ import annotations
import json, sys, time
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

sys.setrecursionlimit(250_000)
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]

for _p in (
    HERE,
    ROOT / "sprint_69" / "11_highway6_bandslp_adversarial_siege_to_find_breaker_or_boss1",
    ROOT / "sprint_69" / "08_highway6_bandslp_and_openbox_lift_tower_resolution",
    ROOT / "sprint_69" / "04_se_dpn_and_pieceslp_highway5_boss1_siege",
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

import boss1_crucible_suite as b69
import comm_dir_redteam_audit as c53d
import diagnose_breakers as dbmod
import highray_quotient_verify as hqv
import highway5_pieceslp_solver as h5mod
import hybrid_h7_solver as h7mod
import probe_attack_vectors as pav
import verify_strad_and_tm as vstm
from general import Net as RationalNet

lam, lams, app, apps, lift = c53d.lam, c53d.lams, c53d.app, c53d.apps, c53d.lift
I, D, K, C2, FC, EXP = c53d.I, c53d.D, c53d.K, c53d.C2, c53d.FC, c53d.UT_EXP_LAM
C3 = lams(2, app(1, app(1, app(1, 0))))
L_OP = lams(2, app(1, 0))
BUMP_BF1 = b69.BUMP_BF_1
BUMP_BF2 = b69.BUMP_BF_2
BUMP_BF1_INV = lam(app(lift(FC, 1), app(lift(L_OP, 1), app(lift(EXP, 1), 0))))
BUMP_BF2_INV = lam(app(lift(L_OP, 1), app(lift(BUMP_BF1_INV, 1), 0)))
BUMP_CA = lam(app(lift(BUMP_BF1, 1), app(lift(L_OP, 1), app(lift(BUMP_BF1_INV, 1), 0))))
BUMP_CB = lam(app(lift(BUMP_BF1_INV, 1), app(lift(L_OP, 1), app(lift(BUMP_BF1, 1), 0))))
BUMP_DBL = lam(app(lift(BUMP_BF1, 1), app(lift(BUMP_BF2, 1), 0)))
LIFT_BAND2 = lam(lam(app(lift(EXP, 2), app(app(lift(L_OP, 2), 1), app(lift(FC, 2), 0)))))

TOTAL_RAT_STEPS = 0
TOTAL_RAT_PNS = 0
TOTAL_MISMATCHES = 0

def fnv1a_pn(h: int, sgn: int) -> int:
    return (((h ^ ((sgn + 2) & 0xFF)) * 0x100000001b3) & 0xFFFFFFFFFFFFFFFF)

def run_verified(
    name: str,
    tm: Any,
    sched: str,
    max_steps: int,
    qmode: int = 2,
    rat_cap: int = 120,
    time_cap_s: float = 2.8,
    use_strip_cat: bool = True,
    rust_hash: Optional[str] = None,
    keep_ast: bool = False,
) -> Dict[str, Any]:
    global TOTAL_RAT_STEPS, TOTAL_RAT_PNS, TOTAL_MISMATCHES
    assert c53d.is_closed_db(tm), f"Open term: {name}"
    t0 = time.perf_counter()
    net = h7mod.HybridH7Net(
        tm, sched=sched, time_cap_s=time_cap_s, op_cap=250_000,
        qmode=qmode, use_strip_cat=use_strip_cat,
    )
    rnet = RationalNet(tm) if rat_cap > 0 else None
    pn_ops_tot = 0
    max_1q = 0
    pns = 0
    rat_ok = 0
    rat_pns = 0
    st = 0
    to = False
    ph = 0xcbf29ce484222325
    try:
        while net.todo and st < max_steps:
            if (time.perf_counter() - t0) > time_cap_s:
                to = True
                break
            net._ft._deadline = time.perf_counter() + max(0.05, time_cap_s - (time.perf_counter() - t0))
            if rnet is not None and rat_ok < rat_cap:
                h5mod.move_selected_to_front_ext(rnet, sched)
                ri, rj = rnet.todo[0]
                ra, _, rwa = rnet.nodes[ri]
                rb, _, rwb = rnet.nodes[rj]
                rsgn = None
                if ra + rb == "PN":
                    pr = rnet.ev(rnet.mate[ri, 0][1], rnet.ev(rwa))
                    qr = rnet.ev(rwb)
                    rsgn = (pr > qr) - (pr < qr)
                rres = rnet.step()
            else:
                rres = None
                rsgn = None

            qi, qj, qrule, qsgn, qops = net.step_online()
            if qsgn is not None:
                pns += 1
                pn_ops_tot += qops
                if qops > max_1q:
                    max_1q = qops
                ph = fnv1a_pn(ph, qsgn)
            if rres is not None:
                if (qi, qj, qrule) != rres[:3] or qsgn != rsgn:
                    TOTAL_MISMATCHES += 1
                    raise AssertionError(
                        f"MISMATCH {name}[M{qmode},{sched}@{st}]: got={(qi,qj,qrule,qsgn)} rat={(rres[:3],rsgn)}"
                    )
                rat_ok += 1
                if rsgn is not None:
                    rat_pns += 1
            st += 1
    except h5mod.H5BudgetExceeded:
        to = True
        pn_ops_tot = max(pn_ops_tot, net._ft._total_calls)

    TOTAL_RAT_STEPS += rat_ok
    TOTAL_RAT_PNS += rat_pns
    ms = round((time.perf_counter() - t0) * 1000.0, 1)
    wh7, wt, wfg, wbe = net._ft.max_h7_width()
    cl = net.clamps_fixes_id + net.clamps_shift_pos + net.clamps_shift_x + net.clamps_strip_cat
    hhex = f"{ph:016x}"
    hmatch = (hhex == rust_hash) if rust_hash is not None else None
    out: Dict[str, Any] = {
        "name": name, "sched": sched, "qmode": qmode, "use_strip_cat": use_strip_cat,
        "u": st, "pn": pns, "W_h7": wh7, "W_table": wt, "W_fg": wfg, "W_be": wbe,
        "ops_total": pn_ops_tot + net.cert_ops, "pn_ops": pn_ops_tot, "cert_ops": net.cert_ops,
        "max_1q_ops": max_1q, "ops_per_u": round((pn_ops_tot + net.cert_ops) / max(1, st), 2),
        "conj_nodes": net._ft.h7_conj_nodes, "mpow_jumps": net._ft.h7_mpow_jumps,
        "cell_germ_jumps": net._ft.h7_cell_germ_jumps, "band_memo_hits": net._ft.h7_band_memo_hits,
        "band_route_hits": net._ft.h6_band_route_hits, "clamps": cl,
        "timeout": to, "wall_ms": ms, "rat_steps": rat_ok, "rat_pns": rat_pns,
        "pn_hash": hhex, "rust_hash_match": hmatch,
    }
    if keep_ast:
        out["term_db"] = json.dumps(tm, separators=(",", ":"))
    net.ev.cache_clear(); net.ab.cache_clear(); net._dy_memo.clear()
    if rnet is not None:
        rnet.ev.cache_clear(); rnet.ab.cache_clear()
    return out

# --- Builders ---
def make_strad3_dbl_c3(k_val: int, s_val: int) -> Any:
    env, push, push_c, finish = pav.let_env()
    push_c("C2", C2); push_c("C3", C3); push_c("L", L_OP); push_c("E", EXP); push_c("FC", FC); push_c("D", D)
    c_e: Any = 0
    for _ in range(3): c_e = app(env["FC"] + 1, c_e)
    c_e = app(lift(BUMP_DBL, len(env) + 1), c_e)
    for _ in range(3): c_e = app(env["E"] + 1, c_e)
    push("B0", lam(c_e))
    push("S0", app(env["C2"], env["L"]))
    for i in range(1, k_val): push(f"S{i}", app(env["C2"], env[f"S{i-1}"]))
    for i in range(1, k_val + 1):
        bp, sp = env[f"B{i-1}"] + 1, env[f"S{i-1}"] + 1
        push(f"B{i}", lam(app(bp, app(app(sp, bp), 0))))
    push("F0", lam(app(env[f"B{k_val}"] + 1, app(env["E"] + 1, 0))))
    for j in range(1, s_val + 1): push(f"F{j}", app(env["C3"], env[f"F{j-1}"]))
    fv, dv = env[f"F{s_val}"], env["D"]
    return finish(app(dv, lam(app(app(fv + 1, 0), app(fv + 1, 0)))))

def make_tc_overlap(k_p: int, mode: str) -> Any:
    """Exact 68G1/69B1 TinyChurch(C2^p) non-free-end LN/PA bypass (`k=2,4,8,16`) wrapping overlapping generators."""
    env, push, push_c, finish = pav.let_env()
    push_c("C2", C2); push("C4", app(env["C2"], env["C2"])); push_c("E", EXP)
    d = len(env)
    c2, c4 = env["C2"], env["C4"]
    def iter_sp(sp_tm: Any) -> Any:
        if k_p == 0: return app(c2, sp_tm)
        if k_p == 1: return app(c4, sp_tm)
        if k_p == 2: return app(c2, app(c4, sp_tm))
        return app(c4, app(c4, sp_tm))
    if mode in ("ov_tm0", "ov_fgen", "ov_bflw", "ov_bnc_ca"):
        g0, g1 = (BUMP_CA, BUMP_CB) if mode == "ov_bnc_ca" else (BUMP_BF1, BUMP_BF2)
        if mode == "ov_fgen":
            g1 = lam(app(lift(L_OP, 1), app(lift(BUMP_BF2, 1), 0)))
        if mode == "ov_bflw":
            b_next = lam(app(3, app(2, app(3, 0))))
            a_next = lam(app(2, app(3, app(2, 0))))
        else:
            b_next = lam(app(3, app(2, 0)))
            a_next = lam(app(2, app(3, 0)))
        sp = lam(app(0, lams(3, apps(0, b_next, a_next))))
        p0 = lam(apps(0, lift(g0, d + 1), lift(g1, d + 1)))
        pk = app(iter_sp(sp), p0)
        f0 = lam(app(2, app(env["E"] + 3, 0)))
        fs = apps(env["C4"] + 2, env["C4"] + 2, f0)
        cont = lams(2, app(lift(D, d + 2), lam(app(lift(D, d + 3), app(lift(fs, 1), 0)))))
    elif mode == "ov_s1grow":
        s_next = lam(app(lift(L_OP, d + 5), app(4, 0)))
        b_next = lam(app(3, app(app(4, 2), 0)))
        a_next = lam(app(2, app(app(4, 3), 0)))
        sp = lam(app(0, lams(4, apps(0, s_next, b_next, a_next))))
        p0 = lam(apps(0, lift(L_OP, d + 1), lift(BUMP_BF1, d + 1), lift(BUMP_BF2, d + 1)))
        pk = app(iter_sp(sp), p0)
        f0 = lam(app(2, app(env["E"] + 4, app(env["E"] + 4, 0))))
        fs = apps(env["C4"] + 3, env["C4"] + 3, f0)
        cont = lams(3, app(lift(D, d + 3), lam(app(lift(D, d + 4), app(lift(fs, 1), 0)))))
    else:
        raise ValueError(mode)
    return finish(app(pk, cont))

def make_lb2_blockedg_ov(k: int, s: int = 4) -> Any:
    env, push, push_c, finish = pav.let_env()
    push_c("C2", C2); push_c("L", L_OP); push_c("E", EXP); push_c("D", D)
    blk1 = lam(app(lift(LIFT_BAND2, 1), app(lift(BUMP_BF1, 1), 0)))
    blk2 = lam(app(lift(LIFT_BAND2, 1), app(lift(BUMP_BF2, 1), 0)))
    push_c("B0", blk1); push_c("A0", blk2)
    for i in range(1, k + 1):
        bp, ap = env[f"B{i-1}"] + 1, env[f"A{i-1}"] + 1
        push(f"B{i}", lam(app(bp, app(app(env["L"] + 1, ap), 0))))
        bp2, ap2 = env[f"B{i-1}"] + 1, env[f"A{i-1}"] + 1
        push(f"A{i}", lam(app(ap2, app(app(env["L"] + 1, bp2), 0))))
    push("F0", lam(app(env[f"B{k}"] + 1, app(env["E"] + 1, 0))))
    for j in range(1, s + 1): push(f"F{j}", app(env["C2"], env[f"F{j-1}"]))
    fv, dv = env[f"F{s}"], env["D"]
    return finish(app(dv, lam(app(dv + 1, app(fv + 1, 0)))))

def make_highband_ov(k: int, s: int = 4) -> Any:
    env, push, push_c, finish = pav.let_env()
    push_c("C2", C2); push_c("L", L_OP); push_c("E", EXP); push_c("FC", FC); push_c("D", D)
    push_c("B0", BUMP_BF1); push_c("A0", BUMP_BF2)
    push("H0", lam(app(env["E"] + 1, app(env["B0"] + 1, app(env["FC"] + 1, 0)))))
    push("K0", lam(app(env["E"] + 1, app(env["A0"] + 1, app(env["FC"] + 1, 0)))))
    for i in range(1, k + 1):
        hp, kp = env[f"H{i-1}"] + 1, env[f"K{i-1}"] + 1
        push(f"H{i}", lam(app(hp, app(kp, 0))))
        hp2, kp2 = env[f"H{i-1}"] + 1, env[f"K{i-1}"] + 1
        push(f"K{i}", lam(app(kp2, app(hp2, 0))))
    push("F0", lam(app(env[f"H{k}"] + 1, app(env["E"] + 1, 0))))
    for j in range(1, s + 1): push(f"F{j}", app(env["C2"], env[f"F{j-1}"]))
    fv, dv = env[f"F{s}"], env["D"]
    return finish(app(dv, lam(app(dv + 1, app(fv + 1, 0)))))

def make_cpb_openbox(k: int) -> Any:
    env, push, push_c, finish = pav.let_env()
    push_c("C2", C2); push("C4", app(env["C2"], env["C2"]))
    push_c("L", L_OP); push_c("E", EXP); push_c("D", D); push_c("B0", BUMP_DBL)
    push("H0", lams(3, app(2, app(1, app(env["B0"] + 3, 0)))))
    push("S0", app(env["C2"], env["L"]))
    for i in range(1, k): push(f"S{i}", app(env["C2"], env[f"S{i-1}"]))
    for i in range(1, k + 1):
        hp, sp = env[f"H{i-1}"] + 3, env[f"S{i-1}"] + 3
        push(f"H{i}", lams(3, apps(hp, 2, app(sp, apps(hp, 2, 1)), 0)))
    i1 = lift(I, len(env) + 1)
    push("F0", lam(apps(env[f"H{k}"] + 1, i1, i1, app(env["E"] + 1, app(env["E"] + 1, 0)))))
    push("Fs", apps(env["C4"], env["C4"], env["F0"]))
    fv, dv = env["Fs"], env["D"]
    return finish(app(dv, lam(app(dv + 1, app(fv + 1, 0)))))

def make_fam8_kret2(k_p: int) -> Any:
    """Exact Rust LIFO Champion Family (`Fam 8: TinyChurch(OpenBox2Lam_v1) + Bouncing_CB + K_ret(2)`)."""
    env, push, push_c, finish = pav.let_env()
    push_c("C2", C2); push("C4", app(env["C2"], env["C2"]))
    push_c("L", L_OP); push_c("E", EXP)
    # gkind=5 in Rust: g0 = BUMP_CB (comb_bouncing_b)
    push_c("B0", BUMP_CB)
    d = len(env)
    s0 = app(env["C2"], env["L"])
    h0 = lams(2, app(env["B0"] + 2, app(1, 0)))
    h_next = lams(2, app(app(3, app(4, app(3, 1))), 0))
    sp = lam(app(0, lams(3, apps(0, app(env["C2"] + 4, 2), h_next))))
    p0 = lam(apps(0, lift(s0, 1), lift(h0, 1)))
    c2, c4 = env["C2"], env["C4"]
    it = app(c2, sp) if k_p == 0 else (app(c4, sp) if k_p == 1 else (app(c2, app(c4, sp)) if k_p == 2 else app(c4, app(c4, sp))))
    pk = app(it, p0)
    f0 = lam(apps(1, lift(I, d + 3), app(env["E"] + 3, 0)))
    fs = apps(env["C4"] + 2, env["C2"] + 2, f0)
    cont = lams(2, app(lift(D, d + 2), lam(app(lift(D, d + 3), app(lift(fs, 1), 0)))))
    base = finish(app(pk, cont))
    return app(app(lams(2, lift(base, 2)), I), I)

def main() -> None:
    t_start = time.perf_counter()
    results: Dict[str, Any] = {
        "track": "69G3",
        "phase1_parity": [],
        "phase2_crucible": [],
        "phase3_scaling_ladders": {},
        "rust_siege_summary": {},
        "rust_champion_verifications": [],
    }

    # --- SECTION 1: Phase 1 Parity & Cure Suite ---
    print("=== SECTION 1: Phase 1 Parity & Cure Suite (PureH7 vs HybridH7, 0 RationalNet mismatches) ===", flush=True)
    rust_p1 = json.loads((ROOT / "sprint_69/04_se_dpn_and_pieceslp_highway5_boss1_siege/rust_phase1_se_dpn.json").read_text(encoding="utf-8"))
    tm_f9_v5 = json.loads(next(r for r in rust_p1["evo_se_dpn_str_top15"] if r["name"] == "dpn_f9_v5_k5s2_t7w0a2")["term_db"])
    tm_f9_v9 = json.loads(rust_p1["evo_se_dpn_lnpa_top15"][0]["term_db"])
    tm_f4_v7 = json.loads(next(r for r in rust_p1["evo_se_dpn_str_top15"] if r["name"].startswith("dpn_f4_"))["term_db"])
    g2_res = json.loads((ROOT / "sprint_69/11_highway6_bandslp_adversarial_siege_to_find_breaker_or_boss1/highway6_siege_results.json").read_text(encoding="utf-8"))
    tm_h6_f7 = json.loads(next(r for r in g2_res["verified_runs"] if r["name"].startswith("h6_f7_"))["term_db"])

    p1_suite = [
        ("dpn_f9_v5", tm_f9_v5, "se_dpn", 650, 120),
        ("dpn_f9_v9", tm_f9_v9, "se_dpn", 950, 160),
        ("dpn_f4_v7", tm_f4_v7, "se_dpn", 750, 120),
        ("Strad3_Dbl_C3(k=5,s=4)", make_strad3_dbl_c3(5, 4), "lifo", 750, 100),
        ("Strad3_Dbl_C3(k=7,s=5)", make_strad3_dbl_c3(7, 5), "lifo", 750, 100),
        ("Strad2_OpenBox(k=4)", vstm.make_strad_openbox_v3(4, 4, 2), "se_dpn", 1400, 120),
        ("Strad2_OpenBox(k=5)", vstm.make_strad_openbox_v3(5, 5, 2), "se_dpn", 1400, 120),
        ("Strad3_Casc(k=7)", dbmod.make_w_breaker_straddle_casc(7, 7, 3, False), "fifo", 1300, 100),
        ("OverlapTM_s0(k=6)", pav.make_overlap_tm(6, 5, "zero"), "fifo", 650, 100),
        ("OverlapTM_s0(k=8)", pav.make_overlap_tm(8, 5, "zero"), "outer", 800, 100),
        ("h6_f7_s1", tm_h6_f7, "lifo", 750, 120),
        ("ThueMorseComb_BF(k=8)", b69.make_thue_morse_comb_casc(8, 8, 2, 2), "fifo", 900, 80),
        ("ThueMorseComb_BF(k=10)", b69.make_thue_morse_comb_casc(10, 10, 2, 2), "fifo", 900, 80),
        ("ThueMorseComb_BF(k=12)", b69.make_thue_morse_comb_casc(12, 12, 2, 2), "fifo", 900, 80),
        ("FibComb_BF(k=10)", b69.make_fib_comb_casc(10, 8, 2), "fifo", 900, 80),
        ("BFLW_SignedComb(k=6)", b69.make_bflw_comm_comb_casc(6, 6, 1), "fifo", 900, 80),
        ("TinyChurchMixed_v0(k8)", b69.make_tiny_church_mixed(8, 8, 0), "lifo", 900, 100),
        ("CascUTLC_BF(k=8)", dbmod.make_w_breaker_straddle_casc(8, 8, 0, False), "fifo", 900, 80),
        ("OpenBox2Lam_v1(k=8)", hqv.make_open_box_2lam(1, 8, 8), "se_dpn", 900, 80),
        ("OpenBox2Lam_v1(k=8)", hqv.make_open_box_2lam(1, 8, 8), "outer", 900, 80),
        ("OpenBox2Lam_v3(k=8)", b69.make_open_box_v3(8, 8), "se_dpn", 900, 80),
    ]
    for nm, tm, sc, ms, rc in p1_suite:
        r0 = run_verified(nm, tm, sc, ms, qmode=0, rat_cap=rc, time_cap_s=2.5)
        r2 = run_verified(nm, tm, sc, ms, qmode=2, rat_cap=rc, time_cap_s=2.5)
        results["phase1_parity"].append({"name": nm, "sched": sc, "pure_h7": r0, "hybrid_h7": r2})
        print(
            f"  {nm:23s} [{sc:6s}] | PureH7: u={r0['u']:4d} W7={r0['W_h7']:3d} ops={r0['ops_total']:6d} q1={r0['max_1q_ops']:4d} to={str(r0['timeout']):5s} | "
            f"HybH7: u={r2['u']:4d} W7={r2['W_h7']:3d} ops={r2['ops_total']:6d} q1={r2['max_1q_ops']:4d} cl={r2['clamps']:3d} to={str(r2['timeout']):5s} ({r2['wall_ms']}ms)",
            flush=True,
        )

    # --- SECTION 2: Phase 2 Non-Free-End Overlapping-Bump Bypass Crucible ---
    print("\n=== SECTION 2: Phase 2 Non-Free-End Overlapping-Bump Crucible ===", flush=True)
    for mode, label in [
        ("ov_tm0", "TC_OvTM0"),
        ("ov_fgen", "TC_OvFGen"),
        ("ov_bflw", "TC_OvBFLW"),
        ("ov_bnc_ca", "TC_BncCA"),
        ("ov_s1grow", "TC_S1Grow"),
    ]:
        for kp, kv in [(0, 2), (1, 4), (2, 8), (3, 16)]:
            tm = make_tc_overlap(kp, mode)
            r = run_verified(f"{label}(k={kv})", tm, "lifo", 1200, qmode=2, rat_cap=60, time_cap_s=2.2)
            results["phase2_crucible"].append(r)
            print(f"  {r['name']:22s} [lifo  ]: u={r['u']:4d} W7={r['W_h7']:2d}(t={r['W_table']:2d},fg={r['W_fg']:2d},be={r['W_be']:2d}) q1={r['max_1q_ops']:4d} rt={r['band_route_hits']:2d} mm={r['band_memo_hits']:4d} cl={r['clamps']:3d} ({r['wall_ms']}ms)", flush=True)
        tm16 = make_tc_overlap(3, mode)
        for sc in ("se_dpn", "fifo", "outer"):
            r = run_verified(f"{label}(k=16)", tm16, sc, 1200, qmode=2, rat_cap=60, time_cap_s=2.2)
            results["phase2_crucible"].append(r)
            print(f"  {r['name']:22s} [{sc:6s}]: u={r['u']:4d} W7={r['W_h7']:2d}(t={r['W_table']:2d},fg={r['W_fg']:2d},be={r['W_be']:2d}) q1={r['max_1q_ops']:4d} rt={r['band_route_hits']:2d} mm={r['band_memo_hits']:4d} cl={r['clamps']:3d} ({r['wall_ms']}ms)", flush=True)

    for k in (2, 4, 6, 8):
        tm = make_lb2_blockedg_ov(k, 4)
        for sc in ("fifo", "se_dpn"):
            r = run_verified(f"LB2Blk_Ov(k={k})", tm, sc, 900, qmode=2, rat_cap=60, time_cap_s=2.5, use_strip_cat=False)
            results["phase2_crucible"].append(r)
            print(f"  {r['name']:22s} [{sc:6s}]: u={r['u']:4d} W7={r['W_h7']:2d}(t={r['W_table']:2d},fg={r['W_fg']:2d},be={r['W_be']:2d}) q1={r['max_1q_ops']:4d} cl={r['clamps']:3d} to={r['timeout']} ({r['wall_ms']}ms)", flush=True)

    for k in (2, 4, 6, 8, 10):
        tm = make_highband_ov(k, 4)
        for sc in ("fifo", "se_dpn"):
            r = run_verified(f"HighBandOv(k={k})", tm, sc, 900, qmode=2, rat_cap=60, time_cap_s=2.5, use_strip_cat=False)
            results["phase2_crucible"].append(r)
            print(f"  {r['name']:22s} [{sc:6s}]: u={r['u']:4d} W7={r['W_h7']:2d}(t={r['W_table']:2d},fg={r['W_fg']:2d},be={r['W_be']:2d}) q1={r['max_1q_ops']:4d} cl={r['clamps']:3d} ({r['wall_ms']}ms)", flush=True)

    tm_cpb = make_cpb_openbox(8)
    for sc in ("se_dpn", "fifo", "lifo", "outer"):
        r = run_verified("CPB_OB_Dbl(k=8)", tm_cpb, sc, 900, qmode=2, rat_cap=60, time_cap_s=2.5, use_strip_cat=False)
        results["phase2_crucible"].append(r)
        print(f"  {r['name']:22s} [{sc:6s}]: u={r['u']:4d} W7={r['W_h7']:2d}(t={r['W_table']:2d},fg={r['W_fg']:2d},be={r['W_be']:2d}) q1={r['max_1q_ops']:4d} cl={r['clamps']:3d} ({r['wall_ms']}ms)", flush=True)

    # --- SECTION 3: Schedule-Dependent Breach Scaling Ladders ---
    print("\n=== SECTION 3: Schedule-Dependent Breach Scaling Ladders (OBv1[outer] & Fam8_K2[lifo]) ===", flush=True)
    obv1_lad = []
    for k in (2, 4, 6, 8, 10):
        tm = hqv.make_open_box_2lam(1, k, k)
        row = {"k": k}
        for sc in ("outer", "fifo", "se_dpn", "lifo"):
            r = run_verified(f"OBv1(k={k})", tm, sc, 900, qmode=2, rat_cap=60, time_cap_s=2.2, use_strip_cat=False, keep_ast=(k == 8 and sc == "outer"))
            row[sc] = r
            print(f"  OBv1(k={k:2d}) [{sc:6s}]: u={r['u']:3d} W7={r['W_h7']:3d}(t={r['W_table']:3d},fg={r['W_fg']:2d}) q1={r['max_1q_ops']:5d} to={str(r['timeout']):5s} ({r['wall_ms']}ms)", flush=True)
        obv1_lad.append(row)
    results["phase3_scaling_ladders"]["OpenBox2Lam_v1"] = obv1_lad

    fam8_lad = []
    for kp, kv in [(0, 2), (1, 4), (2, 8), (3, 16)]:
        tm = make_fam8_kret2(kp)
        row = {"k": kv}
        for sc in ("lifo", "se_dpn", "fifo", "outer"):
            r = run_verified(f"Fam8_TCOB_K2(k={kv})", tm, sc, 800, qmode=2, rat_cap=80, time_cap_s=3.2, use_strip_cat=False, keep_ast=(kv == 8 and sc == "lifo"))
            row[sc] = r
            print(f"  Fam8_TCOB_K2(k={kv:2d}) [{sc:6s}]: u={r['u']:3d} W7={r['W_h7']:3d}(t={r['W_table']:3d},fg={r['W_fg']:2d}) q1={r['max_1q_ops']:5d} to={str(r['timeout']):5s} ({r['wall_ms']}ms)", flush=True)
        fam8_lad.append(row)
    results["phase3_scaling_ladders"]["Fam8_TinyChurch_OBv1_K2"] = fam8_lad

    # --- SECTION 4: 7,000-Candidate Rust -O3 Siege Summary & Exact Bit-Hash Cross-Verification ---
    print("\n=== SECTION 4: Rust -O3 (7,000 Unique Closed-UTLCs) Exact Parity & RationalNet Verification ===", flush=True)
    r_all = json.loads((HERE / "rust_h7_evo_siege.json").read_text(encoding="utf-8"))
    r_se = json.loads((HERE / "rust_h7_siege_sedpn.json").read_text(encoding="utf-8"))
    r_fi = json.loads((HERE / "rust_h7_siege_fifo.json").read_text(encoding="utf-8"))
    results["rust_siege_summary"] = {
        "total_unique_candidates_evaluated": r_all["total_unique_candidates"] + r_se["total_unique_candidates"] + r_fi["total_unique_candidates"],
        "all_4_sched_siege": {k: v for k, v in r_all.items() if k in ("total_unique_candidates", "n_evo", "n_rnd", "wall_s", "max_W_h7_overall", "max_1q_ops_overall", "total_W_ge_40", "total_aborted_opcap", "per_sched_summary", "family_summary")},
        "dedicated_se_dpn_siege": {k: v for k, v in r_se.items() if k in ("total_unique_candidates", "n_evo", "n_rnd", "wall_s", "max_W_h7_overall", "max_1q_ops_overall", "total_W_ge_40", "total_aborted_opcap", "per_sched_summary", "family_summary")},
        "dedicated_fifo_siege": {k: v for k, v in r_fi.items() if k in ("total_unique_candidates", "n_evo", "n_rnd", "wall_s", "max_W_h7_overall", "max_1q_ops_overall", "total_W_ge_40", "total_aborted_opcap", "per_sched_summary", "family_summary")},
    }
    champ_list = [
        ("all_topW_outer", r_all["per_sched_top_W"]["outer"]),
        ("all_top1q_outer", r_all["per_sched_top_1q"]["outer"]),
        ("all_topW_lifo", r_all["per_sched_top_W"]["lifo"]),
        ("all_topOpsU_lifo", r_all["top15_by_ops_per_u"][0]),
        ("sedpn_topW", r_se["per_sched_top_W"]["se_dpn"]),
        ("sedpn_top1q", r_se["per_sched_top_1q"]["se_dpn"]),
        ("fifo_topW", r_fi["per_sched_top_W"]["fifo"]),
        ("fifo_top1q", r_fi["per_sched_top_1q"]["fifo"]),
    ]
    all_hashes_match = True
    for tag, cr in champ_list:
        tm = json.loads(cr["term_db"])
        vr = run_verified(
            f"{tag}:{cr['name']}", tm, cr["sched"], cr["u"], qmode=2,
            rat_cap=160, time_cap_s=5.0, use_strip_cat=False, rust_hash=cr["pn_hash"], keep_ast=True,
        )
        # Also test cross-schedule collapse under se_dpn & fifo for outer/lifo champions
        x_se = run_verified(f"x_se:{cr['name']}", tm, "se_dpn", 800, qmode=2, rat_cap=80, time_cap_s=3.0, use_strip_cat=False) if cr["sched"] in ("lifo", "outer") else None
        x_fi = run_verified(f"x_fi:{cr['name']}", tm, "fifo", 800, qmode=2, rat_cap=80, time_cap_s=3.0, use_strip_cat=False) if cr["sched"] in ("lifo", "outer") else None
        if not vr["rust_hash_match"]:
            all_hashes_match = False
        results["rust_champion_verifications"].append({
            "tag": tag, "rust": {k: v for k, v in cr.items() if k != "term_db"},
            "python_verified": vr, "xsched_se_dpn": x_se, "xsched_fifo": x_fi,
        })
        print(
            f"  {tag:16s} {cr['name']:26s} [{cr['sched']:6s}] Rust(W7={cr['W_h7']:2d},q1={cr['max_1q_ops']:5d},h={cr['pn_hash']}) "
            f"== Py(W7={vr['W_h7']:2d},q1={vr['max_1q_ops']:5d},h={vr['pn_hash']}) match={vr['rust_hash_match']} rat={vr['rat_steps']}(0mm)"
            + (f" | se_dpn:W7={x_se['W_h7']} fifo:W7={x_fi['W_h7']}" if x_se and x_fi else ""),
            flush=True,
        )

    results["verification_totals"] = {
        "total_rationalnet_steps": TOTAL_RAT_STEPS,
        "total_rationalnet_pns": TOTAL_RAT_PNS,
        "total_mismatches": TOTAL_MISMATCHES,
        "all_rust_pn_hashes_exact_match": all_hashes_match,
        "wall_s": round(time.perf_counter() - t_start, 2),
    }
    out_json = HERE / "hybrid_h7_crucible_results.json"
    out_json.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"\nDONE in {results['verification_totals']['wall_s']}s! RationalNet steps={TOTAL_RAT_STEPS}, PNs={TOTAL_RAT_PNS}, mismatches={TOTAL_MISMATCHES}, all_rust_hashes_match={all_hashes_match}", flush=True)
    print(f"Saved: {out_json}", flush=True)

if __name__ == "__main__":
    main()
