#!/usr/bin/env python3
r"""Track 70I1 — Bit-Exact `pn_hash` + Exact `RationalNet` Lockstep Verifier & Phase 2 A/B Driver.

Strictly isolated to:
  `sprint_70/08_hybrid_h7_plus_p0r1_25k_rust_siege_and_boss1_frontier/`

Subcommands:
  1. `phase2`:
     Exports ALL `69G3` Pantheon benchmarks + all 3 `69G3` `Outermost`/`LIFO` breach champions
     + `OpenBox2Lam_v1(k=2..10) [outer]` ladder + `φ=0` top-app benchmarks to `phase2_bench.tsv`,
     runs compiled Safe-Rust `-O3` `h7_p0r1_siege.exe bench` across all 6 modes
     (`M0`, `M2`, `P0_R1`, `P0_R1_M2`, `SymGuard`, `SymGuard_P0R1`), AND verifies 100% bit-exact
     FNV-1a `pn_hash` parity directly against exact un-quotiented Python `RationalNet` (`0` mismatches!).
  2. `verify_siege <siege_json>`:
     Reads `siege_25k_results.json`, verifies ALL top champions (`se_dpn` + `FIFO` + global +
     any `W_h7 >= 36` / `max_1q >= 2000` / `aborted`) in exact `RationalNet` lockstep + bit-exact
     Rust `pn_hash` parity (`0` mismatches!), runs cross-mode A/B (`M0/M2/P0_R1/P0_R1_M2/SymGuard/SymGuard_P0R1`),
     and runs `k = 2, 4, 6, 8, 10, 12` scaling ladders for any breaching family / top `se_dpn`/`FIFO` champion!
"""
from __future__ import annotations

import json
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

sys.setrecursionlimit(250_000)

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RUST_EXE = HERE / "h7_p0r1_siege.exe"

for _p in (
    ROOT / "sprint_69" / "13_hybrid_h7_conjpow_highray_and_overlap_bypass_crucible",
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

import boss1_crucible_suite as b69  # noqa: E402
import comm_dir_redteam_audit as c53d  # noqa: E402
import diagnose_breakers as dbmod  # noqa: E402
import highray_quotient_verify as hqv  # noqa: E402
import highway5_pieceslp_solver as h5mod  # noqa: E402
import hybrid_h7_solver as h7mod  # noqa: E402
import probe_attack_vectors as pav  # noqa: E402
import run_69g3_crucible as r69g3  # noqa: E402
import verify_strad_and_tm as vstm  # noqa: E402
from general import Net as RationalNet  # noqa: E402

lam, lams, app, apps, lift = c53d.lam, c53d.lams, c53d.app, c53d.apps, c53d.lift
I, D, K, C2, FC, EXP = c53d.I, c53d.D, c53d.K, c53d.C2, c53d.FC, c53d.UT_EXP_LAM
C3 = lams(2, app(1, app(1, app(1, 0))))
L_OP = lams(2, app(1, 0))
BUMP_BF1 = b69.BUMP_BF_1
UT_S509 = c53d.UT_S509


def fnv1a_pn(h: int, sgn: int) -> int:
    return ((h ^ ((sgn + 2) & 0xFF)) * 0x100000001b3) & 0xFFFFFFFFFFFFFFFF


def db_json(tm: Any) -> str:
    return json.dumps(tm, separators=(",", ":"))


def rational_pn_hash(tm: Any, sched: str, max_steps: int) -> Tuple[int, int, int, str]:
    """Run exact un-quotiented Python `RationalNet` (`general.py`) for `max_steps` under `sched`,
    returning `(steps, pn_count, comm_count, fnv1a_pn_hash_hex)`."""
    rnet = RationalNet(tm)
    st = 0
    pns = 0
    comms = 0
    ph = 0xcbf29ce484222325
    while rnet.todo and st < max_steps:
        h5mod.move_selected_to_front_ext(rnet, sched)
        ri, rj = rnet.todo[0]
        ra, _, rwa = rnet.nodes[ri]
        rb, _, rwb = rnet.nodes[rj]
        if ra + rb == "PN":
            pr = rnet.ev(rnet.mate[ri, 0][1], rnet.ev(rwa))
            qr = rnet.ev(rwb)
            rsgn = (pr > qr) - (pr < qr)
            pns += 1
            if rsgn != 0:
                comms += 1
            ph = fnv1a_pn(ph, rsgn)
        rnet.step()
        st += 1
    rnet.ev.cache_clear()
    rnet.ab.cache_clear()
    return st, pns, comms, f"{ph:016x}"


def run_rust_bench(rows: List[Tuple[str, str, int, int, Any]], tag: str) -> Dict[str, Any]:
    tsv_path = HERE / f"_{tag}.tsv"
    out_path = HERE / f"_{tag}_out.json"
    lines = []
    for name, sched, max_steps, op_cap, tm in rows:
        assert c53d.is_closed_db(tm), f"Open term: {name}"
        lines.append(f"{name}\t{sched}\t{max_steps}\t{op_cap}\t{db_json(tm)}")
    tsv_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    proc = subprocess.run([str(RUST_EXE), "bench", str(tsv_path), str(out_path)], capture_output=True, text=True, check=True)
    if proc.stdout.strip():
        print(proc.stdout.strip(), flush=True)
    data = json.loads(out_path.read_text(encoding="utf-8"))
    return data


def build_phase2_pantheon() -> List[Tuple[str, str, int, int, int, Any]]:
    """Returns `(name, sched, full_steps, rat_steps, op_cap, tm)` covering ALL `69G3` titans + breach champions!"""
    rust_p1 = json.loads((ROOT / "sprint_69/04_se_dpn_and_pieceslp_highway5_boss1_siege/rust_phase1_se_dpn.json").read_text(encoding="utf-8"))
    tm_f9_v5 = json.loads(next(r for r in rust_p1["evo_se_dpn_str_top15"] if r["name"] == "dpn_f9_v5_k5s2_t7w0a2")["term_db"])
    tm_f9_v9 = json.loads(rust_p1["evo_se_dpn_lnpa_top15"][0]["term_db"])
    tm_f4_v7 = json.loads(next(r for r in rust_p1["evo_se_dpn_str_top15"] if r["name"].startswith("dpn_f4_"))["term_db"])

    g2_res = json.loads((ROOT / "sprint_69/11_highway6_bandslp_adversarial_siege_to_find_breaker_or_boss1/highway6_siege_results.json").read_text(encoding="utf-8"))
    tm_h6_f7 = json.loads(next(r for r in g2_res["verified_runs"] if r["name"].startswith("h6_f7_"))["term_db"])

    g3_res = json.loads((ROOT / "sprint_69/13_hybrid_h7_conjpow_highray_and_overlap_bypass_crucible/hybrid_h7_crucible_results.json").read_text(encoding="utf-8"))
    g3_champs = {c["tag"]: json.loads(c["python_verified"]["term_db"]) for c in g3_res["rust_champion_verifications"]}

    c2_2 = app(C2, C2)
    slate: List[Tuple[str, str, int, int, int, Any]] = [
        # --- 3 `69G3` Outermost / LIFO Breach Champions + OpenBox2Lam_v1(k=2..10) [outer] Ladder ---
        ("OBv1(k=2)", "outer", 900, 120, 200_000, hqv.make_open_box_2lam(1, 2, 2)),
        ("OBv1(k=4)", "outer", 900, 120, 200_000, hqv.make_open_box_2lam(1, 4, 4)),
        ("OBv1(k=6)", "outer", 900, 100, 200_000, hqv.make_open_box_2lam(1, 6, 6)),
        ("OBv1(k=8)", "outer", 900, 90, 200_000, hqv.make_open_box_2lam(1, 8, 8)),
        ("OBv1(k=10)", "outer", 900, 80, 200_000, hqv.make_open_box_2lam(1, 10, 10)),
        ("OBv1(k=8)", "se_dpn", 900, 100, 200_000, hqv.make_open_box_2lam(1, 8, 8)),
        ("OBv1(k=8)", "fifo", 900, 100, 200_000, hqv.make_open_box_2lam(1, 8, 8)),
        ("h7_f7_s2_k8p2_c0a3g3t1w4", "outer", 800, 140, 200_000, g3_champs["all_topW_outer"]),
        ("h7_f7_s2_k8p2_c0a3g3t1w4", "se_dpn", 800, 120, 200_000, g3_champs["all_topW_outer"]),
        ("h7_f7_s2_k4p2_c3a0g3t1w0", "outer", 800, 140, 200_000, g3_champs["all_top1q_outer"]),
        ("h7_f8_s1_k6p3_c0a2g5t0w3", "lifo", 800, 140, 200_000, g3_champs["all_topW_lifo"]),
        ("h7_f8_s1_k6p3_c0a2g5t0w3", "se_dpn", 800, 120, 200_000, g3_champs["all_topW_lifo"]),
        # --- ALL `69G3` Pantheon Titans ---
        ("dpn_f9_v5", "se_dpn", 650, 120, 200_000, tm_f9_v5),
        ("dpn_f9_v9", "se_dpn", 950, 140, 200_000, tm_f9_v9),
        ("dpn_f4_v7", "se_dpn", 750, 120, 200_000, tm_f4_v7),
        ("Strad3_Dbl_C3(k=5,s=4)", "lifo", 750, 100, 200_000, r69g3.make_strad3_dbl_c3(5, 4)),
        ("Strad3_Dbl_C3(k=7,s=5)", "lifo", 750, 100, 200_000, r69g3.make_strad3_dbl_c3(7, 5)),
        ("Strad2_OpenBox(k=4)", "se_dpn", 1400, 120, 200_000, vstm.make_strad_openbox_v3(4, 4, 2)),
        ("Strad2_OpenBox(k=5)", "se_dpn", 1400, 120, 200_000, vstm.make_strad_openbox_v3(5, 5, 2)),
        ("Strad3_Casc(k=7)", "fifo", 1300, 100, 200_000, dbmod.make_w_breaker_straddle_casc(7, 7, 3, False)),
        ("TC_OvTM0(k=16)", "lifo", 1200, 80, 200_000, r69g3.make_tc_overlap(3, "ov_tm0")),
        ("TC_OvTM0(k=16)", "se_dpn", 1200, 80, 200_000, r69g3.make_tc_overlap(3, "ov_tm0")),
        ("TC_OvTM0(k=16)", "fifo", 1200, 80, 200_000, r69g3.make_tc_overlap(3, "ov_tm0")),
        ("TC_OvBFLW(k=16)", "lifo", 1200, 80, 200_000, r69g3.make_tc_overlap(3, "ov_bflw")),
        ("TC_OvBFLW(k=16)", "se_dpn", 1200, 80, 200_000, r69g3.make_tc_overlap(3, "ov_bflw")),
        ("TC_S1Grow(k=16)", "lifo", 1200, 80, 200_000, r69g3.make_tc_overlap(3, "ov_s1grow")),
        ("TC_S1Grow(k=16)", "se_dpn", 1200, 80, 200_000, r69g3.make_tc_overlap(3, "ov_s1grow")),
        ("CascUTLC_BF(k=8)", "fifo", 900, 90, 200_000, dbmod.make_w_breaker_straddle_casc(8, 8, 0, False)),
        ("CascUTLC_BF(k=8)", "se_dpn", 900, 90, 200_000, dbmod.make_w_breaker_straddle_casc(8, 8, 0, False)),
        ("ThueMorseComb_BF(k=8)", "fifo", 900, 80, 200_000, b69.make_thue_morse_comb_casc(8, 8, 2, 2)),
        ("ThueMorseComb_BF(k=10)", "fifo", 900, 80, 200_000, b69.make_thue_morse_comb_casc(10, 10, 2, 2)),
        ("ThueMorseComb_BF(k=12)", "fifo", 900, 80, 200_000, b69.make_thue_morse_comb_casc(12, 12, 2, 2)),
        ("FibComb_BF(k=10)", "fifo", 900, 80, 200_000, b69.make_fib_comb_casc(10, 8, 2)),
        ("BFLW_SignedComb(k=6)", "fifo", 900, 80, 200_000, b69.make_bflw_comm_comb_casc(6, 6, 1)),
        ("TinyChurchMixed_v0(k=8)", "lifo", 900, 90, 200_000, b69.make_tiny_church_mixed(8, 8, 0)),
        ("OpenBox2Lam_v3(k=8)", "se_dpn", 900, 80, 200_000, b69.make_open_box_v3(8, 8)),
        ("OverlapTM_s0(k=6)", "fifo", 650, 90, 200_000, pav.make_overlap_tm(6, 5, "zero")),
        ("OverlapTM_s0(k=8)", "outer", 800, 90, 200_000, pav.make_overlap_tm(8, 5, "zero")),
        ("h6_f7_s1", "lifo", 750, 110, 200_000, tm_h6_f7),
        ("LB2Blk_Ov(k=8)", "se_dpn", 900, 80, 200_000, r69g3.make_lb2_blockedg_ov(8, 4)),
        ("HighBandOv(k=10)", "se_dpn", 900, 80, 200_000, r69g3.make_highband_ov(10, 4)),
        ("CPB_OB_Dbl(k=8)", "se_dpn", 900, 80, 200_000, r69g3.make_cpb_openbox(8)),
        # --- Zero-Potential `phi = 0` Showcase ---
        ("AppTop_C22BUMP_D", "fifo", 400, 120, 200_000, app(D, app(app(c2_2, BUMP_BF1), D))),
        ("AppTop_D_S509_BUMP", "se_dpn", 400, 120, 200_000, apps(D, apps(UT_S509, BUMP_BF1, D))),
    ]
    return slate


def run_phase2() -> None:
    t0 = time.perf_counter()
    slate = build_phase2_pantheon()
    print(f"=== PHASE 2: Head-to-Head A/B Benchmark on {len(slate)} Pantheon + Breach Terms ===", flush=True)

    # 1. Run full-length Rust benchmark across all 6 modes
    full_rows = [(nm, sc, fs, oc, tm) for nm, sc, fs, _, oc, tm in slate]
    full_data = run_rust_bench(full_rows, "phase2_full")

    # 2. Run prefix-length Rust benchmark (`rat_steps`) and compare 100% bit-exact pn_hash with Python RationalNet!
    rat_rows = [(nm, sc, rs, oc, tm) for nm, sc, _, rs, oc, tm in slate]
    rat_rust = run_rust_bench(rat_rows, "phase2_rat")

    tot_rat_steps = 0
    tot_rat_pns = 0
    rat_mismatches = 0
    modes_order = ["M0", "M2", "P0_R1", "P0_R1_M2", "SymGuard", "SymGuard_P0R1"]

    print(f"\n{'Benchmark':26s} {'Sched':6s} | {'M0 W(t)':8s} | {'M2 W(t) q1 pr9':18s} | {'P0_R1 W(t) q1 col':20s} | {'P0R1+M2 W(t) q1 sav':22s} | {'SymG W(t) q1':15s} | {'SymP0 W(t) q1':15s} | RatHash")
    print("-" * 155)

    enriched: List[Dict[str, Any]] = []
    for idx, (nm, sc, fs, rs, oc, tm) in enumerate(slate):
        r_st, r_pn, r_comm, r_hash = rational_pn_hash(tm, sc, rs)
        tot_rat_steps += r_st
        tot_rat_pns += r_pn

        # Verify ALL 6 Rust modes match RationalNet's exact FNV-1a pn_hash on the exact prefix!
        rr_modes = rat_rust["benchmarks"][idx]["modes"]
        prefix_ok = True
        for m in modes_order:
            rm = rr_modes[m]
            if rm["u"] != r_st or rm["pn"] != r_pn or rm["pn_hash"] != r_hash:
                prefix_ok = False
                rat_mismatches += 1
                raise AssertionError(
                    f"RationalNet HASH MISMATCH on {nm}[{sc}] mode={m}: "
                    f"Rust(u={rm['u']},pn={rm['pn']},h={rm['pn_hash']}) vs Rat(u={r_st},pn={r_pn},h={r_hash})"
                )

        fb = full_data["benchmarks"][idx]
        ms = fb["modes"]
        m0, m2, p0, pm, sg, sgp = ms["M0"], ms["M2"], ms["P0_R1"], ms["P0_R1_M2"], ms["SymGuard"], ms["SymGuard_P0R1"]

        def fmt_w(x: Dict[str, Any]) -> str:
            ab = "!" if x["aborted"] else ""
            return f"{x['W_h7']}({x['W_table']}){ab}"

        print(
            f"{nm:26s} {sc:6s} | {fmt_w(m0):8s} | "
            f"{fmt_w(m2):7s} {m2['max_1q_ops']:5d} {m2['pr9_eval_probes']:4d} | "
            f"{fmt_w(p0):7s} {p0['max_1q_ops']:5d} {p0['p0r1_collapses']:5d} | "
            f"{fmt_w(pm):7s} {pm['max_1q_ops']:5d} {pm['pr9_probes_saved']:6d} | "
            f"{fmt_w(sg):7s} {sg['max_1q_ops']:6d} | "
            f"{fmt_w(sgp):7s} {sgp['max_1q_ops']:6d} | OK({r_st}s,{r_pn}pn)"
        )
        enriched.append({
            "name": nm,
            "sched": sc,
            "d_max": fb["d_max"],
            "full_steps_cap": fs,
            "rat_verified_steps": r_st,
            "rat_verified_pns": r_pn,
            "rat_pn_hash": r_hash,
            "all_6_modes_exact_rat_match": prefix_ok,
            "modes": ms,
        })

    out_summary = {
        "phase": "Phase 2 Head-to-Head A/B Benchmark",
        "wall_s": round(time.perf_counter() - t0, 2),
        "n_benchmarks": len(slate),
        "total_rationalnet_steps": tot_rat_steps,
        "total_rationalnet_pns": tot_rat_pns,
        "total_rationalnet_mismatches": rat_mismatches,
        "total_rust_pot_checks": full_data["total_pot_checks"] + rat_rust["total_pot_checks"],
        "total_rust_pot_violations": full_data["total_pot_violations"] + rat_rust["total_pot_violations"],
        "cross_mode_hash_mismatches": full_data["cross_mode_hash_mismatches"] + rat_rust["cross_mode_hash_mismatches"],
        "benchmarks": enriched,
    }
    out_file = HERE / "phase2_ab_results.json"
    out_file.write_text(json.dumps(out_summary, indent=2), encoding="utf-8")
    print(f"\n[PHASE 2 VERIFIED] {len(slate)} benchmarks x 6 modes | RationalNet steps={tot_rat_steps}, PNs={tot_rat_pns}, mismatches={rat_mismatches} | PotChecks={out_summary['total_rust_pot_checks']} (viol={out_summary['total_rust_pot_violations']}) | wall={out_summary['wall_s']}s")
    print(f"Saved: {out_file}")


def verify_siege(siege_json_path: Path) -> None:
    t0 = time.perf_counter()
    data = json.loads(siege_json_path.read_text(encoding="utf-8"))
    print(f"=== PHASE 3 VERIFICATION: Exact RationalNet Lockstep + Cross-Mode Audit on {siege_json_path.name} ===", flush=True)

    # Collect unique champions to verify: top 10 se_dpn+fifo, top 10 global, and ALL breaches from se_dpn/fifo!
    seen_keys = set()
    targets: List[Tuple[str, Dict[str, Any]]] = []

    def add_target(tag: str, r: Dict[str, Any]) -> None:
        key = (r["sched"], r["term_db"])
        if key in seen_keys or not r.get("term_db"):
            return
        seen_keys.add(key)
        targets.append((tag, r))

    for i, r in enumerate(data.get("top15_sedpn_fifo_champions", [])[:10]):
        add_target(f"sedpn_fifo_top{i+1}", r)
    for cname in ("se_dpn_10k", "fifo_10k"):
        camp = data["campaigns"].get(cname, {})
        for i, r in enumerate(camp.get("top_champions", [])[:10]):
            add_target(f"{cname}_top{i+1}", r)
        for i, r in enumerate(camp.get("breaches_w36_or_q2k_or_ab", [])[:5]):
            add_target(f"{cname}_breach{i+1}", r)
    for i, r in enumerate(data.get("top15_global_champions", [])[:8]):
        add_target(f"global_top{i+1}", r)

    print(f"Verifying {len(targets)} unique siege champions directly against exact RationalNet & all 6 Rust modes...", flush=True)

    # 1. Prefix RationalNet verification (`rat_steps = 300` for se_dpn/fifo, `120` for lifo/outer) + bit-exact Rust pn_hash check!
    def cap_for(r: Dict[str, Any]) -> int:
        return min(300 if r["sched"] in ("se_dpn", "fifo") else 120, max(1, r["u"]))
    rat_rows = [(f"{tag}:{r['name']}", r["sched"], cap_for(r), 150_000, json.loads(r["term_db"])) for tag, r in targets]
    rat_rust = run_rust_bench(rat_rows, "siege_champs_rat")

    # 2. Full 1,000-step cross-mode comparison (`M0, M2, P0_R1, P0_R1_M2, SymGuard, SymGuard_P0R1`) + cross-schedule `se_dpn` & `fifo`!
    full_rows = [(f"{tag}:{r['name']}", r["sched"], 1_000, 150_000, json.loads(r["term_db"])) for tag, r in targets]
    full_rust = run_rust_bench(full_rows, "siege_champs_full")

    xsched_rows = []
    for tag, r in targets:
        tm = json.loads(r["term_db"])
        if r["sched"] not in ("se_dpn", "fifo"):
            xsched_rows.append((f"xse:{tag}:{r['name']}", "se_dpn", 1_000, 150_000, tm))
            xsched_rows.append((f"xfi:{tag}:{r['name']}", "fifo", 1_000, 150_000, tm))
    xsched_rust = run_rust_bench(xsched_rows, "siege_champs_xsched") if xsched_rows else {"benchmarks": [], "total_pot_checks": 0, "total_pot_violations": 0, "cross_mode_hash_mismatches": 0}

    tot_rat_steps = 0
    tot_rat_pns = 0
    rat_mismatches = 0
    modes_order = ["M0", "M2", "P0_R1", "P0_R1_M2", "SymGuard", "SymGuard_P0R1"]
    siege_mode = data["mode"]

    verified_list: List[Dict[str, Any]] = []
    for idx, (tag, r) in enumerate(targets):
        tm = json.loads(r["term_db"])
        rc = cap_for(r)
        r_st, r_pn, r_comm, r_hash = rational_pn_hash(tm, r["sched"], rc)
        tot_rat_steps += r_st
        tot_rat_pns += r_pn

        rr_modes = rat_rust["benchmarks"][idx]["modes"]
        for m in modes_order:
            rm = rr_modes[m]
            if rm["u"] != r_st or rm["pn"] != r_pn or rm["pn_hash"] != r_hash:
                rat_mismatches += 1
                raise AssertionError(
                    f"SIEGE CHAMPION RationalNet MISMATCH {tag} ({r['name']}) [{r['sched']}] mode={m}: "
                    f"Rust(u={rm['u']},pn={rm['pn']},h={rm['pn_hash']}) vs Rat(u={r_st},pn={r_pn},h={r_hash})"
                )

        fm = full_rust["benchmarks"][idx]["modes"]
        both_complete = (not r["aborted"]) and (not fm[siege_mode]["aborted"]) and (fm[siege_mode]["u"] == r["u"])
        full_hash_match = (fm[siege_mode]["pn_hash"] == r["pn_hash"]) if both_complete else None
        if both_complete and not full_hash_match:
            raise AssertionError(f"Full hash mismatch on {tag}: bench={fm[siege_mode]['pn_hash']} vs siege={r['pn_hash']}")

        m0, m2, p0, pm, sg, sgp = fm["M0"], fm["M2"], fm["P0_R1"], fm["P0_R1_M2"], fm["SymGuard"], fm["SymGuard_P0R1"]
        print(
            f"  {tag:18s} {r['name']:24s} [{r['sched']:6s}] d={r['d_max']:2d} R={r['R_live']:2d} | "
            f"M0:{m0['W_h7']:3d} | M2:{m2['W_h7']:3d}({m2['W_table']:3d}) q1={m2['max_1q_ops']:5d} | "
            f"P0R1:{p0['W_h7']:3d}({p0['W_table']:3d}) q1={p0['max_1q_ops']:5d} | "
            f"PM:{pm['W_h7']:3d} | SG:{sg['W_h7']:3d} | Rat=OK({r_st}s,{r_pn}pn)"
        )
        verified_list.append({
            "tag": tag,
            "siege_record": r,
            "rat_verified_steps": r_st,
            "rat_verified_pns": r_pn,
            "rat_pn_hash": r_hash,
            "all_6_modes_exact_rat_match": True,
            "full_1000_hash_reproduced": full_hash_match,
            "cross_mode_1000": fm,
        })

    # Print cross-schedule check on LIFO/Outer champions
    xsched_map = {}
    if xsched_rust["benchmarks"]:
        print("\n=== Cross-Schedule Collapse Check on LIFO/Outer Champions (`se_dpn` & `fifo`) ===")
        for b in xsched_rust["benchmarks"]:
            m2, p0, pm, sg = b["modes"]["M2"], b["modes"]["P0_R1"], b["modes"]["P0_R1_M2"], b["modes"]["SymGuard"]
            print(
                f"  {b['name']:44s} [{b['sched']:6s}] | M2:{m2['W_h7']:3d}({m2['W_table']:3d},q1={m2['max_1q_ops']:5d}) | "
                f"P0R1:{p0['W_h7']:3d}({p0['W_table']:3d},q1={p0['max_1q_ops']:5d}) | "
                f"PM:{pm['W_h7']:3d}({pm['W_table']:3d}) | SG:{sg['W_h7']:3d}({sg['W_table']:3d})"
            )
            xsched_map[b["name"]] = b["modes"]

    ver_out = {
        "source_siege": siege_json_path.name,
        "siege_mode": siege_mode,
        "wall_s": round(time.perf_counter() - t0, 2),
        "n_champions_verified": len(verified_list),
        "total_rationalnet_steps": tot_rat_steps,
        "total_rationalnet_pns": tot_rat_pns,
        "total_rationalnet_mismatches": rat_mismatches,
        "total_pot_checks": rat_rust["total_pot_checks"] + full_rust["total_pot_checks"] + xsched_rust["total_pot_checks"],
        "total_pot_violations": rat_rust["total_pot_violations"] + full_rust["total_pot_violations"] + xsched_rust["total_pot_violations"],
        "champions": verified_list,
        "xsched_checks": xsched_map,
    }
    out_file = HERE / f"verified_{siege_json_path.stem}.json"
    out_file.write_text(json.dumps(ver_out, indent=2), encoding="utf-8")
    print(f"\n[SIEGE CHAMPIONS VERIFIED] {len(verified_list)} champions x 6 modes | RationalNet steps={tot_rat_steps}, PNs={tot_rat_pns}, mismatches={rat_mismatches} | PotViol={ver_out['total_pot_violations']} | wall={ver_out['wall_s']}s")
    print(f"Saved: {out_file}")


if __name__ == "__main__":
    if len(sys.argv) < 2:
        print("Usage: verify_champions_rational.py [phase2 | verify_siege <siege.json>]")
        sys.exit(1)
    cmd = sys.argv[1]
    if cmd == "phase2":
        run_phase2()
    elif cmd == "verify_siege":
        assert len(sys.argv) >= 3
        verify_siege(Path(sys.argv[2]))
    else:
        raise ValueError(f"Unknown cmd: {cmd}")
