#!/usr/bin/env python3
"""Full-horizon Rust Mode-2 cross-defense matrix across (fifo, se_fifo, se_cbv, se_dpn, lifo)."""
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
EXE = HERE / "safe_eager_fifo_crucible.exe"
data = json.loads((HERE / "boss1_crucible_results.json").read_text(encoding="utf-8"))

targets = {}
for r in data["battery_c_redteam_break_highway4"]["siege_runs"]:
    if r["name"] in (
        "ThueMorseComb_BF(k=8)",
        "FibComb_BF(k=9)",
        "BFLW_SignedComb_v1(k=7)",
        "SS_AltCasc(pow2p1_n6,s=6)",
        "TinyChurchMixed_v0(k8,s8)",
        "TinyChurchMixed_v1(k8,s8)",
        "OpenBox2Lam_v3(k=5)",
        "OpenBox2Lam_v3(k=6)",
        "LiftBand2_BlockedG_Casc(k=6)",
    ):
        targets[r["name"]] = (r["term_db"], max(r["u"], 950))
for r in data["battery_b_highway4_vs_68g1_breaches"]:
    if r["name"] in ("OpenBox2Lam_v1(k=8,s=8)", "OpenBox2Lam_v1(k=10,s=10)", "TinyChurchBF(k8,s8,w2,sc2)"):
        targets[r["name"]] = (r["term_db"], 1200)

rows = []
for nm, (tdb, ms) in targets.items():
    row = {"name": nm, "horizon": ms, "scheds": {}}
    parts = []
    for sc in ("fifo", "se_fifo", "se_cbv", "se_dpn", "lifo"):
        out = subprocess.check_output([str(EXE), "--verify", tdb, "2", sc, str(ms)], text=True)
        m = json.loads(out.strip())
        row["scheds"][sc] = {
            "STR": m["D_strahler_1Q"],
            "pn_STR": m["pn_strahler"],
            "1Q": m["max_1q_gate_miss"],
            "pn_1Q": m["max_1q_pn_miss"],
            "W": m["W_table"],
            "u": m["u"],
            "comm": m["comm"],
        }
        parts.append(f"{sc}:S={m['D_strahler_1Q']}/Q={m['max_1q_pn_miss']}/W={m['W_table']}")
    rows.append(row)
    print(f"{nm:28s} | " + " | ".join(parts), flush=True)

data["full_horizon_cross_defense_matrix"] = rows
(HERE / "boss1_crucible_results.json").write_text(json.dumps(data, indent=2), encoding="utf-8")
print("Updated boss1_crucible_results.json!")
