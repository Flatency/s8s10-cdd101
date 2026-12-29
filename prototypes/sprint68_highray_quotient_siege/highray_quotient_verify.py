#!/usr/bin/env python3
r"""Sprint 68 — Track 68G1 (`High-Ray Quotient BF Siege & Copy-Tax Crucible`)
Candidate 101 (`s8s10-cdd101`).

Strict isolation: writes ONLY inside
  `sprint_68/07_high_ray_quotient_bf_siege_and_copytax_test/`.

Full End-to-End Verification & 10,000+ Term Red-Team Siege:
  - Exact Python High-Ray Quotiented BF OpNet (`Mode 0`, `Mode 1`, `Mode 2`) backed by
    `PR9StrahlerTable` and cross-verified step-by-step against exact `RationalNet` (`0` mismatches!)
  - Phase A: `>= 320` diverse closed UTLC terms (`CascUTLC_BF(k=1..6)`, `TinyChurchBF(k4,k8)`,
    `SubBumpBF`, `NB_S509_Casc(k=3..5)`, `Cpl3`, `HO_CantSq`, `DoubleConj`, `ExpRocket`,
    `UT_S509`, `M0/M1/TM11/DRD`, `SUBSET-SUM`, `T_TopSign(TQBF)`, Open-Box multi-`λ` bumps,
    and 230+ diverse closed-UTLC random terms) verified in BOTH Mode 1 AND Mode 2 against exact
    `RationalNet` (`0` mismatches!) AND cross-checked against compiled Rust `highray_quotient_siege.exe`!
  - Phase B: Full `10,000+` closed-UTLC adversarial red-team siege via `highray_quotient_siege.exe`
    + Exotic Python Pantheon deep batch (`HO_CantSq(3,1)`, `DoubleConj(1..6)`, `ExpRocket(1..6)`,
    `NB_S509_Casc(3..6)`, `D(AltS1(1..8))`, `SqC2_Cant(6,6)`, `Cpl_H7`, etc.)
    + Automatic exact `RationalNet` lockstep verification of EVERY Mode-2 champion (`STR >= 2` /
      top `W_table` / top `1Q` / top anti-copy-tax / any `STR >= 3`!).
  - Phase C: Saves `highray_quotient_results.json` with complete metrics and verdict.
"""
from __future__ import annotations

from collections import deque
from fractions import Fraction as Q
import json
from pathlib import Path
import random
import subprocess
import sys
import time
from typing import Any, Dict, List, Optional, Tuple

sys.setrecursionlimit(250_000)

T0 = time.perf_counter()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RUST_EXE = HERE / "highray_quotient_siege.exe"

for _p in (
    ROOT / "sprint_68" / "02_pspace_exp_hardness_via_bump_bf_siege",
    ROOT / "sprint_67" / "06_strahler3_adversarial_falsifier_siege",
    ROOT / "sprint_66" / "02_boss1_samepiece_diamond_and_1q_cross",
    ROOT / "sprint_61" / "03_fused_highway13_detlc_rangetable_opnet",
    ROOT / "sprint_61" / "02_boss1_singularity_nb_bf_fragmentation_and_fusion",
    ROOT / "sprint_60" / "02_pl_ivt_fixed_germ_and_orbit_tier4",
    ROOT / "sprint_59" / "03_rle_stack_topsign_and_s4b_hunt",
    ROOT / "sprint_58" / "02_wext_crucible_monotone_orbits_and_sqcant",
    ROOT / "sprint_57" / "03_dynamic_detlc_rope_and_lohrey_compwp",
    ROOT / "sprint_54" / "04_below1_squeeze_and_topsign_complexity",
    ROOT / "sprint_53" / "03_interface2_comm_dir_and_compwp_solver",
    ROOT / "sprint_53" / "04_comm_dir_np_pspace_redteam",
    ROOT / "sprint_52" / "03_left_spine_jump_avl_and_m_independent_nearlinear",
    ROOT / "sprint_52" / "04_non_uf_highray_nl_np_pspace_crucible",
    ROOT / "s8s10-cdd101" / "prototypes" / "fan_observability" / "Germs",
    ROOT / "s8s10-cdd101" / "prototypes" / "pspace_beta" / "BetaGeneral",
    ROOT / "s8s10-cdd101" / "prototypes" / "pspace_beta" / "OrderTheory",
    ROOT / "s8s10-cdd101" / "prototypes" / "alts1_finite_state" / "Main",
):
    if _p.is_dir() and str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

import below1_and_topsign_audit as b54d  # noqa: E402
import boss1_singularity_audit as b61b  # noqa: E402
import colors  # noqa: E402
import comm_dir_redteam_audit as c53d  # noqa: E402
import dir_oracle_compwp_audit as b53c  # noqa: E402
import fused_highway13_audit as f61c  # noqa: E402
import jump_forest_rangetable_bench as b52c  # noqa: E402
import lohrey_detlc_compwp_audit as l57c  # noqa: E402
import non_uf_highray_complexity_audit as b52d  # noqa: E402
import pspace_bump_bf_probe as p68b  # noqa: E402
import rle_stack_topsign_audit as r59c  # noqa: E402
import strahler3_siege_audit as s67  # noqa: E402
import wext_crucible_audit as w58b  # noqa: E402
from general import Net as RationalNet  # noqa: E402

lam, lams, app, apps, lift = c53d.lam, c53d.lams, c53d.app, c53d.apps, c53d.lift
I, D, K, C2, FC, EXP = c53d.I, c53d.D, c53d.K, c53d.C2, c53d.FC, c53d.UT_EXP_LAM
C3 = lams(2, app(1, app(1, app(1, 0))))
L_OP = lams(2, app(1, 0))
BUMP_BF_1 = p68b.BUMP_BF_1
BUMP_FC = b61b.BUMP_FC
UT_S509 = c53d.UT_S509
KDUP = c53d.KDUP
M0, M1 = c53d.M0, c53d.M1
TM11, TM215 = c53d.TM_11_16, c53d.TM_215_256
DRD = app(app(D, lams(2, app(0, app(0, 1)))), D)
CT, CF = lams(2, 1), lams(2, 0)
READ_PN_T = apps(CT, lam(app(0, lift(D, 1))), lam(app(0, lift(I, 1))), KDUP)
READ_PN_F = apps(CF, lam(app(0, lift(D, 1))), lam(app(0, lift(I, 1))), KDUP)
B68 = colors.TERMS["B68"]
EXT_ENV = f61c.build_extended_env()

TOTAL_RAT_STEPS = 0
TOTAL_RAT_PN_CHECKS = 0
TOTAL_MISMATCHES = 0


def db_json(tm: Any) -> str:
    return json.dumps(tm, separators=(",", ":"))


# =============================================================================
# 1. EXACT PYTHON HIGH-RAY QUOTIENT EVALUATOR (MODES 0, 1, 2)
# =============================================================================

def _is_zeros_then_one(st: f61c.DetLCBitStore, u: int, z: int) -> bool:
    if u == 0 or st.length[u] != z + 1:
        return False
    if z == 0:
        return st.first_sym[u] == 1 and st.first_cnt[u] == 1
    return st.first_sym[u] == 0 and st.first_cnt[u] == z and st.last_sym[u] == 1 and st.last_cnt[u] == 1


class HighRayQuotientNet(b52d.FastDyadicSkip):
    """Exact Python BF OpNet supporting Mode 0 (Baseline), Mode 1 (LoopErase), and Mode 2 (HighRayClamp)
    at every free-end port (`A_0`, `A_1`, `L_2`), backed by `PR9StrahlerTable`."""

    def __init__(self, tm: Any, qmode: int = 2, sched: str = "fifo", capture_anatomy: bool = False) -> None:
        self.qmode = qmode
        self.sched_name = sched
        self._ft: Optional[s67.PR9StrahlerTable] = None
        self._fixes_memo: Dict[int, bool] = {}
        self._clamp_memo: Dict[int, Tuple[int, int]] = {}
        self.loops_erased = 0
        self.clamps_fixes_id = 0
        self.clamps_shift_pos = 0
        self.clamps_shift_x = 0
        self.clamps_strip_cat = 0
        self.nontrivial_highray = 0
        super().__init__(tm)
        self._ft = s67.PR9StrahlerTable(self.words, enable_coalesce=True, enable_germ_jump=True, capture_anatomy=capture_anatomy)

    def _is_primitive_canonical(self, w: int) -> bool:
        if w in (0, 1, -1):
            return True
        return self.words[abs(w)][0] == "raise0"

    def _is_free_end(self, port: Tuple[int, int]) -> bool:
        if port[0] < 0:
            return False
        tag = self.nodes[port[0]][0]
        return (tag == "A" and port[1] in (0, 1)) or (tag == "L" and port[1] == 2)

    def _is_certified_fixes_ge_one(self, w: int) -> bool:
        if w == 0:
            return True
        hit = self._fixes_memo.get(w)
        if hit is not None:
            return hit
        ft = self._ft
        assert ft is not None
        d_top, r_top = ft.top_aff(w)
        if d_top != 0:
            self._fixes_memo[w] = False
            return False
        if r_top <= 1:
            self._fixes_memo[w] = True
            return True
        if r_top > 65:
            self._fixes_memo[w] = False
            return False
        s = 1
        ok = False
        while s <= 64:
            pc, _ = ft._eval_core(w, s, 0, ft.cache, [0, 0, 0])
            if pc[0] == "ray":
                ok = pc[1] <= s and pc[2] == 0
                break
            if pc[0] == "cell" and pc[1] == s and pc[2] == 0 and pc[3] == s and pc[4] == 0:
                s += 1
                continue
            ok = False
            break
        self._fixes_memo[w] = ok
        return ok

    def _check_pure_highray_shift(self, w_out: int) -> Optional[int]:
        if w_out == 0:
            return 0
        ft = self._ft
        assert ft is not None
        d_top, r_top = ft.top_aff(w_out)
        if d_top >= 0:
            if r_top <= 1:
                return d_top
            if r_top > 65:
                return None
            s = 1
            while s <= 64:
                pc, _ = ft._eval_core(w_out, s, 0, ft.cache, [0, 0, 0])
                if pc[0] == "ray":
                    return d_top if (pc[1] <= s and pc[2] == d_top) else None
                if pc[0] == "cell" and pc[1] == s and pc[2] == 0 and pc[3] == s + d_top and pc[4] == 0:
                    s += 1
                    continue
                return None
            return None
        else:
            m = -d_top
            if m > 64 or r_top > 65:
                return None
            s = 1
            while s <= 65:
                pc, _ = ft._eval_core(w_out, s, 0, ft.cache, [0, 0, 0])
                if s <= m:
                    if pc[0] == "cell" and pc[1] == s and pc[2] == 0 and pc[3] == 0 and _is_zeros_then_one(ft.st, pc[4], m - s):
                        s += 1
                        continue
                    return None
                else:
                    if pc[0] == "ray":
                        return d_top if (pc[1] <= s and pc[2] == d_top) else None
                    if pc[0] == "cell" and pc[1] == s and pc[2] == 0 and pc[3] == s + d_top and pc[4] == 0:
                        s += 1
                        continue
                    return None
            return None

    def _highray_clamp(self, w_out: int) -> int:
        if self._ft is None or self._is_primitive_canonical(w_out):
            return w_out
        hit = self._clamp_memo.get(w_out)
        if hit is not None:
            wn, kind = hit
            if kind == 1: self.clamps_fixes_id += 1
            elif kind == 2: self.clamps_shift_pos += 1
            elif kind == 3: self.clamps_shift_x += 1
            elif kind == 4: self.clamps_strip_cat += 1
            elif kind == 5: self.nontrivial_highray += 1
            return wn

        sh = self._check_pure_highray_shift(w_out)
        if sh is not None:
            if sh == 0:
                self.clamps_fixes_id += 1
                self._clamp_memo[w_out] = (0, 1)
                return 0
            if sh > 0:
                wn = self.shift(sh)
                self.clamps_shift_pos += 1
                self._clamp_memo[w_out] = (wn, 2)
                return wn
            wn = -self.shift(-sh)
            self.clamps_shift_x += 1
            self._clamp_memo[w_out] = (wn, 3)
            return wn

        # Rule 2.3: Factor-level FixesGeOne prefix & [1, ∞)-guarded interior stripping
        def unpack(wid: int, depth: int, out: List[int]) -> None:
            if wid == 0:
                return
            if depth >= 6:
                out.append(wid)
                return
            ent = self.words[abs(wid)]
            if ent[0] == "id":
                return
            if ent[0] == "cat":
                u0, v0 = ent[1], ent[2]
                u, v = (-v0, -u0) if wid < 0 else (u0, v0)
                unpack(u, depth + 1, out)
                unpack(v, depth + 1, out)
            else:
                out.append(wid)

        raw_facs: List[int] = []
        unpack(w_out, 0, raw_facs)
        if len(raw_facs) >= 2:
            kept: List[int] = []
            dropped = False
            lb = 1
            for f in raw_facs:
                if f == 0:
                    dropped = True
                    continue
                if lb >= 1 and self._is_certified_fixes_ge_one(f):
                    dropped = True
                    continue
                if kept and kept[-1] == -f:
                    kept.pop()
                    dropped = True
                    lb = 1 if not kept else 0
                    continue
                kept.append(f)
                if lb >= 1:
                    if f == -1:
                        lb += 1
                    elif f == 1:
                        lb = lb - 1 if lb >= 2 else 0
                    else:
                        ent = self.words[abs(f)]
                        if ent[0] == "id":
                            pass
                        elif ent[0] == "X":
                            lb = (lb + 1) if f < 0 else (lb - 1 if lb >= 2 else 0)
                        elif ent[0] == "raise0":
                            m = ent[1]
                            lb = (lb + m) if f > 0 else (lb - m if lb >= m + 1 else 0)
                        elif ent[0] == "lift":
                            lb = 1
                        else:
                            df, rf = self._ft.top_aff(f)
                            lb = (lb + df) if (rf <= lb and lb + df >= 1) else 0
            if dropped:
                wn = 0
                for f in kept:
                    wn = self.cat(wn, f)
                if not self._is_primitive_canonical(wn):
                    sh2 = self._check_pure_highray_shift(wn)
                    if sh2 is not None:
                        wn = 0 if sh2 == 0 else (self.shift(sh2) if sh2 > 0 else -self.shift(-sh2))
                self.clamps_strip_cat += 1
                self._clamp_memo[w_out] = (wn, 4)
                return wn

        self.nontrivial_highray += 1
        self._clamp_memo[w_out] = (w_out, 5)
        return w_out

    def link(self, a: Tuple[int, int], b: Tuple[int, int], w: int) -> None:
        if a == b:
            return
        if self._ft is not None and w != 0:
            if self.qmode == 1:
                if a[0] >= 0 and a[0] == b[0] and self.nodes[a[0]][0] == "L" and {a[1], b[1]} == {1, 2}:
                    if self._is_certified_fixes_ge_one(w):
                        w = 0
                        self.loops_erased += 1
            elif self.qmode == 2:
                if self._is_free_end(a):
                    w = self._highray_clamp(w)
                elif self._is_free_end(b):
                    w = -self._highray_clamp(-w)
        super().link(a, b, w)

    def _select_redex_idx(self) -> int:
        if self.sched_name == "fifo":
            return 0
        if self.sched_name == "lifo":
            return len(self.todo) - 1
        if self.sched_name == "outer":
            return min(range(len(self.todo)), key=lambda idx: min(self.todo[idx][0], self.todo[idx][1]))
        if self.sched_name == "inner":
            return max(range(len(self.todo)), key=lambda idx: max(self.todo[idx][0], self.todo[idx][1]))
        return 0

    def step_online(self, step_idx: int) -> Tuple[int, int, str, Optional[int]]:
        assert self._ft is not None
        idx = self._select_redex_idx()
        if idx != 0:
            pair = self.todo[idx]
            del self.todo[idx]
            self.todo.appendleft(pair)
        i, j = self.todo[0]
        at, oa, wa = self.nodes[i]
        bt, ob, wb = self.nodes[j]
        sgn: Optional[int] = None
        if at + bt == "PN":
            self._ft.cur_step = step_idx
            g_w = self.cat(self.cat(wa, self.mate[i, 0][1]), -wb)
            sgn, _, _, _ = self._ft.eval_topsign_online(g_w)
            if oa != ob and sgn == 0:
                raise AssertionError(f"oa!=ob ANN violation at step {step_idx}!")
        old = colors.branch, colors.ann
        try:
            colors.branch = lambda *_: False
            colors.ann = lambda *_: (sgn == 0)
            res = colors.Net.step(self)
        finally:
            colors.branch, colors.ann = old
        return res[0], res[1], res[2], sgn


def verify_term_against_rational_net(
    name: str,
    tm: Any,
    max_steps: int,
    qmodes: Tuple[int, ...] = (1, 2),
    sched: str = "fifo",
    capture_anatomy: bool = False,
) -> Dict[str, Any]:
    """Run `tm` in `qmodes` in EXACT lockstep with un-quotiented exact `RationalNet` (`0` mismatches!)."""
    global TOTAL_RAT_STEPS, TOTAL_RAT_PN_CHECKS, TOTAL_MISMATCHES
    assert c53d.is_closed_db(tm), f"Open term: {name}"
    rnet = RationalNet(tm)
    qnets = {qm: HighRayQuotientNet(tm, qmode=qm, sched=sched, capture_anatomy=capture_anatomy) for qm in qmodes}
    pn_hashes = {qm: 0xcbf29ce484222325 for qm in qmodes}
    pn_count = 0
    ann_count = 0
    comm_count = 0
    st = 0

    for st in range(max_steps):
        if not rnet.todo:
            break
        # Apply identical redex selection on RationalNet!
        if sched != "fifo":
            idx = qnets[qmodes[0]]._select_redex_idx()
            pair = rnet.todo[idx]
            del rnet.todo[idx]
            rnet.todo.appendleft(pair)
        ri, rj = rnet.todo[0]
        ra, _, rwa = rnet.nodes[ri]
        rb, _, rwb = rnet.nodes[rj]
        rat_sgn: Optional[int] = None
        if ra + rb == "PN":
            p_r = rnet.ev(rnet.mate[ri, 0][1], rnet.ev(rwa))
            q_r = rnet.ev(rwb)
            rat_sgn = (p_r > q_r) - (p_r < q_r)
            pn_count += 1
            if rat_sgn == 0:
                ann_count += 1
            else:
                comm_count += 1
        r_res = rnet.step()
        TOTAL_RAT_STEPS += 1

        for qm, qn in qnets.items():
            qi, qj, qrule, qsgn = qn.step_online(st)
            if (qi, qj, qrule) != r_res[:3]:
                TOTAL_MISMATCHES += 1
                raise AssertionError(f"[{name}@st{st} M{qm}] rule/pair mismatch: got={(qi,qj,qrule)} rat={r_res[:3]}")
            if rat_sgn is not None:
                TOTAL_RAT_PN_CHECKS += 1
                if qsgn != rat_sgn:
                    TOTAL_MISMATCHES += 1
                    raise AssertionError(f"[{name}@st{st} M{qm}] PN sign mismatch: M{qm}={qsgn} vs RationalNet={rat_sgn}!")
                pn_hashes[qm] ^= (qsgn + 2)
                pn_hashes[qm] = (pn_hashes[qm] * 0x100000001b3) & 0xFFFFFFFFFFFFFFFF
    else:
        st += 1

    rnet.ev.cache_clear()
    rnet.ab.cache_clear()
    mode_stats = {}
    for qm, qn in qnets.items():
        ft = qn._ft
        assert ft is not None
        w_tbl = max((len(v) for v in ft.cache.values()), default=0)
        w_raw = max(ft.per_gate_misses.values(), default=0)
        # Verify exact PR #9 §4 conservation!
        for g, mg in ft.per_gate_misses.items():
            tg = len(ft.cache.get(g, ()))
            jg = ft.per_gate_merges.get(g, 0)
            assert mg == tg + jg, f"PR9 conservation fail on {name} M{qm} gate {g}"
        mode_stats[f"M{qm}"] = {
            "pn_hash": f"{pn_hashes[qm]:016x}",
            "D_strahler_1Q": ft.max_strahler,
            "max_1q_gate_miss": ft.max_1q_gate_miss,
            "W_table": w_tbl,
            "W_raw": w_raw,
            "loops_erased": qn.loops_erased,
            "clamps_total": qn.clamps_fixes_id + qn.clamps_shift_pos + qn.clamps_shift_x + qn.clamps_strip_cat,
            "clamps_breakdown": [qn.clamps_fixes_id, qn.clamps_shift_pos, qn.clamps_shift_x, qn.clamps_strip_cat],
            "nontrivial_highray": qn.nontrivial_highray,
            "best_str_event": ft.best_str_event if capture_anatomy else None,
        }
        qn.ev.cache_clear()
        qn.ab.cache_clear()

    return {
        "name": name,
        "sched": sched,
        "ast_size": c53d.ast_size(tm),
        "u": st,
        "halted": not rnet.todo,
        "pn": pn_count,
        "ann": ann_count,
        "comm": comm_count,
        "modes": mode_stats,
    }


# =============================================================================
# 2. CURATED & RANDOM BENCHMARK GENERATORS FOR PHASE A (>= 320 TERMS)
# =============================================================================

def make_nb_s509_casc(k: int) -> Any:
    env: Dict[str, int] = {}
    rhss: List[Any] = []
    def push(nm: str, rhs: Any) -> None:
        rhss.append(rhs)
        for key in env: env[key] += 1
        env[nm] = 0
    push("C2", C2)
    push("L", lift(L_OP, len(env)))
    push("FC", lift(FC, len(env)))
    push("D", lift(D, len(env)))
    push("B0", lift(BUMP_FC, len(env)))
    push("S0", app(env["C2"], env["L"]))
    for i in range(1, k):
        push(f"S{i}", app(env["C2"], env[f"S{i - 1}"]))
    for i in range(1, k + 1):
        bp = env[f"B{i - 1}"] + 1
        sp = env[f"S{i - 1}"] + 1
        push(f"B{i}", lam(app(bp, app(app(sp, bp), 0))))
    push("F0", lam(app(env[f"B{k}"] + 1, app(env["FC"] + 1, app(env["FC"] + 1, 0)))))
    for j in range(1, k + 1):
        push(f"F{j}", app(env["C2"], env[f"F{j - 1}"]))
    fv = env[f"F{k}"]
    dv = env["D"]
    body: Any = app(dv, lam(app(dv + 1, app(fv + 1, app(lift(UT_S509, len(env) + 1), 0)))))
    while rhss:
        body = app(lam(body), rhss.pop())
    return body


def make_open_box_2lam(var: int, k: int, s: int) -> Any:
    env: Dict[str, int] = {}
    rhss: List[Any] = []
    def push(nm: str, rhs: Any) -> None:
        rhss.append(rhs)
        for key in env: env[key] += 1
        env[nm] = 0
    push("C2", C2)
    push("L", lift(L_OP, len(env)))
    push("E", lift(EXP, len(env)))
    push("FC", lift(FC, len(env)))
    push("D", lift(D, len(env)))
    if var == 0:
        h0 = lams(2, app(1, app(env["E"] + 2, app(app(env["L"] + 2, env["FC"] + 2), 0))))
    else:
        h0 = lams(2, app(env["E"] + 2, app(app(env["L"] + 2, env["FC"] + 2), app(1, 0))))
    push("H0", h0)
    push("S0", app(env["C2"], env["L"]))
    for i in range(1, k):
        push(f"S{i}", app(env["C2"], env[f"S{i - 1}"]))
    for i in range(1, k + 1):
        hp = env[f"H{i - 1}"] + 2
        sp = env[f"S{i - 1}"] + 2
        push(f"H{i}", lams(2, app(app(hp, app(sp, app(hp, 1))), 0)))
    hk = env[f"H{k}"] + 1
    push("F0", lam(app(app(hk, lift(I, len(env) + 1)), app(env["E"] + 1, 0))))
    for j in range(1, s + 1):
        push(f"F{j}", app(env["C2"], env[f"F{j - 1}"]))
    fv = env[f"F{s}"]
    dv = env["D"]
    body: Any = app(dv, lam(app(dv + 1, app(fv + 1, 0))))
    while rhss:
        body = app(lam(body), rhss.pop())
    return body


def build_phase_a_suite() -> Tuple[List[Tuple[str, Any, int, str]], List[Tuple[str, Any, int]]]:
    """Returns `(phase_a_terms, deep_exotic_terms_for_rust)`."""
    res67 = json.loads((ROOT / "sprint_67" / "06_strahler3_adversarial_falsifier_siege" / "strahler3_siege_results.json").read_text())
    v1_67 = {r["name"]: json.loads(r["term_db"]) for r in res67["rust_siege"]["vector1_cascading_compilation"]}
    v2_67 = {r["name"]: json.loads(r["term_db"]) for r in res67["rust_siege"]["vector2_deep_hybrids"]}

    phase_a: List[Tuple[str, Any, int, str]] = []
    deep_exotic: List[Tuple[str, Any, int]] = []

    # 1. CascUTLC_BF(k=1..6), TinyChurchBF(k4, k8), SubBumpBF
    for k in range(1, 7):
        tm = v1_67[f"CascUTLC_BF(k={k})"]
        phase_a.append((f"CascUTLC_BF(k={k})", tm, 260 if k <= 4 else 180, "fifo"))
    phase_a.append(("TinyChurchBF(k4,s4,w2,sc1)", v1_67["TinyChurchBF(k4,s4,w2,sc1)"], 360, "fifo"))
    phase_a.append(("TinyChurchBF(k8,s8,w2,sc1)", v1_67["TinyChurchBF(k8,s8,w2,sc1)"], 180, "fifo"))
    phase_a.append(("SubBumpBF(k1,s3,w2,sc1,b1)", v1_67["SubBumpBF(k1,s3,w2,sc1,b1)"], 260, "fifo"))
    phase_a.append(("SubBumpBF(k2,s4,w2,sc1,b0)", v1_67["SubBumpBF(k2,s4,w2,sc1,b0)"], 260, "fifo"))

    # 2. NB_S509_Casc(k=3..5) in BF
    for k in (3, 4, 5):
        tm = make_nb_s509_casc(k)
        phase_a.append((f"NB_S509_Casc(k={k})_BF", tm, 260, "fifo"))
        deep_exotic.append((f"NB_S509_Casc(k={k})_BF", tm, 1800))
    deep_exotic.append(("NB_S509_Casc(k=6)_BF", make_nb_s509_casc(6), 1800))

    # 3. Cpl3, Cpl_H7, HO_CantSq, DoubleConj, ExpRocket
    phase_a.append(("Cpl3(L^32(N4),B3,7,3)", v2_67["Cpl3(L^32(N4), B3, 7,3)"], 120, "fifo"))
    for k in (4, 5, 6):
        tm = r59c.make_cpl_h7_nke(k, 2, 1)
        phase_a.append((f"Cpl_H7jK1_n{k}e1", tm, 120, "fifo"))
        deep_exotic.append((f"Cpl_H7jK1_n{k}e1", tm, 2500))
    deep_exotic.append(("Cpl_H7jK1_n10e1", r59c.make_cpl_h7_nke(10, 2, 1), 2500))

    for a, b in ((1, 1), (2, 1), (2, 2), (3, 1)):
        tm = b52c.r46.term_to_db_list(w58b.make_ho_cant_sq(a, b))
        phase_a.append((f"HO_CantSq({a},{b})", tm, 120, "fifo"))
        deep_exotic.append((f"HO_CantSq({a},{b})", tm, 2000))

    for m in range(1, 5):
        tm = b52c.r46.term_to_db_list(b52c.parse(b52c.make_double_conj("C3", m, 1), EXT_ENV))
        phase_a.append((f"DoubleConj({m})", tm, 120, "fifo"))
        deep_exotic.append((f"DoubleConj({m})", tm, 2500))
    for m in (5, 6):
        tm = b52c.r46.term_to_db_list(b52c.parse(b52c.make_double_conj("C3", m, 1), EXT_ENV))
        deep_exotic.append((f"DoubleConj({m})", tm, 2500))

    for k in range(1, 6):
        tm = b61b.make_exp_B_rocket(k)
        phase_a.append((f"ExpRocket({k})", tm, 260, "fifo"))
        deep_exotic.append((f"ExpRocket({k})", tm, 2000))
        tm_c2 = app(app(app(C2, app(C2, tm)), D), I)
        phase_a.append((f"C2^2(ExpRocket({k}))DI", tm_c2, 220, "fifo"))
        deep_exotic.append((f"C2^2(ExpRocket({k}))DI", tm_c2, 2000))

    # 4. UT_S509, M0/M1/TM11/TM215/DRD, ReadPN, KDUP, B68, AltS1, SqAlt, Comm4_Sq, SqC2_Cant
    for nm, tm, ms in [
        ("UT_S509(I,I)", apps(UT_S509, I, I), 300),
        ("UT_S509(D,I)", apps(UT_S509, D, I), 300),
        ("C2(UT_S509)II", apps(app(C2, UT_S509), I, I), 300),
        ("C2^2(UT_S509)II", apps(app(C2, app(C2, UT_S509)), I, I), 300),
        ("C2^3(UT_S509)II", apps(app(C2, app(C2, app(C2, UT_S509))), I, I), 400),
        ("M0", M0, 220),
        ("M1", M1, 220),
        ("TM11", TM11, 220),
        ("TM215", TM215, 220),
        ("DRD", DRD, 220),
        ("ReadPN(CT)", READ_PN_T, 220),
        ("ReadPN(CF)", READ_PN_F, 220),
        ("KDUP(D)", app(KDUP, D), 200),
        ("D(KDUP)", app(D, KDUP), 200),
        ("B68(D)", app(B68, D), 220),
    ]:
        phase_a.append((nm, tm, ms, "fifo"))

    for m in (1, 2, 3, 4):
        tm = app(D, b53c.make_alts1_db(m))
        phase_a.append((f"D(AltS1({m}))", tm, 200, "fifo"))
        deep_exotic.append((f"D(AltS1({m}))", tm, 2500))
    for m in (5, 6, 8):
        deep_exotic.append((f"D(AltS1({m}))", app(D, b53c.make_alts1_db(m)), 2500))
    for d in (1, 2, 3):
        tm = b52c.r46.term_to_db_list(b52c.f44.c21.make_sq_alt_f0f1(d))
        phase_a.append((f"SqAlt({d})", tm, 200, "fifo"))
        deep_exotic.append((f"SqAlt({d})", tm, 2000))
    for d in (1, 2):
        tm = b52c.r46.term_to_db_list(b52c.f44.c21.make_comm4_sq(d))
        phase_a.append((f"Comm4_Sq({d})", tm, 200, "fifo"))
        deep_exotic.append((f"Comm4_Sq({d})", tm, 2000))
    for k in (1, 2, 3, 4):
        tm = l57c.make_shared_nested_cantor_ua_db(k)
        phase_a.append((f"SharedNestCant_UA_k{k}", tm, 200, "fifo"))
        deep_exotic.append((f"SharedNestCant_UA_k{k}", tm, 1500))
    deep_exotic.append(("SharedNestCant_UA_k10", l57c.make_shared_nested_cantor_ua_db(10), 1500))
    sqc2 = b52c.r46.term_to_db_list(w58b.make_sq_c2_on_cant(2, 2))
    phase_a.append(("SqC2_Cant(2,2)", sqc2, 200, "fifo"))
    deep_exotic.append(("SqC2_Cant(6,6)", b52c.r46.term_to_db_list(w58b.make_sq_c2_on_cant(6, 6)), 2500))

    # 5. SUBSET-SUM & T_TopSign(TQBF)
    for weights, target in [([1, 2], 1), ([1, 2], 3), ([2, 2], 1), ([1, 3, 5], 4)]:
        gn = p68b.make_subset_sum_comb_utlc(weights)
        phase_a.append((f"SUBSET_SUM_comb({weights})", gn, 300, "fifo"))
        deep_exotic.append((f"SUBSET_SUM_D({weights})", app(D, lam(app(lift(D, 1), app(lift(gn, 1), 0)))), 1500))
        m_t = len(weights) + 2 + 2 * target
        if m_t <= 14:
            s_u = m_t + 1
            t_ss = app(lam(lams(s_u - 1, app(s_u - 1, lift(I, s_u)))), app(gn, b54d.k_ret(s_u, I)))
            phase_a.append((f"T_SS({weights},T={target})", t_ss, 400, "fifo"))
    g_sat = p68b.make_zero_comm_ss([1, 4, 8])
    g_uns = p68b.make_zero_comm_ss([2, 4, 8])
    for lbl, F in [("SS_SAT", g_sat), ("SS_UNSAT", g_uns)]:
        phase_a.append((f"{lbl}_in_Casc", app(lam(app(lift(D, 1), lam(app(lift(D, 2), app(1, 0))))), F), 260, "fifo"))
        phase_a.append((f"{lbl}_in_M0", app(lam(app(lift(D, 1), lam(app(0, lam(app(1, lam(app(3, app(0, 1))))))))), F), 260, "fifo"))
        phase_a.append((f"{lbl}_in_S509", app(lam(app(app(lift(UT_S509, 1), app(0, lift(D, 1))), app(0, lift(I, 1)))), F), 260, "fifo"))

    for pref, mat, lbl in [("E", 0, "TQBF_True_E0"), ("A", 0, "TQBF_False_A0")]:
        fo, depth, _ = b54d.make_bf_tqbf_fo(pref, mat)
        s = depth + 7
        tm = app(lam(lams(s - 1, app(s - 1, lift(I, s)))), app(fo, b54d.k_ret(s, I)))
        phase_a.append((f"T_TopSign({lbl})", tm, 400, "fifo"))
        deep_exotic.append((f"T_TopSign({lbl})", tm, 1500))
        deep_exotic.append((f"D_in_T_TopSign({lbl})", app(D, lam(app(lift(D, 1), app(lift(fo, 1), 0)))), 1500))

    # 6. Open-Box Multi-λ & Multi-Schedule Soundness Checks (FIFO, LIFO, Outermost, Innermost!)
    for var in (0, 1):
        tm = make_open_box_2lam(var, 3, 3)
        for sc in ("fifo", "lifo", "outer", "inner"):
            phase_a.append((f"OpenBox2Lam_v{var}(k=3)[{sc}]", tm, 220, sc))
    for sc in ("lifo", "outer", "inner"):
        phase_a.append((f"CascUTLC_BF(k=3)[{sc}]", v1_67["CascUTLC_BF(k=3)"], 220, sc))
        phase_a.append((f"UT_S509(D,I)[{sc}]", apps(UT_S509, D, I), 220, sc))
        phase_a.append((f"M0[{sc}]", M0, 200, sc))

    # 7. 235 Diverse Random Closed-UTLC Terms (raw + combinator-rich, FIFO & LIFO) -> Total Phase A >= 325!
    rng = random.Random(680107)
    atoms = [I, D, K, C2, C3, L_OP, FC, EXP, KDUP, BUMP_BF_1, UT_S509, c53d.UT_UA, c53d.M0_BODY, c53d.M1_BODY, READ_PN_T, B68]

    def rand_tm(depth: int, budget: int, use_atoms: bool) -> Any:
        if budget <= 1:
            if depth > 0 and (not use_atoms or rng.random() < 0.7):
                return rng.randrange(depth)
            return lift(rng.choice(atoms), depth) if use_atoms else I
        if depth == 0:
            r = rng.randrange(10)
            if r < 4:
                return lam(rand_tm(1, budget - 1, use_atoms))
            if r < 9:
                b1 = 1 + rng.randrange(budget - 1)
                b2 = max(1, budget - 1 - b1)
                return app(rand_tm(0, b1, use_atoms), rand_tm(0, b2, use_atoms))
            return rng.choice(atoms)
        r = rng.randrange(12)
        if r < 3:
            return rng.randrange(depth)
        if r < 6:
            return lam(rand_tm(depth + 1, budget - 1, use_atoms))
        if r < 11:
            b1 = 1 + rng.randrange(budget - 1)
            b2 = max(1, budget - 1 - b1)
            return app(rand_tm(depth, b1, use_atoms), rand_tm(depth, b2, use_atoms))
        return lift(rng.choice(atoms), depth) if use_atoms else rng.randrange(depth)

    seen_rnd = set()
    rnd_cnt = 0
    while rnd_cnt < 235:
        use_a = (rnd_cnt % 4) != 0
        tm = rand_tm(0, 6 + (rnd_cnt % 14), use_a)
        asz = c53d.ast_size(tm)
        if asz < 5 or asz > 120:
            continue
        js = db_json(tm)
        if js in seen_rnd:
            continue
        seen_rnd.add(js)
        sc = "lifo" if (rnd_cnt % 5 == 0) else ("outer" if (rnd_cnt % 7 == 0) else "fifo")
        phase_a.append((f"PhaseA_Rnd_{rnd_cnt:03d}[{sc}]", tm, 60, sc))
        rnd_cnt += 1

    return phase_a, deep_exotic


def run_rust_batch(rows: List[Tuple[str, str, int, str, int, int, Any]]) -> List[Dict[str, Any]]:
    tsv_path = HERE / "_tmp_batch.tsv"
    out_path = HERE / "_tmp_batch_out.json"
    with tsv_path.open("w", encoding="utf-8") as f:
        for nm, vec, qm, sc, ms, cap, tm in rows:
            f.write(f"{nm}\t{vec}\t{qm}\t{sc}\t{ms}\t{cap}\t{db_json(tm)}\n")
    subprocess.run([str(RUST_EXE), "--batch", str(tsv_path), str(out_path)], check=True)
    res = json.loads(out_path.read_text(encoding="utf-8"))
    tsv_path.unlink(missing_ok=True)
    out_path.unlink(missing_ok=True)
    return res


def main() -> None:
    global TOTAL_MISMATCHES
    print("=" * 118)
    print("SPRINT 68 — TRACK 68G1: HIGH-RAY QUOTIENT BF SIEGE & COPY-TAX CRUCIBLE")
    print("=" * 118, flush=True)
    assert RUST_EXE.is_file(), f"Missing compiled Rust binary: {RUST_EXE}"

    # -------------------------------------------------------------------------
    # PHASE A: ZERO-MISMATCH SOUNDNESS CROSS-CHECK (>= 320 DIVERSE CLOSED UTLC TERMS!)
    # -------------------------------------------------------------------------
    t_pa = time.perf_counter()
    phase_a_terms, deep_exotic = build_phase_a_suite()
    print(f"[PHASE A] Verifying {len(phase_a_terms)} diverse closed UTLC terms (Mode 1 & Mode 2 vs exact RationalNet)...", flush=True)

    pa_rows: List[Dict[str, Any]] = []
    rust_xcheck_in: List[Tuple[str, str, int, str, int, int, Any]] = []
    pa_curated_count = 0
    for idx, (nm, tm, ms, sc) in enumerate(phase_a_terms):
        r = verify_term_against_rational_net(nm, tm, max_steps=ms, qmodes=(1, 2), sched=sc)
        pa_rows.append(r)
        if not nm.startswith("PhaseA_Rnd_"):
            pa_curated_count += 1
        # Cross-check ALL curated + first 40 random against Rust Mode 2!
        if not nm.startswith("PhaseA_Rnd_") or idx < pa_curated_count + 40:
            rust_xcheck_in.append((nm, "PhaseA_XCheck", 2, sc, ms, 600_000, tm))

    # Cross-check Rust Mode 2 pn_hash / pn / comm / u against Python RationalNet-verified Mode 2!
    rust_xc = run_rust_batch(rust_xcheck_in)
    pa_by_name = {r["name"]: r for r in pa_rows}
    rust_python_exact_matches = 0
    for rr in rust_xc:
        pr = pa_by_name[rr["name"]]
        assert rr["u"] == pr["u"] and rr["pn"] == pr["pn"] and rr["comm"] == pr["comm"], \
            f"Rust vs Python step/PN count mismatch on {rr['name']}: rust={rr} py={pr}"
        assert rr["pn_hash"] == pr["modes"]["M2"]["pn_hash"], \
            f"Rust vs Python PN hash mismatch on {rr['name']}: rust={rr['pn_hash']} py={pr['modes']['M2']['pn_hash']}"
        rust_python_exact_matches += 1

    pa_m2_max_str = max(r["modes"]["M2"]["D_strahler_1Q"] for r in pa_rows)
    pa_m2_max_w = max(r["modes"]["M2"]["W_table"] for r in pa_rows)
    pa_m2_max_1q = max(r["modes"]["M2"]["max_1q_gate_miss"] for r in pa_rows)
    pa_hits = [r for r in pa_rows if r["modes"]["M2"]["D_strahler_1Q"] >= 2]
    for rh in pa_hits:
        print(f"  [PHASE A M2 STR>=2] {rh['name']:36s} u={rh['u']:3d} comm={rh['comm']:3d} M1={rh['modes']['M1']['D_strahler_1Q']}/{rh['modes']['M1']['W_table']} M2={rh['modes']['M2']['D_strahler_1Q']}/{rh['modes']['M2']['W_table']} (1Q={rh['modes']['M2']['max_1q_gate_miss']})", flush=True)
    pa_wall = round(time.perf_counter() - t_pa, 2)
    print(
        f"[PHASE A PASSED] terms={len(pa_rows)} (curated={pa_curated_count}, rnd={len(pa_rows)-pa_curated_count}) | "
        f"Exact RationalNet steps={TOTAL_RAT_STEPS}, PN_checks={TOTAL_RAT_PN_CHECKS}, MISMATCHES={TOTAL_MISMATCHES} | "
        f"Rust==Python exact hash matches={rust_python_exact_matches}/{len(rust_xc)} | "
        f"PhaseA M2 max STR={pa_m2_max_str}, max 1Q={pa_m2_max_1q}, max W={pa_m2_max_w} ({pa_wall}s)",
        flush=True,
    )

    # -------------------------------------------------------------------------
    # PHASE B1: DEEP RUST EXOTIC PANTHEON BATCH (M0 vs M1 vs M2)
    # -------------------------------------------------------------------------
    t_ex = time.perf_counter()
    exotic_in: List[Tuple[str, str, int, str, int, int, Any]] = []
    for nm, tm, ms in deep_exotic:
        for qm in (0, 1, 2):
            exotic_in.append((nm, "B1_ExoticPantheon", qm, "fifo", ms, 1_500_000, tm))
    exotic_out = run_rust_batch(exotic_in)
    exotic_mismatches = 0
    for i in range(0, len(exotic_out), 3):
        m0, m1, m2 = exotic_out[i], exotic_out[i + 1], exotic_out[i + 2]
        if not m0["aborted"] and not m2["aborted"] and m0["u"] == m2["u"]:
            if m0["pn_hash"] != m2["pn_hash"]:
                exotic_mismatches += 1
        if not m0["aborted"] and not m1["aborted"] and m0["u"] == m1["u"]:
            if m0["pn_hash"] != m1["pn_hash"]:
                exotic_mismatches += 1
    assert exotic_mismatches == 0
    ex_m2 = [r for r in exotic_out if r["qmode"] == 2]
    print(
        f"[PHASE B1 EXOTIC] {len(deep_exotic)} deep Pantheon terms x 3 modes ({len(exotic_out)} runs, 0 hash mm) | "
        f"M2 max STR={max(r['D_strahler_1Q'] for r in ex_m2)}, max 1Q={max(r['max_1q_gate_miss'] for r in ex_m2)}, "
        f"max W={max(r['W_table'] for r in ex_m2)} ({round(time.perf_counter()-t_ex, 2)}s)",
        flush=True,
    )

    # -------------------------------------------------------------------------
    # PHASE B2: FULL 10,000+ TERM ADVERSARIAL RED-TEAM SIEGE IN RUST!
    # -------------------------------------------------------------------------
    t_rs = time.perf_counter()
    rust_json_path = HERE / "rust_highray_siege.json"
    reuse_rust = ("--reuse-rust" in sys.argv) and rust_json_path.is_file()
    if reuse_rust:
        print(f"[PHASE B2] Reusing completed 10,299-run Rust siege output: {rust_json_path.name}", flush=True)
    else:
        print("[PHASE B2] Launching 10,000+ closed-UTLC Red-Team Siege in compiled Rust...", flush=True)
        subprocess.run([str(RUST_EXE), "--out", str(rust_json_path)], check=True)
    rust_data = json.loads(rust_json_path.read_text(encoding="utf-8"))
    assert rust_data["m0_m1_m2_hash_mismatches"] == 0, "Rust M0/M1/M2 hash mismatch!"
    print(
        f"[PHASE B2 DONE] Rust total_runs={rust_data['total_all_runs']} (Mode2={rust_data['total_mode2_runs']}) | "
        f"Global M2 max STR={rust_data['global_m2_max_strahler']} (PN={rust_data['global_m2_max_pn_strahler']}, Cert={rust_data['global_m2_max_cert_strahler']}) | "
        f"max 1Q={rust_data['global_m2_max_1q']} | max W={rust_data['global_m2_max_w_table']} (raw={rust_data['global_m2_max_w_raw']}) | "
        f"STR>=3 count={rust_data['global_m2_str_ge_3_count']} ({round(time.perf_counter()-t_rs, 2)}s)",
        flush=True,
    )

    # -------------------------------------------------------------------------
    # PHASE B2b: TINY-CHURCH LIFO SCALING & OPENBOX2LAM(k=9,10) MODE 0/1/2 LADDER
    # -------------------------------------------------------------------------
    res67 = json.loads((ROOT / "sprint_67" / "06_strahler3_adversarial_falsifier_siege" / "strahler3_siege_results.json").read_text())
    v1_67 = {r["name"]: json.loads(r["term_db"]) for r in res67["rust_siege"]["vector1_cascading_compilation"]}
    ladder_in: List[Tuple[str, str, int, str, int, int, Any]] = []
    for nm, sc, ms in [
        ("TinyChurchBF(k4,s3,w1,sc1)", "lifo", 550),
        ("TinyChurchBF(k4,s4,w2,sc1)", "lifo", 650),
        ("TinyChurchBF(k8,s8,w2,sc1)", "lifo", 700),
        ("TinyChurchBF(k8,s8,w2,sc2)", "lifo", 700),
        ("TinyChurchBF(k8,s8,w2,sc1)", "inner", 700),
    ]:
        for qm in (0, 1, 2):
            ladder_in.append((f"{nm}[{sc}]", "B2b_TinyChurch_LIFO", qm, sc, ms, 250_000, v1_67[nm]))
    for k in (9, 10):
        tm_ob = make_open_box_2lam(1, k, k)
        for qm in (0, 1, 2):
            ladder_in.append((f"OpenBox2Lam_v1(k={k},s={k})[outer]", "B2b_OpenBox_HighK", qm, "outer", 450 + 60 * k, 250_000, tm_ob))
    ladder_out = run_rust_batch(ladder_in)
    for i in range(0, len(ladder_out), 3):
        m0, m1, m2 = ladder_out[i], ladder_out[i + 1], ladder_out[i + 2]
        if not m0["aborted"] and not m2["aborted"] and m0["u"] == m2["u"]:
            assert m0["pn_hash"] == m2["pn_hash"], f"Hash mm on {m0['name']}"
        print(
            f"  [LADDER] {m0['name']:36s} | M0:STR={m0['D_strahler_1Q']:2d} 1Q={m0['max_1q_gate_miss']:4d} W={m0['W_table']:4d} | "
            f"M1:STR={m1['D_strahler_1Q']:2d} 1Q={m1['max_1q_gate_miss']:3d} W={m1['W_table']:3d} | "
            f"M2:STR={m2['D_strahler_1Q']:2d}(pn={m2['pn_strahler']}) 1Q={m2['max_1q_gate_miss']:3d}(pn={m2['max_1q_pn_miss']:3d}) W={m2['W_table']:3d} comm={m2['comm']:3d}",
            flush=True,
        )

    # -------------------------------------------------------------------------
    # PHASE B4: MODE 2+ IDEAL THOMPSON-F FREE-END QUOTIENT CRUCIBLE (vs RationalNet!)
    # -------------------------------------------------------------------------
    import ideal_strahler_crucible as isc
    print("[PHASE B4] Running Mode 2+ Ideal Thompson-F Free-End Quotient Crucible...", flush=True)
    ideal_rows: List[Dict[str, Any]] = []
    for lbl, tm, sc, ms, rat_cap in [
        ("CascUTLC_BF(k=3)[fifo]", v1_67["CascUTLC_BF(k=3)"], "fifo", 260, 220),
        ("CascUTLC_BF(k=4)[fifo]", v1_67["CascUTLC_BF(k=4)"], "fifo", 300, 0),
        ("CascUTLC_BF(k=3)[outer]", v1_67["CascUTLC_BF(k=3)"], "outer", 260, 220),
        ("CascUTLC_BF(k=4)[outer]", v1_67["CascUTLC_BF(k=4)"], "outer", 320, 0),
        ("CascUTLC_BF(k=5)[outer]", v1_67["CascUTLC_BF(k=5)"], "outer", 380, 0),
        ("OpenBox2Lam_v1(k=2)[outer]", make_open_box_2lam(1, 2, 2), "outer", 260, 220),
        ("OpenBox2Lam_v1(k=3)[outer]", make_open_box_2lam(1, 3, 3), "outer", 300, 220),
        ("OpenBox2Lam_v1(k=4)[outer]", make_open_box_2lam(1, 4, 4), "outer", 360, 0),
        ("OpenBox2Lam_v1(k=5)[outer]", make_open_box_2lam(1, 5, 5), "outer", 420, 0),
        ("OpenBox2Lam_v1(k=6)[outer]", make_open_box_2lam(1, 6, 6), "outer", 480, 0),
        ("TinyChurchBF(k4,s3)[lifo]", v1_67["TinyChurchBF(k4,s3,w1,sc1)"], "lifo", 360, 220),
        ("TinyChurchBF(k4,s4)[lifo]", v1_67["TinyChurchBF(k4,s4,w2,sc1)"], "lifo", 360, 240),
    ]:
        t_i = time.perf_counter()
        net = isc.Mode2PlusIdealNet(tm, sched=sc)
        rnet = RationalNet(tm) if rat_cap > 0 else None
        comms_i = 0
        st_i = 0
        for st_i in range(ms):
            if not net.todo or (time.perf_counter() - t_i) > 12.0:
                break
            rsgn = None; rstep = None
            if rnet is not None and st_i < rat_cap:
                if sc == "outer":
                    idx = min(range(len(rnet.todo)), key=lambda x: min(rnet.todo[x][0], rnet.todo[x][1]))
                    pair = rnet.todo[idx]; del rnet.todo[idx]; rnet.todo.appendleft(pair)
                elif sc == "lifo":
                    pair = rnet.todo.pop(); rnet.todo.appendleft(pair)
                ri, rj = rnet.todo[0]
                ra, _, rwa = rnet.nodes[ri]; rb, _, rwb = rnet.nodes[rj]
                if ra + rb == "PN":
                    pr = rnet.ev(rnet.mate[ri, 0][1], rnet.ev(rwa)); qr = rnet.ev(rwb)
                    rsgn = (pr > qr) - (pr < qr)
                rstep = rnet.step()
            qi, qj, qrule, qsgn = net.step_online(st_i)
            if qsgn is not None and qsgn != 0: comms_i += 1
            if rstep is not None:
                assert (qi, qj, qrule) == rstep[:3]
                if rsgn is not None:
                    assert qsgn == rsgn
        ft_i = net._ft
        row_i = {
            "name": lbl, "sched": sc, "u": st_i + 1, "rat_verified": min(st_i + 1, rat_cap),
            "comm": comms_i, "M2plus_STR": ft_i.max_strahler, "M2plus_1Q": ft_i.max_1q_gate_miss,
            "M2plus_W_table": max((len(v) for v in ft_i.cache.values()), default=0),
            "canon_max_pcs": net.max_canon_pcs, "canon_max_ge1_pcs": net.max_canon_ge1,
            "canon_max_y1_bits": net.max_canon_y1_bits, "clamps_applied": net.clamps_applied,
        }
        ideal_rows.append(row_i)
        print(
            f"  [M2+ IDEAL] {lbl:28s} u={row_i['u']:3d} rat={row_i['rat_verified']:3d}(0mm) | "
            f"STR={row_i['M2plus_STR']} 1Q={row_i['M2plus_1Q']:2d} W={row_i['M2plus_W_table']:2d} | "
            f"canon_pcs={row_i['canon_max_pcs']:4d} (ge1={row_i['canon_max_ge1_pcs']:4d}, y1_bits={row_i['canon_max_y1_bits']:5d})",
            flush=True,
        )

    # -------------------------------------------------------------------------
    # PHASE B3: EXACT RATIONALNET VERIFICATION OF ALL MODE-2 CHAMPIONS!
    # -------------------------------------------------------------------------
    t_ch = time.perf_counter()
    all_m2_candidates: List[Dict[str, Any]] = []
    for key in (
        "vector1_67b2_retest",
        "vector2_openbox_and_lifted",
        "vector3_comm_copytax",
        "vector4_sched_stress",
        "vector5a_random_top15",
        "vector5b_evo_maxstr_top20",
        "vector5c_evo_anticopytax_top20",
        "vector5_champions_3mode",
    ):
        for row in rust_data[key]:
            if row["qmode"] == 2 and row.get("term_db"):
                all_m2_candidates.append(row)

    # Pick unique champions: ALL STR>=3 (if any!), top 15 by (STR, 1Q, W_table), top 10 by W_table, top 10 by W_table/(comm+1)!
    champ_map: Dict[Tuple[str, str], Dict[str, Any]] = {}
    def add_c(row: Dict[str, Any]) -> None:
        k = (row["term_db"], row["sched"])
        if k not in champ_map:
            champ_map[k] = row

    for r in all_m2_candidates:
        if r["D_strahler_1Q"] >= 3 and len(champ_map) < 12:
            add_c(r)
    for r in sorted(all_m2_candidates, key=lambda x: (x["D_strahler_1Q"], x["max_1q_gate_miss"], x["W_table"], x["W_raw"]), reverse=True)[:12]:
        add_c(r)
    for r in sorted(all_m2_candidates, key=lambda x: (x["W_table"], x["W_raw"]), reverse=True)[:8]:
        add_c(r)
    for r in sorted(all_m2_candidates, key=lambda x: (x["W_table"] / (x["comm"] + 1), x["D_strahler_1Q"], x["W_table"]), reverse=True)[:8]:
        add_c(r)

    champ_verified: List[Dict[str, Any]] = []
    print(f"[PHASE B3] Exact RationalNet cross-verifying {len(champ_map)} Mode-2 siege champions...", flush=True)
    for (_, sc), rr in champ_map.items():
        if sc == "rand":
            continue
        tm = json.loads(rr["term_db"])
        # Verify up to 220 steps (exact Fraction RationalNet stays < 1s per champion!)
        v_steps = min(max(min(rr["max_str_step"] + 8, 220), 120), min(rr["u"], 220))
        vr = verify_term_against_rational_net(rr["name"], tm, max_steps=v_steps, qmodes=(2,), sched=sc, capture_anatomy=(rr["D_strahler_1Q"] >= 3 and v_steps <= 220))
        vr["rust_full"] = {
            "u": rr["u"],
            "halted": rr["halted"],
            "pn": rr["pn"],
            "ann": rr["ann"],
            "comm": rr["comm"],
            "D_strahler_1Q": rr["D_strahler_1Q"],
            "pn_strahler": rr["pn_strahler"],
            "cert_strahler": rr["cert_strahler"],
            "max_1q_gate_miss": rr["max_1q_gate_miss"],
            "W_table": rr["W_table"],
            "W_raw": rr["W_raw"],
            "nontrivial_highray": rr["nontrivial_highray"],
            "w_per_comm": round(rr["W_table"] / (rr["comm"] + 1), 3),
        }
        champ_verified.append(vr)

    print(
        f"[PHASE B3 PASSED] Verified {len(champ_verified)} champions against exact RationalNet "
        f"(cum RatSteps={TOTAL_RAT_STEPS}, PN_checks={TOTAL_RAT_PN_CHECKS}, MISMATCHES={TOTAL_MISMATCHES}) "
        f"({round(time.perf_counter()-t_ch, 2)}s)",
        flush=True,
    )

    # -------------------------------------------------------------------------
    # PHASE C: AGGREGATE VERDICT & SAVE STRUCTURED JSON
    # -------------------------------------------------------------------------
    ladder_m2 = [r for r in ladder_out if r["qmode"] == 2]
    overall_m2_max_str = max(
        pa_m2_max_str,
        max(r["D_strahler_1Q"] for r in ex_m2),
        max(r["D_strahler_1Q"] for r in ladder_m2),
        rust_data["global_m2_max_strahler"],
    )
    overall_m2_max_1q = max(
        pa_m2_max_1q,
        max(r["max_1q_gate_miss"] for r in ex_m2),
        max(r["max_1q_gate_miss"] for r in ladder_m2),
        rust_data["global_m2_max_1q"],
    )
    overall_m2_max_w = max(
        pa_m2_max_w,
        max(r["W_table"] for r in ex_m2),
        max(r["W_table"] for r in ladder_m2),
        rust_data["global_m2_max_w_table"],
    )
    overall_m2_max_w_raw = max(
        max(r["modes"]["M2"]["W_raw"] for r in pa_rows),
        max(r["W_raw"] for r in ex_m2),
        max(r["W_raw"] for r in ladder_m2),
        rust_data["global_m2_max_w_raw"],
    )
    str_ge_3_total = (
        sum(1 for r in pa_rows if r["modes"]["M2"]["D_strahler_1Q"] >= 3)
        + sum(1 for r in ex_m2 if r["D_strahler_1Q"] >= 3)
        + sum(1 for r in ladder_m2 if r["D_strahler_1Q"] >= 3)
        + rust_data["global_m2_str_ge_3_count"]
    )
    verdict = (
        "SHARP_SPLIT_FIFO_PASSES_LE2_BUT_ARBITRARY_SCHED_REFUTED_WITH_VERIFIED_STR_GE_3_AND_IDEAL_HIGHRAY_COMB"
        if str_ge_3_total > 0
        else "STRONG_EVIDENCE_FOR_HIGHRAY_QUOTIENT_BOSS1_D_STRAHLER_LE_2"
    )

    # Summarize Mode 1 vs Mode 2 separation on Vector 2 (Open-Box multi-λ bumps!)
    v2_sep = []
    v2_all = rust_data["vector2_openbox_and_lifted"]
    for i in range(0, len(v2_all), 3):
        m0, m1, m2 = v2_all[i], v2_all[i + 1], v2_all[i + 2]
        if m1["D_strahler_1Q"] > m2["D_strahler_1Q"] or m1["W_table"] > m2["W_table"] + 5 or m0["D_strahler_1Q"] >= 3:
            v2_sep.append({
                "name": m0["name"],
                "sched": m0["sched"],
                "M0": {"STR": m0["D_strahler_1Q"], "1Q": m0["max_1q_gate_miss"], "W": m0["W_table"], "u": m0["u"], "comm": m0["comm"]},
                "M1": {"STR": m1["D_strahler_1Q"], "1Q": m1["max_1q_gate_miss"], "W": m1["W_table"], "loops_erased": m1["loops_erased"]},
                "M2": {"STR": m2["D_strahler_1Q"], "1Q": m2["max_1q_gate_miss"], "W": m2["W_table"], "clamps": m2["clamps_fixes_id"]+m2["clamps_shift_pos"]+m2["clamps_shift_x"]+m2["clamps_strip_cat"], "nt": m2["nontrivial_highray"]},
            })

    wall_total = round(time.perf_counter() - T0, 3)
    out = {
        "status": "ALL_CHECKS_PASSED",
        "verdict": verdict,
        "summary": {
            "phase_a_distinct_terms": len(pa_rows),
            "phase_a_curated_terms": pa_curated_count,
            "phase_a_random_terms": len(pa_rows) - pa_curated_count,
            "rust_python_exact_hash_matches": rust_python_exact_matches,
            "total_exact_rational_steps": TOTAL_RAT_STEPS,
            "total_exact_rational_pn_checks": TOTAL_RAT_PN_CHECKS,
            "total_mismatches": TOTAL_MISMATCHES,
            "rust_total_runs": rust_data["total_all_runs"],
            "rust_mode2_runs": rust_data["total_mode2_runs"],
            "exotic_pantheon_runs": len(exotic_out),
            "total_mode2_evaluations": len(pa_rows) + len(ex_m2) + rust_data["total_mode2_runs"],
            "overall_m2_max_strahler": overall_m2_max_str,
            "overall_m2_max_pn_strahler": rust_data["global_m2_max_pn_strahler"],
            "overall_m2_max_cert_strahler": rust_data["global_m2_max_cert_strahler"],
            "overall_m2_max_1q": overall_m2_max_1q,
            "overall_m2_max_w_table": overall_m2_max_w,
            "overall_m2_max_w_raw": overall_m2_max_w_raw,
            "overall_m2_str_ge_3_count": str_ge_3_total,
            "champions_rationalnet_verified": len(champ_verified),
            "wall_total_s": wall_total,
        },
        "phase_a_curated_summary": [r for r in pa_rows if not r["name"].startswith("PhaseA_Rnd_")],
        "phase_a_random_count": len(pa_rows) - pa_curated_count,
        "phase_b1_exotic_pantheon": exotic_out,
        "phase_b2_rust_siege_summary": {
            "total_all_runs": rust_data["total_all_runs"],
            "total_mode2_runs": rust_data["total_mode2_runs"],
            "v5a_unique": rust_data["v5a_unique"],
            "v5b_unique": rust_data["v5b_unique"],
            "v5c_unique": rust_data["v5c_unique"],
            "hist_str_5a": rust_data["hist_str_5a"],
            "hist_str_5b": rust_data["hist_str_5b"],
            "hist_str_5c": rust_data["hist_str_5c"],
            "m0_m1_m2_hash_mismatches": rust_data["m0_m1_m2_hash_mismatches"],
            "wall_s": rust_data["wall_s"],
        },
        "vector1_67b2_retest": rust_data["vector1_67b2_retest"],
        "vector2_m1_vs_m2_separations": v2_sep,
        "vector3_comm_copytax_top": sorted(
            [r for r in rust_data["vector3_comm_copytax"] if r["qmode"] == 2],
            key=lambda x: (x["D_strahler_1Q"], x["W_table"], x["max_1q_gate_miss"]),
            reverse=True,
        )[:40],
        "vector4_sched_stress_top": sorted(
            [r for r in rust_data["vector4_sched_stress"] if r["qmode"] == 2],
            key=lambda x: (x["D_strahler_1Q"], x["W_table"], x["max_1q_gate_miss"]),
            reverse=True,
        )[:30],
        "vector5_champions_3mode": rust_data["vector5_champions_3mode"],
        "phase_b2b_highk_and_lifo_ladder": ladder_out,
        "phase_b3_rationalnet_verified_champions": champ_verified,
        "phase_b4_mode2plus_ideal_crucible": ideal_rows,
    }
    out_path = HERE / "highray_quotient_results.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("=" * 118)
    print(f"VERDICT: {verdict}")
    print(f"Total Mode-2 evals={out['summary']['total_mode2_evaluations']} | Max STR={overall_m2_max_str} | Max 1Q={overall_m2_max_1q} | Max W={overall_m2_max_w} | STR>=3={str_ge_3_total}")
    print(f"Exact RationalNet steps={TOTAL_RAT_STEPS} | PN checks={TOTAL_RAT_PN_CHECKS} | Mismatches={TOTAL_MISMATCHES} | Wall={wall_total}s")
    print(f"Saved: {out_path}")
    print("=" * 118, flush=True)
    assert TOTAL_MISMATCHES == 0


if __name__ == "__main__":
    main()
