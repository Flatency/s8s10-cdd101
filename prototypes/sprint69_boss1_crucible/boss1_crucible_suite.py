#!/usr/bin/env python3
r"""Sprint 69 — Track 69B1 (`Safe-Eager/FIFO + HighRayQuotient + Highway #4 Boss-1 Crucible`)
Candidate 101 (`s8s10-cdd101`).

STRICT ISOLATION:
  Writes ONLY inside `sprint_69/01_fifo_safe_eager_highray_boss1_crucible/`.

Unified High-Precision 3-Battery Python Oracle & Crucible (`0` RationalNet mismatches!):
  - Battery A-Verify + Scaling Ladder + Ideal Mode 2+ Oracle:
      * Exact `RationalNet` lockstep verification past `max_str_step` of ALL distinct Battery-A
        Rust champions (`FIFO + Mode 2`, `Safe-Eager + Mode 2`, `Safe-Eager-CBV + Mode 2`,
        `Safe-Eager-DelayPN + Mode 2`), verifying exact Rust-vs-Python `PN` trace hashes!
      * High-`k` Scaling Ladder (`k = 2..8`, via `safe_eager_fifo_crucible.exe --verify` + exact
        `RationalNet` check!) for BOTH newly discovered breaches:
          - `LiftBand2_BlockedG_Casc(k)` (breaks `FIFO + Mode 2`!)
          - `OpenBox2Lam_v3(k)` (breaks `Safe-Eager + Mode 2` AND `Safe-Eager-CBV + Mode 2`!)
      * Exact **Ideal Infinite-Oracle `Mode 2+`** (fast `O(|f|+|g|)` bounded PL engine, `0` hangs!)
        under `FIFO`, `Safe-Eager`, `Safe-Eager-CBV`, and `Safe-Eager-DelayPN`!
  - Battery B:
      * Runs `68B3`'s **Highway #4 (`SymbolicCombSolver`)** AND **Hybrid `Highway #4 + Mode 2`** on
        ALL of `68G1`'s `LIFO` / `Innermost` / `Outermost` Mode-2 & Mode-2+ breaches with exact
        `RationalNet` verification (`0` mismatches!).
  - Battery C:
      * Ruthless Red-Team Siege to **BREAK Highway #4 (`SymbolicCombSolver`)** on real closed UTLC:
          1. Heterogeneous 2-bump **Thue-Morse** comb (`BUMP_BF_1` + `BUMP_BF_2`)
          2. Aperiodic **Fibonacci** 2-bump comb (`BUMP_BF_1` + `BUMP_BF_2`)
          3. Irregular-weight **`SUBSET-SUM`** combs `G_n(w_1,...,w_n)` wrapped in `CascUTLC` (`FIFO` & `LIFO`)
          4. **`BFLW` Commutator** combs (nested & signed alternating commutators in `CascUTLC`)
          5. **Non-Stationary Double-Bump Orbits** (opposite-slope & stride-mismatch combs)
          6. **`TinyChurchMixed_BF`** (Thue-Morse triple & `BUMP_BF_1 + BUMP_FC` under `FIFO` & `LIFO`)
          7. **`Mode 2` (`FIFO`, `Safe-Eager`, `Safe-Eager-DelayPN`)** cross-defense check on EVERY
             Highway-#4 breaker!
        Cross-verifies EVERY Highway-#4 stress winner against exact `RationalNet` (`0` mismatches!).
"""
from __future__ import annotations

from fractions import Fraction as Q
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
RUST_EXE = HERE / "safe_eager_fifo_crucible.exe"

for _p in (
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

import boss1_singularity_audit as b61b  # noqa: E402
import colors  # noqa: E402
import comm_dir_redteam_audit as c53d  # noqa: E402
import fused_highway13_audit as f61c  # noqa: E402
import highray_quotient_verify as hqv  # noqa: E402
import highway4_symbolic_comb_audit as h4mod  # noqa: E402
import ideal_strahler_crucible as isc  # noqa: E402
import non_uf_highray_complexity_audit as b52d  # noqa: E402
import pspace_bump_bf_probe as p68b  # noqa: E402
from general import Net as RationalNet  # noqa: E402

lam, lams, app, apps, lift = c53d.lam, c53d.lams, c53d.app, c53d.apps, c53d.lift
I, D, K, C2, FC, EXP = c53d.I, c53d.D, c53d.K, c53d.C2, c53d.FC, c53d.UT_EXP_LAM
L_OP = lams(2, app(1, 0))
BUMP_BF_1 = p68b.BUMP_BF_1
BUMP_BF_2 = lam(app(lift(FC, 1), app(app(lift(L_OP, 1), lift(EXP, 1)), 0)))
BUMP_BF_1_INV = lam(app(app(lift(L_OP, 1), lift(EXP, 1)), app(lift(FC, 1), 0)))
BUMP_FC = b61b.BUMP_FC

TOTAL_RAT_STEPS = 0
TOTAL_RAT_PN_CHECKS = 0
TOTAL_MISMATCHES = 0


def db_json(tm: Any) -> str:
    return json.dumps(tm, separators=(",", ":"))


def run_rust_verify(tm: Any, qmode: int, sched: str, max_steps: int) -> Dict[str, Any]:
    out = subprocess.check_output(
        [str(RUST_EXE), "--verify", db_json(tm), str(qmode), sched, str(max_steps)],
        text=True,
    )
    return json.loads(out.strip())


# =============================================================================
# 1. EXACT SCHEDULE SELECTOR (BIT-IDENTICAL TO RUST)
# =============================================================================

def redex_tier(net: Any, i: int, j: int, delay_pn: bool = False) -> int:
    a = net.nodes[i][0]
    b = net.nodes[j][0]
    if a == "+" or b == "-" or (a == "H" and b == "K"):
        return 0
    if a == "L" and b == "A":
        return 1
    if a == "H" or b == "K":
        return 2
    if not delay_pn:
        if a == "P" and b == "N":
            return 3
        if a == "P" and b == "A":
            return 4
        return 5
    else:
        if a == "P" and b == "A":
            return 3
        if a == "L" and b == "N":
            return 4
        return 5


def select_redex_idx(net: Any, sched: str) -> int:
    todo = net.todo
    if sched == "fifo":
        return 0
    if sched == "lifo":
        return len(todo) - 1
    if sched == "outer":
        return min(range(len(todo)), key=lambda idx: min(todo[idx][0], todo[idx][1]))
    if sched == "inner":
        return max(range(len(todo)), key=lambda idx: max(todo[idx][0], todo[idx][1]))
    if sched == "se_fifo":
        best_idx = 0
        best_tier = 255
        for idx, (i, j) in enumerate(todo):
            t = redex_tier(net, i, j, False)
            if t < best_tier:
                best_tier = t
                best_idx = idx
                if t == 0:
                    break
        return best_idx
    if sched == "se_cbv":
        best_idx = 0
        best_tier = 255
        best_id = -(10**9)
        for idx, (i, j) in enumerate(todo):
            t = redex_tier(net, i, j, False)
            id_key = max(i, j) if t == 1 else -idx
            if t < best_tier or (t == best_tier and id_key > best_id):
                best_tier = t
                best_id = id_key
                best_idx = idx
        return best_idx
    if sched == "se_dpn":
        best_idx = 0
        best_tier = 255
        for idx, (i, j) in enumerate(todo):
            t = redex_tier(net, i, j, True)
            if t < best_tier:
                best_tier = t
                best_idx = idx
                if t == 0:
                    break
        return best_idx
    raise ValueError(f"Unknown schedule: {sched}")


def move_selected_to_front(net: Any, sched: str) -> None:
    idx = select_redex_idx(net, sched)
    if idx != 0:
        pair = net.todo[idx]
        del net.todo[idx]
        net.todo.appendleft(pair)


# =============================================================================
# 2. BATTERY-A SCALING CONSTRUCTORS (`LiftBand2_BlockedG_Casc(k)` & `OpenBox2Lam_v3(k)`)
# =============================================================================

def make_k_ret(s: int, e: Any) -> Any:
    t = e
    for _ in range(s):
        t = app(lam(lift(t, 1)), I)
    return t


def make_liftband2_inline(targ: Any) -> Any:
    return app(app(EXP, app(app(L_OP, FC), K)), make_k_ret(2, targ))


def make_blocked_g_bump() -> Any:
    exp_blk = lam(apps(2, lift(K, 3), 0, lift(I, 3)))
    fc_blk = lam(apps(2, lam(app(0, lift(I, 4))), lam(1)))
    l_fc = apps(1, apps(1, lift(L_OP, 2), fc_blk), 0)
    return lams(2, apps(1, exp_blk, l_fc))


def make_liftband2_blockedg_casc(k: int, s: Optional[int] = None, shift_w: int = 1, seed_targ: str = "C2") -> Any:
    """Exact generalization of Battery A's `FIFO + Mode 2` `STR = 3` breaker `fa_f9_v7` to arbitrary `k`!"""
    if s is None:
        s = k
    if seed_targ == "C2":
        lb_seed = lam(apps(lift(make_liftband2_inline(C2), 1), lift(I, 1), lift(I, 1), 0))
    elif seed_targ == "I":
        lb_seed = lam(app(app(lift(make_liftband2_inline(I), 1), lift(I, 1)), 0))
    else:
        lb_seed = lam(app(app(lift(make_liftband2_inline(EXP), 1), lift(I, 1)), 0))
    blk = make_blocked_g_bump()
    seed = lam(app(lift(lb_seed, 1), app(app(lift(blk, 1), lift(I, 1)), 0)))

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
    push("B0", lift(seed, len(env)))
    push("S0", env["L"] if shift_w == 1 else app(env["C2"], env["L"]))
    for i in range(1, k):
        push(f"S{i}", app(env["C2"], env[f"S{i - 1}"]))
    for i in range(1, k + 1):
        bp, sp = env[f"B{i - 1}"] + 1, env[f"S{i - 1}"] + 1
        push(f"B{i}", lam(app(bp, app(app(sp, bp), 0))))
    push("F0", lam(app(env[f"B{k}"] + 1, app(env["E"] + 1, 0))))
    for j in range(1, s + 1):
        push(f"F{j}", app(env["C2"], env[f"F{j - 1}"]))
    fv, dv = env[f"F{s}"], env["D"]
    body: Any = app(dv, lam(app(dv + 1, app(fv + 1, 0))))
    while rhss:
        body = app(lam(body), rhss.pop())
    assert c53d.is_closed_db(body)
    return body


def make_open_box_v3(k: int, s: Optional[int] = None) -> Any:
    """Exact 3-`λ` open-box cascade `OpenBox2Lam_v3(k, s)` (breaks `Safe-Eager + Mode 2` & `Safe-Eager-CBV + Mode 2`!)."""
    if s is None:
        s = k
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
    h0 = lams(3, app(2, app(1, app(env["E"] + 3, app(app(env["L"] + 3, env["FC"] + 3), 0)))))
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


# =============================================================================
# 3. MODE-2 VERIFIER & FAST BOUNDED `O(|f|+|g|)` IDEAL MODE-2+ ORACLE
# =============================================================================

class PLLimitExceeded(Exception):
    pass


def pl_comp_fast(f: p68b.PLFunc, g: p68b.PLFunc, max_pcs: int = 2500) -> p68b.PLFunc:
    """Two-pointer `O(|f| + |g|)` exact PL composition with hard piece cap (zero hangs!)."""
    pcs: p68b.PLFunc = []
    lo = Q(0)
    gi = 0
    ng = len(g)
    g_lo = Q(0)
    for xe, m, b in f:
        y_lo = m * lo + b
        y_hi = None if xe is None else m * xe + b
        while gi < ng and g[gi][0] is not None and g[gi][0] <= y_lo:
            g_lo = g[gi][0]
            gi += 1
        j = gi
        cur_glo = g_lo
        while j < ng:
            ye, mg, bg = g[j]
            a = y_lo if y_lo > cur_glo else cur_glo
            c = ye if y_hi is None else (y_hi if ye is None else (y_hi if y_hi < ye else ye))
            if c is None or a < c:
                nm = mg * m
                nb = mg * b + bg
                nxe = None if c is None else (c - b) / m
                if pcs and pcs[-1][1] == nm and pcs[-1][2] == nb:
                    pcs[-1] = (nxe, nm, nb)
                else:
                    pcs.append((nxe, nm, nb))
                    if len(pcs) > max_pcs:
                        raise PLLimitExceeded(f"PL exceeded {max_pcs} pieces")
            if ye is None or (y_hi is not None and ye >= y_hi):
                break
            cur_glo = ye
            j += 1
        if xe is None:
            break
        lo = xe
    return pcs


class SafeEagerMode2Net(hqv.HighRayQuotientNet):
    def _select_redex_idx(self) -> int:
        return select_redex_idx(self, self.sched_name)


class SafeEagerMode2PlusNet(isc.Mode2PlusIdealNet):
    def __init__(self, tm: Any, sched: str = "fifo", max_pl: int = 2500) -> None:
        self._max_pl = max_pl
        super().__init__(tm, sched=sched)

    def _select_idx(self) -> int:
        return select_redex_idx(self, self.sched_name)

    def _to_pl(self, k: int) -> p68b.PLFunc:
        if k == 0:
            return p68b.pl_id()
        hit = self._pl_memo.get(k)
        if hit is not None:
            return hit
        if k < 0:
            r = p68b.pl_inv(self._to_pl(-k))
        else:
            e = self.words[k]
            t = e[0]
            if t == "id": r = p68b.pl_id()
            elif t == "X": r = p68b.pl_X()
            elif t == "raise0":
                r = p68b.pl_id()
                xp = p68b.pl_x()
                for _ in range(e[1]):
                    r = pl_comp_fast(r, xp, self._max_pl)
            elif t == "lift": r = p68b.pl_lift(self._to_pl(e[1]))
            elif t == "cat": r = pl_comp_fast(self._to_pl(e[1]), self._to_pl(e[2]), self._max_pl)
            elif t == "pl_canon": r = e[1]
            else: raise ValueError(e)
        if len(r) > self._max_pl:
            raise PLLimitExceeded(f"PL len {len(r)} > {self._max_pl}")
        self._pl_memo[k] = r
        return r


def verify_mode2_vs_rationalnet(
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
    qnet = SafeEagerMode2Net(tm, qmode=2, sched=sched, capture_anatomy=False)
    pn_hash = 0xcbf29ce484222325
    pn_cnt = 0
    comm_cnt = 0
    st = 0
    for st in range(max_steps):
        if not rnet.todo:
            break
        move_selected_to_front(rnet, sched)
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
            raise AssertionError(f"[{name} {sched}] Rust vs Py hash mismatch: py={hex_hash} rust={expected_rust_hash}")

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


def run_mode2plus_vs_rationalnet(
    name: str,
    tm: Any,
    sched: str,
    max_steps: int,
    rat_cap: int = 240,
    time_cap_s: float = 4.0,
    max_pl: int = 2000,
) -> Dict[str, Any]:
    global TOTAL_RAT_STEPS, TOTAL_RAT_PN_CHECKS, TOTAL_MISMATCHES
    assert c53d.is_closed_db(tm), f"Open term: {name}"
    t0 = time.perf_counter()
    net = SafeEagerMode2PlusNet(tm, sched=sched, max_pl=max_pl)
    rnet = RationalNet(tm) if rat_cap > 0 else None
    pns = 0
    comms = 0
    rat_ok = 0
    st = 0
    stop_reason = "completed"
    try:
        for st in range(max_steps):
            if not net.todo:
                stop_reason = "halted"
                break
            if (time.perf_counter() - t0) > time_cap_s:
                stop_reason = "time_cap"
                break
            rsgn = None
            rstep = None
            if rnet is not None and st < rat_cap:
                move_selected_to_front(rnet, sched)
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
                if qsgn != 0:
                    comms += 1
            if rstep is not None:
                TOTAL_RAT_STEPS += 1
                rat_ok += 1
                if (qi, qj, qrule) != rstep[:3]:
                    TOTAL_MISMATCHES += 1
                    raise AssertionError(f"[M2+ {name}@{st} {sched}] rule mm: {qi,qj,qrule} vs {rstep[:3]}")
                if rsgn is not None:
                    TOTAL_RAT_PN_CHECKS += 1
                    if qsgn != rsgn:
                        TOTAL_MISMATCHES += 1
                        raise AssertionError(f"[M2+ {name}@{st} {sched}] PN mm: {qsgn} vs {rsgn}")
        else:
            st += 1
    except PLLimitExceeded:
        stop_reason = f"pl_exceeded_{max_pl}"

    if rnet is not None:
        rnet.ev.cache_clear(); rnet.ab.cache_clear()
    ft = net._ft
    assert ft is not None
    w_tbl = max((len(v) for v in ft.cache.values()), default=0)
    w_raw = max(ft.per_gate_misses.values(), default=0)
    return {
        "name": name,
        "sched": sched,
        "ast_size": c53d.ast_size(tm),
        "u": st,
        "stop_reason": stop_reason,
        "pn": pns,
        "comm": comms,
        "D_strahler_1Q": ft.max_strahler,
        "max_1q_gate_miss": ft.max_1q_gate_miss,
        "W_table": w_tbl,
        "W_raw": w_raw,
        "max_canon_pcs": net.max_canon_pcs,
        "max_canon_ge1": net.max_canon_ge1,
        "max_canon_y1_bits": net.max_canon_y1_bits,
        "clamps_applied": net.clamps_applied,
        "rat_steps_verified": rat_ok,
        "mismatches": 0,
        "wall_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


# =============================================================================
# 4. HIGHWAY #4 (`SymbolicCombSolver`) + HYBRID `Highway #4 + Mode 2` RUNNER
# =============================================================================

class H4BudgetExceeded(Exception):
    pass


class BoundedSymbolicCombSolver(h4mod.SymbolicCombSolver):
    """Exact `SymbolicCombSolver` with an internal per-run deadline/op_cap check inside `_eval_core`
    so runaway exponential queries abort cleanly in < 20ms past budget instead of hanging!"""

    def __init__(self, words: List[Tuple], time_cap_s: float = 3.0, op_cap: int = 80_000) -> None:
        super().__init__(words)
        self._deadline = time.perf_counter() + time_cap_s
        self._op_cap = op_cap
        self._total_calls = 0

    def _eval_core(self, k: int, slot: int, frac: int, cache: Dict[int, List[Tuple]], stats: List[int]):
        self._total_calls += 1
        if self._total_calls > self._op_cap:
            raise H4BudgetExceeded("op_cap")
        if (self._total_calls & 255) == 0 and time.perf_counter() > self._deadline:
            raise H4BudgetExceeded("time_cap")
        return super()._eval_core(k, slot, frac, cache, stats)


class HybridH4Mode2Net(hqv.HighRayQuotientNet):
    def __init__(self, tm: Any, sched: str = "fifo", time_cap_s: float = 3.0, op_cap: int = 80_000) -> None:
        self.qmode = 2
        self.sched_name = sched
        self._ft: Optional[Any] = None
        self._fixes_memo: Dict[int, bool] = {}
        self._clamp_memo: Dict[int, Tuple[int, int]] = {}
        self.loops_erased = 0
        self.clamps_fixes_id = 0
        self.clamps_shift_pos = 0
        self.clamps_shift_x = 0
        self.clamps_strip_cat = 0
        self.nontrivial_highray = 0
        self.cert_ops = 0
        b52d.FastDyadicSkip.__init__(self, tm)
        self._ft = BoundedSymbolicCombSolver(self.words, time_cap_s=time_cap_s, op_cap=op_cap)

    def _select_redex_idx(self) -> int:
        return select_redex_idx(self, self.sched_name)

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
        stats = [0, 0, 0]
        while s <= 64:
            pc, _ = ft._eval_core(w, s, 0, ft.cache, stats)
            if pc[0] == "ray":
                ok = pc[1] <= s and pc[2] == 0
                break
            if pc[0] == "cell" and pc[1] == s and pc[2] == 0 and pc[3] == s and pc[4] == 0:
                s += 1
                continue
            ok = False
            break
        self.cert_ops += stats[0]
        self._fixes_memo[w] = ok
        return ok

    def _check_pure_highray_shift(self, w_out: int) -> Optional[int]:
        if w_out == 0:
            return 0
        ft = self._ft
        assert ft is not None
        d_top, r_top = ft.top_aff(w_out)
        stats = [0, 0, 0]
        if d_top >= 0:
            if r_top <= 1:
                return d_top
            if r_top > 65:
                return None
            s = 1
            while s <= 64:
                pc, _ = ft._eval_core(w_out, s, 0, ft.cache, stats)
                if pc[0] == "ray":
                    self.cert_ops += stats[0]
                    return d_top if (pc[1] <= s and pc[2] == d_top) else None
                if pc[0] == "cell" and pc[1] == s and pc[2] == 0 and pc[3] == s + d_top and pc[4] == 0:
                    s += 1
                    continue
                self.cert_ops += stats[0]
                return None
            self.cert_ops += stats[0]
            return None
        else:
            m = -d_top
            if m > 64 or r_top > 65:
                return None
            s = 1
            while s <= 65:
                pc, _ = ft._eval_core(w_out, s, 0, ft.cache, stats)
                if s <= m:
                    if pc[0] == "cell" and pc[1] == s and pc[2] == 0 and pc[3] == 0 and hqv._is_zeros_then_one(ft.st, pc[4], m - s):
                        s += 1
                        continue
                    self.cert_ops += stats[0]
                    return None
                else:
                    if pc[0] == "ray":
                        self.cert_ops += stats[0]
                        return d_top if (pc[1] <= s and pc[2] == d_top) else None
                    if pc[0] == "cell" and pc[1] == s and pc[2] == 0 and pc[3] == s + d_top and pc[4] == 0:
                        s += 1
                        continue
                    self.cert_ops += stats[0]
                    return None
            self.cert_ops += stats[0]
            return None

    def step_online(self) -> Tuple[int, int, str, Optional[int], int]:
        assert self._ft is not None
        move_selected_to_front(self, self.sched_name)
        i, j = self.todo[0]
        at, oa, wa = self.nodes[i]
        bt, ob, wb = self.nodes[j]
        sgn: Optional[int] = None
        ops = 0
        if at + bt == "PN":
            g_w = self.cat(self.cat(wa, self.mate[i, 0][1]), -wb)
            sgn, _, ops, _ = self._ft.eval_topsign_online(g_w)
            if oa != ob and sgn == 0:
                raise AssertionError("oa!=ob ANN violation in HybridH4Mode2Net!")
        old = colors.branch, colors.ann
        try:
            colors.branch = lambda *_: False
            colors.ann = lambda *_: (sgn == 0)
            res = colors.Net.step(self)
        finally:
            colors.branch, colors.ann = old
        return res[0], res[1], res[2], sgn, ops


def run_highway4_suite_item(
    name: str,
    tm: Any,
    sched: str,
    max_steps: int,
    rat_cap: int = 220,
    run_hybrid_m2: bool = True,
    run_flat: bool = False,
    time_cap_s: float = 3.0,
    op_cap: int = 80_000,
) -> Dict[str, Any]:
    global TOTAL_RAT_STEPS, TOTAL_RAT_PN_CHECKS, TOTAL_MISMATCHES
    assert c53d.is_closed_db(tm), f"Open term: {name}"
    ast_sz = c53d.ast_size(tm)

    gb_h4 = b52d.FastDyadicSkip(tm)
    h4 = BoundedSymbolicCombSolver(gb_h4.words, time_cap_s=time_cap_s, op_cap=op_cap)
    rnet = RationalNet(tm) if rat_cap > 0 else None
    h4_signs: List[int] = []
    h4_ops = 0
    h4_pns = 0
    h4_comms = 0
    rat_ok = 0
    steps_h4 = 0
    h4_elapsed = 0.0
    h4_timed_out = False

    try:
        while gb_h4.todo and steps_h4 < max_steps:
            if h4_elapsed > time_cap_s:
                h4_timed_out = True
                break
            ts0 = time.perf_counter()
            move_selected_to_front(gb_h4, sched)
            i, j = gb_h4.todo[0]
            at, oa, wa = gb_h4.nodes[i]
            bt, ob, wb = gb_h4.nodes[j]
            sgn: Optional[int] = None
            if at + bt == "PN":
                h4_pns += 1
                g_w = gb_h4.cat(gb_h4.cat(wa, gb_h4.mate[i, 0][1]), -wb)
                h4._deadline = time.perf_counter() + max(0.05, time_cap_s - h4_elapsed)
                sgn, _, ops, _ = h4.eval_topsign_online(g_w)
                h4_ops += ops
                h4_signs.append(sgn)
                if sgn != 0:
                    h4_comms += 1
                if oa != ob and sgn == 0:
                    TOTAL_MISMATCHES += 1
                    raise AssertionError(f"[H4 {name}@{steps_h4}] oa!=ob ANN!")
            old = colors.branch, colors.ann
            try:
                colors.branch = lambda *_: False
                colors.ann = lambda *_: (sgn == 0)
                r_h4 = colors.Net.step(gb_h4)
            finally:
                colors.branch, colors.ann = old
            h4_elapsed += time.perf_counter() - ts0

            if rnet is not None and rat_ok < rat_cap:
                move_selected_to_front(rnet, sched)
                if rnet.todo[0] != (i, j):
                    TOTAL_MISMATCHES += 1
                    raise AssertionError(f"[H4 {name}@{steps_h4}] RationalNet todo mm!")
                if sgn is not None:
                    TOTAL_RAT_PN_CHECKS += 1
                    pr = rnet.ev(rnet.mate[i, 0][1], rnet.ev(rnet.nodes[i][2]))
                    qr = rnet.ev(rnet.nodes[j][2])
                    if ((pr > qr) - (pr < qr)) != sgn:
                        TOTAL_MISMATCHES += 1
                        raise AssertionError(f"[H4 {name}@{steps_h4}] H4 vs RationalNet PN mm!")
                r_rat = rnet.step()
                if r_rat[:3] != r_h4[:3]:
                    TOTAL_MISMATCHES += 1
                    raise AssertionError(f"[H4 {name}@{steps_h4}] H4 vs RationalNet rule mm!")
                rat_ok += 1
                TOTAL_RAT_STEPS += 1
            steps_h4 += 1
    except H4BudgetExceeded:
        h4_timed_out = True
        h4_ops = max(h4_ops, h4._total_calls)
        h4_elapsed += time.perf_counter() - ts0

    w_h4, g_h4 = h4.max_table_width()
    max_miss_h4 = max(h4.per_gate_misses.values(), default=0)
    gb_h4.ev.cache_clear(); gb_h4.ab.cache_clear(); gb_h4._dy_memo.clear()
    if rnet is not None:
        rnet.ev.cache_clear(); rnet.ab.cache_clear()

    hyb_res: Optional[Dict[str, Any]] = None
    if run_hybrid_m2:
        t_hy = time.perf_counter()
        hyb = HybridH4Mode2Net(tm, sched=sched, time_cap_s=time_cap_s, op_cap=op_cap)
        hy_signs: List[int] = []
        hy_pn_ops = 0
        hy_steps = 0
        hy_timed_out = False
        try:
            while hyb.todo and hy_steps < max_steps:
                if (time.perf_counter() - t_hy) > time_cap_s:
                    hy_timed_out = True
                    break
                _, _, _, sgn_h, ops_h = hyb.step_online()
                if sgn_h is not None:
                    hy_pn_ops += ops_h
                    hy_signs.append(sgn_h)
                hy_steps += 1
        except H4BudgetExceeded:
            hy_timed_out = True
            hy_pn_ops = max(hy_pn_ops, hyb._ft._total_calls)
        common_pns = min(len(h4_signs), len(hy_signs))
        if h4_signs[:common_pns] != hy_signs[:common_pns]:
            TOTAL_MISMATCHES += 1
            raise AssertionError(f"[H4+M2 {name} {sched}] PN mm vs Pure H4!")
        ft_h = hyb._ft
        assert ft_h is not None
        w_hy, _ = ft_h.max_table_width()
        max_miss_hy = max(ft_h.per_gate_misses.values(), default=0)
        hyb.ev.cache_clear(); hyb.ab.cache_clear(); hyb._dy_memo.clear()
        hyb_res = {
            "u": hy_steps,
            "timed_out": hy_timed_out,
            "W_h4_m2": w_hy,
            "max_miss_h4_m2": max_miss_hy,
            "ops_h4_m2_pn": hy_pn_ops,
            "ops_h4_m2_cert": hyb.cert_ops,
            "ops_h4_m2_total": hy_pn_ops + hyb.cert_ops,
            "clamps_total": hyb.clamps_fixes_id + hyb.clamps_shift_pos + hyb.clamps_shift_x + hyb.clamps_strip_cat,
            "comb_orbit_jumps": ft_h.comb_orbit_jumps,
            "comb_norm_hits": ft_h.comb_norm_hits,
            "wall_ms": round((time.perf_counter() - t_hy) * 1000.0, 2),
            "parity_vs_h4": True,
        }

    flat_res: Optional[Dict[str, Any]] = None
    if run_flat:
        t_fl = time.perf_counter()
        gb_fl = b52d.FastDyadicSkip(tm)
        fl = f61c.FusedDetLCRangeTable(gb_fl.words)
        fl_signs: List[int] = []
        fl_ops = 0
        fl_steps = 0
        fl_timed_out = False
        while gb_fl.todo and fl_steps < steps_h4:
            if (time.perf_counter() - t_fl) > time_cap_s:
                fl_timed_out = True
                break
            move_selected_to_front(gb_fl, sched)
            i, j = gb_fl.todo[0]
            at, _, wa = gb_fl.nodes[i]
            bt, _, wb = gb_fl.nodes[j]
            sgn_f: Optional[int] = None
            if at + bt == "PN":
                g_w = gb_fl.cat(gb_fl.cat(wa, gb_fl.mate[i, 0][1]), -wb)
                sgn_f, _, ops_f, _ = fl.eval_topsign_online(g_w)
                fl_ops += ops_f
                fl_signs.append(sgn_f)
            old = colors.branch, colors.ann
            try:
                colors.branch = lambda *_: False
                colors.ann = lambda *_: (sgn_f == 0)
                colors.Net.step(gb_fl)
            finally:
                colors.branch, colors.ann = old
            fl_steps += 1
        common_fl = min(len(h4_signs), len(fl_signs))
        if h4_signs[:common_fl] != fl_signs[:common_fl]:
            TOTAL_MISMATCHES += 1
            raise AssertionError(f"[Flat {name} {sched}] PN mm vs Pure H4!")
        w_fl = max((len(v) for v in fl.cache.values()), default=0)
        gb_fl.ev.cache_clear(); gb_fl.ab.cache_clear(); gb_fl._dy_memo.clear()
        flat_res = {
            "u": fl_steps,
            "timed_out": fl_timed_out,
            "W_flat": w_fl,
            "ops_flat": fl_ops,
            "wall_ms": round((time.perf_counter() - t_fl) * 1000.0, 2),
            "parity_vs_h4": True,
        }

    return {
        "name": name,
        "sched": sched,
        "ast_size": ast_sz,
        "u": steps_h4,
        "halted": not gb_h4.todo,
        "timed_out": h4_timed_out,
        "pn": h4_pns,
        "comm": h4_comms,
        "W_h4": w_h4,
        "argmax_W_h4": g_h4,
        "max_miss_h4": max_miss_h4,
        "ops_h4": h4_ops,
        "comb_norm_hits": h4.comb_norm_hits,
        "comb_bypass_hits": h4.comb_bypass_hits,
        "conj_pow_jumps": h4.conj_pow_jumps,
        "comb_orbit_jumps": h4.comb_orbit_jumps,
        "comb_orbit_steps_skipped": h4.comb_orbit_steps_skipped,
        "wall_h4_ms": round(h4_elapsed * 1000.0, 2),
        "rat_steps_verified": rat_ok,
        "mismatches": 0,
        "hybrid_h4_m2": hyb_res,
        "flat_baseline": flat_res,
        "term_db": db_json(tm),
    }


# =============================================================================
# 5. BATTERY C — ADVERSARIAL REAL CLOSED-UTLC HIGHWAY-#4 BREAKERS!
# =============================================================================

def make_thue_morse_comb_casc(k: int, s: Optional[int] = None, shift_w: int = 2, shift_cnt: int = 2) -> Any:
    if s is None:
        s = k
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
    push("B0", lift(BUMP_BF_1, len(env)))
    push("A0", lift(BUMP_BF_2, len(env)))
    push("S0", env["L"] if shift_w == 1 else app(env["C2"], env["L"]))
    for i in range(1, k):
        push(f"S{i}", app(env["C2"], env[f"S{i - 1}"]))
    for i in range(1, k + 1):
        bp, ap, sp = env[f"B{i - 1}"] + 1, env[f"A{i - 1}"] + 1, env[f"S{i - 1}"] + 1
        push(f"B{i}", lam(app(bp, app(app(sp, ap), 0))))
        bp2, ap2, sp2 = env[f"B{i - 1}"] + 1, env[f"A{i - 1}"] + 1, env[f"S{i - 1}"] + 1
        push(f"A{i}", lam(app(ap2, app(app(sp2, bp2), 0))))
    cur: Any = 0
    for _ in range(shift_cnt):
        cur = app(env["E"] + 1, cur)
    push("F0", lam(app(env[f"B{k}"] + 1, cur)))
    for j in range(1, s + 1):
        push(f"F{j}", app(env["C2"], env[f"F{j - 1}"]))
    fv, dv = env[f"F{s}"], env["D"]
    body: Any = app(dv, lam(app(dv + 1, app(fv + 1, 0))))
    while rhss:
        body = app(lam(body), rhss.pop())
    assert c53d.is_closed_db(body)
    return body


def make_fib_comb_casc(k: int, s: Optional[int] = None, shift_cnt: int = 2) -> Any:
    if s is None:
        s = max(2, k - 1)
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
    push("B0", lift(BUMP_BF_1, len(env)))
    push("B1", lift(BUMP_BF_2, len(env)))
    push("S0", app(env["C2"], env["L"]))
    push("S1", app(env["C2"], env["L"]))
    for i in range(2, k + 1):
        s1, s2 = env[f"S{i - 1}"] + 1, env[f"S{i - 2}"] + 1
        push(f"S{i}", lam(app(s1, app(s2, 0))))
    for i in range(2, k + 1):
        b1, b2, si = env[f"B{i - 1}"] + 1, env[f"B{i - 2}"] + 1, env[f"S{i - 1}"] + 1
        push(f"B{i}", lam(app(b1, app(app(si, b2), 0))))
    cur: Any = 0
    for _ in range(shift_cnt):
        cur = app(env["E"] + 1, cur)
    push("F0", lam(app(env[f"B{k}"] + 1, cur)))
    for j in range(1, s + 1):
        push(f"F{j}", app(env["C2"], env[f"F{j - 1}"]))
    fv, dv = env[f"F{s}"], env["D"]
    body: Any = app(dv, lam(app(dv + 1, app(fv + 1, 0))))
    while rhss:
        body = app(lam(body), rhss.pop())
    assert c53d.is_closed_db(body)
    return body


def make_subset_sum_casc(weights: List[int], s: int, shift_cnt: int = 2, bump_alt: bool = False) -> Any:
    max_w = max(weights) if weights else 1
    max_bit = (2 * max_w).bit_length()
    env: Dict[str, int] = {}
    rhss: List[Any] = []
    def push(nm: str, rhs: Any) -> None:
        rhss.append(rhs)
        for key in env: env[key] += 1
        env[nm] = 0
    push("C2", C2)
    push("L0", lift(L_OP, len(env)))
    push("E", lift(EXP, len(env)))
    push("FC", lift(FC, len(env)))
    push("D", lift(D, len(env)))
    for b in range(1, max_bit):
        lp = env[f"L{b - 1}"] + 1
        push(f"L{b}", lam(app(lp, app(lp, 0))))
    push("G0", lift(BUMP_BF_1, len(env)))
    for idx, w in enumerate(weights, start=1):
        sh = 2 * w
        gp = env[f"G{idx - 1}"] + 1
        cur: Any = gp
        for b in range(max_bit):
            if (sh >> b) & 1:
                cur = app(env[f"L{b}"] + 1, cur)
        if bump_alt and (idx % 2 == 1):
            push(f"G{idx}", lam(app(lift(BUMP_BF_2, len(env) + 1), app(gp, app(cur, 0)))))
        else:
            push(f"G{idx}", lam(app(gp, app(cur, 0))))
    xcur: Any = 0
    for _ in range(shift_cnt):
        xcur = app(env["E"] + 1, xcur)
    push("F0", lam(app(env[f"G{len(weights)}"] + 1, xcur)))
    for j in range(1, s + 1):
        push(f"F{j}", app(env["C2"], env[f"F{j - 1}"]))
    fv, dv = env[f"F{s}"], env["D"]
    body: Any = app(dv, lam(app(dv + 1, app(fv + 1, 0))))
    while rhss:
        body = app(lam(body), rhss.pop())
    assert c53d.is_closed_db(body)
    return body


def make_bflw_comm_comb_casc(k: int, s: Optional[int] = None, variant: int = 0) -> Any:
    if s is None:
        s = k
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
    push("B1", lift(BUMP_BF_1, len(env)))
    push("B1I", lift(BUMP_BF_1_INV, len(env)))

    if variant == 0:
        push("U", app(env["L"], env["B1"]))
        push("UI", app(env["L"], env["B1I"]))
        push("V", app(env["L"], env["U"]))
        push("VI", app(env["L"], env["UI"]))
        push("B0", lam(app(env["U"] + 1, app(env["V"] + 1, app(env["UI"] + 1, app(env["VI"] + 1, 0))))))
        push("S0", lam(app(env["L"] + 1, app(env["L"] + 1, app(env["L"] + 1, 0)))))
        for i in range(1, k):
            push(f"S{i}", app(env["C2"], env[f"S{i - 1}"]))
        for i in range(1, k + 1):
            bp, sp = env[f"B{i - 1}"] + 1, env[f"S{i - 1}"] + 1
            push(f"B{i}", lam(app(bp, app(app(sp, bp), 0))))
    else:
        push("B0", env["B1"])
        push("I0", env["B1I"])
        push("S0", app(env["C2"], env["L"]))
        for i in range(1, k):
            push(f"S{i}", app(env["C2"], env[f"S{i - 1}"]))
        for i in range(1, k + 1):
            bp, ip, sp = env[f"B{i - 1}"] + 1, env[f"I{i - 1}"] + 1, env[f"S{i - 1}"] + 1
            push(f"B{i}", lam(app(bp, app(app(sp, ip), 0))))
            bp2, ip2, sp2 = env[f"B{i - 1}"] + 1, env[f"I{i - 1}"] + 1, env[f"S{i - 1}"] + 1
            push(f"I{i}", lam(app(ip2, app(app(sp2, bp2), 0))))

    push("F0", lam(app(env[f"B{k}"] + 1, app(env["E"] + 1, app(env["E"] + 1, 0)))))
    for j in range(1, s + 1):
        push(f"F{j}", app(env["C2"], env[f"F{j - 1}"]))
    fv, dv = env[f"F{s}"], env["D"]
    body: Any = app(dv, lam(app(dv + 1, app(fv + 1, 0))))
    while rhss:
        body = app(lam(body), rhss.pop())
    assert c53d.is_closed_db(body)
    return body


def make_nonstat_double_bump_casc(k: int, s: Optional[int] = None, variant: int = 0) -> Any:
    if s is None:
        s = k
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
    push("B1", lift(BUMP_BF_1, len(env)))
    push("B2", lift(BUMP_BF_2, len(env)))
    push("B1I", lift(BUMP_BF_1_INV, len(env)))

    if variant == 0:
        b0 = lam(app(env["B1"] + 1, app(app(env["L"] + 1, app(env["L"] + 1, env["B1I"] + 1)), 0)))
        push("B0", b0)
        push("S0", lam(app(env["L"] + 1, app(env["L"] + 1, app(env["L"] + 1, 0)))))
    elif variant == 1:
        b0 = lam(app(env["B1"] + 1, app(app(env["L"] + 1, env["B2"] + 1), 0)))
        push("B0", b0)
        l1 = env["L"] + 1
        push("S0", lam(app(l1, app(l1, app(l1, app(l1, app(l1, 0)))))))
    else:
        push("B0", env["B1"])
        push("S0", lam(app(env["L"] + 1, app(env["L"] + 1, app(env["L"] + 1, 0)))))

    for i in range(1, k):
        push(f"S{i}", app(env["C2"], env[f"S{i - 1}"]))
    for i in range(1, k + 1):
        bp, sp = env[f"B{i - 1}"] + 1, env[f"S{i - 1}"] + 1
        push(f"B{i}", lam(app(bp, app(app(sp, bp), 0))))

    if variant == 2:
        push("F0", lam(app(env[f"B{k}"] + 1, app(env["E"] + 1, app(env["B2"] + 1, app(env["E"] + 1, 0))))))
    else:
        push("F0", lam(app(env[f"B{k}"] + 1, app(env["E"] + 1, app(env["E"] + 1, 0)))))
    for j in range(1, s + 1):
        push(f"F{j}", app(env["C2"], env[f"F{j - 1}"]))
    fv, dv = env[f"F{s}"], env["D"]
    body: Any = app(dv, lam(app(dv + 1, app(fv + 1, 0))))
    while rhss:
        body = app(lam(body), rhss.pop())
    assert c53d.is_closed_db(body)
    return body


def make_tiny_church_mixed(k_mode: int, s_mode: int, variant: int = 0) -> Any:
    use_c4 = k_mode >= 4 or s_mode >= 4
    env: Dict[str, int] = {}
    rhss: List[Any] = []
    def push(nm: str, rhs: Any) -> None:
        rhss.append(rhs)
        for key in env: env[key] += 1
        env[nm] = 0
    push("C2", C2)
    if use_c4:
        push("C4", app(env["C2"], env["C2"]))
    push("E", lift(EXP, len(env)))
    depth = len(env)

    def church_n(n: int) -> Any:
        c: Any = 0
        for _ in range(n): c = app(1, c)
        return lams(2, c)

    if variant == 0:
        c2_5 = env["C2"] + 5
        b_next = lam(app(3, app(app(4, 2), 0)))
        a_next = lam(app(2, app(app(4, 3), 0)))
        sp = lam(app(0, lams(4, apps(0, app(c2_5, 3), b_next, a_next))))
        s0 = app(env["C2"], lift(L_OP, depth))
        b0 = lift(BUMP_BF_1, depth)
        a0 = lift(BUMP_BF_2, depth)
        p0 = lam(apps(0, lift(s0, 1), lift(b0, 1), lift(a0, 1)))
        if k_mode == 4: pk = apps(env["C4"], sp, p0)
        elif k_mode == 8: pk = apps(env["C2"], app(env["C4"], sp), p0)
        else: pk = apps(lift(church_n(k_mode), depth), sp, p0)
        f0 = lam(app(2, app(env["E"] + 4, app(env["E"] + 4, 0))))
        c2_3 = env["C2"] + 3
        if s_mode == 4: fs = apps(env["C4"] + 3, c2_3, f0)
        elif s_mode == 8: fs = apps(env["C4"] + 3, env["C4"] + 3, f0)
        else: fs = app(c2_3, app(c2_3, app(c2_3, f0)))
        d3 = lift(D, depth + 3)
        d4 = lift(D, depth + 4)
        cont = lams(3, app(d3, lam(app(d4, app(lift(fs, 1), 0)))))
    else:
        c2_4 = env["C2"] + 4
        sp = lam(app(0, lams(3, app(app(0, app(c2_4, 2)), lam(app(2, app(app(3, 2), 0)))))))
        l_d = lift(L_OP, depth)
        s0 = lam(app(lift(l_d, 1), app(lift(l_d, 1), app(lift(l_d, 1), 0))))
        b0 = lam(app(lift(BUMP_BF_1, depth + 1), app(app(lift(L_OP, depth + 1), lift(BUMP_FC, depth + 1)), 0)))
        p0 = lam(apps(0, lift(s0, 1), lift(b0, 1)))
        if k_mode == 4: pk = apps(env["C4"], sp, p0)
        elif k_mode == 8: pk = apps(env["C2"], app(env["C4"], sp), p0)
        else: pk = apps(lift(church_n(k_mode), depth), sp, p0)
        f0 = lam(app(2, app(env["E"] + 4, app(env["E"] + 4, 0))))
        c2_3 = env["C2"] + 3
        if s_mode == 4: fs = apps(env["C4"] + 3, c2_3, f0)
        elif s_mode == 8: fs = apps(env["C4"] + 3, env["C4"] + 3, f0)
        else: fs = app(c2_3, app(c2_3, app(c2_3, f0)))
        d2 = lift(D, depth + 2)
        d3 = lift(D, depth + 3)
        cont = lams(2, app(d2, lam(app(d3, app(fs, 0)))))

    body: Any = app(pk, cont)
    while rhss:
        body = app(lam(body), rhss.pop())
    assert c53d.is_closed_db(body)
    return body


# =============================================================================
# 6. MASTER ORCHESTRATOR
# =============================================================================

def main() -> None:
    print("=" * 135)
    print("SPRINT 69 — TRACK 69B1: SAFE-EAGER/FIFO + HIGHRAY QUOTIENT + HIGHWAY #4 BOSS-1 CRUCIBLE")
    print("=" * 135, flush=True)

    rust_a_path = HERE / "rust_battery_a.json"
    rust_a = json.loads(rust_a_path.read_text(encoding="utf-8"))
    print(f"\n[BATTERY A — RUST SUMMARY] total_runs={rust_a['total_all_runs']} (Mode2={rust_a['total_mode2_runs']}), hash_mm={rust_a['m0_m2_hash_mismatches']}")
    for sc, info in rust_a["per_sched_summary"].items():
        print(f"  Rust M2 [{sc:7s}]: max_STR={info['max_STR']} (pn={info['max_pn_STR']}), max_1Q={info['max_1Q']}, max_W={info['max_W']}, STR>=3={info['str_ge3_count']}")

    # -------------------------------------------------------------------------
    # BATTERY A — PART 1: HIGH-K SCALING LADDERS FOR BOTH NEW BREACHES!
    #   (1) `LiftBand2_BlockedG_Casc(k=2..8)` (BREAKS `FIFO + Mode 2`!)
    #   (2) `OpenBox2Lam_v3(k=2..8)` (BREAKS `Safe-Eager + Mode 2` & `Safe-Eager-CBV + Mode 2`!)
    # -------------------------------------------------------------------------
    print("\n[BATTERY A — PART 1] High-k Rust Scaling Ladders (`FIFO`, `se_fifo`, `se_cbv`, `se_dpn`) + M0/M2 Hash Parity:", flush=True)
    scaling_rows: List[Dict[str, Any]] = []
    for fam_nm, builder in [
        ("LiftBand2_BlockedG_Casc", lambda k: make_liftband2_blockedg_casc(k, k, 1, "C2")),
        ("OpenBox2Lam_v3", lambda k: make_open_box_v3(k, k)),
    ]:
        for k in range(2, 9):
            tm = builder(k)
            ms = 2400 if (fam_nm == "OpenBox2Lam_v3" and k == 8) else (500 + 180 * k)
            row_pack: Dict[str, Any] = {"family": fam_nm, "k": k, "ast_size": c53d.ast_size(tm), "scheds": {}, "term_db": db_json(tm) if k <= 6 else ""}
            parts = []
            for sc in ("fifo", "se_fifo", "se_cbv", "se_dpn"):
                r0 = run_rust_verify(tm, 0, sc, ms)
                r2 = run_rust_verify(tm, 2, sc, ms)
                if not r0["aborted"] and not r2["aborted"] and r0["u"] == r2["u"]:
                    assert r0["pn_hash"] == r2["pn_hash"], f"Hash mm on {fam_nm}(k={k}) [{sc}]"
                row_pack["scheds"][sc] = {
                    "M0_STR": r0["D_strahler_1Q"], "M0_1Q": r0["max_1q_gate_miss"], "M0_W": r0["W_table"],
                    "M2_STR": r2["D_strahler_1Q"], "M2_pn_STR": r2["pn_strahler"], "M2_1Q": r2["max_1q_gate_miss"],
                    "M2_pn_1Q": r2["max_1q_pn_miss"], "M2_W": r2["W_table"], "max_str_step": r2["max_str_step"],
                    "u": r2["u"], "pn": r2["pn"], "comm": r2["comm"], "pn_hash": r2["pn_hash"],
                }
                parts.append(f"{sc}:STR={r2['D_strahler_1Q']}({r2['pn_strahler']})/1Q={r2['max_1q_pn_miss']}/W={r2['W_table']}@{r2['max_str_step']}")
            scaling_rows.append(row_pack)
            print(f"  {fam_nm:24s}(k={k}) ast={row_pack['ast_size']:3d} | " + " | ".join(parts), flush=True)

    # -------------------------------------------------------------------------
    # BATTERY A — PART 2: EXACT `RationalNet` LOCKSTEP VERIFICATION PAST BREACH STEP!
    # -------------------------------------------------------------------------
    print("\n[BATTERY A — PART 2] Exact `RationalNet` Lockstep Verification Past Breach Step (`0` mismatches!):", flush=True)
    fa_fifo_champ = rust_a["av4b_evo_fifo_top20"][0]
    fa_se_champ = rust_a["av4c_evo_se_top20"][0]

    rat_verify_slate: List[Tuple[str, Any, str, int, Optional[str], Optional[int]]] = [
        # Scaled LiftBand2_BlockedG_Casc under FIFO + Mode 2 (verified PAST breach step!)
        ("LiftBand2_BlockedG_Casc(k=3)", make_liftband2_blockedg_casc(3, 3, 1, "C2"), "fifo", 260, None, None),
        ("LiftBand2_BlockedG_Casc(k=4)", make_liftband2_blockedg_casc(4, 4, 1, "C2"), "fifo", 340, None, None),
        ("LiftBand2_BlockedG_Casc(k=5)", make_liftband2_blockedg_casc(5, 5, 1, "C2"), "fifo", 360, None, None),
        ("LiftBand2_BlockedG_Casc(k=4)", make_liftband2_blockedg_casc(4, 4, 1, "C2"), "se_fifo", 340, None, None),
        ("LiftBand2_BlockedG_Casc(k=4)", make_liftband2_blockedg_casc(4, 4, 1, "C2"), "se_dpn", 340, None, None),
        # OpenBox2Lam_v3 under Safe-Eager & Safe-Eager-CBV (verified PAST breach step!)
        ("OpenBox2Lam_v3(k=4)", make_open_box_v3(4, 4), "se_fifo", 380, None, None),
        ("OpenBox2Lam_v3(k=4)", make_open_box_v3(4, 4), "se_cbv", 380, None, None),
        ("OpenBox2Lam_v3(k=5)", make_open_box_v3(5, 5), "se_fifo", 520, None, None),
        ("OpenBox2Lam_v3(k=5)", make_open_box_v3(5, 5), "se_cbv", 520, None, None),
        ("OpenBox2Lam_v3(k=5)", make_open_box_v3(5, 5), "fifo", 450, None, None),
        ("OpenBox2Lam_v3(k=5)", make_open_box_v3(5, 5), "se_dpn", 450, None, None),
        # Exact Evo Champions from Rust Battery A with exact hash check!
        (fa_fifo_champ["name"], json.loads(fa_fifo_champ["term_db"]), "fifo", fa_fifo_champ["u"], fa_fifo_champ["pn_hash"], fa_fifo_champ["pn"]),
        (fa_se_champ["name"], json.loads(fa_se_champ["term_db"]), "se_fifo", 420, None, None),
    ]

    bat_a_rat_rows: List[Dict[str, Any]] = []
    for nm, tm, sc, ms, eh, epn in rat_verify_slate:
        vr = verify_mode2_vs_rationalnet(nm, tm, sc, ms, expected_rust_hash=eh, expected_rust_pn=epn)
        bat_a_rat_rows.append(vr)
        print(
            f"  {nm:32s} [{sc:7s}] u={vr['u']:4d} pn={vr['pn']:3d} comm={vr['comm']:3d} | "
            f"STR={vr['D_strahler_1Q']:2d} 1Q={vr['max_1q_gate_miss']:3d} W={vr['W_table']:3d} "
            f"hash_ok={vr['rust_hash_match']} (Rat={vr['rat_steps_verified']}, 0mm, {vr['wall_ms']}ms)",
            flush=True,
        )

    # -------------------------------------------------------------------------
    # BATTERY A — PART 3: EXACT IDEAL `Mode 2+` ORACLE (BOUNDED O(n) PL, ZERO HANGS!)
    # -------------------------------------------------------------------------
    print("\n[BATTERY A — PART 3] Exact Ideal `Mode 2+` Oracle on Battery-A Breakers (`FIFO`, `se_fifo`, `se_cbv`, `se_dpn`):", flush=True)
    m2p_slate: List[Tuple[str, Any, str, int, int]] = [
        ("LiftBand2_BlockedG_Casc(k=2)", make_liftband2_blockedg_casc(2, 2, 1, "C2"), "fifo", 350, 220),
        ("LiftBand2_BlockedG_Casc(k=3)", make_liftband2_blockedg_casc(3, 3, 1, "C2"), "fifo", 400, 240),
        ("LiftBand2_BlockedG_Casc(k=4)", make_liftband2_blockedg_casc(4, 4, 1, "C2"), "fifo", 450, 240),
        ("LiftBand2_BlockedG_Casc(k=3)", make_liftband2_blockedg_casc(3, 3, 1, "C2"), "se_fifo", 400, 220),
        ("LiftBand2_BlockedG_Casc(k=3)", make_liftband2_blockedg_casc(3, 3, 1, "C2"), "se_dpn", 400, 220),
        ("OpenBox2Lam_v3(k=3)", make_open_box_v3(3, 3), "se_fifo", 420, 240),
        ("OpenBox2Lam_v3(k=4)", make_open_box_v3(4, 4), "se_fifo", 500, 260),
        ("OpenBox2Lam_v3(k=5)", make_open_box_v3(5, 5), "se_fifo", 600, 260),
        ("OpenBox2Lam_v3(k=4)", make_open_box_v3(4, 4), "se_cbv", 500, 260),
        ("OpenBox2Lam_v3(k=4)", make_open_box_v3(4, 4), "fifo", 500, 220),
        ("OpenBox2Lam_v3(k=4)", make_open_box_v3(4, 4), "se_dpn", 500, 220),
        (fa_fifo_champ["name"], json.loads(fa_fifo_champ["term_db"]), "fifo", 420, 250),
    ]
    bat_a_m2p_rows: List[Dict[str, Any]] = []
    for nm, tm, sc, ms, rc in m2p_slate:
        m2r = run_mode2plus_vs_rationalnet(nm, tm, sc, max_steps=ms, rat_cap=rc, time_cap_s=3.5, max_pl=2000)
        bat_a_m2p_rows.append(m2r)
        print(
            f"  [M2+] {nm:32s} [{sc:7s}] u={m2r['u']:3d} rat={m2r['rat_steps_verified']:3d}(0mm) | "
            f"STR={m2r['D_strahler_1Q']:2d} 1Q={m2r['max_1q_gate_miss']:3d} W={m2r['W_table']:3d} | "
            f"canon(pcs={m2r['max_canon_pcs']:4d}, ge1={m2r['max_canon_ge1']:4d}, y1b={m2r['max_canon_y1_bits']:4d}) "
            f"stop={m2r['stop_reason']} ({m2r['wall_ms']}ms)",
            flush=True,
        )

    # -------------------------------------------------------------------------
    # BATTERY B: `68B3` HIGHWAY #4 & HYBRID `H4 + Mode 2` vs ALL `68G1` BREACHES!
    # -------------------------------------------------------------------------
    print("\n" + "=" * 135)
    print("[BATTERY B] `68B3` Highway #4 (`SymbolicCombSolver`) & Hybrid `H4 + Mode 2` vs ALL `68G1` LIFO/Inner/Outer Breaches!")
    print("=" * 135, flush=True)

    res67 = json.loads((ROOT / "sprint_67" / "06_strahler3_adversarial_falsifier_siege" / "strahler3_siege_results.json").read_text(encoding="utf-8"))
    v1_67 = {r["name"]: json.loads(r["term_db"]) for r in res67["rust_siege"]["vector1_cascading_compilation"]}
    tc_k4_s3_w1_sc1 = json.loads("[[[[[[[[[1,[[0,[[[[[0,[6,2]],[[2,[[3,2],0]]]]]]]]]],[[[0,[[[1,0]]]],[[2,[[[[[[[0,[0]]],[1]]],0]],0]]]]]],[[[[[0,0]],[[[[0,0]],[[5,[4,[[2,[4,0]]]]],0]]]]]]]],[[[[[1]],0],[0]]]]],[0,0]]],[[[1,[1,0]]]]]")

    b_slate: List[Tuple[str, Any, str, int, int, bool, Dict[str, Any]]] = [
        ("TinyChurchBF(k4,s3,w1,sc1)", tc_k4_s3_w1_sc1, "lifo", 550, 280, True, {"M2_STR": 3, "M2_1Q": 9, "M2_W": 19, "M2plus_STR": 3}),
        ("TinyChurchBF(k4,s4,w2,sc1)", v1_67["TinyChurchBF(k4,s4,w2,sc1)"], "lifo", 650, 240, True, {"M2_STR": 3, "M2_1Q": 17, "M2_W": 33, "M2plus_ge1": 1614}),
        ("TinyChurchBF(k8,s8,w2,sc1)", v1_67["TinyChurchBF(k8,s8,w2,sc1)"], "lifo", 700, 220, False, {"M2_STR": 7, "M2_1Q": 256, "M2_W": 396}),
        ("TinyChurchBF(k8,s8,w2,sc2)", v1_67["TinyChurchBF(k8,s8,w2,sc2)"], "lifo", 700, 220, False, {"M2_STR": 7, "M2_1Q": 256, "M2_W": 521}),
        ("TinyChurchBF(k8,s8,w2,sc1)", v1_67["TinyChurchBF(k8,s8,w2,sc1)"], "inner", 700, 220, False, {"M2_STR": 7, "M2_1Q": 256, "M2_W": 396}),
    ]
    for k in range(2, 11):
        b_slate.append((
            f"OpenBox2Lam_v1(k={k},s={k})",
            hqv.make_open_box_2lam(1, k, k),
            "outer",
            450 + 60 * k,
            200 if k <= 4 else (140 if k <= 6 else 100),
            k <= 4,
            {"M2_breach": True},
        ))
    for k in [1, 2, 3, 4, 5, 6, 8, 10]:
        tm_c = h4mod.make_casc_utlc_bf(k)
        b_slate.append((f"CascUTLC_BF(k={k})", tm_c, "lifo", 350 + 60 * k, 180 if k <= 4 else 110, k <= 4, {}))
        b_slate.append((f"CascUTLC_BF(k={k})", tm_c, "outer", 350 + 60 * k, 180 if k <= 4 else 110, k <= 4, {}))

    bat_b_rows: List[Dict[str, Any]] = []
    for nm, tm, sc, ms, rc, rf, ref68 in b_slate:
        res = run_highway4_suite_item(nm, tm, sc, max_steps=ms, rat_cap=rc, run_hybrid_m2=True, run_flat=rf, time_cap_s=2.5, op_cap=65_000)
        res["ref_68g1"] = ref68
        bat_b_rows.append(res)
        hy = res["hybrid_h4_m2"]
        fl = res["flat_baseline"]
        fl_s = f"Flat:W={fl['W_flat']:3d},ops={fl['ops_flat']:5d}" if fl else "Flat:ref68G1"
        print(
            f"  {nm:28s} [{sc:5s}] u={res['u']:4d} pn={res['pn']:3d} | "
            f"H4: W={res['W_h4']:4d} miss={res['max_miss_h4']:4d} ops={res['ops_h4']:6d} jmp={res['comb_orbit_jumps']:2d} skip={res['comb_orbit_steps_skipped']:5d} ({res['wall_h4_ms']:6.1f}ms,to={res['timed_out']}) | "
            f"H4+M2: W={hy['W_h4_m2']:4d} ops={hy['ops_h4_m2_total']:6d} cl={hy['clamps_total']:3d} ({hy['wall_ms']:6.1f}ms) | "
            f"{fl_s} | Rat={res['rat_steps_verified']}(0mm)",
            flush=True,
        )

    # -------------------------------------------------------------------------
    # BATTERY C: RED-TEAM SIEGE TO BREAK HIGHWAY #4 ON REAL CLOSED UTLC!
    # -------------------------------------------------------------------------
    print("\n" + "=" * 135)
    print("[BATTERY C] RED-TEAM SIEGE TO BREAK HIGHWAY #4 (`SymbolicCombSolver`) ON REAL CLOSED UTLC!")
    print("=" * 135, flush=True)

    c_slate: List[Tuple[str, str, Any, str, int, int, bool]] = []

    # C1: Heterogeneous 2-bump Thue-Morse Comb (`BUMP_BF_1` + `BUMP_BF_2`, k=2..8)
    for k in range(2, 9):
        c_slate.append(("C1_ThueMorse", f"ThueMorseComb_BF(k={k})", make_thue_morse_comb_casc(k, k, 2, 2), "fifo", 120 + 60 * k, 200 if k <= 5 else 130, k <= 5))
    c_slate.append(("C1_ThueMorse", "ThueMorseComb_BF(k=6)", make_thue_morse_comb_casc(6, 6, 2, 2), "lifo", 520, 180, False))

    # C2: Aperiodic Fibonacci 2-bump Comb (`BUMP_BF_1` + `BUMP_BF_2`, k=3..9)
    for k in range(3, 10):
        c_slate.append(("C2_Fibonacci", f"FibComb_BF(k={k})", make_fib_comb_casc(k, min(k, 7), 2), "fifo", 140 + 55 * k, 200 if k <= 6 else 130, k <= 6))

    # C3: Irregular-Weight `SUBSET-SUM` Combs wrapped in `CascUTLC` (`FIFO` & `LIFO`)
    for w_lbl, ws in [
        ("pow2p1_n4", [1, 3, 7, 17]),
        ("pow2p1_n5", [1, 3, 7, 17, 37]),
        ("pow2p1_n6", [1, 3, 7, 17, 37, 81]),
        ("pow2p1_n7", [1, 3, 7, 17, 37, 81, 167]),
        ("prime_n5", [2, 3, 5, 7, 11]),
        ("prime_n6", [2, 3, 5, 7, 11, 13]),
        ("overlap_fib6", [1, 1, 2, 3, 5, 8]),
    ]:
        s_it = len(ws)
        tm_ss = make_subset_sum_casc(ws, s_it, 2, bump_alt=False)
        c_slate.append(("C3_SubsetSum_Casc", f"SS_Casc({w_lbl},s={s_it})", tm_ss, "fifo", 200 + 65 * s_it, 200 if s_it <= 5 else 150, s_it <= 5))
        if w_lbl in ("pow2p1_n5", "pow2p1_n6", "prime_n6"):
            c_slate.append(("C3_SubsetSum_Casc", f"SS_Casc({w_lbl},s={s_it})", tm_ss, "lifo", 250 + 65 * s_it, 160, False))
        if w_lbl in ("pow2p1_n4", "pow2p1_n5", "pow2p1_n6"):
            tm_ssa = make_subset_sum_casc(ws, s_it, 2, bump_alt=True)
            c_slate.append(("C3_SubsetSum_Alt", f"SS_AltCasc({w_lbl},s={s_it})", tm_ssa, "fifo", 200 + 65 * s_it, 180, s_it <= 5))

    # C4: `BFLW` Commutator Combs
    for k in range(2, 8):
        c_slate.append(("C4_BFLW_Comm", f"BFLW_CommComb_v0(k={k})", make_bflw_comm_comb_casc(k, k, 0), "fifo", 160 + 65 * k, 180 if k <= 5 else 120, k <= 5))
        c_slate.append(("C4_BFLW_Signed", f"BFLW_SignedComb_v1(k={k})", make_bflw_comm_comb_casc(k, k, 1), "fifo", 160 + 65 * k, 180 if k <= 5 else 120, k <= 5))

    # C5: Non-Stationary Double-Bump Orbits
    for v in (0, 1, 2):
        for k in [3, 4, 5, 6, 7]:
            c_slate.append((f"C5_NonStat_v{v}", f"NonStatDouble_v{v}(k={k})", make_nonstat_double_bump_casc(k, k, v), "fifo", 160 + 65 * k, 180 if k <= 5 else 120, k <= 5))

    # C6: `TinyChurchMixed_BF` under BOTH `FIFO` & `LIFO`
    for v in (0, 1):
        for km, sm in [(4, 4), (8, 8)]:
            tm_m = make_tiny_church_mixed(km, sm, v)
            for sc in ("fifo", "lifo"):
                c_slate.append((f"C6_TinyChurchMixed_v{v}", f"TinyChurchMixed_v{v}(k{km},s{sm})", tm_m, sc, 750, 220, km == 4))

    # C7: Battery-A Breakers (`LiftBand2_BlockedG_Casc` & `OpenBox2Lam_v3`) vs Highway #4!
    for k in [3, 4, 5, 6]:
        c_slate.append(("C7_BatA_vs_H4", f"LiftBand2_BlockedG_Casc(k={k})", make_liftband2_blockedg_casc(k, k, 1, "C2"), "fifo", 500 + 120 * k, 180, k <= 4))
        c_slate.append(("C7_BatA_vs_H4", f"OpenBox2Lam_v3(k={k})", make_open_box_v3(k, k), "se_fifo", 500 + 120 * k, 180, k <= 4))

    bat_c_rows: List[Dict[str, Any]] = []
    for fam, nm, tm, sc, ms, rc, rf in c_slate:
        res = run_highway4_suite_item(nm, tm, sc, max_steps=ms, rat_cap=rc, run_hybrid_m2=True, run_flat=rf, time_cap_s=2.5, op_cap=65_000)
        res["family"] = fam
        bat_c_rows.append(res)
        hy = res["hybrid_h4_m2"]
        fl = res["flat_baseline"]
        fl_s = f"Flat:W={fl['W_flat']:3d},ops={fl['ops_flat']:5d}" if fl else "Flat:-"
        print(
            f"  [{fam:19s}] {nm:30s} [{sc:7s}] u={res['u']:3d} | "
            f"H4: W={res['W_h4']:4d} miss={res['max_miss_h4']:4d} ops={res['ops_h4']:6d} jmp={res['comb_orbit_jumps']:2d} ({res['wall_h4_ms']:6.1f}ms,to={res['timed_out']}) | "
            f"H4+M2: W={hy['W_h4_m2']:3d} ops={hy['ops_h4_m2_total']:5d} | "
            f"{fl_s} | Rat={res['rat_steps_verified']}(0mm)",
            flush=True,
        )

    # Cross-verify top Battery-C Highway-#4 breakers under `FIFO/se_fifo/se_dpn + Mode 2` vs exact `RationalNet`!
    c_sorted = sorted(bat_c_rows, key=lambda r: (r["W_h4"], r["ops_h4"]), reverse=True)
    top_c_breakers = [r for r in c_sorted if r["W_h4"] >= 20 or r["ops_h4"] >= 15000]
    bat_c_se_checks: List[Dict[str, Any]] = []
    print(f"\n[BATTERY C — DEFENSE CHECK] `FIFO/se_fifo/se_dpn + Mode 2` vs exact RationalNet on Top Highway-#4 Breakers:", flush=True)
    seen_c_nm = set()
    for r in top_c_breakers:
        if r["name"] in seen_c_nm or len(seen_c_nm) >= 10:
            continue
        seen_c_nm.add(r["name"])
        tm = json.loads(r["term_db"])
        for sc in ("fifo", "se_fifo", "se_dpn"):
            vr = verify_mode2_vs_rationalnet(r["name"], tm, sc, min(r["u"], 350))
            vr["orig_H4_W"] = r["W_h4"]
            vr["orig_H4_ops"] = r["ops_h4"]
            vr["orig_sched"] = r["sched"]
            bat_c_se_checks.append(vr)
            print(
                f"  [M2 Defense] {r['name']:30s} [{sc:7s}] | Orig H4({r['sched']}): W={r['W_h4']:4d} ops={r['ops_h4']:6d} -> "
                f"M2({sc}): STR={vr['D_strahler_1Q']:2d} 1Q={vr['max_1q_gate_miss']:3d} W={vr['W_table']:3d} (Rat={vr['rat_steps_verified']}, 0mm)",
                flush=True,
            )

    wall_total = round(time.perf_counter() - T0, 3)

    out = {
        "status": "ALL_CHECKS_PASSED" if TOTAL_MISMATCHES == 0 else "MISMATCH_FOUND",
        "total_mismatches": TOTAL_MISMATCHES,
        "total_rational_net_steps_verified": TOTAL_RAT_STEPS,
        "total_rational_net_pn_checks": TOTAL_RAT_PN_CHECKS,
        "wall_total_s": wall_total,
        "battery_a": {
            "rust_summary": {
                "total_all_runs": rust_a["total_all_runs"],
                "total_mode2_runs": rust_a["total_mode2_runs"],
                "m0_m2_hash_mismatches": rust_a["m0_m2_hash_mismatches"],
                "per_sched_summary": rust_a["per_sched_summary"],
                "hist_rnd_fifo": rust_a["hist_rnd_fifo"],
                "hist_rnd_se": rust_a["hist_rnd_se"],
                "hist_evo_fifo": rust_a["hist_evo_fifo"],
                "hist_evo_se": rust_a["hist_evo_se"],
                "rust_wall_s": rust_a["wall_s"],
            },
            "high_k_scaling_ladders": scaling_rows,
            "rationalnet_verified_champions": bat_a_rat_rows,
            "ideal_mode2plus_oracle": bat_a_m2p_rows,
        },
        "battery_b_highway4_vs_68g1_breaches": bat_b_rows,
        "battery_c_redteam_break_highway4": {
            "siege_runs": bat_c_rows,
            "top_breakers_m2_defense": bat_c_se_checks,
        },
    }
    out_path = HERE / "boss1_crucible_results.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")

    print("\n" + "=" * 135)
    print(f"[CRUCIBLE COMPLETE] STATUS={out['status']} | RatSteps={TOTAL_RAT_STEPS} | RatPNs={TOTAL_RAT_PN_CHECKS} | Mismatches={TOTAL_MISMATCHES} | Wall={wall_total}s")
    print(f"Saved: {out_path}")
    print("=" * 135, flush=True)
    assert TOTAL_MISMATCHES == 0


if __name__ == "__main__":
    main()
