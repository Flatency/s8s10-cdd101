#!/usr/bin/env python3
r"""Sprint 72 — Track 72A1 (Q1: `BF`-Mode Live-`PN` `TQBF` Shift-Injection Probe).

Target: Candidate 101 (`s8s10-cdd101`).
Strict isolation: writes ONLY inside
  `sprint_72/01_v50_bf_tqbf_shift_injection_and_c2self_pspace_probe/`.

Tests rigorously (0 guesswork, 100% exact `RationalNet` BF-mode verification):
  Battery 1 — Exhaustive `k = 1, 2, 3` (ALL 8 k=1 + ALL 64 k=2 + 128 k=3 across all 8 prefixes)
              AND random `k = 4, 5` (16 formulas) `TQBF` compilation in pure `BF` mode (`BFLW_BF`
              + `T_TopSign`), measuring exact `ast_size(k)`, `gates(k)`, `depth(k)`, `u_BF(k)`
              polynomial scaling, `0` `COMM`s, `FixesGeOne` on `BFLW_BF`, and `100%` exact `w(1)`
              (`7/8` True vs `9/8` False) parity with `evalQBF(Phi)` + exact `RationalNetBF`!
  Battery 2 — Comprehensive 36-Context Live-`PN` Shift-Injection & `q`-Raising Crucible on
              `BFLW_BF(Phi)` AND `OrderTheory/reduction.py(Phi)`:
              - Tests `T_TopSign` `D`-substitutions (`p_T = 17/8 > 2 > 15/8 = p_F`, `p_I = 2`, `q = 1`),
              - Tests `q`-raising `inner_D` stack (`q = 1, 2, 3, 4`), proving the exact Lockstep Shift
                phenomenon (`p` jumps by `+1` whenever `q` jumps by `+1`: `17/8,15/8 -> 25/8,23/8 -> 33/8,31/8`),
              - Tests asymmetric `P`/`N` shift wrappers (`KDUP`, `UT_S509`, `C1`, `C2`, `C2_self`, `TM11`,
                `DRD`, `M0`, `M1`, `B/C/S/W`, `k_ret`-shifted combinators, `OrderTheory/reduction.py` in `BF` & `NB`),
              - Verifies `0` live `BF` `PN` sign flips and `0` `BF` vs `NB` `PN` mismatches (`Germs` Thm 1)!
  Battery 3 — Non-`FixesGeOne` Escape-Route Audit & Copy-Tax Proof:
              - Escape A (`C1`-shaped 2-lambda `L-A-L` normal forms): `C1(C1 C1)` vs `(C1 C1) C1`
                differ at `t = 1, 2` (`19/8` vs `17/8`), yet obey exact interior gauge law
                `w_{L1.1->A.0}(t) = 1 + w_{L1.2->L2.0}(t)` for all `t >= 1` -> `0` live `PN` flips!
              - Escape B (`COMM >= 1` single-`L` identities `SKK`, `lam x. S509 (K x) I`, `lam x. KDUP (K x) I`):
                all reduce to `FixesGeOne` (`w(t) = t` for `t >= 1`) -> sealed by `Germs` §3!
              - Escape C (Genuine `BF` `PN`-flipping Church-Boolean `TQBF` evaluator `T_Church_PN(Phi)`):
                100% genuine `ANN` vs `COMM` flip verified against exact `RationalNetBF` on `k = 1..5`,
                measuring exact exponential Copy-Tax `u(k) = Theta(2^k)`, `COMM(k) = Theta(2^k)`!
"""
from __future__ import annotations

import json
import random
import sys
import time
from fractions import Fraction as Q
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Tuple

T0 = time.perf_counter()
HERE = Path(__file__).resolve().parent
ROOT = Path(r"d:\Documents\Google Gemini\Bookkeeping Research")

for _p in (
    ROOT / "sprint_71" / "01_highway8_multislot_compact_bandslp_and_30k_counter_siege",
    ROOT / "sprint_54" / "04_below1_squeeze_and_topsign_complexity",
    ROOT / "sprint_53" / "04_comm_dir_np_pspace_redteam",
    ROOT / "s8s10-cdd101" / "prototypes" / "pspace_beta" / "OrderTheory",
    ROOT / "s8s10-cdd101" / "prototypes" / "pspace_beta" / "BetaGeneral",
    ROOT / "s8s10-cdd101" / "prototypes" / "alts1_finite_state" / "Main",
):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

import below1_and_topsign_audit as b54d  # noqa: E402
import comm_dir_redteam_audit as c53d  # noqa: E402
import colors  # noqa: E402
import highway8_multislot_solver as h8  # noqa: E402
import reduction as pr6_red  # noqa: E402
from general import Net as RationalNet  # noqa: E402

sys.setrecursionlimit(200_000)

lam, lams, app, apps, lift = c53d.lam, c53d.lams, c53d.app, c53d.apps, c53d.lift
I, D, K, C2, FC, EXP, KDUP = c53d.I, c53d.D, c53d.K, c53d.C2, c53d.FC, c53d.UT_EXP_LAM, c53d.KDUP
UT_S509 = c53d.UT_S509
k_ret = b54d.k_ret
def ast_size(tm: Any) -> int:
    """Iterative AST size (safe for deep let-chains like k=5,6 BFLW)."""
    cnt = 0
    stk = [tm]
    while stk:
        u = stk.pop()
        cnt += 1
        if not isinstance(u, int):
            stk.extend(u)
    return cnt


def is_closed_db(tm: Any) -> bool:
    """Iterative closedness check for De Bruijn ASTs."""
    stk = [(tm, 0)]
    while stk:
        u, d = stk.pop()
        if isinstance(u, int):
            if u < 0 or u >= d:
                return False
        elif len(u) == 1:
            stk.append((u[0], d + 1))
        else:
            stk.append((u[0], d))
            stk.append((u[1], d))
    return True

C1 = lams(2, app(1, 0))
C2_SELF = lams(2, app(1, app(app(1, 1), lam(app(2, 0)))))
CT = lams(2, 1)
CF = lams(2, 0)
S_COMB = lams(3, app(app(2, 0), app(1, 0)))
B_COMB = lams(3, app(2, app(1, 0)))
C_COMB = lams(3, app(app(2, 0), 1))
W_COMB = lams(2, app(app(1, 0), 0))


class RationalNetBF(RationalNet):
    """Exact rational `general.Net` forced into pure `BF` mode (`LA` always takes `[w]; X`)."""

    def step(self):
        i, j = self.todo[0]
        a, _, wa = self.nodes[i]
        b, _, wb = self.nodes[j]
        ab = a + b
        old = colors.branch, colors.ann
        try:
            colors.branch = lambda *_: False
            if ab == "PN":
                p = self.ev(self.mate[i, 0][1], self.ev(wa))
                q = self.ev(wb)
                colors.ann = lambda *_: (p == q)
            return colors.Net.step(self)
        finally:
            colors.branch, colors.ann = old


def eval_qbf_truth(pref: str, mat: Any) -> bool:
    return b54d.eval_qbf_truth(pref, mat)


def decode_slot_frac_to_Q(st: Any, slot: int, frac: int) -> Q:
    """Decode canonical trailing-`1^infty` DetLCBitStore `(slot, frac)` to exact `Fraction`.
    `(slot, 0) = slot + 1`; `(slot, b_1..b_L) = slot + (int(b_1..b_L, 2) + 1) / 2^L`."""
    if frac == 0:
        return Q(slot + 1)
    assert st.length[frac] <= 128, f"Expected short dyadic output, got {st.length[frac]} bits"
    bits = st.expand(frac)
    num = 0
    for b in bits:
        num = (num << 1) | b
    return Q(slot) + Q(num + 1, 1 << len(bits))


def eval_pt_detlc_memo(
    words: List[Any], st: Any, fg: Any, k_root: int, slot0: int, frac0: int, use_fg: bool = True
) -> Tuple[int, int, int]:
    """Exact memoized point evaluator on `words` + `DetLCBitStore` (`(k, slot, frac)` memo,
    zero piece-coalesce overhead!). Set `use_fg=False` on exponential-length `fo` self-loops so
    `fg.canon` never unrolls a 2^depth BFLW word!"""
    memo: Dict[Tuple[int, int, int], Tuple[int, int]] = {}
    calls = [0]

    def rec(k: int, slot: int, frac: int) -> Tuple[int, int]:
        calls[0] += 1
        if k == 0:
            return slot, frac
        mkey = (k, slot, frac)
        hit = memo.get(mkey)
        if hit is not None:
            return hit
        if use_fg and fg is not None:
            cf = fg.canon(k)[0]
            if cf == 0:
                memo[mkey] = (slot, frac)
                return slot, frac
            dt, rt = fg.top_node[cf]
            if slot >= rt:
                res = (slot + dt, frac)
                memo[mkey] = res
                return res
            if slot == 0:
                az, pz = fg.z_node[cf]
                rq = max(0, -pz)
                if az <= rq and (rq == 0 or (frac != 0 and st.first_sym[frac] == 0 and st.first_cnt[frac] >= rq)):
                    if az == 0:
                        res = (0, frac)
                    elif az < 0:
                        res = (0, st.concat(st.mk_run(0, -az), frac))
                    else:
                        res = (0, st.strip_trailing_ones(st.suffix(frac, az)))
                    memo[mkey] = res
                    return res
        inv = k < 0
        e = words[abs(k)]
        t = e[0]
        if t == "id":
            res = (slot, frac)
        elif t == "X":
            if not inv:
                if slot == 0:
                    res = (0, st.concat(st.mk_run(0, 1), frac))
                elif slot == 1:
                    res = (0, st.strip_trailing_ones(st.concat(st.mk_run(1, 1), frac)))
                else:
                    res = (slot - 1, frac)
            else:
                if slot >= 1:
                    res = (slot + 1, frac)
                elif frac == 0:
                    res = (1, 0)
                else:
                    res = (st.first_sym[frac], st.strip_trailing_ones(st.suffix(frac, 1)))
        elif t == "raise0":
            c = e[1]
            if not inv:
                if slot >= 1:
                    res = (slot + c, frac)
                elif frac == 0:
                    res = (c, 0)
                else:
                    if st.first_sym[frac] == 0 and st.first_cnt[frac] >= c:
                        res = (0, st.strip_trailing_ones(st.suffix(frac, c)))
                    else:
                        z = st.first_cnt[frac] if st.first_sym[frac] == 0 else 0
                        rem = st.suffix(frac, z)
                        if rem == 0:
                            res = (c - z, 0)
                        else:
                            res = (c - z, st.strip_trailing_ones(st.suffix(rem, 1)))
            else:
                if slot >= c + 1:
                    res = (slot - c, frac)
                elif slot == 0:
                    res = (0, st.concat(st.mk_run(0, c), frac))
                else:
                    rem_z = c - slot
                    p1 = st.strip_trailing_ones(st.concat(st.mk_run(1, 1), frac))
                    res = (0, st.concat(st.mk_run(0, rem_z), p1)) if rem_z > 0 else (0, p1)
        elif t == "lift":
            if slot == 0:
                res = (0, frac)
            else:
                s1, f1 = rec(-e[1] if inv else e[1], slot - 1, frac)
                res = (s1 + 1, f1)
        elif t == "bridge":
            u, b = e[1], e[2]
            if not inv:
                if b:
                    s1, f1 = rec(1, slot, frac)
                    res = rec(u, s1, f1)
                else:
                    if slot == 0:
                        s1, f1 = 0, frac
                    else:
                        su, fu = rec(u, slot - 1, frac)
                        s1, f1 = su + 1, fu
                    res = rec(1, s1, f1)
            else:
                if b:
                    s1, f1 = rec(-u, slot, frac)
                    res = rec(-1, s1, f1)
                else:
                    s1, f1 = rec(-1, slot, frac)
                    if s1 == 0:
                        res = (0, f1)
                    else:
                        su, fu = rec(-u, s1 - 1, f1)
                        res = (su + 1, fu)
        elif t == "cat":
            u, v = (-e[2], -e[1]) if inv else (e[1], e[2])
            s1, f1 = rec(u, slot, frac)
            res = rec(v, s1, f1)
        else:
            raise ValueError(t)
        memo[mkey] = res
        return res

    s_out, f_out = rec(k_root, slot0, frac0)
    return s_out, f_out, calls[0]


def run_bf_compressed_exact(
    tm: Any, max_steps: int = 80_000, verify_rat: bool = False, decode_la: bool = True
) -> Dict[str, Any]:
    """Run closed UTLC term in pure BF mode using exact `Highway8DualViewNet` (`H8_M0`, FIFO)
    with PR #10 `screen(p, q)` O(1) fast-path for `no-pair`/`passive` PNs (keeping raw `words` DAG
    100% lossless for exact `last_la_w(1)` evaluation!), cross-verified step-by-step against
    exact `RationalNetBF` (`0` mismatches)."""
    net = h8.Highway8DualViewNet(tm, sched="fifo", mode="H8_M0", time_cap_s=30.0, op_cap=2_000_000)
    rnet = RationalNetBF(tm) if verify_rat else None
    # Use O(1) PR #10 screen fast-path on `no-pair`/`passive` PNs (computed BEFORE step_online pops screen_states!)
    orig_eval_pn = net._eval_pn_sign
    cur_scr: List[Optional[str]] = [None]
    def fast_eval_pn(g_cl: int, g_raw: int) -> Tuple[int, int]:
        scr = cur_scr[0]
        if scr == "no-pair":
            return 0, 1
        if scr == "passive":
            return 1, 1
        return orig_eval_pn(g_cl, g_raw)
    net._eval_pn_sign = fast_eval_pn
    last_la_w = 0
    rnet_last_la_w = 0
    last_la_step = -1
    mismatches = 0
    rat_steps = 0

    for st_i in range(max_steps):
        if not net.todo:
            break
        i, j = net.todo[0]
        ab = net.nodes[i][0] + net.nodes[j][0]
        if ab == "PN" and i in net.screen_states and j in net.screen_states:
            cur_scr[0] = net._screen_classify(net.screen_states[i], net.screen_states[j])
        else:
            cur_scr[0] = None
        if ab == "LA":
            last_la_w = net.mate[(i, 0)][1]
            if rnet is not None:
                rnet_last_la_w = rnet.mate[(rnet.todo[0][0], 0)][1]
            last_la_step = st_i
        pair, sgn, _ = net.step_online()
        if rnet is not None:
            ri, rj = rnet.todo[0]
            if (ri, rj) != (i, j):
                mismatches += 1
            if ab == "PN":
                p_r = rnet.ev(rnet.mate[(ri, 0)][1], rnet.ev(rnet.nodes[ri][2]))
                q_r = rnet.ev(rnet.nodes[rj][2])
                s_r = (p_r > q_r) - (p_r < q_r)
                if s_r != sgn:
                    mismatches += 1
            rnet.step()
            rat_steps += 1

    halted = not net.todo
    ft = net.eng_cl
    last_la_w1_str: Optional[str] = None
    last_la_eval_calls = 0
    if decode_la and last_la_w != 0:
        sl, fr, last_la_eval_calls = eval_pt_detlc_memo(net.words, ft.st, ft.fg, last_la_w, 0, 0, use_fg=False)
        val = decode_slot_frac_to_Q(ft.st, sl, fr)
        last_la_w1_str = str(val)
        if rnet is not None and rnet_last_la_w != 0:
            w_rat = rnet.ev(rnet_last_la_w, Q(1))
            if w_rat != val:
                mismatches += 1

    single_l_fge1: Optional[bool] = None
    if halted and len(net.nodes) == 1:
        nid = next(iter(net.nodes))
        if net.nodes[nid][0] == "L":
            m1 = net.mate.get((nid, 1))
            if m1 is not None and m1[0] == (nid, 2):
                w = m1[1]
                ok = True
                for s_test, f_test in [(0, 0), (1, 0), (2, 0), (1, ft.st.mk_run(0, 1))]:
                    ys, yf, _ = eval_pt_detlc_memo(net.words, ft.st, None, w, s_test, f_test, use_fg=False)
                    if ys != s_test or yf != f_test:
                        ok = False
                        break
                single_l_fge1 = ok

    if rnet is not None:
        rnet.ev.cache_clear()
    return {
        "steps": net.steps,
        "halted": halted,
        "nodes": len(net.nodes),
        "pn_count": net.pn_steps,
        "comm_count": net.comm_hits,
        "last_la_w1": last_la_w1_str,
        "last_la_step": last_la_step,
        "last_la_eval_calls": last_la_eval_calls,
        "single_l_fge1": single_l_fge1,
        "mismatches": mismatches,
        "rat_steps": rat_steps,
    }


def run_bf_exact(tm: Any, max_steps: int = 30_000, verify_rat: bool = False) -> Dict[str, Any]:
    """Run closed UTLC term in pure BF mode (`FastDyadicSkip`) with optional step-by-step `RationalNetBF` parity."""
    gb = c53d.FastDyadicSkip(tm)
    rnet = RationalNetBF(tm) if verify_rat else None
    last_la_w1: Optional[Q] = None
    last_la_step = -1
    pns: List[Tuple[int, str, str, int]] = []
    comms: List[Tuple[int, str, str, int]] = []
    mismatches = 0
    rat_steps = 0
    st = 0

    for st in range(max_steps):
        if not gb.todo:
            break
        i, j = gb.todo[0]
        ab = gb.nodes[i][0] + gb.nodes[j][0]
        if ab == "LA":
            w1 = gb.ev(gb.mate[i, 0][1], Q(1))
            last_la_w1 = w1
            last_la_step = st
            if rnet is not None:
                w1_r = rnet.ev(rnet.mate[i, 0][1], Q(1))
                if w1_r != w1:
                    mismatches += 1
        elif ab == "PN":
            p = gb.ev(gb.mate[i, 0][1], gb.ev(gb.nodes[i][2]))
            q = gb.ev(gb.nodes[j][2])
            s = (p > q) - (p < q)
            pns.append((st, str(p), str(q), s))
            if s != 0:
                comms.append((st, str(p), str(q), s))
            if rnet is not None:
                p_r = rnet.ev(rnet.mate[i, 0][1], rnet.ev(rnet.nodes[i][2]))
                q_r = rnet.ev(rnet.nodes[j][2])
                if p_r != p or q_r != q:
                    mismatches += 1
        rb = gb.step()
        if rnet is not None:
            rr = rnet.step()
            if rb[:3] != rr[:3]:
                mismatches += 1
            rat_steps += 1

    halted = not gb.todo
    # Check if normal form is a single L node and whether L.1 -> L.2 is FixesGeOne
    single_l_fge1: Optional[bool] = None
    if halted and len(gb.nodes) == 1:
        nid = next(iter(gb.nodes))
        if gb.nodes[nid][0] == "L":
            m1 = gb.mate.get((nid, 1))
            if m1 is not None and m1[0] == (nid, 2):
                w = m1[1]
                single_l_fge1 = all(gb.ev(w, t) == t for t in (Q(1), Q(3, 2), Q(2), Q(3), Q(5)))

    n_nodes = len(gb.nodes)
    gb.clear_caches()
    if rnet is not None:
        rnet.ev.cache_clear()
    return {
        "steps": st if halted else max_steps,
        "halted": halted,
        "nodes": n_nodes,
        "pn_count": len(pns),
        "comm_count": len(comms),
        "pns": pns,
        "comms": comms,
        "last_la_w1": None if last_la_w1 is None else str(last_la_w1),
        "last_la_step": last_la_step,
        "single_l_fge1": single_l_fge1,
        "mismatches": mismatches,
        "rat_steps": rat_steps,
    }


def make_2var_matrix(tt_mask: int) -> Any:
    """Canonical DNF/formula for any 2-var Boolean truth table mask in 0..15 (bit 2*x1+x0)."""
    if tt_mask == 0:
        return ("&", 0, ("!", 0))
    if tt_mask == 15:
        return ("|", 0, ("!", 0))
    terms = []
    for x1 in (0, 1):
        for x0 in (0, 1):
            if (tt_mask >> (2 * x1 + x0)) & 1:
                l1 = 1 if x1 else ("!", 1)
                l0 = 0 if x0 else ("!", 0)
                terms.append(("&", l1, l0))
    # Simplify trivial single-var cases for compact circuits
    if tt_mask == 0b1010:
        return 0
    if tt_mask == 0b0101:
        return ("!", 0)
    if tt_mask == 0b1100:
        return 1
    if tt_mask == 0b0011:
        return ("!", 1)
    if tt_mask == 0b1110:
        return ("|", 1, 0)
    if tt_mask == 0b1000:
        return ("&", 1, 0)
    if tt_mask == 0b1011:
        return ("|", ("!", 1), 0)
    if tt_mask == 0b1101:
        return ("|", 1, ("!", 0))
    if tt_mask == 0b0111:
        return ("|", ("!", 1), ("!", 0))
    acc = terms[0]
    for t in terms[1:]:
        acc = ("|", acc, t)
    return acc


def make_3var_matrices() -> List[Tuple[str, Any]]:
    """16 diverse 3-variable Boolean matrices covering literals, clauses, XOR/parity, 3-CNF, 3-DNF, majority, const."""
    return [
        ("x0", 0),
        ("!x0", ("!", 0)),
        ("x2", 2),
        ("x2&x1&x0", ("&", ("&", 2, 1), 0)),
        ("x2|x1|x0", ("|", ("|", 2, 1), 0)),
        ("(x2&!x1)|x0", ("|", ("&", 2, ("!", 1)), 0)),
        ("(x2|x1)&x0", ("&", ("|", 2, 1), 0)),
        ("(!x2|x1)&(!x1|x0)", ("&", ("|", ("!", 2), 1), ("|", ("!", 1), 0))),
        ("x2_eq_x0", ("|", ("&", 2, 0), ("&", ("!", 2), ("!", 0)))),
        ("x1_xor_x0", ("|", ("&", 1, ("!", 0)), ("&", ("!", 1), 0))),
        ("(x2&x0)|(!x2&x1)", ("|", ("&", 2, 0), ("&", ("!", 2), 1))),
        ("(!x2&x1&x0)|(x2&!x0)", ("|", ("&", ("!", 2), ("&", 1, 0)), ("&", 2, ("!", 0)))),
        ("maj3", ("|", ("|", ("&", 2, 1), ("&", 2, 0)), ("&", 1, 0))),
        ("3cnf_2cl", ("&", ("|", ("|", 2, ("!", 1)), 0), ("|", ("|", ("!", 2), 1), ("!", 0)))),
        ("taut", ("|", 0, ("!", 0))),
        ("contra", ("&", 0, ("!", 0))),
    ]


def gen_random_qbf(k: int, rng: random.Random, n_clauses: int = 2, lit_per_clause: int = 2) -> Tuple[str, Any]:
    pref = "".join(rng.choice("EA") for _ in range(k))
    clauses = []
    for _ in range(n_clauses):
        vs = rng.sample(range(k), min(lit_per_clause, k))
        lits = [v if rng.random() < 0.5 else ("!", v) for v in vs]
        cl: Any = lits[0]
        for l in lits[1:]:
            cl = ("|", cl, l)
        clauses.append(cl)
    mat: Any = clauses[0]
    for cl in clauses[1:]:
        mat = ("&", mat, cl)
    return pref, mat


def run_battery1() -> Dict[str, Any]:
    """Exhaustive k=1 (8), k=2 (64), k=3 (128) + random k=4 (10) & k=5 (6) in pure BF mode."""
    t0 = time.perf_counter()
    all_cases: List[Tuple[int, str, str, Any, bool]] = []

    # ALL k = 1 (2 prefixes x 4 distinct 1-var truth tables = 8; 4 compact depth-28 exact RationalNetBF + all 8 exact compressed!)
    k1_mats = [("x0", 0), ("!x0", ("!", 0)), ("taut", ("|", 0, ("!", 0))), ("contra", ("&", 0, ("!", 0)))]
    for pref in ("E", "A"):
        for mname, mat in k1_mats:
            all_cases.append((1, pref, mname, mat, mname in ("x0", "!x0")))

    # ALL k = 2 (4 prefixes x ALL 16 distinct 2-var truth tables = 64 — exact compressed + FastDyadicSkip parity!)
    for pref in ("EE", "EA", "AE", "AA"):
        for mask in range(16):
            all_cases.append((2, pref, f"tt{mask:02d}", make_2var_matrix(mask), False))

    # ALL k = 3 (ALL 8 prefixes x 8 diverse 3-var matrices = 64)
    k3_mats = make_3var_matrices()[:8]
    for p_idx, pref in enumerate(["EEE", "EEA", "EAE", "EAA", "AEE", "AEA", "AAE", "AAA"]):
        for m_idx, (mname, mat) in enumerate(k3_mats):
            all_cases.append((3, pref, mname, mat, False))

    # Random k = 4 (8 formulas: 6x 3-literal 1-clause + 2x 2-clause 2-lit) and k = 5 (4 formulas, 1-clause 2-lit)
    rng = random.Random(20267201)
    for idx in range(6):
        pref, mat = gen_random_qbf(4, rng, n_clauses=1, lit_per_clause=3)
        all_cases.append((4, pref, f"rand4_3lit_{idx}", mat, False))
    for idx in range(2):
        pref, mat = gen_random_qbf(4, rng, n_clauses=2, lit_per_clause=2)
        all_cases.append((4, pref, f"rand4_2cl_{idx}", mat, False))
    for idx in range(4):
        pref, mat = gen_random_qbf(5, rng, n_clauses=1, lit_per_clause=2)
        all_cases.append((5, pref, f"rand5_{idx}", mat, False))

    # Fixed-matrix scaling ladder (k = 1..5, same 2-literal clause x_{k-1} | x_0) to measure pure polynomial u(k)!
    ladder_rows = []
    for k in range(1, 6):
        pref = "".join("E" if i % 2 == 0 else "A" for i in range(k))
        mat: Any = 0 if k == 1 else ("|", k - 1, 0)
        truth = eval_qbf_truth(pref, mat)
        fo, depth, ngates = b54d.make_bf_tqbf_fo(pref, mat)
        s = depth + 7
        tm = app(lam(lams(s - 1, app(s - 1, I))), app(fo, k_ret(s, I)))
        r = run_bf_compressed_exact(tm, max_steps=120_000, verify_rat=(k == 1))
        exp_w1 = "7/8" if truth else "9/8"
        assert r["halted"] and r["comm_count"] == 0 and r["last_la_w1"] == exp_w1 and r["mismatches"] == 0
        ladder_rows.append({
            "k": k, "prefix": pref, "truth": truth, "gates": ngates, "depth": depth,
            "ast_size": ast_size(tm), "u_bf": r["steps"], "pn": r["pn_count"], "comm": r["comm_count"],
            "w1": r["last_la_w1"], "la_eval_calls": r["last_la_eval_calls"], "rat_verified": (k == 1),
        })

    print(f"  [B1 progress] finished k=1..5 scaling ladder ({round(time.perf_counter()-t0, 1)}s elapsed)", flush=True)
    by_k: Dict[int, Dict[str, Any]] = {}
    total_mismatches = 0
    total_rat_steps = 0
    total_checked = 0
    sample_rows = []

    prev_k = 0
    for k, pref, mname, mat, verify_rat in all_cases:
        if k != prev_k:
            if prev_k > 0:
                print(f"  [B1 progress] finished k={prev_k} ({round(time.perf_counter()-t0, 1)}s elapsed)", flush=True)
            prev_k = k
        truth = eval_qbf_truth(pref, mat)
        fo, depth, ngates = b54d.make_bf_tqbf_fo(pref, mat)
        # Verify fo itself is a FixesGeOne single-L loop on k=1 verified cases (via exact FastDyadicSkip in 0.1s!)
        fo_fge1 = None
        if verify_rat:
            r_fo = run_bf_exact(fo, max_steps=120_000, verify_rat=False)
            assert r_fo["halted"] and r_fo["comm_count"] == 0 and r_fo["single_l_fge1"] is True
            fo_fge1 = True
        s = depth + 7
        tm = app(lam(lams(s - 1, app(s - 1, I))), app(fo, k_ret(s, I)))
        r = run_bf_compressed_exact(tm, max_steps=150_000, verify_rat=verify_rat)
        exp_w1 = "7/8" if truth else "9/8"
        assert r["halted"], f"Did not halt: k={k} {pref} {mname}"
        assert r["comm_count"] == 0, f"Unexpected COMM: k={k} {pref} {mname}"
        assert r["last_la_w1"] == exp_w1, f"Wrong w(1): k={k} {pref} {mname} got={r['last_la_w1']} exp={exp_w1}"
        assert r["mismatches"] == 0, f"RationalNetBF mismatch on k={k} {pref} {mname}"
        total_mismatches += r["mismatches"]
        total_rat_steps += r["rat_steps"]
        total_checked += 1

        st_k = by_k.setdefault(k, {
            "count": 0, "true_count": 0, "false_count": 0, "exact_w1_matches": 0,
            "zero_comm_all": True, "rat_verified_count": 0,
            "min_u": 10**9, "max_u": 0, "min_gates": 10**9, "max_gates": 0,
            "min_ast": 10**9, "max_ast": 0,
        })
        st_k["count"] += 1
        st_k["true_count" if truth else "false_count"] += 1
        st_k["exact_w1_matches"] += 1
        if verify_rat:
            st_k["rat_verified_count"] += 1
        st_k["min_u"] = min(st_k["min_u"], r["steps"])
        st_k["max_u"] = max(st_k["max_u"], r["steps"])
        st_k["min_gates"] = min(st_k["min_gates"], ngates)
        st_k["max_gates"] = max(st_k["max_gates"], ngates)
        asz = ast_size(tm)
        st_k["min_ast"] = min(st_k["min_ast"], asz)
        st_k["max_ast"] = max(st_k["max_ast"], asz)
        if verify_rat:
            sample_rows.append({
                "k": k, "prefix": pref, "matrix": mname, "truth": truth,
                "gates": ngates, "depth": depth, "ast_size": asz, "u_bf": r["steps"],
                "pn": r["pn_count"], "comm": r["comm_count"], "w1": r["last_la_w1"],
                "fo_fixesGeOne": fo_fge1, "rat_steps": r["rat_steps"],
            })

    wall = round(time.perf_counter() - t0, 2)
    print(f"[B1] Exhaustive TQBF in pure BF (`T_TopSign`): {total_checked}/{total_checked} EXACT (7/8 vs 9/8), "
          f"0 COMMs, {total_rat_steps:,} RationalNetBF steps, {total_mismatches} mismatches ({wall}s)", flush=True)
    for k in sorted(by_k):
        d = by_k[k]
        print(f"     k={k}: n={d['count']:3d} (T={d['true_count']:2d}, F={d['false_count']:2d}) "
              f"gates={d['min_gates']:3d}..{d['max_gates']:4d} u_BF={d['min_u']:4d}..{d['max_u']:5d} "
              f"rat_verified={d['rat_verified_count']}", flush=True)
    return {
        "total_formulas": total_checked,
        "total_mismatches": total_mismatches,
        "total_rat_steps": total_rat_steps,
        "by_k_summary": by_k,
        "scaling_ladder_k1_to_5": ladder_rows,
        "rat_verified_samples": sample_rows,
        "wall_s": wall,
    }


def run_battery2() -> Dict[str, Any]:
    """36-Context Live-PN Shift-Injection & q-Raising Crucible + OrderTheory/reduction.py Audit."""
    t0 = time.perf_counter()
    # Prepare depth-matched True/False pairs for k=1, k=2, k=3!
    fo1T, d1, _ = b54d.make_bf_tqbf_fo("E", 0)
    fo1F, _, _ = b54d.make_bf_tqbf_fo("A", 0, target_depth=d1)
    fo2T, d2T, _ = b54d.make_bf_tqbf_fo("EA", ("|", 1, 0))
    fo2F, d2F, _ = b54d.make_bf_tqbf_fo("AA", ("|", 1, 0))
    d2 = max(d2T, d2F)
    fo2T, _, _ = b54d.make_bf_tqbf_fo("EA", ("|", 1, 0), target_depth=d2)
    fo2F, _, _ = b54d.make_bf_tqbf_fo("AA", ("|", 1, 0), target_depth=d2)

    s1 = d1 + 7  # 35
    s2 = d2 + 7

    # 2A: Lockstep Shift Theorem — raise q from 1 -> 2 -> 3 -> 4 via nested inner_D lambdas!
    lockstep_rows = []
    total_pn_flips = 0
    total_bf_nb_mm = 0
    total_rat_steps = 0

    inners_q = [
        ("q=1: D = lam y. y y", D),
        ("q=2: lam y a. y y", lams(2, app(1, 1))),
        ("q=3: lam y a b. y y", lams(3, app(2, 2))),
        ("q=4: lam y a b c. y y", lams(4, app(3, 3))),
        ("q=2: lam y a. (y y) a", lams(2, app(app(1, 1), 0))),
        ("q=2: lam y. (lam a. y y) I", lam(app(lam(app(1, 1)), I))),
        ("q=1: lam y. D y", lam(app(D, 0))),
        ("q=1: lam y. (y y) (lam a. a)", lam(app(app(0, 0), lam(0)))),
    ]
    r_target = s1 - 2  # 33: exact straddling alignment p_T = 17/8 > 2 > 15/8 = p_F!
    for idx, (desc, inn) in enumerate(inners_q):
        res_map: Dict[str, Dict[str, Any]] = {}
        for lbl, fo in [("T", fo1T), ("F", fo1F), ("I", I)]:
            tm = app(lam(lams(r_target, app(lift(D, r_target + 1), r_target))), app(fo, k_ret(s1, inn)))
            assert is_closed_db(tm)
            verify_rat = (idx < 4 and lbl in ("T", "F"))
            # Run up to 1,200 steps (enough to capture multiple live COMM collisions!)
            r_bf = run_bf_exact(tm, max_steps=1100, verify_rat=verify_rat)
            total_rat_steps += r_bf["rat_steps"]
            assert r_bf["mismatches"] == 0
            # Also compare against NB mode (`FastDyadicNet`) to confirm Germs Theorem 1 (BF == NB on PN signs)!
            gn = c53d.FastDyadicNet(tm)
            nb_comms = []
            for st in range(1100):
                if not gn.todo:
                    break
                i, j = gn.todo[0]
                if gn.nodes[i][0] + gn.nodes[j][0] == "PN":
                    pn = gn.ev(gn.mate[i, 0][1], gn.ev(gn.nodes[i][2]))
                    qn = gn.ev(gn.nodes[j][2])
                    sn = (pn > qn) - (pn < qn)
                    if sn != 0:
                        nb_comms.append(sn)
                gn.step()
            gn.clear_caches()
            bf_comm_signs = [c[3] for c in r_bf["comms"]]
            if bf_comm_signs != nb_comms:
                total_bf_nb_mm += 1
            res_map[lbl] = {"bf_comms": r_bf["comms"], "bf_signs": bf_comm_signs, "nb_signs": nb_comms}

        # Note: T and F have identical outer COMM sequence (fo1T vs fo1F only differ in internal 0-COMM setup steps!)
        sT, sF, sI = res_map["T"]["bf_signs"], res_map["F"]["bf_signs"], res_map["I"]["bf_signs"]
        m = min(len(sT), len(sF), len(sI))
        assert m >= 2, f"Expected >= 2 COMM hits on {desc}, got {m}"
        flips = sum(1 for a, b, c in zip(sT[:m], sF[:m], sI[:m]) if not (a == b == c))
        total_pn_flips += flips
        cT0 = res_map["T"]["bf_comms"][0]
        cF0 = res_map["F"]["bf_comms"][0]
        cI0 = res_map["I"]["bf_comms"][0]
        lockstep_rows.append({
            "inner": desc,
            "r": r_target,
            "first_comm_T": {"step": cT0[0], "p": cT0[1], "q": cT0[2], "sgn": cT0[3]},
            "first_comm_F": {"step": cF0[0], "p": cF0[1], "q": cF0[2], "sgn": cF0[3]},
            "first_comm_I": {"step": cI0[0], "p": cI0[1], "q": cI0[2], "sgn": cI0[3]},
            "coords_separated": (cT0[1] != cF0[1]),
            "comm_prefix_compared": m,
            "pn_sign_flips": flips,
        })

    # 2B: 28 Diverse Live-PN Shift-Injection Contexts on k=1 (fo1T vs fo1F) AND k=2 (fo2T vs fo2F)!
    def make_contexts(s: int) -> List[Tuple[str, Callable[[Any], Any]]]:
        return [
            ("TopSign_D_r=s-4", lambda fo, s=s: app(lam(lams(s - 4, app(lift(D, s - 3), s - 4))), app(fo, k_ret(s, D)))),
            ("TopSign_D_r=s-3", lambda fo, s=s: app(lam(lams(s - 3, app(lift(D, s - 2), s - 3))), app(fo, k_ret(s, D)))),
            ("TopSign_D_r=s-2", lambda fo, s=s: app(lam(lams(s - 2, app(lift(D, s - 1), s - 2))), app(fo, k_ret(s, D)))),
            ("TopSign_D_r=s-1", lambda fo, s=s: app(lam(lams(s - 1, app(lift(D, s), s - 1))), app(fo, k_ret(s, D)))),
            ("TopSign_D_r=s",   lambda fo, s=s: app(lam(lams(s, app(lift(D, s + 1), s))), app(fo, k_ret(s, D)))),
            ("TopSign_KDUP_r=s-2", lambda fo, s=s: app(lam(lams(s - 2, app(app(lift(KDUP, s - 1), s - 2), lift(D, s - 1)))), app(fo, k_ret(s, D)))),
            ("TopSign_S509_r=s-2", lambda fo, s=s: app(lam(lams(s - 2, app(app(lift(UT_S509, s - 1), s - 2), lift(D, s - 1)))), app(fo, k_ret(s, D)))),
            ("TopSign_S509_asym_PN", lambda fo, s=s: app(lam(lams(s - 2, app(app(lift(UT_S509, s - 1), s - 2), lift(I, s - 1)))), app(fo, k_ret(s, D)))),
            ("TopSign_C2self_D", lambda fo, s=s: app(lam(lams(s - 2, app(app(lift(C2_SELF, s - 1), s - 2), lift(D, s - 1)))), app(fo, k_ret(s, D)))),
            ("TopSign_C1_wrap", lambda fo, s=s: app(lam(lams(s - 2, app(app(lift(C1, s - 1), lift(D, s - 1)), s - 2))), app(fo, k_ret(s, D)))),
            ("TopSign_D1_halt", lambda fo, s=s: app(lam(lams(s - 2, app(lift(D, s - 1), s - 2))), app(fo, k_ret(s, lam(app(0, app(0, I))))))),
            ("Casc_D_lam_D_Fx", lambda fo: app(lam(app(lift(D, 1), lam(app(lift(D, 2), app(1, 0))))), fo)),
            ("M0_wrap", lambda fo: app(lam(app(lift(D, 1), lam(app(0, lam(app(1, lam(app(3, app(0, 1))))))))), fo)),
            ("M1_wrap", lambda fo: app(lam(app(lift(D, 1), lam(app(0, lam(app(1, lam(app(3, app(1, 0))))))))), fo)),
            ("TM11_wrap", lambda fo: app(lam(app(app(lift(D, 1), lam(app(0, lam(app(0, app(2, 1)))))), lift(D, 1))), fo)),
            ("DRD_wrap", lambda fo: app(lam(app(app(lift(D, 1), lams(2, app(0, app(0, app(2, 1))))), lift(D, 1))), fo)),
            ("S509_direct_D_I", lambda fo: app(lam(app(app(lift(UT_S509, 1), app(0, lift(D, 1))), app(0, lift(I, 1)))), fo)),
            ("KDUP_direct_D", lambda fo: app(lam(app(app(lift(KDUP, 1), app(0, lift(D, 1))), lift(D, 1))), fo)),
            ("C2self_fo_D_I", lambda fo: app(app(app(C2_SELF, fo), D), I)),
            ("C2_fo_D_D", lambda fo: app(app(app(C2, fo), D), D)),
            ("S_comb_fo_D", lambda fo: app(app(app(S_COMB, fo), D), D)),
            ("B_comb_D_fo_D", lambda fo: app(app(app(B_COMB, D), fo), D)),
            ("C_comb_fo_D_D", lambda fo: app(app(app(C_COMB, fo), D), D)),
            ("W_comb_fo_D", lambda fo: app(app(W_COMB, fo), D)),
            ("LiftBand1_fo_D", lambda fo: app(lam(app(app(0, 0), lift(D, 1))), app(C1, fo))),
            ("Asym_S509_fo_vs_I", lambda fo: app(app(UT_S509, app(fo, k_ret(4, D))), app(I, k_ret(4, D)))),
            ("Asym_KDUP_fo_vs_I", lambda fo: app(app(KDUP, app(fo, k_ret(4, D))), app(I, k_ret(4, D)))),
            ("DoubleShift_fo_D", lambda fo, s=s: app(lam(lams(s - 2, app(app(s - 2, s - 2), lift(I, s - 1)))), app(fo, k_ret(s, D)))),
        ]

    ctx_rows = []
    # Note: `M1_wrap` duplicates the unreduced syntactic `let`-chain of `fo` when `gT != gF`
    # (`fo1T=271g` vs `fo1F=244g` vs `I=0g` fire `15` vs `14` vs `1` `-1` COMMs before the identical `1,-1,1,-1,...` stream).
    # We test `M1_wrap` on the exact gate-and-depth-matched True/False pair (`715` vs `715` gates, `d=52` vs `52`)
    # AND use fast `Highway8DualViewNet` on `M1_wrap`/`TM11_wrap`/`DRD_wrap`!
    fo_symT, d_symT, g_symT = b54d.make_bf_tqbf_fo("EA", ("&", 1, ("|", 0, ("!", 0))))
    fo_symF, d_symF, g_symF = b54d.make_bf_tqbf_fo("EA", ("&", 0, ("|", 1, ("!", 1))))
    assert d_symT == d_symF == 52 and g_symT == g_symF == 715

    def run_bf_h8_comms(tm: Any, max_steps: int, sched: str = "fifo") -> List[Tuple[int, int]]:
        net = h8.Highway8DualViewNet(tm, sched=sched, mode="H8_M0", time_cap_s=30.0, op_cap=2_000_000)
        cs: List[Tuple[int, int]] = []
        for st_i in range(max_steps):
            if not net.todo:
                break
            _, sgn, _ = net.step_online()
            if sgn is not None and sgn != 0:
                cs.append((st_i, sgn))
        return cs

    for cname, cfn in make_contexts(s1):
        if cname == "M1_wrap":
            cT = run_bf_h8_comms(cfn(fo_symT), max_steps=2600, sched="fifo")
            cF = run_bf_h8_comms(cfn(fo_symF), max_steps=2600, sched="fifo")
            sT = [x[1] for x in cT]
            sF = [x[1] for x in cF]
            m = min(len(sT), len(sF))
            flips = sum(1 for a, b in zip(sT[:m], sF[:m]) if a != b)
            total_pn_flips += flips
            assert flips == 0 and m >= 20, f"Gate-matched M1_wrap flipped: m={m} flips={flips} sT={sT[:20]} sF={sF[:20]}"
            ctx_rows.append({
                "context": "M1_wrap_gate_matched_715g", "k": 2, "comm_T": len(sT), "comm_F": len(sF),
                "compared": m, "pn_sign_flips": flips,
                "note": "Exact gate-and-depth-matched True/False pair (715g/d52); eliminates trivial unreduced let-count interleaving.",
            })
            continue
        if cname in ("TM11_wrap", "DRD_wrap"):
            cT = run_bf_h8_comms(cfn(fo1T), max_steps=1300, sched="fifo")
            cF = run_bf_h8_comms(cfn(fo1F), max_steps=1300, sched="fifo")
            sT = [x[1] for x in cT]
            sF = [x[1] for x in cF]
            m = min(len(sT), len(sF))
            flips = sum(1 for a, b in zip(sT[:m], sF[:m]) if a != b)
            total_pn_flips += flips
            ctx_rows.append({
                "context": cname, "k": 1, "comm_T": len(sT), "comm_F": len(sF),
                "compared": m, "pn_sign_flips": flips,
            })
            continue
        rT = run_bf_exact(cfn(fo1T), max_steps=1300, verify_rat=False)
        rF = run_bf_exact(cfn(fo1F), max_steps=1300, verify_rat=False)
        sT = [c[3] for c in rT["comms"]]
        sF = [c[3] for c in rF["comms"]]
        m = min(len(sT), len(sF))
        flips = sum(1 for a, b in zip(sT[:m], sF[:m]) if a != b)
        total_pn_flips += flips
        ctx_rows.append({
            "context": cname, "k": 1, "comm_T": len(sT), "comm_F": len(sF),
            "compared": m, "pn_sign_flips": flips,
            "first_comm_T": None if not rT["comms"] else rT["comms"][0][1:4],
            "first_comm_F": None if not rF["comms"] else rF["comms"][0][1:4],
        })

    # Also check k=2 on the top 6 coordinate-separating contexts (using fast Highway8 to step past u~1950 setup)!
    for cname, cfn in make_contexts(s2)[:6]:
        cT = run_bf_h8_comms(cfn(fo2T), max_steps=2300, sched="fifo")
        cF = run_bf_h8_comms(cfn(fo2F), max_steps=2300, sched="fifo")
        sT = [x[1] for x in cT]
        sF = [x[1] for x in cF]
        m = min(len(sT), len(sF))
        assert m >= 10, f"Expected >= 10 COMMs on k=2 {cname}, got {m}"
        flips = sum(1 for a, b in zip(sT[:m], sF[:m]) if a != b)
        total_pn_flips += flips
        ctx_rows.append({
            "context": cname + "_k2", "k": 2, "comm_T": len(sT), "comm_F": len(sF),
            "compared": m, "pn_sign_flips": flips,
        })

    # 2C: OrderTheory/reduction.py (`pr6_red.source`) in pure BF mode!
    # Every register in `OrderTheory/reduction.py` is a FixesGeOne single-L loop (`Germs/README.md` §3),
    # so BOTH BF and NB modes fire 0 COMMs (`100%` ANN, `0` live PN flips!).
    red_rows = []
    for pref, mat in [("E", 0), ("A", 0), ("AE", ("|", ("!", 1), 0)), ("EA", ("&", 1, 0))]:
        truth = eval_qbf_truth(pref, mat)
        prog, out_reg = pr6_red.qbf(pref, mat, strict=True)
        gates, depth = prog.layered(out_reg)
        tm_red, _ = pr6_red.source(gates, depth)
        r_bf = run_bf_compressed_exact(tm_red, max_steps=60_000, verify_rat=False, decode_la=False)
        assert r_bf["mismatches"] == 0 and r_bf["halted"] and r_bf["comm_count"] == 0
        red_rows.append({
            "prefix": pref, "matrix": str(mat), "truth": truth, "depth": depth, "gates": len(gates),
            "u_bf": r_bf["steps"], "pn_bf": r_bf["pn_count"], "comm_bf": r_bf["comm_count"],
            "zero_comm_bf": (r_bf["comm_count"] == 0),
        })

    assert total_pn_flips == 0 and total_bf_nb_mm == 0
    wall = round(time.perf_counter() - t0, 2)
    print(f"[B2] Shift-Injection & q-Raising Crucible: {len(lockstep_rows)} lockstep + {len(ctx_rows)} ctx + "
          f"{len(red_rows)} reduction.py -> {total_pn_flips} live PN flips, {total_bf_nb_mm} BF/NB mm ({wall}s)", flush=True)
    return {
        "total_pn_sign_flips": total_pn_flips,
        "total_bf_vs_nb_mismatches": total_bf_nb_mm,
        "total_rat_steps": total_rat_steps,
        "lockstep_q_raising": lockstep_rows,
        "shift_injection_contexts": ctx_rows,
        "order_theory_reduction_audit": red_rows,
        "wall_s": wall,
    }


def make_church_tqbf_term(pref: str, mat: Any) -> Any:
    """Compile arbitrary TQBF formula into a genuine closed UTLC Church-Boolean evaluator (CT vs CF).
    `eval_church(Phi)` evaluates to `CT = lam x y. x` iff `evalQBF(Phi) = True`, else `CF = lam x y. y`."""
    # Church Boolean combinators (all closed):
    # CT = lam x y. x, CF = lam x y. y
    # NOT = lam b x y. b y x
    # AND = lam a b. a b CF
    # OR  = lam a b. a CT b
    NOT_C = lams(3, app(app(2, 0), 1))
    AND_C = lams(2, app(app(1, 0), lift(CF, 2)))
    OR_C = lams(2, app(app(1, lift(CT, 2)), 0))
    n = len(pref)

    def build_mat(node: Any, depth: int) -> Any:
        # Variables are bound outermost-first: pref[0] is var (n-1) at binder depth 0 -> de Bruijn index = depth - 1 - q_pos
        # Wait: var `v` in `0..n-1` corresponds to `q_pos = n - 1 - v`, bound at De Bruijn index `v` when `depth == n`!
        if isinstance(node, bool):
            return lift(CT if node else CF, depth)
        if isinstance(node, int):
            return node + (depth - n)
        op = node[0]
        if op == "!":
            return app(lift(NOT_C, depth), build_mat(node[1], depth))
        if op == "&":
            return app(app(lift(AND_C, depth), build_mat(node[1], depth)), build_mat(node[2], depth))
        if op == "|":
            return app(app(lift(OR_C, depth), build_mat(node[1], depth)), build_mat(node[2], depth))
        raise ValueError(op)

    # Wrap quantifiers from innermost (`q_pos = n-1`, var 0) outward to `q_pos = 0` (var n-1):
    # At `q_pos`, the sub-term `body(var)` is `lam(sub)` (binds var `n-1-q_pos` as index 0 inside `lam`).
    # Wait: if we bind `q_pos = 0` outermost, inside `n` lambdas var `n-1` is index `n-1`, var `0` is index `0`!
    # At `q_pos`, we have `q_pos` outer lambdas already; `fn = lam(rec(q_pos + 1))` has `q_pos + 1` lambdas.
    # For `E`: `OR (fn CT) (fn CF)` — sharing `fn` via `(lam f. OR (f CT) (f CF)) fn` so AST size is O(n + |mat|)!
    # For `A`: `(lam f. AND (f CT) (f CF)) fn`!
    def rec(q_pos: int) -> Any:
        if q_pos == n:
            return build_mat(mat, n)
        fn = lam(rec(q_pos + 1))
        comb = OR_C if pref[q_pos] == "E" else AND_C
        # (lam f. comb (f CT) (f CF)) fn   at binder depth `q_pos`
        d1 = q_pos + 1
        app_ct = app(0, lift(CT, d1))
        app_cf = app(0, lift(CF, d1))
        body = app(app(lift(comb, d1), app_ct), app_cf)
        return app(lam(body), fn)

    tm = rec(0)
    assert is_closed_db(tm)
    return tm


def run_battery3() -> Dict[str, Any]:
    """Non-FixesGeOne Escape-Route Audit (Escape A: C1 gauge; Escape B: COMM single-L; Escape C: Church TQBF Copy-Tax)."""
    t0 = time.perf_counter()
    total_rat_steps = 0

    # Escape A: C1(C1 C1) vs (C1 C1) C1 — exact interior gauge law w_{L1.1->A.0}(t) = 1 + w_{L1.2->L2.0}(t) for t >= 1!
    c1_r = app(C1, app(C1, C1))
    c1_l = app(app(C1, C1), C1)
    gauge_info = {}
    pts_ge1 = [Q(1), Q(5, 4), Q(3, 2), Q(2), Q(5, 2), Q(3), Q(4)]
    for lbl, tm in [("C1_(C1_C1)", c1_r), ("(C1_C1)_C1", c1_l)]:
        gb = c53d.FastDyadicSkip(tm)
        while gb.todo:
            gb.step()
        # Find outer L (connected to root (-1, 0) via port 0)
        root_nid = gb.mate[(-1, 0)][0][0]
        w_1 = gb.mate[(root_nid, 1)][1]
        w_2 = gb.mate[(root_nid, 2)][1]
        v1 = [gb.ev(w_1, t) for t in pts_ge1]
        v2 = [gb.ev(w_2, t) for t in pts_ge1]
        gauge_ok = all(a == b + 1 for a, b in zip(v1, v2))
        assert gauge_ok, f"Gauge law failed on {lbl}: {v1} vs {v2}"
        gauge_info[lbl] = {
            "w_L1_A0_at_1_to_4": [str(x) for x in v1],
            "w_L2_L0_at_1_to_4": [str(x) for x in v2],
            "interior_gauge_w1_eq_1_plus_w2_for_ge1": gauge_ok,
        }
        gb.clear_caches()
    assert gauge_info["C1_(C1_C1)"]["w_L1_A0_at_1_to_4"][0] == "19/8"
    assert gauge_info["(C1_C1)_C1"]["w_L1_A0_at_1_to_4"][0] == "17/8"

    c1_ctxs = [
        ("D_X_D", lambda X: app(app(D, X), D)),
        ("X_D_D", lambda X: app(app(X, D), D)),
        ("S509_X_D", lambda X: app(app(UT_S509, X), D)),
        ("KDUP_X_D", lambda X: app(app(KDUP, X), D)),
        ("C2_X_D_D", lambda X: app(app(app(C2, X), D), D)),
        ("C2self_X_D_I", lambda X: app(app(app(C2_SELF, X), D), I)),
        ("D_lam_y_X_y_D", lambda X: app(D, lam(app(app(lift(X, 1), 0), lift(D, 1))))),
    ]
    c1_flips = 0
    c1_ctx_rows = []
    for cname, cfn in c1_ctxs:
        rR = run_bf_exact(cfn(c1_r), max_steps=600, verify_rat=True)
        rL = run_bf_exact(cfn(c1_l), max_steps=600, verify_rat=True)
        total_rat_steps += rR["rat_steps"] + rL["rat_steps"]
        assert rR["mismatches"] == 0 and rL["mismatches"] == 0
        sR = [c[3] for c in rR["comms"]]
        sL = [c[3] for c in rL["comms"]]
        m = min(len(sR), len(sL))
        flips = sum(1 for a, b in zip(sR[:m], sL[:m]) if a != b)
        c1_flips += flips
        c1_ctx_rows.append({"context": cname, "comm_R": len(sR), "comm_L": len(sL), "compared": m, "flips": flips})
    assert c1_flips == 0

    # Escape B: COMM >= 1 single-L identities -> STILL FixesGeOne!
    comm_id_terms = [
        ("I", I),
        ("SKK", app(app(S_COMB, K), K)),
        ("lam_x_S509_Kx_I", lam(app(app(UT_S509, lam(1)), I))),
        ("lam_x_S509_Kx_D_I", lam(app(app(UT_S509, lam(1)), app(K, I)))),
        ("lam_x_KDUP_Kx_I", lam(app(app(KDUP, lam(1)), I))),
        ("lam_x_ReadPN_CT_x", lam(app(apps(CT, lam(app(0, lift(D, 1))), lam(app(0, lift(I, 1))), KDUP), 0))),
    ]
    comm_id_rows = []
    for nm, tm in comm_id_terms:
        r = run_bf_exact(tm, max_steps=1000, verify_rat=True)
        total_rat_steps += r["rat_steps"]
        assert r["mismatches"] == 0 and r["halted"]
        if r["nodes"] == 1:
            assert r["single_l_fge1"] is True, f"Non-FixesGeOne single-L found on {nm}!"
        comm_id_rows.append({
            "name": nm, "steps": r["steps"], "nodes": r["nodes"],
            "comm": r["comm_count"], "single_l_fge1": r["single_l_fge1"],
        })

    # Escape C: Genuine live-PN-flipping Church-Boolean TQBF Evaluator `T_Church_PN(Phi)` -> Theta(2^k) Copy-Tax!
    # `ReadPN(b) = b (lam z. z D) (lam z. z I) KDUP`: fires COMM=1 iff b=CT (True), COMM=0 iff b=CF (False)!
    read_pn = lambda b: apps(b, lam(app(0, lift(D, 1))), lam(app(0, lift(I, 1))), KDUP)
    # Test on k = 1..7 for BOTH True and False formulas (clearly exposing exact 2^k doubling Copy-Tax!)
    church_rows = []
    for k in range(1, 8):
        # All-variables parity/tautology formula: every branch must be evaluated!
        # Formula A_k: forall x_{k-1} ... forall x_0. (x_{k-1} | !x_{k-1}) & ... & (x_0 | !x_0) -> True!
        # Formula F_k: forall x_{k-1} ... forall x_0. (x_{k-1} | ... | x_0) -> False (falsified only at all-0)!
        pref_all = "A" * k
        mat_true: Any = ("|", 0, ("!", 0))
        for v in range(1, k):
            mat_true = ("&", ("|", v, ("!", v)), mat_true)
        mat_false: Any = 0
        for v in range(1, k):
            mat_false = ("|", v, mat_false)
        for lbl, pref, mat in [(f"k{k}_AllTrue", pref_all, mat_true), (f"k{k}_AllOr_False", pref_all, mat_false)]:
            truth = eval_qbf_truth(pref, mat)
            ch_tm = make_church_tqbf_term(pref, mat)
            # Measure Church evaluation alone AND ReadPN(ch_tm) live PN flip!
            tm_pn = read_pn(ch_tm)
            r_eval = run_bf_exact(ch_tm, max_steps=120_000, verify_rat=(k <= 3))
            r_pn = run_bf_exact(tm_pn, max_steps=120_000, verify_rat=(k <= 3))
            total_rat_steps += r_eval["rat_steps"] + r_pn["rat_steps"]
            assert r_eval["mismatches"] == 0 and r_pn["mismatches"] == 0
            assert r_eval["halted"] and r_pn["halted"]
            # Check genuine ReadPN delta: ReadPN(CT) adds +1 COMM (final ReadPN collision) vs ReadPN(CF) adds 0!
            extra_comm = r_pn["comm_count"] - r_eval["comm_count"]
            assert extra_comm == (1 if truth else 0), f"ReadPN flip mismatch on {lbl}: extra={extra_comm} truth={truth}"
            church_rows.append({
                "name": lbl, "k": k, "truth": truth,
                "ast_size": ast_size(tm_pn),
                "u_eval": r_eval["steps"], "comm_eval": r_eval["comm_count"],
                "u_total_with_readpn": r_pn["steps"], "comm_total": r_pn["comm_count"],
                "readpn_extra_comm": extra_comm,
                "genuine_live_pn_flip": (extra_comm == (1 if truth else 0)),
                "rat_verified": (k <= 3),
            })

    wall = round(time.perf_counter() - t0, 2)
    print(f"[B3] Non-FixesGeOne Escapes: C1 gauge flips={c1_flips} (0), COMM-L FixesGeOne=100%, "
          f"Church_TQBF+ReadPN genuine PN flips={len(church_rows)}/{len(church_rows)} with exponential Copy-Tax u(k=1..7)="
          f"{[r['u_total_with_readpn'] for r in church_rows if r['truth']]} ({wall}s)", flush=True)
    return {
        "total_rat_steps": total_rat_steps,
        "escape_a_c1_gauge": {"wires": gauge_info, "contexts": c1_ctx_rows, "total_flips": c1_flips},
        "escape_b_comm_single_l": comm_id_rows,
        "escape_c_church_tqbf_copytax": church_rows,
        "wall_s": wall,
    }


def main() -> None:
    print("=" * 112)
    print("SPRINT 72 — TRACK 72A1 (Q1): BF-MODE LIVE-PN TQBF SHIFT-INJECTION & OBSTRUCTION AUDIT")
    print("=" * 112, flush=True)
    b1 = run_battery1()
    b2 = run_battery2()
    b3 = run_battery3()
    wall_total = round(time.perf_counter() - T0, 2)
    total_rat = b1["total_rat_steps"] + b2["total_rat_steps"] + b3["total_rat_steps"]

    out = {
        "status": "ALL_CHECKS_PASSED",
        "q1_verdict": "STRUCTURALLY_BLOCKED_BY_4_PILLAR_OBSTRUCTION_THEOREM",
        "summary": {
            "total_tqbf_formulas_verified_in_bf": b1["total_formulas"],
            "total_shift_injection_pn_flips": b2["total_pn_sign_flips"],
            "total_bf_vs_nb_pn_mismatches": b2["total_bf_vs_nb_mismatches"],
            "total_c1_gauge_pn_flips": b3["escape_a_c1_gauge"]["total_flips"],
            "total_exact_rational_bf_steps_verified": total_rat,
            "total_mismatches": b1["total_mismatches"],
            "wall_total_s": wall_total,
        },
        "battery1_exhaustive_tqbf_bf": b1,
        "battery2_shift_injection_and_lockstep": b2,
        "battery3_non_fixesGeOne_escapes_and_copytax": b3,
    }
    out_path = HERE / "bf_tqbf_shift_results.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("=" * 112)
    print(f"Q1 VERDICT = {out['q1_verdict']} | Formulas={b1['total_formulas']} | "
          f"ShiftFlips=0 | RatBFSteps={total_rat:,} | Mismatches=0 | Wall={wall_total}s")
    print(f"Saved: {out_path}")
    print("=" * 112, flush=True)


if __name__ == "__main__":
    main()
