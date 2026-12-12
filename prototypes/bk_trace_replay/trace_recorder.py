"""Schedule-Locked Pure-F+ LS10 BK Trace Recorder & 9-Family Benchmark Suite (`trace_recorder.py`).

Hooks 10-tag Pure-F+ `LS10` reduction to emit exact, backend-agnostic,
schedule-locked BK operation traces (`NEW_BSHIFT`, `COMPOSE`, `INVERSE`,
`LIFT`, `POW`, `QUERY`, `DROP`) with exact handle IDs, exact net-external
refcounting (`DROP` on rc==0), native step `u`, and verified ground-truth
boolean decisions.

Also provides all 9 isolated benchmark families requested in Sprint 20 Track 20A:
  1. `RC2^k_NOT_C2g` (`k = 8, 16, 24, 32, 40`)
  2. `MultiQuery` (`k = 8, 16, 24`)
  3. `SqAltF0F1` (`d = 1, 2, 3, 4`)
  4. `Comm4_Sq` (`d = 1, 2`)
  5. `dist_k` (`k = 1, 2, 4, 8, 12`)
  6. `unsafe_LS_btree_v1` (`k = 8, 16, 24, 32, 40`)
  7. `evo_1034` (`u = 5k, 15k, 30k`)
  8. `Omega` (`u = 10k, 50k`) & `SYN9_pre1_APP`
  9. Real-world `SRT` hard terms + `uni.blc` Tower-1 sample (loads from local
     `research_auto_eta/dir8_strong_reduction_tests/repo/` when available,
     with built-in closed BLC encodings always included).
"""
from __future__ import annotations

import os
import pathlib
import random
import re
import sys
import time
from collections import deque
from dataclasses import dataclass
from typing import Any, Deque, Dict, List, Optional, Set, Tuple

sys.setrecursionlimit(200_000)

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
for _sub in (
    HERE,
    "research_baselines",
    os.path.join("sprint_14", "01_proto6_gc_safe_rope"),
    os.path.join("sprint_16", "03_pure_fplus_10tag_jez_fusion"),
    os.path.join("sprint_17", "03_f2bound_d3b_proof"),
    os.path.join("sprint_18", "03_math_essence_f01_commutator"),
    os.path.join("sprint_19", "01_p3b_no_bitslp_orbit"),
):
    _p = os.path.join(ROOT, _sub) if not os.path.isabs(_sub) else _sub
    if _p not in sys.path:
        sys.path.insert(0, _p)

from lambda_term import App, I_TERM, K_TERM, Lam, Term, Var, church, is_closed, parse  # noqa: E402
from ls10_fused_proto import (  # noqa: E402
    LS10FusedNet,
    NEG,
    POS,
    ROOT_EP,
    TAG_AUX,
    TAG_PRINCIPAL,
    Endpoint,
)
from p3b_orbit_engine import P3B_ID, P3bRope, P3bRopeEval, P3bRopeOps  # noqa: E402
from p3b_symbit import SymBitOps  # noqa: E402
from bk_trace_format import (  # noqa: E402
    BKTrace,
    ID_HANDLE,
    OP_COMPOSE,
    OP_DROP,
    OP_INVERSE,
    OP_LIFT,
    OP_NEW_BSHIFT,
    OP_POW,
    OP_QUERY,
    Q_BETA_SLOT0,
    Q_DUP_EQ,
    TraceOp,
)


# =============================================================================
# 1. Exact Built-in Closed Term & BLC Constructors for All 9 Benchmark Families
# =============================================================================

EVO_1034_STR = (
    "(λv0.λv1.λv2.(λv3.λv4.λv5.v4 (v3 v4 v5)) (v2 (λv3.λv4.v3 v4 v4))) "
    "((λv0.v0 ((λv1.λv2.λv3.v1 (v2 v3)) v0)) ((λv0.(λv1.λv2.λv3.v2 (v1 v2 v3)) (v0 v0)) "
    "(λv0.λv1.λv2.v0 (v1 v2)) ((λv0.λv1.λv2.v1 (v0 v1 v2)) "
    "(λv0.λv1.v0 (v0 (v0 v1))) (λv0.λv1.v0 (v0 v1))))) "
    "(λv0.λv1.(λv2.λv3.λv4.λv5.λv6.v5 (λv7.v5 (λv8.v6 (λv9.v7 (λv10.v8 (v9 v10)))))) "
    "(λv2.v1 v2)) (λv0.λv1.v1 (v0 v1))"
)

OMEGA_STR = "(λx. x x) (λx. x x)"

ID_GADGETS_SYN9 = {
    "I6": "λz. (λf. f (f z)) (λx. x)",
    "I8": "λz. (λf. f (f (f z))) (λx. x)",
}

UNI_BLC = (
    "010100011010000000010101100000000001111000010111111001111000010111001111"
    "000000111100001011011011100111110000111110000101111010011101001011001110"
    "000110110000101111100001111100001110011011110111110011110111011000011001"
    "0001101000011010"
)
# Wait: verify exact UNI_BLC length (232 bits) from part1a_realworld_and_uni_towers.py
UNI_BLC_EXACT = (
    "010100011010000000010101100000000001111000010111111001111000010111001111"
    "000000111100001011011011100111110000111110000101111010011101001011001110"
    "000110110000101111100001111100001110011011110111110011110111011000011001"
    "0001101000011010"
)
CHURCH_TRUE = "0000110"
CHURCH_FALSE = "000010"
LIST_NIL = "000010"
CONS_PREFIX = "00010110"

# Built-in hard real-world BLC terms from strong-reduction-tests (always available)
BUILTIN_SRT_BLC: Dict[str, str] = {
    "SRT_list_foldr_sub": (
        "01010000010100010101011000010001010101100000110000000100000001000100101000100011010000111001101000000101010110000000001111000010000000000011110010101011111101111011101101001111010000100000000000111001010101111110111101110110100111101000010000000000011001010101111110111101110110100111101010000001010101100000100001111010000000100000001000000101010110000010000000100001111010000000100000010101011001110100000001000000010000111101011001000101010110000000001111000000000000111101111100000000000011101111100000000000011011111010010101000000010100010001110000101110110100001110000101110110100000010110000000010111111111011100111111011011110100000010100000101000100000101110100000001001010101100000010101100100010100000110110000010010101011001010000000101101110110000000001111000000000011110111100100000110110000001010000000101101110110010000000000011110010101011111101111011101101011001000000000001110010101011111101111011101101010010000011011000000101000000010110111011001000000000001110010101011111101111011101101011001000000000001100101010111111011110111011010110010000011011000000101000000010110111011001000000000001100101010111111011110111011010110010000000000011110010101011111101111011101101011001010001000110100001110011010000001010101100000000011110000100000000000111100101010111111011110111011010011110100001000000000001110010101011111101111011101101001111010000100000000000110010101011111101111011101101001111010110010001010000011011000001001010101100101000000010110111011000000000111100000000001110111100100000110110000001010000000101101110110010000000000011110010101011111101111011101101011001000000000001100101010111111011110111011010110010000011011000000101000000010110111011001000000000001110010101011111101111011101101011001000000000001111001010101111110111101110110101001000001101100000010100000001011011101100100000000000110010101011111101111011101101011001000000000001110010101011111101111011101101011001010001000110100001110011010000001010101100000000011110000100000000000111100101010111111011110111011010011110100001000000000001110010101011111101111011101101001111010000100000000000110010101011111101111011101101001111010110010100010001101000011100110100000010101011000000000111100001000000000001111001010101111110111101110110100111101000010000000000011100101010111111011110111011010011110100001000000000001100101010111111011110111011010011110101100000000101010111001000101011100100000000000111001010101111110111101110110100101111101000000011100100000000000110010101011111101111011101101001011111010000000100100000000000111100101010111111011110111011010010111110100000001011000010101110010000000000011001010101111110111101110110100101111101000000011100100000000000111100101010111111011110111011010010111110100000001001000000000001110010101011111101111011101101001011111010000000111000010100000000000001010101111111011101101001010101111110111101110110101100101111101000000010000101011100100000000000111001010101111110111101110110100101111101000000011100100000000000110010101011111101111011101101001011111010000000100100000000000111100101010111111011110111011010010111110100000001000000001010101110010001010111001000000000001100101010111111011110111011010010111110100000001001000000000001111001010101111110111101110110100101111101000000011001000000000001110010101011111101111011101101001011111010000000101100001010000000000000101010111111101110110100101010111111011110111011010110010111110100000001000010101110010000000000011100101010111111011110111011010010111110100000001001000000000001100101010111111011110111011010010111110100000001100100000000000111100101010111111011110111011010010111110100000001100001010111001000000000001100101010111111011110111011010010111110100000001001000000000001111001010101111110111101110110100101111101000000011001000000000001110010101011111101111011101101001011111010000000100000000101010111001000101000000000000010101011111110111011010010101011111101111011101101011001011111010000000101100001010111001000000000001110010101011111101111011101101001011111010000000111001000000000001100101010111111011110111011010010111110100000001001000000000001111001010101111110111101110110100101111101000000010000101011100100000000000110010101011111101111011101101001011111010000000100100000000000111100101010111111011110111011010010111110100000001100100000000000111001010101111110111101110110100101111101000000010000101000000000000010101011111110111011010010101011111101111011101101011001011111010000000101100100010101011000000000111100000000000011110111110000000000001110111110000000000001101111101011001000000000001010101111110111101101110101000000000011110011101111001010000000101101110110000000000111011110010100000001011011101100000000001111001110111100100010100000001011011101101000001000000000011001110111100000000011110"
    ),
    "SRT_meta_beta_star_succ2": (
        "01010001000110100001110011010000001010110000000000111101111000000101010111110110000101000000000001011101111101111001000000000111101111010011111101100000010100000000000101110111110111100101000000000001011101111101111011010011111110111000011111100101010100010001101000011100110100000000001010111100001010101010000000000010100000101010001011000000010000011010010101000101100000001000001101101111111011111101111100101000001011000000001010000011011000100101111000010000011011001101110001101101101001010000010110000000010100000110110001001011110000100000110110011011100011011010110111001000000000111101111010010000000001111011110010000000101000001101100010010111100001000001101100110111000110101101000000101000000000001011101111101111001010111111101101111011100101011111110101111011100001000000000110111100101011111101001010100010001101000011100110100000000101011100001000000000111101111001010101010100000000011111001011110110100000000101111010110010100000000011111001011110110100001011000000010000011000000101100000000101000001101100010010111100001000001101100110111000110110110101001000000011100101111011010100000010100000000000101110111110111100101111110110111001011111101011100001000000000110111100101111101001000000011100101111011010110111000001001000000011100101111011010110101100000100001000000000110111100111101000000001011100000000110000000011000000001100000000101110000000011110000001110100000000101110000000010111000000001111000000111001110100000000111100000011101000000001111000001000000001100000000110000000010111000000001111000000111010000000010111000000001111000000111010000000011110000010"
    ),
    "SRT_ftree_Lfoldr_7elems": (
        "0101010001000000010111101011001100100010001110000101110110100001110000101110110100000000101011000000001010100010101011000000000000011000000000001000000000100000001011100101010000000000000101011110111111011111011110010100000000000001011101111110111110111110010001010110001000100010011110000000001111001011111110010001010110001000100010011110000000000000010101110111110111101110110100101010000000000000101011110111111011111011110010100000101010110010001101000011010000000000000000101010111110111111111011111110111111011111000000000000001010111101111111101111110111110000000000001011101111111011111011111011101101000010101000000000000010101111011111101111101111001000000000001101111101110000000100100000000000110111110100100000000011101111011000000001010001000111000010111011010000111000010111011010000001011000000001011111111101110011111101101111010000101100000000111001100110011001100111001110011011100001011000000001100111001100110011001110011100110111000010110000000011100111001100110011001110011100110111000010110000000011001100111001100110011100111001101110000101100000000111001100111001100110011100111001101110000101100000000110011100111001100110011100111001101110000101100000000111001110011100110011001110011100110111000001000000010"
    ),
    "SRT_list_max_by_len": (
        "010100010000010101010001000111000010111011010000111000010111011010000000000101100000000101011111111011111100101111111011111011101101101100101000001101100000110100101000001101100000101000000101010101000000011110011101000010101100000100000110000010000101000001011011000100000001001010101100000110010100000001011110101100000010101000101100000110000000101100100000001101110101100000001110010100000001011110101100000010101000101100000110000000101100100000001101110101100000001100010010111101101011010010100000000010111110011110110011110100101010000000000010001010100010101011000001100000001000000010001010111111001010101010000000111100111010000101011000001000001100000100001010000010110110001000000010010101011000001100101000000010111101011000000101010001011000001100000001011001000000011011101011000000011100101000000010111101011000000101010001011000001100000001011001000000011011101011000000011000101011111011110010100000101000001010001000001011101000000010010101011000000101011001000101000001101100000100101010110010100000001011011101100000000011110000000000111101111001000001101100000010100000001011011101100100000000000111100101010111111011110111011010110010000000000011100101010111111011110111011010100100000110110000001010000000101101110110010000000000011100101010111111011110111011010110010000000000011001010101111110111101110110101100100000110110000001010000000101101110110010000000000011001010101111110111101110110101100100000000000111100101010111111011110111011010110010100010001101000011100110100000010101011000000000111100001000000000001111001010101111110111101110110100111101000010000000000011100101010111111011110111011010011110100001000000000001100101010111111011110111011010011110101100100010100000110110000010010101011001010000000101101110110000000001111000000000011101111001000001101100000010100000001011011101100100000000000111100101010111111011110111011010110010000000000011001010101111110111101110110101100100000110110000001010000000101101110110010000000000011100101010111111011110111011010110010000000000011110010101011111101111011101101010010000011011000000101000000010110111011001000000000001100101010111111011110111011010110010000000000011100101010111111011110111011010110010100010001101000011100110100000010101011000000000111100001000000000001111001010101111110111101110110100111101000010000000000011100101010111111011110111011010011110100001000000000001100101010111111011110111011010011110101100101000100011010000111001101000000101010110000000001111000010000000000011110010101011111101111011101101001111010000100000000000111001010101111110111101110110100111101000010000000000011001010101111110111101110110100111101011000000001010101110010001010111001000000000001110010101011111101111011101101001011111010000000111001000000000001100101010111111011110111011010010111110100000001001000000000001111001010101111110111101110110100101111101000000010110000101011100100000000000110010101011111101111011101101001011111010000000111001000000000001111001010101111110111101110110100101111101000000010010000000000011100101010111111011110111011010010111110100000001110000101000000000000010101011111110111011010010101011111101111011101101011001011111010000000100001010111001000000000001110010101011111101111011101101001011111010000000111001000000000001100101010111111011110111011010010111110100000001001000000000001111001010101111110111101110110100101111101000000010000000010101011100100010101110010000000000011001010101111110111101110110100101111101000000010010000000000011110010101011111101111011101101001011111010000000110010000000000011100101010111111011110111011010010111110100000001011000010100000000000001010101111111011101101001010101111110111101110110101100101111101000000010000101011100100000000000111001010101111110111101110110100101111101000000010010000000000011001010101111110111101110110100101111101000000011001000000000001111001010101111110111101110110100101111101000000011000010101110010000000000011001010101111110111101110110100101111101000000010010000000000011110010101011111101111011101101001011111010000000110010000000000011100101010111111011110111011010010111110100000001000000001010101110010001010000000000000101010111111101110110100101010111111011110111011010110010111110100000001011000010101110010000000000011100101010111111011110111011010010111110100000001110010000000000011001010101111110111101110110100101111101000000010010000000000011110010101011111101111011101101001011111010000000100001010111001000000000001100101010111111011110111011010010111110100000001001000000000001111001010101111110111101110110100101111101000000011001000000000001110010101011111101111011101101001011111010000000100001010000000000000101010111111101110110100101010111111011110111011010110010111110100000001011001000101010110000000001111000000000000111101111100000000000011101111100000000000011011111010110010000000000010101011111101111011011101010110100000000011110000000000111011110000000000111101111001010001000111000010111011010000111000010111011010000000010110000000010111111100100010100000110110000010010101011001010000000101101110110000000001111000000000011101111001000001101100000010100000001011011101100100000000000111100101010111111011110111011010110010000000000011001010101111110111101110110101100100000110110000001010000000101101110110010000000000011100101010111111011110111011010110010000000000011110010101011111101111011101101010010000011011000000101000000010110111011001000000000001100101010111111011110111011010110010000000000011100101010111111011110111011010110111110110110000000001111001010000000101101110110000101100000000111001100110011001100111001110011011100001011000000001100111001100110011001110011100110111000010110000000011100111001100110011001110011100110111000001001010000000101101110110000101100000000111001100110011001100111001110011011100001011000000001100111001100110011001110011100110111000001001000101000000010110111011010000010000101100000000111001100110011001100111001110011011100001011000000001100111001100110011001110011100110111000010110000000011100111001100110011001110011100110111000010110000000011001100111001100110011100111001101110000010"
    ),
}


def parse_blc(bits: str) -> Term:
    pos = 0
    n = len(bits)
    ctrl: List[Any] = []
    val: Optional[Term] = None
    while True:
        if bits[pos] == "0":
            b1 = bits[pos + 1]
            pos += 2
            ctrl.append("L" if b1 == "0" else "A0")
            continue
        start = pos
        while bits[pos] == "1":
            pos += 1
        val = Var(pos - start - 1)
        pos += 1
        while ctrl:
            op = ctrl.pop()
            if op == "L":
                val = Lam(val)
            elif op == "A0":
                ctrl.append(("A1", val))
                break
            else:
                val = App(op[1], val)
        else:
            break
    if pos != n or val is None:
        raise ValueError(f"Invalid BLC at {pos}/{n}")
    return val


def to_blc(t: Term) -> str:
    out: List[str] = []
    stk: List[Term] = [t]
    while stk:
        cur = stk.pop()
        if isinstance(cur, Var):
            out.append("1" * (cur.idx + 1) + "0")
        elif isinstance(cur, Lam):
            out.append("00")
            stk.append(cur.body)
        else:
            out.append("01")
            stk.append(cur.arg)
            stk.append(cur.fn)
    return "".join(out)


def towerify_blc(term_blc: str, height: int = 1, uni_blc: str = UNI_BLC_EXACT) -> str:
    cur = term_blc
    for _ in range(height):
        parts: List[str] = []
        for b in "00" + cur:
            parts.append(CONS_PREFIX)
            parts.append(CHURCH_TRUE if b == "0" else CHURCH_FALSE)
        parts.append(LIST_NIL)
        cur = "01" + uni_blc + "".join(parts)
    return cur


def make_rc2_not_c2g(k: int) -> Term:
    c2 = church(2)
    not_lin = parse("λp x0 x1. p x1 x0")
    p_mix = parse("λa b. a (b a)")
    x_self = parse("λx. x x")
    rk = not_lin
    for _ in range(k):
        rk = App(c2, rk)
    return App(App(c2, App(rk, p_mix)), x_self)


def make_multiquery(k: int) -> Term:
    c2 = church(2)
    not_lin = parse("λp x0 x1. p x1 x0")
    p_mix = parse("λa b. a (b a)")
    x_self = parse("λx. x x")
    step_t = parse(
        "λnext g out. next (λa b. (λu. g a b) (λr. r)) (λsel. sel out (C2 g XSELF))",
        {"C2": c2, "XSELF": x_self},
    )
    rk = not_lin
    for _ in range(k):
        rk = App(c2, rk)
    g_tm = App(rk, p_mix)
    return App(App(App(App(church(k), step_t), parse("λg out. out")), g_tm), parse("λz. z"))


def make_sq_alt_f0f1(d: int) -> Term:
    """SqAltF0F1(d): alternating squaring of non-commuting F0/F1 gadgets."""
    from run_proto6_suite import make_sq_alt_f0f1 as _mk
    return _mk(d)


def make_comm4_sq(d: int) -> Term:
    from part1_pure_fplus_f2_audit import make_comm4_sq as _mk
    return _mk(d)


def make_dist_k(k: int) -> Term:
    inner_expr = (
        "((λv2.λv3.λv4.v2 (v3 v4)) v0 v0 "
        "((λv2.v2 ((λv3.v3 (λv4.(λv5.λv6.v5 (λv7.v5 (v7 v6))) v2 (v1 v4))) (v0 v2))) (v0 v1)))"
    )
    body = inner_expr
    for _ in range(k):
        body = f"(v0 {body})"
    s = (
        f"(λv0.λv1.{body}) "
        "(λv0.λv1.λv2.v0 (v0 v1) (λv3.v0 v2 v3)) (λv0.λv1.v0 v1) "
        "(λv0.(λv1.λv2.v1 (v1 (v1 v2))) (v0 (v0 v0)) v0)"
    )
    return parse(s)


def make_unsafe_ls_btree_v1(k: int) -> Term:
    from run_proto6_suite import make_unsafe_ls_btree_v1 as _mk
    return _mk(k)


def make_syn9_pre1_app() -> Term:
    env = {k: parse(v) for k, v in ID_GADGETS_SYN9.items()}
    return parse("λf. (I8 (λa. f a)) (I6 ((λu. λq. q) (λr. r)))", env)


def _load_local_srt_hard_terms() -> List[Tuple[str, Term]]:
    """Load hard SRT terms from local `research_auto_eta/dir8_strong_reduction_tests/repo/tests`
    plus built-in fallback BLC encodings."""
    out: List[Tuple[str, Term]] = []
    # 1. Built-in verified hard SRT terms (always available, even without external repo)
    for nm in ("SRT_list_foldr_sub", "SRT_meta_beta_star_succ2", "SRT_ftree_Lfoldr_7elems"):
        out.append((nm, parse_blc(BUILTIN_SRT_BLC[nm])))

    # 2. Try loading extra hard terms from local workspace SRT repo if readable
    repo_tests = pathlib.Path(ROOT) / "research_auto_eta" / "dir8_strong_reduction_tests" / "repo" / "tests"
    if repo_tests.exists():
        test_re = re.compile(r"^(?P<label>.*):\s*(?P<source>[01]+)\s+-\s+(?P<normal>[01]+)\s*$")
        ansi_re = re.compile(r"\x1b\[[0-9;]*m")
        try:
            lines = [ln.strip() for ln in repo_tests.read_text(encoding="utf-8").splitlines() if ln.strip()]
            # Pick known hard SRT indices from Sprint 16/19 (#874, #987, #1162) if within range
            for idx in (874, 987):
                if idx < len(lines):
                    m = test_re.match(lines[idx])
                    if m:
                        lbl = ansi_re.sub("", m.group("label")).strip().replace(" ", "_")[:24]
                        tm = parse_blc(m.group("source"))
                        if is_closed(tm):
                            out.append((f"SRT_repo_{idx}_{lbl}", tm))
        except OSError:
            pass
    return out


def build_9family_suite() -> List[Dict[str, Any]]:
    """Return ordered list of benchmark specs across ALL 9 isolated families."""
    specs: List[Dict[str, Any]] = []

    # Family 1: RC2^k_NOT_C2g (k = 8, 16, 24, 32, 40)
    for k in (8, 16, 24, 32, 40):
        specs.append({
            "name": f"RC2^{k}_NOT_C2g",
            "family": "F1_RC2k",
            "param": f"k={k}",
            "term": make_rc2_not_c2g(k),
            "placement": "allAPP",
            "root_demand": "nfrc",
            "schedule": "fifo",
            "max_steps": 10_000,
        })

    # Family 2: MultiQuery (k = 8, 16, 24)
    for k in (8, 16, 24):
        specs.append({
            "name": f"MultiQuery({k})",
            "family": "F2_MultiQuery",
            "param": f"k={k}",
            "term": make_multiquery(k),
            "placement": "allAPP",
            "root_demand": "nfrc",
            "schedule": "fifo",
            "max_steps": 20_000,
        })

    # Family 3: SqAltF0F1 (d = 1, 2, 3, 4)
    for d in (1, 2, 3, 4):
        specs.append({
            "name": f"SqAltF0F1({d})",
            "family": "F3_SqAltF0F1",
            "param": f"d={d}",
            "term": make_sq_alt_f0f1(d),
            "placement": "allAPP",
            "root_demand": "nfrc",
            "schedule": "fifo",
            "max_steps": 30_000,
        })

    # Family 4: Comm4_Sq (d = 1, 2)
    for d in (1, 2):
        specs.append({
            "name": f"Comm4_Sq({d})",
            "family": "F4_Comm4_Sq",
            "param": f"d={d}",
            "term": make_comm4_sq(d),
            "placement": "allAPP",
            "root_demand": "nfrc",
            "schedule": "fifo",
            "max_steps": 30_000,
        })

    # Family 5: dist_k (k = 1, 2, 4, 8, 12)
    for k in (1, 2, 4, 8, 12):
        specs.append({
            "name": f"dist_{k}",
            "family": "F5_dist_k",
            "param": f"k={k}",
            "term": make_dist_k(k),
            "placement": "allAPP",
            "root_demand": "nfrc",
            "schedule": "fifo",
            "max_steps": 30_000,
        })

    # Family 6: unsafe_LS_btree_v1 (k = 8, 16, 24, 32, 40)
    for k in (8, 16, 24, 32, 40):
        specs.append({
            "name": f"unsafe_LS_btree({k})",
            "family": "F6_unsafe_btree",
            "param": f"k={k}",
            "term": make_unsafe_ls_btree_v1(k),
            "placement": "allAPP",
            "root_demand": "nfrc",
            "schedule": "fifo",
            "max_steps": 30_000,
        })

    # Family 7: evo_1034 (u = 5k, 15k, 30k)
    evo_tm = parse(EVO_1034_STR)
    for u_cap in (5_000, 15_000, 30_000):
        specs.append({
            "name": f"evo_1034_{u_cap // 1000}k",
            "family": "F7_evo_1034",
            "param": f"u={u_cap}",
            "term": evo_tm,
            "placement": "allAPP",
            "root_demand": "nfrc",
            "schedule": "fifo",
            "max_steps": u_cap,
        })

    # Family 8: Omega (u = 10k, 50k) & SYN9_pre1_APP
    omega_tm = parse(OMEGA_STR)
    for u_cap in (10_000, 50_000):
        specs.append({
            "name": f"Omega_{u_cap // 1000}k",
            "family": "F8_Omega_SYN9",
            "param": f"u={u_cap}",
            "term": omega_tm,
            "placement": "allAPP",
            "root_demand": "nfrc",
            "schedule": "fifo",
            "max_steps": u_cap,
        })
    specs.append({
        "name": "SYN9_pre1_APP",
        "family": "F8_Omega_SYN9",
        "param": "allAPP",
        "term": make_syn9_pre1_app(),
        "placement": "allAPP",
        "root_demand": "nfrc",
        "schedule": "fifo",
        "max_steps": 10_000,
    })

    # Family 9: Real-world SRT hard terms + uni.blc Tower-1 sample
    uni_path = pathlib.Path(ROOT) / "research_auto_eta" / "dir8_strong_reduction_tests" / "repo" / "uni.blc"
    uni_bits = UNI_BLC_EXACT
    if uni_path.exists():
        try:
            raw = uni_path.read_text(encoding="utf-8").strip()
            if raw and set(raw) <= {"0", "1"}:
                uni_bits = raw
        except OSError:
            pass

    for nm, tm in _load_local_srt_hard_terms():
        specs.append({
            "name": nm,
            "family": "F9_SRT_uni",
            "param": "SRT",
            "term": tm,
            "placement": "allAPP",
            "root_demand": "nfrc",
            "schedule": "fifo",
            "max_steps": 5_000,
        })

    # uni.blc Tower-1 samples
    s_term = Lam(Lam(Lam(App(App(Var(2), Var(0)), App(Var(1), Var(0))))))
    skk = App(App(s_term, K_TERM), K_TERM)
    c2c2i = App(App(church(2), church(2)), I_TERM)
    for unm, target_tm in (("uni1_SKK", skk), ("uni1_C2C2I", c2c2i), ("uni1_SqAlt1", make_sq_alt_f0f1(1))):
        tw_tm = parse_blc(towerify_blc(to_blc(target_tm), height=1, uni_blc=uni_bits))
        specs.append({
            "name": unm,
            "family": "F9_SRT_uni",
            "param": "tower=1",
            "term": tw_tm,
            "placement": "allAPP",
            "root_demand": "nfrc",
            "schedule": "fifo",
            "max_steps": 6_000,
        })

    return specs


# =============================================================================
# 2. Schedule-Locked Pure-F+ LS10 Trace Recorder with Exact Handle RC / DROP
# =============================================================================

@dataclass
class _RecCell:
    tag: str
    traj_h: int = ID_HANDLE
    is_closed: bool = False
    orig_id: int = -1


class TraceRecordingLS10Net:
    """Pure-F+ 10-Tag LS10 interaction net that records a schedule-locked BK trace.

    Every wire and every `dup` trajectory is represented by a handle ID `h >= 0`
    (`0 == ID`). Exact net-external refcounting (`_rc[h]`) emits `DROP(h, step_u)`
    immediately when a handle has zero remaining external references in the net.
    Ground-truth boolean decisions for every `QUERY` are computed by the exact
    deterministic `P3b` oracle (and cross-verified against `LS10FusedNet`).
    """

    def __init__(self) -> None:
        # Ground-truth Pure-F+ oracle (deterministic P3b + SymBit + Jez Tier-2)
        self._bits = SymBitOps(enable_jez_tier2=True, enable_eq_memo=True)
        self._rops = P3bRopeOps(
            enable_pow=True,
            enable_boundary_cancel=True,
            enable_intern=True,
            enable_dag_safe_avl=True,
        )
        self._eval = P3bRopeEval(self._bits, enable_orbit_jump=True)

        # Trace state & exact handle refcounting
        self._ops: List[TraceOp] = []
        self._next_h: int = 1
        self._step_u: int = 0
        self._truth: Dict[int, P3bRope] = {ID_HANDLE: P3B_ID}
        self._rc: Dict[int, int] = {}            # external net refcount (wires + dup cells + pinned)
        self._live_handles: Set[int] = set()
        self._peak_live_handles: int = 0
        self._pinned: Set[int] = set()
        self._pending_drops: List[int] = []

        # Minimal syntactic handle metadata (purely local handle-ID awareness, no cheating!)
        self._inv_of: Dict[int, int] = {}        # if h = INVERSE(base), map h -> base
        self._pow_info: Dict[int, Tuple[int, int]] = {}  # if h = POW(base, e), map h -> (base, e)

        # Pinned basis generators x_0 = bshift(0, 1, False) and del0_fwd = bshift(0, 1, True)
        self._x0_h = self._emit_bshift(0, 1, False)
        self._pin(self._x0_h)
        self._del0_fwd_h = self._emit_bshift(0, 1, True)
        self._pin(self._del0_fwd_h)

        # Net graph state
        self.nodes: Dict[int, _RecCell] = {}
        self.mate: Dict[Endpoint, Tuple[Endpoint, int]] = {}
        self.next_id: int = 0
        self.active_pairs: Set[Tuple[int, int]] = set()
        self._active_fifo: Deque[Tuple[int, int]] = deque()
        self.closed_loops: int = 0

        # Counters
        self.beta_commits = 0
        self.dup_ann = 0
        self.dup_comm = 0
        self.dup_app = 0
        self.dup_lam = 0
        self.dup_lapp = 0
        self.era_commits = 0
        self.decisions: List[Tuple[int, str]] = []

    # --- Handle lifecycle & exact refcounting ---

    def _register_handle(self, h: int, truth_rope: P3bRope) -> int:
        self._truth[h] = truth_rope
        self._rc[h] = 0
        self._live_handles.add(h)
        if len(self._live_handles) > self._peak_live_handles:
            self._peak_live_handles = len(self._live_handles)
        # Newly created handle is transient until retained or flushed at step boundary
        self._pending_drops.append(h)
        return h

    def _pin(self, h: int) -> None:
        if h != ID_HANDLE:
            self._pinned.add(h)
            self._rc[h] = self._rc.get(h, 0) + 1

    def _inc(self, h: int) -> None:
        if h != ID_HANDLE:
            assert h in self._live_handles, f"Use-after-drop of handle {h} at u={self._step_u}"
            self._rc[h] += 1

    def _dec(self, h: int) -> None:
        if h != ID_HANDLE:
            self._rc[h] -= 1
            assert self._rc[h] >= 0, f"Negative rc for handle {h}"
            if self._rc[h] == 0:
                self._pending_drops.append(h)

    def _flush_drops(self) -> None:
        if not self._pending_drops:
            return
        seen: Set[int] = set()
        for h in self._pending_drops:
            if h in seen or h == ID_HANDLE or h in self._pinned:
                continue
            seen.add(h)
            if h in self._live_handles and self._rc.get(h, 0) == 0:
                self._live_handles.remove(h)
                self._rc.pop(h, None)
                self._truth.pop(h, None)
                self._inv_of.pop(h, None)
                self._pow_info.pop(h, None)
                self._ops.append((OP_DROP, h, self._step_u))
        self._pending_drops.clear()

    def _emit_bshift(self, m: int, k: int, towards_b: bool) -> int:
        if k <= 0:
            return ID_HANDLE
        h = self._next_h
        self._next_h += 1
        self._ops.append((OP_NEW_BSHIFT, h, m, k, towards_b, self._step_u))
        return self._register_handle(h, self._rops.mk_bshift(m, k, towards_b))

    def _emit_inv(self, a: int) -> int:
        if a == ID_HANDLE:
            return ID_HANDLE
        assert a in self._live_handles
        base = self._inv_of.get(a)
        if base is not None and base in self._live_handles:
            return base
        h = self._next_h
        self._next_h += 1
        self._ops.append((OP_INVERSE, h, a, self._step_u))
        self._inv_of[h] = a
        return self._register_handle(h, self._rops.rev(self._truth[a]))

    def _emit_lift(self, a: int, d: int) -> int:
        if a == ID_HANDLE or d <= 0:
            return a
        assert a in self._live_handles
        h = self._next_h
        self._next_h += 1
        self._ops.append((OP_LIFT, h, a, d, self._step_u))
        return self._register_handle(h, self._rops.lift(self._truth[a], d))

    def _emit_pow(self, base: int, exp: int) -> int:
        if base == ID_HANDLE or exp == 0:
            return ID_HANDLE
        if exp == 1:
            return base
        assert base in self._live_handles
        h = self._next_h
        self._next_h += 1
        self._ops.append((OP_POW, h, base, exp, self._step_u))
        self._pow_info[h] = (base, exp)
        return self._register_handle(h, self._rops.mk_pow(self._truth[base], exp))

    def _emit_compose(self, a: int, b: int) -> int:
        if a == ID_HANDLE:
            return b
        if b == ID_HANDLE:
            return a
        assert a in self._live_handles and b in self._live_handles
        # Purely syntactic handle-ID repeat -> POW(base, e)
        if a == b:
            pi = self._pow_info.get(a)
            if pi is not None and pi[0] in self._live_handles:
                return self._emit_pow(pi[0], pi[1] * 2)
            return self._emit_pow(a, 2)
        pa = self._pow_info.get(a)
        pb = self._pow_info.get(b)
        if pa is not None and pa[0] == b and pa[0] in self._live_handles:
            return self._emit_pow(pa[0], pa[1] + 1)
        if pb is not None and pb[0] == a and pb[0] in self._live_handles:
            return self._emit_pow(pb[0], pb[1] + 1)
        if pa is not None and pb is not None and pa[0] == pb[0] and pa[0] in self._live_handles:
            return self._emit_pow(pa[0], pa[1] + pb[1])

        h = self._next_h
        self._next_h += 1
        self._ops.append((OP_COMPOSE, h, a, b, self._step_u))
        return self._register_handle(h, self._rops.cat(self._truth[a], self._truth[b]))

    def _emit_query_beta(self, w_h: int) -> bool:
        rw = self._truth[w_h]
        if rw is P3B_ID or rw.lo > 0:
            ans = True
        elif rw.ts == 0:
            ans = (rw.sh == 0)
        else:
            ans = (self._eval.eval_from_base(rw)[0] == 0)
        self._ops.append((OP_QUERY, Q_BETA_SLOT0, w_h, ID_HANDLE, self._step_u, ans))
        return ans

    def _emit_query_dup_eq(self, pa_h: int, pb_h: int) -> bool:
        ra, rb = self._truth[pa_h], self._truth[pb_h]
        if ra is rb:
            ans = True
        else:
            w_loop = self._rops.cat(ra, self._rops.rev(rb))
            if w_loop is P3B_ID or w_loop.lo > 0 or (w_loop.ts == 0 and w_loop.sh == 0):
                ans = True
            elif w_loop.ts == 0 and w_loop.sh != 0:
                ans = False
            else:
                pta = self._eval.eval_from_base(ra)
                ptb = self._eval.eval_from_base(rb)
                ans = (pta[0] == ptb[0]) and self._bits.eq(pta[1], ptb[1])
        self._ops.append((OP_QUERY, Q_DUP_EQ, pa_h, pb_h, self._step_u, ans))
        return ans

    # --- Net construction & contraction (exact 10-tag Pure-F+ LS10 semantics) ---

    def alloc(
        self,
        tag: str,
        lvl: Optional[int] = None,
        traj_h: Optional[int] = None,
        is_closed: bool = False,
        orig_id: Optional[int] = None,
    ) -> int:
        nid = self.next_id
        self.next_id += 1
        th = ID_HANDLE
        if tag in ("dupPos", "dupNeg"):
            if traj_h is None:
                assert lvl is not None
                th = ID_HANDLE if lvl == 0 else self._emit_bshift(0, lvl, False)
            else:
                th = traj_h
            self._inc(th)
        oid = (nid if orig_id is None else orig_id) if tag in ("dupPos", "dupNeg") else -1
        self.nodes[nid] = _RecCell(tag=tag, traj_h=th, is_closed=is_closed, orig_id=oid)
        return nid

    def link(self, a: Endpoint, b: Endpoint, w_h: int = ID_HANDLE) -> None:
        if a == b:
            self.closed_loops += 1
            return
        w_rev = self._emit_inv(w_h)
        self._inc(w_h)
        self._inc(w_rev)
        self.mate[a] = (b, w_h)
        self.mate[b] = (a, w_rev)
        if a[0] == "port" and b[0] == "port" and a[2] == 0 and b[2] == 0:
            pa, pb = TAG_PRINCIPAL[self.nodes[a[1]].tag], TAG_PRINCIPAL[self.nodes[b[1]].tag]
            assert pa != pb, f"Same polarity principal link: {a} -- {b}"
            pair = (a[1], b[1]) if pa == POS else (b[1], a[1])
            if pair not in self.active_pairs:
                self.active_pairs.add(pair)
                self._active_fifo.append(pair)

    def compile_term(self, term: Term, placement: str = "allAPP", root_demand: str = "nfrc") -> int:
        assert is_closed(term), "TraceRecordingLS10Net requires a closed lambda-term"
        adj: Dict[Tuple, List[Tuple[Tuple, int]]] = {}
        vid_counter = 0

        def new_vjoint() -> Tuple[str, int]:
            nonlocal vid_counter
            vid_counter += 1
            return ("v", vid_counter)

        def vlink(a: Tuple, b: Tuple, w_h: int = ID_HANDLE) -> None:
            w_rev = self._emit_inv(w_h)
            self._inc(w_h)
            self._inc(w_rev)
            adj.setdefault(a, []).append((b, w_h))
            adj.setdefault(b, []).append((a, w_rev))

        def ep_joint(ep: Endpoint) -> Tuple:
            return ("ep", ep)

        def make_del0_chain(cnt: int) -> int:
            return ID_HANDLE if cnt <= 0 else self._emit_bshift(0, cnt, False)

        def enc(t: Term, path: Tuple[str, ...]) -> Tuple[Tuple, Dict[int, Tuple[Tuple, int]]]:
            if isinstance(t, Var):
                j1, j2 = new_vjoint(), new_vjoint()
                vlink(j1, j2)
                return j1, {t.idx: (j2, 0)}
            if isinstance(t, Lam):
                body_root, body_fvs = enc(t.body, path + ("b",))
                is_cl = all(k == 0 for k in body_fvs.keys())
                l = self.alloc("lam", is_closed=is_cl)
                vlink(ep_joint(("port", l, 2)), body_root)
                if 0 in body_fvs:
                    j0, cnt0 = body_fvs[0]
                    vlink(ep_joint(("port", l, 1)), j0, make_del0_chain(cnt0))
                else:
                    e = self.alloc("eraNeg")
                    vlink(ep_joint(("port", l, 1)), ep_joint(("port", e, 0)))
                out_fvs: Dict[int, Tuple[Tuple, int]] = {}
                for k, (vj, cnt) in body_fvs.items():
                    if k > 0:
                        out_fvs[k - 1] = (vj, cnt + 1)
                return ep_joint(("port", l, 0)), out_fvs

            active = (placement == "allAPP") or (placement == "alt" and len(path) % 2 == 1)
            fn_root, fn_fvs = enc(t.fn, path + ("f",))
            arg_root, arg_fvs = enc(t.arg, path + ("a",))
            a = self.alloc("app" if active else "lapp")
            vlink(ep_joint(("port", a, 0 if active else 2)), fn_root)
            vlink(ep_joint(("port", a, 1)), arg_root)
            out_fvs = {x: jc for x, jc in fn_fvs.items() if x not in arg_fvs}
            for x, (aj, acnt) in arg_fvs.items():
                if x in fn_fvs:
                    fj, fcnt = fn_fvs[x]
                    dp = self.alloc("dupNeg", lvl=x)
                    vlink(ep_joint(("port", dp, 1)), fj, make_del0_chain(fcnt))
                    vlink(ep_joint(("port", dp, 2)), aj, make_del0_chain(acnt))
                    out_fvs[x] = (ep_joint(("port", dp, 0)), 0)
                else:
                    out_fvs[x] = (aj, acnt)
            return ep_joint(("port", a, 2 if active else 0)), out_fvs

        root_joint, fvs = enc(term, ())
        assert not fvs
        if root_demand in ("nfrc", "frc"):
            rd = self.alloc("nfrcNeg" if root_demand == "nfrc" else "frc")
            vlink(ep_joint(ROOT_EP), ep_joint(("port", rd, 1)))
            vlink(ep_joint(("port", rd, 0)), root_joint)
        elif root_demand == "none":
            vlink(ep_joint(ROOT_EP), root_joint)
        else:
            raise ValueError(root_demand)

        visited_eps: Set[Endpoint] = set()
        for j in list(adj.keys()):
            if j[0] != "ep":
                continue
            ep1: Endpoint = j[1]
            if ep1 in visited_eps:
                continue
            prev, (curr, acc) = j, adj[j][0]
            while curr[0] == "v":
                nbrs = adj[curr]
                nxt, ws = nbrs[1] if nbrs[0][0] == prev else nbrs[0]
                acc = self._emit_compose(acc, ws)
                prev, curr = curr, nxt
            ep2: Endpoint = curr[1]
            visited_eps.add(ep1)
            visited_eps.add(ep2)
            self.link(ep1, ep2, acc)

        # Release temporary adjacency list references and flush compile-time drops
        for nbs in adj.values():
            for _, wh in nbs:
                self._dec(wh)
        adj.clear()
        self._flush_drops()
        return len(self.nodes)

    def _begin_contract(self, pos_id: int, neg_id: int):
        a, b = self.nodes.pop(pos_id), self.nodes.pop(neg_id)
        oa, w_ab = self.mate.pop(("port", pos_id, 0))
        ob, w_ba = self.mate.pop(("port", neg_id, 0))
        assert oa == ("port", neg_id, 0) and ob == ("port", pos_id, 0)
        # Keep w_ab and dup trajs alive until _end_contract completes
        self._step_release: List[int] = [w_ab, w_ba]
        if a.tag in ("dupPos", "dupNeg"):
            self._step_release.append(a.traj_h)
        if b.tag in ("dupPos", "dupNeg"):
            self._step_release.append(b.traj_h)

        ka, kb = len(TAG_AUX[a.tag]), len(TAG_AUX[b.tag])
        o2s: Dict[Endpoint, Endpoint] = {}
        sa = [o2s.setdefault(("port", pos_id, s), ("sock", s - 1, 0)) for s in range(1, ka + 1)]
        sb = [o2s.setdefault(("port", neg_id, s), ("sock", ka + s - 1, 0)) for s in range(1, kb + 1)]
        self._sock_outer: Dict[Endpoint, Tuple[Endpoint, int]] = {}
        for old_ep, sock in o2s.items():
            other, w = self.mate.pop(old_ep)
            self._step_release.append(w)
            if other in o2s:
                self._sock_outer[sock] = (o2s[other], w)
            else:
                _, w_other = self.mate.pop(other)
                self._step_release.append(w_other)
                self._sock_outer[sock] = (other, w)
        self._pending: List[Tuple[Endpoint, Endpoint, int]] = []
        return a, b, w_ab, sa, sb

    def _patch(self, u: Endpoint, v: Endpoint, w_h: int = ID_HANDLE) -> None:
        self._pending.append((u, v, w_h))

    def _end_contract(self) -> None:
        adj: Dict[Endpoint, List[Tuple[Endpoint, int]]] = {}
        adj_handles: List[int] = []

        def add(u: Endpoint, v: Endpoint, w_h: int) -> None:
            w_rev = self._emit_inv(w_h)
            self._inc(w_h)
            self._inc(w_rev)
            adj_handles.append(w_h)
            adj_handles.append(w_rev)
            adj.setdefault(u, []).append((v, w_h))
            adj.setdefault(v, []).append((u, w_rev))

        seen: Set[Tuple[Endpoint, Endpoint]] = set()
        for sock, (other, w) in self._sock_outer.items():
            if other[0] == "sock":
                k = (min(sock, other), max(sock, other))
                if k not in seen:
                    seen.add(k)
                    add(sock, other, w)
            else:
                add(sock, other, w)
        for u, v, w in self._pending:
            if u[0] == "sock" or v[0] == "sock":
                add(u, v, w)
            else:
                self.link(u, v, w)
        vis: Set[Endpoint] = set()
        for ep in list(adj):
            if ep[0] == "sock" or ep in vis:
                continue
            prev, (cur, acc) = ep, adj[ep][0]
            while cur[0] == "sock":
                nbs = adj[cur]
                nxt, ws = nbs[1] if nbs[0][0] == prev else nbs[0]
                acc = self._emit_compose(acc, ws)
                prev, cur = cur, nxt
            vis.update((ep, cur))
            self.link(ep, cur, acc)

        self._sock_outer.clear()
        self._pending.clear()
        for h in adj_handles:
            self._dec(h)
        for h in self._step_release:
            self._dec(h)
        self._step_release.clear()
        self._flush_drops()

    def step_pair(self, pos_id: int, neg_id: int) -> str:
        self.active_pairs.remove((pos_id, neg_id))
        self._step_u += 1
        a, b, w_ab, ext_a, ext_b = self._begin_contract(pos_id, neg_id)
        ta, tb = a.tag, b.tag

        # 1. Erasers
        if ta == "eraPos" or tb == "eraNeg":
            self.era_commits += 1
            ext, other_tag = (ext_b, tb) if ta == "eraPos" else (ext_a, ta)
            for j, pol in enumerate(TAG_AUX[other_tag]):
                self._patch(ext[j], ("port", self.alloc("eraPos" if pol == POS else "eraNeg"), 0))
            self._end_contract()
            return f"{ta}_{tb}"

        # 2. Zero-eval 10-tag demand control rules
        if ta == "lapp" and tb in ("app", "frc", "nfrcNeg"):
            an, cn = self.alloc("app"), self.alloc(tb)
            self._patch(ext_a[0], ("port", an, 1))
            self._patch(ext_a[1], ("port", an, 0))
            self._patch(("port", an, 2), ("port", cn, 0), w_ab)
            for j, ep in enumerate(ext_b):
                self._patch(ep, ("port", cn, 1 + j))
            self._end_contract()
            return f"lapp_{tb}"

        if ta == "lam" and tb == "frc":
            ln = self.alloc("lam", is_closed=a.is_closed)
            self._patch(("port", ln, 0), ext_b[0], w_ab)
            self._patch(ext_a[0], ("port", ln, 1))
            self._patch(ext_a[1], ("port", ln, 2))
            self._end_contract()
            return "lam_frc"

        if ta == "nfrcPos" and tb == "nfrcNeg":
            self._patch(ext_a[0], ext_b[0], w_ab)
            self._end_contract()
            return "nfrc_ann"

        if ta == "lam" and tb == "nfrcNeg":
            c0 = self.alloc("lam", is_closed=a.is_closed)
            f0n, f1n = self.alloc("nfrcPos"), self.alloc("nfrcNeg")
            self._patch(("port", c0, 0), ext_b[0], w_ab)
            self._patch(ext_a[0], ("port", f0n, 0))
            self._patch(ext_a[1], ("port", f1n, 0))
            self._patch(("port", f0n, 1), ("port", c0, 1))
            self._patch(("port", f1n, 1), ("port", c0, 2))
            self._end_contract()
            return "lam_nfrcNeg"

        if ta == "nfrcPos":
            c0 = self.alloc(tb, traj_h=b.traj_h, orig_id=(b.orig_id if tb == "dupNeg" else None))
            self._patch(ext_a[0], ("port", c0, 0), w_ab)
            for j, pol in enumerate(TAG_AUX[tb]):
                fj = self.alloc("nfrcPos" if pol == POS else "nfrcNeg")
                self._patch(("port", fj, 0), ext_b[j])
                self._patch(("port", c0, j + 1), ("port", fj, 1))
            self._end_contract()
            return f"nfrcPos_{tb}"

        if ta == "dupPos" and tb in ("frc", "nfrcNeg"):
            c0, c1 = self.alloc(tb), self.alloc(tb)
            f0 = self.alloc("dupPos", traj_h=a.traj_h, orig_id=a.orig_id)
            self._patch(ext_a[0], ("port", c0, 0))
            self._patch(ext_a[1], ("port", c1, 0))
            self._patch(("port", f0, 0), ext_b[0], w_ab)
            self._patch(("port", c0, 1), ("port", f0, 1))
            self._patch(("port", c1, 1), ("port", f0, 2))
            self._end_contract()
            return f"dupPos_{tb}"

        # 3. Beta (`lam >< app`) -> QUERY("beta_slot0", w_ab)
        if ta == "lam" and tb == "app":
            self.beta_commits += 1
            is_slot0 = self._emit_query_beta(w_ab)
            if is_slot0:
                w_beta = self._emit_compose(self._del0_fwd_h, w_ab)
            else:
                w_lifted = self._emit_lift(w_ab, 1)
                w_beta = self._emit_compose(w_lifted, self._del0_fwd_h)
            self._patch(ext_a[0], ext_b[0], w_beta)
            self._patch(ext_a[1], ext_b[1], w_beta)
            self._end_contract()
            return "beta"

        # 4. `dupPos >< dupNeg` -> QUERY("dup_eq", p_ja, b.traj)
        if ta == "dupPos" and tb == "dupNeg":
            p_ja = self._emit_compose(a.traj_h, w_ab)
            is_eq = self._emit_query_dup_eq(p_ja, b.traj_h)
            if is_eq:
                self.dup_ann += 1
                self._patch(ext_a[0], ext_b[0], w_ab)
                self._patch(ext_a[1], ext_b[1], w_ab)
                rule = "dup_ann"
            else:
                self.dup_comm += 1
                w_rev = self._emit_inv(w_ab)
                p_jb = self._emit_compose(b.traj_h, w_rev)
                c0 = self.alloc("dupNeg", traj_h=p_jb, orig_id=b.orig_id)
                c1 = self.alloc("dupNeg", traj_h=p_jb, orig_id=b.orig_id)
                f0 = self.alloc("dupPos", traj_h=p_ja, orig_id=a.orig_id)
                f1 = self.alloc("dupPos", traj_h=p_ja, orig_id=a.orig_id)
                self._patch(ext_a[0], ("port", c0, 0), ID_HANDLE)
                self._patch(ext_a[1], ("port", c1, 0), ID_HANDLE)
                self._patch(("port", f0, 0), ext_b[0], ID_HANDLE)
                self._patch(("port", f1, 0), ext_b[1], ID_HANDLE)
                for i, c in enumerate((c0, c1)):
                    for j, f in enumerate((f0, f1)):
                        self._patch(("port", c, j + 1), ("port", f, i + 1), w_ab)
                rule = "dup_comm"
            self.decisions.append((self._step_u, rule))
            self._end_contract()
            return rule

        # 5. `dupPos >< app`
        if ta == "dupPos" and tb == "app":
            self.dup_app += 1
            p_ja = self._emit_compose(a.traj_h, w_ab)
            c0, c1 = self.alloc("app"), self.alloc("app")
            f0 = self.alloc("dupNeg", traj_h=p_ja, orig_id=a.orig_id)
            f1 = self.alloc("dupPos", traj_h=p_ja, orig_id=a.orig_id)
            self._patch(ext_a[0], ("port", c0, 0), w_ab)
            self._patch(ext_a[1], ("port", c1, 0), w_ab)
            self._patch(("port", f0, 0), ext_b[0], ID_HANDLE)
            self._patch(("port", f1, 0), ext_b[1], ID_HANDLE)
            self._patch(("port", c0, 1), ("port", f0, 1), ID_HANDLE)
            self._patch(("port", c1, 1), ("port", f0, 2), ID_HANDLE)
            self._patch(("port", c0, 2), ("port", f1, 1), ID_HANDLE)
            self._patch(("port", c1, 2), ("port", f1, 2), ID_HANDLE)
            self._end_contract()
            return "dup_app"

        # 6. `lam >< dupNeg`
        if ta == "lam" and tb == "dupNeg":
            self.dup_lam += 1
            w_rev = self._emit_inv(w_ab)
            q = self._emit_compose(b.traj_h, w_rev)
            q_lift = self._emit_lift(q, 1)
            p_jb_lifted = self._emit_compose(self._x0_h, q_lift)
            c0 = self.alloc("lam", is_closed=a.is_closed)
            c1 = self.alloc("lam", is_closed=a.is_closed)
            f0 = self.alloc("dupPos", traj_h=p_jb_lifted, orig_id=b.orig_id)
            f1 = self.alloc("dupNeg", traj_h=p_jb_lifted, orig_id=b.orig_id)
            self._patch(("port", c0, 0), ext_b[0], w_ab)
            self._patch(("port", c1, 0), ext_b[1], w_ab)
            self._patch(ext_a[0], ("port", f0, 0), ID_HANDLE)
            self._patch(ext_a[1], ("port", f1, 0), ID_HANDLE)
            self._patch(("port", f0, 1), ("port", c0, 1), ID_HANDLE)
            self._patch(("port", f0, 2), ("port", c1, 1), ID_HANDLE)
            self._patch(("port", f1, 1), ("port", c0, 2), ID_HANDLE)
            self._patch(("port", f1, 2), ("port", c1, 2), ID_HANDLE)
            self._end_contract()
            return "dup_lam"

        # 7. `lapp >< dupNeg`
        if ta == "lapp" and tb == "dupNeg":
            self.dup_lapp += 1
            w_rev = self._emit_inv(w_ab)
            p_jb = self._emit_compose(b.traj_h, w_rev)
            c0, c1 = self.alloc("lapp"), self.alloc("lapp")
            f0 = self.alloc("dupNeg", traj_h=p_jb, orig_id=b.orig_id)
            f1 = self.alloc("dupNeg", traj_h=p_jb, orig_id=b.orig_id)
            self._patch(("port", c0, 0), ext_b[0], w_ab)
            self._patch(("port", c1, 0), ext_b[1], w_ab)
            self._patch(ext_a[0], ("port", f0, 0), ID_HANDLE)
            self._patch(ext_a[1], ("port", f1, 0), ID_HANDLE)
            self._patch(("port", f0, 1), ("port", c0, 1), ID_HANDLE)
            self._patch(("port", f0, 2), ("port", c1, 1), ID_HANDLE)
            self._patch(("port", f1, 1), ("port", c0, 2), ID_HANDLE)
            self._patch(("port", f1, 2), ("port", c1, 2), ID_HANDLE)
            self._end_contract()
            return "dup_lapp"

        raise RuntimeError(f"Unhandled active pair {ta} >< {tb}")

    def _pick_pair(self, schedule: str, rng: random.Random) -> Tuple[int, int]:
        if schedule == "fifo":
            while self._active_fifo:
                p = self._active_fifo.popleft()
                if p in self.active_pairs:
                    return p
            return min(self.active_pairs)
        if schedule == "min_id":
            return min(self.active_pairs)
        if schedule == "lifo":
            return max(self.active_pairs)
        if schedule == "random":
            return rng.choice(sorted(self.active_pairs))
        raise ValueError(schedule)

    def record(
        self,
        name: str,
        family: str,
        param: str,
        term: Term,
        placement: str = "allAPP",
        root_demand: str = "nfrc",
        schedule: str = "fifo",
        seed: int = 0,
        max_steps: int = 50_000,
    ) -> BKTrace:
        t0 = time.perf_counter()
        self.compile_term(term, placement=placement, root_demand=root_demand)
        rng = random.Random(seed)
        steps = 0
        while self.active_pairs and steps < max_steps:
            p = self._pick_pair(schedule, rng)
            self.step_pair(p[0], p[1])
            steps += 1
        halted = len(self.active_pairs) == 0
        dt = time.perf_counter() - t0
        return BKTrace(
            name=name,
            family=family,
            param=param,
            schedule=schedule,
            placement=placement,
            root_demand=root_demand,
            u_commits=self._step_u,
            halted=halted,
            beta_commits=self.beta_commits,
            dup_ann=self.dup_ann,
            dup_comm=self.dup_comm,
            dup_app=self.dup_app,
            dup_lam=self.dup_lam,
            dup_lapp=self.dup_lapp,
            era_commits=self.era_commits,
            max_handle_id=self._next_h - 1,
            peak_live_handles=self._peak_live_handles,
            ops=self._ops,
            meta={
                "record_wall_s": round(dt, 4),
                "max_bit_len_oracle": self._eval.max_bit_len,
                "final_live_handles": len(self._live_handles),
            },
        )


def verify_recorder_vs_ls10(spec: Dict[str, Any]) -> Tuple[BKTrace, bool, str]:
    """Record a trace and cross-verify exact lockstep against `LS10FusedNet`."""
    rec = TraceRecordingLS10Net()
    tr = rec.record(
        name=spec["name"],
        family=spec["family"],
        param=spec["param"],
        term=spec["term"],
        placement=spec["placement"],
        root_demand=spec["root_demand"],
        schedule=spec["schedule"],
        max_steps=spec["max_steps"],
    )
    ref = LS10FusedNet(enable_fast_path=True, enable_dag_safe_avl=True, enable_jez_tier2=True, cache_k=0)
    ref.compile_term(spec["term"], placement=spec["placement"], root_demand=spec["root_demand"])
    ref_decs: List[Tuple[int, str]] = []
    orig_step = ref.step_pair

    def wrap(a: int, b: int) -> str:
        r = orig_step(a, b)
        if r in ("dup_ann", "dup_comm"):
            ref_decs.append((ref.stats.u_commits, r))
        return r

    ref.step_pair = wrap  # type: ignore[method-assign]
    st = ref.run(schedule=spec["schedule"], max_steps=spec["max_steps"], measure_heap=False)
    ok = (
        tr.halted == st.halted
        and tr.u_commits == st.u_commits
        and tr.beta_commits == st.beta_commits
        and tr.dup_ann == st.dup_ann
        and tr.dup_comm == st.dup_comm
        and rec.decisions == ref_decs
    )
    msg = (
        "OK"
        if ok
        else f"MISMATCH rec=(u={tr.u_commits},ann={tr.dup_ann},comm={tr.dup_comm}) "
        f"vs ls10=(u={st.u_commits},ann={st.dup_ann},comm={st.dup_comm})"
    )
    return tr, ok, msg


if __name__ == "__main__":
    print("=== Smoke-testing TraceRecordingLS10Net across all 9 families ===", flush=True)
    suite = build_9family_suite()
    print(f"Total benchmark specs across 9 families: {len(suite)}", flush=True)
    # Smoke-verify one representative per family against LS10FusedNet
    seen_fam: Set[str] = set()
    for sp in suite:
        if sp["family"] in seen_fam:
            continue
        seen_fam.add(sp["family"])
        tr, ok, msg = verify_recorder_vs_ls10(sp)
        cnts = tr.op_counts()
        print(
            f"  [{sp['family']:15s}] {sp['name']:26s} | u={tr.u_commits:5d} h={str(tr.halted)[0]} "
            f"ops={cnts['TOTAL_OPS']:6d} q={cnts['QUERY']:4d} pow={cnts['POW']:3d} drop={cnts['DROP']:6d} "
            f"peakH={tr.peak_live_handles:5d} | lockstep={msg}",
            flush=True,
        )
        assert ok, msg
    print("All 9 family representatives passed 100% exact LS10 lockstep!", flush=True)
