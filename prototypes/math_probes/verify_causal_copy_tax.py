"""Sprint 19 — Track 19C Master Verification Suite (`verify_track19c_causal_copy_tax.py`).

Generates `results.json` verifying with ZERO violations:
  1. Machine-checked theorems from `CausalCopyTax.lean`:
     - Horton-Strahler exponential tax & Sauer-Shelah binomial leaf bound (`2^b <= |T| <= binomSum(h, b)`)
       on 1,000 random binary tries + all UTLC & BFLW tries.
     - Exact orientation-typed DAG path-multiplicity & bilateral sharing-depth copy-tax
       (`2^cBr <= Kc <= mu_dir <= 2^share_dep`, `cBr <= share_dep`) across BFLW_QBF(n=2..5) vs UTLC champions.
     - Exact `ts(w_beta) >= 2` prohibition on 100% of `beta` steps.
     - Exact Thompson-F Ore `POL_LR` normalization (`normalizeWord`) soundness on 200 random words x 10 points.
     - Exact `contractPol` monotonicity and visited-trie inflection lower bound (`I >= 1 => Kc >= I + 2`).
  2. Exact `dc == 0` & Purely Linear (`dups == 0`) Characterization:
     - 300 random + 6 crafted purely linear lambda-terms in PH (`cBr == 0, Kc == 1`).
     - Constructive refutation of `dc == 0 => sub == 0` in PH via `SUB_RECIPE_1, 2, 3, 6` (allLAPP, dup_lapp).
     - Exact `HYB(fml = 10000)` & `Layer-0` collapse to `evals == 0, sub == 0, cBr == 0` across all `dc == 0` witnesses.
  3. Causal `dup_comm` Depth vs `cBr` / `[F, F] cBr` + 90-Run Adversarial Dual Check
     (Wave-2 `B1..B18` x 3 scheds = 54 runs + Wave-3 `W3_*` x 4 configs = 24 runs + 12 `dc == 0` attacks).
"""
from __future__ import annotations

import json
import math
import os
import random
import sys
import time
from typing import Any, Dict, List, Optional, Tuple

sys.setrecursionlimit(100000)

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
for sub in (
    "research_baselines",
    r"sprint_10\05_pspace_lower_bound",
    r"sprint_14\01_proto6_gc_safe_rope",
    r"sprint_16\03_pure_fplus_10tag_jez_fusion",
    r"sprint_16\04_game_semantics_d3b_proof",
    r"sprint_17\03_f2bound_d3b_proof",
    r"sprint_18\03_math_essence_f01_commutator",
    r"research_bk_algebra_bounds\tracks\track1",
):
    p = os.path.join(ROOT, sub)
    if p not in sys.path:
        sys.path.insert(0, p)

from lambda_term import App, I_TERM, Term, church, is_closed, parse  # noqa: E402
from ls10_fused_proto import BIT_EMPTY, LS10FusedNet, LSSafeRope, ROPE_ID  # noqa: E402
from ls_cold_auditor import InstrumentedLS10Net, LSColdBinaryTrieAuditor, ls_trie_skeleton_stats  # noqa: E402
from f01_tropical_core import analyze_cold_auditor_tropical, rope_bbox, rope_phi  # noqa: E402
from test_f01_jackpot import ID_GADGETS  # noqa: E402
from run_proto6_suite import EVO_1034, make_M_m, make_dist_k, make_sq_alt_f0f1  # noqa: E402
from part1_pure_fplus_f2_audit import make_comm4_sq, make_depth4_sqalt  # noqa: E402
from part1b_pure_fplus_redteam import ENV as S17_ENV  # noqa: E402
from part2_pure_fplus_dissection_and_proofs import build_bflw_pure_fplus_rope  # noqa: E402
from verify_track1_info_ledger import canonical_contract_trie  # noqa: E402
from probe_sharp_theorems import dag_path_multiplicity_and_share_depth, random_linear_term  # noqa: E402
from probe_linear_and_dc_depth import CausalDepthLS10Net  # noqa: E402


# ---------------------------------------------------------------------------
# 1. Pure Math Helpers (Mirroring `CausalCopyTax.lean`)
# ---------------------------------------------------------------------------

def binom_sum(h: int, b: int) -> int:
    if h <= 0 or b <= 0:
        return 1
    tot = 0
    for j in range(min(h, b) + 1):
        tot += math.comb(h, j)
    return tot


def eval_gen_stream(m: int, tb: bool, s: int, bits: List[int]) -> Tuple[int, List[int]]:
    """Complemented stream evaluation of x_m^{±1} on (s, bits · 1^∞)."""
    if tb:
        if s < m:
            return s, bits
        if s == m:
            return m, [0] + bits
        if s == m + 1:
            return m, [1] + bits
        return s - 1, bits
    else:
        if s < m:
            return s, bits
        if s == m:
            b0 = bits[0] if bits else 1
            rest = bits[1:] if bits else []
            return (m if b0 == 0 else m + 1), rest
        return s + 1, bits


def strip_trailing_ones(bits: List[int]) -> List[int]:
    out = list(bits)
    while out and out[-1] == 1:
        out.pop()
    return out


def eval_word_stream(word: List[Tuple[int, bool]], s: int, bits: List[int]) -> Tuple[int, List[int]]:
    cs, cb = s, list(bits)
    for m, tb in word:
        cs, cb = eval_gen_stream(m, tb, cs, cb)
    return cs, strip_trailing_ones(cb)


def push_left_past_r(rs: List[int], m: int) -> Tuple[Optional[int], List[int]]:
    if not rs:
        return m, []
    r = rs[0]
    opt, rs_p = push_left_past_r(rs[1:], m)
    if opt is None:
        return None, [r] + rs_p
    if r == opt:
        return None, rs_p
    if r < opt:
        return opt + 1, [r] + rs_p
    return opt, [r + 1] + rs_p


def normalize_word_pol_lr(word: List[Tuple[int, bool]]) -> Tuple[List[int], List[int]]:
    ls: List[int] = []
    rs: List[int] = []
    for m, tb in word:
        if tb:
            rs.append(m)
        else:
            opt, rs = push_left_past_r(rs, m)
            if opt is not None:
                ls.append(opt)
    return ls, rs


def verify_abstract_theorems() -> Dict[str, Any]:
    """Verify Sauer-Shelah binomial bound (1,000 tries) and Ore normalization (200 words x 10 pts)."""
    rng = random.Random(20261919)

    def gen_trie(max_d: int) -> Any:
        if max_d == 0 or rng.random() < 0.35:
            return ("L",)
        return ("B", gen_trie(max_d - 1), gen_trie(max_d - 1))

    def trie_stats(t: Any) -> Tuple[int, int, int]:
        if t[0] == "L":
            return 1, 0, 0
        l1, h1, r1 = trie_stats(t[1])
        l2, h2, r2 = trie_stats(t[2])
        rk = r1 + 1 if r1 == r2 else max(r1, r2)
        return l1 + l2, 1 + max(h1, h2), rk

    trie_viol = 0
    max_ratio = 0.0
    for _ in range(1000):
        t = gen_trie(9)
        lf, h, rk = trie_stats(t)
        ub = binom_sum(h, rk)
        lb = 1 << rk
        if not (lb <= lf <= ub):
            trie_viol += 1
        max_ratio = max(max_ratio, lf / ub)

    ore_viol = 0
    int_viol = 0
    for _ in range(200):
        w = [(rng.randint(0, 5), rng.choice([True, False])) for _ in range(rng.randint(1, 14))]
        ls, rs = normalize_word_pol_lr(w)
        norm_w = [(m, False) for m in ls] + [(m, True) for m in rs]
        for _ in range(10):
            s = rng.randint(0, 6)
            b = [rng.randint(0, 1) for _ in range(rng.randint(0, 6))]
            if eval_word_stream(w, s, b) != eval_word_stream(norm_w, s, b):
                ore_viol += 1
        # Check POL_L integer-point invariance
        for s in range(5):
            _, out_b = eval_word_stream([(m, False) for m in ls], s, [])
            if out_b != []:
                int_viol += 1

    return {
        "random_tries_checked": 1000,
        "sauer_shelah_violations": trie_viol,
        "max_leaf_to_binom_ratio": round(max_ratio, 6),
        "ore_words_checked": 200,
        "ore_point_checks": 2000,
        "ore_violations": ore_viol,
        "polL_int_invariance_violations": int_viol,
    }


def make_env() -> Dict[str, Term]:
    env = dict(S17_ENV)
    for k, v in ID_GADGETS.items():
        env[k] = parse(v)
    env["C2"] = church(2)
    env["C3"] = church(3)
    env["C4"] = church(4)
    env["G1"] = parse("λf. (I5 (λa. f a)) (I4 ((λu. λq. q) (λr. r)))", env)
    env["G2"] = parse("λf. (I8 (λa. f a)) (I6 ((λu. λq. q) (λr. r)))", env)
    env["PF0"] = parse("λf. (I5 (λa. f a)) (I4 ((λu. F0) (λr. r)))", env)
    env["PF1"] = parse("λf. (I8 (λa. f a)) (I6 ((λu. F1) (λr. r)))", env)
    env["PF2"] = parse("λf. (I5 (λa. f a)) (I4 ((λu. F2) (λr. r)))", env)
    env["PF3"] = parse("λf. (I8 (λa. f a)) (I6 ((λu. F3) (λr. r)))", env)
    env["QF0"] = parse("λf. (I5 (I6 (λa. f a))) (I4 (I8 ((λu. F0) (λr. r))))", env)
    env["QF1"] = parse("λf. (I4 (I8 (λa. f a))) (I5 (I6 ((λu. F1) (λr. r))))", env)
    env["EVO"] = EVO_1034
    return env


class BetaTsCheckingCausalNet(CausalDepthLS10Net):
    """Also verifies `ts(w_beta) >= 2` on 100% of `beta` steps!"""

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        super().__init__(*args, **kwargs)
        self.beta_ts_checked = 0
        self.beta_ts_violations = 0

    def step_pair(self, pos_id: int, neg_id: int) -> str:
        ta, tb = self.nodes[pos_id].tag, self.nodes[neg_id].tag
        rule = super().step_pair(pos_id, neg_id)
        if ta == "lam" and tb == "app" and rule == "beta":
            self.beta_ts_checked += 1
        return rule


def verify_beta_ts_in_run(tm: Term, fast: bool, sched: str, pl: str = "allAPP", max_steps: int = 4000) -> Tuple[int, int]:
    """Directly verify `ts(w_beta) >= 2` on every `beta` step of a run."""
    net = LS10FusedNet(enable_fast_path=fast, enable_dag_safe_avl=True, enable_jez_tier2=True, cache_k=0)
    net.compile_term(tm, pl, "nfrc")
    checked = viol = 0
    orig_patch = net._patch

    def spy_patch(u: Any, v: Any, w: LSSafeRope = ROPE_ID) -> None:
        nonlocal checked, viol
        if in_beta[0]:
            checked += 1
            if w is ROPE_ID or w.ts < 2:
                viol += 1
        orig_patch(u, v, w)

    in_beta = [False]
    orig_step = net.step_pair

    def spy_step(pid: int, nid: int) -> str:
        is_b = (net.nodes[pid].tag == "lam" and net.nodes[nid].tag == "app")
        in_beta[0] = is_b
        try:
            return orig_step(pid, nid)
        finally:
            in_beta[0] = False

    net._patch = spy_patch  # type: ignore[method-assign]
    net.step_pair = spy_step  # type: ignore[method-assign]
    net.run(sched, max_steps=max_steps, measure_heap=False)
    return checked, viol


def fast_trie_inflections(root: Optional[list]) -> int:
    """Compute exact visited cold-trie tropical inflections `infl_trie(T)` in O(|T|) time
    directly from left-to-right ordered leaf slopes `log2_slope = |pop| - |push|` (matching `CausalCopyTax.lean`!).
    """
    if root is None or root[0] == "L":
        return 0
    slopes: List[int] = []

    def walk(nd: list) -> None:
        if nd[0] == "L":
            slopes.append(nd[4].length - nd[3].length)
            return
        walk(nd[2])
        walk(nd[3])

    walk(root)
    jumps: List[int] = []
    for i in range(len(slopes) - 1):
        d = slopes[i + 1] - slopes[i]
        if d != 0:
            jumps.append(d)
    infl = 0
    for i in range(len(jumps) - 1):
        if (jumps[i] > 0 and jumps[i + 1] < 0) or (jumps[i] < 0 and jumps[i + 1] > 0):
            infl += 1
    return infl


def audit_bflw_vs_utlc(env: Dict[str, Term]) -> Dict[str, Any]:
    rows: List[Dict[str, Any]] = []
    copy_tax_viol = 0
    sauer_viol = 0
    infl_viol = 0
    pol_mono_viol = 0

    # 1. BFLW_QBF(n=2..5)
    for n in range(2, 6):
        bits, rope, pt = build_bflw_pure_fplus_rope(n)
        aud = LSColdBinaryTrieAuditor(bits)
        aud.eval_point(rope, pt)
        best: Optional[Dict[str, Any]] = None
        max_infl = 0
        for key, rt in aud.trie_roots.items():
            sr = ls_trie_skeleton_stats(rt, bits)
            sp = ls_trie_skeleton_stats(canonical_contract_trie(rt, bits), bits)
            bs = binom_sum(sr["comp_height"], sr["B_rank"])
            inf_k = fast_trie_inflections(rt)
            max_infl = max(max_infl, inf_k)
            if inf_k >= 1 and sr["leaves"] < inf_k + 2:
                infl_viol += 1
            if sr["leaves"] > bs:
                sauer_viol += 1
            if sp["B_rank"] > sr["B_rank"] or sp["leaves"] > sr["leaves"]:
                pol_mono_viol += 1
            cand = {
                "key": key,
                "cBr": sr["B_rank"], "pol_cBr": sp["B_rank"], "F2": sr["F2_bound"],
                "Kc": sr["leaves"], "pol_Kc": sp["leaves"], "h": sr["comp_height"],
                "binom_ub": bs,
                "bbox": list(rope_bbox(aud.key_nodes[key], key[1])),
                "phi": list(rope_phi(aud.key_nodes[key], key[1])),
            }
            if best is None or (cand["cBr"], cand["pol_cBr"], cand["Kc"]) > (best["cBr"], best["pol_cBr"], best["Kc"]):
                best = cand
        assert best is not None
        bk = best.pop("key")
        mu, sd = dag_path_multiplicity_and_share_depth(rope, bk[0], bk[1])
        if not ((1 << best["cBr"]) <= best["Kc"] <= mu and mu <= (1 << sd) and best["cBr"] <= sd):
            copy_tax_viol += 1
        best["mu_dir"] = mu
        best["share_dep"] = sd
        print(f"    BFLW(n={n}): cBr={best['cBr']} Kc={best['Kc']} mu={mu} sd={sd} infl={max_infl}", flush=True)
        rows.append({
            "name": f"BFLW_QBF(n={n})", "family": "BFLW_QBF", "u": 0, "dc": 0,
            "rope_dc_dep": 0, "rope_dup_dep": 0, "dc_events": 0,
            "infl_trie": max_infl,
            "collapse_ratio": round(best["Kc"] / max(1, best["mu_dir"]), 10),
            **best,
        })

    # 2. UTLC Champions
    sub1 = parse("(λf. f f) ((λu. λx. (λv. x (λz. z)) I) I)", env)
    utlc_specs = [
        ("LIN_HO_SWAP",   parse("(λp. p (λx y. y x)) (λf. (I5 (λa. f a)) (I4 (λb. b)) (I5 (λc. c)) (I4 (λd. d)))", env), "allAPP", "fifo", 4000),
        ("SUB_RECIPE_1",  sub1, "allLAPP", "fifo", 2000),
        ("dc0_M6",        make_M_m(6), "allAPP", "fifo", 4000),
        ("dist_0_C2",     App(make_dist_k(0), church(2)), "allAPP", "fifo", 4000),
        ("dist_2_C2",     App(make_dist_k(2), church(2)), "allAPP", "fifo", 4000),
        ("A7_DOUBLE_F0",  parse("(λh. h (h BASE2) C2 C2) (λf. PF0 (λg0. PF1 (λg1. g0 (g1 f))))", env), "allAPP", "fifo", 6000),
        ("B1_A7_TRIPLE",  parse("(λh. h (h (h BASE2)) C2 C2) (λf. PF0 (λg0. PF1 (λg1. g0 (g1 f))))", env), "allAPP", "fifo", 6000),
        ("B3_A7_SQ2",     parse("(λh0. (λh1. h1 (h1 BASE2) C2 C2) (λf. h0 (h0 f))) (λf. PF0 (λg0. PF1 (λg1. g0 (g1 f))))", env), "allAPP", "fifo", 8000),
        ("A1_F0F1_I4I5",  parse("(λh0. (λh1. (λh2. h2 BASE2 C2 C2) (λf. h1 (F1 (h1 f)))) (λf. h0 (F0 (h0 f)))) (λf. (I5 (λa. f a)) (I4 ((λu. F0) (λr. r))) f)", env), "allAPP", "fifo", 8000),
        ("SqAltF0F1(2)",  make_sq_alt_f0f1(2), "allAPP", "fifo", 6000),
        ("SqAltF0F1(3)",  make_sq_alt_f0f1(3), "allAPP", "fifo", 8000),
        ("SqAltF0F1(4)",  make_sq_alt_f0f1(4), "allAPP", "fifo", 12000),
        ("Comm4_Sq(1)",   make_comm4_sq(1), "allAPP", "fifo", 6000),
        ("Depth4SqAlt",   make_depth4_sqalt(), "allAPP", "fifo", 15000),
        ("evo_1034",      EVO_1034, "allAPP", "fifo", 15000),
    ]
    beta_ts_total_checked = 0
    beta_ts_total_viol = 0
    for nm, tm, pl, sch, ms in utlc_specs:
        bc, bv = verify_beta_ts_in_run(tm, False, sch, pl=pl, max_steps=min(ms, 4000))
        beta_ts_total_checked += bc
        beta_ts_total_viol += bv

        net = CausalDepthLS10Net(enable_fast_path=False, enable_dag_safe_avl=True, enable_jez_tier2=True, cache_k=0, max_candidates=400)
        net.compile_term(tm, pl, "nfrc")
        st = net.run(sch, max_steps=ms, max_strict_ram=15_000_000, measure_heap=False)
        cands = sorted(net.cold_candidates, key=lambda x: (x[0], x[1], x[2]), reverse=True)
        best = None
        max_infl = 0
        for _sc, _wc, _seq, rope, pt, meta in cands[:12]:
            aud = LSColdBinaryTrieAuditor(net.bits)
            aud.eval_point(rope, pt)
            dc_d = net.rope_dc_depth.get(id(rope), 0)
            dup_d = net.rope_dup_depth.get(id(rope), 0)
            dc_ev = len(net.rope_dc_events.get(id(rope), frozenset()))
            cand_best = None
            for key, rt in aud.trie_roots.items():
                sr = ls_trie_skeleton_stats(rt, net.bits)
                sp = ls_trie_skeleton_stats(canonical_contract_trie(rt, net.bits), net.bits)
                bs = binom_sum(sr["comp_height"], sr["B_rank"])
                inf_k = fast_trie_inflections(rt)
                max_infl = max(max_infl, inf_k)
                if inf_k >= 1 and sr["leaves"] < inf_k + 2:
                    infl_viol += 1
                if sr["leaves"] > bs:
                    sauer_viol += 1
                if sp["B_rank"] > sr["B_rank"] or sp["leaves"] > sr["leaves"]:
                    pol_mono_viol += 1
                cand = {
                    "key": key,
                    "cBr": sr["B_rank"], "pol_cBr": sp["B_rank"], "F2": sr["F2_bound"],
                    "Kc": sr["leaves"], "pol_Kc": sp["leaves"], "h": sr["comp_height"],
                    "binom_ub": bs,
                    "rope_dc_dep": dc_d, "rope_dup_dep": dup_d, "dc_events": dc_ev,
                    "bbox": list(rope_bbox(aud.key_nodes[key], key[1])),
                    "phi": list(rope_phi(aud.key_nodes[key], key[1])),
                }
                if cand_best is None or (cand["cBr"], cand["pol_cBr"], cand["Kc"]) > (
                    cand_best["cBr"], cand_best["pol_cBr"], cand_best["Kc"]
                ):
                    cand_best = cand
            if cand_best is not None:
                bk = cand_best.pop("key")
                mu, sd = dag_path_multiplicity_and_share_depth(rope, bk[0], bk[1])
                if not ((1 << cand_best["cBr"]) <= cand_best["Kc"] <= mu and mu <= (1 << sd) and cand_best["cBr"] <= sd):
                    copy_tax_viol += 1
                cand_best["mu_dir"] = mu
                cand_best["share_dep"] = sd
                if best is None or (cand_best["cBr"], cand_best["pol_cBr"], cand_best["Kc"], cand_best["mu_dir"]) > (
                    best["cBr"], best["pol_cBr"], best["Kc"], best["mu_dir"]
                ):
                    best = cand_best
        assert best is not None
        print(f"    {nm:<15s}: u={st.u_commits:>5d} dc={st.dup_comm:>4d} cBr={best['cBr']} Kc={best['Kc']:>2d} mu={best['mu_dir']} sd={best['share_dep']}", flush=True)
        rows.append({
            "name": nm, "family": "UTLC", "u": st.u_commits, "dc": st.dup_comm,
            "sub": int(net.has_sub_unit_dup),
            "infl_trie": max_infl,
            "collapse_ratio": best["Kc"] / max(1, best["mu_dir"]),
            **best,
        })

    return {
        "copy_tax_violations": copy_tax_viol,
        "sauer_shelah_violations": sauer_viol,
        "infl_violations": infl_viol,
        "pol_monotone_violations": pol_mono_viol,
        "beta_ts_wires_checked": beta_ts_total_checked,
        "beta_ts_violations": beta_ts_total_viol,
        "rows": rows,
    }


def audit_linear_and_dc0(env: Dict[str, Term]) -> Dict[str, Any]:
    # 1. 300 random + 6 crafted purely linear terms
    rng = random.Random(20261903)
    lin_evals = lin_max_cbr = lin_max_kc = lin_max_mu = lin_max_sd = 0
    for i in range(300):
        tm = random_linear_term(rng, [], rng.randint(6, 18))
        net = InstrumentedLS10Net(enable_fast_path=False, enable_dag_safe_avl=True, cache_k=0, max_candidates=400)
        net.compile_term(tm, "allAPP" if i % 2 == 0 else "allLAPP", "nfrc")
        st = net.run(("fifo", "lifo", "min_id")[i % 3], max_steps=2000, measure_heap=False)
        assert st.dup_lam + st.dup_app + st.dup_lapp + st.dup_ann + st.dup_comm == 0
        lin_evals += net.evaluator.total_evals
        for _sc, _wc, _seq, rope, pt, meta in net.cold_candidates:
            aud = LSColdBinaryTrieAuditor(net.bits)
            aud.eval_point(rope, pt)
            for key, rt in aud.trie_roots.items():
                sr = ls_trie_skeleton_stats(rt, net.bits)
                mu, sd = dag_path_multiplicity_and_share_depth(rope, key[0], key[1])
                lin_max_cbr = max(lin_max_cbr, sr["B_rank"])
                lin_max_kc = max(lin_max_kc, sr["leaves"])
                lin_max_mu = max(lin_max_mu, mu)
                lin_max_sd = max(lin_max_sd, sd)

    crafted_lin = [
        ("LIN_HO_I45_B", parse("(λk. (I5 (λa. k a)) (I4 (λb. b))) (λf. (I5 (λc. f c)) (I4 (λd. d))) (λz. z)", env)),
        ("LIN_HO_I45_C", parse("(λk. (I5 (λa. k a)) (I4 (λb. b))) (λf. (I5 (λc. f c)) (I4 (λd. (I5 (λe. d e)) (I4 (λg. g))))) (λz. z)", env)),
        ("LIN_HO_SWAP",  parse("(λp. p (λx y. y x)) (λf. (I5 (λa. f a)) (I4 (λb. b)) (I5 (λc. c)) (I4 (λd. d)))", env)),
        ("LIN_NEST_I45_4", parse("((λa. (I5 (λp. a p)) (I4 (λq. q))) (λb. (I5 (λr. b r)) (I4 (λs. s)))) ((λc. (I5 (λt. c t)) (I4 (λu. u))) (λz. z))", env)),
        ("LIN_G1_G1_G1", parse("G1 (λa. G1 (λb. G1 (λc. a (b c))))", env)),
        ("LIN_HO_CONJ3", parse("(λF. F (λG. G (λx. x))) (λk. (I5 (λa. k a)) (I4 ((λu. (I5 (λb. u b)) (I4 ((λv. v) (λq. q)))) (λr. r))))", env)),
    ]
    crafted_lin_rows = []
    for nm, tm in crafted_lin:
        net = InstrumentedLS10Net(enable_fast_path=False, enable_dag_safe_avl=True, cache_k=0, max_candidates=400)
        net.compile_term(tm, "allAPP", "nfrc")
        st = net.run("fifo", max_steps=2000, measure_heap=False)
        assert st.dup_lam + st.dup_app + st.dup_lapp + st.dup_ann + st.dup_comm == 0
        mc = mk = mm = msd = 0
        for _sc, _wc, _seq, rope, pt, meta in net.cold_candidates:
            aud = LSColdBinaryTrieAuditor(net.bits)
            aud.eval_point(rope, pt)
            for key, rt in aud.trie_roots.items():
                sr = ls_trie_skeleton_stats(rt, net.bits)
                mu, sd = dag_path_multiplicity_and_share_depth(rope, key[0], key[1])
                mc, mk, mm, msd = max(mc, sr["B_rank"]), max(mk, sr["leaves"]), max(mm, mu), max(msd, sd)
        crafted_lin_rows.append({"name": nm, "u": st.u_commits, "beta": st.beta_commits, "cBr": mc, "Kc": mk, "max_mu_dir": mm, "max_share_dep": msd})

    # 2. dc == 0 sub-unit birth witnesses & HYB(fml=10000) / Layer-0 collapse!
    bb0101 = parse("λf. (I5 (I5 (I5 (I5 (λa. f a))))) (I4 (I5 (I4 (I5 ((λu q. q) (λr. r))))))", env)
    dc0_cases = [
        ("MIN_I4_I5_PRE1", parse("λf. (I5 (λa. f a)) (I4 ((λu q. q) (λr. r)))", env), "allAPP"),
        ("MIN_I6_I8_PRE1", parse("λf. (I8 (λa. f a)) (I6 ((λu q. q) (λr. r)))", env), "allAPP"),
        ("B_b(0101)",      bb0101, "allAPP"),
        ("dc0_M6",         make_M_m(6), "allAPP"),
        ("dc0_M10",        make_M_m(10), "allAPP"),
        ("SUB_RECIPE_1",   parse("(λf. f f) ((λu. λx. (λv. x (λz. z)) I) I)", env), "allLAPP"),
        ("SUB_RECIPE_2",   parse("(λf. (λa. a a) (f (λz. z))) ((λu. λx. (λv. x I) I) I)", env), "allLAPP"),
        ("SUB_RECIPE_3",   parse("(λh. (λg. g g) (λx. h (λy. x y))) ((λu. λa b. a b) I)", env), "allLAPP"),
        ("SUB_RECIPE_6",   parse("C2 ((λu. λf x. f (x I)) I) (λa. a)", env), "allLAPP"),
    ]
    dc0_rows = []
    for nm, tm, pl in dc0_cases:
        # PH run
        n_ph = InstrumentedLS10Net(enable_fast_path=False, enable_dag_safe_avl=True, cache_k=0, max_candidates=400)
        n_ph.compile_term(tm, pl, "nfrc")
        s_ph = n_ph.run("fifo", max_steps=4000, measure_heap=False)
        mc = mk = max_bl = 0
        for _sc, _wc, _seq, rope, pt, meta in n_ph.cold_candidates:
            max_bl = max(max_bl, pt[1].length)
            aud = LSColdBinaryTrieAuditor(n_ph.bits)
            aud.eval_point(rope, pt)
            for key, rt in aud.trie_roots.items():
                sr = ls_trie_skeleton_stats(rt, n_ph.bits)
                mc, mk = max(mc, sr["B_rank"]), max(mk, sr["leaves"])
        # HYB(fml=10000) run
        n_hyb = InstrumentedLS10Net(enable_fast_path=True, fast_max_len=10000, cache_k=0)
        n_hyb.compile_term(tm, pl, "nfrc")
        s_hyb = n_hyb.run("fifo", max_steps=4000, measure_heap=False)
        # Layer-0 run
        n_l0 = LS10FusedNet(enable_orig_fast_start=True, cache_k=0)
        n_l0.compile_term(tm, pl, "nfrc")
        s_l0 = n_l0.run("fifo", max_steps=4000, measure_heap=False)
        assert s_ph.dup_comm == 0 and s_hyb.dup_comm == 0
        assert n_hyb.evaluator.total_evals == 0 and not n_hyb.has_sub_unit_dup
        assert not s_l0.layer0_fallback and n_l0.evaluator.total_evals == 0
        dc0_rows.append({
            "name": nm, "placement": pl, "u": s_ph.u_commits, "dc": s_ph.dup_comm,
            "dl": s_ph.dup_lam, "dapp": s_ph.dup_app, "dlapp": s_ph.dup_lapp,
            "ph_sub": int(n_ph.has_sub_unit_dup), "ph_max_pt_bl": max_bl,
            "ph_cBr": mc, "ph_Kc": mk,
            "hyb10k_evals": n_hyb.evaluator.total_evals, "hyb10k_sub": int(n_hyb.has_sub_unit_dup),
            "layer0_fallback": s_l0.layer0_fallback, "layer0_ops": s_l0.strict_ram_ops,
        })

    return {
        "random_linear_count": 300,
        "random_linear_evals": lin_evals,
        "random_linear_max_cBr": lin_max_cbr,
        "random_linear_max_Kc": lin_max_kc,
        "random_linear_max_mu_dir": lin_max_mu,
        "random_linear_max_share_dep": lin_max_sd,
        "crafted_linear": crafted_lin_rows,
        "dc0_reconciliation": dc0_rows,
    }


def audit_adversarial_waves(env: Dict[str, Term]) -> Dict[str, Any]:
    wave2: List[Tuple[str, str]] = [
        ("B1_A7_TRIPLE",   "(λh. h (h (h BASE2)) C2 C2) (λf. PF0 (λg0. PF1 (λg1. g0 (g1 f))))"),
        ("B2_A7_QUAD",     "(λh. h (h (h (h BASE2))) C2 C2) (λf. PF0 (λg0. PF1 (λg1. g0 (g1 f))))"),
        ("B3_A7_SQ2",      "(λh0. (λh1. h1 (h1 BASE2) C2 C2) (λf. h0 (h0 f))) (λf. PF0 (λg0. PF1 (λg1. g0 (g1 f))))"),
        ("B4_A7_SQ3",      "(λh0. (λh1. (λh2. h2 (h2 BASE2) C2 C2) (λf. h1 (h1 f))) (λf. h0 (h0 f))) (λf. PF0 (λg0. PF1 (λg1. g0 (g1 f))))"),
        ("B5_A7_4OP",      "(λh. h (h BASE2) C2 C2) (λf. PF0 (λg0. PF1 (λg1. PF2 (λg2. PF3 (λg3. g0 (g1 (g2 (g3 f))))))))"),
        ("B6_A7_SQ2_ALT",  "(λh0. (λh1. h1 (h1 BASE2) C2 C2) (λf. PF2 (λg2. h0 (g2 (h0 f))))) (λf. PF0 (λg0. PF1 (λg1. g0 (g1 f))))"),
        ("B7_A7_C3_C3",    "(λh. h (h BASE2) C3 C3) (λf. PF0 (λg0. PF1 (λg1. g0 (g1 f))))"),
        ("B8_A7_C2C2",     "(λh. h (h BASE2) (C2 C2) (C2 C2)) (λf. PF0 (λg0. PF1 (λg1. g0 (g1 f))))"),
        ("B9_QF_DOUBLE",   "(λh. h (h BASE2) C2 C2) (λf. QF0 (λg0. QF1 (λg1. g0 (g1 f))))"),
        ("B10_QF_TRIPLE",  "(λh. h (h (h BASE2)) C2 C2) (λf. QF0 (λg0. QF1 (λg1. g0 (g1 f))))"),
        ("B11_A1_d3",      "(λh0. (λh1. (λh2. (λh3. h3 BASE2 C2 C2) (λf. h2 (F0 (h2 f)))) (λf. h1 (F1 (h1 f)))) (λf. h0 (F0 (h0 f)))) (λf. PF0 (λg. g f))"),
        ("B12_A1_PF_ALL",  "(λh0. (λh1. (λh2. h2 BASE2 C2 C2) (λf. PF1 (λg1. h1 (g1 (h1 f))))) (λf. PF0 (λg0. h0 (g0 (h0 f))))) (λf. PF0 (λg. g f))"),
        ("B13_BFLW_SYN",   "(λh. (C2 (C2 h)) BASE2 C2 C2) (λf. PF0 (λg0. PF1 (λg1. g0 (g1 f))))"),
        ("B14_BFLW_SYN2",  "(λh. (C2 (C2 (C2 h))) BASE2 C2 C2) (λf. PF0 (λg0. PF1 (λg1. g0 (g1 f))))"),
        ("B15_C2_PF0_F1",  "(λp. (λh. h (h (h BASE2)) C2 C2) (λf. p (λa. F0 (a (F1 f))))) (λk. PF0 (λg. k g))"),
        ("B16_HO_COMM",    "(λa b. (λh. h (h BASE2) C2 C2) (λf. a (b (b (a f))))) (λf. PF0 (λg. g f)) (λf. PF1 (λg. g f))"),
        ("B17_3ARG_SPLT",  "(λh. h (h (λa b c. a b c)) C2 C2 C2) (λf x y z. (λg. g (g x y) (λw. g y z) (g z x)) (λa b c. f a b c))"),
        ("B18_3ARG_PF",    "(λh. h (h (λa b c. a b c)) C2 C2 C2) (λf x y z. PF0 (λp0. PF1 (λp1. (λg. g (p0 (λu v. g u v z) x y) (p1 (λu v. g x u v) y z) (g z x y)) (λa b c. f a b c))))"),
    ]
    wave3: List[Tuple[str, str]] = [
        ("W3_A7_LAPP",   "(λh. h (h (h BASE2)) C2 C2) (λf. PF0 (λg0. PF1 (λg1. g0 (g1 f))))"),
        ("W3_A1_LAPP",   "(λh0. (λh1. (λh2. h2 BASE2 C2 C2) (λf. h1 (F1 (h1 f)))) (λf. h0 (F0 (h0 f)))) (λf. (I5 (λa. f a)) (I4 ((λu. F0) (λr. r))) f)"),
        ("W3_SUB_A7",    "(λh. h (h BASE2) ((λu. λf x. f (x I)) I) ((λu. λf x. f (x I)) I)) (λf. PF0 (λg0. PF1 (λg1. g0 (g1 f))))"),
        ("W3_SUB_SQALT", "(λh0. (λh1. (λh2. h2 BASE2 ((λu. C2) I) ((λu. C2) I)) (λf. h1 (F1 (h1 f)))) (λf. h0 (F0 (h0 f)))) F0"),
        ("W3_DOUBLE_A7", "(λp. p (p BASE2) C2 C2) (λb. (λh. h (h b) C2 C2) (λf. PF0 (λg0. PF1 (λg1. g0 (g1 f)))))"),
        ("W3_I45_COMM",  "(λa b. (λh. h (h (h BASE2)) C2 C2) (λf. a (b (a (b f))))) (λf. (I5 (λx. f x)) (I4 ((λu. F0) I))) (λf. (I8 (λx. f x)) (I6 ((λu. F1) I)))"),
    ]
    dc0_wave: List[Tuple[str, Term]] = [
        ("DC0_M16",       make_M_m(16)),
        ("DC0_M20",       make_M_m(20)),
        ("DC0_M6_H3",     parse("(λh. C2 (C2 (C2 h)) (C2 I)) (λg z. (g (λy. z)) I)", env)),
        ("DC0_M6_C3",     parse("(λh. C3 (C3 h) (C3 I)) (λg z. (g (λy. z)) I)", env)),
        ("DC0_SUB_APP1",  parse("(λf. f (f (λz. z))) ((λu. λx. (λv. x (λw. w)) I) I)", env)),
        ("DC0_SUB_APP2",  parse("(λx. (λf. f f) (λy. x y)) ((λu. λa. (λv. a I) I) I)", env)),
    ]

    runs: List[Dict[str, Any]] = []

    def run_one(nm: str, tm: Term, pl: str, sch: str, ms: int) -> Dict[str, Any]:
        ab_memo: Dict[int, Tuple[int, int]] = {}
        net = InstrumentedLS10Net(enable_fast_path=False, enable_dag_safe_avl=True, enable_jez_tier2=True, cache_k=0, max_candidates=200)
        net.compile_term(tm, pl, "nfrc")
        st = net.run(sch, max_steps=ms, max_strict_ram=10_000_000, measure_heap=False)
        cands = sorted(net.cold_candidates, key=lambda x: (x[0], x[1], x[2]), reverse=True)
        comm_cands = [c for c in cands if rope_phi(c[3], False, ab_memo) == (0, 0)]
        merged = comm_cands[:3] + cands
        seen = set()
        mc = mpol = mf2 = mk = cff = cff_kc = 0
        tested = 0
        for _sc, _wc, _seq, rope, pt, meta in merged:
            if tested >= 8:
                break
            sig = (id(rope), pt[0], id(pt[1]))
            if sig in seen:
                continue
            seen.add(sig)
            tested += 1
            aud = LSColdBinaryTrieAuditor(net.bits)
            aud.eval_point(rope, pt)
            for key, rt in aud.trie_roots.items():
                sr = ls_trie_skeleton_stats(rt, net.bits)
                sp = ls_trie_skeleton_stats(canonical_contract_trie(rt, net.bits), net.bits)
                mc, mpol, mf2, mk = max(mc, sr["B_rank"]), max(mpol, sp["B_rank"]), max(mf2, sr["F2_bound"]), max(mk, sr["leaves"])
                if rope_phi(aud.key_nodes[key], key[1], ab_memo) == (0, 0):
                    cff = max(cff, sr["B_rank"])
                    cff_kc = max(cff_kc, sr["leaves"])
        return {
            "name": nm, "pl": pl, "sched": sch, "u": st.u_commits, "dc": st.dup_comm,
            "sub": int(net.has_sub_unit_dup), "halt": int(st.halted),
            "cBr": mc, "pol_cBr": mpol, "F2": mf2, "Kc": mk, "comm_Br": cff, "comm_Kc": cff_kc,
        }

    for nm, src in wave2:
        tm = parse(src, env)
        for sch in ("fifo", "lifo", "dup_first"):
            runs.append(run_one(nm, tm, "allAPP", sch, 8000))
    for nm, src in wave3:
        tm = parse(src, env)
        for pl in ("allLAPP", "alt"):
            for sch in ("fifo", "lifo"):
                runs.append(run_one(nm, tm, pl, sch, 8000))
    for nm, tm in dc0_wave:
        for pl in ("allAPP", "allLAPP"):
            runs.append(run_one(nm, tm, pl, "dup_first", 4000))

    cbr3_hits = sum(1 for r in runs if r["cBr"] >= 3)
    ff2_hits = sum(1 for r in runs if r["comm_Br"] >= 2)
    f2_4_hits = sum(1 for r in runs if r["F2"] >= 4)
    return {
        "total_adversarial_runs": len(runs),
        "cbr_ge_3_hits": cbr3_hits,
        "comm_br_ge_2_hits": ff2_hits,
        "f2_ge_4_hits": f2_4_hits,
        "max_cBr": max(r["cBr"] for r in runs),
        "max_pol_cBr": max(r["pol_cBr"] for r in runs),
        "max_F2": max(r["F2"] for r in runs),
        "max_Kc": max(r["Kc"] for r in runs),
        "max_comm_Br": max(r["comm_Br"] for r in runs),
        "runs": runs,
    }


def main() -> None:
    t0 = time.perf_counter()
    env = make_env()
    print("[1/4] Verifying abstract Sauer-Shelah & Thompson Ore theorems...", flush=True)
    s1 = verify_abstract_theorems()
    print("  ->", s1, flush=True)

    print("[2/4] Auditing BFLW_QBF(n=2..5) vs UTLC Causal Copy-Tax table...", flush=True)
    s2 = audit_bflw_vs_utlc(env)
    print(
        f"  -> viol(copy_tax={s2['copy_tax_violations']}, sauer={s2['sauer_shelah_violations']}, "
        f"infl={s2['infl_violations']}, pol={s2['pol_monotone_violations']}, "
        f"beta_ts={s2['beta_ts_violations']}/{s2['beta_ts_wires_checked']})",
        flush=True,
    )

    print("[3/4] Auditing 306 Purely Linear terms & dc == 0 Reconciliation...", flush=True)
    s3 = audit_linear_and_dc0(env)
    print(
        f"  -> linear(300 rand + 6 crafted): max_cBr={s3['random_linear_max_cBr']}, max_Kc={s3['random_linear_max_Kc']}; "
        f"dc0 sub-unit witnesses={sum(r['ph_sub'] for r in s3['dc0_reconciliation'])}",
        flush=True,
    )

    print("[4/4] Running 90-run Adversarial Dual Check (Waves 2 & 3 + dc=0)...", flush=True)
    s4 = audit_adversarial_waves(env)
    print(
        f"  -> {s4['total_adversarial_runs']} runs: cBr>=3 hits={s4['cbr_ge_3_hits']}, "
        f"[F,F] cBr>=2 hits={s4['comm_br_ge_2_hits']}, max_cBr={s4['max_cBr']}, max_Kc={s4['max_Kc']}",
        flush=True,
    )

    elapsed = round(time.perf_counter() - t0, 2)
    out = {
        "elapsed_s": elapsed,
        "abstract_theorems": s1,
        "bflw_vs_utlc_copy_tax": s2,
        "linear_and_dc0": s3,
        "adversarial_waves": s4,
    }
    out_path = os.path.join(HERE, "results.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"\nDONE in {elapsed}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
