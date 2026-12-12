"""Sprint 22 Track 22B (Candidate 101 / `s8s10-cdd101`):
Lockstep Soundness, Coverage & Polynomial Closure Scaling Audit (`run_saturation_audit.py`).

Runs `PolySatBK` (BOTH `PureRope` [Pillars 1+2 only] AND `Full3P` [Pillars 1+2+3])
in strict lockstep against the exact zero-error `P3b` oracle across ALL required UTLC
benchmarks + 40 random closed lambda-terms + negative control `BFLW_QBF(2..5)`:
  - `C2 C2`
  - `dist_1..8` (`k = 1, 2, 4, 6, 8`)
  - `RC2^8..32` (`k = 8, 16, 24, 32`)
  - `MultiQuery(4..16)` (`k = 4, 8, 12, 16`)
  - `unsafe_LS_btree(8..24)` (`k = 8, 12, 16, 20, 24`)
  - `SqAltF0F1(1..4)` (`d = 1, 2, 3, 4`)
  - `Comm4_Sq(1..2)` (`d = 1, 2`)
  - `evo_1034_5k` (`max_steps = 5000`)
  - `MIN_I6_I8_PRE1`
  - `M3_Bb68_SqAlt(1..2)` (both `fifo` and `lifo`)
  - `Omega` (`u = 1k, 2k, 5k, 10k`)
  - 40 deterministic random closed lambda-terms
  - Negative control: `BFLW_QBF_TRUE(2..5)` & `BFLW_QBF_FALSE(2..5)`

Outputs full quantitative telemetry to `results.json` in this directory.
"""
from __future__ import annotations

import gc
import json
import math
import os
import random
import sys
import time
from fractions import Fraction
from typing import Any, Dict, List, Optional, Tuple

sys.setrecursionlimit(200_000)

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))

for _sub in (
    HERE,
    "research_baselines",
    os.path.join("sprint_10", "05_pspace_lower_bound"),
    os.path.join("sprint_14", "01_proto6_gc_safe_rope"),
    os.path.join("sprint_16", "03_pure_fplus_10tag_jez_fusion"),
    os.path.join("sprint_16", "04_game_semantics_d3b_proof"),
    os.path.join("sprint_17", "03_f2bound_d3b_proof"),
    os.path.join("sprint_18", "03_math_essence_f01_commutator"),
    os.path.join("sprint_19", "01_p3b_no_bitslp_orbit"),
    os.path.join("sprint_20", "01_bk_trace_replay_platform"),
    os.path.join("sprint_20", "02_det_lcp_and_cert_cache"),
    os.path.join("sprint_21", "07_s1_to_s3_and_bflw_barrier"),
):
    _p = os.path.join(ROOT, _sub) if not os.path.isabs(_sub) else _sub
    if _p not in sys.path:
        sys.path.insert(0, _p)

from lambda_term import App, Lam, Term, Var, church, is_closed, parse, term_size  # noqa: E402
from ls10_fused_proto import LSRopeEval, LSSafeRope, LSSafeRopeOps, LocalBitOps  # noqa: E402
import p3b_orbit_engine as p3b_mod  # noqa: E402
from p3b_orbit_engine import P3bNet, P3B_ID  # noqa: E402
from cert_cache_lv import LV_0, LV_1, LV_EMPTY, CertCacheBitOps  # noqa: E402
from trace_recorder import (  # noqa: E402
    EVO_1034_STR,
    OMEGA_STR,
    make_comm4_sq,
    make_dist_k,
    make_multiquery,
    make_rc2_not_c2g,
    make_sq_alt_f0f1,
    make_unsafe_ls_btree_v1,
)
from test_f01_jackpot import ID_GADGETS  # noqa: E402
from redteam_f01_cpt_barrier import build_attack_env  # noqa: E402
from probe_f01_active_move import make_Bb68_arg_src  # noqa: E402
from part2_pure_fplus_dissection_and_proofs import build_bflw_pure_fplus_rope  # noqa: E402
from part3_bflw_pure_fplus import frac_to_point, plf_to_pure_fplus_rope  # noqa: E402
from verify_bflw_f import PLF, comm as plf_comm, conjugate_one_bumps, embed_into, make_piecewise_map  # noqa: E402

from poly_sat_engine import (  # noqa: E402
    PolySatBK,
    SatNode,
    VERDICT_APART,
    VERDICT_EQUAL,
    VERDICT_UNDECIDED,
)


# =============================================================================
# 1. Deterministic Generator for 40 Closed Random Lambda Terms (With Active Redexes)
# =============================================================================

def gen_random_closed_term(rng: random.Random, max_depth: int, env_depth: int = 0) -> Term:
    """Generate a closed de Bruijn lambda term favoring duplications and beta-redexes."""
    if max_depth <= 0:
        if env_depth == 0:
            return Lam(Var(0))
        return Var(rng.randrange(env_depth))
    if env_depth == 0:
        # Either abstraction or application of two closed terms
        if rng.random() < 0.45:
            return Lam(gen_random_closed_term(rng, max_depth - 1, 1))
        return App(
            gen_random_closed_term(rng, max_depth - 1, 0),
            gen_random_closed_term(rng, max_depth - 1, 0),
        )
    r = rng.random()
    if r < 0.25:
        return Var(rng.randrange(env_depth))
    if r < 0.55:
        return Lam(gen_random_closed_term(rng, max_depth - 1, env_depth + 1))
    return App(
        gen_random_closed_term(rng, max_depth - 1, env_depth),
        gen_random_closed_term(rng, max_depth - 1, env_depth),
    )


def build_40_random_closed_terms(seed: int = 20260416) -> List[Tuple[str, Term]]:
    """Build 40 deterministic closed lambda-terms that actually generate `DUP+ >< DUP-` collisions."""
    rng = random.Random(seed)
    out: List[Tuple[str, Term]] = []
    seen_str = set()
    attempts = 0
    while len(out) < 40 and attempts < 2000:
        attempts += 1
        # Mix pure random terms and random combinator applications (`(λx. ...) (...)`) so dups collide!
        d = rng.randint(3, 5)
        body = gen_random_closed_term(rng, d, 0)
        # Occasionally apply to Church 2 or self-applicator to ensure rich dup collisions
        mode = attempts % 3
        if mode == 0:
            tm = App(App(church(2), Lam(gen_random_closed_term(rng, d, 1))), body)
        elif mode == 1:
            tm = App(Lam(App(Var(0), Var(0))), Lam(gen_random_closed_term(rng, d, 1)))
        else:
            tm = App(Lam(gen_random_closed_term(rng, d + 1, 1)), body)
        if not is_closed(tm):
            continue
        sz = term_size(tm)
        if sz < 10 or sz > 60:
            continue
        key = repr(tm)
        if key in seen_str:
            continue
        # Quick pre-filter: require at least 2 `dupPos >< dupNeg` collisions in <= 300 steps
        net = P3bNet(enable_pure_traj=True, enable_pow=True, enable_orbit_jump=True)
        net.compile_term(tm, "allAPP", "nfrc")
        st = net.run("fifo", max_steps=300)
        if (st.dup_ann + st.dup_comm) >= 2:
            seen_str.add(key)
            out.append((f"rand_{len(out) + 1:02d}", tm))
    assert len(out) == 40, f"Expected 40 random terms, got {len(out)}"
    return out


# =============================================================================
# 2. Pure-F+ BFLW QBF Negative Control Builder (Both TRUE and FALSE QBF!)
# =============================================================================

def build_bflw_qbf_instance(n: int, qbf_truth: bool = True) -> Tuple[LocalBitOps, LSSafeRope, Tuple[int, Any]]:
    """Build Pure-F+ BFLW QBF rope for `n` variables.
    - `qbf_truth=True` : tautology `Q_1 x_1 ... Q_n x_n. AND_i (x_i OR !x_i)` -> `G(7/16) != 7/16` (`APART`)
    - `qbf_truth=False`: contradiction `Q_1 x_1 ... Q_n x_n. (x_0 AND !x_0) AND ...` -> `G(7/16) == 7/16` (`EQUAL`)
    """
    if qbf_truth:
        return build_bflw_pure_fplus_rope(n)

    x0 = PLF([(Fraction(0), Fraction(0)), (Fraction(1, 2), Fraction(1, 4)),
              (Fraction(3, 4), Fraction(1, 2)), (Fraction(1), Fraction(1))])
    x1 = PLF([(Fraction(0), Fraction(0)), (Fraction(1, 2), Fraction(1, 2)),
              (Fraction(3, 4), Fraction(5, 8)), (Fraction(7, 8), Fraction(3, 4)),
              (Fraction(1), Fraction(1))])
    J = (Fraction(3, 8), Fraction(5, 8))
    X0, X1 = embed_into(x0, J[0], J[1]), embed_into(x1, J[0], J[1])
    G_pl = plf_comm(X0, X1)
    u_pl = conjugate_one_bumps(G_pl, X0, outer_lo=Fraction(5, 16), outer_hi=Fraction(11, 16))
    v_pl = conjugate_one_bumps(G_pl, X1, outer_lo=Fraction(5, 16), outer_hi=Fraction(11, 16))
    rho0_pl = make_piecewise_map(Fraction(1, 4), Fraction(3, 4), Fraction(1, 4), Fraction(1, 2),
                                 outer_lo=Fraction(0), outer_hi=Fraction(1))
    rho1_pl = make_piecewise_map(Fraction(1, 4), Fraction(3, 4), Fraction(1, 2), Fraction(3, 4),
                                 outer_lo=Fraction(0), outer_hi=Fraction(1))
    J0_s = (rho0_pl.eval(J[0]), rho0_pl.eval(J[1]))
    J1_s = (rho1_pl.eval(J[0]), rho1_pl.eval(J[1]))
    tau_pl = make_piecewise_map(J0_s[0], J0_s[1], J1_s[0], J1_s[1],
                                outer_lo=Fraction(1, 4), outer_hi=Fraction(3, 4))
    pull1_pl = make_piecewise_map(J1_s[0], J1_s[1], J[0], J[1],
                                  outer_lo=Fraction(1, 4), outer_hi=Fraction(3, 4))

    bits = LocalBitOps(enable_jez_tier2=True)
    rops = LSSafeRopeOps(enable_fast=False, enable_dag_safe_avl=False)
    cat, rev = rops.cat, rops.rev
    conj = lambda u, x: cat(cat(rev(u), x), u)
    comm = lambda a, b: cat(cat(cat(b, a), rev(b)), rev(a))
    g_r, _ = plf_to_pure_fplus_rope(rops, G_pl)
    u_r, _ = plf_to_pure_fplus_rope(rops, u_pl)
    v_r, _ = plf_to_pure_fplus_rope(rops, v_pl)
    rho0_r, _ = plf_to_pure_fplus_rope(rops, rho0_pl)
    rho1_r, _ = plf_to_pure_fplus_rope(rops, rho1_pl)
    tau_r, _ = plf_to_pure_fplus_rope(rops, tau_pl)
    pull1_r, _ = plf_to_pure_fplus_rope(rops, pull1_pl)
    phi0, phi1 = lambda h: conj(rho0_r, h), lambda h: conj(rho1_r, h)

    def D_op(kk: int, h: LSSafeRope) -> LSSafeRope:
        cur = h
        for _ in range(kk):
            cur = cat(phi0(cur), phi1(cur))
        return cur

    C_n, U_n, V_n = D_op(n, g_r), D_op(n, u_r), D_op(n, v_r)
    G_not = lambda x: cat(rev(x), C_n)
    G_and = lambda x, y: comm(conj(U_n, x), conj(V_n, y))
    G_or = lambda x, y: G_not(G_and(G_not(x), G_not(y)))
    X = [D_op(i, phi1(D_op(n - 1 - i, g_r))) for i in range(n)]
    # Contradiction on x_0 (still depends on all n variables across all 2^n branches!)
    body = G_and(X[0], G_not(X[0]))
    for i in range(1, n):
        body = G_and(body, G_or(X[i], G_not(X[i])))
    G_cur = body
    for k in range(n - 1, -1, -1):
        T_k, P_k = D_op(k, tau_r), D_op(k, pull1_r)
        U_k1, V_k1 = D_op(k, phi1(u_r)), D_op(k, phi1(v_r))
        if k % 2 == 0:
            G_cur = conj(P_k, comm(conj(U_k1, G_cur), conj(V_k1, conj(T_k, G_cur))))
        else:
            C_k1, C_k = D_op(k + 1, g_r), D_op(k, g_r)
            neg_G = cat(rev(G_cur), C_k1)
            G_cur = cat(rev(conj(P_k, comm(conj(U_k1, neg_G), conj(V_k1, conj(T_k, neg_G))))), C_k)
    return bits, G_cur, frac_to_point(bits, Fraction(7, 16))


def _make_p0_9_16(sat: PolySatBK) -> SatNode:
    """Build exact 3-node trajectory `P_0` with `P_0(0, eps) = (0, '1000')` (Psi = 9/16),
    which lies strictly in the active bump support of BFLW commutator `[X_0, X_1]`!"""
    d = sat.dag
    x0 = d.mk_bshift(0, 1, False)
    x1m3 = d.mk_bshift(1, 3, True)
    x0m1 = d.mk_bshift(0, 1, True)
    return d.mk_cat(d.mk_cat(x0, x1m3), x0m1)


def _count_dag_nodes(root: LSSafeRope) -> int:
    vis = set()
    stk = [root]
    while stk:
        r = stk.pop()
        if r is None or id(r) in vis:
            continue
        vis.add(id(r))
        if r.left is not None:
            stk.append(r.left)
        if r.right is not None:
            stk.append(r.right)
    return len(vis)


# =============================================================================
# 3. Lockstep Runner (Exact Zero-Error `P3b` Oracle vs `PolySatBK-PureRope` & `PolySatBK-Full`)
# =============================================================================

def _metrics_summary(sat: PolySatBK, n_size: int, u_steps: int, fp: int, fn: int, wall_s: float) -> Dict[str, Any]:
    m = sat.metrics
    N = max(1, n_size + u_steps)
    q = m.queries_total
    p1_total = (
        m.res_p1_bbox + m.res_p1_val + m.res_p1_tail_dpda
        + m.res_p1_ext + m.res_p1_loop_bbox + m.res_p1_p3_mismatch
    )
    p2_total = (
        m.res_p2_ptr_or_uf + m.res_p2_grp_cc + m.res_p2_thompson_shift
        + m.res_p2_omega_collapse + m.res_p2_pow_cancel + m.res_p2_pt_singleton
        + m.res_p2_pt_stab_or_cong + m.res_p2_transport_p3
    )
    cl = m.closure_size
    return {
        "queries": q,
        "false_positives": fp,
        "false_negatives": fn,
        "p1_apart_resolved": p1_total,
        "p2_eq_resolved": p2_total,
        "gap_count": m.gap_count,
        "pct_p1_apart": round(100.0 * p1_total / q, 2) if q > 0 else 0.0,
        "pct_p2_eq": round(100.0 * p2_total / q, 2) if q > 0 else 0.0,
        "pct_resolved": round(100.0 * (p1_total + p2_total) / q, 2) if q > 0 else 100.0,
        "pct_undecided": round(100.0 * m.gap_count / q, 2) if q > 0 else 0.0,
        "closure_size": cl,
        "closure_per_N": round(cl / N, 4),
        "closure_per_N2": round(cl / (N * N), 6),
        "sat_steps": m.sat_steps,
        "sat_steps_per_N": round(m.sat_steps / N, 4),
        "sat_steps_per_N2": round(m.sat_steps / (N * N), 6),
        "dag_nodes": sat.dag.size,
        "push_dag_nodes": sat.push_alg.dag_size,
        "B_total_piece_events": m.piece_events_btotal,
        "piece_splits": m.piece_splits,
        "piece_cap_hit": sat.piece_cap_hit,
        "breakdown_p1": {
            "bbox": m.res_p1_bbox,
            "val": m.res_p1_val,
            "tail_dpda": m.res_p1_tail_dpda,
            "ext": m.res_p1_ext,
            "loop_bbox": m.res_p1_loop_bbox,
            "p3_mismatch": m.res_p1_p3_mismatch,
        },
        "breakdown_p2": {
            "ptr_or_uf": m.res_p2_ptr_or_uf,
            "grp_cc": m.res_p2_grp_cc,
            "thompson_shift": m.res_p2_thompson_shift,
            "omega_collapse": m.res_p2_omega_collapse,
            "pt_singleton": m.res_p2_pt_singleton,
            "pt_stab_or_cong": m.res_p2_pt_stab_or_cong,
            "transport_p3": m.res_p2_transport_p3,
        },
        "closure_components": {
            "grp_unions": m.grp_unions,
            "pt_unions": m.pt_unions,
            "apart_facts": m.apart_facts,
            "transport_facts": m.transport_facts,
            "local_transport_facts": m.local_transport_facts,
            "thompson_shifts": m.thompson_shifts_applied,
            "omega_collapses": m.omega_collapses_applied,
            "piece_events": m.piece_events_btotal,
            "push_transport_eq": m.push_transport_eq_size,
            "push_transport_apart": m.push_transport_apart_size,
        },
        "steps_components": {
            "p1_eval": m.p1_eval_steps,
            "p2_sat": m.p2_sat_steps,
            "p3_piece": m.p3_piece_steps,
            "p3_transport": m.p3_transport_steps,
        },
        "undecided_samples": m.undecided_samples[:4],
        "wall_s": round(wall_s, 4),
    }


def run_utlc_case_lockstep(
    name: str,
    family: str,
    param: str,
    term: Term,
    schedule: str = "fifo",
    max_steps: int = 20_000,
) -> Dict[str, Any]:
    """Run exact `P3b` oracle lockstep against BOTH `PolySatBK-PureRope` and `PolySatBK-Full3P`."""
    n_term = term_size(term)
    t_all = time.perf_counter()

    # Fast exact zero-error P3b oracle (uses CertCacheBitOps(mode='cert_lv') with Det-LCP-Pow fallback)
    bops = CertCacheBitOps(mode="cert_lv")
    old_e, old_0, old_1 = p3b_mod.SBIT_EMPTY, p3b_mod.SBIT_0, p3b_mod.SBIT_1
    p3b_mod.SBIT_EMPTY, p3b_mod.SBIT_0, p3b_mod.SBIT_1 = LV_EMPTY, LV_0, LV_1

    sat_pure = PolySatBK(enable_pillar3_piece=False, max_sat_steps_per_query=200_000)
    sat_full = PolySatBK(enable_pillar3_piece=True, max_sat_steps_per_query=400_000, max_piece_events_total=500_000)
    imp_pure: Dict[int, SatNode] = {}
    imp_full: Dict[int, SatNode] = {}
    fp_pure = fn_pure = 0
    fp_full = fn_full = 0
    t_pure = 0.0
    t_full = 0.0
    oracle_ann = 0
    oracle_comm = 0
    max_bit_len = 0

    try:
        net = P3bNet(enable_pure_traj=True, enable_pow=True, enable_orbit_jump=True)
        net.bits = bops  # type: ignore[assignment]
        net.evaluator.bits = bops  # type: ignore[assignment]
        net.compile_term(term, "allAPP", "nfrc")

        steps = 0
        while net.active_pairs and steps < max_steps:
            pos_id, neg_id = net._pick_pair(schedule, None)
            a, b = net.nodes[pos_id], net.nodes[neg_id]
            if a.tag == "dupPos" and b.tag == "dupNeg":
                _, w_ab = net.mate[("port", pos_id, 0)]
                p_ja = net.rope_ops.cat(a.traj, w_ab)
                p_b = b.traj
                pt_a = net.evaluator.eval_from_base(p_ja)
                pt_b = net.evaluator.eval_from_base(p_b)
                if pt_a[1].length > max_bit_len:
                    max_bit_len = pt_a[1].length
                if pt_b[1].length > max_bit_len:
                    max_bit_len = pt_b[1].length
                truth = (pt_a[0] == pt_b[0]) and net.bits.eq(pt_a[1], pt_b[1])
                if truth:
                    oracle_ann += 1
                else:
                    oracle_comm += 1
                qmeta = {
                    "step_u": steps,
                    "truth_eq": truth,
                    "oracle_slot_a": pt_a[0],
                    "oracle_len_a": pt_a[1].length,
                    "oracle_slot_b": pt_b[0],
                    "oracle_len_b": pt_b[1].length,
                }

                # 1. PureRope (Pillars 1+2)
                tp0 = time.perf_counter()
                su_p = sat_pure.dag.import_external_rope(p_ja, imp_pure)
                sv_p = sat_pure.dag.import_external_rope(p_b, imp_pure)
                vp, rp = sat_pure.decide_dup_eq(su_p, sv_p, meta=qmeta)
                t_pure += time.perf_counter() - tp0
                if vp == VERDICT_EQUAL and not truth:
                    fp_pure += 1
                    raise AssertionError(f"SOUNDNESS FAIL (FP) PureRope on {name} step={steps} reason={rp}")
                if vp == VERDICT_APART and truth:
                    fn_pure += 1
                    raise AssertionError(f"SOUNDNESS FAIL (FN) PureRope on {name} step={steps} reason={rp}")

                # 2. Full3P (Pillars 1+2+3)
                tf0 = time.perf_counter()
                su_f = sat_full.dag.import_external_rope(p_ja, imp_full)
                sv_f = sat_full.dag.import_external_rope(p_b, imp_full)
                vf, rf = sat_full.decide_dup_eq(su_f, sv_f, meta=qmeta)
                t_full += time.perf_counter() - tf0
                if vf == VERDICT_EQUAL and not truth:
                    fp_full += 1
                    raise AssertionError(f"SOUNDNESS FAIL (FP) Full3P on {name} step={steps} reason={rf}")
                if vf == VERDICT_APART and truth:
                    fn_full += 1
                    raise AssertionError(f"SOUNDNESS FAIL (FN) Full3P on {name} step={steps} reason={rf}")

            net.step_pair(pos_id, neg_id)
            steps += 1
        halted = (len(net.active_pairs) == 0)
    finally:
        p3b_mod.SBIT_EMPTY, p3b_mod.SBIT_0, p3b_mod.SBIT_1 = old_e, old_0, old_1

    N = n_term + steps
    return {
        "name": name,
        "family": family,
        "param": param,
        "schedule": schedule,
        "n_term": n_term,
        "u": steps,
        "N": N,
        "halted": halted,
        "oracle_dup_total": oracle_ann + oracle_comm,
        "oracle_dup_ann": oracle_ann,
        "oracle_dup_comm": oracle_comm,
        "max_bit_len": max_bit_len,
        "pure_rope": _metrics_summary(sat_pure, n_term, steps, fp_pure, fn_pure, t_pure),
        "full_3p": _metrics_summary(sat_full, n_term, steps, fp_full, fn_full, t_full),
        "total_wall_s": round(time.perf_counter() - t_all, 3),
    }


def run_bflw_negative_control(n: int, qbf_truth: bool) -> Dict[str, Any]:
    """Audit `PolySatBK` on `BFLW_QBF(n)` under BOTH:
      1. Strict `PolyRAM` budget (`piece_cap = 4 * N_dag` / `sat_cap = 8 * N_dag^2`),
      2. Uncapped scaling mode (exact exponential `|Closure|` and `sat_steps` vs `N_dag = O(n)`).
    """
    label = f"BFLW_QBF_{'TRUE' if qbf_truth else 'FALSE'}({n})"
    bits, g_rope, _ = build_bflw_qbf_instance(n, qbf_truth=qbf_truth)
    pt = frac_to_point(bits, Fraction(9, 16))
    n_dag = _count_dag_nodes(g_rope)

    # Exact oracle truth
    ev = LSRopeEval(bits, cache_k=0)
    out_pt, _, _ = ev.eval_point(g_rope, pt)
    truth_eq = (out_pt[0] == pt[0]) and bits.eq(out_pt[1], pt[1])
    # Verify our QBF truth matches expected `G(9/16) == 9/16` iff `not qbf_truth`
    assert truth_eq == (not qbf_truth), f"Unexpected BFLW truth on {label}: truth_eq={truth_eq}"

    results_modes: Dict[str, Any] = {}
    for mode_key, p3_on, step_cap, piece_cap in [
        ("pure_rope", False, 8 * n_dag * n_dag, 0),
        ("full_3p_poly_capped", True, 8 * n_dag * n_dag, 4 * n_dag),
        ("full_3p_uncapped", True, 5_000_000, 500_000),
    ]:
        t0 = time.perf_counter()
        sat = PolySatBK(
            enable_pillar3_piece=p3_on,
            max_sat_steps_per_query=step_cap,
            max_piece_events_total=piece_cap,
        )
        imp: Dict[int, SatNode] = {}
        p0 = _make_p0_9_16(sat)
        g_sat = sat.dag.import_external_rope(g_rope, imp)
        u_sat = sat.dag.mk_cat(p0, g_sat)
        verdict, reason = sat.decide_dup_eq(u_sat, p0, meta={"bflw_n": n, "truth_eq": truth_eq})
        dt = time.perf_counter() - t0
        fp = 1 if (verdict == VERDICT_EQUAL and not truth_eq) else 0
        fn = 1 if (verdict == VERDICT_APART and truth_eq) else 0
        assert fp == 0 and fn == 0, f"SOUNDNESS FAIL on {label} ({mode_key}): verdict={verdict} truth={truth_eq}"
        s = _metrics_summary(sat, n_dag, 0, fp, fn, dt)
        s["verdict"] = verdict
        s["reason"] = reason
        results_modes[mode_key] = s

    return {
        "name": label,
        "family": "BFLW_QBF",
        "param": f"n={n},truth={qbf_truth}",
        "n_qbf": n,
        "qbf_truth": qbf_truth,
        "truth_eq": truth_eq,
        "N": n_dag,
        "n_dag": n_dag,
        **results_modes,
    }


# =============================================================================
# 4. Scaling & Exponent Fitting (`sat_steps ~ N^beta`, `|Closure| ~ N^gamma`)
# =============================================================================

def fit_power_law(xs: List[int], ys: List[int]) -> Dict[str, Any]:
    pts = [(math.log(x), math.log(y)) for x, y in zip(xs, ys) if x > 1 and y > 0]
    k = len(pts)
    if k < 2:
        return {"beta": 0.0, "r2": 0.0, "points": k}
    mx = sum(x for x, _ in pts) / k
    my = sum(y for _, y in pts) / k
    sxx = sum((x - mx) ** 2 for x, _ in pts)
    sxy = sum((x - mx) * (y - my) for x, y in pts)
    syy = sum((y - my) ** 2 for _, y in pts)
    beta = sxy / sxx if sxx > 0 else 0.0
    r2 = (sxy * sxy) / (sxx * syy) if (sxx > 0 and syy > 0) else 1.0
    return {"beta": round(beta, 4), "r2": round(r2, 5), "points": k}


# =============================================================================
# 5. Master Benchmark Suite Execution
# =============================================================================

def build_utlc_benchmark_suite() -> List[Dict[str, Any]]:
    env = build_attack_env()
    env_id = {k: parse(v) for k, v in ID_GADGETS.items()}
    c2 = church(2)
    specs: List[Dict[str, Any]] = []

    # 1. C2 C2
    specs.append({"name": "C2 C2", "family": "F0_Core", "param": "2", "term": App(c2, c2), "schedule": "fifo", "max_steps": 2000})

    # 2. dist_1..8
    for k in (1, 2, 4, 6, 8):
        specs.append({"name": f"dist_{k}", "family": "F1_dist", "param": f"k={k}", "term": make_dist_k(k), "schedule": "fifo", "max_steps": 10_000})

    # 3. RC2^8..32
    for k in (8, 16, 24, 32):
        specs.append({"name": f"RC2^{k}", "family": "F2_RC2", "param": f"k={k}", "term": make_rc2_not_c2g(k), "schedule": "fifo", "max_steps": 10_000})

    # 4. MultiQuery(4..16)
    for k in (4, 8, 12, 16):
        specs.append({"name": f"MultiQuery({k})", "family": "F3_MultiQuery", "param": f"k={k}", "term": make_multiquery(k), "schedule": "fifo", "max_steps": 15_000})

    # 5. unsafe_LS_btree(8..24)
    for k in (8, 12, 16, 20, 24):
        specs.append({"name": f"unsafe_LS_btree({k})", "family": "F4_unsafe_btree", "param": f"k={k}", "term": make_unsafe_ls_btree_v1(k), "schedule": "fifo", "max_steps": 15_000})

    # 6. SqAltF0F1(1..4)
    for d in (1, 2, 3, 4):
        specs.append({"name": f"SqAltF0F1({d})", "family": "F5_SqAltF0F1", "param": f"d={d}", "term": make_sq_alt_f0f1(d), "schedule": "fifo", "max_steps": 20_000})

    # 7. Comm4_Sq(1..2)
    for d in (1, 2):
        specs.append({"name": f"Comm4_Sq({d})", "family": "F6_Comm4_Sq", "param": f"d={d}", "term": make_comm4_sq(d), "schedule": "fifo", "max_steps": 25_000})

    # 8. evo_1034_5k
    specs.append({"name": "evo_1034_5k", "family": "F7_evo_1034", "param": "u=5k", "term": parse(EVO_1034_STR), "schedule": "fifo", "max_steps": 5000})

    # 9. MIN_I6_I8_PRE1
    specs.append({
        "name": "MIN_I6_I8_PRE1",
        "family": "F8_F01_Witness",
        "param": "I6/I8",
        "term": parse("λf. (I8 (λa. f a)) (I6 ((λu. λq. q) (λr. r)))", env_id),
        "schedule": "fifo",
        "max_steps": 2000,
    })

    # 10. M3_Bb68_SqAlt(1..2) (both fifo & lifo!)
    for d_lv in (1, 2):
        s = f"h{d_lv} ({make_Bb68_arg_src('0', 'BASE2')} (λz. z)) C2 C2"
        for i in range(d_lv, 0, -1):
            op = "F1" if i % 2 == 1 else "F0"
            s = f"(λh{i}. {s}) (λf. h{i-1} ({op} (h{i-1} f)))"
        s = f"(λh0. {s}) F0"
        tm_m3 = parse(s, env)
        specs.append({"name": f"M3_Bb68_SqAlt({d_lv})_fifo", "family": "F9_M3_Bb68", "param": f"d={d_lv},fifo", "term": tm_m3, "schedule": "fifo", "max_steps": 15_000})
        specs.append({"name": f"M3_Bb68_SqAlt({d_lv})_lifo", "family": "F9_M3_Bb68", "param": f"d={d_lv},lifo", "term": tm_m3, "schedule": "lifo", "max_steps": 15_000})

    # 11. Omega (1k, 2k, 5k, 10k)
    om_tm = parse(OMEGA_STR)
    for steps_cap, tag in [(1000, "1k"), (2000, "2k"), (5000, "5k"), (10000, "10k")]:
        specs.append({"name": f"Omega_{tag}", "family": "F10_Omega", "param": f"u={tag}", "term": om_tm, "schedule": "fifo", "max_steps": steps_cap})

    # 12. 40 random closed lambda-terms
    for rname, rtm in build_40_random_closed_terms():
        specs.append({"name": rname, "family": "F11_Random40", "param": "rand", "term": rtm, "schedule": "fifo", "max_steps": 1500})

    return specs


def main() -> None:
    t_global = time.perf_counter()
    suite = build_utlc_benchmark_suite()
    print(f"=== Sprint 22 Track 22B (Candidate 101): PolySatBK Saturation Audit ({len(suite)} UTLC cases + 8 BFLW cases) ===", flush=True)

    utlc_rows: List[Dict[str, Any]] = []
    tot_q = 0
    tot_fp_p = tot_fn_p = 0
    tot_fp_f = tot_fn_f = 0
    tot_gap_pure = 0
    tot_gap_full = 0

    for idx, sp in enumerate(suite, 1):
        row = run_utlc_case_lockstep(
            name=sp["name"],
            family=sp["family"],
            param=sp["param"],
            term=sp["term"],
            schedule=sp["schedule"],
            max_steps=sp["max_steps"],
        )
        utlc_rows.append(row)
        pr = row["pure_rope"]
        fl = row["full_3p"]
        tot_q += row["oracle_dup_total"]
        tot_fp_p += pr["false_positives"]
        tot_fn_p += pr["false_negatives"]
        tot_fp_f += fl["false_positives"]
        tot_fn_f += fl["false_negatives"]
        tot_gap_pure += pr["gap_count"]
        tot_gap_full += fl["gap_count"]
        if sp["family"] != "F11_Random40" or idx in (len(suite) - 39, len(suite)):
            print(
                f"[{idx:02d}/{len(suite):02d}] {row['name']:<24s} N={row['N']:5d} Q={row['oracle_dup_total']:4d} "
                f"| PureRope: {pr['pct_resolved']:6.2f}% (gap={pr['gap_count']:3d}) "
                f"| Full3P: {fl['pct_resolved']:6.2f}% (P1={fl['pct_p1_apart']:5.1f}%, P2={fl['pct_p2_eq']:5.1f}%, gap={fl['gap_count']:2d}) "
                f"| |Cl|={fl['closure_size']:6d} ({fl['closure_per_N']:5.2f}/N) steps={fl['sat_steps']:7d} ({fl['sat_steps_per_N']:6.1f}/N) ({row['total_wall_s']:.2f}s)",
                flush=True,
            )
        gc.collect()

    # Summary for F11_Random40
    rand_rows = [r for r in utlc_rows if r["family"] == "F11_Random40"]
    rand_q = sum(r["oracle_dup_total"] for r in rand_rows)
    rand_p1_f = sum(r["full_3p"]["p1_apart_resolved"] for r in rand_rows)
    rand_p2_f = sum(r["full_3p"]["p2_eq_resolved"] for r in rand_rows)
    rand_gap_p = sum(r["pure_rope"]["gap_count"] for r in rand_rows)
    rand_gap_f = sum(r["full_3p"]["gap_count"] for r in rand_rows)
    print(
        f"  [F11_Random40 Agg] 40 terms | Q={rand_q} | PureRope gap={rand_gap_p} | "
        f"Full3P: P1={rand_p1_f} ({100*rand_p1_f/max(1,rand_q):.1f}%), P2={rand_p2_f} ({100*rand_p2_f/max(1,rand_q):.1f}%), gap={rand_gap_f} | 0 FP / 0 FN",
        flush=True,
    )

    # Negative Control: BFLW_QBF(2..5) (TRUE and FALSE)
    print("\n=== Negative Control: BFLW_QBF(2..5) (TRUE & FALSE QBF) ===", flush=True)
    bflw_rows: List[Dict[str, Any]] = []
    for truth_flag in (True, False):
        for n in range(2, 6):
            brow = run_bflw_negative_control(n, qbf_truth=truth_flag)
            bflw_rows.append(brow)
            pc = brow["full_3p_poly_capped"]
            uc = brow["full_3p_uncapped"]
            pr = brow["pure_rope"]
            print(
                f"  {brow['name']:<22s} N_dag={brow['n_dag']:4d} | PureRope={pr['verdict']:<9s} "
                f"| PolyCap(4N)={pc['verdict']:<9s} (B_tot={pc['B_total_piece_events']:5d}, cap={pc['piece_cap_hit']}) "
                f"| Uncapped={uc['verdict']:<9s} (|Cl|={uc['closure_size']:6d}, |Cl|/N={uc['closure_per_N']:6.2f}, "
                f"B_tot={uc['B_total_piece_events']:5d}, steps={uc['sat_steps']:7d}, steps/N^2={uc['sat_steps_per_N2']:.4f})",
                flush=True,
            )

    # Compute per-family scaling exponents `beta` (sat_steps ~ N^beta) and `gamma` (|Closure| ~ N^gamma)
    scaling: Dict[str, Any] = {}
    for fam in ("F1_dist", "F2_RC2", "F3_MultiQuery", "F4_unsafe_btree", "F5_SqAltF0F1", "F6_Comm4_Sq", "F10_Omega"):
        frows = [r for r in utlc_rows if r["family"] == fam]
        ns = [r["N"] for r in frows]
        st_full = [r["full_3p"]["sat_steps"] for r in frows]
        cl_full = [r["full_3p"]["closure_size"] for r in frows]
        st_pure = [r["pure_rope"]["sat_steps"] for r in frows]
        cl_pure = [r["pure_rope"]["closure_size"] for r in frows]
        scaling[fam] = {
            "cases": [r["name"] for r in frows],
            "N_values": ns,
            "full_3p_sat_steps": st_full,
            "full_3p_closure": cl_full,
            "full_3p_beta_steps": fit_power_law(ns, st_full),
            "full_3p_gamma_closure": fit_power_law(ns, cl_full),
            "pure_rope_beta_steps": fit_power_law(ns, st_pure),
            "pure_rope_gamma_closure": fit_power_law(ns, cl_pure),
        }

    # Global UTLC pooled power-law fit across ALL core scaling benchmarks (excluding random tiny terms)
    core_rows = [r for r in utlc_rows if r["family"] != "F11_Random40" and r["oracle_dup_total"] > 0]
    scaling["UTLC_ALL_CORE_POOLED"] = {
        "count": len(core_rows),
        "full_3p_beta_steps": fit_power_law([r["N"] for r in core_rows], [r["full_3p"]["sat_steps"] for r in core_rows]),
        "full_3p_gamma_closure": fit_power_law([r["N"] for r in core_rows], [r["full_3p"]["closure_size"] for r in core_rows]),
    }

    # BFLW_QBF exponential vs power-law fit (n=2..5 vs N_dag)
    for tflag, key in [(True, "BFLW_QBF_TRUE"), (False, "BFLW_QBF_FALSE")]:
        bsub = [r for r in bflw_rows if r["qbf_truth"] == tflag]
        ns = [r["n_dag"] for r in bsub]
        st_uc = [r["full_3p_uncapped"]["sat_steps"] for r in bsub]
        cl_uc = [r["full_3p_uncapped"]["closure_size"] for r in bsub]
        bt_uc = [r["full_3p_uncapped"]["B_total_piece_events"] for r in bsub]
        # Growth factor per +1 variable `n`: `y(n+1)/y(n)`
        cl_ratios = [round(cl_uc[i + 1] / max(1, cl_uc[i]), 3) for i in range(len(cl_uc) - 1)]
        st_ratios = [round(st_uc[i + 1] / max(1, st_uc[i]), 3) for i in range(len(st_uc) - 1)]
        scaling[key] = {
            "n_qbf": [r["n_qbf"] for r in bsub],
            "N_dag_values": ns,
            "uncapped_sat_steps": st_uc,
            "uncapped_closure": cl_uc,
            "uncapped_B_total": bt_uc,
            "closure_step_ratios_per_var": cl_ratios,
            "steps_step_ratios_per_var": st_ratios,
            "apparent_beta_vs_N_dag": fit_power_law(ns, st_uc),
            "apparent_gamma_vs_N_dag": fit_power_law(ns, cl_uc),
        }

    summary = {
        "project": "Candidate 101 (s8s10-cdd101)",
        "track": "Sprint 22 Track 22B — Slow-Polynomial Horn/UF PolyRAM Saturation (`PolySatBK`)",
        "utlc_cases_total": len(utlc_rows),
        "utlc_core_cases": len(utlc_rows) - 40,
        "utlc_random_cases": 40,
        "bflw_cases_total": len(bflw_rows),
        "utlc_queries_total": tot_q,
        "pure_rope_fp": tot_fp_p,
        "pure_rope_fn": tot_fn_p,
        "full_3p_fp": tot_fp_f,
        "full_3p_fn": tot_fn_f,
        "pure_rope_total_gaps": tot_gap_pure,
        "pure_rope_coverage_pct": round(100.0 * (tot_q - tot_gap_pure) / max(1, tot_q), 4),
        "full_3p_total_gaps": tot_gap_full,
        "full_3p_coverage_pct": round(100.0 * (tot_q - tot_gap_full) / max(1, tot_q), 4),
        "random40_summary": {
            "terms": 40,
            "queries": rand_q,
            "pure_rope_gaps": rand_gap_p,
            "full_3p_gaps": rand_gap_f,
            "full_3p_p1_apart": rand_p1_f,
            "full_3p_p2_eq": rand_p2_f,
        },
        "total_wall_s": round(time.perf_counter() - t_global, 2),
    }

    out_path = os.path.join(HERE, "results.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(
            {
                "summary": summary,
                "scaling": scaling,
                "utlc_cases": utlc_rows,
                "bflw_cases": bflw_rows,
            },
            f,
            indent=2,
        )

    print("\n=== SCALING SUMMARY (Full3P `PolySatBK`) ===", flush=True)
    for fam, info in scaling.items():
        if "full_3p_beta_steps" in info:
            b = info["full_3p_beta_steps"]
            g = info["full_3p_gamma_closure"]
            print(f"  {fam:<22s} | sat_steps ~ N^{b['beta']:.4f} (R^2={b['r2']:.4f}) | |Cl| ~ N^{g['beta']:.4f} (R^2={g['r2']:.4f})", flush=True)
        else:
            b = info["apparent_beta_vs_N_dag"]
            g = info["apparent_gamma_vs_N_dag"]
            print(f"  {fam:<22s} | EXP! ratios/var: cl={info['closure_step_ratios_per_var']} steps={info['steps_step_ratios_per_var']} | apparent N_dag^{b['beta']:.2f}", flush=True)

    print(
        f"\n=== DONE in {summary['total_wall_s']}s | UTLC Q={tot_q} | "
        f"PureRope={summary['pure_rope_coverage_pct']}% (gaps={tot_gap_pure}, FP={tot_fp_p}, FN={tot_fn_p}) | "
        f"Full3P={summary['full_3p_coverage_pct']}% (gaps={tot_gap_full}, FP={tot_fp_f}, FN={tot_fn_f}) ===",
        flush=True,
    )
    print(f"Saved -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
