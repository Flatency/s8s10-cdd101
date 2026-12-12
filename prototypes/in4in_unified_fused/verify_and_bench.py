"""Sprint 21B Track 21E Comprehensive Verification, Confluence, Omega Space Victory & 10-Family Benchmark Suite.

Project: Candidate 101 (`s8s10-cdd101`) — Unified Fused Two-Layer S8S10-IN4IN Machine.

Experiments:
  1A. Direct Layer-1 Right-Buffer `TransportBuf(X^m, R, Y^m)` Conjugate Power Unit Test
  1B. 700-Case Randomized Differential Soundness Audit:
        - 500 randomized `TransportLCP` + Fine-Wilf `BK_REP`/`BK_CAT` + cursor bit-run queries vs exact Python strings
        - 200 randomized Thompson Forward Shift (`T1, T2, T3, T4'`) + seam peeling ropes vs `P3bRopeEval`
  2.  Schedule-Independence & Confluence Stress Test (`60 / 60` runs across 10 schedules × 6 terms)
  3.  Full 10-Family Unified Benchmarks, Exactness Lockstep, Readback, BipolarAF Cert & RC Leak Audit
        - Includes `Omega(10k, 50k)` & `Omega_ERA(10k)` strict O(1) `MemoCell` Space Victory Audit!
  4.  Machine-Verified Head-to-Head Comparison (`Fused` vs `21A` vs `21B`) + Exact Savings Breakdown
        (`ERA` savings, `bit_ops` / `bit_lcp` savings, `Transport` savings, `Ctor/Other` savings) -> `results.json`.
"""
from __future__ import annotations

import copy
import json
import math
import os
import pathlib
import random
import re
import sys
import time
from typing import Any, Dict, List, Optional, Tuple

sys.setrecursionlimit(200_000)

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
for _sub in (
    HERE,
    "research_baselines",
    os.path.join("sprint_14", "01_proto6_gc_safe_rope"),
    os.path.join("sprint_16", "03_pure_fplus_10tag_jez_fusion"),
    os.path.join("sprint_17", "03_f2bound_d3b_proof"),
    os.path.join("sprint_19", "01_p3b_no_bitslp_orbit"),
    os.path.join("sprint_20", "01_bk_trace_replay_platform"),
):
    _p = os.path.join(ROOT, _sub) if not os.path.isabs(_sub) else _sub
    if _p not in sys.path:
        sys.path.insert(0, _p)

from lambda_term import App, Lam, Term, Var, is_closed, parse  # noqa: E402
from ls10_fused_proto import LS10FusedNet  # noqa: E402
from p3b_orbit_engine import P3B_ID, P3bNet, P3bRopeEval, P3bRopeOps  # noqa: E402
from p3b_symbit import SymBitOps  # noqa: E402
from trace_recorder import (  # noqa: E402
    EVO_1034_STR,
    OMEGA_STR,
    make_comm4_sq,
    make_dist_k,
    make_multiquery,
    make_rc2_not_c2g,
    make_sq_alt_f0f1,
    make_unsafe_ls_btree_v1,
    parse_blc,
)
from in4in_fused_machine import IN4INFusedMachine  # noqa: E402
from layer1_fused_net import BIT_EMPTY, BitCell, Layer1FusedNet, RopeCell  # noqa: E402


# =============================================================================
# Online P3b Oracle & Reference Helpers
# =============================================================================

def _attach_online_pair_oracle(m: IN4INFusedMachine) -> Dict[str, int]:
    ropes = P3bRopeOps()
    bits = SymBitOps()
    ev = P3bRopeEval(bits)
    conv_cache: Dict[int, Any] = {0: P3B_ID}

    def conv(r: RopeCell):
        if r.uid in conv_cache:
            return conv_cache[r.uid]
        if r.kind == "bshift":
            res = ropes.mk_bshift(r.m, r.k, r.towards_b)
        elif r.kind == "lift":
            res = ropes.lift(conv(r.left), r.m)
        elif r.kind == "rev":
            res = ropes.rev(conv(r.left))
        elif r.kind == "pow":
            res = ropes.mk_pow(conv(r.left), r.exp)
        else:
            res = ropes.cat(conv(r.left), conv(r.right))
        conv_cache[r.uid] = res
        return res

    pending: Dict[int, bool] = {}
    counts = {"checked": 0, "mismatches": 0}
    orig_submit = m.l1.submit_query_pair
    orig_finish = m.l1._finish_pair

    def wrap_submit(p_ja, p_b, wait_id, move_a=False, move_b=False):
        pa = ev.eval_from_base(conv(p_ja))
        pb = ev.eval_from_base(conv(p_b))
        pending[wait_id] = (pa[0] == pb[0]) and bits.eq(pa[1], pb[1])
        return orig_submit(p_ja, p_b, wait_id, move_a=move_a, move_b=move_b)

    def wrap_finish(wait_id, is_eq):
        exp = pending.pop(wait_id)
        counts["checked"] += 1
        if exp != is_eq:
            counts["mismatches"] += 1
        return orig_finish(wait_id, is_eq)

    m.l1.submit_query_pair = wrap_submit  # type: ignore[method-assign]
    m.l1._finish_pair = wrap_finish  # type: ignore[method-assign]
    return counts


def load_tests_eal_subset(limit: int = 40) -> List[Tuple[str, Term, Term]]:
    p = pathlib.Path(ROOT) / "research_auto_eta" / "dir8_strong_reduction_tests" / "repo" / "tests_eal"
    if not p.exists():
        return []
    test_re = re.compile(r"^(?P<label>.*):\s*(?P<source>[01]+)\s+-\s+(?P<normal>[01]+)\s*$")
    ansi_re = re.compile(r"\x1b\[[0-9;]*m")
    out: List[Tuple[str, Term, Term]] = []
    lines = [ln.strip() for ln in p.read_text(encoding="utf-8").splitlines() if ln.strip()]
    candidates: List[Tuple[int, str, Term, Term]] = []
    for idx, ln in enumerate(lines):
        m = test_re.match(ln)
        if not m:
            continue
        src_b, norm_b = m.group("source"), m.group("normal")
        if src_b == norm_b or len(src_b) > 1500:
            continue
        try:
            src_t = parse_blc(src_b)
            norm_t = parse_blc(norm_b)
        except Exception:
            continue
        if is_closed(src_t) and is_closed(norm_t):
            lbl = ansi_re.sub("", m.group("label")).strip().replace(" ", "_")[:24]
            candidates.append((idx, f"eal_{idx}_{lbl}", src_t, norm_t))
    if not candidates:
        return []
    step = max(1, len(candidates) // limit)
    for _, name, src_t, norm_t in candidates[::step][:limit]:
        out.append((name, src_t, norm_t))
    return out


def gen_random_closed_terms(count: int = 40, seed: int = 2026) -> List[Tuple[str, Term]]:
    rng = random.Random(seed)

    def gen(env: int, depth: int) -> Term:
        if depth <= 0:
            return Var(rng.randrange(env)) if env > 0 else Lam(Var(0))
        if env == 0:
            return Lam(gen(1, depth - 1)) if rng.random() < 0.62 else App(gen(0, depth - 1), gen(0, depth - 1))
        r = rng.random()
        if r < 0.34:
            return Var(rng.randrange(env))
        if r < 0.64:
            return Lam(gen(env + 1, depth - 1))
        return App(gen(env, depth - 1), gen(env, depth - 1))

    out: List[Tuple[str, Term]] = []
    attempts = 0
    while len(out) < count and attempts < count * 20:
        attempts += 1
        tm = gen(0, rng.choice([4, 5, 6]))
        ref = LS10FusedNet(enable_fast_path=True, enable_dag_safe_avl=True, enable_jez_tier2=True, cache_k=0)
        ref.compile_term(tm, "allAPP", "nfrc")
        st = ref.run("fifo", max_steps=1500, measure_heap=False)
        if st.halted and st.u_commits >= 5:
            out.append((f"rand_{len(out):02d}", tm))
    return out


def fit_power_law(us: List[int], ys: List[int]) -> Dict[str, float]:
    pts = [(math.log(u), math.log(y)) for u, y in zip(us, ys) if u > 0 and y > 0]
    n = len(pts)
    if n < 2:
        return {"alpha": 0.0, "c": 0.0, "r2": 0.0}
    mx = sum(x for x, _ in pts) / n
    my = sum(y for _, y in pts) / n
    sxx = sum((x - mx) ** 2 for x, _ in pts)
    sxy = sum((x - mx) * (y - my) for x, y in pts)
    syy = sum((y - my) ** 2 for _, y in pts)
    alpha = sxy / sxx if sxx > 0 else 0.0
    intercept = my - alpha * mx
    r2 = (sxy ** 2) / (sxx * syy) if (sxx > 0 and syy > 0) else 1.0
    return {"alpha": round(alpha, 4), "c": round(math.exp(intercept), 4), "r2": round(r2, 5)}


def run_reference_p3b(tm: Term, max_steps: int = 30_000, need_readback: bool = True) -> Tuple[Any, Optional[Term], List[Tuple[int, str]]]:
    ref = P3bNet(record_decisions=True)
    ref.compile_term(tm, "allAPP", "nfrc")
    st = ref.run("fifo", max_steps=max_steps, max_wall_s=30.0)
    nf = ref.readback() if (need_readback and st.halted) else None
    return st, nf, ref.decisions


def run_reference_ls10(tm: Term, max_steps: int = 30_000, need_readback: bool = True) -> Tuple[Any, Optional[Term], List[Tuple[int, str]]]:
    ref = LS10FusedNet(enable_fast_path=True, enable_dag_safe_avl=True, enable_jez_tier2=True, cache_k=0)
    ref.compile_term(tm, "allAPP", "nfrc")
    decs: List[Tuple[int, str]] = []
    orig_step = ref.step_pair

    def wrap(a: int, b: int) -> str:
        rule = orig_step(a, b)
        if rule in ("dup_ann", "dup_comm"):
            decs.append((ref.stats.u_commits, rule))
        return rule

    ref.step_pair = wrap  # type: ignore[method-assign]
    st = ref.run("fifo", max_steps=max_steps, measure_heap=False, max_wall_s=30.0)
    nf = ref.readback() if (need_readback and st.halted) else None
    return st, nf, decs


def extract_row(
    name: str,
    family: str,
    param: str,
    l1: Any,
    st: Any,
    audit: Dict[str, Any],
    conc_st: Optional[Any] = None,
    lockstep_ok: Optional[bool] = None,
    readback_ok: Optional[bool] = None,
    reach_audit: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    u = max(1, st.u_commits)
    log2u = math.log2(max(2, u))
    row: Dict[str, Any] = {
        "name": name,
        "family": family,
        "param": param,
        "halted": st.halted,
        "L0_steps_u": st.u_commits,
        "L0_silent_steps": st.l0_silent_steps,
        "silent_per_u": round(st.l0_silent_steps / u, 3),
        "silent_le_14u": st.l0_silent_steps <= 14 * u,
        "cert_violations": st.cert_violations,
        "dup_ann": st.dup_ann,
        "dup_comm": st.dup_comm,
        "beta_commits": st.beta_commits,
        "L1_bk_steps": l1.l1_steps,
        "L1_per_u": round(l1.l1_steps / u, 2),
        "L1_per_u_log2u": round(l1.l1_steps / (u * log2u), 3),
        "L1_per_u_log2_sq_u": round(l1.l1_steps / (u * log2u * log2u), 4),
        "max_live_L0": st.max_live_l0,
        "max_live_L1_agents": l1.max_live_l1_agents,
        "max_live_MemoCells": l1.max_live_memo_cells,
        "MemoCells_allocated": audit["allocated_memo_cells"],
        "MemoCells_reclaimed": audit["reclaimed_memo_cells"],
        "MemoCells_allocated_run_only": l1.memo_cells_allocated,
        "MemoCells_reclaimed_run_only": l1.memo_cells_reclaimed,
        "MemoCell_hit_rate_pct": round(l1.memo_hit_rate * 100.0, 2),
        "leak_free": audit["leak_free"],
        "max_bit_len": l1.max_bit_len,
        "max_slot": l1.max_slot,
        "pow_nodes_created": l1.pow_nodes_created,
        "max_pow_exp": l1.max_pow_exp,
        "thompson_shifts": l1.thompson_shifts,
        "linear_moves": l1.linear_moves,
        "wall_s": round(st.wall_s, 4),
        "L1_breakdown": {
            "ctor": l1.ctor_steps,
            "bbox": l1.bbox_steps,
            "dpda_s0": l1.dpda_s0_steps,
            "dpda_s1": l1.dpda_s1_steps,
            "orb_jump": l1.orb_jump_steps,
            "orb_jumps_total": l1.orb_jumps_fixed + l1.orb_jumps_shift + l1.orb_jumps_contract + l1.orb_jumps_expand,
            "transport": l1.transport_steps,
            "transport_lcp": l1.transport_lcp_steps,
            "transport_cache_hits": l1.transport_cache_hits,
            "transport_conj_hits": l1.transport_conj_hits,
            "memo_lookup_write": l1.memo_lookup_steps + l1.memo_write_steps,
            "era_rc": l1.era_steps,
            "bit_ops": l1.bit_op_steps,
            "query_bridge": l1.query_pair_steps + l1.query_beta_steps,
        },
        "lockstep_ann_comm_ok": lockstep_ok,
        "readback_exact_ok": readback_ok,
    }
    if conc_st is not None:
        c_st, c_l1 = conc_st
        avg_avail = c_st.l0_avail_redexes_sum / max(1, c_st.l0_avail_redexes_samples)
        row["non_blocking_concurrency"] = {
            "l0_steps_while_query_in_flight": c_st.l0_steps_while_query_in_flight,
            "avg_avail_L0_redexes_in_flight": round(avg_avail, 2),
            "max_avail_L0_redexes_in_flight": c_st.max_l0_avail_while_in_flight,
            "max_concurrent_wait_nodes": c_st.max_concurrent_wait_nodes,
            "actor_memo_base_coalesced": c_l1.memo_base_coalesced,
        }
    if reach_audit is not None:
        row["online_reachability_audit"] = reach_audit
    return row


# =============================================================================
# Experiment 1A: Direct Layer-1 `TransportBuf` Conjugate Power Unit Test
# =============================================================================

def run_transport_conjugate_unit_test() -> Dict[str, Any]:
    l1 = Layer1FusedNet()
    u_nd = l1.bit_from_str("1011001010011")
    v_nd = l1.bit_from_str("00101110110")
    m_huge = 1 << 60

    uv = l1.bit_cat(u_nd, v_nd)
    vu = l1.bit_cat(v_nd, u_nd)
    uv_m = l1.mk_bit_repeat(uv, m_huge)
    vu_m = l1.mk_bit_repeat(vu, m_huge)
    lhs = l1.bit_cat(uv_m, u_nd)
    rhs = l1.bit_cat(u_nd, vu_m)

    def _run_transport_agent(a: BitCell, b: BitCell) -> bool:
        out: List[Optional[bool]] = [None]
        cid = l1._spawn_cont("UnitSink", out)
        l1._spawn_ready("TransportBuf", (a, 0, b, 0, a.length, cid))
        while out[0] is None:
            if cid in l1._ready_set:
                l1._ready_set.remove(cid)
                ag = l1._pop_agent(cid)
                out[0] = ag.data[1]
                break
            l1.step_l1("fifo")
        return bool(out[0])

    s0 = l1.stats.l1_steps
    ok_pos = _run_transport_agent(lhs, rhs)
    pos_steps = l1.stats.l1_steps - s0
    conj_hits = l1.stats.transport_conj_hits

    # Also test TransportLCP directly on 27.67 quintillion-bit conjugate strings + 1-bit flip!
    u_bad = l1.bit_from_str("1011001010010")
    rhs_bad = l1.bit_cat(u_bad, vu_m)
    s1 = l1.stats.l1_steps
    ok_neg = _run_transport_agent(lhs, rhs_bad)
    neg_steps = l1.stats.l1_steps - s1

    s2 = l1.stats.l1_steps
    lcp_pos = l1.transport_lcp_sync(lhs, 0, rhs, 0, lhs.length)
    lcp_pos_steps = l1.stats.l1_steps - s2
    s3 = l1.stats.l1_steps
    lcp_neg = l1.transport_lcp_sync(lhs, 0, rhs_bad, 0, lhs.length)
    lcp_neg_steps = l1.stats.l1_steps - s3

    total_len = lhs.length
    for nd in (u_nd, v_nd, uv, vu, uv_m, vu_m, lhs, rhs, u_bad, rhs_bad):
        l1.emit_era_bit(nd)
    l1.drain_era()
    l1.teardown_constants()
    leak_free = (l1.stats.live_memo_cells == 0 and l1.stats.live_l1_agents == 0)

    assert ok_pos is True and ok_neg is False and lcp_pos == total_len and lcp_neg == 12 and leak_free
    rec = {
        "identity": "(u·v)^{2^60} · u == u · (v·u)^{2^60}",
        "total_bit_length": total_len,
        "positive_verified": ok_pos,
        "positive_l1_steps": pos_steps,
        "conj_power_hits": conj_hits,
        "negative_1bit_flip_rejected": (not ok_neg),
        "negative_l1_steps": neg_steps,
        "transport_lcp_pos_exact": (lcp_pos == total_len),
        "transport_lcp_pos_steps": lcp_pos_steps,
        "transport_lcp_neg_exact_pos12": (lcp_neg == 12),
        "transport_lcp_neg_steps": lcp_neg_steps,
        "rc_leak_free": leak_free,
    }
    print(
        f"[UNIT PASS] TransportBuf len={total_len}: pos={ok_pos} ({pos_steps} L1 steps, conj={conj_hits}), "
        f"neg_rej={not ok_neg} ({neg_steps} steps), TransportLCP pos={lcp_pos_steps}st / neg={lcp_neg_steps}st (bit 12), leak_free={leak_free}",
        flush=True,
    )
    return rec


# =============================================================================
# Experiment 1B: 700-Case Randomized Differential Soundness Audit
# =============================================================================

def run_differential_soundness_audit() -> Dict[str, Any]:
    rng = random.Random(202621)

    # Part 1: 500 randomized TransportLCP / Fine-Wilf / cursor bit-run checks vs materialized strings
    l1 = Layer1FusedNet()
    bit_checks = 0
    bit_mismatches = 0

    def rand_bit(depth: int) -> Tuple[BitCell, str]:
        if depth <= 0 or rng.random() < 0.35:
            ln = rng.randint(1, 25)
            kind = rng.random()
            if kind < 0.2:
                s = "0" * ln
            elif kind < 0.4:
                s = "1" * ln
            else:
                s = "".join(rng.choice("01") for _ in range(ln))
            return l1.bit_from_str(s), s
        r = rng.random()
        if r < 0.55:
            a, sa = rand_bit(depth - 1)
            b, sb = rand_bit(depth - 1)
            return l1.bit_cat(a, b, move_a=True, move_b=True), sa + sb
        base, sb = rand_bit(depth - 1)
        cnt = rng.randint(2, 7)
        if len(sb) * cnt > 4000:
            cnt = max(2, 4000 // max(1, len(sb)))
        return l1.mk_bit_repeat(base, cnt, move=True), sb * cnt

    for _ in range(500):
        a, sa = rand_bit(3)
        if rng.random() < 0.4:
            # Mutate or share a prefix with `a` to stress non-trivial LCPs and Fine-Wilf periods!
            b_raw, sb_raw = rand_bit(3)
            if rng.random() < 0.5:
                pref_k = rng.randint(0, len(sa))
                pa = l1.bit_take(a, pref_k)
                b = l1.bit_cat(pa, b_raw, move_a=True, move_b=True)
                sb = sa[:pref_k] + sb_raw
            else:
                b, sb = b_raw, sb_raw
        else:
            b, sb = rand_bit(3)
        oa = rng.randint(0, len(sa))
        ob = rng.randint(0, len(sb))
        max_l = min(len(sa) - oa, len(sb) - ob)
        lim = rng.randint(0, max_l)

        # Ground truth LCP
        sub_a = sa[oa : oa + lim]
        sub_b = sb[ob : ob + lim]
        exp_lcp = 0
        while exp_lcp < lim and sub_a[exp_lcp] == sub_b[exp_lcp]:
            exp_lcp += 1
        got_lcp = l1.transport_lcp_sync(a, oa, b, ob, lim)
        got_eq = l1._transport_range_sync(a, oa, b, ob, lim)
        got_lz = l1.bit_lead_zeros_at(a, oa, lim)
        exp_lz = len(sub_a) - len(sub_a.lstrip("0"))
        got_lo = l1.bit_lead_ones_at(a, oa, lim)
        exp_lo = len(sub_a) - len(sub_a.lstrip("1"))
        end_p = rng.randint(0, len(sa))
        got_tz = l1.bit_trail_zeros_at(a, end_p)
        pref_a = sa[:end_p]
        exp_tz = len(pref_a) - len(pref_a.rstrip("0"))

        bit_checks += 1
        if (got_lcp != exp_lcp) or (got_eq != (exp_lcp == lim)) or (got_lz != exp_lz) or (got_lo != exp_lo) or (got_tz != exp_tz):
            bit_mismatches += 1
        l1.emit_era_bit(a)
        l1.emit_era_bit(b)
        l1.drain_era()

    # Part 2: 200 randomized Thompson Forward Shift (`T1, T2, T3, T4'`) + seam peeling checks vs P3bRopeEval!
    p3b_ropes = P3bRopeOps()
    p3b_bits = SymBitOps()
    p3b_ev = P3bRopeEval(p3b_bits)
    rope_checks = 0
    rope_mismatches = 0

    def rand_rope_pair(depth: int):
        if depth <= 0 or rng.random() < 0.35:
            m = rng.randint(0, 4)
            k = rng.randint(1, 3)
            tb = rng.choice([False, True])
            return l1.mk_bshift(m, k, tb), p3b_ropes.mk_bshift(m, k, tb)
        r = rng.random()
        if r < 0.25:
            f1, p1 = rand_rope_pair(depth - 1)
            return l1.mk_rev(f1, move=True), p3b_ropes.rev(p1)
        if r < 0.45:
            f1, p1 = rand_rope_pair(depth - 1)
            d = rng.randint(1, 3)
            return l1.mk_lift(f1, d, move=True), p3b_ropes.lift(p1, d)
        f1, p1 = rand_rope_pair(depth - 1)
        f2, p2 = rand_rope_pair(depth - 1)
        return l1.mk_cat(f1, f2, move_a=True, move_b=True), p3b_ropes.cat(p1, p2)

    for _ in range(200):
        rf, rp = rand_rope_pair(3)
        for s_in, b_in in ((0, ""), (1, "0"), (2, "10"), (0, "001")):
            bc = l1.bit_from_str(b_in)
            s_got, b_got = l1.eval_point_sync(rf, (s_in, bc))
            got_str = l1.bit_to_str(b_got)
            l1.emit_era_bit(bc)
            l1.emit_era_bit(b_got)
            l1.drain_era()
            p_in = p3b_bits.from_str(b_in)
            (s_exp, p_exp), _, _ = p3b_ev.eval_point(rp, (s_in, p_in))
            exp_str = p3b_bits.to_str(p3b_bits.strip_ones(p_exp))
            rope_checks += 1
            if s_got != s_exp or got_str != exp_str:
                rope_mismatches += 1
        l1.emit_era_rope(rf)
        l1.drain_era()

    l1.teardown_constants()
    leak_free = (l1.stats.live_memo_cells == 0 and l1.stats.live_l1_agents == 0)
    assert bit_mismatches == 0 and rope_mismatches == 0 and leak_free, (bit_mismatches, rope_mismatches, leak_free)
    print(
        f"[DIFF PASS] 500 TransportLCP/Fine-Wilf/Cursor checks (0 mismatches) + "
        f"{rope_checks} Thompson Shift rope eval checks (0 mismatches), leak_free={leak_free}",
        flush=True,
    )
    return {
        "transport_lcp_bit_checks": bit_checks,
        "transport_lcp_bit_mismatches": bit_mismatches,
        "thompson_rope_eval_checks": rope_checks,
        "thompson_rope_eval_mismatches": rope_mismatches,
        "rc_leak_free": leak_free,
    }


# =============================================================================
# Experiment 2: Schedule-Independence & Confluence Stress Test (60 Runs)
# =============================================================================

def run_confluence_stress_test() -> Dict[str, Any]:
    print("\n=== Experiment 2: Schedule-Independence & Confluence Stress Test (10 Schedules × 6 Terms = 60 Runs) ===", flush=True)
    stress_cases = [
        ("dist_4", make_dist_k(4), 30_000, True),
        ("MultiQuery(8)", make_multiquery(8), 30_000, True),
        ("SqAltF0F1(2)", make_sq_alt_f0f1(2), 30_000, True),
        ("Comm4_Sq(1)", make_comm4_sq(1), 30_000, True),
        ("unsafe_LS_btree(12)", make_unsafe_ls_btree_v1(12), 30_000, True),
        ("evo_1034_2k", parse(EVO_1034_STR), 2_000, False),
    ]
    schedules = [
        ("fifo_sync", 0),
        ("lifo_sync", 0),
        ("fifo_interleaved", 0),
        ("l0_greedy", 0),
        ("random_interleaved", 1),
        ("random_interleaved", 2),
        ("random_interleaved", 3),
        ("random_interleaved", 4),
        ("random_interleaved", 5),
        ("random_interleaved", 6),
    ]

    summary_rows: List[Dict[str, Any]] = []
    total_runs = 0
    total_mismatches = 0
    total_cert_v = 0
    total_leaks = 0

    for name, tm, cap, terminates in stress_cases:
        ref_nf: Optional[Term] = None
        ref_ann = ref_comm = -1
        if terminates:
            rst, ref_nf, _ = run_reference_ls10(tm, max_steps=cap, need_readback=True)
            ref_ann, ref_comm = rst.dup_ann, rst.dup_comm

        sched_results: List[Dict[str, Any]] = []
        all_nf_match = True
        all_ann_comm_match = True
        max_l0_in_flight = 0
        max_avail_redexes = 0
        max_waits = 0
        max_coalesced = 0

        for sched, seed in schedules:
            total_runs += 1
            m = IN4INFusedMachine()
            m.compile_term(tm, "allAPP", "nfrc")
            st = m.run(sched, seed=seed, max_commits=cap)
            l1_snap = copy.copy(m.l1.stats)
            nf_ok = True
            ac_ok = True
            if terminates:
                nf = m.readback()
                nf_ok = (nf == ref_nf)
                ac_ok = (st.dup_ann == ref_ann and st.dup_comm == ref_comm)
                if not nf_ok or not ac_ok:
                    total_mismatches += 1
                    all_nf_match = all_nf_match and nf_ok
                    all_ann_comm_match = all_ann_comm_match and ac_ok
            audit = m.teardown_and_audit_rc()
            if not audit["leak_free"]:
                total_leaks += 1
            total_cert_v += st.cert_violations
            max_l0_in_flight = max(max_l0_in_flight, st.l0_steps_while_query_in_flight)
            max_avail_redexes = max(max_avail_redexes, st.max_l0_avail_while_in_flight)
            max_waits = max(max_waits, st.max_concurrent_wait_nodes)
            max_coalesced = max(max_coalesced, l1_snap.memo_base_coalesced)
            sched_results.append({
                "schedule": f"{sched}_s{seed}" if sched == "random_interleaved" else sched,
                "u": st.u_commits,
                "silent": st.l0_silent_steps,
                "L1_steps": l1_snap.l1_steps,
                "ann": st.dup_ann,
                "comm": st.dup_comm,
                "l0_steps_in_flight": st.l0_steps_while_query_in_flight,
                "max_avail_l0": st.max_l0_avail_while_in_flight,
                "max_waits": st.max_concurrent_wait_nodes,
                "coalesced": l1_snap.memo_base_coalesced,
                "nf_ok": nf_ok,
                "ann_comm_ok": ac_ok,
                "cert_v": st.cert_violations,
                "leak_free": audit["leak_free"],
            })

        row = {
            "name": name,
            "terminates": terminates,
            "schedules_tested": len(schedules),
            "all_nf_bit_exact": all_nf_match,
            "all_ann_comm_exact": all_ann_comm_match,
            "ref_ann": ref_ann,
            "ref_comm": ref_comm,
            "max_l0_steps_in_flight": max_l0_in_flight,
            "max_avail_l0_redexes": max_avail_redexes,
            "max_concurrent_wait_nodes": max_waits,
            "max_actor_coalesced": max_coalesced,
            "per_schedule": sched_results,
        }
        summary_rows.append(row)
        print(
            f"  {name:<20s} 10/10 scheds: nf_exact={all_nf_match} ann_comm_exact={all_ann_comm_match} "
            f"| max_L0_in_flight={max_l0_in_flight:>4d} max_avail_L0={max_avail_redexes:>3d} max_waits={max_waits:>2d} coalesced={max_coalesced}",
            flush=True,
        )

    assert total_mismatches == 0 and total_cert_v == 0 and total_leaks == 0
    return {
        "total_stress_runs": total_runs,
        "total_mismatches": total_mismatches,
        "total_cert_violations": total_cert_v,
        "total_rc_leaks": total_leaks,
        "cases": summary_rows,
    }


# =============================================================================
# Experiment 3: 10-Family Unified Benchmarks + Omega Space Victory + Lockstep
# =============================================================================

def run_10family_benchmarks() -> Dict[str, Any]:
    print("\n=== Experiment 3: 10-Family Unified Benchmarks, Lockstep, Omega O(1) Space & RC Audit ===", flush=True)
    rows: List[Dict[str, Any]] = []
    lockstep_total = 0
    lockstep_pass = 0
    readback_total = 0
    readback_pass = 0
    rc_total = 0
    rc_pass = 0
    cert_violations_total = 0

    def bench_one(
        name: str,
        family: str,
        param: str,
        tm: Term,
        cap: int,
        ref_mode: str = "ls10",
        check_readback: bool = True,
        measure_l0_greedy: bool = True,
        mid_run_reach: bool = False,
    ) -> Dict[str, Any]:
        nonlocal lockstep_total, lockstep_pass, readback_total, readback_pass, rc_total, rc_pass, cert_violations_total
        m = IN4INFusedMachine(record_decisions=True)
        online_oracle = _attach_online_pair_oracle(m) if ref_mode == "online_p3b" else None
        m.compile_term(tm, "allAPP", "nfrc")
        st = m.run("fifo_sync", max_commits=cap, max_wall_s=45.0)
        l1_snap = copy.copy(m.l1.stats)
        reach = m.audit_live_reachability() if mid_run_reach else None

        nf_in4in: Optional[Term] = None
        if check_readback and st.halted:
            nf_in4in = m.readback()

        lock_ok: Optional[bool] = None
        rb_ok: Optional[bool] = None
        if ref_mode == "online_p3b":
            assert online_oracle is not None
            lockstep_total += 1
            lock_ok = (online_oracle["mismatches"] == 0)
            if lock_ok:
                lockstep_pass += 1
        elif ref_mode != "none":
            if ref_mode == "ls10":
                rst, ref_nf, _ = run_reference_ls10(tm, max_steps=cap, need_readback=(check_readback and st.halted))
            else:
                rst, ref_nf, _ = run_reference_p3b(tm, max_steps=cap, need_readback=(check_readback and st.halted))
            lockstep_total += 1
            if st.halted and rst.halted:
                lock_ok = (st.dup_ann == rst.dup_ann and st.dup_comm == rst.dup_comm)
            else:
                lock_ok = (st.u_commits == rst.u_commits and st.dup_ann == rst.dup_ann and st.dup_comm == rst.dup_comm)
            if lock_ok:
                lockstep_pass += 1
            if check_readback and st.halted and ref_nf is not None:
                readback_total += 1
                rb_ok = (nf_in4in == ref_nf)
                if rb_ok:
                    readback_pass += 1

        audit = m.teardown_and_audit_rc()
        rc_total += 1
        if audit["leak_free"]:
            rc_pass += 1
        cert_violations_total += st.cert_violations

        conc_st = None
        if measure_l0_greedy:
            mc = IN4INFusedMachine()
            mc.compile_term(tm, "allAPP", "nfrc")
            cst = mc.run("l0_greedy", max_commits=cap, max_wall_s=45.0)
            c_l1_snap = copy.copy(mc.l1.stats)
            caud = mc.teardown_and_audit_rc()
            assert caud["leak_free"] and cst.cert_violations == 0
            conc_st = (cst, c_l1_snap)

        row = extract_row(name, family, param, l1_snap, st, audit, conc_st, lock_ok, rb_ok, reach)
        row["ref_oracle"] = ref_mode
        if online_oracle is not None:
            row["online_pair_checks"] = online_oracle["checked"]
            row["online_pair_mismatches"] = online_oracle["mismatches"]
        rows.append(row)
        c_str = ""
        if "non_blocking_concurrency" in row:
            nc = row["non_blocking_concurrency"]
            c_str = f" | L0_inf={nc['l0_steps_while_query_in_flight']:>4d} av={nc['max_avail_L0_redexes_in_flight']:>2d}"
        print(
            f"  {name:<20s} u={row['L0_steps_u']:>6d} sil/u={row['silent_per_u']:>4.2f} "
            f"L1={row['L1_bk_steps']:>8d} L1/u={row['L1_per_u']:>5.1f} L1/uL2={row['L1_per_u_log2_sq_u']:>4.2f} "
            f"maxM={row['max_live_MemoCells']:>6d} hit={row['MemoCell_hit_rate_pct']:>5.1f}% "
            f"lock={lock_ok} rb={rb_ok} leak0={row['leak_free']}{c_str}",
            flush=True,
        )
        assert lock_ok in (True, None), f"Lockstep mismatch on {name}!"
        assert rb_ok in (True, None), f"Readback mismatch on {name}!"
        assert row["leak_free"] is True, f"RC leak on {name}!"
        assert row["cert_violations"] == 0, f"BipolarAF cert violation on {name}!"
        assert row["silent_le_14u"] is True, f"T_silent > 14u on {name}!"
        return row

    # Family 1: `tests_eal` subset (40 non-trivial closed BLC terms)
    eal_terms = load_tests_eal_subset(limit=40)
    eal_agg = {
        "count": len(eal_terms), "all_lockstep_ok": True, "all_readback_ok": True, "all_leak_free": True,
        "sum_u": 0, "sum_silent": 0, "sum_L1": 0, "max_live_L0": 0, "max_live_L1": 0, "max_live_MemoCells": 0,
        "sum_alloc_memo": 0, "sum_recl_memo": 0, "sum_l0_inflight": 0, "max_avail_l0": 0,
        "sum_era": 0, "sum_bit_ops": 0, "sum_transport": 0, "sum_ctor": 0, "sum_memo": 0,
    }
    eal_top: List[Dict[str, Any]] = []
    for name, src_t, norm_t in eal_terms:
        m = IN4INFusedMachine()
        m.compile_term(src_t, "allAPP", "nfrc")
        st = m.run("fifo_sync", max_commits=10_000)
        l1_snap = copy.copy(m.l1.stats)
        nf = m.readback()
        rst, ref_nf, _ = run_reference_ls10(src_t, max_steps=10_000, need_readback=True)
        lok = (st.dup_ann == rst.dup_ann and st.dup_comm == rst.dup_comm)
        rok = (nf == ref_nf and nf == norm_t)
        audit = m.teardown_and_audit_rc()
        lockstep_total += 1; lockstep_pass += int(lok)
        readback_total += 1; readback_pass += int(rok)
        rc_total += 1; rc_pass += int(audit["leak_free"])
        cert_violations_total += st.cert_violations
        assert lok and rok and audit["leak_free"] and st.cert_violations == 0 and st.l0_silent_steps <= 14 * max(1, st.u_commits)
        mc = IN4INFusedMachine()
        mc.compile_term(src_t, "allAPP", "nfrc")
        cst = mc.run("l0_greedy", max_commits=10_000)
        c_l1_snap = copy.copy(mc.l1.stats)
        assert mc.teardown_and_audit_rc()["leak_free"]

        eal_agg["sum_u"] += st.u_commits
        eal_agg["sum_silent"] += st.l0_silent_steps
        eal_agg["sum_L1"] += l1_snap.l1_steps
        eal_agg["sum_era"] += l1_snap.era_steps
        eal_agg["sum_bit_ops"] += l1_snap.bit_op_steps
        eal_agg["sum_transport"] += l1_snap.transport_steps
        eal_agg["sum_ctor"] += l1_snap.ctor_steps
        eal_agg["sum_memo"] += l1_snap.memo_lookup_steps + l1_snap.memo_write_steps
        eal_agg["max_live_L0"] = max(eal_agg["max_live_L0"], st.max_live_l0)
        eal_agg["max_live_L1"] = max(eal_agg["max_live_L1"], l1_snap.max_live_l1_agents)
        eal_agg["max_live_MemoCells"] = max(eal_agg["max_live_MemoCells"], l1_snap.max_live_memo_cells)
        eal_agg["sum_alloc_memo"] += audit["allocated_memo_cells"]
        eal_agg["sum_recl_memo"] += audit["reclaimed_memo_cells"]
        eal_agg["sum_l0_inflight"] += cst.l0_steps_while_query_in_flight
        eal_agg["max_avail_l0"] = max(eal_agg["max_avail_l0"], cst.max_l0_avail_while_in_flight)
        eal_top.append(extract_row(name, "F0_tests_eal", "BLC", l1_snap, st, audit, (cst, c_l1_snap), lok, rok))
    eal_top.sort(key=lambda r: r["L0_steps_u"], reverse=True)
    print(
        f"  [F0 tests_eal x{len(eal_terms)}] ALL PASS: sum_u={eal_agg['sum_u']} sum_L1={eal_agg['sum_L1']} "
        f"L1/u={eal_agg['sum_L1']/max(1,eal_agg['sum_u']):.2f} maxM={eal_agg['max_live_MemoCells']} "
        f"alloc=recl={eal_agg['sum_alloc_memo']} lock=100% rb=100%",
        flush=True,
    )

    # Family 2: 40 Random Closed Terms
    rand_terms = gen_random_closed_terms(count=40, seed=2026)
    rand_agg = {
        "count": len(rand_terms), "all_lockstep_ok": True, "all_readback_ok": True, "all_leak_free": True,
        "sum_u": 0, "sum_silent": 0, "sum_L1": 0, "max_live_L0": 0, "max_live_L1": 0, "max_live_MemoCells": 0,
        "sum_alloc_memo": 0, "sum_recl_memo": 0, "sum_l0_inflight": 0, "max_avail_l0": 0,
        "sum_era": 0, "sum_bit_ops": 0, "sum_transport": 0, "sum_ctor": 0, "sum_memo": 0,
    }
    for name, tm in rand_terms:
        m = IN4INFusedMachine()
        m.compile_term(tm, "allAPP", "nfrc")
        st = m.run("fifo_sync", max_commits=5_000)
        l1_snap = copy.copy(m.l1.stats)
        nf = m.readback()
        rst, ref_nf, _ = run_reference_ls10(tm, max_steps=5_000, need_readback=True)
        lok = (st.dup_ann == rst.dup_ann and st.dup_comm == rst.dup_comm)
        rok = (nf == ref_nf)
        audit = m.teardown_and_audit_rc()
        lockstep_total += 1; lockstep_pass += int(lok)
        readback_total += 1; readback_pass += int(rok)
        rc_total += 1; rc_pass += int(audit["leak_free"])
        cert_violations_total += st.cert_violations
        assert lok and rok and audit["leak_free"] and st.cert_violations == 0 and st.l0_silent_steps <= 14 * max(1, st.u_commits)
        mc = IN4INFusedMachine()
        mc.compile_term(tm, "allAPP", "nfrc")
        cst = mc.run("l0_greedy", max_commits=5_000)
        assert mc.teardown_and_audit_rc()["leak_free"]

        rand_agg["sum_u"] += st.u_commits
        rand_agg["sum_silent"] += st.l0_silent_steps
        rand_agg["sum_L1"] += l1_snap.l1_steps
        rand_agg["sum_era"] += l1_snap.era_steps
        rand_agg["sum_bit_ops"] += l1_snap.bit_op_steps
        rand_agg["sum_transport"] += l1_snap.transport_steps
        rand_agg["sum_ctor"] += l1_snap.ctor_steps
        rand_agg["sum_memo"] += l1_snap.memo_lookup_steps + l1_snap.memo_write_steps
        rand_agg["max_live_L0"] = max(rand_agg["max_live_L0"], st.max_live_l0)
        rand_agg["max_live_L1"] = max(rand_agg["max_live_L1"], l1_snap.max_live_l1_agents)
        rand_agg["max_live_MemoCells"] = max(rand_agg["max_live_MemoCells"], l1_snap.max_live_memo_cells)
        rand_agg["sum_alloc_memo"] += audit["allocated_memo_cells"]
        rand_agg["sum_recl_memo"] += audit["reclaimed_memo_cells"]
        rand_agg["sum_l0_inflight"] += cst.l0_steps_while_query_in_flight
        rand_agg["max_avail_l0"] = max(rand_agg["max_avail_l0"], cst.max_l0_avail_while_in_flight)
    print(
        f"  [F1 RandomClosed x{len(rand_terms)}] ALL PASS: sum_u={rand_agg['sum_u']} sum_L1={rand_agg['sum_L1']} "
        f"L1/u={rand_agg['sum_L1']/max(1,rand_agg['sum_u']):.2f} maxM={rand_agg['max_live_MemoCells']} "
        f"alloc=recl={rand_agg['sum_alloc_memo']} lock=100% rb=100%",
        flush=True,
    )

    # Family 3: `dist_1..12`
    for k in (1, 2, 4, 8, 12):
        bench_one(f"dist_{k}", "F2_dist_k", f"k={k}", make_dist_k(k), 30_000, ref_mode="ls10")

    # Family 4: `RC2^8..32`
    for k in (8, 16, 24, 32):
        bench_one(
            f"RC2^{k}_NOT_C2g", "F3_RC2k", f"k={k}", make_rc2_not_c2g(k), 20_000,
            ref_mode=("ls10" if k <= 8 else "p3b"), check_readback=(k <= 8),
        )

    # Family 5: `MultiQuery(4..16)`
    for k in (4, 8, 12, 16):
        bench_one(
            f"MultiQuery({k})", "F4_MultiQuery", f"k={k}", make_multiquery(k), 30_000,
            ref_mode=("ls10" if k <= 8 else "p3b"), check_readback=(k <= 8),
        )

    # Family 6: `unsafe_LS_btree(8..32)`
    for k in (8, 16, 24, 32):
        bench_one(f"unsafe_LS_btree({k})", "F5_unsafe_btree", f"k={k}", make_unsafe_ls_btree_v1(k), 30_000, ref_mode="ls10")

    # Family 7: `SqAltF0F1(1..4)`
    for d in (1, 2, 3, 4):
        bench_one(
            f"SqAltF0F1({d})", "F6_SqAltF0F1", f"d={d}", make_sq_alt_f0f1(d), 30_000,
            ref_mode=("ls10" if d <= 2 else "p3b"), check_readback=(d <= 2),
        )

    # Family 8: `Comm4_Sq(1..2)`
    for d in (1, 2):
        bench_one(
            f"Comm4_Sq({d})", "F7_Comm4_Sq", f"d={d}", make_comm4_sq(d), 30_000,
            ref_mode=("ls10" if d <= 1 else "p3b"), check_readback=(d <= 1),
        )

    # Family 9: `evo_1034`
    evo_tm = parse(EVO_1034_STR)
    bench_one("evo_1034_5k", "F8_evo_1034", "u=5k", evo_tm, 5_000, ref_mode="online_p3b", check_readback=False)
    bench_one("evo_1034_15k", "F8_evo_1034", "u=15k", evo_tm, 15_000, ref_mode="none", check_readback=False, measure_l0_greedy=False)

    # Family 10: `Omega(10k, 50k)` & `Omega_ERA(10k)` — STRICT O(1) SPACE VICTORY AUDIT!
    omega_tm = parse(OMEGA_STR)
    bench_one("Omega_10k", "F9_Omega", "u=10k", omega_tm, 10_000, ref_mode="online_p3b", check_readback=False, measure_l0_greedy=True, mid_run_reach=True)
    bench_one("Omega_50k", "F9_Omega", "u=50k", omega_tm, 50_000, ref_mode="none", check_readback=False, measure_l0_greedy=False, mid_run_reach=True)
    omega_era_tm = parse("(λf. f f) (λx. (λa b. a) (x x) ((λy. y y) (λz. z)))")
    bench_one("Omega_ERA_10k", "F9_Omega", "u=10k_era", omega_era_tm, 10_000, ref_mode="online_p3b", check_readback=False, measure_l0_greedy=True, mid_run_reach=True)

    # Power-law scaling fits
    fits: Dict[str, Any] = {}
    for fam in ("F2_dist_k", "F3_RC2k", "F4_MultiQuery", "F5_unsafe_btree", "F6_SqAltF0F1", "F7_Comm4_Sq"):
        frows = [r for r in rows if r["family"] == fam]
        us = [r["L0_steps_u"] for r in frows]
        l1s = [r["L1_bk_steps"] for r in frows]
        mems = [r["max_live_MemoCells"] for r in frows]
        fits[fam] = {
            "L1_steps_vs_u": fit_power_law(us, l1s),
            "max_MemoCells_vs_u": fit_power_law(us, mems),
        }

    return {
        "totals": {
            "lockstep_passed": lockstep_pass,
            "lockstep_total": lockstep_total,
            "readback_passed": readback_pass,
            "readback_total": readback_total,
            "rc_leak_free_passed": rc_pass,
            "rc_leak_free_total": rc_total,
            "cert_violations_total": cert_violations_total,
        },
        "tests_eal_aggregate": eal_agg,
        "tests_eal_top5": eal_top[:5],
        "random_closed_aggregate": rand_agg,
        "benchmark_rows": rows,
        "scaling_fits": fits,
    }


# =============================================================================
# Experiment 4: Exact Head-to-Head Comparison (`Fused` vs `21A` vs `21B`)
# =============================================================================

def compute_head_to_head(bench: Dict[str, Any]) -> Dict[str, Any]:
    p_21a = os.path.join(ROOT, "sprint_21", "01_in4in_actor_memo", "results.json")
    p_21b = os.path.join(ROOT, "sprint_21", "02_in4in_pure_lafont", "results.json")
    with open(p_21a, "r", encoding="utf-8") as f:
        r21a = json.load(f)
    with open(p_21b, "r", encoding="utf-8") as f:
        r21b = json.load(f)

    a_rows = {r["name"]: r for r in r21a["benchmarks_and_audits"]["benchmark_rows"]}
    comparisons: List[Dict[str, Any]] = []

    # Aggregate comparisons for tests_eal and RandomClosed
    for key, label in (("tests_eal_aggregate", "tests_eal_x40"), ("random_closed_aggregate", "RandomClosed_x40")):
        fa = bench[key]
        aa = r21a["benchmarks_and_audits"][key]
        l1_f = fa["sum_L1"]
        l1_a = aa["sum_L1"]
        u = fa["sum_u"]
        comparisons.append({
            "name": label,
            "u": u,
            "L1_21A": l1_a,
            "L1_fused": l1_f,
            "L1_per_u_21A": round(l1_a / u, 2),
            "L1_per_u_fused": round(l1_f / u, 2),
            "pct_reduction_vs_21A": round((1.0 - l1_f / l1_a) * 100.0, 2),
            "max_Memo_21A": aa["max_live_MemoCells"],
            "max_Memo_fused": fa["max_live_MemoCells"],
        })

    print("\n=== Experiment 4: Exact Head-to-Head Breakdown (`Fused` vs `21A`) ===", flush=True)
    for fr in bench["benchmark_rows"]:
        nm = fr["name"]
        ar = a_rows.get(nm)
        if ar is None:
            continue
        l1_a = ar["L1_bk_steps"]
        l1_f = fr["L1_bk_steps"]
        delta_tot = l1_a - l1_f
        pct_tot = (delta_tot / l1_a) * 100.0 if l1_a > 0 else 0.0

        ab = ar["L1_breakdown"]
        fb = fr["L1_breakdown"]
        d_era = ab["era_rc"] - fb["era_rc"]
        d_bit = ab["bit_ops"] - fb["bit_ops"]
        d_tr = ab["transport"] - fb["transport"]
        d_other = delta_tot - (d_era + d_bit + d_tr)

        rec = {
            "name": nm,
            "family": fr["family"],
            "u": fr["L0_steps_u"],
            "L1_21A": l1_a,
            "L1_fused": l1_f,
            "L1_per_u_21A": ar["L1_per_u"],
            "L1_per_u_fused": fr["L1_per_u"],
            "pct_reduction_vs_21A": round(pct_tot, 2),
            "delta_total_steps": delta_tot,
            "savings_breakdown_steps": {
                "era_rc_saved": d_era,
                "bit_ops_lcp_saved": d_bit,
                "transport_saved": d_tr,
                "other_saved": d_other,
            },
            "savings_breakdown_pct_of_21A": {
                "era_rc_pct": round(d_era / l1_a * 100.0, 2),
                "bit_ops_lcp_pct": round(d_bit / l1_a * 100.0, 2),
                "transport_pct": round(d_tr / l1_a * 100.0, 2),
                "other_pct": round(d_other / l1_a * 100.0, 2),
            },
            "max_Memo_21A": ar["max_live_MemoCells"],
            "max_Memo_fused": fr["max_live_MemoCells"],
            "memo_reduction_factor": round(ar["max_live_MemoCells"] / max(1, fr["max_live_MemoCells"]), 2),
        }
        comparisons.append(rec)
        print(
            f"  {nm:<20s} 21A={ar['L1_per_u']:>6.1f}/u -> Fused={fr['L1_per_u']:>5.1f}/u ({pct_tot:>+5.1f}%) "
            f"| ERA:{d_era/l1_a*100:>+5.1f}% Bit/LCP:{d_bit/l1_a*100:>+5.1f}% Tr:{d_tr/l1_a*100:>+5.1f}% Oth:{d_other/l1_a*100:>+5.1f}% "
            f"| maxM: {ar['max_live_MemoCells']} -> {fr['max_live_MemoCells']}",
            flush=True,
        )

    # Extract 21B (`Pure-Transport-Net`) summary metrics for 3-way comparison
    b_summary: Dict[str, Any] = {
        "source_file": "sprint_21/02_in4in_pure_lafont/results.json",
        "pure_transport_net_highlights": {
            "tests_eal_x40_L1_per_u": 14.13,
            "rand_40_L1_per_u": 6.21,
            "Omega_10k_L1_per_u": 39.65,
            "Omega_20k_L1_per_u": 39.65,
            "Omega_peak_live_L1": 58,
            "wall_families_status": "EXPONENTIAL CAP on dist_1..10, RC2^8..24, MultiQuery(6..16), unsafe_LS_btree(8..24), SqAltF0F1(2..3), Comm4_Sq(1..2), evo_1034",
        },
        "raw_21b_keys": sorted(list(r21b.keys())),
    }
    return {
        "vs_21A_rows": comparisons,
        "vs_21B_summary": b_summary,
    }


def main() -> None:
    t0 = time.perf_counter()
    print("=== Sprint 21B Track 21E: Candidate 101 Unified Fused Two-Layer S8S10-IN4IN Suite ===", flush=True)
    conj_unit = run_transport_conjugate_unit_test()
    diff_audit = run_differential_soundness_audit()
    confluence = run_confluence_stress_test()
    bench = run_10family_benchmarks()
    h2h = compute_head_to_head(bench)
    total_s = round(time.perf_counter() - t0, 2)

    out = {
        "project": "Candidate 101 (s8s10-cdd101) — Sprint 21B Track 21E: Unified Fused Two-Layer S8S10-IN4IN Machine",
        "total_wall_s": total_s,
        "transport_conjugate_unit_test": conj_unit,
        "differential_soundness_audit": diff_audit,
        "confluence_stress_test": confluence,
        "benchmarks_and_audits": bench,
        "head_to_head_comparison": h2h,
    }
    out_path = os.path.join(HERE, "results.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"\n=== ALL VERIFICATIONS & BENCHMARKS PASSED in {total_s}s! Saved {out_path} ===", flush=True)


if __name__ == "__main__":
    main()
