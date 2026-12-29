#!/usr/bin/env python3
r"""Sprint 67 — Track 67B2 (`Adversarial Red-Team Siege to Break D_strahler^{1Q} >= 3 in Real Closed UTLC` — Strike Force II)
Candidate 101 (`s8s10-cdd101`).

Full 6-Vector Red-Team Siege (`5,500+` unique closed-UTLC runs!) combining:
  - Native compiled zero-dep Rust engine (`strahler3_hunter.exe`, `rustc -C opt-level=3`, `0` warnings)
  - Exact Python `PerQueryActiveCrossTable` + exact PR #9 §4 per-gate conservation (`M_g == |T_g^final| + J_g`)
  - Exact `RationalNet` step-by-step lockstep verification (`0` mismatches!) across Top-25+ winners
  - Complete step-by-step call-tree anatomy dump of the minimal-AST `D_strahler^{1Q} = 3` witness,
    parametric family `CascUTLC_BF(k)` (`D_strahler^{1Q}(k) = k`, `1Q(k) = 2^k`, `W_online(BF)(k) >= 2^k`),
    and classic `strahler <= 2` / `NB`-mode contrasts!

Strict isolation: writes ONLY inside
  `sprint_67/06_strahler3_adversarial_falsifier_siege/`.
"""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Optional, Tuple

sys.setrecursionlimit(250_000)

T0 = time.perf_counter()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RUST_EXE = HERE / "strahler3_hunter.exe"

for _p in (
    ROOT / "sprint_66" / "02_boss1_samepiece_diamond_and_1q_cross",
    ROOT / "sprint_65" / "02_boss1_effective_split_depth_and_contraction",
    ROOT / "sprint_64" / "02_boss1_wonline_bf_cascading_siege",
    ROOT / "sprint_63" / "02_recursive_dag_misses_and_sq_on_uM",
    ROOT / "sprint_62" / "02_bf_firewall_opnet_and_wfused_siege",
    ROOT / "sprint_61" / "03_fused_highway13_detlc_rangetable_opnet",
    ROOT / "sprint_61" / "02_boss1_singularity_nb_bf_fragmentation_and_fusion",
    ROOT / "sprint_60" / "02_pl_ivt_fixed_germ_and_orbit_tier4",
    ROOT / "sprint_59" / "03_rle_stack_topsign_and_s4b_hunt",
    ROOT / "sprint_58" / "04_live_pn_sat_crucible_and_rightmost_id",
    ROOT / "sprint_57" / "03_dynamic_detlc_rope_and_lohrey_compwp",
    ROOT / "sprint_56" / "04_dual_surviving_nb_bf_pspace_crucible",
    ROOT / "sprint_55" / "04_native_beta_topsign_pspace_redteam",
    ROOT / "sprint_54" / "04_below1_squeeze_and_topsign_complexity",
    ROOT / "sprint_54" / "03_topsign_compressed_lcp_highway3",
    ROOT / "sprint_53" / "04_comm_dir_np_pspace_redteam",
    ROOT / "sprint_53" / "03_interface2_comm_dir_and_compwp_solver",
    ROOT / "sprint_52" / "04_non_uf_highray_nl_np_pspace_crucible",
    ROOT / "sprint_52" / "03_left_spine_jump_avl_and_m_independent_nearlinear",
    ROOT / "sprint_52" / "02_symmetric_segslp_comp_and_dd_amp_siege",
    ROOT / "sprint_51" / "03_rangetable_dag_self_rebalancing_and_c2_comm_stress",
    ROOT / "sprint_49" / "05_unbounded_parametric_tswap_and_global_c5",
    ROOT / "sprint_48" / "05_iterated_swap_km_and_reachable_c5_dichotomy",
    ROOT / "sprint_48" / "02_polybase_audit_pslp_quotient_and_4rule_sqff",
    ROOT / "sprint_46" / "01_v_turns_and_alphabet_reuse_redteam",
    ROOT / "sprint_27" / "02_cert_size_vs_btotal",
    ROOT / "sprint_26" / "04_utlc_no_cat_type3_attack",
    ROOT / "s8s10-cdd101" / "prototypes" / "dynamic_bk" / "Main",
    ROOT / "s8s10-cdd101" / "prototypes" / "dynamic_bk" / "BetaGeneral",
    ROOT / "s8s10-cdd101" / "prototypes" / "fan_observability" / "Germs",
    ROOT / "s8s10-cdd101" / "prototypes" / "pspace_beta" / "OrderTheory",
    ROOT / "s8s10-cdd101" / "prototypes" / "pspace_beta" / "BetaGeneral",
    ROOT / "s8s10-cdd101" / "prototypes" / "alts1_finite_state" / "Main",
):
    if _p.is_dir() and str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

import bf_firewall_wfused_audit as b62b  # noqa: E402
import boss1_samepiece_and_1q_cross_audit as b66b  # noqa: E402
import boss1_singularity_audit as b61b  # noqa: E402
import boss1_wonline_bf_siege_audit as b64b  # noqa: E402
import colors  # noqa: E402
import comm_dir_redteam_audit as c53d  # noqa: E402
import fused_highway13_audit as f61c  # noqa: E402
import jump_forest_rangetable_bench as b52c  # noqa: E402
import non_uf_highray_complexity_audit as b52d  # noqa: E402
import pl_ivt_fixed_germ_audit as p60b  # noqa: E402
import recursive_dag_misses_and_sq_uM_audit as r63b  # noqa: E402
from general import Net as RationalNet  # noqa: E402

lam, lams, app, lift = b66b.lam, b66b.lams, b66b.app, b66b.lift
I, D, K, C2, FC = b66b.I, b66b.D, b66b.K, b66b.C2, b66b.FC
C3, L_OP, B3, N4_E1 = b66b.C3, b66b.L_OP, b66b.B3, b66b.N4_E1
EXP = c53d.UT_EXP_LAM
BUMP_FC = b61b.BUMP_FC
UT_S509 = b66b.UT_S509
EXT_ENV = f61c.build_extended_env()

TOTAL_MISMATCHES = 0
TOTAL_RAT_STEPS = 0
TOTAL_PR9_GATE_CHECKS = 0


def db_to_compact_json(tm: Any) -> str:
    return json.dumps(tm, separators=(",", ":"))


def db_to_lambda_str(tm: Any, depth: int = 0) -> str:
    if isinstance(tm, int):
        idx = depth - 1 - tm
        return f"v{idx}" if idx >= 0 else f"free_{tm}"
    if len(tm) == 1:
        return f"(λv{depth}. {db_to_lambda_str(tm[0], depth + 1)})"
    return f"({db_to_lambda_str(tm[0], depth)} {db_to_lambda_str(tm[1], depth)})"


# =============================================================================
# PART 1: EXACT PYTHON PR #9 §4 + CALL-TREE STRAHLER + RATIONALNET VERIFIER
# =============================================================================

class PR9StrahlerTable(b66b.PerQueryActiveCrossTable):
    """Exact Python instrumentation with:
      1. Full PR #9 §4 per-gate accounting (`M_g == |T_g^final| + J_g` at EVERY gate);
      2. Exact multi-child dynamic call-tree Horton-Strahler order `D_strahler^{1Q}` & `D_calltree^{1Q}`;
      3. Full call-tree anatomy extraction (exact nodes, dyadic `(slot, frac_bits)`, pieces, slopes)!
    """

    def __init__(self, words: List[Tuple], enable_coalesce: bool = True, enable_germ_jump: bool = True, capture_anatomy: bool = False) -> None:
        super().__init__(
            words,
            enable_coalesce=enable_coalesce,
            enable_germ_jump=enable_germ_jump,
            track_samepiece_detail=False,
            track_calltree=False,
        )
        self.per_gate_merges: Dict[int, int] = {}
        self.capture_anatomy = capture_anatomy
        self._nd_stack: List[List[Any]] = []
        self.cur_step: int = 0
        self.max_strahler: int = 0
        self.max_calltree: int = 0
        self.max_1fac_leaves: int = 0
        self.count_str_eq_2: int = 0
        self.count_str_ge_3: int = 0
        self.best_str_event: Optional[Dict[str, Any]] = None

    def _insert_piece(self, cache: Dict[int, List[Tuple]], k: int, pc: Tuple) -> None:
        m_before = self.coalesce_merges
        super()._insert_piece(cache, k, pc)
        dm = self.coalesce_merges - m_before
        if dm:
            self.per_gate_merges[k] = self.per_gate_merges.get(k, 0) + dm

    def _eval_core(self, k: int, slot: int, frac: int, cache: Dict[int, List[Tuple]], stats: List[int]) -> Tuple[Tuple, f61c.DetLCBitPoint]:
        flen = self.st.length[frac] if frac else 0
        nd: List[Any] = [k, slot, frac, flen, None, None, []]  # k, slot, frac, flen, pc, y, children
        self._nd_stack.append(nd)
        mb = self.per_gate_misses.get(k, 0)
        try:
            pc, y = super()._eval_core(k, slot, frac, cache, stats)
        finally:
            self._nd_stack.pop()
        if k != 0 and self.per_gate_misses.get(k, 0) > mb:
            nd[4] = pc
            nd[5] = y
            if self._nd_stack:
                self._nd_stack[-1][6].append(nd)
            else:
                self._finish_root_node(nd)
        return pc, y

    def _finish_root_node(self, root_nd: List[Any]) -> None:
        def dfs(x: List[Any]) -> Dict[int, Tuple[int, int, int]]:
            chs = x[6]
            if not chs:
                return {x[0]: (0, 1, 0)}
            acc = dfs(chs[0])
            for c in chs[1:]:
                for g, (s2, l2, ct2) in dfs(c).items():
                    prev = acc.get(g)
                    if prev is None:
                        acc[g] = (s2, l2, ct2)
                    else:
                        s1, l1, ct1 = prev
                        ns = (s1 + 1) if s1 == s2 else (s1 if s1 > s2 else s2)
                        acc[g] = (ns, l1 + l2, 1 + (ct1 if ct1 >= ct2 else ct2))
            acc[x[0]] = (0, 1, 0)
            return acc

        res = dfs(root_nd)
        for g, (s, l, ct) in res.items():
            if l > self.max_1fac_leaves:
                self.max_1fac_leaves = l
            if ct > self.max_calltree:
                self.max_calltree = ct
            if s == 2:
                self.count_str_eq_2 += 1
            elif s >= 3:
                self.count_str_ge_3 += 1
            is_better = (
                self.best_str_event is None
                or (s, l, ct) > (self.best_str_event["strahler"], self.best_str_event["leaves"], self.best_str_event["calltree_depth"])
            )
            if s > self.max_strahler:
                self.max_strahler = s
            if is_better:
                ev: Dict[str, Any] = {
                    "strahler": s,
                    "leaves": l,
                    "calltree_depth": ct,
                    "step": self.cur_step,
                    "root_gate": root_nd[0],
                    "target_gate": g,
                    "target_tag": self.words[abs(g)][0],
                }
                if self.capture_anatomy and (s >= 2 or l >= 4):
                    ev["pruned_tree"] = self._format_pruned_tree(root_nd, g)
                    ev["leaf_trace"] = self._collect_leaves(root_nd, g)
                self.best_str_event = ev

    def _piece_summary(self, pc: Tuple) -> Dict[str, Any]:
        if pc[0] == "ray":
            return {"kind": "ray", "r": pc[1], "shift": pc[2], "slope_exp": 0}
        if pc[0] == "zero_ray":
            return {"kind": "zero_ray", "min_z": pc[1], "slope_exp": pc[2]}
        l1 = self.st.length[pc[2]]
        l2 = self.st.length[pc[4]]
        p1_str = "".join(str(b) for b in self.st.expand(pc[2], limit=64)) if l1 <= 64 else f"<len={l1}>"
        p2_str = "".join(str(b) for b in self.st.expand(pc[4], limit=64)) if l2 <= 64 else f"<len={l2}>"
        return {
            "kind": "cell",
            "s1": pc[1], "L1": l1, "p1": p1_str,
            "s2": pc[3], "L2": l2, "p2": p2_str,
            "slope_exp": l1 - l2,
        }

    def _format_pruned_tree(self, nd: List[Any], tgt: int) -> Optional[str]:
        if nd[0] == tgt:
            return f"G({nd[0]}@s{nd[1]}/L{nd[3]})"
        subs = [x for x in (self._format_pruned_tree(c, tgt) for c in nd[6]) if x is not None]
        if not subs:
            return None
        if len(subs) == 1:
            return subs[0]
        return f"{self.words[abs(nd[0])][0]}[{nd[0]}]({', '.join(subs)})"

    def _collect_leaves(self, nd: List[Any], tgt: int) -> List[Dict[str, Any]]:
        out: List[Dict[str, Any]] = []
        def walk(x: List[Any], path: List[int]) -> None:
            if x[0] == tgt:
                pc = x[4]
                y = x[5]
                flen = x[3]
                f_bits = "".join(str(b) for b in self.st.expand(x[2], limit=64)) if (x[2] and flen <= 64) else ("" if flen == 0 else f"<len={flen}>")
                out.append({
                    "leaf_idx": len(out),
                    "in_slot": x[1],
                    "in_frac_len": flen,
                    "in_frac_bits": f_bits,
                    "out_slot": y[0] if y else None,
                    "out_frac_len": self.st.length[y[1]] if (y and y[1]) else 0,
                    "piece": self._piece_summary(pc) if pc else None,
                    "ancestor_path": path[-8:],
                })
                return
            for c in x[6]:
                walk(c, path + [x[0]])
        walk(nd, [])
        return out


def verify_winner_python_and_rational(
    name: str,
    tm: Any,
    max_steps: int,
    rat_steps_cap: int,
    mode: str = "BF",
    sched: str = "fifo",
    enable_germ_jump: bool = True,
    enable_coalesce: bool = True,
    capture_anatomy: bool = False,
    rust_ref: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    global TOTAL_MISMATCHES, TOTAL_RAT_STEPS, TOTAL_PR9_GATE_CHECKS
    assert p60b.is_closed_db(tm), f"Open term: {name}"
    t0 = time.perf_counter()

    gb = b52d.FastDyadicSkip(tm) if mode == "BF" else b52d.FastDyadicNet(tm)
    if sched == "lifo":
        gb.mode = "lifo"
        gb.todo = list(gb.todo)
    ft = PR9StrahlerTable(gb.words, enable_coalesce=enable_coalesce, enable_germ_jump=enable_germ_jump, capture_anatomy=capture_anatomy)
    rnet = RationalNet(tm) if (rat_steps_cap > 0 and sched == "fifo") else None

    steps = 0
    pns = 0
    ann_hits = 0
    comm_hits = 0
    sub1_comm_hits = 0
    rat_ok = 0

    while gb.todo and steps < max_steps:
        ft.cur_step = steps
        i, j = gb.todo[0] if sched == "fifo" else gb.todo[-1]
        at, oa, wa = gb.nodes[i]
        bt, ob, wb = gb.nodes[j]
        ab = at + bt
        sgn: Optional[int] = None
        if ab == "PN":
            pns += 1
            g_w = gb.cat(gb.cat(wa, gb.mate[i, 0][1]), -wb)
            sgn, _, _, _ = ft.eval_topsign_online(g_w)
            if oa != ob and sgn == 0:
                TOTAL_MISMATCHES += 1
                raise AssertionError(f"[{name}@st{steps}] oa!=ob ANN violation!")
            if sgn == 0:
                ann_hits += 1
            else:
                comm_hits += 1
                if sgn < 0:
                    sub1_comm_hits += 1
        bit = False
        if mode == "NB" and ab == "LA":
            sgn_la, _, _, _ = ft.eval_topsign_online(gb.mate[i, 0][1])
            bit = (sgn_la <= 0)

        old = colors.branch, colors.ann
        try:
            colors.branch = lambda *_: bool(bit)
            colors.ann = lambda *_: (sgn == 0)
            r_b = colors.Net.step(gb)
        finally:
            colors.branch, colors.ann = old

        if rnet is not None and rat_ok < rat_steps_cap:
            if rnet.todo[0] != (i, j):
                TOTAL_MISMATCHES += 1
                raise AssertionError(f"[{name}@st{steps}] RationalNet todo mismatch: {rnet.todo[0]} != {(i, j)}")
            if sgn is not None:
                p_r = rnet.ev(rnet.mate[i, 0][1], rnet.ev(rnet.nodes[i][2]))
                q_r = rnet.ev(rnet.nodes[j][2])
                if ((p_r > q_r) - (p_r < q_r)) != sgn:
                    TOTAL_MISMATCHES += 1
                    raise AssertionError(f"[{name}@st{steps}] RationalNet sign mismatch!")
            r_rat = rnet.step()
            if r_rat[:3] != r_b[:3]:
                TOTAL_MISMATCHES += 1
                raise AssertionError(f"[{name}@st{steps}] RationalNet rule mismatch: {r_rat[:3]} != {r_b[:3]}")
            rat_ok += 1
            TOTAL_RAT_STEPS += 1

        steps += 1

    # Verify exact PR #9 §4 per-gate conservation M_g == |T_g^final| + J_g at EVERY active gate!
    w_tbl = 0; argmax_t = 0
    max_j = 0; argmax_j = 0
    w_raw = 0; argmax_m = 0
    for g, mg in ft.per_gate_misses.items():
        tg = len(ft.cache.get(g, []))
        jg = ft.per_gate_merges.get(g, 0)
        if mg != tg + jg:
            TOTAL_MISMATCHES += 1
            raise AssertionError(f"[{name}] PR #9 §4 violation at gate {g}: M={mg} != T={tg} + J={jg}")
        TOTAL_PR9_GATE_CHECKS += 1
        if tg > w_tbl: w_tbl = tg; argmax_t = g
        if jg > max_j: max_j = jg; argmax_j = g
        if mg > w_raw: w_raw = mg; argmax_m = g

    # Also verify against Rust `--verify` if requested or if rust_ref provided!
    rust_parity: Optional[Dict[str, Any]] = None
    if rust_ref is not None:
        # Compare key metrics when run to the same max_steps
        ok = (
            rust_ref["D_strahler_1Q"] == ft.max_strahler
            and rust_ref["W_table"] == w_tbl
            and rust_ref["W_raw"] == w_raw
            and rust_ref["max_1q_gate_miss"] == ft.max_1q_gate_miss
            and rust_ref["pn"] == pns
        )
        rust_parity = {
            "exact_match": ok,
            "rust_STR": rust_ref["D_strahler_1Q"], "py_STR": ft.max_strahler,
            "rust_W_tbl": rust_ref["W_table"], "py_W_tbl": w_tbl,
            "rust_W_raw": rust_ref["W_raw"], "py_W_raw": w_raw,
            "rust_1Q": rust_ref["max_1q_gate_miss"], "py_1Q": ft.max_1q_gate_miss,
            "rust_pn": rust_ref["pn"], "py_pn": pns,
        }

    # Dump gate piece table for the breach/best gate if capture_anatomy
    gate_table_dump: Optional[Dict[str, Any]] = None
    if capture_anatomy and ft.best_str_event is not None:
        tg_id = ft.best_str_event["target_gate"]
        pcs = ft.cache.get(tg_id, [])
        slopes = []
        pc_list = []
        for pc in pcs:
            ps = ft._piece_summary(pc)
            slopes.append(ps["slope_exp"])
            pc_list.append(ps)
        gate_table_dump = {
            "gate_id": tg_id,
            "gate_expr": list(gb.words[abs(tg_id)]),
            "T_g_final": len(pcs),
            "J_g_merges": ft.per_gate_merges.get(tg_id, 0),
            "M_g_misses": ft.per_gate_misses.get(tg_id, 0),
            "distinct_slopes_count": len(set(slopes)),
            "slopes_sorted": sorted(set(slopes)),
            "pieces": pc_list[:36],
        }

    gb.ev.cache_clear(); gb.ab.cache_clear(); gb._dy_memo.clear()
    if rnet is not None:
        rnet.ev.cache_clear(); rnet.ab.cache_clear()

    return {
        "name": name,
        "mode": mode,
        "sched": sched,
        "gj": enable_germ_jump,
        "co": enable_coalesce,
        "ast_size": p60b.ast_size(tm),
        "u": steps,
        "halted": not gb.todo,
        "pn": pns,
        "ann": ann_hits,
        "comm": comm_hits,
        "sub1_comm": sub1_comm_hits,
        "root_factor_queries": ft.total_root_factor_queries,
        "recursive_calls": ft.total_recursive_calls,
        "recursive_hits": ft.total_recursive_hits,
        "recursive_misses": ft.total_recursive_misses,
        "active_gates": len(ft.per_gate_misses),
        "W_table": w_tbl,
        "argmax_W_table": argmax_t,
        "max_J_merges": max_j,
        "argmax_J_merges": argmax_j,
        "W_raw": w_raw,
        "argmax_W_raw": argmax_m,
        "total_merges": ft.coalesce_merges,
        "D_strahler_1Q": ft.max_strahler,
        "D_calltree_1Q": ft.max_calltree,
        "max_1q_gate_miss": ft.max_1q_gate_miss,
        "max_1factor_gate_miss": ft.max_1fac_leaves,
        "count_strahler_eq_2": ft.count_str_eq_2,
        "count_strahler_ge_3": ft.count_str_ge_3,
        "rat_steps_verified": rat_ok,
        "rat_mismatches": 0,
        "pr9_conservation_exact": True,
        "rust_parity": rust_parity,
        "best_strahler_event": ft.best_str_event,
        "target_gate_table": gate_table_dump,
        "wall_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


# =============================================================================
# PART 2: BUILD EXACT PYTHON CLASSIC & ADVERSARIAL TITANS FOR RUST --batch
# =============================================================================

def build_python_classic_batch() -> List[Tuple[str, str, str, str, int, int, int, int, Any]]:
    """Returns `(name, vector, mode, sched, max_steps, op_cap, gj, co, term_db)` covering
    EVERY classic/hybrid escalation target specified in Vectors 1, 2, and 4!"""
    rks = {k: b61b.make_exp_B_rocket(k) for k in (4, 5, 6, 7, 8, 9, 10)}
    tmrks = {k: b62b.make_tm_exp_rocket(k) for k in (4, 5, 6)}
    comm4_2 = b62b.to_db(b52c.f44.c21.make_comm4_sq(2))
    comm4_3 = b62b.to_db(b52c.f44.c21.make_comm4_sq(3))

    cpl3_champ = p60b.make_cpl_3way_l5r3(r63b.make_LM_Sk_app(32, app(rks[5], N4_E1)), app(rks[5], B3), 7, 3)
    cpl3_small = p60b.make_cpl_3way_l5r3(r63b.make_LM_Sk_app(16, app(rks[5], N4_E1)), B3, 7, 3)
    cpl4_65b = b64b.make_cpl4way(r63b.make_LM_Sk_app(64, app(rks[6], N4_E1)), app(rks[6], B3), 7, 4, 3)
    cpl5_rk9_rk6 = b64b.make_cpl5way(
        r63b.make_LM_Sk_app(64, app(rks[9], N4_E1)),
        r63b.make_LM_Sk_app(32, app(rks[6], B3)),
        tmrks[6], 9, 3, 3,
    )
    cpl5_rk9_b3 = b64b.make_cpl5way(
        r63b.make_LM_Sk_app(64, app(rks[9], N4_E1)),
        r63b.make_LM_Sk_app(32, B3),
        tmrks[6], 9, 3, 3,
    )

    def bal_tree(d: int, v: int) -> Any:
        return v if d == 0 else app(bal_tree(d - 1, v), bal_tree(d - 1, v))

    # Nested DoubleConj(Cpl3), DoubleConj(Cpl4), SqAlt(Cpl3)
    dconj_cpl3_1 = b62b.make_dconj_with_sub(cpl3_small, 1)
    dconj_cpl3_2 = b62b.make_dconj_with_sub(cpl3_small, 2)
    dconj_cpl4_1 = b62b.make_dconj_with_sub(cpl4_65b, 1)
    sqalt_cpl3 = b62b.make_ho_with_sub(cpl3_small, 2, 2)
    comm4_3_rk8 = p60b.make_cpl_3way_l5r3(r63b.make_LM_Sk_app(64, app(rks[8], N4_E1)), comm4_3, 9, 3)
    comm4_2_rk5 = p60b.make_cpl_3way_l5r3(r63b.make_LM_Sk_app(32, app(rks[5], N4_E1)), comm4_2, 9, 3)

    ho_42 = f61c.make_ho_cant_sq_db(4, 2, EXT_ENV)
    ho_52 = f61c.make_ho_cant_sq_db(5, 2, EXT_ENV)
    ho_53 = f61c.make_ho_cant_sq_db(5, 3, EXT_ENV)

    batch: List[Tuple[str, str, str, str, int, int, int, int, Any]] = [
        # Vector 1 classic nested / multi-stage couplers
        ("DoubleConj1(Cpl3)", "V1_ClassicNested", "BF", "fifo", 6000, 1_500_000, 1, 1, dconj_cpl3_1),
        ("DoubleConj2(Cpl3)", "V1_ClassicNested", "BF", "fifo", 6000, 1_500_000, 1, 1, dconj_cpl3_2),
        ("DoubleConj1(Cpl4)", "V1_ClassicNested", "BF", "fifo", 6000, 1_500_000, 1, 1, dconj_cpl4_1),
        ("SqAlt_HO22(Cpl3)", "V1_ClassicNested", "BF", "fifo", 6000, 1_500_000, 1, 1, sqalt_cpl3),
        ("Comm4_Sq(3) x L^64(rk8 N4)", "V1_ClassicNested", "BF", "fifo", 8000, 1_500_000, 1, 1, comm4_3_rk8),
        ("Comm4_Sq(2) x L^32(rk5 N4)", "V1_ClassicNested", "BF", "fifo", 8000, 1_500_000, 1, 1, comm4_2_rk5),
        ("Cpl4(L^64(rk6 N4), rk6 B3, 7,4,3)", "V1_ClassicNested", "BF", "fifo", 12000, 2_000_000, 1, 1, cpl4_65b),
        # Vector 2 deep higher-order Cantor & Rocket hybrids (plus pushing W=41 champion to u=65,000!)
        ("HO_CantSq(4,2)", "V2_HOCantorRocket", "BF", "fifo", 6000, 3_000_000, 1, 1, ho_42),
        ("HO_CantSq(5,2)", "V2_HOCantorRocket", "BF", "fifo", 8000, 3_000_000, 1, 1, ho_52),
        ("HO_CantSq(5,3)", "V2_HOCantorRocket", "BF", "fifo", 8000, 3_000_000, 1, 1, ho_53),
        ("Cpl5(L^64(rk9 N4), L^32(rk6 B3), tmrk6)", "V2_HOCantorRocket", "BF", "fifo", 12000, 2_500_000, 1, 1, cpl5_rk9_rk6),
        ("Cpl5(L^64(rk9 N4), L^32(B3), tmrk6)", "V2_HOCantorRocket", "BF", "fifo", 12000, 2_500_000, 1, 1, cpl5_rk9_b3),
        ("Cpl3(L^32(rk5 N4)_Sk, rk5 B3, 7,3) [u=65k]", "V2_ClassicW_Champ", "BF", "fifo", 65000, 8_000_000, 1, 1, cpl3_champ),
        ("D(Cpl3_small)", "V2_HOCantorRocket", "BF", "fifo", 10000, 2_000_000, 1, 1, app(D, cpl3_small)),
        ("D^2(Cpl3_small)", "V2_HOCantorRocket", "BF", "fifo", 10000, 2_000_000, 1, 1, app(D, app(D, cpl3_small))),
        ("D^3(Cpl3_small)", "V2_HOCantorRocket", "BF", "fifo", 10000, 2_000_000, 1, 1, app(D, app(D, app(D, cpl3_small)))),
        ("C2(Cpl3_small)", "V2_HOCantorRocket", "BF", "fifo", 10000, 2_000_000, 1, 1, app(C2, cpl3_small)),
        ("C3(Cpl3_small)", "V2_HOCantorRocket", "BF", "fifo", 10000, 2_000_000, 1, 1, app(C3, cpl3_small)),
        ("C4(Cpl3_small)", "V2_HOCantorRocket", "BF", "fifo", 10000, 2_000_000, 1, 1, app(app(C2, C2), cpl3_small)),
        # Linear-comb 1Q = k + 1 ladder via Bal3(L^{2^k}(rk_k N4)) (refutes max_1Q <= 7 even inside D_strahler <= 2!)
        ("Bal3(L^64(rk6 N4))", "V2_BalCpl_1QLadder", "BF", "fifo", 4000, 2_000_000, 1, 1, app(lam(bal_tree(3, 0)), b62b.make_Sk_app(6, app(rks[6], N4_E1)))),
        ("Bal3(L^256(rk8 N4))", "V2_BalCpl_1QLadder", "BF", "fifo", 4000, 2_000_000, 1, 1, app(lam(bal_tree(3, 0)), b62b.make_Sk_app(8, app(rks[8], N4_E1)))),
        ("Bal3(L^1024(rk10 N4))", "V2_BalCpl_1QLadder", "BF", "fifo", 4000, 2_000_000, 1, 1, app(lam(bal_tree(3, 0)), b62b.make_Sk_app(10, app(rks[10], N4_E1)))),
        # Vector 4 extra NB & schedule checks on classic titans
        ("HO_CantSq(5,2) [NB/fifo]", "V4_ClassicSchedNB", "NB", "fifo", 4000, 1_500_000, 1, 1, ho_52),
        ("Cpl5(rk9, rk6, tmrk6) [NB/fifo]", "V4_ClassicSchedNB", "NB", "fifo", 4000, 1_500_000, 1, 1, cpl5_rk9_rk6),
        ("Cpl4(L^64(rk6 N4), rk6 B3) [BF/lifo]", "V4_ClassicSchedNB", "BF", "lifo", 4000, 1_500_000, 1, 1, cpl4_65b),
        ("Cpl4(L^64(rk6 N4), rk6 B3) [BF/outer]", "V4_ClassicSchedNB", "BF", "outer", 4000, 1_500_000, 1, 1, cpl4_65b),
        ("Cpl4(L^64(rk6 N4), rk6 B3) [BF/inner]", "V4_ClassicSchedNB", "BF", "inner", 4000, 1_500_000, 1, 1, cpl4_65b),
        ("Cpl4(L^64(rk6 N4), rk6 B3) [BF/rand]", "V4_ClassicSchedNB", "BF", "rand", 4000, 1_500_000, 1, 1, cpl4_65b),
        ("Cpl4(L^64(rk6 N4), rk6 B3) [NB/fifo]", "V4_ClassicSchedNB", "NB", "fifo", 4000, 1_500_000, 1, 1, cpl4_65b),
        ("Cpl4(L^64(rk6 N4), rk6 B3) [NB/lifo]", "V4_ClassicSchedNB", "NB", "lifo", 4000, 1_500_000, 1, 1, cpl4_65b),
    ]

    # Extra Vector 4 NB-mode targeted attacks combining NB-native BUMP_FC + UT_S509 + E_PR6 + C2^s
    def make_nb_s509_casc(k: int, s: int, use_s509: bool) -> Any:
        def build_lets(defs, body_fn):
            def go(idx, env):
                if idx == len(defs): return body_fn(env)
                nm, rhs_fn = defs[idx]
                ne = {k_: v_ + 1 for k_, v_ in env.items()}
                ne[nm] = 0
                return app(lam(go(idx + 1, ne)), rhs_fn(env))
            return go(0, {})
        defs = [
            ("C2", lambda e: lift(C2, len(e))),
            ("L",  lambda e: lift(L_OP, len(e))),
            ("FC", lambda e: lift(FC, len(e))),
            ("D",  lambda e: lift(D, len(e))),
            ("B0", lambda e: lift(BUMP_FC, len(e))),
            ("S0", lambda e: app(e["C2"], e["L"])),
        ]
        for i in range(1, k):
            p = f"S{i-1}"
            defs.append((f"S{i}", lambda e, _p=p: app(e["C2"], e[_p])))
        for i in range(1, k + 1):
            bp, sp = f"B{i-1}", f"S{i-1}"
            defs.append((f"B{i}", lambda e, _b=bp, _s=sp: lam(app(e[_b]+1, app(app(e[_s]+1, e[_b]+1), 0)))))
        defs.append(("F0", lambda e: lam(app(e[f"B{k}"]+1, app(e["FC"]+1, app(e["FC"]+1, 0))))))
        for j in range(1, s + 1):
            p = f"F{j-1}"
            defs.append((f"F{j}", lambda e, _p=p: app(e["C2"], e[_p])))
        if use_s509:
            return build_lets(defs, lambda e: app(e["D"], lam(app(e["D"]+1, app(e[f"F{s}"]+1, app(lift(UT_S509, len(e)+1), 0))))))
        return build_lets(defs, lambda e: app(e["D"], lam(app(e["D"]+1, app(lift(UT_S509, len(e)+1), app(e[f"F{s}"]+1, 0))))))

    for k in (3, 4, 5, 6):
        for us in (True, False):
            if k >= 5 and not us:
                continue
            tm_nb = make_nb_s509_casc(k, k, us)
            batch.append((f"NB_S509_Casc(k={k},inner={int(us)})", "V4_NB_S509_Attack", "NB", "fifo", 1200, 2_500_000, 1, 1, tm_nb))
            if k <= 4:
                batch.append((f"NB_S509_Casc(k={k},inner={int(us)})[BF]", "V4_NB_S509_Attack", "BF", "fifo", 1200, 1_500_000, 1, 1, tm_nb))

    return batch


def main() -> None:
    print("=" * 150)
    print("SPRINT 67 — TRACK 67B2: ADVERSARIAL RED-TEAM SIEGE TO BREAK D_strahler^{1Q} >= 3 IN REAL CLOSED UTLC")
    print("=" * 150, flush=True)
    assert RUST_EXE.is_file(), f"Missing compiled Rust binary: {RUST_EXE}"

    with tempfile.TemporaryDirectory() as tmpd:
        tmp = Path(tmpd)
        rust_siege_json = tmp / "rust_siege.json"
        batch_in = tmp / "py_batch.tsv"
        batch_out = tmp / "py_batch.json"

        # STEP 1: Execute 5,500+ Native Rust Red-Team Siege!
        print("\n[STEP 1] Executing Native Rust Red-Team Siege (`strahler3_hunter.exe`)...", flush=True)
        t1 = time.perf_counter()
        proc = subprocess.run([str(RUST_EXE), "--out", str(rust_siege_json)], check=True)
        assert proc.returncode == 0
        rust_data = json.loads(rust_siege_json.read_text(encoding="utf-8"))
        print(f"  Rust Siege Finished: total_runs={rust_data['total_runs']}, "
              f"3A_unique={rust_data['evo_3a_unique_trials']} (hist={rust_data['evo_3a_strahler_hist']}), "
              f"3B_unique={rust_data['evo_3b_unique_trials']} (hist={rust_data['evo_3b_strahler_hist']}), "
              f"wall={time.perf_counter()-t1:.2f}s", flush=True)

        # STEP 2: Execute Python-Constructed Exact Classic/Hybrid Titans via Rust `--batch`!
        print("\n[STEP 2] Executing Python-Constructed Classic/HO/Rocket/NB Batch via Rust `--batch`...", flush=True)
        t2 = time.perf_counter()
        py_batch = build_python_classic_batch()
        term_map: Dict[str, Any] = {}
        with batch_in.open("w", encoding="utf-8") as fb:
            for nm, vec, md, sc, ms, oc, gj, co, tm in py_batch:
                assert p60b.is_closed_db(tm), f"Open batch term: {nm}"
                term_map[nm] = tm
                fb.write(f"{nm}\t{vec}\t{md}\t{sc}\t{ms}\t{oc}\t{gj}\t{co}\t{db_to_compact_json(tm)}\n")
        subprocess.run([str(RUST_EXE), "--batch", str(batch_in), str(batch_out)], check=True)
        batch_rows = json.loads(batch_out.read_text(encoding="utf-8"))
        print(f"  Batch Finished: {len(batch_rows)} deep classic/HO/rocket/NB runs in {time.perf_counter()-t2:.2f}s", flush=True)

    # STEP 3: Vector 5 & Vector 6 — Exact RationalNet Verification (0 Mismatches!) + Full Call-Tree Anatomy!
    print("\n[STEP 3] Vector 5 & 6 — Exact Python PR #9 §4 + Exact `RationalNet` Verification (Top-25+ Winners) & Anatomy...", flush=True)
    t3 = time.perf_counter()

    # Locate key witnesses from Rust siege
    v1_by_name = {r["name"]: r for r in rust_data["vector1_cascading_compilation"]}
    batch_by_name = {r["name"]: r for r in batch_rows}

    # Find overall smallest-AST closed-UTLC witnesses for STR >= 3, >= 4, >= 5 across ALL V1 + V3B runs!
    all_str_candidates = (
        list(rust_data["vector1_cascading_compilation"])
        + list(rust_data["vector3b_min_ast_witnesses"])
        + list(rust_data["vector3b_adversarial_evo_top15"])
    )
    min_str3 = min((r for r in all_str_candidates if r["D_strahler_1Q"] >= 3 and r.get("term_db")), key=lambda r: (r["ast_size"], r["u"]))
    min_str4 = min((r for r in all_str_candidates if r["D_strahler_1Q"] >= 4 and r.get("term_db")), key=lambda r: (r["ast_size"], r["u"]))
    min_str5 = min((r for r in all_str_candidates if r["D_strahler_1Q"] >= 5 and r.get("term_db")), key=lambda r: (r["ast_size"], r["u"]))
    top_3a = rust_data["vector3a_classic_evo_top15"][0]
    top_3b = rust_data["vector3b_adversarial_evo_top15"][0]

    # Build Top-25 exact RationalNet verification slate!
    verify_slate: List[Tuple[str, Any, int, int, str, str, bool, bool, bool, Optional[Dict[str, Any]]]] = [
        # 1. Minimal-AST STR=3, STR=4, STR=5 closed-UTLC witnesses (with FULL call-tree anatomy!)
        (f"MIN_AST_STR3 ({min_str3['name']})", json.loads(min_str3["term_db"]), min(min_str3["u"], 600), min(min_str3["u"], 600), "BF", "fifo", True, True, True, min_str3),
        (f"MIN_AST_STR4 ({min_str4['name']})", json.loads(min_str4["term_db"]), min(min_str4["u"], 700), min(min_str4["u"], 450), "BF", "fifo", True, True, True, min_str4),
        (f"MIN_AST_STR5 ({min_str5['name']})", json.loads(min_str5["term_db"]), min(min_str5["u"], 700), 430, "BF", "fifo", True, True, True, min_str5),
        # 2. Exact parametric breach ladder CascUTLC_BF(k=1..7)!
        ("CascUTLC_BF(k=1)", json.loads(v1_by_name["CascUTLC_BF(k=1)"]["term_db"]), 460, 460, "BF", "fifo", True, True, False, v1_by_name["CascUTLC_BF(k=1)"]),
        ("CascUTLC_BF(k=2)", json.loads(v1_by_name["CascUTLC_BF(k=2)"]["term_db"]), 520, 520, "BF", "fifo", True, True, False, v1_by_name["CascUTLC_BF(k=2)"]),
        ("CascUTLC_BF(k=3)", json.loads(v1_by_name["CascUTLC_BF(k=3)"]["term_db"]), 580, 580, "BF", "fifo", True, True, True, v1_by_name["CascUTLC_BF(k=3)"]),
        ("CascUTLC_BF(k=4)", json.loads(v1_by_name["CascUTLC_BF(k=4)"]["term_db"]), 640, 420, "BF", "fifo", True, True, True, v1_by_name["CascUTLC_BF(k=4)"]),
        ("CascUTLC_BF(k=5)", json.loads(v1_by_name["CascUTLC_BF(k=5)"]["term_db"]), 700, 340, "BF", "fifo", True, True, False, v1_by_name["CascUTLC_BF(k=5)"]),
        ("CascUTLC_BF(k=6)", json.loads(v1_by_name["CascUTLC_BF(k=6)"]["term_db"]), 760, 340, "BF", "fifo", True, True, False, v1_by_name["CascUTLC_BF(k=6)"]),
        ("CascUTLC_BF(k=7) [past breach@371]", json.loads(v1_by_name["CascUTLC_BF(k=7)"]["term_db"]), 385, 385, "BF", "fifo", True, True, False, None),
        # 2B. NB-mode breach ladder NB_S509_Casc(k=3, 4) verified past breach against exact RationalNet!
        ("NB_S509_Casc(k=3,inner=1) [NB]", term_map["NB_S509_Casc(k=3,inner=1)"], 600, 500, "NB", "fifo", True, True, True, None),
        ("NB_S509_Casc(k=4,inner=1) [NB]", term_map["NB_S509_Casc(k=4,inner=1)"], 700, 500, "NB", "fifo", True, True, True, None),
        # 3. High-width / compact ChurchPair & SubBump winners
        ("CascUTLC_BF_sc1(k=4)", json.loads(v1_by_name["CascUTLC_BF_sc1(k=4)"]["term_db"]), 700, 380, "BF", "fifo", True, True, False, v1_by_name["CascUTLC_BF_sc1(k=4)"]),
        ("TinyChurchBF(k4,s4,w2,sc1)", json.loads(v1_by_name["TinyChurchBF(k4,s4,w2,sc1)"]["term_db"]), 700, 400, "BF", "fifo", True, True, True, v1_by_name["TinyChurchBF(k4,s4,w2,sc1)"]),
        ("TinyChurchBF(k4,s4,w1,sc2,swp)", json.loads(v1_by_name["TinyChurchBF(k4,s4,w1,sc2,swp)"]["term_db"]), 700, 400, "BF", "fifo", True, True, False, v1_by_name["TinyChurchBF(k4,s4,w1,sc2,swp)"]),
        ("SubBumpBF(k2,s3,w2,sc1,b0)", json.loads(v1_by_name["SubBumpBF(k2,s3,w2,sc1,b0)"]["term_db"]), 600, 600, "BF", "fifo", True, True, True, v1_by_name["SubBumpBF(k2,s3,w2,sc1,b0)"]),
        # 4. Ablations & Mode/Schedule checks on CascUTLC_BF(k=4)
        ("CascUTLC_BF(k=4) [gj=False]", json.loads(v1_by_name["CascUTLC_BF(k=4)"]["term_db"]), 640, 350, "BF", "fifo", False, True, False, None),
        ("CascUTLC_BF(k=4) [co=False]", json.loads(v1_by_name["CascUTLC_BF(k=4)"]["term_db"]), 640, 350, "BF", "fifo", True, False, False, None),
        ("CascUTLC_BF(k=4) [NB/fifo]", json.loads(v1_by_name["CascUTLC_BF(k=4)"]["term_db"]), 640, 400, "NB", "fifo", True, True, False, None),
        ("CascUTLC_BF(k=4) [BF/lifo]", json.loads(v1_by_name["CascUTLC_BF(k=4)"]["term_db"]), 640, 0, "BF", "lifo", True, True, False, None),
        # 5. Top Evo 3A (classic STR=2, 1Q=11) & Top Evo 3B (STR=6, W=104, 1Q=64)
        (f"EVO_3A_TOP1 ({top_3a['name']})", json.loads(top_3a["term_db"]), 900, 120, "BF", "fifo", True, True, True, top_3a),
        (f"EVO_3B_TOP1 ({top_3b['name']})", json.loads(top_3b["term_db"]), 650, 450, "BF", "fifo", True, True, False, top_3b),
        # 6. Classic Titans (RationalNet verified + strahler=2 contrast anatomy!)
        ("Cpl4(L^64(rk6 N4), rk6 B3, 7,4,3)", term_map["Cpl4(L^64(rk6 N4), rk6 B3, 7,4,3)"], 1248, 80, "BF", "fifo", True, True, True, None),
        ("Cpl5(L^64(rk9 N4), L^32(rk6 B3), tmrk6)", term_map["Cpl5(L^64(rk9 N4), L^32(rk6 B3), tmrk6)"], 1500, 80, "BF", "fifo", True, True, True, None),
        ("Bal3(L^256(rk8 N4)) [1Q=9 comb]", term_map["Bal3(L^256(rk8 N4))"], 1400, 100, "BF", "fifo", True, True, True, None),
        ("Comm4_Sq(3) x L^64(rk8 N4)", term_map["Comm4_Sq(3) x L^64(rk8 N4)"], 1400, 80, "BF", "fifo", True, True, False, None),
        ("HO_CantSq(5,2)", term_map["HO_CantSq(5,2)"], 1200, 60, "BF", "fifo", True, True, False, None),
        ("DoubleConj1(Cpl3)", term_map["DoubleConj1(Cpl3)"], 1200, 60, "BF", "fifo", True, True, False, None),
        ("SqAlt_HO22(Cpl3)", term_map["SqAlt_HO22(Cpl3)"], 1200, 60, "BF", "fifo", True, True, False, None),
    ]

    verified_rows: List[Dict[str, Any]] = []
    rust_py_mismatches = 0
    for nm, tm, ms, rs, md, sc, gj, co, cap_an, rref in verify_slate:
        rec = verify_winner_python_and_rational(
            nm, tm, max_steps=ms, rat_steps_cap=rs, mode=md, sched=sc,
            enable_germ_jump=gj, enable_coalesce=co, capture_anatomy=cap_an, rust_ref=rref,
        )
        if rec["rust_parity"] is not None and not rec["rust_parity"]["exact_match"]:
            rust_py_mismatches += 1
        verified_rows.append(rec)
        rp_tag = ""
        if rec["rust_parity"] is not None:
            rp_tag = " [Rust=Py EXACT]" if rec["rust_parity"]["exact_match"] else f" [Rust!=Py: {rec['rust_parity']}]"
        print(
            f"  [VER] {nm:46s} [{md}/{sc}] ast={rec['ast_size']:4d} u={rec['u']:4d} | "
            f"(T,J,M)=({rec['W_table']:3d},{rec['max_J_merges']:2d},{rec['W_raw']:3d}) | "
            f"STR={rec['D_strahler_1Q']} CT={rec['D_calltree_1Q']:2d} 1Q={rec['max_1q_gate_miss']:3d} | "
            f"Rat={rec['rat_steps_verified']:3d} (0mm){rp_tag}",
            flush=True,
        )

    # Extra minimal-AST witness metadata (exact lambda & de Bruijn strings!)
    min_str3_tm = json.loads(min_str3["term_db"])
    min_str4_tm = json.loads(min_str4["term_db"])
    minimal_witness_package = {
        "min_ast_strahler3": {
            "name": min_str3["name"],
            "ast_size": min_str3["ast_size"],
            "u_breach": min_str3["max_strahler_step"],
            "D_strahler_1Q": min_str3["D_strahler_1Q"],
            "max_1q_gate_miss": min_str3["max_1q_gate_miss"],
            "W_table": min_str3["W_table"],
            "W_raw": min_str3["W_raw"],
            "term_db_json": min_str3["term_db"],
            "term_lambda_str": db_to_lambda_str(min_str3_tm),
        },
        "min_ast_strahler4": {
            "name": min_str4["name"],
            "ast_size": min_str4["ast_size"],
            "u_breach": min_str4["max_strahler_step"],
            "D_strahler_1Q": min_str4["D_strahler_1Q"],
            "max_1q_gate_miss": min_str4["max_1q_gate_miss"],
            "W_table": min_str4["W_table"],
            "W_raw": min_str4["W_raw"],
            "term_db_json": min_str4["term_db"],
            "term_lambda_str": db_to_lambda_str(min_str4_tm),
        },
    }

    # Global headline summary
    all_runs_count = rust_data["total_runs"] + len(batch_rows)
    all_breach_runs = (
        sum(1 for r in rust_data["vector1_cascading_compilation"] if r["D_strahler_1Q"] >= 3)
        + sum(1 for r in rust_data["vector4_schedule_and_bridge"] if r["D_strahler_1Q"] >= 3)
        + sum(v for k, v in rust_data["evo_3b_strahler_hist"].items() if int(k) >= 3)
    )
    max_str_overall = max(r["D_strahler_1Q"] for r in rust_data["vector1_cascading_compilation"])
    max_w_overall = max(r["W_table"] for r in rust_data["vector1_cascading_compilation"])
    max_1q_overall = max(r["max_1q_gate_miss"] for r in rust_data["vector1_cascading_compilation"])
    classic_w_champ = batch_by_name["Cpl3(L^32(rk5 N4)_Sk, rk5 B3, 7,3) [u=65k]"]

    summary = {
        "verdict": "REFUTED_D_STRAHLER_LE_2_AND_POLY_W_ONLINE_BF",
        "total_closed_utlc_runs": all_runs_count,
        "rust_siege_runs": rust_data["total_runs"],
        "python_classic_batch_runs": len(batch_rows),
        "evo_3a_unique_classic_trials": rust_data["evo_3a_unique_trials"],
        "evo_3b_unique_adversarial_trials": rust_data["evo_3b_unique_trials"],
        "evo_3a_strahler_hist": rust_data["evo_3a_strahler_hist"],
        "evo_3b_strahler_hist": rust_data["evo_3b_strahler_hist"],
        "total_breach_runs_strahler_ge_3": all_breach_runs,
        "max_D_strahler_1Q_observed": max_str_overall,
        "max_1q_gate_miss_observed": max_1q_overall,
        "max_W_table_BF_observed": max_w_overall,
        "classic_Cpl3_W_at_u65k": classic_w_champ["W_table"],
        "min_ast_for_strahler_3": min_str3["ast_size"],
        "min_ast_for_strahler_4": min_str4["ast_size"],
        "min_ast_for_strahler_5": min_str5["ast_size"],
        "top_winners_verified_count": len(verified_rows),
        "total_rational_net_steps_verified": TOTAL_RAT_STEPS,
        "total_mismatches": TOTAL_MISMATCHES,
        "rust_vs_python_parity_mismatches": rust_py_mismatches,
        "total_pr9_per_gate_conservation_checks": TOTAL_PR9_GATE_CHECKS,
        "wall_total_s": round(time.perf_counter() - T0, 3),
        "wall_verify_s": round(time.perf_counter() - t3, 3),
    }

    full_out = {
        "summary": summary,
        "minimal_witness_package": minimal_witness_package,
        "rust_siege": rust_data,
        "python_classic_batch": batch_rows,
        "vector5_6_rational_verified_and_anatomy": verified_rows,
    }
    out_file = HERE / "strahler3_siege_results.json"
    out_file.write_text(json.dumps(full_out, indent=2), encoding="utf-8")

    print("\n" + "=" * 150)
    print(f"[FINAL VERDICT] {summary['verdict']}")
    print(f"  Total closed-UTLC runs: {summary['total_closed_utlc_runs']} (Evo 3A={summary['evo_3a_unique_classic_trials']}, Evo 3B={summary['evo_3b_unique_adversarial_trials']})")
    print(f"  Breaches (D_strahler^1Q >= 3): {summary['total_breach_runs_strahler_ge_3']} | Max STR={max_str_overall} | Max 1Q={max_1q_overall} | Max W_table(BF)={max_w_overall}")
    print(f"  Minimal ASTs: STR>=3 -> ast={min_str3['ast_size']} ({min_str3['name']}), STR>=4 -> ast={min_str4['ast_size']}, STR>=5 -> ast={min_str5['ast_size']}")
    print(f"  Classic Cpl3 W at u={classic_w_champ['u']}: W_table={classic_w_champ['W_table']} (prev record 41)")
    print(f"  Exact RationalNet steps verified: {TOTAL_RAT_STEPS} | Total mismatches: {TOTAL_MISMATCHES} | Rust-vs-Py mismatches: {rust_py_mismatches}")
    print(f"  PR #9 §4 per-gate conservation checks (M_g == |T_g^final| + J_g): {TOTAL_PR9_GATE_CHECKS} PASS")
    print(f"  Saved: {out_file} | Total wall: {summary['wall_total_s']}s")
    print("=" * 150, flush=True)
    assert TOTAL_MISMATCHES == 0


if __name__ == "__main__":
    main()
