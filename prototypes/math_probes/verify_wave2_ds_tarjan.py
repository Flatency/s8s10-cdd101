"""
Wave 2 Track B Verification & Benchmark Suite
=============================================
1. Cross-Coordinate Causal Copy-Tax (`dc == 0`: `allAPP` vs `allLAPP` vs `F01` wire).
2. Davenport-Schinzel Alternation Order `s` across UTLC (`SRT`, `dist_k`, `unsafe_LS_btree_v1`,
   `SqAltF0F1`, `Comm4_Sq`, `Depth4SqAlt`, `L_C2^6_lifo` in `LS10` and `AG98 Proto52`) vs `BFLW QBF(n)`.
3. `TarjanLS10Net` (`WordRLEBitOps` + `TarjanFPlusEval` Weighted LINK-EVAL Path Compression +
   Pure-F+ Z-Node Trie + Single-Leaf Fast-Cache):
   - Semantic equivalence parity tests (`0` mismatches vs `LS10FusedNet`),
   - `unsafe_LS_btree_v1(k=8..40)` (`Proto 6.1` vs `LS10` vs `TarjanLS10Net`, `dag_avl=True/False`),
   - `dist_k(k=0..8)`,
   - Adversarial Unbalanced Shared `Cat` Skip+Branch Spine DAG (`D=32..512`).
"""

import os
import sys
import json
import math
import time
import random
sys.setrecursionlimit(10000)
from bisect import bisect_right
from collections import defaultdict
from typing import Any, Dict, List, Optional, Tuple

sys.path.insert(0, r"d:\Documents\Google Gemini\Bookkeeping Research\research_baselines")
sys.path.insert(0, r"d:\Documents\Google Gemini\Bookkeeping Research\sprint_13\01_proto51_guarded_and_redteam")
sys.path.insert(0, r"d:\Documents\Google Gemini\Bookkeeping Research\sprint_14\01_proto6_gc_safe_rope")
sys.path.insert(0, r"d:\Documents\Google Gemini\Bookkeeping Research\sprint_15\01_proto61_frozen_ref")
sys.path.insert(0, r"d:\Documents\Google Gemini\Bookkeeping Research\sprint_15\02_conjecture_d3b_brank")
sys.path.insert(0, r"d:\Documents\Google Gemini\Bookkeeping Research\sprint_16\03_pure_fplus_10tag_jez_fusion")
sys.path.insert(0, r"d:\Documents\Google Gemini\Bookkeeping Research\sprint_16\04_game_semantics_d3b_proof")
sys.path.insert(0, r"d:\Documents\Google Gemini\Bookkeeping Research\sprint_17\03_f2bound_d3b_proof")
sys.path.insert(0, r"d:\Documents\Google Gemini\Bookkeeping Research\sprint_18\03_math_essence_f01_commutator")

from lambda_term import App, Lam, Term, Var, church, is_closed, parse
from run_proto6_suite import (
    make_M_m,
    make_dist_k,
    make_sq_alt_f0f1,
    make_unsafe_ls_btree_v1,
)
from proto61_s8s10 import Proto61Net
from dissect_brank3_and_single_eval import ProvenanceProto52Net
from ls10_fused_proto import (
    BIT_EMPTY,
    BIT_0 as LS_BIT_0,
    BIT_1 as LS_BIT_1,
    LS10FusedNet,
    LSDyadicPoint,
    LSRopeEval,
    LSSafeRope,
    LSSafeRopeOps,
    LocalBitOps,
    ROPE_ID,
)
from part1a_realworld_and_uni_towers import REALWORLD_BLC, blc_to_term
from part1_pure_fplus_f2_audit import make_comm4_sq, make_depth4_sqalt, make_evo_cubic_chain
from part2_pure_fplus_dissection_and_proofs import build_bflw_pure_fplus_rope
from ls_cold_auditor import InstrumentedLS10Net, LSColdBinaryTrieAuditor, ls_trie_skeleton_stats
from test_f01_jackpot import ID_GADGETS


# =============================================================================
# 1. Exact Davenport-Schinzel Alternation Metrics & Auditor
# =============================================================================

def _alt_two_lists(pa: List[int], pb: List[int]) -> int:
    def sim(start_a: bool) -> int:
        cnt = 0
        cur = -1
        turn_a = start_a
        ia = ib = 0
        la, lb = len(pa), len(pb)
        while True:
            if turn_a:
                ia = ia if cnt == 0 else bisect_right(pa, cur, ia, la)
                if ia >= la:
                    break
                cur = pa[ia]
                ia += 1
            else:
                ib = ib if cnt == 0 else bisect_right(pb, cur, ib, lb)
                if ib >= lb:
                    break
                cur = pb[ib]
                ib += 1
            cnt += 1
            turn_a = not turn_a
        return cnt

    return max(sim(True), sim(False))


def ds_alt_metrics(seq: List[Any]) -> Dict[str, int]:
    """Exact longest alternating (A, B, A, B, ...) subsequence length L_alt
    and minimum DS order s = max(0, L_alt - 1) (avoids alternating seq of len s + 2).
    """
    if not seq:
        return {"rle_len": 0, "distinct": 0, "max_alt_len": 0, "ds_order_s": 0}
    rle: List[Any] = []
    for x in seq:
        if not rle or rle[-1] != x:
            rle.append(x)
    pos: Dict[Any, List[int]] = defaultdict(list)
    for idx, x in enumerate(rle):
        pos[x].append(idx)
    if len(pos) <= 1:
        return {"rle_len": len(rle), "distinct": len(pos), "max_alt_len": 1, "ds_order_s": 0}

    items = sorted(pos.items(), key=lambda kv: len(kv[1]), reverse=True)
    best_L = 2
    k = len(items)
    for i in range(k):
        _, pa = items[i]
        ca = len(pa)
        if 2 * ca + 1 <= best_L:
            break
        for j in range(i + 1, k):
            _, pb = items[j]
            cb = len(pb)
            upper = 2 * cb + (1 if ca > cb else 0)
            if upper <= best_L:
                break
            L = _alt_two_lists(pa, pb)
            if L > best_L:
                best_L = L

    return {
        "rle_len": len(rle),
        "distinct": k,
        "max_alt_len": best_L,
        "ds_order_s": max(0, best_L - 1),
    }


def _bit_int_len(bits_to_str, nd: Any) -> Tuple[int, int]:
    s = bits_to_str(nd)
    return (int(s, 2), len(s)) if s else (0, 0)


def exact_affine_label(bits_to_str, pop_nd: Any, s_out: int, push_nd: Any) -> Tuple[int, int, int, int]:
    """Canonical (s_out, log2_slope = d - q, offset_num, offset_den) for y = 2^(d-q)*x + num/den."""
    pv, d = _bit_int_len(bits_to_str, pop_nd)
    qv, q = _bit_int_len(bits_to_str, push_nd)
    num = (qv << d) - (pv << q)
    if num == 0:
        return (s_out, d - q, 0, 1)
    den = 1 << (d + q)
    g = math.gcd(abs(num), den)
    return (s_out, d - q, num // g, den // g)


def collect_trie_leaves_l2r(root: Optional[list]) -> List[Tuple[str, int, Any, Any]]:
    out: List[Tuple[str, int, Any, Any]] = []
    if root is None:
        return out

    def walk(nd: list, skel: str) -> None:
        if nd[0] == "L":
            out.append((skel, nd[2], nd[3], nd[4]))
            return
        if nd[2] is not None:
            walk(nd[2], skel + "0")
        if nd[3] is not None:
            walk(nd[3], skel + "1")

    walk(root, "")
    return out


class DSAuditLSEval(LSColdBinaryTrieAuditor):
    """Persistent trie auditor recording per-key temporal leaf/regime sequences."""

    def __init__(self, bits: LocalBitOps) -> None:
        super().__init__(bits, record_provenance=False)
        self.key_time_leaves: Dict[Tuple[int, bool, int], List[int]] = defaultdict(list)
        self.key_time_regimes: Dict[Tuple[int, bool, int], List[Tuple[int, int]]] = defaultdict(list)
        self.leaf_pop_ids: Dict[Tuple[int, bool, int], Dict[Any, int]] = defaultdict(dict)

    def _get_leaf_id(self, key: Tuple[int, bool, int], pop_nd: Any) -> int:
        mp = self.leaf_pop_ids[key]
        lid = mp.get(pop_nd)
        if lid is None:
            lid = len(mp)
            mp[pop_nd] = lid
        return lid

    def _trie_lookup(self, key: Tuple[int, bool, int], stk: Any):
        res = super()._trie_lookup(key, stk)
        if res is not None:
            s_out, push, full_pop, _ = res
            self.key_time_leaves[key].append(self._get_leaf_id(key, full_pop))
            self.key_time_regimes[key].append((s_out, full_pop.length - push.length))
        return res

    def _trie_insert(self, key: Tuple[int, bool, int], full_pop: Any, s_out: int, push: Any) -> None:
        super()._trie_insert(key, full_pop, s_out, push)
        self.key_time_leaves[key].append(self._get_leaf_id(key, full_pop))
        self.key_time_regimes[key].append((s_out, full_pop.length - push.length))


def summarize_ds_from_auditor(aud: DSAuditLSEval, max_l2r_keys: int = 200) -> Dict[str, Any]:
    s_sum = aud.audit_summary(verify_equivariance=False)
    max_t_leaf_L = max_t_leaf_s = 0
    max_t_reg_L = max_t_reg_s = 0
    max_l2r_reg_L = max_l2r_reg_s = 0
    max_l2r_line_L = max_l2r_line_s = 0

    for _, seq in aud.key_time_leaves.items():
        if len(seq) >= 2:
            m = ds_alt_metrics(seq)
            max_t_leaf_L = max(max_t_leaf_L, m["max_alt_len"])
            max_t_leaf_s = max(max_t_leaf_s, m["ds_order_s"])

    for _, seq in aud.key_time_regimes.items():
        if len(seq) >= 2:
            m = ds_alt_metrics(seq)
            max_t_reg_L = max(max_t_reg_L, m["max_alt_len"])
            max_t_reg_s = max(max_t_reg_s, m["ds_order_s"])

    multi_keys = [k for k, r in aud.trie_roots.items() if r is not None and r[0] == "B"]
    for k in multi_keys[:max_l2r_keys]:
        leaves = collect_trie_leaves_l2r(aud.trie_roots[k])
        reg_seq = [(s_out, fp.length - push.length) for _, s_out, push, fp in leaves]
        m1 = ds_alt_metrics(reg_seq)
        max_l2r_reg_L = max(max_l2r_reg_L, m1["max_alt_len"])
        max_l2r_reg_s = max(max_l2r_reg_s, m1["ds_order_s"])
        if len(leaves) <= 160:
            line_seq = [exact_affine_label(aud.bits.to_str, fp, s_out, push) for _, s_out, push, fp in leaves]
            m2 = ds_alt_metrics(line_seq)
            max_l2r_line_L = max(max_l2r_line_L, m2["max_alt_len"])
            max_l2r_line_s = max(max_l2r_line_s, m2["ds_order_s"])

    return {
        "cold_B_rank": s_sum["cold_B_rank"],
        "K_cold": s_sum["K_cold"],
        "F2_bound": s_sum["F2_bound"],
        "E2_bound": s_sum["E2_bound"],
        "max_skel_alt": s_sum["max_skel_alt"],
        "t_leaf_s": max_t_leaf_s,
        "t_leaf_L": max_t_leaf_L,
        "t_reg_s": max_t_reg_s,
        "t_reg_L": max_t_reg_L,
        "l2r_reg_s": max_l2r_reg_s,
        "l2r_reg_L": max_l2r_reg_L,
        "l2r_line_s": max_l2r_line_s,
        "l2r_line_L": max_l2r_line_L,
        "total_calls": aud.total_calls,
    }


def run_ls10_ds_audit(
    term: Term,
    schedule: str = "fifo",
    enable_fast_path: bool = True,
    max_steps: int = 15000,
    max_wall_s: float = 4.0,
) -> Dict[str, Any]:
    net = LS10FusedNet(
        enable_fast_path=enable_fast_path,
        enable_dag_safe_avl=True,
        enable_jez_tier2=False,
        cache_k=0,
    )
    net.compile_term(term, placement="allAPP", root_demand="nfrc")
    aud = DSAuditLSEval(net.bits)
    orig_eval = net._eval

    def hooked(rope: LSSafeRope, pt: LSDyadicPoint) -> LSDyadicPoint:
        res = orig_eval(rope, pt)
        aud.eval_point(rope, pt)
        return res

    net._eval = hooked  # type: ignore[method-assign]
    st = net.run(schedule=schedule, max_steps=max_steps, measure_heap=False, max_wall_s=max_wall_s)
    ds = summarize_ds_from_auditor(aud)
    ds.update({
        "u": st.u_commits,
        "dc": st.dup_comm,
        "halted": st.halted,
        "sub_unit_dup": bool(net.has_sub_unit_dup),
    })
    return ds


# =============================================================================
# 2. Exact WordRLEBitOps + TarjanFPlusEval (Weighted LINK-EVAL Path Compression)
# =============================================================================

MASK64 = (1 << 64) - 1
POLY_B = 1315423911


def _poly_pow_sum(k: int) -> Tuple[int, int]:
    if k <= 0:
        return 1, 0
    p = POLY_B & MASK64
    s = 1
    res_p = 1
    res_s = 0
    rem = k
    while rem:
        if rem & 1:
            res_s = (res_s * p + s) & MASK64
            res_p = (res_p * p) & MASK64
        s = (s * p + s) & MASK64
        p = (p * p) & MASK64
        rem >>= 1
    return res_p, res_s


_POW_SMALL: List[Tuple[int, int]] = [_poly_pow_sum(i) for i in range(65)]
_BYTE_H: List[int] = [0] * 256
for _bv in range(256):
    _h = 0
    for _bi in range(7, -1, -1):
        _d = 2 if ((_bv >> _bi) & 1) else 1
        _h = (_h * POLY_B + _d) & MASK64
    _BYTE_H[_bv] = _h


def _hash_word(val: int, length: int) -> int:
    h = 0
    full_bytes = length // 8
    top_bits = length % 8
    if top_bits > 0:
        top_val = val >> (full_bytes * 8)
        for _bi in range(top_bits - 1, -1, -1):
            d = 2 if ((top_val >> _bi) & 1) else 1
            h = (h * POLY_B + d) & MASK64
    for bi in range(full_bytes - 1, -1, -1):
        b = (val >> (bi * 8)) & 0xFF
        h = (h * _POW_SMALL[8][0] + _BYTE_H[b]) & MASK64
    return h


class WRBitNode:
    __slots__ = (
        "kind",       # "w" (1<=len<=64), "z" (0^len, len>64), "o" (1^len, len>64), "c" (concat)
        "length",
        "height",
        "lead_zeros",
        "trail_zeros",
        "trail_ones",
        "val",
        "left",
        "right",
        "hash64",
    )

    def __init__(
        self,
        kind: str,
        length: int,
        height: int,
        lead_zeros: int,
        trail_zeros: int,
        trail_ones: int,
        val: int,
        left: Optional["WRBitNode"],
        right: Optional["WRBitNode"],
        hash64: int,
    ) -> None:
        self.kind = kind
        self.length = length
        self.height = height
        self.lead_zeros = lead_zeros
        self.trail_zeros = trail_zeros
        self.trail_ones = trail_ones
        self.val = val
        self.left = left
        self.right = right
        self.hash64 = hash64


def _make_word(val: int, length: int) -> WRBitNode:
    assert 1 <= length <= 64
    mask = (1 << length) - 1
    val &= mask
    lz = length - val.bit_length()
    tz = length if val == 0 else ((val & -val).bit_length() - 1)
    inv = (~val) & mask
    to = length if inv == 0 else ((inv & -inv).bit_length() - 1)
    return WRBitNode("w", length, 1, lz, tz, to, val, None, None, _hash_word(val, length))


WR_BIT_0 = _make_word(0, 1)
WR_BIT_1 = _make_word(1, 1)


class WordRLEBitOps:
    """Word64 + Coalesced UniformRun AVL BitOps with honest Word-RAM op accounting."""

    def __init__(self) -> None:
        self.BIT_0 = WR_BIT_0
        self.BIT_1 = WR_BIT_1
        self.ops = 0
        self.allocated = 0
        self.eq_det_calls = 0
        self.lcp_calls = 0
        self.jez_eq_upgrades = 0
        self.jez_lcp_upgrades = 0
        self.jez_ops = 0
        self._pow_cache: Dict[int, Tuple[int, int]] = {}
        self._zeros_cache: Dict[int, WRBitNode] = {}
        self._ones_cache: Dict[int, WRBitNode] = {}
        self._eq_true_cache: Dict[Tuple[int, int], bool] = {}

    def _pow_sum(self, k: int) -> Tuple[int, int]:
        if k <= 64:
            return _POW_SMALL[k]
        res = self._pow_cache.get(k)
        if res is None:
            res = _poly_pow_sum(k)
            self._pow_cache[k] = res
        return res

    def _norm(self, nd: Any) -> Any:
        if nd is BIT_EMPTY or nd.length == 0:
            return BIT_EMPTY
        if nd is LS_BIT_0:
            return WR_BIT_0
        if nd is LS_BIT_1:
            return WR_BIT_1
        return nd

    def _mk_word(self, val: int, length: int) -> WRBitNode:
        self.ops += 1
        self.allocated += 1
        if length == 1:
            return WR_BIT_1 if (val & 1) else WR_BIT_0
        return _make_word(val, length)

    def mk_zeros(self, k: int) -> Any:
        self.ops += 1
        if k <= 0:
            return BIT_EMPTY
        if k == 1:
            return WR_BIT_0
        if k <= 64:
            self.allocated += 1
            return _make_word(0, k)
        nd = self._zeros_cache.get(k)
        if nd is None:
            _, s = self._pow_sum(k)
            nd = WRBitNode("z", k, 1, k, k, 0, 0, None, None, s & MASK64)
            self._zeros_cache[k] = nd
            self.allocated += 1
        return nd

    def mk_ones(self, k: int) -> Any:
        self.ops += 1
        if k <= 0:
            return BIT_EMPTY
        if k == 1:
            return WR_BIT_1
        if k <= 64:
            self.allocated += 1
            return _make_word((1 << k) - 1, k)
        nd = self._ones_cache.get(k)
        if nd is None:
            _, s = self._pow_sum(k)
            nd = WRBitNode("o", k, 1, 0, 0, k, 1, None, None, (2 * s) & MASK64)
            self._ones_cache[k] = nd
            self.allocated += 1
        return nd

    def _join_raw(self, a: WRBitNode, b: WRBitNode) -> WRBitNode:
        self.ops += 1
        self.allocated += 1
        la, lb = a.length, b.length
        nlz = a.lead_zeros + b.lead_zeros if a.lead_zeros == la else a.lead_zeros
        ntz = b.trail_zeros + a.trail_zeros if b.trail_zeros == lb else b.trail_zeros
        nto = a.trail_ones + b.trail_ones if b.trail_ones == lb else b.trail_ones
        bp, _ = self._pow_sum(lb)
        nh = (a.hash64 * bp + b.hash64) & MASK64
        h = (a.height if a.height > b.height else b.height) + 1
        return WRBitNode("c", la + lb, h, nlz, ntz, nto, 0, a, b, nh)

    def _cat_avl(self, a: Any, b: Any) -> Any:
        a = self._norm(a)
        b = self._norm(b)
        if a is BIT_EMPTY:
            return b
        if b is BIT_EMPTY:
            return a
        if a.length + b.length <= 64 and a.kind == "w" and b.kind == "w":
            return self._mk_word((a.val << b.length) | b.val, a.length + b.length)
        if a.lead_zeros == a.length and b.lead_zeros == b.length:
            return self.mk_zeros(a.length + b.length)
        if a.trail_ones == a.length and b.trail_ones == b.length:
            return self.mk_ones(a.length + b.length)

        ha, hb = a.height, b.height
        if abs(ha - hb) <= 1:
            return self._join_raw(a, b)
        if ha > hb + 1:
            al, ar = a.left, a.right
            assert al is not None and ar is not None
            if al.height >= ar.height:
                return self._cat_avl(al, self._cat_avl(ar, b))
            arl, arr = ar.left, ar.right
            assert arl is not None and arr is not None
            return self._cat_avl(self._cat_avl(al, arl), self._cat_avl(arr, b))
        bl, br = b.left, b.right
        assert bl is not None and br is not None
        if br.height >= bl.height:
            return self._cat_avl(self._cat_avl(a, bl), br)
        bll, blr = bl.left, bl.right
        assert bll is not None and blr is not None
        return self._cat_avl(self._cat_avl(a, bll), self._cat_avl(blr, br))

    def cat(self, a: Any, b: Any) -> Any:
        self.ops += 1
        a = self._norm(a)
        b = self._norm(b)
        if a is BIT_EMPTY:
            return b
        if b is BIT_EMPTY:
            return a
        if a.length + b.length <= 64 and a.kind == "w" and b.kind == "w":
            return self._mk_word((a.val << b.length) | b.val, a.length + b.length)
        if a.lead_zeros == a.length and b.lead_zeros == b.length:
            return self.mk_zeros(a.length + b.length)
        if a.trail_ones == a.length and b.trail_ones == b.length:
            return self.mk_ones(a.length + b.length)
        if a.kind == "c" and b.kind != "c" and a.right is not None and a.right.kind != "c":
            ar = a.right
            if (
                (ar.lead_zeros == ar.length and b.lead_zeros == b.length)
                or (ar.trail_ones == ar.length and b.trail_ones == b.length)
                or (ar.kind == "w" and b.kind == "w" and ar.length + b.length <= 64)
            ):
                return self._cat_avl(a.left, self._cat_avl(ar, b))
        elif b.kind == "c" and a.kind != "c" and b.left is not None and b.left.kind != "c":
            bl = b.left
            if (
                (a.lead_zeros == a.length and bl.lead_zeros == bl.length)
                or (a.trail_ones == a.length and bl.trail_ones == bl.length)
                or (a.kind == "w" and bl.kind == "w" and a.length + bl.length <= 64)
            ):
                return self._cat_avl(self._cat_avl(a, bl), b.right)
        return self._cat_avl(a, b)

    def take(self, a: Any, n: int) -> Any:
        self.ops += 1
        a = self._norm(a)
        if n <= 0 or a is BIT_EMPTY:
            return BIT_EMPTY
        if n >= a.length:
            return a
        k = a.kind
        if k == "w":
            return self._mk_word(a.val >> (a.length - n), n)
        if k == "z":
            return self.mk_zeros(n)
        if k == "o":
            return self.mk_ones(n)
        assert a.left is not None and a.right is not None
        ll = a.left.length
        if n <= ll:
            return self.take(a.left, n)
        return self.cat(a.left, self.take(a.right, n - ll))

    def drop(self, a: Any, n: int) -> Any:
        self.ops += 1
        a = self._norm(a)
        if n <= 0:
            return a
        if a is BIT_EMPTY or n >= a.length:
            return BIT_EMPTY
        k = a.kind
        if k == "w":
            rem = a.length - n
            return self._mk_word(a.val & ((1 << rem) - 1), rem)
        if k == "z":
            return self.mk_zeros(a.length - n)
        if k == "o":
            return self.mk_ones(a.length - n)
        assert a.left is not None and a.right is not None
        ll = a.left.length
        if n < ll:
            return self.cat(self.drop(a.left, n), a.right)
        return self.drop(a.right, n - ll)

    def strip_ones(self, a: Any) -> Any:
        self.ops += 1
        a = self._norm(a)
        if a is BIT_EMPTY:
            return BIT_EMPTY
        to = a.trail_ones
        if to == 0:
            return a
        if to >= a.length:
            return BIT_EMPTY
        return self.take(a, a.length - to)

    def starts_with(self, stk: Any, prefix: Any) -> bool:
        self.ops += 1
        stk = self._norm(stk)
        prefix = self._norm(prefix)
        plen = prefix.length
        if plen == 0:
            return True
        if stk is BIT_EMPTY or stk.length < plen:
            return False
        if stk is prefix:
            return True
        if prefix.lead_zeros == plen:
            return stk.lead_zeros >= plen
        if stk.kind == "w" and prefix.kind == "w":
            return (stk.val >> (stk.length - plen)) == prefix.val
        if plen == stk.length:
            return self.eq(stk, prefix)
        return self.eq(self.take(stk, plen), prefix)

    def matches_comp(self, stk: Any, pop_slp: Any) -> Tuple[bool, Any]:
        """Pure-F+ complemented (`stk · 1^∞`) match against `pop_slp`."""
        self.ops += 1
        stk = self._norm(stk)
        pop_slp = self._norm(pop_slp)
        pl = pop_slp.length
        if pl == 0:
            return True, stk
        sl = stk.length
        if sl >= pl:
            if pop_slp.lead_zeros == pl:
                if stk.lead_zeros >= pl:
                    return True, (BIT_EMPTY if sl == pl else self.drop(stk, pl))
                return False, BIT_EMPTY
            if stk.kind == "w" and pop_slp.kind == "w":
                if (stk.val >> (sl - pl)) == pop_slp.val:
                    rem_l = sl - pl
                    return True, (BIT_EMPTY if rem_l == 0 else self._mk_word(stk.val & ((1 << rem_l) - 1), rem_l))
                return False, BIT_EMPTY
            if stk.lead_zeros == pop_slp.lead_zeros and self.starts_with(stk, pop_slp):
                return True, (BIT_EMPTY if sl == pl else self.drop(stk, pl))
            return False, BIT_EMPTY
        if pop_slp.trail_ones >= pl - sl:
            if sl == 0:
                return True, BIT_EMPTY
            if stk.kind == "w" and pop_slp.kind == "w":
                if (pop_slp.val >> (pl - sl)) == stk.val:
                    return True, BIT_EMPTY
                return False, BIT_EMPTY
            if stk.lead_zeros == pop_slp.lead_zeros or stk.lead_zeros == sl:
                if self.starts_with(pop_slp, stk):
                    return True, BIT_EMPTY
        return False, BIT_EMPTY

    def lcp(self, a: Any, b: Any) -> int:
        self.lcp_calls += 1
        self.ops += 1
        a = self._norm(a)
        b = self._norm(b)
        if a is BIT_EMPTY or b is BIT_EMPTY:
            return 0
        ml = a.length if a.length < b.length else b.length
        if a is b:
            return ml
        if a.lead_zeros != b.lead_zeros:
            return a.lead_zeros if a.lead_zeros < b.lead_zeros else b.lead_zeros
        if a.kind == "w" and b.kind == "w":
            va = a.val >> (a.length - ml)
            vb = b.val >> (b.length - ml)
            x = va ^ vb
            return ml if x == 0 else ml - x.bit_length()
        if a.lead_zeros >= ml and b.lead_zeros >= ml:
            return ml
        sa: List[Tuple[WRBitNode, int]] = [(a, 0)]
        sb: List[Tuple[WRBitNode, int]] = [(b, 0)]
        matched = 0
        while matched < ml and sa and sb:
            na, oa = sa[-1]
            nb, ob = sb[-1]
            if na is nb and oa == ob:
                rem_n = na.length - oa
                self.ops += 1
                if rem_n >= ml - matched:
                    return ml
                matched += rem_n
                sa.pop()
                sb.pop()
                continue
            if na.kind == "c":
                sa.pop()
                self.ops += 1
                assert na.left is not None and na.right is not None
                ll = na.left.length
                if oa < ll:
                    sa.append((na.right, 0))
                    sa.append((na.left, oa))
                else:
                    sa.append((na.right, oa - ll))
                continue
            if nb.kind == "c":
                sb.pop()
                self.ops += 1
                assert nb.left is not None and nb.right is not None
                ll = nb.left.length
                if ob < ll:
                    sb.append((nb.right, 0))
                    sb.append((nb.left, ob))
                else:
                    sb.append((nb.right, ob - ll))
                continue
            ka, kb = na.kind, nb.kind
            ava, avb = na.length - oa, nb.length - ob
            step = ava if ava < avb else avb
            if matched + step > ml:
                step = ml - matched
            if (ka == "z" and kb == "z") or (ka == "o" and kb == "o"):
                self.ops += 1
                matched += step
            elif (ka == "z" and kb == "o") or (ka == "o" and kb == "z"):
                self.ops += 1
                return matched
            else:
                # At least one leaf is "w", so step <= 64 always!
                wa = ((na.val >> (ava - step)) & ((1 << step) - 1)) if ka == "w" else (0 if ka == "z" else ((1 << step) - 1))
                wb = ((nb.val >> (avb - step)) & ((1 << step) - 1)) if kb == "w" else (0 if kb == "z" else ((1 << step) - 1))
                self.ops += 1
                x = wa ^ wb
                if x != 0:
                    return matched + step - x.bit_length()
                matched += step
            oa += step
            ob += step
            if oa >= na.length:
                sa.pop()
            else:
                sa[-1] = (na, oa)
            if ob >= nb.length:
                sb.pop()
            else:
                sb[-1] = (nb, ob)
        return matched

    def eq(self, a: Any, b: Any) -> bool:
        self.ops += 1
        a = self._norm(a)
        b = self._norm(b)
        if a is b:
            return True
        if a is BIT_EMPTY or b is BIT_EMPTY:
            return False
        if (
            a.length != b.length
            or a.lead_zeros != b.lead_zeros
            or a.trail_ones != b.trail_ones
            or a.trail_zeros != b.trail_zeros
        ):
            return False
        if a.length <= 64 and a.kind == "w" and b.kind == "w":
            return a.val == b.val
        if a.hash64 != b.hash64:
            return False
        ia, ib = id(a), id(b)
        pair = (ia, ib) if ia < ib else (ib, ia)
        if pair in self._eq_true_cache:
            return True
        self.eq_det_calls += 1
        ok = self.lcp(a, b) == a.length
        if ok:
            if len(self._eq_true_cache) > 50_000:
                self._eq_true_cache.clear()
            self._eq_true_cache[pair] = True
        return ok

    def from_str(self, s: str) -> Any:
        if not s:
            return BIT_EMPTY
        res: Any = BIT_EMPTY
        n = len(s)
        i = 0
        while i < n:
            j = min(n, i + 64)
            chunk = s[i:j]
            if chunk == "0" * 64:
                k = j
                while k < n and s[k] == "0":
                    k += 1
                res = self.cat(res, self.mk_zeros(k - i))
                i = k
            elif chunk == "1" * 64:
                k = j
                while k < n and s[k] == "1":
                    k += 1
                res = self.cat(res, self.mk_ones(k - i))
                i = k
            else:
                res = self.cat(res, self._mk_word(int(chunk, 2), len(chunk)))
                i = j
        return res

    def to_str(self, a: Any) -> str:
        a = self._norm(a)
        if a is BIT_EMPTY or a.length == 0:
            return ""
        out: List[str] = []
        stk: List[WRBitNode] = [a]
        while stk:
            nd = stk.pop()
            if nd.kind == "w":
                out.append(format(nd.val, f"0{nd.length}b"))
            elif nd.kind == "z":
                out.append("0" * nd.length)
            elif nd.kind == "o":
                out.append("1" * nd.length)
            else:
                assert nd.right is not None and nd.left is not None
                stk.append(nd.right)
                stk.append(nd.left)
        return "".join(out)


class TarjanFPlusEval:
    """Tarjan Weighted LINK-EVAL Path-Compressed + Z-Node Patricia + WordRLE Evaluator.

    Unified Tarjan Path Compression handles BOTH:
      1. `rev` / `lift` structural chains (`_t_par`) + unconditional `0`-pop terminal collapse (`_uncond_term`),
      2. Unconditional `Cat`-skip chains on cache misses (`_skip_par`, preserving full O(1) Z-node trie
         caching on `key` so repeat hits take 1 op while new-branch misses bypass skipped spines in O(alpha)).
    """

    def __init__(self, bits: WordRLEBitOps, cache_k: int = 0) -> None:
        self.bits = bits
        self.cache_k = cache_k
        self.ops = 0
        self.total_evals = 0
        self.total_calls = 0
        self.total_hits = 0
        self.total_skips = 0
        self.total_splits = 0
        self.total_leaves = 0
        self.tarjan_compressions = 0
        self.tarjan_uncond_hits = 0
        self.simd_saved_ops = 0
        self.cache_evictions = 0
        self.max_single_eval_calls = 0
        self.max_single_eval_strict_ops = 0
        self.max_bit_len = 0
        self.max_pop_len = 0

        self._node_refs: Dict[int, LSSafeRope] = {}
        self._uncond_term: Dict[Tuple[int, bool, int], Tuple[int, Any]] = {}
        self._t_par: Dict[Tuple[int, bool, int], Tuple[Tuple[int, bool, int], int]] = {}
        self._skip_par: Dict[Tuple[int, bool, int], Tuple[Tuple[int, bool, int], int]] = {}
        self._single_leaf: Dict[Tuple[int, bool, int], Tuple[Any, int, Any]] = {}
        self._trie_roots: Dict[Tuple[int, bool, int], list] = {}

    def _rec_len(self, pop: Any, push: Any) -> None:
        if pop.length > self.max_pop_len:
            self.max_pop_len = pop.length
        if push.length > self.max_bit_len:
            self.max_bit_len = push.length

    def _trie_lookup(self, root: list, stk: Any) -> Optional[Tuple[int, Any, Any, Any]]:
        bits = self.bits
        node: Optional[list] = root
        cur = stk
        while node is not None:
            self.ops += 1
            e = node[1]
            if e.length:
                ok, cur = bits.matches_comp(cur, e)
                if not ok:
                    return None
            if node[0] == "L":
                return node[2], node[3], node[4], cur
            lz, zl = cur.lead_zeros, node[3]
            if zl is not None and lz >= zl[0]:
                return zl[1], zl[2], zl[3], bits.drop(cur, zl[0])
            nxt = node[2].get(lz)
            if nxt is None:
                return None
            cur = BIT_EMPTY if lz == cur.length else bits.drop(cur, lz + 1)
            node = nxt
        return None

    def _trie_insert(self, key: Tuple[int, bool, int], full_pop: Any, s_out: int, push: Any) -> None:
        bits = self.bits
        self._rec_len(full_pop, push)
        self.ops += 1
        if key not in self._trie_roots:
            sl = self._single_leaf.get(key)
            if sl is None:
                self._single_leaf[key] = (full_pop, s_out, push)
                self.total_leaves += 1
                return
            pop0, s0_out, push0 = sl
            if bits.eq(pop0, full_pop):
                self._single_leaf[key] = (full_pop, s_out, push)
                return
            del self._single_leaf[key]
            self._trie_roots[key] = ["L", pop0, s0_out, push0, pop0]

        node = self._trie_roots[key]
        parent = None
        pkey = -1
        rem = full_pop

        def put(val: list) -> None:
            if parent is None:
                self._trie_roots[key] = val
            else:
                parent[2][pkey] = val

        while True:
            self.ops += 1
            e = node[1]
            el = e.length
            lcp_len = 0 if el == 0 else bits.lcp(e, rem)
            if lcp_len < el:
                if lcp_len == rem.length:
                    return put(["L", rem, s_out, push, full_pop])
                self.total_leaves += 1
                self.total_splits += 1
                pref = bits.take(e, lcp_len)
                cut = lcp_len - pref.trail_zeros
                common = bits.take(pref, cut) if cut < lcp_len else pref
                old_suf = bits.drop(e, cut)
                new_suf = bits.drop(rem, cut)
                zmap: Dict[int, list] = {}
                zleaf = None
                oz, nz = old_suf.lead_zeros, new_suf.lead_zeros
                if oz == old_suf.length:
                    zleaf = (oz, node[2], node[3], node[4])
                else:
                    node[1] = bits.drop(old_suf, oz + 1)
                    zmap[oz] = node
                if nz == new_suf.length:
                    zleaf = (nz, s_out, push, full_pop)
                else:
                    zmap[nz] = ["L", bits.drop(new_suf, nz + 1), s_out, push, full_pop]
                return put(["Z", common, zmap, zleaf])
            if node[0] == "L":
                node[2], node[3], node[4] = s_out, push, full_pop
                return
            rem = bits.drop(rem, el)
            if rem is BIT_EMPTY or rem.length == 0:
                return put(["L", e, s_out, push, full_pop])
            lz = rem.lead_zeros
            if lz == rem.length:
                self.total_leaves += int(node[3] is None)
                node[3] = (lz, s_out, push, full_pop)
                return
            nxt = node[2].get(lz)
            rem = bits.drop(rem, lz + 1)
            if nxt is None:
                self.total_leaves += 1
                node[2][lz] = ["L", rem, s_out, push, full_pop]
                return
            parent, pkey, node = node, lz, nxt

    def _tarjan_find_table(
        self, table: Dict[Tuple[int, bool, int], Tuple[Tuple[int, bool, int], int]], key: Tuple[int, bool, int]
    ) -> Tuple[Tuple[int, bool, int], int]:
        if key not in table:
            return key, 0
        path: List[Tuple[Tuple[int, bool, int], int]] = []
        cur = key
        while cur in table:
            self.ops += 1
            nxt, add = table[cur]
            path.append((cur, add))
            cur = nxt
        root = cur
        acc = 0
        if len(path) >= 2:
            self.tarjan_compressions += len(path) - 1
        for k_i, add_i in reversed(path):
            acc += add_i
            if table[k_i][0] != root:
                self.ops += 1
                table[k_i] = (root, acc)
        return root, acc

    def _unwrap_link(self, node: LSSafeRope, rev: bool, s: int) -> Tuple[LSSafeRope, bool, int, int, bool]:
        key = (id(node), rev, s)
        self._node_refs[key[0]] = node
        if key in self._t_par:
            rk, ex = self._tarjan_find_table(self._t_par, key)
            return self._node_refs[rk[0]], rk[1], rk[2], ex, True

        cur_nd, cur_r, cur_s = node, rev, s
        chain: List[Tuple[Tuple[int, bool, int], int]] = []
        while True:
            ck = (id(cur_nd), cur_r, cur_s)
            self._node_refs[ck[0]] = cur_nd
            if ck in self._t_par:
                rk, ex = self._tarjan_find_table(self._t_par, ck)
                tot = ex
                for k_i, a_i in reversed(chain):
                    tot += a_i
                    self._t_par[k_i] = (rk, tot)
                if chain:
                    self.tarjan_compressions += len(chain)
                return self._node_refs[rk[0]], rk[1], rk[2], tot, True
            if cur_nd.kind == "rev":
                assert cur_nd.left is not None
                chain.append((ck, 0))
                cur_nd, cur_r = cur_nd.left, not cur_r
                self.ops += 1
                continue
            if cur_nd.kind == "lift":
                lo, ts, _ = (cur_nd.lo, cur_nd.ts + cur_nd.sh, -cur_nd.sh) if cur_r else (cur_nd.lo, cur_nd.ts, cur_nd.sh)
                if cur_s < lo or cur_s >= ts:
                    break
                assert cur_nd.left is not None
                chain.append((ck, cur_nd.m))
                cur_nd, cur_s = cur_nd.left, cur_s - cur_nd.m
                self.ops += 1
                continue
            break

        if chain:
            rk = (id(cur_nd), cur_r, cur_s)
            self._node_refs[rk[0]] = cur_nd
            tot = 0
            for k_i, a_i in reversed(chain):
                tot += a_i
                self._t_par[k_i] = (rk, tot)
            if len(chain) >= 2:
                self.tarjan_compressions += len(chain) - 1
            return cur_nd, cur_r, cur_s, tot, True
        return node, rev, s, 0, False

    def _tarjan_find_skip_miss(self, key: Tuple[int, bool, int]) -> Tuple[Tuple[int, bool, int], int]:
        """Compress chains through `_skip_par` (Cat-skips) AND `_t_par` (rev/lift) on misses."""
        path: List[Tuple[Tuple[int, bool, int], int]] = []
        cur = key
        while True:
            if cur in self._skip_par:
                self.ops += 1
                nxt, add = self._skip_par[cur]
                path.append((cur, add))
                cur = nxt
            elif cur in self._t_par:
                rk, ex = self._tarjan_find_table(self._t_par, cur)
                if cur != rk:
                    path.append((cur, ex))
                    cur = rk
                else:
                    break
            else:
                break
        root = cur
        acc = 0
        if len(path) >= 2:
            self.tarjan_compressions += len(path) - 1
        for k_i, add_i in reversed(path):
            acc += add_i
            if k_i in self._skip_par and self._skip_par[k_i][0] != root:
                self.ops += 1
                self._skip_par[k_i] = (root, acc)
        return root, acc

    def _eval_sub(
        self, node: LSSafeRope, rev: bool, s: int, stk: Any
    ) -> Tuple[int, Any, Any, Any]:
        bits = self.bits
        self.total_calls += 1
        self.ops += 1

        if node.kind in ("rev", "lift") or (id(node), rev, s) in self._t_par:
            key_orig = (id(node), rev, s)
            rnode, rrev, rs, exit_add, jumped = self._unwrap_link(node, rev, s)
            if jumped:
                rk = (id(rnode), rrev, rs)
                ut = self._uncond_term.get(rk)
                if ut is not None:
                    self.tarjan_uncond_hits += 1
                    res_s = ut[0] + exit_add
                    self._uncond_term[key_orig] = (res_s, ut[1])
                    return res_s, ut[1], BIT_EMPTY, stk
                if rnode.kind == "id":
                    self._uncond_term[rk] = (rs, BIT_EMPTY)
                    res_s = rs + exit_add
                    self._uncond_term[key_orig] = (res_s, BIT_EMPTY)
                    return res_s, BIT_EMPTY, BIT_EMPTY, stk
                lo, ts, sh = (rnode.lo, rnode.ts + rnode.sh, -rnode.sh) if rrev else (rnode.lo, rnode.ts, rnode.sh)
                if rs < lo or rs >= ts:
                    self.total_skips += 1
                    s_sk = rs if rs < lo else rs + sh
                    self._uncond_term[rk] = (s_sk, BIT_EMPTY)
                    res_s = s_sk + exit_add
                    self._uncond_term[key_orig] = (res_s, BIT_EMPTY)
                    return res_s, BIT_EMPTY, BIT_EMPTY, stk
                s_out, p, pop, rem = self._eval_sub(rnode, rrev, rs, stk)
                if (pop is BIT_EMPTY or pop.length == 0) and rk in self._uncond_term:
                    self._uncond_term[key_orig] = (s_out + exit_add, p)
                return s_out + exit_add, p, pop, rem

        key = (id(node), rev, s)
        self._node_refs[key[0]] = node

        ut = self._uncond_term.get(key)
        if ut is not None:
            self.tarjan_uncond_hits += 1
            return ut[0], ut[1], BIT_EMPTY, stk

        kind = node.kind
        if kind == "id":
            self._uncond_term[key] = (s, BIT_EMPTY)
            return s, BIT_EMPTY, BIT_EMPTY, stk

        lo, ts, sh = (node.lo, node.ts + node.sh, -node.sh) if rev else (node.lo, node.ts, node.sh)
        if s < lo or s >= ts:
            self.total_skips += 1
            s_sk = s if s < lo else s + sh
            self._uncond_term[key] = (s_sk, BIT_EMPTY)
            return s_sk, BIT_EMPTY, BIT_EMPTY, stk

        if kind == "bshift":
            m, k = node.m, node.k
            if (not node.towards_b) if rev else node.towards_b:
                r = s - m
                push = bits.mk_zeros(k) if r == 0 else bits.cat(bits.mk_zeros(k - r), bits.BIT_1)
                self._rec_len(BIT_EMPTY, push)
                self._uncond_term[key] = (m, push)
                return m, push, BIT_EMPTY, stk
            lz = stk.lead_zeros
            if lz >= k:
                pop = bits.mk_zeros(k)
                self._rec_len(pop, BIT_EMPTY)
                return m, BIT_EMPTY, pop, bits.drop(stk, k)
            rem = BIT_EMPTY if lz == stk.length else bits.drop(stk, lz + 1)
            pop = bits.cat(bits.mk_zeros(lz), bits.BIT_1)
            self._rec_len(pop, BIT_EMPTY)
            return m + k - lz, BIT_EMPTY, pop, rem

        # kind == "cat"
        sl = self._single_leaf.get(key)
        if sl is not None:
            pop0, s0_out, push0 = sl
            ok, rem0 = bits.matches_comp(stk, pop0)
            if ok:
                self.total_hits += 1
                return s0_out, push0, pop0, rem0
        else:
            tr = self._trie_roots.get(key)
            if tr is not None:
                hit = self._trie_lookup(tr, stk)
                if hit is not None:
                    self.total_hits += 1
                    return hit

        # On cache MISS: if this Cat node already has a Tarjan _skip_par link, jump straight across skip spine!
        if key in self._skip_par:
            rk, ex = self._tarjan_find_skip_miss(key)
            rnode = self._node_refs[rk[0]]
            s2, p2, pop2, rem2 = self._eval_sub(rnode, rk[1], rk[2], stk)
            s2 += ex
            if (pop2 is BIT_EMPTY or pop2.length == 0) and rk in self._uncond_term:
                self._rec_len(BIT_EMPTY, p2)
                self._uncond_term[key] = (s2, p2)
            else:
                self._trie_insert(key, pop2, s2, p2)
            return s2, p2, pop2, rem2

        assert node.left is not None and node.right is not None
        u1, r1, u2, r2 = (node.right, True, node.left, True) if rev else (node.left, False, node.right, False)
        k1 = (id(u1), r1, s)
        self._node_refs[k1[0]] = u1

        s1, p1, pop1, rem1 = self._eval_sub(u1, r1, s, stk)

        if (pop1 is BIT_EMPTY or pop1.length == 0) and (p1 is BIT_EMPTY or p1.length == 0) and (k1 in self._uncond_term):
            k2 = (id(u2), r2, s1)
            self._node_refs[k2[0]] = u2
            self._skip_par[key] = (k2, 0)
            rk, ex = self._tarjan_find_skip_miss(key)
            rnode = self._node_refs[rk[0]]
            s2, p2, pop2, rem2 = self._eval_sub(rnode, rk[1], rk[2], rem1)
            s2 += ex
            if (pop2 is BIT_EMPTY or pop2.length == 0) and rk in self._uncond_term:
                self._rec_len(BIT_EMPTY, p2)
                self._uncond_term[key] = (s2, p2)
            else:
                self._trie_insert(key, pop2, s2, p2)
            return s2, p2, pop2, rem2

        stk2 = rem1 if (p1 is BIT_EMPTY or p1.length == 0) else bits.cat(p1, rem1)
        s2, p2, pop2, rem2 = self._eval_sub(u2, r2, s1, stk2)
        k2 = (id(u2), r2, s1)

        l1, l2 = p1.length, pop2.length
        if l2 <= l1:
            tot_push = p2 if l1 == 0 else (bits.cat(p2, p1) if l2 == 0 else bits.cat(p2, bits.drop(p1, l2)))
            tot_pop = pop1
            tot_rem = rem1
        else:
            tot_push = p2
            d_pop2 = pop2 if l1 == 0 else bits.drop(pop2, l1)
            tot_pop = d_pop2 if (pop1 is BIT_EMPTY or pop1.length == 0) else bits.cat(pop1, d_pop2)
            tot_rem = rem2

        if (tot_pop is BIT_EMPTY or tot_pop.length == 0) and (k1 in self._uncond_term) and (l2 <= l1 and (l2 == 0 or k2 in self._uncond_term)):
            self._rec_len(BIT_EMPTY, tot_push)
            self._uncond_term[key] = (s2, tot_push)
            return s2, tot_push, BIT_EMPTY, tot_rem

        self._trie_insert(key, tot_pop, s2, tot_push)
        return s2, tot_push, tot_pop, tot_rem

    def eval_point(self, rope: LSSafeRope, pt: LSDyadicPoint) -> Tuple[LSDyadicPoint, int, int]:
        self.total_evals += 1
        c0 = self.total_calls
        o0 = self.ops
        b0 = self.bits.ops
        if rope.kind == "id":
            self.total_calls += 1
            self.ops += 1
            return pt, 1, 1
        s_out, push, _, rem = self._eval_sub(rope, False, pt[0], self.bits._norm(pt[1]))
        out_raw = rem if (push is BIT_EMPTY or push.length == 0) else self.bits.cat(push, rem)
        out_slp = self.bits.strip_ones(out_raw)
        if out_slp.length > self.max_bit_len:
            self.max_bit_len = out_slp.length
        calls = self.total_calls - c0
        strict_ops = (self.ops - o0) + (self.bits.ops - b0)
        if calls > self.max_single_eval_calls:
            self.max_single_eval_calls = calls
        if strict_ops > self.max_single_eval_strict_ops:
            self.max_single_eval_strict_ops = strict_ops
        return (s_out, out_slp), calls, self.ops - o0


class TarjanLS10Net(LS10FusedNet):
    """LS10FusedNet backed by WordRLEBitOps + TarjanFPlusEval."""

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        super().__init__(*args, **kwargs)
        self.bits = WordRLEBitOps()
        self.evaluator = TarjanFPlusEval(self.bits, cache_k=kwargs.get("cache_k", 0))


# =============================================================================
# 3. Verification Sections
# =============================================================================

def run_section_dc0_tax() -> Dict[str, Any]:
    print("=== SECTION 1: dc == 0 Cross-Coordinate Causal Copy-Tax Audit ===", flush=True)
    env = {k: parse(v) for k, v in ID_GADGETS.items()}
    env["I"] = parse("λx. x")
    env["C2"] = church(2)
    env["G3"] = parse("λf. (I8 (λa. f a)) (I6 ((λu. λq. q) (λr. r)))", env)

    cases = [
        ("T8", parse("(λf. C2 (λx. f (f x)) (λz. z)) (λy. G3 (λa. y a))", env), "allAPP", "min_id"),
        ("G3_chain_M", parse("(λh. C2 (C2 (C2 h)) (C2 I)) (λg z. (g (λy. I8 (λw. z w))) (I6 I))", env), "allAPP", "fifo"),
        ("M_10", make_M_m(10), "allAPP", "fifo"),
        ("LAPP_M2_alt", parse("(λx. (λf. f (λa. a) (f (λb. b))) (λz. x z)) ((λu. G3 (λv. v)) (λr. r))", env), "allLAPP", "min_id"),
        ("LAPP_G3_nest", parse("(λx. G3 (λa. (x (λb. b)) a)) ((λu. λv. v) (λr. r))", env), "allLAPP", "fifo"),
        ("SYN9_pre1_APP", parse("λf. (I8 (λa. f a)) (I6 ((λu. λq. q) (λr. r)))", env), "allAPP", "fifo"),
    ]
    rows = []
    for nm, tm, pl, sched in cases:
        net = InstrumentedLS10Net(enable_fast_path=False, enable_dag_safe_avl=True, enable_jez_tier2=False, cache_k=0)
        net.compile_term(tm, placement=pl, root_demand="nfrc")
        st = net.run(schedule=sched, max_steps=10000, measure_heap=False)
        aud = net.audit_top_cold_calls(limit=25, verify_equivariance=False, verify_oracle=False)
        row = {
            "name": nm,
            "placement": pl,
            "schedule": sched,
            "u": st.u_commits,
            "dc": st.dup_comm,
            "sub_unit_dup": bool(net.has_sub_unit_dup),
            "cBr": aud["cold_B_rank"],
            "F2_bound": aud["F2_bound"],
            "K_cold": aud["K_cold"],
        }
        rows.append(row)
        print(
            f"  {nm:15s} [{pl:7s} {sched:6s}] u={row['u']:4d} dc={row['dc']:2d} sub={int(row['sub_unit_dup'])} "
            f"cBr={row['cBr']} F2={row['F2_bound']} Kc={row['K_cold']}",
            flush=True,
        )

    # Complete 8-bit domain audit of SYN9_pre1's F01 wire
    tm_f01 = parse("λf. (I8 (λa. f a)) (I6 ((λu. λq. q) (λr. r)))", env)
    net_w = LS10FusedNet(enable_fast_path=False, enable_dag_safe_avl=True, enable_jez_tier2=False, cache_k=0)
    net_w.compile_term(tm_f01, placement="allAPP", root_demand="nfrc")
    st_w = net_w.run("fifo", max_steps=1000, measure_heap=False)
    # Find lam.bind/body wire with lo==0, ts==1, pol==POL_MIX or nontrivial domain
    aud_full = DSAuditLSEval(net_w.bits)
    best_full = None
    for _, w in net_w.mate.values():
        if w.kind != "id" and w.lo == 0 and w.ts >= 1:
            a_tmp = DSAuditLSEval(net_w.bits)
            for mask in range(256):
                bstr = format(mask, "08b")
                a_tmp.eval_point(w, (0, net_w.bits.from_str(bstr)))
            s = summarize_ds_from_auditor(a_tmp)
            if best_full is None or (s["cold_B_rank"], s["K_cold"]) > (best_full["cold_B_rank"], best_full["K_cold"]):
                best_full = s
                best_full["rope_depth"] = w.depth
                best_full["u"] = st_w.u_commits
                best_full["dc"] = st_w.dup_comm
    print(f"  F01_wire_8bit_complete: {best_full}", flush=True)
    return {"cases": rows, "f01_wire_8bit": best_full}


def run_section_ds_order() -> Dict[str, Any]:
    print("\n=== SECTION 2: Davenport-Schinzel Alternation Order s Across Benchmarks ===", flush=True)
    srt_rows = []
    worst_srt = {"cBr": 0, "F2": 0, "max_skel_alt": 0, "l2r_reg_s": 0, "l2r_line_s": 0, "t_leaf_s": 0}
    for name, bstr in REALWORLD_BLC:
        tm = blc_to_term(bstr)
        r = run_ls10_ds_audit(tm, "fifo", enable_fast_path=True, max_steps=12000, max_wall_s=2.5)
        srt_rows.append({"name": name, **r})
        worst_srt["cBr"] = max(worst_srt["cBr"], r["cold_B_rank"])
        worst_srt["F2"] = max(worst_srt["F2"], r["F2_bound"])
        worst_srt["max_skel_alt"] = max(worst_srt["max_skel_alt"], r["max_skel_alt"])
        worst_srt["l2r_reg_s"] = max(worst_srt["l2r_reg_s"], r["l2r_reg_s"])
        worst_srt["l2r_line_s"] = max(worst_srt["l2r_line_s"], r["l2r_line_s"])
        worst_srt["t_leaf_s"] = max(worst_srt["t_leaf_s"], r["t_leaf_s"])
        if r["cold_B_rank"] > 0 or r["K_cold"] > 1:
            print(
                f"  {name:24s} u={r['u']:5d} dc={r['dc']:4d} cBr={r['cold_B_rank']} F2={r['F2_bound']} Kc={r['K_cold']:2d} "
                f"skel={r['max_skel_alt']:2d} | l2r_reg_s={r['l2r_reg_s']} l2r_line_s={r['l2r_line_s']} t_leaf_s={r['t_leaf_s']}",
                flush=True,
            )
    print(f"  REALWORLD_BLC (23 SRT terms) WORST: {worst_srt}", flush=True)

    bench_cases = [
        ("dist_2 (HYB)", make_dist_k(2), "fifo", True),
        ("dist_2 (PH)", make_dist_k(2), "fifo", False),
        ("dist_4 (HYB)", make_dist_k(4), "fifo", True),
        ("dist_4 (PH)", make_dist_k(4), "fifo", False),
        ("dist_5 (HYB)", make_dist_k(5), "fifo", True),
        ("btree_8 (HYB)", make_unsafe_ls_btree_v1(8), "fifo", True),
        ("btree_16 (HYB)", make_unsafe_ls_btree_v1(16), "fifo", True),
        ("SqAltF0F1_2 (PH)", make_sq_alt_f0f1(2), "fifo", False),
        ("SqAltF0F1_3 (PH)", make_sq_alt_f0f1(3), "fifo", False),
        ("Comm4_Sq_1 (PH)", make_comm4_sq(1), "fifo", False),
        ("Comm4_Sq_2 (PH)", make_comm4_sq(2), "fifo", False),
        ("Depth4SqAlt (PH)", make_depth4_sqalt(), "fifo", False),
    ]
    cur = church(2)
    for _ in range(5):
        cur = App(cur, church(2))
    bench_cases.append(("L_C2^6_lifo (LS10)", cur, "lifo", False))

    utlc_rows = []
    for nm, tm, sched, fp in bench_cases:
        r = run_ls10_ds_audit(tm, sched, enable_fast_path=fp, max_steps=15000, max_wall_s=4.0)
        utlc_rows.append({"name": nm, **r})
        print(
            f"  {nm:20s} u={r['u']:5d} dc={r['dc']:4d} cBr={r['cold_B_rank']} F2={r['F2_bound']} Kc={r['K_cold']:2d} "
            f"skel={r['max_skel_alt']:2d} | l2r_reg_s={r['l2r_reg_s']} l2r_line_s={r['l2r_line_s']} t_leaf_s={r['t_leaf_s']}",
            flush=True,
        )

    # AG98 Proto52 L_C2^6_lifo (B_rank == 3)
    p52 = ProvenanceProto52Net(enable_fast_path=False, record_provenance=False, track_dc_past=False)
    p52.compile_term(cur, placement="allAPP", root_demand="nfrc")
    ev52 = p52.evaluator
    time_leaves_p52 = defaultdict(list)
    orig_lk = ev52._trie_lookup
    orig_ins = ev52._trie_insert

    def lk52(key, stk):
        res = orig_lk(key, stk)
        if res is not None:
            time_leaves_p52[key].append(res[2])
        return res

    def ins52(key, fp, so, ps):
        orig_ins(key, fp, so, ps)
        time_leaves_p52[key].append(fp)

    ev52._trie_lookup = lk52
    ev52._trie_insert = ins52
    st52 = p52.run("lifo", max_steps=26000, max_strict_ram=25_000_000)

    def walk_br(nd):
        if nd[0] == "L":
            return 0
        r0 = walk_br(nd[2]) if nd[2] is not None else -1
        r1 = walk_br(nd[3]) if nd[3] is not None else -1
        if r0 == -1:
            return r1
        if r1 == -1:
            return r0
        return r0 + 1 if r0 == r1 else max(r0, r1)

    p52_br = p52_kc = p52_f2 = p52_sk = p52_l2r_reg = p52_l2r_line = p52_tleaf = 0
    for _, rt in ev52.trie_roots.items():
        if rt is None:
            continue
        lvs = collect_trie_leaves_l2r(rt)
        p52_br = max(p52_br, walk_br(rt))
        p52_kc = max(p52_kc, len(lvs))
        a0 = a1 = ms = -1
        for sk, _, _, _ in lvs:
            sa = sum(1 for i in range(len(sk) - 1) if sk[i] != sk[i + 1])
            ms = max(ms, sa)
            if sk and sk[0] == "0":
                a0 = max(a0, sa)
            if sk and sk[0] == "1":
                a1 = max(a1, sa)
        f2 = max(a0, a1, 0) if (a0 == -1 or a1 == -1) else max(a0, a1) + (1 if a0 == a1 else 0)
        p52_f2 = max(p52_f2, f2)
        p52_sk = max(p52_sk, ms)
        regs = [(so, ev52.bits.length[fp] - ev52.bits.length[ps]) for _, so, ps, fp in lvs]
        lines = [exact_affine_label(ev52.bits.to_str, fp, so, ps) for _, so, ps, fp in lvs]
        p52_l2r_reg = max(p52_l2r_reg, ds_alt_metrics(regs)["ds_order_s"])
        p52_l2r_line = max(p52_l2r_line, ds_alt_metrics(lines)["ds_order_s"])
    for _, sq in time_leaves_p52.items():
        p52_tleaf = max(p52_tleaf, ds_alt_metrics(sq)["ds_order_s"])
    p52_row = {
        "name": "L_C2^6_lifo (Proto52)",
        "u": st52.u_commits,
        "dc": st52.dup_comm,
        "cold_B_rank": p52_br,
        "F2_bound": p52_f2,
        "K_cold": p52_kc,
        "max_skel_alt": p52_sk,
        "l2r_reg_s": p52_l2r_reg,
        "l2r_line_s": p52_l2r_line,
        "t_leaf_s": p52_tleaf,
    }
    print(
        f"  {p52_row['name']:20s} u={p52_row['u']:5d} dc={p52_row['dc']:4d} cBr={p52_br} F2={p52_f2} Kc={p52_kc:2d} "
        f"skel={p52_sk:2d} | l2r_reg_s={p52_l2r_reg} l2r_line_s={p52_l2r_line} t_leaf_s={p52_tleaf}",
        flush=True,
    )

    # BFLW QBF(n=2..5)
    bflw_rows = []
    for n in (2, 3, 4, 5):
        bits, rope, pt = build_bflw_pure_fplus_rope(n)
        aud1 = DSAuditLSEval(bits)
        aud1.eval_point(rope, pt)
        r1 = summarize_ds_from_auditor(aud1, max_l2r_keys=200)
        bflw_rows.append({"name": f"BFLW({n}) 1-pt", **r1})
        print(
            f"  BFLW({n}) 1-pt         calls={r1['total_calls']:6d} cBr={r1['cold_B_rank']} F2={r1['F2_bound']} Kc={r1['K_cold']:3d} "
            f"skel={r1['max_skel_alt']:2d} | l2r_reg_s={r1['l2r_reg_s']:3d} l2r_line_s={r1['l2r_line_s']:3d} t_leaf_s={r1['t_leaf_s']:3d}",
            flush=True,
        )
        if n <= 4:
            aud2 = DSAuditLSEval(bits)
            w = n + 2
            for mask in range(1 << w):
                aud2.eval_point(rope, (0, bits.from_str(format(mask, f"0{w}b"))))
            r2 = summarize_ds_from_auditor(aud2, max_l2r_keys=200)
            bflw_rows.append({"name": f"BFLW({n}) grid(2^{w})", **r2})
            print(
                f"  BFLW({n}) grid(2^{w})   calls={r2['total_calls']:6d} cBr={r2['cold_B_rank']} F2={r2['F2_bound']} Kc={r2['K_cold']:3d} "
                f"skel={r2['max_skel_alt']:2d} | l2r_reg_s={r2['l2r_reg_s']:3d} l2r_line_s={r2['l2r_line_s']:3d} t_leaf_s={r2['t_leaf_s']:3d}",
                flush=True,
            )

    return {"srt_worst": worst_srt, "utlc": utlc_rows, "proto52_lc2_6": p52_row, "bflw": bflw_rows}


def run_section_tarjan_benchmarks() -> Dict[str, Any]:
    print("\n=== SECTION 3: WordRLEBitOps + TarjanFPlusEval Soundness & Scaling ===", flush=True)
    wb = WordRLEBitOps()
    rng = random.Random(2026)
    for _ in range(120):
        L = rng.randint(1, 260)
        s = "".join(rng.choice(("0", "1", "000000", "111111")) for _ in range(max(1, L // 3)))[:L]
        a = wb.from_str(s)
        cut = rng.randint(0, len(s))
        pq = wb.cat(wb.from_str(s[:cut]), wb.from_str(s[cut:]))
        assert wb.to_str(pq) == s and a.hash64 == pq.hash64 and wb.eq(a, pq)
        k = rng.randint(0, len(s))
        assert wb.to_str(wb.take(pq, k)) == s[:k]
        assert wb.to_str(wb.drop(pq, k)) == s[k:]
        assert wb.to_str(wb.strip_ones(pq)) == s.rstrip("1")
    print("  120 WordRLEBitOps unit/hash/split checks: PASS", flush=True)

    # Parity vs LS10FusedNet
    def gen_closed(depth: int, nv: int) -> Term:
        if depth <= 0:
            return Var(rng.randint(0, nv - 1)) if nv > 0 else Lam(Var(0))
        if rng.random() < 0.35 or nv == 0:
            return Lam(gen_closed(depth - 1, nv + 1))
        return App(gen_closed(depth - 1, nv), gen_closed(depth - 1, nv))

    parity_terms: List[Tuple[str, Term]] = [
        ("dist_2", make_dist_k(2)),
        ("dist_5", make_dist_k(5)),
        ("SqAltF0F1_2", make_sq_alt_f0f1(2)),
        ("Comm4_Sq_1", make_comm4_sq(1)),
        ("btree_8", make_unsafe_ls_btree_v1(8)),
        ("btree_16", make_unsafe_ls_btree_v1(16)),
        ("evo_10", make_evo_cubic_chain(10)),
        ("M_12", make_M_m(12)),
    ] + [(f"rand_{i}", gen_closed(4, 0)) for i in range(30)]

    parity_mismatches = 0
    for nm, tm in parity_terms:
        ref = LS10FusedNet(enable_fast_path=True, enable_dag_safe_avl=True, enable_jez_tier2=True, cache_k=0)
        ref.compile_term(tm, "allAPP", "nfrc")
        sr = ref.run("fifo", max_steps=15000, measure_heap=False)
        tj = TarjanLS10Net(enable_fast_path=True, enable_dag_safe_avl=True, cache_k=0)
        tj.compile_term(tm, "allAPP", "nfrc")
        st = tj.run("fifo", max_steps=15000, measure_heap=False)
        if sr.halted != st.halted or sr.u_commits != st.u_commits:
            parity_mismatches += 1
            raise AssertionError(f"{nm}: u mismatch {sr.u_commits} vs {st.u_commits}")
        if sr.halted and ref.readback() != tj.readback():
            parity_mismatches += 1
            raise AssertionError(f"{nm}: NF mismatch!")
    print(f"  Semantic parity across {len(parity_terms)} benchmarks (incl. 30 random lambda terms): {parity_mismatches} mismatches", flush=True)

    # 3A: unsafe_LS_btree_v1(k=8..40)
    print("\n  --- 3A: unsafe_LS_btree_v1(k=8..40) ---", flush=True)
    print("  k  |   u   | P61 ram/u (calls/u) | LS10 ram/u (calls/u, bit/u) | Tarjan ram/u (calls/u, bit/u, trie/u) | comp uncond_h", flush=True)
    btree_rows = []
    for k in (8, 12, 16, 20, 24, 28, 32, 36, 40):
        tm = make_unsafe_ls_btree_v1(k)
        p61 = Proto61Net(enable_fast_path=True, enable_dag_safe_avl=True)
        p61.compile_term(tm, "allAPP", "nfrc")
        sp = p61.run("fifo", max_steps=30000, measure_heap=False)

        ls = LS10FusedNet(enable_fast_path=True, enable_dag_safe_avl=True, enable_jez_tier2=True, cache_k=0)
        ls.compile_term(tm, "allAPP", "nfrc")
        sl = ls.run("fifo", max_steps=30000, measure_heap=False)

        tj = TarjanLS10Net(enable_fast_path=True, enable_dag_safe_avl=True, cache_k=0)
        tj.compile_term(tm, "allAPP", "nfrc")
        st = tj.run("fifo", max_steps=30000, measure_heap=False)
        assert st.u_commits == sl.u_commits == sp.u_commits
        u = st.u_commits
        row = {
            "k": k, "u": u,
            "p61_ram": sp.strict_ram_ops, "p61_ram_u": round(sp.strict_ram_ops / u, 2), "p61_calls_u": round(p61.evaluator.total_calls / u, 2),
            "ls10_ram": sl.strict_ram_ops, "ls10_ram_u": round(sl.strict_ram_ops / u, 2), "ls10_calls_u": round(sl.a3p_calls / u, 2), "ls10_bit_u": round(sl.bit_slp_ops / u, 2),
            "tj_ram": st.strict_ram_ops, "tj_ram_u": round(st.strict_ram_ops / u, 2), "tj_calls_u": round(st.a3p_calls / u, 2), "tj_bit_u": round(st.bit_slp_ops / u, 2), "tj_trie_u": round(st.eval_trie_ops / u, 2),
            "tj_comp": tj.evaluator.tarjan_compressions, "tj_uncond_hits": tj.evaluator.tarjan_uncond_hits,
        }
        btree_rows.append(row)
        print(
            f"  {k:2d} | {u:5d} | {row['p61_ram_u']:9.2f} ({row['p61_calls_u']:6.2f}) | "
            f"{row['ls10_ram_u']:10.2f} ({row['ls10_calls_u']:5.2f}, {row['ls10_bit_u']:6.2f}) | "
            f"{row['tj_ram_u']:12.2f} ({row['tj_calls_u']:5.2f}, {row['tj_bit_u']:5.2f}, {row['tj_trie_u']:6.2f}) | "
            f"{row['tj_comp']:4d} {row['tj_uncond_hits']:8d}",
            flush=True,
        )

    # 3B: dist_k(k=0..8)
    print("\n  --- 3B: dist_k(k=0..8) ---", flush=True)
    print("  k |  u  | P61 ram/u | LS10 ram/u (calls/u) | Tarjan ram/u (calls/u, bit/u, trie/u)", flush=True)
    distk_rows = []
    for k in range(9):
        tm = make_dist_k(k)
        p61 = Proto61Net(enable_fast_path=True, enable_dag_safe_avl=True)
        p61.compile_term(tm, "allAPP", "nfrc")
        sp = p61.run("fifo", max_steps=30000, measure_heap=False)

        ls = LS10FusedNet(enable_fast_path=True, enable_dag_safe_avl=True, enable_jez_tier2=True, cache_k=0)
        ls.compile_term(tm, "allAPP", "nfrc")
        sl = ls.run("fifo", max_steps=30000, measure_heap=False)

        tj = TarjanLS10Net(enable_fast_path=True, enable_dag_safe_avl=True, cache_k=0)
        tj.compile_term(tm, "allAPP", "nfrc")
        st = tj.run("fifo", max_steps=30000, measure_heap=False)
        assert st.u_commits == sl.u_commits == sp.u_commits
        u = st.u_commits
        row = {
            "k": k, "u": u,
            "p61_ram_u": round(sp.strict_ram_ops / u, 2),
            "ls10_ram_u": round(sl.strict_ram_ops / u, 2), "ls10_calls_u": round(sl.a3p_calls / u, 2),
            "tj_ram_u": round(st.strict_ram_ops / u, 2), "tj_calls_u": round(st.a3p_calls / u, 2),
            "tj_bit_u": round(st.bit_slp_ops / u, 2), "tj_trie_u": round(st.eval_trie_ops / u, 2),
        }
        distk_rows.append(row)
        print(
            f"  {k:1d} | {u:3d} | {row['p61_ram_u']:9.2f} | "
            f"{row['ls10_ram_u']:10.2f} ({row['ls10_calls_u']:6.2f}) | "
            f"{row['tj_ram_u']:12.2f} ({row['tj_calls_u']:5.2f}, {row['tj_bit_u']:5.2f}, {row['tj_trie_u']:6.2f})",
            flush=True,
        )

    # 3C: Adversarial Unbalanced Shared Cat Skip+Branch Spine DAG (D=32..256)
    print("\n  --- 3C: Shared Unbalanced Cat Skip+Branch Spine DAG (D=32..256) ---", flush=True)
    print("  D   | queries | LSRopeEval calls/q  ops/q | TarjanFPlusEval calls/q  ops/q | compressions", flush=True)
    spine_rows = []
    for D in (32, 64, 128, 256, 512):
        ro_ls = LSSafeRopeOps(enable_fast=False, enable_dag_safe_avl=False)
        lb = LocalBitOps()
        ev_ls = LSRopeEval(lb, cache_k=0)

        wb2 = WordRLEBitOps()
        ev_tj = TarjanFPlusEval(wb2, cache_k=0)

        # Tail leaf branches on D distinct prefixes 0^j 1 (0 <= j < D) + 0^D, yet B_rank=1, l2r_reg_s=1!
        leaf_branch = ro_ls.mk_bshift(0, D, False)
        chain: List[LSSafeRope] = [leaf_branch]
        skip_gadget = ro_ls.lift(ro_ls.mk_bshift(0, 1, False), 10)  # bbox [10, 11): skips s=0!
        for _ in range(D):
            chain.append(ro_ls.cat(skip_gadget, chain[-1]))

        # Interleaved queries along the shared spine forcing cache misses on distinct 0^j 1 branches:
        queries: List[Tuple[LSSafeRope, str]] = []
        for j in range(D):
            # Interleave querying top chain[D] and upper half chain[D - (j % max(1, D // 4))]
            target = chain[D] if (j % 2 == 0) else chain[D - (j % max(1, D // 4))]
            queries.append((target, ("0" * j) + "1"))
        q_cnt = len(queries)

        c0_ls = ev_ls.total_calls
        o0_ls = ev_ls.ops + lb.ops
        res_ls_list = []
        for nd, bs in queries:
            r_out, _, _ = ev_ls.eval_point(nd, (0, lb.from_str(bs)))
            res_ls_list.append((r_out[0], lb.to_str(r_out[1])))
        ls_calls = ev_ls.total_calls - c0_ls
        ls_ops = (ev_ls.ops + lb.ops) - o0_ls

        c0_tj = ev_tj.total_calls
        o0_tj = ev_tj.ops + wb2.ops
        res_tj_list = []
        for nd, bs in queries:
            r_out, _, _ = ev_tj.eval_point(nd, (0, wb2.from_str(bs)))
            res_tj_list.append((r_out[0], wb2.to_str(r_out[1])))
        tj_calls = ev_tj.total_calls - c0_tj
        tj_ops = (ev_tj.ops + wb2.ops) - o0_tj
        assert res_ls_list == res_tj_list, f"Spine mismatch at D={D}!"

        srow = {
            "D": D, "queries": q_cnt,
            "ls_calls_q": round(ls_calls / q_cnt, 2), "ls_ops_q": round(ls_ops / q_cnt, 2),
            "tj_calls_q": round(tj_calls / q_cnt, 2), "tj_ops_q": round(tj_ops / q_cnt, 2),
            "compressions": ev_tj.tarjan_compressions,
        }
        spine_rows.append(srow)
        print(
            f"  {D:3d} | {q_cnt:7d} | {srow['ls_calls_q']:17.2f}  {srow['ls_ops_q']:5.2f} | "
            f"{srow['tj_calls_q']:22.2f}  {srow['tj_ops_q']:5.2f} | {srow['compressions']:12d}",
            flush=True,
        )

    # 3D: noAVL btree + cubic/anti-RLE boundary comparisons
    print("\n  --- 3D: Unbalanced noAVL & Anti-RLE Boundary Comparison ---", flush=True)
    extra_rows = []
    for nm, tm, avl in [
        ("btree_32_noAVL", make_unsafe_ls_btree_v1(32), False),
        ("btree_40_noAVL", make_unsafe_ls_btree_v1(40), False),
        ("evo_20", make_evo_cubic_chain(20), True),
        ("SqAltF0F1_3", make_sq_alt_f0f1(3), True),
        ("Comm4_Sq_1", make_comm4_sq(1), True),
    ]:
        p61 = Proto61Net(enable_fast_path=True, enable_dag_safe_avl=avl)
        p61.compile_term(tm, "allAPP", "nfrc")
        sp = p61.run("fifo", max_steps=30000, measure_heap=False)

        ls = LS10FusedNet(enable_fast_path=True, enable_dag_safe_avl=avl, enable_jez_tier2=True, cache_k=0)
        ls.compile_term(tm, "allAPP", "nfrc")
        sl = ls.run("fifo", max_steps=30000, measure_heap=False)

        tj = TarjanLS10Net(enable_fast_path=True, enable_dag_safe_avl=avl, cache_k=0)
        tj.compile_term(tm, "allAPP", "nfrc")
        st = tj.run("fifo", max_steps=30000, measure_heap=False)
        assert st.u_commits == sl.u_commits
        u = st.u_commits
        erow = {
            "name": nm, "u": u, "avl": avl,
            "p61_ram_u": round(sp.strict_ram_ops / u, 2),
            "ls10_ram_u": round(sl.strict_ram_ops / u, 2),
            "tj_ram_u": round(st.strict_ram_ops / u, 2),
            "tj_calls_u": round(st.a3p_calls / u, 2),
            "tj_bit_u": round(st.bit_slp_ops / u, 2),
        }
        extra_rows.append(erow)
        print(
            f"  {nm:16s} u={u:4d} | P61={erow['p61_ram_u']:7.2f} | LS10={erow['ls10_ram_u']:7.2f} | "
            f"Tarjan={erow['tj_ram_u']:7.2f} (c/u={erow['tj_calls_u']:5.2f}, bit/u={erow['tj_bit_u']:5.2f})",
            flush=True,
        )

    return {
        "parity_terms": len(parity_terms),
        "parity_mismatches": parity_mismatches,
        "btree": btree_rows,
        "distk": distk_rows,
        "shared_skip_spine": spine_rows,
        "extra_boundary": extra_rows,
    }


def main() -> None:
    t0 = time.perf_counter()
    res_dc0 = run_section_dc0_tax()
    res_ds = run_section_ds_order()
    res_tj = run_section_tarjan_benchmarks()
    elapsed = round(time.perf_counter() - t0, 2)
    out = {
        "elapsed_s": elapsed,
        "dc0_tax": res_dc0,
        "ds_order": res_ds,
        "tarjan_benchmarks": res_tj,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results_wave2_ds.json")
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(out, fh, indent=2)
    print(f"\nALL DONE in {elapsed}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
