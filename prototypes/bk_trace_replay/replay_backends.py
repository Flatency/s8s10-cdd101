"""Schedule-Locked Multi-Backend BK Replay Engine (`replay_backends.py`).

Replays IDENTICAL `BKTrace` sequences across **6 distinct BK backends** (plus a
backend-independent `TraceDAGAuditor` measuring exact `|R(D_trace, Q)|` and
`B_total(D_trace, Q)` for Conjecture B) with:
  - 100% deterministic 0-mismatch verification against ground truth on every `QUERY`,
  - Honest strict BK op accounting (`T_BK`),
  - Explicit 64-bit Word-RAM machine-word read accounting (`words_read`) that
    charges `ceil(bit_length / 64)` for BigInts AND `O(log lb)` for uncached
    modular exponentiations `pow(B, lb, P)`,
  - Exact per-backend `|R(D, Q)|` and `B_total` telemetry.

Backends:
  1. `LS10-Baseline`       : `LSSafeRope` + `LSRopeEval` (Z-Trie) + `LocalBitOps` + `JezRecompBitOps`
  2. `P3b-Det`             : Pure-F+ `P3bRope` (`Pow` + boundary cancel) + `P3bRopeEval` (Orbit Jump) + `SymBit` + det Jeż
  3. `Weighted-Tarjan-DAG` : `LSSafeRope` (RC-tracked) + `WeightedTarjanSymIntEval` (Tarjan path compression + Hash-First Wide-Only symbolic intervals) + `WordRLEBitOps` (Word64 + RLE + det Jeż)
  4. `CertCache-LV`        : Las-Vegas / Certificate-Caching (seeded randomized 128-bit hash proposes equality/canonicalization -> deterministic verification ONCE -> permanent Union-Find canonical ID cached!)
  5. `P3b-Unified-LV`      : Unified P3b `Pow` Orbit-Jump + Tarjan skip compression + Hash-First Wide-Only intervals + `CertCache-LV`
  6. `P3b-KR-Ref`          : 128-bit Monte Carlo post-eval Karp-Rabin reference speed ceiling
"""
from __future__ import annotations

import os
import random
import sys
import time
from typing import Any, Dict, List, Optional, Set, Tuple

sys.setrecursionlimit(200_000)

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
for _sub in (
    HERE,
    "research_baselines",
    os.path.join("sprint_16", "03_pure_fplus_10tag_jez_fusion"),
    os.path.join("sprint_19", "01_p3b_no_bitslp_orbit"),
    os.path.join("sprint_19", "02_symbolic_interval_tarjan"),
    os.path.join("research_bk_algebra_bounds", "tracks", "wave2_ds"),
):
    _p = os.path.join(ROOT, _sub) if not os.path.isabs(_sub) else _sub
    if _p not in sys.path:
        sys.path.insert(0, _p)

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
    word_cost,
)
import ls10_fused_proto as ls10  # noqa: E402
from ls10_fused_proto import (  # noqa: E402
    BIT_0,
    BIT_1,
    BIT_EMPTY,
    BitNode,
    JezRecompBitOps,
    LCNode,
    LocalBitOps,
    LSRopeEval,
    LSSafeRope,
    LSSafeRopeOps,
    ROPE_ID,
)
from p3b_orbit_engine import P3B_ID, P3bRope, P3bRopeEval, P3bRopeOps  # noqa: E402
from p3b_symbit import (  # noqa: E402
    K_CAT,
    K_EMPTY,
    K_LIT,
    K_REP,
    SBIT_0,
    SBIT_1,
    SBIT_EMPTY,
    SymBit,
    SymBitOps,
    _EqBudgetExceeded,
    _LIT_MAX,
    _geom_sum_mod,
)
from symbolic_interval_tarjan import INF, NEG_INF, _intersect_cat_intervals, _shift_bound  # noqa: E402
from verify_ds_tarjan_tax import (  # noqa: E402
    MASK64,
    WR_BIT_0,
    WR_BIT_1,
    WRBitNode,
    WordRLEBitOps,
)


# =============================================================================
# Helper: Honest Word-RAM Cost Accounting Mixins
# =============================================================================

def _pow_mod_words(exp_val: int) -> int:
    """Explicit Word-RAM read cost for uncached modular exponentiation `pow(B, exp_val, P)`."""
    if exp_val <= 64:
        return 1
    bl = exp_val.bit_length()
    return 2 * bl * word_cost(exp_val)


class _WordTracker:
    __slots__ = ("words_read", "max_int_bits")

    def __init__(self) -> None:
        self.words_read: int = 0
        self.max_int_bits: int = 1

    def charge(self, w: int) -> None:
        self.words_read += w

    def charge_int(self, x: int) -> None:
        bl = abs(x).bit_length()
        if bl > self.max_int_bits:
            self.max_int_bits = bl
        self.words_read += 1 if bl <= 64 else (bl + 63) // 64

    def charge_ints(self, *xs: int) -> None:
        tot = 0
        mb = self.max_int_bits
        for x in xs:
            bl = abs(x).bit_length()
            if bl > mb:
                mb = bl
            tot += 1 if bl <= 64 else (bl + 63) // 64
        self.max_int_bits = mb
        self.words_read += tot


# =============================================================================
# Backend-Independent Trace-DAG Semantic Auditor (`|R(D_trace, Q)|` & `B_total`)
# =============================================================================

class _RawNode:
    __slots__ = ("uid", "kind", "lo", "ts", "sh", "m", "k", "towards_b", "exp", "left", "right", "_memo_fwd", "_memo_rev")

    def __init__(
        self,
        uid: int,
        kind: str,
        lo: int,
        ts: int,
        sh: int,
        m: int = 0,
        k: int = 0,
        towards_b: bool = False,
        exp: int = 1,
        left: Optional["_RawNode"] = None,
        right: Optional["_RawNode"] = None,
    ) -> None:
        self.uid = uid
        self.kind = kind
        self.lo = lo
        self.ts = ts
        self.sh = sh
        self.m = m
        self.k = k
        self.towards_b = towards_b
        self.exp = exp
        self.left = left
        self.right = right
        self._memo_fwd: Optional[Dict[int, list]] = None
        self._memo_rev: Optional[Dict[int, list]] = None


_RAW_ID = _RawNode(0, "id", INF, 0, 0)


class TraceDAGAuditor:
    """Backend-independent auditor computing exact `|R(D_trace, Q)|` and `B_total(D_trace, Q)`
    directly on the raw schedule-locked trace DAG (NO AVL rotations, NO boundary cancels,
    NO hash-consing — pure trace handles!). Uses `SymBitOps` + Z-Trie memoization so even
    `2^{40}`-bit inputs are audited in milliseconds.
    """

    def __init__(self) -> None:
        self.bits = SymBitOps(enable_jez_tier2=True, enable_eq_memo=True)
        self.handles: Dict[int, _RawNode] = {ID_HANDLE: _RAW_ID}
        self.distinct_R: Set[Tuple[int, bool, int, int, int, int, int, int]] = set()
        self.node_branches: Dict[Tuple[int, bool], int] = {}
        self.nodes_visited: Set[Tuple[int, bool]] = set()
        self.total_subcalls = 0
        self.total_hits = 0
        self.total_skips = 0
        self.total_leaves = 0
        self.max_bit_len = 0
        self.mismatches = 0

    def _lookup(self, memo: Dict[int, list], s: int, stk: SymBit) -> Optional[Tuple[int, SymBit, SymBit, SymBit]]:
        node = memo.get(s)
        bits, cur = self.bits, stk
        while node is not None:
            e: SymBit = node[1]
            if e.length:
                if cur.length >= e.length:
                    if not bits.eq(bits.take(cur, e.length), e):
                        return None
                    cur = bits.drop(cur, e.length)
                else:
                    if e.trail_ones < e.length - cur.length or (cur.length and not bits.eq(cur, bits.take(e, cur.length))):
                        return None
                    cur = SBIT_EMPTY
            if node[0] == "L":
                self.total_hits += 1
                return node[2], node[3], node[4], cur
            lz, zl = cur.lead_zeros, node[3]
            if zl is not None and lz >= zl[0]:
                self.total_hits += 1
                return zl[1], zl[2], zl[3], bits.drop(cur, zl[0])
            nxt = node[2].get(lz)
            if nxt is None:
                return None
            cur, node = (SBIT_EMPTY if lz == cur.length else bits.drop(cur, lz + 1)), nxt
        return None

    def _insert(self, nkey: Tuple[int, bool], memo: Dict[int, list], s: int, full_pop: SymBit, s_out: int, push: SymBit) -> None:
        bits = self.bits
        root = memo.get(s)
        if root is None:
            self.total_leaves += 1
            self.node_branches[nkey] = self.node_branches.get(nkey, 0) + 1
            memo[s] = ["L", full_pop, s_out, push, full_pop]
            return
        parent, pkey, node, rem = None, -1, root, full_pop

        def put(val: list) -> None:
            (memo if parent is None else parent[2])[s if parent is None else pkey] = val

        while True:
            e: SymBit = node[1]
            el = e.length
            lcp_len = 0 if el == 0 else bits.lcp(e, rem)
            if lcp_len < el:
                if lcp_len == rem.length:
                    return put(["L", rem, s_out, push, full_pop])
                self.total_leaves += 1
                self.node_branches[nkey] = self.node_branches.get(nkey, 0) + 1
                pref = bits.take(e, lcp_len)
                cut = lcp_len - pref.trail_zeros
                common = bits.take(pref, cut) if cut < lcp_len else pref
                old_suf, new_suf = bits.drop(e, cut), bits.drop(rem, cut)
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
            if rem is SBIT_EMPTY:
                return put(["L", e, s_out, push, full_pop])
            lz = rem.lead_zeros
            if lz == rem.length:
                if node[3] is None:
                    self.total_leaves += 1
                    self.node_branches[nkey] = self.node_branches.get(nkey, 0) + 1
                node[3] = (lz, s_out, push, full_pop)
                return
            nxt, rem = node[2].get(lz), bits.drop(rem, lz + 1)
            if nxt is None:
                self.total_leaves += 1
                self.node_branches[nkey] = self.node_branches.get(nkey, 0) + 1
                node[2][lz] = ["L", rem, s_out, push, full_pop]
                return
            parent, pkey, node = node, lz, nxt

    def _compose_res(
        self, t1: Tuple[int, SymBit, SymBit, SymBit], t2: Tuple[int, SymBit, SymBit, SymBit]
    ) -> Tuple[int, SymBit, SymBit, SymBit]:
        _, p1, pop1, rem1 = t1
        s2, p2, pop2, rem2 = t2
        bits = self.bits
        l1, l2 = p1.length, pop2.length
        if l2 <= l1:
            return s2, bits.cat(p2, bits.drop(p1, l2)), pop1, rem1
        return s2, p2, bits.cat(pop1, bits.drop(pop2, l1)), rem2

    def _eval_pow(self, base: _RawNode, rev: bool, exp: int, s: int, stk: SymBit) -> Tuple[int, SymBit, SymBit, SymBit]:
        if exp <= 0 or base is _RAW_ID:
            return s, SBIT_EMPTY, SBIT_EMPTY, stk
        if exp == 1:
            return self._eval_sub(base, rev, s, stk)
        half = exp >> 1
        t1 = self._eval_pow(base, rev, half, s, stk)
        s1, p1, _, rem1 = t1
        t2 = self._eval_pow(base, rev, exp - half, s1, self.bits.cat(p1, rem1))
        return self._compose_res(t1, t2)

    def _eval_sub(self, node: _RawNode, rev: bool, s: int, stk: SymBit) -> Tuple[int, SymBit, SymBit, SymBit]:
        self.total_subcalls += 1
        kind = node.kind
        if kind == "id":
            return s, SBIT_EMPTY, SBIT_EMPTY, stk
        if kind == "rev":
            assert node.left is not None
            return self._eval_sub(node.left, not rev, s, stk)
        lo, ts, sh = (node.lo, node.ts + node.sh, -node.sh) if rev else (node.lo, node.ts, node.sh)
        if s < lo or s >= ts:
            self.total_skips += 1
            return (s if s < lo else s + sh), SBIT_EMPTY, SBIT_EMPTY, stk
        if kind == "lift":
            assert node.left is not None
            s1, p, pop, rem = self._eval_sub(node.left, rev, s - node.m, stk)
            return s1 + node.m, p, pop, rem
        bits = self.bits
        if kind == "bshift":
            m, k = node.m, node.k
            if ((not node.towards_b) if rev else node.towards_b):
                r = s - m
                push = bits.mk_zeros(k) if r == 0 else bits.cat(bits.mk_zeros(k - r), SBIT_1)
                return m, push, SBIT_EMPTY, stk
            lz = stk.lead_zeros
            if lz >= k:
                return m, SBIT_EMPTY, bits.mk_zeros(k), bits.drop(stk, k)
            rem = SBIT_EMPTY if lz == stk.length else bits.drop(stk, lz + 1)
            return m + k - lz, SBIT_EMPTY, bits.cat(bits.mk_zeros(lz), SBIT_1), rem

        # Active cat or pow node: record distinct semantic subproblem (node, rev, s, stk) in R(D_trace, Q)!
        nkey = (node.uid, rev)
        self.nodes_visited.add(nkey)
        self.distinct_R.add((node.uid, rev, s, stk.length, stk.lead_zeros, stk.trail_ones, stk.h1, stk.h2))

        memo = node._memo_rev if rev else node._memo_fwd
        if memo is not None:
            hit = self._lookup(memo, s, stk)
            if hit is not None:
                return hit

        if kind == "pow":
            assert node.left is not None
            s2, tot_push, tot_pop, tot_rem = self._eval_pow(node.left, rev, node.exp, s, stk)
        else:
            assert node.left is not None and node.right is not None
            u1, r1, u2, r2 = (node.right, True, node.left, True) if rev else (node.left, False, node.right, False)
            t1 = self._eval_sub(u1, r1, s, stk)
            s1, p1, _, rem1 = t1
            t2 = self._eval_sub(u2, r2, s1, bits.cat(p1, rem1))
            s2, tot_push, tot_pop, tot_rem = self._compose_res(t1, t2)

        if memo is None:
            memo = {}
            setattr(node, "_memo_rev" if rev else "_memo_fwd", memo)
        self._insert(nkey, memo, s, tot_pop, s2, tot_push)
        return s2, tot_push, tot_pop, tot_rem

    def eval_base(self, node: _RawNode) -> Tuple[int, SymBit]:
        if node is _RAW_ID:
            return (0, SBIT_EMPTY)
        s_out, push, _, rem = self._eval_sub(node, False, 0, SBIT_EMPTY)
        out = self.bits.strip_ones(self.bits.cat(push, rem))
        if out.length > self.max_bit_len:
            self.max_bit_len = out.length
        return (s_out, out)

    def run_trace(self, trace: BKTrace) -> Dict[str, Any]:
        hmap = self.handles
        for op in trace.ops:
            kind = op[0]
            if kind == OP_NEW_BSHIFT:
                _, dst, m, k, tb, _ = op
                ts, sh = (m + k + 1, -k) if tb else (m + 1, k)
                hmap[dst] = _RawNode(dst, "bshift", m, ts, sh, m=m, k=k, towards_b=tb)
            elif kind == OP_COMPOSE:
                _, dst, a, b, _ = op
                na, nb = hmap[a], hmap[b]
                if na is _RAW_ID:
                    hmap[dst] = nb
                elif nb is _RAW_ID:
                    hmap[dst] = na
                else:
                    hmap[dst] = _RawNode(
                        dst, "cat",
                        na.lo if na.lo < nb.lo else nb.lo,
                        max(na.ts, nb.ts - na.sh),
                        na.sh + nb.sh,
                        left=na, right=nb,
                    )
            elif kind == OP_INVERSE:
                _, dst, a, _ = op
                na = hmap[a]
                if na is _RAW_ID:
                    hmap[dst] = _RAW_ID
                else:
                    hmap[dst] = _RawNode(dst, "rev", na.lo, na.ts + na.sh, -na.sh, left=na)
            elif kind == OP_LIFT:
                _, dst, a, d, _ = op
                na = hmap[a]
                if na is _RAW_ID:
                    hmap[dst] = _RAW_ID
                else:
                    hmap[dst] = _RawNode(dst, "lift", na.lo + d, na.ts + d, na.sh, m=d, left=na)
            elif kind == OP_POW:
                _, dst, a, e, _ = op
                na = hmap[a]
                if na is _RAW_ID or e == 0:
                    hmap[dst] = _RAW_ID
                elif e == 1:
                    hmap[dst] = na
                else:
                    sh = na.sh * e
                    ts = na.ts if na.sh >= 0 else na.ts + (e - 1) * (-na.sh)
                    hmap[dst] = _RawNode(dst, "pow", na.lo, ts, sh, exp=e, left=na)
            elif kind == OP_QUERY:
                _, qkind, a, b, _, expected = op
                if qkind == Q_BETA_SLOT0:
                    na = hmap[a]
                    if na is _RAW_ID or na.lo > 0:
                        got = True
                    elif na.ts == 0:
                        got = (na.sh == 0)
                    else:
                        got = (self.eval_base(na)[0] == 0)
                else:
                    na, nb = hmap[a], hmap[b]
                    if na is nb:
                        got = True
                    else:
                        pa = self.eval_base(na)
                        pb = self.eval_base(nb)
                        got = (pa[0] == pb[0]) and self.bits.eq(pa[1], pb[1])
                if got != expected:
                    self.mismatches += 1
            elif kind == OP_DROP:
                hmap.pop(op[1], None)

        u = max(1, trace.u_commits)
        r_cnt = len(self.distinct_R)
        b_tot = self.total_leaves
        b_max = max(self.node_branches.values()) if self.node_branches else 0
        return {
            "trace_R_distinct": r_cnt,
            "trace_R_per_u": round(r_cnt / u, 4),
            "trace_B_total": b_tot,
            "trace_B_per_u": round(b_tot / u, 4),
            "trace_B_max_node": b_max,
            "trace_nodes_visited": len(self.nodes_visited),
            "trace_subcalls": self.total_subcalls,
            "trace_hits": self.total_hits,
            "trace_skips": self.total_skips,
            "trace_max_bit_len": self.max_bit_len,
            "auditor_mismatches": self.mismatches,
        }


# =============================================================================
# Backend 1: `LS10-Baseline` (LSSafeRope + LSRopeEval Z-Trie + LocalBitOps + Jeż)
# =============================================================================

class _TrackedLocalBitOps(LocalBitOps):
    """LocalBitOps subclass with explicit Word-RAM `words_read` accounting."""

    def __init__(self, wt: _WordTracker) -> None:
        super().__init__(enable_jez_tier2=True, jez_det_budget=64, jez_len_threshold=1_000_000)
        self._wt = wt

    def _mk_raw(self, a: BitNode, b: BitNode) -> BitNode:
        self._wt.charge(4 + _pow_mod_words(b.length))
        self._wt.charge_ints(a.length, b.length)
        return super()._mk_raw(a, b)

    def mk_zeros(self, k: int) -> BitNode:
        self._wt.charge_int(k)
        return super().mk_zeros(k)

    def drop(self, s: BitNode, k: int) -> BitNode:
        self._wt.charge(2)
        self._wt.charge_int(k)
        return super().drop(s, k)

    def take(self, s: BitNode, k: int) -> BitNode:
        self._wt.charge(2)
        self._wt.charge_int(k)
        return super().take(s, k)

    def eq(self, a: BitNode, b: BitNode) -> bool:
        self._wt.charge(4)
        self._wt.charge_ints(a.length, b.length)
        j0 = self.jez_ops
        res = super().eq(a, b)
        dj = self.jez_ops - j0
        if dj > 0:
            self._wt.charge(2 * dj * word_cost(a.length))
        return res

    def lcp(self, a: BitNode, b: BitNode) -> int:
        self._wt.charge(4)
        self._wt.charge_ints(a.length, b.length)
        j0 = self.jez_ops
        res = super().lcp(a, b)
        dj = self.jez_ops - j0
        if dj > 0:
            self._wt.charge(2 * dj * word_cost(max(a.length, b.length)))
        return res


class _TrackedLSRopeEval(LSRopeEval):
    """LSRopeEval with exact `words_read` + `R_distinct` tracking."""

    def __init__(self, bits: LocalBitOps, wt: _WordTracker) -> None:
        super().__init__(bits, cache_k=0)
        self._wt = wt
        self.distinct_R: Set[Tuple[int, bool, int, int, int, int, int, int]] = set()

    def _eval_sub(self, node: LSSafeRope, rev: bool, s: int, stk: BitNode, cnt: List[int]):
        self._wt.charge(3)
        self._wt.charge_int(s)
        if node.kind == "cat":
            lo, ts = (node.lo, node.ts + node.sh) if rev else (node.lo, node.ts)
            if lo <= s < ts:
                self.distinct_R.add((id(node), rev, s, stk.length, stk.lead_zeros, stk.trail_ones, stk.h1, stk.h2))
        o0 = self.ops
        res = super()._eval_sub(node, rev, s, stk, cnt)
        # Charge remaining internal trie probe ops (avoiding double-count of the 1 call op)
        extra = self.ops - o0 - 1
        if extra > 0:
            self._wt.charge(2 * extra)
        return res


class LS10BaselineBackend:
    name = "LS10-Baseline"

    def __init__(self) -> None:
        self.wt = _WordTracker()
        self.bits = _TrackedLocalBitOps(self.wt)
        self.rops = LSSafeRopeOps(enable_fast=True, enable_dag_safe_avl=True)
        self.ev = _TrackedLSRopeEval(self.bits, self.wt)
        self.handles: Dict[int, LSSafeRope] = {ID_HANDLE: ROPE_ID}
        self._base_cache_evals = 0

    def new_bshift(self, dst: int, m: int, k: int, towards_b: bool) -> None:
        self.wt.charge_ints(m, k)
        self.wt.charge(2)
        self.handles[dst] = self.rops.mk_bshift(m, k, towards_b)

    def compose(self, dst: int, a: int, b: int) -> None:
        o0, s0 = self.rops.ops, self.rops.shift_ops
        self.handles[dst] = self.rops.cat(self.handles[a], self.handles[b])
        self.wt.charge(2 + 3 * ((self.rops.ops - o0) + (self.rops.shift_ops - s0)))

    def inverse(self, dst: int, a: int) -> None:
        o0, s0 = self.rops.ops, self.rops.shift_ops
        self.handles[dst] = self.rops.rev(self.handles[a])
        self.wt.charge(2 + 3 * ((self.rops.ops - o0) + (self.rops.shift_ops - s0)))

    def lift(self, dst: int, a: int, d: int) -> None:
        o0, s0 = self.rops.ops, self.rops.shift_ops
        self.wt.charge_int(d)
        self.handles[dst] = self.rops.lift(self.handles[a], d)
        self.wt.charge(2 + 3 * ((self.rops.ops - o0) + (self.rops.shift_ops - s0)))

    def pow(self, dst: int, a: int, e: int) -> None:
        self.wt.charge_int(e)
        base = self.handles[a]
        if base is ROPE_ID or e == 0:
            self.handles[dst] = ROPE_ID
            return
        if e == 1:
            self.handles[dst] = base
            return
        o0, s0 = self.rops.ops, self.rops.shift_ops
        res = ROPE_ID
        cur = base
        rem = e
        while rem > 0:
            if rem & 1:
                res = cur if res is ROPE_ID else self.rops.cat(res, cur)
            rem >>= 1
            if rem:
                cur = self.rops.cat(cur, cur)
        self.handles[dst] = res
        self.wt.charge(2 + 3 * ((self.rops.ops - o0) + (self.rops.shift_ops - s0)))

    def query(self, qkind: str, a: int, b: int) -> bool:
        self.wt.charge(2)
        if qkind == Q_BETA_SLOT0:
            rw = self.handles[a]
            if rw is ROPE_ID or rw.lo > 0:
                self.ev.ops += 1
                self.wt.charge(2)
                return True
            if rw.ts == 0:
                self.ev.ops += 1
                self.wt.charge(2)
                return rw.sh == 0
            pt, _, _ = self.ev.eval_point(rw, (0, BIT_EMPTY))
            return pt[0] == 0
        # Q_DUP_EQ
        ra, rb = self.handles[a], self.handles[b]
        if ra is rb:
            self.ev.ops += 1
            self.wt.charge(1)
            return True
        pa, _, _ = self.ev.eval_point(ra, (0, BIT_EMPTY))
        pb, _, _ = self.ev.eval_point(rb, (0, BIT_EMPTY))
        self.wt.charge_ints(pa[0], pb[0])
        return (pa[0] == pb[0]) and self.bits.eq(pa[1], pb[1])

    def drop(self, obj_id: int) -> None:
        self.handles.pop(obj_id, None)
        self.wt.charge(1)

    def get_metrics(self) -> Dict[str, Any]:
        t_bk = self.rops.ops + self.rops.shift_ops + self.ev.ops + self.bits.ops
        return {
            "T_BK": t_bk,
            "rope_ops": self.rops.ops + self.rops.shift_ops,
            "eval_ops": self.ev.ops,
            "bit_ops": self.bits.ops,
            "jez_ops": self.bits.jez_ops,
            "words_read": self.wt.words_read,
            "max_int_bits": self.wt.max_int_bits,
            "R_distinct": len(self.ev.distinct_R),
            "B_total": self.ev.total_leaves,
            "max_bit_len": self.ev.max_bit_len,
            "eval_calls": self.ev.total_calls,
            "eval_hits": self.ev.total_hits,
            "alloc_ropes": self.rops.allocated,
            "alloc_bits": self.bits.allocated,
        }


# =============================================================================
# Backend 2: `P3b-Det` (Pure-F+ Trajectory + Pow Orbit-Jump + SymBit + Det Jeż)
# =============================================================================

class _TrackedSymBitOps(SymBitOps):
    """SymBitOps with explicit 64-bit Word-RAM `words_read` accounting."""

    def __init__(self, wt: _WordTracker, enable_jez_tier2: bool = True, kr_only: bool = False) -> None:
        super().__init__(enable_jez_tier2=enable_jez_tier2, eq_det_budget=32, enable_eq_memo=True)
        self._wt = wt
        self.kr_only = kr_only

    def mk_lit(self, val: int, length: int) -> SymBit:
        self._wt.charge(2)
        return super().mk_lit(val, length)

    def mk_repeat(self, base: SymBit, count: int) -> SymBit:
        self._wt.charge(3 + _pow_mod_words(base.length) + _pow_mod_words(count))
        self._wt.charge_ints(base.length, count)
        return super().mk_repeat(base, count)

    def _mk_cat_node(self, a: SymBit, b: SymBit) -> SymBit:
        self._wt.charge(4 + _pow_mod_words(b.length))
        self._wt.charge_ints(a.length, b.length)
        return super()._mk_cat_node(a, b)

    def drop(self, s: SymBit, k: int) -> SymBit:
        self._wt.charge(2)
        self._wt.charge_int(k)
        return super().drop(s, k)

    def take(self, s: SymBit, k: int) -> SymBit:
        self._wt.charge(2)
        self._wt.charge_int(k)
        return super().take(s, k)

    def eq(self, a: SymBit, b: SymBit) -> bool:
        self._wt.charge(4)
        self._wt.charge_ints(a.length, b.length)
        if self.kr_only:
            self.ops += 1
            self.eq_calls += 1
            if a is b:
                self.eq_ptr_hits += 1
                return True
            if (
                a.length != b.length
                or a.lead_zeros != b.lead_zeros
                or a.trail_zeros != b.trail_zeros
                or a.trail_ones != b.trail_ones
                or a.h1 != b.h1
                or a.h2 != b.h2
            ):
                return False
            return True
        j0 = self.jez_ops
        res = super().eq(a, b)
        dj = self.jez_ops - j0
        if dj > 0:
            self._wt.charge(2 * dj * word_cost(a.length))
        return res

    def lcp(self, a: SymBit, b: SymBit) -> int:
        self._wt.charge(4)
        self._wt.charge_ints(a.length, b.length)
        j0 = self.jez_ops
        res = super().lcp(a, b)
        dj = self.jez_ops - j0
        if dj > 0:
            self._wt.charge(2 * dj * word_cost(max(a.length, b.length)))
        return res


class _TrackedP3bEval(P3bRopeEval):
    """P3bRopeEval with exact `words_read` and `R_distinct` accounting."""

    def __init__(self, bits: SymBitOps, wt: _WordTracker) -> None:
        super().__init__(bits, enable_orbit_jump=True)
        self._wt = wt
        self.distinct_R: Set[Tuple[int, bool, int, int, int, int, int, int]] = set()

    def _eval_sub(self, node: P3bRope, rev: bool, s: int, stk: SymBit, cnt: List[int]):
        self._wt.charge(3)
        self._wt.charge_int(s)
        if node.kind in ("cat", "pow"):
            lo, ts = (node.lo, node.ts + node.sh) if rev else (node.lo, node.ts)
            if lo <= s < ts:
                self.distinct_R.add((node.uid, rev, s, stk.length, stk.lead_zeros, stk.trail_ones, stk.h1, stk.h2))
        o0 = self.ops
        res = super()._eval_sub(node, rev, s, stk, cnt)
        extra = self.ops - o0 - 1
        if extra > 0:
            self._wt.charge(2 * extra)
        return res


class P3bDetBackend:
    name = "P3b-Det"

    def __init__(self, kr_only: bool = False) -> None:
        self.wt = _WordTracker()
        self.bits = _TrackedSymBitOps(self.wt, enable_jez_tier2=(not kr_only), kr_only=kr_only)
        self.rops = P3bRopeOps(
            enable_pow=True,
            enable_boundary_cancel=True,
            enable_intern=True,
            enable_dag_safe_avl=True,
        )
        self.ev = _TrackedP3bEval(self.bits, self.wt)
        self.handles: Dict[int, P3bRope] = {ID_HANDLE: P3B_ID}
        self.stab_cancels = 0

    def new_bshift(self, dst: int, m: int, k: int, towards_b: bool) -> None:
        self.wt.charge_ints(m, k)
        self.wt.charge(2)
        self.handles[dst] = self.rops.mk_bshift(m, k, towards_b)

    def compose(self, dst: int, a: int, b: int) -> None:
        o0 = self.rops.ops
        self.handles[dst] = self.rops.cat(self.handles[a], self.handles[b])
        self.wt.charge(2 + 3 * (self.rops.ops - o0))

    def inverse(self, dst: int, a: int) -> None:
        o0 = self.rops.ops
        self.handles[dst] = self.rops.rev(self.handles[a])
        self.wt.charge(2 + 3 * (self.rops.ops - o0))

    def lift(self, dst: int, a: int, d: int) -> None:
        o0 = self.rops.ops
        self.wt.charge_int(d)
        self.handles[dst] = self.rops.lift(self.handles[a], d)
        self.wt.charge(2 + 3 * (self.rops.ops - o0))

    def pow(self, dst: int, a: int, e: int) -> None:
        o0 = self.rops.ops
        self.wt.charge_int(e)
        self.handles[dst] = self.rops.mk_pow(self.handles[a], e)
        self.wt.charge(2 + 3 * (self.rops.ops - o0))

    def query(self, qkind: str, a: int, b: int) -> bool:
        self.wt.charge(2)
        if qkind == Q_BETA_SLOT0:
            rw = self.handles[a]
            if rw is P3B_ID or rw.lo > 0:
                self.ev.ops += 1
                self.wt.charge(2)
                return True
            if rw.ts == 0:
                self.ev.ops += 1
                self.wt.charge(2)
                return rw.sh == 0
            pt = self.ev.eval_from_base(rw)
            self.wt.charge_int(pt[0])
            return pt[0] == 0
        # Q_DUP_EQ
        ra, rb = self.handles[a], self.handles[b]
        if ra is rb:
            self.stab_cancels += 1
            self.ev.ops += 1
            self.wt.charge(1)
            return True
        o0 = self.rops.ops
        w_loop = self.rops.cat(ra, self.rops.rev(rb))
        self.wt.charge(3 * (self.rops.ops - o0))
        if w_loop is P3B_ID or w_loop.lo > 0 or (w_loop.ts == 0 and w_loop.sh == 0):
            self.stab_cancels += 1
            self.ev.ops += 1
            self.wt.charge(2)
            return True
        if w_loop.ts == 0 and w_loop.sh != 0:
            self.stab_cancels += 1
            self.ev.ops += 1
            self.wt.charge(2)
            return False
        pta = self.ev.eval_from_base(ra)
        ptb = self.ev.eval_from_base(rb)
        self.wt.charge_ints(pta[0], ptb[0])
        return (pta[0] == ptb[0]) and self.bits.eq(pta[1], ptb[1])

    def drop(self, obj_id: int) -> None:
        self.handles.pop(obj_id, None)
        self.wt.charge(1)

    def get_metrics(self) -> Dict[str, Any]:
        t_bk = self.rops.ops + self.ev.ops + self.bits.ops
        return {
            "T_BK": t_bk,
            "rope_ops": self.rops.ops,
            "eval_ops": self.ev.ops,
            "bit_ops": self.bits.ops,
            "jez_ops": self.bits.jez_ops,
            "words_read": self.wt.words_read,
            "max_int_bits": self.wt.max_int_bits,
            "R_distinct": len(self.ev.distinct_R),
            "B_total": self.ev.total_leaves,
            "max_bit_len": self.ev.max_bit_len,
            "eval_calls": self.ev.total_calls,
            "eval_hits": self.ev.total_hits,
            "alloc_ropes": self.rops.allocated,
            "alloc_bits": self.bits.allocated,
            "pow_nodes": self.rops.pow_nodes_created,
            "pow_jumps": (
                self.ev.pow_jumps_fixed
                + self.ev.pow_jumps_shift
                + self.ev.pow_jumps_contract
                + self.ev.pow_jumps_expand
            ),
            "stab_cancels": self.stab_cancels,
        }


# =============================================================================
# Backend 3: `Weighted-Tarjan-DAG`
#   (Tarjan Path Compression + WordRLE64+Jeż + Hash-First Wide-Only Intervals)
# =============================================================================

class _WordRLEJezBitOps(WordRLEBitOps):
    """WordRLEBitOps upgraded with explicit `words_read` accounting AND deterministic
    Jeż Tier-2 fallback so it stays fast and exact on huge non-RLE SLPs."""

    def __init__(self, wt: _WordTracker) -> None:
        super().__init__()
        self._wt = wt
        self._jez: Optional[JezRecompBitOps] = None
        self._jez_map: Dict[int, Tuple[Any, LCNode]] = {}
        self._eq_true_safe: Dict[Tuple[int, int], Tuple[Any, Any]] = {}

    def _pow_sum(self, k: int) -> Tuple[int, int]:
        if k > 64 and k not in self._pow_cache:
            self._wt.charge(_pow_mod_words(k))
        return super()._pow_sum(k)

    def _join_raw(self, a: WRBitNode, b: WRBitNode) -> WRBitNode:
        self._wt.charge(4)
        self._wt.charge_ints(a.length, b.length)
        return super()._join_raw(a, b)

    def mk_zeros(self, k: int) -> Any:
        self._wt.charge_int(k)
        return super().mk_zeros(k)

    def mk_ones(self, k: int) -> Any:
        self._wt.charge_int(k)
        return super().mk_ones(k)

    def drop(self, a: Any, n: int) -> Any:
        self._wt.charge(2)
        self._wt.charge_int(n)
        return super().drop(a, n)

    def take(self, a: Any, n: int) -> Any:
        self._wt.charge(2)
        self._wt.charge_int(n)
        return super().take(a, n)

    def _get_jez(self) -> JezRecompBitOps:
        if self._jez is None:
            self._jez = JezRecompBitOps()
        return self._jez

    def _to_jez(self, nd: Any, jez: JezRecompBitOps) -> LCNode:
        nd = self._norm(nd)
        if nd is BIT_EMPTY or nd.length == 0:
            return jez.EMPTY
        k = id(nd)
        hit = self._jez_map.get(k)
        if hit is not None and hit[0] is nd:
            return hit[1]
        if nd.kind == "z":
            lc = jez.mk_zeros(nd.length)
        elif nd.kind == "o":
            lc = jez.mk_ones(nd.length)
        elif nd.kind == "w":
            lc = jez.from_str(format(nd.val, f"0{nd.length}b"))
        else:
            assert nd.left is not None and nd.right is not None
            lc = jez.cat(self._to_jez(nd.left, jez), self._to_jez(nd.right, jez))
        self._jez_map[k] = (nd, lc)
        return lc

    def _jez_eq(self, a: Any, b: Any) -> bool:
        self.jez_eq_upgrades += 1
        jez = self._get_jez()
        j0 = jez.ops
        ja = self._to_jez(a, jez)
        jb = self._to_jez(b, jez)
        res = (ja is jb)
        delta = (jez.ops - j0) + 1
        self.jez_ops += delta
        self.ops += delta
        self._wt.charge(2 * delta * word_cost(a.length))
        return res

    def _jez_lcp(self, a: Any, b: Any) -> int:
        self.jez_lcp_upgrades += 1
        jez = self._get_jez()
        j0 = jez.ops
        ja = self._to_jez(a, jez)
        jb = self._to_jez(b, jez)
        res = jez.lcp(ja, jb)
        delta = jez.ops - j0
        self.jez_ops += delta
        self.ops += delta
        self._wt.charge(2 * delta * word_cost(max(a.length, b.length)))
        return res

    def eq(self, a: Any, b: Any) -> bool:
        self.ops += 1
        self._wt.charge(4)
        a = self._norm(a)
        b = self._norm(b)
        if a is b:
            return True
        if a is BIT_EMPTY or b is BIT_EMPTY:
            return False
        self._wt.charge_ints(a.length, b.length)
        if (
            a.length != b.length
            or a.lead_zeros != b.lead_zeros
            or a.trail_ones != b.trail_ones
            or a.trail_zeros != b.trail_zeros
        ):
            return False
        if a.length <= 64 and a.kind == "w" and b.kind == "w":
            return a.val == b.val
        if a.lead_zeros == a.length or a.trail_ones == a.length:
            return True
        if a.hash64 != b.hash64:
            return False
        ia, ib = id(a), id(b)
        pair = (ia, ib) if ia < ib else (ib, ia)
        cached = self._eq_true_safe.get(pair)
        if cached is not None and ((cached[0] is a and cached[1] is b) or (cached[0] is b and cached[1] is a)):
            return True
        self.eq_det_calls += 1
        if a.length >= 2048:
            ok = self._jez_eq(a, b)
        else:
            ok = self.lcp(a, b) == a.length
        if ok:
            if len(self._eq_true_safe) > 50_000:
                self._eq_true_safe.clear()
            self._eq_true_safe[pair] = (a, b)
        return ok

    def lcp(self, a: Any, b: Any) -> int:
        a = self._norm(a)
        b = self._norm(b)
        if a is BIT_EMPTY or b is BIT_EMPTY:
            return 0
        self._wt.charge(4)
        ml = a.length if a.length < b.length else b.length
        if ml >= 1_000_000 and a is not b and a.lead_zeros == b.lead_zeros:
            return self._jez_lcp(a, b)
        o0 = self.ops
        res = super().lcp(a, b)
        self._wt.charge(2 * max(0, self.ops - o0))
        return res


class WeightedTarjanSymIntEval:
    """Weighted Tarjan Path Compression (`_t_par` + `_skip_par` + `_uncond_term`)
    fused with `Hash-First Wide-Only` Symbolic Affine Intervals (`[lo_v, hi_v) -> delta`
    stored ONLY when `hi_v - lo_v >= 2`, probed AFTER O(1) slot hash lookup) +
    Single-Leaf Fast Cache + Z-Node Patricia Trie."""

    def __init__(self, bits: _WordRLEJezBitOps, wt: _WordTracker) -> None:
        self.bits = bits
        self._wt = wt
        self.ops = 0
        self.total_evals = 0
        self.total_calls = 0
        self.total_hits = 0
        self.total_skips = 0
        self.total_splits = 0
        self.total_leaves = 0
        self.tarjan_compressions = 0
        self.tarjan_uncond_hits = 0
        self.interval_hits = 0
        self.interval_inserts = 0
        self.max_bit_len = 0
        self.max_pop_len = 0

        self._node_refs: Dict[int, LSSafeRope] = {}
        self._uncond_term: Dict[Tuple[int, bool, int], Tuple[int, Any]] = {}
        self._t_par: Dict[Tuple[int, bool, int], Tuple[Tuple[int, bool, int], int]] = {}
        self._skip_par: Dict[Tuple[int, bool, int], Tuple[Tuple[int, bool, int], int]] = {}
        self._single_leaf: Dict[Tuple[int, bool, int], Tuple[Any, int, Any]] = {}
        self._trie_roots: Dict[Tuple[int, bool, int], list] = {}
        self._wide_ivs: Dict[Tuple[int, bool], List[List[int]]] = {}  # (id(node), rev) -> sorted disjoint [lo, hi, delta]
        self.distinct_R: Set[Tuple[int, bool, int, int, int, int, int]] = set()

    def _rec_len(self, pop: Any, push: Any) -> None:
        if pop.length > self.max_pop_len:
            self.max_pop_len = pop.length
        if push.length > self.max_bit_len:
            self.max_bit_len = push.length

    def _iv_lookup(self, ivs: List[List[int]], s: int) -> Optional[Tuple[int, int, int]]:
        lo_i, hi_i = 0, len(ivs) - 1
        while lo_i <= hi_i:
            self.ops += 1
            self._wt.charge(2)
            mid = (lo_i + hi_i) >> 1
            entry = ivs[mid]
            if s < entry[0]:
                hi_i = mid - 1
            elif s >= entry[1]:
                lo_i = mid + 1
            else:
                return entry[0], entry[1], entry[2]
        return None

    def _iv_insert(self, nkey: Tuple[int, bool], lo_v: int, hi_v: int, delta: int) -> None:
        ivs = self._wide_ivs.get(nkey)
        if ivs is None:
            self._wide_ivs[nkey] = [[lo_v, hi_v, delta]]
            self.ops += 1
            self._wt.charge(3)
            self.total_leaves += 1
            self.interval_inserts += 1
            return
        self.interval_inserts += 1
        lo_i, hi_i = 0, len(ivs)
        while lo_i < hi_i:
            self.ops += 1
            self._wt.charge(2)
            mid = (lo_i + hi_i) >> 1
            if ivs[mid][0] < lo_v:
                lo_i = mid + 1
            else:
                hi_i = mid
        idx = lo_i
        merged = False
        new_lo, new_hi = lo_v, hi_v
        if idx > 0:
            prev = ivs[idx - 1]
            if prev[1] > new_lo or (prev[1] == new_lo and prev[2] == delta):
                new_lo = prev[0]
                if prev[1] > new_hi:
                    new_hi = prev[1]
                prev[1] = new_hi
                idx -= 1
                merged = True
                self.ops += 1
                self._wt.charge(2)
        if not merged:
            ivs.insert(idx, [new_lo, new_hi, delta])
            self.total_leaves += 1
            shift = len(ivs) - idx
            self.ops += shift
            self._wt.charge(2 * shift)
        cur = ivs[idx]
        while idx + 1 < len(ivs):
            nxt = ivs[idx + 1]
            if cur[1] > nxt[0] or (cur[1] == nxt[0] and nxt[2] == delta):
                if nxt[1] > cur[1]:
                    cur[1] = nxt[1]
                ivs.pop(idx + 1)
                self.total_leaves -= 1
                shift = len(ivs) - idx + 1
                self.ops += shift
                self._wt.charge(2 * shift)
            else:
                break

    def _trie_lookup(self, root: list, stk: Any) -> Optional[Tuple[int, Any, Any, Any]]:
        bits = self.bits
        node: Optional[list] = root
        cur = stk
        while node is not None:
            self.ops += 1
            self._wt.charge(2)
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
        self._wt.charge(2)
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
            self._wt.charge(2)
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
            self._wt.charge(2)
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
                self._wt.charge(2)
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
                self._wt.charge(2)
                continue
            if cur_nd.kind == "lift":
                lo, ts, _ = (cur_nd.lo, cur_nd.ts + cur_nd.sh, -cur_nd.sh) if cur_r else (cur_nd.lo, cur_nd.ts, cur_nd.sh)
                if cur_s < lo or cur_s >= ts:
                    break
                assert cur_nd.left is not None
                chain.append((ck, cur_nd.m))
                cur_nd, cur_s = cur_nd.left, cur_s - cur_nd.m
                self.ops += 1
                self._wt.charge(2)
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
        path: List[Tuple[Tuple[int, bool, int], int]] = []
        cur = key
        while True:
            if cur in self._skip_par:
                self.ops += 1
                self._wt.charge(2)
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
                self._wt.charge(2)
                self._skip_par[k_i] = (root, acc)
        return root, acc

    def _eval_sub(
        self, node: LSSafeRope, rev: bool, s: int, stk: Any
    ) -> Tuple[int, Any, Any, Any, int, int]:
        bits = self.bits
        self.total_calls += 1
        self.ops += 1
        self._wt.charge(3)
        self._wt.charge_int(s)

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
                    return res_s, ut[1], BIT_EMPTY, stk, s, s + 1
                if rnode.kind == "id":
                    self._uncond_term[rk] = (rs, BIT_EMPTY)
                    res_s = rs + exit_add
                    self._uncond_term[key_orig] = (res_s, BIT_EMPTY)
                    return res_s, BIT_EMPTY, BIT_EMPTY, stk, NEG_INF, INF
                lo, ts, sh = (rnode.lo, rnode.ts + rnode.sh, -rnode.sh) if rrev else (rnode.lo, rnode.ts, rnode.sh)
                if rs < lo:
                    self.total_skips += 1
                    self._uncond_term[rk] = (rs, BIT_EMPTY)
                    res_s = rs + exit_add
                    self._uncond_term[key_orig] = (res_s, BIT_EMPTY)
                    return res_s, BIT_EMPTY, BIT_EMPTY, stk, NEG_INF, _shift_bound(lo, exit_add)
                if rs >= ts:
                    self.total_skips += 1
                    s_sk = rs + sh
                    self._uncond_term[rk] = (s_sk, BIT_EMPTY)
                    res_s = s_sk + exit_add
                    self._uncond_term[key_orig] = (res_s, BIT_EMPTY)
                    return res_s, BIT_EMPTY, BIT_EMPTY, stk, _shift_bound(ts, exit_add), INF
                s_out, p, pop, rem, lo1, hi1 = self._eval_sub(rnode, rrev, rs, stk)
                if (pop is BIT_EMPTY or pop.length == 0) and rk in self._uncond_term:
                    self._uncond_term[key_orig] = (s_out + exit_add, p)
                return s_out + exit_add, p, pop, rem, _shift_bound(lo1, exit_add), _shift_bound(hi1, exit_add)

        key = (id(node), rev, s)
        self._node_refs[key[0]] = node

        ut = self._uncond_term.get(key)
        if ut is not None:
            self.tarjan_uncond_hits += 1
            return ut[0], ut[1], BIT_EMPTY, stk, s, s + 1

        kind = node.kind
        if kind == "id":
            self._uncond_term[key] = (s, BIT_EMPTY)
            return s, BIT_EMPTY, BIT_EMPTY, stk, NEG_INF, INF

        lo, ts, sh = (node.lo, node.ts + node.sh, -node.sh) if rev else (node.lo, node.ts, node.sh)
        if s < lo:
            self.total_skips += 1
            self._uncond_term[key] = (s, BIT_EMPTY)
            return s, BIT_EMPTY, BIT_EMPTY, stk, NEG_INF, lo
        if s >= ts:
            self.total_skips += 1
            s_sk = s + sh
            self._uncond_term[key] = (s_sk, BIT_EMPTY)
            return s_sk, BIT_EMPTY, BIT_EMPTY, stk, ts, INF

        if kind == "bshift":
            m, k = node.m, node.k
            if (not node.towards_b) if rev else node.towards_b:
                r = s - m
                push = bits.mk_zeros(k) if r == 0 else bits.cat(bits.mk_zeros(k - r), bits.BIT_1)
                self._rec_len(BIT_EMPTY, push)
                self._uncond_term[key] = (m, push)
                return m, push, BIT_EMPTY, stk, s, s + 1
            lz = stk.lead_zeros
            if lz >= k:
                pop = bits.mk_zeros(k)
                self._rec_len(pop, BIT_EMPTY)
                return m, BIT_EMPTY, pop, bits.drop(stk, k), s, s + 1
            rem = BIT_EMPTY if lz == stk.length else bits.drop(stk, lz + 1)
            pop = bits.cat(bits.mk_zeros(lz), bits.BIT_1)
            self._rec_len(pop, BIT_EMPTY)
            return m + k - lz, BIT_EMPTY, pop, rem, s, s + 1

        # Active `cat` node: record distinct subproblem
        h64 = 0 if stk is BIT_EMPTY else stk.hash64
        self.distinct_R.add((id(node), rev, s, stk.length, stk.lead_zeros, stk.trail_ones, h64))

        # Hash-First lookup: O(1) single-leaf or per-slot Z-trie FIRST, then Wide-Only symbolic interval!
        sl = self._single_leaf.get(key)
        if sl is not None:
            pop0, s0_out, push0 = sl
            ok, rem0 = bits.matches_comp(stk, pop0)
            if ok:
                self.total_hits += 1
                return s0_out, push0, pop0, rem0, s, s + 1
        else:
            tr = self._trie_roots.get(key)
            if tr is not None:
                hit = self._trie_lookup(tr, stk)
                if hit is not None:
                    self.total_hits += 1
                    return hit[0], hit[1], hit[2], hit[3], s, s + 1

        nkey = (id(node), rev)
        ivs = self._wide_ivs.get(nkey)
        if ivs:
            iv_hit = self._iv_lookup(ivs, s)
            if iv_hit is not None:
                hlo, hhi, hdelta = iv_hit
                self.total_hits += 1
                self.interval_hits += 1
                return s + hdelta, BIT_EMPTY, BIT_EMPTY, stk, hlo, hhi

        # Cache MISS: Tarjan `_skip_par` fast path across unconditional skip spines
        if key in self._skip_par:
            rk, ex = self._tarjan_find_skip_miss(key)
            rnode = self._node_refs[rk[0]]
            s2, p2, pop2, rem2, _, _ = self._eval_sub(rnode, rk[1], rk[2], stk)
            s2 += ex
            if (pop2 is BIT_EMPTY or pop2.length == 0) and rk in self._uncond_term:
                self._rec_len(BIT_EMPTY, p2)
                self._uncond_term[key] = (s2, p2)
            else:
                self._trie_insert(key, pop2, s2, p2)
            return s2, p2, pop2, rem2, s, s + 1

        assert node.left is not None and node.right is not None
        u1, r1, u2, r2 = (node.right, True, node.left, True) if rev else (node.left, False, node.right, False)
        k1 = (id(u1), r1, s)
        self._node_refs[k1[0]] = u1

        s1, p1, pop1, rem1, lo1, hi1 = self._eval_sub(u1, r1, s, stk)

        if (pop1 is BIT_EMPTY or pop1.length == 0) and (p1 is BIT_EMPTY or p1.length == 0) and (k1 in self._uncond_term):
            k2 = (id(u2), r2, s1)
            self._node_refs[k2[0]] = u2
            self._skip_par[key] = (k2, 0)
            rk, ex = self._tarjan_find_skip_miss(key)
            rnode = self._node_refs[rk[0]]
            s2, p2, pop2, rem2, lo2, hi2 = self._eval_sub(rnode, rk[1], rk[2], rem1)
            s2 += ex
            # Wide interval valid only if direct step (ex == 0 and rk == k2)
            if rk == k2 and ex == 0:
                lo_v, hi_v = _intersect_cat_intervals(lo1, hi1, s1 - s, lo2, hi2)
            else:
                lo_v, hi_v = s, s + 1
            if (pop2 is BIT_EMPTY or pop2.length == 0) and (p2 is BIT_EMPTY or p2.length == 0) and (hi_v - lo_v >= 2):
                self._iv_insert(nkey, lo_v, hi_v, s2 - s)
            elif (pop2 is BIT_EMPTY or pop2.length == 0) and rk in self._uncond_term:
                self._rec_len(BIT_EMPTY, p2)
                self._uncond_term[key] = (s2, p2)
            else:
                self._trie_insert(key, pop2, s2, p2)
            return s2, p2, pop2, rem2, lo_v, hi_v

        stk2 = rem1 if (p1 is BIT_EMPTY or p1.length == 0) else bits.cat(p1, rem1)
        s2, p2, pop2, rem2, lo2, hi2 = self._eval_sub(u2, r2, s1, stk2)
        k2 = (id(u2), r2, s1)
        lo_v, hi_v = _intersect_cat_intervals(lo1, hi1, s1 - s, lo2, hi2)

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

        if (tot_pop is BIT_EMPTY or tot_pop.length == 0) and (tot_push is BIT_EMPTY or tot_push.length == 0) and (hi_v - lo_v >= 2):
            self._iv_insert(nkey, lo_v, hi_v, s2 - s)
            return s2, BIT_EMPTY, BIT_EMPTY, tot_rem, lo_v, hi_v

        if (tot_pop is BIT_EMPTY or tot_pop.length == 0) and (k1 in self._uncond_term) and (l2 <= l1 and (l2 == 0 or k2 in self._uncond_term)):
            self._rec_len(BIT_EMPTY, tot_push)
            self._uncond_term[key] = (s2, tot_push)
            return s2, tot_push, BIT_EMPTY, tot_rem, lo_v, hi_v

        self._trie_insert(key, tot_pop, s2, tot_push)
        return s2, tot_push, tot_pop, tot_rem, lo_v, hi_v

    def eval_point(self, rope: LSSafeRope, pt: Tuple[int, Any]) -> Tuple[int, Any]:
        self.total_evals += 1
        if rope.kind == "id":
            self.total_calls += 1
            self.ops += 1
            return pt
        s_out, push, _, rem, _, _ = self._eval_sub(rope, False, pt[0], self.bits._norm(pt[1]))
        out_raw = rem if (push is BIT_EMPTY or push.length == 0) else self.bits.cat(push, rem)
        out_slp = self.bits.strip_ones(out_raw)
        if out_slp.length > self.max_bit_len:
            self.max_bit_len = out_slp.length
        return (s_out, out_slp)


class WeightedTarjanDAGBackend:
    name = "Weighted-Tarjan-DAG"

    def __init__(self) -> None:
        self.wt = _WordTracker()
        self.bits = _WordRLEJezBitOps(self.wt)
        self.rops = LSSafeRopeOps(enable_fast=True, enable_dag_safe_avl=True)
        self.ev = WeightedTarjanSymIntEval(self.bits, self.wt)
        self.handles: Dict[int, LSSafeRope] = {ID_HANDLE: ROPE_ID}
        self._base_pt_cache: Dict[int, Tuple[LSSafeRope, Tuple[int, Any]]] = {}

    def new_bshift(self, dst: int, m: int, k: int, towards_b: bool) -> None:
        self.wt.charge_ints(m, k)
        self.wt.charge(2)
        self.handles[dst] = self.rops.mk_bshift(m, k, towards_b)

    def compose(self, dst: int, a: int, b: int) -> None:
        o0, s0 = self.rops.ops, self.rops.shift_ops
        self.handles[dst] = self.rops.cat(self.handles[a], self.handles[b])
        self.wt.charge(2 + 3 * ((self.rops.ops - o0) + (self.rops.shift_ops - s0)))

    def inverse(self, dst: int, a: int) -> None:
        o0, s0 = self.rops.ops, self.rops.shift_ops
        self.handles[dst] = self.rops.rev(self.handles[a])
        self.wt.charge(2 + 3 * ((self.rops.ops - o0) + (self.rops.shift_ops - s0)))

    def lift(self, dst: int, a: int, d: int) -> None:
        o0, s0 = self.rops.ops, self.rops.shift_ops
        self.wt.charge_int(d)
        self.handles[dst] = self.rops.lift(self.handles[a], d)
        self.wt.charge(2 + 3 * ((self.rops.ops - o0) + (self.rops.shift_ops - s0)))

    def pow(self, dst: int, a: int, e: int) -> None:
        self.wt.charge_int(e)
        base = self.handles[a]
        if base is ROPE_ID or e == 0:
            self.handles[dst] = ROPE_ID
            return
        if e == 1:
            self.handles[dst] = base
            return
        o0, s0 = self.rops.ops, self.rops.shift_ops
        res = ROPE_ID
        cur = base
        rem = e
        while rem > 0:
            if rem & 1:
                res = cur if res is ROPE_ID else self.rops.cat(res, cur)
            rem >>= 1
            if rem:
                cur = self.rops.cat(cur, cur)
        self.handles[dst] = res
        self.wt.charge(2 + 3 * ((self.rops.ops - o0) + (self.rops.shift_ops - s0)))

    def _eval_base(self, r: LSSafeRope) -> Tuple[int, Any]:
        if r is ROPE_ID:
            self.ev.ops += 1
            return (0, BIT_EMPTY)
        rid = id(r)
        hit = self._base_pt_cache.get(rid)
        if hit is not None and hit[0] is r:
            self.ev.ops += 1
            self.wt.charge(2)
            return hit[1]
        pt = self.ev.eval_point(r, (0, BIT_EMPTY))
        self._base_pt_cache[rid] = (r, pt)
        return pt

    def query(self, qkind: str, a: int, b: int) -> bool:
        self.wt.charge(2)
        if qkind == Q_BETA_SLOT0:
            rw = self.handles[a]
            if rw is ROPE_ID or rw.lo > 0:
                self.ev.ops += 1
                self.wt.charge(2)
                return True
            if rw.ts == 0:
                self.ev.ops += 1
                self.wt.charge(2)
                return rw.sh == 0
            pt = self._eval_base(rw)
            self.wt.charge_int(pt[0])
            return pt[0] == 0
        ra, rb = self.handles[a], self.handles[b]
        if ra is rb:
            self.ev.ops += 1
            self.wt.charge(1)
            return True
        pa = self._eval_base(ra)
        pb = self._eval_base(rb)
        self.wt.charge_ints(pa[0], pb[0])
        return (pa[0] == pb[0]) and self.bits.eq(pa[1], pb[1])

    def drop(self, obj_id: int) -> None:
        r = self.handles.pop(obj_id, None)
        if r is not None:
            self._base_pt_cache.pop(id(r), None)
        self.wt.charge(1)

    def get_metrics(self) -> Dict[str, Any]:
        t_bk = self.rops.ops + self.rops.shift_ops + self.ev.ops + self.bits.ops
        return {
            "T_BK": t_bk,
            "rope_ops": self.rops.ops + self.rops.shift_ops,
            "eval_ops": self.ev.ops,
            "bit_ops": self.bits.ops,
            "jez_ops": self.bits.jez_ops,
            "words_read": self.wt.words_read,
            "max_int_bits": self.wt.max_int_bits,
            "R_distinct": len(self.ev.distinct_R),
            "B_total": self.ev.total_leaves,
            "max_bit_len": self.ev.max_bit_len,
            "eval_calls": self.ev.total_calls,
            "eval_hits": self.ev.total_hits,
            "tarjan_compressions": self.ev.tarjan_compressions,
            "tarjan_uncond_hits": self.ev.tarjan_uncond_hits,
            "interval_hits": self.ev.interval_hits,
            "interval_inserts": self.ev.interval_inserts,
            "alloc_ropes": self.rops.allocated,
            "alloc_bits": self.bits.allocated,
        }


# =============================================================================
# Backend 4: `CertCache-LV` (Las-Vegas / Certificate-Caching)
# =============================================================================

_LV_P1 = (1 << 61) - 1
_LV_P2 = 1000000000000000003


class CertCacheSymBitOps(_TrackedSymBitOps):
    """Las-Vegas / Certificate-Caching SymBit algebra:
      - Seeded per-instance randomized 128-bit polynomial hash `(r1, r2)` proposes
        canonical representatives & equalities in O(1).
      - Every first-time proposal is **deterministically verified ONCE** (structural
        decomposition + Jeż Tier-2 fallback -> ZERO error probability!).
      - Verified-equal nodes are permanently merged in a Union-Find canonical ID
        table (`canon_id`), and `CAT`/`REPEAT` interning keys on canonical IDs so
        future equal DAGs collapse to identical pointers in O(1)!
    """

    def __init__(self, wt: _WordTracker, seed: int = 20260420) -> None:
        super().__init__(wt, enable_jez_tier2=True, kr_only=False)
        rng = random.Random(seed)
        self._r1 = rng.randrange(1 << 28, (1 << 31) - 1) | 1
        self._r2 = rng.randrange(1 << 28, (1 << 31) - 1) | 1
        # Map node.uid -> parent canon uid (Union-Find)
        self._uf_par: Dict[int, int] = {0: 0, 1: 1, 2: 2}
        # Map randomized fingerprint -> list of distinct certified canonical representatives
        self._fp_buckets: Dict[Tuple[int, int, int, int, int, int], List[SymBit]] = {}
        # Secondary randomized hash per uid (so adversary cannot attack fixed _B1,_B2)
        self._lv_h: Dict[int, Tuple[int, int]] = {0: (0, 0), 1: (1, 1), 2: (2, 2)}
        self.lv_proposals = 0
        self.lv_verifications = 0
        self.lv_cert_hits = 0
        self.lv_collisions = 0
        self.lv_canon_merges = 0

    def _find_canon(self, uid: int) -> int:
        p = self._uf_par.get(uid, uid)
        if p == uid:
            return uid
        root = p
        while self._uf_par.get(root, root) != root:
            root = self._uf_par[root]
        cur = uid
        while cur != root:
            nxt = self._uf_par[cur]
            self._uf_par[cur] = root
            cur = nxt
        return root

    def _union_canon(self, u1: int, u2: int) -> int:
        r1, r2 = self._find_canon(u1), self._find_canon(u2)
        if r1 == r2:
            return r1
        if r1 > r2:
            r1, r2 = r2, r1
        self._uf_par[r2] = r1
        self.lv_canon_merges += 1
        return r1

    def _get_lv_hash(self, nd: SymBit) -> Tuple[int, int]:
        hit = self._lv_h.get(nd.uid)
        if hit is not None:
            return hit
        if nd.kind == K_EMPTY:
            h = (0, 0)
        elif nd.kind == K_LIT:
            if nd.val == 0:
                h = (_geom_sum_mod(self._r1, nd.length, _LV_P1), _geom_sum_mod(self._r2, nd.length, _LV_P2))
            elif nd.val == (1 << nd.length) - 1:
                h = (
                    (2 * _geom_sum_mod(self._r1, nd.length, _LV_P1)) % _LV_P1,
                    (2 * _geom_sum_mod(self._r2, nd.length, _LV_P2)) % _LV_P2,
                )
            else:
                h1 = h2 = 0
                v = nd.val
                for sh in range(nd.length - 1, -1, -1):
                    d = 2 if ((v >> sh) & 1) else 1
                    h1 = (h1 * self._r1 + d) % _LV_P1
                    h2 = (h2 * self._r2 + d) % _LV_P2
                h = (h1, h2)
        elif nd.kind == K_REP:
            assert nd.base is not None
            bh1, bh2 = self._get_lv_hash(nd.base)
            bl = nd.base.length
            self._wt.charge(_pow_mod_words(bl) + _pow_mod_words(nd.count))
            p1 = pow(self._r1, bl, _LV_P1)
            p2 = pow(self._r2, bl, _LV_P2)
            h = (
                (bh1 * _geom_sum_mod(p1, nd.count, _LV_P1)) % _LV_P1,
                (bh2 * _geom_sum_mod(p2, nd.count, _LV_P2)) % _LV_P2,
            )
        else:
            assert nd.left is not None and nd.right is not None
            lh1, lh2 = self._get_lv_hash(nd.left)
            rh1, rh2 = self._get_lv_hash(nd.right)
            lb = nd.right.length
            self._wt.charge(_pow_mod_words(lb))
            h = (
                (lh1 * pow(self._r1, lb, _LV_P1) + rh1) % _LV_P1,
                (lh2 * pow(self._r2, lb, _LV_P2) + rh2) % _LV_P2,
            )
        self._lv_h[nd.uid] = h
        self._wt.charge(2)
        return h

    def _fp_key(self, nd: SymBit) -> Tuple[int, int, int, int, int, int]:
        h1, h2 = self._get_lv_hash(nd)
        return (nd.length, nd.lead_zeros, nd.trail_ones, nd.h1, h1, h2)

    def _mk_cat_node(self, a: SymBit, b: SymBit) -> SymBit:
        # Key interning by permanent certified canonical IDs!
        ca, cb = self._find_canon(a.uid), self._find_canon(b.uid)
        ckey = (ca, cb)
        hit = self._cat_intern.get(ckey)
        if hit is not None:
            self.ops += 1
            self._wt.charge(2)
            return hit
        nd = super()._mk_cat_node(a, b)
        self._uf_par[nd.uid] = nd.uid
        self._cat_intern[ckey] = nd
        return nd

    def mk_repeat(self, base: SymBit, count: int) -> SymBit:
        if count > 1 and base is not SBIT_EMPTY:
            cb = self._find_canon(base.uid)
            rkey = (cb, count)
            hit = self._rep_intern.get(rkey)
            if hit is not None:
                self.ops += 1
                self._wt.charge(2)
                return hit
            nd = super().mk_repeat(base, count)
            self._uf_par[nd.uid] = nd.uid
            self._rep_intern[rkey] = nd
            return nd
        nd = super().mk_repeat(base, count)
        self._uf_par.setdefault(nd.uid, nd.uid)
        return nd

    def canonicalize(self, nd: SymBit) -> int:
        """Las-Vegas canonicalization: hash proposes canonical rep -> verify ONCE -> permanent canon_id!"""
        cid = self._find_canon(nd.uid)
        if nd.length <= _LIT_MAX or nd.lead_zeros == nd.length or nd.trail_ones == nd.length:
            return cid
        fp = self._fp_key(nd)
        bucket = self._fp_buckets.get(fp)
        if bucket is None:
            self._fp_buckets[fp] = [nd]
            return cid
        for rep in bucket:
            rcid = self._find_canon(rep.uid)
            if rcid == cid:
                self.lv_cert_hits += 1
                return rcid
            # Hash proposes nd == rep -> deterministic verification ONCE!
            self.lv_proposals += 1
            self.lv_verifications += 1
            if super().eq(nd, rep):
                return self._union_canon(rcid, cid)
            self.lv_collisions += 1
        bucket.append(nd)
        return cid

    def eq(self, a: SymBit, b: SymBit) -> bool:
        self.ops += 1
        self.eq_calls += 1
        self._wt.charge(3)
        if a is b:
            self.eq_ptr_hits += 1
            return True
        ca, cb = self._find_canon(a.uid), self._find_canon(b.uid)
        if ca == cb:
            self.lv_cert_hits += 1
            return True
        if (
            a.length != b.length
            or a.lead_zeros != b.lead_zeros
            or a.trail_zeros != b.trail_zeros
            or a.trail_ones != b.trail_ones
            or a.h1 != b.h1
            or a.h2 != b.h2
        ):
            return False
        if a.lead_zeros == a.length or a.trail_ones == a.length:
            self._union_canon(ca, cb)
            return True
        if a.kind == K_LIT and b.kind == K_LIT:
            if a.val == b.val:
                self._union_canon(ca, cb)
                return True
            return False
        # Randomized secondary 128-bit hash proposal check
        if self._get_lv_hash(a) != self._get_lv_hash(b):
            return False
        # Hash proposes equality! Deterministic verification ONCE -> permanent canon_id union!
        self.lv_proposals += 1
        self.lv_verifications += 1
        ok = super().eq(a, b)
        if ok:
            self._union_canon(ca, cb)
            # Register in fp_buckets so third representations also coalesce!
            fp = self._fp_key(a)
            bkt = self._fp_buckets.get(fp)
            if bkt is None:
                self._fp_buckets[fp] = [a]
            return True
        self.lv_collisions += 1
        return False


class CertCacheLVBackend:
    name = "CertCache-LV"

    def __init__(self, seed: int = 20260420) -> None:
        self.wt = _WordTracker()
        self.bits = CertCacheSymBitOps(self.wt, seed=seed)
        self.rops = P3bRopeOps(
            enable_pow=True,
            enable_boundary_cancel=True,
            enable_intern=True,
            enable_dag_safe_avl=True,
        )
        self.ev = _TrackedP3bEval(self.bits, self.wt)
        self.handles: Dict[int, P3bRope] = {ID_HANDLE: P3B_ID}
        self._canon_base_pt: Dict[int, Tuple[int, int]] = {}  # rope.uid -> (slot, canon_bit_id)
        self.stab_cancels = 0

    def new_bshift(self, dst: int, m: int, k: int, towards_b: bool) -> None:
        self.wt.charge_ints(m, k)
        self.wt.charge(2)
        self.handles[dst] = self.rops.mk_bshift(m, k, towards_b)

    def compose(self, dst: int, a: int, b: int) -> None:
        o0 = self.rops.ops
        self.handles[dst] = self.rops.cat(self.handles[a], self.handles[b])
        self.wt.charge(2 + 3 * (self.rops.ops - o0))

    def inverse(self, dst: int, a: int) -> None:
        o0 = self.rops.ops
        self.handles[dst] = self.rops.rev(self.handles[a])
        self.wt.charge(2 + 3 * (self.rops.ops - o0))

    def lift(self, dst: int, a: int, d: int) -> None:
        o0 = self.rops.ops
        self.wt.charge_int(d)
        self.handles[dst] = self.rops.lift(self.handles[a], d)
        self.wt.charge(2 + 3 * (self.rops.ops - o0))

    def pow(self, dst: int, a: int, e: int) -> None:
        o0 = self.rops.ops
        self.wt.charge_int(e)
        self.handles[dst] = self.rops.mk_pow(self.handles[a], e)
        self.wt.charge(2 + 3 * (self.rops.ops - o0))

    def _get_canon_base(self, r: P3bRope) -> Tuple[int, int]:
        hit = self._canon_base_pt.get(r.uid)
        if hit is not None:
            self.ev.ops += 1
            self.wt.charge(2)
            return hit
        pt = self.ev.eval_from_base(r)
        cid = self.bits.canonicalize(pt[1])
        res = (pt[0], cid)
        self._canon_base_pt[r.uid] = res
        return res

    def query(self, qkind: str, a: int, b: int) -> bool:
        self.wt.charge(2)
        if qkind == Q_BETA_SLOT0:
            rw = self.handles[a]
            if rw is P3B_ID or rw.lo > 0:
                self.ev.ops += 1
                self.wt.charge(2)
                return True
            if rw.ts == 0:
                self.ev.ops += 1
                self.wt.charge(2)
                return rw.sh == 0
            pt = self.ev.eval_from_base(rw)
            self.wt.charge_int(pt[0])
            return pt[0] == 0
        # Q_DUP_EQ
        ra, rb = self.handles[a], self.handles[b]
        if ra is rb:
            self.stab_cancels += 1
            self.ev.ops += 1
            self.wt.charge(1)
            return True
        o0 = self.rops.ops
        w_loop = self.rops.cat(ra, self.rops.rev(rb))
        self.wt.charge(3 * (self.rops.ops - o0))
        if w_loop is P3B_ID or w_loop.lo > 0 or (w_loop.ts == 0 and w_loop.sh == 0):
            self.stab_cancels += 1
            self.ev.ops += 1
            self.wt.charge(2)
            return True
        if w_loop.ts == 0 and w_loop.sh != 0:
            self.stab_cancels += 1
            self.ev.ops += 1
            self.wt.charge(2)
            return False
        sa, ca = self._get_canon_base(ra)
        sb, cb = self._get_canon_base(rb)
        self.wt.charge_ints(sa, sb)
        if sa != sb:
            return False
        return self.bits._find_canon(ca) == self.bits._find_canon(cb)

    def drop(self, obj_id: int) -> None:
        self.handles.pop(obj_id, None)
        self.wt.charge(1)

    def get_metrics(self) -> Dict[str, Any]:
        t_bk = self.rops.ops + self.ev.ops + self.bits.ops
        return {
            "T_BK": t_bk,
            "rope_ops": self.rops.ops,
            "eval_ops": self.ev.ops,
            "bit_ops": self.bits.ops,
            "jez_ops": self.bits.jez_ops,
            "words_read": self.wt.words_read,
            "max_int_bits": self.wt.max_int_bits,
            "R_distinct": len(self.ev.distinct_R),
            "B_total": self.ev.total_leaves,
            "max_bit_len": self.ev.max_bit_len,
            "eval_calls": self.ev.total_calls,
            "eval_hits": self.ev.total_hits,
            "lv_proposals": self.bits.lv_proposals,
            "lv_verifications": self.bits.lv_verifications,
            "lv_cert_hits": self.bits.lv_cert_hits,
            "lv_collisions": self.bits.lv_collisions,
            "lv_canon_merges": self.bits.lv_canon_merges,
            "stab_cancels": self.stab_cancels,
            "alloc_ropes": self.rops.allocated,
            "alloc_bits": self.bits.allocated,
        }


# =============================================================================
# Backend 5: `P3b-Unified-LV` (P3b Pow Orbit-Jump + Tarjan Skip + Wide Intervals + CertCache-LV)
# =============================================================================

class _UnifiedP3bEval(P3bRopeEval):
    """Fuses P3b `Pow` Orbit-Jump with Hash-First Wide-Only Symbolic Affine Intervals
    AND Tarjan `_skip_par` unconditional skip-spine path compression."""

    def __init__(self, bits: CertCacheSymBitOps, wt: _WordTracker) -> None:
        super().__init__(bits, enable_orbit_jump=True)
        self._wt = wt
        self._wide_ivs: Dict[Tuple[int, bool], List[List[int]]] = {}
        self._uncond_skip: Set[Tuple[int, bool, int]] = set()
        self._skip_par: Dict[Tuple[int, bool, int], Tuple[Tuple[int, bool, int], int]] = {}
        self._node_refs: Dict[int, P3bRope] = {}
        self.interval_hits = 0
        self.interval_inserts = 0
        self.tarjan_compressions = 0
        self.distinct_R: Set[Tuple[int, bool, int, int, int, int, int, int]] = set()

    def _iv_lookup(self, ivs: List[List[int]], s: int) -> Optional[Tuple[int, int, int]]:
        lo_i, hi_i = 0, len(ivs) - 1
        while lo_i <= hi_i:
            self.ops += 1
            self._wt.charge(2)
            mid = (lo_i + hi_i) >> 1
            e = ivs[mid]
            if s < e[0]:
                hi_i = mid - 1
            elif s >= e[1]:
                lo_i = mid + 1
            else:
                return e[0], e[1], e[2]
        return None

    def _iv_insert(self, nkey: Tuple[int, bool], lo_v: int, hi_v: int, delta: int) -> None:
        ivs = self._wide_ivs.get(nkey)
        if ivs is None:
            self._wide_ivs[nkey] = [[lo_v, hi_v, delta]]
            self.ops += 1
            self._wt.charge(3)
            self.total_leaves += 1
            self.interval_inserts += 1
            return
        self.interval_inserts += 1
        lo_i, hi_i = 0, len(ivs)
        while lo_i < hi_i:
            self.ops += 1
            self._wt.charge(2)
            mid = (lo_i + hi_i) >> 1
            if ivs[mid][0] < lo_v:
                lo_i = mid + 1
            else:
                hi_i = mid
        idx = lo_i
        merged = False
        new_lo, new_hi = lo_v, hi_v
        if idx > 0:
            prev = ivs[idx - 1]
            if prev[1] > new_lo or (prev[1] == new_lo and prev[2] == delta):
                new_lo = prev[0]
                if prev[1] > new_hi:
                    new_hi = prev[1]
                prev[1] = new_hi
                idx -= 1
                merged = True
                self.ops += 1
                self._wt.charge(2)
        if not merged:
            ivs.insert(idx, [new_lo, new_hi, delta])
            self.total_leaves += 1
            shift = len(ivs) - idx
            self.ops += shift
            self._wt.charge(2 * shift)
        cur = ivs[idx]
        while idx + 1 < len(ivs):
            nxt = ivs[idx + 1]
            if cur[1] > nxt[0] or (cur[1] == nxt[0] and nxt[2] == delta):
                if nxt[1] > cur[1]:
                    cur[1] = nxt[1]
                ivs.pop(idx + 1)
                self.total_leaves -= 1
                shift = len(ivs) - idx + 1
                self.ops += shift
                self._wt.charge(2 * shift)
            else:
                break

    def _find_skip(self, key: Tuple[int, bool, int]) -> Tuple[Tuple[int, bool, int], int]:
        path: List[Tuple[Tuple[int, bool, int], int]] = []
        cur = key
        while cur in self._skip_par:
            self.ops += 1
            self._wt.charge(2)
            nxt, add = self._skip_par[cur]
            path.append((cur, add))
            cur = nxt
        root = cur
        acc = 0
        if len(path) >= 2:
            self.tarjan_compressions += len(path) - 1
        for k_i, a_i in reversed(path):
            acc += a_i
            if self._skip_par[k_i][0] != root:
                self.ops += 1
                self._wt.charge(2)
                self._skip_par[k_i] = (root, acc)
        return root, acc

    def _eval_sub_iv(
        self, node: P3bRope, rev: bool, s: int, stk: SymBit, cnt: List[int]
    ) -> Tuple[int, SymBit, SymBit, SymBit, int, int]:
        self.total_calls += 1
        self.ops += 1
        cnt[0] += 1
        self._wt.charge(3)
        self._wt.charge_int(s)
        kind = node.kind
        if kind == "id":
            return s, SBIT_EMPTY, SBIT_EMPTY, stk, NEG_INF, INF
        if kind == "rev":
            assert node.left is not None
            return self._eval_sub_iv(node.left, not rev, s, stk, cnt)
        lo, ts, sh = (node.lo, node.ts + node.sh, -node.sh) if rev else (node.lo, node.ts, node.sh)
        if s < lo:
            self.total_skips += 1
            self._uncond_skip.add((node.uid, rev, s))
            return s, SBIT_EMPTY, SBIT_EMPTY, stk, NEG_INF, lo
        if s >= ts:
            self.total_skips += 1
            self._uncond_skip.add((node.uid, rev, s))
            return s + sh, SBIT_EMPTY, SBIT_EMPTY, stk, ts, INF
        if kind == "lift":
            assert node.left is not None
            d = node.m
            s1, p, pop, rem, lo1, hi1 = self._eval_sub_iv(node.left, rev, s - d, stk, cnt)
            return s1 + d, p, pop, rem, _shift_bound(lo1, d), _shift_bound(hi1, d)
        bits = self.bits
        if kind == "bshift":
            m, k = node.m, node.k
            if ((not node.towards_b) if rev else node.towards_b):
                r = s - m
                push = bits.mk_zeros(k) if r == 0 else bits.cat(bits.mk_zeros(k - r), SBIT_1)
                return m, push, SBIT_EMPTY, stk, s, s + 1
            lz = stk.lead_zeros
            if lz >= k:
                return m, SBIT_EMPTY, bits.mk_zeros(k), bits.drop(stk, k), s, s + 1
            rem = SBIT_EMPTY if lz == stk.length else bits.drop(stk, lz + 1)
            return m + k - lz, SBIT_EMPTY, bits.cat(bits.mk_zeros(lz), SBIT_1), rem, s, s + 1

        # Active cat/pow node
        self.distinct_R.add((node.uid, rev, s, stk.length, stk.lead_zeros, stk.trail_ones, stk.h1, stk.h2))
        nkey = (node.uid, rev)
        key = (node.uid, rev, s)
        self._node_refs[node.uid] = node

        # Hash-First: Z-trie slot lookup FIRST, then Wide-Only interval!
        memo = node._memo_rev if rev else node._memo_fwd
        if memo is not None:
            o0 = self.ops
            hit = self._lookup(memo, s, stk)
            self._wt.charge(2 * max(0, self.ops - o0))
            if hit is not None:
                return hit[0], hit[1], hit[2], hit[3], s, s + 1
        ivs = self._wide_ivs.get(nkey)
        if ivs:
            iv_hit = self._iv_lookup(ivs, s)
            if iv_hit is not None:
                hlo, hhi, hdelta = iv_hit
                self.total_hits += 1
                self.interval_hits += 1
                return s + hdelta, SBIT_EMPTY, SBIT_EMPTY, stk, hlo, hhi

        if kind == "pow":
            assert node.left is not None
            o0 = self.ops
            s2, tot_push, tot_pop, tot_rem = self._eval_pow_iter(node.left, rev, node.exp, s, stk, cnt)
            self._wt.charge(2 * max(0, self.ops - o0))
            lo_v, hi_v = s, s + 1
        else:
            if key in self._skip_par:
                rk, ex = self._find_skip(key)
                rnode = self._node_refs[rk[0]]
                s2, tot_push, tot_pop, tot_rem, _, _ = self._eval_sub_iv(rnode, rk[1], rk[2], stk, cnt)
                s2 += ex
                lo_v, hi_v = s, s + 1
            else:
                assert node.left is not None and node.right is not None
                u1, r1, u2, r2 = (node.right, True, node.left, True) if rev else (node.left, False, node.right, False)
                s1, p1, pop1, rem1, lo1, hi1 = self._eval_sub_iv(u1, r1, s, stk, cnt)
                if (
                    pop1 is SBIT_EMPTY
                    and p1 is SBIT_EMPTY
                    and (u1.uid, r1, s) in self._uncond_skip
                ):
                    k2 = (u2.uid, r2, s1)
                    self._node_refs[u2.uid] = u2
                    self._skip_par[key] = (k2, 0)
                    rk, ex = self._find_skip(key)
                    rnode = self._node_refs[rk[0]]
                    s2, tot_push, tot_pop, tot_rem, lo2, hi2 = self._eval_sub_iv(rnode, rk[1], rk[2], rem1, cnt)
                    s2 += ex
                    if rk == k2 and ex == 0:
                        lo_v, hi_v = _intersect_cat_intervals(lo1, hi1, s1 - s, lo2, hi2)
                    else:
                        lo_v, hi_v = s, s + 1
                else:
                    s2, p2, pop2, rem2, lo2, hi2 = self._eval_sub_iv(u2, r2, s1, bits.cat(p1, rem1), cnt)
                    lo_v, hi_v = _intersect_cat_intervals(lo1, hi1, s1 - s, lo2, hi2)
                    t_c = self._compose((s1, p1, pop1, rem1), (s2, p2, pop2, rem2))
                    s2, tot_push, tot_pop, tot_rem = t_c

        if tot_pop is SBIT_EMPTY and tot_push is SBIT_EMPTY and (hi_v - lo_v >= 2):
            self._iv_insert(nkey, lo_v, hi_v, s2 - s)
            self._uncond_skip.add(key)
            return s2, SBIT_EMPTY, SBIT_EMPTY, tot_rem, lo_v, hi_v

        memo = node._memo_rev if rev else node._memo_fwd
        if memo is None:
            memo = {}
            setattr(node, "_memo_rev" if rev else "_memo_fwd", memo)
        o0 = self.ops
        self._insert(memo, s, tot_pop, s2, tot_push)
        self._wt.charge(2 * max(0, self.ops - o0))
        return s2, tot_push, tot_pop, tot_rem, lo_v, hi_v

    def _eval_sub(self, node: P3bRope, rev: bool, s: int, stk: SymBit, cnt: List[int]):
        s2, p, pop, rem, _, _ = self._eval_sub_iv(node, rev, s, stk, cnt)
        return s2, p, pop, rem


class P3bUnifiedLVBackend(CertCacheLVBackend):
    name = "P3b-Unified-LV"

    def __init__(self, seed: int = 20260420) -> None:
        super().__init__(seed=seed)
        self.ev = _UnifiedP3bEval(self.bits, self.wt)

    def get_metrics(self) -> Dict[str, Any]:
        m = super().get_metrics()
        assert isinstance(self.ev, _UnifiedP3bEval)
        m["interval_hits"] = self.ev.interval_hits
        m["interval_inserts"] = self.ev.interval_inserts
        m["tarjan_compressions"] = self.ev.tarjan_compressions
        return m


# =============================================================================
# Backend 6: `P3b-KR-Ref` (128-bit Monte Carlo Post-Eval Karp-Rabin Ceiling)
# =============================================================================

class P3bKRRefBackend(P3bDetBackend):
    name = "P3b-KR-Ref"

    def __init__(self) -> None:
        super().__init__(kr_only=True)


# =============================================================================
# Schedule-Locked Replay Runner (All 6 Backends on IDENTICAL Trace)
# =============================================================================

def make_all_6_backends() -> List[Any]:
    return [
        LS10BaselineBackend(),
        P3bDetBackend(kr_only=False),
        WeightedTarjanDAGBackend(),
        CertCacheLVBackend(seed=20260420),
        P3bUnifiedLVBackend(seed=20260420),
        P3bKRRefBackend(),
    ]


def replay_trace_on_backend(trace: BKTrace, backend: Any) -> Dict[str, Any]:
    """Execute `trace` verbatim on `backend`, verifying every single `QUERY` against ground truth."""
    t0 = time.perf_counter()
    mismatches = 0
    queries = 0
    first_mismatch: Optional[Tuple[int, str, bool, bool]] = None

    new_bshift = backend.new_bshift
    compose = backend.compose
    inverse = backend.inverse
    lift = backend.lift
    pow_op = backend.pow
    query = backend.query
    drop = backend.drop

    for op in trace.ops:
        kind = op[0]
        if kind == OP_NEW_BSHIFT:
            new_bshift(op[1], op[2], op[3], op[4])
        elif kind == OP_COMPOSE:
            compose(op[1], op[2], op[3])
        elif kind == OP_INVERSE:
            inverse(op[1], op[2])
        elif kind == OP_LIFT:
            lift(op[1], op[2], op[3])
        elif kind == OP_POW:
            pow_op(op[1], op[2], op[3])
        elif kind == OP_QUERY:
            queries += 1
            got = query(op[1], op[2], op[3])
            if got != op[5]:
                mismatches += 1
                if first_mismatch is None:
                    first_mismatch = (op[4], op[1], got, op[5])
        elif kind == OP_DROP:
            drop(op[1])
        else:
            raise ValueError(f"Unknown trace op: {kind}")

    wall_s = time.perf_counter() - t0
    m = backend.get_metrics()
    u = max(1, trace.u_commits)
    import math
    lg = max(1.0, math.log2(u))
    t_bk = m["T_BK"]
    words = m["words_read"]
    m.update({
        "backend": backend.name,
        "queries": queries,
        "mismatches": mismatches,
        "first_mismatch": first_mismatch,
        "wall_s": round(wall_s, 4),
        "T_BK_per_u": round(t_bk / u, 3),
        "T_BK_per_u_log_u": round(t_bk / (u * lg), 3),
        "T_BK_per_u_log2_u": round(t_bk / (u * lg * lg), 4),
        "words_per_u": round(words / u, 3),
        "R_per_u": round(m["R_distinct"] / u, 4),
        "B_per_u": round(m["B_total"] / u, 4),
    })
    return m
