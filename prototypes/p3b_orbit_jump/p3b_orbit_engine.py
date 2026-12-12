"""P3b Non-Materializing Trajectory & Order-Preserving Orbit-Jump Engine (`p3b_orbit_engine.py`).

Architecture:
  1. Pure-F+ Rope DAG with explicit `Pow(base, exp)` (`id | bshift | cat | rev | lift | pow`):
     - Instance-local structural hash-consing for O(1) mirror & square detection.
     - Boundary mirror cancellation & conjugate folding:
         `cat(cat(x, y), rev(y)) -> x`
         `cat(x, cat(rev(x), y)) -> y`
         `cat(cat(x, y), cat(rev(y), z)) -> cat(x, z)`
       so `(A · B · A^{-1}) · (A · B · A^{-1})` folds directly into `A · Pow(B, 2) · A^{-1}`!
     - Automatic power coalescing: `r·r -> Pow(r,2)`, `Pow(r,a)·Pow(r,b) -> Pow(r,a+b)`, `Pow(r,e)·r^{-1} -> Pow(r,e-1)`.
  2. Order-Preserving Monotonic Orbit-Jump Evaluator (`P3bRopeEval`):
     - Evaluates `Pow(base, exp)` WITHOUT `exp` iterations using the Laminar Dyadic Classification Theorem:
         * Case 1 (Fixed point): `s1 == s` and `p1 == pop1` -> O(1) jump all `exp` steps.
         * Case 2 (Translation skip): `s >= base.ts` -> O(1) slot jump `t = min(exp, floor((s-ts)/|sh|)+1)`.
         * Case 3 (Contracting self-similar bit-push): `s1 == s` and `p1 = pop1 · u` -> O(1) jump emitting `pop1 · Repeat(u, exp)`.
         * Case 4 (Expanding self-similar bit-pop): `s1 == s` and `pop1 = p1 · u` -> O(1) jump popping `t = min(exp, 1 + m)` copies of `u` (including exact `1^∞` tail handling!).
         * Case 5 (Breakpoint crossing): up to 2 single steps to enter basin, then O(log exp) memoized binary split.
  3. Pure-Rope Trajectory 10-Tag Net (`P3bNet`):
     - ZERO `Bit-SLP` stored on any `dup` cell! Every `dup` stores only a pure `P3bRope` trajectory `P`
       representing point `P(0, ε)`, using the exact orbit-closure theorem:
           `T_{+1}(Q(0, ε)) = (lift(Q, 1) ∘ x_0)(0, ε)` (i.e. `cat(x_0, lift(Q, 1))`).
     - ZERO evals on `dupPos >< app`, `lam >< dupNeg`, `lapp >< dupNeg`, and `jb` of `dup_comm`!
     - On `dupPos >< dupNeg`:
         (a) Pure-rope stabilizer fast-path on `W_loop = P_a · w_ab · P_b^{-1}` (O(1) on mirror/lo/ts cancel!).
         (b) Two-sided forward evaluation `eval(P_a · w_ab, (0, ε)) == eval(P_b, (0, ε))` using `SymBit` + `Pow` jumps
             with per-rope `_base_pt` memoization!
  4. 100% honest `strict_ram_ops` accounting across rope ops, eval ops, pow jump ops, and SymBit ops.
"""
from __future__ import annotations

import os
import random
import sys
import time
from collections import deque
from dataclasses import dataclass
from typing import Any, Deque, Dict, List, Optional, Set, Tuple

sys.setrecursionlimit(100000)

_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
for _sub in ("research_baselines", os.path.join("sprint_16", "03_pure_fplus_10tag_jez_fusion")):
    _p = os.path.join(_ROOT, _sub)
    if _p not in sys.path:
        sys.path.insert(0, _p)

from lambda_term import App, Lam, Term, Var, is_closed  # noqa: E402
from ls10_fused_proto import INF, NEG, POS, ROOT_EP, TAG_AUX, TAG_PRINCIPAL, Endpoint  # noqa: E402
from p3b_symbit import SBIT_0, SBIT_1, SBIT_EMPTY, SymBit, SymBitOps  # noqa: E402

_UNF_CAP = 1 << 62
SymPoint = Tuple[int, SymBit]


class P3bError(Exception):
    pass


class P3bRope:
    """Immutable Pure-F+ Rope node (`id | bshift | cat | rev | lift | pow`) with per-node memo slots."""
    __slots__ = (
        "uid", "kind", "lo", "ts", "sh", "depth", "unfolded_len",
        "m", "k", "towards_b", "exp", "left", "right",
        "_rev_cached", "_memo_fwd", "_memo_rev", "_base_pt",
    )

    def __init__(
        self,
        uid: int,
        kind: str,
        lo: int,
        ts: int,
        sh: int,
        depth: int = 0,
        unfolded_len: int = 0,
        m: int = 0,
        k: int = 0,
        towards_b: bool = False,
        exp: int = 1,
        left: Optional["P3bRope"] = None,
        right: Optional["P3bRope"] = None,
    ) -> None:
        self.uid = uid
        self.kind = kind
        self.lo = lo
        self.ts = ts
        self.sh = sh
        self.depth = depth
        self.unfolded_len = unfolded_len
        self.m = m
        self.k = k
        self.towards_b = towards_b
        self.exp = exp
        self.left = left
        self.right = right
        self._rev_cached: Optional["P3bRope"] = None
        self._memo_fwd: Any = None
        self._memo_rev: Any = None
        self._base_pt: Optional[SymPoint] = None


P3B_ID = P3bRope(0, "id", INF, 0, 0, 0, 0)


class P3bRopeOps:
    """Instance-local hash-consed Pure-F+ Rope algebra with `Pow(R, e)` & boundary mirror cancellation."""

    def __init__(
        self,
        enable_pow: bool = True,
        enable_boundary_cancel: bool = True,
        enable_intern: bool = True,
        enable_dag_safe_avl: bool = True,
    ) -> None:
        self.enable_pow = enable_pow
        self.enable_boundary_cancel = enable_boundary_cancel
        self.enable_intern = enable_intern
        self.enable_dag_safe_avl = enable_dag_safe_avl
        self._next_uid = 1
        self._intern: Dict[Tuple, P3bRope] = {}
        self.ops = 0
        self.allocated = 0
        self.mirror_cancels = 0
        self.boundary_cancels = 0
        self.pow_nodes_created = 0
        self.pow_merges = 0
        self.max_pow_exp = 1
        self.avl_rotations = 0

    def _get_or_alloc(
        self,
        key: Tuple,
        kind: str,
        lo: int,
        ts: int,
        sh: int,
        depth: int,
        unf: int,
        m: int = 0,
        k: int = 0,
        towards_b: bool = False,
        exp: int = 1,
        left: Optional[P3bRope] = None,
        right: Optional[P3bRope] = None,
    ) -> P3bRope:
        if self.enable_intern:
            hit = self._intern.get(key)
            if hit is not None:
                return hit
        uid = self._next_uid
        self._next_uid += 1
        self.allocated += 1
        nd = P3bRope(uid, kind, lo, ts, sh, depth, unf, m, k, towards_b, exp, left, right)
        if self.enable_intern:
            self._intern[key] = nd
        return nd

    def mk_bshift(self, m: int, k: int, towards_b: bool) -> P3bRope:
        self.ops += 1
        if k <= 0:
            return P3B_ID
        ts, sh = (m + k + 1, -k) if towards_b else (m + 1, k)
        return self._get_or_alloc(("b", m, k, towards_b), "bshift", m, ts, sh, 1, 1, m=m, k=k, towards_b=towards_b)

    def mk_pow(self, base: P3bRope, exp: int) -> P3bRope:
        self.ops += 1
        if exp == 0 or base is P3B_ID:
            return P3B_ID
        if exp < 0:
            return self.mk_pow(self.rev(base), -exp)
        if exp == 1:
            return base
        if base.kind == "bshift":
            return self.mk_bshift(base.m, base.k * exp, base.towards_b)
        if base.kind == "pow":
            assert base.left is not None
            self.pow_merges += 1
            return self.mk_pow(base.left, base.exp * exp)
        if base.kind == "rev":
            assert base.left is not None
            return self.rev(self.mk_pow(base.left, exp))
        if base.kind == "lift":
            assert base.left is not None
            return self.lift(self.mk_pow(base.left, exp), base.m)
        sh = base.sh * exp
        ts = base.ts if base.sh >= 0 else base.ts + (exp - 1) * (-base.sh)
        unf = min(base.unfolded_len * exp, _UNF_CAP)
        if exp > self.max_pow_exp:
            self.max_pow_exp = exp
        self.pow_nodes_created += 1
        return self._get_or_alloc(
            ("p", base.uid, exp), "pow", base.lo, ts, sh, base.depth + 1, unf, exp=exp, left=base
        )

    def lift(self, r: P3bRope, d: int = 1) -> P3bRope:
        if r is P3B_ID or d <= 0:
            return r
        self.ops += 1
        if r.kind == "bshift":
            return self.mk_bshift(r.m + d, r.k, r.towards_b)
        if r.kind == "lift":
            assert r.left is not None
            d, r = d + r.m, r.left
        return self._get_or_alloc(
            ("l", r.uid, d), "lift", r.lo + d, r.ts + d, r.sh, r.depth + 1, r.unfolded_len, m=d, left=r
        )

    def rev(self, r: P3bRope) -> P3bRope:
        if r is P3B_ID:
            return P3B_ID
        self.ops += 1
        if r.kind == "rev":
            assert r.left is not None
            return r.left
        if r._rev_cached is not None:
            return r._rev_cached
        if r.kind == "bshift":
            rv = self.mk_bshift(r.m, r.k, not r.towards_b)
            r._rev_cached = rv
            return rv
        if r.kind == "lift":
            assert r.left is not None
            rv = self.lift(self.rev(r.left), r.m)
            r._rev_cached = rv
            return rv
        rv = self._get_or_alloc(
            ("r", r.uid), "rev", r.lo, r.ts + r.sh, -r.sh, r.depth + 1, r.unfolded_len, left=r
        )
        r._rev_cached = rv
        return rv

    def _is_mirror(self, a: P3bRope, b: P3bRope) -> bool:
        if a is P3B_ID or b is P3B_ID:
            return False
        while a.kind == "lift" and b.kind == "lift" and a.m == b.m:
            assert a.left is not None and b.left is not None
            a, b = a.left, b.left
        if (a.kind == "rev" and a.left is b) or (b.kind == "rev" and b.left is a):
            return True
        if a._rev_cached is b or b._rev_cached is a:
            return True
        if a.kind == "bshift" and b.kind == "bshift" and a.towards_b != b.towards_b and a.m == b.m and a.k == b.k:
            return True
        if a.kind == "pow" and b.kind == "pow" and a.exp == b.exp:
            assert a.left is not None and b.left is not None
            return self._is_mirror(a.left, b.left)
        return False

    def _mk_cat_raw(self, a: P3bRope, b: P3bRope) -> P3bRope:
        self.ops += 1
        if a is P3B_ID:
            return b
        if b is P3B_ID:
            return a
        dep = (a.depth if a.depth > b.depth else b.depth) + 1
        unf = min(a.unfolded_len + b.unfolded_len, _UNF_CAP)
        return self._get_or_alloc(
            ("c", a.uid, b.uid),
            "cat",
            a.lo if a.lo < b.lo else b.lo,
            max(a.ts, b.ts - a.sh),
            a.sh + b.sh,
            dep,
            unf,
            left=a,
            right=b,
        )

    @staticmethod
    def _eff_depth(r: P3bRope) -> int:
        while r.kind in ("rev", "lift") and r.left is not None:
            r = r.left
        return r.depth

    def _split_linear(self, r: P3bRope) -> Optional[Tuple[P3bRope, P3bRope]]:
        d = self._eff_depth(r)
        if r.unfolded_len > 4 * (d if d > 1 else 1):
            return None
        if r.kind == "cat" and r.left is not None and r.right is not None:
            return r.left, r.right
        if r.kind == "rev" and r.left is not None and r.left.kind == "cat":
            inn = r.left
            assert inn.left is not None and inn.right is not None
            self.ops += 1
            return self.rev(inn.right), self.rev(inn.left)
        if r.kind == "lift" and r.left is not None and r.left.kind == "cat":
            inn = r.left
            assert inn.left is not None and inn.right is not None
            self.ops += 1
            return self.lift(inn.left, r.m), self.lift(inn.right, r.m)
        return None

    def _decompose_pow(self, r: P3bRope) -> Tuple[P3bRope, int]:
        """Return `(base, exp)` where `r == base^exp` (with `exp >= 1`)."""
        if r.kind == "pow" and r.left is not None:
            return r.left, r.exp
        return r, 1

    def _peel_right(self, r: P3bRope) -> Optional[Tuple[P3bRope, P3bRope]]:
        """Decompose `r == (prefix, last)` in O(1) if `r` is cat, rev(cat), or lift(cat)."""
        if r.kind == "cat" and r.left is not None and r.right is not None:
            return r.left, r.right
        if r.kind == "rev" and r.left is not None and r.left.kind == "cat":
            inn = r.left
            assert inn.left is not None and inn.right is not None
            return self.rev(inn.right), self.rev(inn.left)
        if r.kind == "lift" and r.left is not None and r.left.kind == "cat":
            inn = r.left
            assert inn.left is not None and inn.right is not None
            return self.lift(inn.left, r.m), self.lift(inn.right, r.m)
        return None

    def _peel_left(self, r: P3bRope) -> Optional[Tuple[P3bRope, P3bRope]]:
        """Decompose `r == (first, suffix)` in O(1) if `r` is cat, rev(cat), or lift(cat)."""
        if r.kind == "cat" and r.left is not None and r.right is not None:
            return r.left, r.right
        if r.kind == "rev" and r.left is not None and r.left.kind == "cat":
            inn = r.left
            assert inn.left is not None and inn.right is not None
            return self.rev(inn.right), self.rev(inn.left)
        if r.kind == "lift" and r.left is not None and r.left.kind == "cat":
            inn = r.left
            assert inn.left is not None and inn.right is not None
            return self.lift(inn.left, r.m), self.lift(inn.right, r.m)
        return None

    def cat(self, a: P3bRope, b: P3bRope, _cancel_depth: int = 0) -> P3bRope:
        if a is P3B_ID:
            return b
        if b is P3B_ID:
            return a
        self.ops += 1

        # 1. Exact mirror cancellation
        if self._is_mirror(a, b):
            self.mirror_cancels += 1
            return P3B_ID

        # 2. Same-base bshift merge/cancel
        if a.kind == "bshift" and b.kind == "bshift" and a.m == b.m:
            if a.towards_b == b.towards_b:
                return self.mk_bshift(a.m, a.k + b.k, a.towards_b)
            if a.k > b.k:
                return self.mk_bshift(a.m, a.k - b.k, a.towards_b)
            if b.k > a.k:
                return self.mk_bshift(a.m, b.k - a.k, b.towards_b)
            self.mirror_cancels += 1
            return P3B_ID

        # 3. Pow folding & inverse reduction (`r·r -> Pow(r,2)`, `Pow(r,e1)·Pow(r,e2) -> Pow(r,e1+e2)`, etc.)
        if self.enable_pow:
            ba, ea = self._decompose_pow(a)
            bb, eb = self._decompose_pow(b)
            if ba is bb:
                self.pow_merges += 1
                return self.mk_pow(ba, ea + eb)
            if self._is_mirror(ba, bb):
                self.mirror_cancels += 1
                if ea == eb:
                    return P3B_ID
                if ea > eb:
                    return self.mk_pow(ba, ea - eb)
                return self.mk_pow(bb, eb - ea)

        # 4. Bounded boundary mirror cancellation & conjugate folding:
        #    `(X · Y) · Y^{-1} -> X`, `X · (X^{-1} · Y) -> Y`, `(X · Y) · (Y^{-1} · Z) -> X · Z`
        #    AND `(X · B) · B -> X · Pow(B, 2)`!
        if self.enable_boundary_cancel and _cancel_depth < 6:
            pa = self._peel_right(a)
            pb = self._peel_left(b)
            if pa is not None:
                al, ar = pa
                if self._is_mirror(ar, b):
                    self.boundary_cancels += 1
                    return al
                if ar.kind == "bshift" and b.kind == "bshift" and ar.m == b.m:
                    self.boundary_cancels += 1
                    return self.cat(al, self.cat(ar, b, _cancel_depth + 1), _cancel_depth + 1)
                if self.enable_pow:
                    bar, ear = self._decompose_pow(ar)
                    bb, eb = self._decompose_pow(b)
                    if bar is bb:
                        self.pow_merges += 1
                        return self.cat(al, self.mk_pow(bar, ear + eb), _cancel_depth + 1)
                    if self._is_mirror(bar, bb):
                        self.boundary_cancels += 1
                        rem = P3B_ID if ear == eb else (self.mk_pow(bar, ear - eb) if ear > eb else self.mk_pow(bb, eb - ear))
                        return self.cat(al, rem, _cancel_depth + 1)
            if pb is not None:
                bl, br = pb
                if self._is_mirror(a, bl):
                    self.boundary_cancels += 1
                    return br
                if a.kind == "bshift" and bl.kind == "bshift" and a.m == bl.m:
                    self.boundary_cancels += 1
                    return self.cat(self.cat(a, bl, _cancel_depth + 1), br, _cancel_depth + 1)
                if self.enable_pow:
                    ba, ea = self._decompose_pow(a)
                    bbl, ebl = self._decompose_pow(bl)
                    if ba is bbl:
                        self.pow_merges += 1
                        return self.cat(self.mk_pow(ba, ea + ebl), br, _cancel_depth + 1)
                    if self._is_mirror(ba, bbl):
                        self.boundary_cancels += 1
                        rem = P3B_ID if ea == ebl else (self.mk_pow(ba, ea - ebl) if ea > ebl else self.mk_pow(bbl, ebl - ea))
                        return self.cat(rem, br, _cancel_depth + 1)
            if pa is not None and pb is not None:
                al, ar = pa
                bl, br = pb
                if self._is_mirror(ar, bl):
                    self.boundary_cancels += 1
                    return self.cat(al, br, _cancel_depth + 1)
                if ar.kind == "bshift" and bl.kind == "bshift" and ar.m == bl.m:
                    self.boundary_cancels += 1
                    mid = self.cat(ar, bl, _cancel_depth + 1)
                    return self.cat(self.cat(al, mid, _cancel_depth + 1), br, _cancel_depth + 1)

        # 5. DAG-Safe AVL balancing (keeps linear chains O(log L) without unrolling exponential DAGs!)
        if self.enable_dag_safe_avl and _cancel_depth == 0:
            da, db = self._eff_depth(a), self._eff_depth(b)
            if da > db + 1 and (sp := self._split_linear(a)) is not None:
                al, ar = sp
                self.avl_rotations += 1
                self.ops += 1
                nr = self.cat(ar, b, _cancel_depth + 1)
                if self._eff_depth(nr) > self._eff_depth(al) + 1 and (sp2 := self._split_linear(nr)) is not None:
                    self.avl_rotations += 1
                    self.ops += 1
                    return self._mk_cat_raw(self._mk_cat_raw(al, sp2[0]), sp2[1])
                return self._mk_cat_raw(al, nr)
            if db > da + 1 and (sp := self._split_linear(b)) is not None:
                bl, br = sp
                self.avl_rotations += 1
                self.ops += 1
                nl = self.cat(a, bl, _cancel_depth + 1)
                if self._eff_depth(nl) > self._eff_depth(br) + 1 and (sp2 := self._split_linear(nl)) is not None:
                    self.avl_rotations += 1
                    self.ops += 1
                    return self._mk_cat_raw(sp2[0], self._mk_cat_raw(sp2[1], br))
                return self._mk_cat_raw(nl, br)

        return self._mk_cat_raw(a, b)


class P3bRopeEval:
    """Exact Pure-F+ evaluator with Z-Trie per-node memoization and Order-Preserving Monotonic Orbit Jump for `Pow`."""

    def __init__(self, bits: SymBitOps, enable_orbit_jump: bool = True) -> None:
        self.bits = bits
        self.enable_orbit_jump = enable_orbit_jump
        self.ops = 0
        self.total_evals = 0
        self.total_calls = 0
        self.total_hits = 0
        self.total_skips = 0
        self.total_leaves = 0
        self.total_splits = 0
        self.pow_evals = 0
        self.pow_jumps_fixed = 0
        self.pow_jumps_shift = 0
        self.pow_jumps_contract = 0
        self.pow_jumps_expand = 0
        self.pow_binary_splits = 0
        self.base_pt_cache_hits = 0
        self.max_bit_len = 0
        self.max_pop_len = 0
        self.max_single_eval_strict_ops = 0

    def _lookup(self, memo: Dict[int, list], s: int, stk: SymBit) -> Optional[Tuple[int, SymBit, SymBit, SymBit]]:
        self.ops += 1
        node, bits, cur = memo.get(s), self.bits, stk
        while node is not None:
            self.ops += 1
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
            if (nxt := node[2].get(lz)) is None:
                return None
            cur, node = (SBIT_EMPTY if lz == cur.length else bits.drop(cur, lz + 1)), nxt
        return None

    def _insert(self, memo: Dict[int, list], s: int, full_pop: SymBit, s_out: int, push: SymBit) -> None:
        self.ops += 1
        bits = self.bits
        if full_pop.length > self.max_pop_len:
            self.max_pop_len = full_pop.length
        root = memo.get(s)
        if root is None:
            self.total_leaves += 1
            memo[s] = ["L", full_pop, s_out, push, full_pop]
            return
        parent, pkey, node, rem = None, -1, root, full_pop

        def put(val: list) -> None:
            (memo if parent is None else parent[2])[s if parent is None else pkey] = val

        while True:
            self.ops += 1
            e: SymBit = node[1]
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
                self.total_leaves += int(node[3] is None)
                node[3] = (lz, s_out, push, full_pop)
                return
            nxt, rem = node[2].get(lz), bits.drop(rem, lz + 1)
            if nxt is None:
                self.total_leaves += 1
                node[2][lz] = ["L", rem, s_out, push, full_pop]
                return
            parent, pkey, node = node, lz, nxt

    def _compose(
        self,
        t1: Tuple[int, SymBit, SymBit, SymBit],
        t2: Tuple[int, SymBit, SymBit, SymBit],
    ) -> Tuple[int, SymBit, SymBit, SymBit]:
        _, p1, pop1, rem1 = t1
        s2, p2, pop2, rem2 = t2
        bits = self.bits
        l1, l2 = p1.length, pop2.length
        if l2 <= l1:
            return s2, bits.cat(p2, bits.drop(p1, l2)), pop1, rem1
        return s2, p2, bits.cat(pop1, bits.drop(pop2, l1)), rem2

    def _eval_pow_iter(
        self, base: P3bRope, rev: bool, exp: int, s: int, stk: SymBit, cnt: List[int],
    ) -> Tuple[int, SymBit, SymBit, SymBit]:
        """Exact Order-Preserving Monotonic Orbit Jump for `base^exp` (with direction `rev`)."""
        self.ops += 1
        self.pow_evals += 1
        if exp <= 0 or base is P3B_ID:
            return s, SBIT_EMPTY, SBIT_EMPTY, stk
        if exp == 1:
            return self._eval_sub(base, rev, s, stk, cnt)

        bits = self.bits
        b_lo, b_ts, b_sh = (base.lo, base.ts + base.sh, -base.sh) if rev else (base.lo, base.ts, base.sh)

        # Case 2a: Below support -> identity for all `exp` steps!
        if s < b_lo:
            self.pow_jumps_fixed += 1
            return s, SBIT_EMPTY, SBIT_EMPTY, stk

        # Case 2b: Translation zone `s >= b_ts` -> exact O(1) slot jump!
        if s >= b_ts:
            if b_sh >= 0:
                self.pow_jumps_shift += 1
                return s + exp * b_sh, SBIT_EMPTY, SBIT_EMPTY, stk
            # b_sh < 0: moves left toward b_ts
            steps_in_zone = (s - b_ts) // (-b_sh) + 1
            t = exp if exp <= steps_in_zone else steps_in_zone
            self.pow_jumps_shift += 1
            s_mid = s + t * b_sh
            if t == exp:
                return s_mid, SBIT_EMPTY, SBIT_EMPTY, stk
            return self._eval_pow_iter(base, rev, exp - t, s_mid, stk, cnt)

        # One-step probe to test Laminar Cases 1, 3, 4!
        if self.enable_orbit_jump:
            t1 = self._eval_sub(base, rev, s, stk, cnt)
            s1, p1, pop1, rem1 = t1

            if s1 == s:
                # Case 1 (Fixed point on dyadic piece `(s, pop1)`)
                if p1.length == pop1.length and bits.eq(p1, pop1):
                    self.pow_jumps_fixed += 1
                    return s, pop1, pop1, rem1

                # Case 3 (Contracting self-similar bit-push: `p1 = pop1 · u`)
                if pop1.length < p1.length and bits.is_prefix_of(pop1, p1):
                    self.pow_jumps_contract += 1
                    u = bits.drop(p1, pop1.length)
                    tot_push = bits.cat(pop1, bits.mk_repeat(u, exp))
                    return s, tot_push, pop1, rem1

                # Case 4 (Expanding self-similar bit-pop: `pop1 = p1 · u`)
                if p1.length < pop1.length and bits.is_prefix_of(p1, pop1):
                    u = bits.drop(pop1, p1.length)
                    ul = u.length
                    if u.trail_ones == ul and rem1.trail_ones == rem1.length:
                        # `rem1 · 1^∞ == 1^∞ == u^∞` -> all `exp` steps pop `u`!
                        self.pow_jumps_expand += 1
                        tot_pop = bits.cat(p1, bits.mk_repeat(u, exp))
                        return s, p1, tot_pop, SBIT_EMPTY
                    m = bits.count_prefix_repeats(rem1, u, exp - 1)
                    if m > 0:
                        self.pow_jumps_expand += 1
                        t_jumped = 1 + m
                        pop_t = bits.cat(p1, bits.mk_repeat(u, t_jumped))
                        rem_t = bits.drop(rem1, m * ul)
                        if t_jumped == exp:
                            return s, p1, pop_t, rem_t
                        t_rest = self._eval_pow_iter(base, rev, exp - t_jumped, s, bits.cat(p1, rem_t), cnt)
                        return self._compose((s, p1, pop_t, rem_t), t_rest)

            # Not in self-similar basin on step 1 (crossed breakpoint or slot boundary).
            # Step 1 already computed: advance 1 step, and if exp > 2 binary-split remaining `exp - 1`!
            if exp == 2:
                t2 = self._eval_sub(base, rev, s1, bits.cat(p1, rem1), cnt)
                return self._compose(t1, t2)
            # Check if step 2 enters a basin (common when 1 step enters an attracting piece!)
            t_rem = self._eval_pow_iter(base, rev, exp - 1, s1, bits.cat(p1, rem1), cnt) if exp <= 4 else self._eval_pow_binsplit(base, rev, exp - 1, s1, bits.cat(p1, rem1), cnt)
            return self._compose(t1, t_rem)

        return self._eval_pow_binsplit(base, rev, exp, s, stk, cnt)

    def _eval_pow_binsplit(
        self, base: P3bRope, rev: bool, exp: int, s: int, stk: SymBit, cnt: List[int],
    ) -> Tuple[int, SymBit, SymBit, SymBit]:
        """O(log exp) binary exponentiation split with orbit-jump probe at each level."""
        self.pow_binary_splits += 1
        if exp == 1:
            return self._eval_sub(base, rev, s, stk, cnt)
        half = exp >> 1
        t1 = self._eval_pow_iter(base, rev, half, s, stk, cnt)
        s1, p1, _, rem1 = t1
        t2 = self._eval_pow_iter(base, rev, exp - half, s1, self.bits.cat(p1, rem1), cnt)
        return self._compose(t1, t2)

    def _eval_sub(
        self, node: P3bRope, rev: bool, s: int, stk: SymBit, cnt: List[int],
    ) -> Tuple[int, SymBit, SymBit, SymBit]:
        self.total_calls += 1
        self.ops += 1
        cnt[0] += 1
        kind = node.kind
        if kind == "id":
            return s, SBIT_EMPTY, SBIT_EMPTY, stk
        if kind == "rev":
            assert node.left is not None
            return self._eval_sub(node.left, not rev, s, stk, cnt)
        lo, ts, sh = (node.lo, node.ts + node.sh, -node.sh) if rev else (node.lo, node.ts, node.sh)
        if s < lo or s >= ts:
            self.total_skips += 1
            return (s if s < lo else s + sh), SBIT_EMPTY, SBIT_EMPTY, stk
        if kind == "lift":
            assert node.left is not None
            s1, p, pop, rem = self._eval_sub(node.left, rev, s - node.m, stk, cnt)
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

        # Memo lookup for both `cat` and `pow`!
        memo = node._memo_rev if rev else node._memo_fwd
        if memo is not None and (hit := self._lookup(memo, s, stk)) is not None:
            return hit

        if kind == "pow":
            assert node.left is not None
            s2, tot_push, tot_pop, tot_rem = self._eval_pow_iter(node.left, rev, node.exp, s, stk, cnt)
        else:
            assert node.left is not None and node.right is not None
            u1, r1, u2, r2 = (node.right, True, node.left, True) if rev else (node.left, False, node.right, False)
            t1 = self._eval_sub(u1, r1, s, stk, cnt)
            s1, p1, _, rem1 = t1
            t2 = self._eval_sub(u2, r2, s1, bits.cat(p1, rem1), cnt)
            s2, tot_push, tot_pop, tot_rem = self._compose(t1, t2)

        memo = node._memo_rev if rev else node._memo_fwd
        if memo is None:
            memo = {}
            setattr(node, "_memo_rev" if rev else "_memo_fwd", memo)
        self._insert(memo, s, tot_pop, s2, tot_push)
        return s2, tot_push, tot_pop, tot_rem

    def eval_point(self, rope: P3bRope, pt: SymPoint) -> Tuple[SymPoint, int, int]:
        self.total_evals += 1
        if rope is P3B_ID or rope.kind == "id":
            self.ops += 1
            return pt, 1, 1
        e0, b0, cnt = self.ops, self.bits.ops, [0]
        s_out, push, _, rem = self._eval_sub(rope, False, pt[0], pt[1], cnt)
        out_sb = self.bits.strip_ones(self.bits.cat(push, rem))
        if out_sb.length > self.max_bit_len:
            self.max_bit_len = out_sb.length
        delta = (self.ops - e0) + (self.bits.ops - b0)
        if delta > self.max_single_eval_strict_ops:
            self.max_single_eval_strict_ops = delta
        return (s_out, out_sb), cnt[0], delta

    def eval_from_base(self, rope: P3bRope) -> SymPoint:
        """Evaluate `rope(0, ε)` with per-rope `_base_pt` memoization."""
        if rope is P3B_ID or rope.kind == "id":
            self.ops += 1
            return (0, SBIT_EMPTY)
        if rope._base_pt is not None:
            self.ops += 1
            self.base_pt_cache_hits += 1
            return rope._base_pt
        pt, _, _ = self.eval_point(rope, (0, SBIT_EMPTY))
        rope._base_pt = pt
        return pt


@dataclass
class P3bCell:
    tag: str
    traj: Optional[P3bRope] = None
    iv: Optional[SymPoint] = None  # Only used when enable_pure_traj=False (ablation mode!)
    is_closed: bool = False
    orig_id: int = -1


@dataclass
class P3bStats:
    u_commits: int = 0
    beta_commits: int = 0
    dup_ann: int = 0
    dup_comm: int = 0
    dup_app: int = 0
    dup_lam: int = 0
    dup_lapp: int = 0
    era_commits: int = 0
    stab_cancels: int = 0
    beta_o1_skips: int = 0
    strict_ram_ops: int = 0
    commit_base_ops: int = 0
    rope_ops: int = 0
    symbit_ops: int = 0
    eval_ops: int = 0
    jez_ops: int = 0
    jez_upgrades: int = 0
    max_single_step_strict_ram: int = 0
    max_single_eval_strict_ops: int = 0
    max_slot: int = 0
    max_bit_len: int = 0
    max_pop_len: int = 0
    total_alloc_ropes: int = 0
    total_alloc_symbits: int = 0
    repeat_nodes: int = 0
    pow_nodes_created: int = 0
    pow_merges: int = 0
    max_pow_exp: int = 1
    pow_evals: int = 0
    pow_jumps_fixed: int = 0
    pow_jumps_shift: int = 0
    pow_jumps_contract: int = 0
    pow_jumps_expand: int = 0
    pow_binary_splits: int = 0
    mirror_cancels: int = 0
    boundary_cancels: int = 0
    base_pt_cache_hits: int = 0
    eq_ptr_hits: int = 0
    eq_tail_skips: int = 0
    eq_memo_hits: int = 0
    eq_det_steps: int = 0
    a3p_evals: int = 0
    a3p_calls: int = 0
    a3p_hits: int = 0
    halted: bool = False
    wall_s: float = 0.0

    @property
    def strict_ram_per_u(self) -> float:
        return self.strict_ram_ops / max(1, self.u_commits)


class P3bNet:
    """10-Tag Pure-F+ Interaction Net with P3b Pure-Rope Trajectories, `Pow` Orbit-Jump, and Zero-AVL `SymBit`."""

    def __init__(
        self,
        enable_pure_traj: bool = True,
        enable_pow: bool = True,
        enable_orbit_jump: bool = True,
        enable_boundary_cancel: bool = True,
        enable_intern: bool = True,
        enable_jez_tier2: bool = True,
        enable_eq_memo: bool = True,
        record_decisions: bool = False,
    ) -> None:
        self.enable_pure_traj = enable_pure_traj
        self.enable_pow = enable_pow
        self.enable_orbit_jump = enable_orbit_jump
        self.bits = SymBitOps(enable_jez_tier2=enable_jez_tier2, enable_eq_memo=enable_eq_memo)
        self.rope_ops = P3bRopeOps(
            enable_pow=enable_pow,
            enable_boundary_cancel=enable_boundary_cancel,
            enable_intern=enable_intern,
            enable_dag_safe_avl=True,
        )
        self.evaluator = P3bRopeEval(self.bits, enable_orbit_jump=enable_orbit_jump)
        self._x0 = self.rope_ops.mk_bshift(0, 1, False)
        self._del0_fwd = self.rope_ops.mk_bshift(0, 1, True)
        # Reset init ops so stats count compile+run cleanly
        self.rope_ops.ops = 0
        self.nodes: Dict[int, P3bCell] = {}
        self.mate: Dict[Endpoint, Tuple[Endpoint, P3bRope]] = {}
        self.next_id = 0
        self.active_pairs: Set[Tuple[int, int]] = set()
        self._active_fifo: Deque[Tuple[int, int]] = deque()
        self.closed_loops = 0
        self.stats = P3bStats()
        self.record_decisions = record_decisions
        self.decisions: List[Tuple[int, str]] = []

    def alloc(
        self,
        tag: str,
        lvl: Optional[int] = None,
        traj: Optional[P3bRope] = None,
        iv: Optional[SymPoint] = None,
        is_closed: bool = False,
        orig_id: Optional[int] = None,
    ) -> int:
        nid = self.next_id
        self.next_id += 1
        if tag in ("dupPos", "dupNeg"):
            if self.enable_pure_traj:
                if traj is None:
                    assert lvl is not None
                    traj = P3B_ID if lvl == 0 else self.rope_ops.mk_bshift(0, lvl, False)
            else:
                if iv is None:
                    assert lvl is not None
                    iv = (lvl, SBIT_EMPTY)
                if iv[0] > self.stats.max_slot:
                    self.stats.max_slot = iv[0]
        oid = (nid if orig_id is None else orig_id) if tag in ("dupPos", "dupNeg") else -1
        self.nodes[nid] = P3bCell(tag=tag, traj=traj, iv=iv, is_closed=is_closed, orig_id=oid)
        return nid

    def link(self, a: Endpoint, b: Endpoint, w: P3bRope = P3B_ID) -> None:
        if a == b:
            self.closed_loops += 1
            return
        self.mate[a] = (b, w)
        self.mate[b] = (a, self.rope_ops.rev(w))
        if a[0] == "port" and b[0] == "port" and a[2] == 0 and b[2] == 0:
            pa, pb = TAG_PRINCIPAL[self.nodes[a[1]].tag], TAG_PRINCIPAL[self.nodes[b[1]].tag]
            if pa == pb:
                raise P3bError(f"Same polarity principal link: {a} -- {b}")
            pair = (a[1], b[1]) if pa == POS else (b[1], a[1])
            if pair not in self.active_pairs:
                self.active_pairs.add(pair)
                self._active_fifo.append(pair)

    def compile_term(self, term: Term, placement: str = "allAPP", root_demand: str = "nfrc") -> int:
        assert is_closed(term), "P3bNet requires a closed lambda-term"
        adj: Dict[Tuple, List[Tuple[Tuple, P3bRope]]] = {}
        vid_counter = 0

        def new_vjoint() -> Tuple[str, int]:
            nonlocal vid_counter
            vid_counter += 1
            return ("v", vid_counter)

        def vlink(a: Tuple, b: Tuple, w: P3bRope = P3B_ID) -> None:
            adj.setdefault(a, []).append((b, w))
            adj.setdefault(b, []).append((a, self.rope_ops.rev(w)))

        def ep_joint(ep: Endpoint) -> Tuple:
            return ("ep", ep)

        def make_del0_chain(cnt: int) -> P3bRope:
            return P3B_ID if cnt <= 0 else self.rope_ops.mk_bshift(0, cnt, False)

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
                acc = self.rope_ops.cat(acc, ws)
                prev, curr = curr, nxt
            ep2: Endpoint = curr[1]
            visited_eps.add(ep1)
            visited_eps.add(ep2)
            self.link(ep1, ep2, acc)
        return len(self.nodes)

    def _begin_contract(self, pos_id: int, neg_id: int):
        a, b = self.nodes.pop(pos_id), self.nodes.pop(neg_id)
        oa, w_ab = self.mate.pop(("port", pos_id, 0))
        ob, _ = self.mate.pop(("port", neg_id, 0))
        assert oa == ("port", neg_id, 0) and ob == ("port", pos_id, 0)
        ka, kb = len(TAG_AUX[a.tag]), len(TAG_AUX[b.tag])
        o2s: Dict[Endpoint, Endpoint] = {}
        sa = [o2s.setdefault(("port", pos_id, s), ("sock", s - 1, 0)) for s in range(1, ka + 1)]
        sb = [o2s.setdefault(("port", neg_id, s), ("sock", ka + s - 1, 0)) for s in range(1, kb + 1)]
        self._sock_outer: Dict[Endpoint, Tuple[Endpoint, P3bRope]] = {}
        for old_ep, sock in o2s.items():
            other, w = self.mate.pop(old_ep)
            if other in o2s:
                self._sock_outer[sock] = (o2s[other], w)
            else:
                del self.mate[other]
                self._sock_outer[sock] = (other, w)
        self._pending: List[Tuple[Endpoint, Endpoint, P3bRope]] = []
        return a, b, w_ab, sa, sb

    def _patch(self, u: Endpoint, v: Endpoint, w: P3bRope = P3B_ID) -> None:
        self._pending.append((u, v, w))

    def _end_contract(self) -> None:
        adj: Dict[Endpoint, List[Tuple[Endpoint, P3bRope]]] = {}

        def add(u: Endpoint, v: Endpoint, w: P3bRope) -> None:
            adj.setdefault(u, []).append((v, w))
            adj.setdefault(v, []).append((u, self.rope_ops.rev(w)))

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
                acc = self.rope_ops.cat(acc, ws)
                prev, cur = cur, nxt
            vis.update((ep, cur))
            self.link(ep, cur, acc)
        self._sock_outer.clear()
        self._pending.clear()

    def _charge_ops(self, r0: int, b0: int, e0: int, base: int = 1) -> None:
        dr = self.rope_ops.ops - r0
        db = self.bits.ops - b0
        de = self.evaluator.ops - e0
        tot = base + dr + db + de
        self.stats.commit_base_ops += base
        self.stats.rope_ops += dr
        self.stats.symbit_ops += db
        self.stats.eval_ops += de
        self.stats.strict_ram_ops += tot
        if tot > self.stats.max_single_step_strict_ram:
            self.stats.max_single_step_strict_ram = tot

    def _eval_iv(self, rope: P3bRope, pt: SymPoint) -> SymPoint:
        res, _, _ = self.evaluator.eval_point(rope, pt)
        if res[0] > self.stats.max_slot:
            self.stats.max_slot = res[0]
        return res

    def step_pair(self, pos_id: int, neg_id: int) -> str:
        r0, b0, e0 = self.rope_ops.ops, self.bits.ops, self.evaluator.ops
        self.active_pairs.remove((pos_id, neg_id))
        self.stats.u_commits += 1
        a, b, w_ab, ext_a, ext_b = self._begin_contract(pos_id, neg_id)
        ta, tb = a.tag, b.tag

        # 1. Erasers
        if ta == "eraPos" or tb == "eraNeg":
            self.stats.era_commits += 1
            ext, other_tag = (ext_b, tb) if ta == "eraPos" else (ext_a, ta)
            for j, pol in enumerate(TAG_AUX[other_tag]):
                self._patch(ext[j], ("port", self.alloc("eraPos" if pol == POS else "eraNeg"), 0))
            self._end_contract()
            self._charge_ops(r0, b0, e0)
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
            self._charge_ops(r0, b0, e0)
            return f"lapp_{tb}"

        if ta == "lam" and tb == "frc":
            ln = self.alloc("lam", is_closed=a.is_closed)
            self._patch(("port", ln, 0), ext_b[0], w_ab)
            self._patch(ext_a[0], ("port", ln, 1))
            self._patch(ext_a[1], ("port", ln, 2))
            self._end_contract()
            self._charge_ops(r0, b0, e0)
            return "lam_frc"

        if ta == "nfrcPos" and tb == "nfrcNeg":
            self._patch(ext_a[0], ext_b[0], w_ab)
            self._end_contract()
            self._charge_ops(r0, b0, e0)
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
            self._charge_ops(r0, b0, e0)
            return "lam_nfrcNeg"

        if ta == "nfrcPos":
            c0 = self.alloc(
                tb, traj=b.traj, iv=b.iv, orig_id=(b.orig_id if tb == "dupNeg" else None)
            )
            self._patch(ext_a[0], ("port", c0, 0), w_ab)
            for j, pol in enumerate(TAG_AUX[tb]):
                fj = self.alloc("nfrcPos" if pol == POS else "nfrcNeg")
                self._patch(("port", fj, 0), ext_b[j])
                self._patch(("port", c0, j + 1), ("port", fj, 1))
            self._end_contract()
            self._charge_ops(r0, b0, e0)
            return f"nfrcPos_{tb}"

        if ta == "dupPos" and tb in ("frc", "nfrcNeg"):
            c0, c1 = self.alloc(tb), self.alloc(tb)
            f0 = self.alloc("dupPos", traj=a.traj, iv=a.iv, orig_id=a.orig_id)
            self._patch(ext_a[0], ("port", c0, 0))
            self._patch(ext_a[1], ("port", c1, 0))
            self._patch(("port", f0, 0), ext_b[0], w_ab)
            self._patch(("port", c0, 1), ("port", f0, 1))
            self._patch(("port", c1, 1), ("port", f0, 2))
            self._end_contract()
            self._charge_ops(r0, b0, e0)
            return f"dupPos_{tb}"

        # 3. Beta (`lam >< app`) — ONLY needs 1 bit: `slot(w_ab(0, ε)) == 0`!
        if ta == "lam" and tb == "app":
            self.stats.beta_commits += 1
            if w_ab is P3B_ID or w_ab.lo > 0:
                self.stats.beta_o1_skips += 1
                is_slot0 = True
            elif w_ab.ts == 0:
                self.stats.beta_o1_skips += 1
                is_slot0 = (w_ab.sh == 0)
            else:
                pt0 = self.evaluator.eval_from_base(w_ab)
                if pt0[0] > self.stats.max_slot:
                    self.stats.max_slot = pt0[0]
                is_slot0 = (pt0[0] == 0)
            if is_slot0:
                w_beta = self.rope_ops.cat(self._del0_fwd, w_ab)
            else:
                w_beta = self.rope_ops.cat(self.rope_ops.lift(w_ab, 1), self._del0_fwd)
            self._patch(ext_a[0], ext_b[0], w_beta)
            self._patch(ext_a[1], ext_b[1], w_beta)
            self._end_contract()
            self._charge_ops(r0, b0, e0)
            return "beta"

        # 4. `dupPos >< dupNeg`
        if ta == "dupPos" and tb == "dupNeg":
            if self.enable_pure_traj:
                assert a.traj is not None and b.traj is not None
                p_ja = self.rope_ops.cat(a.traj, w_ab)
                if p_ja is b.traj:
                    self.stats.stab_cancels += 1
                    is_eq = True
                else:
                    w_loop = self.rope_ops.cat(p_ja, self.rope_ops.rev(b.traj))
                    if w_loop is P3B_ID or w_loop.lo > 0 or (w_loop.ts == 0 and w_loop.sh == 0):
                        self.stats.stab_cancels += 1
                        is_eq = True
                    elif w_loop.ts == 0 and w_loop.sh != 0:
                        self.stats.stab_cancels += 1
                        is_eq = False
                    else:
                        pt_a = self.evaluator.eval_from_base(p_ja)
                        pt_b = self.evaluator.eval_from_base(b.traj)
                        if pt_a[0] > self.stats.max_slot:
                            self.stats.max_slot = pt_a[0]
                        if pt_b[0] > self.stats.max_slot:
                            self.stats.max_slot = pt_b[0]
                        is_eq = (pt_a[0] == pt_b[0]) and self.bits.eq(pt_a[1], pt_b[1])

                if is_eq:
                    self.stats.dup_ann += 1
                    self._patch(ext_a[0], ext_b[0], w_ab)
                    self._patch(ext_a[1], ext_b[1], w_ab)
                    rule = "dup_ann"
                else:
                    self.stats.dup_comm += 1
                    p_jb = self.rope_ops.cat(b.traj, self.rope_ops.rev(w_ab))
                    c0 = self.alloc("dupNeg", traj=p_jb, orig_id=b.orig_id)
                    c1 = self.alloc("dupNeg", traj=p_jb, orig_id=b.orig_id)
                    f0 = self.alloc("dupPos", traj=p_ja, orig_id=a.orig_id)
                    f1 = self.alloc("dupPos", traj=p_ja, orig_id=a.orig_id)
                    self._patch(ext_a[0], ("port", c0, 0), P3B_ID)
                    self._patch(ext_a[1], ("port", c1, 0), P3B_ID)
                    self._patch(("port", f0, 0), ext_b[0], P3B_ID)
                    self._patch(("port", f1, 0), ext_b[1], P3B_ID)
                    for i, c in enumerate((c0, c1)):
                        for j, f in enumerate((f0, f1)):
                            self._patch(("port", c, j + 1), ("port", f, i + 1), w_ab)
                    rule = "dup_comm"
            else:
                assert a.iv is not None and b.iv is not None
                ja = self._eval_iv(w_ab, a.iv)
                is_eq = (ja[0] == b.iv[0]) and self.bits.eq(ja[1], b.iv[1])
                if is_eq:
                    self.stats.dup_ann += 1
                    self._patch(ext_a[0], ext_b[0], w_ab)
                    self._patch(ext_a[1], ext_b[1], w_ab)
                    rule = "dup_ann"
                else:
                    self.stats.dup_comm += 1
                    jb = self._eval_iv(self.rope_ops.rev(w_ab), b.iv)
                    c0 = self.alloc("dupNeg", iv=jb, orig_id=b.orig_id)
                    c1 = self.alloc("dupNeg", iv=jb, orig_id=b.orig_id)
                    f0 = self.alloc("dupPos", iv=ja, orig_id=a.orig_id)
                    f1 = self.alloc("dupPos", iv=ja, orig_id=a.orig_id)
                    self._patch(ext_a[0], ("port", c0, 0), P3B_ID)
                    self._patch(ext_a[1], ("port", c1, 0), P3B_ID)
                    self._patch(("port", f0, 0), ext_b[0], P3B_ID)
                    self._patch(("port", f1, 0), ext_b[1], P3B_ID)
                    for i, c in enumerate((c0, c1)):
                        for j, f in enumerate((f0, f1)):
                            self._patch(("port", c, j + 1), ("port", f, i + 1), w_ab)
                    rule = "dup_comm"
            if self.record_decisions:
                self.decisions.append((self.stats.u_commits, rule))
            self._end_contract()
            self._charge_ops(r0, b0, e0)
            return rule

        # 5. `dupPos >< app` — ZERO eval in Pure-Trajectory mode!
        if ta == "dupPos" and tb == "app":
            self.stats.dup_app += 1
            if self.enable_pure_traj:
                assert a.traj is not None
                p_ja = self.rope_ops.cat(a.traj, w_ab)
                c0, c1 = self.alloc("app"), self.alloc("app")
                f0 = self.alloc("dupNeg", traj=p_ja, orig_id=a.orig_id)
                f1 = self.alloc("dupPos", traj=p_ja, orig_id=a.orig_id)
            else:
                assert a.iv is not None
                ja = self._eval_iv(w_ab, a.iv)
                c0, c1 = self.alloc("app"), self.alloc("app")
                f0 = self.alloc("dupNeg", iv=ja, orig_id=a.orig_id)
                f1 = self.alloc("dupPos", iv=ja, orig_id=a.orig_id)
            self._patch(ext_a[0], ("port", c0, 0), w_ab)
            self._patch(ext_a[1], ("port", c1, 0), w_ab)
            self._patch(("port", f0, 0), ext_b[0], P3B_ID)
            self._patch(("port", f1, 0), ext_b[1], P3B_ID)
            self._patch(("port", c0, 1), ("port", f0, 1), P3B_ID)
            self._patch(("port", c1, 1), ("port", f0, 2), P3B_ID)
            self._patch(("port", c0, 2), ("port", f1, 1), P3B_ID)
            self._patch(("port", c1, 2), ("port", f1, 2), P3B_ID)
            self._end_contract()
            self._charge_ops(r0, b0, e0)
            return "dup_app"

        # 6. `lam >< dupNeg` — ZERO eval in Pure-Trajectory mode! Exact orbit closure: `cat(x0, lift(Q, 1))`!
        if ta == "lam" and tb == "dupNeg":
            self.stats.dup_lam += 1
            if self.enable_pure_traj:
                assert b.traj is not None
                q = self.rope_ops.cat(b.traj, self.rope_ops.rev(w_ab))
                p_jb_lifted = self.rope_ops.cat(self._x0, self.rope_ops.lift(q, 1))
                c0 = self.alloc("lam", is_closed=a.is_closed)
                c1 = self.alloc("lam", is_closed=a.is_closed)
                f0 = self.alloc("dupPos", traj=p_jb_lifted, orig_id=b.orig_id)
                f1 = self.alloc("dupNeg", traj=p_jb_lifted, orig_id=b.orig_id)
            else:
                assert b.iv is not None
                jb = self._eval_iv(self.rope_ops.rev(w_ab), b.iv)
                jb_lifted = (jb[0] + 1, jb[1])
                if jb_lifted[0] > self.stats.max_slot:
                    self.stats.max_slot = jb_lifted[0]
                c0 = self.alloc("lam", is_closed=a.is_closed)
                c1 = self.alloc("lam", is_closed=a.is_closed)
                f0 = self.alloc("dupPos", iv=jb_lifted, orig_id=b.orig_id)
                f1 = self.alloc("dupNeg", iv=jb_lifted, orig_id=b.orig_id)
            self._patch(("port", c0, 0), ext_b[0], w_ab)
            self._patch(("port", c1, 0), ext_b[1], w_ab)
            self._patch(ext_a[0], ("port", f0, 0), P3B_ID)
            self._patch(ext_a[1], ("port", f1, 0), P3B_ID)
            self._patch(("port", f0, 1), ("port", c0, 1), P3B_ID)
            self._patch(("port", f0, 2), ("port", c1, 1), P3B_ID)
            self._patch(("port", f1, 1), ("port", c0, 2), P3B_ID)
            self._patch(("port", f1, 2), ("port", c1, 2), P3B_ID)
            self._end_contract()
            self._charge_ops(r0, b0, e0)
            return "dup_lam"

        # 7. `lapp >< dupNeg` — ZERO eval in Pure-Trajectory mode!
        if ta == "lapp" and tb == "dupNeg":
            self.stats.dup_lapp += 1
            if self.enable_pure_traj:
                assert b.traj is not None
                p_jb = self.rope_ops.cat(b.traj, self.rope_ops.rev(w_ab))
                c0, c1 = self.alloc("lapp"), self.alloc("lapp")
                f0 = self.alloc("dupNeg", traj=p_jb, orig_id=b.orig_id)
                f1 = self.alloc("dupNeg", traj=p_jb, orig_id=b.orig_id)
            else:
                assert b.iv is not None
                jb = self._eval_iv(self.rope_ops.rev(w_ab), b.iv)
                c0, c1 = self.alloc("lapp"), self.alloc("lapp")
                f0 = self.alloc("dupNeg", iv=jb, orig_id=b.orig_id)
                f1 = self.alloc("dupNeg", iv=jb, orig_id=b.orig_id)
            self._patch(("port", c0, 0), ext_b[0], w_ab)
            self._patch(("port", c1, 0), ext_b[1], w_ab)
            self._patch(ext_a[0], ("port", f0, 0), P3B_ID)
            self._patch(ext_a[1], ("port", f1, 0), P3B_ID)
            self._patch(("port", f0, 1), ("port", c0, 1), P3B_ID)
            self._patch(("port", f0, 2), ("port", c1, 1), P3B_ID)
            self._patch(("port", f1, 1), ("port", c0, 2), P3B_ID)
            self._patch(("port", f1, 2), ("port", c1, 2), P3B_ID)
            self._end_contract()
            self._charge_ops(r0, b0, e0)
            return "dup_lapp"

        raise P3bError(f"Unhandled active pair {ta} >< {tb}")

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

    def run(
        self,
        schedule: str = "fifo",
        seed: int = 0,
        max_steps: int = 50_000,
        max_strict_ram: int = 0,
        max_wall_s: float = 0.0,
    ) -> P3bStats:
        t0 = time.perf_counter()
        rng = random.Random(seed)
        steps = 0
        while self.active_pairs and steps < max_steps:
            if max_strict_ram > 0 and self.stats.strict_ram_ops >= max_strict_ram:
                break
            if max_wall_s > 0.0 and (steps & 255) == 0 and (time.perf_counter() - t0) >= max_wall_s:
                break
            p = self._pick_pair(schedule, rng)
            self.step_pair(p[0], p[1])
            steps += 1

        self.stats.wall_s = time.perf_counter() - t0
        self.stats.halted = len(self.active_pairs) == 0
        self.stats.total_alloc_ropes = self.rope_ops.allocated
        self.stats.total_alloc_symbits = self.bits.allocated
        self.stats.repeat_nodes = self.bits.repeat_nodes
        self.stats.pow_nodes_created = self.rope_ops.pow_nodes_created
        self.stats.pow_merges = self.rope_ops.pow_merges
        self.stats.max_pow_exp = self.rope_ops.max_pow_exp
        self.stats.pow_evals = self.evaluator.pow_evals
        self.stats.pow_jumps_fixed = self.evaluator.pow_jumps_fixed
        self.stats.pow_jumps_shift = self.evaluator.pow_jumps_shift
        self.stats.pow_jumps_contract = self.evaluator.pow_jumps_contract
        self.stats.pow_jumps_expand = self.evaluator.pow_jumps_expand
        self.stats.pow_binary_splits = self.evaluator.pow_binary_splits
        self.stats.mirror_cancels = self.rope_ops.mirror_cancels
        self.stats.boundary_cancels = self.rope_ops.boundary_cancels
        self.stats.base_pt_cache_hits = self.evaluator.base_pt_cache_hits
        self.stats.eq_ptr_hits = self.bits.eq_ptr_hits
        self.stats.eq_tail_skips = self.bits.eq_tail_skips
        self.stats.eq_memo_hits = self.bits.eq_memo_hits
        self.stats.eq_det_steps = self.bits.eq_det_steps
        self.stats.jez_ops = self.bits.jez_ops
        self.stats.jez_upgrades = self.bits.jez_upgrades
        self.stats.a3p_evals = self.evaluator.total_evals
        self.stats.a3p_calls = self.evaluator.total_calls
        self.stats.a3p_hits = self.evaluator.total_hits
        self.stats.max_bit_len = self.evaluator.max_bit_len
        self.stats.max_pop_len = self.evaluator.max_pop_len
        self.stats.max_single_eval_strict_ops = self.evaluator.max_single_eval_strict_ops
        return self.stats

    def readback(self, fuel: int = 200_000) -> Term:
        """Exact dyadic-point readback for soundness verification against LS10FusedNet."""
        def transport(ctx, w: P3bRope):
            if not ctx or w is P3B_ID:
                return ctx
            out = {}
            for (slot, bstr), stk in ctx:
                iv, _, _ = self.evaluator.eval_point(w, (slot, self.bits.from_str(bstr)))
                out[(iv[0], self.bits.to_str(iv[1]))] = stk
            return tuple(sorted(out.items()))

        def iv_key(c: P3bCell) -> Tuple[int, str]:
            if self.enable_pure_traj:
                assert c.traj is not None
                pt = self.evaluator.eval_from_base(c.traj)
            else:
                assert c.iv is not None
                pt = c.iv
            return (pt[0], self.bits.to_str(pt[1]))

        def go(ep: Endpoint, env: List[Tuple[int, Tuple]], ctx: Tuple, rem: int) -> Term:
            if rem <= 0:
                raise P3bError("Readback fuel exhausted")
            nxt, w = self.mate[ep]
            ctx2 = transport(ctx, w)
            if nxt == ROOT_EP:
                raise P3bError("Readback hit ROOT")
            nid, slot = nxt[1], nxt[2]
            c = self.nodes[nid]
            if c.tag in ("nfrcPos", "nfrcNeg", "frc"):
                return go(("port", nid, 1 if slot == 0 else 0), env, ctx2, rem - 1)
            if c.tag == "lam" and slot == 0:
                bk = (nid, ctx2)
                inner_ctx = tuple(((s + 1, bstr), stk) for (s, bstr), stk in ctx2)
                return Lam(go(("port", nid, 2), [bk] + env, inner_ctx, rem - 1))
            if c.tag == "lam" and slot == 1:
                outer_at_var = tuple(((s - 1, bstr), stk) for (s, bstr), stk in ctx2 if s >= 1)
                bk = (nid, outer_at_var)
                return Var(env.index(bk))
            if c.tag == "app" and slot == 2:
                return App(go(("port", nid, 0), env, ctx2, rem - 1), go(("port", nid, 1), env, ctx2, rem - 1))
            if c.tag == "lapp" and slot == 0:
                return App(go(("port", nid, 2), env, ctx2, rem - 1), go(("port", nid, 1), env, ctx2, rem - 1))
            if c.tag in ("dupNeg", "dupPos") and slot in (1, 2):
                d = dict(ctx2)
                k = iv_key(c)
                d[k] = d.get(k, ()) + (slot,)
                return go(("port", nid, 0), env, tuple(sorted(d.items())), rem - 1)
            if c.tag in ("dupNeg", "dupPos") and slot == 0:
                d = dict(ctx2)
                k = iv_key(c)
                stk = d[k]
                if len(stk) == 1:
                    del d[k]
                else:
                    d[k] = stk[:-1]
                return go(("port", nid, stk[-1]), env, tuple(sorted(d.items())), rem - 1)
            raise P3bError(f"Readback stuck at {c.tag} slot {slot}")

        return go(ROOT_EP, [], (), fuel)
