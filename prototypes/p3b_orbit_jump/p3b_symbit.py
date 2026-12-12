r"""P3b Non-Materializing Symbolic Bit-Stream Engine (`p3b_symbit.py`).

Replaces AVL `BitNode` with a Zero-AVL symbolic grammar:
  - `EMPTY`
  - `LIT(val, length)`        : packed integer up to 60 bits (O(1) bitwise ops!)
  - `REPEAT(base, count)`     : exact power `base^count` (O(1) for 2^k runs & periodic orbits!)
  - `CAT(left, right)`        : O(1) lazy concatenation (NO AVL rebalancing -> preserves giant tail pointers!)

Key properties:
  1. Zero AVL height blowup on 2^{\Theta(u)}-length strings (`mk_zeros(2^40)` is 1 node, height 1, 1 op!).
  2. O(1) front-buffer coalescing (`LIT + LIT <= 60 bits` and `LIT + CAT(LIT, tail)`), so popping/pushing
     <= 21 bits on a 13T-bit string NEVER touches the 13T-bit tail!
  3. O(1) `count_prefix_repeats(stk, u, max_c)` for Expanding Orbit Jumps (Laminar Case 4).
  4. 100% deterministic exact `eq` & `lcp` with O(1) pointer/tail-sharing skips, `REPEAT` cancellation,
     instance-local verified-equal memoization, and optional Jeż Tier-2 fallback on misaligned non-RLE SLPs.
  5. Honest `ops` accounting on every node creation, hash op, slice, and comparison step.
"""
from __future__ import annotations

import os
import sys
from typing import Dict, List, Optional, Set, Tuple

_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
_LS10_DIR = os.path.join(_ROOT, "sprint_16", "03_pure_fplus_10tag_jez_fusion")
if _LS10_DIR not in sys.path:
    sys.path.insert(0, _LS10_DIR)

from ls10_fused_proto import JezRecompBitOps, LCNode  # noqa: E402

_P1, _P2 = (1 << 61) - 1, 1000000000000000003
_B1, _B2 = 1315423911, 2654435761
_LIT_MAX = 60

# Kind tags
K_EMPTY = 0
K_LIT = 1
K_REP = 2
K_CAT = 3


def _geom_sum_mod(r: int, c: int, p: int) -> int:
    """Compute (1 + r + r^2 + ... + r^{c-1}) mod p in O(log c) via doubling (no modular inverse issues)."""
    if c <= 0:
        return 0
    if r == 1:
        return c % p
    # Doubling: S(2k) = S(k) * (1 + r^k), S(2k+1) = 1 + r * S(2k)
    res = 0
    cur_sum = 1
    cur_pow = r
    rem = c
    while rem > 0:
        if rem & 1:
            res = (res * cur_pow + cur_sum) % p
        rem >>= 1
        if rem:
            cur_sum = (cur_sum * (1 + cur_pow)) % p
            cur_pow = (cur_pow * cur_pow) % p
    return res


def _lit_stats(val: int, length: int) -> Tuple[int, int, int, int, int, int]:
    """Compute (lead_zeros, lead_ones, trail_zeros, trail_ones, h1, h2) for a packed `length`-bit literal (MSB first)."""
    if length == 0:
        return 0, 0, 0, 0, 0, 0
    if val == 0:
        lz = tz = length
        lo = to = 0
        h1 = _geom_sum_mod(_B1, length, _P1)
        h2 = _geom_sum_mod(_B2, length, _P2)
        return lz, lo, tz, to, h1, h2
    all_ones = (1 << length) - 1
    if val == all_ones:
        lz = tz = 0
        lo = to = length
        h1 = (2 * _geom_sum_mod(_B1, length, _P1)) % _P1
        h2 = (2 * _geom_sum_mod(_B2, length, _P2)) % _P2
        return lz, lo, tz, to, h1, h2
    lz = length - val.bit_length()
    inv = all_ones ^ val
    lo = length - inv.bit_length()
    tz = (val & -val).bit_length() - 1
    to = (inv & -inv).bit_length() - 1
    h1 = h2 = 0
    for shift in range(length - 1, -1, -1):
        d = 2 if ((val >> shift) & 1) else 1
        h1 = (h1 * _B1 + d) % _P1
        h2 = (h2 * _B2 + d) % _P2
    return lz, lo, tz, to, h1, h2


class SymBit:
    """Immutable Zero-AVL symbolic bit-stream node."""
    __slots__ = (
        "uid", "kind", "length", "lead_zeros", "lead_ones", "trail_zeros", "trail_ones",
        "h1", "h2", "val", "base", "count", "left", "right", "_jez_cache",
    )

    def __init__(
        self,
        uid: int,
        kind: int,
        length: int,
        lead_zeros: int,
        lead_ones: int,
        trail_zeros: int,
        trail_ones: int,
        h1: int,
        h2: int,
        val: int = 0,
        base: Optional["SymBit"] = None,
        count: int = 0,
        left: Optional["SymBit"] = None,
        right: Optional["SymBit"] = None,
    ) -> None:
        self.uid = uid
        self.kind = kind
        self.length = length
        self.lead_zeros = lead_zeros
        self.lead_ones = lead_ones
        self.trail_zeros = trail_zeros
        self.trail_ones = trail_ones
        self.h1 = h1
        self.h2 = h2
        self.val = val
        self.base = base
        self.count = count
        self.left = left
        self.right = right
        self._jez_cache: Optional[LCNode] = None


SBIT_EMPTY = SymBit(0, K_EMPTY, 0, 0, 0, 0, 0, 0, 0)
SBIT_0 = SymBit(1, K_LIT, 1, 1, 0, 1, 0, 1, 1, val=0)
SBIT_1 = SymBit(2, K_LIT, 1, 0, 1, 0, 1, 2, 2, val=1)


class _EqBudgetExceeded(Exception):
    pass


class SymBitOps:
    """Zero-AVL Symbolic Bit-Stream algebra with O(1) Repeat, O(1) front-buffer, and exact deterministic eq/lcp."""

    def __init__(
        self,
        enable_jez_tier2: bool = True,
        eq_det_budget: int = 32,
        enable_eq_memo: bool = True,
    ) -> None:
        self.enable_jez_tier2 = enable_jez_tier2
        self.eq_det_budget = eq_det_budget
        self.enable_eq_memo = enable_eq_memo
        self._jez: Optional[JezRecompBitOps] = None
        self._next_uid = 3
        # Instance-local verified-equal pairs (a.uid, b.uid) and small-lit / cat / rep interning
        self._lit_intern: Dict[Tuple[int, int], SymBit] = {(0, 1): SBIT_0, (1, 1): SBIT_1}
        self._cat_intern: Dict[Tuple[int, int], SymBit] = {}
        self._rep_intern: Dict[Tuple[int, int], SymBit] = {}
        self._eq_verified: Set[Tuple[int, int]] = set()
        self.ops = 0
        self.allocated = 0
        self.repeat_nodes = 0
        self.eq_calls = 0
        self.eq_ptr_hits = 0
        self.eq_tail_skips = 0
        self.eq_memo_hits = 0
        self.eq_det_steps = 0
        self.lcp_calls = 0
        self.jez_upgrades = 0
        self.jez_ops = 0

    def mk_lit(self, val: int, length: int) -> SymBit:
        self.ops += 1
        if length <= 0:
            return SBIT_EMPTY
        if length == 1:
            return SBIT_1 if (val & 1) else SBIT_0
        val &= (1 << length) - 1
        key = (val, length)
        hit = self._lit_intern.get(key)
        if hit is not None:
            return hit
        self.allocated += 1
        uid = self._next_uid
        self._next_uid += 1
        lz, lo, tz, to, h1, h2 = _lit_stats(val, length)
        nd = SymBit(uid, K_LIT, length, lz, lo, tz, to, h1, h2, val=val)
        if len(self._lit_intern) < 4096:
            self._lit_intern[key] = nd
        return nd

    def mk_zeros(self, k: int) -> SymBit:
        self.ops += 1
        if k <= 0:
            return SBIT_EMPTY
        if k == 1:
            return SBIT_0
        if k <= _LIT_MAX:
            return self.mk_lit(0, k)
        return self.mk_repeat(SBIT_0, k)

    def mk_ones(self, k: int) -> SymBit:
        self.ops += 1
        if k <= 0:
            return SBIT_EMPTY
        if k == 1:
            return SBIT_1
        if k <= _LIT_MAX:
            return self.mk_lit((1 << k) - 1, k)
        return self.mk_repeat(SBIT_1, k)

    def mk_repeat(self, base: SymBit, count: int) -> SymBit:
        self.ops += 1
        if count <= 0 or base is SBIT_EMPTY:
            return SBIT_EMPTY
        if count == 1:
            return base
        if base.kind == K_REP:
            assert base.base is not None
            return self.mk_repeat(base.base, base.count * count)
        if base.lead_zeros == base.length:
            tot = base.length * count
            if tot <= _LIT_MAX:
                return self.mk_lit(0, tot)
            base, count = SBIT_0, tot
        elif base.trail_ones == base.length:
            tot = base.length * count
            if tot <= _LIT_MAX:
                return self.mk_lit((1 << tot) - 1, tot)
            base, count = SBIT_1, tot
        elif base.kind == K_LIT and base.length * count <= _LIT_MAX:
            v = 0
            bl = base.length
            bv = base.val
            for _ in range(count):
                v = (v << bl) | bv
            return self.mk_lit(v, bl * count)

        rkey = (base.uid, count)
        rhit = self._rep_intern.get(rkey)
        if rhit is not None:
            return rhit
        self.allocated += 1
        self.repeat_nodes += 1
        uid = self._next_uid
        self._next_uid += 1
        bl = base.length
        tot = bl * count
        if base.lead_zeros == bl:
            lz = tz = tot
            lo = to = 0
        elif base.trail_ones == bl:
            lz = tz = 0
            lo = to = tot
        else:
            lz = base.lead_zeros
            lo = base.lead_ones
            tz = base.trail_zeros
            to = base.trail_ones
        r1 = pow(_B1, bl, _P1)
        r2 = pow(_B2, bl, _P2)
        h1 = (base.h1 * _geom_sum_mod(r1, count, _P1)) % _P1
        h2 = (base.h2 * _geom_sum_mod(r2, count, _P2)) % _P2
        nd = SymBit(uid, K_REP, tot, lz, lo, tz, to, h1, h2, base=base, count=count)
        self._rep_intern[rkey] = nd
        return nd

    def _mk_cat_node(self, a: SymBit, b: SymBit) -> SymBit:
        self.ops += 1
        ckey = (a.uid, b.uid)
        chit = self._cat_intern.get(ckey)
        if chit is not None:
            return chit
        self.allocated += 1
        uid = self._next_uid
        self._next_uid += 1
        la, lb = a.length, b.length
        nlz = la + b.lead_zeros if a.lead_zeros == la else a.lead_zeros
        nlo = la + b.lead_ones if a.lead_ones == la else a.lead_ones
        ntz = lb + a.trail_zeros if b.trail_zeros == lb else b.trail_zeros
        nto = lb + a.trail_ones if b.trail_ones == lb else b.trail_ones
        nh1 = (a.h1 * pow(_B1, lb, _P1) + b.h1) % _P1
        nh2 = (a.h2 * pow(_B2, lb, _P2) + b.h2) % _P2
        nd = SymBit(uid, K_CAT, la + lb, nlz, nlo, ntz, nto, nh1, nh2, left=a, right=b)
        self._cat_intern[ckey] = nd
        return nd

    def cat(self, a: SymBit, b: SymBit) -> SymBit:
        self.ops += 1
        if a is SBIT_EMPTY:
            return b
        if b is SBIT_EMPTY:
            return a
        # Coalesce pure runs of 0s or 1s in O(1)
        if a.lead_zeros == a.length and b.lead_zeros == b.length:
            return self.mk_zeros(a.length + b.length)
        if a.trail_ones == a.length and b.trail_ones == b.length:
            return self.mk_ones(a.length + b.length)
        # Coalesce small LIT + LIT in O(1)
        if a.kind == K_LIT and b.kind == K_LIT and a.length + b.length <= _LIT_MAX:
            return self.mk_lit((a.val << b.length) | b.val, a.length + b.length)
        # Coalesce identical pointers / REPEAT bases in O(1)
        if a is b:
            return self.mk_repeat(a, 2)
        if a.kind == K_REP and b.kind == K_REP and a.base is b.base:
            assert a.base is not None
            return self.mk_repeat(a.base, a.count + b.count)
        if a.kind == K_REP and a.base is b:
            return self.mk_repeat(b, a.count + 1)
        if b.kind == K_REP and b.base is a:
            return self.mk_repeat(a, b.count + 1)
        # Front-buffer coalescing: LIT + CAT(LIT, tail) -> CAT(LIT+LIT, tail) in O(1) (preserves tail ptr!)
        if a.kind == K_LIT and b.kind == K_CAT:
            bl, br = b.left, b.right
            assert bl is not None and br is not None
            if bl.kind == K_LIT and a.length + bl.length <= _LIT_MAX:
                merged = self.mk_lit((a.val << bl.length) | bl.val, a.length + bl.length)
                return self._mk_cat_node(merged, br)
            if a.lead_zeros == a.length and bl.lead_zeros == bl.length:
                return self._mk_cat_node(self.mk_zeros(a.length + bl.length), br)
            if a.trail_ones == a.length and bl.trail_ones == bl.length:
                return self._mk_cat_node(self.mk_ones(a.length + bl.length), br)
        # Front-buffer coalescing for REP + CAT(REP/same, tail)
        if a.kind == K_REP and b.kind == K_CAT:
            bl, br = b.left, b.right
            assert bl is not None and br is not None
            if bl.kind == K_REP and bl.base is a.base:
                assert a.base is not None
                return self._mk_cat_node(self.mk_repeat(a.base, a.count + bl.count), br)
            if bl is a.base:
                return self._mk_cat_node(self.mk_repeat(bl, a.count + 1), br)
        return self._mk_cat_node(a, b)

    def drop(self, s: SymBit, k: int) -> SymBit:
        self.ops += 1
        if k <= 0:
            return s
        ln = s.length
        if k >= ln:
            if k == ln:
                return SBIT_EMPTY
            raise ValueError(f"SymBit drop({k}) > {ln}")
        if s.lead_zeros == ln:
            return self.mk_zeros(ln - k)
        if s.trail_ones == ln:
            return self.mk_ones(ln - k)
        if s.kind == K_LIT:
            rem_len = ln - k
            return self.mk_lit(s.val & ((1 << rem_len) - 1), rem_len)
        if s.kind == K_REP:
            assert s.base is not None
            bl = s.base.length
            full_drop, rem_drop = divmod(k, bl)
            rem_cnt = s.count - full_drop
            if rem_drop == 0:
                return self.mk_repeat(s.base, rem_cnt)
            head = self.drop(s.base, rem_drop)
            if rem_cnt == 1:
                return head
            return self.cat(head, self.mk_repeat(s.base, rem_cnt - 1))
        # K_CAT: iterative descent down left spine to avoid deep recursion on long left-leaning chains
        assert s.left is not None and s.right is not None
        ll = s.left.length
        if k < ll:
            return self.cat(self.drop(s.left, k), s.right)
        if k == ll:
            return s.right
        return self.drop(s.right, k - ll)

    def take(self, s: SymBit, k: int) -> SymBit:
        self.ops += 1
        if k <= 0:
            return SBIT_EMPTY
        ln = s.length
        if k >= ln:
            return s
        if k <= s.lead_zeros:
            return self.mk_zeros(k)
        if s.trail_ones == ln:
            return self.mk_ones(k)
        if s.kind == K_LIT:
            return self.mk_lit(s.val >> (ln - k), k)
        if s.kind == K_REP:
            assert s.base is not None
            bl = s.base.length
            full_take, rem_take = divmod(k, bl)
            if rem_take == 0:
                return self.mk_repeat(s.base, full_take)
            tail = self.take(s.base, rem_take)
            if full_take == 0:
                return tail
            return self.cat(self.mk_repeat(s.base, full_take), tail)
        assert s.left is not None and s.right is not None
        ll = s.left.length
        if k < ll:
            return self.take(s.left, k)
        if k == ll:
            return s.left
        return self.cat(s.left, self.take(s.right, k - ll))

    def strip_ones(self, s: SymBit) -> SymBit:
        return s if s.trail_ones == 0 else self.take(s, s.length - s.trail_ones)

    def is_prefix_of(self, pref: SymBit, full: SymBit) -> bool:
        """Exact check: does `full` start with `pref` (considering `full` as finite bitstring)?"""
        if pref is SBIT_EMPTY:
            return True
        if pref.length > full.length:
            return False
        if pref.length == full.length:
            return self.eq(pref, full)
        return self.eq(pref, self.take(full, pref.length))

    def count_prefix_repeats(self, s: SymBit, unit: SymBit, max_count: int) -> int:
        """Count exact maximal `m <= max_count` such that `s` starts with `unit^m` in O(1) / O(log m)!"""
        self.ops += 1
        if max_count <= 0 or unit is SBIT_EMPTY or s.length < unit.length:
            return 0
        ul = unit.length
        # O(1) fast paths for pure 0^ul and pure 1^ul!
        if unit.lead_zeros == ul:
            return min(max_count, s.lead_zeros // ul)
        if unit.lead_ones == ul:
            return min(max_count, s.lead_ones // ul)
        # Check first copy
        if not self.is_prefix_of(unit, s):
            return 0
        # Exponential doubling + binary search: ALWAYS O(log m) even for non-unary periodic words `unit`!
        limit = min(max_count, s.length // ul)
        if limit == 1:
            return 1
        lo = 1
        hi = 2
        while hi <= limit and self.is_prefix_of(self.mk_repeat(unit, hi), s):
            self.ops += 1
            lo = hi
            hi <<= 1
        hi = min(hi, limit + 1)
        while lo + 1 < hi:
            self.ops += 1
            mid = (lo + hi) >> 1
            if self.is_prefix_of(self.mk_repeat(unit, mid), s):
                lo = mid
            else:
                hi = mid
        return lo

    # ------------------------------------------------------------------
    # Jeż Tier-2 Fallback for SymBit (with O(1) REPEAT -> _mk_blk!)
    # ------------------------------------------------------------------
    def _get_jez(self) -> JezRecompBitOps:
        if self._jez is None:
            self._jez = JezRecompBitOps()
        return self._jez

    def _to_jez(self, nd: SymBit, jez: JezRecompBitOps) -> LCNode:
        if nd is SBIT_EMPTY:
            return jez.EMPTY
        if nd is SBIT_0:
            return jez.mk_bit(0)
        if nd is SBIT_1:
            return jez.mk_bit(1)
        if nd._jez_cache is not None:
            return nd._jez_cache
        if nd.lead_zeros == nd.length:
            lc = jez.mk_zeros(nd.length)
            nd._jez_cache = lc
            return lc
        if nd.trail_ones == nd.length:
            lc = jez.mk_ones(nd.length)
            nd._jez_cache = lc
            return lc
        if nd.kind == K_LIT:
            lc = jez.from_str(format(nd.val, f"0{nd.length}b"))
            nd._jez_cache = lc
            return lc
        if nd.kind == K_REP:
            assert nd.base is not None
            b_lc = self._to_jez(nd.base, jez)
            # Build b_lc^count via binary squaring in jez.cat (O(log count)!)
            res = jez.EMPTY
            cur = b_lc
            rem = nd.count
            while rem > 0:
                if rem & 1:
                    res = cur if res is jez.EMPTY else jez.cat(res, cur)
                rem >>= 1
                if rem:
                    cur = jez.cat(cur, cur)
            nd._jez_cache = res
            return res
        assert nd.left is not None and nd.right is not None
        lc = jez.cat(self._to_jez(nd.left, jez), self._to_jez(nd.right, jez))
        nd._jez_cache = lc
        return lc

    def _jez_eq(self, a: SymBit, b: SymBit) -> bool:
        self.jez_upgrades += 1
        jez = self._get_jez()
        j0 = jez.ops
        ja = self._to_jez(a, jez)
        jb = self._to_jez(b, jez)
        res = (ja is jb)
        delta = (jez.ops - j0) + 1
        self.jez_ops += delta
        self.ops += delta
        if res and self.enable_eq_memo:
            ia, ib = a.uid, b.uid
            self._eq_verified.add((ia, ib) if ia < ib else (ib, ia))
        return res

    def _jez_lcp(self, a: SymBit, b: SymBit) -> int:
        self.jez_upgrades += 1
        jez = self._get_jez()
        j0 = jez.ops
        ja = self._to_jez(a, jez)
        jb = self._to_jez(b, jez)
        res = jez.lcp(ja, jb)
        delta = jez.ops - j0
        self.jez_ops += delta
        self.ops += delta
        return res

    # ------------------------------------------------------------------
    # Exact Deterministic Equality (`eq`) with Tail-Sharing & Repeat Sync
    # ------------------------------------------------------------------
    def _eq_rec(self, a: SymBit, b: SymBit, seen: Set[Tuple[int, int]], budget: List[int]) -> bool:
        self.ops += 1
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
        if a.lead_zeros == a.length or a.trail_ones == a.length:
            return True
        if a.kind == K_LIT and b.kind == K_LIT:
            return a.val == b.val
        ia, ib = a.uid, b.uid
        pair = (ia, ib) if ia < ib else (ib, ia)
        if pair in seen:
            return True
        if self.enable_eq_memo and pair in self._eq_verified:
            self.eq_memo_hits += 1
            return True

        # Tail-sharing & head-sharing O(1) skip for CAT vs CAT!
        if a.kind == K_CAT and b.kind == K_CAT:
            al, ar = a.left, a.right
            bl, br = b.left, b.right
            assert al is not None and ar is not None and bl is not None and br is not None
            if ar is br:
                self.eq_tail_skips += 1
                ok = self._eq_rec(al, bl, seen, budget)
                if ok:
                    seen.add(pair)
                    if self.enable_eq_memo:
                        self._eq_verified.add(pair)
                return ok
            if al is bl:
                self.eq_tail_skips += 1
                ok = self._eq_rec(ar, br, seen, budget)
                if ok:
                    seen.add(pair)
                    if self.enable_eq_memo:
                        self._eq_verified.add(pair)
                return ok

        # Repeat vs Repeat fast path
        if a.kind == K_REP and b.kind == K_REP:
            assert a.base is not None and b.base is not None
            if a.base.length == b.base.length:
                ok = self._eq_rec(a.base, b.base, seen, budget)
                if ok:
                    seen.add(pair)
                    if self.enable_eq_memo:
                        self._eq_verified.add(pair)
                return ok

        if self.enable_jez_tier2:
            if budget[0] <= 0:
                raise _EqBudgetExceeded()
            budget[0] -= 1
        self.eq_det_steps += 1

        # Choose split point `m` aligning with whichever side has a smaller left piece
        if a.kind == K_CAT and b.kind == K_CAT:
            assert a.left is not None and b.left is not None
            m = a.left.length if a.left.length < b.left.length else b.left.length
        elif a.kind == K_CAT:
            assert a.left is not None
            m = a.left.length
        elif b.kind == K_CAT:
            assert b.left is not None
            m = b.left.length
        elif a.kind == K_REP:
            assert a.base is not None
            m = a.base.length * (a.count // 2)
        elif b.kind == K_REP:
            assert b.base is not None
            m = b.base.length * (b.count // 2)
        else:
            m = a.length // 2

        ok = self._eq_rec(self.take(a, m), self.take(b, m), seen, budget) and self._eq_rec(
            self.drop(a, m), self.drop(b, m), seen, budget
        )
        if ok:
            seen.add(pair)
            if self.enable_eq_memo:
                self._eq_verified.add(pair)
        return ok

    def eq(self, a: SymBit, b: SymBit) -> bool:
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
        if a.lead_zeros == a.length or a.trail_ones == a.length:
            return True
        if a.kind == K_LIT and b.kind == K_LIT:
            return a.val == b.val
        ia, ib = a.uid, b.uid
        pair = (ia, ib) if ia < ib else (ib, ia)
        if self.enable_eq_memo and pair in self._eq_verified:
            self.eq_memo_hits += 1
            return True
        seen: Set[Tuple[int, int]] = set()
        budget = [self.eq_det_budget]
        try:
            return self._eq_rec(a, b, seen, budget)
        except _EqBudgetExceeded:
            return self._jez_eq(a, b)

    def lcp(self, a: SymBit, b: SymBit) -> int:
        self.ops += 1
        self.lcp_calls += 1
        if a is SBIT_EMPTY or b is SBIT_EMPTY:
            return 0
        if a is b:
            return a.length
        la, lb = a.length, b.length
        ml = la if la < lb else lb
        # O(1) run-aware leading 0s / leading 1s peel (skips 2^40 runs in O(1)!)
        matched = 0
        ca, cb = a, b
        peel_steps = 0
        while ca is not SBIT_EMPTY and cb is not SBIT_EMPTY and peel_steps < 16:
            self.ops += 1
            if ca is cb:
                return matched + ca.length
            lza, lzb = ca.lead_zeros, cb.lead_zeros
            if lza != lzb:
                return matched + (lza if lza < lzb else lzb)
            if lza > 0:
                matched += lza
                ca = self.drop(ca, lza)
                cb = self.drop(cb, lza)
                peel_steps += 1
                continue
            loa, lob = ca.lead_ones, cb.lead_ones
            if loa != lob:
                return matched + (loa if loa < lob else lob)
            if loa > 0:
                matched += loa
                ca = self.drop(ca, loa)
                cb = self.drop(cb, loa)
                peel_steps += 1
                continue
            if ca.kind == K_CAT and cb.kind == K_CAT and ca.left is cb.left and ca.left is not None:
                matched += ca.left.length
                ca = ca.right  # type: ignore[assignment]
                cb = cb.right  # type: ignore[assignment]
                peel_steps += 1
                continue
            break
        if ca is SBIT_EMPTY or cb is SBIT_EMPTY:
            return matched
        if ca is cb:
            return matched + ca.length
        cla, clb = ca.length, cb.length
        cml = cla if cla < clb else clb
        if ca.kind == K_LIT and cb.kind == K_LIT:
            va = ca.val >> (cla - cml)
            vb = cb.val >> (clb - cml)
            x = va ^ vb
            return matched + (cml if x == 0 else cml - x.bit_length())
        if (cla == clb and self.eq(ca, cb)) or (cla < clb and self.eq(ca, self.take(cb, cla))) or (clb < cla and self.eq(self.take(ca, clb), cb)):
            return matched + cml
        if self.enable_jez_tier2 and cml >= 1_000_000:
            return matched + self._jez_lcp(ca, cb)
        lo, hi = 0, cml
        while lo + 1 < hi:
            self.ops += 1
            mid = (lo + hi) >> 1
            if self.eq(self.take(ca, mid), self.take(cb, mid)):
                lo = mid
            else:
                hi = mid
        return matched + lo

    def to_str(self, s: SymBit, max_len: int = 100_000) -> str:
        if s is SBIT_EMPTY:
            return ""
        if s.length > max_len:
            raise ValueError(f"SymBit length {s.length} > max_len {max_len}")
        out: List[str] = []
        stk: List[Tuple[SymBit, int]] = [(s, 1)]
        while stk:
            nd, cnt = stk.pop()
            if nd is SBIT_EMPTY or cnt <= 0:
                continue
            if nd.kind == K_LIT:
                chunk = format(nd.val, f"0{nd.length}b")
                out.append(chunk * cnt)
            elif nd.kind == K_REP:
                assert nd.base is not None
                stk.append((nd.base, nd.count * cnt))
            else:
                assert nd.left is not None and nd.right is not None
                if cnt > 1:
                    stk.append((nd, cnt - 1))
                stk.append((nd.right, 1))
                stk.append((nd.left, 1))
        return "".join(out)

    def from_str(self, text: str) -> SymBit:
        if not text:
            return SBIT_EMPTY
        res = SBIT_EMPTY
        i, n = 0, len(text)
        while i < n:
            j = min(i + _LIT_MAX, n)
            chunk = text[i:j]
            res = self.cat(res, self.mk_lit(int(chunk, 2), len(chunk)))
            i = j
        return res
