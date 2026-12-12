"""Sprint 22 Track 22B (Candidate 101 / `s8s10-cdd101`):
Slow-Polynomial Three-Pillar Relational Saturation Engine (`PolySatBK`).

100% deterministic, ZERO-randomness (no Karp-Rabin, no Las Vegas), ZERO-bitstring-unfolding,
ZERO-Jeż-recompression relational saturation & congruence-closure engine operating purely
on the compressed Pure-F+ history DAG `D`:

  Pillar 1 — Permanent Separation (`Apart` / `BBoxDisjoint` / `ValDisjoint` / `TailDPDA` / `Ext`):
    - Fixed-width (W=48-bit) sound monotone dyadic interval enclosure `Box_W(u, I)`,
    - Exact/interval dyadic valuation `LenBox(u, [L_min, L_max])` (stack depth without unfolding),
    - 2-state DPDA local tail mismatch witness (bottom <= 16 bits of canonical stack),
    - Bijective suffix inheritance `Ext` (`Apart(a, b) => Apart(a·g, b·g)`),
    - Loop bounding-box separation on `W = u · v^{-1}`.

  Pillar 2 — Weighted Equivalence & `Transport` Congruence Closure (`Eq` + `Transport(L, X, Y, R)`):
    - Weighted Union-Find `uf_grp` (`GroupEq`) with power factorization `base^exp`,
      small-word exact Thompson-F normal form (`unf <= 16`), and associative boundary
      cancellation (`REFL`, `SYM`, `TRANS`, `INV_CONG`, `CONCAT`, `POWER`, `LIFT`),
    - Generalized Thompson-F shift rules (`THOMPSON_SHIFT`, `THOMPSON_SHIFT_GEN`,
      `OMEGA_STAIRCASE_COLLAPSE`),
    - Explicit bounded-arity `Transport(L, X, Y, R)` / `Transport3(X, R, Y)` /
      `LocalTransport(L, X, Y, R, I)` closure (`TRANSPORT_MUL`, `TRANSPORT_POW`,
      `TRANSPORT_COMPOSE`, `CONJUGATE_POW`, `LOCAL_TRANSPORT_POW`),
    - Point-equivalence Union-Find `uf_pt` (`PointEq`: base stabilizer, integer-step
      collapse, right-congruence, interval-guarded skip/shift, exact singleton `Box_W`).

  Pillar 3 — Finite-Event Causal Witnesses (`B_total` / `Desc` Symbolic `Piece` Horn Relation):
    - Demand-driven causal `Piece(r, rev, s_in, pop_id) -> (s_out, push_id)` derivation
      over compressed symbolic `PushTerm` DAG nodes (`EMPTY | LIT | CAT | POW`, zero unfolding!),
    - Zero-slicing, zero-randomness deterministic `PushTransport(X, Y, off)` congruence closure
      for deciding `push_u == push_v` (or finding an exact local leaf mismatch witness),
    - Configurable polynomial closure cap so `PolyRAM` (UTLC) vs `EXP` (`BFLW_QBF`) separation
      is cleanly measured without ever falling back to Jeż recompression.

All verdicts are strictly 3-valued and 100% sound:
  - `VERDICT_APART`     (False: 100% proved `u(0, eps) != v(0, eps)`)
  - `VERDICT_EQUAL`     (True : 100% proved `u(0, eps) == v(0, eps)`)
  - `VERDICT_UNDECIDED` (None : gap — neither pillar closed within polynomial budget)
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional, Set, Tuple

INF = 1 << 60
_UNF_CAP = 1 << 62

# Fixed O(1) precision for Pillar 1 monotone dyadic interval enclosure (ZERO bitstring unfolding!)
BBOX_W = 48
BBOX_SCALE = 1 << BBOX_W
BBOX_MASK = BBOX_SCALE - 1

# Fixed O(1) width for 2-state DPDA tail witness
TAIL_W = 16
TAIL_MASK = (1 << TAIL_W) - 1

# Fixed O(1) threshold for exact algebraic Thompson-F normal form of tiny words
SMALL_NF_CAP = 16

# Packed literal width for symbolic PushTerm leaves (strictly O(1) machine word)
_PUSH_LIT_MAX = 60

# Three-valued sound verdict constants
VERDICT_APART = "APART"
VERDICT_EQUAL = "EQUAL"
VERDICT_UNDECIDED = "UNDECIDED"


# =============================================================================
# 1. Compressed Pure-F+ History DAG (`SatNode` & `SatDAG`)
# =============================================================================

class SatNode:
    """Immutable node in the compressed Pure-F+ history DAG `D`."""

    __slots__ = (
        "uid", "kind", "lo", "ts", "sh", "unf",
        "m", "k", "towards_b", "exp", "left", "right",
        "_rev_cached",
    )

    def __init__(
        self,
        uid: int,
        kind: str,
        lo: int,
        ts: int,
        sh: int,
        unf: int,
        m: int = 0,
        k: int = 0,
        towards_b: bool = False,
        exp: int = 1,
        left: Optional["SatNode"] = None,
        right: Optional["SatNode"] = None,
    ) -> None:
        self.uid = uid
        self.kind = kind
        self.lo = lo
        self.ts = ts
        self.sh = sh
        self.unf = unf
        self.m = m
        self.k = k
        self.towards_b = towards_b
        self.exp = exp
        self.left = left
        self.right = right
        self._rev_cached: Optional["SatNode"] = None


class SatDAG:
    """Hash-consed (deterministic structural interning) Pure-F+ History DAG."""

    def __init__(self) -> None:
        self.id_node = SatNode(0, "id", INF, 0, 0, 0)
        self.nodes: Dict[int, SatNode] = {0: self.id_node}
        self._intern: Dict[Tuple[Any, ...], SatNode] = {}
        self._next_uid = 1

    @property
    def size(self) -> int:
        return len(self.nodes)

    def _alloc(
        self,
        key: Tuple[Any, ...],
        kind: str,
        lo: int,
        ts: int,
        sh: int,
        unf: int,
        m: int = 0,
        k: int = 0,
        towards_b: bool = False,
        exp: int = 1,
        left: Optional[SatNode] = None,
        right: Optional[SatNode] = None,
    ) -> SatNode:
        hit = self._intern.get(key)
        if hit is not None:
            return hit
        uid = self._next_uid
        self._next_uid += 1
        nd = SatNode(uid, kind, lo, ts, sh, unf, m, k, towards_b, exp, left, right)
        self.nodes[uid] = nd
        self._intern[key] = nd
        return nd

    def mk_bshift(self, m: int, k: int, towards_b: bool) -> SatNode:
        if k <= 0:
            return self.id_node
        ts, sh = (m + k + 1, -k) if towards_b else (m + 1, k)
        return self._alloc(("b", m, k, towards_b), "bshift", m, ts, sh, 1, m=m, k=k, towards_b=towards_b)

    def mk_rev(self, r: SatNode) -> SatNode:
        if r is self.id_node or r.kind == "id":
            return self.id_node
        if r.kind == "rev":
            assert r.left is not None
            return r.left
        if r._rev_cached is not None:
            return r._rev_cached
        if r.kind == "bshift":
            rv = self.mk_bshift(r.m, r.k, not r.towards_b)
            r._rev_cached = rv
            rv._rev_cached = r
            return rv
        if r.kind == "lift":
            assert r.left is not None
            rv = self.mk_lift(self.mk_rev(r.left), r.m)
            r._rev_cached = rv
            rv._rev_cached = r
            return rv
        rv = self._alloc(("r", r.uid), "rev", r.lo, r.ts + r.sh, -r.sh, r.unf, left=r)
        r._rev_cached = rv
        rv._rev_cached = r
        return rv

    def mk_lift(self, r: SatNode, d: int) -> SatNode:
        if r is self.id_node or r.kind == "id" or d <= 0:
            return r
        if r.kind == "bshift":
            return self.mk_bshift(r.m + d, r.k, r.towards_b)
        if r.kind == "lift":
            assert r.left is not None
            d = d + r.m
            r = r.left
        return self._alloc(("l", r.uid, d), "lift", r.lo + d, r.ts + d, r.sh, r.unf, m=d, left=r)

    def mk_pow(self, base: SatNode, exp: int) -> SatNode:
        if exp == 0 or base is self.id_node or base.kind == "id":
            return self.id_node
        if exp < 0:
            return self.mk_pow(self.mk_rev(base), -exp)
        if exp == 1:
            return base
        if base.kind == "bshift":
            return self.mk_bshift(base.m, base.k * exp, base.towards_b)
        if base.kind == "pow":
            assert base.left is not None
            return self.mk_pow(base.left, base.exp * exp)
        if base.kind == "rev":
            assert base.left is not None
            return self.mk_rev(self.mk_pow(base.left, exp))
        if base.kind == "lift":
            assert base.left is not None
            return self.mk_lift(self.mk_pow(base.left, exp), base.m)
        sh = base.sh * exp
        ts = base.ts if base.sh >= 0 else base.ts + (exp - 1) * (-base.sh)
        unf = min(base.unf * exp, _UNF_CAP)
        return self._alloc(("p", base.uid, exp), "pow", base.lo, ts, sh, unf, exp=exp, left=base)

    def _is_mirror(self, a: SatNode, b: SatNode) -> bool:
        if a is self.id_node or b is self.id_node:
            return False
        if (a.kind == "rev" and a.left is b) or (b.kind == "rev" and b.left is a):
            return True
        if a._rev_cached is b or b._rev_cached is a:
            return True
        if a.kind == "bshift" and b.kind == "bshift" and a.m == b.m and a.k == b.k and a.towards_b != b.towards_b:
            return True
        return False

    def mk_cat(self, a: SatNode, b: SatNode) -> SatNode:
        if a is self.id_node or a.kind == "id":
            return b
        if b is self.id_node or b.kind == "id":
            return a
        if self._is_mirror(a, b):
            return self.id_node
        if a.kind == "bshift" and b.kind == "bshift" and a.m == b.m:
            if a.towards_b == b.towards_b:
                return self.mk_bshift(a.m, a.k + b.k, a.towards_b)
            if a.k > b.k:
                return self.mk_bshift(a.m, a.k - b.k, a.towards_b)
            if b.k > a.k:
                return self.mk_bshift(a.m, b.k - a.k, b.towards_b)
            return self.id_node
        lo = a.lo if a.lo < b.lo else b.lo
        ts = a.ts if a.ts >= b.ts - a.sh else b.ts - a.sh
        sh = a.sh + b.sh
        unf = min(a.unf + b.unf, _UNF_CAP)
        return self._alloc(("c", a.uid, b.uid), "cat", lo, ts, sh, unf, left=a, right=b)

    def import_external_rope(self, rope: Any, cache: Dict[int, SatNode]) -> SatNode:
        """Import any `P3bRope` or `LSSafeRope` DAG node into `SatDAG` without unfolding."""
        key = id(rope)
        hit = cache.get(key)
        if hit is not None:
            return hit
        # Iterative postorder to avoid recursion limit on deep linear chains
        stack: List[Tuple[Any, bool]] = [(rope, False)]
        while stack:
            cur, done = stack.pop()
            ck = id(cur)
            if ck in cache:
                continue
            kind = cur.kind
            if kind == "id":
                cache[ck] = self.id_node
            elif kind == "bshift":
                cache[ck] = self.mk_bshift(cur.m, cur.k, cur.towards_b)
            elif not done:
                stack.append((cur, True))
                if kind == "cat":
                    stack.append((cur.right, False))
                    stack.append((cur.left, False))
                else:
                    stack.append((cur.left, False))
            else:
                if kind == "rev":
                    cache[ck] = self.mk_rev(cache[id(cur.left)])
                elif kind == "lift":
                    cache[ck] = self.mk_lift(cache[id(cur.left)], cur.m)
                elif kind == "pow":
                    cache[ck] = self.mk_pow(cache[id(cur.left)], cur.exp)
                elif kind == "cat":
                    cache[ck] = self.mk_cat(cache[id(cur.left)], cache[id(cur.right)])
                else:
                    raise ValueError(f"Unsupported external rope kind: {kind}")
        return cache[key]


# =============================================================================
# 2. Pillar 1 Abstract Domain: Fixed-Width Dyadic BBox + Valuation + 2-State Tail DPDA
# =============================================================================

@dataclass(frozen=True)
class AbsPoint:
    """Sound O(1)-space abstract enclosure of a canonical dyadic point `p = (s, stk)`.

    Invariants (100% sound):
      - `lo_int, hi_int, lo_strict`:
          if `lo_strict`:  `lo_int / 2^W <  Psi(p) <= hi_int / 2^W`
          else:            `lo_int / 2^W <= Psi(p) <= hi_int / 2^W`
      - `l_min <= len(stk) <= l_max` (exact dyadic valuation / stack length bounds)
      - `tail_len` in `[0, TAIL_W]`: if `tail_len > 0`, then `len(stk) >= tail_len` AND
        the rightmost `tail_len` bits of `stk` equal `tail_val` (LSB = last bit of `stk`,
        which is always 0 for non-empty canonical `stk`).
    """

    lo_int: int
    hi_int: int
    lo_strict: bool
    l_min: int
    l_max: int
    tail_len: int
    tail_val: int

    def is_exact_singleton(self) -> bool:
        return (not self.lo_strict) and (self.lo_int == self.hi_int)

    def exact_slot(self) -> Optional[int]:
        """Return unique slot `s` iff every point in the enclosure has `slot(p) == s`."""
        if self.hi_int <= 0:
            return None
        s_hi = (self.hi_int - 1) // BBOX_SCALE
        # Lower bound lies strictly in slot `s_lo`:
        # For `lo_strict=True`, `Psi > lo_int / SCALE`, so min slot is `lo_int // SCALE`.
        # For `lo_strict=False`, `Psi >= lo_int / SCALE`, so if `lo_int % SCALE == 0` and `lo_int > 0`,
        # `Psi = lo_int/SCALE` belongs to slot `(lo_int // SCALE) - 1`.
        if self.lo_strict:
            s_lo = self.lo_int // BBOX_SCALE
        else:
            s_lo = 0 if self.lo_int == 0 else (self.lo_int - 1) // BBOX_SCALE
        return s_lo if s_lo == s_hi else None

    def min_slot(self) -> int:
        if self.lo_strict:
            return self.lo_int // BBOX_SCALE
        return 0 if self.lo_int == 0 else (self.lo_int - 1) // BBOX_SCALE

    def max_slot(self) -> int:
        return 0 if self.hi_int <= 0 else (self.hi_int - 1) // BBOX_SCALE


ABS_BASE_POINT = AbsPoint(
    lo_int=BBOX_SCALE,
    hi_int=BBOX_SCALE,
    lo_strict=False,
    l_min=0,
    l_max=0,
    tail_len=0,
    tail_val=0,
)


def abs_disjoint_reason(a: AbsPoint, b: AbsPoint) -> Optional[str]:
    """Return 100%-sound Pillar 1 separation reason if `a` and `b` cannot contain a common point."""
    # 1. Monotone dyadic BBox disjointness (includes slot mismatch + first W=48 head bits!)
    if a.hi_int < b.lo_int or (a.hi_int == b.lo_int and b.lo_strict):
        return "bbox_disjoint"
    if b.hi_int < a.lo_int or (b.hi_int == a.lo_int and a.lo_strict):
        return "bbox_disjoint"
    # 2. Tail-anchored dyadic valuation (stack-length) disjointness
    if a.l_max < b.l_min or b.l_max < a.l_min:
        return "val_disjoint"
    # 3. 2-state DPDA local tail mismatch witness
    if a.tail_len > 0 and b.tail_len > 0:
        k = a.tail_len if a.tail_len < b.tail_len else b.tail_len
        mask = (1 << k) - 1
        if (a.tail_val & mask) != (b.tail_val & mask):
            return "tail_dpda_mismatch"
    return None


def _abs_join(a: AbsPoint, b: AbsPoint) -> AbsPoint:
    """Sound least upper bound (hull) of two `AbsPoint` enclosures."""
    if a.lo_int < b.lo_int:
        lo_int, lo_strict = a.lo_int, a.lo_strict
    elif b.lo_int < a.lo_int:
        lo_int, lo_strict = b.lo_int, b.lo_strict
    else:
        lo_int, lo_strict = a.lo_int, (a.lo_strict and b.lo_strict)
    hi_int = a.hi_int if a.hi_int >= b.hi_int else b.hi_int
    l_min = a.l_min if a.l_min <= b.l_min else b.l_min
    l_max = a.l_max if a.l_max >= b.l_max else b.l_max
    # Longest common tail suffix
    tlen = a.tail_len if a.tail_len < b.tail_len else b.tail_len
    if tlen > 0:
        diff = (a.tail_val ^ b.tail_val) & ((1 << tlen) - 1)
        if diff:
            # Lowest differing bit index = number of matching LSBs
            lsb = (diff & -diff).bit_length() - 1
            tlen = lsb
        tval = a.tail_val & ((1 << tlen) - 1)
    else:
        tval = 0
    return AbsPoint(lo_int, hi_int, lo_strict, l_min, l_max, tlen, tval)


def _apply_bshift_fwd_endpoint(val: int, m: int, k: int) -> int:
    """Exact image of rational coordinate `val / 2^W` under `x_m^k` (`towards_b=False`)."""
    mS = m * BBOX_SCALE
    if val <= mS:
        return val
    m1S = mS + BBOX_SCALE
    if val > m1S:
        return val + k * BBOX_SCALE
    d = val - mS  # 1 <= d <= BBOX_SCALE
    if d == BBOX_SCALE:
        return m1S + k * BBOX_SCALE
    bl = d.bit_length()  # 1 <= bl <= BBOX_W
    is_pow2 = (d & (d - 1)) == 0
    if is_pow2:
        t_stay = BBOX_W - bl + 1
        if k <= t_stay:
            return mS + (d << k)
        return m1S + (k - t_stay) * BBOX_SCALE
    t_stay = BBOX_W - bl
    if k <= t_stay:
        return mS + (d << k)
    d1 = d << t_stay  # BBOX_SCALE / 2 < d1 < BBOX_SCALE
    return mS + (d1 << 1) + (k - t_stay - 1) * BBOX_SCALE


def _apply_bshift_bwd_lo(val: int, lo_strict: bool, m: int, k: int) -> Tuple[int, bool]:
    """Sound lower-bound image of `(val / 2^W, lo_strict)` under `x_m^{-k}` (`towards_b=True`)."""
    mS = m * BBOX_SCALE
    if val <= mS:
        return val, lo_strict
    if val > (m + k + 1) * BBOX_SCALE:
        return val - k * BBOX_SCALE, lo_strict
    r = (val - mS - 1) // BBOX_SCALE  # 0 <= r <= k
    if r == 0:
        d = val - mS
        if k >= BBOX_W + 2:
            return mS, True
        q = d >> k
        rem = d & ((1 << k) - 1)
        return mS + q, (lo_strict or rem > 0)
    frac = val - (m + r) * BBOX_SCALE  # 1 <= frac <= BBOX_SCALE
    d1 = BBOX_SCALE + frac  # BBOX_SCALE < d1 <= 2 * BBOX_SCALE
    rem_k = k - r + 1
    if rem_k >= BBOX_W + 2:
        return mS, True
    q = d1 >> rem_k
    rem = d1 & ((1 << rem_k) - 1)
    return mS + q, (lo_strict or rem > 0)


def _apply_bshift_bwd_hi(val: int, m: int, k: int) -> int:
    """Sound upper-bound image of `val / 2^W` under `x_m^{-k}` (`towards_b=True`)."""
    mS = m * BBOX_SCALE
    if val <= mS:
        return val
    if val > (m + k + 1) * BBOX_SCALE:
        return val - k * BBOX_SCALE
    r = (val - mS - 1) // BBOX_SCALE
    if r == 0:
        d = val - mS
        if k >= BBOX_W + 2:
            return mS + 1
        q = d >> k
        rem = d & ((1 << k) - 1)
        return mS + q + (1 if rem > 0 else 0)
    frac = val - (m + r) * BBOX_SCALE
    d1 = BBOX_SCALE + frac
    rem_k = k - r + 1
    if rem_k >= BBOX_W + 2:
        return mS + 1
    q = d1 >> rem_k
    rem = d1 & ((1 << rem_k) - 1)
    return mS + q + (1 if rem > 0 else 0)


def _abs_apply_bshift(ap: AbsPoint, m: int, k: int, towards_b: bool) -> AbsPoint:
    """Exact $O(1)$ sound abstract transformer for `bshift(m, k, towards_b)`."""
    if not towards_b:
        # x_m^k (forward / pop)
        lo_int = _apply_bshift_fwd_endpoint(ap.lo_int, m, k)
        hi_int = _apply_bshift_fwd_endpoint(ap.hi_int, m, k)
        lo_strict = ap.lo_strict
        s_min, s_max = ap.min_slot(), ap.max_slot()
        if s_max < m or s_min > m:
            # Does not touch slot m -> stack length & tail 100% invariant!
            return AbsPoint(lo_int, hi_int, lo_strict, ap.l_min, ap.l_max, ap.tail_len, ap.tail_val)
        if s_min == m and s_max == m:
            # Exact slot m! Check how many bits are popped.
            # If the box resolves leading zeros unambiguously, compute exact pop count!
            mS = m * BBOX_SCALE
            d_lo = ap.lo_int - mS  # >= 0
            d_hi = ap.hi_int - mS  # <= BBOX_SCALE
            # Check if `ap` is an exact singleton with exact length:
            if (not ap.lo_strict) and d_lo == d_hi and ap.l_min == ap.l_max:
                L = ap.l_min
                if L == 0:
                    return AbsPoint(lo_int, hi_int, False, 0, 0, 0, 0)
                # Compute exact number of leading zeros of `stk` from `d_lo`!
                # Since `lo == hi`, `Psi - m = d_lo / 2^W = 0.b_1..b_L 1^∞`:
                # For `L <= W`: top bit is bit `W-1` of `d_lo - 1` (since `0.01^∞ = 1/2`, `d_lo = 2^{W-1}`, `d_lo-1` has bit `W-1` = 0!).
                # Verify: `stk = "0"` -> `Psi - m = 1/2` -> `d_lo = 2^{W-1}` -> `d_lo - 1 = 011..1` -> top bit 0 -> lz = 1!
                # Verify: `stk = "10"` -> `Psi - m = 3/4` -> `d_lo = 3*2^{W-2}` -> `d_lo - 1 = 101..1` -> top bit 1 -> lz = 0!
                # Verify: `stk = "00"` -> `Psi - m = 1/4` -> `d_lo = 2^{W-2}` -> `d_lo - 1 = 001..1` -> 2 leading 0s -> lz = 2!
                if L <= BBOX_W and d_lo >= 1:
                    lz = BBOX_W - (d_lo - 1).bit_length()
                    if lz >= k:
                        popped = k
                    else:
                        popped = lz + 1
                    new_l = L - popped if L > popped else 0
                    new_tlen = min(ap.tail_len, new_l)
                    new_tval = ap.tail_val & ((1 << new_tlen) - 1)
                    return AbsPoint(lo_int, hi_int, False, new_l, new_l, new_tlen, new_tval)
            # General sound interval at slot m:
            # Lower bound on pop count: if `d_lo >= BBOX_SCALE/2` (strictly `> m + 1/2` -> head bit is 1!), pops exact 1!
            if d_lo > (BBOX_SCALE >> 1) or (d_lo == (BBOX_SCALE >> 1) and ap.lo_strict):
                pop_min, pop_max = 1, 1
            elif d_hi <= (BBOX_SCALE >> k) if k <= BBOX_W else False:
                pop_min, pop_max = k, k
            else:
                pop_min, pop_max = 1, k
            new_l_min = ap.l_min - pop_max if ap.l_min > pop_max else 0
            new_l_max = ap.l_max - pop_min if ap.l_max > pop_min else 0
            # Note: if `ap.l_min == 0`, popping from empty stays 0, and `new_l_min = 0` already holds.
            # If `ap.l_max == 0`, `new_l_max = 0` already holds.
            new_tlen = min(ap.tail_len, new_l_min)
            new_tval = ap.tail_val & ((1 << new_tlen) - 1)
            return AbsPoint(lo_int, hi_int, lo_strict, new_l_min, new_l_max, new_tlen, new_tval)
        # Spans slot m and other slots
        new_l_min = ap.l_min - k if ap.l_min > k else 0
        new_l_max = ap.l_max
        new_tlen = min(ap.tail_len, new_l_min)
        new_tval = ap.tail_val & ((1 << new_tlen) - 1)
        return AbsPoint(lo_int, hi_int, lo_strict, new_l_min, new_l_max, new_tlen, new_tval)

    # x_m^{-k} (backward / push)
    lo_int, lo_strict = _apply_bshift_bwd_lo(ap.lo_int, ap.lo_strict, m, k)
    hi_int = _apply_bshift_bwd_hi(ap.hi_int, m, k)
    s_min, s_max = ap.min_slot(), ap.max_slot()
    if s_max < m or s_min > m + k:
        # Outside support -> stack length & tail 100% invariant!
        return AbsPoint(lo_int, hi_int, lo_strict, ap.l_min, ap.l_max, ap.tail_len, ap.tail_val)
    if s_min == s_max:
        r = s_min - m  # 0 <= r <= k
        if r == 0:
            # Pushes k zeros onto slot m (always canonical!)
            new_l_min = ap.l_min + k
            new_l_max = ap.l_max + k
            if ap.l_min == ap.l_max and ap.l_min == ap.tail_len:
                # Exact tail extends with k zeros on the left (MSB side of tail_val)
                new_tlen = min(TAIL_W, new_l_min)
                new_tval = ap.tail_val  # zeros prepended above `ap.tail_len` don't change bits < ap.tail_len!
            else:
                new_tlen = ap.tail_len
                new_tval = ap.tail_val
            return AbsPoint(lo_int, hi_int, lo_strict, new_l_min, new_l_max, new_tlen, new_tval)
        # 1 <= r <= k: pushes `0^{k-r} · 1` (if L==0, trailing 1 stripped -> `0^{k-r}` of len k-r!)
        if ap.l_max == 0:
            new_l = k - r
            new_tlen = min(TAIL_W, new_l)
            return AbsPoint(lo_int, hi_int, lo_strict, new_l, new_l, new_tlen, 0)
        if ap.l_min >= 1:
            add = k - r + 1
            new_l_min = ap.l_min + add
            new_l_max = ap.l_max + add
            if ap.l_min == ap.l_max and ap.l_min == ap.tail_len:
                new_tlen = min(TAIL_W, new_l_min)
                new_tval = ap.tail_val
                if ap.tail_len < TAIL_W:
                    # Place the `1` bit at index `ap.tail_len` (0-indexed from right!)
                    new_tval |= (1 << ap.tail_len)
                new_tval &= (1 << new_tlen) - 1
            else:
                new_tlen = ap.tail_len
                new_tval = ap.tail_val
            return AbsPoint(lo_int, hi_int, lo_strict, new_l_min, new_l_max, new_tlen, new_tval)
        # Spans L==0 and L>=1
        new_l_min = k - r
        new_l_max = ap.l_max + (k - r + 1)
        return AbsPoint(lo_int, hi_int, lo_strict, new_l_min, new_l_max, 0, 0)

    # Spans multiple slots inside [m, m + k]
    # Min length: could stay unchanged (if s > m+k or s < m) or become k - r >= 0
    new_l_min = ap.l_min if (s_min < m or s_max > m + k) else (ap.l_min if ap.l_min > 0 else 0)
    new_l_max = ap.l_max + k
    new_tlen = ap.tail_len if ap.l_min >= 1 and ap.tail_len > 0 else 0
    new_tval = ap.tail_val if new_tlen > 0 else 0
    return AbsPoint(lo_int, hi_int, lo_strict, new_l_min, new_l_max, new_tlen, new_tval)


def _abs_shift_slots(ap: AbsPoint, delta: int) -> AbsPoint:
    """Translate an `AbsPoint` enclosure by integer slot delta `delta`."""
    shift = delta * BBOX_SCALE
    return AbsPoint(
        ap.lo_int + shift,
        ap.hi_int + shift,
        ap.lo_strict,
        ap.l_min,
        ap.l_max,
        ap.tail_len,
        ap.tail_val,
    )


# =============================================================================
# 3. Symbolic Compressed Push DAG (`PushTerm` & Deterministic `PushTransport`)
#    (ZERO bitstring unfolding, ZERO random hashes, ZERO Jeż recompression!)
# =============================================================================

_PK_EMPTY = 0
_PK_LIT = 1
_PK_CAT = 2
_PK_POW = 3


class PushTerm:
    """Compressed symbolic binary word DAG node (`EMPTY | LIT(<=60b) | CAT | POW`).

    Carries ONLY exact O(1) deterministic metadata (`length`, `lead_zeros`, `trail_ones`,
    `head_val` = exact first `min(length, 48)` bits) — ZERO random hashes!
    """

    __slots__ = (
        "uid", "kind", "length", "lead_zeros", "trail_ones", "head_val",
        "val", "left", "right", "base", "exp",
    )

    def __init__(
        self,
        uid: int,
        kind: int,
        length: int,
        lead_zeros: int,
        trail_ones: int,
        head_val: int,
        val: int = 0,
        left: Optional["PushTerm"] = None,
        right: Optional["PushTerm"] = None,
        base: Optional["PushTerm"] = None,
        exp: int = 1,
    ) -> None:
        self.uid = uid
        self.kind = kind
        self.length = length
        self.lead_zeros = lead_zeros
        self.trail_ones = trail_ones
        self.head_val = head_val
        self.val = val
        self.left = left
        self.right = right
        self.base = base
        self.exp = exp


def _lead_zeros_lit(val: int, length: int) -> int:
    if val == 0:
        return length
    return length - val.bit_length()


def _trail_ones_lit(val: int, length: int) -> int:
    inv = (~val) & ((1 << length) - 1)
    if inv == 0:
        return length
    return (inv & -inv).bit_length() - 1


def _head48_lit(val: int, length: int) -> int:
    if length <= 48:
        return val
    return val >> (length - 48)


def _head48_cat(a: PushTerm, b: PushTerm) -> int:
    if a.length >= 48:
        return a.head_val
    need = 48 - a.length
    if b.length <= need:
        return (a.head_val << b.length) | b.head_val
    b_top = b.head_val >> (min(b.length, 48) - need)
    return (a.head_val << need) | b_top


def _head48_pow(base: PushTerm, exp: int) -> int:
    bl = base.length
    if bl >= 48:
        return base.head_val
    acc = 0
    acc_len = 0
    reps = exp
    while reps > 0 and acc_len < 48:
        take = min(bl, 48 - acc_len)
        chunk = base.head_val if take == bl else (base.head_val >> (bl - take))
        acc = (acc << take) | chunk
        acc_len += take
        reps -= 1
    return acc


class SymbolicPushAlgebra:
    """100% deterministic, zero-randomness, zero-Jeż symbolic `PushTerm` algebra
    with zero-slicing `Transport(X, Y, off)` congruence closure.
    """

    def __init__(self) -> None:
        self.empty = PushTerm(0, _PK_EMPTY, 0, 0, 0, 0)
        self._next_uid = 1
        self._intern: Dict[Tuple[Any, ...], PushTerm] = {}
        self.lit0 = self.mk_lit(0, 1)
        self.lit1 = self.mk_lit(1, 1)
        # Permanent proven-equal Union-Find over `PushTerm` uids
        self._uf: Dict[int, int] = {}
        # Permanent deterministic Transport caches:
        #   `transport_eq`:    (u1, u2, off) proven identical on overlap
        #   `transport_apart`: (u1, u2, off) proven distinct on overlap
        self.transport_eq: Set[Tuple[int, int, int]] = set()
        self.transport_apart: Set[Tuple[int, int, int]] = set()
        self.sat_steps = 0
        self.transport_hits = 0
        self.transport_pow_hits = 0
        self.transport_leaf_checks = 0
        self.transport_mismatches = 0

    @property
    def dag_size(self) -> int:
        return self._next_uid

    def _find(self, u: int) -> int:
        p = self._uf.get(u)
        if p is None or p == u:
            return u
        r = p
        while True:
            gp = self._uf.get(r)
            if gp is None or gp == r:
                break
            r = gp
        c = u
        while c != r:
            nxt = self._uf[c]
            self._uf[c] = r
            c = nxt
        return r

    def _union(self, u1: int, u2: int) -> None:
        r1, r2 = self._find(u1), self._find(u2)
        if r1 != r2:
            if r1 < r2:
                self._uf[r2] = r1
            else:
                self._uf[r1] = r2

    def mk_lit(self, val: int, length: int) -> PushTerm:
        if length <= 0:
            return self.empty
        val &= (1 << length) - 1
        key = (_PK_LIT, length, val)
        hit = self._intern.get(key)
        if hit is not None:
            return hit
        uid = self._next_uid
        self._next_uid += 1
        nd = PushTerm(
            uid, _PK_LIT, length,
            _lead_zeros_lit(val, length),
            _trail_ones_lit(val, length),
            _head48_lit(val, length),
            val=val,
        )
        self._intern[key] = nd
        return nd

    def mk_zeros(self, k: int) -> PushTerm:
        if k <= 0:
            return self.empty
        if k <= _PUSH_LIT_MAX:
            return self.mk_lit(0, k)
        return self.mk_pow(self.lit0, k)

    def mk_pow(self, base: PushTerm, exp: int) -> PushTerm:
        if exp <= 0 or base.length == 0:
            return self.empty
        if exp == 1:
            return base
        if base.kind == _PK_POW:
            assert base.base is not None
            return self.mk_pow(base.base, base.exp * exp)
        tot_len = base.length * exp
        if base.lead_zeros == base.length and tot_len <= _PUSH_LIT_MAX:
            return self.mk_lit(0, tot_len)
        if base.trail_ones == base.length and tot_len <= _PUSH_LIT_MAX:
            return self.mk_lit((1 << tot_len) - 1, tot_len)
        if base.kind == _PK_LIT and tot_len <= _PUSH_LIT_MAX:
            v = 0
            for _ in range(exp):
                v = (v << base.length) | base.val
            return self.mk_lit(v, tot_len)
        key = (_PK_POW, self._find(base.uid), exp)
        hit = self._intern.get(key)
        if hit is not None:
            return hit
        lz = tot_len if base.lead_zeros == base.length else base.lead_zeros
        to = tot_len if base.trail_ones == base.length else base.trail_ones
        hv = _head48_pow(base, exp)
        uid = self._next_uid
        self._next_uid += 1
        nd = PushTerm(uid, _PK_POW, tot_len, lz, to, hv, base=base, exp=exp)
        self._intern[key] = nd
        return nd

    def cat(self, a: PushTerm, b: PushTerm) -> PushTerm:
        if a.length == 0:
            return b
        if b.length == 0:
            return a
        if a.kind == _PK_LIT and b.kind == _PK_LIT and a.length + b.length <= _PUSH_LIT_MAX:
            return self.mk_lit((a.val << b.length) | b.val, a.length + b.length)
        if a.lead_zeros == a.length and b.lead_zeros == b.length:
            return self.mk_zeros(a.length + b.length)
        if a.trail_ones == a.length and b.trail_ones == b.length:
            return self.mk_pow(self.lit1, a.length + b.length)
        if a is b:
            return self.mk_pow(a, 2)
        if a.kind == _PK_POW and a.base is b:
            return self.mk_pow(b, a.exp + 1)
        if b.kind == _PK_POW and b.base is a:
            return self.mk_pow(a, b.exp + 1)
        if a.kind == _PK_POW and b.kind == _PK_POW and a.base is b.base:
            assert a.base is not None
            return self.mk_pow(a.base, a.exp + b.exp)
        key = (_PK_CAT, self._find(a.uid), self._find(b.uid))
        hit = self._intern.get(key)
        if hit is not None:
            return hit
        tot_len = a.length + b.length
        lz = (a.length + b.lead_zeros) if a.lead_zeros == a.length else a.lead_zeros
        to = (b.length + a.trail_ones) if b.trail_ones == b.length else b.trail_ones
        hv = _head48_cat(a, b)
        uid = self._next_uid
        self._next_uid += 1
        nd = PushTerm(uid, _PK_CAT, tot_len, lz, to, hv, left=a, right=b)
        self._intern[key] = nd
        return nd

    def take(self, a: PushTerm, k: int) -> PushTerm:
        if k <= 0 or a.length == 0:
            return self.empty
        if k >= a.length:
            return a
        if a.lead_zeros >= k:
            return self.mk_zeros(k)
        if a.trail_ones == a.length:
            return self.mk_pow(self.lit1, k)
        if a.kind == _PK_LIT:
            return self.mk_lit(a.val >> (a.length - k), k)
        if a.kind == _PK_POW:
            assert a.base is not None
            bl = a.base.length
            q, r = divmod(k, bl)
            return self.cat(self.mk_pow(a.base, q), self.take(a.base, r))
        assert a.left is not None and a.right is not None
        ll = a.left.length
        if k <= ll:
            return self.take(a.left, k)
        return self.cat(a.left, self.take(a.right, k - ll))

    def drop(self, a: PushTerm, k: int) -> PushTerm:
        if k <= 0:
            return a
        if k >= a.length:
            return self.empty
        rem = a.length - k
        if a.lead_zeros == a.length:
            return self.mk_zeros(rem)
        if a.trail_ones >= rem:
            return self.mk_pow(self.lit1, rem)
        if a.kind == _PK_LIT:
            return self.mk_lit(a.val & ((1 << rem) - 1), rem)
        if a.kind == _PK_POW:
            assert a.base is not None
            bl = a.base.length
            q, r = divmod(k, bl)
            rem_full = a.exp - q - (1 if r > 0 else 0)
            head = self.drop(a.base, r) if r > 0 else self.empty
            return self.cat(head, self.mk_pow(a.base, rem_full))
        assert a.left is not None and a.right is not None
        ll = a.left.length
        if k < ll:
            return self.cat(self.drop(a.left, k), a.right)
        return self.drop(a.right, k - ll)

    def strip_ones(self, a: PushTerm) -> PushTerm:
        if a.trail_ones == 0:
            return a
        if a.trail_ones >= a.length:
            return self.empty
        return self.take(a, a.length - a.trail_ones)

    def get_bits_range(self, nd: PushTerm, start: int, length: int) -> int:
        """Extract exact packed `length <= 60` bits from `nd[start : start + length]` with ZERO allocation."""
        self.sat_steps += 1
        if length <= 0:
            return 0
        if nd.lead_zeros >= start + length:
            return 0
        if nd.trail_ones >= nd.length - start:
            return (1 << length) - 1
        if nd.kind == _PK_LIT:
            shift = nd.length - (start + length)
            return (nd.val >> shift) & ((1 << length) - 1)
        if nd.kind == _PK_POW:
            assert nd.base is not None
            bl = nd.base.length
            acc = 0
            pos = start
            rem = length
            while rem > 0:
                in_b = pos % bl
                take_n = min(rem, bl - in_b)
                chunk = self.get_bits_range(nd.base, in_b, take_n)
                acc = (acc << take_n) | chunk
                pos += take_n
                rem -= take_n
            return acc
        assert nd.left is not None and nd.right is not None
        ll = nd.left.length
        if start + length <= ll:
            return self.get_bits_range(nd.left, start, length)
        if start >= ll:
            return self.get_bits_range(nd.right, start - ll, length)
        left_n = ll - start
        right_n = length - left_n
        return (self.get_bits_range(nd.left, start, left_n) << right_n) | self.get_bits_range(nd.right, 0, right_n)

    def verify_overlap(self, a: PushTerm, b: PushTerm, off: int, budget: List[int]) -> Optional[bool]:
        """100% deterministic, zero-slicing `Transport(X, Y, off)` congruence prover!

        Proves whether `a` on `[0, |a|)` and `b` on `[off, off + |b|)` agree bit-for-bit
        on their overlap `[max(0, off), min(|a|, off + |b|))`.
        Returns:
          - `True`  : 100% proved equal on overlap
          - `False` : 100% proved distinct on overlap (local leaf mismatch witness)
          - `None`  : polynomial budget exhausted (`UNDECIDED`)
        """
        if budget[0] <= 0:
            return None
        budget[0] -= 1
        self.sat_steps += 1

        la, lb = a.length, b.length
        ov_lo = 0 if off <= 0 else off
        ov_hi = la if la <= off + lb else off + lb
        ov_len = ov_hi - ov_lo
        if ov_len <= 0:
            return True

        # Exact aligned pointer / UF hit (`REFL` / `TRANS`)
        ra, rb = self._find(a.uid), self._find(b.uid)
        if off == 0 and ra == rb:
            self.transport_hits += 1
            return True

        # Fast O(1) deterministic aligned inequality filters (exact metadata — NO random hashes!)
        if off == 0:
            if a.head_val != b.head_val and min(la, lb) >= 48:
                self.transport_mismatches += 1
                return False
            if la == lb:
                if a.head_val != b.head_val or a.lead_zeros != b.lead_zeros or a.trail_ones != b.trail_ones:
                    self.transport_mismatches += 1
                    return False

        # Pure unary 0s / 1s checks
        if a.lead_zeros >= ov_hi and b.lead_zeros >= ov_hi - off:
            return True
        if a.trail_ones >= la - ov_lo and b.trail_ones >= lb - (ov_lo - off):
            return True

        # Exact bounded-leaf check (<= 60 bits) with ZERO node allocations!
        if ov_len <= _PUSH_LIT_MAX:
            self.transport_leaf_checks += 1
            va = self.get_bits_range(a, ov_lo, ov_len)
            vb = self.get_bits_range(b, ov_lo - off, ov_len)
            if va == vb:
                if off == 0 and la == lb:
                    self._union(a.uid, b.uid)
                return True
            self.transport_mismatches += 1
            return False

        # Fast O(1) prefix-head mismatch check on the first <= 48 bits of the overlap!
        chk_w = 48 if ov_len >= 48 else ov_len
        if self.get_bits_range(a, ov_lo, chk_w) != self.get_bits_range(b, ov_lo - off, chk_w):
            self.transport_mismatches += 1
            return False

        # Permanent Transport cache lookup (canonicalized over `(ra, rb, off)`)
        key = (ra, rb, off) if ra <= rb else (rb, ra, -off)
        if key in self.transport_eq:
            self.transport_hits += 1
            return True
        if key in self.transport_apart:
            self.transport_hits += 1
            return False

        # Algebraic `TRANSPORT_POW` / `CONJUGATE_POW` rule for `POW` vs `POW`
        if a.kind == _PK_POW and b.kind == _PK_POW:
            assert a.base is not None and b.base is not None
            pa, pb = a.base.length, b.base.length
            if pa == pb and ov_len >= 2 * pa:
                shift = off % pa
                ok1 = self.verify_overlap(a.base, b.base, shift, budget)
                if ok1 is not True:
                    if ok1 is False:
                        self.transport_apart.add(key)
                    return ok1
                ok2 = self.verify_overlap(a.base, b.base, shift - pa, budget)
                if ok2 is True:
                    self.transport_pow_hits += 1
                    self.transport_eq.add(key)
                    if off == 0 and la == lb:
                        self._union(a.uid, b.uid)
                    return True
                if ok2 is False:
                    self.transport_apart.add(key)
                return ok2

        # `TRANSPORT_COMPOSE`: expand larger `CAT` node to keep `|off|` minimal
        expand_a = (a.kind == _PK_CAT) and (b.kind != _PK_CAT or la >= lb)
        if expand_a:
            assert a.left is not None and a.right is not None
            ll = a.left.length
            r1 = self.verify_overlap(a.left, b, off, budget)
            if r1 is not True:
                if r1 is False:
                    self.transport_apart.add(key)
                return r1
            res = self.verify_overlap(a.right, b, off - ll, budget)
        elif b.kind == _PK_CAT:
            assert b.left is not None and b.right is not None
            ll = b.left.length
            r1 = self.verify_overlap(a, b.left, off, budget)
            if r1 is not True:
                if r1 is False:
                    self.transport_apart.add(key)
                return r1
            res = self.verify_overlap(a, b.right, off + ll, budget)
        elif a.kind == _PK_POW:
            assert a.base is not None
            half = a.exp // 2
            a1 = self.mk_pow(a.base, half)
            a2 = self.mk_pow(a.base, a.exp - half)
            r1 = self.verify_overlap(a1, b, off, budget)
            if r1 is not True:
                if r1 is False:
                    self.transport_apart.add(key)
                return r1
            res = self.verify_overlap(a2, b, off - a1.length, budget)
        elif b.kind == _PK_POW:
            assert b.base is not None
            half = b.exp // 2
            b1 = self.mk_pow(b.base, half)
            b2 = self.mk_pow(b.base, b.exp - half)
            r1 = self.verify_overlap(a, b1, off, budget)
            if r1 is not True:
                if r1 is False:
                    self.transport_apart.add(key)
                return r1
            res = self.verify_overlap(a, b2, off + b1.length, budget)
        else:
            res = False

        if res is True:
            self.transport_eq.add(key)
            if off == 0 and la == lb:
                self._union(a.uid, b.uid)
        elif res is False:
            self.transport_apart.add(key)
        return res

    def eq(self, a: PushTerm, b: PushTerm, budget: List[int]) -> Optional[bool]:
        if a.length != b.length:
            return False
        if a.length == 0:
            return True
        return self.verify_overlap(a, b, 0, budget)

    def is_prefix_of(self, pref: PushTerm, full: PushTerm, budget: List[int]) -> Optional[bool]:
        if pref.length > full.length:
            return False
        if pref.length == 0:
            return True
        return self.verify_overlap(pref, full, 0, budget)

    def count_prefix_repeats(self, s: PushTerm, unit: PushTerm, max_reps: int, budget: List[int]) -> Optional[int]:
        """Exact count of how many consecutive copies of `unit` start `s`, capped at `max_reps`."""
        ul = unit.length
        if ul == 0 or max_reps <= 0 or s.length < ul:
            return 0
        cap = min(max_reps, s.length // ul)
        if unit.lead_zeros == ul:
            return min(cap, s.lead_zeros // ul)
        if unit.trail_ones == ul and s.trail_ones == s.length:
            return cap
        # Quick 1-copy check
        ok1 = self.verify_overlap(unit, s, 0, budget)
        if ok1 is None:
            return None
        if not ok1:
            return 0
        if cap == 1:
            return 1
        # Exponential search + binary search using `mk_pow(unit, m)` (ZERO unfolding!)
        lo, hi = 1, 1
        while hi < cap:
            nxt = min(cap, hi * 2)
            ok = self.verify_overlap(self.mk_pow(unit, nxt), s, 0, budget)
            if ok is None:
                return None
            if ok:
                lo = nxt
                hi = nxt
            else:
                hi = nxt
                break
        if lo == hi:
            return lo
        while lo + 1 < hi:
            mid = (lo + hi) >> 1
            ok = self.verify_overlap(self.mk_pow(unit, mid), s, 0, budget)
            if ok is None:
                return None
            if ok:
                lo = mid
            else:
                hi = mid
        return lo

    def lcp(self, a: PushTerm, b: PushTerm, budget: List[int]) -> Optional[int]:
        """Exact deterministic LCP length via binary search over `verify_overlap` (ZERO unfolding!)."""
        lim = a.length if a.length < b.length else b.length
        if lim == 0:
            return 0
        # Fast O(1) head check
        w = 48 if lim >= 48 else lim
        ha = self.get_bits_range(a, 0, w)
        hb = self.get_bits_range(b, 0, w)
        if ha != hb:
            diff = ha ^ hb
            return w - diff.bit_length()
        if lim <= 48:
            return lim
        # Check full overlap first
        ok_all = self.verify_overlap(a, b, 0, budget)
        if ok_all is None:
            return None
        if ok_all:
            return lim
        # Binary search in `[48, lim)` using `take` only on the prefix boundary
        lo, hi = 48, lim
        while lo + 1 < hi:
            mid = (lo + hi) >> 1
            # Test whether `a[lo:mid] == b[lo:mid]` by checking overlap of `take(a, mid)` vs `b`
            ok = self.verify_overlap(self.take(a, mid), b, 0, budget)
            if ok is None:
                return None
            if ok:
                lo = mid
            else:
                hi = mid
        return lo


# =============================================================================
# 4. Exact Algebraic Thompson-F Small-Word Normalizer (for `unf <= SMALL_NF_CAP`)
# =============================================================================

def _thompson_small_nf(node: SatNode) -> Optional[Tuple[Tuple[int, ...], Tuple[int, ...]]]:
    """Compute exact Thompson-F semi-normal form `(pos_sorted, neg_sorted)` for tiny words
    (`unf <= SMALL_NF_CAP`) using ONLY exact Thompson-F defining relations:
      - `x_j x_i = x_i x_{j+1}`       (i < j)
      - `x_j^{-1} x_i = x_i x_{j+1}^{-1}`  (i < j)
      - `x_{j+1} x_i^{-1} = x_i^{-1} x_j`  (i < j)
      - `x_{j+1}^{-1} x_i^{-1} = x_i^{-1} x_j^{-1}` (i < j)
      - `x_m x_m^{-1} = id`, `x_m^{-1} x_m = id`
    Returns `(pos, neg)` representing `x_{p_0} ... x_{p_{a-1}} · x_{n_{b-1}}^{-1} ... x_{n_0}^{-1}`
    with `p_0 <= ... <= p_{a-1}` and `n_0 <= ... <= n_{b-1}`, further reduced by removing
    adjacent `x_i x_i^{-1}` when `i+1` does not intervene (exact Brown-Geoghegan canonical NF!).
    """
    if node.unf > SMALL_NF_CAP:
        return None
    # Unroll tiny generator list (at most SMALL_NF_CAP = 16 bshift nodes!)
    letters: List[Tuple[int, int]] = []  # (m, +1 or -1)

    def collect(nd: SatNode, rev: bool, lift_d: int) -> bool:
        if len(letters) > SMALL_NF_CAP * 2:
            return False
        if nd.kind == "id":
            return True
        if nd.kind == "rev":
            assert nd.left is not None
            return collect(nd.left, not rev, lift_d)
        if nd.kind == "lift":
            assert nd.left is not None
            return collect(nd.left, rev, lift_d + nd.m)
        if nd.kind == "bshift":
            if nd.k > SMALL_NF_CAP:
                return False
            sign = -1 if (nd.towards_b ^ rev) else 1
            m = nd.m + lift_d
            for _ in range(nd.k):
                letters.append((m, sign))
                if len(letters) > SMALL_NF_CAP * 2:
                    return False
            return True
        if nd.kind == "pow":
            assert nd.left is not None
            if nd.exp > SMALL_NF_CAP:
                return False
            for _ in range(nd.exp):
                if not collect(nd.left, rev, lift_d):
                    return False
            return True
        assert nd.left is not None and nd.right is not None
        if rev:
            return collect(nd.right, True, lift_d) and collect(nd.left, True, lift_d)
        return collect(nd.left, False, lift_d) and collect(nd.right, False, lift_d)

    if not collect(node, False, 0):
        return None

    # Maintain semi-normal form `pos` (increasing) followed by `neg` (reversed, so `neg` stored increasing):
    # Word represented is: `x_{pos[0]} · ... · x_{pos[-1]} · x_{neg[-1]}^{-1} · ... · x_{neg[0]}^{-1}`.
    pos: List[int] = []
    neg: List[int] = []

    def push_pos(m: int) -> None:
        # Insert `x_m` at the right end of `pos · neg_rev`:
        # First move `x_m` left past `neg_rev` (`x_j^{-1} · x_m`):
        #   - if `m == j`: cancel!
        #   - if `m < j`: `x_j^{-1} · x_m = x_m · x_{j+1}^{-1}` -> increment `j` and continue left!
        #   - if `m > j`: `x_j^{-1} · x_m = x_{m-1} · x_j^{-1}`?
        #     CHECK: from `x_a x_b = x_b x_{a+1}` (b < a), mult left & right by `x_b^{-1}`:
        #     `x_b^{-1} x_a = x_{a+1} x_b^{-1}`! So with `b = j, a = m - 1 >= j` (i.e. `m >= j + 1`):
        #     Wait: we need `b < a`, i.e., `j < m - 1`, i.e., **`m >= j + 2`** (`x_j^{-1} x_m = x_{m-1} x_j^{-1}` is WRONG!
        #     Check: `x_b^{-1} x_a = x_{a+1} x_b^{-1}` for `b < a` means `x_j^{-1} · x_m = x_{m+1} · x_j^{-1}` for `j < m`!!
        #     LET'S VERIFY `x_0^{-1} · x_1 = x_2 · x_0^{-1}`!!
        #     Test on `(0, [])`: LHS = `x_1(0, 0) = (0, 0)`. RHS = `x_0^{-1}(0, []) = (0, 0)`.
        #     Test on `(1, [])`: LHS = `x_1(0, []) = (0, [])`. RHS = `x_0^{-1}(1, []) = (0, [])`.
        #     Test on `(2, [])`: LHS = `x_1(1, []) = (2, [])`. RHS = `x_0^{-1}(3, []) = (2, [])`.
        #     Test on `(1, [0])`: LHS = `x_1(0, [1,0]) = (0, [1,0])`. RHS = `x_0^{-1}(1, [0]) = (0, [1,0])`.
        #     Test on `(2, [0])`: LHS = `x_1(1, [0]) = (1, [])`. RHS = `x_0^{-1}(2, []) = (1, [])`.
        #     YES!! `x_j^{-1} · x_m = x_{m+1} · x_j^{-1}` holds for ALL `j < m`!! (NOT `m-1`!)
        #     THANK GOODNESS WE CHECKED THAT!!
        #     Wait: check `m = j + 1` on `(1, [0])` for `j=0, m=1`:
        #     `x_0^{-1} · x_1` on `(1, [0])`: `x_0^{-1}(1, [0]) = (0, [1,0])`, `x_1(0, [1,0]) = (0, [1,0])`.
        #     `x_2 · x_0^{-1}` on `(1, [0])`: `x_2(1, [0]) = (1, [0])`, `x_0^{-1}(1, [0]) = (0, [1,0])`.
        #     Check on `(2, [0])`: `x_0^{-1}(2, [0]) = (1, [0])`, `x_1(1, [0]) = (1, [])`.
        #     `x_2(2, [0]) = (2, [])`, `x_0^{-1}(2, []) = (1, [])`.
        #     IT EVEN HOLDS FOR `m = j + 1`!! Because `b < a` is `j < m`!
        cur_m = m
        cancelled = False
        new_neg: List[int] = []
        # Walk `neg` from `idx = 0` (which is the RIGHTMOST factor of `neg_rev`? Wait:
        # `neg_rev` is `x_{neg[-1]}^{-1} · ... · x_{neg[0]}^{-1}`, so the RIGHTMOST factor is `neg[0]`!)
        for idx in range(len(neg)):
            j = neg[idx]
            if not cancelled:
                if cur_m == j:
                    cancelled = True
                    continue
                if cur_m < j:
                    # `x_j^{-1} · x_{cur_m} = x_{cur_m} · x_{j+1}^{-1}`
                    new_neg.append(j + 1)
                else:
                    # `cur_m > j`: `x_j^{-1} · x_{cur_m} = x_{cur_m + 1} · x_j^{-1}`
                    cur_m += 1
                    new_neg.append(j)
            else:
                new_neg.append(j)
        neg[:] = new_neg
        if cancelled:
            return
        # Now insert `x_{cur_m}` at the right end of `pos` (keeping `pos` non-decreasing):
        # For `j > cur_m`: `x_j · x_{cur_m} = x_{cur_m} · x_{j+1}`!
        i = len(pos) - 1
        pos.append(cur_m)
        while i >= 0 and pos[i] > cur_m:
            pos[i + 1] = pos[i] + 1
            pos[i] = cur_m
            i -= 1

    def push_neg(m: int) -> None:
        # Insert `x_m^{-1}` at the right end of `neg_rev` (`... · x_{neg[0]}^{-1} · x_m^{-1}`):
        # We want `neg` non-decreasing (`neg[0] <= neg[1] <= ... <= neg[-1]`), meaning
        # `neg_rev = x_{neg[-1]}^{-1} · ... · x_{neg[0]}^{-1}` is non-increasing!
        # Wait: if `neg[0] < m`, we have `x_{neg[0]}^{-1} · x_m^{-1}` where `neg[0] < m`:
        # By `x_i^{-1} · x_j^{-1} = x_{j+1}^{-1} · x_i^{-1}` (i < j),
        # `x_{neg[0]}^{-1} · x_m^{-1} = x_{m+1}^{-1} · x_{neg[0]}^{-1}`!
        # So `m` moves LEFT past `neg[0]` while increasing by +1!
        cur_m = m
        i = 0
        while i < len(neg) and neg[i] < cur_m:
            cur_m += 1
            i += 1
        neg.insert(i, cur_m)

    for m, sign in letters:
        if sign == 1:
            push_pos(m)
        else:
            push_neg(m)

    # Canonical Brown-Geoghegan reduction:
    # In `x_{pos[0]}...x_{pos[-1]} · x_{neg[-1]}^{-1}...x_{neg[0]}^{-1}`,
    # if `v` appears in both `pos` and `neg`, and NO element `<= v + 1` appears to the right of
    # the LAST `v` in `pos` nor to the left of the LAST `v` in `neg_rev` (i.e. `v+1` not in `pos`
    # and not in `neg`, and all elements after `v` in `pos` and `neg` are `>= v + 2` — wait:
    # since `pos` and `neg` are sorted, if `max_idx_p` is the last index of `v` in `pos` and
    # `max_idx_n` is the last index of `v` in `neg`, then EVERY element after `max_idx_p` in `pos`
    # is `>= v + 1` and EVERY element after `max_idx_n` in `neg` is `>= v + 1`!
    # If `v + 1` does NOT appear in `pos` AND `v + 1` does NOT appear in `neg`, then all elements
    # between `x_v` and `x_v^{-1}` are `>= v + 2`!
    # Moving `x_v` right past each `x_a` (`a >= v+2`) turns `x_v x_a` into `x_{a-1} x_v` (check: `x_{a-1} x_v = x_v x_a` for `v < a-1`, i.e., `a >= v+2`!),
    # and moving `x_v^{-1}` left past each `x_b^{-1}` (`b >= v+2`) turns `x_b^{-1} x_v^{-1}` into `x_v^{-1} x_{b-1}^{-1}` (check: `x_v^{-1} x_{b-1}^{-1} = x_b^{-1} x_v^{-1}` for `v < b-1`, i.e., `b >= v+2`!).
    # Then `x_v` and `x_v^{-1}` meet in the middle and CANCEL!!)
    changed = True
    while changed:
        changed = False
        # Find any `v` present in both `pos` and `neg` such that `v + 1` is in neither!
        neg_set = set(neg)
        pos_set = set(pos)
        for v in sorted(pos_set & neg_set):
            if (v + 1) not in pos_set and (v + 1) not in neg_set:
                # Remove one `v` from `pos` and one `v` from `neg`, and decrement all elements `> v` by 1!
                pos.remove(v)
                neg.remove(v)
                pos = [x - 1 if x > v else x for x in pos]
                neg = [x - 1 if x > v else x for x in neg]
                changed = True
                break
    return (tuple(pos), tuple(neg))


# =============================================================================
# 5. Three-Pillar Relational Saturation Engine (`PolySatBK`)
# =============================================================================

@dataclass
class PolySatMetrics:
    """Comprehensive telemetry for soundness, coverage, and polynomial closure growth."""

    queries_total: int = 0
    queries_equal: int = 0
    queries_apart: int = 0
    # Pillar 1 resolutions (Apart)
    res_p1_bbox: int = 0
    res_p1_val: int = 0
    res_p1_tail_dpda: int = 0
    res_p1_ext: int = 0
    res_p1_loop_bbox: int = 0
    res_p1_p3_mismatch: int = 0
    # Pillar 2 resolutions (Equal)
    res_p2_ptr_or_uf: int = 0
    res_p2_grp_cc: int = 0
    res_p2_thompson_shift: int = 0
    res_p2_omega_collapse: int = 0
    res_p2_pow_cancel: int = 0
    res_p2_pt_singleton: int = 0
    res_p2_pt_stab_or_cong: int = 0
    res_p2_transport_p3: int = 0
    # Gaps
    gap_count: int = 0
    # Saturation work & closure sizes
    sat_steps: int = 0
    p1_eval_steps: int = 0
    p2_sat_steps: int = 0
    p3_piece_steps: int = 0
    p3_transport_steps: int = 0
    # Closure facts
    grp_unions: int = 0
    pt_unions: int = 0
    apart_facts: int = 0
    transport_facts: int = 0
    local_transport_facts: int = 0
    thompson_shifts_applied: int = 0
    omega_collapses_applied: int = 0
    piece_events_btotal: int = 0
    piece_splits: int = 0
    push_transport_eq_size: int = 0
    push_transport_apart_size: int = 0
    # Undecided gap samples
    undecided_samples: List[Dict[str, Any]] = field(default_factory=list)

    @property
    def closure_size(self) -> int:
        return (
            self.grp_unions
            + self.pt_unions
            + self.apart_facts
            + self.transport_facts
            + self.local_transport_facts
            + self.piece_events_btotal
            + self.push_transport_eq_size
            + self.push_transport_apart_size
        )


class PolySatBK:
    """Three-Pillar Relational Saturation Engine over the Compressed Pure-F+ History DAG `D`."""

    def __init__(
        self,
        enable_pillar3_piece: bool = True,
        max_sat_steps_per_query: int = 200_000,
        max_piece_events_total: int = 500_000,
        max_undecided_samples: int = 8,
    ) -> None:
        self.dag = SatDAG()
        self.enable_pillar3_piece = enable_pillar3_piece
        self.max_sat_steps_per_query = max_sat_steps_per_query
        self.max_piece_events_total = max_piece_events_total
        self.max_undecided_samples = max_undecided_samples
        self.metrics = PolySatMetrics()

        # --- Pillar 1 state ---
        # Memoized abstract evaluation: `(uid, rev, abs_in) -> abs_out`
        self._abs_memo: Dict[Tuple[int, bool, AbsPoint], AbsPoint] = {}
        # Base abstract point cache: `uid -> AbsPoint(u(0, eps))`
        self._base_abs: Dict[int, AbsPoint] = {0: ABS_BASE_POINT}
        # Permanent Apart relation over `uf_pt` reps
        self.apart_pairs: Set[Tuple[int, int]] = set()

        # --- Pillar 2 state ---
        # GroupEq Union-Find (`uid -> parent_uid`)
        self._uf_grp: Dict[int, int] = {0: 0}
        # GroupEq power factorization: `grp_rep -> (base_rep, exp)` (meaning `rep == base^exp`)
        self._pow_fact: Dict[int, Tuple[int, int]] = {}
        # GroupEq congruence tables
        self._grp_cat_idx: Dict[Tuple[int, int], int] = {}
        self._grp_rev_idx: Dict[int, int] = {0: 0}
        self._grp_lift_idx: Dict[Tuple[int, int], int] = {}
        self._grp_pow_idx: Dict[Tuple[int, int], int] = {}
        # Small Thompson-F canonical NF index: `(pos_tuple, neg_tuple) -> grp_rep`
        self._small_nf_idx: Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], int] = {((), ()): 0}
        # Omega staircase form cache: `grp_rep -> (a, b)` meaning `rep == x_1^a · x_0^{-b}` (a>=0, b>=0)
        self._omega_form: Dict[int, Tuple[int, int]] = {0: (0, 0)}
        # Explicit Transport(L, X, Y, R) & Transport3(X, R, Y) & LocalTransport tables
        self.transport4: Set[Tuple[int, int, int, int]] = set()
        self.transport3: Set[Tuple[int, int, int]] = set()
        self.local_transport: Set[Tuple[int, int, int, int, str]] = set()
        # PointEq Union-Find (`uid -> parent_uid`)
        self._uf_pt: Dict[int, int] = {0: 0}
        # Exact singleton point index (`lo_int -> pt_rep`)
        self._singleton_pt_idx: Dict[int, int] = {BBOX_SCALE: 0}
        # PointEq right-congruence index: `(pt_rep, grp_rep) -> pt_rep`
        self._pt_cat_idx: Dict[Tuple[int, int], int] = {}
        # Integer point tag: `pt_rep -> slot s` meaning `u(0, eps) == (s, eps)`
        self._int_slot_pt: Dict[int, int] = {0: 0}
        # Saturated DAG nodes marker
        self._saturated_nodes: Set[int] = {0}
        self._assoc_depth: int = 0

        # --- Pillar 3 state (Causal `Piece` Horn Relation + Symbolic `PushTransport`) ---
        self.push_alg = SymbolicPushAlgebra()
        # `piece_trie[(uid, rev)]` -> `{s_in: trie_node}` (same exact Z-Trie structure, ZERO SymBit/KR!)
        self._piece_memo: Dict[Tuple[int, bool], Dict[int, list]] = {}
        # Cached base causal piece: `uid -> (s_out, push_term_stripped)`
        self._base_piece: Dict[int, Tuple[int, PushTerm]] = {0: (0, self.push_alg.empty)}
        # Budget flag if Pillar 3 cap hit
        self.piece_cap_hit = False

    # -------------------------------------------------------------------------
    # Union-Find Helpers (`uf_grp`, `uf_pt`)
    # -------------------------------------------------------------------------

    def find_grp(self, u: int) -> int:
        p = self._uf_grp.get(u)
        if p is None:
            self._uf_grp[u] = u
            return u
        if p == u:
            return u
        r = p
        while True:
            gp = self._uf_grp.get(r, r)
            if gp == r:
                break
            r = gp
        c = u
        while c != r:
            nxt = self._uf_grp[c]
            self._uf_grp[c] = r
            c = nxt
        return r

    def union_grp(self, u: int, v: int) -> int:
        r1, r2 = self.find_grp(u), self.find_grp(v)
        if r1 == r2:
            return r1
        if r2 < r1:
            r1, r2 = r2, r1
        self._uf_grp[r2] = r1
        self.metrics.grp_unions += 1
        # Transfer metadata (`pow_fact`, `omega_form`)
        if r1 not in self._pow_fact and r2 in self._pow_fact:
            self._pow_fact[r1] = self._pow_fact[r2]
        if r1 not in self._omega_form and r2 in self._omega_form:
            self._omega_form[r1] = self._omega_form[r2]
        # Sound downcast: `GroupEq(u, v) => PointEq(u, v)`!
        self.union_pt(r1, r2)
        return r1

    def find_pt(self, u: int) -> int:
        p = self._uf_pt.get(u)
        if p is None:
            self._uf_pt[u] = u
            return u
        if p == u:
            return u
        r = p
        while True:
            gp = self._uf_pt.get(r, r)
            if gp == r:
                break
            r = gp
        c = u
        while c != r:
            nxt = self._uf_pt[c]
            self._uf_pt[c] = r
            c = nxt
        return r

    def union_pt(self, u: int, v: int) -> int:
        r1, r2 = self.find_pt(u), self.find_pt(v)
        if r1 == r2:
            return r1
        if r2 < r1:
            r1, r2 = r2, r1
        self._uf_pt[r2] = r1
        self.metrics.pt_unions += 1
        if r1 not in self._int_slot_pt and r2 in self._int_slot_pt:
            self._int_slot_pt[r1] = self._int_slot_pt[r2]
        return r1

    def _record_apart(self, u: int, v: int) -> None:
        r1, r2 = self.find_pt(u), self.find_pt(v)
        if r1 == r2:
            return
        pair = (r1, r2) if r1 < r2 else (r2, r1)
        if pair not in self.apart_pairs:
            self.apart_pairs.add(pair)
            self.metrics.apart_facts += 1

    def _is_known_apart(self, u: int, v: int) -> bool:
        r1, r2 = self.find_pt(u), self.find_pt(v)
        if r1 == r2:
            return False
        pair = (r1, r2) if r1 < r2 else (r2, r1)
        return pair in self.apart_pairs

    def _record_transport4(self, l_id: int, x_id: int, y_id: int, r_id: int) -> None:
        tup = (self.find_grp(l_id), self.find_grp(x_id), self.find_grp(y_id), self.find_grp(r_id))
        if tup not in self.transport4:
            self.transport4.add(tup)
            self.metrics.transport_facts += 1

    def _record_transport3(self, x_id: int, r_id: int, y_id: int) -> None:
        rx, rr, ry = self.find_grp(x_id), self.find_grp(r_id), self.find_grp(y_id)
        tup = (rx, rr, ry)
        if tup not in self.transport3:
            self.transport3.add(tup)
            self._record_transport4(0, rx, ry, rr)

    def _record_local_transport(self, l_id: int, x_id: int, y_id: int, r_id: int, interval_tag: str) -> None:
        tup = (self.find_grp(l_id), self.find_grp(x_id), self.find_grp(y_id), self.find_grp(r_id), interval_tag)
        if tup not in self.local_transport:
            self.local_transport.add(tup)
            self.metrics.local_transport_facts += 1

    # -------------------------------------------------------------------------
    # Pillar 1: Fixed-Width Dyadic BBox + Valuation + 2-State Tail DPDA Evaluation
    # -------------------------------------------------------------------------

    def eval_abs(self, node: SatNode, rev: bool, ap: AbsPoint, budget: List[int]) -> AbsPoint:
        """Sound fixed-precision abstract evaluation of `(node, rev)` on `AbsPoint`."""
        if budget[0] <= 0:
            # Sound top fallback if budget exhausted (never unsound!)
            return AbsPoint(0, INF * BBOX_SCALE, True, 0, INF, 0, 0)
        budget[0] -= 1
        self.metrics.p1_eval_steps += 1
        self.metrics.sat_steps += 1

        kind = node.kind
        if kind == "id":
            return ap
        if kind == "rev":
            assert node.left is not None
            return self.eval_abs(node.left, not rev, ap, budget)

        lo, ts, sh = (node.lo, node.ts + node.sh, -node.sh) if rev else (node.lo, node.ts, node.sh)
        s_min, s_max = ap.min_slot(), ap.max_slot()
        if s_max < lo:
            return ap
        if s_min >= ts:
            return _abs_shift_slots(ap, sh)

        if kind == "lift":
            assert node.left is not None
            d = node.m
            if s_max < d:
                return ap
            if s_min >= d:
                out = self.eval_abs(node.left, rev, _abs_shift_slots(ap, -d), budget)
                return _abs_shift_slots(out, d)
            # Spans slot boundary `d`: split into `(lo, d]` (identity) and `(d, hi]` (lifted)
            dS = d * BBOX_SCALE
            low_part = AbsPoint(ap.lo_int, dS, ap.lo_strict, ap.l_min, ap.l_max, 0, 0)
            hi_in = AbsPoint(dS, ap.hi_int, True, ap.l_min, ap.l_max, 0, 0)
            hi_out = _abs_shift_slots(self.eval_abs(node.left, rev, _abs_shift_slots(hi_in, -d), budget), d)
            return _abs_join(low_part, hi_out)

        if kind == "bshift":
            tb = (not node.towards_b) if rev else node.towards_b
            return _abs_apply_bshift(ap, node.m, node.k, tb)

        mkey = (node.uid, rev, ap)
        hit = self._abs_memo.get(mkey)
        if hit is not None:
            return hit

        if kind == "cat":
            assert node.left is not None and node.right is not None
            u1, r1, u2, r2 = (node.right, True, node.left, True) if rev else (node.left, False, node.right, False)
            mid = self.eval_abs(u1, r1, ap, budget)
            out = self.eval_abs(u2, r2, mid, budget)
        elif kind == "pow":
            assert node.left is not None
            out = self._eval_abs_pow(node.left, rev, node.exp, ap, budget)
        else:
            out = AbsPoint(0, INF * BBOX_SCALE, True, 0, INF, 0, 0)

        if len(self._abs_memo) < 300_000:
            self._abs_memo[mkey] = out
        return out

    def _eval_abs_pow(self, base: SatNode, rev: bool, exp: int, ap: AbsPoint, budget: List[int]) -> AbsPoint:
        r"""Sound $O(1)$ / $O(\log \text{exp})$ abstract evaluation of `base^exp` (handles `exp = 2^60`)."""
        if exp <= 0 or base.kind == "id":
            return ap
        if exp == 1:
            return self.eval_abs(base, rev, ap, budget)
        b_lo, b_ts, b_sh = (base.lo, base.ts + base.sh, -base.sh) if rev else (base.lo, base.ts, base.sh)
        s_min, s_max = ap.min_slot(), ap.max_slot()
        if s_max < b_lo:
            return ap
        if s_min >= b_ts:
            if b_sh >= 0:
                return _abs_shift_slots(ap, exp * b_sh)
            steps_in = (s_min - b_ts) // (-b_sh) + 1
            t = exp if exp <= steps_in else steps_in
            mid = _abs_shift_slots(ap, t * b_sh)
            if t == exp:
                return mid
            return self._eval_abs_pow(base, rev, exp - t, mid, budget)

        # Iterative fixed-point / monotone convergence detection (at most 64 steps!)
        cur = ap
        rem = exp
        prev_box = (cur.lo_int, cur.hi_int, cur.lo_strict)
        for _ in range(min(rem, 64)):
            if budget[0] <= 0:
                return AbsPoint(0, INF * BBOX_SCALE, True, 0, INF, 0, 0)
            nxt = self.eval_abs(base, rev, cur, budget)
            rem -= 1
            if rem == 0:
                return nxt
            # Check exact fixed point!
            if nxt == cur:
                return nxt
            # Check invariant box with constant linear valuation drift!
            nxt_box = (nxt.lo_int, nxt.hi_int, nxt.lo_strict)
            if nxt_box == prev_box:
                # Box is invariant under `base`! Compute sound valuation bounds over remaining `rem` steps:
                dl_min = nxt.l_min - cur.l_min
                dl_max = nxt.l_max - cur.l_max
                if dl_min >= 0 and dl_max >= 0:
                    # Strictly non-decreasing length inside fixed box: check one more step to confirm constant drift
                    nxt2 = self.eval_abs(base, rev, nxt, budget)
                    rem -= 1
                    if rem == 0:
                        return nxt2
                    if (nxt2.lo_int, nxt2.hi_int, nxt2.lo_strict) == prev_box:
                        dl2_min = nxt2.l_min - nxt.l_min
                        dl2_max = nxt2.l_max - nxt.l_max
                        if dl2_min == dl_min and dl2_max == dl_max:
                            # Soundly widen to `[l_min + rem*0, l_max + rem*dl_max]` unless strictly contracting
                            # Wait: since `nxt_box` might contain points with varying length increments,
                            # ONLY extrapolate exact `dl_min` if `base` is provably in one slot with no pops;
                            # to stay 100% sound in all cases, use `[0, INF]` for length when box is non-singleton!
                            return AbsPoint(
                                nxt2.lo_int, nxt2.hi_int, nxt2.lo_strict,
                                0, INF, 0, 0,
                            )
                return AbsPoint(nxt.lo_int, nxt.hi_int, nxt.lo_strict, 0, INF, 0, 0)
            cur = nxt
            prev_box = nxt_box

        # Sound over-approximation if still moving after 64 steps:
        # Use tropical bounding box `[min(s_min, b_lo), max(s_max, b_ts) + max(0, rem*b_sh)]`
        min_s = 0 if b_sh < 0 else min(cur.min_slot(), b_lo)
        max_s = max(cur.max_slot(), b_ts) + (rem * b_sh if b_sh > 0 else 0)
        return AbsPoint(min_s * BBOX_SCALE, (max_s + 1) * BBOX_SCALE, True, 0, INF, 0, 0)

    def get_base_abs(self, node: SatNode, budget: List[int]) -> AbsPoint:
        hit = self._base_abs.get(node.uid)
        if hit is not None:
            return hit
        ap = self.eval_abs(node, False, ABS_BASE_POINT, budget)
        self._base_abs[node.uid] = ap
        # If `ap` is an exact singleton rational point, automatically register in Pillar 2 `uf_pt`!
        if ap.is_exact_singleton():
            prev = self._singleton_pt_idx.get(ap.lo_int)
            if prev is None:
                self._singleton_pt_idx[ap.lo_int] = self.find_pt(node.uid)
            else:
                self.union_pt(prev, node.uid)
            if ap.l_min == 0 and ap.l_max == 0 and (ap.lo_int % BBOX_SCALE == 0):
                s = (ap.lo_int // BBOX_SCALE) - 1
                self._int_slot_pt[self.find_pt(node.uid)] = s
        return ap

    # -------------------------------------------------------------------------
    # Pillar 2: Demand-Driven Congruence Closure + Transport Saturation on `D`
    # -------------------------------------------------------------------------

    def _peel_factors(self, node: SatNode, rev: bool, lift_d: int, from_right: bool, depth: int = 0) -> Optional[Tuple[SatNode, SatNode]]:
        """Peel one boundary factor `(prefix, last)` or `(first, suffix)` in O(1)."""
        if depth > 4:
            return None
        if node.kind == "rev":
            assert node.left is not None
            return self._peel_factors(node.left, not rev, lift_d, from_right, depth + 1)
        if node.kind == "lift":
            assert node.left is not None
            return self._peel_factors(node.left, rev, lift_d + node.m, from_right, depth + 1)
        if node.kind == "cat":
            assert node.left is not None and node.right is not None
            u1, r1, u2, r2 = (node.right, True, node.left, True) if rev else (node.left, False, node.right, False)
            n1 = self.dag.mk_lift(self.dag.mk_rev(u1) if r1 else u1, lift_d)
            n2 = self.dag.mk_lift(self.dag.mk_rev(u2) if r2 else u2, lift_d)
            return (n1, n2)
        return None

    def _decompose_pow_grp(self, uid: int) -> Tuple[int, int]:
        """Return `(base_grp_rep, exp)` (with canonicalized sign) for `uid`."""
        rep = self.find_grp(uid)
        pf = self._pow_fact.get(rep)
        if pf is not None:
            return self.find_grp(pf[0]), pf[1]
        nd = self.dag.nodes[rep]
        if nd.kind == "pow" and nd.left is not None:
            b, e = self._decompose_pow_grp(nd.left.uid)
            res = (b, e * nd.exp)
            self._pow_fact[rep] = res
            return res
        if nd.kind == "rev" and nd.left is not None:
            b, e = self._decompose_pow_grp(nd.left.uid)
            res = (b, -e)
            self._pow_fact[rep] = res
            return res
        # Check if `rev(rep)` has a smaller canonical base!
        rev_rep = self._grp_rev_idx.get(rep)
        if rev_rep is not None:
            rev_rep = self.find_grp(rev_rep)
            if rev_rep < rep:
                return rev_rep, -1
        return rep, 1

    def _are_grp_inverses(self, u: int, v: int) -> bool:
        ru, rv = self.find_grp(u), self.find_grp(v)
        if ru == 0 and rv == 0:
            return True
        if self._grp_rev_idx.get(ru) is not None and self.find_grp(self._grp_rev_idx[ru]) == rv:
            return True
        if self._grp_rev_idx.get(rv) is not None and self.find_grp(self._grp_rev_idx[rv]) == ru:
            return True
        bu, eu = self._decompose_pow_grp(ru)
        bv, ev = self._decompose_pow_grp(rv)
        if bu == bv and eu + ev == 0:
            return True
        if self._grp_rev_idx.get(bu) is not None and self.find_grp(self._grp_rev_idx[bu]) == bv and eu == ev:
            return True
        return False

    def _extract_left_spine_factors(self, node: SatNode, limit: int = 8) -> List[SatNode]:
        """Extract up to `limit` leftmost factors `[f_0, f_1, ..., rest]` such that `node == f_0 · f_1 · ... · rest`."""
        # Descend left into `cat`, keeping right remainders on a stack!
        factors: List[SatNode] = []
        rem_stack: List[SatNode] = [node]
        while rem_stack and len(factors) < limit:
            cur = rem_stack.pop()
            peeled = self._peel_factors(cur, False, 0, from_right=False)
            if peeled is None:
                factors.append(cur)
            else:
                first, rest = peeled
                rem_stack.append(rest)
                rem_stack.append(first)
        # Reassemble any remaining unpeeled suffix onto `factors`
        if rem_stack:
            tail = rem_stack.pop()
            while rem_stack:
                tail = self.dag.mk_cat(tail, rem_stack.pop())
            factors.append(tail)
        return factors

    def _extract_right_spine_factors(self, node: SatNode, limit: int = 8) -> List[SatNode]:
        """Extract up to `limit` rightmost factors `[pref, ..., f_{k-1}, f_k]` such that `node == pref · ... · f_k`."""
        rev_factors: List[SatNode] = []
        rem_stack: List[SatNode] = [node]
        while rem_stack and len(rev_factors) < limit:
            cur = rem_stack.pop()
            peeled = self._peel_factors(cur, False, 0, from_right=True)
            if peeled is None:
                rev_factors.append(cur)
            else:
                pref, last = peeled
                rem_stack.append(pref)
                rem_stack.append(last)
        if rem_stack:
            head = rem_stack.pop()
            while rem_stack:
                head = self.dag.mk_cat(rem_stack.pop(), head)
            rev_factors.append(head)
        rev_factors.reverse()
        return rev_factors

    def saturate_node(self, root: SatNode, budget: List[int]) -> None:
        """Demand-driven bottom-up Pillar 2 saturation over the reachable sub-DAG of `root`."""
        # Collect unsaturated reachable DAG nodes in topological postorder
        order: List[SatNode] = []
        vis: Set[int] = set()
        stk: List[Tuple[SatNode, bool]] = [(root, False)]
        while stk and budget[0] > 0:
            nd, done = stk.pop()
            uid = nd.uid
            if uid in self._saturated_nodes:
                continue
            if done:
                order.append(nd)
                continue
            if uid in vis:
                continue
            vis.add(uid)
            stk.append((nd, True))
            if nd.kind == "cat":
                assert nd.left is not None and nd.right is not None
                if nd.right.uid not in self._saturated_nodes:
                    stk.append((nd.right, False))
                if nd.left.uid not in self._saturated_nodes:
                    stk.append((nd.left, False))
            elif nd.left is not None and nd.left.uid not in self._saturated_nodes:
                stk.append((nd.left, False))

        for nd in order:
            if budget[0] <= 0:
                return
            if nd.uid in self._saturated_nodes:
                continue
            self._saturated_nodes.add(nd.uid)
            self._saturate_single_node(nd, budget)

    def _saturate_single_node(self, nd: SatNode, budget: List[int]) -> None:
        """Apply all Pillar 2 Horn/congruence rules to a single newly visited DAG node `nd`."""
        budget[0] -= 1
        self.metrics.p2_sat_steps += 1
        self.metrics.sat_steps += 1
        uid = nd.uid
        self.find_grp(uid)
        self.find_pt(uid)

        # 0. Stabilizer fast-path (`lo > 0` or `ts == 0 and sh == 0` => `PointEq(nd, id)`)
        if nd.lo > 0 or (nd.ts == 0 and nd.sh == 0):
            self.union_pt(uid, 0)
            self._record_local_transport(0, uid, 0, 0, "point_0")

        # 1. Exact Thompson-F small-word canonical NF (`unf <= SMALL_NF_CAP`)
        if nd.unf <= SMALL_NF_CAP:
            nf = _thompson_small_nf(nd)
            if nf is not None:
                prev = self._small_nf_idx.get(nf)
                if prev is None:
                    self._small_nf_idx[nf] = self.find_grp(uid)
                else:
                    self.union_grp(prev, uid)
                # Track Omega form `x_1^a · x_0^{-b}` (pos = all 1s, neg = all 0s)
                pos_t, neg_t = nf
                if all(x == 1 for x in pos_t) and all(x == 0 for x in neg_t):
                    self._omega_form[self.find_grp(uid)] = (len(pos_t), len(neg_t))

        # 2. Structural congruence & algebraic identities by node kind
        if nd.kind == "bshift":
            if nd.m == 0 and nd.towards_b:
                self._omega_form[self.find_grp(uid)] = (0, nd.k)
            elif nd.m == 1 and not nd.towards_b:
                self._omega_form[self.find_grp(uid)] = (nd.k, 0)
            # Register inverse pair
            rev_nd = self.dag.mk_rev(nd)
            self._grp_rev_idx[self.find_grp(uid)] = self.find_grp(rev_nd.uid)
            self._grp_rev_idx[self.find_grp(rev_nd.uid)] = self.find_grp(uid)
            if nd.m == 0 and not nd.towards_b:
                # x_0^k(0, eps) = (k, eps)
                self._int_slot_pt[self.find_pt(uid)] = nd.k
            return

        if nd.kind == "rev":
            assert nd.left is not None
            rl = self.find_grp(nd.left.uid)
            prev_rev = self._grp_rev_idx.get(rl)
            if prev_rev is not None:
                self.union_grp(prev_rev, uid)
            else:
                self._grp_rev_idx[rl] = self.find_grp(uid)
            self._grp_rev_idx[self.find_grp(uid)] = rl
            # Power factorization: `rev(b^e) == b^{-e}`
            bl, el = self._decompose_pow_grp(rl)
            self._pow_fact[self.find_grp(uid)] = (bl, -el)
            # Check `pow_idx`
            pkey = (bl, -el)
            prev_p = self._grp_pow_idx.get(pkey)
            if prev_p is not None:
                self.union_grp(prev_p, uid)
            else:
                self._grp_pow_idx[pkey] = self.find_grp(uid)
            return

        if nd.kind == "lift":
            assert nd.left is not None
            rl = self.find_grp(nd.left.uid)
            lkey = (rl, nd.m)
            prev_l = self._grp_lift_idx.get(lkey)
            if prev_l is not None:
                self.union_grp(prev_l, uid)
            else:
                self._grp_lift_idx[lkey] = self.find_grp(uid)
            # Lift preserves inverse & nontrivial power (`abs(el) > 1`)
            if rl in self._pow_fact:
                bl, el = self._pow_fact[rl]
                if abs(el) > 1 and bl != uid:
                    l_base = self.dag.mk_lift(self.dag.nodes[bl], nd.m)
                    if l_base.uid != uid and l_base.uid not in self._saturated_nodes and budget[0] > 0:
                        self._saturated_nodes.add(l_base.uid)
                        self._saturate_single_node(l_base, budget)
                    self._pow_fact[self.find_grp(uid)] = (self.find_grp(l_base.uid), el)
            return

        if nd.kind == "pow":
            assert nd.left is not None
            rl = self.find_grp(nd.left.uid)
            bl, el = self._decompose_pow_grp(rl)
            tot_e = el * nd.exp
            if tot_e == 0:
                self.union_grp(uid, 0)
                return
            self._pow_fact[self.find_grp(uid)] = (bl, tot_e)
            pkey = (bl, tot_e)
            prev_p = self._grp_pow_idx.get(pkey)
            if prev_p is not None:
                self.union_grp(prev_p, uid)
            else:
                self._grp_pow_idx[pkey] = self.find_grp(uid)
            # `TRANSPORT_POW` propagation: if `(rl, R, Y) ∈ transport3`, emit `(rl^e, R, Y^e)`
            for (tx, tr, ty) in list(self.transport3):
                if tx == rl and len(self.transport3) < 4096:
                    y_pow = self.dag.mk_pow(self.dag.nodes[ty], nd.exp)
                    self._record_transport3(uid, tr, y_pow.uid)
            return

        if nd.kind == "cat":
            assert nd.left is not None and nd.right is not None
            a, b = nd.left, nd.right
            ra, rb = self.find_grp(a.uid), self.find_grp(b.uid)

            # Identity unit laws
            if ra == 0:
                self.union_grp(uid, rb)
                return
            if rb == 0:
                self.union_grp(uid, ra)
                return

            # GroupEq inverse cancellation
            if self._are_grp_inverses(ra, rb):
                self.union_grp(uid, 0)
                return

            # GroupEq CONCAT congruence closure
            ckey = (ra, rb)
            prev_c = self._grp_cat_idx.get(ckey)
            if prev_c is not None:
                self.union_grp(prev_c, uid)
            else:
                self._grp_cat_idx[ckey] = self.find_grp(uid)

            # GroupEq POWER folding (`B^e1 · B^e2 == B^{e1+e2}`)
            ba, ea = self._decompose_pow_grp(ra)
            bb, eb = self._decompose_pow_grp(rb)
            same_base = (ba == bb)
            inv_base = (not same_base) and self._are_grp_inverses(ba, bb)
            if same_base or inv_base:
                eff_eb = eb if same_base else -eb
                tot_e = ea + eff_eb
                if tot_e == 0:
                    self.union_grp(uid, 0)
                    return
                self._pow_fact[self.find_grp(uid)] = (ba, tot_e)
                pkey = (ba, tot_e)
                prev_p = self._grp_pow_idx.get(pkey)
                if prev_p is not None:
                    self.union_grp(prev_p, uid)
                else:
                    self._grp_pow_idx[pkey] = self.find_grp(uid)

            # Associative boundary cancellation & power merging (`(X·Y)·(Y^{-1}·Z) = X·Z`, `(X·B^a)·B^b = X·B^{a+b}`)
            if self._assoc_depth == 0:
                self._assoc_depth += 1
                try:
                    self._apply_assoc_cancel(nd, a, b, budget)
                finally:
                    self._assoc_depth -= 1

            # `TRANSPORT_MUL` closure (`X·R = R·Y /\ X'·R = R·Y' => (X·X')·R = R·(Y·Y')`)
            if self.transport3 and len(self.transport3) < 2048:
                t_a = [t for t in self.transport3 if t[0] == ra]
                if t_a:
                    t_b_map = {t[1]: t[2] for t in self.transport3 if t[0] == rb}
                    for _, tr, ty1 in t_a:
                        ty2 = t_b_map.get(tr)
                        if ty2 is not None:
                            yy = self.dag.mk_cat(self.dag.nodes[ty1], self.dag.nodes[ty2])
                            self._record_transport3(uid, tr, yy.uid)

            # `TRANSPORT_COMPOSE` closure (`L·X1 = Y1·M /\ M·X2 = Y2·R => L·(X1·X2) = (Y1·Y2)·R`)
            if self.transport4 and len(self.transport4) < 2048:
                t4_a = [t for t in self.transport4 if t[1] == ra]
                if t4_a:
                    t4_b = [t for t in self.transport4 if t[1] == rb]
                    for tl, _, ty1, tm in t4_a:
                        for tm2, _, ty2, tr in t4_b:
                            if tm == tm2 and len(self.transport4) < 2048:
                                yy = self.dag.mk_cat(self.dag.nodes[ty1], self.dag.nodes[ty2])
                                self._record_transport4(tl, uid, yy.uid, tr)

            # Generalized Thompson-F Disjoint-Support Shift (`THOMPSON_SHIFT_GEN`):
            # If `a.lo >= b.ts` and `b.sh >= 0`: `a · b == b · lift(a, b.sh)` -> Transport3(a, b, lift(a, b.sh))!
            if a.lo >= b.ts and b.sh >= 0 and b.sh < 64:
                lifted_a = self.dag.mk_lift(a, b.sh)
                self._record_transport3(a.uid, b.uid, lifted_a.uid)
                self.metrics.thompson_shifts_applied += 1
                rhs = self.dag.mk_cat(b, lifted_a)
                if rhs.uid != uid:
                    # Only record congruence link without recursive blowup
                    r_rhs = self._grp_cat_idx.get((self.find_grp(b.uid), self.find_grp(lifted_a.uid)))
                    if r_rhs is not None:
                        self.union_grp(uid, r_rhs)

            # `OMEGA_STAIRCASE_COLLAPSE`:
            # Track `x_1^a · x_0^{-b}` closure under `lift(w^{-1}, 1) · x_0^{-1} · w` and concatenation!
            oa = self._omega_form.get(self.find_grp(a.uid))
            ob = self._omega_form.get(self.find_grp(b.uid))
            if oa is not None and ob is not None:
                a1, b1 = oa
                a2, b2 = ob
                if b1 == 0:
                    # `x_1^{a1} · (x_1^{a2} · x_0^{-b2}) = x_1^{a1+a2} · x_0^{-b2}`
                    self._omega_form[self.find_grp(uid)] = (a1 + a2, b2)
                elif a2 == 0:
                    # `(x_1^{a1} · x_0^{-b1}) · x_0^{-b2} = x_1^{a1} · x_0^{-(b1+b2)}`
                    self._omega_form[self.find_grp(uid)] = (a1, b1 + b2)
            # Check explicit `Omega` pattern: `lift(w^{-1}, 1) · (x_0^{-1} · w)` or `(lift(w^{-1}, 1) · x_0^{-1}) · w`
            self._check_omega_staircase(nd, a, b)

            # PointEq right-congruence (`PointEq(a1, a2) /\ GroupEq(b1, b2) => PointEq(a1·b1, a2·b2)`)
            pa = self.find_pt(a.uid)
            rb_now = self.find_grp(b.uid)
            pckey = (pa, rb_now)
            prev_pc = self._pt_cat_idx.get(pckey)
            if prev_pc is not None:
                self.union_pt(prev_pc, uid)
            else:
                self._pt_cat_idx[pckey] = self.find_pt(uid)

            # PointEq interval-guarded skip (`Box(a) < b.lo` or `Box(a) >= b.ts and b.sh == 0`)
            if a.uid in self._base_abs:
                ap_a = self._base_abs[a.uid]
                if ap_a.max_slot() < b.lo:
                    self.union_pt(uid, a.uid)
                    self._record_local_transport(0, b.uid, 0, 0, f"slotLt({b.lo})")
                elif ap_a.min_slot() >= b.ts and b.sh == 0:
                    self.union_pt(uid, a.uid)
                    self._record_local_transport(0, b.uid, 0, 0, f"slotGe({b.ts})")

            # PointEq integer-step collapse (`PT_INT_STEP`)
            if pa in self._int_slot_pt and b.kind == "bshift":
                s = self._int_slot_pt[pa]
                if not b.towards_b:
                    if b.m > s:
                        self.union_pt(uid, a.uid)
                    else:
                        new_s = s + b.k
                        self._int_slot_pt[self.find_pt(uid)] = new_s
                        x0_s = self.dag.mk_bshift(0, new_s, False)
                        self.union_pt(uid, x0_s.uid)
                else:
                    if b.m > s:
                        self.union_pt(uid, a.uid)
                    elif b.k <= s - b.m:
                        new_s = s - b.k
                        self._int_slot_pt[self.find_pt(uid)] = new_s
                        x0_s = self.dag.id_node if new_s == 0 else self.dag.mk_bshift(0, new_s, False)
                        self.union_pt(uid, x0_s.uid)

    def _apply_assoc_cancel(self, nd: SatNode, a: SatNode, b: SatNode, budget: List[int]) -> None:
        """Bounded associative boundary cancellation & power merging on `nd = cat(a, b)`."""
        # Extract short right-frontier of `a` (`[a_pref, ..., a_last]`) and left-frontier of `b` (`[b_first, ..., b_rest]`)
        left_f = self._extract_right_spine_factors(a, limit=6)
        right_f = self._extract_left_spine_factors(b, limit=6)
        if len(left_f) == 1 and len(right_f) == 1:
            return
        # Ensure all peeled frontier factors are saturated in `uf_grp` (so `pow_fact` / `rev_idx` are populated!)
        for f in left_f:
            if f.uid not in self._saturated_nodes and budget[0] > 0:
                self.saturate_node(f, budget)
        for f in right_f:
            if f.uid not in self._saturated_nodes and budget[0] > 0:
                self.saturate_node(f, budget)
        # Repeatedly cancel/merge meeting factors across the boundary `left_f[-1]` vs `right_f[0]`!
        changed = False
        while left_f and right_f and budget[0] > 0:
            x = left_f[-1]
            y = right_f[0]
            rx, ry = self.find_grp(x.uid), self.find_grp(y.uid)
            if rx == 0:
                left_f.pop()
                changed = True
                continue
            if ry == 0:
                right_f.pop(0)
                changed = True
                continue
            if self._are_grp_inverses(rx, ry):
                left_f.pop()
                right_f.pop(0)
                changed = True
                continue
            bx, ex = self._decompose_pow_grp(rx)
            by, ey = self._decompose_pow_grp(ry)
            same_b = (bx == by)
            inv_b = (not same_b) and self._are_grp_inverses(bx, by)
            if same_b or inv_b:
                tot = ex + (ey if same_b else -ey)
                left_f.pop()
                right_f.pop(0)
                changed = True
                if tot != 0:
                    merged = self.dag.mk_pow(self.dag.nodes[bx], tot)
                    if merged.uid not in self._saturated_nodes and budget[0] > 0:
                        self._saturated_nodes.add(merged.uid)
                        self._saturate_single_node(merged, budget)
                    left_f.append(merged)
                continue
            # Also try peeling one more level if either boundary factor is still a `cat`/`rev(cat)`/`lift(cat)`
            px = self._peel_factors(x, False, 0, from_right=True)
            if px is not None and len(left_f) < 12:
                left_f.pop()
                left_f.append(px[0])
                left_f.append(px[1])
                for f in px:
                    if f.uid not in self._saturated_nodes and budget[0] > 0:
                        self.saturate_node(f, budget)
                continue
            py = self._peel_factors(y, False, 0, from_right=False)
            if py is not None and len(right_f) < 12:
                right_f.pop(0)
                right_f.insert(0, py[1])
                right_f.insert(0, py[0])
                for f in py:
                    if f.uid not in self._saturated_nodes and budget[0] > 0:
                        self.saturate_node(f, budget)
                continue
            break

        if not changed:
            return
        # Reassemble simplified product and union with `nd` in `uf_grp`!
        seq = left_f + right_f
        if not seq:
            self.union_grp(nd.uid, 0)
            return
        cur = seq[0]
        for nxt in seq[1:]:
            cur = self.dag.mk_cat(cur, nxt)
        if cur.uid != nd.uid:
            if cur.uid not in self._saturated_nodes and budget[0] > 0:
                self._saturated_nodes.add(cur.uid)
                self._saturate_single_node(cur, budget)
            self.union_grp(nd.uid, cur.uid)

    def _check_omega_staircase(self, nd: SatNode, a: SatNode, b: SatNode) -> None:
        """Detect `OMEGA_STAIRCASE_COLLAPSE`: `lift(w^{-1}, 1) · x_0^{-1} · w == x_1^b · x_0^{-(b+1)}`."""
        # Case 1: `a = lift(w_inv, 1)` and `b = x_0^{-1} · w`
        if a.kind == "lift" and a.m == 1 and a.left is not None and b.kind == "cat" and b.left is not None and b.right is not None:
            if b.left.kind == "bshift" and b.left.m == 0 and b.left.k == 1 and b.left.towards_b:
                w = b.right
                if self._are_grp_inverses(a.left.uid, w.uid):
                    ow = self._omega_form.get(self.find_grp(w.uid))
                    if ow is not None:
                        _, wb = ow
                        self._omega_form[self.find_grp(nd.uid)] = (wb, wb + 1)
                        self.metrics.omega_collapses_applied += 1
                        rhs = self.dag.mk_cat(self.dag.mk_bshift(1, wb, False), self.dag.mk_bshift(0, wb + 1, True))
                        self.union_grp(nd.uid, rhs.uid)
                        return
        # Case 2: `a = lift(w_inv, 1) · x_0^{-1}` and `b = w`
        if a.kind == "cat" and a.left is not None and a.right is not None:
            if a.right.kind == "bshift" and a.right.m == 0 and a.right.k == 1 and a.right.towards_b:
                if a.left.kind == "lift" and a.left.m == 1 and a.left.left is not None:
                    if self._are_grp_inverses(a.left.left.uid, b.uid):
                        ow = self._omega_form.get(self.find_grp(b.uid))
                        if ow is not None:
                            _, wb = ow
                            self._omega_form[self.find_grp(nd.uid)] = (wb, wb + 1)
                            self.metrics.omega_collapses_applied += 1
                            rhs = self.dag.mk_cat(self.dag.mk_bshift(1, wb, False), self.dag.mk_bshift(0, wb + 1, True))
                            self.union_grp(nd.uid, rhs.uid)

    # -------------------------------------------------------------------------
    # Pillar 3: Finite-Event Causal `Piece` Derivation (ZERO Unfolding, ZERO KR!)
    # -------------------------------------------------------------------------

    def _piece_lookup(
        self, memo: Dict[int, list], s: int, stk: PushTerm, budget: List[int]
    ) -> Tuple[Optional[Tuple[int, PushTerm, PushTerm, PushTerm]], bool]:
        """Lookup causal `Piece` in deterministic Z-Trie. Returns `(hit, budget_ok)`."""
        alg = self.push_alg
        node = memo.get(s)
        cur = stk
        while node is not None:
            if budget[0] <= 0:
                return None, False
            budget[0] -= 1
            self.metrics.p3_piece_steps += 1
            self.metrics.sat_steps += 1
            e: PushTerm = node[1]
            if e.length:
                if cur.length >= e.length:
                    ok = alg.verify_overlap(e, cur, 0, budget)
                    if ok is None:
                        return None, False
                    if not ok:
                        return None, True
                    cur = alg.drop(cur, e.length)
                else:
                    if e.trail_ones < e.length - cur.length:
                        return None, True
                    if cur.length:
                        ok = alg.verify_overlap(cur, e, 0, budget)
                        if ok is None:
                            return None, False
                        if not ok:
                            return None, True
                    cur = alg.empty
            if node[0] == "L":
                return (node[2], node[3], node[4], cur), True
            lz, zl = cur.lead_zeros, node[3]
            if zl is not None and lz >= zl[0]:
                return (zl[1], zl[2], zl[3], alg.drop(cur, zl[0])), True
            nxt = node[2].get(lz)
            if nxt is None:
                return None, True
            cur = alg.empty if lz == cur.length else alg.drop(cur, lz + 1)
            node = nxt
        return None, True

    def _piece_insert(
        self, memo: Dict[int, list], s: int, full_pop: PushTerm, s_out: int, push: PushTerm, budget: List[int]
    ) -> bool:
        """Insert a derived causal `Piece(s, full_pop) -> (s_out, push)` into Z-Trie."""
        if self.metrics.piece_events_btotal >= self.max_piece_events_total:
            self.piece_cap_hit = True
            return False
        alg = self.push_alg
        root = memo.get(s)
        if root is None:
            self.metrics.piece_events_btotal += 1
            memo[s] = ["L", full_pop, s_out, push, full_pop]
            return True
        parent, pkey, node, rem = None, -1, root, full_pop

        def put(val: list) -> None:
            (memo if parent is None else parent[2])[s if parent is None else pkey] = val

        while True:
            if budget[0] <= 0:
                return False
            budget[0] -= 1
            self.metrics.p3_piece_steps += 1
            self.metrics.sat_steps += 1
            e: PushTerm = node[1]
            el = e.length
            lcp_len = 0 if el == 0 else alg.lcp(e, rem, budget)
            if lcp_len is None:
                return False
            if lcp_len < el:
                if lcp_len == rem.length:
                    put(["L", rem, s_out, push, full_pop])
                    return True
                self.metrics.piece_events_btotal += 1
                self.metrics.piece_splits += 1
                pref = alg.take(e, lcp_len)
                # Strip trailing zeros from `pref` for Z-Trie canonical cut
                # Count trailing zeros of `pref` deterministically via `get_bits_range` or small scan
                cut = lcp_len
                if pref.lead_zeros == pref.length:
                    cut = 0
                else:
                    # Find trailing zeros of `pref` in O(1) chunks (at most `min(60, lcp_len)` typical)
                    while cut > 0:
                        w = 60 if cut >= 60 else cut
                        chunk = alg.get_bits_range(pref, cut - w, w)
                        if chunk == 0:
                            cut -= w
                        else:
                            tz = (chunk & -chunk).bit_length() - 1
                            cut -= tz
                            break
                common = alg.take(pref, cut) if cut < lcp_len else pref
                old_suf, new_suf = alg.drop(e, cut), alg.drop(rem, cut)
                zmap: Dict[int, list] = {}
                zleaf = None
                oz, nz = old_suf.lead_zeros, new_suf.lead_zeros
                if oz == old_suf.length:
                    zleaf = (oz, node[2], node[3], node[4])
                else:
                    node[1] = alg.drop(old_suf, oz + 1)
                    zmap[oz] = node
                if nz == new_suf.length:
                    zleaf = (nz, s_out, push, full_pop)
                else:
                    zmap[nz] = ["L", alg.drop(new_suf, nz + 1), s_out, push, full_pop]
                put(["Z", common, zmap, zleaf])
                return True
            if node[0] == "L":
                node[2], node[3], node[4] = s_out, push, full_pop
                return True
            rem = alg.drop(rem, el)
            if rem.length == 0:
                put(["L", e, s_out, push, full_pop])
                return True
            lz = rem.lead_zeros
            if lz == rem.length:
                if node[3] is None:
                    self.metrics.piece_events_btotal += 1
                node[3] = (lz, s_out, push, full_pop)
                return True
            nxt = node[2].get(lz)
            rem = alg.drop(rem, lz + 1)
            if nxt is None:
                self.metrics.piece_events_btotal += 1
                node[2][lz] = ["L", rem, s_out, push, full_pop]
                return True
            parent, pkey, node = node, lz, nxt

    def _compose_piece(
        self,
        t1: Tuple[int, PushTerm, PushTerm, PushTerm],
        t2: Tuple[int, PushTerm, PushTerm, PushTerm],
    ) -> Tuple[int, PushTerm, PushTerm, PushTerm]:
        _, p1, pop1, rem1 = t1
        s2, p2, pop2, rem2 = t2
        alg = self.push_alg
        l1, l2 = p1.length, pop2.length
        if l2 <= l1:
            return s2, alg.cat(p2, alg.drop(p1, l2)), pop1, rem1
        return s2, p2, alg.cat(pop1, alg.drop(pop2, l1)), rem2

    def _derive_piece_pow(
        self, base: SatNode, rev: bool, exp: int, s: int, stk: PushTerm, budget: List[int]
    ) -> Optional[Tuple[int, PushTerm, PushTerm, PushTerm]]:
        """Derive causal `Piece` for `base^exp` via `LOCAL_TRANSPORT_POW` / laminar orbit jump (ZERO unfolding!)."""
        if budget[0] <= 0 or self.piece_cap_hit:
            return None
        budget[0] -= 1
        self.metrics.p3_piece_steps += 1
        self.metrics.sat_steps += 1
        alg = self.push_alg
        if exp <= 0 or base.kind == "id":
            return s, alg.empty, alg.empty, stk
        if exp == 1:
            return self._derive_piece(base, rev, s, stk, budget)

        b_lo, b_ts, b_sh = (base.lo, base.ts + base.sh, -base.sh) if rev else (base.lo, base.ts, base.sh)
        if s < b_lo:
            return s, alg.empty, alg.empty, stk
        if s >= b_ts:
            if b_sh >= 0:
                return s + exp * b_sh, alg.empty, alg.empty, stk
            steps_in = (s - b_ts) // (-b_sh) + 1
            t = exp if exp <= steps_in else steps_in
            s_mid = s + t * b_sh
            if t == exp:
                return s_mid, alg.empty, alg.empty, stk
            return self._derive_piece_pow(base, rev, exp - t, s_mid, stk, budget)

        # Single-step probe for laminar orbit laws (`LOCAL_TRANSPORT_POW`)
        t1 = self._derive_piece(base, rev, s, stk, budget)
        if t1 is None:
            return None
        s1, p1, pop1, rem1 = t1
        if s1 == s:
            # Case 1: Fixed point (`p1 == pop1`)
            if p1.length == pop1.length:
                eq1 = alg.eq(p1, pop1, budget)
                if eq1 is None:
                    return None
                if eq1:
                    return s, pop1, pop1, rem1
            # Case 2: Contracting self-similar push (`p1 = pop1 · u` -> `pop1 · u^exp`)
            if pop1.length < p1.length:
                isp = alg.is_prefix_of(pop1, p1, budget)
                if isp is None:
                    return None
                if isp:
                    u = alg.drop(p1, pop1.length)
                    return s, alg.cat(pop1, alg.mk_pow(u, exp)), pop1, rem1
            # Case 3: Expanding self-similar pop (`pop1 = p1 · u`)
            if p1.length < pop1.length:
                isp = alg.is_prefix_of(p1, pop1, budget)
                if isp is None:
                    return None
                if isp:
                    u = alg.drop(pop1, p1.length)
                    ul = u.length
                    if u.trail_ones == ul and rem1.trail_ones == rem1.length:
                        return s, p1, alg.cat(p1, alg.mk_pow(u, exp)), alg.empty
                    m = alg.count_prefix_repeats(rem1, u, exp - 1, budget)
                    if m is None:
                        return None
                    if m > 0:
                        t_j = 1 + m
                        pop_t = alg.cat(p1, alg.mk_pow(u, t_j))
                        rem_t = alg.drop(rem1, m * ul)
                        if t_j == exp:
                            return s, p1, pop_t, rem_t
                        t_rest = self._derive_piece_pow(base, rev, exp - t_j, s, alg.cat(p1, rem_t), budget)
                        if t_rest is None:
                            return None
                        return self._compose_piece((s, p1, pop_t, rem_t), t_rest)

        if exp == 2:
            t2 = self._derive_piece(base, rev, s1, alg.cat(p1, rem1), budget)
            return None if t2 is None else self._compose_piece(t1, t2)
        if exp <= 4:
            t_rem = self._derive_piece_pow(base, rev, exp - 1, s1, alg.cat(p1, rem1), budget)
            return None if t_rem is None else self._compose_piece(t1, t_rem)
        # Binary split for remaining `exp - 1`
        rem_exp = exp - 1
        half = rem_exp >> 1
        th1 = self._derive_piece_pow(base, rev, half, s1, alg.cat(p1, rem1), budget)
        if th1 is None:
            return None
        th2 = self._derive_piece_pow(base, rev, rem_exp - half, th1[0], alg.cat(th1[1], th1[3]), budget)
        if th2 is None:
            return None
        return self._compose_piece(t1, self._compose_piece(th1, th2))

    def _derive_piece(
        self, node: SatNode, rev: bool, s: int, stk: PushTerm, budget: List[int]
    ) -> Optional[Tuple[int, PushTerm, PushTerm, PushTerm]]:
        """Derive causal Horn witness `Piece(node, rev, s, pop) -> (s_out, push)`."""
        if budget[0] <= 0 or self.piece_cap_hit:
            return None
        budget[0] -= 1
        self.metrics.p3_piece_steps += 1
        self.metrics.sat_steps += 1
        alg = self.push_alg
        kind = node.kind
        if kind == "id":
            return s, alg.empty, alg.empty, stk
        if kind == "rev":
            assert node.left is not None
            return self._derive_piece(node.left, not rev, s, stk, budget)
        lo, ts, sh = (node.lo, node.ts + node.sh, -node.sh) if rev else (node.lo, node.ts, node.sh)
        if s < lo or s >= ts:
            return (s if s < lo else s + sh), alg.empty, alg.empty, stk
        if kind == "lift":
            assert node.left is not None
            res = self._derive_piece(node.left, rev, s - node.m, stk, budget)
            if res is None:
                return None
            return res[0] + node.m, res[1], res[2], res[3]
        if kind == "bshift":
            m, k = node.m, node.k
            if ((not node.towards_b) if rev else node.towards_b):
                r = s - m
                push = alg.mk_zeros(k) if r == 0 else alg.cat(alg.mk_zeros(k - r), alg.lit1)
                return m, push, alg.empty, stk
            lz = stk.lead_zeros
            if lz >= k:
                return m, alg.empty, alg.mk_zeros(k), alg.drop(stk, k)
            rem = alg.empty if lz == stk.length else alg.drop(stk, lz + 1)
            return m + k - lz, alg.empty, alg.cat(alg.mk_zeros(lz), alg.lit1), rem

        # Memoized Z-Trie lookup for `cat` & `pow`
        mkey = (node.uid, rev)
        memo = self._piece_memo.get(mkey)
        if memo is not None:
            hit, ok = self._piece_lookup(memo, s, stk, budget)
            if not ok:
                return None
            if hit is not None:
                return hit

        if kind == "pow":
            assert node.left is not None
            out = self._derive_piece_pow(node.left, rev, node.exp, s, stk, budget)
        else:
            assert node.left is not None and node.right is not None
            u1, r1, u2, r2 = (node.right, True, node.left, True) if rev else (node.left, False, node.right, False)
            t1 = self._derive_piece(u1, r1, s, stk, budget)
            if t1 is None:
                return None
            t2 = self._derive_piece(u2, r2, t1[0], alg.cat(t1[1], t1[3]), budget)
            if t2 is None:
                return None
            out = self._compose_piece(t1, t2)

        if out is None:
            return None
        s2, tot_push, tot_pop, tot_rem = out
        if memo is None:
            memo = {}
            self._piece_memo[mkey] = memo
        if not self._piece_insert(memo, s, tot_pop, s2, tot_push, budget):
            return None
        return s2, tot_push, tot_pop, tot_rem

    def _get_base_piece(self, node: SatNode, budget: List[int]) -> Optional[Tuple[int, PushTerm]]:
        hit = self._base_piece.get(node.uid)
        if hit is not None:
            return hit
        res = self._derive_piece(node, False, 0, self.push_alg.empty, budget)
        if res is None:
            return None
        s_out, push, _, rem = res
        final_push = self.push_alg.strip_ones(self.push_alg.cat(push, rem))
        pair = (s_out, final_push)
        self._base_piece[node.uid] = pair
        return pair

    # -------------------------------------------------------------------------
    # Main Query Decision Procedure (`decide_dup_eq(u, v)`)
    # -------------------------------------------------------------------------

    def _try_ext_apart(self, u: SatNode, v: SatNode) -> bool:
        """Pillar 1 `Ext`: check `Apart(u, v)` directly or via right-suffix stripping."""
        if self._is_known_apart(u.uid, v.uid):
            return True
        if u.kind == "cat" and v.kind == "cat":
            assert u.left is not None and u.right is not None and v.left is not None and v.right is not None
            if self.find_grp(u.right.uid) == self.find_grp(v.right.uid):
                if self._is_known_apart(u.left.uid, v.left.uid):
                    self._record_apart(u.uid, v.uid)
                    return True
        return False

    def decide_dup_eq(self, u: SatNode, v: SatNode, meta: Optional[Dict[str, Any]] = None) -> Tuple[str, str]:
        """Decide `u(0, eps) == v(0, eps)` using strictly sound 3-pillar saturation.

        Returns `(verdict, reason)` where `verdict ∈ {VERDICT_EQUAL, VERDICT_APART, VERDICT_UNDECIDED}`.
        """
        self.metrics.queries_total += 1
        budget = [self.max_sat_steps_per_query]

        # ---------------------------------------------------------------------
        # Fast Stage 0: Exact pointer / already-saturated UF / already-known Apart
        # ---------------------------------------------------------------------
        if u is v or self.find_pt(u.uid) == self.find_pt(v.uid):
            self.metrics.queries_equal += 1
            self.metrics.res_p2_ptr_or_uf += 1
            return VERDICT_EQUAL, "p2_ptr_or_uf"

        if self._try_ext_apart(u, v):
            self.metrics.queries_apart += 1
            self.metrics.res_p1_ext += 1
            return VERDICT_APART, "p1_ext"

        # ---------------------------------------------------------------------
        # Stage 1: Pillar 1 Pure-Rope Separation (`BBox_W`, `ValDisjoint`, `TailDPDA`, `LoopBBox`)
        # ---------------------------------------------------------------------
        # Use a tight per-query budget for Pillar 1 abstract evaluation so deep Mechanism-B
        # DAGs never unfold exponentially inside `eval_abs` (hands off cleanly to Pillar 2/3!).
        p1_budget = [min(budget[0], 2048)]
        ap_u = self.get_base_abs(u, p1_budget)
        p1_budget2 = [min(budget[0], 2048)]
        ap_v = self.get_base_abs(v, p1_budget2)
        # Note: `get_base_abs` may have united exact singletons in `uf_pt`!
        if self.find_pt(u.uid) == self.find_pt(v.uid):
            self.metrics.queries_equal += 1
            self.metrics.res_p2_pt_singleton += 1
            return VERDICT_EQUAL, "p2_pt_singleton"

        p1_reason = abs_disjoint_reason(ap_u, ap_v)
        if p1_reason is not None:
            self._record_apart(u.uid, v.uid)
            self.metrics.queries_apart += 1
            if p1_reason == "bbox_disjoint":
                self.metrics.res_p1_bbox += 1
            elif p1_reason == "val_disjoint":
                self.metrics.res_p1_val += 1
            else:
                self.metrics.res_p1_tail_dpda += 1
            return VERDICT_APART, f"p1_{p1_reason}"

        # Loop fast check on `W = u · rev(v)`
        w_loop = self.dag.mk_cat(u, self.dag.mk_rev(v))
        if w_loop is self.dag.id_node or w_loop.lo > 0 or (w_loop.ts == 0 and w_loop.sh == 0):
            self.union_pt(u.uid, v.uid)
            self.metrics.queries_equal += 1
            self.metrics.res_p2_pt_stab_or_cong += 1
            return VERDICT_EQUAL, "p2_loop_stab"
        if w_loop.ts == 0 and w_loop.sh != 0:
            self._record_apart(u.uid, v.uid)
            self.metrics.queries_apart += 1
            self.metrics.res_p1_loop_bbox += 1
            return VERDICT_APART, "p1_loop_bbox"

        # ---------------------------------------------------------------------
        # Stage 2: Pillar 2 Demand-Driven Pure-Rope Saturation (`GroupEq` + `PointEq` + `Transport`)
        # ---------------------------------------------------------------------
        omega_before = self.metrics.omega_collapses_applied
        shift_before = self.metrics.thompson_shifts_applied
        self.saturate_node(u, budget)
        self.saturate_node(v, budget)
        self.saturate_node(w_loop, budget)

        if self.find_pt(u.uid) == self.find_pt(v.uid) or self.find_pt(w_loop.uid) == self.find_pt(0):
            self.union_pt(u.uid, v.uid)
            self.metrics.queries_equal += 1
            if self.metrics.omega_collapses_applied > omega_before:
                self.metrics.res_p2_omega_collapse += 1
                return VERDICT_EQUAL, "p2_omega_collapse"
            if self.find_grp(u.uid) == self.find_grp(v.uid) or self.find_grp(w_loop.uid) == 0:
                if self.metrics.thompson_shifts_applied > shift_before:
                    self.metrics.res_p2_thompson_shift += 1
                    return VERDICT_EQUAL, "p2_thompson_shift"
                self.metrics.res_p2_grp_cc += 1
                return VERDICT_EQUAL, "p2_grp_cc"
            self.metrics.res_p2_pt_stab_or_cong += 1
            return VERDICT_EQUAL, "p2_pt_stab_or_cong"

        # Re-check `Ext` after Pillar 2 congruence closure merged `g1 == g2`!
        if self._try_ext_apart(u, v):
            self.metrics.queries_apart += 1
            self.metrics.res_p1_ext += 1
            return VERDICT_APART, "p1_ext"

        # Check Pillar 1 `LoopBBox` on `w_loop` (bounded!)
        w_rep = self.dag.nodes[self.find_grp(w_loop.uid)]
        p1_budget_w = [min(budget[0], 1024)]
        ap_w = self.get_base_abs(w_rep, p1_budget_w)
        if abs_disjoint_reason(ap_w, ABS_BASE_POINT) is not None:
            self._record_apart(u.uid, v.uid)
            self.metrics.queries_apart += 1
            self.metrics.res_p1_loop_bbox += 1
            return VERDICT_APART, "p1_loop_bbox"
        if ap_w.is_exact_singleton() and ap_w.lo_int == BBOX_SCALE:
            self.union_pt(u.uid, v.uid)
            self.metrics.queries_equal += 1
            self.metrics.res_p2_pt_singleton += 1
            return VERDICT_EQUAL, "p2_loop_singleton"

        # ---------------------------------------------------------------------
        # Stage 3: Pillar 3 Causal `Piece` Horn Derivation + Zero-Unfolding `PushTransport`
        # ---------------------------------------------------------------------
        if self.enable_pillar3_piece and not self.piece_cap_hit:
            t_steps0 = self.push_alg.sat_steps
            pu = self._get_base_piece(u, budget)
            pv = self._get_base_piece(v, budget)
            if pu is not None and pv is not None:
                su, push_u = pu
                sv, push_v = pv
                if su != sv:
                    self.metrics.p3_transport_steps += (self.push_alg.sat_steps - t_steps0)
                    self.metrics.sat_steps += (self.push_alg.sat_steps - t_steps0)
                    self._record_apart(u.uid, v.uid)
                    self.metrics.queries_apart += 1
                    self.metrics.res_p1_p3_mismatch += 1
                    return VERDICT_APART, "p1_p3_slot_mismatch"
                if push_u.length != push_v.length:
                    self.metrics.p3_transport_steps += (self.push_alg.sat_steps - t_steps0)
                    self.metrics.sat_steps += (self.push_alg.sat_steps - t_steps0)
                    self._record_apart(u.uid, v.uid)
                    self.metrics.queries_apart += 1
                    self.metrics.res_p1_p3_mismatch += 1
                    return VERDICT_APART, "p1_p3_len_mismatch"
                eq_res = self.push_alg.eq(push_u, push_v, budget)
                dt = self.push_alg.sat_steps - t_steps0
                self.metrics.p3_transport_steps += dt
                self.metrics.sat_steps += dt
                self.metrics.push_transport_eq_size = len(self.push_alg.transport_eq)
                self.metrics.push_transport_apart_size = len(self.push_alg.transport_apart)
                if eq_res is True:
                    self.union_pt(u.uid, v.uid)
                    self.metrics.queries_equal += 1
                    self.metrics.res_p2_transport_p3 += 1
                    return VERDICT_EQUAL, "p2_p3_transport_sat"
                if eq_res is False:
                    self._record_apart(u.uid, v.uid)
                    self.metrics.queries_apart += 1
                    self.metrics.res_p1_p3_mismatch += 1
                    return VERDICT_APART, "p1_p3_transport_mismatch"

        # ---------------------------------------------------------------------
        # Stage 4: Honest `UNDECIDED` Gap Recording (100% Sound — Never Guesses!)
        # ---------------------------------------------------------------------
        self.metrics.gap_count += 1
        if len(self.metrics.undecided_samples) < self.max_undecided_samples:
            sample: Dict[str, Any] = {
                "u_uid": u.uid,
                "v_uid": v.uid,
                "u_unf": u.unf,
                "v_unf": v.unf,
                "w_unf": w_loop.unf,
                "u_lo_ts_sh": [u.lo, u.ts, u.sh],
                "v_lo_ts_sh": [v.lo, v.ts, v.sh],
                "ap_u_slot": ap_u.exact_slot(),
                "ap_v_slot": ap_v.exact_slot(),
                "ap_u_len_box": [ap_u.l_min, ap_u.l_max],
                "ap_v_len_box": [ap_v.l_min, ap_v.l_max],
                "piece_cap_hit": self.piece_cap_hit,
                "budget_left": budget[0],
            }
            if meta is not None:
                sample.update(meta)
            self.metrics.undecided_samples.append(sample)
        return VERDICT_UNDECIDED, "undecided_gap"
