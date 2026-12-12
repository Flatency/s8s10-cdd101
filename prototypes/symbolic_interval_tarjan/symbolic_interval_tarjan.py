#!/usr/bin/env python3
"""Sprint 19 Track 19B — Symbolic Affine-Interval Macro Cache, Online `contractPol`,
and Tarjan Path Compression (`rc == 1`) for AG98 (`Proto 6.1`) & Pure-F+ (`LS10`).

Zero-global-table, 100% honest `strict_ram_ops` accounting, exact `WeakSet` GC safety.

Components:
  1. `SymIntProto61Eval`: Symbolic Affine-Interval Macro Evaluator (`[lo_v, hi_v) -> s' + Δ`)
     + Online Z-Node `contractPol` + Interval Coalescing + Optional Tarjan Path Compression
     (`tarjan_splay`, `tarjan_halving`, `tarjan_splay_cold`) for `OwnedProto61Net` & `Proto61Net`.
  2. `SymIntLSEval`: Symbolic Affine-Interval Macro Evaluator (`[lo_v, hi_v) -> s' + Δ`,
     including exact `lift(d)` interval translation `[lo1+d, hi1+d)`) + Online Z-Node
     `contractPol` + Interval Coalescing for Pure-F+ `LS10FusedNet`.
"""
from __future__ import annotations

import os
import sys
from typing import Any, Dict, List, Optional, Set, Tuple

sys.setrecursionlimit(300_000)

THIS_DIR = os.path.dirname(os.path.abspath(__file__))
ROOT_DIR = os.path.abspath(os.path.join(THIS_DIR, "..", ".."))
S15_A_DIR = os.path.join(ROOT_DIR, "sprint_15", "01_proto61_frozen_ref")
S16_C_DIR = os.path.join(ROOT_DIR, "sprint_16", "03_pure_fplus_10tag_jez_fusion")
S18_E_DIR = os.path.join(ROOT_DIR, "sprint_18", "05_divergent_near_linear_ideas")
S16_A_DIR = os.path.join(ROOT_DIR, "sprint_16", "01_strong_reduction_tests")
BASELINES_DIR = os.path.join(ROOT_DIR, "research_baselines")

for _p in (S15_A_DIR, S16_C_DIR, S18_E_DIR, S16_A_DIR, BASELINES_DIR):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import proto61_s8s10 as p61  # noqa: E402
import ls10_fused_proto as ls10  # noqa: E402
import single_owner_balance as sob  # noqa: E402

INF = p61.INF
NEG_INF = -INF
_UNF_CAP = p61._UNF_CAP


# =============================================================================
# Interval Arithmetic Helpers (Half-open [lo_v, hi_v) with ±INF sentinels)
# =============================================================================

def _shift_bound(b: int, off: int) -> int:
    if b <= NEG_INF or b >= INF:
        return b
    return b + off


def _intersect_cat_intervals(lo1: int, hi1: int, d1: int, lo2: int, hi2: int) -> Tuple[int, int]:
    """Exact validity interval for Cat(u1, u2):
       s' in [lo1, hi1)  AND  s' + d1 in [lo2, hi2)
       <=> s' in [max(lo1, lo2 - d1), min(hi1, hi2 - d1)).
    """
    lo2s = _shift_bound(lo2, -d1)
    hi2s = _shift_bound(hi2, -d1)
    lo = lo1 if lo1 > lo2s else lo2s
    hi = hi1 if hi1 < hi2s else hi2s
    return lo, hi


# =============================================================================
# Shared Interval Table + Z-Node Patricia + Online `contractPol` Mixin
# =============================================================================

class _DualMemoDict(dict):
    """Per-Cat-node dual-tier memo: inherits `dict` (`slot -> Z-node trie`) so frozen
    `measure_ls_heap` / `walk_memo` works unmodified, and stores sorted disjoint
    pure-affine intervals `[lo, hi, delta]` in `.ivs` (ZERO global tables!)."""
    __slots__ = ("ivs",)

    def __init__(self) -> None:
        super().__init__()
        self.ivs: List[List[int]] = []


class _DualMemoMixin:
    """Per-`Cat`-node dual-tier memo (ZERO global tables):
      memo = [intervals, slots]
        - `intervals`: sorted disjoint list of `[lo, hi, delta]` for pure-affine intervals
          (`pop == BIT_EMPTY` and `push == BIT_EMPTY`), automatically coalescing touching/overlapping
          intervals with identical `delta`.
        - `slots`: Dict[int, list] mapping active singleton slot `s` -> Z-Node Patricia trie.
          Trie nodes:
            * Leaf:   ["L", edge_bit, s_out, push_bit, full_pop_bit]
            * Z-Node: ["Z", edge_bit, zmap_dict, zleaf_opt]
              where zleaf_opt = (k_zeros, s_out, push_bit, full_pop_bit)

    `is_ls`: False for AG98 (finite dyadic bitstrings), True for Pure-F+ (1^∞ complemented streams).
    """

    def _init_stats(
        self,
        enable_intervals: bool = True,
        enable_contract_pol: bool = True,
        enable_coalesce: bool = True,
        diagnostic: bool = False,
        is_ls: bool = False,
    ) -> None:
        self.enable_intervals = enable_intervals
        self.enable_contract_pol = enable_contract_pol
        self.enable_coalesce = enable_coalesce
        self.diagnostic = diagnostic
        self.is_ls = is_ls

        self.ops = self.total_evals = self.total_calls = self.total_hits = self.total_skips = 0
        self.total_leaves = self.total_splits = self.max_bit_len = self.max_pop_len = 0
        self.max_single_eval_calls = self.max_single_eval_strict_ops = 0

        # Symbolic Interval telemetry
        self.interval_hits = 0
        self.interval_wide_hits = 0       # hit on interval with hi - lo >= 2
        self.interval_gen_hits = 0        # diagnostic: hit on a slot never inserted before
        self.interval_inserts = 0
        self.interval_wide_inserts = 0
        self.interval_coalesces = 0
        self.max_intervals_per_node = 0
        self.z_trie_hits = 0
        self.z_trie_inserts = 0

        # contractPol telemetry
        self.contract_pol_merges = 0
        self.contract_pol_collapses = 0
        self.contract_pol_promotions = 0

        # Cold-miss 4-way exact autopsy (populated when diagnostic=True; not charged to ops)
        self.total_misses = 0
        self.miss_first_visit_node = 0
        self.miss_new_slot_gap = 0
        self.miss_new_slot_active = 0
        self.miss_same_slot_new_pop = 0
        self._diag_seen_nodes: Set[Tuple[int, bool]] = set()
        self._diag_seen_slots: Set[Tuple[int, bool, int]] = set()
        self._diag_max_interval_width = 0

    def _iv_lookup(self, ivs: List[List[int]], s: int) -> Optional[Tuple[int, int, int]]:
        """Binary search sorted disjoint `ivs` for `lo <= s < hi`. Charges every probe to `self.ops`."""
        n = len(ivs)
        if n == 0:
            return None
        lo_i, hi_i = 0, n - 1
        while lo_i <= hi_i:
            self.ops += 1
            mid = (lo_i + hi_i) >> 1
            entry = ivs[mid]
            if s < entry[0]:
                hi_i = mid - 1
            elif s >= entry[1]:
                lo_i = mid + 1
            else:
                return entry[0], entry[1], entry[2]
        return None

    def _iv_insert(self, ivs: List[List[int]], lo_v: int, hi_v: int, delta: int) -> None:
        """Insert `[lo_v, hi_v) -> delta` into sorted disjoint `ivs`, coalescing overlaps/touching
        intervals with identical `delta`. Charges honest ops."""
        self.interval_inserts += 1
        if hi_v - lo_v >= 2:
            self.interval_wide_inserts += 1
        if self.diagnostic and hi_v < INF and lo_v > NEG_INF:
            w = hi_v - lo_v
            if w > self._diag_max_interval_width:
                self._diag_max_interval_width = w
        n = len(ivs)
        if n == 0:
            self.ops += 1
            ivs.append([lo_v, hi_v, delta])
            self.total_leaves += 1
            if 1 > self.max_intervals_per_node:
                self.max_intervals_per_node = 1
            return
        # Binary search for first entry with entry[0] >= lo_v
        lo_i, hi_i = 0, n
        while lo_i < hi_i:
            self.ops += 1
            mid = (lo_i + hi_i) >> 1
            if ivs[mid][0] < lo_v:
                lo_i = mid + 1
            else:
                hi_i = mid
        idx = lo_i

        # Check merge with left neighbor(s)
        merged = False
        new_lo, new_hi = lo_v, hi_v
        if idx > 0:
            prev = ivs[idx - 1]
            if prev[1] > new_lo:
                # Overlapping intervals MUST have identical delta by determinism
                assert prev[2] == delta, f"Interval delta conflict: {prev} vs ({lo_v},{hi_v},{delta})"
                new_lo = prev[0]
                if prev[1] > new_hi:
                    new_hi = prev[1]
                prev[1] = new_hi
                idx -= 1
                merged = True
                self.interval_coalesces += 1
                self.ops += 1
            elif self.enable_coalesce and prev[1] == new_lo and prev[2] == delta:
                prev[1] = new_hi
                new_lo = prev[0]
                idx -= 1
                merged = True
                self.interval_coalesces += 1
                self.ops += 1

        if not merged:
            ivs.insert(idx, [new_lo, new_hi, delta])
            self.total_leaves += 1
            self.ops += 1 + (len(ivs) - 1 - idx)  # honest array shift cost

        # Absorb overlapping or touching right neighbors
        cur = ivs[idx]
        while idx + 1 < len(ivs):
            nxt = ivs[idx + 1]
            if cur[1] > nxt[0]:
                assert nxt[2] == delta, f"Interval delta conflict right: {cur} vs {nxt}"
                if nxt[1] > cur[1]:
                    cur[1] = nxt[1]
                ivs.pop(idx + 1)
                self.total_leaves -= 1
                self.interval_coalesces += 1
                self.ops += 1 + (len(ivs) - idx)
            elif self.enable_coalesce and cur[1] == nxt[0] and nxt[2] == delta:
                cur[1] = nxt[1]
                ivs.pop(idx + 1)
                self.total_leaves -= 1
                self.interval_coalesces += 1
                self.ops += 1 + (len(ivs) - idx)
            else:
                break

        if len(ivs) > self.max_intervals_per_node:
            self.max_intervals_per_node = len(ivs)

    def _z_lookup(self, slots: Dict[int, list], s: int, stk: Any) -> Optional[Tuple[int, Any, Any, Any]]:
        self.ops += 1
        node = slots.get(s)
        if node is None:
            return None
        bits = self.bits
        bit_empty = self._BIT_EMPTY
        cur = stk
        if self.is_ls:
            while node is not None:
                self.ops += 1
                e = node[1]
                if e.length:
                    if cur.length >= e.length:
                        if not bits.eq(bits.take(cur, e.length), e):
                            return None
                        cur = bits.drop(cur, e.length)
                    else:
                        if e.trail_ones < e.length - cur.length or (cur.length and not bits.eq(cur, bits.take(e, cur.length))):
                            return None
                        cur = bit_empty
                if node[0] == "L":
                    self.total_hits += 1
                    self.z_trie_hits += 1
                    return node[2], node[3], node[4], cur
                lz, zl = cur.lead_zeros, node[3]
                if zl is not None and lz >= zl[0]:
                    self.total_hits += 1
                    self.z_trie_hits += 1
                    return zl[1], zl[2], zl[3], bits.drop(cur, zl[0])
                if (nxt := node[2].get(lz)) is None:
                    return None
                cur, node = (bit_empty if lz == cur.length else bits.drop(cur, lz + 1)), nxt
            return None
        else:
            while node is not None:
                self.ops += 1
                e = node[1]
                if e.length:
                    if cur.length < e.length or not bits.eq(bits.take(cur, e.length), e):
                        return None
                    cur = bits.drop(cur, e.length)
                if node[0] == "L":
                    self.total_hits += 1
                    self.z_trie_hits += 1
                    return node[2], node[3], node[4], cur
                lz, zl = cur.lead_zeros, node[3]
                if zl is not None and lz >= zl[0]:
                    self.total_hits += 1
                    self.z_trie_hits += 1
                    return zl[1], zl[2], zl[3], bits.drop(cur, zl[0])
                if lz == cur.length or (nxt := node[2].get(lz)) is None:
                    return None
                cur, node = bits.drop(cur, lz + 1), nxt
            return None

    def _try_contract_z_node(self, znode: list) -> list:
        """Apply Track 1's Lean-verified bottom-up `contractPol` on a Z-node:
        Merge `zleaf = (k, s0, base·0, pop·0)` with `zmap[k-1] = ["L", ε, s0, base·1, pop·1]`
        into `zleaf = (k-1, s0, base, pop)`, collapsing the whole Z-node to a Leaf when k == 0.
        """
        bits = self.bits
        bit_empty = self._BIT_EMPTY
        zmap: Dict[int, list] = znode[2]
        zl = znode[3]
        if zl is None:
            return znode
        kz, s0, push0, pop0 = zl
        changed = False
        while kz >= 1:
            sib = zmap.get(kz - 1)
            self.ops += 1
            if sib is None or sib[0] != "L" or sib[1] is not bit_empty:
                break
            s1, push1 = sib[2], sib[3]
            if s0 != s1:
                break
            pl = push0.length
            if pl < 1 or push1.length != pl:
                break
            # Fast O(1) last-bit filter via trail_zeros:
            # push0 must end in 0 (trail_zeros >= 1), push1 must end in 1 (trail_zeros == 0)
            if push0.trail_zeros < 1 or push1.trail_zeros != 0:
                break
            base0 = bits.take(push0, pl - 1)
            base1 = bits.take(push1, pl - 1)
            if not bits.eq(base0, base1):
                break
            # Exact contractPol merge!
            del zmap[kz - 1]
            self.total_leaves -= 1
            self.contract_pol_merges += 1
            kz -= 1
            push0 = base0
            pop0 = bits.take(pop0, pop0.length - 1)
            changed = True
        if changed:
            if kz == 0 and len(zmap) == 0:
                self.contract_pol_collapses += 1
                return ["L", znode[1], s0, push0, pop0]
            znode[3] = (kz, s0, push0, pop0)
        return znode

    def _z_insert(
        self, memo: list, s: int, full_pop: Any, s_out: int, push: Any,
    ) -> None:
        """Insert into per-slot Z-Node trie, with optional bottom-up online `contractPol`
        and promotion of collapsed `(pop=ε, push=ε)` roots to the interval table!"""
        self.ops += 1
        self.z_trie_inserts += 1
        bits = self.bits
        bit_empty = self._BIT_EMPTY
        self.max_pop_len = max(self.max_pop_len, full_pop.length)
        slots: Dict[int, list] = memo
        root = slots.get(s)
        if root is None:
            self.total_leaves += 1
            slots[s] = ["L", full_pop, s_out, push, full_pop]
            return

        ancestors: List[Tuple[Optional[list], int, list]] = []
        parent: Optional[list] = None
        pkey = -1
        node = root
        rem = full_pop

        def put(p: Optional[list], pk: int, val: list) -> None:
            if p is None:
                slots[s] = val
            else:
                p[2][pk] = val

        while True:
            self.ops += 1
            e = node[1]
            el = e.length
            lcp_len = 0 if el == 0 else bits.lcp(e, rem)
            if lcp_len < el:
                if lcp_len == rem.length:
                    put(parent, pkey, ["L", rem, s_out, push, full_pop])
                    break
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
                new_z = ["Z", common, zmap, zleaf]
                put(parent, pkey, new_z)
                ancestors.append((parent, pkey, new_z))
                break
            if node[0] == "L":
                node[2], node[3], node[4] = s_out, push, full_pop
                break
            rem = bits.drop(rem, el)
            if rem is bit_empty:
                put(parent, pkey, ["L", e, s_out, push, full_pop])
                break
            lz = rem.lead_zeros
            if lz == rem.length:
                self.total_leaves += int(node[3] is None)
                node[3] = (lz, s_out, push, full_pop)
                ancestors.append((parent, pkey, node))
                break
            ancestors.append((parent, pkey, node))
            nxt, rem = node[2].get(lz), bits.drop(rem, lz + 1)
            if nxt is None:
                self.total_leaves += 1
                node[2][lz] = ["L", rem, s_out, push, full_pop]
                break
            parent, pkey, node = node, lz, nxt

        # Bottom-up online `contractPol` along modified Z-node ancestors!
        if self.enable_contract_pol and ancestors:
            for p_anc, pk_anc, znd in reversed(ancestors):
                res = self._try_contract_z_node(znd)
                if res is not znd:
                    put(p_anc, pk_anc, res)
                    # Continue bubbling up because parent now has a new Leaf child!
                else:
                    break
            # Check if root of `slots[s]` collapsed to pure affine `(pop=ε, push=ε)`!
            if self.enable_intervals:
                cur_root = slots.get(s)
                if (
                    cur_root is not None
                    and cur_root[0] == "L"
                    and cur_root[1] is bit_empty
                    and cur_root[3] is bit_empty
                    and cur_root[4] is bit_empty
                ):
                    del slots[s]
                    self.total_leaves -= 1
                    self.contract_pol_promotions += 1
                    self._iv_insert(memo.ivs, s, s + 1, cur_root[2] - s)


# =============================================================================
# 1. AG98 (Proto 6.1 / OwnedProto61Net) Symbolic Interval + Tarjan Evaluator
# =============================================================================

class SymIntProto61Eval(_DualMemoMixin):
    """Symbolic Affine-Interval Macro + Online `contractPol` + Tarjan Path Compression (`rc == 1`)
    Evaluator for AG98 (`GCSafeRope` and `OwnedGCSafeRope`).

    `tarjan_mode`:
      - `"none"`       : no path compression on lookup
      - `"halving"`    : single-pass Tarjan path-halving on `rc == 1` `POL_MIX` `Cat` spines
      - `"splay"`      : Sleator-Tarjan bottom-up zig-zig / zig-zag splay on `rc == 1` `POL_MIX` `Cat` spines
      - `"splay_cold"` : Sleator-Tarjan splay ONLY when rotated child's memo is empty (avoids memo thrash)
    """

    def __init__(
        self,
        bits: p61.LocalBitOps,
        enable_intervals: bool = True,
        enable_contract_pol: bool = True,
        enable_coalesce: bool = True,
        hash_first_wide_only: bool = False,
        tarjan_mode: str = "none",
        tarjan_min_path: int = 2,
        diagnostic: bool = False,
    ) -> None:
        assert tarjan_mode in ("none", "halving", "splay", "splay_cold")
        self.bits = bits
        self._BIT_EMPTY = p61.BIT_EMPTY
        self.tarjan_mode = tarjan_mode
        self.tarjan_min_path = tarjan_min_path
        self.hash_first_wide_only = hash_first_wide_only
        self._init_stats(
            enable_intervals=enable_intervals,
            enable_contract_pol=enable_contract_pol,
            enable_coalesce=enable_coalesce,
            diagnostic=diagnostic,
            is_ls=False,
        )
        # Tarjan path-compression telemetry
        self.tarjan_rotations = 0
        self.tarjan_zigzigs = 0
        self.tarjan_zigzags = 0
        self.tarjan_halvings = 0
        self.tarjan_compress_events = 0

    # --- In-Place Refcount-Exact (`rc == 1`) Cat Rotations ---

    def _can_rot_child(self, p: Any, c: Any) -> bool:
        """Check whether `c` can be rotated into `p` in-place with ZERO refcount change."""
        if p.kind != "cat" or c.kind != "cat":
            return False
        if p.pol != p61.POL_MIX or c.pol != p61.POL_MIX:
            return False
        if getattr(c, "rc", 2) != 1:
            return False
        if self.tarjan_mode == "splay_cold":
            # Cold means no prior multi-entry memo (allow the single miss just inserted on this unwind)
            mf, mr = c._memo_fwd, c._memo_rev
            cnt_f = (len(mf.ivs) + len(mf)) if mf is not None else 0
            cnt_r = (len(mr.ivs) + len(mr)) if mr is not None else 0
            if cnt_f + cnt_r > 1:
                return False
        return True

    def _rot_right_inplace(self, p: Any) -> bool:
        """In-place right rotation on `p = cat(c, r)` where `c = cat(a, b)` has `c.rc == 1`.
        Result: `p = cat(a, c')` where `c' = cat(b, r)` reuses `c`.
        Net refcount delta on ALL nodes (a, b, r, c, p) = 0! `p`'s memo stays 100% valid!
        """
        c = p.left
        if not self._can_rot_child(p, c):
            return False
        a, b, r = c.left, c.right, p.right
        self.ops += 3  # honest rotation + metadata recompute cost
        self.tarjan_rotations += 1
        # Reuse `c` for `cat(b, r)`
        c.left, c.right = b, r
        c.lo = b.lo if b.lo < r.lo else r.lo
        c.ts = max(b.ts, r.ts - b.sh)
        c.sh = b.sh + r.sh
        c.all_safe = b.all_safe and r.all_safe
        c.depth = (b.depth if b.depth > r.depth else r.depth) + 1
        c.unfolded_len = min(b.unfolded_len + r.unfolded_len, _UNF_CAP)
        c._memo_fwd = None
        c._memo_rev = None
        c._rev_ref = None
        # Update `p` = `cat(a, c)` (lo, ts, sh, all_safe, unfolded_len, memos all invariant!)
        p.left, p.right = a, c
        p.depth = (a.depth if a.depth > c.depth else c.depth) + 1
        if p._rev_ref is not None and (rv := p._rev_ref()) is not None:
            rv.depth = p.depth + 1
        return True

    def _rot_left_inplace(self, p: Any) -> bool:
        """In-place left rotation on `p = cat(l, c)` where `c = cat(b, d)` has `c.rc == 1`.
        Result: `p = cat(c', d)` where `c' = cat(l, b)` reuses `c`.
        Net refcount delta on ALL nodes (l, b, d, c, p) = 0! `p`'s memo stays 100% valid!
        """
        c = p.right
        if not self._can_rot_child(p, c):
            return False
        l, b, d = p.left, c.left, c.right
        self.ops += 3
        self.tarjan_rotations += 1
        c.left, c.right = l, b
        c.lo = l.lo if l.lo < b.lo else b.lo
        c.ts = max(l.ts, b.ts - l.sh)
        c.sh = l.sh + b.sh
        c.all_safe = l.all_safe and b.all_safe
        c.depth = (l.depth if l.depth > b.depth else b.depth) + 1
        c.unfolded_len = min(l.unfolded_len + b.unfolded_len, _UNF_CAP)
        c._memo_fwd = None
        c._memo_rev = None
        c._rev_ref = None
        p.left, p.right = c, d
        p.depth = (c.depth if c.depth > d.depth else d.depth) + 1
        if p._rev_ref is not None and (rv := p._rev_ref()) is not None:
            rv.depth = p.depth + 1
        return True

    def _compress_rc1_path(self, path: List[Tuple[Any, int]]) -> None:
        """Compress an `rc == 1` descent path `[(N_0, d_0), (N_1, d_1), ..., (N_{L-1}, d_{L-1})]`
        where `d_i = 0` means we descended into `N_i.left` and `d_i = 1` means `N_i.right`.
        Every `N_i` for `i >= 1` is `N_{i-1}`'s child in direction `d_{i-1}` and has `N_i.rc == 1`.
        """
        L = len(path)
        if L < self.tarjan_min_path:
            return
        self.tarjan_compress_events += 1

        if self.tarjan_mode == "halving":
            # Single-pass Tarjan path-halving: pair consecutive steps `(i, i+1)`
            i = 0
            while i + 1 < L:
                g, d1 = path[i]
                p, d2 = path[i + 1]
                if d1 == 0 and d2 == 0:
                    if self._rot_right_inplace(g):
                        self.tarjan_halvings += 1
                elif d1 == 1 and d2 == 1:
                    if self._rot_left_inplace(g):
                        self.tarjan_halvings += 1
                elif d1 == 0 and d2 == 1:
                    if self._rot_left_inplace(p) and self._rot_right_inplace(g):
                        self.tarjan_zigzags += 1
                else:  # d1 == 1 and d2 == 0
                    if self._rot_right_inplace(p) and self._rot_left_inplace(g):
                        self.tarjan_zigzags += 1
                i += 2
            return

        # Sleator-Tarjan bottom-up splay (`"splay"` / `"splay_cold"`):
        # Bring the deepest accessed leaf/subtree `target` (child `d_{L-1}` of `N_{L-1}`)
        # to depth 1 of `N_0` via zig-zig (top-first!) & zig-zag pairs!
        # Invariant: after step, `target` is direct child `cur_d` of `path[idx][0]`!
        idx = L - 1
        cur_d = path[idx][1]
        while idx >= 2:
            g, d1 = path[idx - 2]
            p, d2 = path[idx - 1]
            # cur = path[idx][0] is child d2 of p; p is child d1 of g; target is child cur_d of cur.
            if d1 == 0 and d2 == 0 and cur_d == 0:
                # All-Left Zig-Zig: G = (((target · B) · C) · D)
                # Top-first right-rot G -> (target · B) · (C · D),
                # then right-rot G -> target · (B · (C · D))!
                if self._rot_right_inplace(g):
                    if self._rot_right_inplace(g):
                        self.tarjan_zigzigs += 1
                        cur_d = 0
                    else:
                        break
                else:
                    break
            elif d1 == 1 and d2 == 1 and cur_d == 1:
                # All-Right Zig-Zig: G = (D · (C · (B · target)))
                if self._rot_left_inplace(g):
                    if self._rot_left_inplace(g):
                        self.tarjan_zigzigs += 1
                        cur_d = 1
                    else:
                        break
                else:
                    break
            elif d1 == 0 and d2 == 0 and cur_d == 1:
                # Left-Left-Right: G = (((A · target) · C) · D)
                # Right-rot G -> (A · target) · (C · D); target is right child of g.left
                if self._rot_right_inplace(g):
                    self.tarjan_zigzags += 1
                    # Now target is inside g.left (depth 2); left-rot g if possible or continue from g
                    # Wait: g.left is (A · target), cannot lift target above A to be direct left child
                    # without losing order, so lift `g.left` by continuing with cur_d = 0 on g!
                    cur_d = 0
                else:
                    break
            elif d1 == 1 and d2 == 1 and cur_d == 0:
                # Right-Right-Left: G = (D · (C · (target · A)))
                if self._rot_left_inplace(g):
                    self.tarjan_zigzags += 1
                    cur_d = 1
                else:
                    break
            elif d1 == 0 and d2 == 1:
                # Zig-Zag Left-Right: G = ((A · cur) · D)
                # Left-rot P -> (A · cur.left) · cur.right; Right-rot G -> (A · cur.left) · (cur.right · D)
                if self._rot_left_inplace(p) and self._rot_right_inplace(g):
                    self.tarjan_zigzags += 1
                    cur_d = 0 if cur_d == 0 else 1
                else:
                    break
            else:  # d1 == 1 and d2 == 0
                # Zig-Zag Right-Left: G = (D · (cur · A))
                if self._rot_right_inplace(p) and self._rot_left_inplace(g):
                    self.tarjan_zigzags += 1
                    cur_d = 0 if cur_d == 0 else 1
                else:
                    break
            idx -= 2

        if idx == 1:
            g, d1 = path[0]
            if d1 == 0 and cur_d == 0:
                self._rot_right_inplace(g)
            elif d1 == 1 and cur_d == 1:
                self._rot_left_inplace(g)

    def _eval_sub(
        self, node: Any, rev: bool, s: int, stk: Any, cnt: List[int],
    ) -> Tuple[int, Any, Any, Any, int, int, Optional[List[Tuple[Any, int]]]]:
        """Returns `(s_out, push, pop, rem, lo_v, hi_v, rc1_path_opt)` where:
           For EVERY `s' in [lo_v, hi_v)` and every suffix `w`,
           `eval(node, rev, s', pop · w) == (s' + (s_out - s), push · w)`.
        """
        self.total_calls += 1
        self.ops += 1
        cnt[0] += 1
        kind = node.kind
        bit_empty = self._BIT_EMPTY
        if kind == "id":
            return s, bit_empty, bit_empty, stk, NEG_INF, INF, None
        if kind == "rev":
            assert node.left is not None
            s_out, push, pop, rem, lo_v, hi_v, sub_path = self._eval_sub(node.left, not rev, s, stk, cnt)
            if sub_path is not None and len(sub_path) >= self.tarjan_min_path:
                sub_path.reverse()
                self._compress_rc1_path(sub_path)
            return s_out, push, pop, rem, lo_v, hi_v, None
        lo, ts, sh = (node.lo, node.ts + node.sh, -node.sh) if rev else (node.lo, node.ts, node.sh)
        if s < lo:
            self.total_skips += 1
            return s, bit_empty, bit_empty, stk, NEG_INF, lo, None
        if s >= ts:
            self.total_skips += 1
            return s + sh, bit_empty, bit_empty, stk, ts, INF, None
        bits = self.bits
        if kind == "shift":
            if node.delta < 0:
                raise p61.Proto61Error(f"Illegal pushforward Shift({node.m},{node.delta},{node.lo}) at {s}")
            m, k = node.m, node.delta
            if ((not node.towards_b) if rev else node.towards_b):
                r = s - m
                p = bits.mk_zeros(k) if r == 0 else bits.cat(bits.mk_zeros(k - r), p61.BIT_1)
                return m, p, bit_empty, stk, s, s + 1, None
            lz = stk.lead_zeros
            if lz >= k:
                return m, bit_empty, bits.mk_zeros(k), bits.drop(stk, k), s, s + 1, None
            if lz == stk.length:
                raise p61.Proto61Error(f"Illegal pushforward Shift({m},+{k}) on whole unit interval")
            return m + k - lz, bit_empty, bits.cat(bits.mk_zeros(lz), p61.BIT_1), bits.drop(stk, lz + 1), s, s + 1, None

        # Cat node lookup
        memo = node._memo_rev if rev else node._memo_fwd
        if memo is not None:
            if self.hash_first_wide_only:
                if memo:
                    zhit = self._z_lookup(memo, s, stk)
                    if zhit is not None:
                        return zhit[0], zhit[1], zhit[2], zhit[3], s, s + 1, None
                if self.enable_intervals and memo.ivs:
                    iv_hit = self._iv_lookup(memo.ivs, s)
                    if iv_hit is not None:
                        hlo, hhi, hdelta = iv_hit
                        self.total_hits += 1
                        self.interval_hits += 1
                        if hhi - hlo >= 2:
                            self.interval_wide_hits += 1
                        if self.diagnostic and (id(node), rev, s) not in self._diag_seen_slots:
                            self.interval_gen_hits += 1
                        return s + hdelta, bit_empty, bit_empty, stk, hlo, hhi, None
            else:
                if self.enable_intervals and memo.ivs:
                    iv_hit = self._iv_lookup(memo.ivs, s)
                    if iv_hit is not None:
                        hlo, hhi, hdelta = iv_hit
                        self.total_hits += 1
                        self.interval_hits += 1
                        if hhi - hlo >= 2:
                            self.interval_wide_hits += 1
                        if self.diagnostic and (id(node), rev, s) not in self._diag_seen_slots:
                            self.interval_gen_hits += 1
                        return s + hdelta, bit_empty, bit_empty, stk, hlo, hhi, None
                if memo:
                    zhit = self._z_lookup(memo, s, stk)
                    if zhit is not None:
                        return zhit[0], zhit[1], zhit[2], zhit[3], s, s + 1, None

        # Cache miss: evaluate u1 then u2
        assert node.left is not None and node.right is not None
        u1, r1, u2, r2 = (node.right, True, node.left, True) if rev else (node.left, False, node.right, False)
        c_before_1 = cnt[0]
        s1, p1, pop1, rem1, lo1, hi1, path1 = self._eval_sub(u1, r1, s, stk, cnt)
        c_after_1 = cnt[0]
        d1 = s1 - s
        s2, p2, pop2, rem2, lo2, hi2, path2 = self._eval_sub(u2, r2, s1, bits.cat(p1, rem1), cnt)
        c_after_2 = cnt[0]

        lo_v, hi_v = _intersect_cat_intervals(lo1, hi1, d1, lo2, hi2)
        l1, l2 = p1.length, pop2.length
        if l2 <= l1:
            tot_push, tot_pop, tot_rem = bits.cat(p2, bits.drop(p1, l2)), pop1, rem1
        else:
            tot_push, tot_pop, tot_rem = p2, bits.cat(pop1, bits.drop(pop2, l1)), rem2

        # Diagnostic cold-miss autopsy
        if self.diagnostic:
            self.total_misses += 1
            nkey = (id(node), rev)
            skey = (id(node), rev, s)
            if nkey not in self._diag_seen_nodes:
                self.miss_first_visit_node += 1
                self._diag_seen_nodes.add(nkey)
                self._diag_seen_slots.add(skey)
            elif skey not in self._diag_seen_slots:
                if hi_v - lo_v >= 2 and tot_pop is bit_empty and tot_push is bit_empty:
                    self.miss_new_slot_gap += 1
                else:
                    self.miss_new_slot_active += 1
                self._diag_seen_slots.add(skey)
            else:
                self.miss_same_slot_new_pop += 1

        # Tarjan `rc == 1` path propagation & compression (only on `POL_MIX` `Cat` nodes)
        out_path: Optional[List[Tuple[Any, int]]] = None
        if self.tarjan_mode != "none" and node.pol == p61.POL_MIX:
            # Which physical child did the heavy descent?
            # If rev=False: u1 is node.left (dir=0), u2 is node.right (dir=1).
            # If rev=True:  u1 is node.right (dir=1), u2 is node.left (dir=0).
            d_u1 = 1 if rev else 0
            d_u2 = 0 if rev else 1
            c1 = c_after_1 - c_before_1
            c2 = c_after_2 - c_after_1
            if c1 > 1 and c2 == 1:
                # Heavy descent strictly in u1!
                if path1 is not None:
                    path1.append((node, d_u1))
                    out_path = path1
                else:
                    out_path = [(node, d_u1)]
            elif c2 > 1 and c1 == 1:
                # Heavy descent strictly in u2!
                if path2 is not None:
                    path2.append((node, d_u2))
                    out_path = path2
                else:
                    out_path = [(node, d_u2)]
            else:
                # Both children were heavy (or both trivial); flush any child paths independently!
                if path1 is not None and len(path1) >= self.tarjan_min_path:
                    path1.reverse()
                    self._compress_rc1_path(path1)
                if path2 is not None and len(path2) >= self.tarjan_min_path:
                    path2.reverse()
                    self._compress_rc1_path(path2)
                out_path = None

            # If `node` itself is shared (rc != 1), `node` is the TOP of this `rc == 1` component!
            # Compress the collected path right here (top-down order)!
            if out_path is not None and getattr(node, "rc", 2) != 1:
                if len(out_path) >= self.tarjan_min_path:
                    out_path.reverse()
                    self._compress_rc1_path(out_path)
                out_path = None

        # Insert macro into `node`'s memo (note: `node`'s semantics is invariant under compression!)
        if memo is None:
            memo = _DualMemoDict()
            setattr(node, "_memo_rev" if rev else "_memo_fwd", memo)
        if (
            self.enable_intervals
            and tot_pop is bit_empty
            and tot_push is bit_empty
            and (not self.hash_first_wide_only or (hi_v - lo_v >= 2))
        ):
            self._iv_insert(memo.ivs, lo_v, hi_v, s2 - s)
        else:
            self._z_insert(memo, s, tot_pop, s2, tot_push)

        return s2, tot_push, tot_pop, tot_rem, lo_v, hi_v, out_path

    def eval_interval(self, rope: Any, iv: p61.GCDyadicInterval) -> Tuple[p61.GCDyadicInterval, int, int]:
        self.total_evals += 1
        if rope.kind == "id":
            self.ops += 1
            return iv, 1, 1
        e0, b0, cnt = self.ops, self.bits.ops, [0]
        s_out, push, _, rem, _, _, top_path = self._eval_sub(rope, False, iv[0], iv[1], cnt)
        if top_path is not None and len(top_path) >= self.tarjan_min_path:
            top_path.reverse()
            self._compress_rc1_path(top_path)
        out_slp = self.bits.cat(push, rem)
        self.max_bit_len = max(self.max_bit_len, out_slp.length)
        self.max_single_eval_calls = max(self.max_single_eval_calls, cnt[0])
        delta = (self.ops - e0) + (self.bits.ops - b0)
        self.max_single_eval_strict_ops = max(self.max_single_eval_strict_ops, delta)
        return (s_out, out_slp), cnt[0], delta


# =============================================================================
# 2. Pure-F+ (LS10) Symbolic Interval + Online `contractPol` Evaluator
# =============================================================================

class SymIntLSEval(_DualMemoMixin):
    """Symbolic Affine-Interval Macro + Online `contractPol` Evaluator for Pure-F+ `LS10FusedNet`."""

    def __init__(
        self,
        bits: ls10.LocalBitOps,
        enable_intervals: bool = True,
        enable_contract_pol: bool = True,
        enable_coalesce: bool = True,
        hash_first_wide_only: bool = False,
        diagnostic: bool = False,
    ) -> None:
        self.bits = bits
        self._BIT_EMPTY = ls10.BIT_EMPTY
        self.hash_first_wide_only = hash_first_wide_only
        self._init_stats(
            enable_intervals=enable_intervals,
            enable_contract_pol=enable_contract_pol,
            enable_coalesce=enable_coalesce,
            diagnostic=diagnostic,
            is_ls=True,
        )
        # Compatibility fields expected by LS10FusedNet._finalize_stats
        self.cache_lookups = self.cache_hits = self.cache_evictions = self.simd_saved_ops = 0

    def _eval_sub(
        self, node: ls10.LSSafeRope, rev: bool, s: int, stk: ls10.BitNode, cnt: List[int],
    ) -> Tuple[int, ls10.BitNode, ls10.BitNode, ls10.BitNode, int, int]:
        self.total_calls += 1
        self.ops += 1
        cnt[0] += 1
        kind = node.kind
        bit_empty = self._BIT_EMPTY
        if kind == "id":
            return s, bit_empty, bit_empty, stk, NEG_INF, INF
        if kind == "rev":
            assert node.left is not None
            return self._eval_sub(node.left, not rev, s, stk, cnt)
        lo, ts, sh = (node.lo, node.ts + node.sh, -node.sh) if rev else (node.lo, node.ts, node.sh)
        if s < lo:
            self.total_skips += 1
            return s, bit_empty, bit_empty, stk, NEG_INF, lo
        if s >= ts:
            self.total_skips += 1
            return s + sh, bit_empty, bit_empty, stk, ts, INF
        if kind == "lift":
            assert node.left is not None
            d = node.m
            s1, p, pop, rem, lo1, hi1 = self._eval_sub(node.left, rev, s - d, stk, cnt)
            return s1 + d, p, pop, rem, _shift_bound(lo1, d), _shift_bound(hi1, d)
        bits = self.bits
        if kind == "bshift":
            m, k = node.m, node.k
            if ((not node.towards_b) if rev else node.towards_b):
                r = s - m
                p = bits.mk_zeros(k) if r == 0 else bits.cat(bits.mk_zeros(k - r), ls10.BIT_1)
                return m, p, bit_empty, stk, s, s + 1
            lz = stk.lead_zeros
            if lz >= k:
                return m, bit_empty, bits.mk_zeros(k), bits.drop(stk, k), s, s + 1
            rem = bit_empty if lz == stk.length else bits.drop(stk, lz + 1)
            return m + k - lz, bit_empty, bits.cat(bits.mk_zeros(lz), ls10.BIT_1), rem, s, s + 1

        # Cat node lookup
        memo = node._memo_rev if rev else node._memo_fwd
        if memo is not None:
            if self.hash_first_wide_only:
                if memo:
                    zhit = self._z_lookup(memo, s, stk)
                    if zhit is not None:
                        return zhit[0], zhit[1], zhit[2], zhit[3], s, s + 1
                if self.enable_intervals and memo.ivs:
                    iv_hit = self._iv_lookup(memo.ivs, s)
                    if iv_hit is not None:
                        hlo, hhi, hdelta = iv_hit
                        self.total_hits += 1
                        self.interval_hits += 1
                        if hhi - hlo >= 2:
                            self.interval_wide_hits += 1
                        if self.diagnostic and (id(node), rev, s) not in self._diag_seen_slots:
                            self.interval_gen_hits += 1
                        return s + hdelta, bit_empty, bit_empty, stk, hlo, hhi
            else:
                if self.enable_intervals and memo.ivs:
                    iv_hit = self._iv_lookup(memo.ivs, s)
                    if iv_hit is not None:
                        hlo, hhi, hdelta = iv_hit
                        self.total_hits += 1
                        self.interval_hits += 1
                        if hhi - hlo >= 2:
                            self.interval_wide_hits += 1
                        if self.diagnostic and (id(node), rev, s) not in self._diag_seen_slots:
                            self.interval_gen_hits += 1
                        return s + hdelta, bit_empty, bit_empty, stk, hlo, hhi
                if memo:
                    zhit = self._z_lookup(memo, s, stk)
                    if zhit is not None:
                        return zhit[0], zhit[1], zhit[2], zhit[3], s, s + 1

        assert node.left is not None and node.right is not None
        u1, r1, u2, r2 = (node.right, True, node.left, True) if rev else (node.left, False, node.right, False)
        s1, p1, pop1, rem1, lo1, hi1 = self._eval_sub(u1, r1, s, stk, cnt)
        d1 = s1 - s
        s2, p2, pop2, rem2, lo2, hi2 = self._eval_sub(u2, r2, s1, bits.cat(p1, rem1), cnt)

        lo_v, hi_v = _intersect_cat_intervals(lo1, hi1, d1, lo2, hi2)
        l1, l2 = p1.length, pop2.length
        if l2 <= l1:
            tot_push, tot_pop, tot_rem = bits.cat(p2, bits.drop(p1, l2)), pop1, rem1
        else:
            tot_push, tot_pop, tot_rem = p2, bits.cat(pop1, bits.drop(pop2, l1)), rem2

        if self.diagnostic:
            self.total_misses += 1
            nkey = (id(node), rev)
            skey = (id(node), rev, s)
            if nkey not in self._diag_seen_nodes:
                self.miss_first_visit_node += 1
                self._diag_seen_nodes.add(nkey)
                self._diag_seen_slots.add(skey)
            elif skey not in self._diag_seen_slots:
                if hi_v - lo_v >= 2 and tot_pop is bit_empty and tot_push is bit_empty:
                    self.miss_new_slot_gap += 1
                else:
                    self.miss_new_slot_active += 1
                self._diag_seen_slots.add(skey)
            else:
                self.miss_same_slot_new_pop += 1

        if memo is None:
            memo = _DualMemoDict()
            setattr(node, "_memo_rev" if rev else "_memo_fwd", memo)
        if (
            self.enable_intervals
            and tot_pop is bit_empty
            and tot_push is bit_empty
            and (not self.hash_first_wide_only or (hi_v - lo_v >= 2))
        ):
            self._iv_insert(memo.ivs, lo_v, hi_v, s2 - s)
        else:
            self._z_insert(memo, s, tot_pop, s2, tot_push)

        return s2, tot_push, tot_pop, tot_rem, lo_v, hi_v

    def eval_point(self, rope: ls10.LSSafeRope, pt: Tuple[int, ls10.BitNode]) -> Tuple[Tuple[int, ls10.BitNode], int, int]:
        self.total_evals += 1
        if rope.kind == "id":
            self.ops += 1
            return pt, 1, 1
        e0, b0, cnt = self.ops, self.bits.ops, [0]
        s_out, push, _, rem, _, _ = self._eval_sub(rope, False, pt[0], pt[1], cnt)
        out_slp = self.bits.strip_ones(self.bits.cat(push, rem))
        self.max_bit_len = max(self.max_bit_len, out_slp.length)
        self.max_single_eval_calls = max(self.max_single_eval_calls, cnt[0])
        delta = (self.ops - e0) + (self.bits.ops - b0)
        self.max_single_eval_strict_ops = max(self.max_single_eval_strict_ops, delta)
        return (s_out, out_slp), cnt[0], delta


# =============================================================================
# 3. Convenience Factory Helpers for AG98 & Pure-F+ Nets
# =============================================================================

def make_ag98_net(
    balance_mode: str = "single_owner",
    enable_fast: bool = True,
    enable_intervals: bool = False,
    enable_contract_pol: bool = False,
    enable_coalesce: bool = True,
    hash_first_wide_only: bool = False,
    tarjan_mode: str = "none",
    tarjan_min_path: int = 2,
    diagnostic: bool = False,
    track_weakrefs: bool = False,
    use_baseline_eval: bool = False,
) -> sob.OwnedProto61Net:
    net = sob.OwnedProto61Net(
        balance_mode=balance_mode,
        enable_fast_path=enable_fast,
        enable_neg_collapse=True,
        enable_orig_bypass=True,
        fast_max_len=8,
        track_weakrefs=track_weakrefs,
    )
    if not use_baseline_eval:
        net.evaluator = SymIntProto61Eval(
            net.bits,
            enable_intervals=enable_intervals,
            enable_contract_pol=enable_contract_pol,
            enable_coalesce=enable_coalesce,
            hash_first_wide_only=hash_first_wide_only,
            tarjan_mode=tarjan_mode,
            tarjan_min_path=tarjan_min_path,
            diagnostic=diagnostic,
        )
    return net


def make_ls10_net(
    enable_fast: bool = True,
    enable_dag_safe_avl: bool = True,
    enable_intervals: bool = False,
    enable_contract_pol: bool = False,
    enable_coalesce: bool = True,
    hash_first_wide_only: bool = False,
    diagnostic: bool = False,
    use_baseline_eval: bool = False,
) -> ls10.LS10FusedNet:
    net = ls10.LS10FusedNet(
        enable_fast_path=enable_fast,
        enable_dag_safe_avl=enable_dag_safe_avl,
        enable_orig_bypass=True,
        enable_safe_eta=False,
        fast_max_len=8,
        cache_k=0,
    )
    if not use_baseline_eval:
        net.evaluator = SymIntLSEval(
            net.bits,
            enable_intervals=enable_intervals,
            enable_contract_pol=enable_contract_pol,
            enable_coalesce=enable_coalesce,
            hash_first_wide_only=hash_first_wide_only,
            diagnostic=diagnostic,
        )
    return net
