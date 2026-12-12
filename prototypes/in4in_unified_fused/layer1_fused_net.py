"""Unified Fused Layer-1 First-Order BK Meta-Net (`layer1_fused_net.py`).

Project: Candidate 101 (`s8s10-cdd101`) — Sprint 21B Track 21E: Unified Fused Two-Layer S8S10-IN4IN Machine.

Fuses the complementary triumphs of Sprint 21 Track 1 (`01_in4in_actor_memo`) and Track 2
(`02_in4in_pure_lafont`) while eliminating the ~73% Layer-1 overhead identified in Track 21A:

  1. **Thompson Forward Shift Staircase Collapse (from `21B` into `21A`)**:
     - Canonical Thompson-$F^+$ BShift transport rules (T1–T4, including Forward Shift
       `x_2^{-(k-1)} · x_0^{-1} -> x_0^{-1} · x_1^{-(k-1)}`), O(1) 2-BShift `Rev`/`Lift` push-down,
       `Lift` fusion & `Lift · BShift -> BShift · Lift` transport, and bounded-distance `(l_bs, r_bs)`
       seam peeling in `mk_cat`.
     - Collapses `Omega`'s irreducible staircase `w_{k+1} = Lift(1, w_k^{-1}) · x_0^{-1} · w_k`
       to 3 agents `x_1^{k-1} · x_0^{-k}` -> **STRICT O(1) live `MemoCell`s** on `Omega(10k..50k)`
       and `Omega_ERA(10k)`!

  2. **Linear Move-Semantics for Single-Use Intermediates**:
     - Eliminates redundant `Clone` (`retain`) + `ERA` pairs when a newly constructed temporary wire
       or handle is immediately consumed by a single downstream agent (`move=True` in-place ownership
       handoff), while keeping 100% genuine local `ERA` RC reclamation on all shared `MemoCell` handles
       and destroyed cells (`allocated == reclaimed`, `leak_free == True`!).

  3. **Zero-Slicing `TransportLCP` inside Z-Trie + Right-Buffer `Transport(L, X, Y, R)`**:
     - Replaces slicing-heavy binary-search `bit_lcp` (`bit_take` × ~88 per insert) with single-pass
       zero-slicing `TransportLCP(a, oa, b, ob, lim)` sharing the monotonic `eq_overlaps` cache and
       Fine-Wilf periodic jumping (`pa + pb - gcd(pa, pb) < 2 max(pa, pb)` -> <= 3 slices, 0 allocations!).
     - Cursor-based zero-slicing Z-Trie lookup/insert (`bit_lead_zeros_at`, `bit_trail_zeros_at`)
       and self-shifted LCP `bit_count_prefix_repeats_sync` (0 `mk_bit_repeat` allocations!).
     - Right-Buffer `Transport(a, oa, b, ob, lim)` trims non-overlapping `BitCat` branches and handles
       `BitRep` without allocating temporary split `BitCell`s.

Strict Properties Preserved:
  - Strictly first-order, strongly normalizing (SN), schedule-independent, confluent, ZERO Meta-Meta-BK.
  - Strictly acyclic DAG ownership -> 100% leak-free `ERA` RC reclamation.
  - Apples-to-apples Layer-1 step accounting: every zero-alloc traversal step (`TransportLCP`,
    `_transport_range_sync`, `bit_lead_zeros_at`, `bit_trail_zeros_at`, etc.) is charged `+1` to `l1_steps`.
"""
from __future__ import annotations

import math
import random
from collections import deque
from dataclasses import dataclass
from typing import Any, Callable, Deque, Dict, List, Optional, Set, Tuple

INF = 10**18
_UNF_CAP = 1 << 62
_LIT_MAX = 60
_BS_SEAM_MAX_DIST = 4

# Karp-Rabin 64-bit `NUM` dual-hash parameters (100%-exact negative filter ONLY;
# hash matches ALWAYS undergo deterministic `Transport` verification -> 0 false positives!)
_P1, _P2 = (1 << 61) - 1, 1000000000000000003
_B1, _B2 = 1315423911, 2654435761

# BitCell kinds
BK_EMPTY = 0
BK_LIT = 1
BK_REP = 2
BK_CAT = 3


def _geom_sum_mod(r: int, c: int, p: int) -> int:
    if c <= 0:
        return 0
    if r == 1:
        return c % p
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
    if length == 0:
        return 0, 0, 0, 0, 0, 0
    if val == 0:
        h1 = _geom_sum_mod(_B1, length, _P1)
        h2 = _geom_sum_mod(_B2, length, _P2)
        return length, 0, length, 0, h1, h2
    all_ones = (1 << length) - 1
    if val == all_ones:
        h1 = (2 * _geom_sum_mod(_B1, length, _P1)) % _P1
        h2 = (2 * _geom_sum_mod(_B2, length, _P2)) % _P2
        return 0, length, 0, length, h1, h2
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


# =============================================================================
# 1. Actor-Style `MemoCell` Agents (`BitCell` & `RopeCell`)
# =============================================================================

class BitCell:
    """Layer-1 immutable symbolic bit-stream `MemoCell` actor with RC & `Transport` cache."""
    __slots__ = (
        "uid", "kind", "is_const", "rc", "alive", "intern_key",
        "length", "depth", "lead_zeros", "lead_ones", "trail_zeros", "trail_ones",
        "h1", "h2", "val", "base", "count", "left", "right",
        "eq_overlaps",
    )

    def __init__(
        self,
        uid: int,
        kind: int,
        length: int,
        depth: int,
        lead_zeros: int,
        lead_ones: int,
        trail_zeros: int,
        trail_ones: int,
        h1: int,
        h2: int,
        val: int = 0,
        base: Optional["BitCell"] = None,
        count: int = 0,
        left: Optional["BitCell"] = None,
        right: Optional["BitCell"] = None,
        is_const: bool = False,
        intern_key: Optional[Tuple] = None,
    ) -> None:
        self.uid = uid
        self.kind = kind
        self.is_const = is_const
        self.rc = 0 if not is_const else -1
        self.alive = True
        self.intern_key = intern_key
        self.length = length
        self.depth = depth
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
        # Monotonic write-once verified overlap cache: `(other_uid, canonical_off)`
        # Holds NO strong reference to `other` -> ZERO RC cycles!
        self.eq_overlaps: Set[Tuple[int, int]] = set()


BIT_EMPTY = BitCell(0, BK_EMPTY, 0, 0, 0, 0, 0, 0, 0, 0, is_const=True)
BIT_0 = BitCell(1, BK_LIT, 1, 1, 1, 0, 1, 0, 1, 1, val=0, is_const=True)
BIT_1 = BitCell(2, BK_LIT, 1, 1, 0, 1, 0, 1, 2, 2, val=1, is_const=True)


class RopeCell:
    """Layer-1 Pure-F+ Rope `MemoCell` actor (`id | bshift | lift | rev | cat | pow`).

    Carries bounded `NUM` Tropical BBox `(lo, ts, sh)` AND bounded-distance boundary
    `BShift` summaries `(l_bs, r_bs)` for O(1) Thompson Forward Shift seam peeling.
    Strictly acyclic DAG ownership -> 100% leak-free `ERA` RC reclamation.
    """
    __slots__ = (
        "uid", "kind", "is_const", "rc", "alive", "intern_key",
        "lo", "ts", "sh", "depth", "unfolded_len",
        "m", "k", "towards_b", "exp", "left", "right",
        "l_bs", "r_bs",
        "base_pt", "base_waiters",
        "memo_fwd", "memo_rev",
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
        left: Optional["RopeCell"] = None,
        right: Optional["RopeCell"] = None,
        l_bs: Optional[Tuple[int, int, bool, int]] = None,
        r_bs: Optional[Tuple[int, int, bool, int]] = None,
        is_const: bool = False,
        intern_key: Optional[Tuple] = None,
    ) -> None:
        self.uid = uid
        self.kind = kind
        self.is_const = is_const
        self.rc = 0 if not is_const else -1
        self.alive = True
        self.intern_key = intern_key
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
        self.l_bs = l_bs
        self.r_bs = r_bs
        # Monotonic write-once caches (actor state)
        self.base_pt: Optional[Tuple[int, BitCell]] = None
        self.base_waiters: Optional[List[int]] = None
        self.memo_fwd: Optional[Dict[int, list]] = None
        self.memo_rev: Optional[Dict[int, list]] = None


ID_ROPE = RopeCell(0, "id", INF, 0, 0, 0, 0, is_const=True)


# =============================================================================
# 2. Layer-1 Explicit Active Agent Frame (`L1Agent`) & Stats
# =============================================================================

@dataclass
class L1Stats:
    l1_steps: int = 0
    # Breakdown by agent/rule category
    ctor_steps: int = 0
    bbox_steps: int = 0
    bbox_skips: int = 0
    dpda_s0_steps: int = 0
    dpda_s1_steps: int = 0
    orb_jump_steps: int = 0
    orb_jumps_fixed: int = 0
    orb_jumps_shift: int = 0
    orb_jumps_contract: int = 0
    orb_jumps_expand: int = 0
    orb_binary_splits: int = 0
    transport_steps: int = 0
    transport_lcp_steps: int = 0
    transport_leaf_checks: int = 0
    transport_cache_hits: int = 0
    transport_conj_hits: int = 0
    transport_hash_rejects: int = 0
    memo_lookup_steps: int = 0
    memo_write_steps: int = 0
    memo_base_hits: int = 0
    memo_base_coalesced: int = 0
    memo_ztrie_hits: int = 0
    memo_misses: int = 0
    era_steps: int = 0
    query_pair_steps: int = 0
    query_beta_steps: int = 0
    stab_cancels: int = 0
    beta_o1_skips: int = 0
    bit_op_steps: int = 0
    # Fused-upgrade telemetry
    thompson_shifts: int = 0
    thompson_lift_transports: int = 0
    linear_moves: int = 0
    # Memory & RC metrics
    rope_cells_allocated: int = 0
    rope_cells_reclaimed: int = 0
    bit_cells_allocated: int = 0
    bit_cells_reclaimed: int = 0
    live_rope_cells: int = 0
    live_bit_cells: int = 0
    max_live_memo_cells: int = 0
    live_l1_agents: int = 0
    max_live_l1_agents: int = 0
    max_in_flight_queries: int = 0
    in_flight_queries: int = 0
    max_bit_len: int = 0
    max_slot: int = 0
    pow_nodes_created: int = 0
    max_pow_exp: int = 1
    mirror_cancels: int = 0
    boundary_cancels: int = 0

    @property
    def memo_cells_allocated(self) -> int:
        return self.rope_cells_allocated + self.bit_cells_allocated

    @property
    def memo_cells_reclaimed(self) -> int:
        return self.rope_cells_reclaimed + self.bit_cells_reclaimed

    @property
    def live_memo_cells(self) -> int:
        return self.live_rope_cells + self.live_bit_cells

    @property
    def memo_hit_rate(self) -> float:
        hits = self.memo_base_hits + self.memo_base_coalesced + self.memo_ztrie_hits + self.transport_cache_hits
        tot = hits + self.memo_misses
        return (hits / tot) if tot > 0 else 0.0


class L1Agent:
    """First-order active agent or linear continuation frame in Layer 1."""
    __slots__ = ("aid", "kind", "data")

    def __init__(self, aid: int, kind: str, data: Any) -> None:
        self.aid = aid
        self.kind = kind
        self.data = data


# =============================================================================
# 3. Unified Fused Layer-1 Interaction Net Machine (`Layer1FusedNet`)
# =============================================================================

class Layer1FusedNet:
    """Unified Fused First-Order Layer-1 BK Meta-Net (`Thompson Shift` + `Linear Move` + `TransportLCP`)."""

    def __init__(
        self,
        on_pair_result: Optional[Callable[[int, bool], None]] = None,
        on_beta_result: Optional[Callable[[int, bool], None]] = None,
        enable_pow: bool = True,
        enable_orbit_jump: bool = True,
        enable_boundary_cancel: bool = True,
        enable_dag_safe_avl: bool = True,
        enable_actor_coalesce: bool = True,
        enable_thompson_shift: bool = True,
        enable_linear_move: bool = True,
        enable_transport_lcp: bool = True,
    ) -> None:
        self.on_pair_result = on_pair_result
        self.on_beta_result = on_beta_result
        self.enable_pow = enable_pow
        self.enable_orbit_jump = enable_orbit_jump
        self.enable_boundary_cancel = enable_boundary_cancel
        self.enable_dag_safe_avl = enable_dag_safe_avl
        self.enable_actor_coalesce = enable_actor_coalesce
        self.enable_thompson_shift = enable_thompson_shift
        self.enable_linear_move = enable_linear_move
        self.enable_transport_lcp = enable_transport_lcp

        self.stats = L1Stats()
        self._next_rope_uid = 1
        self._next_bit_uid = 3
        self._next_agent_id = 1

        # Weak live-only content-addressing directories (auto-evicted on ERA rc==0 -> ZERO leaks!)
        self._rope_dir: Dict[Tuple, RopeCell] = {}
        self._bit_dir: Dict[Tuple, BitCell] = {}
        self._live_ropes: Set[RopeCell] = set()
        self._live_bits: Set[BitCell] = set()

        self._agents: Dict[int, L1Agent] = {}
        self._ready_fifo: Deque[int] = deque()
        self._ready_set: Set[int] = set()
        self._era_queue: Deque[Any] = deque()

        # Built-in commonly used BShift constants (released on teardown for 100% leak audit)
        self.x0_rope: RopeCell = self.mk_bshift(0, 1, False)
        self.del0_fwd_rope: RopeCell = self.mk_bshift(0, 1, True)
        self.stats.l1_steps = 0
        self.stats.ctor_steps = 0

    def has_active_work(self) -> bool:
        return bool(self._ready_set or self._era_queue)

    def active_count(self) -> int:
        return len(self._ready_set) + len(self._era_queue)

    # -------------------------------------------------------------------------
    # Exact RC Management (`retain`, Linear Move, & `ERA` Reclamation)
    # -------------------------------------------------------------------------

    def retain_rope(self, r: RopeCell) -> RopeCell:
        if not r.is_const:
            assert r.alive, f"Use-after-ERA on RopeCell {r.uid}"
            r.rc += 1
        return r

    def retain_bit(self, b: BitCell) -> BitCell:
        if not b.is_const:
            assert b.alive, f"Use-after-ERA on BitCell {b.uid}"
            b.rc += 1
        return b

    def emit_era_rope(self, r: Optional[RopeCell]) -> None:
        if r is not None and not r.is_const:
            self._era_queue.append(("R", r))
            self._bump_live_agents(+1)

    def emit_era_bit(self, b: Optional[BitCell]) -> None:
        if b is not None and not b.is_const:
            self._era_queue.append(("B", b))
            self._bump_live_agents(+1)

    def _note_move_rope(self, r: Optional[RopeCell]) -> None:
        if r is not None and not r.is_const:
            if self.enable_linear_move:
                self.stats.linear_moves += 1
            else:
                # Ablation mode: faithfully emit the redundant Clone+ERA pair avoided by linear move!
                self.retain_rope(r)
                self.emit_era_rope(r)

    def _note_move_bit(self, b: Optional[BitCell]) -> None:
        if b is not None and not b.is_const:
            if self.enable_linear_move:
                self.stats.linear_moves += 1
            else:
                self.retain_bit(b)
                self.emit_era_bit(b)

    def _pass_rope(self, r: RopeCell, move: bool) -> RopeCell:
        """Return an owned handle to `r`: moves in-place if `move`, else retains."""
        if move:
            self._note_move_rope(r)
            return r
        return self.retain_rope(r)

    def _pass_bit(self, b: BitCell, move: bool) -> BitCell:
        """Return an owned handle to `b`: moves in-place if `move`, else retains."""
        if move:
            self._note_move_bit(b)
            return b
        return self.retain_bit(b)

    def _release_ztrie_bits(self, memo: Optional[Dict[int, list]]) -> None:
        if not memo:
            return
        stack: List[list] = list(memo.values())
        while stack:
            nd = stack.pop()
            self.emit_era_bit(nd[1])
            if nd[0] == "L":
                self.emit_era_bit(nd[3])
                self.emit_era_bit(nd[4])
            else:
                zmap: Dict[int, list] = nd[2]
                for ch in zmap.values():
                    stack.append(ch)
                zleaf = nd[3]
                if zleaf is not None:
                    self.emit_era_bit(zleaf[2])
                    self.emit_era_bit(zleaf[3])
        memo.clear()

    def _step_era(self) -> None:
        kind, cell = self._era_queue.popleft()
        self._bump_live_agents(-1)
        self.stats.l1_steps += 1
        self.stats.era_steps += 1
        if cell.is_const:
            return
        assert cell.alive and cell.rc > 0, f"Double-ERA on {kind}{cell.uid} (rc={cell.rc}, alive={cell.alive})"
        cell.rc -= 1
        if cell.rc == 0:
            cell.alive = False
            if kind == "R":
                r: RopeCell = cell
                if r.intern_key is not None and self._rope_dir.get(r.intern_key) is r:
                    del self._rope_dir[r.intern_key]
                self._live_ropes.discard(r)
                self.stats.live_rope_cells -= 1
                self.stats.rope_cells_reclaimed += 1
                self.emit_era_rope(r.left)
                self.emit_era_rope(r.right)
                r.left = None
                r.right = None
                if r.base_pt is not None:
                    self.emit_era_bit(r.base_pt[1])
                    r.base_pt = None
                self._release_ztrie_bits(r.memo_fwd)
                self._release_ztrie_bits(r.memo_rev)
                r.memo_fwd = None
                r.memo_rev = None
            else:
                b: BitCell = cell
                if b.intern_key is not None and self._bit_dir.get(b.intern_key) is b:
                    del self._bit_dir[b.intern_key]
                self._live_bits.discard(b)
                self.stats.live_bit_cells -= 1
                self.stats.bit_cells_reclaimed += 1
                b.eq_overlaps.clear()
                self.emit_era_bit(b.base)
                self.emit_era_bit(b.left)
                self.emit_era_bit(b.right)
                b.base = None
                b.left = None
                b.right = None

    def drain_era(self) -> None:
        while self._era_queue:
            self._step_era()

    def teardown_constants(self) -> None:
        if self.x0_rope is not ID_ROPE:
            self.emit_era_rope(self.x0_rope)
            self.x0_rope = ID_ROPE
        if self.del0_fwd_rope is not ID_ROPE:
            self.emit_era_rope(self.del0_fwd_rope)
            self.del0_fwd_rope = ID_ROPE
        self.drain_era()

    def _bump_live_agents(self, delta: int) -> None:
        self.stats.live_l1_agents += delta
        if self.stats.live_l1_agents > self.stats.max_live_l1_agents:
            self.stats.max_live_l1_agents = self.stats.live_l1_agents

    def _record_live_memo_peak(self) -> None:
        tot = self.stats.live_rope_cells + self.stats.live_bit_cells
        if tot > self.stats.max_live_memo_cells:
            self.stats.max_live_memo_cells = tot

    # -------------------------------------------------------------------------
    # First-Order Active Agent / Continuation Management
    # -------------------------------------------------------------------------

    def _spawn_ready(self, kind: str, data: Any) -> int:
        aid = self._next_agent_id
        self._next_agent_id += 1
        self._agents[aid] = L1Agent(aid, kind, data)
        self._ready_set.add(aid)
        self._ready_fifo.append(aid)
        self._bump_live_agents(+1)
        return aid

    def _spawn_cont(self, kind: str, data: Any) -> int:
        aid = self._next_agent_id
        self._next_agent_id += 1
        self._agents[aid] = L1Agent(aid, kind, data)
        self._bump_live_agents(+1)
        return aid

    def _deliver(self, cont_id: int, val: Any) -> None:
        ag = self._agents[cont_id]
        ag.data = (ag.data, val)
        if cont_id not in self._ready_set:
            self._ready_set.add(cont_id)
            self._ready_fifo.append(cont_id)

    def _pop_agent(self, aid: int) -> L1Agent:
        ag = self._agents.pop(aid)
        self._bump_live_agents(-1)
        return ag

    # -------------------------------------------------------------------------
    # BitCell Constructors (Linear Move-Semantics + `NUM` Payloads)
    # -------------------------------------------------------------------------

    def _alloc_bit(
        self,
        key: Optional[Tuple],
        kind: int,
        length: int,
        depth: int,
        lz: int,
        lo: int,
        tz: int,
        to: int,
        h1: int,
        h2: int,
        val: int = 0,
        base: Optional[BitCell] = None,
        count: int = 0,
        left: Optional[BitCell] = None,
        right: Optional[BitCell] = None,
        own_base: bool = False,
        own_left: bool = False,
        own_right: bool = False,
    ) -> BitCell:
        if key is not None:
            hit = self._bit_dir.get(key)
            if hit is not None and hit.alive:
                if own_base:
                    self.emit_era_bit(base)
                if own_left:
                    self.emit_era_bit(left)
                if own_right:
                    self.emit_era_bit(right)
                return self.retain_bit(hit)
        uid = self._next_bit_uid
        self._next_bit_uid += 1
        if base is not None:
            if own_base:
                self._note_move_bit(base)
            else:
                self.retain_bit(base)
        if left is not None:
            if own_left:
                self._note_move_bit(left)
            else:
                self.retain_bit(left)
        if right is not None:
            if own_right:
                self._note_move_bit(right)
            else:
                self.retain_bit(right)
        nd = BitCell(
            uid, kind, length, depth, lz, lo, tz, to, h1, h2,
            val=val, base=base, count=count, left=left, right=right,
            intern_key=key,
        )
        nd.rc = 1
        self._live_bits.add(nd)
        self.stats.bit_cells_allocated += 1
        self.stats.live_bit_cells += 1
        self._record_live_memo_peak()
        if key is not None:
            self._bit_dir[key] = nd
        return nd

    def mk_bit_lit(self, val: int, length: int) -> BitCell:
        self.stats.l1_steps += 1
        self.stats.bit_op_steps += 1
        if length <= 0:
            return BIT_EMPTY
        if length == 1:
            return BIT_1 if (val & 1) else BIT_0
        val &= (1 << length) - 1
        key = ("L", val, length)
        hit = self._bit_dir.get(key)
        if hit is not None and hit.alive:
            return self.retain_bit(hit)
        lz, lo, tz, to, h1, h2 = _lit_stats(val, length)
        return self._alloc_bit(key, BK_LIT, length, 1, lz, lo, tz, to, h1, h2, val=val)

    def mk_bit_zeros(self, k: int) -> BitCell:
        self.stats.l1_steps += 1
        self.stats.bit_op_steps += 1
        if k <= 0:
            return BIT_EMPTY
        if k == 1:
            return BIT_0
        if k <= _LIT_MAX:
            return self.mk_bit_lit(0, k)
        return self.mk_bit_repeat(BIT_0, k)

    def mk_bit_ones(self, k: int) -> BitCell:
        self.stats.l1_steps += 1
        self.stats.bit_op_steps += 1
        if k <= 0:
            return BIT_EMPTY
        if k == 1:
            return BIT_1
        if k <= _LIT_MAX:
            return self.mk_bit_lit((1 << k) - 1, k)
        return self.mk_bit_repeat(BIT_1, k)

    def mk_bit_repeat(self, base: BitCell, count: int, move: bool = False) -> BitCell:
        """Returns a NEW owned ref to `base^count`. Consumes `base` iff `move=True`."""
        self.stats.l1_steps += 1
        self.stats.bit_op_steps += 1
        if count <= 0 or base is BIT_EMPTY:
            if move:
                self.emit_era_bit(base)
            return BIT_EMPTY
        if count == 1:
            return self._pass_bit(base, move)
        if base.kind == BK_REP:
            assert base.base is not None
            res = self.mk_bit_repeat(base.base, base.count * count)
            if move:
                self.emit_era_bit(base)
            return res
        if base.lead_zeros == base.length:
            tot = base.length * count
            if move:
                self.emit_era_bit(base)
            if tot <= _LIT_MAX:
                return self.mk_bit_lit(0, tot)
            base, count, move = BIT_0, tot, False
        elif base.trail_ones == base.length:
            tot = base.length * count
            if move:
                self.emit_era_bit(base)
            if tot <= _LIT_MAX:
                return self.mk_bit_lit((1 << tot) - 1, tot)
            base, count, move = BIT_1, tot, False
        elif base.kind == BK_LIT and base.length * count <= _LIT_MAX:
            v = 0
            bl, bv = base.length, base.val
            for _ in range(count):
                v = (v << bl) | bv
            if move:
                self.emit_era_bit(base)
            return self.mk_bit_lit(v, bl * count)

        key = ("R", base.uid, count)
        hit = self._bit_dir.get(key)
        if hit is not None and hit.alive:
            if move:
                self.emit_era_bit(base)
            return self.retain_bit(hit)
        bl = base.length
        tot = bl * count
        if base.lead_zeros == bl:
            lz, lo, tz, to = tot, 0, tot, 0
        elif base.trail_ones == bl:
            lz, lo, tz, to = 0, tot, 0, tot
        else:
            lz, lo, tz, to = base.lead_zeros, base.lead_ones, base.trail_zeros, base.trail_ones
        r1 = pow(_B1, bl, _P1)
        r2 = pow(_B2, bl, _P2)
        h1 = (base.h1 * _geom_sum_mod(r1, count, _P1)) % _P1
        h2 = (base.h2 * _geom_sum_mod(r2, count, _P2)) % _P2
        return self._alloc_bit(
            key, BK_REP, tot, base.depth + 1, lz, lo, tz, to, h1, h2,
            base=base, count=count, own_base=move,
        )

    def _mk_bit_cat_raw(self, a: BitCell, b: BitCell, move_a: bool = False, move_b: bool = False) -> BitCell:
        self.stats.l1_steps += 1
        self.stats.bit_op_steps += 1
        key = ("C", a.uid, b.uid)
        hit = self._bit_dir.get(key)
        if hit is not None and hit.alive:
            if move_a:
                self.emit_era_bit(a)
            if move_b:
                self.emit_era_bit(b)
            return self.retain_bit(hit)
        la, lb = a.length, b.length
        dep = (a.depth if a.depth > b.depth else b.depth) + 1
        nlz = la + b.lead_zeros if a.lead_zeros == la else a.lead_zeros
        nlo = la + b.lead_ones if a.lead_ones == la else a.lead_ones
        ntz = lb + a.trail_zeros if b.trail_zeros == lb else b.trail_zeros
        nto = lb + a.trail_ones if b.trail_ones == lb else b.trail_ones
        nh1 = (a.h1 * pow(_B1, lb, _P1) + b.h1) % _P1
        nh2 = (a.h2 * pow(_B2, lb, _P2) + b.h2) % _P2
        return self._alloc_bit(
            key, BK_CAT, la + lb, dep, nlz, nlo, ntz, nto, nh1, nh2,
            left=a, right=b, own_left=move_a, own_right=move_b,
        )

    def bit_cat(self, a: BitCell, b: BitCell, move_a: bool = False, move_b: bool = False) -> BitCell:
        """Returns a NEW owned ref to `a · b`. Linear-moves `a`/`b` when `move_a`/`move_b` is True."""
        self.stats.l1_steps += 1
        self.stats.bit_op_steps += 1
        if a is BIT_EMPTY:
            return self._pass_bit(b, move_b)
        if b is BIT_EMPTY:
            return self._pass_bit(a, move_a)
        if a.lead_zeros == a.length and b.lead_zeros == b.length:
            tot = a.length + b.length
            if move_a:
                self.emit_era_bit(a)
            if move_b:
                self.emit_era_bit(b)
            return self.mk_bit_zeros(tot)
        if a.trail_ones == a.length and b.trail_ones == b.length:
            tot = a.length + b.length
            if move_a:
                self.emit_era_bit(a)
            if move_b:
                self.emit_era_bit(b)
            return self.mk_bit_ones(tot)
        if a.kind == BK_LIT and b.kind == BK_LIT and a.length + b.length <= _LIT_MAX:
            nv = (a.val << b.length) | b.val
            nl = a.length + b.length
            if move_a:
                self.emit_era_bit(a)
            if move_b:
                self.emit_era_bit(b)
            return self.mk_bit_lit(nv, nl)
        if a is b:
            if move_a and move_b:
                self.emit_era_bit(b)
                return self.mk_bit_repeat(a, 2, move=True)
            return self.mk_bit_repeat(a, 2, move=(move_a or move_b))
        if a.kind == BK_REP and b.kind == BK_REP and a.base is b.base:
            assert a.base is not None
            base, cnt = a.base, a.count + b.count
            res = self.mk_bit_repeat(base, cnt)
            if move_a:
                self.emit_era_bit(a)
            if move_b:
                self.emit_era_bit(b)
            return res
        if a.kind == BK_REP and a.base is b:
            cnt = a.count + 1
            res = self.mk_bit_repeat(b, cnt, move=move_b)
            if move_a:
                self.emit_era_bit(a)
            return res
        if b.kind == BK_REP and b.base is a:
            cnt = b.count + 1
            res = self.mk_bit_repeat(a, cnt, move=move_a)
            if move_b:
                self.emit_era_bit(b)
            return res
        if a.kind == BK_LIT and b.kind == BK_CAT:
            bl, br = b.left, b.right
            assert bl is not None and br is not None
            if bl.kind == BK_LIT and a.length + bl.length <= _LIT_MAX:
                merged = self.mk_bit_lit((a.val << bl.length) | bl.val, a.length + bl.length)
                res = self._mk_bit_cat_raw(merged, br, move_a=True, move_b=False)
                if move_a:
                    self.emit_era_bit(a)
                if move_b:
                    self.emit_era_bit(b)
                return res
            if a.lead_zeros == a.length and bl.lead_zeros == bl.length:
                merged = self.mk_bit_zeros(a.length + bl.length)
                res = self._mk_bit_cat_raw(merged, br, move_a=True, move_b=False)
                if move_a:
                    self.emit_era_bit(a)
                if move_b:
                    self.emit_era_bit(b)
                return res
            if a.trail_ones == a.length and bl.trail_ones == bl.length:
                merged = self.mk_bit_ones(a.length + bl.length)
                res = self._mk_bit_cat_raw(merged, br, move_a=True, move_b=False)
                if move_a:
                    self.emit_era_bit(a)
                if move_b:
                    self.emit_era_bit(b)
                return res
        if a.kind == BK_REP and b.kind == BK_CAT:
            bl, br = b.left, b.right
            assert bl is not None and br is not None
            if bl.kind == BK_REP and bl.base is a.base:
                assert a.base is not None
                merged = self.mk_bit_repeat(a.base, a.count + bl.count)
                res = self._mk_bit_cat_raw(merged, br, move_a=True, move_b=False)
                if move_a:
                    self.emit_era_bit(a)
                if move_b:
                    self.emit_era_bit(b)
                return res
            if bl is a.base:
                merged = self.mk_bit_repeat(bl, a.count + 1)
                res = self._mk_bit_cat_raw(merged, br, move_a=True, move_b=False)
                if move_a:
                    self.emit_era_bit(a)
                if move_b:
                    self.emit_era_bit(b)
                return res
        return self._mk_bit_cat_raw(a, b, move_a=move_a, move_b=move_b)

    def bit_drop(self, s: BitCell, k: int, move: bool = False) -> BitCell:
        """Returns a NEW owned ref to `s[k:]`. Consumes `s` iff `move=True`."""
        self.stats.l1_steps += 1
        self.stats.bit_op_steps += 1
        if k <= 0:
            return self._pass_bit(s, move)
        ln = s.length
        if k >= ln:
            assert k == ln, f"bit_drop({k}) > {ln}"
            if move:
                self.emit_era_bit(s)
            return BIT_EMPTY
        if s.lead_zeros == ln:
            if move:
                self.emit_era_bit(s)
            return self.mk_bit_zeros(ln - k)
        if s.trail_ones == ln:
            if move:
                self.emit_era_bit(s)
            return self.mk_bit_ones(ln - k)
        if s.kind == BK_LIT:
            rem_len = ln - k
            val = s.val & ((1 << rem_len) - 1)
            if move:
                self.emit_era_bit(s)
            return self.mk_bit_lit(val, rem_len)
        if s.kind == BK_REP:
            assert s.base is not None
            bl = s.base.length
            full_drop, rem_drop = divmod(k, bl)
            rem_cnt = s.count - full_drop
            if rem_drop == 0:
                res = self.mk_bit_repeat(s.base, rem_cnt)
                if move:
                    self.emit_era_bit(s)
                return res
            head = self.bit_drop(s.base, rem_drop)
            if rem_cnt == 1:
                if move:
                    self.emit_era_bit(s)
                return head
            tail = self.mk_bit_repeat(s.base, rem_cnt - 1)
            res = self.bit_cat(head, tail, move_a=True, move_b=True)
            if move:
                self.emit_era_bit(s)
            return res
        assert s.left is not None and s.right is not None
        ll = s.left.length
        if k < ll:
            dl = self.bit_drop(s.left, k)
            res = self.bit_cat(dl, s.right, move_a=True, move_b=False)
            if move:
                self.emit_era_bit(s)
            return res
        if k == ll:
            res = self.retain_bit(s.right)
            if move:
                self.emit_era_bit(s)
            return res
        res = self.bit_drop(s.right, k - ll)
        if move:
            self.emit_era_bit(s)
        return res

    def bit_take(self, s: BitCell, k: int, move: bool = False) -> BitCell:
        """Returns a NEW owned ref to `s[:k]`. Consumes `s` iff `move=True`."""
        self.stats.l1_steps += 1
        self.stats.bit_op_steps += 1
        if k <= 0:
            if move:
                self.emit_era_bit(s)
            return BIT_EMPTY
        ln = s.length
        if k >= ln:
            return self._pass_bit(s, move)
        if k <= s.lead_zeros:
            if move:
                self.emit_era_bit(s)
            return self.mk_bit_zeros(k)
        if s.trail_ones == ln:
            if move:
                self.emit_era_bit(s)
            return self.mk_bit_ones(k)
        if s.kind == BK_LIT:
            val = s.val >> (ln - k)
            if move:
                self.emit_era_bit(s)
            return self.mk_bit_lit(val, k)
        if s.kind == BK_REP:
            assert s.base is not None
            bl = s.base.length
            full_take, rem_take = divmod(k, bl)
            if rem_take == 0:
                res = self.mk_bit_repeat(s.base, full_take)
                if move:
                    self.emit_era_bit(s)
                return res
            tail = self.bit_take(s.base, rem_take)
            if full_take == 0:
                if move:
                    self.emit_era_bit(s)
                return tail
            head = self.mk_bit_repeat(s.base, full_take)
            res = self.bit_cat(head, tail, move_a=True, move_b=True)
            if move:
                self.emit_era_bit(s)
            return res
        assert s.left is not None and s.right is not None
        ll = s.left.length
        if k < ll:
            res = self.bit_take(s.left, k)
            if move:
                self.emit_era_bit(s)
            return res
        if k == ll:
            res = self.retain_bit(s.left)
            if move:
                self.emit_era_bit(s)
            return res
        tr = self.bit_take(s.right, k - ll)
        res = self.bit_cat(s.left, tr, move_a=False, move_b=True)
        if move:
            self.emit_era_bit(s)
        return res

    def bit_strip_ones(self, s: BitCell, move: bool = False) -> BitCell:
        """Returns a NEW owned ref with trailing 1s stripped. Consumes `s` iff `move=True`."""
        if s.trail_ones == 0:
            return self._pass_bit(s, move)
        return self.bit_take(s, s.length - s.trail_ones, move=move)

    def bit_get_range60(self, nd: BitCell, start: int, length: int) -> int:
        """Extract exact packed `length <= 60` bits from `nd[start : start + length]` with ZERO allocations."""
        self.stats.l1_steps += 1
        self.stats.bit_op_steps += 1
        if length == 0 or nd.lead_zeros == nd.length:
            return 0
        if nd.trail_ones == nd.length:
            return (1 << length) - 1
        if nd.kind == BK_LIT:
            shift = nd.length - (start + length)
            return (nd.val >> shift) & ((1 << length) - 1)
        if nd.kind == BK_REP:
            assert nd.base is not None
            bl = nd.base.length
            acc = 0
            pos = start
            rem = length
            while rem > 0:
                in_b = pos % bl
                take_n = min(rem, bl - in_b)
                chunk = self.bit_get_range60(nd.base, in_b, take_n)
                acc = (acc << take_n) | chunk
                pos += take_n
                rem -= take_n
            return acc
        assert nd.left is not None and nd.right is not None
        ll = nd.left.length
        if start + length <= ll:
            return self.bit_get_range60(nd.left, start, length)
        if start >= ll:
            return self.bit_get_range60(nd.right, start - ll, length)
        left_n = ll - start
        right_n = length - left_n
        vl = self.bit_get_range60(nd.left, start, left_n)
        vr = self.bit_get_range60(nd.right, 0, right_n)
        return (vl << right_n) | vr

    # -------------------------------------------------------------------------
    # Zero-Slicing Cursor Bit-Run Queries (ZERO Allocations, Every Step Counted!)
    # -------------------------------------------------------------------------

    def bit_lead_zeros_at(self, nd: BitCell, pos: int, lim: int = INF) -> int:
        """Count consecutive leading `0` bits in `nd[pos : pos + lim]` with ZERO allocations."""
        self.stats.l1_steps += 1
        self.stats.bit_op_steps += 1
        avail = nd.length - pos
        rem = avail if avail < lim else lim
        if rem <= 0:
            return 0
        if pos == 0:
            return rem if rem <= nd.lead_zeros else nd.lead_zeros
        if nd.lead_zeros == nd.length:
            return rem
        if nd.trail_ones == nd.length:
            return 0
        if nd.kind == BK_LIT:
            v = (nd.val >> (nd.length - pos - rem)) & ((1 << rem) - 1)
            return rem if v == 0 else rem - v.bit_length()
        if nd.kind == BK_REP:
            assert nd.base is not None
            bl = nd.base.length
            in_b = pos % bl
            take1 = bl - in_b
            if rem <= take1:
                return self.bit_lead_zeros_at(nd.base, in_b, rem)
            z1 = self.bit_lead_zeros_at(nd.base, in_b, take1)
            if z1 < take1:
                return z1
            if nd.base.lead_zeros == bl:
                return rem
            rest = rem - z1
            bz = nd.base.lead_zeros
            return z1 + (rest if rest < bz else bz)
        assert nd.left is not None and nd.right is not None
        ll = nd.left.length
        if pos >= ll:
            return self.bit_lead_zeros_at(nd.right, pos - ll, rem)
        left_avail = ll - pos
        if rem <= left_avail:
            return self.bit_lead_zeros_at(nd.left, pos, rem)
        zl = self.bit_lead_zeros_at(nd.left, pos, left_avail)
        if zl < left_avail:
            return zl
        rest = rem - zl
        rz = nd.right.lead_zeros
        return zl + (rest if rest < rz else rz)

    def bit_lead_ones_at(self, nd: BitCell, pos: int, lim: int = INF) -> int:
        """Count consecutive leading `1` bits in `nd[pos : pos + lim]` with ZERO allocations."""
        self.stats.l1_steps += 1
        self.stats.bit_op_steps += 1
        avail = nd.length - pos
        rem = avail if avail < lim else lim
        if rem <= 0:
            return 0
        if pos == 0:
            return rem if rem <= nd.lead_ones else nd.lead_ones
        if nd.trail_ones == nd.length:
            return rem
        if nd.lead_zeros == nd.length:
            return 0
        if nd.kind == BK_LIT:
            mask = (1 << rem) - 1
            v = ((nd.val >> (nd.length - pos - rem)) & mask) ^ mask
            return rem if v == 0 else rem - v.bit_length()
        if nd.kind == BK_REP:
            assert nd.base is not None
            bl = nd.base.length
            in_b = pos % bl
            take1 = bl - in_b
            if rem <= take1:
                return self.bit_lead_ones_at(nd.base, in_b, rem)
            o1 = self.bit_lead_ones_at(nd.base, in_b, take1)
            if o1 < take1:
                return o1
            if nd.base.lead_ones == bl:
                return rem
            rest = rem - o1
            bo = nd.base.lead_ones
            return o1 + (rest if rest < bo else bo)
        assert nd.left is not None and nd.right is not None
        ll = nd.left.length
        if pos >= ll:
            return self.bit_lead_ones_at(nd.right, pos - ll, rem)
        left_avail = ll - pos
        if rem <= left_avail:
            return self.bit_lead_ones_at(nd.left, pos, rem)
        ol = self.bit_lead_ones_at(nd.left, pos, left_avail)
        if ol < left_avail:
            return ol
        rest = rem - ol
        ro = nd.right.lead_ones
        return ol + (rest if rest < ro else ro)

    def bit_trail_zeros_at(self, nd: BitCell, end_pos: int) -> int:
        """Count trailing `0` bits of `nd[:end_pos]` with ZERO allocations."""
        self.stats.l1_steps += 1
        self.stats.bit_op_steps += 1
        if end_pos <= 0:
            return 0
        if end_pos >= nd.length:
            return nd.trail_zeros
        if nd.lead_zeros == nd.length:
            return end_pos
        if nd.trail_ones == nd.length:
            return 0
        if nd.kind == BK_LIT:
            v = nd.val >> (nd.length - end_pos)
            return end_pos if v == 0 else (v & -v).bit_length() - 1
        if nd.kind == BK_REP:
            assert nd.base is not None
            bl = nd.base.length
            in_b = end_pos % bl
            if in_b == 0:
                if nd.base.lead_zeros == bl:
                    return end_pos
                return nd.base.trail_zeros
            z1 = self.bit_trail_zeros_at(nd.base, in_b)
            if z1 < in_b or end_pos == in_b:
                return z1
            if nd.base.lead_zeros == bl:
                return end_pos
            return z1 + nd.base.trail_zeros
        assert nd.left is not None and nd.right is not None
        ll = nd.left.length
        if end_pos <= ll:
            return self.bit_trail_zeros_at(nd.left, end_pos)
        right_len = end_pos - ll
        zr = self.bit_trail_zeros_at(nd.right, right_len)
        if zr < right_len:
            return zr
        return zr + nd.left.trail_zeros

    def bit_from_str(self, s: str) -> BitCell:
        if not s:
            return BIT_EMPTY
        acc: BitCell = BIT_EMPTY
        i, n = 0, len(s)
        while i < n:
            chunk = s[i : i + _LIT_MAX]
            lit = self.mk_bit_lit(int(chunk, 2), len(chunk))
            acc = self.bit_cat(acc, lit, move_a=True, move_b=True)
            i += _LIT_MAX
        return acc

    def bit_to_str(self, nd: BitCell, max_len: int = 100_000) -> str:
        if nd.length > max_len:
            raise ValueError(f"BitCell length {nd.length} exceeds bit_to_str max_len={max_len}")
        out: List[str] = []
        stk: List[BitCell] = [nd]
        while stk:
            cur = stk.pop()
            if cur.kind == BK_EMPTY:
                continue
            if cur.kind == BK_LIT:
                out.append(format(cur.val, f"0{cur.length}b"))
            elif cur.kind == BK_REP:
                assert cur.base is not None
                out.append(self.bit_to_str(cur.base) * cur.count)
            else:
                assert cur.left is not None and cur.right is not None
                stk.append(cur.right)
                stk.append(cur.left)
        return "".join(out)

    # -------------------------------------------------------------------------
    # Zero-Slicing Right-Buffer `Transport(L, X, Y, R)` & `TransportLCP`
    # -------------------------------------------------------------------------

    def _transport_range_sync(self, a: BitCell, oa: int, b: BitCell, ob: int, lim: int) -> bool:
        """Exact deterministic zero-slicing equality of `a[oa : oa + lim]` and `b[ob : ob + lim]`.
        Represents Right-Buffer `Transport(L, X, Y, R)` with ZERO `BitCell` allocations!
        """
        self.stats.l1_steps += 1
        self.stats.transport_steps += 1
        if lim <= 0:
            return True
        if oa == ob and a is b:
            return True
        la, lb = a.length, b.length
        if oa == 0 and ob == 0 and lim == la and lim == lb:
            if a.h1 != b.h1 or a.h2 != b.h2 or a.lead_zeros != b.lead_zeros or a.trail_ones != b.trail_ones:
                self.stats.transport_hash_rejects += 1
                return False
        if a.lead_zeros == la and b.lead_zeros == lb:
            return True
        if a.trail_ones == la and b.trail_ones == lb:
            return True
        if a.lead_zeros == la:
            return self.bit_lead_zeros_at(b, ob, lim) == lim
        if b.lead_zeros == lb:
            return self.bit_lead_zeros_at(a, oa, lim) == lim
        if a.trail_ones == la:
            return self.bit_lead_ones_at(b, ob, lim) == lim
        if b.trail_ones == lb:
            return self.bit_lead_ones_at(a, oa, lim) == lim
        if lim <= _LIT_MAX:
            self.stats.transport_leaf_checks += 1
            if a.kind == BK_LIT:
                va = (a.val >> (la - oa - lim)) & ((1 << lim) - 1)
            else:
                va = self.bit_get_range60(a, oa, lim)
            if b.kind == BK_LIT:
                vb = (b.val >> (lb - ob - lim)) & ((1 << lim) - 1)
            else:
                vb = self.bit_get_range60(b, ob, lim)
            return va == vb

        off = oa - ob
        host, other_uid, coff = (b, a.uid, -off) if b.uid >= a.uid else (a, b.uid, off)
        ckey = (other_uid, coff)
        if ckey in host.eq_overlaps:
            self.stats.transport_cache_hits += 1
            return True

        # Snap inside BK_CAT / BK_REP without splitting whenever range stays inside one child!
        if a.kind == BK_CAT:
            assert a.left is not None and a.right is not None
            ll = a.left.length
            if oa >= ll:
                return self._transport_range_sync(a.right, oa - ll, b, ob, lim)
            if oa + lim <= ll:
                return self._transport_range_sync(a.left, oa, b, ob, lim)
        if b.kind == BK_CAT:
            assert b.left is not None and b.right is not None
            ll = b.left.length
            if ob >= ll:
                return self._transport_range_sync(a, oa, b.right, ob - ll, lim)
            if ob + lim <= ll:
                return self._transport_range_sync(a, oa, b.left, ob, lim)
        if a.kind == BK_REP:
            assert a.base is not None
            pa = a.base.length
            in_a = oa % pa
            if in_a + lim <= pa:
                return self._transport_range_sync(a.base, in_a, b, ob, lim)
        if b.kind == BK_REP:
            assert b.base is not None
            pb = b.base.length
            in_b = ob % pb
            if in_b + lim <= pb:
                return self._transport_range_sync(a, oa, b.base, in_b, lim)

        # Fine-Wilf / Conjugate Power Rule for `BK_REP` vs `BK_REP` (ZERO allocations!)
        if a.kind == BK_REP and b.kind == BK_REP:
            assert a.base is not None and b.base is not None
            pa, pb = a.base.length, b.base.length
            if pa == pb:
                if (oa % pa) == (ob % pa) and a.base is b.base:
                    ok = True
                else:
                    check = lim if lim < pa else pa
                    ok = self._transport_rep_window_eq(a, oa, b, ob, check, pa, pb)
            else:
                fw = pa + pb - math.gcd(pa, pb)
                check = lim if lim < fw else fw
                ok = self._transport_rep_window_eq(a, oa, b, ob, check, pa, pb)
            if ok:
                if lim > (pa if pa == pb else pa + pb - math.gcd(pa, pb)):
                    self.stats.transport_conj_hits += 1
                ov_lo = 0 if off <= 0 else off
                ov_hi = la if la <= off + lb else off + lb
                if oa == ov_lo and oa + lim == ov_hi:
                    host.eq_overlaps.add(ckey)
            return ok

        expand_a = (a.kind == BK_CAT) and (b.kind != BK_CAT or la >= lb)
        if expand_a:
            assert a.left is not None and a.right is not None
            left_lim = a.left.length - oa
            ok = (
                self._transport_range_sync(a.left, oa, b, ob, left_lim)
                and self._transport_range_sync(a.right, 0, b, ob + left_lim, lim - left_lim)
            )
        elif b.kind == BK_CAT:
            assert b.left is not None and b.right is not None
            left_lim = b.left.length - ob
            ok = (
                self._transport_range_sync(a, oa, b.left, ob, left_lim)
                and self._transport_range_sync(a, oa + left_lim, b.right, 0, lim - left_lim)
            )
        else:
            ok = False

        if ok:
            ov_lo = 0 if off <= 0 else off
            ov_hi = la if la <= off + lb else off + lb
            if oa == ov_lo and oa + lim == ov_hi:
                host.eq_overlaps.add(ckey)
        return ok

    def _transport_rep_window_eq(
        self, a: BitCell, oa: int, b: BitCell, ob: int, check: int, pa: int, pb: int,
    ) -> bool:
        """Compare `check < 2 * max(pa, pb)` bits of two `BK_REP`s by stepping <= 3 slices of the larger period."""
        if pb >= pa:
            assert b.base is not None
            pos = 0
            while pos < check:
                in_b = (ob + pos) % pb
                take = pb - in_b
                if check - pos < take:
                    take = check - pos
                if not self._transport_range_sync(a, oa + pos, b.base, in_b, take):
                    return False
                pos += take
            return True
        assert a.base is not None
        pos = 0
        while pos < check:
            in_a = (oa + pos) % pa
            take = pa - in_a
            if check - pos < take:
                take = check - pos
            if not self._transport_range_sync(a.base, in_a, b, ob + pos, take):
                return False
            pos += take
        return True

    def transport_lcp_sync(self, a: BitCell, oa: int, b: BitCell, ob: int, lim: int) -> int:
        """Single-pass Zero-Slicing `TransportLCP` on `a[oa : oa + lim]` vs `b[ob : ob + lim]`.

        - ZERO `bit_take` calls, ZERO `BitCell` allocations, ZERO `ERA` steps!
        - Shares monotonic `eq_overlaps` cache with `Transport`.
        - Uses Fine-Wilf periodic jumping for `BK_REP` vs `BK_REP` (at most 3 base slices even at 2^60!).
        - Strictly well-founded termination on `a.depth + b.depth`.
        """
        self.stats.l1_steps += 1
        self.stats.transport_steps += 1
        self.stats.transport_lcp_steps += 1
        if lim <= 0:
            return 0
        if a is b and oa == ob:
            return lim
        la, lb = a.length, b.length
        if a.lead_zeros == la:
            return self.bit_lead_zeros_at(b, ob, lim)
        if b.lead_zeros == lb:
            return self.bit_lead_zeros_at(a, oa, lim)
        if a.trail_ones == la:
            return self.bit_lead_ones_at(b, ob, lim)
        if b.trail_ones == lb:
            return self.bit_lead_ones_at(a, oa, lim)
        if oa == 0 and ob == 0:
            if a.lead_zeros != b.lead_zeros:
                m = a.lead_zeros if a.lead_zeros < b.lead_zeros else b.lead_zeros
                return lim if m >= lim else m
            if a.lead_ones != b.lead_ones:
                m = a.lead_ones if a.lead_ones < b.lead_ones else b.lead_ones
                return lim if m >= lim else m
        if lim <= _LIT_MAX:
            self.stats.transport_leaf_checks += 1
            if a.kind == BK_LIT:
                va = (a.val >> (la - oa - lim)) & ((1 << lim) - 1)
            else:
                va = self.bit_get_range60(a, oa, lim)
            if b.kind == BK_LIT:
                vb = (b.val >> (lb - ob - lim)) & ((1 << lim) - 1)
            else:
                vb = self.bit_get_range60(b, ob, lim)
            diff = va ^ vb
            return lim if diff == 0 else lim - diff.bit_length()

        off = oa - ob
        host, other_uid, coff = (b, a.uid, -off) if b.uid >= a.uid else (a, b.uid, off)
        ckey = (other_uid, coff)
        if ckey in host.eq_overlaps:
            self.stats.transport_cache_hits += 1
            return lim

        # Snap inside BK_CAT / BK_REP whenever sub-range stays within one child!
        if a.kind == BK_CAT:
            assert a.left is not None and a.right is not None
            ll = a.left.length
            if oa >= ll:
                return self.transport_lcp_sync(a.right, oa - ll, b, ob, lim)
            if oa + lim <= ll:
                return self.transport_lcp_sync(a.left, oa, b, ob, lim)
        if b.kind == BK_CAT:
            assert b.left is not None and b.right is not None
            ll = b.left.length
            if ob >= ll:
                return self.transport_lcp_sync(a, oa, b.right, ob - ll, lim)
            if ob + lim <= ll:
                return self.transport_lcp_sync(a, oa, b.left, ob, lim)
        if a.kind == BK_REP:
            assert a.base is not None
            pa = a.base.length
            in_a = oa % pa
            if in_a + lim <= pa:
                return self.transport_lcp_sync(a.base, in_a, b, ob, lim)
        if b.kind == BK_REP:
            assert b.base is not None
            pb = b.base.length
            in_b = ob % pb
            if in_b + lim <= pb:
                return self.transport_lcp_sync(a, oa, b.base, in_b, lim)

        # Case 1: Both `BK_REP` -> Fine-Wilf periodic jump (<= 3 slices of larger period!)
        if a.kind == BK_REP and b.kind == BK_REP:
            assert a.base is not None and b.base is not None
            pa, pb = a.base.length, b.base.length
            if pa == pb and (oa % pa) == (ob % pa) and a.base is b.base:
                res = lim
            else:
                fw = pa if pa == pb else (pa + pb - math.gcd(pa, pb))
                check = lim if lim < fw else fw
                matched = 0
                if pb >= pa:
                    while matched < check:
                        in_b = (ob + matched) % pb
                        take = pb - in_b
                        if check - matched < take:
                            take = check - matched
                        got = self.transport_lcp_sync(a, oa + matched, b.base, in_b, take)
                        matched += got
                        if got < take:
                            return matched
                else:
                    while matched < check:
                        in_a = (oa + matched) % pa
                        take = pa - in_a
                        if check - matched < take:
                            take = check - matched
                        got = self.transport_lcp_sync(a.base, in_a, b, ob + matched, take)
                        matched += got
                        if got < take:
                            return matched
                if lim > fw:
                    self.stats.transport_conj_hits += 1
                res = lim
            ov_lo = 0 if off <= 0 else off
            ov_hi = la if la <= off + lb else off + lb
            if res == lim and oa == ov_lo and oa + lim == ov_hi:
                host.eq_overlaps.add(ckey)
            return res

        # Case 2: Split the larger `BK_CAT`
        expand_a = (a.kind == BK_CAT) and (b.kind != BK_CAT or la >= lb)
        if expand_a:
            assert a.left is not None and a.right is not None
            left_lim = a.left.length - oa
            l1 = self.transport_lcp_sync(a.left, oa, b, ob, left_lim)
            if l1 < left_lim:
                return l1
            l2 = self.transport_lcp_sync(a.right, 0, b, ob + left_lim, lim - left_lim)
            res = left_lim + l2
        else:
            assert b.kind == BK_CAT and b.left is not None and b.right is not None
            left_lim = b.left.length - ob
            l1 = self.transport_lcp_sync(a, oa, b.left, ob, left_lim)
            if l1 < left_lim:
                return l1
            l2 = self.transport_lcp_sync(a, oa + left_lim, b.right, 0, lim - left_lim)
            res = left_lim + l2

        if res == lim:
            ov_lo = 0 if off <= 0 else off
            ov_hi = la if la <= off + lb else off + lb
            if oa == ov_lo and oa + lim == ov_hi:
                host.eq_overlaps.add(ckey)
        return res

    def bit_eq_sync(self, a: BitCell, b: BitCell) -> bool:
        if a is b:
            return True
        if a.length != b.length:
            return False
        return self._transport_range_sync(a, 0, b, 0, a.length)

    def bit_is_prefix_sync(self, pref: BitCell, full: BitCell) -> bool:
        if pref is BIT_EMPTY:
            return True
        if pref.length > full.length:
            return False
        return self._transport_range_sync(pref, 0, full, 0, pref.length)

    def bit_count_prefix_repeats_sync(self, s: BitCell, unit: BitCell, max_count: int) -> int:
        """Count max `m <= max_count` s.t. `unit^m` is a prefix of `s` using ZERO-allocation self-shifted LCP!"""
        self.stats.l1_steps += 1
        self.stats.bit_op_steps += 1
        if max_count <= 0 or unit is BIT_EMPTY or s.length < unit.length:
            return 0
        ul = unit.length
        if unit.lead_zeros == ul:
            return min(max_count, s.lead_zeros // ul)
        if unit.lead_ones == ul:
            return min(max_count, s.lead_ones // ul)
        if not self._transport_range_sync(unit, 0, s, 0, ul):
            return 0
        limit = min(max_count, s.length // ul)
        if limit == 1:
            return 1
        # Exact self-shifted LCP identity: since s[:ul] == unit,
        # s[:m*ul] == unit^m iff LCP(s[0:], s[ul:], (limit - 1)*ul) >= (m - 1)*ul!
        lcp = self.transport_lcp_sync(s, 0, s, ul, (limit - 1) * ul)
        return 1 + (lcp // ul)

    # -------------------------------------------------------------------------
    # RopeCell Constructors (Thompson Forward Shift + Seam Peeling + Linear Move!)
    # -------------------------------------------------------------------------

    @staticmethod
    def _bshifts_interact(b1: Tuple[int, int, bool, int], b2: Tuple[int, int, bool, int]) -> bool:
        """True iff adjacent BShifts `b1 · b2` merge, cancel, or canonically Thompson-shift
        into strictly increasing index order (`m_left < m_right`)."""
        m1, k1, tb1 = b1[0], b1[1], b1[2]
        m2, k2, tb2 = b2[0], b2[1], b2[2]
        if m1 == m2:
            return True
        # T1 (F·F): x_{m1}^{k1} · x_{m2}^{k2} -> x_{m2}^{k2} · x_{m1+k2}^{k1} (m1 > m2)
        if (not tb1) and (not tb2) and m1 > m2:
            return True
        # T2 (T·T — Thompson Forward Shift): x_{m1}^{-k1} · x_{m2}^{-k2} -> x_{m2}^{-k2} · x_{m1-k2}^{-k1} (m1 >= m2+k2+1)
        if tb1 and tb2 and m1 >= m2 + k2 + 1:
            return True
        # T3 (F·T): x_{m1}^{k1} · x_{m2}^{-k2} -> x_{m2}^{-k2} · x_{m1-k2}^{k1} (m1 >= m2+k2+1)
        if (not tb1) and tb2 and m1 >= m2 + k2 + 1:
            return True
        # T4' (T·F — Dual Thompson Shift): x_{m1}^{-k1} · x_{m2}^{k2} -> x_{m2}^{k2} · x_{m1+k2}^{-k1} (m1 >= m2+1)
        if tb1 and (not tb2) and m1 >= m2 + 1:
            return True
        return False

    def _alloc_rope(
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
        left: Optional[RopeCell] = None,
        right: Optional[RopeCell] = None,
        l_bs: Optional[Tuple[int, int, bool, int]] = None,
        r_bs: Optional[Tuple[int, int, bool, int]] = None,
        own_left: bool = False,
        own_right: bool = False,
    ) -> RopeCell:
        hit = self._rope_dir.get(key)
        if hit is not None and hit.alive:
            if own_left:
                self.emit_era_rope(left)
            if own_right:
                self.emit_era_rope(right)
            return self.retain_rope(hit)
        uid = self._next_rope_uid
        self._next_rope_uid += 1
        if left is not None:
            if own_left:
                self._note_move_rope(left)
            else:
                self.retain_rope(left)
        if right is not None:
            if own_right:
                self._note_move_rope(right)
            else:
                self.retain_rope(right)
        nd = RopeCell(
            uid, kind, lo, ts, sh, depth, unf,
            m=m, k=k, towards_b=towards_b, exp=exp, left=left, right=right,
            l_bs=l_bs, r_bs=r_bs,
            intern_key=key,
        )
        nd.rc = 1
        self._live_ropes.add(nd)
        self.stats.rope_cells_allocated += 1
        self.stats.live_rope_cells += 1
        self._record_live_memo_peak()
        self._rope_dir[key] = nd
        return nd

    def mk_bshift(self, m: int, k: int, towards_b: bool) -> RopeCell:
        self.stats.l1_steps += 1
        self.stats.ctor_steps += 1
        if k <= 0:
            return ID_ROPE
        ts, sh = (m + k + 1, -k) if towards_b else (m + 1, k)
        bs = (m, k, towards_b, 0)
        return self._alloc_rope(
            ("b", m, k, towards_b), "bshift", m, ts, sh, 1, 1,
            m=m, k=k, towards_b=towards_b, l_bs=bs, r_bs=bs,
        )

    def mk_pow(self, base: RopeCell, exp: int, move: bool = False) -> RopeCell:
        """Returns a NEW owned ref to `base^exp`. Consumes `base` iff `move=True`."""
        self.stats.l1_steps += 1
        self.stats.ctor_steps += 1
        if exp == 0 or base is ID_ROPE:
            if move:
                self.emit_era_rope(base)
            return ID_ROPE
        if exp < 0:
            rb = self.mk_rev(base, move=move)
            return self.mk_pow(rb, -exp, move=True)
        if exp == 1:
            return self._pass_rope(base, move)
        if base.kind == "bshift":
            bm, bk, btb = base.m, base.k * exp, base.towards_b
            if move:
                self.emit_era_rope(base)
            return self.mk_bshift(bm, bk, btb)
        if base.kind == "pow":
            assert base.left is not None
            res = self.mk_pow(base.left, base.exp * exp)
            if move:
                self.emit_era_rope(base)
            return res
        if base.kind == "rev":
            assert base.left is not None
            pw = self.mk_pow(base.left, exp)
            if move:
                self.emit_era_rope(base)
            return self.mk_rev(pw, move=True)
        if base.kind == "lift":
            assert base.left is not None
            dm = base.m
            pw = self.mk_pow(base.left, exp)
            if move:
                self.emit_era_rope(base)
            return self.mk_lift(pw, dm, move=True)
        sh = base.sh * exp
        ts = base.ts if base.sh >= 0 else base.ts + (exp - 1) * (-base.sh)
        unf = min(base.unfolded_len * exp, _UNF_CAP)
        if exp > self.stats.max_pow_exp:
            self.stats.max_pow_exp = exp
        self.stats.pow_nodes_created += 1
        return self._alloc_rope(
            ("p", base.uid, exp), "pow", base.lo, ts, sh, base.depth + 1, unf,
            exp=exp, left=base, own_left=move,
        )

    def mk_lift(self, r: RopeCell, d: int = 1, move: bool = False) -> RopeCell:
        """Returns a NEW owned ref to `lift(r, d)`. Consumes `r` iff `move=True`."""
        if r is ID_ROPE or d <= 0:
            return self._pass_rope(r, move)
        self.stats.l1_steps += 1
        self.stats.ctor_steps += 1
        if r.kind == "bshift":
            m, k, tb = r.m + d, r.k, r.towards_b
            if move:
                self.emit_era_rope(r)
            return self.mk_bshift(m, k, tb)
        # O(1) 2-BShift `Cat` push-down (essential for `Omega` staircase collapse!)
        if (
            self.enable_thompson_shift
            and r.kind == "cat"
            and r.left is not None
            and r.right is not None
            and r.left.kind == "bshift"
            and r.right.kind == "bshift"
        ):
            b1 = self.mk_bshift(r.left.m + d, r.left.k, r.left.towards_b)
            b2 = self.mk_bshift(r.right.m + d, r.right.k, r.right.towards_b)
            if move:
                self.emit_era_rope(r)
            return self.mk_cat(b1, b2, move_a=True, move_b=True)
        if r.kind == "lift":
            assert r.left is not None
            d2, ch = d + r.m, r.left
            res = self.mk_lift(ch, d2)
            if move:
                self.emit_era_rope(r)
            return res
        # Propagate boundary BShift summary through peelable `lift(cat)` / `lift(rev(cat))`
        l_bs = r_bs = None
        if self.enable_thompson_shift and (r.kind == "cat" or (r.kind == "rev" and r.left is not None and r.left.kind == "cat")):
            if r.l_bs is not None:
                l_bs = (r.l_bs[0] + d, r.l_bs[1], r.l_bs[2], r.l_bs[3])
            if r.r_bs is not None:
                r_bs = (r.r_bs[0] + d, r.r_bs[1], r.r_bs[2], r.r_bs[3])
        return self._alloc_rope(
            ("l", r.uid, d), "lift", r.lo + d, r.ts + d, r.sh, r.depth + 1, r.unfolded_len,
            m=d, left=r, l_bs=l_bs, r_bs=r_bs, own_left=move,
        )

    def mk_rev(self, r: RopeCell, move: bool = False) -> RopeCell:
        """Returns a NEW owned ref to `rev(r)` (strictly acyclic!). Consumes `r` iff `move=True`."""
        if r is ID_ROPE:
            return ID_ROPE
        self.stats.l1_steps += 1
        self.stats.ctor_steps += 1
        if r.kind == "rev":
            assert r.left is not None
            res = self.retain_rope(r.left)
            if move:
                self.emit_era_rope(r)
            return res
        if r.kind == "bshift":
            m, k, tb = r.m, r.k, not r.towards_b
            if move:
                self.emit_era_rope(r)
            return self.mk_bshift(m, k, tb)
        # O(1) 2-BShift `Cat` push-down (essential for `Omega` staircase collapse!)
        if (
            self.enable_thompson_shift
            and r.kind == "cat"
            and r.left is not None
            and r.right is not None
            and r.left.kind == "bshift"
            and r.right.kind == "bshift"
        ):
            b1 = self.mk_bshift(r.right.m, r.right.k, not r.right.towards_b)
            b2 = self.mk_bshift(r.left.m, r.left.k, not r.left.towards_b)
            if move:
                self.emit_era_rope(r)
            return self.mk_cat(b1, b2, move_a=True, move_b=True)
        if r.kind == "lift":
            assert r.left is not None
            dm = r.m
            rl = self.mk_rev(r.left)
            if move:
                self.emit_era_rope(r)
            return self.mk_lift(rl, dm, move=True)
        l_bs = r_bs = None
        if self.enable_thompson_shift and r.kind == "cat":
            if r.r_bs is not None:
                l_bs = (r.r_bs[0], r.r_bs[1], not r.r_bs[2], r.r_bs[3])
            if r.l_bs is not None:
                r_bs = (r.l_bs[0], r.l_bs[1], not r.l_bs[2], r.l_bs[3])
        return self._alloc_rope(
            ("r", r.uid), "rev", r.lo, r.ts + r.sh, -r.sh, r.depth + 1, r.unfolded_len,
            left=r, l_bs=l_bs, r_bs=r_bs, own_left=move,
        )

    def _is_mirror(self, a: RopeCell, b: RopeCell) -> bool:
        if a is ID_ROPE or b is ID_ROPE:
            return False
        while a.kind == "lift" and b.kind == "lift" and a.m == b.m:
            assert a.left is not None and b.left is not None
            a, b = a.left, b.left
        if (a.kind == "rev" and a.left is b) or (b.kind == "rev" and b.left is a):
            return True
        if a.kind == "bshift" and b.kind == "bshift" and a.towards_b != b.towards_b and a.m == b.m and a.k == b.k:
            return True
        if a.kind == "pow" and b.kind == "pow" and a.exp == b.exp:
            assert a.left is not None and b.left is not None
            return self._is_mirror(a.left, b.left)
        return False

    def _mk_cat_raw(
        self, a: RopeCell, b: RopeCell, move_a: bool = False, move_b: bool = False
    ) -> RopeCell:
        self.stats.l1_steps += 1
        self.stats.ctor_steps += 1
        if a is ID_ROPE:
            return self._pass_rope(b, move_b)
        if b is ID_ROPE:
            return self._pass_rope(a, move_a)
        dep = (a.depth if a.depth > b.depth else b.depth) + 1
        unf = min(a.unfolded_len + b.unfolded_len, _UNF_CAP)
        l_bs = None
        if a.l_bs is not None and a.l_bs[3] + 1 <= _BS_SEAM_MAX_DIST:
            l_bs = (a.l_bs[0], a.l_bs[1], a.l_bs[2], a.l_bs[3] + 1)
        r_bs = None
        if b.r_bs is not None and b.r_bs[3] + 1 <= _BS_SEAM_MAX_DIST:
            r_bs = (b.r_bs[0], b.r_bs[1], b.r_bs[2], b.r_bs[3] + 1)
        return self._alloc_rope(
            ("c", a.uid, b.uid),
            "cat",
            a.lo if a.lo < b.lo else b.lo,
            max(a.ts, b.ts - a.sh),
            a.sh + b.sh,
            dep,
            unf,
            left=a,
            right=b,
            l_bs=l_bs,
            r_bs=r_bs,
            own_left=move_a,
            own_right=move_b,
        )

    @staticmethod
    def _eff_depth(r: RopeCell) -> int:
        while r.kind in ("rev", "lift") and r.left is not None:
            r = r.left
        return r.depth

    def _peel_cat(self, r: RopeCell) -> Optional[Tuple[RopeCell, RopeCell, bool]]:
        """Returns `(left_part, right_part, must_era_parts)` in O(1)."""
        if r.kind == "cat" and r.left is not None and r.right is not None:
            return r.left, r.right, False
        if r.kind == "rev" and r.left is not None and r.left.kind == "cat":
            inn = r.left
            assert inn.left is not None and inn.right is not None
            return self.mk_rev(inn.right), self.mk_rev(inn.left), True
        if r.kind == "lift" and r.left is not None:
            if r.left.kind == "cat":
                inn = r.left
                assert inn.left is not None and inn.right is not None
                return self.mk_lift(inn.left, r.m), self.mk_lift(inn.right, r.m), True
            if r.left.kind == "rev" and r.left.left is not None and r.left.left.kind == "cat":
                inn = r.left.left
                assert inn.left is not None and inn.right is not None
                rr = self.mk_rev(inn.right)
                rl = self.mk_rev(inn.left)
                return self.mk_lift(rr, r.m, move=True), self.mk_lift(rl, r.m, move=True), True
        return None

    def _split_linear(self, r: RopeCell) -> Optional[Tuple[RopeCell, RopeCell, bool]]:
        d = self._eff_depth(r)
        if r.unfolded_len > 4 * (d if d > 1 else 1):
            return None
        return self._peel_cat(r)

    @staticmethod
    def _decompose_pow(r: RopeCell) -> Tuple[RopeCell, int]:
        if r.kind == "pow" and r.left is not None:
            return r.left, r.exp
        return r, 1

    def mk_cat(
        self,
        a: RopeCell,
        b: RopeCell,
        _cancel_depth: int = 0,
        move_a: bool = False,
        move_b: bool = False,
    ) -> RopeCell:
        """Returns a NEW owned ref to `a · b` with Thompson Forward Shift + Seam Peeling + Linear Move."""
        if a is ID_ROPE:
            return self._pass_rope(b, move_b)
        if b is ID_ROPE:
            return self._pass_rope(a, move_a)
        self.stats.l1_steps += 1
        self.stats.ctor_steps += 1

        if self._is_mirror(a, b):
            self.stats.mirror_cancels += 1
            if move_a:
                self.emit_era_rope(a)
            if move_b:
                self.emit_era_rope(b)
            return ID_ROPE

        # Direct BShift · BShift merge, cancel, and canonical Thompson Forward Shift (T1–T4)!
        if a.kind == "bshift" and b.kind == "bshift":
            m1, k1, tb1 = a.m, a.k, a.towards_b
            m2, k2, tb2 = b.m, b.k, b.towards_b
            if m1 == m2:
                if move_a:
                    self.emit_era_rope(a)
                if move_b:
                    self.emit_era_rope(b)
                if tb1 == tb2:
                    return self.mk_bshift(m1, k1 + k2, tb1)
                if k1 > k2:
                    return self.mk_bshift(m1, k1 - k2, tb1)
                if k2 > k1:
                    return self.mk_bshift(m2, k2 - k1, tb2)
                self.stats.mirror_cancels += 1
                return ID_ROPE
            if self.enable_thompson_shift:
                # T1 (Bwd): x_j^k1 · x_i^k2 -> x_i^k2 · x_{j+k2}^k1 (j > i)
                if (not tb1) and (not tb2) and m1 > m2:
                    self.stats.thompson_shifts += 1
                    if move_a:
                        self.emit_era_rope(a)
                    br = self.mk_bshift(m1 + k2, k1, False)
                    return self._mk_cat_raw(b, br, move_a=move_b, move_b=True)
                # T2 (Fwd — Thompson Forward Shift!): x_{m1}^{-k1} · x_{m2}^{-k2} -> x_{m2}^{-k2} · x_{m1-k2}^{-k1}
                if tb1 and tb2 and m1 >= m2 + k2 + 1:
                    self.stats.thompson_shifts += 1
                    if move_a:
                        self.emit_era_rope(a)
                    br = self.mk_bshift(m1 - k2, k1, True)
                    return self._mk_cat_raw(b, br, move_a=move_b, move_b=True)
                # T3 (Mixed 1): x_j^{k1} · x_i^{-k2} -> x_i^{-k2} · x_{j-k2}^{k1} (j >= i + k2 + 1)
                if (not tb1) and tb2 and m1 >= m2 + k2 + 1:
                    self.stats.thompson_shifts += 1
                    if move_a:
                        self.emit_era_rope(a)
                    br = self.mk_bshift(m1 - k2, k1, False)
                    return self._mk_cat_raw(b, br, move_a=move_b, move_b=True)
                # T4' (T·F — Dual Thompson Shift): x_{m1}^{-k1} · x_{m2}^{k2} -> x_{m2}^{k2} · x_{m1+k2}^{-k1} (m1 >= m2 + 1)
                if tb1 and (not tb2) and m1 >= m2 + 1:
                    self.stats.thompson_shifts += 1
                    if move_a:
                        self.emit_era_rope(a)
                    br = self.mk_bshift(m1 + k2, k1, True)
                    return self._mk_cat_raw(b, br, move_a=move_b, move_b=True)

        # Canonical `Lift · BShift -> BShift · Lift` transport ONLY on small local words (preserves DAG MemoCell sharing!)
        if self.enable_thompson_shift and a.kind == "lift" and b.kind == "bshift" and a.unfolded_len <= 4:
            assert a.left is not None
            d1 = a.m
            m2, k2, tb2 = b.m, b.k, b.towards_b
            if (not tb2) and d1 >= m2 + 1:
                self.stats.thompson_lift_transports += 1
                lifted = self.mk_lift(a.left, d1 + k2)
                if move_a:
                    self.emit_era_rope(a)
                return self.mk_cat(b, lifted, _cancel_depth + 1, move_a=move_b, move_b=True)
            if tb2 and d1 >= m2 + k2 + 1:
                self.stats.thompson_lift_transports += 1
                lifted = self.mk_lift(a.left, d1 - k2)
                if move_a:
                    self.emit_era_rope(a)
                return self.mk_cat(b, lifted, _cancel_depth + 1, move_a=move_b, move_b=True)

        # `Lift · Lift` fusion ONLY on small local words (avoids breaking shared Lift DAG MemoCells!)
        if self.enable_thompson_shift and a.kind == "lift" and b.kind == "lift" and a.unfolded_len <= 4 and b.unfolded_len <= 4:
            assert a.left is not None and b.left is not None
            d1, d2 = a.m, b.m
            self.stats.thompson_lift_transports += 1
            if d1 == d2:
                inner = self.mk_cat(a.left, b.left, _cancel_depth + 1)
                if move_a:
                    self.emit_era_rope(a)
                if move_b:
                    self.emit_era_rope(b)
                return self.mk_lift(inner, d1, move=True)
            if d1 > d2:
                la = self.mk_lift(a.left, d1 - d2)
                inner = self.mk_cat(la, b.left, _cancel_depth + 1, move_a=True)
                if move_a:
                    self.emit_era_rope(a)
                if move_b:
                    self.emit_era_rope(b)
                return self.mk_lift(inner, d2, move=True)
            lb = self.mk_lift(b.left, d2 - d1)
            inner = self.mk_cat(a.left, lb, _cancel_depth + 1, move_b=True)
            if move_a:
                self.emit_era_rope(a)
            if move_b:
                self.emit_era_rope(b)
            return self.mk_lift(inner, d1, move=True)

        # Pow folding & mirror cancellation
        if self.enable_pow:
            ba, ea = self._decompose_pow(a)
            bb, eb = self._decompose_pow(b)
            if ba is bb:
                res = self.mk_pow(ba, ea + eb)
                if move_a:
                    self.emit_era_rope(a)
                if move_b:
                    self.emit_era_rope(b)
                return res
            if self._is_mirror(ba, bb):
                self.stats.mirror_cancels += 1
                if ea == eb:
                    res = ID_ROPE
                elif ea > eb:
                    res = self.mk_pow(ba, ea - eb)
                else:
                    res = self.mk_pow(bb, eb - ea)
                if move_a:
                    self.emit_era_rope(a)
                if move_b:
                    self.emit_era_rope(b)
                return res

        # Seam cancellation + Thompson Forward Shift boundary peeling (Thompson shift scoped to small local seams `unfolded_len <= 4` to preserve shared DAG MemoCells!)
        if self.enable_boundary_cancel and _cancel_depth < 8:
            pa = self._peel_cat(a)
            pb = self._peel_cat(b)
            res: Optional[RopeCell] = None
            small_seam = self.enable_thompson_shift and a.unfolded_len <= 4 and b.unfolded_len <= 4

            if pa is not None:
                al, ar, own_a = pa
                if self._is_mirror(ar, b):
                    self.stats.boundary_cancels += 1
                    res = self.retain_rope(al)
                elif (
                    (ar.kind == "bshift" and b.kind == "bshift" and ar.m == b.m)
                    or (
                        small_seam
                        and a.r_bs is not None
                        and b.kind == "bshift"
                        and self._bshifts_interact(a.r_bs, b.l_bs)  # type: ignore[arg-type]
                    )
                ):
                    self.stats.boundary_cancels += 1
                    mid = self.mk_cat(ar, b, _cancel_depth + 1)
                    res = self.mk_cat(al, mid, _cancel_depth + 1, move_b=True)
                elif self.enable_pow:
                    bar, ear = self._decompose_pow(ar)
                    bb, eb = self._decompose_pow(b)
                    if bar is bb:
                        pw = self.mk_pow(bar, ear + eb)
                        res = self.mk_cat(al, pw, _cancel_depth + 1, move_b=True)
                    elif self._is_mirror(bar, bb):
                        self.stats.boundary_cancels += 1
                        if ear == eb:
                            res = self.retain_rope(al)
                        else:
                            rem = self.mk_pow(bar, ear - eb) if ear > eb else self.mk_pow(bb, eb - ear)
                            res = self.mk_cat(al, rem, _cancel_depth + 1, move_b=True)
            else:
                al = ar = None  # type: ignore[assignment]
                own_a = False

            if res is None and pb is not None:
                bl, br, own_b = pb
                if self._is_mirror(a, bl):
                    self.stats.boundary_cancels += 1
                    res = self.retain_rope(br)
                elif (
                    (a.kind == "bshift" and bl.kind == "bshift" and a.m == bl.m)
                    or (
                        small_seam
                        and a.kind == "bshift"
                        and b.l_bs is not None
                        and self._bshifts_interact(a.r_bs, b.l_bs)  # type: ignore[arg-type]
                    )
                ):
                    self.stats.boundary_cancels += 1
                    mid = self.mk_cat(a, bl, _cancel_depth + 1)
                    res = self.mk_cat(mid, br, _cancel_depth + 1, move_a=True)
                elif self.enable_pow:
                    ba, ea = self._decompose_pow(a)
                    bbl, ebl = self._decompose_pow(bl)
                    if ba is bbl:
                        pw = self.mk_pow(ba, ea + ebl)
                        res = self.mk_cat(pw, br, _cancel_depth + 1, move_a=True)
                    elif self._is_mirror(ba, bbl):
                        self.stats.boundary_cancels += 1
                        if ea == ebl:
                            res = self.retain_rope(br)
                        else:
                            rem = self.mk_pow(ba, ea - ebl) if ea > ebl else self.mk_pow(bbl, ebl - ea)
                            res = self.mk_cat(rem, br, _cancel_depth + 1, move_a=True)
            else:
                bl = br = None  # type: ignore[assignment]
                own_b = False
                if pb is not None:
                    bl, br, own_b = pb

            if res is None and pa is not None and pb is not None:
                if self._is_mirror(ar, bl):
                    self.stats.boundary_cancels += 1
                    res = self.mk_cat(al, br, _cancel_depth + 1)
                elif (
                    (ar.kind == "bshift" and bl.kind == "bshift" and ar.m == bl.m)
                    or (
                        small_seam
                        and a.r_bs is not None
                        and b.l_bs is not None
                        and self._bshifts_interact(a.r_bs, b.l_bs)
                    )
                ):
                    self.stats.boundary_cancels += 1
                    mid = self.mk_cat(ar, bl, _cancel_depth + 1)
                    lhs = self.mk_cat(al, mid, _cancel_depth + 1, move_b=True)
                    res = self.mk_cat(lhs, br, _cancel_depth + 1, move_a=True)

            if pa is not None and own_a:
                self.emit_era_rope(al)
                self.emit_era_rope(ar)
            if pb is not None and own_b:
                self.emit_era_rope(bl)
                self.emit_era_rope(br)
            if res is not None:
                if move_a:
                    self.emit_era_rope(a)
                if move_b:
                    self.emit_era_rope(b)
                return res

        # DAG-safe AVL balancing (with linear move on intermediate rotated nodes!)
        if self.enable_dag_safe_avl and _cancel_depth == 0:
            da, db = self._eff_depth(a), self._eff_depth(b)
            if da > db + 1:
                sp = self._split_linear(a)
                if sp is not None:
                    al, ar, own_a = sp
                    nr = self.mk_cat(ar, b, _cancel_depth + 1, move_a=own_a, move_b=move_b)
                    if self._eff_depth(nr) > self._eff_depth(al) + 1:
                        sp2 = self._split_linear(nr)
                        if sp2 is not None:
                            nrl, nrr, own_2 = sp2
                            t = self._mk_cat_raw(al, nrl, move_a=own_a, move_b=own_2)
                            res = self._mk_cat_raw(t, nrr, move_a=True, move_b=own_2)
                            self.emit_era_rope(nr)
                            if move_a:
                                self.emit_era_rope(a)
                            return res
                    res = self._mk_cat_raw(al, nr, move_a=own_a, move_b=True)
                    if move_a:
                        self.emit_era_rope(a)
                    return res
            if db > da + 1:
                sp = self._split_linear(b)
                if sp is not None:
                    bl, br, own_b = sp
                    nl = self.mk_cat(a, bl, _cancel_depth + 1, move_a=move_a, move_b=own_b)
                    if self._eff_depth(nl) > self._eff_depth(br) + 1:
                        sp2 = self._split_linear(nl)
                        if sp2 is not None:
                            nll, nlr, own_2 = sp2
                            t = self._mk_cat_raw(nlr, br, move_a=own_2, move_b=own_b)
                            res = self._mk_cat_raw(nll, t, move_a=own_2, move_b=True)
                            self.emit_era_rope(nl)
                            if move_b:
                                self.emit_era_rope(b)
                            return res
                    res = self._mk_cat_raw(nl, br, move_a=True, move_b=own_b)
                    if move_b:
                        self.emit_era_rope(b)
                    return res

        return self._mk_cat_raw(a, b, move_a=move_a, move_b=move_b)

    # -------------------------------------------------------------------------
    # Zero-Slicing Cursor Z-Trie Lookup & `TransportLCP` Insert
    # -------------------------------------------------------------------------

    def _ztrie_lookup(
        self, memo: Dict[int, list], s: int, stk: BitCell, move_stk: bool = False,
    ) -> Optional[Tuple[int, BitCell, BitCell, BitCell]]:
        """Cursor-based zero-slicing Z-Trie lookup (ZERO intermediate allocations / ERAs!).
        On hit, consumes `stk` iff `move_stk=True` and returns `(s_out, push, pop, rem)`.
        On miss, NEVER consumes `stk` (caller retains ownership).
        """
        self.stats.l1_steps += 1
        self.stats.memo_lookup_steps += 1
        node = memo.get(s)
        pos = 0
        stk_len = stk.length
        while node is not None:
            self.stats.l1_steps += 1
            self.stats.memo_lookup_steps += 1
            e: BitCell = node[1]
            el = e.length
            cur_len = stk_len - pos
            if el:
                if cur_len >= el:
                    if not self._transport_range_sync(e, 0, stk, pos, el):
                        return None
                    pos += el
                    cur_len -= el
                else:
                    if e.trail_ones < el - cur_len or (cur_len and not self._transport_range_sync(e, 0, stk, pos, cur_len)):
                        return None
                    pos = stk_len
                    cur_len = 0
            if node[0] == "L":
                self.stats.memo_ztrie_hits += 1
                rem = self.bit_drop(stk, pos, move=move_stk)
                return node[2], self.retain_bit(node[3]), self.retain_bit(node[4]), rem
            lz = self.bit_lead_zeros_at(stk, pos, cur_len)
            zl = node[3]
            if zl is not None and lz >= zl[0]:
                self.stats.memo_ztrie_hits += 1
                rem = self.bit_drop(stk, pos + zl[0], move=move_stk)
                return zl[1], self.retain_bit(zl[2]), self.retain_bit(zl[3]), rem
            nxt = node[2].get(lz)
            if nxt is None:
                return None
            if lz == cur_len:
                pos = stk_len
            else:
                pos += lz + 1
            node = nxt
        return None

    def _ztrie_insert(self, memo: Dict[int, list], s: int, full_pop: BitCell, s_out: int, push: BitCell) -> None:
        """Monotonically inserts `(s, full_pop) -> (s_out, push)` using zero-slicing `TransportLCP`."""
        self.stats.l1_steps += 1
        self.stats.memo_write_steps += 1
        root = memo.get(s)
        if root is None:
            memo[s] = ["L", self.retain_bit(full_pop), s_out, self.retain_bit(push), self.retain_bit(full_pop)]
            return

        parent = None
        pkey = -1
        node = root
        pos = 0
        fp_len = full_pop.length

        def put(val: list) -> None:
            if parent is None:
                memo[s] = val
            else:
                parent[2][pkey] = val

        while True:
            self.stats.l1_steps += 1
            self.stats.memo_write_steps += 1
            e: BitCell = node[1]
            el = e.length
            rem_len = fp_len - pos
            lim = el if el < rem_len else rem_len
            lcp_len = 0 if lim == 0 else self.transport_lcp_sync(e, 0, full_pop, pos, lim)
            if lcp_len < el:
                if lcp_len == rem_len:
                    self._release_ztrie_bits({0: node})
                    rem_cell = self.bit_drop(full_pop, pos)
                    put(["L", rem_cell, s_out, self.retain_bit(push), self.retain_bit(full_pop)])
                    return
                tz = self.bit_trail_zeros_at(e, lcp_len)
                cut = lcp_len - tz
                common = self.bit_take(e, cut)
                oz = self.bit_lead_zeros_at(e, cut, el - cut)
                nz = self.bit_lead_zeros_at(full_pop, pos + cut, rem_len - cut)
                zmap: Dict[int, list] = {}
                zleaf = None
                if oz == el - cut:
                    if node[0] == "L":
                        zleaf = (oz, node[2], node[3], node[4])
                        self.emit_era_bit(node[1])
                    else:
                        self._release_ztrie_bits({0: node})
                else:
                    new_edge = self.bit_drop(e, cut + oz + 1)
                    self.emit_era_bit(node[1])
                    node[1] = new_edge
                    zmap[oz] = node
                if nz == rem_len - cut:
                    if zleaf is not None:
                        self.emit_era_bit(zleaf[2])
                        self.emit_era_bit(zleaf[3])
                    zleaf = (nz, s_out, self.retain_bit(push), self.retain_bit(full_pop))
                else:
                    ne = self.bit_drop(full_pop, pos + cut + nz + 1)
                    zmap[nz] = ["L", ne, s_out, self.retain_bit(push), self.retain_bit(full_pop)]
                put(["Z", common, zmap, zleaf])
                return

            if node[0] == "L":
                return

            pos += el
            rem_len -= el
            if rem_len == 0:
                e_keep = self.retain_bit(e)
                self._release_ztrie_bits({0: node})
                put(["L", e_keep, s_out, self.retain_bit(push), self.retain_bit(full_pop)])
                return
            lz = self.bit_lead_zeros_at(full_pop, pos, rem_len)
            if lz == rem_len:
                if node[3] is None:
                    node[3] = (lz, s_out, self.retain_bit(push), self.retain_bit(full_pop))
                return
            nxt = node[2].get(lz)
            pos += lz + 1
            if nxt is None:
                ne = self.bit_drop(full_pop, pos)
                node[2][lz] = ["L", ne, s_out, self.retain_bit(push), self.retain_bit(full_pop)]
                return
            parent, pkey, node = node, lz, nxt

    # -------------------------------------------------------------------------
    # Public Layer-0 -> Layer-1 Query Entry Points (Non-Blocking!)
    # -------------------------------------------------------------------------

    def submit_query_pair(
        self, p_ja: RopeCell, p_b: RopeCell, wait_pair_id: int,
        move_a: bool = False, move_b: bool = False,
    ) -> int:
        pa = self._pass_rope(p_ja, move_a)
        pb = self._pass_rope(p_b, move_b)
        self.stats.in_flight_queries += 1
        if self.stats.in_flight_queries > self.stats.max_in_flight_queries:
            self.stats.max_in_flight_queries = self.stats.in_flight_queries
        return self._spawn_ready("QueryPair", (pa, pb, wait_pair_id))

    def submit_query_beta(self, w_ab: RopeCell, wait_beta_id: int, move_w: bool = False) -> int:
        w = self._pass_rope(w_ab, move_w)
        self.stats.in_flight_queries += 1
        if self.stats.in_flight_queries > self.stats.max_in_flight_queries:
            self.stats.max_in_flight_queries = self.stats.in_flight_queries
        return self._spawn_ready("QueryBeta", (w, wait_beta_id))

    def eval_point_sync(self, rope: RopeCell, pt: Tuple[int, BitCell]) -> Tuple[int, BitCell]:
        """Synchronous helper ONLY for post-mortem readback verification (returns NEW owned BitCell)."""
        out_box: List[Optional[Tuple[int, BitCell]]] = [None]
        cid = self._spawn_cont("SyncSink", (out_box, self.retain_rope(rope)))
        self._spawn_ready("BBoxTest", (rope, False, pt[0], self.retain_bit(pt[1]), cid))
        while out_box[0] is None:
            self.step_l1("fifo")
        s_out, bits_out = out_box[0]
        return s_out, bits_out

    # -------------------------------------------------------------------------
    # Linear Move Tuple Composition & Single Layer-1 Step (`step_l1`)
    # -------------------------------------------------------------------------

    def _compose_tuples(
        self,
        t1: Tuple[int, BitCell, BitCell, BitCell],
        t2: Tuple[int, BitCell, BitCell, BitCell],
    ) -> Tuple[int, BitCell, BitCell, BitCell]:
        """Consume owned `t1` and `t2`, transferring surviving handles directly via linear move!"""
        _, p1, pop1, rem1 = t1
        s2, p2, pop2, rem2 = t2
        l1, l2 = p1.length, pop2.length
        if l2 <= l1:
            if l2 == 0:
                tot_push = p1 if p2 is BIT_EMPTY else (p2 if p1 is BIT_EMPTY else self.bit_cat(p2, p1, move_a=True, move_b=True))
            elif l2 == l1:
                self.emit_era_bit(p1)
                self._note_move_bit(p2)
                tot_push = p2
            else:
                dp = self.bit_drop(p1, l2, move=True)
                tot_push = dp if p2 is BIT_EMPTY else self.bit_cat(p2, dp, move_a=True, move_b=True)
            self._note_move_bit(pop1)
            self._note_move_bit(rem1)
            tot_pop = pop1
            tot_rem = rem1
            self.emit_era_bit(pop2)
            self.emit_era_bit(rem2)
        else:
            self._note_move_bit(p2)
            self._note_move_bit(rem2)
            tot_push = p2
            if l1 == 0:
                tot_pop = pop2 if pop1 is BIT_EMPTY else self.bit_cat(pop1, pop2, move_a=True, move_b=True)
            else:
                dp = self.bit_drop(pop2, l1, move=True)
                tot_pop = dp if pop1 is BIT_EMPTY else self.bit_cat(pop1, dp, move_a=True, move_b=True)
            tot_rem = rem2
            self.emit_era_bit(p1)
            self.emit_era_bit(rem1)
        return s2, tot_push, tot_pop, tot_rem

    def _pick_ready(self, schedule: str, rng: Optional[random.Random]) -> int:
        if schedule == "fifo":
            while self._ready_fifo:
                aid = self._ready_fifo.popleft()
                if aid in self._ready_set:
                    self._ready_set.remove(aid)
                    return aid
        elif schedule == "lifo":
            while self._ready_fifo:
                aid = self._ready_fifo.pop()
                if aid in self._ready_set:
                    self._ready_set.remove(aid)
                    return aid
        elif schedule == "random" and rng is not None:
            aid = rng.choice(sorted(self._ready_set))
            self._ready_set.remove(aid)
            return aid
        aid = min(self._ready_set)
        self._ready_set.remove(aid)
        return aid

    def step_l1(self, schedule: str = "fifo", rng: Optional[random.Random] = None) -> bool:
        """Execute EXACTLY ONE first-order Layer-1 interaction step. Returns True if a step fired."""
        if self._era_queue and (not self._ready_set or (schedule == "random" and rng is not None and rng.random() < 0.35)):
            self._step_era()
            return True
        if not self._ready_set:
            if self._era_queue:
                self._step_era()
                return True
            return False

        aid = self._pick_ready(schedule, rng)
        ag = self._pop_agent(aid)
        k = ag.kind
        d = ag.data
        self.stats.l1_steps += 1

        # -----------------------------------------------------------------
        # A. Layer-0 Bridge: `QueryPair`, `PairMid`, `PairJoin`, `PairTransportDone`
        # -----------------------------------------------------------------
        if k == "QueryPair":
            p_ja, p_b, wait_id = d
            self.stats.query_pair_steps += 1
            if p_ja is p_b:
                self.stats.stab_cancels += 1
                self.emit_era_rope(p_ja)
                self.emit_era_rope(p_b)
                self._finish_pair(wait_id, True)
                return True
            rev_b = self.mk_rev(p_b)
            w_loop = self.mk_cat(p_ja, rev_b, move_b=True)
            if w_loop is ID_ROPE or w_loop.lo > 0 or (w_loop.ts == 0 and w_loop.sh == 0):
                self.stats.stab_cancels += 1
                self.emit_era_rope(w_loop)
                self.emit_era_rope(p_ja)
                self.emit_era_rope(p_b)
                self._finish_pair(wait_id, True)
                return True
            if w_loop.ts == 0 and w_loop.sh != 0:
                self.stats.stab_cancels += 1
                self.emit_era_rope(w_loop)
                self.emit_era_rope(p_ja)
                self.emit_era_rope(p_b)
                self._finish_pair(wait_id, False)
                return True
            self.emit_era_rope(w_loop)
            mid = self._spawn_cont("PairMid", (p_b, wait_id))
            self._spawn_ready("EvalBase", (p_ja, mid))
            return True

        if k == "PairMid":
            (p_b, wait_id), pt_a = d
            self.stats.query_pair_steps += 1
            join = self._spawn_cont("PairJoin", (pt_a, wait_id))
            self._spawn_ready("EvalBase", (p_b, join))
            return True

        if k == "PairJoin":
            ((s_a, b_a), wait_id), (s_b, b_b) = d
            self.stats.query_pair_steps += 1
            if s_a != s_b or b_a.length != b_b.length:
                self.emit_era_bit(b_a)
                self.emit_era_bit(b_b)
                self._finish_pair(wait_id, False)
                return True
            if b_a is b_b:
                self.emit_era_bit(b_a)
                self.emit_era_bit(b_b)
                self._finish_pair(wait_id, True)
                return True
            if b_a.h1 != b_b.h1 or b_a.h2 != b_b.h2 or b_a.lead_zeros != b_b.lead_zeros or b_a.trail_ones != b_b.trail_ones:
                self.stats.transport_hash_rejects += 1
                self.emit_era_bit(b_a)
                self.emit_era_bit(b_b)
                self._finish_pair(wait_id, False)
                return True
            # Full deterministic zero-slicing Right-Buffer `Transport(L, X, Y, R)` verification!
            # `PairTransportDone` pins owned `(b_a, b_b)` for the entire read-only Transport traversal!
            fin = self._spawn_cont("PairTransportDone", (b_a, b_b, wait_id))
            self._spawn_ready("TransportBuf", (b_a, 0, b_b, 0, b_a.length, fin))
            return True

        if k == "PairTransportDone":
            (b_a, b_b, wait_id), ok = d
            self.stats.query_pair_steps += 1
            self.emit_era_bit(b_a)
            self.emit_era_bit(b_b)
            self._finish_pair(wait_id, ok)
            return True

        # -----------------------------------------------------------------
        # B. Layer-0 Bridge: `QueryBeta` & `BetaJoin`
        # -----------------------------------------------------------------
        if k == "QueryBeta":
            w_ab, wait_id = d
            self.stats.query_beta_steps += 1
            if w_ab is ID_ROPE or w_ab.lo > 0:
                self.stats.beta_o1_skips += 1
                self.emit_era_rope(w_ab)
                self._finish_beta(wait_id, True)
                return True
            if w_ab.ts == 0:
                self.stats.beta_o1_skips += 1
                is_s0 = (w_ab.sh == 0)
                self.emit_era_rope(w_ab)
                self._finish_beta(wait_id, is_s0)
                return True
            join = self._spawn_cont("BetaJoin", wait_id)
            self._spawn_ready("EvalBase", (w_ab, join))
            return True

        if k == "BetaJoin":
            wait_id, (s_out, b_out) = d
            self.stats.query_beta_steps += 1
            self.emit_era_bit(b_out)
            self._finish_beta(wait_id, s_out == 0)
            return True

        # -----------------------------------------------------------------
        # C. Actor-Style `MemoCell` Base-Point Evaluator (`EvalBase`, `MemoBaseWrite`)
        # -----------------------------------------------------------------
        if k == "EvalBase":
            rope, cont_id = d
            if rope is ID_ROPE or rope.kind == "id":
                self.emit_era_rope(rope)
                self._deliver(cont_id, (0, BIT_EMPTY))
                return True
            if rope.base_pt is not None:
                self.stats.memo_base_hits += 1
                s_c, b_c = rope.base_pt
                res = (s_c, self.retain_bit(b_c))
                self.emit_era_rope(rope)
                self._deliver(cont_id, res)
                return True
            if self.enable_actor_coalesce and rope.base_waiters is not None:
                self.stats.memo_base_coalesced += 1
                rope.base_waiters.append(cont_id)
                self.emit_era_rope(rope)
                return True
            self.stats.memo_misses += 1
            if self.enable_actor_coalesce:
                rope.base_waiters = [cont_id]
                # `MemoBaseWrite` pins owned `rope` for the entire read-only BBox/Memo/OrbJump DAG traversal!
                writer = self._spawn_cont("MemoBaseWrite", rope)
                self._spawn_ready("BBoxTest", (rope, False, 0, BIT_EMPTY, writer))
            else:
                writer = self._spawn_cont("MemoBaseWriteSingle", (rope, cont_id))
                self._spawn_ready("BBoxTest", (rope, False, 0, BIT_EMPTY, writer))
            return True

        if k == "MemoBaseWrite":
            rope, (s_out, push, pop, rem) = d
            self.stats.memo_write_steps += 1
            if rem is BIT_EMPTY:
                cat_b = push
            elif push is BIT_EMPTY:
                cat_b = rem
            else:
                cat_b = self.bit_cat(push, rem, move_a=True, move_b=True)
            stripped = self.bit_strip_ones(cat_b, move=True)
            self.emit_era_bit(pop)
            if stripped.length > self.stats.max_bit_len:
                self.stats.max_bit_len = stripped.length
            if s_out > self.stats.max_slot:
                self.stats.max_slot = s_out
            if rope.base_pt is None:
                rope.base_pt = (s_out, self.retain_bit(stripped))
            waiters = rope.base_waiters or []
            rope.base_waiters = None
            n_w = len(waiters)
            if n_w == 0:
                self.emit_era_bit(stripped)
            else:
                for w_cid in waiters[:-1]:
                    self._deliver(w_cid, (s_out, self.retain_bit(stripped)))
                self._note_move_bit(stripped)
                self._deliver(waiters[-1], (s_out, stripped))
            self.emit_era_rope(rope)
            return True

        if k == "MemoBaseWriteSingle":
            (rope, cont_id), (s_out, push, pop, rem) = d
            self.stats.memo_write_steps += 1
            if rem is BIT_EMPTY:
                cat_b = push
            elif push is BIT_EMPTY:
                cat_b = rem
            else:
                cat_b = self.bit_cat(push, rem, move_a=True, move_b=True)
            stripped = self.bit_strip_ones(cat_b, move=True)
            self.emit_era_bit(pop)
            if stripped.length > self.stats.max_bit_len:
                self.stats.max_bit_len = stripped.length
            if s_out > self.stats.max_slot:
                self.stats.max_slot = s_out
            if rope.base_pt is None:
                rope.base_pt = (s_out, self.retain_bit(stripped))
            self.emit_era_rope(rope)
            self._deliver(cont_id, (s_out, stripped))
            return True

        if k == "SyncSink":
            (out_box, pinned_rope), (s_out, push, pop, rem) = d
            if rem is BIT_EMPTY:
                cat_b = push
            elif push is BIT_EMPTY:
                cat_b = rem
            else:
                cat_b = self.bit_cat(push, rem, move_a=True, move_b=True)
            stripped = self.bit_strip_ones(cat_b, move=True)
            self.emit_era_bit(pop)
            self.emit_era_rope(pinned_rope)
            out_box[0] = (s_out, stripped)
            return True

        # -----------------------------------------------------------------
        # D. `BBoxTest` (O(1) `NUM` Tropical Interval Pruner) & `LiftOut`
        #    (Read-only borrowed `rope` pinned by `MemoBaseWrite` / `SyncSink`!)
        # -----------------------------------------------------------------
        if k == "BBoxTest":
            rope, rev, s, stk, cont_id = d
            self.stats.bbox_steps += 1
            rk = rope.kind
            if rk == "id":
                self._deliver(cont_id, (s, BIT_EMPTY, BIT_EMPTY, stk))
                return True
            if rk == "rev":
                assert rope.left is not None
                self._note_move_rope(rope.left)
                self._spawn_ready("BBoxTest", (rope.left, not rev, s, stk, cont_id))
                return True
            lo, ts, sh = (rope.lo, rope.ts + rope.sh, -rope.sh) if rev else (rope.lo, rope.ts, rope.sh)
            if s < lo or s >= ts:
                self.stats.bbox_skips += 1
                s_out = s if s < lo else s + sh
                self._deliver(cont_id, (s_out, BIT_EMPTY, BIT_EMPTY, stk))
                return True
            if rk == "lift":
                assert rope.left is not None
                self._note_move_rope(rope.left)
                lo_cont = self._spawn_cont("LiftOut", (rope.m, cont_id))
                self._spawn_ready("BBoxTest", (rope.left, rev, s - rope.m, stk, lo_cont))
                return True
            if rk == "bshift":
                m, bk = rope.m, rope.k
                eff_bwd = (not rope.towards_b) if rev else rope.towards_b
                r = s - m
                if eff_bwd and r > 0:
                    self._spawn_ready("DPDA_S1", (m, bk, r, stk, cont_id))
                else:
                    self._spawn_ready("DPDA_S0", (m, bk, eff_bwd, stk, cont_id))
                return True
            self._spawn_ready("MemoLookup", (rope, rev, s, stk, cont_id))
            return True

        if k == "LiftOut":
            (dm, cont_id), (s1, p, pop, rem) = d
            self.stats.bbox_steps += 1
            self._deliver(cont_id, (s1 + dm, p, pop, rem))
            return True

        # -----------------------------------------------------------------
        # E. Lean-Verified 2-State 3-Stack-Symbol DPDA Agents (`DPDA_S0`, `DPDA_S1`)
        # -----------------------------------------------------------------
        if k == "DPDA_S1":
            m, bk, r, stk, cont_id = d
            self.stats.dpda_s1_steps += 1
            rem_zeros = bk - r
            self._spawn_ready("DPDA_S0_Emit", (m, rem_zeros, stk, cont_id))
            return True

        if k == "DPDA_S0_Emit":
            m, rem_zeros, stk, cont_id = d
            self.stats.dpda_s0_steps += 1
            zs = self.mk_bit_zeros(rem_zeros)
            push = self.bit_cat(zs, BIT_1, move_a=True)
            self._deliver(cont_id, (m, push, BIT_EMPTY, stk))
            return True

        if k == "DPDA_S0":
            m, bk, eff_bwd, stk, cont_id = d
            self.stats.dpda_s0_steps += 1
            if eff_bwd:
                push = self.mk_bit_zeros(bk)
                self._deliver(cont_id, (m, push, BIT_EMPTY, stk))
                return True
            lz = stk.lead_zeros
            if lz >= bk:
                pop = self.mk_bit_zeros(bk)
                rem = self.bit_drop(stk, bk, move=True)
                self._deliver(cont_id, (m, BIT_EMPTY, pop, rem))
                return True
            self.stats.dpda_s1_steps += 1
            zs = self.mk_bit_zeros(lz)
            pop = self.bit_cat(zs, BIT_1, move_a=True)
            if lz == stk.length:
                self.emit_era_bit(stk)
                rem = BIT_EMPTY
            else:
                rem = self.bit_drop(stk, lz + 1, move=True)
            self._deliver(cont_id, (m + bk - lz, BIT_EMPTY, pop, rem))
            return True

        # -----------------------------------------------------------------
        # F. Actor `MemoCell` Z-Trie Lookup/Write & `Cat` Composition
        # -----------------------------------------------------------------
        if k == "MemoLookup":
            rope, rev, s, stk, cont_id = d
            memo = rope.memo_rev if rev else rope.memo_fwd
            if memo is not None:
                hit = self._ztrie_lookup(memo, s, stk, move_stk=True)
                if hit is not None:
                    self._deliver(cont_id, hit)
                    return True
            self.stats.memo_misses += 1
            mw = self._spawn_cont("MemoWrite", (rope, rev, s, cont_id))
            if rope.kind == "pow":
                assert rope.left is not None
                self._note_move_rope(rope.left)
                self._spawn_ready("OrbJumpInit", (rope.left, rev, rope.exp, s, stk, mw))
            else:
                assert rope.left is not None and rope.right is not None
                u1, r1, u2, r2 = (rope.right, True, rope.left, True) if rev else (rope.left, False, rope.right, False)
                self._note_move_rope(u1)
                self._note_move_rope(u2)
                cm = self._spawn_cont("CatMid", (u2, r2, mw))
                self._spawn_ready("BBoxTest", (u1, r1, s, stk, cm))
            return True

        if k == "CatMid":
            (u2, r2, cont_id), t1 = d
            s1, p1, pop1, rem1 = t1
            if p1 is BIT_EMPTY:
                stk1 = self.retain_bit(rem1)
            elif rem1 is BIT_EMPTY:
                stk1 = self.retain_bit(p1)
            else:
                stk1 = self.bit_cat(p1, rem1)
            cj = self._spawn_cont("ComposeJoin", (t1, cont_id))
            self._spawn_ready("BBoxTest", (u2, r2, s1, stk1, cj))
            return True

        if k == "ComposeJoin":
            (t1, cont_id), t2 = d
            res = self._compose_tuples(t1, t2)
            self._deliver(cont_id, res)
            return True

        if k == "MemoWrite":
            (rope, rev, s, cont_id), res = d
            s2, tot_push, tot_pop, _ = res
            if rev:
                if rope.memo_rev is None:
                    rope.memo_rev = {}
                self._ztrie_insert(rope.memo_rev, s, tot_pop, s2, tot_push)
            else:
                if rope.memo_fwd is None:
                    rope.memo_fwd = {}
                self._ztrie_insert(rope.memo_fwd, s, tot_pop, s2, tot_push)
            self._deliver(cont_id, res)
            return True

        # -----------------------------------------------------------------
        # G. 5-Case Laminar Dyadic `OrbJump` Agents for `Pow(base, exp)`
        # -----------------------------------------------------------------
        if k == "OrbJumpInit":
            base, rev, exp, s, stk, cont_id = d
            self.stats.orb_jump_steps += 1
            if exp <= 0 or base is ID_ROPE:
                self._deliver(cont_id, (s, BIT_EMPTY, BIT_EMPTY, stk))
                return True
            if exp == 1:
                self._spawn_ready("BBoxTest", (base, rev, s, stk, cont_id))
                return True
            b_lo, b_ts, b_sh = (base.lo, base.ts + base.sh, -base.sh) if rev else (base.lo, base.ts, base.sh)
            if s < b_lo:
                self.stats.orb_jumps_fixed += 1
                self._deliver(cont_id, (s, BIT_EMPTY, BIT_EMPTY, stk))
                return True
            if s >= b_ts:
                self.stats.orb_jumps_shift += 1
                if b_sh >= 0:
                    self._deliver(cont_id, (s + exp * b_sh, BIT_EMPTY, BIT_EMPTY, stk))
                    return True
                steps_in_zone = (s - b_ts) // (-b_sh) + 1
                t = exp if exp <= steps_in_zone else steps_in_zone
                s_mid = s + t * b_sh
                if t == exp:
                    self._deliver(cont_id, (s_mid, BIT_EMPTY, BIT_EMPTY, stk))
                    return True
                self._spawn_ready("OrbJumpInit", (base, rev, exp - t, s_mid, stk, cont_id))
                return True
            if self.enable_orbit_jump:
                an = self._spawn_cont("OrbJumpAnalyze", (base, rev, exp, s, cont_id))
                self._spawn_ready("BBoxTest", (base, rev, s, stk, an))
                return True
            self._spawn_orb_binsplit(base, rev, exp, s, stk, cont_id)
            return True

        if k == "OrbJumpAnalyze":
            (base, rev, exp, s, cont_id), t1 = d
            self.stats.orb_jump_steps += 1
            s1, p1, pop1, rem1 = t1
            if s1 == s:
                # Case 1: Fixed point on dyadic piece `(s, pop1)`
                if p1.length == pop1.length and self.bit_eq_sync(p1, pop1):
                    self.stats.orb_jumps_fixed += 1
                    self.emit_era_bit(p1)
                    self._deliver(cont_id, (s, self.retain_bit(pop1), pop1, rem1))
                    return True
                # Case 3: Contracting self-similar bit-push (`p1 = pop1 · u`)
                if pop1.length < p1.length and self.bit_is_prefix_sync(pop1, p1):
                    self.stats.orb_jumps_contract += 1
                    u = self.bit_drop(p1, pop1.length, move=True)
                    rep_u = self.mk_bit_repeat(u, exp, move=True)
                    tot_push = self.bit_cat(pop1, rep_u, move_b=True)
                    self._deliver(cont_id, (s, tot_push, pop1, rem1))
                    return True
                # Case 4: Expanding self-similar bit-pop (`pop1 = p1 · u`)
                if p1.length < pop1.length and self.bit_is_prefix_sync(p1, pop1):
                    u = self.bit_drop(pop1, p1.length)
                    ul = u.length
                    if u.trail_ones == ul and rem1.trail_ones == rem1.length:
                        self.stats.orb_jumps_expand += 1
                        rep_u = self.mk_bit_repeat(u, exp, move=True)
                        tot_pop = self.bit_cat(p1, rep_u, move_b=True)
                        self.emit_era_bit(pop1)
                        self.emit_era_bit(rem1)
                        self._deliver(cont_id, (s, p1, tot_pop, BIT_EMPTY))
                        return True
                    m = self.bit_count_prefix_repeats_sync(rem1, u, exp - 1)
                    if m > 0:
                        self.stats.orb_jumps_expand += 1
                        t_jumped = 1 + m
                        rep_u = self.mk_bit_repeat(u, t_jumped, move=True)
                        pop_t = self.bit_cat(p1, rep_u, move_b=True)
                        rem_t = self.bit_drop(rem1, m * ul, move=True)
                        self.emit_era_bit(pop1)
                        if t_jumped == exp:
                            self._deliver(cont_id, (s, p1, pop_t, rem_t))
                            return True
                        stk_next = self.bit_cat(p1, rem_t)
                        cj = self._spawn_cont("ComposeJoin", ((s, p1, pop_t, rem_t), cont_id))
                        self._spawn_ready("OrbJumpInit", (base, rev, exp - t_jumped, s, stk_next, cj))
                        return True
                    self.emit_era_bit(u)

            # Case 5: Breakpoint crossing
            stk1 = self.bit_cat(p1, rem1)
            cj = self._spawn_cont("ComposeJoin", (t1, cont_id))
            if exp == 2:
                self._spawn_ready("BBoxTest", (base, rev, s1, stk1, cj))
            elif exp <= 4:
                self._spawn_ready("OrbJumpInit", (base, rev, exp - 1, s1, stk1, cj))
            else:
                self._spawn_orb_binsplit(base, rev, exp - 1, s1, stk1, cj)
            return True

        if k == "OrbSplitMid":
            (base, rev, exp2, cont_id), t1 = d
            self.stats.orb_jump_steps += 1
            s1, p1, _, rem1 = t1
            stk1 = self.bit_cat(p1, rem1)
            cj = self._spawn_cont("ComposeJoin", (t1, cont_id))
            self._spawn_ready("OrbJumpInit", (base, rev, exp2, s1, stk1, cj))
            return True

        # -----------------------------------------------------------------
        # H. Zero-Slicing Right-Buffer `TransportBuf(a, oa, b, ob, lim)` Agents
        #    (Read-only borrowed `BitCell`s pinned by `PairTransportDone`!)
        # -----------------------------------------------------------------
        if k == "TransportBuf":
            a, oa, b, ob, lim, cont_id = d
            self.stats.transport_steps += 1
            if lim <= 0 or (oa == ob and a is b):
                self._deliver(cont_id, True)
                return True
            la, lb = a.length, b.length
            if oa == 0 and ob == 0 and lim == la and lim == lb:
                if a.h1 != b.h1 or a.h2 != b.h2 or a.lead_zeros != b.lead_zeros or a.trail_ones != b.trail_ones:
                    self.stats.transport_hash_rejects += 1
                    self._deliver(cont_id, False)
                    return True
            if (a.lead_zeros == la and b.lead_zeros == lb) or (a.trail_ones == la and b.trail_ones == lb):
                self._deliver(cont_id, True)
                return True
            if a.lead_zeros == la:
                self._deliver(cont_id, self.bit_lead_zeros_at(b, ob, lim) == lim)
                return True
            if b.lead_zeros == lb:
                self._deliver(cont_id, self.bit_lead_zeros_at(a, oa, lim) == lim)
                return True
            if a.trail_ones == la:
                self._deliver(cont_id, self.bit_lead_ones_at(b, ob, lim) == lim)
                return True
            if b.trail_ones == lb:
                self._deliver(cont_id, self.bit_lead_ones_at(a, oa, lim) == lim)
                return True
            if lim <= _LIT_MAX:
                self.stats.transport_leaf_checks += 1
                if a.kind == BK_LIT:
                    va = (a.val >> (la - oa - lim)) & ((1 << lim) - 1)
                else:
                    va = self.bit_get_range60(a, oa, lim)
                if b.kind == BK_LIT:
                    vb = (b.val >> (lb - ob - lim)) & ((1 << lim) - 1)
                else:
                    vb = self.bit_get_range60(b, ob, lim)
                self._deliver(cont_id, va == vb)
                return True

            off = oa - ob
            host, other_uid, coff = (b, a.uid, -off) if b.uid >= a.uid else (a, b.uid, off)
            ckey = (other_uid, coff)
            if ckey in host.eq_overlaps:
                self.stats.transport_cache_hits += 1
                self._deliver(cont_id, True)
                return True

            # Right-Buffer Trimming: snap straight into single child without spawning `TransportAnd`!
            if a.kind == BK_CAT:
                assert a.left is not None and a.right is not None
                ll = a.left.length
                if oa >= ll:
                    self._spawn_ready("TransportBuf", (a.right, oa - ll, b, ob, lim, cont_id))
                    return True
                if oa + lim <= ll:
                    self._spawn_ready("TransportBuf", (a.left, oa, b, ob, lim, cont_id))
                    return True
            if b.kind == BK_CAT:
                assert b.left is not None and b.right is not None
                ll = b.left.length
                if ob >= ll:
                    self._spawn_ready("TransportBuf", (a, oa, b.right, ob - ll, lim, cont_id))
                    return True
                if ob + lim <= ll:
                    self._spawn_ready("TransportBuf", (a, oa, b.left, ob, lim, cont_id))
                    return True
            if a.kind == BK_REP:
                assert a.base is not None
                pa = a.base.length
                in_a = oa % pa
                if in_a + lim <= pa:
                    self._spawn_ready("TransportBuf", (a.base, in_a, b, ob, lim, cont_id))
                    return True
            if b.kind == BK_REP:
                assert b.base is not None
                pb = b.base.length
                in_b = ob % pb
                if in_b + lim <= pb:
                    self._spawn_ready("TransportBuf", (a, oa, b.base, in_b, lim, cont_id))
                    return True

            # Algebraic Conjugate Power / Fine-Wilf Rule for `BK_REP` vs `BK_REP` (ZERO allocations!)
            if a.kind == BK_REP and b.kind == BK_REP:
                assert a.base is not None and b.base is not None
                pa, pb = a.base.length, b.base.length
                fw = pa if pa == pb else (pa + pb - math.gcd(pa, pb))
                if lim > fw:
                    self.stats.transport_conj_hits += 1
                check = lim if lim < fw else fw
                if pb >= pa:
                    in_b = ob % pb
                    take1 = pb - in_b
                    if check < take1:
                        take1 = check
                    ch = self._spawn_cont(
                        "TransportRepChain",
                        ("B", a, oa, b, ob, pb, take1, check, lim, cont_id),
                    )
                    self._spawn_ready("TransportBuf", (a, oa, b.base, in_b, take1, ch))
                else:
                    in_a = oa % pa
                    take1 = pa - in_a
                    if check < take1:
                        take1 = check
                    ch = self._spawn_cont(
                        "TransportRepChain",
                        ("A", a, oa, b, ob, pa, take1, check, lim, cont_id),
                    )
                    self._spawn_ready("TransportBuf", (a.base, in_a, b, ob, take1, ch))
                return True

            # Split the larger `BK_CAT`
            expand_a = (a.kind == BK_CAT) and (b.kind != BK_CAT or la >= lb)
            if expand_a:
                assert a.left is not None and a.right is not None
                left_lim = a.left.length - oa
                and_c = self._spawn_cont(
                    "TransportBufAnd",
                    (a.right, 0, b, ob + left_lim, lim - left_lim, a, oa, b, ob, lim, cont_id),
                )
                self._spawn_ready("TransportBuf", (a.left, oa, b, ob, left_lim, and_c))
                return True
            if b.kind == BK_CAT:
                assert b.left is not None and b.right is not None
                left_lim = b.left.length - ob
                and_c = self._spawn_cont(
                    "TransportBufAnd",
                    (a, oa + left_lim, b.right, 0, lim - left_lim, a, oa, b, ob, lim, cont_id),
                )
                self._spawn_ready("TransportBuf", (a, oa, b.left, ob, left_lim, and_c))
                return True
            self._deliver(cont_id, False)
            return True

        if k == "TransportRepChain":
            (side, pa_c, oa, pb_c, ob, period, done, check, lim, cont_id), ok = d
            self.stats.transport_steps += 1
            if not ok:
                self._deliver(cont_id, False)
                return True
            if done >= check:
                off = oa - ob
                ov_lo = 0 if off <= 0 else off
                ov_hi = pa_c.length if pa_c.length <= off + pb_c.length else off + pb_c.length
                if oa == ov_lo and oa + lim == ov_hi:
                    host, other_uid, coff = (pb_c, pa_c.uid, -off) if pb_c.uid >= pa_c.uid else (pa_c, pb_c.uid, off)
                    host.eq_overlaps.add((other_uid, coff))
                self._deliver(cont_id, True)
                return True
            if side == "B":
                assert pb_c.base is not None
                in_b = (ob + done) % period
                take = period - in_b
                if check - done < take:
                    take = check - done
                ch = self._spawn_cont(
                    "TransportRepChain",
                    ("B", pa_c, oa, pb_c, ob, period, done + take, check, lim, cont_id),
                )
                self._spawn_ready("TransportBuf", (pa_c, oa + done, pb_c.base, in_b, take, ch))
            else:
                assert pa_c.base is not None
                in_a = (oa + done) % period
                take = period - in_a
                if check - done < take:
                    take = check - done
                ch = self._spawn_cont(
                    "TransportRepChain",
                    ("A", pa_c, oa, pb_c, ob, period, done + take, check, lim, cont_id),
                )
                self._spawn_ready("TransportBuf", (pa_c.base, in_a, pb_c, ob + done, take, ch))
            return True

        if k == "TransportBufAnd":
            (ra, roa, rb, rob, rlim, pa_c, poa, pb_c, pob, plim, cont_id), ok_left = d
            self.stats.transport_steps += 1
            if not ok_left:
                self._deliver(cont_id, False)
                return True
            fin = self._spawn_cont("TransportBufCacheWrite", (pa_c, poa, pb_c, pob, plim, cont_id))
            self._spawn_ready("TransportBuf", (ra, roa, rb, rob, rlim, fin))
            return True

        if k == "TransportBufCacheWrite":
            (pa_c, poa, pb_c, pob, plim, cont_id), ok_right = d
            self.stats.transport_steps += 1
            if ok_right:
                off = poa - pob
                ov_lo = 0 if off <= 0 else off
                ov_hi = pa_c.length if pa_c.length <= off + pb_c.length else off + pb_c.length
                if poa == ov_lo and poa + plim == ov_hi:
                    host, other_uid, coff = (pb_c, pa_c.uid, -off) if pb_c.uid >= pa_c.uid else (pa_c, pb_c.uid, off)
                    host.eq_overlaps.add((other_uid, coff))
            self._deliver(cont_id, ok_right)
            return True

        raise RuntimeError(f"Unknown Layer-1 agent kind: {k}")

    def _spawn_orb_binsplit(
        self, base: RopeCell, rev: bool, exp: int, s: int, stk: BitCell, cont_id: int
    ) -> None:
        self.stats.orb_binary_splits += 1
        if exp == 1:
            self._spawn_ready("BBoxTest", (base, rev, s, stk, cont_id))
            return
        half = exp >> 1
        mid = self._spawn_cont("OrbSplitMid", (base, rev, exp - half, cont_id))
        self._spawn_ready("OrbJumpInit", (base, rev, half, s, stk, mid))

    def _finish_pair(self, wait_id: int, is_eq: bool) -> None:
        self.stats.in_flight_queries -= 1
        if self.on_pair_result is not None:
            self.on_pair_result(wait_id, is_eq)

    def _finish_beta(self, wait_id: int, is_slot0: bool) -> None:
        self.stats.in_flight_queries -= 1
        if self.on_beta_result is not None:
            self.on_beta_result(wait_id, is_slot0)
