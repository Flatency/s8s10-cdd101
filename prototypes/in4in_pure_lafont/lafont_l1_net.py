"""100% Pure Memo-Free Binary-Principal-Port Lafont Layer-1 Interaction Net Simulator (`lafont_l1_net.py`).

Project: Candidate 101 (`s8s10-cdd101`) — Sprint 21 Track 2: Pure Memo-Free Lafont IN4IN Explorer.

Strict Purity Guarantee (for `pure_naive`, `pure_cbn_broadcast`, `pure_transport_net`):
  - EVERY agent has EXACTLY ONE principal port (`port 0`) and `k >= 0` auxiliary ports (`ports[1..k]`),
    plus bounded 64-bit integer (`NUM`) payload fields.
  - EVERY rewrite rule pops a principal-to-principal active pair `(op, val)` and inspects ONLY
    `(op.tag, op.payload, val.tag, val.payload)` — NEVER inspects auxiliary neighbors, NEVER uses
    pointer IDs, NEVER uses `MemoCell`, NEVER uses mutable shared tables or global hash-consing!
  - Sharing is strictly explicit via pure binary Lafont `Meta-DUP` (`DUP`) trees (`dup_comm == 0`,
    strictly first-order DAGs — NO third-layer meta-meta-BK!).
  - Garbage collection is strictly explicit via pure binary Lafont `Meta-ERA` (`ERA`) waves.

Explicit Non-Strict Relaxations (strictly quarantined & labeled):
  - `twin_coalesce`: adds non-single-principal-port symmetric twin-port rules on `DUP`:
      (R1) Twin-Wire Coalescing: `Cat(dup.1, dup.2) -> Pow(child, 2)`,
           `Cat(dup.1, Rev(dup.2)) -> ID + ERA(child)`.
      (R2) Twin-Query Coalescing: two `Eval`s arriving at `(dup.1, dup.2)` with IDENTICAL
           `(s, rev, stk)` coalesce into 1 `Eval` + output `DUP`; distinct inputs STILL duplicate!
  - `era_cancel_dup=True` (orthogonal toggle): allows `ERA` hitting an aux port of `DUP` to cancel
    both into a wire (refcount-decrement GC relaxation), tested separately to isolate GC vs Eval!
"""
from __future__ import annotations

import random
from collections import deque
from dataclasses import dataclass
from typing import Any, Deque, Dict, List, Optional, Set, Tuple

INF = 10**18
PortRef = Tuple[int, int]

# Arity = number of auxiliary ports (total ports = 1 + arity; port 0 is ALWAYS principal).
AGENT_ARITY: Dict[str, int] = {
    # External Layer-0 boundary interface pin (not counted as L1 rewrite agent)
    "EXT": 0,

    # === Value / History Constructors (port 0 faces UP toward consumer) ===
    # Metadata payloads are pure bottom-up `NUM` fields (no pointer IDs, no hashes):
    #   VAL_CAT:  (lo, ts, sh, has_bbox, dp, dp_l, dp_r, l_bs, r_bs)
    #             where l_bs / r_bs is None or (m, k, tb) if that child is a VAL_BSHIFT
    #   VAL_REV:  (lo, ts, sh, has_bbox, dp)
    #   VAL_LIFT: (d, lo, ts, sh, has_bbox, dp)
    #   VAL_POW:  (exp, lo, ts, sh, has_bbox, dp)
    "VAL_ID": 0,
    "VAL_BSHIFT": 0,      # payload: (m, k, towards_b)
    "VAL_CAT": 2,         # aux: 1=left, 2=right
    "VAL_REV": 1,         # aux: 1=child
    "VAL_LIFT": 1,        # aux: 1=child
    "VAL_POW": 1,         # aux: 1=child

    # === Pure Lafont Structural Sharing & Garbage Collection (port 0 faces DOWN) ===
    "DUP": 2,             # aux: 1=out1, 2=out2
    "ERA": 0,

    # === In-Place Call-by-Need Normalizers (port 0 faces DOWN; root is AUX so DUP waits!) ===
    "MK_REV": 1,          # aux: 1=root
    "MK_LIFT": 1,         # payload: (d,), aux: 1=root
    "MK_POW": 1,          # payload: (exp,), aux: 1=root
    "MK_CAT_L": 2,        # aux: 1=right, 2=root (port 0 faces left)
    "MK_CAT_R_BS": 1,     # payload: (m, k, tb), aux: 1=root
    "MK_CAT_R_GEN": 2,    # payload: (lo, ts, sh, dp), aux: 1=left_val, 2=root
    "MK_CAT_R_CAT": 3,    # payload: (lo, ts, sh, dp, dp_l, dp_r, l_bs, r_bs), aux: 1=al, 2=ar, 3=root
    "MK_CAT_R_LIFT": 2,   # payload: (d, lo, ts, sh, dp), aux: 1=left_child, 2=root

    # === Pure Lafont Dyadic Bit-Stream Constructors (port 0 faces UP) ===
    "BIT_END": 0,         # 1^infinity
    "BIT_RUN": 1,         # payload: (bit, cnt), aux: 1=tail
    "BIT_CONS": 1,        # payload: (bit, cnt), port 0 faces tail, aux: 1=root
    "BIT_DUP": 2,         # port 0 faces BitStream, aux: 1=out1, 2=out2
    "BIT_ERA": 0,         # port 0 faces BitStream

    # === Pure Lafont Dyadic Point & Boolean Results (port 0 faces UP) ===
    "POINT": 1,           # payload: (s,), aux: 1=stk
    "BOOL": 0,            # payload: (val: bool,)

    # === Pure Lafont Evaluators & Continuations (port 0 faces DOWN) ===
    "EVAL": 2,            # payload: (s, rev_flag), aux: 1=stk, 2=out
    "EVAL_CONT": 2,       # payload: (rev_flag,), aux: 1=second_rope, 2=out
    "EVAL_SHIFT_OUT": 1,  # payload: (delta,), aux: 1=out
    "EVAL_POP": 1,        # payload: (m, k), aux: 1=out
    "EVAL_POP_Z": 1,      # payload: (m, k, lz), aux: 1=out
    "EVAL_POW_STEP": 2,   # payload: (exp_rem, rev_flag, s0), aux: 1=base_copy, 2=out

    # === Pure Lafont Query Agents (port 0 faces DOWN) ===
    "Q_BETA": 1,          # aux: 1=out
    "Q_BETA_CHK": 1,      # aux: 1=out (waits for POINT -> BOOL(s == 0))
    "Q_BASE_FIX": 1,      # aux: 1=out (decides g(0, eps) == (0, eps) in strict binary Lafont!)
    "Q_BASE_FIX_CHK": 1,  # aux: 1=out (waits for POINT -> checks s == 0 & stk == 1^inf)
    "Q_BASE_FIX_BITS": 1, # aux: 1=out (checks stk == 1^inf)
    "Q_DUP_L": 2,         # aux: 1=rope_b, 2=out (port 0 faces rope_a)
    "Q_DUP_WAIT_A": 2,    # aux: 1=rope_b, 2=out
    "Q_DUP_WAIT_B": 2,    # payload: (s_a,), aux: 1=stk_a, 2=out
    "Q_DUP_JOIN": 2,      # aux: 1=pt_b_wait, 2=out (port 0 waits for POINT_a in parallel twin_coalesce!)
    "EQ_BITS_L": 2,       # aux: 1=stk_b, 2=out
    "EQ_BITS_R": 2,       # payload: (tag_a, bit_a, cnt_a), aux: 1=tail_a, 2=out
}

VAL_TAGS = frozenset(("VAL_ID", "VAL_BSHIFT", "VAL_CAT", "VAL_REV", "VAL_LIFT", "VAL_POW"))
BIT_VAL_TAGS = frozenset(("BIT_END", "BIT_RUN"))


class L1StepLimitError(Exception):
    """Raised when a Layer-1 net exceeds the configured step cap (e.g. exponential blowup)."""
    pass


@dataclass
class Agent:
    nid: int
    tag: str
    payload: Tuple[Any, ...]
    ports: List[Optional[PortRef]]


@dataclass
class L1Stats:
    total_steps: int = 0
    build_simp_steps: int = 0
    eval_steps: int = 0
    bit_steps: int = 0
    meta_dup_copy_steps: int = 0
    meta_era_gc_steps: int = 0
    transport_steps: int = 0
    pow_jump_steps: int = 0
    bbox_skips: int = 0
    loop_cancel_hits: int = 0
    single_owner_rotations: int = 0
    twin_wire_folds: int = 0
    twin_query_coalesces: int = 0
    era_dup_cancels: int = 0
    peak_live_nodes: int = 0
    total_allocated: int = 0
    step_limit_hit: bool = False


class LafontL1Net:
    """Explicit graph-rewriting Pure Binary-Principal-Port Lafont Layer-1 Net Simulator."""

    def __init__(
        self,
        strategy: str = "pure_naive",
        *,
        schedule: str = "demand",
        seed: int = 0,
        step_limit: int = 2_000_000,
        era_cancel_dup: bool = False,
        eager_atomic_dup: bool = True,
    ) -> None:
        if strategy not in ("pure_naive", "pure_cbn_broadcast", "pure_transport_net", "twin_coalesce"):
            raise ValueError(f"Unknown strategy: {strategy}")
        self.strategy = strategy
        self.schedule = schedule  # "demand" | "eager" | "fifo" | "lifo" | "random"
        self.rng = random.Random(seed)
        self.step_limit = step_limit
        self.era_cancel_dup = era_cancel_dup
        self.eager_atomic_dup = eager_atomic_dup

        self.use_bbox = strategy != "pure_naive"
        self.use_cbn = strategy != "pure_naive"
        self.use_transport = strategy in ("pure_transport_net", "twin_coalesce")
        self.use_twin = strategy == "twin_coalesce"

        self.agents: Dict[int, Agent] = {}
        self._next_nid: int = 1
        self._live_l1_count: int = 0

        self.active_pairs: Set[Tuple[int, int]] = set()
        self._high_q: Deque[Tuple[int, int]] = deque()
        self._dup_q: Deque[Tuple[int, int]] = deque()
        self._all_fifo: Deque[Tuple[int, int]] = deque()

        self.stats = L1Stats()

    # =========================================================================
    # Low-Level Graph Primitives (1-to-1 Wires & Active Pairs)
    # =========================================================================

    def alloc(self, tag: str, payload: Tuple[Any, ...] = ()) -> int:
        nid = self._next_nid
        self._next_nid += 1
        arity = AGENT_ARITY[tag]
        self.agents[nid] = Agent(nid=nid, tag=tag, payload=payload, ports=[None] * (1 + arity))
        if tag != "EXT":
            self._live_l1_count += 1
            self.stats.total_allocated += 1
            if self._live_l1_count > self.stats.peak_live_nodes:
                self.stats.peak_live_nodes = self._live_l1_count
        return nid

    def _free(self, nid: int) -> Agent:
        ag = self.agents.pop(nid)
        if ag.tag != "EXT":
            self._live_l1_count -= 1
        return ag

    def _pair_key(self, a: int, b: int) -> Tuple[int, int]:
        return (a, b) if a < b else (b, a)

    def _remove_active(self, a: int, b: int) -> None:
        self.active_pairs.discard(self._pair_key(a, b))

    def connect(self, p1: PortRef, p2: PortRef) -> None:
        a, pa = p1
        b, pb = p2
        assert a != b or pa != pb, f"Self-loop on port {p1}"
        ag_a = self.agents[a]
        ag_b = self.agents[b]
        ag_a.ports[pa] = p2
        ag_b.ports[pb] = p1
        if pa == 0 and pb == 0 and ag_a.tag != "EXT" and ag_b.tag != "EXT":
            pk = self._pair_key(a, b)
            if pk not in self.active_pairs:
                self.active_pairs.add(pk)
                self._all_fifo.append(pk)
                if ag_a.tag == "DUP" or ag_b.tag == "DUP":
                    other = ag_b if ag_a.tag == "DUP" else ag_a
                    is_tiny_val = (
                        other.tag in ("VAL_ID", "VAL_BSHIFT")
                        or (
                            self.use_transport
                            and other.tag == "VAL_CAT"
                            and other.payload[4] <= 2
                            and other.payload[7] is not None
                            and other.payload[8] is not None
                        )
                    )
                    if self.eager_atomic_dup and is_tiny_val:
                        self._high_q.append(pk)
                    else:
                        self._dup_q.append(pk)
                else:
                    self._high_q.append(pk)

    def disconnect_port(self, nid: int, pidx: int) -> Optional[PortRef]:
        ag = self.agents[nid]
        mate = ag.ports[pidx]
        if mate is None:
            return None
        ag.ports[pidx] = None
        m_id, m_p = mate
        if m_id in self.agents:
            self.agents[m_id].ports[m_p] = None
            if pidx == 0 and m_p == 0:
                self._remove_active(nid, m_id)
        return mate

    def _take_aux(self, nid: int) -> List[PortRef]:
        ag = self.agents[nid]
        res: List[PortRef] = []
        for i in range(1, len(ag.ports)):
            m = self.disconnect_port(nid, i)
            assert m is not None, f"Dangling aux port {i} on {ag.tag}#{nid}"
            res.append(m)
        return res

    def make_ext(self) -> int:
        return self.alloc("EXT")

    def free_ext(self, ext_id: int) -> Optional[PortRef]:
        m = self.disconnect_port(ext_id, 0)
        self._free(ext_id)
        return m

    @property
    def live_l1_nodes(self) -> int:
        return self._live_l1_count

    def count_parked_gc(self) -> int:
        """Count live ERA/BIT_ERA agents currently parked on non-principal ports (strict Lafont audit)."""
        return sum(1 for ag in self.agents.values() if ag.tag in ("ERA", "BIT_ERA"))

    def audit_net(self) -> Tuple[bool, str]:
        """Verify 1-to-1 wire symmetry and zero dangling ports across the entire Layer-1 net."""
        l1_cnt = 0
        for nid, ag in self.agents.items():
            if ag.tag != "EXT":
                l1_cnt += 1
            for pi, mate in enumerate(ag.ports):
                if mate is None:
                    return False, f"Dangling port ({nid},{pi}) on {ag.tag}"
                mid, mp = mate
                if mid not in self.agents:
                    return False, f"Wire to freed agent {mid} from ({nid},{pi})"
                back = self.agents[mid].ports[mp]
                if back != (nid, pi):
                    return False, f"Asymmetric wire ({nid},{pi}) -> ({mid},{mp}) -> {back}"
        if l1_cnt != self._live_l1_count:
            return False, f"Live count mismatch: {l1_cnt} vs {self._live_l1_count}"
        return True, "OK"

    # =========================================================================
    # Layer-0 -> Layer-1 Interface Constructors
    # =========================================================================

    def new_id(self) -> int:
        ext = self.make_ext()
        v = self.alloc("VAL_ID")
        self.connect((ext, 0), (v, 0))
        return ext

    def new_bshift(self, m: int, k: int, towards_b: bool) -> int:
        ext = self.make_ext()
        v = self.alloc("VAL_ID") if k <= 0 else self.alloc("VAL_BSHIFT", (m, k, towards_b))
        self.connect((ext, 0), (v, 0))
        return ext

    def dup_handle(self, ext: int) -> Tuple[int, int]:
        """Consume `ext`, insert a pure Lafont `DUP` node, return `(ext1, ext2)`."""
        target = self.free_ext(ext)
        assert target is not None
        d = self.alloc("DUP")
        e1, e2 = self.make_ext(), self.make_ext()
        self.connect((d, 0), target)
        self.connect((d, 1), (e1, 0))
        self.connect((d, 2), (e2, 0))
        return e1, e2

    def drop_handle(self, ext: int) -> None:
        """Consume `ext` and attach a pure Lafont `ERA` agent."""
        target = self.free_ext(ext)
        assert target is not None
        self._attach_era(target)

    def compose_handles(self, ext_a: int, ext_b: int) -> int:
        pa = self.free_ext(ext_a)
        pb = self.free_ext(ext_b)
        assert pa is not None and pb is not None

        if self.use_twin:
            folded = self._try_twin_wire_compose(pa, pb)
            if folded is not None:
                return folded

        ext_out = self.make_ext()
        if not self.use_cbn:
            cat = self.alloc("VAL_CAT", (0, INF, 0, False, 1, 0, 0, None, None))
            self.connect((cat, 0), (ext_out, 0))
            self.connect((cat, 1), pa)
            self.connect((cat, 2), pb)
            return ext_out

        mk = self.alloc("MK_CAT_L")
        self.connect((mk, 0), pa)
        self.connect((mk, 1), pb)
        self.connect((mk, 2), (ext_out, 0))
        return ext_out

    def _try_twin_wire_compose(self, pa: PortRef, pb: PortRef) -> Optional[int]:
        """EXPLICIT RELAXATION (R1): Twin-wire coalescing on two aux ports of the same `DUP`."""
        aid, ap = pa
        bid, bp = pb
        ag_a = self.agents[aid]
        ag_b = self.agents[bid]
        # Case 1: Cat(dup.1, dup.2) -> Pow(child, 2)
        if ag_a.tag == "DUP" and aid == bid and {ap, bp} == {1, 2}:
            child = self.disconnect_port(aid, 0)
            self._free(aid)
            assert child is not None
            self.stats.twin_wire_folds += 1
            self.stats.total_steps += 1
            ext_out = self.make_ext()
            mk = self.alloc("MK_POW", (2,))
            self.connect((mk, 0), child)
            self.connect((mk, 1), (ext_out, 0))
            return ext_out
        # Case 2: Cat(dup.1, VAL_REV(dup.2)) or Cat(VAL_REV(dup.1), dup.2) -> ID + ERA(child)
        if ag_a.tag == "DUP" and ap in (1, 2) and ag_b.tag == "VAL_REV" and bp == 0:
            rev_ch = ag_b.ports[1]
            if rev_ch is not None and rev_ch[0] == aid and rev_ch[1] == (2 if ap == 1 else 1):
                self.disconnect_port(bid, 1)
                self._free(bid)
                child = self.disconnect_port(aid, 0)
                self._free(aid)
                assert child is not None
                self._attach_era(child)
                self.stats.twin_wire_folds += 1
                self.stats.total_steps += 1
                return self.new_id()
        if ag_b.tag == "DUP" and bp in (1, 2) and ag_a.tag == "VAL_REV" and ap == 0:
            rev_ch = ag_a.ports[1]
            if rev_ch is not None and rev_ch[0] == bid and rev_ch[1] == (2 if bp == 1 else 1):
                self.disconnect_port(aid, 1)
                self._free(aid)
                child = self.disconnect_port(bid, 0)
                self._free(bid)
                assert child is not None
                self._attach_era(child)
                self.stats.twin_wire_folds += 1
                self.stats.total_steps += 1
                return self.new_id()
        # Case 3: Cat(VAL_POW(e, dup.1), dup.2) -> Pow(child, e + 1) (and symmetric / pow+pow)
        if ag_a.tag == "VAL_POW" and ap == 0 and ag_b.tag == "DUP" and bp in (1, 2):
            pc = ag_a.ports[1]
            if pc is not None and pc[0] == bid and pc[1] == (2 if bp == 1 else 1):
                e = ag_a.payload[0]
                self.disconnect_port(aid, 1)
                self._free(aid)
                child = self.disconnect_port(bid, 0)
                self._free(bid)
                assert child is not None
                self.stats.twin_wire_folds += 1
                self.stats.total_steps += 1
                ext_out = self.make_ext()
                mk = self.alloc("MK_POW", (e + 1,))
                self.connect((mk, 0), child)
                self.connect((mk, 1), (ext_out, 0))
                return ext_out
        if ag_b.tag == "VAL_POW" and bp == 0 and ag_a.tag == "DUP" and ap in (1, 2):
            pc = ag_b.ports[1]
            if pc is not None and pc[0] == aid and pc[1] == (2 if ap == 1 else 1):
                e = ag_b.payload[0]
                self.disconnect_port(bid, 1)
                self._free(bid)
                child = self.disconnect_port(aid, 0)
                self._free(aid)
                assert child is not None
                self.stats.twin_wire_folds += 1
                self.stats.total_steps += 1
                ext_out = self.make_ext()
                mk = self.alloc("MK_POW", (e + 1,))
                self.connect((mk, 0), child)
                self.connect((mk, 1), (ext_out, 0))
                return ext_out
        if ag_a.tag == "VAL_POW" and ap == 0 and ag_b.tag == "VAL_POW" and bp == 0:
            ca, cb = ag_a.ports[1], ag_b.ports[1]
            if ca is not None and cb is not None and ca[0] == cb[0] and self.agents[ca[0]].tag == "DUP" and {ca[1], cb[1]} == {1, 2}:
                ea, eb = ag_a.payload[0], ag_b.payload[0]
                did = ca[0]
                self.disconnect_port(aid, 1)
                self.disconnect_port(bid, 1)
                self._free(aid)
                self._free(bid)
                child = self.disconnect_port(did, 0)
                self._free(did)
                assert child is not None
                self.stats.twin_wire_folds += 1
                self.stats.total_steps += 1
                ext_out = self.make_ext()
                mk = self.alloc("MK_POW", (ea + eb,))
                self.connect((mk, 0), child)
                self.connect((mk, 1), (ext_out, 0))
                return ext_out
        return None

    def inv_handle(self, ext: int) -> int:
        p = self.free_ext(ext)
        assert p is not None
        ext_out = self.make_ext()
        if not self.use_cbn:
            rv = self.alloc("VAL_REV", (0, INF, 0, False, 1))
            self.connect((rv, 0), (ext_out, 0))
            self.connect((rv, 1), p)
            return ext_out
        mk = self.alloc("MK_REV")
        self.connect((mk, 0), p)
        self.connect((mk, 1), (ext_out, 0))
        return ext_out

    def lift_handle(self, ext: int, d: int) -> int:
        if d <= 0:
            return ext
        p = self.free_ext(ext)
        assert p is not None
        ext_out = self.make_ext()
        if not self.use_cbn:
            lf = self.alloc("VAL_LIFT", (d, 0, INF, 0, False, 1))
            self.connect((lf, 0), (ext_out, 0))
            self.connect((lf, 1), p)
            return ext_out
        mk = self.alloc("MK_LIFT", (d,))
        self.connect((mk, 0), p)
        self.connect((mk, 1), (ext_out, 0))
        return ext_out

    def pow_handle(self, ext: int, exp: int) -> int:
        if exp == 0:
            self.drop_handle(ext)
            return self.new_id()
        if exp == 1:
            return ext
        if exp < 0:
            return self.pow_handle(self.inv_handle(ext), -exp)
        p = self.free_ext(ext)
        assert p is not None
        ext_out = self.make_ext()
        if not self.use_cbn:
            pw = self.alloc("VAL_POW", (exp, 0, INF, 0, False, 1))
            self.connect((pw, 0), (ext_out, 0))
            self.connect((pw, 1), p)
            return ext_out
        mk = self.alloc("MK_POW", (exp,))
        self.connect((mk, 0), p)
        self.connect((mk, 1), (ext_out, 0))
        return ext_out

    # =========================================================================
    # Query Execution (`QueryBeta`, `QueryDup`, Direct `EvalPoint`)
    # =========================================================================

    def query_beta_slot0(self, ext: int) -> bool:
        p = self.free_ext(ext)
        assert p is not None
        out_ext = self.make_ext()
        qb = self.alloc("Q_BETA")
        self.connect((qb, 0), p)
        self.connect((qb, 1), (out_ext, 0))
        self.reduce_until_ext_ready(out_ext, expected_tags=("BOOL",))
        ans_port = self.free_ext(out_ext)
        assert ans_port is not None
        ans_ag = self._free(ans_port[0])
        assert ans_ag.tag == "BOOL"
        return bool(ans_ag.payload[0])

    def query_dup_eq(self, ext_a: int, ext_b: int) -> bool:
        if self.use_twin:
            # In twin_coalesce mode, first test if ext_a and ext_b are twin aux ports of the same DUP!
            pa = self.free_ext(ext_a)
            pb = self.free_ext(ext_b)
            assert pa is not None and pb is not None
            if pa[0] == pb[0] and self.agents[pa[0]].tag == "DUP" and {pa[1], pb[1]} == {1, 2}:
                child = self.disconnect_port(pa[0], 0)
                self._free(pa[0])
                assert child is not None
                self._attach_era(child)
                self.stats.twin_query_coalesces += 1
                self.stats.total_steps += 1
                return True
            # Launch BOTH EVAL(0, False, BIT_END) in parallel so shared DUP ancestors receive twin EVALs!
            out_ext = self.make_ext()
            be_a = self.alloc("BIT_END")
            be_b = self.alloc("BIT_END")
            ev_a = self.alloc("EVAL", (0, False))
            ev_b = self.alloc("EVAL", (0, False))
            jn = self.alloc("Q_DUP_JOIN")
            self.connect((ev_a, 0), pa)
            self.connect((ev_a, 1), (be_a, 0))
            self.connect((ev_a, 2), (jn, 0))
            self.connect((ev_b, 0), pb)
            self.connect((ev_b, 1), (be_b, 0))
            self.connect((ev_b, 2), (jn, 1))
            self.connect((jn, 2), (out_ext, 0))
            self.reduce_until_ext_ready(out_ext, expected_tags=("BOOL",))
            ans_port = self.free_ext(out_ext)
            assert ans_port is not None
            ans_ag = self._free(ans_port[0])
            assert ans_ag.tag == "BOOL"
            return bool(ans_ag.payload[0])

        if self.use_transport:
            # Pure-Transport-Net: form W_loop = Cat(a, Rev(b)) and test W_loop(0,eps)==(0,eps)
            # via strict binary Lafont agent `Q_BASE_FIX`!
            w_loop = self.compose_handles(ext_a, self.inv_handle(ext_b))
            pw = self.free_ext(w_loop)
            assert pw is not None
            out_ext = self.make_ext()
            qf = self.alloc("Q_BASE_FIX")
            self.connect((qf, 0), pw)
            self.connect((qf, 1), (out_ext, 0))
            self.reduce_until_ext_ready(out_ext, expected_tags=("BOOL",))
            ans_port = self.free_ext(out_ext)
            assert ans_port is not None
            ans_ag = self._free(ans_port[0])
            assert ans_ag.tag == "BOOL"
            return bool(ans_ag.payload[0])

        pa = self.free_ext(ext_a)
        pb = self.free_ext(ext_b)
        assert pa is not None and pb is not None
        out_ext = self.make_ext()
        qd = self.alloc("Q_DUP_L")
        self.connect((qd, 0), pa)
        self.connect((qd, 1), pb)
        self.connect((qd, 2), (out_ext, 0))
        self.reduce_until_ext_ready(out_ext, expected_tags=("BOOL",))
        ans_port = self.free_ext(out_ext)
        assert ans_port is not None
        ans_ag = self._free(ans_port[0])
        assert ans_ag.tag == "BOOL"
        return bool(ans_ag.payload[0])

    def eval_point_raw(
        self, ext_w: int, s: int, runs: Tuple[Tuple[int, int], ...] = (),
    ) -> Tuple[int, Tuple[Tuple[int, int], ...]]:
        """Evaluate `ext_w` on `(s, runs)` purely in Layer 1, returning `(s_out, runs_out)`."""
        pw = self.free_ext(ext_w)
        assert pw is not None
        stk_port = self._build_bit_chain(runs)
        out_ext = self.make_ext()
        ev = self.alloc("EVAL", (s, False))
        self.connect((ev, 0), pw)
        self.connect((ev, 1), stk_port)
        self.connect((ev, 2), (out_ext, 0))
        self.reduce_until_ext_ready(out_ext, expected_tags=("POINT",))
        pt_port = self.free_ext(out_ext)
        assert pt_port is not None
        pt_id = pt_port[0]
        pt_ag = self.agents[pt_id]
        assert pt_ag.tag == "POINT"
        s_out = int(pt_ag.payload[0])
        stk_head = self.disconnect_port(pt_id, 1)
        self._free(pt_id)
        assert stk_head is not None
        out_runs = self._drain_bit_chain(stk_head)
        return s_out, out_runs

    def _build_bit_chain(self, runs: Tuple[Tuple[int, int], ...]) -> PortRef:
        cur: PortRef = (self.alloc("BIT_END"), 0)
        for bit, cnt in reversed(runs):
            if cnt <= 0:
                continue
            nd = self.alloc("BIT_RUN", (bit, cnt))
            self.connect((nd, 1), cur)
            cur = (nd, 0)
        return cur

    def _drain_bit_chain(self, head: PortRef) -> Tuple[Tuple[int, int], ...]:
        ext_tmp = self.make_ext()
        self.connect((ext_tmp, 0), head)
        self.reduce_until_ext_ready(ext_tmp, expected_tags=("BIT_END", "BIT_RUN"))
        cur = self.free_ext(ext_tmp)
        runs: List[Tuple[int, int]] = []
        while cur is not None:
            nid, _ = cur
            ag = self.agents[nid]
            if ag.tag == "BIT_END":
                self._free(nid)
                break
            if ag.tag == "BIT_RUN":
                b, c = ag.payload
                nxt = self.disconnect_port(nid, 1)
                self._free(nid)
                if runs and runs[-1][0] == b:
                    runs[-1] = (b, runs[-1][1] + c)
                else:
                    runs.append((b, c))
                if nxt is not None:
                    ext_n = self.make_ext()
                    self.connect((ext_n, 0), nxt)
                    self.reduce_until_ext_ready(ext_n, expected_tags=("BIT_END", "BIT_RUN"))
                    cur = self.free_ext(ext_n)
                else:
                    cur = None
            else:
                raise RuntimeError(f"Unexpected bit node {ag.tag} while draining")
        while runs and runs[-1][0] == 1:
            runs.pop()
        return tuple(runs)

    # =========================================================================
    # Scheduler (Demand-Driven, Eager, FIFO, LIFO, Randomized Confluence!)
    # =========================================================================

    def normalize_step_boundary(self) -> None:
        if self.schedule in ("eager", "fifo", "lifo", "random"):
            self.reduce_all_active()
            return
        while self._high_q:
            pk = self._high_q.popleft()
            if pk in self.active_pairs:
                self._fire_pair(pk)

    def _wake_dup_blocking(self, start_port: PortRef) -> bool:
        visited: Set[int] = set()
        queue: Deque[int] = deque([start_port[0]])
        while queue:
            nid = queue.popleft()
            if nid in visited or nid not in self.agents:
                continue
            visited.add(nid)
            ag = self.agents[nid]
            if ag.tag == "DUP":
                m0 = ag.ports[0]
                if m0 is not None:
                    pk = self._pair_key(nid, m0[0])
                    if pk in self.active_pairs:
                        if self.use_twin and self._try_twin_query_coalesce(nid):
                            return True
                        self._fire_pair(pk)
                        return True
                    queue.append(m0[0])
                continue
            m0 = ag.ports[0]
            if m0 is not None and m0[0] not in visited:
                queue.append(m0[0])
            if ag.tag not in VAL_TAGS and ag.tag not in BIT_VAL_TAGS:
                for p in ag.ports[1:]:
                    if p is not None and p[0] not in visited:
                        queue.append(p[0])
        return False

    def _try_twin_query_coalesce(self, dup_id: int) -> bool:
        """EXPLICIT RELAXATION (R2): Coalesce two IDENTICAL `EVAL`s waiting on `(dup.1, dup.2)`."""
        dup_ag = self.agents[dup_id]
        m1, m2 = dup_ag.ports[1], dup_ag.ports[2]
        if m1 is None or m2 is None:
            return False
        a1, a2 = self.agents[m1[0]], self.agents[m2[0]]
        if a1.tag != "EVAL" or a2.tag != "EVAL" or m1[1] != 0 or m2[1] != 0:
            return False
        if a1.payload != a2.payload:
            return False
        stk1, stk2 = a1.ports[1], a2.ports[1]
        if stk1 is None or stk2 is None or not self._bits_struct_eq(stk1, stk2):
            return False
        child = self.disconnect_port(dup_id, 0)
        self.disconnect_port(dup_id, 1)
        self.disconnect_port(dup_id, 2)
        self._free(dup_id)
        out1 = self.disconnect_port(a1.nid, 2)
        stk2_p = self.disconnect_port(a2.nid, 1)
        out2 = self.disconnect_port(a2.nid, 2)
        self._free(a2.nid)
        assert child is not None and out1 is not None and out2 is not None and stk2_p is not None
        bera = self.alloc("BIT_ERA")
        self.connect((bera, 0), stk2_p)
        pdup = self.alloc("DUP")
        self.connect((a1.nid, 0), child)
        self.connect((a1.nid, 2), (pdup, 0))
        self.connect((pdup, 1), out1)
        self.connect((pdup, 2), out2)
        self.stats.twin_query_coalesces += 1
        self.stats.total_steps += 1
        return True

    def _bits_struct_eq(self, p1: PortRef, p2: PortRef, budget: int = 32) -> bool:
        c1: Optional[PortRef] = p1
        c2: Optional[PortRef] = p2
        steps = 0
        while c1 is not None and c2 is not None and steps < budget:
            steps += 1
            a1, a2 = self.agents[c1[0]], self.agents[c2[0]]
            if a1.tag != a2.tag or a1.payload != a2.payload:
                return False
            if a1.tag == "BIT_END":
                return True
            if a1.tag != "BIT_RUN":
                return False
            c1, c2 = a1.ports[1], a2.ports[1]
        return False

    def reduce_until_ext_ready(self, ext_id: int, expected_tags: Tuple[str, ...]) -> None:
        while True:
            mate = self.agents[ext_id].ports[0]
            if mate is not None and mate[1] == 0 and self.agents[mate[0]].tag in expected_tags:
                return
            if self.schedule in ("fifo", "lifo", "random", "eager"):
                if not self.active_pairs:
                    raise RuntimeError(f"Deadlock waiting for {expected_tags} on EXT#{ext_id}")
                pk = self._pick_any_pair()
                self._fire_pair(pk)
            else:
                if self._high_q:
                    pk = self._high_q.popleft()
                    if pk in self.active_pairs:
                        self._fire_pair(pk)
                    continue
                if self._wake_dup_blocking((ext_id, 0)):
                    continue
                if self.active_pairs:
                    pk = self._pick_any_pair()
                    self._fire_pair(pk)
                else:
                    raise RuntimeError(f"Deadlock waiting for {expected_tags} on EXT#{ext_id}")

    def reduce_all_active(self) -> None:
        while self.active_pairs:
            pk = self._pick_any_pair()
            self._fire_pair(pk)

    def _pick_any_pair(self) -> Tuple[int, int]:
        if self.schedule == "random":
            return self.rng.choice(sorted(self.active_pairs))
        if self.schedule == "lifo":
            while self._all_fifo:
                pk = self._all_fifo.pop()
                if pk in self.active_pairs:
                    return pk
            return max(self.active_pairs)
        while self._all_fifo:
            pk = self._all_fifo.popleft()
            if pk in self.active_pairs:
                return pk
        return min(self.active_pairs)

    # =========================================================================
    # Pure `NUM` Metadata Extractor (Reads ONLY `val.tag` and `val.payload`!)
    # =========================================================================

    @staticmethod
    def _val_ends(vt: str, pv: Tuple[Any, ...]) -> Tuple[Optional[Tuple[int, int, bool]], Optional[Tuple[int, int, bool]]]:
        """Return `(l_bs, r_bs)` boundary BShift `NUM` metadata strictly from `(vt, pv)`."""
        if vt == "VAL_BSHIFT":
            return pv, pv  # type: ignore[return-value]
        if vt == "VAL_CAT":
            return pv[7], pv[8]
        return None, None

    @staticmethod
    def _val_meta(vt: str, pv: Tuple[Any, ...]) -> Tuple[int, int, int, int]:
        """Return `(lo, ts, sh, depth_est)` strictly from `(vt, pv)`."""
        if vt == "VAL_ID":
            return INF, 0, 0, 0
        if vt == "VAL_BSHIFT":
            m, k, tb = pv
            ts, sh = (m + k + 1, -k) if tb else (m + 1, k)
            return m, ts, sh, 1
        if vt == "VAL_CAT":
            return pv[0], pv[1], pv[2], pv[4]
        if vt == "VAL_REV":
            return pv[0], pv[1], pv[2], pv[4]
        if vt == "VAL_LIFT":
            return pv[1], pv[2], pv[3], pv[5]
        if vt == "VAL_POW":
            return pv[1], pv[2], pv[3], pv[5]
        raise RuntimeError(f"Not a VAL tag: {vt}")

    def _attach_era(self, p: PortRef) -> None:
        if self.era_cancel_dup:
            m_id, m_p = p
            m_ag = self.agents[m_id]
            if m_ag.tag == "DUP" and m_p in (1, 2):
                other_p = 2 if m_p == 1 else 1
                child = self.disconnect_port(m_id, 0)
                surv = self.disconnect_port(m_id, other_p)
                self._free(m_id)
                assert child is not None and surv is not None
                self.connect(child, surv)
                self.stats.era_dup_cancels += 1
                self.stats.meta_era_gc_steps += 1
                self.stats.total_steps += 1
                return
        e = self.alloc("ERA")
        self.connect((e, 0), p)

    # =========================================================================
    # Master Active-Pair Dispatcher (100% Principal-to-Principal Binary Lafont!)
    # =========================================================================

    def _fire_pair(self, pk: Tuple[int, int]) -> None:
        self.active_pairs.remove(pk)
        if self.stats.total_steps >= self.step_limit:
            self.stats.step_limit_hit = True
            raise L1StepLimitError(f"Step limit {self.step_limit} exceeded")
        self.stats.total_steps += 1

        a_id, b_id = pk
        ag_a, ag_b = self.agents[a_id], self.agents[b_id]
        if ag_a.tag in VAL_TAGS or ag_a.tag in BIT_VAL_TAGS or ag_a.tag == "POINT":
            op, val = ag_b, ag_a
        else:
            op, val = ag_a, ag_b

        ot, vt = op.tag, val.tag

        # 1. Pure Lafont ERA
        if ot == "ERA":
            self.stats.meta_era_gc_steps += 1
            aux_v = self._take_aux(val.nid)
            self._free(op.nid)
            self._free(val.nid)
            if vt == "POINT":
                be = self.alloc("BIT_ERA")
                self.connect((be, 0), aux_v[0])
                return
            for p in aux_v:
                self._attach_era(p)
            return

        if ot == "BIT_ERA":
            self.stats.meta_era_gc_steps += 1
            aux_v = self._take_aux(val.nid)
            self._free(op.nid)
            self._free(val.nid)
            for p in aux_v:
                be = self.alloc("BIT_ERA")
                self.connect((be, 0), p)
            return

        # 2. Pure Lafont DUP
        if ot == "DUP":
            self.stats.meta_dup_copy_steps += 1
            out1, out2 = self._take_aux(op.nid)
            aux_v = self._take_aux(val.nid)
            pv = val.payload
            self._free(op.nid)
            self._free(val.nid)
            if vt == "POINT":
                p1 = self.alloc("POINT", pv)
                p2 = self.alloc("POINT", pv)
                bd = self.alloc("BIT_DUP")
                self.connect((p1, 0), out1)
                self.connect((p2, 0), out2)
                self.connect((bd, 0), aux_v[0])
                self.connect((bd, 1), (p1, 1))
                self.connect((bd, 2), (p2, 1))
                return
            v1 = self.alloc(vt, pv)
            v2 = self.alloc(vt, pv)
            self.connect((v1, 0), out1)
            self.connect((v2, 0), out2)
            for idx, cp in enumerate(aux_v, start=1):
                d = self.alloc("DUP")
                self.connect((d, 0), cp)
                self.connect((d, 1), (v1, idx))
                self.connect((d, 2), (v2, idx))
            return

        if ot == "BIT_DUP":
            self.stats.meta_dup_copy_steps += 1
            out1, out2 = self._take_aux(op.nid)
            aux_v = self._take_aux(val.nid)
            pv = val.payload
            self._free(op.nid)
            self._free(val.nid)
            v1 = self.alloc(vt, pv)
            v2 = self.alloc(vt, pv)
            self.connect((v1, 0), out1)
            self.connect((v2, 0), out2)
            for idx, cp in enumerate(aux_v, start=1):
                bd = self.alloc("BIT_DUP")
                self.connect((bd, 0), cp)
                self.connect((bd, 1), (v1, idx))
                self.connect((bd, 2), (v2, idx))
            return

        # 3. Pure Lafont BIT_CONS
        if ot == "BIT_CONS":
            self.stats.bit_steps += 1
            bit, cnt = op.payload
            (root_p,) = self._take_aux(op.nid)
            aux_v = self._take_aux(val.nid)
            pv = val.payload
            self._free(op.nid)
            self._free(val.nid)
            if cnt <= 0:
                vn = self.alloc(vt, pv)
                for idx, cp in enumerate(aux_v, start=1):
                    self.connect((vn, idx), cp)
                self.connect((vn, 0), root_p)
                return
            if vt == "BIT_END":
                if bit == 1:
                    be = self.alloc("BIT_END")
                    self.connect((be, 0), root_p)
                else:
                    br = self.alloc("BIT_RUN", (0, cnt))
                    be = self.alloc("BIT_END")
                    self.connect((br, 0), root_p)
                    self.connect((br, 1), (be, 0))
                return
            if vt == "BIT_RUN":
                vb, vc = pv
                if vb == bit:
                    br = self.alloc("BIT_RUN", (bit, cnt + vc))
                    self.connect((br, 0), root_p)
                    self.connect((br, 1), aux_v[0])
                else:
                    br_t = self.alloc("BIT_RUN", (bit, cnt))
                    br_b = self.alloc("BIT_RUN", (vb, vc))
                    self.connect((br_t, 0), root_p)
                    self.connect((br_t, 1), (br_b, 0))
                    self.connect((br_b, 1), aux_v[0])
                return
            raise RuntimeError(f"Unhandled BIT_CONS >< {vt}")

        # 4. Call-by-Need Normalizers
        if ot == "MK_REV":
            self._rule_mk_rev(op, val)
            return
        if ot == "MK_LIFT":
            self._rule_mk_lift(op, val)
            return
        if ot == "MK_POW":
            self._rule_mk_pow(op, val)
            return
        if ot == "MK_CAT_L":
            self._rule_mk_cat_l(op, val)
            return
        if ot == "MK_CAT_R_BS":
            self._rule_mk_cat_r_bs(op, val)
            return
        if ot == "MK_CAT_R_GEN":
            self._rule_mk_cat_r_gen(op, val)
            return
        if ot == "MK_CAT_R_CAT":
            self._rule_mk_cat_r_cat(op, val)
            return
        if ot == "MK_CAT_R_LIFT":
            self._rule_mk_cat_r_lift(op, val)
            return

        # 5. Evaluators & Queries
        if ot == "EVAL":
            self._rule_eval(op, val)
            return
        if ot == "EVAL_CONT":
            self._rule_eval_cont(op, val)
            return
        if ot == "EVAL_SHIFT_OUT":
            self._rule_eval_shift_out(op, val)
            return
        if ot == "EVAL_POP":
            self._rule_eval_pop(op, val)
            return
        if ot == "EVAL_POP_Z":
            self._rule_eval_pop_z(op, val)
            return
        if ot == "EVAL_POW_STEP":
            self._rule_eval_pow_step(op, val)
            return
        if ot == "Q_BETA":
            self._rule_q_beta(op, val)
            return
        if ot == "Q_BETA_CHK":
            self._rule_q_beta_chk(op, val)
            return
        if ot == "Q_BASE_FIX":
            self._rule_q_base_fix(op, val)
            return
        if ot == "Q_BASE_FIX_CHK":
            self._rule_q_base_fix_chk(op, val)
            return
        if ot == "Q_BASE_FIX_BITS":
            self._rule_q_base_fix_bits(op, val)
            return
        if ot == "Q_DUP_L":
            self._rule_q_dup_l(op, val)
            return
        if ot == "Q_DUP_WAIT_A":
            self._rule_q_dup_wait_a(op, val)
            return
        if ot == "Q_DUP_WAIT_B":
            self._rule_q_dup_wait_b(op, val)
            return
        if ot == "Q_DUP_JOIN":
            self._rule_q_dup_join(op, val)
            return
        if ot == "EQ_BITS_L":
            self._rule_eq_bits_l(op, val)
            return
        if ot == "EQ_BITS_R":
            self._rule_eq_bits_r(op, val)
            return

        raise RuntimeError(f"Unhandled active pair: {ot} >< {vt}")

    # =========================================================================
    # In-Place Call-by-Need Normalizer Rules (100% Principal-to-Principal!)
    # =========================================================================

    def _bshifts_interact(
        self, b1: Tuple[int, int, bool], b2: Tuple[int, int, bool],
    ) -> bool:
        """True iff `b1 · b2` strictly merges, cancels, or canonically transports."""
        m1, k1, tb1 = b1
        m2, k2, tb2 = b2
        if m1 == m2:
            return True
        if not self.use_transport:
            return False
        # Bwd: push smaller m LEFT
        if (not tb1) and (not tb2) and m1 > m2:
            return True
        # Fwd: push smaller m LEFT (`x_{m1}^{-k1} · x_{m2}^{-k2} -> x_{m2}^{-k2} · x_{m1-k2}^{-k1}` when m1 >= m2 + k2 + 1)
        if tb1 and tb2 and m1 >= m2 + k2 + 1:
            return True
        # Mixed: push fwd (True) LEFT of bwd (False) when disjoint
        if (not tb1) and tb2 and (m1 >= m2 + k2 + 1 or m2 >= m1 + k1 + 1):
            return True
        return False

    def _mk_cat_val(
        self,
        lo1: int, ts1: int, sh1: int, dp1: int, l_bs: Optional[Tuple[int, int, bool]], left_p: PortRef,
        lo2: int, ts2: int, sh2: int, dp2: int, r_bs: Optional[Tuple[int, int, bool]], right_p: PortRef,
        root_p: PortRef,
    ) -> None:
        lo = lo1 if lo1 < lo2 else lo2
        ts = ts1 if ts1 > ts2 - sh1 else ts2 - sh1
        sh = sh1 + sh2
        dp = (dp1 if dp1 > dp2 else dp2) + 1
        cat = self.alloc("VAL_CAT", (lo, ts, sh, True, dp, dp1, dp2, l_bs, r_bs))
        self.connect((cat, 1), left_p)
        self.connect((cat, 2), right_p)
        self.connect((cat, 0), root_p)

    def _rule_mk_rev(self, op: Agent, val: Agent) -> None:
        self.stats.build_simp_steps += 1
        (root_p,) = self._take_aux(op.nid)
        aux_v = self._take_aux(val.nid)
        vt, pv = val.tag, val.payload
        self._free(op.nid)
        self._free(val.nid)

        if vt == "VAL_ID":
            v = self.alloc("VAL_ID")
            self.connect((v, 0), root_p)
            return
        if vt == "VAL_BSHIFT":
            m, k, tb = pv
            v = self.alloc("VAL_BSHIFT", (m, k, not tb))
            self.connect((v, 0), root_p)
            return
        if vt == "VAL_REV":
            self.connect(aux_v[0], root_p)
            return
        if vt == "VAL_LIFT":
            d = pv[0]
            mk_r = self.alloc("MK_REV")
            mk_l = self.alloc("MK_LIFT", (d,))
            self.connect((mk_r, 0), aux_v[0])
            self.connect((mk_r, 1), (mk_l, 0))
            self.connect((mk_l, 1), root_p)
            return
        if vt == "VAL_POW":
            e = pv[0]
            mk_r = self.alloc("MK_REV")
            mk_p = self.alloc("MK_POW", (e,))
            self.connect((mk_r, 0), aux_v[0])
            self.connect((mk_r, 1), (mk_p, 0))
            self.connect((mk_p, 1), root_p)
            return
        if vt == "VAL_CAT":
            # In Pure-Transport-Net, push MK_REV through a 3-node 2-BShift VAL_CAT (l_bs & r_bs both set -> O(1)!)
            if self.use_transport and pv[4] <= 2 and pv[7] is not None and pv[8] is not None:
                mk_r1 = self.alloc("MK_REV")
                mk_r2 = self.alloc("MK_REV")
                mk_c = self.alloc("MK_CAT_L")
                self.connect((mk_r1, 0), aux_v[1])
                self.connect((mk_r2, 0), aux_v[0])
                self.connect((mk_r1, 1), (mk_c, 0))
                self.connect((mk_r2, 1), (mk_c, 1))
                self.connect((mk_c, 2), root_p)
                return
            lo, ts, sh, _, dp = pv[0], pv[1], pv[2], pv[3], pv[4]
            c_new = self.alloc("VAL_CAT", pv)
            self.connect((c_new, 1), aux_v[0])
            self.connect((c_new, 2), aux_v[1])
            rv = self.alloc("VAL_REV", (lo, ts + sh, -sh, True, dp + 1))
            self.connect((rv, 1), (c_new, 0))
            self.connect((rv, 0), root_p)
            return
        raise RuntimeError(f"Unhandled MK_REV >< {vt}")

    def _rule_mk_lift(self, op: Agent, val: Agent) -> None:
        self.stats.build_simp_steps += 1
        (d,) = op.payload
        (root_p,) = self._take_aux(op.nid)
        aux_v = self._take_aux(val.nid)
        vt, pv = val.tag, val.payload
        self._free(op.nid)
        self._free(val.nid)

        if vt == "VAL_ID":
            v = self.alloc("VAL_ID")
            self.connect((v, 0), root_p)
            return
        if vt == "VAL_BSHIFT":
            m, k, tb = pv
            v = self.alloc("VAL_BSHIFT", (m + d, k, tb))
            self.connect((v, 0), root_p)
            return
        if vt == "VAL_LIFT":
            d2, lo, ts, sh, _, dp = pv
            lf = self.alloc("VAL_LIFT", (d + d2, lo + d, ts + d, sh, True, dp))
            self.connect((lf, 1), aux_v[0])
            self.connect((lf, 0), root_p)
            return
        if vt == "VAL_POW":
            e = pv[0]
            mk_l = self.alloc("MK_LIFT", (d,))
            mk_p = self.alloc("MK_POW", (e,))
            self.connect((mk_l, 0), aux_v[0])
            self.connect((mk_l, 1), (mk_p, 0))
            self.connect((mk_p, 1), root_p)
            return
        if vt in ("VAL_CAT", "VAL_REV"):
            if self.use_transport and vt == "VAL_CAT" and pv[4] <= 2 and pv[7] is not None and pv[8] is not None:
                mk_l1 = self.alloc("MK_LIFT", (d,))
                mk_l2 = self.alloc("MK_LIFT", (d,))
                mk_c = self.alloc("MK_CAT_L")
                self.connect((mk_l1, 0), aux_v[0])
                self.connect((mk_l2, 0), aux_v[1])
                self.connect((mk_l1, 1), (mk_c, 0))
                self.connect((mk_l2, 1), (mk_c, 1))
                self.connect((mk_c, 2), root_p)
                return
            lo, ts, sh, dp = self._val_meta(vt, pv)
            v_new = self.alloc(vt, pv)
            for idx, cp in enumerate(aux_v, start=1):
                self.connect((v_new, idx), cp)
            lf = self.alloc("VAL_LIFT", (d, lo + d, ts + d, sh, True, dp + 1))
            self.connect((lf, 1), (v_new, 0))
            self.connect((lf, 0), root_p)
            return
        raise RuntimeError(f"Unhandled MK_LIFT >< {vt}")

    def _rule_mk_pow(self, op: Agent, val: Agent) -> None:
        self.stats.build_simp_steps += 1
        (exp,) = op.payload
        (root_p,) = self._take_aux(op.nid)
        aux_v = self._take_aux(val.nid)
        vt, pv = val.tag, val.payload
        self._free(op.nid)
        self._free(val.nid)

        if exp == 0 or vt == "VAL_ID":
            for cp in aux_v:
                self._attach_era(cp)
            v = self.alloc("VAL_ID")
            self.connect((v, 0), root_p)
            return
        if exp == 1:
            v = self.alloc(vt, pv)
            for idx, cp in enumerate(aux_v, start=1):
                self.connect((v, idx), cp)
            self.connect((v, 0), root_p)
            return
        if vt == "VAL_BSHIFT":
            m, k, tb = pv
            v = self.alloc("VAL_BSHIFT", (m, k * exp, tb))
            self.connect((v, 0), root_p)
            return
        if vt == "VAL_POW":
            e2, lo, ts, sh, _, dp = pv
            new_e = exp * e2
            base_sh = sh // e2 if e2 else 0
            new_sh = base_sh * new_e
            base_ts = ts if base_sh >= 0 else ts - (e2 - 1) * (-base_sh)
            new_ts = base_ts if base_sh >= 0 else base_ts + (new_e - 1) * (-base_sh)
            pw = self.alloc("VAL_POW", (new_e, lo, new_ts, new_sh, True, dp))
            self.connect((pw, 1), aux_v[0])
            self.connect((pw, 0), root_p)
            return
        if vt == "VAL_LIFT":
            d = pv[0]
            mk_p = self.alloc("MK_POW", (exp,))
            mk_l = self.alloc("MK_LIFT", (d,))
            self.connect((mk_p, 0), aux_v[0])
            self.connect((mk_p, 1), (mk_l, 0))
            self.connect((mk_l, 1), root_p)
            return
        if vt == "VAL_REV":
            mk_p = self.alloc("MK_POW", (exp,))
            mk_r = self.alloc("MK_REV")
            self.connect((mk_p, 0), aux_v[0])
            self.connect((mk_p, 1), (mk_r, 0))
            self.connect((mk_r, 1), root_p)
            return
        if vt == "VAL_CAT":
            lo, ts, sh, dp = self._val_meta(vt, pv)
            c_new = self.alloc("VAL_CAT", pv)
            self.connect((c_new, 1), aux_v[0])
            self.connect((c_new, 2), aux_v[1])
            new_sh = sh * exp
            new_ts = ts if sh >= 0 else ts + (exp - 1) * (-sh)
            pw = self.alloc("VAL_POW", (exp, lo, new_ts, new_sh, True, dp + 1))
            self.connect((pw, 1), (c_new, 0))
            self.connect((pw, 0), root_p)
            return
        raise RuntimeError(f"Unhandled MK_POW >< {vt}")

    def _rule_mk_cat_l(self, op: Agent, val: Agent) -> None:
        self.stats.build_simp_steps += 1
        right_p, root_p = self._take_aux(op.nid)
        aux_v = self._take_aux(val.nid)
        vt, pv = val.tag, val.payload
        self._free(op.nid)
        self._free(val.nid)

        if vt == "VAL_ID":
            self.connect(right_p, root_p)
            return
        if vt == "VAL_BSHIFT":
            m, k, tb = pv
            mk = self.alloc("MK_CAT_R_BS", (m, k, tb))
            self.connect((mk, 0), right_p)
            self.connect((mk, 1), root_p)
            return
        if vt == "VAL_LIFT" and self.use_transport:
            d, lo, ts, sh, _, dp = pv
            mk = self.alloc("MK_CAT_R_LIFT", (d, lo, ts, sh, dp))
            self.connect((mk, 0), right_p)
            self.connect((mk, 1), aux_v[0])
            self.connect((mk, 2), root_p)
            return
        if vt == "VAL_CAT":
            lo, ts, sh, _, dp, dp_l, dp_r, l_bs, r_bs = pv
            mk = self.alloc("MK_CAT_R_CAT", (lo, ts, sh, dp, dp_l, dp_r, l_bs, r_bs))
            self.connect((mk, 0), right_p)
            self.connect((mk, 1), aux_v[0])
            self.connect((mk, 2), aux_v[1])
            self.connect((mk, 3), root_p)
            return

        lo, ts, sh, dp = self._val_meta(vt, pv)
        v_left = self.alloc(vt, pv)
        for idx, cp in enumerate(aux_v, start=1):
            self.connect((v_left, idx), cp)
        mk = self.alloc("MK_CAT_R_GEN", (lo, ts, sh, dp))
        self.connect((mk, 0), right_p)
        self.connect((mk, 1), (v_left, 0))
        self.connect((mk, 2), root_p)

    def _rule_mk_cat_r_bs(self, op: Agent, val: Agent) -> None:
        self.stats.build_simp_steps += 1
        m1, k1, tb1 = op.payload
        (root_p,) = self._take_aux(op.nid)
        aux_v = self._take_aux(val.nid)
        vt, pv = val.tag, val.payload
        self._free(op.nid)
        self._free(val.nid)

        if vt == "VAL_ID":
            v = self.alloc("VAL_BSHIFT", (m1, k1, tb1))
            self.connect((v, 0), root_p)
            return

        if vt == "VAL_BSHIFT":
            m2, k2, tb2 = pv
            if m1 == m2:
                if tb1 == tb2:
                    v = self.alloc("VAL_BSHIFT", (m1, k1 + k2, tb1))
                    self.connect((v, 0), root_p)
                    return
                if k1 == k2:
                    v = self.alloc("VAL_ID")
                    self.connect((v, 0), root_p)
                    return
                if k1 > k2:
                    v = self.alloc("VAL_BSHIFT", (m1, k1 - k2, tb1))
                    self.connect((v, 0), root_p)
                    return
                v = self.alloc("VAL_BSHIFT", (m2, k2 - k1, tb2))
                self.connect((v, 0), root_p)
                return

            if self.use_transport:
                # Bwd: x_j^k1 · x_i^k2 == x_i^k2 · x_{j+k2}^k1 (j > i)
                if (not tb1) and (not tb2) and m1 > m2:
                    self.stats.transport_steps += 1
                    bl_p = (m2, k2, False)
                    br_p = (m1 + k2, k1, False)
                    b_l = self.alloc("VAL_BSHIFT", bl_p)
                    b_r = self.alloc("VAL_BSHIFT", br_p)
                    lo1, ts1, sh1, dp1 = self._val_meta("VAL_BSHIFT", bl_p)
                    lo2, ts2, sh2, dp2 = self._val_meta("VAL_BSHIFT", br_p)
                    self._mk_cat_val(lo1, ts1, sh1, dp1, bl_p, (b_l, 0), lo2, ts2, sh2, dp2, br_p, (b_r, 0), root_p)
                    return
                # Fwd: x_{m1}^{-k1} · x_{m2}^{-k2} == x_{m2}^{-k2} · x_{m1-k2}^{-k1} (m1 >= m2 + k2 + 1)
                if tb1 and tb2 and m1 >= m2 + k2 + 1:
                    self.stats.transport_steps += 1
                    bl_p = (m2, k2, True)
                    br_p = (m1 - k2, k1, True)
                    b_l = self.alloc("VAL_BSHIFT", bl_p)
                    b_r = self.alloc("VAL_BSHIFT", br_p)
                    lo1, ts1, sh1, dp1 = self._val_meta("VAL_BSHIFT", bl_p)
                    lo2, ts2, sh2, dp2 = self._val_meta("VAL_BSHIFT", br_p)
                    self._mk_cat_val(lo1, ts1, sh1, dp1, bl_p, (b_l, 0), lo2, ts2, sh2, dp2, br_p, (b_r, 0), root_p)
                    return
                # Mixed 1: x_j^{k1} · x_i^{-k2} == x_i^{-k2} · x_{j-k2}^{k1} (j >= i + k2 + 1)
                if (not tb1) and tb2 and m1 >= m2 + k2 + 1:
                    self.stats.transport_steps += 1
                    bl_p = (m2, k2, True)
                    br_p = (m1 - k2, k1, False)
                    b_l = self.alloc("VAL_BSHIFT", bl_p)
                    b_r = self.alloc("VAL_BSHIFT", br_p)
                    lo1, ts1, sh1, dp1 = self._val_meta("VAL_BSHIFT", bl_p)
                    lo2, ts2, sh2, dp2 = self._val_meta("VAL_BSHIFT", br_p)
                    self._mk_cat_val(lo1, ts1, sh1, dp1, bl_p, (b_l, 0), lo2, ts2, sh2, dp2, br_p, (b_r, 0), root_p)
                    return
                # Mixed 2: x_i^{k1} · x_j^{-k2} == x_{j-k1}^{-k2} · x_i^{k1} (j >= i + k1 + 1)
                if (not tb1) and tb2 and m2 >= m1 + k1 + 1:
                    self.stats.transport_steps += 1
                    bl_p = (m2 - k1, k2, True)
                    br_p = (m1, k1, False)
                    b_l = self.alloc("VAL_BSHIFT", bl_p)
                    b_r = self.alloc("VAL_BSHIFT", br_p)
                    lo1, ts1, sh1, dp1 = self._val_meta("VAL_BSHIFT", bl_p)
                    lo2, ts2, sh2, dp2 = self._val_meta("VAL_BSHIFT", br_p)
                    self._mk_cat_val(lo1, ts1, sh1, dp1, bl_p, (b_l, 0), lo2, ts2, sh2, dp2, br_p, (b_r, 0), root_p)
                    return

            b1_p = (m1, k1, tb1)
            b2_p = (m2, k2, tb2)
            b1 = self.alloc("VAL_BSHIFT", b1_p)
            b2 = self.alloc("VAL_BSHIFT", b2_p)
            lo1, ts1, sh1, dp1 = self._val_meta("VAL_BSHIFT", b1_p)
            lo2, ts2, sh2, dp2 = self._val_meta("VAL_BSHIFT", b2_p)
            self._mk_cat_val(lo1, ts1, sh1, dp1, b1_p, (b1, 0), lo2, ts2, sh2, dp2, b2_p, (b2, 0), root_p)
            return

        # NOTE: Canonical Lift-BShift transport is strictly one-way in `_rule_mk_cat_r_lift`
        # (`Lift · BShift -> BShift · Lift`, moving BShift LEFT and Lift RIGHT) to guarantee
        # 100% termination with zero ping-pong!

        # Single-owner right-boundary peeling: ONLY fires when `(m1,k1,tb1)` strictly merges/cancels/transports with `l_bs`!
        if vt == "VAL_CAT" and self.use_cbn and pv[7] is not None and self._bshifts_interact((m1, k1, tb1), pv[7]):
            b1 = self.alloc("VAL_BSHIFT", (m1, k1, tb1))
            mk1 = self.alloc("MK_CAT_L")
            mk2 = self.alloc("MK_CAT_L")
            self.connect((mk1, 0), (b1, 0))
            self.connect((mk1, 1), aux_v[0])
            self.connect((mk1, 2), (mk2, 0))
            self.connect((mk2, 1), aux_v[1])
            self.connect((mk2, 2), root_p)
            return

        b1_p = (m1, k1, tb1)
        b1 = self.alloc("VAL_BSHIFT", b1_p)
        lo1, ts1, sh1, dp1 = self._val_meta("VAL_BSHIFT", b1_p)
        lo2, ts2, sh2, dp2 = self._val_meta(vt, pv)
        _, r_bs2 = self._val_ends(vt, pv)
        v_r = self.alloc(vt, pv)
        for idx, cp in enumerate(aux_v, start=1):
            self.connect((v_r, idx), cp)
        self._mk_cat_val(lo1, ts1, sh1, dp1, b1_p, (b1, 0), lo2, ts2, sh2, dp2, r_bs2, (v_r, 0), root_p)

    def _rule_mk_cat_r_lift(self, op: Agent, val: Agent) -> None:
        self.stats.build_simp_steps += 1
        d1, lo1, ts1, sh1, dp1 = op.payload
        child_l, root_p = self._take_aux(op.nid)
        aux_v = self._take_aux(val.nid)
        vt, pv = val.tag, val.payload
        self._free(op.nid)
        self._free(val.nid)

        if vt == "VAL_ID":
            lf = self.alloc("VAL_LIFT", (d1, lo1, ts1, sh1, True, dp1))
            self.connect((lf, 1), child_l)
            self.connect((lf, 0), root_p)
            return

        if vt == "VAL_LIFT":
            d2 = pv[0]
            self.stats.transport_steps += 1
            if d1 == d2:
                mk_c = self.alloc("MK_CAT_L")
                mk_l = self.alloc("MK_LIFT", (d1,))
                self.connect((mk_c, 0), child_l)
                self.connect((mk_c, 1), aux_v[0])
                self.connect((mk_c, 2), (mk_l, 0))
                self.connect((mk_l, 1), root_p)
                return
            if d1 > d2:
                mk_l1 = self.alloc("MK_LIFT", (d1 - d2,))
                mk_c = self.alloc("MK_CAT_L")
                mk_l_out = self.alloc("MK_LIFT", (d2,))
                self.connect((mk_l1, 0), child_l)
                self.connect((mk_l1, 1), (mk_c, 0))
                self.connect((mk_c, 1), aux_v[0])
                self.connect((mk_c, 2), (mk_l_out, 0))
                self.connect((mk_l_out, 1), root_p)
                return
            mk_l2 = self.alloc("MK_LIFT", (d2 - d1,))
            mk_c = self.alloc("MK_CAT_L")
            mk_l_out = self.alloc("MK_LIFT", (d1,))
            self.connect((mk_l2, 0), aux_v[0])
            self.connect((mk_c, 0), child_l)
            self.connect((mk_c, 1), (mk_l2, 1))
            self.connect((mk_c, 2), (mk_l_out, 0))
            self.connect((mk_l_out, 1), root_p)
            return

        if vt == "VAL_BSHIFT":
            m, k, tb = pv
            if (not tb) and d1 >= m + 1:
                self.stats.transport_steps += 1
                bs = self.alloc("VAL_BSHIFT", (m, k, False))
                mk_l = self.alloc("MK_LIFT", (d1 + k,))
                mk_c = self.alloc("MK_CAT_L")
                self.connect((mk_l, 0), child_l)
                self.connect((mk_c, 0), (bs, 0))
                self.connect((mk_c, 1), (mk_l, 1))
                self.connect((mk_c, 2), root_p)
                return
            if tb and d1 >= m + k + 1:
                self.stats.transport_steps += 1
                bs = self.alloc("VAL_BSHIFT", (m, k, True))
                mk_l = self.alloc("MK_LIFT", (d1 - k,))
                mk_c = self.alloc("MK_CAT_L")
                self.connect((mk_l, 0), child_l)
                self.connect((mk_c, 0), (bs, 0))
                self.connect((mk_c, 1), (mk_l, 1))
                self.connect((mk_c, 2), root_p)
                return

        lf = self.alloc("VAL_LIFT", (d1, lo1, ts1, sh1, True, dp1))
        self.connect((lf, 1), child_l)
        lo2, ts2, sh2, dp2 = self._val_meta(vt, pv)
        _, r_bs2 = self._val_ends(vt, pv)
        v_r = self.alloc(vt, pv)
        for idx, cp in enumerate(aux_v, start=1):
            self.connect((v_r, idx), cp)
        self._mk_cat_val(lo1, ts1, sh1, dp1, None, (lf, 0), lo2, ts2, sh2, dp2, r_bs2, (v_r, 0), root_p)

    def _rule_mk_cat_r_cat(self, op: Agent, val: Agent) -> None:
        """Left is unshared `VAL_CAT(AL, AR)` (strictly `rc == 1`!); right is `val`."""
        self.stats.build_simp_steps += 1
        lo1, ts1, sh1, dp1, dp_al, dp_ar, l_bs, r_bs = op.payload
        al_p, ar_p, root_p = self._take_aux(op.nid)
        aux_v = self._take_aux(val.nid)
        vt, pv = val.tag, val.payload
        self._free(op.nid)
        self._free(val.nid)

        if vt == "VAL_ID":
            cat = self.alloc("VAL_CAT", (lo1, ts1, sh1, True, dp1, dp_al, dp_ar, l_bs, r_bs))
            self.connect((cat, 1), al_p)
            self.connect((cat, 2), ar_p)
            self.connect((cat, 0), root_p)
            return

        # 1. Single-owner left-boundary peeling: ONLY fires when `r_bs` strictly merges/cancels/transports with `pv`!
        if vt == "VAL_BSHIFT" and self.use_cbn and r_bs is not None and self._bshifts_interact(r_bs, pv):
            b_r = self.alloc("VAL_BSHIFT", pv)
            mk1 = self.alloc("MK_CAT_L")
            mk2 = self.alloc("MK_CAT_L")
            self.connect((mk1, 0), ar_p)
            self.connect((mk1, 1), (b_r, 0))
            self.connect((mk2, 0), al_p)
            self.connect((mk2, 1), (mk1, 2))
            self.connect((mk2, 2), root_p)
            return

        # 1b. Single-owner seam peeling between TWO VAL_CATs (`Cat(AL, AR_bs) · Cat(BL_bs, BR)`):
        if vt == "VAL_CAT" and self.use_cbn and r_bs is not None and pv[7] is not None and self._bshifts_interact(r_bs, pv[7]):
            mk_mid = self.alloc("MK_CAT_L")
            mk_left = self.alloc("MK_CAT_L")
            mk_out = self.alloc("MK_CAT_L")
            self.connect((mk_mid, 0), ar_p)
            self.connect((mk_mid, 1), aux_v[0])
            self.connect((mk_left, 0), al_p)
            self.connect((mk_left, 1), (mk_mid, 2))
            self.connect((mk_out, 0), (mk_left, 2))
            self.connect((mk_out, 1), aux_v[1])
            self.connect((mk_out, 2), root_p)
            return

        lo2, ts2, sh2, dp2 = self._val_meta(vt, pv)

        # 2. Pure principal-to-principal Single-Owner AVL Rotation (NO aux-port peeking!):
        #    Left is unshared VAL_CAT with `dp1 > dp2 + 1` and `dp_ar <= dp_al` -> rotate right `Cat(AL, Cat(AR, R))`!
        if self.use_transport and dp1 > dp2 + 1 and dp_ar <= dp_al:
            self.stats.single_owner_rotations += 1
            v_r = self.alloc(vt, pv)
            for idx, cp in enumerate(aux_v, start=1):
                self.connect((v_r, idx), cp)
            mk1 = self.alloc("MK_CAT_L")
            mk2 = self.alloc("MK_CAT_L")
            self.connect((mk1, 0), ar_p)
            self.connect((mk1, 1), (v_r, 0))
            self.connect((mk2, 0), al_p)
            self.connect((mk2, 1), (mk1, 2))
            self.connect((mk2, 2), root_p)
            return

        #    Right is unshared VAL_CAT with `dp2 > dp1 + 1` and `dp_bl <= dp_br` -> rotate left `Cat(Cat(L, BL), BR)`!
        if self.use_transport and vt == "VAL_CAT" and dp2 > dp1 + 1 and pv[5] <= pv[6]:
            self.stats.single_owner_rotations += 1
            cat_l = self.alloc("VAL_CAT", (lo1, ts1, sh1, True, dp1, dp_al, dp_ar, l_bs, r_bs))
            self.connect((cat_l, 1), al_p)
            self.connect((cat_l, 2), ar_p)
            mk1 = self.alloc("MK_CAT_L")
            mk2 = self.alloc("MK_CAT_L")
            self.connect((mk1, 0), (cat_l, 0))
            self.connect((mk1, 1), aux_v[0])
            self.connect((mk1, 2), (mk2, 0))
            self.connect((mk2, 1), aux_v[1])
            self.connect((mk2, 2), root_p)
            return

        cat_l = self.alloc("VAL_CAT", (lo1, ts1, sh1, True, dp1, dp_al, dp_ar, l_bs, r_bs))
        self.connect((cat_l, 1), al_p)
        self.connect((cat_l, 2), ar_p)
        v_r = self.alloc(vt, pv)
        for idx, cp in enumerate(aux_v, start=1):
            self.connect((v_r, idx), cp)
        _, r_bs2 = self._val_ends(vt, pv)
        self._mk_cat_val(lo1, ts1, sh1, dp1, l_bs, (cat_l, 0), lo2, ts2, sh2, dp2, r_bs2, (v_r, 0), root_p)

    def _rule_mk_cat_r_gen(self, op: Agent, val: Agent) -> None:
        self.stats.build_simp_steps += 1
        lo1, ts1, sh1, dp1 = op.payload
        left_p, root_p = self._take_aux(op.nid)
        aux_v = self._take_aux(val.nid)
        vt, pv = val.tag, val.payload
        self._free(op.nid)
        self._free(val.nid)

        if vt == "VAL_ID":
            self.connect(left_p, root_p)
            return

        lo2, ts2, sh2, dp2 = self._val_meta(vt, pv)
        if self.use_transport and vt == "VAL_CAT" and dp2 > dp1 + 1 and pv[5] <= pv[6]:
            self.stats.single_owner_rotations += 1
            mk1 = self.alloc("MK_CAT_L")
            mk2 = self.alloc("MK_CAT_L")
            self.connect((mk1, 0), left_p)
            self.connect((mk1, 1), aux_v[0])
            self.connect((mk1, 2), (mk2, 0))
            self.connect((mk2, 1), aux_v[1])
            self.connect((mk2, 2), root_p)
            return

        v_r = self.alloc(vt, pv)
        for idx, cp in enumerate(aux_v, start=1):
            self.connect((v_r, idx), cp)
        _, r_bs2 = self._val_ends(vt, pv)
        self._mk_cat_val(lo1, ts1, sh1, dp1, None, left_p, lo2, ts2, sh2, dp2, r_bs2, (v_r, 0), root_p)

    # =========================================================================
    # Pure Lafont Evaluation Rules (`EVAL`, `EVAL_CONT`, `EVAL_POP`, `EVAL_POW`)
    # =========================================================================

    def _rule_eval(self, op: Agent, val: Agent) -> None:
        self.stats.eval_steps += 1
        s, rev = op.payload
        stk_p, out_p = self._take_aux(op.nid)
        aux_v = self._take_aux(val.nid)
        vt, pv = val.tag, val.payload
        self._free(op.nid)
        self._free(val.nid)

        if vt == "VAL_ID":
            pt = self.alloc("POINT", (s,))
            self.connect((pt, 1), stk_p)
            self.connect((pt, 0), out_p)
            return

        if vt == "VAL_REV":
            if self.use_bbox and pv[3]:
                lo, ts, sh = pv[0], pv[1], pv[2]
                e_lo, e_ts, e_sh = (lo, ts + sh, -sh) if rev else (lo, ts, sh)
                if s < e_lo or s >= e_ts:
                    self.stats.bbox_skips += 1
                    self._attach_era(aux_v[0])
                    pt = self.alloc("POINT", (s if s < e_lo else s + e_sh,))
                    self.connect((pt, 1), stk_p)
                    self.connect((pt, 0), out_p)
                    return
            ev = self.alloc("EVAL", (s, not rev))
            self.connect((ev, 0), aux_v[0])
            self.connect((ev, 1), stk_p)
            self.connect((ev, 2), out_p)
            return

        if vt == "VAL_LIFT":
            d = pv[0]
            if self.use_bbox and pv[4]:
                lo, ts, sh = pv[1], pv[2], pv[3]
                e_lo, e_ts, e_sh = (lo, ts + sh, -sh) if rev else (lo, ts, sh)
                if s < e_lo or s >= e_ts:
                    self.stats.bbox_skips += 1
                    self._attach_era(aux_v[0])
                    pt = self.alloc("POINT", (s if s < e_lo else s + e_sh,))
                    self.connect((pt, 1), stk_p)
                    self.connect((pt, 0), out_p)
                    return
            if s < d:
                self.stats.bbox_skips += 1
                self._attach_era(aux_v[0])
                pt = self.alloc("POINT", (s,))
                self.connect((pt, 1), stk_p)
                self.connect((pt, 0), out_p)
                return
            sh_out = self.alloc("EVAL_SHIFT_OUT", (d,))
            ev = self.alloc("EVAL", (s - d, rev))
            self.connect((ev, 0), aux_v[0])
            self.connect((ev, 1), stk_p)
            self.connect((ev, 2), (sh_out, 0))
            self.connect((sh_out, 1), out_p)
            return

        if vt == "VAL_BSHIFT":
            m, k, tb = pv
            eff_tb = (not tb) if rev else tb
            if eff_tb:
                if s < m:
                    pt = self.alloc("POINT", (s,))
                    self.connect((pt, 1), stk_p)
                    self.connect((pt, 0), out_p)
                    return
                if s >= m + k + 1:
                    pt = self.alloc("POINT", (s - k,))
                    self.connect((pt, 1), stk_p)
                    self.connect((pt, 0), out_p)
                    return
                r = s - m
                pt = self.alloc("POINT", (m,))
                self.connect((pt, 0), out_p)
                if r == 0:
                    bc = self.alloc("BIT_CONS", (0, k))
                    self.connect((bc, 0), stk_p)
                    self.connect((bc, 1), (pt, 1))
                else:
                    bc1 = self.alloc("BIT_CONS", (1, 1))
                    self.connect((bc1, 0), stk_p)
                    if k - r > 0:
                        bc0 = self.alloc("BIT_CONS", (0, k - r))
                        self.connect((bc0, 0), (bc1, 1))
                        self.connect((bc0, 1), (pt, 1))
                    else:
                        self.connect((bc1, 1), (pt, 1))
                return
            else:
                if s < m:
                    pt = self.alloc("POINT", (s,))
                    self.connect((pt, 1), stk_p)
                    self.connect((pt, 0), out_p)
                    return
                if s >= m + 1:
                    pt = self.alloc("POINT", (s + k,))
                    self.connect((pt, 1), stk_p)
                    self.connect((pt, 0), out_p)
                    return
                ep = self.alloc("EVAL_POP", (m, k))
                self.connect((ep, 0), stk_p)
                self.connect((ep, 1), out_p)
                return

        if vt == "VAL_CAT":
            if self.use_bbox and pv[3]:
                lo, ts, sh = pv[0], pv[1], pv[2]
                e_lo, e_ts, e_sh = (lo, ts + sh, -sh) if rev else (lo, ts, sh)
                if s < e_lo or s >= e_ts:
                    self.stats.bbox_skips += 1
                    self._attach_era(aux_v[0])
                    self._attach_era(aux_v[1])
                    pt = self.alloc("POINT", (s if s < e_lo else s + e_sh,))
                    self.connect((pt, 1), stk_p)
                    self.connect((pt, 0), out_p)
                    return
            first_p, second_p = (aux_v[1], aux_v[0]) if rev else (aux_v[0], aux_v[1])
            cont = self.alloc("EVAL_CONT", (rev,))
            ev = self.alloc("EVAL", (s, rev))
            self.connect((ev, 0), first_p)
            self.connect((ev, 1), stk_p)
            self.connect((ev, 2), (cont, 0))
            self.connect((cont, 1), second_p)
            self.connect((cont, 2), out_p)
            return

        if vt == "VAL_POW":
            exp = pv[0]
            if exp <= 0:
                self._attach_era(aux_v[0])
                pt = self.alloc("POINT", (s,))
                self.connect((pt, 1), stk_p)
                self.connect((pt, 0), out_p)
                return
            if self.use_bbox and pv[4]:
                lo, ts, sh = pv[1], pv[2], pv[3]
                e_lo, e_ts, e_sh = (lo, ts + sh, -sh) if rev else (lo, ts, sh)
                if s < e_lo:
                    self.stats.bbox_skips += 1
                    self.stats.pow_jump_steps += 1
                    self._attach_era(aux_v[0])
                    pt = self.alloc("POINT", (s,))
                    self.connect((pt, 1), stk_p)
                    self.connect((pt, 0), out_p)
                    return
                base_sh = sh // exp
                b_sh = -base_sh if rev else base_sh
                b_ts_fwd = ts if base_sh >= 0 else ts - (exp - 1) * (-base_sh)
                b_ts = (b_ts_fwd + base_sh) if rev else b_ts_fwd
                if s >= b_ts:
                    self.stats.pow_jump_steps += 1
                    if b_sh >= 0:
                        self._attach_era(aux_v[0])
                        pt = self.alloc("POINT", (s + exp * b_sh,))
                        self.connect((pt, 1), stk_p)
                        self.connect((pt, 0), out_p)
                        return
                    steps_in_zone = (s - b_ts) // (-b_sh) + 1
                    t = exp if exp <= steps_in_zone else steps_in_zone
                    s_mid = s + t * b_sh
                    if t == exp:
                        self._attach_era(aux_v[0])
                        pt = self.alloc("POINT", (s_mid,))
                        self.connect((pt, 1), stk_p)
                        self.connect((pt, 0), out_p)
                        return
                    rem_e = exp - t
                    rem_sh = base_sh * rem_e
                    rem_ts = b_ts_fwd if base_sh >= 0 else b_ts_fwd + (rem_e - 1) * (-base_sh)
                    pw_rem = self.alloc("VAL_POW", (rem_e, lo, rem_ts, rem_sh, True, pv[5]))
                    ev = self.alloc("EVAL", (s_mid, rev))
                    self.connect((pw_rem, 1), aux_v[0])
                    self.connect((ev, 0), (pw_rem, 0))
                    self.connect((ev, 1), stk_p)
                    self.connect((ev, 2), out_p)
                    return
            if exp == 1:
                ev = self.alloc("EVAL", (s, rev))
                self.connect((ev, 0), aux_v[0])
                self.connect((ev, 1), stk_p)
                self.connect((ev, 2), out_p)
                return
            d = self.alloc("DUP")
            ev = self.alloc("EVAL", (s, rev))
            pstep = self.alloc("EVAL_POW_STEP", (exp - 1, rev, s))
            self.connect((d, 0), aux_v[0])
            self.connect((ev, 0), (d, 1))
            self.connect((ev, 1), stk_p)
            self.connect((ev, 2), (pstep, 0))
            self.connect((pstep, 1), (d, 2))
            self.connect((pstep, 2), out_p)
            return

        raise RuntimeError(f"Unhandled EVAL >< {vt}")

    def _rule_eval_cont(self, op: Agent, val: Agent) -> None:
        self.stats.eval_steps += 1
        assert val.tag == "POINT"
        (rev,) = op.payload
        second_p, out_p = self._take_aux(op.nid)
        (stk1_p,) = self._take_aux(val.nid)
        (s1,) = val.payload
        self._free(op.nid)
        self._free(val.nid)
        ev = self.alloc("EVAL", (s1, rev))
        self.connect((ev, 0), second_p)
        self.connect((ev, 1), stk1_p)
        self.connect((ev, 2), out_p)

    def _rule_eval_shift_out(self, op: Agent, val: Agent) -> None:
        self.stats.eval_steps += 1
        assert val.tag == "POINT"
        (delta,) = op.payload
        (out_p,) = self._take_aux(op.nid)
        (stk_p,) = self._take_aux(val.nid)
        (s1,) = val.payload
        self._free(op.nid)
        self._free(val.nid)
        pt = self.alloc("POINT", (s1 + delta,))
        self.connect((pt, 1), stk_p)
        self.connect((pt, 0), out_p)

    def _rule_eval_pop(self, op: Agent, val: Agent) -> None:
        self.stats.bit_steps += 1
        m, k = op.payload
        (out_p,) = self._take_aux(op.nid)
        aux_v = self._take_aux(val.nid)
        vt, pv = val.tag, val.payload
        self._free(op.nid)
        self._free(val.nid)

        if vt == "BIT_END":
            pt = self.alloc("POINT", (m + k,))
            be = self.alloc("BIT_END")
            self.connect((pt, 1), (be, 0))
            self.connect((pt, 0), out_p)
            return
        if vt == "BIT_RUN":
            b, c = pv
            if b == 1:
                pt = self.alloc("POINT", (m + k,))
                self.connect((pt, 0), out_p)
                if c == 1:
                    self.connect((pt, 1), aux_v[0])
                else:
                    br = self.alloc("BIT_RUN", (1, c - 1))
                    self.connect((br, 1), aux_v[0])
                    self.connect((pt, 1), (br, 0))
                return
            if c > k:
                pt = self.alloc("POINT", (m,))
                br = self.alloc("BIT_RUN", (0, c - k))
                self.connect((br, 1), aux_v[0])
                self.connect((pt, 1), (br, 0))
                self.connect((pt, 0), out_p)
                return
            if c == k:
                pt = self.alloc("POINT", (m,))
                self.connect((pt, 1), aux_v[0])
                self.connect((pt, 0), out_p)
                return
            ez = self.alloc("EVAL_POP_Z", (m, k, c))
            self.connect((ez, 0), aux_v[0])
            self.connect((ez, 1), out_p)
            return
        raise RuntimeError(f"Unhandled EVAL_POP >< {vt}")

    def _rule_eval_pop_z(self, op: Agent, val: Agent) -> None:
        self.stats.bit_steps += 1
        m, k, lz = op.payload
        (out_p,) = self._take_aux(op.nid)
        aux_v = self._take_aux(val.nid)
        vt, pv = val.tag, val.payload
        self._free(op.nid)
        self._free(val.nid)

        if vt == "BIT_END":
            pt = self.alloc("POINT", (m + k - lz,))
            be = self.alloc("BIT_END")
            self.connect((pt, 1), (be, 0))
            self.connect((pt, 0), out_p)
            return
        if vt == "BIT_RUN":
            b, c = pv
            if b == 0:
                rem_k = k - lz
                if c > rem_k:
                    pt = self.alloc("POINT", (m,))
                    br = self.alloc("BIT_RUN", (0, c - rem_k))
                    self.connect((br, 1), aux_v[0])
                    self.connect((pt, 1), (br, 0))
                    self.connect((pt, 0), out_p)
                    return
                if c == rem_k:
                    pt = self.alloc("POINT", (m,))
                    self.connect((pt, 1), aux_v[0])
                    self.connect((pt, 0), out_p)
                    return
                ez = self.alloc("EVAL_POP_Z", (m, k, lz + c))
                self.connect((ez, 0), aux_v[0])
                self.connect((ez, 1), out_p)
                return
            pt = self.alloc("POINT", (m + k - lz,))
            self.connect((pt, 0), out_p)
            if c == 1:
                self.connect((pt, 1), aux_v[0])
            else:
                br = self.alloc("BIT_RUN", (1, c - 1))
                self.connect((br, 1), aux_v[0])
                self.connect((pt, 1), (br, 0))
            return
        raise RuntimeError(f"Unhandled EVAL_POP_Z >< {vt}")

    def _rule_eval_pow_step(self, op: Agent, val: Agent) -> None:
        self.stats.eval_steps += 1
        assert val.tag == "POINT"
        exp_rem, rev, _s0 = op.payload
        base_p, out_p = self._take_aux(op.nid)
        (stk1_p,) = self._take_aux(val.nid)
        (s1,) = val.payload
        self._free(op.nid)
        self._free(val.nid)

        if exp_rem <= 0:
            self._attach_era(base_p)
            pt = self.alloc("POINT", (s1,))
            self.connect((pt, 1), stk1_p)
            self.connect((pt, 0), out_p)
            return
        if exp_rem == 1:
            ev = self.alloc("EVAL", (s1, rev))
            self.connect((ev, 0), base_p)
            self.connect((ev, 1), stk1_p)
            self.connect((ev, 2), out_p)
            return
        d = self.alloc("DUP")
        ev = self.alloc("EVAL", (s1, rev))
        pstep = self.alloc("EVAL_POW_STEP", (exp_rem - 1, rev, s1))
        self.connect((d, 0), base_p)
        self.connect((ev, 0), (d, 1))
        self.connect((ev, 1), stk1_p)
        self.connect((ev, 2), (pstep, 0))
        self.connect((pstep, 1), (d, 2))
        self.connect((pstep, 2), out_p)

    # =========================================================================
    # Pure Lafont Query Rules (`Q_BETA`, `Q_BASE_FIX`, `Q_DUP`, `EQ_BITS`)
    # =========================================================================

    def _rule_q_beta(self, op: Agent, val: Agent) -> None:
        self.stats.eval_steps += 1
        (out_p,) = self._take_aux(op.nid)
        aux_v = self._take_aux(val.nid)
        vt, pv = val.tag, val.payload
        self._free(op.nid)
        self._free(val.nid)

        if vt == "VAL_ID":
            b = self.alloc("BOOL", (True,))
            self.connect((b, 0), out_p)
            return
        if vt == "VAL_BSHIFT":
            m, _k, tb = pv
            b = self.alloc("BOOL", ((m > 0) or tb,))
            self.connect((b, 0), out_p)
            return
        if self.use_bbox and ((vt in ("VAL_CAT", "VAL_REV") and pv[3]) or (vt in ("VAL_LIFT", "VAL_POW") and pv[4])):
            lo, ts, sh, _ = self._val_meta(vt, pv)
            if lo > 0 or (ts == 0 and sh == 0):
                self.stats.bbox_skips += 1
                for cp in aux_v:
                    self._attach_era(cp)
                b = self.alloc("BOOL", (True,))
                self.connect((b, 0), out_p)
                return
            if ts == 0 and sh != 0:
                self.stats.bbox_skips += 1
                for cp in aux_v:
                    self._attach_era(cp)
                b = self.alloc("BOOL", (False,))
                self.connect((b, 0), out_p)
                return

        v_new = self.alloc(vt, pv)
        for idx, cp in enumerate(aux_v, start=1):
            self.connect((v_new, idx), cp)
        be = self.alloc("BIT_END")
        ev = self.alloc("EVAL", (0, False))
        chk = self.alloc("Q_BETA_CHK")
        self.connect((ev, 0), (v_new, 0))
        self.connect((ev, 1), (be, 0))
        self.connect((ev, 2), (chk, 0))
        self.connect((chk, 1), out_p)

    def _rule_q_beta_chk(self, op: Agent, val: Agent) -> None:
        self.stats.eval_steps += 1
        assert val.tag == "POINT"
        (out_p,) = self._take_aux(op.nid)
        (stk_p,) = self._take_aux(val.nid)
        (s,) = val.payload
        self._free(op.nid)
        self._free(val.nid)
        bera = self.alloc("BIT_ERA")
        self.connect((bera, 0), stk_p)
        b = self.alloc("BOOL", (s == 0,))
        self.connect((b, 0), out_p)

    def _rule_q_base_fix(self, op: Agent, val: Agent) -> None:
        """Strict binary Lafont `Q_BASE_FIX >< VAL_*`: decides `g(0, eps) == (0, eps)`."""
        self.stats.eval_steps += 1
        (out_p,) = self._take_aux(op.nid)
        aux_v = self._take_aux(val.nid)
        vt, pv = val.tag, val.payload
        self._free(op.nid)
        self._free(val.nid)

        if vt == "VAL_ID":
            self.stats.loop_cancel_hits += 1
            b = self.alloc("BOOL", (True,))
            self.connect((b, 0), out_p)
            return
        if vt == "VAL_BSHIFT":
            m, _k, _tb = pv
            self.stats.loop_cancel_hits += 1
            b = self.alloc("BOOL", (m > 0,))
            self.connect((b, 0), out_p)
            return
        if self.use_bbox and ((vt in ("VAL_CAT", "VAL_REV") and pv[3]) or (vt in ("VAL_LIFT", "VAL_POW") and pv[4])):
            lo, ts, sh, _ = self._val_meta(vt, pv)
            if lo > 0 or (ts == 0 and sh == 0):
                self.stats.bbox_skips += 1
                self.stats.loop_cancel_hits += 1
                for cp in aux_v:
                    self._attach_era(cp)
                b = self.alloc("BOOL", (True,))
                self.connect((b, 0), out_p)
                return
            if ts == 0 and sh != 0:
                self.stats.bbox_skips += 1
                self.stats.loop_cancel_hits += 1
                for cp in aux_v:
                    self._attach_era(cp)
                b = self.alloc("BOOL", (False,))
                self.connect((b, 0), out_p)
                return

        v_new = self.alloc(vt, pv)
        for idx, cp in enumerate(aux_v, start=1):
            self.connect((v_new, idx), cp)
        be = self.alloc("BIT_END")
        ev = self.alloc("EVAL", (0, False))
        chk = self.alloc("Q_BASE_FIX_CHK")
        self.connect((ev, 0), (v_new, 0))
        self.connect((ev, 1), (be, 0))
        self.connect((ev, 2), (chk, 0))
        self.connect((chk, 1), out_p)

    def _rule_q_base_fix_chk(self, op: Agent, val: Agent) -> None:
        self.stats.eval_steps += 1
        assert val.tag == "POINT"
        (out_p,) = self._take_aux(op.nid)
        (stk_p,) = self._take_aux(val.nid)
        (s,) = val.payload
        self._free(op.nid)
        self._free(val.nid)
        if s != 0:
            bera = self.alloc("BIT_ERA")
            self.connect((bera, 0), stk_p)
            b = self.alloc("BOOL", (False,))
            self.connect((b, 0), out_p)
            return
        qb = self.alloc("Q_BASE_FIX_BITS")
        self.connect((qb, 0), stk_p)
        self.connect((qb, 1), out_p)

    def _rule_q_base_fix_bits(self, op: Agent, val: Agent) -> None:
        self.stats.bit_steps += 1
        (out_p,) = self._take_aux(op.nid)
        aux_v = self._take_aux(val.nid)
        vt, pv = val.tag, val.payload
        self._free(op.nid)
        self._free(val.nid)
        if vt == "BIT_END":
            b = self.alloc("BOOL", (True,))
            self.connect((b, 0), out_p)
            return
        if vt == "BIT_RUN":
            bit, _cnt = pv
            if bit == 0:
                bera = self.alloc("BIT_ERA")
                self.connect((bera, 0), aux_v[0])
                b = self.alloc("BOOL", (False,))
                self.connect((b, 0), out_p)
                return
            qb = self.alloc("Q_BASE_FIX_BITS")
            self.connect((qb, 0), aux_v[0])
            self.connect((qb, 1), out_p)
            return
        raise RuntimeError(f"Unhandled Q_BASE_FIX_BITS >< {vt}")

    def _rule_q_dup_l(self, op: Agent, val: Agent) -> None:
        self.stats.eval_steps += 1
        rope_b_p, out_p = self._take_aux(op.nid)
        aux_v = self._take_aux(val.nid)
        vt, pv = val.tag, val.payload
        self._free(op.nid)
        self._free(val.nid)

        v_a = self.alloc(vt, pv)
        for idx, cp in enumerate(aux_v, start=1):
            self.connect((v_a, idx), cp)
        be = self.alloc("BIT_END")
        ev_a = self.alloc("EVAL", (0, False))
        wa = self.alloc("Q_DUP_WAIT_A")
        self.connect((ev_a, 0), (v_a, 0))
        self.connect((ev_a, 1), (be, 0))
        self.connect((ev_a, 2), (wa, 0))
        self.connect((wa, 1), rope_b_p)
        self.connect((wa, 2), out_p)

    def _rule_q_dup_wait_a(self, op: Agent, val: Agent) -> None:
        self.stats.eval_steps += 1
        assert val.tag == "POINT"
        rope_b_p, out_p = self._take_aux(op.nid)
        (stk_a_p,) = self._take_aux(val.nid)
        (s_a,) = val.payload
        self._free(op.nid)
        self._free(val.nid)

        be = self.alloc("BIT_END")
        ev_b = self.alloc("EVAL", (0, False))
        wb = self.alloc("Q_DUP_WAIT_B", (s_a,))
        self.connect((ev_b, 0), rope_b_p)
        self.connect((ev_b, 1), (be, 0))
        self.connect((ev_b, 2), (wb, 0))
        self.connect((wb, 1), stk_a_p)
        self.connect((wb, 2), out_p)

    def _rule_q_dup_join(self, op: Agent, val: Agent) -> None:
        self.stats.eval_steps += 1
        assert val.tag == "POINT"
        pt_b_wait, out_p = self._take_aux(op.nid)
        (stk_a_p,) = self._take_aux(val.nid)
        (s_a,) = val.payload
        self._free(op.nid)
        self._free(val.nid)
        wb = self.alloc("Q_DUP_WAIT_B", (s_a,))
        self.connect((wb, 0), pt_b_wait)
        self.connect((wb, 1), stk_a_p)
        self.connect((wb, 2), out_p)

    def _rule_q_dup_wait_b(self, op: Agent, val: Agent) -> None:
        self.stats.eval_steps += 1
        assert val.tag == "POINT"
        (s_a,) = op.payload
        stk_a_p, out_p = self._take_aux(op.nid)
        (stk_b_p,) = self._take_aux(val.nid)
        (s_b,) = val.payload
        self._free(op.nid)
        self._free(val.nid)

        if s_a != s_b:
            ea = self.alloc("BIT_ERA")
            eb = self.alloc("BIT_ERA")
            b = self.alloc("BOOL", (False,))
            self.connect((ea, 0), stk_a_p)
            self.connect((eb, 0), stk_b_p)
            self.connect((b, 0), out_p)
            return

        eq = self.alloc("EQ_BITS_L")
        self.connect((eq, 0), stk_a_p)
        self.connect((eq, 1), stk_b_p)
        self.connect((eq, 2), out_p)

    def _rule_eq_bits_l(self, op: Agent, val: Agent) -> None:
        self.stats.bit_steps += 1
        stk_b_p, out_p = self._take_aux(op.nid)
        aux_v = self._take_aux(val.nid)
        vt, pv = val.tag, val.payload
        self._free(op.nid)
        self._free(val.nid)

        if vt == "BIT_END":
            eq_r = self.alloc("EQ_BITS_R", ("BIT_END", 1, 0))
            dummy = self.alloc("BIT_END")
            self.connect((eq_r, 0), stk_b_p)
            self.connect((eq_r, 1), (dummy, 0))
            self.connect((eq_r, 2), out_p)
            return
        if vt == "BIT_RUN":
            b, c = pv
            eq_r = self.alloc("EQ_BITS_R", ("BIT_RUN", b, c))
            self.connect((eq_r, 0), stk_b_p)
            self.connect((eq_r, 1), aux_v[0])
            self.connect((eq_r, 2), out_p)
            return
        raise RuntimeError(f"Unhandled EQ_BITS_L >< {vt}")

    def _rule_eq_bits_r(self, op: Agent, val: Agent) -> None:
        self.stats.bit_steps += 1
        tag_a, bit_a, cnt_a = op.payload
        tail_a_p, out_p = self._take_aux(op.nid)
        aux_v = self._take_aux(val.nid)
        vt, pv = val.tag, val.payload
        self._free(op.nid)
        self._free(val.nid)

        if tag_a == "BIT_END":
            ea = self.alloc("BIT_ERA")
            self.connect((ea, 0), tail_a_p)
            if vt == "BIT_END":
                b = self.alloc("BOOL", (True,))
                self.connect((b, 0), out_p)
                return
            vb, _vc = pv
            if vb == 0:
                eb = self.alloc("BIT_ERA")
                self.connect((eb, 0), aux_v[0])
                b = self.alloc("BOOL", (False,))
                self.connect((b, 0), out_p)
                return
            be = self.alloc("BIT_END")
            eq = self.alloc("EQ_BITS_L")
            self.connect((eq, 0), (be, 0))
            self.connect((eq, 1), aux_v[0])
            self.connect((eq, 2), out_p)
            return

        if vt == "BIT_END":
            if bit_a == 0:
                ea = self.alloc("BIT_ERA")
                self.connect((ea, 0), tail_a_p)
                b = self.alloc("BOOL", (False,))
                self.connect((b, 0), out_p)
                return
            be = self.alloc("BIT_END")
            eq = self.alloc("EQ_BITS_L")
            self.connect((eq, 0), tail_a_p)
            self.connect((eq, 1), (be, 0))
            self.connect((eq, 2), out_p)
            return

        bit_b, cnt_b = pv
        if bit_a != bit_b:
            ea = self.alloc("BIT_ERA")
            eb = self.alloc("BIT_ERA")
            self.connect((ea, 0), tail_a_p)
            self.connect((eb, 0), aux_v[0])
            b = self.alloc("BOOL", (False,))
            self.connect((b, 0), out_p)
            return

        if cnt_a == cnt_b:
            eq = self.alloc("EQ_BITS_L")
            self.connect((eq, 0), tail_a_p)
            self.connect((eq, 1), aux_v[0])
            self.connect((eq, 2), out_p)
            return
        if cnt_a < cnt_b:
            rem_b = self.alloc("BIT_RUN", (bit_b, cnt_b - cnt_a))
            self.connect((rem_b, 1), aux_v[0])
            eq = self.alloc("EQ_BITS_L")
            self.connect((eq, 0), tail_a_p)
            self.connect((eq, 1), (rem_b, 0))
            self.connect((eq, 2), out_p)
            return
        rem_a = self.alloc("BIT_RUN", (bit_a, cnt_a - cnt_b))
        self.connect((rem_a, 1), tail_a_p)
        eq = self.alloc("EQ_BITS_L")
        self.connect((eq, 0), (rem_a, 0))
        self.connect((eq, 1), aux_v[0])
        self.connect((eq, 2), out_p)
