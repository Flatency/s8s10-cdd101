"""Integrated Layer-0 (10-Tag S8S10 + BipolarAF + WaitPair/QueryPair) + Layer-1 Pure Lafont IN4IN Engine.

Project: Candidate 101 (`s8s10-cdd101`) — Sprint 21 Track 2: Pure Memo-Free Lafont IN4IN Explorer.

Architecture:
  - Layer 0: Exact 10-tag Pure-$F^+$ S8S10 interaction net (`lam, app, lapp, frc, nfrcPos, nfrcNeg,
    dupPos, dupNeg, eraPos, eraNeg`).
  - BipolarAF 1-Ref-Per-Undirected-Wire Ownership: Every undirected wire `(ep_a, ep_b)` owns
    EXACTLY ONE Layer-1 history handle `h` plus a 1-bit orientation `is_rev` (matching BipolarAF's
    explicit unary manager cell `M+`/`M-`, with Lean-4 certified `T_silent <= 14u`).
  - WaitPair / QueryPair Protocol:
      * `lam >< app` spawns a local `QueryBeta` into Layer 1 (`Q_BETA`) and waits for `BOOL`.
      * `dupPos >< dupNeg` spawns a local `QueryDup` into Layer 1 (`Q_DUP_L` or `Q_BASE_FIX`)
        and waits for `BOOL`.
  - Layer 1: 100% Pure Memo-Free Binary Lafont Net (`LafontL1Net`), with explicit `Meta-DUP`
    trees for sharing and `Meta-ERA` waves for GC.
"""
from __future__ import annotations

import os
import random
import sys
import time
from collections import deque
from dataclasses import dataclass, field
from typing import Any, Deque, Dict, List, Optional, Set, Tuple

_HERE = os.path.dirname(os.path.abspath(__file__))
_ROOT = os.path.abspath(os.path.join(_HERE, "..", ".."))
for _sub in (_HERE, "research_baselines"):
    _p = os.path.join(_ROOT, _sub) if not os.path.isabs(_sub) else _sub
    if _p not in sys.path:
        sys.path.insert(0, _p)

from lambda_term import App, Lam, Term, Var, is_closed  # noqa: E402
from lafont_l1_net import L1Stats, L1StepLimitError, LafontL1Net  # noqa: E402

POS, NEG = True, False
TAG_PRINCIPAL: Dict[str, bool] = {
    "lam": POS, "lapp": POS, "nfrcPos": POS, "eraPos": POS, "dupPos": POS,
    "app": NEG, "frc": NEG, "nfrcNeg": NEG, "eraNeg": NEG, "dupNeg": NEG,
}
TAG_AUX: Dict[str, Tuple[bool, ...]] = {
    "lam": (POS, NEG),
    "app": (NEG, POS),
    "lapp": (NEG, NEG),
    "frc": (POS,),
    "nfrcNeg": (POS,),
    "nfrcPos": (NEG,),
    "eraNeg": (),
    "eraPos": (),
    "dupNeg": (POS, POS),
    "dupPos": (NEG, NEG),
}
Endpoint = Tuple[str, int, int]
ROOT_EP: Endpoint = ("pin", 0, 0)


@dataclass
class L0Cell:
    tag: str
    traj_h: Optional[int] = None   # Layer-1 EXT handle (ONLY for dupPos / dupNeg)
    is_closed: bool = False
    orig_id: int = -1


@dataclass
class IN4INRunResult:
    strategy: str
    l1_schedule: str
    l0_schedule: str
    era_cancel_dup: bool
    u_commits: int
    halted: bool
    step_limit_hit: bool
    beta_commits: int
    dup_ann: int
    dup_comm: int
    dup_app: int
    dup_lam: int
    dup_lapp: int
    era_commits: int
    bipolar_silent_est: int
    l1_stats: L1Stats
    final_live_l1_nodes: int
    final_parked_gc: int
    wall_s: float
    decisions: List[Tuple[int, str]] = field(default_factory=list)


class PureLafontIN4IN:
    """End-to-end Layer-0 S8S10 + BipolarAF + Layer-1 Pure Memo-Free Lafont Net engine."""

    def __init__(
        self,
        strategy: str = "pure_naive",
        *,
        l1_schedule: str = "demand",
        l1_seed: int = 0,
        l1_step_limit: int = 2_000_000,
        era_cancel_dup: bool = False,
        enable_layer0_orig_fast_start: bool = False,
    ) -> None:
        self.strategy = strategy
        self.l1_schedule = l1_schedule
        self.era_cancel_dup = era_cancel_dup
        self.enable_layer0_orig_fast_start = enable_layer0_orig_fast_start

        self.l1 = LafontL1Net(
            strategy=strategy,
            schedule=l1_schedule,
            seed=l1_seed,
            step_limit=l1_step_limit,
            era_cancel_dup=era_cancel_dup,
        )

        # Layer-0 graph state: 1-ref-per-undirected-wire `(other_ep, handle_or_None, is_rev)`
        # `handle_or_None is None` denotes identity wire `ID` (zero Layer-1 allocation for bare wires!).
        self.nodes: Dict[int, L0Cell] = {}
        self.mate: Dict[Endpoint, Tuple[Endpoint, Optional[int], bool]] = {}
        self.next_id: int = 0
        self.active_pairs: Set[Tuple[int, int]] = set()
        self._active_fifo: Deque[Tuple[int, int]] = deque()
        self.closed_loops: int = 0

        # Layer-0 counters
        self.u_commits: int = 0
        self.beta_commits: int = 0
        self.dup_ann: int = 0
        self.dup_comm: int = 0
        self.dup_app: int = 0
        self.dup_lam: int = 0
        self.dup_lapp: int = 0
        self.era_commits: int = 0
        self.bipolar_silent_est: int = 0
        self.dirty_origs: Set[int] = set()
        self.decisions: List[Tuple[int, str]] = []

    # =========================================================================
    # Handle Ownership Helpers (None == Identity, zero unnecessary L1 nodes)
    # =========================================================================

    def _dup(self, h: Optional[int]) -> Tuple[Optional[int], Optional[int]]:
        if h is None:
            return None, None
        return self.l1.dup_handle(h)

    def _dup_n(self, h: Optional[int], n: int) -> List[Optional[int]]:
        """Split handle `h` into `n >= 1` handles via a balanced binary `Meta-DUP` tree."""
        if n <= 0:
            self._drop(h)
            return []
        if h is None:
            return [None] * n
        if n == 1:
            return [h]
        h1, h2 = self.l1.dup_handle(h)
        k = n // 2
        return self._dup_n(h1, k) + self._dup_n(h2, n - k)

    def _drop(self, h: Optional[int]) -> None:
        if h is not None:
            self.l1.drop_handle(h)

    def _inv(self, h: Optional[int]) -> Optional[int]:
        if h is None:
            return None
        return self.l1.inv_handle(h)

    def _lift(self, h: Optional[int], d: int) -> Optional[int]:
        if h is None or d <= 0:
            return h
        return self.l1.lift_handle(h, d)

    def _compose(self, a: Optional[int], b: Optional[int]) -> Optional[int]:
        if a is None:
            return b
        if b is None:
            return a
        return self.l1.compose_handles(a, b)

    def _orient(self, h: Optional[int], is_rev: bool) -> Optional[int]:
        return self._inv(h) if is_rev else h

    def _is_id_handle(self, h: Optional[int]) -> bool:
        if h is None:
            return True
        m = self.l1.agents[h].ports[0]
        return m is not None and m[1] == 0 and self.l1.agents[m[0]].tag == "VAL_ID"

    def _unwrap_id(self, h: Optional[int]) -> Optional[int]:
        """If handle `h` already normalized to bare `VAL_ID`, free the 1-node `VAL_ID` to `None`."""
        if h is not None and self._is_id_handle(h):
            p = self.l1.free_ext(h)
            assert p is not None
            self.l1._free(p[0])
            return None
        return h

    # =========================================================================
    # Layer-0 Graph Construction & Compilation
    # =========================================================================

    def alloc_l0(
        self,
        tag: str,
        lvl: Optional[int] = None,
        traj_h: Optional[int] = None,
        is_closed: bool = False,
        orig_id: Optional[int] = None,
    ) -> int:
        nid = self.next_id
        self.next_id += 1
        th: Optional[int] = None
        if tag in ("dupPos", "dupNeg"):
            if traj_h is None and lvl is not None:
                th = None if lvl == 0 else self.l1.new_bshift(0, lvl, False)
            else:
                th = traj_h
        oid = (nid if orig_id is None else orig_id) if tag in ("dupPos", "dupNeg") else -1
        self.nodes[nid] = L0Cell(tag=tag, traj_h=th, is_closed=is_closed, orig_id=oid)
        return nid

    def link(self, a: Endpoint, b: Endpoint, w_h: Optional[int] = None) -> None:
        """Create 1 undirected Layer-0 wire owning `w_h` (direction: `a -> b` is fwd, `b -> a` is rev)."""
        if a == b:
            self.closed_loops += 1
            self._drop(w_h)
            return
        w_h = self._unwrap_id(w_h)
        self.mate[a] = (b, w_h, False)
        self.mate[b] = (a, w_h, True)
        if w_h is not None:
            self.bipolar_silent_est += 1  # BipolarAF explicit M± attachment/absorption
        if a[0] == "port" and b[0] == "port" and a[2] == 0 and b[2] == 0:
            pa, pb = TAG_PRINCIPAL[self.nodes[a[1]].tag], TAG_PRINCIPAL[self.nodes[b[1]].tag]
            assert pa != pb, f"Same polarity principal link: {a} -- {b}"
            pair = (a[1], b[1]) if pa == POS else (b[1], a[1])
            if pair not in self.active_pairs:
                self.active_pairs.add(pair)
                self._active_fifo.append(pair)

    def compile_term(self, term: Term, placement: str = "allAPP", root_demand: str = "nfrc") -> int:
        assert is_closed(term), "PureLafontIN4IN requires a closed lambda-term"
        # Use undirected virtual edges storing `(other, h, is_rev)`
        adj: Dict[Tuple, List[Tuple[Tuple, Optional[int], bool]]] = {}
        vid_counter = 0

        def new_vjoint() -> Tuple[str, int]:
            nonlocal vid_counter
            vid_counter += 1
            return ("v", vid_counter)

        def vlink(a: Tuple, b: Tuple, w_h: Optional[int] = None) -> None:
            adj.setdefault(a, []).append((b, w_h, False))
            adj.setdefault(b, []).append((a, w_h, True))

        def ep_joint(ep: Endpoint) -> Tuple:
            return ("ep", ep)

        def make_del0_chain(cnt: int) -> Optional[int]:
            return None if cnt <= 0 else self.l1.new_bshift(0, cnt, False)

        def enc(t: Term, path: Tuple[str, ...]) -> Tuple[Tuple, Dict[int, Tuple[Tuple, int]]]:
            if isinstance(t, Var):
                j1, j2 = new_vjoint(), new_vjoint()
                vlink(j1, j2)
                return j1, {t.idx: (j2, 0)}
            if isinstance(t, Lam):
                body_root, body_fvs = enc(t.body, path + ("b",))
                is_cl = all(k == 0 for k in body_fvs.keys())
                l = self.alloc_l0("lam", is_closed=is_cl)
                vlink(ep_joint(("port", l, 2)), body_root)
                if 0 in body_fvs:
                    j0, cnt0 = body_fvs[0]
                    vlink(ep_joint(("port", l, 1)), j0, make_del0_chain(cnt0))
                else:
                    e = self.alloc_l0("eraNeg")
                    vlink(ep_joint(("port", l, 1)), ep_joint(("port", e, 0)))
                out_fvs: Dict[int, Tuple[Tuple, int]] = {}
                for k, (vj, cnt) in body_fvs.items():
                    if k > 0:
                        out_fvs[k - 1] = (vj, cnt + 1)
                return ep_joint(("port", l, 0)), out_fvs

            active = (placement == "allAPP") or (placement == "alt" and len(path) % 2 == 1)
            fn_root, fn_fvs = enc(t.fn, path + ("f",))
            arg_root, arg_fvs = enc(t.arg, path + ("a",))
            a = self.alloc_l0("app" if active else "lapp")
            vlink(ep_joint(("port", a, 0 if active else 2)), fn_root)
            vlink(ep_joint(("port", a, 1)), arg_root)
            out_fvs = {x: jc for x, jc in fn_fvs.items() if x not in arg_fvs}
            for x, (aj, acnt) in arg_fvs.items():
                if x in fn_fvs:
                    fj, fcnt = fn_fvs[x]
                    dp = self.alloc_l0("dupNeg", lvl=x)
                    vlink(ep_joint(("port", dp, 1)), fj, make_del0_chain(fcnt))
                    vlink(ep_joint(("port", dp, 2)), aj, make_del0_chain(acnt))
                    out_fvs[x] = (ep_joint(("port", dp, 0)), 0)
                else:
                    out_fvs[x] = (aj, acnt)
            return ep_joint(("port", a, 2 if active else 0)), out_fvs

        root_joint, fvs = enc(term, ())
        assert not fvs
        if root_demand in ("nfrc", "frc"):
            rd = self.alloc_l0("nfrcNeg" if root_demand == "nfrc" else "frc")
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
            prev = j
            curr, wh, rev = adj[j][0]
            acc = self._orient(wh, rev)
            while curr[0] == "v":
                nbrs = adj[curr]
                nxt, ws, wrev = nbrs[1] if nbrs[0][0] == prev else nbrs[0]
                acc = self._compose(acc, self._orient(ws, wrev))
                prev, curr = curr, nxt
            ep2: Endpoint = curr[1]
            visited_eps.add(ep1)
            visited_eps.add(ep2)
            self.link(ep1, ep2, acc)

        self.l1.normalize_step_boundary()
        return len(self.nodes)

    # =========================================================================
    # Layer-0 Active Pair Contraction (Exact Move-Semantics Ownership!)
    # =========================================================================

    def _begin_contract(self, pos_id: int, neg_id: int):
        a, b = self.nodes.pop(pos_id), self.nodes.pop(neg_id)
        oa, w_raw, is_rev = self.mate.pop(("port", pos_id, 0))
        ob, _, _ = self.mate.pop(("port", neg_id, 0))
        assert oa == ("port", neg_id, 0) and ob == ("port", pos_id, 0)
        w_ab = self._orient(w_raw, is_rev)

        ka, kb = len(TAG_AUX[a.tag]), len(TAG_AUX[b.tag])
        o2s: Dict[Endpoint, Endpoint] = {}
        sa = [o2s.setdefault(("port", pos_id, s), ("sock", s - 1, 0)) for s in range(1, ka + 1)]
        sb = [o2s.setdefault(("port", neg_id, s), ("sock", ka + s - 1, 0)) for s in range(1, kb + 1)]
        # Undirected outer wires: move ownership cleanly out of `self.mate`!
        self._sock_outer: Dict[Endpoint, Tuple[Endpoint, Optional[int], bool]] = {}
        handled_internal: Set[Tuple[Endpoint, Endpoint]] = set()
        for old_ep, sock in o2s.items():
            other, wh, orev = self.mate.pop(old_ep)
            if other in o2s:
                k = (min(old_ep, other), max(old_ep, other))
                if k not in handled_internal:
                    handled_internal.add(k)
                    self._sock_outer[sock] = (o2s[other], wh, orev)
            else:
                self.mate.pop(other)
                self._sock_outer[sock] = (other, wh, orev)
        self._pending: List[Tuple[Endpoint, Endpoint, Optional[int]]] = []
        return a, b, w_ab, sa, sb

    def _patch(self, u: Endpoint, v: Endpoint, w_h: Optional[int] = None) -> None:
        self._pending.append((u, v, w_h))

    def _end_contract(self) -> None:
        # Store (nbr, handle, is_rev, edge_id) so parallel 2-cycles never confuse edges!
        adj: Dict[Endpoint, List[Tuple[Endpoint, Optional[int], bool, int]]] = {}
        edge_handles: Dict[int, Optional[int]] = {}
        next_eid = 0

        def add_edge(u: Endpoint, v: Endpoint, w_h: Optional[int], rev_uv: bool = False) -> None:
            nonlocal next_eid
            eid = next_eid
            next_eid += 1
            edge_handles[eid] = w_h
            adj.setdefault(u, []).append((v, w_h, rev_uv, eid))
            adj.setdefault(v, []).append((u, w_h, not rev_uv, eid))

        for sock, (other, wh, orev) in self._sock_outer.items():
            add_edge(sock, other, wh, orev)

        for u, v, w in self._pending:
            if u[0] == "sock" or v[0] == "sock":
                add_edge(u, v, w, False)
            else:
                self.link(u, v, w)

        vis: Set[Endpoint] = set()
        used_eids: Set[int] = set()
        for ep in list(adj):
            if ep[0] == "sock" or ep in vis:
                continue
            cur, wh, rev, prev_eid = adj[ep][0]
            used_eids.add(prev_eid)
            acc = self._orient(wh, rev)
            while cur[0] == "sock":
                nbs = adj[cur]
                nxt, ws, wrev, eid = nbs[1] if nbs[0][3] == prev_eid else nbs[0]
                used_eids.add(eid)
                acc = self._compose(acc, self._orient(ws, wrev))
                prev_eid, cur = eid, nxt
            vis.update((ep, cur))
            self.link(ep, cur, acc)

        # Any remaining unused edges belong to closed socket-only loops -> drop each handle ONCE!
        for eid, wh in edge_handles.items():
            if eid not in used_eids:
                self.closed_loops += 1
                self._drop(wh)

        self._sock_outer.clear()
        self._pending.clear()
        self.l1.normalize_step_boundary()

    def step_pair(self, pos_id: int, neg_id: int) -> str:
        self.active_pairs.remove((pos_id, neg_id))
        self.u_commits += 1
        a, b, w_ab, ext_a, ext_b = self._begin_contract(pos_id, neg_id)
        ta, tb = a.tag, b.tag

        # 1. Erasers -> explicitly drop w_ab and dup trajectories via Meta-ERA!
        if ta == "eraPos" or tb == "eraNeg":
            self.era_commits += 1
            self._drop(w_ab)
            self._drop(a.traj_h)
            self._drop(b.traj_h)
            ext, other_tag = (ext_b, tb) if ta == "eraPos" else (ext_a, ta)
            for j, pol in enumerate(TAG_AUX[other_tag]):
                self._patch(ext[j], ("port", self.alloc_l0("eraPos" if pol == POS else "eraNeg"), 0))
            self._end_contract()
            return f"{ta}_{tb}"

        # 2. Zero-eval 10-tag demand control rules (strictly linear move of w_ab / traj!)
        if ta == "lapp" and tb in ("app", "frc", "nfrcNeg"):
            an, cn = self.alloc_l0("app"), self.alloc_l0(tb)
            self._patch(ext_a[0], ("port", an, 1))
            self._patch(ext_a[1], ("port", an, 0))
            self._patch(("port", an, 2), ("port", cn, 0), w_ab)
            for j, ep in enumerate(ext_b):
                self._patch(ep, ("port", cn, 1 + j))
            self._end_contract()
            return f"lapp_{tb}"

        if ta == "lam" and tb == "frc":
            ln = self.alloc_l0("lam", is_closed=a.is_closed)
            self._patch(("port", ln, 0), ext_b[0], w_ab)
            self._patch(ext_a[0], ("port", ln, 1))
            self._patch(ext_a[1], ("port", ln, 2))
            self._end_contract()
            return "lam_frc"

        if ta == "nfrcPos" and tb == "nfrcNeg":
            self._patch(ext_a[0], ext_b[0], w_ab)
            self._end_contract()
            return "nfrc_ann"

        if ta == "lam" and tb == "nfrcNeg":
            c0 = self.alloc_l0("lam", is_closed=a.is_closed)
            f0n, f1n = self.alloc_l0("nfrcPos"), self.alloc_l0("nfrcNeg")
            self._patch(("port", c0, 0), ext_b[0], w_ab)
            self._patch(ext_a[0], ("port", f0n, 0))
            self._patch(ext_a[1], ("port", f1n, 0))
            self._patch(("port", f0n, 1), ("port", c0, 1))
            self._patch(("port", f1n, 1), ("port", c0, 2))
            self._end_contract()
            return "lam_nfrcNeg"

        if ta == "nfrcPos":
            c0 = self.alloc_l0(tb, traj_h=b.traj_h, orig_id=(b.orig_id if tb == "dupNeg" else None))
            self._patch(ext_a[0], ("port", c0, 0), w_ab)
            for j, pol in enumerate(TAG_AUX[tb]):
                fj = self.alloc_l0("nfrcPos" if pol == POS else "nfrcNeg")
                self._patch(("port", fj, 0), ext_b[j])
                self._patch(("port", c0, j + 1), ("port", fj, 1))
            self._end_contract()
            return f"nfrcPos_{tb}"

        if ta == "dupPos" and tb in ("frc", "nfrcNeg"):
            c0, c1 = self.alloc_l0(tb), self.alloc_l0(tb)
            f0 = self.alloc_l0("dupPos", traj_h=a.traj_h, orig_id=a.orig_id)
            self._patch(ext_a[0], ("port", c0, 0))
            self._patch(ext_a[1], ("port", c1, 0))
            self._patch(("port", f0, 0), ext_b[0], w_ab)
            self._patch(("port", c0, 1), ("port", f0, 1))
            self._patch(("port", c1, 1), ("port", f0, 2))
            self._end_contract()
            return f"dupPos_{tb}"

        # 3. Beta (`lam >< app`) -> QueryPair `Q_BETA` on Layer 1!
        if ta == "lam" and tb == "app":
            self.beta_commits += 1
            if w_ab is None:
                is_slot0 = True
                w_keep: Optional[int] = None
            else:
                # Split w_ab via Meta-DUP: one copy for Q_BETA, one copy to build w_beta!
                w_q, w_keep = self._dup(w_ab)
                assert w_q is not None
                is_slot0 = self.l1.query_beta_slot0(w_q)
            del0 = self.l1.new_bshift(0, 1, True)
            if is_slot0:
                w_beta = self._compose(del0, w_keep)
            else:
                w_lifted = self._lift(w_keep, 1)
                w_beta = self._compose(w_lifted, del0)
            wb0, wb1 = self._dup(w_beta)
            self._patch(ext_a[0], ext_b[0], wb0)
            self._patch(ext_a[1], ext_b[1], wb1)
            self._end_contract()
            return "beta"

        # 4. `dupPos >< dupNeg` -> QueryPair `Q_DUP` on Layer 1!
        if ta == "dupPos" and tb == "dupNeg":
            # Optional Layer-0 Theorem D1 / Rule M zero-BK bypass (disabled by default for L1 stress test)
            if (
                self.enable_layer0_orig_fast_start
                and a.orig_id >= 0
                and a.orig_id == b.orig_id
                and a.orig_id not in self.dirty_origs
            ):
                self._drop(a.traj_h)
                self._drop(b.traj_h)
                self.dup_ann += 1
                w0, w1 = self._dup(w_ab)
                self._patch(ext_a[0], ext_b[0], w0)
                self._patch(ext_a[1], ext_b[1], w1)
                self.decisions.append((self.u_commits, "dup_ann"))
                self._end_contract()
                return "dup_ann"

            # Split w_ab: one copy for `p_ja = Cat(a.traj, w_ab)`, one copy kept for output wires/p_jb
            w_for_ja, w_keep = self._dup(w_ab)
            p_ja = self._compose(a.traj_h, w_for_ja)
            # Split p_ja and b.traj: one pair for QueryDup, one pair kept if dup_comm!
            ja_q, ja_keep = self._dup(p_ja)
            jb_q, jb_keep = self._dup(b.traj_h)
            if ja_q is None and jb_q is None:
                is_eq = True
            else:
                qa = ja_q if ja_q is not None else self.l1.new_id()
                qb = jb_q if jb_q is not None else self.l1.new_id()
                is_eq = self.l1.query_dup_eq(qa, qb)

            if is_eq:
                self.dup_ann += 1
                self._drop(ja_keep)
                self._drop(jb_keep)
                w0, w1 = self._dup(w_keep)
                self._patch(ext_a[0], ext_b[0], w0)
                self._patch(ext_a[1], ext_b[1], w1)
                rule = "dup_ann"
            else:
                self.dup_comm += 1
                if a.orig_id >= 0:
                    self.dirty_origs.add(a.orig_id)
                if b.orig_id >= 0:
                    self.dirty_origs.add(b.orig_id)
                # Need w_keep for p_jb (1 rev copy) + 4 inner wires (5 copies total!)
                w_for_jb, w_4 = self._dup(w_keep)
                w_rev = self._inv(w_for_jb)
                p_jb = self._compose(jb_keep, w_rev)
                jb0, jb1 = self._dup(p_jb)
                ja0, ja1 = self._dup(ja_keep)
                c0 = self.alloc_l0("dupNeg", traj_h=jb0, orig_id=b.orig_id)
                c1 = self.alloc_l0("dupNeg", traj_h=jb1, orig_id=b.orig_id)
                f0 = self.alloc_l0("dupPos", traj_h=ja0, orig_id=a.orig_id)
                f1 = self.alloc_l0("dupPos", traj_h=ja1, orig_id=a.orig_id)
                self._patch(ext_a[0], ("port", c0, 0), None)
                self._patch(ext_a[1], ("port", c1, 0), None)
                self._patch(("port", f0, 0), ext_b[0], None)
                self._patch(("port", f1, 0), ext_b[1], None)
                w_copies = self._dup_n(w_4, 4)
                k_idx = 0
                for i, c in enumerate((c0, c1)):
                    for j, f in enumerate((f0, f1)):
                        self._patch(("port", c, j + 1), ("port", f, i + 1), w_copies[k_idx])
                        k_idx += 1
                rule = "dup_comm"

            self.decisions.append((self.u_commits, rule))
            self._end_contract()
            return rule

        # 5. `dupPos >< app`
        if ta == "dupPos" and tb == "app":
            self.dup_app += 1
            w_ja, w_out = self._dup(w_ab)
            p_ja = self._compose(a.traj_h, w_ja)
            ja0, ja1 = self._dup(p_ja)
            w0, w1 = self._dup(w_out)
            c0, c1 = self.alloc_l0("app"), self.alloc_l0("app")
            f0 = self.alloc_l0("dupNeg", traj_h=ja0, orig_id=a.orig_id)
            f1 = self.alloc_l0("dupPos", traj_h=ja1, orig_id=a.orig_id)
            self._patch(ext_a[0], ("port", c0, 0), w0)
            self._patch(ext_a[1], ("port", c1, 0), w1)
            self._patch(("port", f0, 0), ext_b[0], None)
            self._patch(("port", f1, 0), ext_b[1], None)
            self._patch(("port", c0, 1), ("port", f0, 1), None)
            self._patch(("port", c1, 1), ("port", f0, 2), None)
            self._patch(("port", c0, 2), ("port", f1, 1), None)
            self._patch(("port", c1, 2), ("port", f1, 2), None)
            self._end_contract()
            return "dup_app"

        # 6. `lam >< dupNeg`
        if ta == "lam" and tb == "dupNeg":
            self.dup_lam += 1
            w_jb, w_out = self._dup(w_ab)
            w_rev = self._inv(w_jb)
            q = self._compose(b.traj_h, w_rev)
            q_lift = self._lift(q, 1)
            x0 = self.l1.new_bshift(0, 1, False)
            p_jb_lifted = self._compose(x0, q_lift)
            p0, p1 = self._dup(p_jb_lifted)
            w0, w1 = self._dup(w_out)
            c0 = self.alloc_l0("lam", is_closed=a.is_closed)
            c1 = self.alloc_l0("lam", is_closed=a.is_closed)
            f0 = self.alloc_l0("dupPos", traj_h=p0, orig_id=b.orig_id)
            f1 = self.alloc_l0("dupNeg", traj_h=p1, orig_id=b.orig_id)
            self._patch(("port", c0, 0), ext_b[0], w0)
            self._patch(("port", c1, 0), ext_b[1], w1)
            self._patch(ext_a[0], ("port", f0, 0), None)
            self._patch(ext_a[1], ("port", f1, 0), None)
            self._patch(("port", f0, 1), ("port", c0, 1), None)
            self._patch(("port", f0, 2), ("port", c1, 1), None)
            self._patch(("port", f1, 1), ("port", c0, 2), None)
            self._patch(("port", f1, 2), ("port", c1, 2), None)
            self._end_contract()
            return "dup_lam"

        # 7. `lapp >< dupNeg`
        if ta == "lapp" and tb == "dupNeg":
            self.dup_lapp += 1
            w_jb, w_out = self._dup(w_ab)
            w_rev = self._inv(w_jb)
            p_jb = self._compose(b.traj_h, w_rev)
            p0, p1 = self._dup(p_jb)
            w0, w1 = self._dup(w_out)
            c0, c1 = self.alloc_l0("lapp"), self.alloc_l0("lapp")
            f0 = self.alloc_l0("dupNeg", traj_h=p0, orig_id=b.orig_id)
            f1 = self.alloc_l0("dupNeg", traj_h=p1, orig_id=b.orig_id)
            self._patch(("port", c0, 0), ext_b[0], w0)
            self._patch(("port", c1, 0), ext_b[1], w1)
            self._patch(ext_a[0], ("port", f0, 0), None)
            self._patch(ext_a[1], ("port", f1, 0), None)
            self._patch(("port", f0, 1), ("port", c0, 1), None)
            self._patch(("port", f0, 2), ("port", c1, 1), None)
            self._patch(("port", f1, 1), ("port", c0, 2), None)
            self._patch(("port", f1, 2), ("port", c1, 2), None)
            self._end_contract()
            return "dup_lapp"

        raise RuntimeError(f"Unhandled active pair {ta} >< {tb}")

    def _pick_l0_pair(self, schedule: str, rng: random.Random) -> Tuple[int, int]:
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
        l0_schedule: str = "fifo",
        max_steps: int = 50_000,
        l0_seed: int = 0,
    ) -> IN4INRunResult:
        t0 = time.perf_counter()
        rng = random.Random(l0_seed)
        step_limit_hit = False
        try:
            while self.active_pairs and self.u_commits < max_steps:
                p = self._pick_l0_pair(l0_schedule, rng)
                self.step_pair(p[0], p[1])
        except L1StepLimitError:
            step_limit_hit = True
        dt = time.perf_counter() - t0
        return IN4INRunResult(
            strategy=self.strategy,
            l1_schedule=self.l1_schedule,
            l0_schedule=l0_schedule,
            era_cancel_dup=self.era_cancel_dup,
            u_commits=self.u_commits,
            halted=(len(self.active_pairs) == 0 and not step_limit_hit),
            step_limit_hit=step_limit_hit,
            beta_commits=self.beta_commits,
            dup_ann=self.dup_ann,
            dup_comm=self.dup_comm,
            dup_app=self.dup_app,
            dup_lam=self.dup_lam,
            dup_lapp=self.dup_lapp,
            era_commits=self.era_commits,
            bipolar_silent_est=self.bipolar_silent_est,
            l1_stats=self.l1.stats,
            final_live_l1_nodes=self.l1.live_l1_nodes,
            final_parked_gc=self.l1.count_parked_gc(),
            wall_s=round(dt, 4),
            decisions=list(self.decisions),
        )

    # =========================================================================
    # Pure Layer-1 Exact Dyadic Readback to λ-Term
    # =========================================================================

    def _eval_edge_nondestructive(
        self, ep: Endpoint, s: int, runs: Tuple[Tuple[int, int], ...],
    ) -> Tuple[int, Tuple[Tuple[int, int], ...]]:
        """Evaluate wire `ep -> nxt` on `(s, runs)` via Layer-1 `DUP` + `EVAL` without consuming the wire."""
        nxt, wh, is_rev = self.mate[ep]
        if wh is None:
            return s, runs
        h_keep, h_eval = self.l1.dup_handle(wh)
        # Update both endpoints of the undirected wire to point to `h_keep`
        self.mate[ep] = (nxt, h_keep, is_rev)
        self.mate[nxt] = (ep, h_keep, not is_rev)
        if is_rev:
            h_eval = self.l1.inv_handle(h_eval)
        return self.l1.eval_point_raw(h_eval, s, runs)

    def _eval_dup_traj_nondestructive(self, nid: int) -> Tuple[int, Tuple[Tuple[int, int], ...]]:
        cell = self.nodes[nid]
        if cell.traj_h is None:
            return 0, ()
        h_keep, h_eval = self.l1.dup_handle(cell.traj_h)
        cell.traj_h = h_keep
        return self.l1.eval_point_raw(h_eval, 0, ())

    def readback(self, fuel: int = 200_000) -> Term:
        """Exact Pure-$F^+$ Lambdascope readback powered exclusively by Layer-1 Pure Lafont Eval!"""
        saved_sched = self.l1.schedule
        saved_lim = self.l1.step_limit
        self.l1.schedule = "demand"
        self.l1.step_limit = max(saved_lim, self.l1.stats.total_steps + 5_000_000)
        dup_cache: Dict[int, Tuple[int, Tuple[Tuple[int, int], ...]]] = {}
        edge_cache: Dict[Tuple[Endpoint, int, Tuple[Tuple[int, int], ...]], Tuple[int, Tuple[Tuple[int, int], ...]]] = {}

        def dup_key(nid: int) -> Tuple[int, Tuple[Tuple[int, int], ...]]:
            if nid not in dup_cache:
                dup_cache[nid] = self._eval_dup_traj_nondestructive(nid)
            return dup_cache[nid]

        def transport(ctx: Tuple, ep: Endpoint) -> Tuple:
            if not ctx or self.mate[ep][1] is None:
                return ctx
            out: Dict[Tuple[int, Tuple[Tuple[int, int], ...]], Tuple[int, ...]] = {}
            for (s, runs), stk in ctx:
                ck = (ep, s, runs)
                pt = edge_cache.get(ck)
                if pt is None:
                    pt = self._eval_edge_nondestructive(ep, s, runs)
                    edge_cache[ck] = pt
                out[pt] = stk
            return tuple(sorted(out.items()))

        def go(ep: Endpoint, env: List[Tuple[int, Tuple]], ctx: Tuple, rem: int) -> Term:
            if rem <= 0:
                raise RuntimeError("Readback fuel exhausted")
            nxt, _, _ = self.mate[ep]
            ctx2 = transport(ctx, ep)
            if nxt == ROOT_EP:
                raise RuntimeError("Readback hit ROOT")
            nid, slot = nxt[1], nxt[2]
            c = self.nodes[nid]
            if c.tag in ("nfrcPos", "nfrcNeg", "frc"):
                return go(("port", nid, 1 if slot == 0 else 0), env, ctx2, rem - 1)
            if c.tag == "lam" and slot == 0:
                bk = (nid, ctx2)
                inner_ctx = tuple(((s + 1, runs), stk) for (s, runs), stk in ctx2)
                return Lam(go(("port", nid, 2), [bk] + env, inner_ctx, rem - 1))
            if c.tag == "lam" and slot == 1:
                outer_at_var = tuple(((s - 1, runs), stk) for (s, runs), stk in ctx2 if s >= 1)
                bk = (nid, outer_at_var)
                return Var(env.index(bk))
            if c.tag == "app" and slot == 2:
                return App(go(("port", nid, 0), env, ctx2, rem - 1), go(("port", nid, 1), env, ctx2, rem - 1))
            if c.tag == "lapp" and slot == 0:
                return App(go(("port", nid, 2), env, ctx2, rem - 1), go(("port", nid, 1), env, ctx2, rem - 1))
            if c.tag in ("dupNeg", "dupPos") and slot in (1, 2):
                d = dict(ctx2)
                k = dup_key(nid)
                d[k] = d.get(k, ()) + (slot,)
                return go(("port", nid, 0), env, tuple(sorted(d.items())), rem - 1)
            if c.tag in ("dupNeg", "dupPos") and slot == 0:
                d = dict(ctx2)
                k = dup_key(nid)
                stk = d[k]
                if len(stk) == 1:
                    del d[k]
                else:
                    d[k] = stk[:-1]
                return go(("port", nid, stk[-1]), env, tuple(sorted(d.items())), rem - 1)
            raise RuntimeError(f"Readback stuck at {c.tag} slot {slot}")

        try:
            return go(ROOT_EP, [], (), fuel)
        finally:
            self.l1.schedule = saved_sched
            self.l1.step_limit = saved_lim
