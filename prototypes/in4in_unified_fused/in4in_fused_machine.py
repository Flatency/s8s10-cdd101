"""Unified Fused Two-Layer S8S10-IN4IN Machine (`in4in_fused_machine.py`) — Candidate 101 (`s8s10-cdd101`).

Sprint 21B Track 21E: Fuses Track 21A (`Actor-Memo IN4IN`) + Track 21B (`Thompson Forward Shift`)
+ Linear Move-Semantics + Zero-Slicing `TransportLCP` + Right-Buffer `Transport(L, X, Y, R)`.

Combines:
  - **Layer 0 (Outer Object Net)**:
      * 10-tag S8S10 native core agents (`lam, app, lapp, frc, nfrcPos, nfrcNeg, eraPos, eraNeg, dupPos, dupNeg`).
      * 3-role Lean-verified **BipolarAF Manager** agents (`MgrPure+`, `MgrPure-`, `MgrTwo±`) with live
        `(w_pure=4, w_two=6, rate=21)` `PrefixCostCertificate` & `T_silent <= 14u` verification.
      * Non-blocking **`WaitPair`** (`dupPos >< dupNeg`) and **`WaitBeta`** (`lam >< app`) bridge agents.
      * **Linear Move-Semantics** on surviving Layer-0 cell ports and single-use intermediates: wires
        splice directly to their single downstream consumer without redundant `Clone`+`ERA` pairs, while
        every genuinely discarded/shared handle still emits genuine local Layer-1 `ERA` reclamation.
  - **Layer 1 (Inner Fused First-Order BK Meta-Net, `Layer1FusedNet`)**:
      * Strictly first-order, strongly normalizing, schedule-independent, ZERO Meta-Meta-BK.
      * Thompson Forward Shift + seam cancellation -> STRICT $O(1)$ live `MemoCell`s on `Omega(10k..50k)`!
      * Zero-slicing `TransportLCP` + cursor Z-Trie + Right-Buffer `TransportBuf(L, X, Y, R)`!
"""
from __future__ import annotations

import os
import random
import sys
import time
from collections import deque
from dataclasses import dataclass, field
from typing import Any, Deque, Dict, List, Optional, Set, Tuple

_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
_BASELINES = os.path.join(_ROOT, "research_baselines")
if _BASELINES not in sys.path:
    sys.path.insert(0, _BASELINES)

from lambda_term import App, Lam, Term, Var, is_closed  # noqa: E402
from layer1_fused_net import (  # noqa: E402
    BIT_EMPTY,
    BitCell,
    ID_ROPE,
    Layer1FusedNet,
    RopeCell,
)

POS, NEG = True, False
TAG_PRINCIPAL: Dict[str, bool] = {
    "lam": POS, "lapp": POS, "nfrcPos": POS, "eraPos": POS, "dupPos": POS,
    "app": NEG, "frc": NEG, "nfrcNeg": NEG, "eraNeg": NEG, "dupNeg": NEG,
}
TAG_AUX: Dict[str, Tuple[bool, ...]] = {
    "lam": (POS, NEG),      # 1:bind(POS), 2:body(NEG)
    "app": (NEG, POS),      # 1:arg(NEG),  2:res(POS)
    "lapp": (NEG, NEG),     # 1:arg(NEG),  2:fn(NEG)
    "frc": (POS,),          # 1:out(POS)
    "nfrcNeg": (POS,),      # 1:out(POS)
    "nfrcPos": (NEG,),      # 1:out(NEG)
    "eraNeg": (),
    "eraPos": (),
    "dupNeg": (POS, POS),   # 1:out1(POS), 2:out2(POS)
    "dupPos": (NEG, NEG),   # 1:out1(NEG), 2:out2(NEG)
}

Endpoint = Tuple[str, int, int]
ROOT_EP: Endpoint = ("pin", 0, 0)


class IN4INError(Exception):
    pass


def _flip(p: bool) -> bool:
    return not p


class L0Cell:
    """Layer-0 agent cell: `core`, `mgr` (BipolarAF), `wait_pair`, or `wait_beta`."""
    __slots__ = (
        "kind", "tag", "orient",
        "p_acc", "accs", "traj", "orig_id",
        "fwd", "bwd",
        "wait_w_ab", "wait_traj_a", "wait_traj_b",
        "wait_accs_a", "wait_accs_b", "wait_orig_a", "wait_orig_b",
    )

    def __init__(
        self,
        kind: str,
        tag: str = "",
        orient: bool = POS,
        p_acc: RopeCell = ID_ROPE,
        accs: Optional[List[RopeCell]] = None,
        traj: Optional[RopeCell] = None,
        orig_id: int = -1,
        fwd: RopeCell = ID_ROPE,
        bwd: RopeCell = ID_ROPE,
    ) -> None:
        self.kind = kind
        self.tag = tag
        self.orient = orient
        self.p_acc = p_acc
        self.accs = accs if accs is not None else []
        self.traj = traj
        self.orig_id = orig_id
        self.fwd = fwd
        self.bwd = bwd
        self.wait_w_ab: RopeCell = ID_ROPE
        self.wait_traj_a: Optional[RopeCell] = None
        self.wait_traj_b: Optional[RopeCell] = None
        self.wait_accs_a: List[RopeCell] = []
        self.wait_accs_b: List[RopeCell] = []
        self.wait_orig_a: int = -1
        self.wait_orig_b: int = -1

    def principal_pol(self) -> bool:
        if self.kind == "core":
            return TAG_PRINCIPAL[self.tag]
        if self.kind == "mgr":
            return self.orient
        raise IN4INError(f"Wait cell {self.kind} has Layer-1 principal port, not Layer-0!")

    def mgr_potential(self) -> int:
        if self.kind != "mgr":
            return 0
        return 4 if self.bwd is ID_ROPE else 6


@dataclass
class IN4INStats:
    u_commits: int = 0
    l0_silent_steps: int = 0
    l0_wait_spawns: int = 0
    l0_wait_wakes: int = 0
    beta_commits: int = 0
    dup_ann: int = 0
    dup_comm: int = 0
    dup_app: int = 0
    dup_lam: int = 0
    dup_lapp: int = 0
    era_commits: int = 0
    born_managers: int = 0
    cert_violations: int = 0
    max_potential: int = 0
    max_live_l0: int = 0
    max_live_managers: int = 0
    l0_steps_while_query_in_flight: int = 0
    l0_avail_redexes_samples: int = 0
    l0_avail_redexes_sum: int = 0
    max_l0_avail_while_in_flight: int = 0
    max_concurrent_wait_nodes: int = 0
    halted: bool = False
    wall_s: float = 0.0
    rule_counts: Dict[str, int] = field(default_factory=dict)


class IN4INFusedMachine:
    """Unified Fused Two-Layer S8S10-IN4IN Machine (Layer 0 S8S10+BipolarAF <-> Layer 1 Fused BK Meta-Net)."""

    def __init__(
        self,
        enable_pow: bool = True,
        enable_orbit_jump: bool = True,
        enable_boundary_cancel: bool = True,
        enable_actor_coalesce: bool = True,
        enable_thompson_shift: bool = True,
        enable_linear_move: bool = True,
        enable_transport_lcp: bool = True,
        record_decisions: bool = False,
    ) -> None:
        self.l1 = Layer1FusedNet(
            on_pair_result=self._on_pair_result,
            on_beta_result=self._on_beta_result,
            enable_pow=enable_pow,
            enable_orbit_jump=enable_orbit_jump,
            enable_boundary_cancel=enable_boundary_cancel,
            enable_actor_coalesce=enable_actor_coalesce,
            enable_thompson_shift=enable_thompson_shift,
            enable_linear_move=enable_linear_move,
            enable_transport_lcp=enable_transport_lcp,
        )
        self.nodes: Dict[int, L0Cell] = {}
        self.mate: Dict[Endpoint, Endpoint] = {}
        self.next_id = 0
        self.active_pairs: Set[Tuple[int, int]] = set()
        self._active_fifo: Deque[Tuple[int, int]] = deque()
        self._ready_waits: Deque[Tuple[int, bool]] = deque()
        self._ready_wait_set: Set[int] = set()
        self._wait_results: Dict[int, bool] = {}

        self.closed_loops = 0
        self._current_potential = 0
        self._live_managers = 0
        self._live_waits = 0
        self.stats = IN4INStats()
        self.record_decisions = record_decisions
        self.decisions: List[Tuple[int, str]] = []

    # -------------------------------------------------------------------------
    # Layer-1 -> Layer-0 Callbacks
    # -------------------------------------------------------------------------

    def _on_pair_result(self, wait_id: int, is_eq: bool) -> None:
        self._wait_results[wait_id] = is_eq
        if wait_id not in self._ready_wait_set:
            self._ready_wait_set.add(wait_id)
            self._ready_waits.append((wait_id, is_eq))

    def _on_beta_result(self, wait_id: int, is_slot0: bool) -> None:
        self._wait_results[wait_id] = is_slot0
        if wait_id not in self._ready_wait_set:
            self._ready_wait_set.add(wait_id)
            self._ready_waits.append((wait_id, is_slot0))

    # -------------------------------------------------------------------------
    # Layer-0 Cell Allocation (Linear Move-Semantics), Destruction (`ERA`), Wiring
    # -------------------------------------------------------------------------

    def _record_l0_peak(self) -> None:
        n = len(self.nodes)
        if n > self.stats.max_live_l0:
            self.stats.max_live_l0 = n
        if self._live_managers > self.stats.max_live_managers:
            self.stats.max_live_managers = self._live_managers

    def alloc_core(
        self,
        tag: str,
        p_acc: RopeCell = ID_ROPE,
        accs: Optional[List[RopeCell]] = None,
        traj: Optional[RopeCell] = None,
        lvl: Optional[int] = None,
        orig_id: Optional[int] = None,
        move_p_acc: bool = False,
        move_accs: bool = False,
        move_traj: bool = False,
    ) -> int:
        nid = self.next_id
        self.next_id += 1
        k = len(TAG_AUX[tag])
        own_p_acc = self.l1._pass_rope(p_acc, move_p_acc)
        if accs is None:
            own_accs = [ID_ROPE] * k
        else:
            assert len(accs) == k
            if move_accs:
                own_accs = [self.l1._pass_rope(a, True) for a in accs]
            else:
                own_accs = [self.l1.retain_rope(a) for a in accs]
        own_traj: Optional[RopeCell] = None
        if tag in ("dupPos", "dupNeg"):
            if traj is not None:
                own_traj = self.l1._pass_rope(traj, move_traj)
            else:
                assert lvl is not None
                own_traj = ID_ROPE if lvl == 0 else self.l1.mk_bshift(0, lvl, False)
        oid = (nid if orig_id is None else orig_id) if tag in ("dupPos", "dupNeg") else -1
        self.nodes[nid] = L0Cell(
            kind="core", tag=tag, p_acc=own_p_acc, accs=own_accs, traj=own_traj, orig_id=oid
        )
        self._record_l0_peak()
        return nid

    def alloc_mgr(
        self,
        orient: bool,
        fwd: RopeCell,
        bwd: RopeCell = ID_ROPE,
        move_fwd: bool = False,
        move_bwd: bool = False,
    ) -> int:
        nid = self.next_id
        self.next_id += 1
        own_fwd = self.l1._pass_rope(fwd, move_fwd)
        own_bwd = self.l1._pass_rope(bwd, move_bwd)
        cell = L0Cell(kind="mgr", orient=orient, fwd=own_fwd, bwd=own_bwd)
        self.nodes[nid] = cell
        self._live_managers += 1
        self._current_potential += cell.mgr_potential()
        self._record_l0_peak()
        return nid

    def _release_cell_ropes(self, cell: L0Cell) -> None:
        if cell.kind == "core":
            self.l1.emit_era_rope(cell.p_acc)
            for a in cell.accs:
                self.l1.emit_era_rope(a)
            self.l1.emit_era_rope(cell.traj)
        elif cell.kind == "mgr":
            self.l1.emit_era_rope(cell.fwd)
            self.l1.emit_era_rope(cell.bwd)
        elif cell.kind in ("wait_pair", "wait_beta"):
            self.l1.emit_era_rope(cell.wait_w_ab)
            self.l1.emit_era_rope(cell.wait_traj_a)
            self.l1.emit_era_rope(cell.wait_traj_b)
            for a in cell.wait_accs_a:
                self.l1.emit_era_rope(a)
            for b in cell.wait_accs_b:
                self.l1.emit_era_rope(b)

    def _pop_node(self, nid: int) -> L0Cell:
        cell = self.nodes.pop(nid)
        if cell.kind == "mgr":
            self._live_managers -= 1
            self._current_potential -= cell.mgr_potential()
        elif cell.kind in ("wait_pair", "wait_beta"):
            self._live_waits -= 1
        return cell

    def link(self, a: Endpoint, b: Endpoint) -> None:
        if a == b:
            self.closed_loops += 1
            return
        self.mate[a] = b
        self.mate[b] = a
        if a[0] == "port" and b[0] == "port" and a[2] == 0 and b[2] == 0:
            ca, cb = self.nodes[a[1]], self.nodes[b[1]]
            if ca.kind in ("wait_pair", "wait_beta") or cb.kind in ("wait_pair", "wait_beta"):
                raise IN4INError("Wait node cannot connect principal port to Layer 0")
            pa, pb = ca.principal_pol(), cb.principal_pol()
            if pa == pb:
                raise IN4INError(f"Same polarity principal link: {a}({ca.kind}:{ca.tag}) -- {b}({cb.kind}:{cb.tag})")
            pair = (a[1], b[1]) if pa == POS else (b[1], a[1])
            if pair not in self.active_pairs:
                self.active_pairs.add(pair)
                self._active_fifo.append(pair)

    # -------------------------------------------------------------------------
    # Compilation (Closed Lambda-Term -> BipolarAF S8S10 Net with Pure Wires!)
    # -------------------------------------------------------------------------

    def compile_term(self, term: Term, placement: str = "allAPP", root_demand: str = "nfrc") -> int:
        assert is_closed(term), "IN4INFusedMachine requires a closed lambda-term"
        adj: Dict[Tuple, List[Tuple[Tuple, RopeCell]]] = {}
        vid_counter = 0

        def new_vjoint() -> Tuple[str, int]:
            nonlocal vid_counter
            vid_counter += 1
            return ("v", vid_counter)

        def vlink(a: Tuple, b: Tuple, w: RopeCell = ID_ROPE, move_w: bool = False) -> None:
            w_fwd = self.l1._pass_rope(w, move_w)
            w_rev = self.l1.mk_rev(w_fwd)
            adj.setdefault(a, []).append((b, w_fwd))
            adj.setdefault(b, []).append((a, w_rev))

        def ep_joint(ep: Endpoint, pol: bool) -> Tuple:
            return ("ep", ep, pol)

        def make_del0_chain(cnt: int) -> RopeCell:
            return ID_ROPE if cnt <= 0 else self.l1.mk_bshift(0, cnt, False)

        def enc(t: Term, path: Tuple[str, ...]) -> Tuple[Tuple, Dict[int, Tuple[Tuple, int]]]:
            if isinstance(t, Var):
                j1, j2 = new_vjoint(), new_vjoint()
                vlink(j1, j2)
                return j1, {t.idx: (j2, 0)}
            if isinstance(t, Lam):
                body_root, body_fvs = enc(t.body, path + ("b",))
                l = self.alloc_core("lam")
                vlink(ep_joint(("port", l, 2), NEG), body_root)
                if 0 in body_fvs:
                    j0, cnt0 = body_fvs[0]
                    w0 = make_del0_chain(cnt0)
                    vlink(ep_joint(("port", l, 1), POS), j0, w0, move_w=True)
                else:
                    e = self.alloc_core("eraNeg")
                    vlink(ep_joint(("port", l, 1), POS), ep_joint(("port", e, 0), NEG))
                out_fvs: Dict[int, Tuple[Tuple, int]] = {}
                for k, (vj, cnt) in body_fvs.items():
                    if k > 0:
                        out_fvs[k - 1] = (vj, cnt + 1)
                return ep_joint(("port", l, 0), POS), out_fvs

            active = (placement == "allAPP") or (placement == "alt" and len(path) % 2 == 1)
            fn_root, fn_fvs = enc(t.fn, path + ("f",))
            arg_root, arg_fvs = enc(t.arg, path + ("a",))
            a = self.alloc_core("app" if active else "lapp")
            vlink(ep_joint(("port", a, 0 if active else 2), NEG), fn_root)
            vlink(ep_joint(("port", a, 1), NEG), arg_root)
            out_fvs = {x: jc for x, jc in fn_fvs.items() if x not in arg_fvs}
            for x, (aj, acnt) in arg_fvs.items():
                if x in fn_fvs:
                    fj, fcnt = fn_fvs[x]
                    dp = self.alloc_core("dupNeg", lvl=x)
                    wf = make_del0_chain(fcnt)
                    wa = make_del0_chain(acnt)
                    vlink(ep_joint(("port", dp, 1), POS), fj, wf, move_w=True)
                    vlink(ep_joint(("port", dp, 2), POS), aj, wa, move_w=True)
                    out_fvs[x] = (ep_joint(("port", dp, 0), NEG), 0)
                else:
                    out_fvs[x] = (aj, acnt)
            return ep_joint(("port", a, 2 if active else 0), POS), out_fvs

        root_joint, fvs = enc(term, ())
        assert not fvs
        if root_demand in ("nfrc", "frc"):
            rd = self.alloc_core("nfrcNeg" if root_demand == "nfrc" else "frc")
            vlink(ep_joint(ROOT_EP, NEG), ep_joint(("port", rd, 1), POS))
            vlink(ep_joint(("port", rd, 0), NEG), root_joint)
        elif root_demand == "none":
            vlink(ep_joint(ROOT_EP, NEG), root_joint)
        else:
            raise ValueError(root_demand)

        visited_eps: Set[Endpoint] = set()
        for j in list(adj.keys()):
            if j[0] != "ep":
                continue
            ep1: Endpoint = j[1]
            pol1: bool = j[2]
            if ep1 in visited_eps:
                continue
            prev, (curr, w_edge) = j, adj[j][0]
            acc = self.l1.retain_rope(w_edge)
            while curr[0] == "v":
                nbrs = adj[curr]
                nxt, ws = nbrs[1] if nbrs[0][0] == prev else nbrs[0]
                acc = self.l1.mk_cat(acc, ws, move_a=True)
                prev, curr = curr, nxt
            ep2: Endpoint = curr[1]
            visited_eps.add(ep1)
            visited_eps.add(ep2)
            if acc is ID_ROPE:
                self.link(ep1, ep2)
            elif ep1[0] == "port" and ep1[2] >= 1 and self.nodes[ep1[1]].accs[ep1[2] - 1] is ID_ROPE:
                self.nodes[ep1[1]].accs[ep1[2] - 1] = self.l1._pass_rope(acc, True)
                self.link(ep1, ep2)
            elif ep2[0] == "port" and ep2[2] >= 1 and self.nodes[ep2[1]].accs[ep2[2] - 1] is ID_ROPE:
                self.nodes[ep2[1]].accs[ep2[2] - 1] = self.l1.mk_rev(acc, move=True)
                self.link(ep1, ep2)
            else:
                m = self.alloc_mgr(orient=pol1, fwd=acc, bwd=ID_ROPE, move_fwd=True)
                self.link(ep1, ("port", m, 1))
                self.link(("port", m, 0), ep2)

        for edges in adj.values():
            for _, w in edges:
                self.l1.emit_era_rope(w)
        self.l1.drain_era()
        return len(self.nodes)

    # -------------------------------------------------------------------------
    # Local Contraction Helpers (Pure Unlabeled Wires + Linear Move Manager Emission)
    # -------------------------------------------------------------------------

    def _begin_contract(self, pos_id: int, neg_id: int) -> Tuple[L0Cell, L0Cell, List[Endpoint], List[Endpoint]]:
        a = self._pop_node(pos_id)
        b = self._pop_node(neg_id)
        oa = self.mate.pop(("port", pos_id, 0))
        ob = self.mate.pop(("port", neg_id, 0))
        assert oa == ("port", neg_id, 0) and ob == ("port", pos_id, 0)
        ka = 1 if a.kind == "mgr" else len(TAG_AUX[a.tag])
        kb = 1 if b.kind == "mgr" else len(TAG_AUX[b.tag])
        o2s: Dict[Endpoint, Endpoint] = {}
        sa = [o2s.setdefault(("port", pos_id, s), ("sock", s - 1, 0)) for s in range(1, ka + 1)]
        sb = [o2s.setdefault(("port", neg_id, s), ("sock", ka + s - 1, 0)) for s in range(1, kb + 1)]
        self._sock_outer: Dict[Endpoint, Endpoint] = {}
        for old_ep, sock in o2s.items():
            other = self.mate.pop(old_ep)
            if other in o2s:
                self._sock_outer[sock] = o2s[other]
            else:
                del self.mate[other]
                self._sock_outer[sock] = other
        self._pending: List[Tuple[Endpoint, Endpoint]] = []
        return a, b, sa, sb

    def _begin_contract_wait(self, wait_id: int) -> Tuple[L0Cell, List[Endpoint], List[Endpoint]]:
        w = self._pop_node(wait_id)
        o2s: Dict[Endpoint, Endpoint] = {}
        sa = [o2s.setdefault(("port", wait_id, s), ("sock", s - 1, 0)) for s in (1, 2)]
        sb = [o2s.setdefault(("port", wait_id, s), ("sock", s - 1, 0)) for s in (3, 4)]
        self._sock_outer = {}
        for old_ep, sock in o2s.items():
            other = self.mate.pop(old_ep)
            if other in o2s:
                self._sock_outer[sock] = o2s[other]
            else:
                del self.mate[other]
                self._sock_outer[sock] = other
        self._pending = []
        return w, sa, sb

    def _patch(self, u: Endpoint, v: Endpoint) -> None:
        self._pending.append((u, v))

    def _end_contract(self) -> None:
        adj: Dict[Endpoint, List[Endpoint]] = {}

        def add(u: Endpoint, v: Endpoint) -> None:
            adj.setdefault(u, []).append(v)
            adj.setdefault(v, []).append(u)

        seen: Set[Tuple[Endpoint, Endpoint]] = set()
        for sock, other in self._sock_outer.items():
            if other[0] == "sock":
                k = (min(sock, other), max(sock, other))
                if k not in seen:
                    seen.add(k)
                    add(sock, other)
            else:
                add(sock, other)
        for u, v in self._pending:
            if u[0] == "sock" or v[0] == "sock":
                add(u, v)
            else:
                self.link(u, v)
        vis: Set[Endpoint] = set()
        for ep in list(adj):
            if ep[0] == "sock" or ep in vis:
                continue
            prev, cur = ep, adj[ep][0]
            while cur[0] == "sock":
                nbs = adj[cur]
                nxt = nbs[1] if nbs[0] == prev else nbs[0]
                prev, cur = cur, nxt
            vis.add(ep)
            vis.add(cur)
            self.link(ep, cur)
        self._sock_outer.clear()
        self._pending.clear()

    def _emit_wire_pure(
        self,
        ep_from: Endpoint,
        pol_from: bool,
        ep_to: Endpoint,
        w_from_to: RopeCell,
        born: List[int],
        move_w: bool = False,
    ) -> None:
        """Connect `ep_from` (polarity `pol_from`) -> `ep_to` with rope `w_from_to`, emitting <= 1 pure manager."""
        if w_from_to is ID_ROPE:
            self._patch(ep_from, ep_to)
            return
        m = self.alloc_mgr(orient=pol_from, fwd=w_from_to, bwd=ID_ROPE, move_fwd=move_w)
        born[0] += 1
        self._patch(ep_from, ("port", m, 1))
        self._patch(("port", m, 0), ep_to)

    def _emit_wire_fused(
        self,
        ep_a: Endpoint,
        pol_a: bool,
        acc_a: RopeCell,
        w_mid: RopeCell,
        ep_b: Endpoint,
        acc_b: RopeCell,
        born: List[int],
        move_a: bool = False,
        move_mid: bool = False,
        move_b: bool = False,
    ) -> None:
        """Connect `ep_a` (polarity `pol_a`) -> `ep_b` with `rev(acc_a) · w_mid · acc_b`, emitting <= 1 manager."""
        fwd_part = self.l1.mk_cat(w_mid, acc_b, move_a=move_mid, move_b=move_b)
        if acc_a is ID_ROPE:
            if fwd_part is ID_ROPE:
                self._patch(ep_a, ep_b)
            else:
                m = self.alloc_mgr(orient=pol_a, fwd=fwd_part, bwd=ID_ROPE, move_fwd=True)
                born[0] += 1
                self._patch(ep_a, ("port", m, 1))
                self._patch(("port", m, 0), ep_b)
            return
        if fwd_part is ID_ROPE:
            m = self.alloc_mgr(orient=_flip(pol_a), fwd=acc_a, bwd=ID_ROPE, move_fwd=move_a)
            born[0] += 1
            self._patch(ep_a, ("port", m, 0))
            self._patch(("port", m, 1), ep_b)
            return
        bwd_part = self.l1.mk_rev(acc_a, move=move_a)
        if self.l1._is_mirror(bwd_part, fwd_part):
            self.l1.emit_era_rope(fwd_part)
            self.l1.emit_era_rope(bwd_part)
            self._patch(ep_a, ep_b)
            return
        m = self.alloc_mgr(orient=pol_a, fwd=fwd_part, bwd=bwd_part, move_fwd=True, move_bwd=True)
        born[0] += 1
        self._patch(ep_a, ("port", m, 1))
        self._patch(("port", m, 0), ep_b)

    # -------------------------------------------------------------------------
    # BipolarAF Silent Rules S1–S5 (`M >< Core`) with Linear Move-Semantics
    # -------------------------------------------------------------------------

    def _absorb_mgr_into_core(
        self,
        mgr: L0Cell,
        ext_m: Endpoint,
        core: L0Cell,
        ext_c: List[Endpoint],
        born: List[int],
    ) -> None:
        if core.tag in ("eraPos", "eraNeg"):
            ne = self.alloc_core(core.tag)
            self._patch(ext_m, ("port", ne, 0))
            return
        rev_fwd = self.l1.mk_rev(mgr.fwd, move=True)
        mgr.fwd = ID_ROPE
        new_p_acc = self.l1.mk_cat(core.p_acc, rev_fwd, move_a=True, move_b=True)
        core.p_acc = ID_ROPE
        moved_accs = core.accs
        core.accs = []
        moved_traj = core.traj
        core.traj = None
        nc = self.alloc_core(
            core.tag,
            p_acc=new_p_acc,
            accs=moved_accs,
            traj=moved_traj,
            orig_id=core.orig_id if core.orig_id >= 0 else None,
            move_p_acc=True,
            move_accs=True,
            move_traj=True,
        )
        if mgr.bwd is ID_ROPE:
            self._patch(ext_m, ("port", nc, 0))
        else:
            rev_bwd = self.l1.mk_rev(mgr.bwd, move=True)
            mgr.bwd = ID_ROPE
            self._emit_wire_pure(("port", nc, 0), _flip(mgr.orient), ext_m, rev_bwd, born, move_w=True)
        for j, ep in enumerate(ext_c):
            self._patch(ep, ("port", nc, j + 1))

    # -------------------------------------------------------------------------
    # Layer-0 Step Execution (Wait Wakeups + Silent S1–S6 + Native C1–C26)
    # -------------------------------------------------------------------------

    def _sample_concurrency(self) -> None:
        if self._live_waits > 0:
            avail = len(self.active_pairs)
            self.stats.l0_avail_redexes_samples += 1
            self.stats.l0_avail_redexes_sum += avail
            if avail > self.stats.max_l0_avail_while_in_flight:
                self.stats.max_l0_avail_while_in_flight = avail

    def _step_wait_wake(self, wait_id: int, ans: bool) -> str:
        phi_before = self._current_potential
        born = [0]
        w, ext_a, ext_b = self._begin_contract_wait(wait_id)
        self.stats.l0_wait_wakes += 1
        self.stats.u_commits += 1

        if w.kind == "wait_beta":
            self.stats.beta_commits += 1
            rule = "beta"
            if ans:
                w_beta = self.l1.mk_cat(self.l1.del0_fwd_rope, w.wait_w_ab, move_b=True)
            else:
                lifted = self.l1.mk_lift(w.wait_w_ab, 1, move=True)
                w_beta = self.l1.mk_cat(lifted, self.l1.del0_fwd_rope, move_a=True)
            w.wait_w_ab = ID_ROPE
            aa0, aa1 = w.wait_accs_a[0], w.wait_accs_a[1]
            ab0, ab1 = w.wait_accs_b[0], w.wait_accs_b[1]
            w.wait_accs_a = []
            w.wait_accs_b = []
            self._emit_wire_fused(ext_a[0], NEG, aa0, w_beta, ext_b[0], ab0, born, move_a=True, move_mid=False, move_b=True)
            self._emit_wire_fused(ext_a[1], POS, aa1, w_beta, ext_b[1], ab1, born, move_a=True, move_mid=True, move_b=True)
        else:
            assert w.kind == "wait_pair"
            assert w.wait_traj_a is not None and w.wait_traj_b is not None
            aa0, aa1 = w.wait_accs_a[0], w.wait_accs_a[1]
            ab0, ab1 = w.wait_accs_b[0], w.wait_accs_b[1]
            w.wait_accs_a = []
            w.wait_accs_b = []
            if ans:
                rule = "dup_ann"
                self.stats.dup_ann += 1
                w_ab = w.wait_w_ab
                w.wait_w_ab = ID_ROPE
                self._emit_wire_fused(ext_a[0], POS, aa0, w_ab, ext_b[0], ab0, born, move_a=True, move_mid=False, move_b=True)
                self._emit_wire_fused(ext_a[1], POS, aa1, w_ab, ext_b[1], ab1, born, move_a=True, move_mid=True, move_b=True)
            else:
                rule = "dup_comm"
                self.stats.dup_comm += 1
                w_ab = w.wait_w_ab
                w.wait_w_ab = ID_ROPE
                p_ja = self.l1.mk_cat(w.wait_traj_a, w_ab, move_a=True)
                w.wait_traj_a = None
                rev_w = self.l1.mk_rev(w_ab)
                p_jb = self.l1.mk_cat(w.wait_traj_b, rev_w, move_a=True, move_b=True)
                w.wait_traj_b = None
                # 4 copies of w_ab: retain 3, linear-move the 4th!
                w0 = self.l1.retain_rope(w_ab)
                w1 = self.l1.retain_rope(w_ab)
                w2 = self.l1.retain_rope(w_ab)
                w3 = self.l1._pass_rope(w_ab, True)
                c0 = self.alloc_core("dupNeg", accs=[w0, w1], traj=p_jb, orig_id=w.wait_orig_b, move_accs=True, move_traj=False)
                c1 = self.alloc_core("dupNeg", accs=[w2, w3], traj=p_jb, orig_id=w.wait_orig_b, move_accs=True, move_traj=True)
                f0 = self.alloc_core("dupPos", traj=p_ja, orig_id=w.wait_orig_a, move_traj=False)
                f1 = self.alloc_core("dupPos", traj=p_ja, orig_id=w.wait_orig_a, move_traj=True)
                ra0 = self.l1.mk_rev(aa0, move=True)
                ra1 = self.l1.mk_rev(aa1, move=True)
                self._emit_wire_pure(ext_a[0], POS, ("port", c0, 0), ra0, born, move_w=True)
                self._emit_wire_pure(ext_a[1], POS, ("port", c1, 0), ra1, born, move_w=True)
                self._emit_wire_pure(("port", f0, 0), POS, ext_b[0], ab0, born, move_w=True)
                self._emit_wire_pure(("port", f1, 0), POS, ext_b[1], ab1, born, move_w=True)
                self._patch(("port", c0, 1), ("port", f0, 1))
                self._patch(("port", c0, 2), ("port", f1, 1))
                self._patch(("port", c1, 1), ("port", f0, 2))
                self._patch(("port", c1, 2), ("port", f1, 2))
            if self.record_decisions:
                self.decisions.append((self.stats.u_commits, rule))

        self._end_contract()
        self._release_cell_ropes(w)

        phi_after = self._current_potential
        self.stats.born_managers += born[0]
        if phi_after > self.stats.max_potential:
            self.stats.max_potential = phi_after
        if 1 + born[0] + phi_after > phi_before + 21:
            self.stats.cert_violations += 1
        self.stats.rule_counts[rule] = self.stats.rule_counts.get(rule, 0) + 1
        return rule

    def _step_pair_l0(self, pos_id: int, neg_id: int) -> str:
        if self._live_waits > 0:
            self.stats.l0_steps_while_query_in_flight += 1
        phi_before = self._current_potential
        self.active_pairs.remove((pos_id, neg_id))
        a, b, ext_a, ext_b = self._begin_contract(pos_id, neg_id)
        born = [0]
        is_commit = False
        is_wait_spawn = False
        rule = ""

        # S6: M+ >< M-
        if a.kind == "mgr" and b.kind == "mgr":
            rule = "S6_mgr_cross"
            wa = self.l1.mk_cat(a.bwd, a.fwd, move_a=True, move_b=True)
            a.bwd = a.fwd = ID_ROPE
            wb = self.l1.mk_cat(b.bwd, b.fwd, move_a=True, move_b=True)
            b.bwd = b.fwd = ID_ROPE
            rwb = self.l1.mk_rev(wb, move=True)
            wab = self.l1.mk_cat(wa, rwb, move_a=True, move_b=True)
            self._emit_wire_pure(ext_a[0], POS, ext_b[0], wab, born, move_w=True)
            self._end_contract()

        # S1/S3/S4: M+ >< Core_neg
        elif a.kind == "mgr" and b.kind == "core":
            rule = f"S_mgrPos_{b.tag}"
            self._absorb_mgr_into_core(a, ext_a[0], b, ext_b, born)
            self._end_contract()

        # S2/S3/S5: Core_pos >< M-
        elif a.kind == "core" and b.kind == "mgr":
            rule = f"S_{a.tag}_mgrNeg"
            self._absorb_mgr_into_core(b, ext_b[0], a, ext_a, born)
            self._end_contract()

        # Native Core_pos >< Core_neg (C1–C26)
        else:
            ta, tb = a.tag, b.tag

            # C1–C9: Erasers FIRST (no wasted `w_ab` construction; genuine ERA on erased cell's ropes!)
            if ta == "eraPos" or tb == "eraNeg":
                is_commit = True
                self.stats.era_commits += 1
                rule = f"{ta}_{tb}"
                ext, other_tag = (ext_b, tb) if ta == "eraPos" else (ext_a, ta)
                for j, pol in enumerate(TAG_AUX[other_tag]):
                    e = self.alloc_core("eraPos" if pol == POS else "eraNeg")
                    self._patch(ext[j], ("port", e, 0))
                self._end_contract()
            else:
                rev_pb = self.l1.mk_rev(b.p_acc, move=True)
                b.p_acc = ID_ROPE
                w_ab = self.l1.mk_cat(a.p_acc, rev_pb, move_a=True, move_b=True)
                a.p_acc = ID_ROPE

                # C10–C12: lapp >< {app, frc, nfrcNeg}
                if ta == "lapp" and tb in ("app", "frc", "nfrcNeg"):
                    is_commit = True
                    rule = f"lapp_{tb}"
                    aa0, aa1 = a.accs[0], a.accs[1]
                    a.accs = []
                    ba = b.accs
                    b.accs = []
                    an = self.alloc_core("app", accs=[aa0, w_ab], move_accs=True)
                    cn = self.alloc_core(tb, accs=ba, move_accs=True)
                    self._patch(ext_a[0], ("port", an, 1))
                    ra1 = self.l1.mk_rev(aa1, move=True)
                    self._emit_wire_pure(ext_a[1], POS, ("port", an, 0), ra1, born, move_w=True)
                    self._patch(("port", an, 2), ("port", cn, 0))
                    for j, ep in enumerate(ext_b):
                        self._patch(ep, ("port", cn, j + 1))
                    self._end_contract()

                # C13: lam >< frc
                elif ta == "lam" and tb == "frc":
                    is_commit = True
                    rule = "lam_frc"
                    aa = a.accs
                    a.accs = []
                    ba0 = b.accs[0]
                    b.accs = []
                    ln = self.alloc_core("lam", p_acc=w_ab, accs=aa, move_p_acc=True, move_accs=True)
                    self._patch(ext_a[0], ("port", ln, 1))
                    self._patch(ext_a[1], ("port", ln, 2))
                    self._emit_wire_pure(("port", ln, 0), POS, ext_b[0], ba0, born, move_w=True)
                    self._end_contract()

                # C14: nfrcPos >< nfrcNeg
                elif ta == "nfrcPos" and tb == "nfrcNeg":
                    is_commit = True
                    rule = "nfrc_ann"
                    aa0 = a.accs[0]
                    ba0 = b.accs[0]
                    a.accs = []
                    b.accs = []
                    self._emit_wire_fused(ext_a[0], POS, aa0, w_ab, ext_b[0], ba0, born, move_a=True, move_mid=True, move_b=True)
                    self._end_contract()

                # C21: lam >< nfrcNeg
                elif ta == "lam" and tb == "nfrcNeg":
                    is_commit = True
                    rule = "lam_nfrcNeg"
                    aa0, aa1 = a.accs[0], a.accs[1]
                    a.accs = []
                    ba0 = b.accs[0]
                    b.accs = []
                    c0 = self.alloc_core("lam", p_acc=w_ab, move_p_acc=True)
                    f0n = self.alloc_core("nfrcPos")
                    f1n = self.alloc_core("nfrcNeg")
                    self._emit_wire_pure(("port", c0, 0), POS, ext_b[0], ba0, born, move_w=True)
                    ra0 = self.l1.mk_rev(aa0, move=True)
                    ra1 = self.l1.mk_rev(aa1, move=True)
                    self._emit_wire_pure(ext_a[0], NEG, ("port", f0n, 0), ra0, born, move_w=True)
                    self._emit_wire_pure(ext_a[1], POS, ("port", f1n, 0), ra1, born, move_w=True)
                    self._patch(("port", f0n, 1), ("port", c0, 1))
                    self._patch(("port", f1n, 1), ("port", c0, 2))
                    self._end_contract()

                # C15, C20, C22: nfrcPos >< {frc, dupNeg, app}
                elif ta == "nfrcPos":
                    is_commit = True
                    rule = f"nfrcPos_{tb}"
                    aa0 = a.accs[0]
                    a.accs = []
                    ba = b.accs
                    b.accs = []
                    btraj = b.traj
                    b.traj = None
                    rev_w = self.l1.mk_rev(w_ab, move=True)
                    c0 = self.alloc_core(
                        tb, p_acc=rev_w, traj=btraj,
                        orig_id=(b.orig_id if tb == "dupNeg" else None),
                        move_p_acc=True, move_traj=True,
                    )
                    ra0 = self.l1.mk_rev(aa0, move=True)
                    self._emit_wire_pure(ext_a[0], POS, ("port", c0, 0), ra0, born, move_w=True)
                    for j, pol in enumerate(TAG_AUX[tb]):
                        fj = self.alloc_core("nfrcPos" if pol == POS else "nfrcNeg")
                        self._emit_wire_pure(("port", fj, 0), pol, ext_b[j], ba[j], born, move_w=True)
                        self._patch(("port", c0, j + 1), ("port", fj, 1))
                    self._end_contract()

                # C18, C19: dupPos >< {frc, nfrcNeg}
                elif ta == "dupPos" and tb in ("frc", "nfrcNeg"):
                    is_commit = True
                    rule = f"dupPos_{tb}"
                    aa0, aa1 = a.accs[0], a.accs[1]
                    a.accs = []
                    atraj = a.traj
                    a.traj = None
                    ba0 = b.accs[0]
                    b.accs = []
                    c0 = self.alloc_core(tb)
                    c1 = self.alloc_core(tb)
                    f0 = self.alloc_core("dupPos", p_acc=w_ab, traj=atraj, orig_id=a.orig_id, move_p_acc=True, move_traj=True)
                    ra0 = self.l1.mk_rev(aa0, move=True)
                    ra1 = self.l1.mk_rev(aa1, move=True)
                    self._emit_wire_pure(ext_a[0], POS, ("port", c0, 0), ra0, born, move_w=True)
                    self._emit_wire_pure(ext_a[1], POS, ("port", c1, 0), ra1, born, move_w=True)
                    self._emit_wire_pure(("port", f0, 0), POS, ext_b[0], ba0, born, move_w=True)
                    self._patch(("port", c0, 1), ("port", f0, 1))
                    self._patch(("port", c1, 1), ("port", f0, 2))
                    self._end_contract()

                # C16: lam >< app (NON-BLOCKING `WaitBeta` -> Layer-1 `QueryBeta`!)
                elif ta == "lam" and tb == "app":
                    is_wait_spawn = True
                    rule = "spawn_wait_beta"
                    wid = self.next_id
                    self.next_id += 1
                    wc = L0Cell(kind="wait_beta", tag="wait_beta")
                    wc.wait_w_ab = self.l1._pass_rope(w_ab, True)
                    wc.wait_accs_a = [self.l1._pass_rope(x, True) for x in a.accs]
                    wc.wait_accs_b = [self.l1._pass_rope(x, True) for x in b.accs]
                    a.accs = []
                    b.accs = []
                    self.nodes[wid] = wc
                    self._live_waits += 1
                    self.stats.l0_wait_spawns += 1
                    if self._live_waits > self.stats.max_concurrent_wait_nodes:
                        self.stats.max_concurrent_wait_nodes = self._live_waits
                    self._record_l0_peak()
                    self._patch(ext_a[0], ("port", wid, 1))
                    self._patch(ext_a[1], ("port", wid, 2))
                    self._patch(ext_b[0], ("port", wid, 3))
                    self._patch(ext_b[1], ("port", wid, 4))
                    self._end_contract()
                    self.l1.submit_query_beta(wc.wait_w_ab, wid)

                # C17/C23: dupPos >< dupNeg (NON-BLOCKING `WaitPair` -> Layer-1 `QueryPair`!)
                elif ta == "dupPos" and tb == "dupNeg":
                    is_wait_spawn = True
                    rule = "spawn_wait_pair"
                    assert a.traj is not None and b.traj is not None
                    wid = self.next_id
                    self.next_id += 1
                    wc = L0Cell(kind="wait_pair", tag="wait_pair")
                    wc.wait_w_ab = self.l1._pass_rope(w_ab, True)
                    wc.wait_traj_a = self.l1._pass_rope(a.traj, True)
                    wc.wait_traj_b = self.l1._pass_rope(b.traj, True)
                    a.traj = None
                    b.traj = None
                    wc.wait_accs_a = [self.l1._pass_rope(x, True) for x in a.accs]
                    wc.wait_accs_b = [self.l1._pass_rope(x, True) for x in b.accs]
                    a.accs = []
                    b.accs = []
                    wc.wait_orig_a = a.orig_id
                    wc.wait_orig_b = b.orig_id
                    self.nodes[wid] = wc
                    self._live_waits += 1
                    self.stats.l0_wait_spawns += 1
                    if self._live_waits > self.stats.max_concurrent_wait_nodes:
                        self.stats.max_concurrent_wait_nodes = self._live_waits
                    self._record_l0_peak()
                    self._patch(ext_a[0], ("port", wid, 1))
                    self._patch(ext_a[1], ("port", wid, 2))
                    self._patch(ext_b[0], ("port", wid, 3))
                    self._patch(ext_b[1], ("port", wid, 4))
                    self._end_contract()
                    p_ja = self.l1.mk_cat(wc.wait_traj_a, wc.wait_w_ab)
                    self.l1.submit_query_pair(p_ja, wc.wait_traj_b, wid, move_a=True)

                # C24: dupPos >< app (ZERO evals!)
                elif ta == "dupPos" and tb == "app":
                    is_commit = True
                    self.stats.dup_app += 1
                    rule = "dup_app"
                    assert a.traj is not None
                    aa0, aa1 = a.accs[0], a.accs[1]
                    a.accs = []
                    ba0, ba1 = b.accs[0], b.accs[1]
                    b.accs = []
                    p_ja = self.l1.mk_cat(a.traj, w_ab, move_a=True)
                    a.traj = None
                    rev_w = self.l1.mk_rev(w_ab, move=True)
                    c0 = self.alloc_core("app", p_acc=rev_w, move_p_acc=False)
                    c1 = self.alloc_core("app", p_acc=rev_w, move_p_acc=True)
                    f0 = self.alloc_core("dupNeg", traj=p_ja, orig_id=a.orig_id, move_traj=False)
                    f1 = self.alloc_core("dupPos", traj=p_ja, orig_id=a.orig_id, move_traj=True)
                    ra0 = self.l1.mk_rev(aa0, move=True)
                    ra1 = self.l1.mk_rev(aa1, move=True)
                    self._emit_wire_pure(ext_a[0], POS, ("port", c0, 0), ra0, born, move_w=True)
                    self._emit_wire_pure(ext_a[1], POS, ("port", c1, 0), ra1, born, move_w=True)
                    self._emit_wire_pure(("port", f0, 0), NEG, ext_b[0], ba0, born, move_w=True)
                    self._emit_wire_pure(("port", f1, 0), POS, ext_b[1], ba1, born, move_w=True)
                    self._patch(("port", c0, 1), ("port", f0, 1))
                    self._patch(("port", c1, 1), ("port", f0, 2))
                    self._patch(("port", c0, 2), ("port", f1, 1))
                    self._patch(("port", c1, 2), ("port", f1, 2))
                    self._end_contract()

                # C25: lam >< dupNeg (ZERO evals! Exact orbit closure `x0 · lift(q, 1)`!)
                elif ta == "lam" and tb == "dupNeg":
                    is_commit = True
                    self.stats.dup_lam += 1
                    rule = "dup_lam"
                    assert b.traj is not None
                    aa0, aa1 = a.accs[0], a.accs[1]
                    a.accs = []
                    ba0, ba1 = b.accs[0], b.accs[1]
                    b.accs = []
                    rev_w = self.l1.mk_rev(w_ab)
                    q = self.l1.mk_cat(b.traj, rev_w, move_a=True, move_b=True)
                    b.traj = None
                    lq = self.l1.mk_lift(q, 1, move=True)
                    p_jb_lifted = self.l1.mk_cat(self.l1.x0_rope, lq, move_b=True)
                    c0 = self.alloc_core("lam", p_acc=w_ab, move_p_acc=False)
                    c1 = self.alloc_core("lam", p_acc=w_ab, move_p_acc=True)
                    f0 = self.alloc_core("dupPos", traj=p_jb_lifted, orig_id=b.orig_id, move_traj=False)
                    f1 = self.alloc_core("dupNeg", traj=p_jb_lifted, orig_id=b.orig_id, move_traj=True)
                    self._emit_wire_pure(("port", c0, 0), POS, ext_b[0], ba0, born, move_w=True)
                    self._emit_wire_pure(("port", c1, 0), POS, ext_b[1], ba1, born, move_w=True)
                    ra0 = self.l1.mk_rev(aa0, move=True)
                    ra1 = self.l1.mk_rev(aa1, move=True)
                    self._emit_wire_pure(ext_a[0], NEG, ("port", f0, 0), ra0, born, move_w=True)
                    self._emit_wire_pure(ext_a[1], POS, ("port", f1, 0), ra1, born, move_w=True)
                    self._patch(("port", f0, 1), ("port", c0, 1))
                    self._patch(("port", f0, 2), ("port", c1, 1))
                    self._patch(("port", f1, 1), ("port", c0, 2))
                    self._patch(("port", f1, 2), ("port", c1, 2))
                    self._end_contract()

                # C26: lapp >< dupNeg (ZERO evals!)
                elif ta == "lapp" and tb == "dupNeg":
                    is_commit = True
                    self.stats.dup_lapp += 1
                    rule = "dup_lapp"
                    assert b.traj is not None
                    aa0, aa1 = a.accs[0], a.accs[1]
                    a.accs = []
                    ba0, ba1 = b.accs[0], b.accs[1]
                    b.accs = []
                    rev_w = self.l1.mk_rev(w_ab)
                    p_jb = self.l1.mk_cat(b.traj, rev_w, move_a=True, move_b=True)
                    b.traj = None
                    c0 = self.alloc_core("lapp", p_acc=w_ab, move_p_acc=False)
                    c1 = self.alloc_core("lapp", p_acc=w_ab, move_p_acc=True)
                    f0 = self.alloc_core("dupNeg", traj=p_jb, orig_id=b.orig_id, move_traj=False)
                    f1 = self.alloc_core("dupNeg", traj=p_jb, orig_id=b.orig_id, move_traj=True)
                    self._emit_wire_pure(("port", c0, 0), POS, ext_b[0], ba0, born, move_w=True)
                    self._emit_wire_pure(("port", c1, 0), POS, ext_b[1], ba1, born, move_w=True)
                    ra0 = self.l1.mk_rev(aa0, move=True)
                    ra1 = self.l1.mk_rev(aa1, move=True)
                    self._emit_wire_pure(ext_a[0], POS, ("port", f0, 0), ra0, born, move_w=True)
                    self._emit_wire_pure(ext_a[1], POS, ("port", f1, 0), ra1, born, move_w=True)
                    self._patch(("port", f0, 1), ("port", c0, 1))
                    self._patch(("port", f0, 2), ("port", c1, 1))
                    self._patch(("port", f1, 1), ("port", c0, 2))
                    self._patch(("port", f1, 2), ("port", c1, 2))
                    self._end_contract()

                else:
                    self.l1.emit_era_rope(w_ab)
                    raise IN4INError(f"Unhandled active pair {ta} >< {tb}")

        self._release_cell_ropes(a)
        self._release_cell_ropes(b)

        phi_after = self._current_potential
        self.stats.born_managers += born[0]
        if phi_after > self.stats.max_potential:
            self.stats.max_potential = phi_after
        if not is_wait_spawn:
            if is_commit:
                self.stats.u_commits += 1
                if 1 + born[0] + phi_after > phi_before + 21:
                    self.stats.cert_violations += 1
            else:
                self.stats.l0_silent_steps += 1
                if 1 + born[0] + phi_after > phi_before:
                    self.stats.cert_violations += 1
        self.stats.rule_counts[rule] = self.stats.rule_counts.get(rule, 0) + 1
        return rule

    # -------------------------------------------------------------------------
    # Unified Two-Layer Scheduler (`run`)
    # -------------------------------------------------------------------------

    def _pick_l0_pair(self, order: str, rng: random.Random) -> Tuple[int, int]:
        if order == "fifo":
            while self._active_fifo:
                p = self._active_fifo.popleft()
                if p in self.active_pairs:
                    return p
            return min(self.active_pairs)
        if order == "lifo":
            while self._active_fifo:
                p = self._active_fifo.pop()
                if p in self.active_pairs:
                    return p
            return max(self.active_pairs)
        if order == "random":
            return rng.choice(sorted(self.active_pairs))
        return min(self.active_pairs)

    def _pick_ready_wait(self, order: str, rng: random.Random) -> Tuple[int, bool]:
        if order == "lifo":
            wid, ans = self._ready_waits.pop()
            self._ready_wait_set.remove(wid)
            return wid, ans
        if order == "random":
            wid = rng.choice(sorted(self._ready_wait_set))
            self._ready_wait_set.remove(wid)
            return wid, self._wait_results[wid]
        while self._ready_waits:
            wid, ans = self._ready_waits.popleft()
            if wid in self._ready_wait_set:
                self._ready_wait_set.remove(wid)
                return wid, ans
        wid = min(self._ready_wait_set)
        self._ready_wait_set.remove(wid)
        return wid, self._wait_results[wid]

    def run(
        self,
        schedule: str = "fifo_sync",
        seed: int = 0,
        max_commits: int = 50_000,
        max_wall_s: float = 0.0,
    ) -> IN4INStats:
        t0 = time.perf_counter()
        rng = random.Random(seed)
        tick = 0

        while (self.active_pairs or self._ready_wait_set or self.l1.has_active_work()) and self.stats.u_commits < max_commits:
            if max_wall_s > 0.0 and (tick & 1023) == 0 and (time.perf_counter() - t0) >= max_wall_s:
                break
            tick += 1

            if schedule == "fifo_sync":
                if self._ready_wait_set:
                    wid, ans = self._pick_ready_wait("fifo", rng)
                    self._step_wait_wake(wid, ans)
                elif self.l1.has_active_work():
                    self._sample_concurrency()
                    self.l1.step_l1("fifo")
                else:
                    p = self._pick_l0_pair("fifo", rng)
                    self._step_pair_l0(p[0], p[1])

            elif schedule == "lifo_sync":
                if self._ready_wait_set:
                    wid, ans = self._pick_ready_wait("lifo", rng)
                    self._step_wait_wake(wid, ans)
                elif self.l1.has_active_work():
                    self._sample_concurrency()
                    self.l1.step_l1("lifo")
                else:
                    p = self._pick_l0_pair("lifo", rng)
                    self._step_pair_l0(p[0], p[1])

            elif schedule == "fifo_interleaved":
                if tick & 1:
                    if self._ready_wait_set:
                        wid, ans = self._pick_ready_wait("fifo", rng)
                        self._step_wait_wake(wid, ans)
                    elif self.active_pairs:
                        self._sample_concurrency()
                        p = self._pick_l0_pair("fifo", rng)
                        self._step_pair_l0(p[0], p[1])
                    elif self.l1.has_active_work():
                        self._sample_concurrency()
                        self.l1.step_l1("fifo")
                else:
                    if self.l1.has_active_work():
                        self._sample_concurrency()
                        self.l1.step_l1("fifo")
                    elif self._ready_wait_set:
                        wid, ans = self._pick_ready_wait("fifo", rng)
                        self._step_wait_wake(wid, ans)
                    elif self.active_pairs:
                        p = self._pick_l0_pair("fifo", rng)
                        self._step_pair_l0(p[0], p[1])

            elif schedule == "l0_greedy":
                if self._ready_wait_set:
                    wid, ans = self._pick_ready_wait("fifo", rng)
                    self._step_wait_wake(wid, ans)
                elif self.active_pairs:
                    self._sample_concurrency()
                    p = self._pick_l0_pair("fifo", rng)
                    self._step_pair_l0(p[0], p[1])
                elif self.l1.has_active_work():
                    self._sample_concurrency()
                    self.l1.step_l1("fifo")

            elif schedule == "random_interleaved":
                choices: List[str] = []
                if self.active_pairs:
                    choices.append("l0")
                if self._ready_wait_set:
                    choices.append("wake")
                if self.l1.has_active_work():
                    choices.append("l1")
                pick = rng.choice(choices)
                if pick == "l0":
                    self._sample_concurrency()
                    p = self._pick_l0_pair("random", rng)
                    self._step_pair_l0(p[0], p[1])
                elif pick == "wake":
                    wid, ans = self._pick_ready_wait("random", rng)
                    self._step_wait_wake(wid, ans)
                else:
                    self._sample_concurrency()
                    self.l1.step_l1("random", rng)
            else:
                raise ValueError(f"Unknown schedule: {schedule}")

        self.l1.drain_era()
        self.stats.wall_s = time.perf_counter() - t0
        self.stats.halted = (not self.active_pairs) and (not self._ready_wait_set) and (self._live_waits == 0)
        return self.stats

    # -------------------------------------------------------------------------
    # Online Reachability Audit & Full Teardown 100% RC Leak Audit
    # -------------------------------------------------------------------------

    def audit_live_reachability(self) -> Dict[str, Any]:
        self.l1.drain_era()
        seen_ropes: Set[int] = set()
        seen_bits: Set[int] = set()

        def walk_bit(b: Optional[BitCell]) -> None:
            if b is None or b.is_const or b.uid in seen_bits:
                return
            seen_bits.add(b.uid)
            walk_bit(b.base)
            walk_bit(b.left)
            walk_bit(b.right)

        def walk_ztrie(memo: Optional[Dict[int, list]]) -> None:
            if not memo:
                return
            stk = list(memo.values())
            while stk:
                nd = stk.pop()
                walk_bit(nd[1])
                if nd[0] == "L":
                    walk_bit(nd[3])
                    walk_bit(nd[4])
                else:
                    for ch in nd[2].values():
                        stk.append(ch)
                    if nd[3] is not None:
                        walk_bit(nd[3][2])
                        walk_bit(nd[3][3])

        def walk_rope(r: Optional[RopeCell]) -> None:
            if r is None or r.is_const or r.uid in seen_ropes:
                return
            seen_ropes.add(r.uid)
            walk_rope(r.left)
            walk_rope(r.right)
            if r.base_pt is not None:
                walk_bit(r.base_pt[1])
            walk_ztrie(r.memo_fwd)
            walk_ztrie(r.memo_rev)

        walk_rope(self.l1.x0_rope)
        walk_rope(self.l1.del0_fwd_rope)
        for c in self.nodes.values():
            if c.kind == "core":
                walk_rope(c.p_acc)
                for a in c.accs:
                    walk_rope(a)
                walk_rope(c.traj)
            elif c.kind == "mgr":
                walk_rope(c.fwd)
                walk_rope(c.bwd)
            else:
                walk_rope(c.wait_w_ab)
                walk_rope(c.wait_traj_a)
                walk_rope(c.wait_traj_b)
                for a in c.wait_accs_a:
                    walk_rope(a)
                for b in c.wait_accs_b:
                    walk_rope(b)

        live_r = self.l1.stats.live_rope_cells
        live_b = self.l1.stats.live_bit_cells
        unreach_r = live_r - len(seen_ropes)
        unreach_b = live_b - len(seen_bits)
        return {
            "live_ropes": live_r,
            "reachable_ropes": len(seen_ropes),
            "unreachable_ropes": unreach_r,
            "live_bits": live_b,
            "reachable_bits": len(seen_bits),
            "unreachable_bits": unreach_b,
            "unreachable_total": unreach_r + unreach_b,
            "zero_online_leaks": (unreach_r == 0 and unreach_b == 0 and self.l1.stats.live_l1_agents == 0),
        }

    def teardown_and_audit_rc(self) -> Dict[str, Any]:
        while self.l1.has_active_work():
            self.l1.step_l1("fifo")
        for nid in list(self.nodes.keys()):
            cell = self._pop_node(nid)
            self._release_cell_ropes(cell)
        self.mate.clear()
        self.active_pairs.clear()
        self._active_fifo.clear()
        self._ready_waits.clear()
        self._ready_wait_set.clear()
        self._wait_results.clear()
        self.l1.drain_era()
        self.l1.teardown_constants()
        return {
            "allocated_memo_cells": self.l1.stats.memo_cells_allocated,
            "reclaimed_memo_cells": self.l1.stats.memo_cells_reclaimed,
            "live_memo_cells_after_teardown": self.l1.stats.live_memo_cells,
            "live_rope_cells_after_teardown": self.l1.stats.live_rope_cells,
            "live_bit_cells_after_teardown": self.l1.stats.live_bit_cells,
            "live_l1_agents_after_teardown": self.l1.stats.live_l1_agents,
            "rope_dir_size": len(self.l1._rope_dir),
            "bit_dir_size": len(self.l1._bit_dir),
            "leak_free": (
                self.l1.stats.live_memo_cells == 0
                and self.l1.stats.live_l1_agents == 0
                and len(self.l1._rope_dir) == 0
                and len(self.l1._bit_dir) == 0
            ),
        }

    # -------------------------------------------------------------------------
    # Exact Dyadic-Point Readback
    # -------------------------------------------------------------------------

    def readback(self, fuel: int = 200_000) -> Term:
        rb_eval_cache: Dict[Tuple[int, int, str], Tuple[int, str]] = {}

        def transport_ctx(ctx: Tuple, w: RopeCell) -> Tuple:
            if not ctx or w is ID_ROPE:
                return ctx
            out = {}
            for (slot, bstr), stk in ctx:
                ckey = (w.uid, slot, bstr)
                hit = rb_eval_cache.get(ckey)
                if hit is None:
                    bc = self.l1.bit_from_str(bstr)
                    s2, b2 = self.l1.eval_point_sync(w, (slot, bc))
                    hit = (s2, self.l1.bit_to_str(b2))
                    self.l1.emit_era_bit(bc)
                    self.l1.emit_era_bit(b2)
                    self.l1.drain_era()
                    rb_eval_cache[ckey] = hit
                out[hit] = stk
            return tuple(sorted(out.items()))

        def iv_key(c: L0Cell) -> Tuple[int, str]:
            assert c.traj is not None
            ckey = (c.traj.uid, 0, "")
            hit = rb_eval_cache.get(ckey)
            if hit is None:
                s2, b2 = self.l1.eval_point_sync(c.traj, (0, BIT_EMPTY))
                hit = (s2, self.l1.bit_to_str(b2))
                self.l1.emit_era_bit(b2)
                self.l1.drain_era()
                rb_eval_cache[ckey] = hit
            return hit

        def step_out_rope(ep: Endpoint) -> RopeCell:
            if ep == ROOT_EP:
                return ID_ROPE
            c = self.nodes[ep[1]]
            s = ep[2]
            if c.kind == "core":
                return c.p_acc if s == 0 else c.accs[s - 1]
            return ID_ROPE

        def step_in_rope(ep: Endpoint) -> RopeCell:
            if ep == ROOT_EP:
                return ID_ROPE
            c = self.nodes[ep[1]]
            s = ep[2]
            if c.kind == "core":
                out_r = c.p_acc if s == 0 else c.accs[s - 1]
                return self.l1.mk_rev(out_r)
            return ID_ROPE

        def go(ep: Endpoint, env: List[Tuple[int, Tuple]], ctx: Tuple, rem: int) -> Term:
            if rem <= 0:
                raise IN4INError("Readback fuel exhausted")
            w_out = step_out_rope(ep)
            ctx1 = transport_ctx(ctx, w_out)
            nxt = self.mate[ep]
            while nxt != ROOT_EP and self.nodes[nxt[1]].kind == "mgr":
                m = self.nodes[nxt[1]]
                s_in = nxt[2]
                if s_in == 1:
                    wm = self.l1.mk_cat(m.bwd, m.fwd)
                    ctx1 = transport_ctx(ctx1, wm)
                    self.l1.emit_era_rope(wm)
                    nxt = self.mate[("port", nxt[1], 0)]
                else:
                    rf = self.l1.mk_rev(m.fwd)
                    rb = self.l1.mk_rev(m.bwd)
                    wm = self.l1.mk_cat(rf, rb, move_a=True, move_b=True)
                    ctx1 = transport_ctx(ctx1, wm)
                    self.l1.emit_era_rope(wm)
                    nxt = self.mate[("port", nxt[1], 1)]
                self.l1.drain_era()

            if nxt == ROOT_EP:
                raise IN4INError("Readback hit ROOT")
            w_in = step_in_rope(nxt)
            ctx2 = transport_ctx(ctx1, w_in)
            self.l1.emit_era_rope(w_in)
            self.l1.drain_era()

            nid, slot = nxt[1], nxt[2]
            c = self.nodes[nid]
            assert c.kind == "core", f"Readback hit non-core {c.kind}"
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
            raise IN4INError(f"Readback stuck at {c.tag} slot {slot}")

        return go(ROOT_EP, [], (), fuel)
