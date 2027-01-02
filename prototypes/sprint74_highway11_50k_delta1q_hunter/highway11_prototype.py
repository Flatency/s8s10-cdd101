#!/usr/bin/env python3
r"""Sprint 74 — Track 74B1: Highway #11 (`Plandowski Periodic Q^m-Motif Coalescing +
Single-Query Multi-Visit Clause-Split Microscope ΔC_1q`) Python Reference Implementation.

Builds directly on Track 73B1's Highway #10+ (`Underflow Range Coalescing` + `lambda_pos Polarized
Demand Slicing` + `Deterministic Plandowski/Lohrey SLP-LCP`) with TWO major additions:
  1. **Plandowski Periodic `Q^m`-Motif Coalescing (`MotifClause`)**:
     - Generalizes `0^k` coalescing to arbitrary periodic motifs `Q^m`:
         `(pre_req, motif_q, [m_lo, m_hi], suf_req, ub_rem, need_eof) -> (pre_out, motif_out, suf_out, out_is_eof)`
     - **100% SOUND — ZERO UNPROVEN EXTRAPOLATION**: `[m_lo, m_hi]` ONLY covers individually-proved
       consecutive integer counts `m`! Merging `m_hi + 1` (or `m_lo - 1`) preserves bit-exact parity
       on EVERY concrete binary stack `x`.
     - Canonical decomposition uses a single deterministic `exact_lcp` call:
         `p_req = len(req2) - len(req1)`, `pos_A = lcp_r - p_req`, `Q = req1[pos_A..lcp_r)`,
       and identically for `(B, Q_out, T)`, verified deterministically via `exact_eq_sub`!
     - Collapses Mechanism #2 (`w14_xover_lifo_1081`, `w14_xover_fifo_1406`) from `16..29` down to `O(1)`!
  2. **Single-Query Multi-Visit Clause-Split Microscope (`ΔC_1q`)**:
     - Instruments EVERY live `PN` query `t` with exact per-wire:
       * `ΔC_1q_coal(t, w)`: net new coalesced `some = true` clauses in wire `w` during query `t`
       * `ΔC_1q_raw(t, w)`: raw newly traced `some = true` cache misses on wire `w` during query `t`
       * `ΔC_1q_total_coal(t)` / `ΔC_1q_total_raw(t)`: summed across ALL wires during query `t`
       * `visits_1q(t, w)`: total visits (hits + misses) to cached wire `w` during query `t`
       * `distinct_clauses_hit_1q(t, w)` & `distinct_st_hit_1q(t, w)`: distinct clause UIDs of wire `w`
         matched or installed during query `t`!

Strictly isolated inside:
  `d:\Documents\Google Gemini\Bookkeeping Research\sprint_74\02_highway11_qm_motif_and_single_query_clause_split_v50\`
"""
from __future__ import annotations

from functools import cache
import json
import math
from pathlib import Path
import sys
import time
from typing import Any, Dict, List, Optional, Set, Tuple

sys.setrecursionlimit(250_000)

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REPO = ROOT / "s8s10-cdd101"

for _p in (
    REPO / "prototypes" / "pspace_beta" / "BetaGeneral",
    REPO / "prototypes" / "alts1_finite_state" / "Main",
    ROOT / "sprint_71" / "08_unresolved_causal_kernel_and_binary_stack_duality_lean",
    ROOT / "sprint_71" / "01_highway8_multislot_compact_bandslp_and_30k_counter_siege",
    ROOT / "sprint_72" / "02_rle_dyck_dt_highway9_30k_siege_and_evo1563_bguard_cure",
    ROOT / "sprint_73" / "02_highway10plus_50k_siege_and_weapon18_comb_hunter",
):
    if _p.is_dir() and str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

from general import Net as RationalNet, colors  # noqa: E402
import unresolved_kernel_hunter as ukh  # noqa: E402
import highway9_dyck_prototype as h9  # noqa: E402
import highway10plus_prototype as h10p  # noqa: E402


# =============================================================================
# 1. Extended RopeStore with O(log m) `repeat_rope` and `slice_rope`
# =============================================================================

class RopeStoreH11(h10p.RopeStorePlus):
    """Extends `RopeStorePlus` with hash-consed O(log m) `repeat_rope(q, m)` & `slice_rope(u, off, ln)`."""
    __slots__ = ("rep_intern",)

    def __init__(self, op_cap: int = 10_000_000):
        super().__init__(op_cap=op_cap)
        self.rep_intern: Dict[Tuple[int, int], int] = {}

    def slice_rope(self, u: int, off: int, ln: int) -> int:
        if ln <= 0 or u == 0:
            return 0
        nu_len = self.nodes[u][4]
        if off == 0 and ln >= nu_len:
            return u
        if off == 0:
            return self.prefix(u, ln)
        if off + ln >= nu_len:
            return self.suffix(u, off)
        return self.prefix(self.suffix(u, off), ln)

    def repeat_rope(self, q: int, m: int) -> int:
        """Build `q^m` in O(log m) rope concats with memoization."""
        if m <= 0 or q == 0:
            return 0
        if m == 1:
            return q
        key = (q, m)
        ex = self.rep_intern.get(key)
        if ex is not None:
            return ex
        nu = self.nodes[q]
        if nu[0]:
            res = self.mk_run(nu[1], nu[4] * m)
            self.rep_intern[key] = res
            return res
        acc = 0
        base = q
        k = m
        while k > 0:
            if k & 1:
                acc = self.concat(acc, base) if acc != 0 else base
            k >>= 1
            if k > 0:
                base = self.concat(base, base)
        if len(self.rep_intern) < 100_000:
            self.rep_intern[key] = acc
        return acc


# =============================================================================
# 2. Highway #11 Unified MotifClause + Single-Query Microscope (`ΔC_1q`)
# =============================================================================

class Clause11:
    """
    Unified `SpineClause` / `MotifClause`:
      - Ordinary clause: `motif_q == 0` (`m_lo == 0, m_hi == 0`, `req = pre_req`, `out = pre_out`).
      - Periodic `Q^m`-MotifClause (`motif_q != 0`), covers EVERY proven integer `m in [m_lo, m_hi]`:
          req(m) = pre_req ++ motif_q^m ++ suf_req
          out(m) = pre_out ++ motif_out^m ++ suf_out (++ tail_r^{tail_exps[m - m_lo]} if tail_r != 0)
    """
    __slots__ = (
        "uid", "pre_req", "motif_q", "m_lo", "m_hi", "suf_req",
        "ub_rem", "need_eof", "out_some", "pre_out", "motif_out", "suf_out",
        "tail_r", "tail_exps", "out_is_eof",
    )

    def __init__(
        self, uid: int, pre_req: int, motif_q: int, m_lo: int, m_hi: int, suf_req: int,
        ub_rem: int, need_eof: bool, out_some: bool, pre_out: int, motif_out: int, suf_out: int, out_is_eof: bool,
        tail_r: int = 0, tail_exps: Optional[List[int]] = None,
    ):
        self.uid = uid
        self.pre_req = pre_req
        self.motif_q = motif_q
        self.m_lo = m_lo
        self.m_hi = m_hi
        self.suf_req = suf_req
        self.ub_rem = ub_rem
        self.need_eof = need_eof
        self.out_some = out_some
        self.pre_out = pre_out
        self.motif_out = motif_out
        self.suf_out = suf_out
        self.tail_r = tail_r
        self.tail_exps = tail_exps if tail_exps is not None else []
        self.out_is_eof = out_is_eof

    def is_motif(self) -> bool:
        return self.motif_q != 0


class QueryMicroscope:
    """Exact per-PN-query AND per-single-cut per-wire instrumentation for Lemma B1-A (`ΔC_1q` & `ΔC_1cut`)."""
    __slots__ = (
        "new_st_raw", "new_st_coal", "new_all_raw", "visits", "hit_uids", "hit_st_uids",
        "cut_new_st_raw", "cut_new_st_coal", "cut_visits", "cut_hit_uids", "cut_hit_st_uids",
    )

    def __init__(self) -> None:
        self.new_st_raw: Dict[int, int] = {}
        self.new_st_coal: Dict[int, int] = {}
        self.new_all_raw: Dict[int, int] = {}
        self.visits: Dict[int, int] = {}
        self.hit_uids: Dict[int, Set[int]] = {}
        self.hit_st_uids: Dict[int, Set[int]] = {}
        self.cut_new_st_raw: Dict[int, int] = {}
        self.cut_new_st_coal: Dict[int, int] = {}
        self.cut_visits: Dict[int, int] = {}
        self.cut_hit_uids: Dict[int, Set[int]] = {}
        self.cut_hit_st_uids: Dict[int, Set[int]] = {}

    def reset(self) -> None:
        self.new_st_raw.clear()
        self.new_st_coal.clear()
        self.new_all_raw.clear()
        self.visits.clear()
        self.hit_uids.clear()
        self.hit_st_uids.clear()
        self.reset_cut()

    def reset_cut(self) -> None:
        self.cut_new_st_raw.clear()
        self.cut_new_st_coal.clear()
        self.cut_visits.clear()
        self.cut_hit_uids.clear()
        self.cut_hit_st_uids.clear()

    def record_visit(self, w: int) -> None:
        self.visits[w] = self.visits.get(w, 0) + 1
        self.cut_visits[w] = self.cut_visits.get(w, 0) + 1

    def record_hit(self, w: int, uid: int, out_some: bool) -> None:
        s = self.hit_uids.get(w)
        if s is None:
            self.hit_uids[w] = {uid}
        else:
            s.add(uid)
        cs = self.cut_hit_uids.get(w)
        if cs is None:
            self.cut_hit_uids[w] = {uid}
        else:
            cs.add(uid)
        if out_some:
            s2 = self.hit_st_uids.get(w)
            if s2 is None:
                self.hit_st_uids[w] = {uid}
            else:
                s2.add(uid)
            cs2 = self.cut_hit_st_uids.get(w)
            if cs2 is None:
                self.cut_hit_st_uids[w] = {uid}
            else:
                cs2.add(uid)

    def record_trace(self, w: int, out_some: bool, net_clause_delta: int, uid: int) -> None:
        self.new_all_raw[w] = self.new_all_raw.get(w, 0) + 1
        if out_some:
            self.new_st_raw[w] = self.new_st_raw.get(w, 0) + 1
            self.cut_new_st_raw[w] = self.cut_new_st_raw.get(w, 0) + 1
            if net_clause_delta > 0:
                self.new_st_coal[w] = self.new_st_coal.get(w, 0) + net_clause_delta
                self.cut_new_st_coal[w] = self.cut_new_st_coal.get(w, 0) + net_clause_delta
        self.record_hit(w, uid, out_some)


class Highway11Engine:
    """
    Highway #11 Evaluator:
      - All 3 Highway #10+ upgrades (`Underflow Coalescing`, `lambda_pos Polarized Slicing`, `Plandowski/Lohrey SLP-LCP`)
      - PLUS Upgrade 4: Exact Proven-Range Plandowski Periodic `Q^m`-Motif Coalescing (`Clause11`)
      - PLUS Exact Single-Query Multi-Visit Microscope (`QueryMicroscope`: `ΔC_1q`, `visits_1q`, `distinct_hit_1q`)!
    """
    def __init__(self, g: RationalNet, op_cap: int = 10_000_000, enable_motif: bool = True):
        self.g = g
        self.rs = RopeStoreH11(op_cap=op_cap)
        self.enable_motif = enable_motif
        self.clauses: Dict[int, List[Clause11]] = {}
        self.slices: List[Tuple] = []
        self.next_uid = 1
        self.total_clauses = 0
        self.cache_hits = 0
        self.cache_misses = 0
        self.underflow_coalesced_traces = 0
        self.interval_merges = 0
        self.motif_merges = 0
        self.motif_clauses_created = 0
        self.polarized_slice_hits = 0
        self.qm = QueryMicroscope()

    @property
    def ops(self) -> int:
        return self.rs.ops

    def _alloc_uid(self) -> int:
        u = self.next_uid
        self.next_uid += 1
        return u

    def _sync_slices(self) -> None:
        words = self.g.words
        while len(self.slices) < len(words):
            wid = len(self.slices)
            if wid == 0:
                self.slices.append(("pure", 0, 0))
                continue
            op, *args = words[wid]
            if op == "id":
                self.slices.append(("pure", 0, 0))
            elif op == "X":
                self.slices.append(("pure", 1, 0))
            elif op == "raise0":
                self.slices.append(("pure", 0, args[0]))
            elif op in ("lift", "bridge"):
                m = args[0]
                sm = self._signed_slice(m)
                if sm[0] == "pure":
                    p, q = sm[1], sm[2]
                    if q == 0:
                        self.slices.append(("pure", p + 1, 0))
                    else:
                        self.slices.append(("bpure", p, q))
                else:
                    self.slices.append(("bgen", m))
            elif op == "cat":
                u, v = args[0], args[1]
                su = self._signed_slice(u)
                sv = self._signed_slice(v)
                if su[0] == "pure" and sv[0] == "pure":
                    np, nq = h10p.bicyclic_comp((su[1], su[2]), (sv[1], sv[2]))
                    self.slices.append(("pure", np, nq))
                elif su[0] == "pure":
                    a = (su[1], su[2])
                    if sv[0] == "wrap":
                        self.slices.append(("wrap", h10p.bicyclic_comp(a, sv[1]), sv[2], sv[3]))
                    elif sv[0] == "split":
                        self.slices.append(("split", h10p.bicyclic_comp(a, sv[1]), sv[2], sv[3], sv[4], sv[5]))
                    else:
                        self.slices.append(("wrap", a, v, (0, 0)))
                elif sv[0] == "pure":
                    b = (sv[1], sv[2])
                    if su[0] == "wrap":
                        self.slices.append(("wrap", su[1], su[2], h10p.bicyclic_comp(su[3], b)))
                    elif su[0] == "split":
                        self.slices.append(("split", su[1], su[2], su[3], su[4], h10p.bicyclic_comp(su[5], b)))
                    else:
                        self.slices.append(("wrap", (0, 0), u, b))
                else:
                    if su[0] == "wrap":
                        pre_u, core_u, post_u = su[1], su[2], su[3]
                    else:
                        pre_u, core_u, post_u = (0, 0), u, (0, 0)
                    if sv[0] == "wrap":
                        pre_v, core_v, post_v = sv[1], sv[2], sv[3]
                    else:
                        pre_v, core_v, post_v = (0, 0), v, (0, 0)
                    mid = h10p.bicyclic_comp(post_u, pre_v)
                    self.slices.append(("split", pre_u, core_u, mid, core_v, post_v))
            else:
                raise AssertionError(f"Unexpected RationalNet word op: {op!r}")

    def _signed_slice(self, w: int) -> Tuple:
        if w == 0:
            return ("pure", 0, 0)
        s = self.slices[abs(w)]
        if w > 0:
            if s[0] == "bpure":
                return ("pos_bpure", s[1], s[2])
            if s[0] == "bgen":
                return ("pos_bgen", s[1])
            return s
        k = s[0]
        if k == "pure":
            return ("pure", s[2], s[1])
        if k == "bpure":
            return ("neg_bpure", s[1], s[2])
        if k == "bgen":
            return ("neg_bgen", s[1])
        if k == "wrap":
            return ("wrap", h10p.inv_ps(s[3]), -s[2], h10p.inv_ps(s[1]))
        return ("split", h10p.inv_ps(s[5]), -s[4], h10p.inv_ps(s[3]), -s[2], h10p.inv_ps(s[1]))

    def _inst_motif_req(self, cl: Clause11, m: int) -> int:
        rs = self.rs
        qm = rs.repeat_rope(cl.motif_q, m)
        return rs.concat(rs.concat(cl.pre_req, qm), cl.suf_req)

    def _inst_motif_out(self, cl: Clause11, m: int) -> int:
        if not cl.out_some:
            return 0
        rs = self.rs
        qm = rs.repeat_rope(cl.motif_out, m)
        base = rs.concat(rs.concat(cl.pre_out, qm), cl.suf_out)
        if cl.tail_r != 0:
            exp = cl.tail_exps[m - cl.m_lo]
            if exp > 0:
                return rs.concat(base, rs.repeat_rope(cl.tail_r, exp))
        return base

    def _find_matching_m(self, cl: Clause11, x: int) -> Optional[int]:
        """Find a proven `m in [cl.m_lo, cl.m_hi]` matching concrete rope `x` in O(log(m_hi-m_lo) * log N)."""
        rs = self.rs
        pre_len = rs.length(cl.pre_req)
        q_len = rs.length(cl.motif_q)
        suf_len = rs.length(cl.suf_req)
        x_len = rs.length(x)
        if x_len < pre_len + cl.m_lo * q_len + suf_len:
            return None
        if pre_len > 0 and not rs.is_prefix(x, cl.pre_req):
            return None
        x1 = rs.suffix(x, pre_len) if pre_len > 0 else x
        x1_len = x_len - pre_len
        if cl.m_lo > 0:
            q_lo = rs.repeat_rope(cl.motif_q, cl.m_lo)
            if not rs.is_prefix(x1, q_lo):
                return None
        max_fit = min(cl.m_hi, (x1_len - suf_len) // q_len)
        if max_fit < cl.m_lo:
            return None

        # Binary search largest k in [m_lo, max_fit] s.t. Q^k is a prefix of x1
        lo, hi = cl.m_lo, max_fit
        while lo < hi:
            mid = (lo + hi + 1) // 2
            q_mid = rs.repeat_rope(cl.motif_q, mid)
            if rs.is_prefix(x1, q_mid):
                lo = mid
            else:
                hi = mid - 1
        k_max = lo

        # Check k_max (and backtrack up to `suf_len // q_len + 1` if suf_req could overlap Q)
        max_back = (suf_len // q_len + 1) if suf_len > 0 else 0
        m_stop = max(cl.m_lo, k_max - max_back)
        for m in range(k_max, m_stop - 1, -1):
            off = m * q_len
            if suf_len > 0 and not rs.exact_eq_sub(x1, off, cl.suf_req, 0, suf_len):
                continue
            rem_off = off + suf_len
            if cl.need_eof:
                if rem_off == x1_len:
                    return m
                continue
            if cl.ub_rem > 0:
                if rs.leading_bit_run(x1, rem_off, 0, cl.ub_rem) >= cl.ub_rem:
                    continue
            return m
        return None

    def _match_clause_concrete(self, cl: Clause11, x: int) -> Tuple[bool, Optional[int]]:
        rs = self.rs
        if cl.is_motif():
            m = self._find_matching_m(cl, x)
            if m is None:
                return False, None
            if not cl.out_some:
                return True, None
            out_r = self._inst_motif_out(cl, m)
            if cl.out_is_eof:
                return True, out_r
            used = rs.length(cl.pre_req) + m * rs.length(cl.motif_q) + rs.length(cl.suf_req)
            rem = rs.suffix(x, used) if used > 0 else x
            return True, rs.concat(out_r, rem)

        req_rope = cl.pre_req
        if cl.need_eof:
            if not rs.eq_rope(x, req_rope):
                return False, None
            return True, (cl.pre_out if cl.out_some else None)
        if not rs.is_prefix(x, req_rope):
            return False, None
        rem = rs.suffix(x, rs.length(req_rope)) if req_rope != 0 else x
        if cl.ub_rem > 0 and rs.leading_zeros(rem) >= cl.ub_rem:
            return False, None
        if not cl.out_some:
            return True, None
        return True, (cl.pre_out if cl.out_is_eof else rs.concat(cl.pre_out, rem))

    def _match_plain_sym(
        self, req_rope: int, ub_rem: int, need_eof: bool,
        out_some: bool, out_rope: int, out_is_eof: bool,
        frag: Tuple[int, bool], cursor: h10p.RopeSpineCursorPlus,
    ) -> Tuple[bool, Optional[Tuple[int, bool]]]:
        rs = self.rs
        snap = cursor.snapshot()
        f_rope, f_eof = frag
        r_len = rs.length(req_rope)
        f_len = rs.length(f_rope)

        if f_len >= r_len:
            if not rs.is_prefix(f_rope, req_rope):
                return False, None
            cur_rope = rs.suffix(f_rope, r_len) if r_len > 0 else f_rope
            cur_eof = f_eof
        else:
            if f_eof:
                return False, None
            if f_len > 0 and not rs.is_prefix(req_rope, f_rope):
                return False, None
            need_from_cur = rs.suffix(req_rope, f_len) if f_len > 0 else req_rope
            if not cursor.demand_prefix(rs, need_from_cur, monotone_safe=False):
                cursor.restore(snap)
                return False, None
            cur_rope = 0
            cur_eof = False

        if need_eof:
            if cur_rope != 0:
                cursor.restore(snap)
                return False, None
            if not cur_eof and not cursor.demand_eof(rs):
                cursor.restore(snap)
                return False, None
            return True, ((out_rope, out_is_eof) if out_some else None)

        if ub_rem > 0:
            lz_f = rs.leading_zeros(cur_rope)
            if lz_f >= ub_rem:
                cursor.restore(snap)
                return False, None
            if not cur_eof and rs.is_all_zeros(cur_rope):
                if not cursor.demand_zeros_lt(rs, ub_rem - lz_f):
                    cursor.restore(snap)
                    return False, None

        if not out_some:
            return True, None
        if out_is_eof:
            return True, (out_rope, True)
        return True, (rs.concat(out_rope, cur_rope), cur_eof)

    def _match_clause_sym(
        self, cl: Clause11, frag: Tuple[int, bool], cursor: h10p.RopeSpineCursorPlus
    ) -> Tuple[bool, Optional[Tuple[int, bool]]]:
        if cl.is_motif():
            conc_x = frag[0] if frag[1] else self.rs.concat(frag[0], cursor.rem_x)
            m = self._find_matching_m(cl, conc_x)
            if m is None:
                return False, None
            req_m = self._inst_motif_req(cl, m)
            out_m = self._inst_motif_out(cl, m)
            return self._match_plain_sym(
                req_m, cl.ub_rem, cl.need_eof, cl.out_some, out_m, cl.out_is_eof, frag, cursor
            )
        return self._match_plain_sym(
            cl.pre_req, cl.ub_rem, cl.need_eof, cl.out_some, cl.pre_out, cl.out_is_eof, frag, cursor
        )

    def _try_extend_motif(self, mc: Clause11, plain: Clause11) -> bool:
        """Check if ordinary clause `plain` extends proven MotifClause `mc` at `m_hi + 1` or `m_lo - 1`."""
        if plain.need_eof != mc.need_eof or plain.ub_rem != mc.ub_rem or plain.out_some != mc.out_some:
            return False
        if plain.out_some and plain.out_is_eof != mc.out_is_eof:
            return False
        rs = self.rs
        req_len = rs.length(plain.pre_req)
        out_len = rs.length(plain.pre_out) if plain.out_some else 0
        pre_r_len = rs.length(mc.pre_req)
        q_r_len = rs.length(mc.motif_q)
        suf_r_len = rs.length(mc.suf_req)
        pre_o_len = rs.length(mc.pre_out) if mc.out_some else 0
        q_o_len = rs.length(mc.motif_out) if mc.out_some else 0
        suf_o_len = rs.length(mc.suf_out) if mc.out_some else 0

        cands = [mc.m_hi + 1]
        if mc.m_lo >= 1:
            cands.append(mc.m_lo - 1)
        for m_c in cands:
            if req_len != pre_r_len + m_c * q_r_len + suf_r_len:
                continue
            if not rs.eq_rope(plain.pre_req, self._inst_motif_req(mc, m_c)):
                continue
            if plain.out_some:
                base_o_len = pre_o_len + m_c * q_o_len + suf_o_len
                if mc.tail_r == 0:
                    if out_len != base_o_len:
                        continue
                    base_o = rs.concat(rs.concat(mc.pre_out, rs.repeat_rope(mc.motif_out, m_c)), mc.suf_out)
                    if not rs.eq_rope(plain.pre_out, base_o):
                        continue
                else:
                    if out_len < base_o_len:
                        continue
                    rem_len = out_len - base_o_len
                    tr_len = rs.length(mc.tail_r)
                    if rem_len % tr_len != 0:
                        continue
                    exp_c = rem_len // tr_len
                    base_o = rs.concat(rs.concat(mc.pre_out, rs.repeat_rope(mc.motif_out, m_c)), mc.suf_out)
                    full_o = rs.concat(base_o, rs.repeat_rope(mc.tail_r, exp_c)) if exp_c > 0 else base_o
                    if not rs.eq_rope(plain.pre_out, full_o):
                        continue
                    if m_c == mc.m_hi + 1:
                        mc.tail_exps.append(exp_c)
                    else:
                        mc.tail_exps.insert(0, exp_c)
            if m_c == mc.m_hi + 1:
                mc.m_hi = m_c
            else:
                mc.m_lo = m_c
            self.motif_merges += 1
            return True
        return False

    def _try_form_motif(self, c1: Clause11, c2: Clause11) -> Optional[Clause11]:
        """
        Plandowski Periodic `Q^m`-Motif Synthesis (both Linear AND Affine-Geometric `R^{e(m)}` Tails!):
          1. Canonical `Q`-decomposition on `req1, req2` via `pos_a = lcp_r - p_req` + left-shift.
          2. Mode A (Linear `Q_out^m`): `out1 = B . Q_out^m . T`, `out2 = B . Q_out^{m+1} . T`.
          3. Mode B (Periodic Tail `R^{e(m)}`): `out1 = B . Q^m . S . R^{e1}`, `out2 = B . Q^{m+1} . S . R^{e2}`
             (collapses exponential power-tower words like `w = 1849, 1850, 1928, 1929` from `16..29` -> `O(1)`!).
        """
        if c1.is_motif() or c2.is_motif():
            return None
        if c1.need_eof or c2.need_eof or c1.ub_rem != c2.ub_rem or c1.out_some != c2.out_some:
            return None
        if c1.out_some and (c1.out_is_eof or c2.out_is_eof):
            return None
        rs = self.rs
        r1, r2 = c1.pre_req, c2.pre_req
        o1, o2 = c1.pre_out, c2.pre_out
        lr1, lr2 = rs.length(r1), rs.length(r2)
        if lr1 == lr2:
            return None
        if lr1 > lr2:
            c1, c2 = c2, c1
            r1, r2, o1, o2 = r2, r1, o2, o1
            lr1, lr2 = lr2, lr1
        p_req = lr2 - lr1
        if p_req == 0 or lr1 < p_req:
            return None
        lcp_r = rs.exact_lcp(r1, r2)
        if lcp_r < p_req:
            return None
        pos_a0 = lcp_r - p_req
        suf_r_len = lr1 - lcp_r
        if not rs.exact_eq_sub(r2, lcp_r, r1, pos_a0, p_req):
            return None
        if suf_r_len > 0 and not rs.exact_eq_sub(r2, lcp_r + p_req, r1, lcp_r, suf_r_len):
            return None

        # Mode A: Linear `Q_out^m` (when `len(o2) > len(o1)`)
        if not c1.out_some:
            pos_a, m_lo, m_hi = pos_a0, 1, 2
            while pos_a >= p_req and rs.exact_eq_sub(r1, pos_a - p_req, r1, pos_a0, p_req):
                pos_a -= p_req
                m_lo += 1
                m_hi += 1
            pre_req = rs.prefix(r1, pos_a)
            motif_q = rs.slice_rope(r1, pos_a0, p_req)
            suf_req = rs.suffix(r1, lcp_r)
            if suf_req == 0 and rs.is_all_zeros(motif_q):
                return None
            self.motif_clauses_created += 1
            self.motif_merges += 1
            return Clause11(c1.uid, pre_req, motif_q, m_lo, m_hi, suf_req, c1.ub_rem, False, False, 0, 0, 0, False)

        lo1, lo2 = rs.length(o1), rs.length(o2)
        if lo2 > lo1:
            p_out = lo2 - lo1
            lcp_o = rs.exact_lcp(o1, o2)
            suf_o_len = lo1 - lcp_o
            if suf_o_len == 0 or rs.exact_eq_sub(o2, lcp_o + p_out, o1, lcp_o, suf_o_len):
                # Start at `m = 0` (`r1, o1`) and `m = 1` (`r2, o2`) using proven `Q = r2[lcp_r..lcp_r+p_req]`
                # and `Q_out = o2[lcp_o..lcp_o+p_out]`, then simultaneously left-shift while BOTH repeat!
                pos_a, pos_b, m_lo, m_hi = lcp_r, lcp_o, 0, 1
                q_out_ref = rs.slice_rope(o2, lcp_o, p_out)
                while pos_a >= p_req and pos_b >= p_out and rs.exact_eq_sub(r1, pos_a - p_req, r1, pos_a0, p_req) and rs.exact_eq_sub(o1, pos_b - p_out, q_out_ref, 0, p_out):
                    pos_a -= p_req
                    pos_b -= p_out
                    m_lo += 1
                    m_hi += 1
                pre_req = rs.prefix(r1, pos_a)
                motif_q = rs.slice_rope(r1, pos_a0, p_req)
                suf_req = rs.suffix(r1, lcp_r)
                pre_out = rs.prefix(o1, pos_b)
                suf_out = rs.suffix(o1, lcp_o)
                if not (suf_req == 0 and rs.is_all_zeros(motif_q) and suf_out == 0 and rs.is_all_zeros(q_out_ref)):
                    self.motif_clauses_created += 1
                    self.motif_merges += 1
                    return Clause11(
                        c1.uid, pre_req, motif_q, m_lo, m_hi, suf_req,
                        c1.ub_rem, False, True, pre_out, q_out_ref, suf_out, False,
                    )

        # Mode B: Exponential / Geometric Periodic Tail `out(m) = B . Q^m . S . R^{e(m)}`!
        # Left-shift `r1` maximally to find canonical `(A, Q, S)` and `m_lo, m_hi = m_lo + 1`!
        pos_a, m_lo, m_hi = pos_a0, 1, 2
        while pos_a >= p_req and rs.exact_eq_sub(r1, pos_a - p_req, r1, pos_a0, p_req):
            pos_a -= p_req
            m_lo += 1
            m_hi += 1
        motif_q = rs.slice_rope(r1, pos_a0, p_req)
        suf_req = rs.suffix(r1, lcp_r)
        lcp_o = rs.exact_lcp(o1, o2)
        if lcp_o < m_lo * p_req:
            return None
        pos_b = lcp_o - m_lo * p_req
        qm_lo = rs.repeat_rope(motif_q, m_lo)
        qm_hi = rs.repeat_rope(motif_q, m_hi)
        # Verify `o1` has `Q^{m_lo} . S` at `pos_b` and `o2` has `Q^{m_hi} . S` at `pos_b`!
        base1_end = pos_b + m_lo * p_req + suf_r_len
        base2_end = pos_b + m_hi * p_req + suf_r_len
        if lo1 < base1_end or lo2 < base2_end:
            return None
        if not rs.exact_eq_sub(o1, pos_b, qm_lo, 0, m_lo * p_req):
            return None
        if not rs.exact_eq_sub(o2, pos_b, qm_hi, 0, m_hi * p_req):
            return None
        if suf_r_len > 0:
            if not rs.exact_eq_sub(o1, pos_b + m_lo * p_req, suf_req, 0, suf_r_len):
                return None
            if not rs.exact_eq_sub(o2, pos_b + m_hi * p_req, suf_req, 0, suf_r_len):
                return None
        t1_len = lo1 - base1_end
        t2_len = lo2 - base2_end
        if t1_len == 0 or t2_len == 0:
            return None
        g = math.gcd(t1_len, t2_len)
        if g == 0 or g > 64:
            return None
        tail_r = rs.slice_rope(o2, base2_end, g)
        e1 = t1_len // g
        e2 = t2_len // g
        if not rs.exact_eq_sub(o2, base2_end, rs.repeat_rope(tail_r, e2), 0, t2_len):
            return None
        if not rs.exact_eq_sub(o1, base1_end, rs.repeat_rope(tail_r, e1), 0, t1_len):
            return None
        pre_req = rs.prefix(r1, pos_a)
        pre_out = rs.prefix(o1, pos_b)
        self.motif_clauses_created += 1
        self.motif_merges += 1
        return Clause11(
            c1.uid, pre_req, motif_q, m_lo, m_hi, suf_req,
            c1.ub_rem, False, True, pre_out, motif_q, suf_req, False,
            tail_r=tail_r, tail_exps=[e1, e2],
        )

    def _insert_coalesced(self, w: int, cl: Clause11) -> Tuple[Clause11, int]:
        """Returns `(installed_or_merged_clause, net_clause_count_delta)`."""
        rs = self.rs
        lst = self.clauses.get(w)
        if lst is None:
            self.clauses[w] = [cl]
            self.total_clauses += 1
            return cl, 1

        before_n = len(lst)

        # Pass 1: Upgrade 1B (`0^k` interval coalescing & EOF subsumption) on ordinary clauses
        if not cl.need_eof and (not cl.out_some or not cl.out_is_eof):
            req_r, ub_r, out_some, out_r = cl.pre_req, cl.ub_rem, cl.out_some, cl.pre_out
            tz = rs.trailing_zeros(req_r)
            base_len = rs.length(req_r) - tz
            base_p = rs.prefix(req_r, base_len) if tz > 0 else req_r
            a1 = tz
            hi1: Optional[int] = None if ub_r == 0 else (a1 + ub_r)

            merged_any = True
            while merged_any:
                merged_any = False
                for idx, old in enumerate(lst):
                    if old.is_motif() or old.need_eof or old.out_some != out_some or (out_some and old.out_is_eof):
                        continue
                    o_tz = rs.trailing_zeros(old.pre_req)
                    o_blen = rs.length(old.pre_req) - o_tz
                    if o_blen != base_len:
                        continue
                    o_base = rs.prefix(old.pre_req, o_blen) if o_tz > 0 else old.pre_req
                    if not rs.eq_rope(base_p, o_base):
                        continue
                    a2 = o_tz
                    hi2: Optional[int] = None if old.ub_rem == 0 else (a2 + old.ub_rem)
                    if (hi1 is not None and a2 > hi1) or (hi2 is not None and a1 > hi2):
                        continue
                    if not out_some:
                        a1 = a1 if a1 <= a2 else a2
                        hi1 = None if (hi1 is None or hi2 is None) else max(hi1, hi2)
                        cl.uid = old.uid
                        lst.pop(idx)
                        self.total_clauses -= 1
                        self.interval_merges += 1
                        merged_any = True
                        break
                    else:
                        if a1 <= a2:
                            lo_a, lo_out, hi_a, hi_out = a1, out_r, a2, old.pre_out
                        else:
                            lo_a, lo_out, hi_a, hi_out = a2, old.pre_out, a1, out_r
                        diff = hi_a - lo_a
                        lo_len = rs.length(lo_out)
                        hi_len = rs.length(hi_out)
                        if hi_len == lo_len + diff and rs.trailing_zeros(hi_out) >= diff and rs.exact_eq_sub(hi_out, 0, lo_out, 0, lo_len):
                            a1 = lo_a
                            hi1 = None if (hi1 is None or hi2 is None) else max(hi1, hi2)
                            out_r = lo_out
                            cl.uid = old.uid
                            lst.pop(idx)
                            self.total_clauses -= 1
                            self.interval_merges += 1
                            merged_any = True
                            break

            cl.pre_req = rs.concat(base_p, rs.mk_run(0, a1)) if a1 > 0 else base_p
            cl.ub_rem = 0 if hi1 is None else (hi1 - a1)
            cl.pre_out = out_r

            if not out_some:
                keep = []
                for old in lst:
                    if not old.is_motif() and old.need_eof and not old.out_some:
                        o_tz = rs.trailing_zeros(old.pre_req)
                        o_blen = rs.length(old.pre_req) - o_tz
                        if o_blen == base_len:
                            o_base = rs.prefix(old.pre_req, o_blen) if o_tz > 0 else old.pre_req
                            if rs.eq_rope(base_p, o_base) and o_tz >= a1 and (hi1 is None or o_tz < hi1):
                                self.total_clauses -= 1
                                self.interval_merges += 1
                                continue
                    keep.append(old)
                lst[:] = keep

        # Pass 2: Upgrade 4 — Plandowski Periodic `Q^m`-Motif Coalescing!
        if self.enable_motif and not cl.need_eof and (not cl.out_some or not cl.out_is_eof):
            # 2A: Try extending an existing MotifClause
            for mc in lst:
                if mc.is_motif() and self._try_extend_motif(mc, cl):
                    # Also absorb any other ordinary clause now adjacent to mc (e.g., m = 0 or m_hi + 1)!
                    absorbed = True
                    while absorbed:
                        absorbed = False
                        for j, other in enumerate(lst):
                            if other is mc or other.is_motif():
                                continue
                            if self._try_extend_motif(mc, other):
                                lst.pop(j)
                                self.total_clauses -= 1
                                absorbed = True
                                break
                    return mc, len(lst) - before_n

            # 2B: Try forming a new MotifClause with an existing ordinary clause
            for idx, old in enumerate(lst):
                if old.is_motif():
                    continue
                mc = self._try_form_motif(old, cl)
                if mc is not None:
                    lst[idx] = mc
                    # Absorb any other adjacent ordinary clauses (e.g., m = 0 or m = 3)
                    absorbed = True
                    while absorbed:
                        absorbed = False
                        for j, other in enumerate(lst):
                            if other is mc or other.is_motif():
                                continue
                            if self._try_extend_motif(mc, other):
                                lst.pop(j)
                                self.total_clauses -= 1
                                absorbed = True
                                break
                    return mc, len(lst) - before_n

        lst.append(cl)
        self.total_clauses += 1
        return cl, len(lst) - before_n

    def _consume_zeros_sym(self, frag: Tuple[int, bool], k: int, cursor: h10p.RopeSpineCursorPlus) -> Optional[Tuple[int, bool]]:
        if k == 0:
            return frag
        rs = self.rs
        f_rope, f_eof = frag
        lz = rs.leading_zeros(f_rope)
        if lz >= k:
            return (rs.suffix(f_rope, k), f_eof)
        if f_eof or not rs.is_all_zeros(f_rope):
            return None
        if cursor.demand_zeros_ge(rs, k - lz):
            return (0, False)
        return None

    def _apply_pure_shift_sym(self, p: int, q: int, frag: Tuple[int, bool], cursor: h10p.RopeSpineCursorPlus) -> Optional[Tuple[int, bool]]:
        if p > 0:
            res = self._consume_zeros_sym(frag, p, cursor)
            if res is None:
                return None
            frag = res
        if q > 0:
            frag = (self.rs.concat(self.rs.mk_run(0, q), frag[0]), frag[1])
        return frag

    def _apply_pure_shift_concrete(self, p: int, q: int, x: int) -> Optional[int]:
        if p > 0:
            if self.rs.leading_zeros(x) < p:
                return None
            x = self.rs.suffix(x, p)
        if q > 0:
            x = self.rs.concat(self.rs.mk_run(0, q), x)
        return x

    def _apply_bridge_pure_sym(
        self, is_pos: bool, p: int, q: int, frag: Tuple[int, bool], cursor: h10p.RopeSpineCursorPlus
    ) -> Optional[Tuple[int, bool]]:
        rs = self.rs
        self.polarized_slice_hits += 1
        if not is_pos:
            f_rope, f_eof = frag
            lz = rs.leading_zeros(f_rope)
            if lz >= q:
                cursor.commit(rs)
                return (rs.concat(rs.mk_run(0, p + 1), rs.suffix(f_rope, q)), f_eof)
            if f_eof or not rs.is_all_zeros(f_rope):
                cursor.commit(rs)
                return (rs.concat(rs.mk_run(1, 1), f_rope), f_eof)
            if cursor.demand_zeros_ge(rs, q - lz):
                cursor.commit(rs)
                return (rs.mk_run(0, p + 1), False)
            cursor.commit(rs)
            return (rs.concat(rs.mk_run(1, 1), f_rope), False)

        sym, rest_f = self._peek_one_sym(frag, cursor)
        cursor.commit(rs)
        if sym == 2:
            return None
        if sym == 0:
            return self._apply_pure_shift_sym(p, q, rest_f, cursor)
        r_rope, r_eof = rest_f
        lz = rs.leading_zeros(r_rope)
        if lz >= q:
            return None
        if r_eof or not rs.is_all_zeros(r_rope):
            return rest_f
        if cursor.demand_zeros_lt(rs, q - lz):
            return rest_f
        ok = cursor.demand_zeros_ge(rs, q - lz)
        assert ok
        cursor.commit(rs)
        return None

    def _apply_bridge_pure_concrete(self, is_pos: bool, p: int, q: int, x: int) -> Optional[int]:
        rs = self.rs
        self.polarized_slice_hits += 1
        if not is_pos:
            if rs.leading_zeros(x) >= q:
                return rs.concat(rs.mk_run(0, p + 1), rs.suffix(x, q))
            return rs.concat(rs.mk_run(1, 1), x)
        if x == 0:
            return None
        b = rs.first_sym(x)
        rest = rs.suffix(x, 1)
        if b == 0:
            return self._apply_pure_shift_concrete(p, q, rest)
        if rs.leading_zeros(rest) < q:
            return rest
        return None

    def _peek_one_sym(self, frag: Tuple[int, bool], cursor: h10p.RopeSpineCursorPlus) -> Tuple[int, Tuple[int, bool]]:
        rs = self.rs
        f_rope, f_eof = frag
        if f_rope != 0:
            b = rs.first_sym(f_rope)
            return b, (rs.suffix(f_rope, 1), f_eof)
        if f_eof:
            return 2, (0, True)
        sym = cursor.demand_peek(rs)
        return sym, ((0, True) if sym == 2 else (0, False))

    def _trace_and_install(self, w: int, x: int) -> Tuple[Optional[Tuple[int, bool]], int, Clause11]:
        cursor = h10p.RopeSpineCursorPlus(x)
        out_frag = self._eval_with_cursor(w, (0, False), cursor)
        rs = self.rs
        uid = self._alloc_uid()
        if out_frag is None:
            req_r = cursor.req_rope
            ub_r = cursor.ub_rem
            if not cursor.need_eof and ub_r > 0:
                r_len = rs.length(req_r)
                if r_len > cursor.commit_len:
                    m = r_len - cursor.commit_len
                    req_r = rs.prefix(req_r, cursor.commit_len)
                    ub_r = ub_r + m
                    self.underflow_coalesced_traces += 1
            cl = Clause11(uid, req_r, 0, 0, 0, 0, ub_r, cursor.need_eof, False, 0, 0, 0, False)
        else:
            cl = Clause11(uid, cursor.req_rope, 0, 0, 0, 0, cursor.ub_rem, cursor.need_eof, True, out_frag[0], 0, 0, out_frag[1])
        installed, net_delta = self._insert_coalesced(w, cl)
        self.qm.record_trace(w, out_frag is not None, net_delta, installed.uid)
        return out_frag, cursor.rem_x, installed

    def _eval_with_cursor(
        self, w: int, frag: Optional[Tuple[int, bool]], cursor: h10p.RopeSpineCursorPlus
    ) -> Optional[Tuple[int, bool]]:
        if frag is None or w == 0:
            return frag
        self.rs.bump(1)
        s = self._signed_slice(w)
        k = s[0]
        if k == "pure":
            self.polarized_slice_hits += 1
            return self._apply_pure_shift_sym(s[1], s[2], frag, cursor)
        if k == "pos_bpure":
            return self._apply_bridge_pure_sym(True, s[1], s[2], frag, cursor)
        if k == "neg_bpure":
            return self._apply_bridge_pure_sym(False, s[1], s[2], frag, cursor)
        if k == "wrap":
            self.polarized_slice_hits += 1
            pre, core, post = s[1], s[2], s[3]
            mid = self._apply_pure_shift_sym(pre[0], pre[1], frag, cursor)
            if mid is None:
                return None
            mid2 = self._apply_sym(core, mid, cursor)
            if mid2 is None:
                return None
            return self._apply_pure_shift_sym(post[0], post[1], mid2, cursor)
        if k == "split":
            pre, left, mid_ps, right, post = s[1], s[2], s[3], s[4], s[5]
            cur = self._apply_pure_shift_sym(pre[0], pre[1], frag, cursor)
            if cur is None:
                return None
            cur = self._apply_sym(left, cur, cursor)
            if cur is None:
                return None
            cur = self._apply_pure_shift_sym(mid_ps[0], mid_ps[1], cur, cursor)
            if cur is None:
                return None
            cur = self._apply_sym(right, cur, cursor)
            if cur is None:
                return None
            return self._apply_pure_shift_sym(post[0], post[1], cur, cursor)
        if k == "neg_bgen":
            main = s[1]
            cursor.commit(self.rs)
            snap = cursor.snapshot()
            y = self._apply_sym(-main, frag, cursor)
            cursor.commit(self.rs)
            if y is None:
                p_rope, p_eof = cursor.diff_since(self.rs, snap)
                orig_rope = self.rs.concat(frag[0], p_rope) if not frag[1] else frag[0]
                orig_eof = True if frag[1] else p_eof
                return (self.rs.concat(self.rs.mk_run(1, 1), orig_rope), orig_eof)
            return (self.rs.concat(self.rs.mk_run(0, 1), y[0]), y[1])
        main = s[1]
        cursor.commit(self.rs)
        sym, rest_frag = self._peek_one_sym(frag, cursor)
        cursor.commit(self.rs)
        if sym == 2:
            return None
        if sym == 0:
            return self._apply_sym(main, rest_frag, cursor)
        snap = cursor.snapshot()
        y = self._apply_sym(-main, rest_frag, cursor)
        cursor.commit(self.rs)
        if y is None:
            p_rope, p_eof = cursor.diff_since(self.rs, snap)
            orig_rope = self.rs.concat(rest_frag[0], p_rope) if not rest_frag[1] else rest_frag[0]
            orig_eof = True if rest_frag[1] else p_eof
            return (orig_rope, orig_eof)
        return None

    def _apply_sym(
        self, w: int, frag: Optional[Tuple[int, bool]], cursor: h10p.RopeSpineCursorPlus
    ) -> Optional[Tuple[int, bool]]:
        if frag is None or w == 0:
            return frag
        s = self._signed_slice(w)
        k = s[0]
        if k == "pure":
            self.rs.bump(1)
            self.polarized_slice_hits += 1
            return self._apply_pure_shift_sym(s[1], s[2], frag, cursor)
        if k == "pos_bpure":
            self.rs.bump(1)
            return self._apply_bridge_pure_sym(True, s[1], s[2], frag, cursor)
        if k == "neg_bpure":
            self.rs.bump(1)
            return self._apply_bridge_pure_sym(False, s[1], s[2], frag, cursor)
        if k == "wrap":
            self.rs.bump(1)
            self.polarized_slice_hits += 1
            pre, core, post = s[1], s[2], s[3]
            mid = self._apply_pure_shift_sym(pre[0], pre[1], frag, cursor)
            if mid is None:
                return None
            mid2 = self._apply_sym(core, mid, cursor)
            if mid2 is None:
                return None
            return self._apply_pure_shift_sym(post[0], post[1], mid2, cursor)

        self.qm.record_visit(w)
        lst = self.clauses.get(w)
        if lst is not None:
            for cl in lst:
                self.rs.bump(1)
                ok, res = self._match_clause_sym(cl, frag, cursor)
                if ok:
                    self.cache_hits += 1
                    self.qm.record_hit(w, cl.uid, cl.out_some)
                    return res

        conc_x = frag[0] if frag[1] else self.rs.concat(frag[0], cursor.rem_x)
        self.cache_misses += 1
        _, _, installed = self._trace_and_install(w, conc_x)
        self.rs.bump(1)
        ok, res = self._match_clause_sym(installed, frag, cursor)
        assert ok, "Highway #11 invariant violation: newly traced/motif-coalesced clause must match!"
        return res

    def eval_word(self, w: int, x: Optional[int]) -> Optional[int]:
        if x is None or w == 0:
            return x
        self._sync_slices()
        s = self._signed_slice(w)
        k = s[0]
        if k == "pure":
            self.rs.bump(1)
            self.polarized_slice_hits += 1
            return self._apply_pure_shift_concrete(s[1], s[2], x)
        if k == "pos_bpure":
            self.rs.bump(1)
            return self._apply_bridge_pure_concrete(True, s[1], s[2], x)
        if k == "neg_bpure":
            self.rs.bump(1)
            return self._apply_bridge_pure_concrete(False, s[1], s[2], x)
        if k == "wrap":
            self.rs.bump(1)
            self.polarized_slice_hits += 1
            pre, core, post = s[1], s[2], s[3]
            m1 = self._apply_pure_shift_concrete(pre[0], pre[1], x)
            if m1 is None:
                return None
            m2 = self.eval_word(core, m1)
            if m2 is None:
                return None
            return self._apply_pure_shift_concrete(post[0], post[1], m2)

        self.qm.record_visit(w)
        lst = self.clauses.get(w)
        if lst is not None:
            for cl in lst:
                self.rs.bump(1)
                ok, res = self._match_clause_concrete(cl, x)
                if ok:
                    self.cache_hits += 1
                    self.qm.record_hit(w, cl.uid, cl.out_some)
                    return res
        self.cache_misses += 1
        out_frag, rem_x, _ = self._trace_and_install(w, x)
        if out_frag is None:
            return None
        return out_frag[0] if out_frag[1] else self.rs.concat(out_frag[0], rem_x)


# =============================================================================
# 3. Full Runner with Exact RationalNet + Naive Parity + ΔC_1q Microscope
# =============================================================================

def run_highway11_python(
    name: str,
    term: Any,
    sched: str,
    max_steps: int,
    use_screen_fast: bool = True,
    enable_motif: bool = True,
    op_cap: int = 3_000_000,
    time_cap_s: float = 20.0,
    verify_naive_steps: int = 0,
    verify_rat_steps: int = 0,
) -> Dict[str, Any]:
    t0 = time.perf_counter()
    ast_sz, d_max = ukh.ast_stats(term)
    g = RationalNet(term)
    cat_memo: Dict[Tuple[int, int], int] = {}

    def safe_cat(a: int, b: int) -> int:
        if not a:
            return b
        if not b:
            return a
        ex = cat_memo.get((a, b))
        if ex is not None:
            return ex
        ex2 = cat_memo.get((-b, -a))
        if ex2 is not None:
            return -ex2
        nid = g.make("cat", a, b)
        cat_memo[(a, b)] = nid
        return nid

    g.cat = safe_cat
    rnet = RationalNet(term) if verify_rat_steps > 0 else None

    @cache
    def read_naive(w: int, x: Optional[str]) -> Optional[str]:
        if x is None or w == 0:
            return x
        op, *args = g.words[abs(w)]
        if op == "cat":
            a, b = args if w > 0 else (-args[1], -args[0])
            return read_naive(b, read_naive(a, x))
        if op == "raise0":
            z = "0" * args[0]
            if w > 0:
                return z + x
            return x[len(z):] if x.startswith(z) else None
        if op == "X":
            if w < 0:
                return "0" + x
            return x[1:] if x.startswith("0") else None
        main = args[0]
        if w < 0:
            y = read_naive(-main, x)
            return "1" + x if y is None else "0" + y
        if not x:
            return None
        if x[0] == "0":
            return read_naive(main, x[1:])
        return x[1:] if read_naive(-main, x[1:]) is None else None

    ev = Highway11Engine(g, op_cap=op_cap, enable_motif=enable_motif)
    arena = h9.PersistentScreenArena()
    states: Dict[int, Tuple[Tuple[Tuple[int, int], ...], Optional[int], int, int]] = {
        i: ((), None, 0, 0) for i, (tag, *_) in g.nodes.items() if tag == "N"
    }

    def move_state(x, word: int, st_idx: int, mark: bool = False, other=None, slot: int = 0):
        cuts, birth, rec_head, full = x
        ncuts = tuple((t, g.cat(v, word)) for t, v in cuts)
        nbirth = birth
        if mark:
            ncuts += ((st_idx, 0),)
            if nbirth is None:
                nbirth = st_idx
        nrec = rec_head
        if other is not None and other[1] is not None and nbirth is not None:
            nrec = arena.push_rec(rec_head, st_idx, other[1], slot)
        return (ncuts, nbirth, nrec, g.cat(full, word))

    pns = comm = 0
    screen_counts = {"passive": 0, "distinct": 0, "no-pair": 0, "unresolved": 0}
    screen_violations = 0
    max_1q = max_1q_unr = unr_ops = 0
    max_dc1q_coal = max_dc1q_raw = 0
    max_dc1q_tot_coal = max_dc1q_tot_raw = 0
    max_visits_1q = max_dist_hit_1q = max_dist_st_hit_1q = 0
    max_dc1cut_coal = max_dc1cut_raw = 0
    max_visits_1cut = max_dist_hit_1cut = max_dist_st_hit_1cut = 0
    peak_dc1q_info: Optional[Tuple[int, int, int, int]] = None  # (step, w, dc_coal, dc_raw)
    peak_dc1cut_info: Optional[Tuple[int, int, int, int]] = None  # (step, w, dc_coal, dc_raw)

    def eval_cut_and_record(step_idx: int, cut_a: int, mid_w: int, end_w: int) -> bool:
        nonlocal max_dc1cut_coal, max_dc1cut_raw, max_visits_1cut, max_dist_hit_1cut, max_dist_st_hit_1cut, peak_dc1cut_info
        ev.qm.reset_cut()
        res = ev.eval_word(end_w, ev.eval_word(mid_w, ev.eval_word(cut_a, 0))) is not None
        for ww, cnt in ev.qm.cut_new_st_coal.items():
            if cnt > max_dc1cut_coal:
                max_dc1cut_coal = cnt
                peak_dc1cut_info = (step_idx, ww, cnt, ev.qm.cut_new_st_raw.get(ww, 0))
        for ww, cnt in ev.qm.cut_new_st_raw.items():
            if cnt > max_dc1cut_raw:
                max_dc1cut_raw = cnt
        for ww, vcnt in ev.qm.cut_visits.items():
            if vcnt > max_visits_1cut:
                max_visits_1cut = vcnt
        for ww, uids in ev.qm.cut_hit_uids.items():
            if len(uids) > max_dist_hit_1cut:
                max_dist_hit_1cut = len(uids)
        for ww, uids in ev.qm.cut_hit_st_uids.items():
            if len(uids) > max_dist_st_hit_1cut:
                max_dist_st_hit_1cut = len(uids)
        return res

    pn_hash = 0xcbf29ce484222325
    rat_checked_pns = rat_mismatches = 0
    naive_checked_pns = naive_mismatches = 0
    aborted = False
    step = 0

    try:
        while g.todo and step < max_steps:
            if (step & 31) == 0 and (time.perf_counter() - t0) > time_cap_s:
                aborted = True
                break
            i, j = ukh.select_pr10(g, sched)
            op = g.nodes[i][0] + g.nodes[j][0]
            m, w = g.nid, g.mate[i, 0][1]
            p, q = states.pop(i, None), states.pop(j, None)

            rsgn = None
            if rnet is not None and rnet.todo and step < verify_rat_steps:
                ri, rj = ukh.select_pr10(rnet, sched)
                assert (ri, rj) == (i, j)
                if rnet.nodes[ri][0] + rnet.nodes[rj][0] == "PN":
                    pr = rnet.ev(rnet.mate[ri, 0][1], rnet.ev(rnet.nodes[ri][2]))
                    qr = rnet.ev(rnet.nodes[rj][2])
                    rsgn = (pr > qr) - (pr < qr)
                    rat_checked_pns += 1
                rnet.step()
            elif rnet is not None:
                rnet.ev.cache_clear()
                rnet.ab.cache_clear()
                rnet = None

            d = None
            if op == "PN":
                pns += 1
                tag = arena.classify(p[1], p[2], q[1], q[2])
                screen_counts[tag] += 1
                o0 = ev.ops
                ev.qm.reset()
                if use_screen_fast:
                    if tag == "passive":
                        d = 1
                    elif tag == "no-pair":
                        d = 0
                    elif tag == "distinct":
                        pos = any(eval_cut_and_record(step, a, w, -q[3]) for _, a in p[0])
                        d = 1 if pos else -1
                    else:
                        pos = any(eval_cut_and_record(step, a, w, -q[3]) for _, a in p[0])
                        if pos:
                            d = 1
                        else:
                            neg = any(eval_cut_and_record(step, a, -w, -p[3]) for _, a in q[0])
                            d = -1 if neg else 0
                else:
                    pos = any(eval_cut_and_record(step, a, w, -q[3]) for _, a in p[0])
                    neg = any(eval_cut_and_record(step, a, -w, -p[3]) for _, a in q[0])
                    assert not (pos and neg), f"Mutual exclusion violation {name}@{step}!"
                    d = int(pos) - int(neg)
                    if (tag == "passive" and d != 1) or (tag == "no-pair" and d != 0) or (tag == "distinct" and d == 0):
                        screen_violations += 1
                        raise AssertionError(f"PR10 screen violation {name}@{step}: tag={tag} d={d}")

                qops = ev.ops - o0
                if qops > max_1q:
                    max_1q = qops
                if tag == "unresolved":
                    unr_ops += qops
                    if qops > max_1q_unr:
                        max_1q_unr = qops

                # Aggregate Single-Query Microscope metrics for PN query `step`!
                tot_c = sum(ev.qm.new_st_coal.values())
                tot_r = sum(ev.qm.new_st_raw.values())
                if tot_c > max_dc1q_tot_coal:
                    max_dc1q_tot_coal = tot_c
                if tot_r > max_dc1q_tot_raw:
                    max_dc1q_tot_raw = tot_r
                for ww, cnt in ev.qm.new_st_coal.items():
                    if cnt > max_dc1q_coal:
                        max_dc1q_coal = cnt
                        peak_dc1q_info = (step, ww, cnt, ev.qm.new_st_raw.get(ww, 0))
                for ww, cnt in ev.qm.new_st_raw.items():
                    if cnt > max_dc1q_raw:
                        max_dc1q_raw = cnt
                for ww, vcnt in ev.qm.visits.items():
                    if vcnt > max_visits_1q:
                        max_visits_1q = vcnt
                for ww, uids in ev.qm.hit_uids.items():
                    if len(uids) > max_dist_hit_1q:
                        max_dist_hit_1q = len(uids)
                for ww, uids in ev.qm.hit_st_uids.items():
                    if len(uids) > max_dist_st_hit_1q:
                        max_dist_st_hit_1q = len(uids)

                if verify_naive_steps > 0 and step < verify_naive_steps:
                    pos_n = any(read_naive(-q[3], read_naive(w, read_naive(a, ""))) is not None for _, a in p[0])
                    neg_n = any(read_naive(-p[3], read_naive(-w, read_naive(a, ""))) is not None for _, a in q[0])
                    dn = int(pos_n) - int(neg_n)
                    naive_checked_pns += 1
                    if dn != d:
                        naive_mismatches += 1
                        raise AssertionError(f"NAIVE MISMATCH {name}@{step}: H11={d} vs naive={dn}")

                if rsgn is not None and rsgn != d:
                    rat_mismatches += 1
                    raise AssertionError(f"RATIONALNET MISMATCH {name}@{step}: H11={d} vs rat={rsgn}")

                pn_hash ^= (d + 2)
                pn_hash = (pn_hash * 0x100000001b3) & 0xFFFFFFFFFFFFFFFF
                if d:
                    comm += 1
                    for r in (0, 1):
                        states[m + r] = move_state(q, -w, step, other=p, slot=r)
                        states[m + 2 + r] = move_state(p, w, step, other=q, slot=r)
            elif op == "LN":
                states[m + 2] = states[m + 3] = move_state(q, g.cat(-w, -1), step, mark=True)
            elif op == "PA":
                states[m + 2] = states[m + 3] = move_state(p, w, step)
            elif op == "HN":
                states[m] = q
            elif op == "PK":
                states[m + 2] = p

            g.role[i], g.role[j] = "0", ("r" if d else "0")
            colors.Net.step(g)
            step += 1
    except h10p.Highway10PlusBudgetExceeded:
        aborted = True

    read_naive.cache_clear()
    g.ev.cache_clear()
    g.ab.cache_clear()
    if rnet is not None:
        rnet.ev.cache_clear()
        rnet.ab.cache_clear()

    n_words = len(ev.clauses)
    final_maxC = max((len(v) for v in ev.clauses.values()), default=0)
    final_maxC_st = max((sum(1 for c in v if c.out_some) for v in ev.clauses.values()), default=0)
    final_maxC_uf = max((sum(1 for c in v if not c.out_some) for v in ev.clauses.values()), default=0)
    return {
        "name": name,
        "sched": sched,
        "mode": "H11_ScreenFast" if use_screen_fast else "H11_FullAudit",
        "ast": ast_sz,
        "d_max": d_max,
        "u": step,
        "pn": pns,
        "comm": comm,
        "words_cached": n_words,
        "total_clauses": ev.total_clauses,
        "clauses_per_word": round(ev.total_clauses / max(n_words, 1), 3),
        "max_clauses_per_word": final_maxC,
        "max_some_true_per_word": final_maxC_st,
        "max_underflow_per_word": final_maxC_uf,
        "max_delta_c1q_coal": max_dc1q_coal,
        "max_delta_c1q_raw": max_dc1q_raw,
        "max_delta_c1q_total_coal": max_dc1q_tot_coal,
        "max_delta_c1q_total_raw": max_dc1q_tot_raw,
        "max_visits_1q": max_visits_1q,
        "max_distinct_hit_1q": max_dist_hit_1q,
        "max_distinct_st_hit_1q": max_dist_st_hit_1q,
        "max_delta_c1cut_coal": max_dc1cut_coal,
        "max_delta_c1cut_raw": max_dc1cut_raw,
        "max_visits_1cut": max_visits_1cut,
        "max_distinct_hit_1cut": max_dist_hit_1cut,
        "max_distinct_st_hit_1cut": max_dist_st_hit_1cut,
        "peak_dc1q_info": peak_dc1q_info,
        "peak_dc1cut_info": peak_dc1cut_info,
        "motif_clauses_created": ev.motif_clauses_created,
        "motif_merges": ev.motif_merges,
        "interval_merges": ev.interval_merges,
        "underflow_coalesced_traces": ev.underflow_coalesced_traces,
        "polarized_slice_hits": ev.polarized_slice_hits,
        "rope_nodes": len(ev.rs.nodes),
        "max_rope_height": ev.rs.max_height,
        "max_rope_runs": ev.rs.max_runs,
        "ops": ev.ops,
        "max_1q_ops": max_1q,
        "screen_violations": screen_violations,
        "rat_checked_pns": rat_checked_pns,
        "rat_mismatches": rat_mismatches,
        "naive_checked_pns": naive_checked_pns,
        "naive_mismatches": naive_mismatches,
        "aborted": aborted,
        "pn_hash": f"{pn_hash:016x}",
        "wall_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


if __name__ == "__main__":
    import dyck_bridge_audit as dba
    p73 = ROOT / "sprint_73/02_highway10plus_50k_siege_and_weapon18_comb_hunter"
    mini = json.loads((p73 / "h10plus_minimal_sometrue_champions.json").read_text(encoding="utf-8"))
    f50 = json.loads((p73 / "h10plus_50k_siege_fast.json").read_text(encoding="utf-8"))
    f10 = json.loads((p73 / "h10plus_10k_fullaudit_screen_check.json").read_text(encoding="utf-8"))
    s1grow = dba.r69g3.make_tc_overlap(3, "ov_s1grow")

    c1081_orig = json.loads(f50["top30_global_sometrue_champions"][0]["term_db"])
    c1081_min109 = json.loads(mini["minimized_champions"][0]["term_db"])
    c59_stair = json.loads(mini["minimized_champions"][1]["term_db"])
    c1406_orig = json.loads(f10["top30_global_sometrue_champions"][0]["term_db"])
    c1406_min105 = json.loads(mini["minimized_champions"][2]["term_db"])

    print("=== Track 74B1: Highway #11 (Q^m-Motif Coalescing + ΔC_1q Microscope) Python Self-Test ===", flush=True)
    for nm, tm, sc, steps, rsteps, nsteps in [
        ("TC_S1Grow(k=16)",      s1grow,       "lifo", 1200, 120, 300),
        ("73B1:lifo1081(392)",   c1081_orig,   "lifo", 1000, 120, 200),
        ("73B1:min109_Qm",       c1081_min109, "lifo", 1000, 120, 200),
        ("73B1:min59_Stair",     c59_stair,    "lifo", 1000, 120, 200),
        ("73B1:fifo1406(283)",   c1406_orig,   "fifo", 1000, 120, 200),
        ("73B1:min105_Qm",       c1406_min105, "fifo", 1000, 120, 200),
    ]:
        rf = run_highway11_python(nm, tm, sc, steps, use_screen_fast=True, verify_naive_steps=nsteps, verify_rat_steps=rsteps)
        ra = run_highway11_python(nm, tm, sc, steps, use_screen_fast=False, verify_naive_steps=0, verify_rat_steps=0)
        assert rf["pn_hash"] == ra["pn_hash"], f"Fast vs Full mismatch on {nm}!"
        if nm == "TC_S1Grow(k=16)":
            assert rf["pn_hash"] == "dfef740068a79e0c"
        print(
            f"  {nm:20s} [{sc:4s}] hash={rf['pn_hash']} | "
            f"Fast C={rf['max_clauses_per_word']:2d}(st={rf['max_some_true_per_word']:2d}) Full C={ra['max_clauses_per_word']:2d}(st={ra['max_some_true_per_word']:2d}) | "
            f"motif={rf['motif_merges']:3d}/{ra['motif_merges']:3d} | "
            f"ΔC1q F={rf['max_delta_c1q_coal']}(raw={rf['max_delta_c1q_raw']}) A={ra['max_delta_c1q_coal']}(raw={ra['max_delta_c1q_raw']}) | "
            f"ΔC1cut F={rf['max_delta_c1cut_coal']}(raw={rf['max_delta_c1cut_raw']},v={rf['max_visits_1cut']},dst={rf['max_distinct_st_hit_1cut']}) | "
            f"vis1q={rf['max_visits_1q']:3d} dst1q={rf['max_distinct_st_hit_1q']:2d} | "
            f"rat={rf['rat_checked_pns']}/0 naive={rf['naive_checked_pns']}/0",
            flush=True,
        )
