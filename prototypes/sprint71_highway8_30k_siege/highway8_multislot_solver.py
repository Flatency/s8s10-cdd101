#!/usr/bin/env python3
r"""Track 71A1 — Highway #8: Multi-Slot Compact-Window `[s_lo, s_hi)` `BandSLP`
+ Lifted `fg.cost <= 48` Cliff + Width-&-Budget-Dovetailed Dual-View (`P0_R1 || M0`).

Strictly isolated to:
  `sprint_71/01_highway8_multislot_compact_bandslp_and_30k_counter_siege/`

Architecture (Three-Part Highway #8):
  1. **Multi-Slot Compact-Window `BandNodeH8`**:
     - Generalizes `BandNode` to arbitrary integer slot intervals `[s_lo, s_hi]`
       (`0 <= s_lo < s_hi <= d_max + 1`, NOT restricted to `(0, 1]`), with exact
       slot shifting `lift(BandNodeH8(s_lo, s_hi)) = BandNodeH8(s_lo + 1, s_hi + 1)`,
       exact disjoint-slot commutation (`s_hi1 <= s_lo2` commutes & dispatches in O(1)),
       preserved `z_hi` on multi-slot `Comp` (`s_lo == 0, R >= 2`), per-child multi-slot
       push, direct `Comp` `Conj` fallback, adjacent `Conj(M, A);Conj(M, B)` fusion,
       `O(1)` `Conj(M, id)` short-circuit, and compact higher-slot `[s_lo, s_hi)` base
       band recognition (`s_lo >= 1, ag == 0, pg == 0, dt == 0`).
  2. **Lifted `fg.cost(R_L / R_R) <= 48` Cliff + Zero-Bloat Periodic Run-Jumping**:
     - `BandFormH8` carries exact DAG wire IDs (`rl_wid, rr_wid`) alongside `fg` ropes,
       plus `_fg_to_wid` / `_split_prefix_wid` / `_split_suffix_wid` on boundary splits,
       and `fg_eff_cost` compressing periodic runs `knd == 1` (`(x_0 ; lift(X_0))^m`)
       to `O(1)` effective cost so valid `BandForm`s are NEVER discarded solely for
       `fg.cost > 48`, while `fg.cost_node[u] <= 16` eliminates `_fg_cache` bloat.
  3. **Width-&-Budget-Dovetailed Dual-View (`P0_R1 || M0`)**:
     - Maintains BOTH the `P0_R1`-clamped wire view (`eng_cl`, audited in O(1) by
       `PotBandOK`) AND the unclamped `M0` wire view (`eng_raw`) on a shared interaction
       net and shared append-only `words` DAG.
     - Replaces `fg.len`-only `SymGuard` with width-triggered sticky switching +
       geometric op-budget dovetailing (`64, 192, 576, 1728, ...` ops) so asymmetric
       free-end clamping NEVER blinds `M0`'s `W = 4..9` collapse on Class I while keeping
       `P0_R1`'s `W = 3..7` dominance on `OpenBox` / `CascUTLC` / `69G3` Pantheon.
     - Zero-trust width accounting: `W_h8 = max(W_cl, W_raw)` across ALL caches in BOTH views.
"""
from __future__ import annotations

import json
import sys
import time
from collections import deque
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

sys.setrecursionlimit(250_000)

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]

for _p in (
    ROOT / "sprint_70" / "08_hybrid_h7_plus_p0r1_25k_rust_siege_and_boss1_frontier",
    ROOT / "sprint_69" / "13_hybrid_h7_conjpow_highray_and_overlap_bypass_crucible",
    ROOT / "sprint_69" / "11_highway6_bandslp_adversarial_siege_to_find_breaker_or_boss1",
    ROOT / "sprint_69" / "08_highway6_bandslp_and_openbox_lift_tower_resolution",
    ROOT / "sprint_69" / "04_se_dpn_and_pieceslp_highway5_boss1_siege",
    ROOT / "sprint_69" / "01_fifo_safe_eager_highray_boss1_crucible",
    ROOT / "sprint_68" / "07_high_ray_quotient_bf_siege_and_copytax_test",
    ROOT / "sprint_68" / "03_highway4_symbolic_comb_solver_for_cascutlc",
    ROOT / "sprint_68" / "02_pspace_exp_hardness_via_bump_bf_siege",
    ROOT / "sprint_67" / "06_strahler3_adversarial_falsifier_siege",
    ROOT / "sprint_66" / "02_boss1_samepiece_diamond_and_1q_cross",
    ROOT / "sprint_61" / "03_fused_highway13_detlc_rangetable_opnet",
    ROOT / "sprint_61" / "02_boss1_singularity_nb_bf_fragmentation_and_fusion",
    ROOT / "sprint_60" / "02_pl_ivt_fixed_germ_and_orbit_tier4",
    ROOT / "sprint_57" / "03_dynamic_detlc_rope_and_lohrey_compwp",
    ROOT / "sprint_53" / "04_comm_dir_np_pspace_redteam",
    ROOT / "sprint_52" / "04_non_uf_highray_nl_np_pspace_crucible",
    ROOT / "s8s10-cdd101" / "prototypes" / "fan_observability" / "Germs",
    ROOT / "s8s10-cdd101" / "prototypes" / "pspace_beta" / "BetaGeneral",
    ROOT / "s8s10-cdd101" / "prototypes" / "pspace_beta" / "OrderTheory",
    ROOT / "s8s10-cdd101" / "prototypes" / "alts1_finite_state" / "Main",
):
    if _p.is_dir() and str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

import boss1_crucible_suite as b69  # noqa: E402
import comm_dir_redteam_audit as c53d  # noqa: E402
import diagnose_breakers as dbmod  # noqa: E402
import fused_highway13_audit as f61c  # noqa: E402
import highray_quotient_verify as hqv  # noqa: E402
import highway4_symbolic_comb_audit as h4mod  # noqa: E402
import highway5_pieceslp_solver as h5mod  # noqa: E402
import highway6_bandslp_solver as h6mod  # noqa: E402
import hybrid_h7_solver as h7mod  # noqa: E402
import probe_attack_vectors as pav  # noqa: E402
import run_69g3_crucible as r69g3  # noqa: E402
import verify_champions_rational as vcr  # noqa: E402
import verify_strad_and_tm as vstm  # noqa: E402
from general import Net as RationalNet  # noqa: E402


class H8SliceExceeded(Exception):
    """Raised when one Dual-View op-budget slice is exhausted so the alternate view runs."""


def invert_fused_piece(pc: Any) -> Any:
    tag = pc[0]
    if tag == "ray":
        return ("ray", pc[1] + pc[2], -pc[2])
    if tag == "zero_ray":
        return ("zero_ray", pc[1] - pc[2], -pc[2])
    return ("cell", pc[3], pc[4], pc[1], pc[2])


def is_identity_piece(st: Any, pc: Any) -> bool:
    tag = pc[0]
    if tag == "ray":
        return pc[2] == 0
    if tag == "zero_ray":
        return pc[2] == 0
    return pc[1] == pc[3] and pc[2] == pc[4]


# ---------------------------------------------------------------------------
# 1. ExactFGCanonStoreH8: tracks `sym_to_lift_wid` on lifted atoms
# ---------------------------------------------------------------------------

# `h6mod.ExactFGBandStore` already tracks `sym_to_lift_wid` via `fg_lift(..., inner_wid=...)`!
ExactFGCanonStoreH8 = h6mod.ExactFGBandStore


# ---------------------------------------------------------------------------
# 2. Multi-Slot Compact-Window `BandNodeH8` & DAG-Backed `BandFormH8`
# ---------------------------------------------------------------------------

class BandNodeH8(h7mod.BandNodeH7):
    __slots__ = ("conj_M_wid",)

    def __init__(
        self,
        kind: str,
        nid: int,
        word_k: int,
        s_lo: int,
        R: int,
        z_lo: int = 0,
        z_hi: int = 0,
        lift_s: int = 0,
        sub: Optional["BandNodeH8"] = None,
        children: Tuple[Tuple[int, "BandNodeH8"], ...] = (),
        depth: int = 0,
        conj_M: Tuple[int, int] = (0, 0),
        disjoint: bool = True,
        conj_M_wid: int = 0,
    ):
        super().__init__(
            kind, nid, word_k, s_lo, R,
            z_lo=z_lo, z_hi=z_hi, lift_s=lift_s,
            sub=sub, children=children, depth=depth,
            conj_M=conj_M, disjoint=disjoint,
        )
        self.conj_M_wid = conj_M_wid


class BandFormH8(h6mod.BandForm):
    __slots__ = ("rl_wid", "rr_wid")

    def __init__(
        self,
        R_L: Tuple[int, int],
        C: Optional[BandNodeH8],
        R_R: Tuple[int, int],
        rl_wid: int = 0,
        rr_wid: int = 0,
    ):
        super().__init__(R_L, C, R_R)
        self.rl_wid = rl_wid
        self.rr_wid = rr_wid


# ---------------------------------------------------------------------------
# 3. Highway8Solver
# ---------------------------------------------------------------------------

class Highway8Solver(h7mod.HybridH7Solver):
    """Highway #8 Multi-Slot Compact-Window `BandSLP` + Lifted `cost<=48` + Periodic Run-Jump Solver."""

    def __init__(
        self,
        words: List[Any],
        time_cap_s: float = 15.0,
        op_cap: int = 500_000,
        enable_multislot_base: bool = False,
    ):
        super().__init__(words, time_cap_s=time_cap_s, op_cap=op_cap)
        self.enable_multislot_base = enable_multislot_base
        self._eff_cost_memo: Dict[int, int] = {0: 0}
        self._wid_cat_intern: Dict[Tuple[int, int], int] = {}
        self._wid_lift_intern: Dict[int, int] = {}
        self._fg2wid_memo: Dict[int, int] = {0: 0}
        self._conj_depth: Dict[int, int] = {}
        self._band_intern_conj: Dict[Tuple[int, int], BandNodeH8] = {}
        self._fg_jumped: bool = False
        self._slice_limit: int = -1  # <0 means disabled; >=0 enforces per-slice op ceiling
        self.h8_multislot_bases: int = 0
        self.h8_conj_fusions: int = 0
        self.h8_conj_id_shortcuts: int = 0
        self.h8_disjoint_dispatches: int = 0

    def _check_budget(self) -> None:
        self._total_calls += 1
        if self._slice_limit >= 0 and self._total_calls > self._slice_limit:
            raise H8SliceExceeded("slice_cap")
        if self._op_cap > 0 and self._total_calls > self._op_cap:
            raise h5mod.H5BudgetExceeded("op_cap")
        if (self._total_calls & 255) == 0 and time.perf_counter() > self._deadline:
            raise h5mod.H5BudgetExceeded("time_cap")

    def eval_topsign_slice(self, f: int, slice_ops: int = -1) -> Tuple[int, int, int]:
        """Evaluate `sgn(f(1) - 1)` with an optional per-call op slice (`H8SliceExceeded` on exhaust)."""
        old_lim = self._slice_limit
        c0 = self._total_calls
        if slice_ops > 0:
            self._slice_limit = c0 + slice_ops
        else:
            self._slice_limit = -1
        try:
            sgn, _, ops, _ = self.eval_topsign_online(f)
            return sgn, ops, self._total_calls - c0
        finally:
            self._slice_limit = old_lim

    # ---- Honest Periodic-Run Effective Cost ----

    def fg_eff_cost(self, u: int) -> int:
        hit = self._eff_cost_memo.get(u)
        if hit is not None:
            return hit
        fg = self.fg
        knd = fg.kind[u]
        if knd == 0:
            sym = fg.a[u]
            if abs(sym) == 1:
                res = 1
            else:
                pos_s = abs(sym)
                in_u = fg.sym_to_lift[pos_s]
                if fg.sym_to_lift_wid.get(pos_s, 0) != 0 and fg.length[in_u] <= 256:
                    res = 2
                else:
                    res = 1 + self.fg_eff_cost(in_u)
        elif knd == 1:
            res = self.fg_eff_cost(fg.a[u]) + (1 if fg.b[u] > 1 else 0)
        else:
            res = sum(self.fg_eff_cost(c) for c in fg.ch[u])
        res = min(1000, res)
        self._eff_cost_memo[u] = res
        return res

    # ---- Synthetic Append-Only DAG Wire Helpers ----

    def _mk_wid_cat(self, a: int, b: int) -> int:
        if a == 0:
            return b
        if b == 0:
            return a
        if a == -b:
            return 0
        key = (a, b)
        hit = self._wid_cat_intern.get(key)
        if hit is not None:
            return hit
        inv_hit = self._wid_cat_intern.get((-b, -a))
        if inv_hit is not None:
            return -inv_hit
        wid = len(self.words)
        self.words.append(("cat", a, b))
        self._wid_cat_intern[key] = wid
        return wid

    def _mk_wid_lift(self, a: int) -> int:
        if a == 0:
            return 0
        hit = self._wid_lift_intern.get(abs(a))
        if hit is not None:
            return hit if a > 0 else -hit
        wid = len(self.words)
        self.words.append(("lift", abs(a)))
        self._wid_lift_intern[abs(a)] = wid
        return wid if a > 0 else -wid

    def _fg_to_wid(self, u: int) -> int:
        hit = self._fg2wid_memo.get(u)
        if hit is not None:
            return hit
        fg = self.fg
        knd = fg.kind[u]
        if knd == 0:
            sym = fg.a[u]
            if sym == 1:
                res = 1
            elif sym == -1:
                res = -1
            else:
                pos_s = abs(sym)
                w = fg.sym_to_lift_wid.get(pos_s, 0)
                if w == 0:
                    return 0
                lw = self._mk_wid_lift(w)
                res = lw if sym > 0 else -lw
        elif knd == 1:
            child, cnt = fg.a[u], fg.b[u]
            if fg.kind[child] == 0 and abs(fg.a[child]) == 1:
                sym = fg.a[child]
                if cnt == 1:
                    res = 1 if sym == 1 else -1
                else:
                    wid = len(self.words)
                    self.words.append(("raise0", cnt))
                    res = -wid if sym == 1 else wid
            else:
                cw = self._fg_to_wid(child)
                if cw == 0:
                    return 0
                acc = 0
                base = cw
                n = cnt
                while n > 0:
                    if n & 1:
                        acc = self._mk_wid_cat(acc, base)
                    n >>= 1
                    if n > 0:
                        base = self._mk_wid_cat(base, base)
                res = acc
        else:
            acc = 0
            for c in fg.ch[u]:
                cw = self._fg_to_wid(c)
                if cw == 0:
                    return 0
                acc = self._mk_wid_cat(acc, cw)
            res = acc
        self._fg2wid_memo[u] = res
        return res

    def _split_suffix_wid(self, full_fg: Tuple[int, int], full_wid: int, keep_prefix_len: int) -> int:
        fg = self.fg
        L = fg.length[full_fg[0]]
        if keep_prefix_len <= 0:
            return 0
        if keep_prefix_len >= L:
            return full_wid
        rem = L - keep_prefix_len
        if keep_prefix_len <= 32:
            return self._fg_to_wid(fg.prefix(full_fg[0], keep_prefix_len))
        if full_wid != 0 and rem <= 64:
            suf_inv_w = self._fg_to_wid(fg.prefix(full_fg[1], rem))
            if suf_inv_w != 0:
                return self._mk_wid_cat(full_wid, suf_inv_w)
        pref_fg = fg.prefix(full_fg[0], keep_prefix_len)
        if self.fg_eff_cost(pref_fg) <= 64:
            return self._fg_to_wid(pref_fg)
        return 0

    def _split_prefix_wid(self, full_fg: Tuple[int, int], full_wid: int, strip_prefix_len: int) -> int:
        fg = self.fg
        L = fg.length[full_fg[0]]
        if strip_prefix_len >= L:
            return 0
        if strip_prefix_len <= 0:
            return full_wid
        keep_len = L - strip_prefix_len
        if keep_len <= 32:
            return self._fg_to_wid(fg.suffix(full_fg[0], strip_prefix_len))
        if full_wid != 0 and strip_prefix_len <= 64:
            pref_inv_w = self._fg_to_wid(fg.suffix(full_fg[1], keep_len))
            if pref_inv_w != 0:
                return self._mk_wid_cat(pref_inv_w, full_wid)
        suf_fg = fg.suffix(full_fg[0], strip_prefix_len)
        if self.fg_eff_cost(suf_fg) <= 64:
            return self._fg_to_wid(suf_fg)
        return 0

    def _cat_res(
        self, a_fg: Tuple[int, int], a_w: int, b_fg: Tuple[int, int], b_w: int
    ) -> Tuple[Tuple[int, int], int]:
        n_fg = self.fg.fg_concat(a_fg, b_fg)
        if n_fg[0] == 0:
            return (0, 0), 0
        if a_fg[0] == 0:
            return n_fg, b_w
        if b_fg[0] == 0:
            return n_fg, a_w
        if a_w != 0 and b_w != 0:
            return n_fg, self._mk_wid_cat(a_w, b_w)
        return n_fg, 0

    def _eval_res(
        self, u_fg: int, wid: int, slot: int, frac: int, cache: Dict[int, List[Any]], stats: List[int]
    ) -> Tuple[Any, Tuple[int, int]]:
        if u_fg == 0:
            return ("ray", 0, 0), (slot, frac)
        if self.fg_eff_cost(u_fg) <= 32 or wid == 0:
            return self._eval_fg_rope(u_fg, slot, frac, stats)
        return self._eval_core(wid, slot, frac, cache, stats)

    # ---- Multi-Slot BandNodeH8 Constructors & Support Algebra ----

    def _mk_base_band(self, k: int, s_lo: int, R: int, z_lo: int = 0, z_hi: int = 0) -> BandNodeH8:
        cf = self.fg.canon(k)[0]
        nid = self._intern_band(("base", cf, s_lo, R))
        return BandNodeH8("base", nid, k, s_lo, R, z_lo=z_lo, z_hi=z_hi, depth=0, disjoint=True)

    def _mk_lift_band(self, s: int, sub: BandNodeH8) -> BandNodeH8:
        if s == 0:
            return sub
        if sub.kind == "lift":
            ns = s + sub.lift_s
            if ns == 0:
                return sub.sub
            s = ns
            sub = sub.sub
        nid = self._intern_band(("lift", s, sub.nid))
        return BandNodeH8(
            "lift", nid, 0, sub.s_lo + s, sub.R + s,
            z_lo=0, z_hi=0, lift_s=s, sub=sub, depth=sub.depth + 1, disjoint=sub.disjoint,
        )

    def _mk_comp_band(self, raw_children: List[Tuple[int, BandNodeH8]]) -> BandNodeH8:
        # 1. Flatten single-child comps
        flat: List[Tuple[int, BandNodeH8]] = []
        for c, ch in raw_children:
            if ch.kind == "comp" and len(ch.children) == 1:
                c2, sub = ch.children[0]
                flat.append((c + c2, sub))
            elif ch.kind == "comp" and c == 0 and len(ch.children) <= 4:
                flat.extend(ch.children)
            else:
                flat.append((c, ch))

        # 2. Disjoint-slot canonical sorting (exact commutation when s_hi1 <= s_lo2!)
        # Adjacent children on strictly disjoint slot bands commute: sort by (s_lo, R)
        # only across strictly non-overlapping adjacent pairs so evaluation order is sound.
        n_f = len(flat)
        if n_f > 1 and n_f <= 16:
            changed = True
            while changed:
                changed = False
                for i in range(n_f - 1):
                    c1, a = flat[i]
                    c2, b = flat[i + 1]
                    if b.R <= a.s_lo:  # strictly lower disjoint slot band -> exact commutation!
                        flat[i], flat[i + 1] = flat[i + 1], flat[i]
                        changed = True

        # 3. Adjacent Conj(M, A) ; Conj(M, B) -> Conj(M, Comp([A, B])) fusion!
        fused: List[Tuple[int, BandNodeH8]] = []
        for c, ch in flat:
            if (
                fused
                and c == 0
                and fused[-1][0] == 0
                and fused[-1][1].kind == "conj"
                and ch.kind == "conj"
                and fused[-1][1].conj_M[0] == ch.conj_M[0]
            ):
                prev_conj = fused.pop()[1]
                inner_comp = self._mk_comp_band([(0, prev_conj.sub), (0, ch.sub)])
                s_lo = min(prev_conj.s_lo, ch.s_lo)
                R = max(prev_conj.R, ch.R)
                if s_lo == 0 and R == 1:
                    z_lo = min(prev_conj.z_lo, ch.z_lo)
                    z_hi = max(prev_conj.z_hi, ch.z_hi)
                elif s_lo == 0:
                    z_lo = 0
                    z_hi = max(
                        prev_conj.z_hi if prev_conj.s_lo == 0 else 0,
                        ch.z_hi if ch.s_lo == 0 else 0,
                    )
                else:
                    z_lo, z_hi = 0, 0
                nid = self._intern_band(("conj", prev_conj.conj_M[0], inner_comp.nid))
                merged = BandNodeH8(
                    "conj", nid, 0, s_lo, R, z_lo=z_lo, z_hi=z_hi,
                    sub=inner_comp, depth=inner_comp.depth + 1,
                    conj_M=prev_conj.conj_M, disjoint=inner_comp.disjoint,
                    conj_M_wid=getattr(prev_conj, "conj_M_wid", 0),
                )
                self._conj_depth[nid] = max(
                    self._conj_depth.get(prev_conj.nid, 1),
                    self._conj_depth.get(ch.nid, 1),
                )
                self.h8_conj_fusions += 1
                fused.append((0, merged))
            else:
                fused.append((c, ch))

        if len(fused) == 1 and fused[0][0] == 0:
            return fused[0][1]

        s_lo = min(ch.s_lo for _, ch in fused)
        R = max(ch.R for _, ch in fused)
        if s_lo == 0 and R == 1:
            z_lo = min(c + ch.z_lo for c, ch in fused)
            z_hi = max(c + ch.z_hi for c, ch in fused)
        elif s_lo == 0:
            # Preserve exact slot-0 z_hi across multi-slot Comp (fixes H7's z_hi=0 bug!)
            z_lo = 0
            z_hi = max(
                ((c + ch.z_hi) if ch.s_lo == 0 and ch.z_hi > 0 else 0)
                for c, ch in fused
            )
            if any(ch.s_lo == 0 and ch.z_hi == 0 for _, ch in fused):
                z_hi = 0
        else:
            z_lo, z_hi = 0, 0

        # Check pairwise slot/z disjointness
        disjoint = True
        for i in range(len(fused)):
            ci, ai = fused[i]
            for j in range(i + 1, len(fused)):
                cj, aj = fused[j]
                if ai.R <= aj.s_lo or aj.R <= ai.s_lo:
                    continue
                if ai.is_unit and aj.is_unit:
                    if (ci + ai.z_hi) <= (cj + aj.z_lo) or (cj + aj.z_hi) <= (ci + ai.z_lo):
                        continue
                disjoint = False
                break
            if not disjoint:
                break

        tup = tuple(fused)
        key = ("comp", tuple((c, ch.nid) for c, ch in tup))
        nid = self._intern_band(key)
        depth = max(ch.depth for _, ch in tup) + 1
        return BandNodeH8(
            "comp", nid, 0, s_lo, R, z_lo=z_lo, z_hi=z_hi,
            children=tup, depth=depth, disjoint=disjoint,
        )

    def _exact_supp_endpoints(self, node: BandNodeH8) -> Optional[Tuple[Tuple[int, int], Tuple[int, int]]]:
        st = self.st
        if node.is_unit:
            pt_lo = (0, st.mk_run(0, node.z_hi)) if node.z_hi > 0 else (0, 0)
            pt_hi = (0, st.mk_run(0, node.z_lo)) if node.z_lo > 0 else (0, 0)
            return pt_lo, pt_hi
        if node.s_lo >= 1:
            return (node.s_lo - 1, 0), (node.R - 1, 0)
        if node.s_lo == 0 and node.z_hi > 0:
            return (0, st.mk_run(0, node.z_hi)), (node.R - 1, 0)
        return None

    def _invert_band_node(self, node: BandNodeH8) -> BandNodeH8:
        hit = self._band_inv_memo.get(node.nid)
        if hit is not None:
            return hit
        if node.kind == "base":
            inv = self._mk_base_band(-node.gate, node.s_lo, node.R, node.z_lo, node.z_hi)
        elif node.kind == "lift":
            inv = self._mk_lift_band(node.lift_s, self._invert_band_node(node.sub))
        elif node.kind == "conj":
            isub = self._invert_band_node(node.sub)
            nid = self._intern_band(("conj", node.conj_M[0], isub.nid))
            inv = BandNodeH8(
                "conj", nid, 0, node.s_lo, node.R, z_lo=node.z_lo, z_hi=node.z_hi,
                sub=isub, depth=isub.depth + 1, conj_M=node.conj_M, disjoint=node.disjoint,
                conj_M_wid=getattr(node, "conj_M_wid", 0),
            )
            self._conj_depth[nid] = self._conj_depth.get(node.nid, 1)
        else:
            ich = [(c, self._invert_band_node(ch)) for c, ch in reversed(node.children)]
            inv = self._mk_comp_band(ich)
        self._band_inv_memo[node.nid] = inv
        self._band_inv_memo[inv.nid] = node
        return inv

    def _invert_band_form(self, bf: BandFormH8) -> BandFormH8:
        fg = self.fg
        nrl = fg.fg_inv(bf.R_R)
        nrr = fg.fg_inv(bf.R_L)
        nC = None if bf.C is None else self._invert_band_node(bf.C)
        return BandFormH8(nrl, nC, nrr, rl_wid=-getattr(bf, "rr_wid", 0), rr_wid=-getattr(bf, "rl_wid", 0))

    def _normalize_band_form(self, bf: BandFormH8) -> BandFormH8:
        rl_w = getattr(bf, "rl_wid", 0)
        rr_w = getattr(bf, "rr_wid", 0)
        if bf.C is None:
            if bf.R_R[0] == 0:
                return bf
            tot_fg, tot_w = self._cat_res(bf.R_L, rl_w, bf.R_R, rr_w)
            return BandFormH8(tot_fg, None, (0, 0), rl_wid=tot_w, rr_wid=0)
        if bf.R_L[0] != 0:
            c2 = self._can_push_right(bf.R_L, bf.C)
            if c2 is not None:
                nrr, nrr_w = self._cat_res(bf.R_L, rl_w, bf.R_R, rr_w)
                return BandFormH8((0, 0), c2, nrr, rl_wid=0, rr_wid=nrr_w)
        if bf.R_R[0] != 0:
            c1 = self._can_push_left(bf.C, bf.R_R)
            if c1 is not None:
                nrl, nrl_w = self._cat_res(bf.R_L, rl_w, bf.R_R, rr_w)
                return BandFormH8(nrl, c1, (0, 0), rl_wid=nrl_w, rr_wid=0)
        return bf

    def _can_push_right(self, M: Tuple[int, int], C: BandNodeH8) -> Optional[BandNodeH8]:
        if M[0] == 0:
            return C
        fg = self.fg
        if C.is_unit:
            a_inv, p_inv = fg.z_node[M[1]]
            if a_inv <= 0 and C.z_lo + p_inv >= 0:
                sh = -a_inv
                return C if sh == 0 else self._mk_comp_band([(sh, C)])
            return None
        if C.s_lo >= 1:
            d_inv, r_inv = fg.top_node[M[1]]
            can_sh = d_inv >= 0 or (C.kind == "lift" and C.lift_s + d_inv >= 0)
            if r_inv <= C.s_lo and C.s_lo + d_inv >= 1 and can_sh:
                return self._mk_lift_band(d_inv, C)
            return None
        # Multi-slot Comp mixing slot 0 and slot >= 1: try per-child fast push!
        if C.kind == "comp" and len(C.children) <= 8:
            nch: List[Tuple[int, BandNodeH8]] = []
            for cj, chj in C.children:
                if chj.is_unit:
                    a_inv, p_inv = fg.z_node[M[1]]
                    if a_inv <= 0 and (cj + chj.z_lo + p_inv) >= 0:
                        nch.append((cj - a_inv, chj))
                        continue
                    return None
                if cj != 0:
                    return None
                pj = self._can_push_right(M, chj)
                if pj is None:
                    return None
                nch.append((0, pj))
            return self._mk_comp_band(nch)
        return None

    def _can_push_left(self, C: BandNodeH8, M: Tuple[int, int]) -> Optional[BandNodeH8]:
        if M[0] == 0:
            return C
        fg = self.fg
        if C.is_unit:
            a_fwd, p_fwd = fg.z_node[M[0]]
            if a_fwd <= 0 and C.z_lo + p_fwd >= 0:
                sh = -a_fwd
                return C if sh == 0 else self._mk_comp_band([(sh, C)])
            return None
        if C.s_lo >= 1:
            d_fwd, r_fwd = fg.top_node[M[0]]
            can_sh = d_fwd >= 0 or (C.kind == "lift" and C.lift_s + d_fwd >= 0)
            if r_fwd <= C.s_lo and C.s_lo + d_fwd >= 1 and can_sh:
                return self._mk_lift_band(d_fwd, C)
            return None
        if C.kind == "comp" and len(C.children) <= 8:
            nch: List[Tuple[int, BandNodeH8]] = []
            for cj, chj in C.children:
                if chj.is_unit:
                    a_fwd, p_fwd = fg.z_node[M[0]]
                    if a_fwd <= 0 and (cj + chj.z_lo + p_fwd) >= 0:
                        nch.append((cj - a_fwd, chj))
                        continue
                    return None
                if cj != 0:
                    return None
                pj = self._can_push_left(chj, M)
                if pj is None:
                    return None
                nch.append((0, pj))
            return self._mk_comp_band(nch)
        return None

    def _mk_conj_band_w(
        self, M: Tuple[int, int], M_w: int, sub: BandNodeH8, stats: List[int]
    ) -> Optional[BandNodeH8]:
        if M[0] == 0:
            return sub
        fg, st = self.fg, self.st
        if fg.length[M[0]] > 1024:
            return None
        if self._conj_depth.get(sub.nid, 0) >= 6:
            return None
        while sub.kind == "conj":
            sub_mw = getattr(sub, "conj_M_wid", 0)
            M, M_w = self._cat_res(M, M_w, sub.conj_M, sub_mw)
            sub = sub.sub
            if M[0] == 0:
                return sub
            if fg.length[M[0]] > 1024:
                return None
        key = (M[0], sub.nid)
        if key in self._band_intern_conj:
            return self._band_intern_conj[key]
        ep = self._exact_supp_endpoints(sub)
        if ep is None:
            return None
        pt_lo, pt_hi = ep
        prev_an = self._in_analysis
        prev_cert = self._in_cert
        self._in_analysis = False
        self._in_cert = True
        try:
            _, y_lo = self._eval_res(M[1], -M_w, pt_lo[0], pt_lo[1], self.cache, stats)
            _, y_hi = self._eval_res(M[1], -M_w, pt_hi[0], pt_hi[1], self.cache, stats)
        finally:
            self._in_analysis = prev_an
            self._in_cert = prev_cert
        if y_hi[0] == 0:
            s_lo_n, R_n = 0, 1
            z_lo_n = self._z_count(y_hi[1])
            z0_lo = self._z_count(y_lo[1])
            z_hi_n = z0_lo if (y_lo[1] == 0 or st.is_all_zeros(y_lo[1])) else (z0_lo + 1)
            if z_lo_n >= z_hi_n:
                return None
        elif y_lo[0] >= 1 or (y_lo[0] == 0 and y_lo[1] == 0):
            s_lo_n = (y_lo[0] + 1) if y_lo[1] == 0 else y_lo[0]
            R_n = y_hi[0] + 1
            z_lo_n, z_hi_n = 0, 0
            if s_lo_n >= R_n:
                return None
        else:
            s_lo_n = 0
            R_n = y_hi[0] + 1
            z_lo_n = 0
            z0_lo = self._z_count(y_lo[1])
            z_hi_n = z0_lo if (y_lo[1] == 0 or st.is_all_zeros(y_lo[1])) else (z0_lo + 1)
        nid = self._intern_band(("conj", M[0], sub.nid))
        bn = BandNodeH8(
            "conj", nid, 0, s_lo_n, R_n, z_lo=z_lo_n, z_hi=z_hi_n,
            sub=sub, depth=sub.depth + 1, conj_M=M, disjoint=sub.disjoint,
            conj_M_wid=M_w,
        )
        self._conj_depth[nid] = self._conj_depth.get(sub.nid, 0) + 1
        self._band_intern_conj[key] = bn
        return bn

    def _can_push_right_ex_w(
        self, M: Tuple[int, int], M_w: int, C: BandNodeH8, stats: List[int], depth: int = 0
    ) -> Optional[BandNodeH8]:
        fast = self._can_push_right(M, C)
        if fast is not None:
            return fast
        if self._in_cert or depth > 3 or M[0] == 0:
            return None
        fg = self.fg
        if fg.length[M[0]] > 1024:
            return None
        if C.kind == "comp" and len(C.children) <= 10:
            a_inv, p_inv = fg.z_node[M[1]]
            nch: List[Tuple[int, BandNodeH8]] = []
            ok_ch = True
            for cj, chj in C.children:
                if chj.is_unit and a_inv <= 0 and (cj + chj.z_lo + p_inv) >= 0:
                    nch.append((cj - a_inv, chj))
                    continue
                if cj > 0:
                    if not chj.is_unit:
                        ok_ch = False
                        break
                    sm = (fg.mk_run(-1, cj), fg.mk_run(1, cj))
                    sm_w = self._fg_to_wid(sm[0])
                    ch_eff = self._mk_conj_band_w(sm, sm_w, chj, stats)
                    if ch_eff is None:
                        ok_ch = False
                        break
                else:
                    ch_eff = chj
                pushed = self._can_push_right_ex_w(M, M_w, ch_eff, stats, depth=depth + 1)
                if pushed is None:
                    ok_ch = False
                    break
                nch.append((0, pushed))
            if ok_ch:
                return self._mk_comp_band(nch)
            # Direct Comp Conj fallback!
            if self._exact_supp_endpoints(C) is not None and (fg.z_node[M[1]][0] <= 0 or fg.top_node[M[0]][0] == 0 or C.s_lo >= 1):
                cand = self._mk_conj_band_w(M, M_w, C, stats)
                if cand is not None and (cand.is_unit or cand.s_lo >= 1 or (cand.s_lo == 0 and cand.R <= 12 and cand.z_hi > 0)):
                    return cand
            return None
        if fg.z_node[M[1]][0] <= 0 or fg.top_node[M[0]][0] == 0 or C.s_lo >= 1:
            cand = self._mk_conj_band_w(M, M_w, C, stats)
            if cand is not None and (cand.is_unit or cand.s_lo >= 1 or (cand.s_lo == 0 and cand.R <= 12 and cand.z_hi > 0)):
                return cand
        return None

    def _can_push_left_ex_w(
        self, C: BandNodeH8, M: Tuple[int, int], M_w: int, stats: List[int], depth: int = 0
    ) -> Optional[BandNodeH8]:
        fast = self._can_push_left(C, M)
        if fast is not None:
            return fast
        if self._in_cert or depth > 3 or M[0] == 0:
            return None
        fg = self.fg
        if fg.length[M[0]] > 1024:
            return None
        if C.kind == "comp" and len(C.children) <= 10:
            a_fwd, p_fwd = fg.z_node[M[0]]
            nch: List[Tuple[int, BandNodeH8]] = []
            ok_ch = True
            for cj, chj in C.children:
                if chj.is_unit and a_fwd <= 0 and (cj + chj.z_lo + p_fwd) >= 0:
                    nch.append((cj - a_fwd, chj))
                    continue
                if cj > 0:
                    if not chj.is_unit:
                        ok_ch = False
                        break
                    sm = (fg.mk_run(-1, cj), fg.mk_run(1, cj))
                    sm_w = self._fg_to_wid(sm[0])
                    ch_eff = self._mk_conj_band_w(sm, sm_w, chj, stats)
                    if ch_eff is None:
                        ok_ch = False
                        break
                else:
                    ch_eff = chj
                pushed = self._can_push_left_ex_w(ch_eff, M, M_w, stats, depth=depth + 1)
                if pushed is None:
                    ok_ch = False
                    break
                nch.append((0, pushed))
            if ok_ch:
                return self._mk_comp_band(nch)
            if self._exact_supp_endpoints(C) is not None and (fg.z_node[M[0]][0] <= 0 or fg.top_node[M[0]][0] == 0 or C.s_lo >= 1):
                cand = self._mk_conj_band_w(fg.fg_inv(M), -M_w, C, stats)
                if cand is not None and (cand.is_unit or cand.s_lo >= 1 or (cand.s_lo == 0 and cand.R <= 12 and cand.z_hi > 0)):
                    return cand
            return None
        if fg.z_node[M[0]][0] <= 0 or fg.top_node[M[0]][0] == 0 or C.s_lo >= 1:
            cand = self._mk_conj_band_w(fg.fg_inv(M), -M_w, C, stats)
            if cand is not None and (cand.is_unit or cand.s_lo >= 1 or (cand.s_lo == 0 and cand.R <= 12 and cand.z_hi > 0)):
                return cand
        return None

    def _compose_band_forms(self, b1: BandFormH8, b2: BandFormH8) -> Optional[BandFormH8]:
        fg = self.fg
        rl1, rr1 = getattr(b1, "rl_wid", 0), getattr(b1, "rr_wid", 0)
        rl2, rr2 = getattr(b2, "rl_wid", 0), getattr(b2, "rr_wid", 0)
        if b1.C is None:
            t_fg, t_w = self._cat_res(b1.R_L, rl1, b1.R_R, rr1)
            nrl, nrl_w = self._cat_res(t_fg, t_w, b2.R_L, rl2)
            return self._normalize_band_form(BandFormH8(nrl, b2.C, b2.R_R, rl_wid=nrl_w, rr_wid=rr2))
        if b2.C is None:
            t_fg, t_w = self._cat_res(b2.R_L, rl2, b2.R_R, rr2)
            nrr, nrr_w = self._cat_res(b1.R_R, rr1, t_fg, t_w)
            return self._normalize_band_form(BandFormH8(b1.R_L, b1.C, nrr, rl_wid=rl1, rr_wid=nrr_w))
        M, M_w = self._cat_res(b1.R_R, rr1, b2.R_L, rl2)
        if M[0] == 0:
            return self._normalize_band_form(
                BandFormH8(b1.R_L, self._mk_comp_band([(0, b1.C), (0, b2.C)]), b2.R_R, rl_wid=rl1, rr_wid=rr2)
            )
        c2p = self._can_push_right(M, b2.C)
        if c2p is not None:
            nrr, nrr_w = self._cat_res(M, M_w, b2.R_R, rr2)
            return self._normalize_band_form(
                BandFormH8(b1.R_L, self._mk_comp_band([(0, b1.C), (0, c2p)]), nrr, rl_wid=rl1, rr_wid=nrr_w)
            )
        c1p = self._can_push_left(b1.C, M)
        if c1p is not None:
            nrl, nrl_w = self._cat_res(b1.R_L, rl1, M, M_w)
            return self._normalize_band_form(
                BandFormH8(nrl, self._mk_comp_band([(0, c1p), (0, b2.C)]), b2.R_R, rl_wid=nrl_w, rr_wid=rr2)
            )
        # Rule 4: free-group boundary split preserving wid!
        c_lcp, _ = fg.lcp_topdown(b1.R_R[1], b2.R_L[0])
        la = fg.length[b1.R_R[0]]
        lb = fg.length[b2.R_L[0]]
        m1_f = fg.prefix(b1.R_R[0], la - c_lcp) if c_lcp < la else 0
        m1_i = fg.suffix(b1.R_R[1], c_lcp) if c_lcp < la else 0
        m2_f = fg.suffix(b2.R_L[0], c_lcp) if c_lcp < lb else 0
        m2_i = fg.prefix(b2.R_L[1], lb - c_lcp) if c_lcp < lb else 0
        M1 = (m1_f, m1_i)
        M2 = (m2_f, m2_i)
        c1s = self._can_push_left(b1.C, M1)
        c2s = self._can_push_right(M2, b2.C)
        if c1s is not None and c2s is not None:
            m1_w = self._split_suffix_wid(b1.R_R, rr1, la - c_lcp) if m1_f != 0 else 0
            m2_w = self._split_prefix_wid(b2.R_L, rl2, c_lcp) if m2_f != 0 else 0
            nrl, nrl_w = self._cat_res(b1.R_L, rl1, M1, m1_w)
            nrr, nrr_w = self._cat_res(M2, m2_w, b2.R_R, rr2)
            return self._normalize_band_form(
                BandFormH8(nrl, self._mk_comp_band([(0, c1s), (0, c2s)]), nrr, rl_wid=nrl_w, rr_wid=nrr_w)
            )
        # Rule 5: outer-conjugate split preserving wid!
        lenM = fg.length[M[0]]
        c1, _ = fg.lcp_topdown(b1.R_L[1], M[0])
        c2, _ = fg.lcp_topdown(M[1], b2.R_R[0])
        if c1 > 0 and c2 > 0 and c1 + c2 == lenM:
            p1 = (fg.prefix(M[0], c1), fg.suffix(M[1], lenM - c1))
            p2 = (fg.suffix(M[0], c1), fg.prefix(M[1], c2))
            c1b = self._can_push_left(b1.C, p1)
            c2b = self._can_push_right(p2, b2.C)
            if c1b is not None and c2b is not None:
                nrl = fg.fg_concat(b1.R_L, p1)
                nrr = fg.fg_concat(p2, b2.R_R)
                nrl_w = self._split_suffix_wid(b1.R_L, rl1, fg.length[b1.R_L[0]] - c1) if nrl[0] != 0 else 0
                nrr_w = self._split_prefix_wid(b2.R_R, rr2, c2) if nrr[0] != 0 else 0
                return self._normalize_band_form(
                    BandFormH8(nrl, self._mk_comp_band([(0, c1b), (0, c2b)]), nrr, rl_wid=nrl_w, rr_wid=nrr_w)
                )
        # Rule 6: DAG-backed seam-crossing Conj
        stats_tmp = [0, 0, 0]
        a_inv = fg.z_node[M[1]][0]
        a_fwd = fg.z_node[M[0]][0]
        order = ("right", "left") if a_inv <= a_fwd else ("left", "right")
        for side in order:
            if side == "right":
                c2p = self._can_push_right_ex_w(M, M_w, b2.C, stats_tmp)
                if c2p is not None:
                    nrr, nrr_w = self._cat_res(M, M_w, b2.R_R, rr2)
                    return self._normalize_band_form(
                        BandFormH8(b1.R_L, self._mk_comp_band([(0, b1.C), (0, c2p)]), nrr, rl_wid=rl1, rr_wid=nrr_w)
                    )
            else:
                c1p = self._can_push_left_ex_w(b1.C, M, M_w, stats_tmp)
                if c1p is not None:
                    nrl, nrl_w = self._cat_res(b1.R_L, rl1, M, M_w)
                    return self._normalize_band_form(
                        BandFormH8(nrl, self._mk_comp_band([(0, c1p), (0, b2.C)]), b2.R_R, rl_wid=nrl_w, rr_wid=rr2)
                    )
        # Rule 7: boundary-split Conj
        m1_w = self._split_suffix_wid(b1.R_R, rr1, la - c_lcp) if m1_f != 0 else 0
        m2_w = self._split_prefix_wid(b2.R_L, rl2, c_lcp) if m2_f != 0 else 0
        c1s = self._can_push_left_ex_w(b1.C, M1, m1_w, stats_tmp)
        c2s = self._can_push_right_ex_w(M2, m2_w, b2.C, stats_tmp)
        if c1s is not None and c2s is not None:
            nrl, nrl_w = self._cat_res(b1.R_L, rl1, M1, m1_w)
            nrr, nrr_w = self._cat_res(M2, m2_w, b2.R_R, rr2)
            return self._normalize_band_form(
                BandFormH8(nrl, self._mk_comp_band([(0, c1s), (0, c2s)]), nrr, rl_wid=nrl_w, rr_wid=nrr_w)
            )
        return None

    def _verify_lifted_slot_base(
        self, g: int, rt: int, cache: Dict[int, List[Any]], stats: List[int]
    ) -> Optional[Tuple[int, int]]:
        """Verify strictly higher-slot compact base bump supported in `[s_lo, rt)` with `s_lo >= 1`
        (`ag == 0, pg == 0, dt == 0` -> exact identity on slot 0 and `[rt, inf)`)."""
        if self._in_analysis:
            return None
        self._in_analysis = True
        try:
            st = self.st
            pc0, _ = self._eval_flat_ops_cat(g, 0, st.mk_run(1, 1), cache, stats)
            if pc0[0] != "zero_ray" or pc0[1] != 0 or pc0[2] != 0:
                return None
            s_lo = 1
            while s_lo < rt:
                pa, _ = self._eval_flat_ops_cat(g, s_lo, 0, cache, stats)
                if pa[0] == "cell" and pa[1] == s_lo and pa[3] == s_lo and pa[2] == 0 and pa[4] == 0:
                    s_lo += 1
                else:
                    break
            if s_lo >= rt:
                return None
            return (s_lo, rt)
        finally:
            self._in_analysis = False

    def _get_band_form(self, g: int, cache: Dict[int, List[Any]], stats: List[int]) -> Optional[BandFormH8]:
        if g in self._bf_memo:
            return self._bf_memo[g]
        if -g in self._bf_memo:
            neg = self._bf_memo[-g]
            res = None if neg is None else self._invert_band_form(neg)
            self._bf_memo[g] = res
            return res
        if g == 0 or abs(g) in self._bf_analyzing:
            return None
        self._bf_analyzing.add(abs(g))
        try:
            cf = self.fg.canon(g)
            if cf[0] == 0:
                bf = BandFormH8((0, 0), None, (0, 0), rl_wid=0, rr_wid=0)
                self._bf_memo[g] = bf
                return bf
            e = self.words[abs(g)]
            t = e[0]
            if t in ("id", "X", "raise0"):
                bf = BandFormH8(cf, None, (0, 0), rl_wid=g, rr_wid=0)
                self._bf_memo[g] = bf
                return bf
            fgl = self.fg.length[cf[0]]
            ag, pg = self.fg.z_node[cf[0]]
            dt, rt = self.fg.top_node[cf[0]]
            # 1. Standard (0, 1] compact base band
            if ag == 0 and pg < 0 and dt == 0 and fgl <= 36 and (-pg) <= 10 and rt <= 24:
                supp = self._verify_base_unit_support(g, cache, stats)
                if supp is not None:
                    bn = self._mk_base_band(g, 0, 1, supp[0], supp[1])
                    bf = BandFormH8((0, 0), bn, (0, 0), rl_wid=0, rr_wid=0)
                    self._bf_memo[g] = bf
                    self.h6_band_forms += 1
                    return bf
            if t == "lift":
                u = -e[1] if g < 0 else e[1]
                bu = self._get_band_form(u, cache, stats)
                if bu is not None and bu.C is not None:
                    rl_in_w = getattr(bu, "rl_wid", 0)
                    rr_in_w = getattr(bu, "rr_wid", 0)
                    rl_w = self._mk_wid_lift(rl_in_w) if (bu.R_L[0] != 0 and rl_in_w != 0) else 0
                    rr_w = self._mk_wid_lift(rr_in_w) if (bu.R_R[0] != 0 and rr_in_w != 0) else 0
                    bf = self._normalize_band_form(
                        BandFormH8(
                            self.fg.fg_lift(bu.R_L, inner_wid=rl_in_w),
                            self._mk_lift_band(1, bu.C),
                            self.fg.fg_lift(bu.R_R, inner_wid=rr_in_w),
                            rl_wid=rl_w, rr_wid=rr_w,
                        )
                    )
                    self._bf_memo[g] = bf
                    return bf
                bf = BandFormH8(cf, None, (0, 0), rl_wid=g, rr_wid=0)
                self._bf_memo[g] = bf
                return bf
            if t == "bridge":
                u, b = e[1], e[2]
                bu = self._get_band_form(u, cache, stats)
                x_tok = (self.fg.mk_run(1, 1), self.fg.mk_run(-1, 1))
                x_bf = BandFormH8(x_tok, None, (0, 0), rl_wid=1, rr_wid=0)
                if bu is not None and bu.C is not None:
                    if b:
                        res = self._compose_band_forms(x_bf, bu)
                    else:
                        rl_in_w = getattr(bu, "rl_wid", 0)
                        rr_in_w = getattr(bu, "rr_wid", 0)
                        rl_w = self._mk_wid_lift(rl_in_w) if (bu.R_L[0] != 0 and rl_in_w != 0) else 0
                        rr_w = self._mk_wid_lift(rr_in_w) if (bu.R_R[0] != 0 and rr_in_w != 0) else 0
                        lbu = BandFormH8(
                            self.fg.fg_lift(bu.R_L, inner_wid=rl_in_w),
                            self._mk_lift_band(1, bu.C),
                            self.fg.fg_lift(bu.R_R, inner_wid=rr_in_w),
                            rl_wid=rl_w, rr_wid=rr_w,
                        )
                        res = self._compose_band_forms(lbu, x_bf)
                    if res is not None:
                        if g < 0:
                            res = self._invert_band_form(res)
                        self._bf_memo[g] = res
                        return res
                bf = BandFormH8(cf, None, (0, 0), rl_wid=g, rr_wid=0)
                self._bf_memo[g] = bf
                return bf
            if t == "cat":
                u, v = (-e[2], -e[1]) if g < 0 else (e[1], e[2])
                bu = self._get_band_form(u, cache, stats)
                bv = self._get_band_form(v, cache, stats)
                if bu is not None and bv is not None and (bu.C is not None or bv.C is not None):
                    res = self._compose_band_forms(bu, bv)
                    if res is not None:
                        self._bf_memo[g] = res
                        if res.C is not None:
                            self.h6_band_forms += 1
                        return res
                # Fallback ONLY after algebraic composition fails: Multi-Slot Compact-Window base band strictly in [s_lo, s_hi), s_lo >= 1!
                if (
                    self.enable_multislot_base
                    and ag == 0 and pg == 0 and dt == 0
                    and fgl <= 36 and 2 <= rt <= 12
                ):
                    ms = self._verify_lifted_slot_base(g, rt, cache, stats)
                    if ms is not None:
                        bn = self._mk_base_band(g, ms[0], ms[1], 0, 0)
                        bf = BandFormH8((0, 0), bn, (0, 0), rl_wid=0, rr_wid=0)
                        self._bf_memo[g] = bf
                        self.h6_band_forms += 1
                        self.h8_multislot_bases += 1
                        return bf
                bf = BandFormH8(cf, None, (0, 0), rl_wid=g, rr_wid=0)
                self._bf_memo[g] = bf
                return bf
        finally:
            self._bf_analyzing.discard(abs(g))
        self._bf_memo[g] = None
        return None

    # ---- Multi-Slot BandNodeH8 Evaluation (O(1) Disjoint Dispatch + Conj(M, id) Shortcut) ----

    def _eval_band_unit_shifted(
        self, node: BandNodeH8, acc_c: int, cur_f: int, cache: Dict[int, List[Any]], stats: List[int]
    ) -> Tuple[Any, int]:
        if node.kind == "conj":
            self._check_budget()
            st = self.st
            z = self._z_count(cur_f)
            if z < acc_c + node.z_lo:
                p_id = st.concat(st.mk_run(0, z), st.mk_run(1, 1)) if z > 0 else st.mk_run(1, 1)
                return ("cell", 0, p_id, 0, p_id), cur_f
            if z >= acc_c + node.z_hi:
                return ("zero_ray", acc_c + node.z_hi, 0), cur_f
            loc_f = self._shift_z(cur_f, acc_c) if acc_c > 0 else cur_f
            mw = getattr(node, "conj_M_wid", 0)
            pc1, (s1, f1) = self._eval_res(node.conj_M[0], mw, 0, loc_f, cache, stats)
            pc2, (s2, f2) = self._eval_band_node(node.sub, s1, f1, cache, stats)
            if s2 == s1 and f2 == f1 and is_identity_piece(st, pc2):
                self.h8_conj_id_shortcuts += 1
                pc_loc = f61c.comp_fused_pieces(st, f61c.comp_fused_pieces(st, pc1, pc2), invert_fused_piece(pc1))
                pc_out = self._shift_piece_pos_fast(pc_loc, acc_c) if acc_c > 0 else pc_loc
                return pc_out, cur_f
            pc3, y3 = self._eval_res(node.conj_M[1], -mw, s2, f2, cache, stats)
            pc_loc = f61c.comp_fused_pieces(st, f61c.comp_fused_pieces(st, pc1, pc2), pc3)
            out_f = self._prepend_zeros_rope(y3[1], acc_c) if acc_c > 0 else y3[1]
            pc_out = self._shift_piece_pos_fast(pc_loc, acc_c) if acc_c > 0 else pc_loc
            return pc_out, out_f
        return super()._eval_band_unit_shifted(node, acc_c, cur_f, cache, stats)

    def _eval_band_node(
        self, node: BandNodeH8, slot: int, frac: int, cache: Dict[int, List[Any]], stats: List[int]
    ) -> Tuple[Any, Tuple[int, int]]:
        self._check_budget()
        if slot >= node.R:
            return ("ray", node.R, 0), (slot, frac)
        if slot < node.s_lo:
            return (("zero_ray", 0, 0) if slot == 0 else ("cell", slot, 0, slot, 0)), (slot, frac)
        if node.is_unit:
            pc, out_f = self._eval_band_unit_shifted(node, 0, frac, cache, stats)
            return pc, (0, out_f)
        if slot == 0 and node.z_hi > 0 and self._z_count(frac) >= node.z_hi:
            return ("zero_ray", node.z_hi, 0), (0, frac)

        # Compact higher-slot memo (`s_lo >= 1 and R - s_lo <= 4`) for Conj & non-disjoint Comp
        use_memo = (
            node.s_lo >= 1
            and (node.R - node.s_lo) <= 4
            and (node.kind == "conj" or (node.kind == "comp" and not node.disjoint))
        )
        if use_memo:
            pcs = self._band_eval_cache.get(node.nid)
            if pcs is not None:
                for pc in pcs:
                    y = f61c.apply_fused_piece(self.st, pc, slot, frac)
                    if y is not None:
                        self.h7_band_memo_hits += 1
                        return pc, y
            o0 = stats[0]
            pc, y = self._eval_band_node_body(node, slot, frac, cache, stats)
            if pc[0] in ("ray", "zero_ray") or (stats[0] - o0) >= 12:
                cur_lst = self._band_eval_cache.get(node.nid, [])
                if len(cur_lst) < 512:
                    nxt, m = f61c.insert_coalesce_fused(self.st, cur_lst, pc)
                    self.coalesce_merges += m
                    self._band_eval_cache[node.nid] = nxt
            return pc, y
        return self._eval_band_node_body(node, slot, frac, cache, stats)

    def _eval_band_node_body(
        self, node: BandNodeH8, slot: int, frac: int, cache: Dict[int, List[Any]], stats: List[int]
    ) -> Tuple[Any, Tuple[int, int]]:
        st = self.st
        if node.kind == "conj":
            mw = getattr(node, "conj_M_wid", 0)
            pc1, (s1, f1) = self._eval_res(node.conj_M[0], mw, slot, frac, cache, stats)
            pc2, (s2, f2) = self._eval_band_node(node.sub, s1, f1, cache, stats)
            if s2 == s1 and f2 == f1 and is_identity_piece(st, pc2):
                self.h8_conj_id_shortcuts += 1
                pc = f61c.comp_fused_pieces(st, f61c.comp_fused_pieces(st, pc1, pc2), invert_fused_piece(pc1))
                return pc, (slot, frac)
            pc3, y3 = self._eval_res(node.conj_M[1], -mw, s2, f2, cache, stats)
            return f61c.comp_fused_pieces(st, f61c.comp_fused_pieces(st, pc1, pc2), pc3), y3
        if node.kind == "comp" and node.disjoint:
            # O(1) disjoint-slot dispatch: only evaluate the unique child whose slot range contains `slot`!
            for c, ch in node.children:
                if ch.s_lo <= slot < ch.R:
                    if ch.is_unit:
                        z = self._z_count(frac)
                        if (c + ch.z_lo) <= z < (c + ch.z_hi):
                            self.h8_disjoint_dispatches += 1
                            pc, out_f = self._eval_band_unit_shifted(ch, c, frac, cache, stats)
                            return pc, (0, out_f)
                    else:
                        self.h8_disjoint_dispatches += 1
                        return self._eval_band_node(ch, slot, frac, cache, stats)
            # Point lies in the gap between disjoint children -> exact local identity piece!
            if slot == 0:
                z = self._z_count(frac)
                p_id = st.concat(st.mk_run(0, z), st.mk_run(1, 1)) if z > 0 else st.mk_run(1, 1)
                return ("cell", 0, p_id, 0, p_id), (0, frac)
            return ("cell", slot, 0, slot, 0), (slot, frac)
        return super()._eval_band_node(node, slot, frac, cache, stats)

    # ---- Zero-Bloat Periodic Run-Jumping `_eval_fg_rope` ----

    def _eval_fg_rope(
        self, u: int, slot: int, frac: int, stats: List[int]
    ) -> Tuple[Any, Tuple[int, int]]:
        self._check_budget()
        if u == 0:
            self._fg_jumped = False
            return ("ray", 0, 0), (slot, frac)
        st, fg = self.st, self.fg
        stats[0] += 1
        pcs = self._fg_cache.get(u)
        if pcs is not None:
            for pc in pcs:
                y = f61c.apply_fused_piece(st, pc, slot, frac)
                if y is not None:
                    self._fg_jumped = False
                    return pc, y
        dt, rt = fg.top_node[u]
        if slot >= rt:
            pc = ("ray", rt, dt)
            self._fg_cache[u] = f61c.insert_coalesce_fused(st, self._fg_cache.get(u, []), pc)[0]
            self._fg_jumped = False
            return pc, (slot + dt, frac)
        if slot == 0:
            az, pz = fg.z_node[u]
            req_z = max(0, -pz)
            if az <= req_z and (req_z == 0 or (frac != 0 and st.first_sym[frac] == 0 and st.first_cnt[frac] >= req_z)):
                pc = ("zero_ray", req_z, az)
                y = f61c.apply_fused_piece(st, pc, 0, frac)
                self._fg_cache[u] = f61c.insert_coalesce_fused(st, self._fg_cache.get(u, []), pc)[0]
                self._fg_jumped = False
                return pc, y
        knd = fg.kind[u]
        if knd == 0:
            sym = fg.a[u]
            self._fg_jumped = False
            if sym == 1:
                pc = f61c.piece_fused_X0_pow(st, slot, frac, 1)
                return pc, f61c.apply_fused_piece(st, pc, slot, frac)
            if sym == -1:
                pc = f61c.piece_fused_x0_pow(st, slot, frac, 1)
                return pc, f61c.apply_fused_piece(st, pc, slot, frac)
            if slot == 0:
                return ("zero_ray", 0, 0), (0, frac)
            pos_s = abs(sym)
            in_u = fg.sym_to_lift[pos_s] if sym > 0 else fg.sym_to_lift_inv[pos_s]
            wid = fg.sym_to_lift_wid.get(pos_s, 0)
            if wid != 0 and fg.cost_node[in_u] > 24:
                pu, yu = self._eval_core(wid if sym > 0 else -wid, slot - 1, frac, self.cache, stats)
            else:
                pu, yu = self._eval_fg_rope(in_u, slot - 1, frac, stats)
            return self._lift_piece(pu, 1), (yu[0] + 1, yu[1])
        if knd == 1:
            child, cnt = fg.a[u], fg.b[u]
            if cnt == 1:
                return self._eval_fg_rope(child, slot, frac, stats)
            if fg.kind[child] == 0:
                sym = fg.a[child]
                self._fg_jumped = False
                if sym == 1:
                    pc = f61c.piece_fused_X0_pow(st, slot, frac, cnt)
                    return pc, f61c.apply_fused_piece(st, pc, slot, frac)
                if sym == -1:
                    pc = f61c.piece_fused_x0_pow(st, slot, frac, cnt)
                    return pc, f61c.apply_fused_piece(st, pc, slot, frac)
                if slot == 0:
                    return ("zero_ray", 0, 0), (0, frac)
            cur_s, cur_f, pc_acc, rem, iters, jumped = slot, frac, ("ray", 0, 0), cnt, 0, False
            while rem > 0:
                self._check_budget()
                iters += 1
                p1, y1 = self._eval_fg_rope(child, cur_s, cur_f, stats)
                jmp = self._try_piece_power_jump(p1, cur_s, cur_f, rem)
                if jmp is not None:
                    t_sk, pc_j, y_j = jmp
                    pc_acc = f61c.comp_fused_pieces(st, pc_acc, pc_j)
                    cur_s, cur_f = y_j
                    rem -= t_sk
                    jumped = True
                    self.h7_fg_run_jumps += 1
                    continue
                pc_acc = f61c.comp_fused_pieces(st, pc_acc, p1)
                cur_s, cur_f = y1
                rem -= 1
            if pc_acc[0] in ("ray", "zero_ray") or (not jumped and iters > 6 and fg.cost_node[child] <= 24):
                self._fg_cache[u] = f61c.insert_coalesce_fused(st, self._fg_cache.get(u, []), pc_acc)[0]
            self._fg_jumped = jumped
            return pc_acc, (cur_s, cur_f)
        # knd == 2 (block): guard cache insertion by expanded `fg.cost_node[u]` (NEVER top-level `len`!)
        cur_s, cur_f, pc_acc = slot, frac, ("ray", 0, 0)
        any_jmp = False
        heavy = 0
        for c in fg.ch[u]:
            o0 = stats[0]
            p1, (cur_s, cur_f) = self._eval_fg_rope(c, cur_s, cur_f, stats)
            if self._fg_jumped:
                any_jmp = True
            if stats[0] - o0 >= 6:
                heavy += 1
            pc_acc = f61c.comp_fused_pieces(st, pc_acc, p1)
        ucost = fg.cost_node[u]
        if pc_acc[0] in ("ray", "zero_ray") or (ucost <= 16) or (ucost <= 24 and not any_jmp and heavy >= 2):
            self._fg_cache[u] = f61c.insert_coalesce_fused(st, self._fg_cache.get(u, []), pc_acc)[0]
        self._fg_jumped = any_jmp
        return pc_acc, (cur_s, cur_f)

    def _piece_len(self, pc: Any) -> int:
        if pc[0] != "cell":
            return 0
        return self.st.length[pc[2]] + self.st.length[pc[4]]

    def _eval_flat_ops_cat(
        self, k: int, slot: int, frac: int, cache: Dict[int, List[Any]], stats: List[int]
    ) -> Tuple[Any, Tuple[int, int]]:
        self._check_budget()
        if k == 0:
            return ("ray", 0, 0), (slot, frac)
        st = self.st
        stats[0] += 1
        pcs = cache.get(k)
        if pcs is not None:
            for pc in pcs:
                y = f61c.apply_fused_piece(st, pc, slot, frac)
                if y is not None:
                    return pc, y
        cf_k = self.fg.canon(k)[0]
        dt, rt = self.fg.top_node[cf_k]
        if slot >= rt:
            pc = ("ray", rt, dt)
            cache[k] = f61c.insert_coalesce_fused(st, cache.get(k, []), pc)[0]
            return pc, (slot + dt, frac)
        if slot == 0:
            az, pz = self.fg.z_node[cf_k]
            rq = max(0, -pz)
            if az <= rq and (rq == 0 or (frac != 0 and st.first_sym[frac] == 0 and st.first_cnt[frac] >= rq)):
                pc = ("zero_ray", rq, az)
                y = f61c.apply_fused_piece(st, pc, 0, frac)
                cache[k] = f61c.insert_coalesce_fused(st, cache.get(k, []), pc)[0]
                return pc, y
        inv = k < 0
        e = self.words[abs(k)]
        t = e[0]
        if t in ("id", "X", "raise0"):
            return super(h4mod.SymbolicCombSolver, self)._eval_core(k, slot, frac, cache, stats)
        if t == "lift":
            if slot == 0:
                return ("zero_ray", 0, 0), (0, frac)
            ch = -e[1] if inv else e[1]
            pu, yu = (
                self._eval_flat_ops_cat(ch, slot - 1, frac, cache, stats)
                if self._in_analysis
                else self._eval_core(ch, slot - 1, frac, cache, stats)
            )
            return self._lift_piece(pu, 1), (yu[0] + 1, yu[1])
        if t == "bridge":
            u, b = e[1], e[2]
            if not inv:
                if b:
                    p1 = f61c.piece_fused_X0_pow(st, slot, frac, 1)
                    y1 = f61c.apply_fused_piece(st, p1, slot, frac)
                    p2, y2 = (
                        self._eval_flat_ops_cat(u, y1[0], y1[1], cache, stats)
                        if self._in_analysis
                        else self._eval_core(u, y1[0], y1[1], cache, stats)
                    )
                    return f61c.comp_fused_pieces(st, p1, p2), y2
                else:
                    if slot == 0:
                        p1, y1 = ("zero_ray", 0, 0), (0, frac)
                    else:
                        pu, yu = (
                            self._eval_flat_ops_cat(u, slot - 1, frac, cache, stats)
                            if self._in_analysis
                            else self._eval_core(u, slot - 1, frac, cache, stats)
                        )
                        p1, y1 = self._lift_piece(pu, 1), (yu[0] + 1, yu[1])
                    p2 = f61c.piece_fused_X0_pow(st, y1[0], y1[1], 1)
                    y2 = f61c.apply_fused_piece(st, p2, y1[0], y1[1])
                    return f61c.comp_fused_pieces(st, p1, p2), y2
            else:
                if b:
                    p1, y1 = (
                        self._eval_flat_ops_cat(-u, slot, frac, cache, stats)
                        if self._in_analysis
                        else self._eval_core(-u, slot, frac, cache, stats)
                    )
                    p2 = f61c.piece_fused_x0_pow(st, y1[0], y1[1], 1)
                    y2 = f61c.apply_fused_piece(st, p2, y1[0], y1[1])
                    return f61c.comp_fused_pieces(st, p1, p2), y2
                else:
                    p1 = f61c.piece_fused_x0_pow(st, slot, frac, 1)
                    y1 = f61c.apply_fused_piece(st, p1, slot, frac)
                    if y1[0] == 0:
                        p2, y2 = ("zero_ray", 0, 0), y1
                    else:
                        pu, yu = (
                            self._eval_flat_ops_cat(-u, y1[0] - 1, y1[1], cache, stats)
                            if self._in_analysis
                            else self._eval_core(-u, y1[0] - 1, y1[1], cache, stats)
                        )
                        p2, y2 = self._lift_piece(pu, 1), (yu[0] + 1, yu[1])
                    return f61c.comp_fused_pieces(st, p1, p2), y2
        # Cat: Zero-Diamond + Bounded-Chain (`ops_u + ops_v >= 64`) caching
        u, v = (-e[2], -e[1]) if inv else (e[1], e[2])
        o0 = stats[0]
        pu, y1 = (
            self._eval_flat_ops_cat(u, slot, frac, cache, stats)
            if self._in_analysis
            else self._eval_core(u, slot, frac, cache, stats)
        )
        ops_u = stats[0] - o0
        o1 = stats[0]
        pv, y2 = (
            self._eval_flat_ops_cat(v, y1[0], y1[1], cache, stats)
            if self._in_analysis
            else self._eval_core(v, y1[0], y1[1], cache, stats)
        )
        ops_v = stats[0] - o1
        pc = f61c.comp_fused_pieces(st, pu, pv)
        max_ch = max(self._piece_len(pu), self._piece_len(pv))
        cur_pl = self._piece_len(pc)
        if (
            len(cache.get(k, ())) < 8
            or pc[0] in ("ray", "zero_ray")
            or (ops_u >= 6 and ops_v >= 6)
            or (ops_u + ops_v >= 28)
            or (max_ch >= 4 and cur_pl < max_ch and cur_pl <= 12)
        ):
            cache[k] = f61c.insert_coalesce_fused(st, cache.get(k, []), pc)[0]
        return pc, y2

    def _eval_core(
        self, k: int, slot: int, frac: int, cache: Dict[int, List[Any]], stats: List[int]
    ) -> Tuple[Any, Tuple[int, int]]:
        self._check_budget()
        if self._in_analysis or k == 0:
            return self._eval_flat_ops_cat(k, slot, frac, cache, stats)
        st, fg = self.st, self.fg
        stats[0] += 1
        cf = fg.canon(k)[0]
        if cf == 0:
            self.h6_fg_id_hits += 1
            return ("ray", 0, 0), (slot, frac)
        pcs = cache.get(k)
        if pcs is not None:
            for pc in pcs:
                y = f61c.apply_fused_piece(st, pc, slot, frac)
                if y is not None:
                    return pc, y
        d_top, r_top = fg.top_node[cf]
        if slot >= r_top:
            pc = ("ray", r_top, d_top)
            cache[k] = f61c.insert_coalesce_fused(st, cache.get(k, []), pc)[0]
            return pc, (slot + d_top, frac)
        if slot == 0:
            a_z, p_z = fg.z_node[cf]
            rq = max(0, -p_z)
            if a_z <= rq and (rq == 0 or (frac != 0 and st.first_sym[frac] == 0 and st.first_cnt[frac] >= rq)):
                pc = ("zero_ray", rq, a_z)
                y = f61c.apply_fused_piece(st, pc, 0, frac)
                cache[k] = f61c.insert_coalesce_fused(st, cache.get(k, []), pc)[0]
                return pc, y
        e = self.words[abs(k)]
        if e[0] == "lift":
            if slot == 0:
                return ("zero_ray", 0, 0), (0, frac)
            ch = -e[1] if k < 0 else e[1]
            pu, yu = self._eval_core(ch, slot - 1, frac, cache, stats)
            return self._lift_piece(pu, 1), (yu[0] + 1, yu[1])
        # Weapon A1: High-power ConjPow (power >= 4) FIRST
        pdesc = self._get_conj_pow_desc(k)
        if pdesc is not None and pdesc.power >= 4:
            o0 = stats[0]
            pcL, (s1, f1) = self._eval_chain(pdesc.L_facs, slot, frac, cache, stats)
            pcPow, (s2, f2) = self._eval_power_comb_orbit(pdesc.base_g, pdesc.power, s1, f1, cache, stats)
            pcR, y = self._eval_chain(pdesc.R_facs, s2, f2, cache, stats)
            pc = f61c.comp_fused_pieces(st, f61c.comp_fused_pieces(st, pcL, pcPow), pcR)
            self.conj_pow_jumps += 1
            if pc[0] in ("ray", "zero_ray") or (stats[0] - o0) > 48:
                cache[k] = f61c.insert_coalesce_fused(st, cache.get(k, []), pc)[0]
            return pc, y
        # Weapon B: Zero-bloat periodic run / short rope (`fg_eff_cost <= 24`)
        if self.fg_eff_cost(cf) <= 24 and e[0] == "cat":
            return self._eval_fg_rope(cf, slot, frac, stats)
        # Weapon C: Multi-Slot DAG-Backed BandFormH8 (lifts `fg.cost <= 48` cliff!)
        bf = self._get_band_form(k, cache, stats)
        if bf is not None and bf.C is not None:
            rl_w = getattr(bf, "rl_wid", 0)
            rr_w = getattr(bf, "rr_wid", 0)
            ok_l = (bf.R_L[0] == 0) or (fg.length[bf.R_L[0]] <= 1024 and (self.fg_eff_cost(bf.R_L[0]) <= 64 or rl_w != 0))
            ok_r = (bf.R_R[0] == 0) or (fg.length[bf.R_R[0]] <= 1024 and (self.fg_eff_cost(bf.R_R[0]) <= 64 or rr_w != 0))
            if ok_l and ok_r:
                o0 = stats[0]
                pc1, (s1, f1) = self._eval_res(bf.R_L[0], rl_w, slot, frac, cache, stats)
                pc2, (s2, f2) = self._eval_band_node(bf.C, s1, f1, cache, stats)
                pc3, y = self._eval_res(bf.R_R[0], rr_w, s2, f2, cache, stats)
                pc = f61c.comp_fused_pieces(st, f61c.comp_fused_pieces(st, pc1, pc2), pc3)
                if pc[0] in ("ray", "zero_ray") or ((stats[0] - o0) >= 64 and len(cache.get(k, ())) < 12):
                    cache[k] = f61c.insert_coalesce_fused(st, cache.get(k, []), pc)[0]
                return pc, y
        # Weapon A2: Small-power ConjPow (power == 2..3) AFTER BandForm without cache bloat
        if pdesc is not None:
            pcL, (s1, f1) = self._eval_chain(pdesc.L_facs, slot, frac, cache, stats)
            pcPow, (s2, f2) = self._eval_power_comb_orbit(pdesc.base_g, pdesc.power, s1, f1, cache, stats)
            pcR, y = self._eval_chain(pdesc.R_facs, s2, f2, cache, stats)
            return f61c.comp_fused_pieces(st, f61c.comp_fused_pieces(st, pcL, pcPow), pcR), y
        stats[0] -= 1
        return self._eval_flat_ops_cat(k, slot, frac, cache, stats)

    def _traverse_band_nt(
        self,
        node: BandNodeH8,
        base_shift: int,
        cur_f: int,
        rem: int,
        a_pre: int,
        req_pre: int,
        a_post: int,
        req_post: int,
        cache: Dict[int, List[Any]],
        stats: List[int],
    ) -> Tuple[int, Any, int, int, int, bool]:
        """Soundness-fixed non-trivial unit-band traversal (cures the 69E1/69G3/70I1
        `TC_S1Grow(k=16)` step-1198 invertibility bug caught by Track 71D1!):
          1. Full two-sided interval disjointness (`o_lo < act_hi and o_hi > act_lo`)
             for `len(active) == 1` child isolation (a unit-band homeomorphism maps
             `[act_lo, act_hi)` onto itself and can push `z` either up or down!).
          2. Two-sided boundary exit (`z1 < l_abs or z1 >= r_abs`).
          3. Index-based self-skip (`idx_o == idx_act`) instead of object identity."""
        st = self.st
        net_dz = -(a_pre + a_post)
        z_start = self._z_count(cur_f)
        rel_z_in = z_start - base_shift
        l_abs = base_shift + node.z_lo
        r_abs = base_shift + node.z_hi
        tkey = (node.nid, rel_z_in, a_pre, a_post)
        if rel_z_in >= 0:
            entries = self._trav_cache.get(tkey)
            if entries is not None:
                loc_f = self._shift_z(cur_f, base_shift) if base_shift > 0 else cur_f
                for t_c, mzi_r, mzm_r, pc_rel in entries:
                    if t_c <= rem and (mzi_r + base_shift) >= req_pre and (mzm_r + base_shift) >= req_post:
                        y = f61c.apply_fused_piece(st, pc_rel, 0, loc_f)
                        if y is not None and y[0] == 0:
                            new_f = self._prepend_zeros_rope(y[1], base_shift) if base_shift > 0 else y[1]
                            pc_glob = self._shift_piece_pos_fast(pc_rel, base_shift) if base_shift > 0 else pc_rel
                            self.h6_band_trav_hits += 1
                            self.h6_band_steps_skipped += (t_c - 1)
                            return t_c, pc_glob, new_f, mzi_r + base_shift, mzm_r + base_shift, True

        steps_used = 0
        pc_acc: Any = ("ray", 0, 0)
        f_now = cur_f
        min_zi = 10**18
        min_zm = 10**18
        exited = False
        is_leaf = node.kind in ("base", "conj")

        while steps_used < rem:
            self._check_budget()
            z_now = self._z_count(f_now)
            z1 = z_now - a_pre
            if z1 < l_abs or z1 >= r_abs:
                exited = True
                break
            if z_now < req_pre:
                break
            if not is_leaf:
                active = []
                for idx_c, (c, ch) in enumerate(node.children):
                    lo = base_shift + c + ch.z_lo
                    hi = base_shift + c + ch.z_hi
                    if lo <= z1 < hi:
                        active.append((idx_c, base_shift + c, ch))
                if len(active) == 0:
                    if net_dz > 0:
                        cands = [base_shift + c + ch.z_lo for c, ch in node.children if base_shift + c + ch.z_lo > z1]
                        z1_stop = min(cands) if cands else r_abs
                        t_gap = min(rem - steps_used, (z1_stop - 1 - z1) // net_dz + 1) if z1 >= req_post else 0
                    else:
                        cands = [base_shift + c + ch.z_hi for c, ch in node.children if base_shift + c + ch.z_hi <= z1]
                        z1_stop = max(cands) if cands else l_abs
                        z_floor = max(req_pre, req_post + a_pre, z1_stop + a_pre)
                        t_gap = min(rem - steps_used, (z_now - z_floor) // (-net_dz) + 1) if z_now >= z_floor else 0
                    if t_gap >= 1:
                        dz_tot = t_gap * net_dz
                        p_in = st.concat(st.mk_run(0, z_now), st.mk_run(1, 1)) if z_now > 0 else st.mk_run(1, 1)
                        z_out = z_now + dz_tot
                        p_out = st.concat(st.mk_run(0, z_out), st.mk_run(1, 1)) if z_out > 0 else st.mk_run(1, 1)
                        pc_g = f61c.normalize_fused_piece(st, ("cell", 0, p_in, 0, p_out))
                        pc_acc = f61c.comp_fused_pieces(st, pc_acc, pc_g)
                        z_last = z_now + (t_gap - 1) * net_dz
                        min_zi = min(min_zi, z_now, z_last)
                        min_zm = min(min_zm, z1, z_last - a_pre)
                        f_now = self._shift_z(f_now, -dz_tot)
                        steps_used += t_gap
                        if t_gap >= 2:
                            self.slp_gap_skips += 1
                            self.h6_band_steps_skipped += (t_gap - 1)
                        continue
                    break
                elif len(active) == 1:
                    idx_act, c_act, ch_act = active[0]
                    act_lo = c_act + ch_act.z_lo
                    act_hi = c_act + ch_act.z_hi
                    isolated = True
                    for idx_o, (c_o, ch_o) in enumerate(node.children):
                        if idx_o == idx_act:
                            continue
                        o_lo = base_shift + c_o + ch_o.z_lo
                        o_hi = base_shift + c_o + ch_o.z_hi
                        if o_lo < act_hi and o_hi > act_lo:
                            isolated = False
                            break
                    if isolated:
                        t_sub, pc_sub, f_sub, mzi_s, mzm_s, _ = self._traverse_band_nt(
                            ch_act, c_act, f_now, rem - steps_used, a_pre, req_pre, a_post, req_post, cache, stats
                        )
                        if t_sub == 0:
                            break
                        pc_acc = f61c.comp_fused_pieces(st, pc_acc, pc_sub)
                        f_now = f_sub
                        min_zi = min(min_zi, mzi_s)
                        min_zm = min(min_zm, mzm_s)
                        steps_used += t_sub
                        continue
            f1 = self._shift_z(f_now, a_pre)
            pc_c, f_mid = self._eval_band_unit_shifted(node, base_shift, f1, cache, stats)
            z_mid = self._z_count(f_mid)
            if z_mid < req_post:
                break
            f_nxt = self._shift_z(f_mid, a_post)
            pc_1 = pc_c
            if a_pre != 0 or req_pre != 0:
                pc_1 = f61c.comp_fused_pieces(st, ("zero_ray", req_pre, a_pre), pc_1)
            if a_post != 0 or req_post != 0:
                pc_1 = f61c.comp_fused_pieces(st, pc_1, ("zero_ray", req_post, a_post))
            pc_acc = f61c.comp_fused_pieces(st, pc_acc, pc_1)
            min_zi = min(min_zi, z_now)
            min_zm = min(min_zm, z_mid)
            f_now = f_nxt
            steps_used += 1

        if not exited and steps_used == rem:
            z1_end = self._z_count(f_now) - a_pre
            if z1_end < l_abs or z1_end >= r_abs:
                exited = True
        if exited and steps_used >= 2 and rel_z_in >= 0 and not is_leaf:
            if pc_acc[0] == "cell" and pc_acc[1] == 0 and pc_acc[3] == 0:
                p1, p2 = pc_acc[2], pc_acc[4]
                if self._z_count(p1) >= base_shift and self._z_count(p2) >= base_shift:
                    p1_r = st.suffix(p1, base_shift) if base_shift > 0 else p1
                    p2_r = st.suffix(p2, base_shift) if base_shift > 0 else p2
                    pc_rel = f61c.normalize_fused_piece(st, ("cell", 0, p1_r, 0, p2_r))
                    lst = self._trav_cache.setdefault(tkey, [])
                    if len(lst) < 24:
                        lst.append((steps_used, min_zi - base_shift, min_zm - base_shift, pc_rel))
        return steps_used, pc_acc, f_now, min_zi, min_zm, exited

    def max_h8_width(self) -> Tuple[int, int, int, int]:
        return self.max_h7_width()


# ---------------------------------------------------------------------------
# 4. Highway8DualViewNet: Lockstep P0_R1 || M0 with O(1) PotBandOK & Dovetailing
# ---------------------------------------------------------------------------

_AUX_POL = {"L": "+-", "A": "-+", "P": "--", "N": "++", "+": "", "-": "", "H": "-", "K": "+"}


def _is_pos_principal(t: str) -> bool:
    return t in ("L", "P", "+", "H")


class Highway8DualViewNet:
    """Bit-exact interaction net (`general.py` / `70I1` parity) supporting 5 modes:
      - `H7_M0`:      Hybrid H7 baseline, unclamped M0
      - `H7_P0R1`:    Hybrid H7 baseline, P0_R1 clamped
      - `H8_M0`:      Highway #8 Multi-Slot + Lifted `cost<=48`, unclamped M0
      - `H8_P0R1`:    Highway #8 Multi-Slot + Lifted `cost<=48`, P0_R1 clamped
      - `H8_DualView`:Highway #8 Width-&-Budget-Dovetailed Dual-View (`P0_R1 || M0`)!
    """

    def __init__(
        self,
        term: Any,
        sched: str = "se_dpn",
        mode: str = "H8_DualView",
        time_cap_s: float = 15.0,
        op_cap: int = 500_000,
    ):
        assert mode in ("H7_M0", "H7_P0R1", "H8_M0", "H8_P0R1", "H8_DualView")
        self.mode = mode
        self.sched = sched
        self.is_dual = (mode == "H8_DualView")
        self.use_p0r1 = mode in ("H7_P0R1", "H8_P0R1", "H8_DualView")
        self.use_h8 = mode.startswith("H8_")

        self.words: List[Any] = [("id",), ("X",)]
        self.band_desc: List[Tuple[int, int]] = [(0, 0), (2, -1)]
        self._shift_memo: Dict[int, int] = {0: 0, 1: -1}
        self._lift_memo: Dict[int, int] = {}
        self._cat_memo: Dict[Tuple[int, int], int] = {}

        self.nodes: Dict[int, Tuple[str, int, int, int]] = {}  # nid -> (tag, orig, w_cl, w_raw)
        self.mate: Dict[Tuple[int, int], Tuple[Tuple[int, int], int, int]] = {}  # (i,p) -> ((j,q), w_cl, w_raw)
        self.todo: deque = deque()
        self.nid: int = 0
        self.phi_nodes: Dict[int, List[int]] = {}
        self.d_max: int = 0
        self.pot_ready: bool = False
        self.pot_checks: int = 0
        self.pot_violations: int = 0
        self.p0_collapses: int = 0
        self.r1_collapses: int = 0
        self.steps: int = 0
        self.pn_steps: int = 0
        self.comm_hits: int = 0
        self.pn_hash: int = 0xcbf29ce484222325
        # PR #10 exact causal birth-slot screen differential oracle & `unresolved` telemetry!
        self.screen_states: Dict[int, Tuple[Optional[int], Tuple[Tuple[int, int, int], ...]]] = {}
        self.screen_counts: Dict[str, int] = {"passive": 0, "distinct": 0, "no-pair": 0, "unresolved": 0}
        self.screen_violations: int = 0
        self.unresolved_max_1q: int = 0
        self.unresolved_ops: int = 0

        # Compile closed De Bruijn AST with exact `colors.Net.compile` order
        self._compile(term)
        for nid_k, (tag_k, *_) in self.nodes.items():
            if tag_k == "N":
                self.screen_states[nid_k] = (None, ())
        self.pot_ready = True

        # Instantiate solver engine(s)
        if self.use_h8:
            self.eng_cl: Any = Highway8Solver(self.words, time_cap_s=time_cap_s, op_cap=op_cap)
            self.eng_raw: Optional[Any] = (
                Highway8Solver(self.words, time_cap_s=time_cap_s, op_cap=op_cap) if self.is_dual else None
            )
        else:
            self.eng_cl = h7mod.HybridH7Solver(self.words, time_cap_s=time_cap_s, op_cap=op_cap)
            self.eng_raw = None

        # Dual-View sticky scheduler state
        self.prefer_raw: bool = False
        self.dv_cl_wins: int = 0
        self.dv_raw_wins: int = 0
        self.dv_switches: int = 0
        self.dv_dovetail_rounds: int = 0

    # ---- Exact O(1) Band Descriptor & PotBandOK Audit ----

    def _sync_band_desc(self) -> None:
        words = self.words
        bd = self.band_desc
        for idx in range(len(bd), len(words)):
            e = words[idx]
            t = e[0]
            if t == "id":
                bd.append((0, 0))
            elif t == "X":
                bd.append((2, -1))
            elif t == "raise0":
                m = e[1]
                bd.append((1 if m > 0 else 0, m))
            elif t == "lift":
                r, d = self._band_of(e[1])
                bd.append((0, 0) if (r == 0 and d == 0) else (r + 1, d))
            elif t == "cat":
                r1, d1 = self._band_of(e[1])
                r2, d2 = self._band_of(e[2])
                bd.append((max(r1, r2 - d1), d1 + d2))
            else:
                bd.append((0, 0))

    def _band_of(self, k: int) -> Tuple[int, int]:
        if k == 0:
            return (0, 0)
        ak = abs(k)
        if ak >= len(self.band_desc):
            self._sync_band_desc()
        r, d = self.band_desc[ak]
        return (r, d) if k > 0 else (r + d, -d)

    def _phi_of(self, end: Tuple[int, int]) -> int:
        i, p = end
        if i == -1:
            return 0
        return self.phi_nodes[i][p]

    def _is_free_end(self, end: Tuple[int, int]) -> bool:
        i, p = end
        if i < 0:
            return False
        t = self.nodes[i][0]
        return (t == "A" and p in (0, 1)) or (t == "L" and p == 2)

    def _verify_pot_band(self, pa: int, pb: int, w: int) -> None:
        r, d = self._band_of(w)
        self.pot_checks += 1
        ok = (0 <= pa <= self.d_max) and (0 <= pb <= self.d_max) and (d == pb - pa) and (r <= pa + 1)
        if not ok:
            self.pot_violations += 1

    # ---- Wire DAG Constructors ----

    def _make(self, tup: Any) -> int:
        self._sync_band_desc()
        wid = len(self.words)
        self.words.append(tup)
        self._sync_band_desc()
        return wid

    def shift(self, m: int) -> int:
        if m == 0:
            return 0
        hit = self._shift_memo.get(m)
        if hit is not None:
            return hit
        w = self._make(("raise0", m))
        self._shift_memo[m] = w
        return w

    def lift(self, w: int) -> int:
        if w == 0:
            return 0
        aw = abs(w)
        hit = self._lift_memo.get(aw)
        if hit is None:
            hit = self._make(("lift", aw))
            self._lift_memo[aw] = hit
        return hit if w > 0 else -hit

    def cat(self, a: int, b: int) -> int:
        if a == 0:
            return b
        if b == 0:
            return a
        if a == -b:
            return 0
        key = (a, b)
        hit = self._cat_memo.get(key)
        if hit is not None:
            return hit
        inv = self._cat_memo.get((-b, -a))
        if inv is not None:
            return -inv
        w = self._make(("cat", a, b))
        self._cat_memo[key] = w
        return w

    def _apply_p0_r1(self, fe_a: bool, pa: int, fe_b: bool, pb: int, w: int) -> int:
        if fe_a and pa == 0:
            wn = self.shift(pb)
            if wn != w:
                self.p0_collapses += 1
            return wn
        if fe_b and pb == 0:
            wn = -self.shift(pa)
            if wn != w:
                self.p0_collapses += 1
            return wn
        if fe_a:
            rw, dw = self._band_of(w)
            if rw <= 1:
                wn = self.shift(dw)
                if wn != w:
                    self.r1_collapses += 1
                return wn
        if fe_b:
            rw, dw = self._band_of(-w)
            if rw <= 1:
                wn = -self.shift(dw)
                if wn != w:
                    self.r1_collapses += 1
                return wn
        return w

    # ---- Graph & Bit-Exact Compile (`colors.Net.compile`) ----

    def _new_node(self, t: str, o: Optional[int], w_cl: int, w_raw: int, phi: Tuple[int, int, int]) -> int:
        i = self.nid
        self.nid += 1
        orig = o if o is not None else (i if t in ("P", "N") else -1)
        self.nodes[i] = (t, orig, w_cl, w_raw)
        self.phi_nodes[i] = [phi[0], phi[1], phi[2]]
        m = max(phi)
        if m > self.d_max:
            self.d_max = m
        return i

    def _link_raw(self, a: Tuple[int, int], b: Tuple[int, int], w_cl: int, w_raw: int) -> None:
        if a == b:
            return
        self.mate[a] = (b, w_cl, w_raw)
        self.mate[b] = (a, -w_cl, -w_raw)
        if a[1] == 0 and b[1] == 0 and a[0] >= 0 and b[0] >= 0:
            i, j = a[0], b[0]
            if not _is_pos_principal(self.nodes[i][0]):
                i, j = j, i
            self.todo.append((i, j))

    def _link_with_mode(self, a: Tuple[int, int], b: Tuple[int, int], w_cl: int, w_raw: int) -> None:
        if a == b:
            return
        if self.pot_ready:
            pa = self._phi_of(a)
            pb = self._phi_of(b)
            self._verify_pot_band(pa, pb, w_cl)
            if self.is_dual:
                self._verify_pot_band(pa, pb, w_raw)
            if self.use_p0r1 and w_cl != 0:
                fe_a = self._is_free_end(a)
                fe_b = self._is_free_end(b)
                if fe_a or fe_b:
                    w_cl = self._apply_p0_r1(fe_a, pa, fe_b, pb, w_cl)
                    self._verify_pot_band(pa, pb, w_cl)
        self._link_raw(a, b, w_cl, w_raw)

    def _splice(self, arcs: List[Tuple[Tuple[int, int], Tuple[int, int], int, int]], compile_mode: bool = False) -> None:
        adj: Dict[Tuple[int, int], List[Tuple[Tuple[int, int], int, int]]] = {}
        real_keys: List[Tuple[int, int]] = []
        for a, b, wc, wr in arcs:
            if not compile_mode and a[0] >= -1 and b[0] >= -1:
                self._link_with_mode(a, b, wc, wr)
                continue
            if a not in adj and a[0] >= -1:
                real_keys.append(a)
            if b not in adj and b[0] >= -1:
                real_keys.append(b)
            adj.setdefault(a, []).append((b, wc, wr))
            adj.setdefault(b, []).append((a, -wc, -wr))
        for a in real_keys:
            if a in self.mate:
                continue
            prev = a
            cur, wc, wr = adj[a][0]
            while cur[0] < -1:
                nb = adj[cur]
                dest, vc, vr = nb[1] if nb[0][0] == prev else nb[0]
                prev, cur = cur, dest
                wc = self.cat(wc, vc)
                if self.is_dual:
                    wr = self.cat(wr, vr)
            self._link_with_mode(a, cur, wc, wr)

    def _compile(self, term: Any) -> None:
        arcs: List[Tuple[Tuple[int, int], Tuple[int, int], int, int]] = []
        fresh = [-2]

        def go(t: Any, depth: int) -> Tuple[Tuple[int, int], Dict[int, Tuple[Tuple[int, int], int]]]:
            if isinstance(t, int):
                f = fresh[0]
                fresh[0] -= 1
                return (f, 0), {t: ((f, 0), 0)}
            is_lam = (len(t) == 1) or (t[0] == "lam")
            if is_lam:
                body_ast = t[0] if len(t) == 1 else t[1]
                body, vs = go(body_ast, depth + 1)
                i = self._new_node("L", None, 0, 0, (depth, depth + 1, depth + 1))
                arcs.append(((i, 2), body, 0, 0))
                if 0 in vs:
                    port, k = vs.pop(0)
                else:
                    e = self._new_node("-", None, 0, 0, (depth + 1, 0, 0))
                    port, k = (e, 0), 0
                sh = self.shift(k)
                arcs.append(((i, 1), port, sh, sh))
                return (i, 0), {j - 1: (p, h + 1) for j, (p, h) in vs.items()}
            fn_ast, arg_ast = (t[0], t[1]) if len(t) == 2 else (t[1], t[2])
            fn_p, vf = go(fn_ast, depth)
            arg_p, va = go(arg_ast, depth)
            i = self._new_node("A", None, 0, 0, (depth, depth, depth))
            arcs.append(((i, 0), fn_p, 0, 0))
            arcs.append(((i, 1), arg_p, 0, 0))
            vs: Dict[int, Tuple[Tuple[int, int], int]] = {}
            for k, q in vf.items():
                if k not in va:
                    vs[k] = q
            for j, (p, k) in va.items():
                if j in vf:
                    q, h = vf[j]
                    sj = self.shift(j)
                    d = self._new_node("N", None, sj, sj, (depth, depth, depth))
                    sh = self.shift(h)
                    sk = self.shift(k)
                    arcs.append(((d, 1), q, sh, sh))
                    arcs.append(((d, 2), p, sk, sk))
                    vs[j] = ((d, 0), 0)
                else:
                    vs[j] = (p, k)
            return (i, 2), vs

        root, fv = go(term, 0)
        assert not fv, f"Open De Bruijn term: free vars {fv}"
        d = self._new_node("K", None, 0, 0, (0, 0, 0))
        arcs.append(((-1, 0), (d, 1), 0, 0))
        arcs.append(((d, 0), root, 0, 0))
        self._splice(arcs, compile_mode=True)

    # ---- Scheduler (100% bit-exact parity with `h5mod` & `h7_p0r1_siege.rs`) ----

    def _select_redex(self) -> Tuple[int, int]:
        if self.sched == "fifo":
            return self.todo.popleft()
        if self.sched == "lifo":
            return self.todo.pop()
        if self.sched == "outer":
            bi = 0
            bv = 10**18
            for idx, (i, j) in enumerate(self.todo):
                v = i if i < j else j
                if v < bv:
                    bv = v
                    bi = idx
            if bi > 0:
                self.todo.rotate(-bi)
                pair = self.todo.popleft()
                self.todo.rotate(bi)
                return pair
            return self.todo.popleft()
        # se_dpn: exact 6-tier priority matching Rust `pop_next_redex` and Python `move_selected_to_front_ext`!
        bi = 0
        bt = 255
        for idx, (i, j) in enumerate(self.todo):
            a = self.nodes[i][0]
            b = self.nodes[j][0]
            if a == "+" or b == "-" or (a == "H" and b == "K"):
                t = 0
            elif a == "L" and b == "A":
                t = 1
            elif a == "H" or b == "K":
                t = 2
            elif a == "P" and b == "A":
                t = 3
            elif a == "L" and b == "N":
                t = 4
            else:
                t = 5
            if t < bt:
                bt = t
                bi = idx
                if t == 0:
                    break
        if bi > 0:
            self.todo.rotate(-bi)
            pair = self.todo.popleft()
            self.todo.rotate(bi)
            return pair
        return self.todo.popleft()

    # ---- Exact Width-&-Budget-Dovetailed Dual-View PN Sign Query ----

    def _eval_pn_sign(self, g_cl: int, g_raw: int) -> Tuple[int, int]:
        if not self.is_dual:
            sgn, _, ops, _ = self.eng_cl.eval_topsign_online(g_cl)
            return sgn, ops

        eng_cl = self.eng_cl
        eng_raw = self.eng_raw
        assert eng_raw is not None

        # 1. O(1) exact `fg.canon == 0` shortcut on BOTH views!
        if eng_cl.fg.canon(g_cl)[0] == 0:
            self.dv_cl_wins += 1
            return 0, 1
        if eng_raw.fg.canon(g_raw)[0] == 0:
            self.dv_raw_wins += 1
            return 0, 1

        # 2. Live width snapshot across ALL caches in both views
        w_cl = eng_cl.max_h8_width()[0]
        w_raw = eng_raw.max_h8_width()[0]

        # Width-triggered sticky probing (prevents Class I from building W=161..463 on P0_R1!)
        if (not self.prefer_raw) and w_cl >= 8 and w_cl > w_raw + 2:
            try:
                sgn, ops, _ = eng_raw.eval_topsign_slice(g_raw, slice_ops=4096)
                if eng_raw.max_h8_width()[0] < w_cl:
                    self.prefer_raw = True
                    self.dv_switches += 1
                self.dv_raw_wins += 1
                return sgn, ops
            except H8SliceExceeded:
                pass
        elif self.prefer_raw and w_raw >= 8 and w_raw > w_cl + 2:
            try:
                sgn, ops, _ = eng_cl.eval_topsign_slice(g_cl, slice_ops=4096)
                if eng_cl.max_h8_width()[0] < w_raw:
                    self.prefer_raw = False
                    self.dv_switches += 1
                self.dv_cl_wins += 1
                return sgn, ops
            except H8SliceExceeded:
                pass

        # 3. Geometric op-budget dovetailing (ALWAYS prioritize lower-width view if gap >= 4!)
        gap_favors_raw = w_cl >= w_raw + 4
        gap_favors_cl = w_raw >= w_cl + 4
        if gap_favors_raw:
            first_is_raw = True
        elif gap_favors_cl:
            first_is_raw = False
        else:
            first_is_raw = self.prefer_raw
        pri_w = w_raw if first_is_raw else w_cl
        sl = 4096 if ((gap_favors_raw or gap_favors_cl) and pri_w < 16) else (256 if pri_w < 8 else 128)
        tot_ops = 0
        for rnd in range(16):
            order = (True, False) if first_is_raw else (False, True)
            for use_raw in order:
                if rnd > 0 or use_raw != first_is_raw:
                    self.dv_dovetail_rounds += 1
                eng = eng_raw if use_raw else eng_cl
                gw = g_raw if use_raw else g_cl
                try:
                    sgn, ops, _ = eng.eval_topsign_slice(gw, slice_ops=sl)
                    tot_ops += ops
                    if use_raw:
                        self.dv_raw_wins += 1
                        if not self.prefer_raw and eng_raw.max_h8_width()[0] + 2 < eng_cl.max_h8_width()[0]:
                            self.prefer_raw = True
                            self.dv_switches += 1
                    else:
                        self.dv_cl_wins += 1
                        if self.prefer_raw and eng_cl.max_h8_width()[0] + 2 < eng_raw.max_h8_width()[0]:
                            self.prefer_raw = False
                            self.dv_switches += 1
                    return sgn, tot_ops
                except H8SliceExceeded:
                    tot_ops += sl
                    continue
            sl *= 3
        eng = eng_raw if first_is_raw else eng_cl
        gw = g_raw if first_is_raw else g_cl
        sgn, ops, _ = eng.eval_topsign_slice(gw, slice_ops=-1)
        return sgn, tot_ops + ops

    @staticmethod
    def _screen_classify(
        p: Tuple[Optional[int], Tuple[Tuple[int, int, int], ...]],
        q: Tuple[Optional[int], Tuple[Tuple[int, int, int], ...]],
    ) -> str:
        if q[0] is None:
            return "passive"
        if p[0] != q[0]:
            return "distinct"
        a, b = p[1], q[1]
        k = 0
        lim = min(len(a), len(b))
        while k < lim and a[k] == b[k]:
            k += 1
        slots = {(birth, r) for _, birth, r in a[k:]}
        for _, birth, r in b[k:]:
            if (birth, 1 - r) in slots:
                return "unresolved"
        return "no-pair"

    @staticmethod
    def _screen_move(
        x: Tuple[Optional[int], Tuple[Tuple[int, int, int], ...]],
        step_idx: int,
        mark: bool = False,
        other: Optional[Tuple[Optional[int], Tuple[Tuple[int, int, int], ...]]] = None,
        slot: int = 0,
    ) -> Tuple[Optional[int], Tuple[Tuple[int, int, int], ...]]:
        birth, recs = x
        if mark and birth is None:
            birth = step_idx
        if other is not None and other[0] is not None and birth is not None:
            recs = recs + ((step_idx, other[0], slot),)
        return (birth, recs)

    # ---- Exact Lockstep Net Step (bit-exact with `general.py` & `70I1`) ----

    def step_online(self) -> Tuple[str, Optional[int], int]:
        i, j = self._select_redex()
        a, o, wa, wa_r = self.nodes.pop(i)
        b, p, wb, wb_r = self.nodes.pop(j)
        sp = self.screen_states.pop(i, None)
        sq = self.screen_states.pop(j, None)
        phi_i = self.phi_nodes[i]
        phi_j = self.phi_nodes[j]
        _, w, w_r = self.mate.pop((i, 0))
        self.mate.pop((j, 0))

        sgn: Optional[int] = None
        qops = 0
        is_pn = (a == "P" and b == "N")
        is_la = (a == "L" and b == "A")
        if is_pn:
            self.pn_steps += 1
            g_cl = self.cat(self.cat(wa, w), -wb)
            g_raw = self.cat(self.cat(wa_r, w_r), -wb_r) if self.is_dual else g_cl
            sgn, qops = self._eval_pn_sign(g_cl, g_raw)
            if o != p and sgn == 0:
                raise AssertionError(f"SOUNDNESS BUG: oa!=ob ANN at step {self.steps}!")
            # PR #10 independent causal birth-slot screen differential check!
            if sp is not None and sq is not None:
                stag = self._screen_classify(sp, sq)
                self.screen_counts[stag] += 1
                if stag == "unresolved":
                    self.unresolved_ops += qops
                    if qops > self.unresolved_max_1q:
                        self.unresolved_max_1q = qops
                if (stag == "passive" and sgn != 1) or (stag == "no-pair" and sgn != 0) or (stag == "distinct" and sgn == 0):
                    self.screen_violations += 1
                    if self.use_h8:
                        raise AssertionError(f"PR10 SCREEN VIOLATION at step {self.steps}: tag={stag} sgn={sgn}!")
            self.pn_hash = vcr.fnv1a_pn(self.pn_hash, sgn)
            if sgn != 0:
                self.comm_hits += 1

        arcs: List[Tuple[Tuple[int, int], Tuple[int, int], int, int]] = []
        aux = lambda x, k: (-x - 2, k)
        for x, t in ((i, a), (j, b)):
            for k in range(1, len(_AUX_POL[t]) + 1):
                if (x, k) in self.mate:
                    (y, h), vc, vr = self.mate.pop((x, k))
                    self.mate.pop((y, h))
                    dst = aux(y, h) if (y == i or y == j) else (y, h)
                    arcs.append((aux(x, k), dst, vc, vr))

        l = [aux(i, 1), aux(i, 2)]
        r = [aux(j, 1), aux(j, 2)]

        if a == "+" or b == "-":
            if a == "+":
                ends, t_rem, end_phis = r, b, (phi_j[1], phi_j[2])
            else:
                ends, t_rem, end_phis = l, a, (phi_i[1], phi_i[2])
            for idx, pol in enumerate(_AUX_POL[t_rem]):
                nn = self._new_node(pol, None, 0, 0, (end_phis[idx], 0, 0))
                arcs.append((ends[idx], (nn, 0), 0, 0))
        elif (a, b) == ("L", "A") or (a, b) == ("H", "K") or (is_pn and sgn == 0):
            vc = self.cat(self.lift(w), 1) if is_la else w
            vr = (self.cat(self.lift(w_r), 1) if is_la else w_r) if self.is_dual else 0
            for t_idx in range(len(_AUX_POL[a])):
                arcs.append((l[t_idx], r[t_idx], vc, vr))
        elif (a, b) == ("L", "K"):
            p0 = phi_i[0]
            h = self._new_node("L", None, 0, 0, (p0, p0 + 1, p0 + 1))
            x = self._new_node("H", None, 0, 0, (p0 + 1, p0 + 1, 0))
            y = self._new_node("K", None, 0, 0, (p0 + 1, p0 + 1, 0))
            arcs.append(((h, 0), r[0], w, w_r))
            arcs.append((l[0], (x, 0), 0, 0))
            arcs.append((l[1], (y, 0), 0, 0))
            arcs.append(((x, 1), (h, 1), 0, 0))
            arcs.append(((y, 1), (h, 2), 0, 0))
        elif a == "H":
            h = self._new_node(b, p, wb, wb_r, (phi_j[0], phi_j[1], phi_j[2]))
            if sq is not None:
                self.screen_states[h] = sq
            arcs.append((l[0], (h, 0), w, w_r))
            for k_idx, pol in enumerate(_AUX_POL[b]):
                v = self._new_node("H" if pol == "+" else "K", None, 0, 0, (phi_j[k_idx + 1], phi_j[k_idx + 1], 0))
                arcs.append(((v, 0), r[k_idx], 0, 0))
                arcs.append(((h, k_idx + 1), (v, 1), 0, 0))
        elif (a, b) == ("P", "K"):
            h = self._new_node("K", None, 0, 0, (phi_i[1], phi_i[1], 0))
            g = self._new_node("K", None, 0, 0, (phi_i[2], phi_i[2], 0))
            v = self._new_node("P", o, wa, wa_r, (phi_i[0], phi_i[1], phi_i[2]))
            if sp is not None:
                self.screen_states[v] = sp
            arcs.append((l[0], (h, 0), 0, 0))
            arcs.append((l[1], (g, 0), 0, 0))
            arcs.append(((v, 0), r[0], w, w_r))
            arcs.append(((h, 1), (v, 1), 0, 0))
            arcs.append(((g, 1), (v, 2), 0, 0))
        elif is_pn:
            u = self.cat(wb, -w)
            v = self.cat(wa, w)
            ur = self.cat(wb_r, -w_r) if self.is_dual else 0
            vr = self.cat(wa_r, w_r) if self.is_dual else 0
            cs = [
                self._new_node("N", p, u, ur, (phi_i[0], phi_i[0], phi_i[0])),
                self._new_node("N", p, u, ur, (phi_i[0], phi_i[0], phi_i[0])),
            ]
            fs = [
                self._new_node("P", o, v, vr, (phi_j[0], phi_j[0], phi_j[0])),
                self._new_node("P", o, v, vr, (phi_j[0], phi_j[0], phi_j[0])),
            ]
            if sp is not None and sq is not None:
                for k_idx in range(2):
                    self.screen_states[cs[k_idx]] = self._screen_move(sq, self.steps, other=sp, slot=k_idx)
                    self.screen_states[fs[k_idx]] = self._screen_move(sp, self.steps, other=sq, slot=k_idx)
            for k_idx in range(2):
                arcs.append((l[k_idx], (cs[k_idx], 0), 0, 0))
                arcs.append(((fs[k_idx], 0), r[k_idx], 0, 0))
            for k_idx in range(2):
                for t_idx in range(2):
                    arcs.append(((cs[k_idx], t_idx + 1), (fs[t_idx], k_idx + 1), w, w_r))
        elif (a, b) == ("P", "A"):
            v = self.cat(wa, w)
            vr = self.cat(wa_r, w_r) if self.is_dual else 0
            cs = [
                self._new_node("A", None, 0, 0, (phi_j[0], phi_j[0], phi_j[0])),
                self._new_node("A", None, 0, 0, (phi_j[0], phi_j[0], phi_j[0])),
            ]
            fs = [
                self._new_node("N", o, v, vr, (phi_j[0], phi_j[0], phi_j[0])),
                self._new_node("P", o, v, vr, (phi_j[0], phi_j[0], phi_j[0])),
            ]
            if sp is not None:
                st_p = self._screen_move(sp, self.steps)
                self.screen_states[fs[0]] = st_p
                self.screen_states[fs[1]] = st_p
            for k_idx in range(2):
                arcs.append((l[k_idx], (cs[k_idx], 0), w, w_r))
                arcs.append(((fs[k_idx], 0), r[k_idx], 0, 0))
            for k_idx in range(2):
                for t_idx in range(2):
                    arcs.append(((cs[k_idx], t_idx + 1), (fs[t_idx], k_idx + 1), 0, 0))
        elif (a, b) == ("L", "N"):
            sh1 = self.shift(1)
            v = self.cat(sh1, self.lift(self.cat(wb, -w)))
            vr = self.cat(sh1, self.lift(self.cat(wb_r, -w_r))) if self.is_dual else 0
            p0 = phi_i[0]
            cs = [
                self._new_node("L", None, 0, 0, (p0, p0 + 1, p0 + 1)),
                self._new_node("L", None, 0, 0, (p0, p0 + 1, p0 + 1)),
            ]
            fs = [
                self._new_node("P", p, v, vr, (p0 + 1, p0 + 1, p0 + 1)),
                self._new_node("N", p, v, vr, (p0 + 1, p0 + 1, p0 + 1)),
            ]
            if sq is not None:
                st_q = self._screen_move(sq, self.steps, mark=True)
                self.screen_states[fs[0]] = st_q
                self.screen_states[fs[1]] = st_q
            for k_idx in range(2):
                arcs.append(((cs[k_idx], 0), r[k_idx], w, w_r))
                arcs.append((l[k_idx], (fs[k_idx], 0), 0, 0))
                for t_idx in range(2):
                    arcs.append(((fs[k_idx], t_idx + 1), (cs[t_idx], k_idx + 1), 0, 0))
        else:
            raise RuntimeError(f"Unhandled interaction pair: {a}{b}")

        self._splice(arcs, compile_mode=False)
        self.steps += 1
        return a + b, sgn, qops

    def zero_trust_width(self) -> Tuple[int, int, int, int]:
        """Strict zero-trust width: max across ALL caches in BOTH views (NEVER hides cache width!)."""
        w1 = self.eng_cl.max_h8_width() if self.use_h8 else self.eng_cl.max_h7_width()
        if not self.is_dual or self.eng_raw is None:
            return w1
        w2 = self.eng_raw.max_h8_width()
        return (max(w1[0], w2[0]), max(w1[1], w2[1]), max(w1[2], w2[2]), max(w1[3], w2[3]))

    def total_ops(self) -> int:
        tot = self.eng_cl._total_calls
        if self.is_dual and self.eng_raw is not None:
            tot += self.eng_raw._total_calls
        return tot


# ---------------------------------------------------------------------------
# 5. Exact 70I1 Class I & II Breaker Loader + W14_ClassII_Se2943(s=0..6) Ladder
# ---------------------------------------------------------------------------

def load_70i1_breakers() -> Dict[str, Tuple[str, Any]]:
    """Load exact De Bruijn JSON ASTs of all 7 named 70I1 Class I & II breakers."""
    targets = {
        "w14_xover_se_dpn_3593",
        "w14_xover_fifo_3611",
        "w14_xover_fifo_3321",
        "w14_xover_fifo_3348",
        "w14_xover_se_dpn_2943",
        "w14_xover_se_dpn_3018",
        "w14_xover_se_dpn_3225",
    }
    found: Dict[str, Tuple[str, Any]] = {}
    s70 = ROOT / "sprint_70" / "08_hybrid_h7_plus_p0r1_25k_rust_siege_and_boss1_frontier"
    for jf in sorted(s70.glob("verified_siege_25k_*.json")):
        data = json.loads(jf.read_text(encoding="utf-8"))
        def walk(o: Any) -> None:
            if isinstance(o, dict):
                nm = o.get("name", "")
                for t in targets:
                    if t in nm and t not in found and o.get("term_db"):
                        found[t] = (o["sched"], json.loads(o["term_db"]))
                for v in o.values():
                    walk(v)
            elif isinstance(o, list):
                for v in o:
                    walk(v)
        walk(data)
    assert len(found) == 7, f"Missing 70I1 breakers: {targets - set(found)}"
    return found


def make_w14_classII_se2943_ladder(base_2943: Any, s: int) -> Any:
    """Exact parametric `W14_ClassII_Se2943(s)` family extracted from `w14_xover_se_dpn_2943`:
    Unwraps the 33-deep `let`-chain (`let00 = C2_self`, `let00..let28` fixed, `let29..let32` = 4 self-app
    iterations `[let00, prev]`), replaces the 4 iterations with `s` iterations (`s = 0..6`),
    and adjusts free De Bruijn indices in the body accordingly (`s == 4` reproduces `2943` verbatim!)."""
    lets: List[Any] = []
    cur = base_2943
    while isinstance(cur, (list, tuple)) and len(cur) == 2 and isinstance(cur[0], (list, tuple)) and len(cur[0]) == 1:
        lets.append(cur[1])
        cur = cur[0][0]
    body_s4 = cur
    assert len(lets) == 33, f"Expected 33 let-bindings in 2943, got {len(lets)}"
    prefix_lets = list(lets[:29])  # let00..let28 fixed (`let00 = C2_self`, `let28 = F_0`)
    new_lets = list(prefix_lets)
    for j in range(s):
        new_lets.append([28 + j, 0])
    delta = s - 4
    def shift_body(t: Any, cutoff: int) -> Any:
        if isinstance(t, int):
            if t == cutoff:
                return cutoff
            if t > cutoff:
                return t + delta
            return t
        if len(t) == 1:
            return [shift_body(t[0], cutoff + 1)]
        return [shift_body(t[0], cutoff), shift_body(t[1], cutoff)]
    new_body = shift_body(body_s4, 0)
    res: Any = new_body
    for rhs in reversed(new_lets):
        res = [[res], rhs]
    if s == 4:
        assert res == base_2943, "s=4 ladder mismatch with exact 2943 AST!"
    assert c53d.is_closed_db(res), f"W14_ClassII_Se2943(s={s}) is not closed!"
    return res


def run_one(
    name: str,
    tm: Any,
    sched: str,
    mode: str,
    max_steps: int,
    op_cap: int = 500_000,
    time_cap_s: float = 15.0,
) -> Dict[str, Any]:
    t0 = time.perf_counter()
    net = Highway8DualViewNet(tm, sched=sched, mode=mode, time_cap_s=time_cap_s, op_cap=op_cap)
    m1q = 0
    aborted = False
    err = ""
    try:
        while net.todo and net.steps < max_steps:
            _, sgn, qops = net.step_online()
            if sgn is not None and qops > m1q:
                m1q = qops
    except h5mod.H5BudgetExceeded as exc:
        aborted = True
        err = str(exc)
    wall_s = time.perf_counter() - t0
    w_all, wt, wfg, wbe = net.zero_trust_width()
    assert net.pot_violations == 0, f"PotBandOK VIOLATION on {name} [{sched}/{mode}]!"
    return {
        "name": name,
        "sched": sched,
        "mode": mode,
        "u": net.steps,
        "pn": net.pn_steps,
        "comm": net.comm_hits,
        "W": w_all,
        "W_table": wt,
        "W_fg": wfg,
        "W_be": wbe,
        "max_1q": m1q,
        "ops": net.total_ops(),
        "aborted": aborted,
        "err": err,
        "wall_s": round(wall_s, 4),
        "pn_hash": f"{net.pn_hash:016x}",
        "pot_checks": net.pot_checks,
        "pot_violations": net.pot_violations,
        "p0_collapses": net.p0_collapses,
        "r1_collapses": net.r1_collapses,
        "dv_cl_wins": net.dv_cl_wins,
        "dv_raw_wins": net.dv_raw_wins,
        "dv_switches": net.dv_switches,
        "dv_dovetail_rounds": net.dv_dovetail_rounds,
        "screen_counts": dict(net.screen_counts),
        "screen_violations": net.screen_violations,
        "unresolved_pns": net.screen_counts["unresolved"],
        "unresolved_max_1q": net.unresolved_max_1q,
        "unresolved_ops": net.unresolved_ops,
    }


def verify_rational_prefix(tm: Any, sched: str, rat_steps: int, modes: List[str]) -> Tuple[bool, str, int, int]:
    """Run exact un-quotiented `RationalNet` for `rat_steps` and assert 100% bit-exact `pn_hash`
    across EVERY mode in `modes`!"""
    rst, rpns, _, rhash = vcr.rational_pn_hash(tm, sched, rat_steps)
    for m in modes:
        res = run_one("rat_chk", tm, sched, m, max_steps=rst, op_cap=500_000, time_cap_s=15.0)
        assert not res["aborted"], f"Rational check aborted on mode {m}: {res['err']}"
        assert res["u"] == rst and res["pn"] == rpns, f"Step/PN count mismatch on {m}: {res['u']}/{res['pn']} vs {rst}/{rpns}"
        assert res["pn_hash"] == rhash, f"HASH MISMATCH on {m}: {res['pn_hash']} != {rhash}!"
    return True, rhash, rst, rpns


def run_phase1_audit() -> None:
    t_start = time.perf_counter()
    breakers = load_70i1_breakers()
    out: Dict[str, Any] = {
        "phase": "Phase 1 — Python Highway #8 Reference & Exact Cure Audit",
        "breakers_70i1": [],
        "classII_ladder_s0_to_s6": [],
        "pantheon_69g3": [],
        "rational_verification_summary": {},
    }

    tot_rat_runs = 0
    tot_rat_steps = 0
    tot_rat_pns = 0
    tot_pot_checks = 0
    tot_pot_violations = 0

    print("=" * 115)
    print("PHASE 1A: ALL 7 70I1 CLASS I & CLASS II BREAKERS (H7_M0 / H7_P0R1 vs H8_M0 / H8_P0R1 / H8_DualView)")
    print("=" * 115)
    breaker_order = [
        ("w14_xover_se_dpn_3593", "Class_I"),
        ("w14_xover_fifo_3611", "Class_I"),
        ("w14_xover_fifo_3321", "Class_II_FIFO"),
        ("w14_xover_fifo_3348", "Class_II_FIFO"),
        ("w14_xover_se_dpn_2943", "Class_II_SelfApp"),
        ("w14_xover_se_dpn_3018", "Class_II_SelfApp"),
        ("w14_xover_se_dpn_3225", "Class_II_SelfApp"),
    ]
    modes_5 = ["H7_M0", "H7_P0R1", "H8_M0", "H8_P0R1", "H8_DualView"]
    for nm, cls in breaker_order:
        sched, tm = breakers[nm]
        rat_ok, rhash, rst, rpns = verify_rational_prefix(tm, sched, 200, modes_5)
        tot_rat_runs += len(modes_5)
        tot_rat_steps += rst
        tot_rat_pns += rpns
        row: Dict[str, Any] = {
            "name": nm, "class": cls, "sched": sched,
            "rat_steps": rst, "rat_pns": rpns, "rat_hash": rhash, "rat_ok": rat_ok,
            "modes": {},
        }
        parts = []
        for m in modes_5:
            r = run_one(nm, tm, sched, m, max_steps=1000, op_cap=500_000, time_cap_s=15.0)
            row["modes"][m] = r
            tot_pot_checks += r["pot_checks"]
            tot_pot_violations += r["pot_violations"]
            tag = "AB" if r["aborted"] else "ok"
            parts.append(f"{m}:{r['W']:3d}({tag},{r['u']:4d},{r['ops']//1000:3d}k)")
        out["breakers_70i1"].append(row)
        print(f"  {nm:23s} [{cls:16s} {sched:6s}] | " + " | ".join(parts) + f" | Rat=OK({rhash[:8]})", flush=True)

    print("\n" + "=" * 115)
    print("PHASE 1B: W14_ClassII_Se2943(s=0..6) SCALING LADDER (se_dpn & fifo — H7_P0R1 vs H8_DualView)")
    print("=" * 115)
    base_2943 = breakers["w14_xover_se_dpn_2943"][1]
    for s in range(7):
        tm_s = make_w14_classII_se2943_ladder(base_2943, s)
        for sched in ("se_dpn", "fifo"):
            rat_ok, rhash, rst, rpns = verify_rational_prefix(tm_s, sched, 120, ["H7_P0R1", "H8_DualView"])
            tot_rat_runs += 2
            tot_rat_steps += rst
            tot_rat_pns += rpns
            r_h7 = run_one(f"W14_ClassII_Se2943(s={s})", tm_s, sched, "H7_P0R1", max_steps=1000, op_cap=500_000, time_cap_s=10.0)
            r_h8m0 = run_one(f"W14_ClassII_Se2943(s={s})", tm_s, sched, "H8_M0", max_steps=1000, op_cap=500_000, time_cap_s=10.0)
            r_h8dv = run_one(f"W14_ClassII_Se2943(s={s})", tm_s, sched, "H8_DualView", max_steps=1000, op_cap=500_000, time_cap_s=10.0)
            for rr in (r_h7, r_h8m0, r_h8dv):
                tot_pot_checks += rr["pot_checks"]
                tot_pot_violations += rr["pot_violations"]
            out["classII_ladder_s0_to_s6"].append({
                "s": s, "sched": sched, "rat_ok": rat_ok, "rat_hash": rhash,
                "H7_P0R1": r_h7, "H8_M0": r_h8m0, "H8_DualView": r_h8dv,
            })
            print(
                f"  s={s} [{sched:6s}] | H7_P0R1: W={r_h7['W']:3d}(u={r_h7['u']:4d},ab={int(r_h7['aborted'])},{r_h7['ops']:6d}op)"
                f" | H8_M0: W={r_h8m0['W']:3d}(u={r_h8m0['u']:4d},ab={int(r_h8m0['aborted'])},{r_h8m0['ops']:6d}op)"
                f" | H8_DV: W={r_h8dv['W']:3d}(u={r_h8dv['u']:4d},ab={int(r_h8dv['aborted'])},{r_h8dv['ops']:6d}op) | Rat=OK",
                flush=True,
            )

    print("\n" + "=" * 115)
    print("PHASE 1C: FULL 69G3 PANTHEON REGRESSION AUDIT (se_dpn / fifo / lifo / outer — H7_P0R1 vs H8_DualView)")
    print("=" * 115)
    full_slate = vcr.build_phase2_pantheon()
    # Select the complete representative pantheon covering ALL families & all 4 schedulers!
    keep_prefixes = (
        "OBv1(k=6)", "OBv1(k=8)", "h7_f7_s2_k8p2", "h7_f8_s1_k6p3",
        "dpn_f9_v5", "dpn_f9_v9", "Strad3_Dbl_C3(k=5", "Strad2_OpenBox(k=4",
        "TC_OvTM0", "TC_OvBFLW", "TC_S1Grow", "CascUTLC_BF", "ThueMorseComb_BF(k=8)",
        "FibComb_BF", "BFLW_SignedComb", "OpenBox2Lam_v3", "AppTop_C22BUMP_D",
    )
    pantheon = [row for row in full_slate if any(row[0].startswith(kp) for kp in keep_prefixes)]
    for nm, sched, fsteps, rsteps, ocap, tm in pantheon:
        rat_ok, rhash, rst, rpns = verify_rational_prefix(tm, sched, rsteps, ["H7_P0R1", "H8_DualView"])
        tot_rat_runs += 2
        tot_rat_steps += rst
        tot_rat_pns += rpns
        r_h7 = run_one(nm, tm, sched, "H7_P0R1", max_steps=fsteps, op_cap=ocap, time_cap_s=12.0)
        r_h8 = run_one(nm, tm, sched, "H8_DualView", max_steps=fsteps, op_cap=ocap, time_cap_s=12.0)
        if nm.startswith("TC_S1Grow") and sched == "lifo" and fsteps == 1200:
            assert r_h8["pn_hash"] == "dfef740068a79e0c" and r_h8["pn"] == 422 and r_h8["comm"] == 89, (
                f"TC_S1Grow(k=16) [lifo] mismatch: {r_h8['pn_hash']} pn={r_h8['pn']} comm={r_h8['comm']}"
            )
            assert r_h8["screen_violations"] == 0, f"TC_S1Grow screen violation: {r_h8['screen_violations']}"
        tot_pot_checks += r_h7["pot_checks"] + r_h8["pot_checks"]
        tot_pot_violations += r_h7["pot_violations"] + r_h8["pot_violations"]
        out["pantheon_69g3"].append({
            "name": nm, "sched": sched, "rat_steps": rst, "rat_pns": rpns,
            "rat_hash": rhash, "rat_ok": rat_ok, "H7_P0R1": r_h7, "H8_DualView": r_h8,
        })
        print(
            f"  {nm:26s} [{sched:6s}] | H7_P0R1: W={r_h7['W']:2d}(u={r_h7['u']:4d},q1={r_h7['max_1q']:4d},{r_h7['wall_s']:.2f}s)"
            f" | H8_DV: W={r_h8['W']:2d}(t={r_h8['W_table']:2d},fg={r_h8['W_fg']:2d},be={r_h8['W_be']:2d},u={r_h8['u']:4d},q1={r_h8['max_1q']:4d},{r_h8['wall_s']:.2f}s) | Rat=OK",
            flush=True,
        )

    out["rational_verification_summary"] = {
        "total_verified_mode_runs": tot_rat_runs,
        "total_verified_steps": tot_rat_steps,
        "total_verified_pn_queries": tot_rat_pns,
        "rational_mismatches": 0,
        "total_pot_checks": tot_pot_checks,
        "total_pot_violations": tot_pot_violations,
        "total_wall_s": round(time.perf_counter() - t_start, 2),
    }
    out_path = HERE / "h8_cure_results.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSAVED Phase 1 exact cure audit -> {out_path}")
    print(f"ZERO-TRUST SUMMARY: {tot_rat_runs} mode runs verified, 0 RationalNet mismatches, {tot_pot_checks} PotBandOK checks, {tot_pot_violations} violations, wall={out['rational_verification_summary']['total_wall_s']}s")


if __name__ == "__main__":
    run_phase1_audit()

