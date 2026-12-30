#!/usr/bin/env python3
r"""Sprint 69 — Track 69G3: HIGHWAY #7 (`HybridH7Solver` & `HybridH7Net`)
Zero-randomness, zero-hashing exact Thompson-`F` solver fixing ALL THREE Track 69G2 gaps:
  1. ConjPow-Preserving `HighRayClamp` (`HybridH7Net`) + Exact `DetLC` Contracting/Expanding
     Cell & Negative-Ray `FixedGermJump` in `_eval_power_comb_orbit` & `_eval_fg_rope`
     (cures `dpn_f9_v9_k6s7_t7w5a5 [se_dpn]` regression completely!).
  2. Seam-Crossing `X^m`-Conjugate `BandNode` (`kind = "conj"`) with exact monotone endpoint
     support projection `(M^{-1}(pt_lo), M^{-1}(pt_hi)]` + General `m`-ary (`C_2, C_3, C_m`)
     Conjugated Power Tower Unwinding (cures `Strad2_OpenBox`, `Strad3_Casc`, `Strad3_Dbl_C3`,
     `Strad2_CPB`, `TC_Strad2OB`, `OpenBox_mLam[Strad2]` EVEN WITHOUT Mode 2!).
  3. Memoized Point/Cell Sub-DAG Routing (`_band_eval_cache` on non-disjoint `BandNode`s,
     strictly accounted in `max_h7_width()`!) + `_eval_fg_rope` `O(log cnt)` `run`-jumping.

Strict isolation: lives ONLY inside
  `sprint_69/13_hybrid_h7_conjpow_highray_and_overlap_bypass_crucible/`.
"""
from __future__ import annotations

from pathlib import Path
import sys
import time
from typing import Any, Dict, List, Optional, Tuple

sys.setrecursionlimit(250_000)

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]

for _p in (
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

import colors  # noqa: E402
import fused_highway13_audit as f61c  # noqa: E402
import highray_quotient_verify as hqv  # noqa: E402
import highway4_symbolic_comb_audit as h4mod  # noqa: E402
import highway5_pieceslp_solver as h5mod  # noqa: E402
import highway6_bandslp_solver as h6mod  # noqa: E402
import non_uf_highray_complexity_audit as b52d  # noqa: E402


class BandNodeH7(h6mod.BandNode):
    """Extended `BandNode` supporting exact seam-crossing `conj` (`M ; sub ; M^{-1}`)
    and tracking `disjoint` on `comp` nodes."""
    __slots__ = ("conj_M", "disjoint")

    def __init__(
        self,
        kind: str,
        nid: int,
        gate: int,
        s_lo: int,
        R: int,
        z_lo: int = 0,
        z_hi: int = 0,
        lift_s: int = 0,
        sub: Optional["BandNodeH7"] = None,
        children: Optional[List[Tuple[int, "BandNodeH7"]]] = None,
        depth: int = 0,
        conj_M: Tuple[int, int] = (0, 0),
        disjoint: bool = True,
    ) -> None:
        super().__init__(
            kind=kind, nid=nid, gate=gate, s_lo=s_lo, R=R,
            z_lo=z_lo, z_hi=z_hi, lift_s=lift_s, sub=sub, children=children, depth=depth,
        )
        self.conj_M = conj_M
        self.disjoint = disjoint


class HybridH7Solver(h6mod.BandSLPSolver):
    """**HIGHWAY #7: Seam-Crossing `X^m`-BandForm + `m`-ary `ConjPow` + Exact Cell `FixedGermJump` + Memoized Sub-DAG Routing**."""

    def __init__(
        self,
        words: List[Tuple],
        store: Optional[f61c.DetLCBitStore] = None,
        time_cap_s: float = 4.5,
        op_cap: int = 250_000,
    ) -> None:
        super().__init__(words, store=store, time_cap_s=time_cap_s, op_cap=op_cap)
        self._band_eval_cache: Dict[int, List[Tuple]] = {}
        self._mpow_memo: Dict[int, Optional[Tuple[int, int, List[int], List[int], bool]]] = {}
        self._in_cert: bool = False

        # Highway #7 telemetry
        self.h7_conj_nodes: int = 0
        self.h7_mpow_jumps: int = 0
        self.h7_cell_germ_jumps: int = 0
        self.h7_fg_run_jumps: int = 0
        self.h7_band_memo_hits: int = 0

    def _is_usable_zray_val(self, z: Tuple[int, int]) -> bool:
        a, p = z
        req = max(0, -p, a)
        return req <= 256

    def max_band_eval_width(self) -> int:
        return max((len(v) for v in self._band_eval_cache.values()), default=0)

    def max_h7_width(self) -> Tuple[int, int, int, int]:
        """Returns `(W_h7_overall, W_table, W_fg, W_band_eval)` — zero-trust full accounting!"""
        wt, _ = self.max_table_width()
        wfg = self.max_fg_width()
        wbe = self.max_band_eval_width()
        return (max(wt, wfg, wbe), wt, wfg, wbe)

    # =========================================================================
    # 1. EXACT `DetLC` CONTRACTING/EXPANDING CELL & NEGATIVE-RAY `FixedGermJump`
    # =========================================================================

    def _try_piece_power_jump(
        self,
        pc1: Tuple,
        cur_s: int,
        cur_f: int,
        rem: int,
    ) -> Optional[Tuple[int, Tuple, f61c.DetLCBitPoint]]:
        """Given `pc1` valid at `(cur_s, cur_f)` with `rem >= 2`, computes an exact `O(log rem)`
        multi-step jump `(t_skip, pc_jmp, (new_s, new_f))` if `pc1` is a self-mapping
        `zero_ray`, `ray`, identity `cell`, contracting `cell`, or expanding uniform `cell`."""
        if rem < 2:
            return None
        st = self.st
        tag = pc1[0]

        if tag == "zero_ray" and cur_s == 0:
            min_z, d_z = pc1[1], pc1[2]
            if d_z <= 0:
                pc_jmp = ("zero_ray", min_z, d_z * rem)
                y_j = f61c.apply_fused_piece(st, pc_jmp, 0, cur_f)
                if y_j is not None:
                    return (rem, pc_jmp, y_j)
            else:
                z_now = self._z_count(cur_f)
                if z_now >= min_z:
                    t_skip = min(rem, (z_now - min_z) // d_z + 1)
                    if t_skip >= 2:
                        pc_jmp = ("zero_ray", min_z + (t_skip - 1) * d_z, d_z * t_skip)
                        y_j = f61c.apply_fused_piece(st, pc_jmp, 0, cur_f)
                        if y_j is not None:
                            return (t_skip, pc_jmp, y_j)
            return None

        if tag == "ray":
            r0, d = pc1[1], pc1[2]
            if cur_s >= r0:
                if d >= 0:
                    pc_jmp = ("ray", r0, d * rem)
                    return (rem, pc_jmp, (cur_s + d * rem, cur_f))
                m = -d
                t_skip = min(rem, (cur_s - r0) // m + 1)
                if t_skip >= 2:
                    pc_jmp = ("ray", r0 + (t_skip - 1) * m, -m * t_skip)
                    return (t_skip, pc_jmp, (cur_s - m * t_skip, cur_f))
            return None

        if tag == "cell":
            _, s1, p1, s2, p2 = pc1
            if s1 != s2 or cur_s != s1:
                return None
            if p1 == p2:
                return (rem, pc1, (cur_s, cur_f))
            l1 = st.length[p1]
            l2 = st.length[p2]
            # Contracting self-map: `p1` is a strict prefix of `p2` (`p2 = p1 ++ delta`)
            if l1 < l2 and (l1 == 0 or st.prefix(p2, l1) == p1):
                delta = st.suffix(p2, l1) if l1 > 0 else p2
                p2_jmp = st.concat(p1, st.repeat_rope(delta, rem))
                pc_jmp = f61c.normalize_fused_piece(st, ("cell", s1, p1, s1, p2_jmp))
                y_j = f61c.apply_fused_piece(st, pc_jmp, cur_s, cur_f)
                if y_j is not None:
                    self.h7_cell_germ_jumps += 1
                    return (rem, pc_jmp, y_j)
            # Expanding self-map: `p2` is a strict prefix of `p1` (`p1 = p2 ++ delta`)
            elif l2 < l1 and (l2 == 0 or st.prefix(p1, l2) == p2):
                delta = st.suffix(p1, l2) if l2 > 0 else p1
                if delta != 0 and st.first_cnt[delta] == st.length[delta]:
                    sym = st.first_sym[delta]
                    d_cnt = st.length[delta]
                    tail = st.strip_prefix_padded(cur_f, p2)
                    if tail is not None:
                        if sym == 1:
                            if tail == 0:
                                t_skip = rem
                            elif st.first_sym[tail] == 1:
                                t_skip = min(rem, st.first_cnt[tail] // d_cnt)
                            else:
                                t_skip = 0
                        else:
                            if tail != 0 and st.first_sym[tail] == 0:
                                t_skip = min(rem, st.first_cnt[tail] // d_cnt)
                            else:
                                t_skip = 0
                        if t_skip >= 2:
                            p1_jmp = st.concat(p2, st.mk_run(sym, d_cnt * t_skip))
                            pc_jmp = f61c.normalize_fused_piece(st, ("cell", s1, p1_jmp, s1, p2))
                            y_j = f61c.apply_fused_piece(st, pc_jmp, cur_s, cur_f)
                            if y_j is not None:
                                self.h7_cell_germ_jumps += 1
                                return (t_skip, pc_jmp, y_j)
        return None

    # =========================================================================
    # 2. GENERAL `m`-ary CONJUGATED POWER TOWER UNWINDING (`C_2, C_3, ..., C_m`)
    # =========================================================================

    def _detect_mpow_step(self, g: int, allow_unbalanced: bool) -> Optional[Tuple[int, int, List[int], List[int], bool]]:
        """Fast `O(1)`-filtered detection of `g = L ; G^m ; R` (`m >= 2`, `C_2, C_3, ..., C_m`)."""
        words = self.words
        fg = self.fg
        if g == 0 or words[abs(g)][0] != "cat":
            return None
        e0 = words[abs(g)]
        if e0[1] == e0[2]:
            nxt = -e0[1] if g < 0 else e0[1]
            return (nxt, 2, [], [], True)
        # Fast filter: skip tiny gates that cannot be non-trivial conjugated power towers
        if fg.length[fg.canon(g)[0]] < 16:
            return None

        fr: List[int] = [g]
        best_unbal: Optional[Tuple[int, int, List[int], List[int], bool]] = None

        for _ in range(14):
            occ: Dict[int, List[int]] = {}
            has_dup = False
            for idx, f in enumerate(fr):
                if abs(f) > 1 and not self._is_pure_zray(f):
                    lst = occ.get(f)
                    if lst is None:
                        occ[f] = [idx]
                    else:
                        lst.append(idx)
                        has_dup = True

            expand_target_idx = -1
            if has_dup:
                for cand_g, idxs in occ.items():
                    if len(idxs) < 2:
                        continue
                    mids_ok = True
                    for t in range(len(idxs) - 1):
                        mid = fr[idxs[t] + 1 : idxs[t + 1]]
                        if mid and fg.fg_concat_list(mid)[0] != 0:
                            mids_ok = False
                            break
                    if not mids_ok:
                        continue
                    L = fr[: idxs[0]]
                    R = fr[idxs[-1] + 1 :]
                    cLR = fg.fg_concat(fg.fg_concat_list(L), fg.fg_concat_list(R))[0]
                    if cLR == 0:
                        return (cand_g, len(idxs), L, R, True)
                    if allow_unbalanced:
                        if best_unbal is None or len(idxs) > best_unbal[1]:
                            best_unbal = (cand_g, len(idxs), L, R, False)
                    # Only expand outer gates larger than `cand_g` to uncover `C_3/C_4` siblings!
                    ba = abs(cand_g)
                    for idx_o, f_o in enumerate(fr):
                        if idx_o < idxs[0] or idx_o > idxs[-1]:
                            ao = abs(f_o)
                            if ao > ba and words[ao][0] == "cat" and not self._is_pure_zray(f_o):
                                ba = ao
                                expand_target_idx = idx_o

            if expand_target_idx >= 0:
                bi = expand_target_idx
            else:
                bi, ba = -1, -1
                for idx, f in enumerate(fr):
                    a = abs(f)
                    if a > ba and words[a][0] == "cat" and not self._is_pure_zray(f):
                        ba, bi = a, idx
            if bi < 0 or len(fr) >= 32:
                break
            f = fr[bi]
            ef = words[abs(f)]
            u, v = (-ef[2], -ef[1]) if f < 0 else (ef[1], ef[2])
            fr = fr[:bi] + [u, v] + fr[bi + 1 :]

        return best_unbal if allow_unbalanced else None

    def _get_conj_pow_desc(self, g: int) -> Optional[h4mod.ConjPowDesc]:
        if g in self._pow_memo:
            return self._pow_memo[g]
        if g == 0 or self.words[abs(g)][0] != "cat":
            self._pow_memo[g] = None
            return None

        cur = g
        power = 1
        L_acc: List[int] = []
        R_acc: List[int] = []

        while True:
            step = self._detect_mpow_step(cur, allow_unbalanced=(power == 1))
            if step is None:
                break
            G, m, L, R, balanced = step
            if power > 1 and not balanced:
                break
            L_acc = L_acc + L
            R_acc = R + R_acc
            cur = G
            power *= m
            if m >= 3:
                self.h7_mpow_jumps += 1

        if power >= 2:
            desc = h4mod.ConjPowDesc(
                gate=g, base_g=cur, power=power,
                L_facs=L_acc, R_facs=R_acc,
                zL=self._z_list(L_acc), zR=self._z_list(R_acc),
            )
            self._pow_memo[g] = desc
            return desc
        self._pow_memo[g] = None
        return None

    # =========================================================================
    # 3. `BandNodeH7` CONSTRUCTORS, SEAM-CROSSING `Conj(M, sub)`, & DISJOINTNESS
    # =========================================================================

    def _mk_base_band(self, gate: int, s_lo: int, R: int, z_lo: int, z_hi: int) -> BandNodeH7:
        cf = self.fg.canon(gate)[0]
        nid = self._intern_band(("base", cf))
        return BandNodeH7("base", nid, gate, s_lo, R, z_lo=z_lo, z_hi=z_hi, depth=0, disjoint=True)

    def _mk_lift_band(self, s: int, node: BandNodeH7) -> BandNodeH7:  # type: ignore[override]
        if s == 0:
            return node
        if node.kind == "lift":
            assert node.sub is not None
            s_tot = s + node.lift_s
            assert s_tot >= 0
            if s_tot == 0:
                return node.sub  # type: ignore[return-value]
            nid = self._intern_band(("lift", s_tot, node.sub.nid))
            self.h6_band_lift_nodes += 1
            return BandNodeH7(
                "lift", nid, 0, node.sub.s_lo + s_tot, node.sub.R + s_tot,
                lift_s=s_tot, sub=node.sub, depth=node.sub.depth + 1, disjoint=True,  # type: ignore[arg-type]
            )
        assert s > 0
        nid = self._intern_band(("lift", s, node.nid))
        self.h6_band_lift_nodes += 1
        return BandNodeH7(
            "lift", nid, 0, node.s_lo + s, node.R + s,
            lift_s=s, sub=node, depth=node.depth + 1, disjoint=True,
        )

    def _check_band_children_disjoint(self, flat: List[Tuple[int, BandNodeH7]]) -> bool:
        if len(flat) <= 1:
            return True
        if all(ch.is_unit for _, ch in flat):
            ivs = sorted((c + ch.z_lo, c + ch.z_hi) for c, ch in flat)
            for idx in range(len(ivs) - 1):
                if ivs[idx][1] > ivs[idx + 1][0]:
                    return False
            return True
        return False

    def _mk_comp_band(self, raw_children: List[Tuple[int, BandNodeH7]]) -> BandNodeH7:  # type: ignore[override]
        flat: List[Tuple[int, BandNodeH7]] = []
        for c, ch in raw_children:
            if ch.kind == "comp" and len(ch.children) == 1:
                c2, sub = ch.children[0]
                flat.append((c + c2, sub))  # type: ignore[arg-type]
            else:
                flat.append((c, ch))
        if len(flat) == 1 and flat[0][0] == 0:
            return flat[0][1]
        s_lo = min(ch.s_lo for _, ch in flat)
        R = max(ch.R for _, ch in flat)
        if s_lo == 0 and R == 1:
            z_lo = min(c + ch.z_lo for c, ch in flat)
            z_hi = max(c + ch.z_hi for c, ch in flat)
        else:
            z_lo, z_hi = 0, 0
        disj = self._check_band_children_disjoint(flat)
        dep = 1 + max(ch.depth for _, ch in flat)
        key = ("comp", tuple((c, ch.nid) for c, ch in flat))
        nid = self._intern_band(key)
        return BandNodeH7("comp", nid, 0, s_lo, R, z_lo=z_lo, z_hi=z_hi, children=flat, depth=dep, disjoint=disj)

    def _exact_supp_endpoints(self, node: BandNodeH7) -> Optional[Tuple[f61c.DetLCBitPoint, f61c.DetLCBitPoint]]:
        """Sound dyadic endpoints `(pt_lo, pt_hi)` such that `node(x) = x` for all `x <= pt_lo` and `x > pt_hi`."""
        st = self.st
        if node.is_unit:
            pt_lo = (0, st.mk_run(0, node.z_hi)) if node.z_hi > 0 else (0, 0)
            pt_hi = (0, st.mk_run(0, node.z_lo)) if node.z_lo > 0 else (0, 0)
            return (pt_lo, pt_hi)
        if node.s_lo >= 1:
            return ((node.s_lo - 1, 0), (node.R - 1, 0))
        if node.z_hi > 0:
            return ((0, st.mk_run(0, node.z_hi)), (node.R - 1, 0))
        return None

    def _mk_conj_band(self, M: Tuple[int, int], sub: BandNodeH7, stats: List[int]) -> Optional[BandNodeH7]:
        """Exact seam-crossing conjugation `Conj(M, sub) = M ; sub ; M^{-1}` with exact
        monotone endpoint support projection `(M^{-1}(pt_lo), M^{-1}(pt_hi)]`!"""
        if M[0] == 0:
            return sub
        fg = self.fg
        st = self.st
        # Fuse nested `Conj(M, Conj(M0, inner)) -> Conj(M ; M0, inner)` automatically cancelling X^m!
        while sub.kind == "conj":
            assert sub.sub is not None
            M = fg.fg_concat(M, sub.conj_M)
            sub = sub.sub  # type: ignore[assignment]
            if M[0] == 0:
                return sub
        ep = self._exact_supp_endpoints(sub)
        if ep is None:
            return None
        pt_lo, pt_hi = ep
        # Evaluate M^{-1} on the two exact endpoints (runs in O(log |M|) thanks to run-jumping!)
        prev_an = self._in_analysis
        self._in_analysis = False
        try:
            _, y_lo = self._eval_fg_rope(M[1], pt_lo[0], pt_lo[1], stats)
            _, y_hi = self._eval_fg_rope(M[1], pt_hi[0], pt_hi[1], stats)
        finally:
            self._in_analysis = prev_an

        if y_hi[0] == 0:
            # Landed COMPLETELY INSIDE `(0, 1]` -> pure unit-band `BandNodeH7`!!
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
            # Seam-straddling: `y_lo ∈ (0, 1)`, `y_hi > 1`
            s_lo_n = 0
            R_n = y_hi[0] + 1
            z_lo_n = 0
            z0_lo = self._z_count(y_lo[1])
            z_hi_n = z0_lo if st.is_all_zeros(y_lo[1]) else (z0_lo + 1)

        nid = self._intern_band(("conj", M[0], sub.nid))
        self.h7_conj_nodes += 1
        return BandNodeH7(
            "conj", nid, 0, s_lo_n, R_n, z_lo=z_lo_n, z_hi=z_hi_n,
            sub=sub, depth=sub.depth + 1, conj_M=M, disjoint=sub.disjoint,
        )

    def _invert_band_node(self, node: BandNodeH7) -> BandNodeH7:  # type: ignore[override]
        hit = self._band_inv_memo.get(node.nid)
        if hit is not None:
            return hit  # type: ignore[return-value]
        if node.kind == "base":
            inv = self._mk_base_band(-node.gate, node.s_lo, node.R, node.z_lo, node.z_hi)
        elif node.kind == "lift":
            assert node.sub is not None
            inv = self._mk_lift_band(node.lift_s, self._invert_band_node(node.sub))  # type: ignore[arg-type]
        elif node.kind == "conj":
            assert node.sub is not None
            inv_sub = self._invert_band_node(node.sub)  # type: ignore[arg-type]
            nid = self._intern_band(("conj", node.conj_M[0], inv_sub.nid))
            inv = BandNodeH7(
                "conj", nid, 0, node.s_lo, node.R, z_lo=node.z_lo, z_hi=node.z_hi,
                sub=inv_sub, depth=inv_sub.depth + 1, conj_M=node.conj_M, disjoint=node.disjoint,
            )
        else:
            inv_ch = [(c, self._invert_band_node(ch)) for c, ch in reversed(node.children)]  # type: ignore[arg-type]
            inv = self._mk_comp_band(inv_ch)
        self._band_inv_memo[node.nid] = inv
        self._band_inv_memo[inv.nid] = node
        return inv

    # --- Upgraded Seam-Crossing `_can_push_right` & `_can_push_left` ---

    def _shift_to_conj_M(self, c: int) -> Tuple[int, int]:
        """Exact free-group element `X^{-c}` (so `Conj(X^{-c}, C) = X^{-c} ; C ; X^c = σ_c(C)`!)."""
        fg = self.fg
        if c == 0:
            return (0, 0)
        return (fg.mk_run(-1, c), fg.mk_run(1, c))

    def _can_push_right_ex(self, M: Tuple[int, int], C: BandNodeH7, stats: List[int], allow_conj: bool = True, depth: int = 0) -> Optional[BandNodeH7]:
        # 1. Fast O(1) rules (`σ_c` and `lift^d`)
        fast = super()._can_push_right(M, C)
        if fast is not None:
            return fast  # type: ignore[return-value]
        if not allow_conj or self._in_cert or depth > 3 or M[0] == 0:
            return None

        fg = self.fg
        if fg.length[M[0]] > 2048:
            return None
        # 2. If `C` is `comp`: push `M` past EVERY child individually (`O(1)` for deep children, `Conj` only for shallow seam children!)
        if C.kind == "comp" and len(C.children) <= 8:
            a_inv, p_inv = fg.z_node[M[1]]
            new_ch: List[Tuple[int, BandNodeH7]] = []
            for c_j, ch_j in C.children:
                ch7: BandNodeH7 = ch_j  # type: ignore[assignment]
                if ch7.is_unit and a_inv <= 0 and (c_j + ch7.z_lo + p_inv) >= 0:
                    new_ch.append((c_j - a_inv, ch7))
                    continue
                # Shallow child crossing seam: conjugate directly
                ch_eff = ch7
                if c_j > 0:
                    if not ch7.is_unit:
                        return None
                    ch_eff = self._mk_conj_band(self._shift_to_conj_M(c_j), ch7, stats)  # type: ignore[assignment]
                    if ch_eff is None:
                        return None
                pushed = self._can_push_right_ex(M, ch_eff, stats, allow_conj=True, depth=depth + 1)
                if pushed is None:
                    return None
                new_ch.append((0, pushed))
            return self._mk_comp_band(new_ch)

        # 3. Single `base` or `conj` or `lift` node: try exact `Conj(M, C)` if M shifts deeper or fixes top!
        if C.kind in ("base", "conj", "lift") and (fg.z_node[M[1]][0] <= 0 or fg.top_node[M[0]][0] == 0):
            cand = self._mk_conj_band(M, C, stats)
            if cand is not None and (cand.is_unit or cand.s_lo >= 1):
                return cand
        return None

    def _can_push_left_ex(self, C: BandNodeH7, M: Tuple[int, int], stats: List[int], allow_conj: bool = True, depth: int = 0) -> Optional[BandNodeH7]:
        fast = super()._can_push_left(C, M)
        if fast is not None:
            return fast  # type: ignore[return-value]
        if not allow_conj or self._in_cert or depth > 3 or M[0] == 0:
            return None

        fg = self.fg
        if fg.length[M[0]] > 2048:
            return None
        if C.kind == "comp" and len(C.children) <= 8:
            a_fwd, p_fwd = fg.z_node[M[0]]
            new_ch: List[Tuple[int, BandNodeH7]] = []
            for c_j, ch_j in C.children:
                ch7: BandNodeH7 = ch_j  # type: ignore[assignment]
                if ch7.is_unit and a_fwd <= 0 and (c_j + ch7.z_lo + p_fwd) >= 0:
                    new_ch.append((c_j - a_fwd, ch7))
                    continue
                ch_eff = ch7
                if c_j > 0:
                    if not ch7.is_unit:
                        return None
                    ch_eff = self._mk_conj_band(self._shift_to_conj_M(c_j), ch7, stats)  # type: ignore[assignment]
                    if ch_eff is None:
                        return None
                pushed = self._can_push_left_ex(ch_eff, M, stats, allow_conj=True, depth=depth + 1)
                if pushed is None:
                    return None
                new_ch.append((0, pushed))
            return self._mk_comp_band(new_ch)

        if C.kind in ("base", "conj", "lift") and (fg.z_node[M[0]][0] <= 0 or fg.top_node[M[0]][0] == 0):
            cand = self._mk_conj_band(fg.fg_inv(M), C, stats)
            if cand is not None and (cand.is_unit or cand.s_lo >= 1):
                return cand
        return None

    def _get_band_form(self, g: int, cache: Dict[int, List[Tuple]], stats: List[int]) -> Optional[h6mod.BandForm]:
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
                bf = h6mod.BandForm((0, 0), None, (0, 0))
                self._bf_memo[g] = bf
                return bf

            e = self.words[abs(g)]
            t = e[0]
            if t in ("id", "X", "raise0"):
                bf = h6mod.BandForm(cf, None, (0, 0))
                self._bf_memo[g] = bf
                return bf

            fgl = self.fg.length[cf[0]]
            ag, pg = self.fg.z_node[cf[0]]
            dt, rt = self.fg.top_node[cf[0]]
            if ag == 0 and pg < 0 and dt == 0 and fgl <= 36 and (-pg) <= 10 and rt <= 24:
                supp = self._verify_base_unit_support(g, cache, stats)
                if supp is not None:
                    bn = self._mk_base_band(g, 0, 1, supp[0], supp[1])
                    bf = h6mod.BandForm((0, 0), bn, (0, 0))
                    self._bf_memo[g] = bf
                    self.h6_band_forms += 1
                    return bf

            if t == "lift":
                u = -e[1] if g < 0 else e[1]
                bu = self._get_band_form(u, cache, stats)
                if bu is not None:
                    if bu.C is None:
                        bf = h6mod.BandForm(cf, None, (0, 0))
                    else:
                        bf = self._normalize_band_form(
                            h6mod.BandForm(self.fg.fg_lift(bu.R_L), self._mk_lift_band(1, bu.C), self.fg.fg_lift(bu.R_R))  # type: ignore[arg-type]
                        )
                    self._bf_memo[g] = bf
                    return bf
                bf = h6mod.BandForm(cf, None, (0, 0))
                self._bf_memo[g] = bf
                return bf

            if t == "bridge":
                u, b = e[1], e[2]
                bu = self._get_band_form(u, cache, stats)
                x_tok = (self.fg.mk_run(1, 1), self.fg.mk_run(-1, 1))
                x_bf = h6mod.BandForm(x_tok, None, (0, 0))
                if bu is not None:
                    if b:
                        res = self._compose_band_forms(x_bf, bu)
                    else:
                        lbu = h6mod.BandForm(
                            self.fg.fg_lift(bu.R_L),
                            None if bu.C is None else self._mk_lift_band(1, bu.C),  # type: ignore[arg-type]
                            self.fg.fg_lift(bu.R_R),
                        )
                        res = self._compose_band_forms(lbu, x_bf)
                    if res is not None:
                        if g < 0:
                            res = self._invert_band_form(res)
                        self._bf_memo[g] = res
                        return res
                bf = h6mod.BandForm(cf, None, (0, 0))
                self._bf_memo[g] = bf
                return bf

            if t == "cat":
                u, v = (-e[2], -e[1]) if g < 0 else (e[1], e[2])
                bu = self._get_band_form(u, cache, stats)
                bv = self._get_band_form(v, cache, stats)
                if bu is not None and bv is not None:
                    res = self._compose_band_forms(bu, bv)
                    if res is not None:
                        self._bf_memo[g] = res
                        if res.C is not None:
                            self.h6_band_forms += 1
                        return res
                bf = h6mod.BandForm(cf, None, (0, 0))
                self._bf_memo[g] = bf
                return bf
        finally:
            self._bf_analyzing.discard(abs(g))

        self._bf_memo[g] = None
        return None

    def _compose_band_forms(self, b1: h6mod.BandForm, b2: h6mod.BandForm) -> Optional[h6mod.BandForm]:
        # First try all 5 fast O(1) Highway #6 rules!
        res = super()._compose_band_forms(b1, b2)
        if res is not None:
            return res

        # Rule 6 (Highway #7): Seam-crossing `X^m`-conjugate push (`Conj(M, C)`)!
        assert b1.C is not None and b2.C is not None
        fg = self.fg
        M = fg.fg_concat(b1.R_R, b2.R_L)
        stats_tmp = [0, 0, 0]

        # Prefer direction whose `z` shift pushes deeper into `(0, 1]` (`a <= 0`)!
        a_inv = fg.z_node[M[1]][0]
        a_fwd = fg.z_node[M[0]][0]
        order = ("right", "left") if a_inv <= a_fwd else ("left", "right")

        for side in order:
            if side == "right":
                c2p = self._can_push_right_ex(M, b2.C, stats_tmp)  # type: ignore[arg-type]
                if c2p is not None:
                    return self._normalize_band_form(
                        h6mod.BandForm(b1.R_L, self._mk_comp_band([(0, b1.C), (0, c2p)]), fg.fg_concat(M, b2.R_R))  # type: ignore[list-item]
                    )
            else:
                c1p = self._can_push_left_ex(b1.C, M, stats_tmp)  # type: ignore[arg-type]
                if c1p is not None:
                    return self._normalize_band_form(
                        h6mod.BandForm(fg.fg_concat(b1.R_L, M), self._mk_comp_band([(0, c1p), (0, b2.C)]), b2.R_R)  # type: ignore[list-item]
                    )

        # Rule 7 (Highway #7): Boundary-split seam-crossing push!
        c_lcp, _ = fg.lcp_topdown(b1.R_R[1], b2.R_L[0])
        la = fg.length[b1.R_R[0]]
        lb = fg.length[b2.R_L[0]]
        m1_fwd = fg.prefix(b1.R_R[0], la - c_lcp) if c_lcp < la else 0
        m1_inv = fg.suffix(b1.R_R[1], c_lcp) if c_lcp < la else 0
        m2_fwd = fg.suffix(b2.R_L[0], c_lcp) if c_lcp < lb else 0
        m2_inv = fg.prefix(b2.R_L[1], lb - c_lcp) if c_lcp < lb else 0
        c1s = self._can_push_left_ex(b1.C, (m1_fwd, m1_inv), stats_tmp)  # type: ignore[arg-type]
        c2s = self._can_push_right_ex((m2_fwd, m2_inv), b2.C, stats_tmp)  # type: ignore[arg-type]
        if c1s is not None and c2s is not None:
            return self._normalize_band_form(
                h6mod.BandForm(fg.fg_concat(b1.R_L, (m1_fwd, m1_inv)), self._mk_comp_band([(0, c1s), (0, c2s)]), fg.fg_concat((m2_fwd, m2_inv), b2.R_R))
            )

        return None

    # =========================================================================
    # 4. UPGRADED `_eval_fg_rope` (O(log cnt) `run` JUMPING!)
    # =========================================================================

    def _eval_fg_rope(self, u: int, slot: int, frac: int, stats: List[int]) -> Tuple[Tuple, f61c.DetLCBitPoint]:
        self._check_budget()
        if u == 0:
            return ("ray", 0, 0), (slot, frac)
        st = self.st
        fg = self.fg
        stats[0] += 1

        pcs = self._fg_cache.get(u)
        if pcs is not None:
            for pc in pcs:
                y = f61c.apply_fused_piece(st, pc, slot, frac)
                if y is not None:
                    return pc, y

        dt, rt = fg.top_node[u]
        if slot >= rt:
            pc = ("ray", rt, dt)
            y = (slot + dt, frac)
            nxt, m = f61c.insert_coalesce_fused(st, self._fg_cache.get(u, []), pc)
            self.coalesce_merges += m
            self._fg_cache[u] = nxt
            return pc, y
        if slot == 0:
            az, pz = fg.z_node[u]
            req_z = max(0, -pz)
            if az <= req_z:
                ok_z = (req_z == 0) or (frac != 0 and st.first_sym[frac] == 0 and st.first_cnt[frac] >= req_z)
                if ok_z:
                    pc = ("zero_ray", req_z, az)
                    y = f61c.apply_fused_piece(st, pc, 0, frac)  # type: ignore[assignment]
                    nxt, m = f61c.insert_coalesce_fused(st, self._fg_cache.get(u, []), pc)
                    self.coalesce_merges += m
                    self._fg_cache[u] = nxt
                    return pc, y

        knd = fg.kind[u]
        if knd == 1:
            child = fg.a[u]
            cnt = fg.b[u]
            if fg.kind[child] == 0:
                sym = fg.a[child]
                if sym == 1:
                    pc = f61c.piece_fused_X0_pow(st, slot, frac, cnt)
                    y = f61c.apply_fused_piece(st, pc, slot, frac)  # type: ignore[assignment]
                    nxt, m = f61c.insert_coalesce_fused(st, self._fg_cache.get(u, []), pc)
                    self.coalesce_merges += m
                    self._fg_cache[u] = nxt
                    return pc, y
                if sym == -1:
                    pc = f61c.piece_fused_x0_pow(st, slot, frac, cnt)
                    y = f61c.apply_fused_piece(st, pc, slot, frac)  # type: ignore[assignment]
                    nxt, m = f61c.insert_coalesce_fused(st, self._fg_cache.get(u, []), pc)
                    self.coalesce_merges += m
                    self._fg_cache[u] = nxt
                    return pc, y
                if slot == 0:
                    pc, y = ("zero_ray", 0, 0), (0, frac)
                    nxt, m = f61c.insert_coalesce_fused(st, self._fg_cache.get(u, []), pc)
                    self.coalesce_merges += m
                    self._fg_cache[u] = nxt
                    return pc, y
            # General `child^{cnt}` with exact `O(log cnt)` `FixedGermJump`!
            cur_s, cur_f = slot, frac
            pc_acc: Tuple = ("ray", 0, 0)
            rem = cnt
            while rem > 0:
                self._check_budget()
                p1, y1 = self._eval_fg_rope(child, cur_s, cur_f, stats)
                jmp = self._try_piece_power_jump(p1, cur_s, cur_f, rem)
                if jmp is not None:
                    t_sk, pc_j, y_j = jmp
                    pc_acc = f61c.comp_fused_pieces(st, pc_acc, pc_j)
                    cur_s, cur_f = y_j
                    rem -= t_sk
                    self.h7_fg_run_jumps += 1
                    continue
                pc_acc = f61c.comp_fused_pieces(st, pc_acc, p1)
                cur_s, cur_f = y1
                rem -= 1
            pc, y = pc_acc, (cur_s, cur_f)
            nxt, m = f61c.insert_coalesce_fused(st, self._fg_cache.get(u, []), pc)
            self.coalesce_merges += m
            self._fg_cache[u] = nxt
            return pc, y

        stats[0] -= 1
        return super()._eval_fg_rope(u, slot, frac, stats)

    # =========================================================================
    # 5. MEMOIZED SUB-DAG ROUTING + `Conj` `BandNode` EVALUATION
    # =========================================================================

    def _eval_band_unit_shifted(
        self,
        node: BandNodeH7,  # type: ignore[override]
        acc_c: int,
        cur_f: int,
        cache: Dict[int, List[Tuple]],
        stats: List[int],
    ) -> Tuple[Tuple, int]:
        self._check_budget()
        st = self.st
        z = self._z_count(cur_f)
        lo = acc_c + node.z_lo
        hi = acc_c + node.z_hi
        if z < lo:
            self.h6_band_bypass_hits += 1
            p_id = st.concat(st.mk_run(0, z), st.mk_run(1, 1)) if z > 0 else st.mk_run(1, 1)
            return ("cell", 0, p_id, 0, p_id), cur_f
        if z >= hi:
            self.h6_band_bypass_hits += 1
            return ("zero_ray", hi, 0), cur_f

        if node.kind == "base":
            self.h6_band_route_hits += 1
            loc_f = self._shift_z(cur_f, acc_c) if acc_c > 0 else cur_f
            pc_loc, y_loc = super(h4mod.SymbolicCombSolver, self)._eval_core(node.gate, 0, loc_f, cache, stats)
            out_f = self._prepend_zeros_rope(y_loc[1], acc_c) if acc_c > 0 else y_loc[1]
            pc_out = self._shift_piece_pos_fast(pc_loc, acc_c) if acc_c > 0 else pc_loc
            return pc_out, out_f

        if node.kind == "conj":
            assert node.sub is not None
            loc_f = self._shift_z(cur_f, acc_c) if acc_c > 0 else cur_f
            pc1, (s1, f1) = self._eval_fg_rope(node.conj_M[0], 0, loc_f, stats)
            pc2, (s2, f2) = self._eval_band_node(node.sub, s1, f1, cache, stats)
            pc3, y3 = self._eval_fg_rope(node.conj_M[1], s2, f2, stats)
            pc_loc = f61c.comp_fused_pieces(st, f61c.comp_fused_pieces(st, pc1, pc2), pc3)
            out_f = self._prepend_zeros_rope(y3[1], acc_c) if acc_c > 0 else y3[1]
            pc_out = self._shift_piece_pos_fast(pc_loc, acc_c) if acc_c > 0 else pc_loc
            return pc_out, out_f

        # Memoized point/cell sub-DAG routing ONLY for localized overlapping `comp` nodes (width <= 24)!
        use_memo = (node.kind == "comp" and not node.disjoint and (node.z_hi - node.z_lo) <= 24)
        if use_memo:
            loc_f = self._shift_z(cur_f, acc_c) if acc_c > 0 else cur_f
            pcs = self._band_eval_cache.get(node.nid)
            if pcs is not None:
                for pc_loc in pcs:
                    y_loc = f61c.apply_fused_piece(st, pc_loc, 0, loc_f)
                    if y_loc is not None and y_loc[0] == 0:
                        self.h7_band_memo_hits += 1
                        out_f = self._prepend_zeros_rope(y_loc[1], acc_c) if acc_c > 0 else y_loc[1]
                        pc_out = self._shift_piece_pos_fast(pc_loc, acc_c) if acc_c > 0 else pc_loc
                        return pc_out, out_f
            # Evaluate in local coordinates (`acc_c = 0`) and cache piece!
            f_now = loc_f
            pc_acc: Optional[Tuple] = None
            for c, ch in node.children:
                zc = self._z_count(f_now)
                if zc < c + ch.z_lo:
                    self.h6_band_bypass_hits += 1
                    p_id = st.concat(st.mk_run(0, zc), st.mk_run(1, 1)) if zc > 0 else st.mk_run(1, 1)
                    pc_step: Tuple = ("cell", 0, p_id, 0, p_id)
                elif zc >= c + ch.z_hi:
                    self.h6_band_bypass_hits += 1
                    pc_step = ("zero_ray", c + ch.z_hi, 0)
                else:
                    pc_step, f_now = self._eval_band_unit_shifted(ch, c, f_now, cache, stats)  # type: ignore[arg-type]
                pc_acc = pc_step if pc_acc is None else f61c.comp_fused_pieces(st, pc_acc, pc_step)
            assert pc_acc is not None
            cur_lst = self._band_eval_cache.get(node.nid, [])
            if len(cur_lst) < 512:
                nxt, m = f61c.insert_coalesce_fused(st, cur_lst, pc_acc)
                self.coalesce_merges += m
                self._band_eval_cache[node.nid] = nxt
            out_f = self._prepend_zeros_rope(f_now, acc_c) if acc_c > 0 else f_now
            pc_out = self._shift_piece_pos_fast(pc_acc, acc_c) if acc_c > 0 else pc_acc
            return pc_out, out_f

        # Disjoint `comp`: zero cache pollution, direct O(depth) routing!
        f_now = cur_f
        pc_acc = None
        for c, ch in node.children:
            zc = self._z_count(f_now)
            c_tot = acc_c + c
            if zc < c_tot + ch.z_lo:
                self.h6_band_bypass_hits += 1
                p_id = st.concat(st.mk_run(0, zc), st.mk_run(1, 1)) if zc > 0 else st.mk_run(1, 1)
                pc_step = ("cell", 0, p_id, 0, p_id)
            elif zc >= c_tot + ch.z_hi:
                self.h6_band_bypass_hits += 1
                pc_step = ("zero_ray", c_tot + ch.z_hi, 0)
            else:
                pc_step, f_now = self._eval_band_unit_shifted(ch, c_tot, f_now, cache, stats)  # type: ignore[arg-type]
            pc_acc = pc_step if pc_acc is None else f61c.comp_fused_pieces(st, pc_acc, pc_step)
        assert pc_acc is not None
        return pc_acc, f_now

    def _eval_band_node(
        self,
        node: BandNodeH7,  # type: ignore[override]
        slot: int,
        frac: int,
        cache: Dict[int, List[Tuple]],
        stats: List[int],
    ) -> Tuple[Tuple, f61c.DetLCBitPoint]:
        self._check_budget()
        if slot >= node.R:
            self.h6_band_bypass_hits += 1
            return ("ray", node.R, 0), (slot, frac)
        if slot < node.s_lo:
            self.h6_band_bypass_hits += 1
            return (("zero_ray", 0, 0) if slot == 0 else ("cell", slot, 0, slot, 0)), (slot, frac)
        if node.is_unit:
            pc, out_f = self._eval_band_unit_shifted(node, 0, frac, cache, stats)
            return pc, (0, out_f)
        if slot == 0 and node.z_hi > 0 and self._z_count(frac) >= node.z_hi:
            self.h6_band_bypass_hits += 1
            return ("zero_ray", node.z_hi, 0), (0, frac)
        if node.kind == "conj":
            assert node.sub is not None
            pc1, (s1, f1) = self._eval_fg_rope(node.conj_M[0], slot, frac, stats)
            pc2, (s2, f2) = self._eval_band_node(node.sub, s1, f1, cache, stats)
            pc3, y3 = self._eval_fg_rope(node.conj_M[1], s2, f2, stats)
            return f61c.comp_fused_pieces(self.st, f61c.comp_fused_pieces(self.st, pc1, pc2), pc3), y3
        return super()._eval_band_node(node, slot, frac, cache, stats)

    # =========================================================================
    # 6. UPGRADED `_traverse_band_nt` (HANDLES `conj` LEAVES!) & `_eval_power_comb_orbit`
    # =========================================================================

    def _traverse_band_nt(
        self,
        node: BandNodeH7,  # type: ignore[override]
        base_shift: int,
        cur_f: int,
        rem: int,
        a_pre: int,
        req_pre: int,
        a_post: int,
        req_post: int,
        cache: Dict[int, List[Tuple]],
        stats: List[int],
    ) -> Tuple[int, Tuple, int, int, int, bool]:
        if node.kind == "conj":
            # Treat a unit-band `conj` node just like a `base` leaf during traversal!
            self._check_budget()
            st = self.st
            net_dz = -(a_pre + a_post)
            L_abs = base_shift + node.z_lo
            R_abs = base_shift + node.z_hi
            steps_used = 0
            pc_acc: Tuple = ("ray", 0, 0)
            f_now = cur_f
            min_zi = 10**18
            min_zm = 10**18
            exited = False
            while steps_used < rem:
                z_now = self._z_count(f_now)
                z1 = z_now - a_pre
                if (net_dz > 0 and z1 >= R_abs) or (net_dz < 0 and z1 < L_abs):
                    exited = True
                    break
                if z_now < req_pre:
                    break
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
            else:
                z1_end = self._z_count(f_now) - a_pre
                if (net_dz > 0 and z1_end >= R_abs) or (net_dz < 0 and z1_end < L_abs):
                    exited = True
            return (steps_used, pc_acc, f_now, min_zi, min_zm, exited)
        return super()._traverse_band_nt(node, base_shift, cur_f, rem, a_pre, req_pre, a_post, req_post, cache, stats)

    def _eval_power_comb_orbit(
        self,
        base_g: int,
        total_steps: int,
        slot: int,
        frac: int,
        cache: Dict[int, List[Tuple]],
        stats: List[int],
    ) -> Tuple[Tuple, f61c.DetLCBitPoint]:
        bf = self._get_band_form(base_g, cache, stats)
        st = self.st

        # Case 1: `BandForm` with unit-band `C`
        if bf is not None and bf.C is not None and bf.C.is_unit:
            zL = self.fg.z_node[bf.R_L[0]]
            zR = self.fg.z_node[bf.R_R[0]]
            if self._is_usable_zray_val(zL) and self._is_usable_zray_val(zR):
                a_pre, req_pre = zL[0], self._req_z_stay_unit(zL)
                a_post, req_post = zR[0], self._req_z_stay_unit(zR)
                net_dz = -(a_pre + a_post)
                cur_s, cur_f = slot, frac
                pc_total: Tuple = ("ray", 0, 0)
                rem = total_steps
                bn: BandNodeH7 = bf.C  # type: ignore[assignment]
                while rem > 0:
                    self._check_budget()
                    if cur_s == 0:
                        z_cur = self._z_count(cur_f)
                        z1 = z_cur - a_pre
                        if net_dz != 0 and z_cur >= req_pre and z1 < bn.z_lo and z1 >= req_post:
                            if net_dz > 0:
                                t_skip = min(rem, (bn.z_lo - 1 - z1) // net_dz + 1)
                            else:
                                z_floor = max(req_pre, req_post + a_pre)
                                t_skip = min(rem, (z_cur - z_floor) // (-net_dz) + 1) if z_cur >= z_floor else 0
                            if t_skip >= 2:
                                p_in = st.concat(st.mk_run(0, z_cur), st.mk_run(1, 1)) if z_cur > 0 else st.mk_run(1, 1)
                                z_out = z_cur + t_skip * net_dz
                                p_out = st.concat(st.mk_run(0, z_out), st.mk_run(1, 1)) if z_out > 0 else st.mk_run(1, 1)
                                pc_jmp = f61c.normalize_fused_piece(st, ("cell", 0, p_in, 0, p_out))
                                cur_f = self._shift_z(cur_f, -t_skip * net_dz)
                                pc_total = f61c.comp_fused_pieces(st, pc_total, pc_jmp)
                                rem -= t_skip
                                self.comb_orbit_jumps += 1
                                self.h6_band_steps_skipped += t_skip
                                continue
                        if net_dz != 0 and z_cur >= req_pre and z1 >= bn.z_hi and z1 >= req_post:
                            if net_dz > 0:
                                t_skip = rem
                            else:
                                z_floor = max(req_pre, req_post + a_pre, bn.z_hi + a_pre)
                                t_skip = min(rem, (z_cur - z_floor) // (-net_dz) + 1) if z_cur >= z_floor else 0
                            if t_skip >= 2:
                                req_z_all = max(req_pre, req_post + a_pre, bn.z_hi + a_pre)
                                if net_dz < 0:
                                    req_z_all = max(req_z_all, req_z_all + (t_skip - 1) * (-net_dz))
                                pc_jmp = ("zero_ray", req_z_all, -t_skip * net_dz)
                                cur_f = self._shift_z(cur_f, -t_skip * net_dz)
                                pc_total = f61c.comp_fused_pieces(st, pc_total, pc_jmp)
                                rem -= t_skip
                                self.comb_orbit_jumps += 1
                                self.h6_band_steps_skipped += t_skip
                                continue
                        if net_dz != 0 and z_cur >= req_pre and bn.z_lo <= z1 < bn.z_hi:
                            t_sub, pc_sub, f_sub, _, _, _ = self._traverse_band_nt(
                                bn, 0, cur_f, rem, a_pre, req_pre, a_post, req_post, cache, stats
                            )
                            if t_sub >= 1:
                                pc_total = f61c.comp_fused_pieces(st, pc_total, pc_sub)
                                cur_f = f_sub
                                rem -= t_sub
                                if t_sub >= 2:
                                    self.comb_orbit_jumps += 1
                                continue
                    pc1, y1 = self._eval_core(base_g, cur_s, cur_f, cache, stats)
                    jmp = self._try_piece_power_jump(pc1, cur_s, cur_f, rem)
                    if jmp is not None:
                        t_sk, pc_j, y_j = jmp
                        pc_total = f61c.comp_fused_pieces(st, pc_total, pc_j)
                        cur_s, cur_f = y_j
                        rem -= t_sk
                        self.germ_jumps += 1
                        self.h6_band_steps_skipped += t_sk
                        continue
                    pc_total = f61c.comp_fused_pieces(st, pc_total, pc1)
                    cur_s, cur_f = y1
                    rem -= 1
                return pc_total, (cur_s, cur_f)

        # Case 2: Any other `base_g` (`bf.C is None`, non-unit `bf.C`, or non-`BandForm`):
        # Run exact orbit loop with full `FixedGermJump` (zero_ray + ray + contracting/expanding cell)!
        cur_s, cur_f = slot, frac
        pc_total = ("ray", 0, 0)
        rem = total_steps
        while rem > 0:
            self._check_budget()
            pc1, y1 = self._eval_core(base_g, cur_s, cur_f, cache, stats)
            jmp = self._try_piece_power_jump(pc1, cur_s, cur_f, rem)
            if jmp is not None:
                t_sk, pc_j, y_j = jmp
                pc_total = f61c.comp_fused_pieces(st, pc_total, pc_j)
                cur_s, cur_f = y_j
                rem -= t_sk
                self.germ_jumps += 1
                self.h6_band_steps_skipped += t_sk
                continue
            pc_total = f61c.comp_fused_pieces(st, pc_total, pc1)
            cur_s, cur_f = y1
            rem -= 1
        return pc_total, (cur_s, cur_f)

    def _eval_core(
        self,
        k: int,
        slot: int,
        frac: int,
        cache: Dict[int, List[Tuple]],
        stats: List[int],
    ) -> Tuple[Tuple, f61c.DetLCBitPoint]:
        self._check_budget()
        if self._in_analysis or k == 0:
            return super(h4mod.SymbolicCombSolver, self)._eval_core(k, slot, frac, cache, stats)

        st = self.st
        fg = self.fg
        stats[0] += 1

        # 0. Exact O(1) free-group identity elimination
        cf = fg.canon(k)[0]
        if cf == 0:
            self.h6_fg_id_hits += 1
            return ("ray", 0, 0), (slot, frac)

        # 1. Flat cache hit
        pcs = cache.get(k)
        if pcs is not None:
            for pc in pcs:
                y = f61c.apply_fused_piece(st, pc, slot, frac)
                if y is not None:
                    return pc, y

        # 2. Exact O(1) free-group reduced `top_node` / `z_node` ray shortcuts!
        d_top, r_top = fg.top_node[cf]
        if slot >= r_top:
            pc = ("ray", r_top, d_top)
            y = (slot + d_top, frac)
            self.ray_shortcuts += 1
            nxt, m = f61c.insert_coalesce_fused(st, cache.get(k, []), pc)
            self.coalesce_merges += m
            cache[k] = nxt
            self.per_gate_misses[k] = self.per_gate_misses.get(k, 0) + 1
            return pc, y
        if slot == 0:
            a_z, p_z = fg.z_node[cf]
            req_z = max(0, -p_z)
            if a_z <= req_z:
                ok_z = (req_z == 0) or (frac != 0 and st.first_sym[frac] == 0 and st.first_cnt[frac] >= req_z)
                if ok_z:
                    pc = ("zero_ray", req_z, a_z)
                    y = f61c.apply_fused_piece(st, pc, 0, frac)  # type: ignore[assignment]
                    self.ray_shortcuts += 1
                    nxt, m = f61c.insert_coalesce_fused(st, cache.get(k, []), pc)
                    self.coalesce_merges += m
                    cache[k] = nxt
                    self.per_gate_misses[k] = self.per_gate_misses.get(k, 0) + 1
                    return pc, y

        # 3. WEAPON A: General `m`-ary Conjugated Power Tower `H = W_L ; G^T ; W_R`!
        pdesc = self._get_conj_pow_desc(k)
        if pdesc is not None:
            pcL, (s1, f1) = self._eval_chain(pdesc.L_facs, slot, frac, cache, stats)
            pcPow, (s2, f2) = self._eval_power_comb_orbit(pdesc.base_g, pdesc.power, s1, f1, cache, stats)
            pcR, y = self._eval_chain(pdesc.R_facs, s2, f2, cache, stats)
            pc = f61c.comp_fused_pieces(st, f61c.comp_fused_pieces(st, pcL, pcPow), pcR)
            self.conj_pow_jumps += 1
            nxt, m = f61c.insert_coalesce_fused(st, cache.get(k, []), pc)
            self.coalesce_merges += m
            cache[k] = nxt
            self.per_gate_misses[k] = self.per_gate_misses.get(k, 0) + 1
            return pc, y

        # 4. WEAPON B: Short nested-cost free-group canonical word direct eval!
        if fg.cost_node[cf] <= 32 and self.words[abs(k)][0] == "cat":
            self.h6_fg_eval_hits += 1
            return self._eval_fg_rope(cf, slot, frac, stats)

        # 5. WEAPON C (HIGHWAY #7): Open-Residual Seam-Crossing `BandForm(R_L, C, R_R)`!
        bf = self._get_band_form(k, cache, stats)
        if bf is not None and bf.C is not None:
            rl_u, rr_u = bf.R_L[0], bf.R_R[0]
            if fg.cost_node[rl_u] <= 48 and fg.cost_node[rr_u] <= 48:
                pc1, (s1, f1) = self._eval_fg_rope(rl_u, slot, frac, stats) if rl_u != 0 else (("ray", 0, 0), (slot, frac))
                pc2, (s2, f2) = self._eval_band_node(bf.C, s1, f1, cache, stats)  # type: ignore[arg-type]
                pc3, y = self._eval_fg_rope(rr_u, s2, f2, stats) if rr_u != 0 else (("ray", 0, 0), (s2, f2))
                pc = f61c.comp_fused_pieces(st, f61c.comp_fused_pieces(st, pc1, pc2), pc3)
                return pc, y

        # 6. Highway #5 + FusedDetLCRangeTable fallback
        stats[0] -= 1
        return super(h6mod.BandSLPSolver, self)._eval_core(k, slot, frac, cache, stats)


# =============================================================================
# 7. `HybridH7Net`: `HybridH7Solver` + ConjPow-Preserving `HighRayClamp` + Any Schedule
# =============================================================================

class HybridH7Net(h6mod.HybridH6Mode2Net):
    """Exact Hybrid `Highway #7 (Seam-Crossing BandSLP + m-ary ConjPow + Cell FixedGermJump
    + Memoized Sub-DAG Routing) + ConjPow-Preserving HighRayClamp (Mode 2) + Any Schedule`."""

    def __init__(
        self,
        tm: Any,
        sched: str = "se_dpn",
        time_cap_s: float = 4.5,
        op_cap: int = 250_000,
        qmode: int = 2,
        use_strip_cat: bool = True,
    ) -> None:
        self.qmode = qmode
        self.use_strip_cat = use_strip_cat
        self.sched_name = sched
        self._ft: Optional[HybridH7Solver] = None
        self._fixes_memo: Dict[int, bool] = {}
        self._clamp_memo: Dict[int, Tuple[int, int]] = {}
        self.loops_erased = 0
        self.clamps_fixes_id = 0
        self.clamps_shift_pos = 0
        self.clamps_shift_x = 0
        self.clamps_strip_cat = 0
        self.clamps_conjpow_preserved = 0
        self.nontrivial_highray = 0
        self.cert_ops = 0
        b52d.FastDyadicSkip.__init__(self, tm)
        self._ft = HybridH7Solver(self.words, time_cap_s=time_cap_s, op_cap=op_cap)

    def _is_certified_fixes_ge_one(self, w: int) -> bool:
        if w == 0:
            return True
        hit = self._fixes_memo.get(w)
        if hit is not None:
            return hit
        ft = self._ft
        assert ft is not None
        # O(1) exact free-group `top_node` check FIRST!
        cf = ft.fg.canon(w)[0]
        if cf == 0:
            self._fixes_memo[w] = True
            return True
        d_top, r_top = ft.fg.top_node[cf]
        if d_top != 0:
            self._fixes_memo[w] = False
            return False
        if r_top <= 1:
            self._fixes_memo[w] = True
            return True
        if r_top > 33:
            self._fixes_memo[w] = False
            return False
        s, ok, stats = 1, False, [0, 0, 0]
        prev_cert = ft._in_cert
        ft._in_cert = True
        try:
            while s <= 32:
                pc, _ = ft._eval_core(w, s, 0, ft.cache, stats)
                if pc[0] == "ray":
                    ok = pc[1] <= s and pc[2] == 0
                    break
                if pc[0] == "cell" and pc[1] == s and pc[2] == 0 and pc[3] == s and pc[4] == 0:
                    s += 1
                    continue
                ok = False
                break
        finally:
            ft._in_cert = prev_cert
        self.cert_ops += stats[0]
        self._fixes_memo[w] = ok
        return ok

    def _check_pure_highray_shift(self, w_out: int) -> Optional[int]:
        if w_out == 0:
            return 0
        ft = self._ft
        assert ft is not None
        cf = ft.fg.canon(w_out)[0]
        if cf == 0:
            return 0
        d_top, r_top = ft.fg.top_node[cf]
        stats = [0, 0, 0]
        prev_cert = ft._in_cert
        ft._in_cert = True
        try:
            if d_top >= 0:
                if r_top <= 1:
                    return d_top
                if r_top > 33:
                    return None
                s = 1
                while s <= 32:
                    pc, _ = ft._eval_core(w_out, s, 0, ft.cache, stats)
                    if pc[0] == "ray":
                        self.cert_ops += stats[0]
                        return d_top if (pc[1] <= s and pc[2] == d_top) else None
                    if pc[0] == "cell" and pc[1] == s and pc[2] == 0 and pc[3] == s + d_top and pc[4] == 0:
                        s += 1
                        continue
                    self.cert_ops += stats[0]
                    return None
                self.cert_ops += stats[0]
                return None
            else:
                m = -d_top
                if m > 32 or r_top > 33:
                    return None
                s = 1
                while s <= 33:
                    pc, _ = ft._eval_core(w_out, s, 0, ft.cache, stats)
                    if s <= m:
                        if pc[0] == "cell" and pc[1] == s and pc[2] == 0 and pc[3] == 0 and hqv._is_zeros_then_one(ft.st, pc[4], m - s):
                            s += 1
                            continue
                        self.cert_ops += stats[0]
                        return None
                    else:
                        if pc[0] == "ray":
                            self.cert_ops += stats[0]
                            return d_top if (pc[1] <= s and pc[2] == d_top) else None
                        if pc[0] == "cell" and pc[1] == s and pc[2] == 0 and pc[3] == s + d_top and pc[4] == 0:
                            s += 1
                            continue
                        self.cert_ops += stats[0]
                        return None
                self.cert_ops += stats[0]
                return None
        finally:
            ft._in_cert = prev_cert

    def _highray_clamp(self, w_out: int) -> int:
        if self._ft is None or self._is_primitive_canonical(w_out):
            return w_out
        hit = self._clamp_memo.get(w_out)
        if hit is not None:
            wn, kind = hit
            if kind == 1: self.clamps_fixes_id += 1
            elif kind == 2: self.clamps_shift_pos += 1
            elif kind == 3: self.clamps_shift_x += 1
            elif kind == 4: self.clamps_strip_cat += 1
            elif kind == 5: self.nontrivial_highray += 1
            return wn

        # Rules 2.1 / 2.2: Complete collapse to a primitive shift `0` / `shift(sh)` ALWAYS helps!
        sh = self._check_pure_highray_shift(w_out)
        if sh is not None:
            if sh == 0:
                self.clamps_fixes_id += 1
                self._clamp_memo[w_out] = (0, 1)
                return 0
            if sh > 0:
                wn = self.shift(sh)
                self.clamps_shift_pos += 1
                self._clamp_memo[w_out] = (wn, 2)
                return wn
            wn = -self.shift(-sh)
            self.clamps_shift_x += 1
            self._clamp_memo[w_out] = (wn, 3)
            return wn

        if not self.use_strip_cat:
            self.nontrivial_highray += 1
            self._clamp_memo[w_out] = (w_out, 5)
            return w_out

        # Fast ConjPow- & BandForm-Preserving Guard on Rule 2.3 (partial `strip_cat`):
        ft = self._ft
        cf_out = ft.fg.canon(w_out)[0]
        if self.words[abs(w_out)][0] == "cat" and ft.fg.length[cf_out] >= 48:
            if ft._get_conj_pow_desc(w_out) is not None:
                self.clamps_conjpow_preserved += 1
                self.nontrivial_highray += 1
                self._clamp_memo[w_out] = (w_out, 5)
                return w_out
            bf_out = ft._bf_memo.get(w_out)
            if bf_out is not None and bf_out.C is not None:
                self.clamps_conjpow_preserved += 1
                self.nontrivial_highray += 1
                self._clamp_memo[w_out] = (w_out, 5)
                return w_out

        return super()._highray_clamp(w_out)
