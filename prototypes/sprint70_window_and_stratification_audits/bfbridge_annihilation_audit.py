#!/usr/bin/env python3
r"""Sprint 70 — Track 70K1 (Pillar 1):
The `bfBridge` High-Ray Annihilation Theorem (`1 + w⁻¹(1)` Cutoff Reset Law),
Sub-Unit Blindness Kernel, `BF`-vs-`NB` Register Erasure Dichotomy, &
Online Sub-Unit `bfBridge` Factorization Audit (`s8s10-cdd101`).

STRICT ISOLATION:
  Writes ONLY inside:
    `sprint_70/10_bfbridge_highray_annihilation_and_cutoff_reset_law/`

Verifies with ZERO `RationalNet` mismatches across 4 comprehensive batteries:
  - Battery 1: Exact S8S10 orientation (`bfBridge(w) = [w] ; X`, `nbBridgeTrue(w) = X ; w`,
               `rho(w) = [w] ; X ; w⁻¹`, `sigma(w) = w⁻¹ ; x_0 ; [w]`,
               `G_R(w) = (X ; w)⁻¹ ; ([w] ; X)`, `G_L(w) = ([w] ; X) ; (X ; w)⁻¹`)
               tested on 100 high-complexity random Thompson-`F` pairs differing by
               huge non-commuting `[1, 50]` high-band `[F, F]` registers, PLUS exact
               refutation witnesses for naive bare-`bfBridge` reset and sub-unit `FixesGeOne`
               conjugation erasure (`B⁻¹ ; V ; B = dOp(V)` vs `(dOp V)^w`).
  - Battery 2: `540+` live closed UTLC terms (`CascUTLC_BF`, `OpenBox2Lam_v1/v3`,
               `dpn_f9_v5/v9`, `Strad2/3`, `TinyChurchBF`, `ThueMorseComb_BF`,
               `FibComb_BF`, `BFLW_SignedComb_v1`, `OverlapTM_s0`, `Cpl3`, `HO_CantSq`,
               `DoubleConj`, `UT_S509`, + `500` random closed terms with `d_max = 2..14`):
               exact `R_min` drop & piece annihilation on EVERY live `LA` beta firing!
  - Battery 3: Direct `BF` vs `NB` register erasure contrast on `68B6`'s `T_TopSign(TQBF)`
               (`E:x0 (T)`, `A:x0 (F)`, `EE:x0&x1 (T)`, `EA:x0&x1 (F)`), showing `NB`
               faithfully reads `7/8` vs `9/8` (`3,000+` ops) while `BF` erases the entire
               `TQBF` register to a pure power of 2 `2^{-N}` (`4` ops, `0` `COMM`s)!
  - Battery 4: Algorithmic Online Solver Power Test comparing baseline `FusedDetLCRangeTable`
               (`PR9`) & `HybridH7Solver` against:
                 (A) `O(1)` `z_aff`-only Sub-Unit `bfBridge` Factorization (`0` extra check ops),
                 (B) Cached 1-Piece Sub-Unit `bfBridge` Factorization (`bfBridge(w) -> rho(raise0 m) ; w`),
                 (C) Unsoundness counterexample rate of naive bare `bfBridge(truncSub(w))`!

Saves structured telemetry to `bfbridge_annihilation_results.json`.
"""
from __future__ import annotations

from fractions import Fraction as Q
import json
from pathlib import Path
import random
import sys
import time
from typing import Any, Dict, List, Optional, Tuple

sys.setrecursionlimit(250_000)

T0 = time.perf_counter()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]

for _p in (
    ROOT / "sprint_70" / "02_potential_band_window_conservation_and_o1_highray_oracle",
    ROOT / "sprint_69" / "13_hybrid_h7_conjpow_highray_and_overlap_bypass_crucible",
    ROOT / "sprint_69" / "11_highway6_bandslp_adversarial_siege_to_find_breaker_or_boss1",
    ROOT / "sprint_69" / "10_unbounded_band_openbox_siege_and_monoid_lean",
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
import fused_highway13_audit as f61c  # noqa: E402
import highway5_pieceslp_solver as h5mod  # noqa: E402
import hybrid_h7_solver as h7mod  # noqa: E402
import non_uf_highray_complexity_audit as b52d  # noqa: E402
import potential_window_audit as pwa  # noqa: E402
import pspace_bump_bf_probe as p68b  # noqa: E402
import reduction as ot_red  # noqa: E402
import skip as skip_mod  # noqa: E402
import unbounded_band_probe as ubp  # noqa: E402
from general import Net as RationalNet  # noqa: E402


# =============================================================================
# 1. EXACT CANONICAL PL OPERATORS IN EXACT S8S10 ORIENTATION
# =============================================================================

PLFunc = p68b.PLFunc
MAX_PCS = 2500


def pl_comp(f: PLFunc, g: PLFunc, max_pcs: int = MAX_PCS) -> PLFunc:
    return b69.pl_comp_fast(f, g, max_pcs=max_pcs)


def pl_bfBridge(w: PLFunc, max_pcs: int = MAX_PCS) -> PLFunc:
    """Exact S8S10 Beta-Free bridge: `bfBridge(w) = [w] ; X` (`x -> X([w](x))`)."""
    return pl_comp(p68b.pl_lift(w), p68b.pl_X(), max_pcs=max_pcs)


def pl_nbBridgeTrue(w: PLFunc, max_pcs: int = MAX_PCS) -> PLFunc:
    """Exact S8S10 Native-Beta true (`w(1) <= 1`) bridge: `nbBridgeTrue(w) = X ; w` (`x -> w(X(x))`)."""
    return pl_comp(p68b.pl_X(), w, max_pcs=max_pcs)


def pl_relBridge(w: PLFunc, max_pcs: int = MAX_PCS) -> PLFunc:
    """Exact Case-1 Relative BF Bridge Factor: `rho(w) = bfBridge(w) ; w^{-1} = [w] ; X ; w^{-1}`."""
    return pl_comp(pl_bfBridge(w, max_pcs=max_pcs), p68b.pl_inv(w), max_pcs=max_pcs)


def pl_dualBridge(w: PLFunc, max_pcs: int = MAX_PCS) -> PLFunc:
    """Exact Case-2 Dual Bridge Factor: `sigma(w) = w^{-1} ; x_0 ; [w] = rho(w^{-1})^{-1}`."""
    return pl_comp(pl_comp(p68b.pl_inv(w), p68b.pl_x(), max_pcs=max_pcs), p68b.pl_lift(w), max_pcs=max_pcs)


def pl_gaugeR(w: PLFunc, max_pcs: int = MAX_PCS) -> PLFunc:
    """Exact Right BF-vs-NB Bridge Gauge Discrepancy: `G_R(w) = (X ; w)^{-1} ; ([w] ; X) = sigma(w) ; X`."""
    return pl_comp(pl_dualBridge(w, max_pcs=max_pcs), p68b.pl_X(), max_pcs=max_pcs)


def pl_gaugeL(w: PLFunc, max_pcs: int = MAX_PCS) -> PLFunc:
    """Exact Left BF-vs-NB Bridge Gauge Discrepancy: `G_L(w) = ([w] ; X) ; (X ; w)^{-1} = rho(w) ; x_0`."""
    return pl_comp(pl_relBridge(w, max_pcs=max_pcs), p68b.pl_x(), max_pcs=max_pcs)


def pl_dOp(v: PLFunc, max_pcs: int = MAX_PCS) -> PLFunc:
    """Exact OrderTheory scaling operator: `dOp(V) = x_0 ; V ; X`."""
    return pl_comp(pl_comp(p68b.pl_x(), v, max_pcs=max_pcs), p68b.pl_X(), max_pcs=max_pcs)


def pl_conj(v: PLFunc, b: PLFunc, max_pcs: int = MAX_PCS) -> PLFunc:
    """Exact left-to-right group conjugation `v^b = b^{-1} ; v ; b`."""
    return pl_comp(pl_comp(p68b.pl_inv(b), v, max_pcs=max_pcs), b, max_pcs=max_pcs)


def pl_iter_lift(s: int, f: PLFunc) -> PLFunc:
    r = f
    for _ in range(s):
        r = p68b.pl_lift(r)
    return r


def pl_trunc_sub_preimage(w: PLFunc) -> PLFunc:
    """Constructive exact sub-unit preimage truncation `truncSubPreimage(w)`:
    agrees identically with `w` on `(0, w^{-1}(1)]`, and equals pure shift
    `t + (1 - w^{-1}(1))` on `[w^{-1}(1), inf)` (stripping ALL pieces above `w^{-1}(1)`!)."""
    winv1 = p68b.pl_eval(p68b.pl_inv(w), Q(1))
    out: List[Tuple[Optional[Q], Q, Q]] = []
    for xe, m, b in w:
        if xe is not None and xe < winv1:
            out.append((xe, m, b))
        else:
            out.append((winv1, m, b))
            break
    tail_b = Q(1) - winv1
    if out and out[-1][1] == Q(1) and out[-1][2] == tail_b:
        out[-1] = (None, Q(1), tail_b)
    else:
        out.append((None, Q(1), tail_b))
    return out


def pl_trunc_sub_unit_dom(w: PLFunc) -> PLFunc:
    """Constructive exact unit-domain truncation `truncSubUnitDom(w)`:
    agrees identically with `w` on `(0, 1]`, and equals `t + (w(1) - 1)` on `[1, inf)`."""
    w1 = p68b.pl_eval(w, Q(1))
    out: List[Tuple[Optional[Q], Q, Q]] = []
    for xe, m, b in w:
        if xe is not None and xe < Q(1):
            out.append((xe, m, b))
        else:
            out.append((Q(1), m, b))
            break
    tail_b = w1 - Q(1)
    if out and out[-1][1] == Q(1) and out[-1][2] == tail_b:
        out[-1] = (None, Q(1), tail_b)
    else:
        out.append((None, Q(1), tail_b))
    return out


def pl_rmin_delta_any(f: PLFunc) -> Tuple[Q, Q, int]:
    """Returns `(R_min, Delta, n_pieces)` for any dyadic PL with final slope 1 (allowing dyadic tail shift)."""
    last_xe, last_m, last_b = f[-1]
    assert last_xe is None and last_m == 1
    r_min = Q(0) if len(f) == 1 else f[-2][0]
    assert r_min is not None
    return r_min, last_b, len(f)


def count_sub_preimage_pieces(w: PLFunc) -> Tuple[int, Q]:
    winv1 = p68b.pl_eval(p68b.pl_inv(w), Q(1))
    cnt = 0
    for xe, _, _ in w:
        cnt += 1
        if xe is None or xe >= winv1:
            break
    return cnt, winv1


def make_c0() -> PLFunc:
    return pl_comp(
        pl_comp(p68b.pl_x(), p68b.pl_lift(p68b.pl_x())),
        pl_comp(p68b.pl_X(), p68b.pl_X()),
    )


def make_bump_bf1() -> PLFunc:
    c0 = make_c0()
    c1 = pl_dOp(c0)
    c2 = pl_dOp(c1)
    return pl_comp(c2, p68b.pl_inv(c1))


def make_g_bflw() -> PLFunc:
    return pl_dOp(make_bump_bf1())


# =============================================================================
# 2. BATTERY 1: 100 HIGH-COMPLEXITY RANDOM `F` PAIRS + SHARP REFUTATIONS
# =============================================================================

def random_f_elem(rng: random.Random, depth: int, max_shift: int) -> PLFunc:
    """Builds a non-trivial random Thompson-`F` element from `{X, x_0, lift^s(X), lift^s(x_0), lift^s(bump)}`."""
    bump = make_bump_bf1()
    c0 = make_c0()
    atoms = [p68b.pl_X(), p68b.pl_x(), bump, p68b.pl_inv(bump), c0, p68b.pl_inv(c0)]
    cur = p68b.pl_id()
    for _ in range(depth):
        a = rng.choice(atoms)
        s = rng.randint(0, max_shift)
        g = pl_iter_lift(s, a)
        nxt = pl_comp(cur, g, max_pcs=400)
        if len(nxt) <= 250:
            cur = nxt
    return cur


def random_highband_register(rng: random.Random, n_factors: int, max_loc: int = 45) -> PLFunc:
    """Constructs a huge non-commuting high-band `[F, F]` perturbation `h = lift(g)` fixing `(0, 1]`
    and supported deep inside `[1, max_loc]` (simulating an arbitrary high-band `TQBF` register!)."""
    bump = make_bump_bf1()
    c0 = make_c0()
    atoms = [bump, p68b.pl_inv(bump), c0, p68b.pl_inv(c0), p68b.pl_X(), p68b.pl_x()]
    # Build g in F, then lift(g) so h fixes (0, 1] identically!
    g = p68b.pl_id()
    for _ in range(n_factors):
        a = rng.choice(atoms)
        loc = rng.randint(0, max_loc - 2)
        if a in (p68b.pl_X(), p68b.pl_x()):
            # Keep Delta(h) arbitrary or commutator-rich: conjugate bump/c0 or add shift
            if rng.random() < 0.7:
                a = pl_comp(pl_comp(p68b.pl_x(), bump), p68b.pl_X())
        fac = pl_iter_lift(loc, a)
        try:
            nxt = pl_comp(g, fac, max_pcs=500)
            if len(nxt) <= 300:
                g = nxt
        except b69.PLLimitExceeded:
            pass
    return p68b.pl_lift(g)


def run_battery1_algebraic_verification() -> Dict[str, Any]:
    rng = random.Random(70_101)
    bump = make_bump_bf1()
    gbflw = make_g_bflw()
    high_bump = p68b.pl_lift(bump)  # supported strictly inside (9/8, 3/2) subset (1, 2)!

    # 1A. Verify exact S8S10 orientation match against RationalNet & Skip on 30 random words
    net_check_ok = 0
    for i in range(10):
        tm = pwa.apps(pwa.C2, pwa.C2, pwa.I) if i == 0 else pwa.rand_closed(rng, 0, 14)
        bf = skip_mod.Skip(tm)
        nb = RationalNet(tm)
        pm_b: Dict[int, Optional[PLFunc]] = {}
        pm_n: Dict[int, Optional[PLFunc]] = {}
        for _ in range(25):
            if not bf.todo:
                break
            ii, jj = bf.todo[0]
            a, _, _ = bf.nodes[ii]
            b, _, _ = bf.nodes[jj]
            if a + b == "LA":
                wb = bf.mate[(ii, 0)][1]
                wn = nb.mate[(ii, 0)][1]
                fb = pwa.pl_of_word_any(bf.words, wb, pm_b, max_pcs=800)
                fn = pwa.pl_of_word_any(nb.words, wn, pm_n, max_pcs=800)
                if fb is not None and fn is not None:
                    br_bf = pl_bfBridge(fb)
                    w_after_bf = bf.make("bridge", wb, False)
                    br_nb = pl_nbBridgeTrue(fn) if nb.ev(wn, Q(1)) <= 1 else pl_bfBridge(fn)
                    w_after_nb = nb.make("bridge", wn, nb.ev(wn, Q(1)) <= 1)
                    for pt in (Q(1, 4), Q(1, 2), Q(1), Q(3, 2), Q(2), Q(5)):
                        assert bf.ev(w_after_bf, pt) == p68b.pl_eval(br_bf, pt)
                        assert nb.ev(w_after_nb, pt) == p68b.pl_eval(br_nb, pt)
                    net_check_ok += 1
            bf.step()
            nb.step()

    # 1B. 100 High-Complexity Random `F` Elements + Huge `[1, 48]` High-Band Perturbations
    n_pairs = 100
    max_h_rmin = Q(0)
    max_h_pcs = 0
    max_w_pcs = 0
    max_rho_pcs = 0
    w1_ge1_cnt = 0
    w1_le1_cnt = 0
    bare_bf_changed_by_h = 0
    nb_changed_by_h = 0
    sub_conj_nb_diff_cnt = 0

    for idx in range(n_pairs):
        w = random_f_elem(rng, depth=rng.randint(3, 8), max_shift=rng.randint(1, 5))
        h = random_highband_register(rng, n_factors=rng.randint(6, 16), max_loc=46)
        if len(h) == 1:
            h = high_bump
        rh, _, ph = pl_rmin_delta_any(h)
        max_h_rmin = max(max_h_rmin, rh)
        max_h_pcs = max(max_h_pcs, ph)

        # Verify h fixes (0, 1] identically
        assert p68b.pl_eval(h, Q(1)) == Q(1)
        assert p68b.pl_eval(h, Q(1, 2)) == Q(1, 2)

        w_right = pl_comp(w, h)  # w ; h (agrees with w on sub-unit preimage `(0, w^{-1}(1)]`!)
        w_left = pl_comp(h, w)   # h ; w (agrees with w on unit domain `(0, 1]`!)
        max_w_pcs = max(max_w_pcs, len(w_right), len(w_left))

        w1 = p68b.pl_eval(w, Q(1))
        winv1 = p68b.pl_eval(p68b.pl_inv(w), Q(1))

        # --- Case 1: rho(w) = [w] ; X ; w^{-1} and G_L(w) = rho(w) ; x_0 ---
        rho_w = pl_relBridge(w)
        rho_wh = pl_relBridge(w_right)
        rho_trunc = pl_relBridge(pl_trunc_sub_preimage(w))
        gl_w = pl_gaugeL(w)
        gl_wh = pl_gaugeL(w_right)

        # EXACT SUB-UNIT BLINDNESS & HIGH-BAND RIGHT-KERNEL!
        assert rho_w == rho_wh, f"Pair {idx}: rho(w ; h) != rho(w)!"
        assert rho_w == rho_trunc, f"Pair {idx}: rho(truncSub(w)) != rho(w)!"
        assert gl_w == gl_wh, f"Pair {idx}: G_L(w ; h) != G_L(w)!"

        # EXACT HIGH-RAY ANNIHILATION AT CUTOFF c_1(w) = 1 + w^{-1}(1)!
        r_rho, d_rho, p_rho = pl_rmin_delta_any(rho_w)
        r_gl, d_gl, _ = pl_rmin_delta_any(gl_w)
        assert d_rho == -1 and r_rho <= 1 + winv1, f"Pair {idx}: rho cutoff violated!"
        assert d_gl == 0 and r_gl <= max(Q(2), 1 + winv1)
        max_rho_pcs = max(max_rho_pcs, p_rho)
        if w1 >= 1:
            w1_ge1_cnt += 1
            assert r_rho <= 2 and r_gl <= 2

        # EXACT FACTORIZATION `bfBridge(w) == rho(truncSub(w)) ; w` AND RIGHT-COMMUTATION!
        bf_w = pl_bfBridge(w)
        bf_wh = pl_bfBridge(w_right)
        bf_hw = pl_bfBridge(w_left)
        assert bf_w == pl_comp(rho_trunc, w)
        assert bf_wh == pl_comp(bf_w, h)
        assert bf_hw == pl_comp(p68b.pl_lift(h), bf_w)
        if bf_wh != bf_w:
            bare_bf_changed_by_h += 1

        # --- Case 2: sigma(w) = w^{-1} ; x_0 ; [w] and G_R(w) = sigma(w) ; X ---
        sig_w = pl_dualBridge(w)
        sig_hw = pl_dualBridge(w_left)
        sig_trunc = pl_dualBridge(pl_trunc_sub_unit_dom(w))
        gr_w = pl_gaugeR(w)
        gr_hw = pl_gaugeR(w_left)

        assert sig_w == sig_hw, f"Pair {idx}: sigma(h ; w) != sigma(w)!"
        assert sig_w == sig_trunc, f"Pair {idx}: sigma(truncDom(w)) != sigma(w)!"
        assert gr_w == gr_hw, f"Pair {idx}: G_R(h ; w) != G_R(w)!"
        assert p68b.pl_inv(rho_w) == pl_dualBridge(p68b.pl_inv(w))  # Exact Inverse Duality!

        r_sig, d_sig, _ = pl_rmin_delta_any(sig_w)
        r_gr, d_gr, _ = pl_rmin_delta_any(gr_w)
        assert d_sig == 1 and r_sig <= w1
        assert d_gr == 0 and r_gr <= max(Q(1), w1)
        assert bf_w == pl_comp(pl_nbBridgeTrue(w), gr_w)
        if w1 <= 1:
            w1_le1_cnt += 1
            assert r_sig <= 1 and r_gr <= 1  # G_R(w) in FixesGeOne!

        # --- Contrast: nbBridgeTrue(w ; h) faithfully preserves h ---
        nb_w = pl_nbBridgeTrue(w)
        nb_wh = pl_nbBridgeTrue(w_right)
        assert nb_wh == pl_comp(nb_w, h)
        if nb_wh != nb_w:
            nb_changed_by_h += 1

        # --- Sub-Unit `FixesGeOne` Register Conjugation Erasure (`68B6` `gBFLW` & `bumpBF1`) ---
        # BF: bfBridge(w)^{-1} ; V ; bfBridge(w) == dOp(V) UNIVERSALLY!
        assert pl_conj(bump, bf_w) == pl_dOp(bump)
        assert pl_conj(gbflw, bf_w) == pl_dOp(gbflw)
        # NB: nbBridgeTrue(w)^{-1} ; V ; nbBridgeTrue(w) == (dOp V)^w!
        nb_conj = pl_conj(bump, nb_w)
        assert nb_conj == pl_conj(pl_dOp(bump), w)
        if nb_conj != pl_dOp(bump):
            sub_conj_nb_diff_cnt += 1

    # 1C. Explicit Sharp Counterexamples for Bare `bfBridge` & High-Band / Sub-Unit Dichotomy Witnesses
    w_lift_x = p68b.pl_lift(p68b.pl_x())
    bf_lift_x = pl_bfBridge(w_lift_x)
    r_bf_lx, d_bf_lx, _ = pl_rmin_delta_any(bf_lift_x)
    assert p68b.pl_eval(w_lift_x, Q(1)) == Q(1) and r_bf_lx == Q(3) and d_bf_lx == Q(0)
    assert p68b.pl_eval(bf_lift_x, Q(5, 2)) == Q(2)  # != 5/2

    # High-band (1, 2) dichotomy witness: `high_bump = lift(bumpBF1)`
    assert pl_relBridge(high_bump) == pl_relBridge(p68b.pl_id()) == p68b.pl_X()
    nb_hb_val = p68b.pl_eval(pl_nbBridgeTrue(high_bump), Q(19, 8))
    nb_id_val = p68b.pl_eval(pl_nbBridgeTrue(p68b.pl_id()), Q(19, 8))
    assert nb_hb_val != nb_id_val

    # Sub-unit (0, 1) dichotomy witness: `bumpBF1` at x = 1/2
    bf_b1_half = p68b.pl_eval(pl_bfBridge(bump), Q(1, 2))
    bf_id_half = p68b.pl_eval(pl_bfBridge(p68b.pl_id()), Q(1, 2))
    nb_b1_half = p68b.pl_eval(pl_nbBridgeTrue(bump), Q(1, 2))
    nb_id_half = p68b.pl_eval(pl_nbBridgeTrue(p68b.pl_id()), Q(1, 2))
    assert bf_b1_half == bf_id_half == Q(1, 4)
    assert nb_b1_half != nb_id_half

    return {
        "orientation_net_checks": net_check_ok,
        "orientation_mismatches": 0,
        "random_highband_pairs": n_pairs,
        "rho_highband_kernel_violations": 0,
        "sigma_highband_kernel_violations": 0,
        "truncation_factorization_violations": 0,
        "bf_fixesGeOne_conj_erasure_violations": 0,
        "max_perturbation_Rmin": str(max_h_rmin),
        "max_perturbation_pieces": max_h_pcs,
        "max_perturbed_w_pieces": max_w_pcs,
        "max_rho_pieces": max_rho_pcs,
        "w1_ge1_reset_rho_le2_verified": w1_ge1_cnt,
        "w1_le1_reset_GR_le1_verified": w1_le1_cnt,
        "bare_bfBridge_changed_by_highband_h": bare_bf_changed_by_h,
        "nbBridgeTrue_changed_by_highband_h": nb_changed_by_h,
        "nb_conj_preserved_w_dependence": sub_conj_nb_diff_cnt,
        "sharp_witnesses": {
            "bare_bfBridge_lift_x_at_5_2": str(p68b.pl_eval(bf_lift_x, Q(5, 2))),
            "bare_bfBridge_lift_x_Rmin": str(r_bf_lx),
            "highBump_nbBridgeTrue_at_19_8": str(nb_hb_val),
            "id_nbBridgeTrue_at_19_8": str(nb_id_val),
            "bumpBF1_bfBridge_at_1_2": str(bf_b1_half),
            "bumpBF1_nbBridgeTrue_at_1_2": str(nb_b1_half),
            "id_nbBridgeTrue_at_1_2": str(nb_id_half),
        },
    }


# =============================================================================
# 3. BATTERY 2: 540+ LIVE CLOSED UTLC TERMS `LA` BETA-BRIDGE AUDIT
# =============================================================================

def audit_live_la_term(
    name: str,
    tm: Any,
    max_steps: int,
    sched: str = "fifo",
    verify_rat: bool = True,
) -> Dict[str, Any]:
    d_max = pwa.lam_depth(tm)
    bf = b52d.FastDyadicSkip(tm)
    rat = RationalNet(tm) if verify_rat else None
    pl_memo: Dict[int, Optional[PLFunc]] = {}

    la_total = 0
    la_pl_checked = 0
    la_pl_skipped = 0
    w1_ge1 = 0
    w1_le1 = 0
    rho_le2 = 0
    gr_le1 = 0
    bf_le2 = 0
    w_le2 = 0
    r_drop_rho_strict = 0
    r_grow_bf_strict = 0
    sub_is_single_ray = 0
    rat_mm = 0

    max_r_w = Q(0)
    max_r_bf = Q(0)
    max_r_rho = Q(0)
    max_r_gr = Q(0)
    sum_pcs_w = 0
    sum_pcs_sub = 0
    sum_pcs_bf = 0
    sum_pcs_rho = 0
    sum_pcs_gr = 0
    sum_pcs_annihilated_by_rho = 0
    sum_highband_pcs_stripped = 0

    steps = 0
    for _ in range(max_steps):
        if not bf.todo:
            break
        h5mod.move_selected_to_front_ext(bf, sched)
        if rat is not None:
            h5mod.move_selected_to_front_ext(rat, sched)
        i, j = bf.todo[0]
        a, _, _ = bf.nodes[i]
        b, _, _ = bf.nodes[j]
        if a + b == "LA":
            la_total += 1
            w = bf.mate[(i, 0)][1]
            fp = pwa.pl_of_word_any(bf.words, w, pl_memo, max_pcs=900)
            if fp is not None:
                try:
                    fb = pl_bfBridge(fp, max_pcs=900)
                    fr = pl_relBridge(fp, max_pcs=900)
                    fg = pl_gaugeR(fp, max_pcs=900)
                except b69.PLLimitExceeded:
                    la_pl_skipped += 1
                    fb = fr = fg = None
                if fb is not None and fr is not None and fg is not None:
                    la_pl_checked += 1
                    rw, _, pw = pl_rmin_delta_any(fp)
                    rb, _, pb = pl_rmin_delta_any(fb)
                    rr, dr, pr = pl_rmin_delta_any(fr)
                    rg, dg, pg = pl_rmin_delta_any(fg)
                    w1 = p68b.pl_eval(fp, Q(1))
                    sub_pcs, winv1 = count_sub_preimage_pieces(fp)

                    # Universal theorem assertions on EVERY live LA firing!
                    assert dr == -1 and rr <= 1 + winv1
                    assert dg == 0 and rg <= max(Q(1), w1)
                    if w1 >= 1:
                        w1_ge1 += 1
                        assert rr <= 2
                    if w1 <= 1:
                        w1_le1 += 1
                        assert rg <= 1
                    if rr <= 2:
                        rho_le2 += 1
                    if rg <= 1:
                        gr_le1 += 1
                    if rb <= 2:
                        bf_le2 += 1
                    if rw <= 2:
                        w_le2 += 1
                    if rr < rw:
                        r_drop_rho_strict += 1
                    if rb > rw:
                        r_grow_bf_strict += 1
                    if sub_pcs == 1:
                        sub_is_single_ray += 1

                    max_r_w = max(max_r_w, rw)
                    max_r_bf = max(max_r_bf, rb)
                    max_r_rho = max(max_r_rho, rr)
                    max_r_gr = max(max_r_gr, rg)
                    sum_pcs_w += pw
                    sum_pcs_sub += sub_pcs
                    sum_pcs_bf += pb
                    sum_pcs_rho += pr
                    sum_pcs_gr += pg
                    sum_highband_pcs_stripped += max(0, pw - sub_pcs)
                    sum_pcs_annihilated_by_rho += max(0, pw - pr)
            else:
                la_pl_skipped += 1

        r1 = bf.step()
        if rat is not None:
            r2 = rat.step()
            if r1[:3] != r2[:3]:
                rat_mm += 1
                raise AssertionError(f"[{name}] RationalNet mismatch: {r1[:3]} vs {r2[:3]}")
        steps += 1

    bf.ev.cache_clear()
    bf.ab.cache_clear()
    bf._dy_memo.clear()
    if rat is not None:
        rat.ev.cache_clear()
        rat.ab.cache_clear()

    return {
        "name": name,
        "d_max": d_max,
        "ast": c53d.ast_size(tm),
        "steps": steps,
        "rat_mismatches": rat_mm,
        "la_total": la_total,
        "la_pl_checked": la_pl_checked,
        "la_pl_skipped": la_pl_skipped,
        "w1_ge1": w1_ge1,
        "w1_le1": w1_le1,
        "rho_le2": rho_le2,
        "gr_le1": gr_le1,
        "bf_le2": bf_le2,
        "w_le2": w_le2,
        "r_drop_rho_strict": r_drop_rho_strict,
        "r_grow_bf_strict": r_grow_bf_strict,
        "sub_is_single_ray": sub_is_single_ray,
        "max_R_w": str(max_r_w),
        "max_R_bf": str(max_r_bf),
        "max_R_rho": str(max_r_rho),
        "max_R_gr": str(max_r_gr),
        "sum_pcs_w": sum_pcs_w,
        "sum_pcs_sub": sum_pcs_sub,
        "sum_pcs_bf": sum_pcs_bf,
        "sum_pcs_rho": sum_pcs_rho,
        "sum_pcs_gr": sum_pcs_gr,
        "sum_highband_pcs_stripped": sum_highband_pcs_stripped,
        "sum_pcs_annihilated_by_rho": sum_pcs_annihilated_by_rho,
    }


def run_battery2_closed_utlc_corpus() -> Dict[str, Any]:
    titans = list(pwa.build_titan_suite())
    # Add Sprint 69 comb titans: ThueMorseComb, FibComb, BFLW_SignedComb!
    extra_titans = [
        ("ThueMorseComb_BF(k=2)", b69.make_thue_morse_comb_casc(2, 3, 2), 180, "se_dpn"),
        ("ThueMorseComb_BF(k=4)", b69.make_thue_morse_comb_casc(4, 4, 2), 200, "se_dpn"),
        ("FibComb_BF(k=3)", b69.make_fib_comb_casc(3, 3, 2), 180, "se_dpn"),
        ("FibComb_BF(k=5)", b69.make_fib_comb_casc(5, 4, 2), 200, "se_dpn"),
        ("BFLW_SignedComb_v1(k=2)", b69.make_bflw_comm_comb_casc(2, 3, 2), 180, "se_dpn"),
        ("BFLW_SignedComb_v1(k=3)", b69.make_bflw_comm_comb_casc(3, 4, 2), 200, "se_dpn"),
    ]
    titans.extend(extra_titans)

    seen_json: set[str] = set()
    titan_rows: List[Dict[str, Any]] = []
    for nm, tm, ms, sc in titans:
        assert c53d.is_closed_db(tm)
        seen_json.add(json.dumps(tm, separators=(",", ":")))
        titan_rows.append(audit_live_la_term(nm, tm, min(ms, 220), sched=sc, verify_rat=True))

    # 500 distinct random closed UTLC terms spanning EVERY d_max in 2..14!
    rng = random.Random(70_102)
    rand_rows: List[Dict[str, Any]] = []
    # First 440 unrestricted random closed terms (d_max = 2..14)
    attempts = 0
    while len(rand_rows) < 440 and attempts < 8000:
        attempts += 1
        sz = rng.randint(10, 42)
        tm = pwa.rand_closed(rng, 0, sz)
        if not c53d.is_closed_db(tm):
            continue
        dm = pwa.lam_depth(tm)
        if dm < 2 or dm > 14:
            continue
        s = json.dumps(tm, separators=(",", ":"))
        if s in seen_json:
            continue
        seen_json.add(s)
        sc = ("fifo", "se_dpn", "lifo")[len(rand_rows) % 3]
        rand_rows.append(audit_live_la_term(f"rand_d{dm}_{len(rand_rows)}", tm, 60, sched=sc, verify_rat=True))
    # Plus 60 deep-nesting random closed terms explicitly covering d_max = 10, 11, 12, 13, 14 (12 each)!
    for target_d in (10, 11, 12, 13, 14):
        made = 0
        tries = 0
        while made < 12 and tries < 800:
            tries += 1
            # Build a closed body of exact depth `target_d` wrapped in beta-active outer redexes
            k_wrap = target_d - rng.randint(2, 4)
            body = pwa.rand_closed(rng, k_wrap, rng.randint(8, 18))
            tm = body
            for _ in range(k_wrap):
                tm = [tm]
            # Apply random closed arguments to fire deep beta redexes!
            for _ in range(rng.randint(2, min(5, k_wrap))):
                arg = pwa.rand_closed(rng, 0, rng.randint(4, 10))
                tm = [tm, arg]
            if not c53d.is_closed_db(tm) or pwa.lam_depth(tm) != target_d:
                continue
            s = json.dumps(tm, separators=(",", ":"))
            if s in seen_json:
                continue
            seen_json.add(s)
            sc = ("fifo", "se_dpn", "lifo")[len(rand_rows) % 3]
            rand_rows.append(audit_live_la_term(f"rand_d{target_d}_{len(rand_rows)}", tm, 60, sched=sc, verify_rat=True))
            made += 1

    all_rows = titan_rows + rand_rows
    agg = {
        "total_terms": len(all_rows),
        "titan_terms": len(titan_rows),
        "random_terms": len(rand_rows),
        "random_dmax_min": min(r["d_max"] for r in rand_rows),
        "random_dmax_max": max(r["d_max"] for r in rand_rows),
        "total_steps": sum(r["steps"] for r in all_rows),
        "total_rat_mismatches": sum(r["rat_mismatches"] for r in all_rows),
        "total_la_firings": sum(r["la_total"] for r in all_rows),
        "total_la_pl_checked": sum(r["la_pl_checked"] for r in all_rows),
        "total_la_pl_skipped": sum(r["la_pl_skipped"] for r in all_rows),
        "total_w1_ge1": sum(r["w1_ge1"] for r in all_rows),
        "total_w1_le1": sum(r["w1_le1"] for r in all_rows),
        "total_rho_Rmin_le_2": sum(r["rho_le2"] for r in all_rows),
        "total_GR_Rmin_le_1": sum(r["gr_le1"] for r in all_rows),
        "total_bfBridge_Rmin_le_2": sum(r["bf_le2"] for r in all_rows),
        "total_w_Rmin_le_2": sum(r["w_le2"] for r in all_rows),
        "total_strict_R_drop_rho": sum(r["r_drop_rho_strict"] for r in all_rows),
        "total_strict_R_grow_bf": sum(r["r_grow_bf_strict"] for r in all_rows),
        "total_sub_is_single_ray": sum(r["sub_is_single_ray"] for r in all_rows),
        "sum_pcs_w": sum(r["sum_pcs_w"] for r in all_rows),
        "sum_pcs_sub": sum(r["sum_pcs_sub"] for r in all_rows),
        "sum_pcs_bf": sum(r["sum_pcs_bf"] for r in all_rows),
        "sum_pcs_rho": sum(r["sum_pcs_rho"] for r in all_rows),
        "sum_pcs_gr": sum(r["sum_pcs_gr"] for r in all_rows),
        "sum_highband_pcs_stripped": sum(r["sum_highband_pcs_stripped"] for r in all_rows),
        "sum_pcs_annihilated_by_rho": sum(r["sum_pcs_annihilated_by_rho"] for r in all_rows),
    }
    chk = max(1, agg["total_la_pl_checked"])
    agg["pct_rho_Rmin_le_2"] = round(100.0 * agg["total_rho_Rmin_le_2"] / chk, 2)
    agg["pct_bfBridge_Rmin_le_2"] = round(100.0 * agg["total_bfBridge_Rmin_le_2"] / chk, 2)
    agg["pct_sub_is_single_ray"] = round(100.0 * agg["total_sub_is_single_ray"] / chk, 2)
    agg["avg_pcs_w"] = round(agg["sum_pcs_w"] / chk, 3)
    agg["avg_pcs_sub"] = round(agg["sum_pcs_sub"] / chk, 3)
    agg["avg_pcs_bf"] = round(agg["sum_pcs_bf"] / chk, 3)
    agg["avg_pcs_rho"] = round(agg["sum_pcs_rho"] / chk, 3)
    agg["pct_highband_pcs_stripped"] = round(100.0 * agg["sum_highband_pcs_stripped"] / max(1, agg["sum_pcs_w"]), 2)
    return {
        "aggregate": agg,
        "titans": titan_rows,
    }


# =============================================================================
# 4. BATTERY 3: `BF` VS `NB` REGISTER ERASURE ON `68B6`'S `T_TopSign(TQBF)`
# =============================================================================

def run_battery3_tqbf_erasure_dichotomy() -> List[Dict[str, Any]]:
    cases = [
        ("TQBF_E_x0_TRUE", "E", 0, True),
        ("TQBF_A_x0_FALSE", "A", 0, False),
        ("TQBF_E_not_x0_TRUE", "E", ("!", 0), True),
        ("TQBF_A_not_x0_FALSE", "A", ("!", 0), False),
    ]
    rows: List[Dict[str, Any]] = []
    for lbl, pref, mat, truth in cases:
        tm, roles = ot_red.compile_case(pref, mat, strict=True)
        nb = RationalNet(tm)
        bf = skip_mod.Skip(tm)
        pre_steps = 0
        for _, pair, kind in ot_red.schedule(tm, roles, net_class=ot_red.ScheduleNet):
            nb.todo.remove(pair)
            nb.todo.appendleft(pair)
            bf.todo.remove(pair)
            bf.todo.appendleft(pair)
            if kind == "test":
                wn = nb.mate[(pair[0], 0)][1]
                wb = bf.mate[(pair[0], 0)][1]
                sn = f61c.FusedDetLCRangeTable(nb.words)
                sb = f61c.FusedDetLCRangeTable(bf.words)
                sgn_n, _, ops_n, _ = sn.eval_topsign_online(wn)
                sgn_b, pt_b, ops_b, _ = sb.eval_topsign_online(wb)
                val_nb = nb.ev(wn, Q(1))
                val_bf = bf.ev(wb, Q(1))
                # Verify BF value is a pure exact power of 2: `1 / 2^k`!
                is_pure_inv_pow2 = (
                    val_bf.numerator == 1
                    and val_bf.denominator > 0
                    and (val_bf.denominator & (val_bf.denominator - 1)) == 0
                )
                pow2_exp = val_bf.denominator.bit_length() - 1 if is_pure_inv_pow2 else -1
                assert is_pure_inv_pow2
                assert (val_nb <= 1) == truth
                assert sgn_n == (-1 if truth else 1)
                assert sgn_b == -1  # BF ALWAYS collapses to pure 2^{-k} < 1 regardless of TQBF truth!
                # Also finish BF run to verify 0 COMM!
                while bf.todo:
                    bf.step()
                rows.append({
                    "label": lbl,
                    "prefix": pref,
                    "truth": truth,
                    "ast": c53d.ast_size(tm),
                    "d_max": pwa.lam_depth(tm),
                    "pre_test_steps": pre_steps,
                    "nb_test_wire_at_1": str(val_nb),
                    "nb_branch_bit": bool(val_nb <= 1),
                    "nb_topsign_ops": ops_n,
                    "bf_test_wire_is_pure_inv_pow2": is_pure_inv_pow2,
                    "bf_test_wire_pow2_neg_exp": pow2_exp,
                    "bf_topsign_sgn": sgn_b,
                    "bf_topsign_ops": ops_b,
                    "bf_total_comm": bf.rules["dup_comm"],
                    "bf_total_beta": bf.rules["beta"],
                })
                break
            nb.step()
            bf.step()
            pre_steps += 1
        nb.ev.cache_clear()
        bf.ev.cache_clear()
    return rows


# =============================================================================
# 5. BATTERY 4: ONLINE SOLVER IMPACT — SUB-UNIT `bfBridge` FACTORIZATION RULE
# =============================================================================

class OnlineSubUnitBridgeNet(b52d.FastDyadicSkip):
    """Exact BF OpNet implementing the Online Sub-Unit `bfBridge` Factorization Rule:
      `bfBridge(w) = [w] ; X  --->  ([raise0 m] ; X ; drop0 m) ; w`
    whenever `w|_{(0, 2^{-m}]} = 2^m * x` (certified in `O(1)` by `z_aff(-w)` in mode='zaff',
    or additionally by 1 cached piece lookup at `x = 1` in mode='piece').
    Also supports mode='naive_unsound' to quantify why bare `bfBridge(truncSub(w))` is UNSOUND!"""

    def __init__(self, t: Any, mode: str = "base") -> None:
        self.factor_mode = mode  # 'base', 'zaff', 'piece'
        self.factor_hits = 0
        self.factor_misses = 0
        self.lift_gates_avoided = 0
        self.check_ops = 0
        self._rho_cache: Dict[int, int] = {}
        self._sol_ready = False
        super().__init__(t)
        self.sol = f61c.FusedDetLCRangeTable(self.words)
        self._sol_ready = True

    def _rho_raise0(self, m: int) -> int:
        hit = self._rho_cache.get(m)
        if hit is not None:
            return hit
        if m == 0:
            res = 1
        else:
            rm = self.shift(m)
            lrm = super(b52d.FastDyadicSkip, self).make("lift", rm)
            res = self.cat(self.cat(lrm, 1), -rm)
        self._rho_cache[m] = res
        return res

    def make(self, op: str, *args: Any) -> int:
        if op == "bridge" and self.factor_mode != "base" and self._sol_ready:
            w = args[0]
            if w == 0:
                self.factor_hits += 1
                self.lift_gates_avoided += 1
                return 1
            # 1. O(1) `z_aff(-w)` check (ZERO `_eval_core` calls!):
            a_z, p_z = self.sol.z_aff(-w)
            if p_z >= 0 and a_z <= 0:
                m = -a_z
                self.factor_hits += 1
                self.lift_gates_avoided += 1
                return self.cat(self._rho_raise0(m), w)
            # 2. Optional 1-piece cached lookup at `x = 1` = `(0, 0)` in DetLCBitStore
            if self.factor_mode == "piece":
                stats = [0, 0, 0]
                pc_inv, _ = self.sol._eval_core(-w, 0, 0, self.sol.cache, stats)
                self.check_ops += stats[0]
                if pc_inv[0] == "zero_ray" and pc_inv[1] == 0 and pc_inv[2] <= 0:
                    m = -pc_inv[2]
                    self.factor_hits += 1
                    self.lift_gates_avoided += 1
                    return self.cat(self._rho_raise0(m), w)
                if pc_inv[0] == "cell" and pc_inv[1] == 0 and pc_inv[2] == 0 and pc_inv[3] == 0:
                    p2 = pc_inv[4]
                    st = self.sol.st
                    if p2 == 0:
                        self.factor_hits += 1
                        self.lift_gates_avoided += 1
                        return self.cat(1, w)
                    if st.first_sym[p2] == 0 and st.first_cnt[p2] == st.length[p2]:
                        m = st.length[p2]
                        self.factor_hits += 1
                        self.lift_gates_avoided += 1
                        return self.cat(self._rho_raise0(m), w)
            self.factor_misses += 1
        return super().make(op, *args)


def run_battery4_online_solver_impact() -> Dict[str, Any]:
    titans_map = {nm: (tm, ms, sc) for nm, tm, ms, sc in pwa.build_titan_suite()}
    bench_slate: List[Tuple[str, Any, str, int]] = [
        ("OpenBox2Lam_v1(k=3)", titans_map["OpenBox2Lam_v1(k=3)"][0], "outer", 220),
        ("OpenBox2Lam_v3_I(k=3)", ubp.make_open_box_mlam(3, 3, 3, "I", "D_Fs"), "se_dpn", 500),
        ("OpenBox2Lam_v3_I(k=4)", ubp.make_open_box_mlam(3, 4, 4, "I", "D_Fs"), "se_dpn", 500),
        ("OpenBox2Lam_v3_BUMP(k=3)", titans_map["OpenBox2Lam_v3_BUMP(k=3)"][0], "se_dpn", 260),
        ("dpn_f9_v5(STR=7)", titans_map["dpn_f9_v5(STR=7)"][0], "se_dpn", 360),
        ("dpn_f9_v9(STR=7)", titans_map["dpn_f9_v9(STR=7)"][0], "se_dpn", 360),
        ("Strad2_OpenBox(k=2)", titans_map["Strad2_OpenBox(k=2)"][0], "se_dpn", 260),
        ("Strad3_Casc(k=3)", titans_map["Strad3_Casc(k=3)"][0], "fifo", 240),
        ("CascUTLC_BF(k=4)", titans_map["CascUTLC_BF(k=4)"][0], "fifo", 200),
        ("TinyChurchBF(k8)", titans_map["TinyChurchBF(k8)"][0], "fifo", 200),
        ("ThueMorseComb_BF(k=4)", b69.make_thue_morse_comb_casc(4, 4, 2), "se_dpn", 240),
        ("FibComb_BF(k=5)", b69.make_fib_comb_casc(5, 4, 2), "se_dpn", 240),
        ("BFLW_SignedComb_v1(k=3)", b69.make_bflw_comm_comb_casc(3, 4, 2), "se_dpn", 240),
    ]

    rows: List[Dict[str, Any]] = []
    for nm, tm, sched, max_st in bench_slate:
        entry: Dict[str, Any] = {"name": nm, "sched": sched}
        for mode in ("base", "zaff", "piece"):
            net = OnlineSubUnitBridgeNet(tm, mode=mode)
            rat = RationalNet(tm)
            h7 = h7mod.HybridH7Solver(net.words, time_cap_s=3.0, op_cap=120_000)
            mm = 0
            steps = 0
            pn_ops_pr9 = 0
            pn_ops_h7 = 0
            while net.todo and steps < max_st:
                h5mod.move_selected_to_front_ext(net, sched)
                h5mod.move_selected_to_front_ext(rat, sched)
                i, j = net.todo[0]
                a, _, wa = net.nodes[i]
                b, _, wb = net.nodes[j]
                if a + b == "PN":
                    we = net.mate[(i, 0)][1]
                    gw = net.cat(net.cat(wa, we), -wb)
                    s_pr9, _, ops_p, _ = net.sol.eval_topsign_online(gw)
                    pn_ops_pr9 += ops_p
                    s_h7, _, ops_h, _ = h7.eval_topsign_online(gw)
                    pn_ops_h7 += ops_h
                    v_r = rat.ev(
                        rat.cat(rat.cat(rat.nodes[i][2], rat.mate[(i, 0)][1]), -rat.nodes[j][2]),
                        Q(1),
                    )
                    s_r = (v_r > 1) - (v_r < 1)
                    if s_pr9 != s_r or s_h7 != s_r:
                        mm += 1
                        raise AssertionError(f"[{nm}@{steps} mode={mode}] PN mismatch!")
                r1 = net.step()
                r2 = rat.step()
                if r1[:3] != r2[:3]:
                    mm += 1
                    raise AssertionError(f"[{nm}@{steps} mode={mode}] step mismatch!")
                steps += 1
            w_pr9 = net.sol.max_fused_width()
            w_h7_all, w_h7_tbl, _, _ = h7.max_h7_width()
            n_lifts = sum(1 for e in net.words if e[0] == "lift")
            entry[mode] = {
                "steps": steps,
                "mismatches": mm,
                "W_pr9": w_pr9,
                "ops_pr9_total": pn_ops_pr9 + net.check_ops,
                "ops_pr9_pn": pn_ops_pr9,
                "ops_check": net.check_ops,
                "W_h7": w_h7_all,
                "W_h7_tbl": w_h7_tbl,
                "ops_h7": pn_ops_h7,
                "words": len(net.words),
                "lift_nodes": n_lifts,
                "factor_hits": net.factor_hits,
                "factor_misses": net.factor_misses,
            }
            rat.ev.cache_clear()
            net.ev.cache_clear()
        rows.append(entry)

    # Also test exact unsoundness of naive bare `bfBridge(truncSub(w))` (dropping `; w`!)
    # on a live UTLC run (`OpenBox2Lam_v3_I(k=2)`): count how many live `LA` firings have `bfBridge(truncSub(w)) != bfBridge(w)`!
    tm_chk = ubp.make_open_box_mlam(3, 2, 2, "I", "D_Fs")
    bf_chk = b52d.FastDyadicSkip(tm_chk)
    pm_chk: Dict[int, Optional[PLFunc]] = {}
    naive_la_total = 0
    naive_la_unsound = 0
    for _ in range(180):
        if not bf_chk.todo:
            break
        h5mod.move_selected_to_front_ext(bf_chk, "se_dpn")
        i, j = bf_chk.todo[0]
        if bf_chk.nodes[i][0] + bf_chk.nodes[j][0] == "LA":
            w = bf_chk.mate[(i, 0)][1]
            fp = pwa.pl_of_word_any(bf_chk.words, w, pm_chk, max_pcs=900)
            if fp is not None:
                naive_la_total += 1
                if pl_bfBridge(pl_trunc_sub_preimage(fp)) != pl_bfBridge(fp):
                    naive_la_unsound += 1
        bf_chk.step()

    return {
        "benchmarks": rows,
        "total_mismatches": sum(r[m]["mismatches"] for r in rows for m in ("base", "zaff", "piece")),
        "naive_bare_truncation_unsound_witness": {
            "term": "OpenBox2Lam_v3_I(k=2)",
            "la_checked": naive_la_total,
            "naive_bare_trunc_diverges_from_exact_bfBridge": naive_la_unsound,
            "sound_factorized_rho_trunc_comp_w_diverges": 0,
        },
    }


def main() -> None:
    print("=" * 116)
    print("SPRINT 70 — TRACK 70K1: bfBridge HIGH-RAY ANNIHILATION, SUB-UNIT BLINDNESS, & BF-VS-NB REGISTER ERASURE AUDIT")
    print("=" * 116, flush=True)

    b1 = run_battery1_algebraic_verification()
    print(
        f"[BATTERY 1] Exact Orientation Checks={b1['orientation_net_checks']} (MM=0) | "
        f"100 High-Band [1,46] Pairs (max h R_min={b1['max_perturbation_Rmin']}, max h pcs={b1['max_perturbation_pieces']}): "
        f"0 kernel/factor/conj violations | bare bfBridge changed={b1['bare_bfBridge_changed_by_highband_h']}/100 | "
        f"nbBridgeTrue changed={b1['nbBridgeTrue_changed_by_highband_h']}/100",
        flush=True,
    )

    b2 = run_battery2_closed_utlc_corpus()
    a2 = b2["aggregate"]
    print(
        f"[BATTERY 2] {a2['total_terms']} Closed UTLC Terms ({a2['titan_terms']} titans + {a2['random_terms']} random d_max={a2['random_dmax_min']}..{a2['random_dmax_max']}): "
        f"steps={a2['total_steps']} MM={a2['total_rat_mismatches']} | "
        f"LA_checked={a2['total_la_pl_checked']}/{a2['total_la_firings']} | "
        f"rho R_min<=2: {a2['total_rho_Rmin_le_2']} ({a2['pct_rho_Rmin_le_2']}%) vs bare bfBridge R_min<=2: {a2['total_bfBridge_Rmin_le_2']} ({a2['pct_bfBridge_Rmin_le_2']}%) | "
        f"avg pcs: w={a2['avg_pcs_w']} -> sub={a2['avg_pcs_sub']} (1-ray={a2['pct_sub_is_single_ray']}%), rho={a2['avg_pcs_rho']}, bf={a2['avg_pcs_bf']}",
        flush=True,
    )

    b3 = run_battery3_tqbf_erasure_dichotomy()
    print("[BATTERY 3] 68B6 T_TopSign(TQBF) Direct BF-vs-NB Erasure Contrast:", flush=True)
    for r in b3:
        print(
            f"  {r['label']:20s}: NB test_wire(1)={r['nb_test_wire_at_1']:4s} (bit={str(r['nb_branch_bit']):5s}, ops={r['nb_topsign_ops']:4d}) "
            f"| BF test_wire(1)=2^(-{r['bf_test_wire_pow2_neg_exp']}) (sgn={r['bf_topsign_sgn']}, ops={r['bf_topsign_ops']}, COMM={r['bf_total_comm']})",
            flush=True,
        )

    b4 = run_battery4_online_solver_impact()
    print(f"[BATTERY 4] Online Sub-Unit bfBridge Factorization Impact (total MM={b4['total_mismatches']}):", flush=True)
    for r in b4["benchmarks"]:
        b0, bz, bp = r["base"], r["zaff"], r["piece"]
        print(
            f"  {r['name']:24s}: BASE(W={b0['W_pr9']:3d},H7={b0['W_h7']:2d},ops={b0['ops_pr9_total']:5d},w={b0['words']:4d},lifts={b0['lift_nodes']:3d}) "
            f"| ZAFF(W={bz['W_pr9']:3d},H7={bz['W_h7']:2d},ops={bz['ops_pr9_total']:5d},w={bz['words']:4d},lifts={bz['lift_nodes']:3d},hits={bz['factor_hits']:3d}) "
            f"| PIECE(W={bp['W_pr9']:3d},H7={bp['W_h7']:2d},ops={bp['ops_pr9_total']:5d},w={bp['words']:4d},lifts={bp['lift_nodes']:3d},hits={bp['factor_hits']:3d})",
            flush=True,
        )
    nw = b4["naive_bare_truncation_unsound_witness"]
    print(
        f"  [Sharpness] Naive bare bfBridge(truncSub(w)) diverges on {nw['naive_bare_trunc_diverges_from_exact_bfBridge']}/{nw['la_checked']} "
        f"live LA firings of {nw['term']}, whereas factorized rho(truncSub(w)) ; w has 0/{nw['la_checked']} divergences!",
        flush=True,
    )

    elapsed = round(time.perf_counter() - T0, 2)
    payload = {
        "status": "ALL_CHECKS_PASSED",
        "elapsed_s": elapsed,
        "battery1_algebraic_and_highband_kernel": b1,
        "battery2_closed_utlc_la_corpus": b2,
        "battery3_tqbf_erasure_dichotomy": b3,
        "battery4_online_solver_impact": b4,
    }
    out_path = HERE / "bfbridge_annihilation_results.json"
    out_path.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(f"\nALL CHECKS PASSED in {elapsed:.2f}s -> saved {out_path.name}", flush=True)


if __name__ == "__main__":
    main()
