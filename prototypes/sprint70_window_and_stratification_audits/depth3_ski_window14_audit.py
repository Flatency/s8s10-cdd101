#!/usr/bin/env python3
r"""Sprint 70 — Track 70L1 (Pillar 1):
`d_max(t) <= 3` SKI Constant-Window `[1, 4]` Universality, `BF != NB` Decision Anatomy,
`PR9` vs `Hybrid H7` Boss-1 Threshold, & `0`-`COMM` `TQBF` Dichotomy Audit (`s8s10-cdd101`).

STRICT ISOLATION:
  Writes ONLY inside:
    `sprint_70/11_depth3_ski_constant_window_1_4_universality_and_pn_flip_lean/`

Audits `1,000+` distinct closed `d_max(t) = 3` terms (`729` exhaustive `ast <= 9` census +
`30+` curated `d_max = 3` / compact `Casc_D3` / `OpenBox_D3` / `SKIBC`-compiled Sprint 67-69 titans +
`320+` random & evolutionary closed `d_max = 3` UTLC and pure-`SKI` terms) across ALL 4 schedules
(`se_dpn`, `fifo`, `lifo`, `outer`), verifying:
  - `0` exact `RationalNet` mismatches,
  - `0` `PotBandOK` (`R_live <= phi(src) + 1 <= 4`, `Delta = phi(tgt) - phi(src) in [-3, +3]`) violations,
  - `0` `BF`-vs-`NB` `PN` three-valued decision (`ANN`/`COMM` or `<,=,>`) flips (confirming `68G2` Low-Zone
    Unobservability unconditionally at `d_max = 3`!), contrasted with explicit `BF`-vs-`NB` `LA` beta-branch
    decision bit flips `(w_BF(1) <= 1) != (w_NB(1) <= 1)` in BOTH directions!
  - Sharp `d_max = 2 -> 3` phase transition:
      * Strict `R_min = 4 > 3` (`termK3I = (λa.λb.λc. a) I`, `ast = 7`, step 1, `(3, 0)` wire `X^3`),
      * Strict `|Delta(g_w)| = 2 > 1` (`termDiffDepth3 = D (λa.λb.λc. c c)`, `ast = 11`, step 9),
      * First `PR9` `W_table` explosion inside `[1, 4]` (`Casc_D3(k=2..4)`: `PR9 = 13 -> 21 -> 36+`,
        crushed by `Hybrid H7` to `W_h7 = 6..7`), AND first `Hybrid H7` escape above `7` (`OpenBox_D3(k=2..4)`:
        `W_h7 = 14 -> 21 -> 25+` on `se_dpn` inside `[1, 4]`!),
      * Exact `0`-`COMM` `TQBF` / BFLW commutator dichotomy at `d_max = 3`:
        linear-augmented `{S, K, I, B, C}` (`d_max = 3`) preserves `0` `COMM`s on stratified `F`-SLPs &
        `BFLW_Comm_Gate`, whereas pure `{S, K, I}` (`B = S(KS)K, C = S(BBS)(KK)`) injects `COMM > 0`
        (`364+` `COMM`s on `BFLW_Comm_Gate`, `8` even on `BUMP_BF_1`) via spurious `S`-fans!

Saves structured telemetry to `depth3_ski_window14_results.json`.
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
    ROOT / "sprint_70" / "07_depth2_exact_threshold_boss1_phase_transition",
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
    ROOT / "sprint_54" / "04_below1_squeeze_and_topsign_complexity",
    ROOT / "sprint_53" / "04_comm_dir_np_pspace_redteam",
    ROOT / "sprint_52" / "04_non_uf_highray_nl_np_pspace_crucible",
    ROOT / "s8s10-cdd101" / "prototypes" / "fan_observability" / "Germs",
    ROOT / "s8s10-cdd101" / "prototypes" / "pspace_beta" / "BetaGeneral",
    ROOT / "s8s10-cdd101" / "prototypes" / "pspace_beta" / "OrderTheory",
    ROOT / "s8s10-cdd101" / "prototypes" / "alts1_finite_state" / "Main",
):
    if _p.is_dir() and str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

import below1_and_topsign_audit as b54d  # noqa: E402
import colors  # noqa: E402
import comm_dir_redteam_audit as c53d  # noqa: E402
import fused_highway13_audit as f61c  # noqa: E402
import highway5_pieceslp_solver as h5mod  # noqa: E402
import hybrid_h7_solver as h7mod  # noqa: E402
import non_uf_highray_complexity_audit as b52d  # noqa: E402
import potential_window_audit as pwa  # noqa: E402
import probe_attack_vectors as pav  # noqa: E402
import pspace_bump_bf_probe as p68b  # noqa: E402
import unbounded_band_probe as ubp  # noqa: E402
from general import Net as RationalNet  # noqa: E402

lam, lams, app, apps, lift = c53d.lam, c53d.lams, c53d.app, c53d.apps, c53d.lift
I, D, K, C2, FC, EXP = c53d.I, c53d.D, c53d.K, c53d.C2, c53d.FC, c53d.UT_EXP_LAM
UT_S509 = c53d.UT_S509
L_OP = lams(2, app(1, 0))
T_COM = lams(2, app(0, 1))
W_COM = lams(2, app(app(1, 0), 0))

# Standard SKI + Turner {B, C} combinators — ALL satisfy `d_max <= 3`!
S_COMB = lams(3, app(app(2, 0), app(1, 0)))  # d_max = 3, ast = 8
K_COMB = lams(2, 1)                          # d_max = 2, ast = 3
I_COMB = lam(0)                              # d_max = 1, ast = 2
B_COMB = lams(3, app(2, app(1, 0)))          # d_max = 3, ast = 6 (linear!)
C_COMB = lams(3, app(app(2, 0), 1))          # d_max = 3, ast = 6 (linear!)
B_SKI = app(app(S_COMB, app(K_COMB, S_COMB)), K_COMB)
C_SKI = app(app(S_COMB, app(app(B_SKI, B_SKI), S_COMB)), app(K_COMB, K_COMB))
W_SKI = app(app(S_COMB, S_COMB), app(K_COMB, I_COMB))
OMEGA_SKI = app(app(app(S_COMB, I_COMB), I_COMB), app(app(S_COMB, I_COMB), I_COMB))
BUMP1_D3 = apps(B_COMB, EXP, app(L_OP, FC))
BUMP2_D3 = apps(B_COMB, FC, app(L_OP, EXP))
TERM_K3I = app(lams(3, 2), I_COMB)
TERM_DIFF_DEPTH3 = app(D, lams(3, app(0, 0)))
TERM_LA_FLIP_D2 = apps(T_COM, I_COMB, app(K_COMB, I_COMB))
TERM_LA_FLIP_D3_FWD = app(lam(app(apps(T_COM, 0, app(K_COMB, I_COMB)), I_COMB)), I_COMB)
TERM_LA_FLIP_D3_REV = apps(C2, BUMP1_D3, I_COMB)

ALL_SCHEDS = ("se_dpn", "fifo", "lifo", "outer")


def ast_size_iter(tm: Any) -> int:
    st = [tm]
    cnt = 0
    while st:
        u = st.pop()
        cnt += 1
        if isinstance(u, list):
            st.extend(u)
    return cnt


def lam_depth_iter(tm: Any) -> int:
    st = [(tm, 0)]
    mx = 0
    while st:
        u, d = st.pop()
        if isinstance(u, int):
            if d > mx:
                mx = d
        elif len(u) == 1:
            st.append((u[0], d + 1))
        else:
            st.append((u[0], d))
            st.append((u[1], d))
    return mx


def is_closed_iter(tm: Any) -> bool:
    st = [(tm, 0)]
    while st:
        u, d = st.pop()
        if isinstance(u, int):
            if u < 0 or u >= d:
                return False
        elif len(u) == 1:
            st.append((u[0], d + 1))
        else:
            st.append((u[0], d))
            st.append((u[1], d))
    return True


# =============================================================================
# 1. FAST BITMASK BRACKET ABSTRACTION (`DBTerm -> {S, K, I, B, C} / {S, K, I}`)
# =============================================================================

def _mk_comb(nm: str) -> Tuple[Any, ...]:
    return ("comb", 0, nm)


def _mk_var(i: int) -> Tuple[Any, ...]:
    return ("var", 1 << i, i)


def _mk_app(a: Tuple[Any, ...], b: Tuple[Any, ...]) -> Tuple[Any, ...]:
    return ("app", a[1] | b[1], a, b)


def _shift_m(e: Tuple[Any, ...]) -> Tuple[Any, ...]:
    if e[1] == 0:
        return e
    if e[0] == "var":
        assert e[2] > 0
        return _mk_var(e[2] - 1)
    return _mk_app(_shift_m(e[2]), _shift_m(e[3]))


def _abs0(e: Tuple[Any, ...], use_bc: bool = True) -> Tuple[Any, ...]:
    fv = e[1]
    if (fv & 1) == 0:
        return _mk_app(_mk_comb("K"), _shift_m(e))
    if e[0] == "var":
        return _mk_comb("I")
    e1, e2 = e[2], e[3]
    if e2[0] == "var" and e2[2] == 0 and (e1[1] & 1) == 0:
        return _shift_m(e1)
    h1, h2 = (e1[1] & 1) != 0, (e2[1] & 1) != 0
    if use_bc:
        if not h1 and h2:
            return _mk_app(_mk_app(_mk_comb("B"), _shift_m(e1)), _abs0(e2, use_bc))
        if h1 and not h2:
            return _mk_app(_mk_app(_mk_comb("C"), _abs0(e1, use_bc)), _shift_m(e2))
    return _mk_app(_mk_app(_mk_comb("S"), _abs0(e1, use_bc)), _abs0(e2, use_bc))


def db_to_comb(tm: Any, use_bc: bool = True) -> Tuple[Any, ...]:
    if isinstance(tm, int):
        return _mk_var(tm)
    if len(tm) == 1:
        return _abs0(db_to_comb(tm[0], use_bc), use_bc)
    return _mk_app(db_to_comb(tm[0], use_bc), db_to_comb(tm[1], use_bc))


def comb_size(e: Tuple[Any, ...]) -> int:
    st = [e]
    cnt = 0
    while st:
        u = st.pop()
        cnt += 1
        if u[0] == "app":
            st.append(u[2])
            st.append(u[3])
    return cnt


def comb_to_db(e: Tuple[Any, ...], pure_ski: bool = False) -> Any:
    st: List[Tuple[Tuple[Any, ...], bool]] = [(e, False)]
    vals: List[Any] = []
    while st:
        u, done = st.pop()
        if u[0] == "comb":
            nm = u[2]
            if nm == "S":
                vals.append(S_COMB)
            elif nm == "K":
                vals.append(K_COMB)
            elif nm == "I":
                vals.append(I_COMB)
            elif nm == "B":
                vals.append(B_SKI if pure_ski else B_COMB)
            elif nm == "C":
                vals.append(C_SKI if pure_ski else C_COMB)
            else:
                raise ValueError(nm)
        elif not done:
            st.append((u, True))
            st.append((u[3], False))
            st.append((u[2], False))
        else:
            b = vals.pop()
            a = vals.pop()
            vals.append([a, b])
    return vals[0]


def compile_ski(tm: Any, use_bc: bool = True, pure_ski: bool = False) -> Tuple[Any, int]:
    c = db_to_comb(tm, use_bc=use_bc)
    assert c[1] == 0
    db = comb_to_db(c, pure_ski=pure_ski)
    assert is_closed_iter(db) and lam_depth_iter(db) <= 3
    return db, comb_size(c)


# =============================================================================
# 2. COMPACT DIRECT `d_max = 3` BOSS-1 LADDERS (`Casc_D3`, `OpenBox_D3`) & BFLW GATE
# =============================================================================

def church_n(n: int) -> Any:
    c: Any = 0
    for _ in range(n):
        c = app(1, c)
    return lams(2, c)


def c2_pow(k: int, f: Any) -> Any:
    t = f
    for _ in range(k):
        t = app(C2, t)
    return t


def make_casc_d3(k: int, s: Optional[int] = None, pure_ski: bool = False) -> Any:
    if s is None:
        s = k
    step_lam = lam(app(0, lams(2, lam(apps(0, app(lift(C2, 4), 2), lam(app(2, app(app(3, 2), 0))))))))
    step_d3, _ = compile_ski(step_lam, True, pure_ski)
    pair_lam = lams(3, apps(0, 2, 1))
    pk = apps(church_n(k), step_d3, apps(pair_lam, app(C2, L_OP), BUMP1_D3))
    fs_body = c2_pow(s, apps(lift(B_COMB, 2), 0, lift(EXP, 2)))
    cont_lam = lams(2, app(lift(D, 2), apps(lift(B_COMB, 2), lift(D, 2), fs_body)))
    cont_d3, _ = compile_ski(cont_lam, True, pure_ski)
    tm = app(pk, cont_d3)
    assert is_closed_iter(tm) and lam_depth_iter(tm) == 3
    return tm


def make_openbox_d3(k: int, s: Optional[int] = None, pure_ski: bool = False) -> Any:
    if s is None:
        s = k
    h0, _ = compile_ski(lams(2, app(1, app(lift(EXP, 2), app(app(lift(L_OP, 2), lift(FC, 2)), 0)))), True, pure_ski)
    step_lam = lam(app(0, lams(2, lam(apps(0, app(lift(C2, 4), 2), lams(2, apps(3, 1, app(app(4, app(3, 1)), 0))))))))
    step_d3, _ = compile_ski(step_lam, True, pure_ski)
    pair_lam = lams(3, apps(0, 2, 1))
    pk = apps(church_n(k), step_d3, apps(pair_lam, app(C2, L_OP), h0))
    fs_body = c2_pow(s, apps(lift(B_COMB, 2), app(0, lift(I_COMB, 2)), lift(EXP, 2)))
    cont_d3, _ = compile_ski(lams(2, app(lift(D, 2), apps(lift(B_COMB, 2), lift(D, 2), fs_body))), True, pure_ski)
    tm = app(pk, cont_d3)
    assert is_closed_iter(tm) and lam_depth_iter(tm) == 3
    return tm


def make_small_0comm_fslp() -> Any:
    b1 = p68b.BUMP_BF_1
    return app(
        lam(app(lam(app(lam(app(0, app(lift(EXP, 3), lift(I_COMB, 3)))), lam(app(1, app(1, 0))))), lam(app(1, app(1, 0))))),
        b1,
    )


def make_2var_shared_fslp() -> Any:
    c_body = lam(app(2, app(1, app(2, app(1, 0)))))
    inner = app(lam(app(0, app(0, lift(I_COMB, 3)))), c_body)
    return app(lam(app(lam(inner), lift(EXP, 1))), FC)


def make_bflw_comm_utlc() -> Any:
    env: Dict[str, int] = {}
    rhss: List[Any] = []

    def push(nm: str, rhs: Any) -> None:
        rhss.append(rhs)
        for k_e in env:
            env[k_e] += 1
        env[nm] = 0

    push("c0", FC)
    push("c0i", lift(EXP, len(env)))
    push("L", lift(L_OP, len(env)))
    push("c1", app(env["L"], env["c0"]))
    push("c1i", app(env["L"], env["c0i"]))
    push("g", app(env["L"], lift(p68b.BUMP_BF_1, len(env))))
    push("gi", app(env["L"], lam(app(app(lift(L_OP, len(env) + 1), lift(EXP, len(env) + 1)), app(lift(FC, len(env) + 1), 0)))))

    def comp_seq(nms: List[str]) -> Any:
        x: Any = 0
        for nm in nms:
            x = app(env[nm] + 1, x)
        return lam(x)

    push("u", comp_seq(["c1i", "g", "c1"]))
    push("ui", comp_seq(["c1i", "gi", "c1"]))
    push("v", comp_seq(["c1i", "c0", "g", "c0i", "c1"]))
    push("vi", comp_seq(["c1i", "c0", "gi", "c0i", "c1"]))
    push("comm", comp_seq(["ui", "vi", "u", "v"]))
    body: Any = app(env["comm"], lift(I_COMB, len(env)))
    while rhss:
        body = app(lam(body), rhss.pop())
    assert is_closed_iter(body)
    return body


# =============================================================================
# 3. CORE LOCKSTEP `BF` + `NB` + 16-CLASS `PotBandOK` (`R <= 4`) AUDIT KERNEL
# =============================================================================

def enumerate_closed_d3(max_size: int) -> List[Tuple[int, Any]]:
    memo: Dict[Tuple[int, int], List[Any]] = {}

    def rec(sz: int, d: int) -> List[Any]:
        key = (sz, d)
        hit = memo.get(key)
        if hit is not None:
            return hit
        res: List[Any] = []
        if sz == 1:
            for v in range(d):
                res.append(v)
        if sz >= 2 and d < 3:
            for body in rec(sz - 1, d + 1):
                res.append([body])
        if sz >= 3:
            for s1 in range(1, sz - 1):
                s2 = sz - 1 - s1
                t1s = rec(s1, d)
                if not t1s:
                    continue
                t2s = rec(s2, d)
                for a in t1s:
                    for b in t2s:
                        res.append([a, b])
        memo[key] = res
        return res

    out: List[Tuple[int, Any]] = []
    for sz in range(1, max_size + 1):
        for tm in rec(sz, 0):
            if lam_depth_iter(tm) == 3:
                out.append((sz, tm))
    return out


def audit_d3_lockstep(
    name: str,
    tm: Any,
    max_steps: int = 80,
    sched: str = "fifo",
    scan_every: int = 10,
    max_pcs: int = 400,
    check_pl: bool = True,
) -> Dict[str, Any]:
    assert is_closed_iter(tm), f"Term {name} is not closed!"
    d_max = lam_depth_iter(tm)
    assert d_max <= 3, f"Expected d_max<=3 for {name}, got {d_max}"
    ast_sz = ast_size_iter(tm)

    bf = b52d.FastDyadicSkip(tm)
    nb = RationalNet(tm)
    phi_bf, src_bf = pwa.init_potentials(bf, tm)
    phi_nb, src_nb = pwa.init_potentials(nb, tm)
    bm_bf: Dict[int, Tuple[int, int]] = {}
    bm_nb: Dict[int, Tuple[int, int]] = {}
    pl_bf: Dict[int, Optional[p68b.PLFunc]] = {}

    pot_checks = 0
    pot_viol = 0
    rat_mismatches = 0
    max_r_ub = 0
    max_r_min = Q(0)
    max_abs_delta_wire = 0
    max_abs_delta_pn = 0
    live_max_pcs = 1
    pn_total = 0
    pn_ann = 0
    pn_comm_same = 0
    pn_comm_d1 = 0
    pn_comm_d2 = 0
    pn_val_diffs = 0
    pn_sign_flips = 0
    la_total = 0
    la_bit_flips = 0
    la_bit_flips_bf_gt1 = 0
    la_bit_flips_nb_gt1 = 0
    first_r_gt3 = None
    first_d2_pn = None
    first_la_flip = None

    def chk_pot(words: List[Tuple], bmemo: Dict[int, Tuple[int, int]], a_p: int, b_p: int, w: int) -> Tuple[int, int]:
        nonlocal pot_checks, pot_viol, max_r_ub, max_abs_delta_wire
        r, d = pwa.word_band_any(words, w, bmemo)
        pot_checks += 1
        if not (0 <= a_p <= 3 and 0 <= b_p <= 3 and d == b_p - a_p and r <= a_p + 1 <= 4):
            pot_viol += 1
            raise AssertionError(f"[{name}] PotBandOK(d<=3) violation: a={a_p}, b={b_p}, R={r}, D={d}")
        if r > max_r_ub:
            max_r_ub = r
        if abs(d) > max_abs_delta_wire:
            max_abs_delta_wire = abs(d)
        return r, d

    def scan_live(step: int) -> None:
        nonlocal max_r_min, live_max_pcs, first_r_gt3
        for port, (dst, wb) in bf.mate.items():
            a_p, b_p = phi_bf[port], phi_bf[dst]
            chk_pot(bf.words, bm_bf, a_p, b_p, wb)
            wn = nb.mate[port][1]
            chk_pot(nb.words, bm_nb, phi_nb[port], phi_nb[dst], wn)
            if check_pl and (a_p == 3 or step <= 2):
                fp_b = pwa.pl_of_word_any(bf.words, wb, pl_bf, max_pcs=max_pcs)
                if fp_b is not None:
                    rm, dl, pcs = pwa.pl_rmin_delta(fp_b)
                    assert dl == b_p - a_p and rm <= a_p + 1 <= 4
                    if rm > max_r_min:
                        max_r_min = rm
                    if pcs > live_max_pcs:
                        live_max_pcs = pcs
                    if rm > 3 and first_r_gt3 is None:
                        first_r_gt3 = {"step": step, "cls": [a_p, b_p], "R_min": str(rm), "Delta": dl, "pcs": pcs}

    steps = 0
    for st in range(max_steps):
        if not bf.todo:
            break
        h5mod.move_selected_to_front_ext(bf, sched)
        h5mod.move_selected_to_front_ext(nb, sched)
        bi, bj = bf.todo[0]
        ni, nj = nb.todo[0]
        if (bi, bj) != (ni, nj):
            rat_mismatches += 1
            raise AssertionError(f"[{name}@{st}] todo mismatch BF={(bi, bj)} vs NB={(ni, nj)}")
        ba, _, bwa = bf.nodes[bi]
        bb, _, bwb = bf.nodes[bj]
        na, _, nwa = nb.nodes[ni]
        nb_t, _, nwb = nb.nodes[nj]
        bwe = bf.mate[(bi, 0)][1]
        nwe = nb.mate[(ni, 0)][1]

        phi_bi = [phi_bf[(bi, k)] for k in range(len(colors.AUX[ba]) + 1)]
        phi_bj = [phi_bf[(bj, k)] for k in range(len(colors.AUX[bb]) + 1)]
        src_bi, src_bj = src_bf.get(bi), src_bf.get(bj)
        phi_ni = [phi_nb[(ni, k)] for k in range(len(colors.AUX[na]) + 1)]
        phi_nj = [phi_nb[(nj, k)] for k in range(len(colors.AUX[nb_t]) + 1)]
        src_ni, src_nj = src_nb.get(ni), src_nb.get(nj)
        assert phi_bi == phi_ni and phi_bj == phi_nj and src_bi == src_ni and src_bj == src_nj

        if ba + bb == "LA":
            la_total += 1
            chk_pot(bf.words, bm_bf, phi_bi[0], phi_bj[0], bwe)
            chk_pot(nb.words, bm_nb, phi_ni[0], phi_nj[0], nwe)
            vb_la = bf.ev(bwe, Q(1))
            vn_la = nb.ev(nwe, Q(1))
            if (vb_la <= 1) != (vn_la <= 1):
                la_bit_flips += 1
                if vb_la > 1:
                    la_bit_flips_bf_gt1 += 1
                else:
                    la_bit_flips_nb_gt1 += 1
                if first_la_flip is None:
                    first_la_flip = {"step": st, "phi_L": phi_bi[0], "phi_A": phi_bj[0], "bf_w1": str(vb_la), "nb_w1": str(vn_la)}

        if ba + bb == "PN":
            pn_total += 1
            assert src_bi is not None and src_bj is not None
            gwb = bf.cat(bf.cat(bwa, bwe), -bwb)
            gwn = nb.cat(nb.cat(nwa, nwe), -nwb)
            chk_pot(bf.words, bm_bf, src_bi, src_bj, gwb)
            chk_pot(nb.words, bm_nb, src_ni, src_nj, gwn)
            vb = bf.ev(gwb, Q(1))
            vn = nb.ev(gwn, Q(1))
            sb = (vb > 1) - (vb < 1)
            sn = (vn > 1) - (vn < 1)
            dl = src_bj - src_bi
            if abs(dl) > max_abs_delta_pn:
                max_abs_delta_pn = abs(dl)
            if sb == 0:
                pn_ann += 1
                assert dl == 0
            elif dl == 0:
                pn_comm_same += 1
            elif abs(dl) == 1:
                pn_comm_d1 += 1
            else:
                pn_comm_d2 += 1
                if first_d2_pn is None:
                    first_d2_pn = {"step": st, "srcP": src_bi, "srcN": src_bj, "Delta": dl, "gw_bf_1": str(vb)}
            if vb != vn:
                pn_val_diffs += 1
            if sb != sn:
                pn_sign_flips += 1
                raise AssertionError(f"UNEXPECTED BF!=NB PN SIGN FLIP on {name}@{st}!")

        pre_bf, pre_nb = bf.nid, nb.nid
        br = bf.step()
        nr = nb.step()
        if br[:3] != nr[:3]:
            rat_mismatches += 1
            raise AssertionError(f"[{name}@{st}] Rule mismatch BF={br[:3]} vs NB={nr[:3]}")
        pwa.update_potentials_after_step(phi_bf, src_bf, ba, bb, br[2], phi_bi, phi_bj, src_bi, src_bj, pre_bf)
        pwa.update_potentials_after_step(phi_nb, src_nb, na, nb_t, nr[2], phi_ni, phi_nj, src_ni, src_nj, pre_nb)
        steps += 1
        if scan_every == 1 or steps % scan_every == 0 or not bf.todo:
            scan_live(steps)

    scan_live(steps)
    bf.ev.cache_clear()
    bf.ab.cache_clear()
    bf._dy_memo.clear()
    nb.ev.cache_clear()
    nb.ab.cache_clear()

    return {
        "name": name,
        "ast": ast_sz,
        "d_max": d_max,
        "sched": sched,
        "steps": steps,
        "halted": not bf.todo,
        "pot_checks": pot_checks,
        "pot_viol": pot_viol,
        "rat_mismatches": rat_mismatches,
        "max_R_ub": max_r_ub,
        "max_R_min": str(max_r_min),
        "max_abs_delta_wire": max_abs_delta_wire,
        "max_abs_delta_pn": max_abs_delta_pn,
        "live_max_pcs": live_max_pcs,
        "la_total": la_total,
        "la_bit_flips": la_bit_flips,
        "la_bit_flips_bf_gt1": la_bit_flips_bf_gt1,
        "la_bit_flips_nb_gt1": la_bit_flips_nb_gt1,
        "pn_total": pn_total,
        "pn_ann": pn_ann,
        "pn_comm_same": pn_comm_same,
        "pn_comm_d1": pn_comm_d1,
        "pn_comm_d2": pn_comm_d2,
        "pn_val_diffs": pn_val_diffs,
        "pn_sign_flips": pn_sign_flips,
        "first_r_gt3": first_r_gt3,
        "first_d2_pn": first_d2_pn,
        "first_la_flip": first_la_flip,
    }


def audit_solvers_4sched(
    tm: Any,
    max_steps: int = 450,
    scheds: Tuple[str, ...] = ALL_SCHEDS,
    verify_rat_steps: int = 60,
    time_cap_s: float = 0.40,
    op_cap: int = 50_000,
    primary_sched_cap: Optional[Tuple[str, float, float, int]] = None,
) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for sc in scheds:
        pr9_tcap = time_cap_s
        h7_tcap = time_cap_s
        sc_ocap = op_cap
        if primary_sched_cap is not None and sc == primary_sched_cap[0]:
            pr9_tcap = primary_sched_cap[1]
            h7_tcap = primary_sched_cap[2]
            sc_ocap = primary_sched_cap[3]
        # 1. Bare PR9 FusedDetLC
        bf = b52d.FastDyadicSkip(tm)
        ft_pr9 = f61c.FusedDetLCRangeTable(bf.words)
        st_p, q1_p, pn_p, comm_p = 0, 0, 0, 0
        to_p = False
        tp0 = time.perf_counter()
        while bf.todo and st_p < max_steps:
            if (time.perf_counter() - tp0) > pr9_tcap:
                to_p = True
                break
            h5mod.move_selected_to_front_ext(bf, sc)
            i, j = bf.todo[0]
            a, _, wa = bf.nodes[i]
            b, _, wb = bf.nodes[j]
            if a + b == "PN":
                pn_p += 1
                gw = bf.cat(bf.cat(wa, bf.mate[(i, 0)][1]), -wb)
                rp = ft_pr9.eval_topsign_online(gw)
                if rp[0] != 0:
                    comm_p += 1
                qo = rp[2] if isinstance(rp[2], int) else 0
                if qo > q1_p:
                    q1_p = qo
            bf.step()
            st_p += 1
        wt_pr9 = ft_pr9.max_fused_width()
        bf.ev.cache_clear()
        bf.ab.cache_clear()
        bf._dy_memo.clear()

        # 2. Hybrid H7 (Mode 2) + exact RationalNet post-replay verification (so RatNet never steals H7's timer!)
        net7 = h7mod.HybridH7Net(tm, sched=sc, time_cap_s=h7_tcap, op_cap=sc_ocap, qmode=2)
        h7_log: List[Tuple[int, int, str, Optional[int]]] = []
        st7, q1_7, to7, rat_ok = 0, 0, False, 0
        try:
            while net7.todo and st7 < max_steps:
                qi, qj, qrule, qsgn, qops = net7.step_online()
                if qsgn is not None and qops > q1_7:
                    q1_7 = qops
                if len(h7_log) < verify_rat_steps:
                    h7_log.append((qi, qj, qrule, qsgn))
                st7 += 1
        except h5mod.H5BudgetExceeded:
            to7 = True
        wh7, wt7, wfg7, wbe7 = net7._ft.max_h7_width()
        net7.ev.cache_clear()
        net7.ab.cache_clear()
        net7._dy_memo.clear()

        if verify_rat_steps > 0 and h7_log:
            rnet = RationalNet(tm)
            for r_idx, (qi, qj, qrule, qsgn) in enumerate(h7_log):
                h5mod.move_selected_to_front_ext(rnet, sc)
                ri, rj = rnet.todo[0]
                ra, _, rwa = rnet.nodes[ri]
                rb, _, rwb = rnet.nodes[rj]
                rsgn = None
                if ra + rb == "PN":
                    pr = rnet.ev(rnet.mate[ri, 0][1], rnet.ev(rwa))
                    qr = rnet.ev(rwb)
                    rsgn = (pr > qr) - (pr < qr)
                rres = rnet.step()
                assert (qi, qj, qrule) == rres[:3] and qsgn == rsgn, (
                    f"H7 vs RationalNet mismatch [{sc}@{r_idx}]: {(qi, qj, qrule, qsgn)} vs {(rres[:3], rsgn)}"
                )
                rat_ok += 1
            rnet.ev.cache_clear()
            rnet.ab.cache_clear()

        out[sc] = {
            "u_pr9": st_p,
            "u_h7": st7,
            "pn": pn_p,
            "comm": comm_p,
            "PR9_Wt": wt_pr9,
            "PR9_q1": q1_p,
            "PR9_to": to_p,
            "W_h7": wh7,
            "W_h7_t": wt7,
            "W_h7_fg": wfg7,
            "W_h7_be": wbe7,
            "H7_q1": q1_7,
            "H7_to": to7,
            "rat_ok": rat_ok,
        }
    return out


# =============================================================================
# 4. RANDOM & EVOLUTIONARY CLOSED `d_max = 3` UTLC & PURE-`SKI` GENERATORS
# =============================================================================

ATOMS_SKI = [S_COMB, K_COMB, I_COMB]
ATOMS_D3 = [
    S_COMB, K_COMB, I_COMB, B_COMB, C_COMB, W_COM, T_COM, D, C2, L_OP,
    FC, EXP, UT_S509, BUMP1_D3, BUMP2_D3,
    app(S_COMB, K_COMB), app(S_COMB, I_COMB), app(B_COMB, C2), app(C_COMB, K_COMB),
    app(L_OP, FC), app(L_OP, EXP), app(C2, L_OP), app(K_COMB, I_COMB),
    lams(3, app(0, 0)), lams(3, app(2, app(1, 0))), lams(3, app(app(0, 1), 2)),
]


def rand_ski_tree(rng: random.Random, n_leaves: int) -> Any:
    if n_leaves <= 1:
        return rng.choice(ATOMS_SKI)
    k = rng.randint(1, n_leaves - 1)
    return app(rand_ski_tree(rng, k), rand_ski_tree(rng, n_leaves - k))


def rand_syn_d3(rng: random.Random, d: int, budget: int) -> Any:
    if budget <= 1 and d > 0:
        return rng.randrange(d)
    if d == 0:
        if rng.random() < 0.55 and budget >= 4:
            l = rng.randint(2, budget - 2)
            return [rand_syn_d3(rng, 0, l), rand_syn_d3(rng, 0, budget - 1 - l)]
        return [rand_syn_d3(rng, 1, budget - 1)]
    if d == 3:
        if budget <= 2 or rng.random() < 0.45:
            return rng.randrange(3)
        l = rng.randint(1, budget - 2)
        return [rand_syn_d3(rng, 3, l), rand_syn_d3(rng, 3, budget - 1 - l)]
    r = rng.random()
    if r < 0.22:
        return rng.randrange(d)
    if r < 0.58:
        return [rand_syn_d3(rng, d + 1, budget - 1)]
    l = rng.randint(1, max(1, budget - 2))
    return [rand_syn_d3(rng, d, l), rand_syn_d3(rng, d, budget - 1 - l)]


def mutate_d3(rng: random.Random, tm: Any) -> Any:
    r = rng.random()
    if r < 0.28:
        return app(rng.choice(ATOMS_D3), tm)
    if r < 0.56:
        return app(tm, rng.choice(ATOMS_D3))
    if isinstance(tm, list) and len(tm) == 2:
        if rng.random() < 0.5:
            return [mutate_d3(rng, tm[0]), tm[1]]
        return [tm[0], mutate_d3(rng, tm[1])]
    return rng.choice(ATOMS_D3)


def make_open_box_v3_exact(k: int, s: Optional[int] = None) -> Any:
    """Exact 3-lambda OpenBox2Lam_v3(k, s) (inlined from boss1_crucible_suite to avoid 13s import)."""
    if s is None:
        s = k
    env: Dict[str, int] = {}
    rhss: List[Any] = []
    def push(nm: str, rhs: Any) -> None:
        rhss.append(rhs)
        for key in env:
            env[key] += 1
        env[nm] = 0
    push("C2", C2)
    push("L", lift(L_OP, len(env)))
    push("E", lift(EXP, len(env)))
    push("FC", lift(FC, len(env)))
    push("D", lift(D, len(env)))
    h0 = lams(3, app(2, app(1, app(env["E"] + 3, app(app(env["L"] + 3, env["FC"] + 3), 0)))))
    push("H0", h0)
    push("S0", app(env["C2"], env["L"]))
    for i in range(1, k):
        push(f"S{i}", app(env["C2"], env[f"S{i - 1}"]))
    for i in range(1, k + 1):
        hp, sp = env[f"H{i - 1}"] + 3, env[f"S{i - 1}"] + 3
        push(f"H{i}", lams(3, apps(hp, 2, app(sp, apps(hp, 2, 1)), 0)))
    hk = env[f"H{k}"] + 1
    i1 = lift(I_COMB, len(env) + 1)
    push("F0", lam(apps(hk, i1, i1, app(env["E"] + 1, 0))))
    for j in range(1, s + 1):
        push(f"F{j}", app(env["C2"], env[f"F{j - 1}"]))
    fv, dv = env[f"F{s}"], env["D"]
    body: Any = app(dv, lam(app(dv + 1, app(fv + 1, 0))))
    while rhss:
        body = app(lam(body), rhss.pop())
    return body


def make_thue_morse_comb_exact(k: int, s: Optional[int] = None, shift_w: int = 2, shift_cnt: int = 2) -> Any:
    """Exact ThueMorseComb(k, s) (inlined from boss1_crucible_suite to avoid 13s import)."""
    if s is None:
        s = k
    env: Dict[str, int] = {}
    rhss: List[Any] = []
    def push(nm: str, rhs: Any) -> None:
        rhss.append(rhs)
        for key in env:
            env[key] += 1
        env[nm] = 0
    push("C2", C2)
    push("L", lift(L_OP, len(env)))
    push("E", lift(EXP, len(env)))
    push("FC", lift(FC, len(env)))
    push("D", lift(D, len(env)))
    bump_bf_2 = lam(app(lift(FC, 1), app(app(lift(L_OP, 1), lift(EXP, 1)), 0)))
    push("B0", lift(p68b.BUMP_BF_1, len(env)))
    push("A0", lift(bump_bf_2, len(env)))
    push("S0", env["L"] if shift_w == 1 else app(env["C2"], env["L"]))
    for i in range(1, k):
        push(f"S{i}", app(env["C2"], env[f"S{i - 1}"]))
    for i in range(1, k + 1):
        bp, ap, sp = env[f"B{i - 1}"] + 1, env[f"A{i - 1}"] + 1, env[f"S{i - 1}"] + 1
        push(f"B{i}", lam(app(bp, app(app(sp, ap), 0))))
        bp2, ap2, sp2 = env[f"B{i - 1}"] + 1, env[f"A{i - 1}"] + 1, env[f"S{i - 1}"] + 1
        push(f"A{i}", lam(app(ap2, app(app(sp2, bp2), 0))))
    cur: Any = 0
    for _ in range(shift_cnt):
        cur = app(env["E"] + 1, cur)
    push("F0", lam(app(env[f"B{k}"] + 1, cur)))
    for j in range(1, s + 1):
        push(f"F{j}", app(env["C2"], env[f"F{j - 1}"]))
    fv, dv = env[f"F{s}"], env["D"]
    body: Any = app(dv, lam(app(dv + 1, app(fv + 1, 0))))
    while rhss:
        body = app(lam(body), rhss.pop())
    return body


def main() -> None:
    print("=" * 124)
    print("SPRINT 70 — TRACK 70L1: d_max(t) <= 3 SKI CONSTANT-WINDOW [1, 4] UNIVERSALITY & BOSS-1 THRESHOLD AUDIT")
    print("=" * 124, flush=True)

    seen_json: set[str] = set()
    tot_pot_checks = 0
    tot_pot_viol = 0
    tot_rat_mm = 0
    tot_lockstep_steps = 0
    tot_h7_rat_steps = 0
    tot_pns = 0
    tot_pn_ann = 0
    tot_pn_d1 = 0
    tot_pn_d2 = 0
    tot_pn_val_diffs = 0
    tot_pn_sign_flips = 0
    tot_la = 0
    tot_la_flips = 0
    global_max_r_ub = 0

    global_max_pr9 = {sc: 0 for sc in ALL_SCHEDS}
    global_max_h7 = {sc: 0 for sc in ALL_SCHEDS}
    global_max_h7_t = {sc: 0 for sc in ALL_SCHEDS}

    # -------------------------------------------------------------------------
    # BATTERY 1: EXHAUSTIVE MINIMAL-WITNESS CENSUS (ALL 729 closed d_max=3, ast<=9 + diffDepth3 + LA flips)
    # -------------------------------------------------------------------------
    print("\n[BATTERY 1] Exhaustive census of ALL 729 closed d_max=3 terms (ast <= 9) + diffDepth3 + LA-flip witnesses:", flush=True)
    smalls = enumerate_closed_d3(9)
    min_witnesses: Dict[str, Optional[Dict[str, Any]]] = {
        "R_gt3": None,
        "abs_delta_2": None,
        "pn_sign_flip": None,
        "la_beta_bit_flip_d2": None,
        "la_beta_bit_flip_d3_fwd": None,
        "la_beta_bit_flip_d3_rev": None,
    }
    b1_count = 0
    for idx, (sz, tm) in enumerate(smalls):
        sk = json.dumps(tm, separators=(",", ":"))
        if sk in seen_json:
            continue
        seen_json.add(sk)
        b1_count += 1
        r = audit_d3_lockstep(f"small_d3_{sz}_{idx}", tm, max_steps=30, sched="fifo", scan_every=15, max_pcs=120, check_pl=(min_witnesses["R_gt3"] is None or sz <= 7))
        tot_pot_checks += r["pot_checks"]
        tot_pot_viol += r["pot_viol"]
        tot_rat_mm += r["rat_mismatches"]
        tot_lockstep_steps += r["steps"]
        tot_pns += r["pn_total"]
        tot_pn_ann += r["pn_ann"]
        tot_pn_d1 += r["pn_comm_d1"]
        tot_pn_d2 += r["pn_comm_d2"]
        tot_pn_val_diffs += r["pn_val_diffs"]
        tot_pn_sign_flips += r["pn_sign_flips"]
        tot_la += r["la_total"]
        tot_la_flips += r["la_bit_flips"]
        global_max_r_ub = max(global_max_r_ub, r["max_R_ub"])
        if r["first_r_gt3"] and min_witnesses["R_gt3"] is None:
            min_witnesses["R_gt3"] = {"ast": sz, "term_db": tm, "detail": r["first_r_gt3"]}
        if r["first_d2_pn"] and min_witnesses["abs_delta_2"] is None:
            min_witnesses["abs_delta_2"] = {"ast": sz, "term_db": tm, "detail": r["first_d2_pn"]}

    # Explicit minimal witnesses (`termDiffDepth3` ast=11, `T I (K I)` d=2 LA-flip, `d3_LAFlip_fwd/rev`)
    for wkey, wnm, wtm in [
        ("abs_delta_2", "termDiffDepth3", TERM_DIFF_DEPTH3),
        ("la_beta_bit_flip_d2", "T I (K I)", TERM_LA_FLIP_D2),
        ("la_beta_bit_flip_d3_fwd", "LAFlip_D3_Fwd", TERM_LA_FLIP_D3_FWD),
        ("la_beta_bit_flip_d3_rev", "LAFlip_D3_Rev", TERM_LA_FLIP_D3_REV),
    ]:
        if lam_depth_iter(wtm) == 3:
            seen_json.add(json.dumps(wtm, separators=(",", ":")))
        r = audit_d3_lockstep(wnm, wtm, max_steps=80, sched="fifo", scan_every=1, max_pcs=200, check_pl=True)
        tot_pot_checks += r["pot_checks"]
        tot_pot_viol += r["pot_viol"]
        tot_rat_mm += r["rat_mismatches"]
        tot_lockstep_steps += r["steps"]
        tot_pns += r["pn_total"]
        tot_pn_ann += r["pn_ann"]
        tot_pn_d1 += r["pn_comm_d1"]
        tot_pn_d2 += r["pn_comm_d2"]
        tot_pn_val_diffs += r["pn_val_diffs"]
        tot_pn_sign_flips += r["pn_sign_flips"]
        tot_la += r["la_total"]
        tot_la_flips += r["la_bit_flips"]
        global_max_r_ub = max(global_max_r_ub, r["max_R_ub"])
        if wkey == "abs_delta_2" and r["first_d2_pn"]:
            min_witnesses[wkey] = {"ast": r["ast"], "d_max": r["d_max"], "term_db": wtm, "detail": r["first_d2_pn"]}
        elif "la_beta_bit_flip" in wkey and r["first_la_flip"]:
            min_witnesses[wkey] = {"ast": r["ast"], "d_max": r["d_max"], "term_db": wtm, "detail": r["first_la_flip"]}

    print(f"  [t={time.perf_counter()-T0:.1f}s] Audited {b1_count} exhaustive closed d_max=3 (ast<=9) + 4 targeted minimal witnesses (0 PN flips!):")
    for k_w, v_w in min_witnesses.items():
        print(f"    {k_w:24s}: {v_w}")

    # -------------------------------------------------------------------------
    # BATTERY 2: CURATED `d_max = 3` TITANS, COMPACT `Casc_D3` / `OpenBox_D3`, & SKI-COMPILED TITANS
    # -------------------------------------------------------------------------
    print("\n[BATTERY 2] Curated d_max=3 Titans, Compact Casc_D3/OpenBox_D3, & SKI-Compiled Boss-1 Titans (4 schedules):", flush=True)
    res67 = json.loads((ROOT / "sprint_67" / "06_strahler3_adversarial_falsifier_siege" / "strahler3_siege_results.json").read_text(encoding="utf-8"))
    v1_67 = {r["name"]: json.loads(r["term_db"]) for r in res67["rust_siege"]["vector1_cascading_compilation"]}

    fo_e, depth_e, _ = b54d.make_bf_tqbf_fo("E", 0)
    s_e = depth_e + 7
    tqbf_e = app(lam(lams(s_e - 1, app(s_e - 1, lift(I_COMB, s_e)))), app(fo_e, b54d.k_ret(s_e, I_COMB)))
    fo_a, depth_a, _ = b54d.make_bf_tqbf_fo("A", 0)
    s_a = depth_a + 7
    tqbf_a = app(lam(lams(s_a - 1, app(s_a - 1, lift(I_COMB, s_a)))), app(fo_a, b54d.k_ret(s_a, I_COMB)))

    ski_compile_table: List[Dict[str, Any]] = []
    ski_targets = [
        ("FC", FC),
        ("EXP", EXP),
        ("UT_S509(D,I)", apps(UT_S509, D, I_COMB)),
        ("BUMP_BF_1", p68b.BUMP_BF_1),
        ("CascUTLC_BF(k=1)", v1_67["CascUTLC_BF(k=1)"]),
        ("CascUTLC_BF(k=2)", v1_67["CascUTLC_BF(k=2)"]),
        ("OpenBox2Lam_v1(k=2)", ubp.make_open_box_mlam(2, 2, 2, "I", "D_Fs")),
        ("OpenBox2Lam_v3_BUMP(k=2)", make_open_box_v3_exact(2, 2)),
        ("ThueMorseComb(k=2)", make_thue_morse_comb_exact(2)),
        ("TinyChurchBF(k4)", v1_67["TinyChurchBF(k4,s4,w2,sc1)"]),
        ("OverlapTM_s0(k=2)", pav.make_overlap_tm(2, 3, "zero")),
        ("T_TopSign(E,0)", tqbf_e),
        ("T_TopSign(A,0)", tqbf_a),
    ]
    ski_compiled_cache: Dict[str, Any] = {}
    for nm, tm in ski_targets:
        c_bc = db_to_comb(tm, use_bc=True)
        csz = comb_size(c_bc)
        db_bc = comb_to_db(c_bc, pure_ski=False)
        a_bc, d_bc = ast_size_iter(db_bc), lam_depth_iter(db_bc)
        assert d_bc <= 3 and is_closed_iter(db_bc)
        db_ps = comb_to_db(c_bc, pure_ski=True)
        a_ps, d_ps = ast_size_iter(db_ps), lam_depth_iter(db_ps)
        assert d_ps <= 3 and is_closed_iter(db_ps)
        ski_compile_table.append({
            "name": nm,
            "orig_d_max": lam_depth_iter(tm),
            "orig_ast": ast_size_iter(tm),
            "comb_nodes": csz,
            "skibc_ast": a_bc,
            "skibc_d_max": d_bc,
            "pure_ski_ast": a_ps,
            "pure_ski_d_max": d_ps,
        })
        ski_compiled_cache[f"SKIBC({nm})"] = db_bc
        if nm == "BUMP_BF_1":
            ski_compiled_cache["PureSKI(BUMP_BF_1)"] = db_ps

    curated_d3: List[Tuple[str, Any, int, int, float, int, Optional[Tuple[str, float, float, int]]]] = [
        # (name, tm, ms_lock, ms_sol, tcap, op_cap, primary_sched_cap=(sc, pr9_tcap, h7_tcap, h7_opcap))
        ("termK3I", TERM_K3I, 30, 30, 0.08, 25_000, None),
        ("FC I", app(FC, I_COMB), 40, 40, 0.08, 25_000, None),
        ("EXP I", app(EXP, I_COMB), 40, 40, 0.08, 25_000, None),
        ("UT_S509(D, I)", apps(UT_S509, D, I_COMB), 80, 80, 0.08, 25_000, None),
        ("C2(UT_S509) D I", apps(app(C2, UT_S509), D, I_COMB), 90, 90, 0.08, 25_000, None),
        ("Omega_SKI", OMEGA_SKI, 90, 90, 0.08, 25_000, None),
        ("BUMP1_D3 I", app(BUMP1_D3, I_COMB), 60, 60, 0.08, 25_000, None),
        ("C2(BUMP1_D3) I", apps(C2, BUMP1_D3, I_COMB), 90, 90, 0.08, 25_000, None),
        ("SKIBC(BUMP_BF_1)", ski_compiled_cache["SKIBC(BUMP_BF_1)"], 60, 60, 0.08, 25_000, None),
        ("PureSKI(BUMP_BF_1)", ski_compiled_cache["PureSKI(BUMP_BF_1)"], 240, 240, 0.08, 25_000, None),
        ("Casc_D3(k=2,s=2)", make_casc_d3(2, 2), 60, 750, 0.09, 45_000, ("se_dpn", 0.45, 0.40, 80_000)),
        ("Casc_D3(k=3,s=3)", make_casc_d3(3, 3), 60, 950, 0.09, 45_000, ("se_dpn", 0.70, 0.50, 100_000)),
        ("Casc_D3(k=4,s=4)", make_casc_d3(4, 4), 60, 1100, 0.09, 45_000, ("se_dpn", 1.10, 0.65, 140_000)),
        ("OpenBox_D3(k=2,s=2)", make_openbox_d3(2, 2), 60, 1000, 0.09, 45_000, ("se_dpn", 0.35, 1.00, 160_000)),
        ("OpenBox_D3(k=3,s=3)", make_openbox_d3(3, 3), 60, 1300, 0.09, 45_000, ("se_dpn", 0.40, 1.50, 220_000)),
        ("OpenBox_D3(k=4,s=4)", make_openbox_d3(4, 4), 60, 1600, 0.09, 45_000, ("se_dpn", 0.45, 2.00, 280_000)),
        ("SKIBC(CascUTLC_k1)", ski_compiled_cache["SKIBC(CascUTLC_BF(k=1))"], 25, 100, 0.035, 12_000, None),
        ("SKIBC(CascUTLC_k2)", ski_compiled_cache["SKIBC(CascUTLC_BF(k=2))"], 25, 100, 0.035, 12_000, None),
        ("SKIBC(OpenBox_v1_k2)", ski_compiled_cache["SKIBC(OpenBox2Lam_v1(k=2))"], 25, 100, 0.035, 12_000, None),
        ("SKIBC(OpenBox_v3_k2)", ski_compiled_cache["SKIBC(OpenBox2Lam_v3_BUMP(k=2))"], 25, 100, 0.035, 12_000, None),
        ("SKIBC(ThueMorse_k2)", ski_compiled_cache["SKIBC(ThueMorseComb(k=2))"], 25, 100, 0.035, 12_000, None),
        ("SKIBC(TinyChurch_k4)", ski_compiled_cache["SKIBC(TinyChurchBF(k4))"], 25, 100, 0.035, 12_000, None),
        ("SKIBC(OverlapTM_k2)", ski_compiled_cache["SKIBC(OverlapTM_s0(k=2))"], 25, 100, 0.035, 12_000, None),
    ]

    curated_rows: List[Dict[str, Any]] = []
    for nm, tm, ms_lock, ms_sol, tcap, ocap, psc in curated_d3:
        seen_json.add(json.dumps(tm, separators=(",", ":")))
        vrat = 6 if ast_size_iter(tm) > 600 else 15
        r = audit_d3_lockstep(nm, tm, max_steps=ms_lock, sched="fifo", scan_every=25, max_pcs=180, check_pl=(ast_size_iter(tm) <= 100))
        sol = audit_solvers_4sched(tm, max_steps=ms_sol, scheds=ALL_SCHEDS, verify_rat_steps=vrat, time_cap_s=tcap, op_cap=ocap, primary_sched_cap=psc)
        r["solvers_4sched"] = sol
        curated_rows.append(r)

        tot_pot_checks += r["pot_checks"]
        tot_pot_viol += r["pot_viol"]
        tot_rat_mm += r["rat_mismatches"]
        tot_lockstep_steps += r["steps"]
        tot_pns += r["pn_total"]
        tot_pn_ann += r["pn_ann"]
        tot_pn_d1 += r["pn_comm_d1"]
        tot_pn_d2 += r["pn_comm_d2"]
        tot_pn_val_diffs += r["pn_val_diffs"]
        tot_pn_sign_flips += r["pn_sign_flips"]
        tot_la += r["la_total"]
        tot_la_flips += r["la_bit_flips"]
        global_max_r_ub = max(global_max_r_ub, r["max_R_ub"])

        for s_nm, sd in sol.items():
            global_max_pr9[s_nm] = max(global_max_pr9[s_nm], sd["PR9_Wt"])
            global_max_h7[s_nm] = max(global_max_h7[s_nm], sd["W_h7"])
            global_max_h7_t[s_nm] = max(global_max_h7_t[s_nm], sd["W_h7_t"])
            tot_h7_rat_steps += sd["rat_ok"]

        mx_p = max(sd["PR9_Wt"] for sd in sol.values())
        mx_7 = max(sd["W_h7"] for sd in sol.values())
        print(
            f"  {nm:24s} d={r['d_max']} ast={r['ast']:4d} | R_ub={r['max_R_ub']} |dPN|={r['max_abs_delta_pn']} "
            f"laF={r['la_bit_flips']:2d} pnF={r['pn_sign_flips']} | "
            f"PR9={mx_p:2d} H7={mx_7:2d} (se={sol['se_dpn']['W_h7']:2d},fi={sol['fifo']['W_h7']:2d},li={sol['lifo']['W_h7']:2d},ou={sol['outer']['W_h7']:2d})",
            flush=True,
        )

    # -------------------------------------------------------------------------
    # BATTERY 2B: `0`-`COMM` `TQBF` / BFLW COMMUTATOR DICHOTOMY (`Orig` vs `SKIBC` vs `PureSKI`)
    # -------------------------------------------------------------------------
    print(f"\n[BATTERY 2B, t={time.perf_counter()-T0:.1f}s] 0-COMM Stratified F-SLP & BFLW Commutator Dichotomy (`Orig` vs `SKIBC` vs `PureSKI`):", flush=True)
    tqbf_comm_rows: List[Dict[str, Any]] = []
    for base_nm, base_tm in [
        ("Small_0COMM_FSLP", make_small_0comm_fslp()),
        ("2VarShared_FSLP", make_2var_shared_fslp()),
        ("BFLW_Comm_Gate", make_bflw_comm_utlc()),
    ]:
        skibc_tm, _ = compile_ski(base_tm, True, False)
        pski_tm, _ = compile_ski(base_tm, True, True)
        for vtag, vtm, cap_st, use_fast in [
            ("Orig", base_tm, 500, False),
            ("SKIBC", skibc_tm, 1200, base_nm == "BFLW_Comm_Gate"),
            ("PureSKI", pski_tm, 4500 if base_nm == "BFLW_Comm_Gate" else 1500, base_nm == "BFLW_Comm_Gate"),
        ]:
            net = b52d.FastDyadicSkip(vtm) if use_fast else RationalNet(vtm)
            st = 0
            pns = 0
            anns = 0
            comms = 0
            while net.todo and st < cap_st:
                i, j = net.todo[0]
                a, _, wa = net.nodes[i]
                b, _, wb = net.nodes[j]
                if a + b == "PN":
                    pns += 1
                    if net.ev(net.mate[(i, 0)][1], net.ev(wa, Q(1))) == net.ev(wb, Q(1)):
                        anns += 1
                    else:
                        comms += 1
                net.step()
                st += 1
            halted = not net.todo
            net.ev.cache_clear()
            net.ab.cache_clear()
            if hasattr(net, "_dy_memo"):
                net._dy_memo.clear()
            row = {
                "circuit": base_nm,
                "encoding": vtag,
                "d_max": lam_depth_iter(vtm),
                "ast": ast_size_iter(vtm),
                "steps": st,
                "halted": halted,
                "pn": pns,
                "ann": anns,
                "comm": comms,
            }
            tqbf_comm_rows.append(row)
            print(f"  {vtag:7s}({base_nm:16s}) d={row['d_max']:2d} ast={row['ast']:4d} | u={st:4d} halted={str(halted):5s} | PN={pns:3d} ANN={anns:3d} COMM={comms:3d}", flush=True)

    # -------------------------------------------------------------------------
    # BATTERY 3: `330` RANDOM & EVOLUTIONARY CLOSED `d_max = 3` UTLC & PURE-`SKI` TERMS
    # -------------------------------------------------------------------------
    print(f"\n[BATTERY 3, t={time.perf_counter()-T0:.1f}s] Auditing 330 random & evolutionary closed d_max=3 UTLC & pure-SKI terms:", flush=True)
    rng = random.Random(20267011)
    b3_pool: List[Tuple[str, Any]] = []

    # 110 random closed pure-{S,K,I} trees (d_max = 3)
    tries = 0
    while len(b3_pool) < 110 and tries < 2000:
        tries += 1
        tm = rand_ski_tree(rng, rng.randint(4, 11))
        if lam_depth_iter(tm) != 3 or ast_size_iter(tm) > 130:
            continue
        sk = json.dumps(tm, separators=(",", ":"))
        if sk not in seen_json:
            seen_json.add(sk)
            b3_pool.append((f"rnd_ski_{len(b3_pool)}", tm))

    # 110 random syntactic closed d_max=3 ASTs
    tries = 0
    while len(b3_pool) < 220 and tries < 2000:
        tries += 1
        tm = rand_syn_d3(rng, 0, rng.randint(10, 28))
        if lam_depth_iter(tm) != 3:
            continue
        sk = json.dumps(tm, separators=(",", ":"))
        if sk not in seen_json:
            seen_json.add(sk)
            b3_pool.append((f"rnd_syn3_{len(b3_pool)-110}", tm))

    # 110 evolutionary d_max=3 stress terms
    evo_parents = [
        apps(UT_S509, D, I_COMB), apps(C2, BUMP1_D3, I_COMB),
        apps(C2, BUMP2_D3, D), OMEGA_SKI, apps(B_COMB, C2, L_OP, D),
    ] + [tm for _, tm in b3_pool[:18]]
    tries = 0
    while len(b3_pool) < 330 and tries < 3000:
        tries += 1
        tm = mutate_d3(rng, rng.choice(evo_parents))
        if lam_depth_iter(tm) != 3 or ast_size_iter(tm) > 150:
            continue
        sk = json.dumps(tm, separators=(",", ":"))
        if sk not in seen_json:
            seen_json.add(sk)
            b3_pool.append((f"evo_d3_{len(b3_pool)-220}", tm))

    b3_summary: Dict[str, Any] = {
        "count": len(b3_pool),
        "terms_with_pn_d2": 0,
        "terms_with_pn_val_diff": 0,
        "terms_with_pn_sign_flip": 0,
        "terms_with_la_bit_flip": 0,
        "max_PR9_Wt_b3": 0,
        "max_W_h7_b3": 0,
        "top_stress": [],
    }
    stress_heap: List[Tuple[int, str, Any, Dict[str, Any]]] = []
    for idx, (nm, tm) in enumerate(b3_pool):
        sc = ALL_SCHEDS[idx % 4]
        r = audit_d3_lockstep(nm, tm, max_steps=26, sched=sc, scan_every=13, max_pcs=120, check_pl=False)
        tot_pot_checks += r["pot_checks"]
        tot_pot_viol += r["pot_viol"]
        tot_rat_mm += r["rat_mismatches"]
        tot_lockstep_steps += r["steps"]
        tot_pns += r["pn_total"]
        tot_pn_ann += r["pn_ann"]
        tot_pn_d1 += r["pn_comm_d1"]
        tot_pn_d2 += r["pn_comm_d2"]
        tot_pn_val_diffs += r["pn_val_diffs"]
        tot_pn_sign_flips += r["pn_sign_flips"]
        tot_la += r["la_total"]
        tot_la_flips += r["la_bit_flips"]
        global_max_r_ub = max(global_max_r_ub, r["max_R_ub"])

        if r["pn_comm_d2"] > 0:
            b3_summary["terms_with_pn_d2"] += 1
        if r["pn_val_diffs"] > 0:
            b3_summary["terms_with_pn_val_diff"] += 1
        if r["pn_sign_flips"] > 0:
            b3_summary["terms_with_pn_sign_flip"] += 1
        if r["la_bit_flips"] > 0:
            b3_summary["terms_with_la_bit_flip"] += 1

        sol1 = audit_solvers_4sched(tm, max_steps=36, scheds=(sc,), verify_rat_steps=(10 if idx % 3 == 0 else 0), time_cap_s=0.035, op_cap=12_000)
        sd = sol1[sc]
        global_max_pr9[sc] = max(global_max_pr9[sc], sd["PR9_Wt"])
        global_max_h7[sc] = max(global_max_h7[sc], sd["W_h7"])
        global_max_h7_t[sc] = max(global_max_h7_t[sc], sd["W_h7_t"])
        b3_summary["max_PR9_Wt_b3"] = max(b3_summary["max_PR9_Wt_b3"], sd["PR9_Wt"])
        b3_summary["max_W_h7_b3"] = max(b3_summary["max_W_h7_b3"], sd["W_h7"])
        tot_h7_rat_steps += sd["rat_ok"]
        stress_heap.append((max(sd["PR9_Wt"], sd["W_h7"]) * 100 + sd["H7_q1"], nm, tm, sd))

    stress_heap.sort(key=lambda x: -x[0])
    for _, nm, tm, _ in stress_heap[:5]:
        sol4 = audit_solvers_4sched(tm, max_steps=100, scheds=ALL_SCHEDS, verify_rat_steps=25, time_cap_s=0.10, op_cap=25_000)
        for s_nm, sd in sol4.items():
            global_max_pr9[s_nm] = max(global_max_pr9[s_nm], sd["PR9_Wt"])
            global_max_h7[s_nm] = max(global_max_h7[s_nm], sd["W_h7"])
            global_max_h7_t[s_nm] = max(global_max_h7_t[s_nm], sd["W_h7_t"])
            tot_h7_rat_steps += sd["rat_ok"]
        b3_summary["top_stress"].append({"name": nm, "ast": ast_size_iter(tm), "solvers_4sched": sol4})

    wall_s = round(time.perf_counter() - T0, 2)
    total_distinct_d3 = len(seen_json)
    assert tot_pot_viol == 0 and tot_rat_mm == 0 and tot_pn_sign_flips == 0 and global_max_r_ub <= 4

    results = {
        "status": "ALL_CHECKS_PASSED",
        "wall_seconds": wall_s,
        "total_distinct_d3_terms": total_distinct_d3,
        "battery_counts": {
            "battery1_exhaustive_small_d3": b1_count,
            "battery2_curated_and_ski_titans": len(curated_rows),
            "battery3_random_ski_and_evo_d3": len(b3_pool),
        },
        "totals": {
            "lockstep_bf_nb_steps": tot_lockstep_steps,
            "h7_rat_verified_steps": tot_h7_rat_steps,
            "pot_band_checks": tot_pot_checks,
            "pot_band_violations": tot_pot_viol,
            "rationalnet_mismatches": tot_rat_mm,
            "global_max_R_ub": global_max_r_ub,
            "la_total": tot_la,
            "la_bf_nb_bit_flips": tot_la_flips,
            "pn_total": tot_pns,
            "pn_ann": tot_pn_ann,
            "pn_comm_abs_delta_1": tot_pn_d1,
            "pn_comm_abs_delta_2": tot_pn_d2,
            "pn_bf_nb_val_diffs": tot_pn_val_diffs,
            "pn_bf_nb_decision_flips": tot_pn_sign_flips,
        },
        "solver_maxima_by_schedule": {
            sc: {
                "max_PR9_Wt": global_max_pr9[sc],
                "max_W_h7": global_max_h7[sc],
                "max_W_h7_table": global_max_h7_t[sc],
            }
            for sc in ALL_SCHEDS
        },
        "exhaustive_minimal_witnesses": min_witnesses,
        "ski_compilation_table": ski_compile_table,
        "curated_and_ski_titans": curated_rows,
        "tqbf_0comm_ski_dichotomy": tqbf_comm_rows,
        "battery3_summary": b3_summary,
    }

    out_path = HERE / "depth3_ski_window14_results.json"
    out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")

    print("\n" + "=" * 124)
    print(f"FINAL SUMMARY — STATUS={results['status']} | wall={wall_s}s | distinct d_max=3 terms={total_distinct_d3}")
    print(f"  Lockstep BF+NB steps={tot_lockstep_steps} | H7 RatNet steps={tot_h7_rat_steps} | Mismatches={tot_rat_mm}")
    print(f"  PotBandOK(R<=4) checks={tot_pot_checks} | Violations={tot_pot_viol} | global_max_R_ub={global_max_r_ub} (<= 4!)")
    print(f"  LA total={tot_la} | BF!=NB LA beta-bit flips={tot_la_flips}")
    print(f"  PN total={tot_pns} | ANN={tot_pn_ann} | |Delta|=1:{tot_pn_d1} | |Delta|=2:{tot_pn_d2} | BF!=NB val_diffs={tot_pn_val_diffs} | PN decision flips={tot_pn_sign_flips}")
    for sc in ALL_SCHEDS:
        m = results["solver_maxima_by_schedule"][sc]
        print(f"  [{sc:6s}] max_PR9_Wt={m['max_PR9_Wt']:2d} | max_W_h7={m['max_W_h7']:2d} (table={m['max_W_h7_table']:2d})")
    print(f"  Saved: {out_path}")
    print("=" * 124, flush=True)


if __name__ == "__main__":
    main()
