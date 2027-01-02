#!/usr/bin/env python3
r"""Sprint 73 — Track 73B1: Highway #10+ (`Underflow-Coalesced + lambda_pos Polarized Slicing +
Deterministic Plandowski/Lohrey SLP-LCP`) Python Reference Implementation.

Three exact, 100%-sound upgrades over Track 72D1's `0 / 30,000`-abort Highway #10:
  - Upgrade 1 (Underflow Range Coalescing):
      (a) Barrier-tracked `commit_len` inside `RopeSpineCursor` collapses `0^k`-ladder underflow
          fragments (`req = P . 0^k, ub_rem = 1 -> None`) directly into `(req = P, ub_rem = K -> None)`.
      (b) Post-trace interval coalescing & EOF subsumption inside `WordCache` merges adjacent or
          overlapping `0^k` intervals for both `some = False` underflow guards AND compatible
          right-tail `some = True` clauses (`O_hi == O_lo ++ 0^{a_hi - a_lo}`).
  - Upgrade 2 (`lambda_pos` Polarized Demand Slicing — Accattoli-Sacerdoti Coen-Wu):
      Precomputes an `O(1)` `PolarSlice` summary for every `OpNet` `Wire`:
      - Exact bicyclic `PureShift(pop, push)` monoid collapsing arbitrary chains of `Id`, `X`, `-X`,
        `Raise0(+-k)`, AND `Bridge(PureShift(p, 0))` (= `PureShift(p + 1, 0)`) in `O(1)`!
      - Closed-form `O(1)` `BridgePure(p, q)` (`q > 0`) evaluation for positive/negative `B`-guards!
      - `Wrapped(pre, core, post)` and `Split(pre, left, mid, right, post)` peeling outer shift
        chains in `O(1)` and sharing `core`'s `WordCache` across all shift wrappers!
  - Upgrade 3 (Deterministic Poly-Time Plandowski/Lohrey SLP-LCP):
      Upgrades `RopeStore` with:
      - Lohrey Tight-Hull minimal-spanning descent (`tight_descend`),
      - `O(height)` `leading_bit_run` (zero splitting against uniform runs),
      - 4-tuple `lcp_memo[(a, oa, b, ob)] = (proven_eq, is_exact_lcp)` prefix reuse,
      - Exact deterministic Plandowski Period-Halving for overlapping self-equality (`a == b, oa < ob`),
      - Deterministic zero-collision `exact_lcp_sub` & `exact_lcp` (Karp-Rabin Mersenne-61 used
        STRICTLY as a sound reject-filter; equality is NEVER accepted on hash match alone!).

Strictly isolated inside:
  `d:\Documents\Google Gemini\Bookkeeping Research\sprint_73\02_highway10plus_50k_siege_and_weapon18_comb_hunter\`
"""
from __future__ import annotations

from functools import cache
import json
from pathlib import Path
import sys
import time
from typing import Any, Dict, List, Optional, Tuple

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
    ROOT / "sprint_72" / "04_highway10_slp_rope_spineclause_and_maxc_siege",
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
):
    if _p.is_dir() and str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

from general import Net as RationalNet, colors  # noqa: E402
import unresolved_kernel_hunter as ukh  # noqa: E402
import highway9_dyck_prototype as h9  # noqa: E402


# =============================================================================
# 1. UPGRADE 3: Deterministic Plandowski / Lohrey Balanced AVL-SLP RopeStore
# =============================================================================

M61 = (1 << 61) - 1
BASE_H = 1315423911
INV_BM1 = pow(BASE_H - 1, M61 - 2, M61)


class Highway10PlusBudgetExceeded(Exception):
    pass


class RopeStorePlus:
    """
    Persistent hash-consed AVL-balanced SLP binary rope store with:
      - Lohrey tight-hull minimal spanning descent,
      - O(height) `leading_bit_run`,
      - 4-tuple `lcp_memo[(a, oa, b, ob)] -> (proven_eq, is_exact_lcp)`,
      - Exact Plandowski Period-Halving self-reduction for overlapping slices,
      - Deterministic zero-collision `exact_eq_sub` and `exact_lcp_sub`.
    Node tuple:
      (is_run, bit, left, right, length, runs, first_sym, first_cnt, last_sym, last_cnt, height, h1, pow_b)
    """
    __slots__ = (
        "nodes", "run_intern", "cat_intern", "lcp_memo",
        "ops", "op_cap", "max_height", "max_bits", "max_runs",
        "period_halvings", "lcp_memo_hits",
    )

    def __init__(self, op_cap: int = 10_000_000):
        self.nodes: List[Tuple] = [
            (True, 2, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 1)
        ]
        self.run_intern: Dict[Tuple[int, int], int] = {}
        self.cat_intern: Dict[Tuple[int, int], int] = {}
        # (a, oa, b, ob) -> (proven_eq_len, is_exact_lcp)
        self.lcp_memo: Dict[Tuple[int, int, int, int], Tuple[int, bool]] = {}
        self.ops = 0
        self.op_cap = op_cap
        self.max_height = 0
        self.max_bits = 0
        self.max_runs = 0
        self.period_halvings = 0
        self.lcp_memo_hits = 0

    def bump(self, n: int = 1) -> None:
        self.ops += n
        if self.ops > self.op_cap:
            raise Highway10PlusBudgetExceeded()

    def length(self, u: int) -> int:
        return self.nodes[u][4]

    def first_sym(self, u: int) -> int:
        return self.nodes[u][6]

    def leading_zeros(self, u: int) -> int:
        nd = self.nodes[u]
        return nd[7] if nd[6] == 0 else 0

    def trailing_zeros(self, u: int) -> int:
        nd = self.nodes[u]
        return nd[9] if nd[8] == 0 else 0

    def is_all_zeros(self, u: int) -> bool:
        if u == 0:
            return True
        nd = self.nodes[u]
        return nd[6] == 0 and nd[7] == nd[4]

    def mk_run(self, bit: int, cnt: int) -> int:
        if cnt <= 0:
            return 0
        key = (bit, cnt)
        ex = self.run_intern.get(key)
        if ex is not None:
            return ex
        self.bump(1)
        pb = pow(BASE_H, cnt, M61)
        val = bit + 1
        h1 = (val * ((pb - 1) % M61) % M61) * INV_BM1 % M61
        nid = len(self.nodes)
        self.nodes.append((True, bit, 0, 0, cnt, 1, bit, cnt, bit, cnt, 1, h1, pb))
        self.run_intern[key] = nid
        if 1 > self.max_height:
            self.max_height = 1
        if cnt > self.max_bits:
            self.max_bits = cnt
        if 1 > self.max_runs:
            self.max_runs = 1
        return nid

    def _mk_cat_raw(self, a: int, b: int) -> int:
        if a == 0:
            return b
        if b == 0:
            return a
        key = (a, b)
        ex = self.cat_intern.get(key)
        if ex is not None:
            return ex
        na = self.nodes[a]
        nb = self.nodes[b]
        if na[0] and nb[0] and na[1] == nb[1]:
            return self.mk_run(na[1], na[4] + nb[4])
        self.bump(1)
        ln = na[4] + nb[4]
        rn = na[5] + nb[5] - (1 if na[8] == nb[6] else 0)
        fs = na[6]
        fc = (na[7] + nb[7]) if (na[7] == na[4] and nb[6] == na[6]) else na[7]
        ls = nb[8]
        lc = (nb[9] + na[9]) if (nb[9] == nb[4] and na[8] == nb[8]) else nb[9]
        ht = 1 + (na[10] if na[10] >= nb[10] else nb[10])
        h1 = (na[11] * nb[12] + nb[11]) % M61
        pb = (na[12] * nb[12]) % M61
        nid = len(self.nodes)
        self.nodes.append((False, 2, a, b, ln, rn, fs, fc, ls, lc, ht, h1, pb))
        self.cat_intern[key] = nid
        if ht > self.max_height:
            self.max_height = ht
        if ln > self.max_bits:
            self.max_bits = ln
        if rn > self.max_runs:
            self.max_runs = rn
        return nid

    def concat(self, a: int, b: int) -> int:
        if a == 0:
            return b
        if b == 0:
            return a
        na = self.nodes[a]
        nb = self.nodes[b]
        if na[0] and nb[0] and na[1] == nb[1]:
            return self.mk_run(na[1], na[4] + nb[4])
        ha, hb = na[10], nb[10]
        if ha > hb + 1:
            al, ar = na[2], na[3]
            if self.nodes[al][10] >= self.nodes[ar][10]:
                return self.concat(al, self.concat(ar, b))
            nar = self.nodes[ar]
            return self.concat(self.concat(al, nar[2]), self.concat(nar[3], b))
        if hb > ha + 1:
            bl, br = nb[2], nb[3]
            if self.nodes[br][10] >= self.nodes[bl][10]:
                return self.concat(self.concat(a, bl), br)
            nbl = self.nodes[bl]
            return self.concat(self.concat(a, nbl[2]), self.concat(nbl[3], br))
        return self._mk_cat_raw(a, b)

    def prefix(self, u: int, k: int) -> int:
        if k <= 0 or u == 0:
            return 0
        nu = self.nodes[u]
        if k >= nu[4]:
            return u
        self.bump(1)
        if nu[0]:
            return self.mk_run(nu[1], k)
        llen = self.nodes[nu[2]][4]
        if k <= llen:
            return self.prefix(nu[2], k)
        return self.concat(nu[2], self.prefix(nu[3], k - llen))

    def suffix(self, u: int, k: int) -> int:
        if k <= 0 or u == 0:
            return u
        nu = self.nodes[u]
        if k >= nu[4]:
            return 0
        self.bump(1)
        if nu[0]:
            return self.mk_run(nu[1], nu[4] - k)
        llen = self.nodes[nu[2]][4]
        if k < llen:
            return self.concat(self.suffix(nu[2], k), nu[3])
        return self.suffix(nu[3], k - llen)

    def leading_bit_run(self, u: int, off: int, bit: int, lim: int) -> int:
        """Exact length of leading `bit`-run in `u[off .. off + lim)` in O(height)."""
        if lim <= 0 or u == 0:
            return 0
        while True:
            nu = self.nodes[u]
            if off == 0:
                return min(nu[7], lim) if nu[6] == bit else 0
            if nu[0]:
                return min(nu[4] - off, lim) if nu[1] == bit else 0
            self.bump(1)
            llen = self.nodes[nu[2]][4]
            if off >= llen:
                u = nu[3]
                off -= llen
            elif off + lim <= llen:
                u = nu[2]
            else:
                left_rem = llen - off
                got_l = self.leading_bit_run(nu[2], off, bit, left_rem)
                if got_l < left_rem:
                    return got_l
                return got_l + self.leading_bit_run(nu[3], 0, bit, lim - left_rem)

    def tight_descend(self, u: int, off: int, ln: int) -> Tuple[int, int]:
        """Lohrey minimal-spanning node descent: descends while `u[off..off+ln)` fits in one child."""
        while u != 0:
            nu = self.nodes[u]
            if nu[0]:
                break
            llen = self.nodes[nu[2]][4]
            if off + ln <= llen:
                self.bump(1)
                u = nu[2]
            elif off >= llen:
                self.bump(1)
                u = nu[3]
                off -= llen
            else:
                break
        return u, off

    def hash_slice(self, u: int, off: int, ln: int) -> Tuple[int, int]:
        """Sound Mersenne-61 Karp-Rabin reject filter ONLY (`h_a != h_b => GUARANTEED unequal`)."""
        if ln <= 0 or u == 0:
            return (0, 1)
        nu = self.nodes[u]
        if off == 0 and ln == nu[4]:
            return (nu[11], nu[12])
        self.bump(1)
        if nu[0]:
            pb = pow(BASE_H, ln, M61)
            val = nu[1] + 1
            h1 = (val * ((pb - 1) % M61) % M61) * INV_BM1 % M61
            return (h1, pb)
        llen = self.nodes[nu[2]][4]
        if off + ln <= llen:
            return self.hash_slice(nu[2], off, ln)
        if off >= llen:
            return self.hash_slice(nu[3], off - llen, ln)
        left_ln = llen - off
        hl, pl = self.hash_slice(nu[2], off, left_ln)
        hr, pr = self.hash_slice(nu[3], 0, ln - left_ln)
        return ((hl * pr + hr) % M61, (pl * pr) % M61)

    def _record_proven_eq(self, key: Tuple[int, int, int, int], ln: int, exact: bool) -> None:
        old = self.lcp_memo.get(key)
        if old is None:
            if len(self.lcp_memo) < 250_000:
                self.lcp_memo[key] = (ln, exact)
        else:
            old_ln, old_ex = old
            if exact:
                self.lcp_memo[key] = (ln, True)
            elif not old_ex and ln > old_ln:
                self.lcp_memo[key] = (ln, False)

    def exact_eq_sub(self, a: int, oa: int, b: int, ob: int, ln: int) -> bool:
        """100% DETERMINISTIC ZERO-COLLISION Balanced-SLP Substring Equality."""
        if ln == 0:
            return True
        a, oa = self.tight_descend(a, oa, ln)
        b, ob = self.tight_descend(b, ob, ln)
        if a == b and oa == ob:
            return True
        na = self.nodes[a]
        nb = self.nodes[b]
        if na[0] and nb[0]:
            return na[1] == nb[1]
        if na[0]:
            return self.leading_bit_run(b, ob, na[1], ln) == ln
        if nb[0]:
            return self.leading_bit_run(a, oa, nb[1], ln) == ln
        if (a, oa) > (b, ob):
            a, oa, b, ob = b, ob, a, oa
            na, nb = nb, na

        key = (a, oa, b, ob)
        mem = self.lcp_memo.get(key)
        if mem is not None:
            peq, exact = mem
            self.bump(1)
            self.lcp_memo_hits += 1
            if peq >= ln:
                return True
            if exact:
                return False
            if peq > 0:
                ok_rest = self.exact_eq_sub(a, oa + peq, b, ob + peq, ln - peq)
                if ok_rest:
                    self._record_proven_eq(key, ln, False)
                return ok_rest

        if oa == 0 and ob == 0:
            if na[6] != nb[6]:
                return False
            fca = na[7] if na[7] < ln else ln
            fcb = nb[7] if nb[7] < ln else ln
            if fca != fcb:
                return False
            if fca == ln:
                return True
        if oa + ln == na[4] and ob + ln == nb[4]:
            if na[8] != nb[8]:
                return False
            lca = na[9] if na[9] < ln else ln
            lcb = nb[9] if nb[9] < ln else ln
            if lca != lcb:
                return False
            if lca == ln:
                return True

        # Sound O(log N) Karp-Rabin reject filter (NEVER accepts on hash match!)
        if self.hash_slice(a, oa, ln)[0] != self.hash_slice(b, ob, ln)[0]:
            return False

        # Plandowski Period-Halving Self-Reduction for overlapping slices of the same node!
        if a == b and oa < ob:
            p = ob - oa
            if ln >= 2 * p:
                self.bump(1)
                self.period_halvings += 1
                r = (ln // (2 * p)) * p
                tail = ln + p - 2 * r
                ok = self.exact_eq_sub(a, oa, a, oa + p, r)
                if ok and r > p:
                    ok = self.exact_eq_sub(a, oa, a, oa + r, r)
                if ok:
                    if tail <= 2 * r:
                        ok = self.exact_eq_sub(a, oa, a, oa + 2 * r, tail)
                    else:
                        # Only possible when r == p and 3p < ln < 4p
                        ok = (
                            self.exact_eq_sub(a, oa, a, oa + 2 * p, p)
                            and self.exact_eq_sub(a, oa, a, oa + 3 * p, p)
                            and self.exact_eq_sub(a, oa, a, oa + 4 * p, ln - 3 * p)
                        )
                if ok:
                    self._record_proven_eq(key, ln, False)
                return ok

        self.bump(1)
        # Lohrey seam split along taller minimal-spanning node
        if na[10] >= nb[10]:
            llen = self.nodes[na[2]][4]
            mid = llen - oa
            ok = self.exact_eq_sub(na[2], oa, b, ob, mid) and self.exact_eq_sub(na[3], 0, b, ob + mid, ln - mid)
        else:
            llen = self.nodes[nb[2]][4]
            mid = llen - ob
            ok = self.exact_eq_sub(a, oa, nb[2], ob, mid) and self.exact_eq_sub(a, oa + mid, nb[3], 0, ln - mid)
        if ok:
            self._record_proven_eq(key, ln, False)
        return ok

    def exact_lcp_sub(self, a: int, oa: int, b: int, ob: int, max_ln: int) -> int:
        """100% DETERMINISTIC ZERO-COLLISION Balanced-SLP Longest Common Prefix."""
        if max_ln <= 0:
            return 0
        a, oa = self.tight_descend(a, oa, max_ln)
        b, ob = self.tight_descend(b, ob, max_ln)
        if a == b and oa == ob:
            return max_ln
        na = self.nodes[a]
        nb = self.nodes[b]
        if na[0] and nb[0]:
            return max_ln if na[1] == nb[1] else 0
        if na[0]:
            return self.leading_bit_run(b, ob, na[1], max_ln)
        if nb[0]:
            return self.leading_bit_run(a, oa, nb[1], max_ln)
        if (a, oa) > (b, ob):
            a, oa, b, ob = b, ob, a, oa
            na, nb = nb, na

        key = (a, oa, b, ob)
        mem = self.lcp_memo.get(key)
        if mem is not None:
            peq, exact = mem
            self.bump(1)
            self.lcp_memo_hits += 1
            if peq >= max_ln:
                return max_ln
            if exact:
                return peq
            if peq > 0:
                rest = self.exact_lcp_sub(a, oa + peq, b, ob + peq, max_ln - peq)
                tot = peq + rest
                self._record_proven_eq(key, tot, tot < max_ln)
                return tot

        if self.exact_eq_sub(a, oa, b, ob, max_ln):
            return max_ln

        self.bump(1)
        if na[10] >= nb[10]:
            llen = self.nodes[na[2]][4]
            mid = llen - oa
            l1 = self.exact_lcp_sub(na[2], oa, b, ob, mid)
            if l1 < mid:
                self._record_proven_eq(key, l1, True)
                return l1
            l2 = self.exact_lcp_sub(na[3], 0, b, ob + mid, max_ln - mid)
            tot = mid + l2
            self._record_proven_eq(key, tot, tot < max_ln)
            return tot
        else:
            llen = self.nodes[nb[2]][4]
            mid = llen - ob
            l1 = self.exact_lcp_sub(a, oa, nb[2], ob, mid)
            if l1 < mid:
                self._record_proven_eq(key, l1, True)
                return l1
            l2 = self.exact_lcp_sub(a, oa + mid, nb[3], 0, max_ln - mid)
            tot = mid + l2
            self._record_proven_eq(key, tot, tot < max_ln)
            return tot

    def exact_lcp(self, a: int, b: int) -> int:
        if a == 0 or b == 0:
            return 0
        if a == b:
            return self.nodes[a][4]
        return self.exact_lcp_sub(a, 0, b, 0, min(self.nodes[a][4], self.nodes[b][4]))

    def is_prefix(self, haystack: int, needle: int) -> bool:
        if needle == 0 or haystack == needle:
            return True
        lh = self.nodes[haystack][4]
        ln = self.nodes[needle][4]
        if lh < ln:
            return False
        if self.nodes[haystack][6] != self.nodes[needle][6]:
            return False
        return self.exact_eq_sub(haystack, 0, needle, 0, ln)

    def eq_rope(self, a: int, b: int) -> bool:
        if a == b:
            return True
        la = self.nodes[a][4]
        if la != self.nodes[b][4]:
            return False
        return self.exact_eq_sub(a, 0, b, 0, la)

    def to_str(self, u: int) -> str:
        if u == 0:
            return ""
        nu = self.nodes[u]
        if nu[0]:
            return ("0" if nu[1] == 0 else "1") * nu[4]
        return self.to_str(nu[2]) + self.to_str(nu[3])


# =============================================================================
# 2. UPGRADE 1 + UPGRADE 2: Highway #10+ Evaluator
# =============================================================================

def bicyclic_comp(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    p1, q1 = a
    p2, q2 = b
    if q1 >= p2:
        return (p1, q1 - p2 + q2)
    return (p1 + p2 - q1, q2)


def inv_ps(a: Tuple[int, int]) -> Tuple[int, int]:
    return (a[1], a[0])


class RopeSpineCursorPlus:
    """Tracks minimal SLP-Rope precondition + `commit_len` barrier for exact Underflow Range Coalescing."""
    __slots__ = ("rem_x", "req_rope", "ub_rem", "need_eof", "commit_len")

    def __init__(self, x: int):
        self.rem_x = x
        self.req_rope = 0
        self.ub_rem = 0
        self.need_eof = False
        self.commit_len = 0

    def snapshot(self) -> Tuple[int, int, int, bool, int]:
        return (self.rem_x, self.req_rope, self.ub_rem, self.need_eof, self.commit_len)

    def restore(self, snap: Tuple[int, int, int, bool, int]) -> None:
        self.rem_x, self.req_rope, self.ub_rem, self.need_eof, self.commit_len = snap

    def commit(self, rs: RopeStorePlus) -> None:
        self.commit_len = rs.length(self.req_rope)

    def diff_since(self, rs: RopeStorePlus, snap: Tuple[int, int, int, bool, int]) -> Tuple[int, bool]:
        old_len = rs.length(snap[1])
        pulled_rope = rs.suffix(self.req_rope, old_len)
        return (pulled_rope, self.need_eof)

    def demand_prefix(self, rs: RopeStorePlus, need: int, monotone_safe: bool = False) -> bool:
        if need == 0:
            return True
        if not rs.is_prefix(self.rem_x, need):
            return False
        n_len = rs.length(need)
        self.rem_x = rs.suffix(self.rem_x, n_len)
        self.req_rope = rs.concat(self.req_rope, need)
        if rs.is_all_zeros(need):
            if self.ub_rem > 0:
                self.ub_rem -= n_len
                assert self.ub_rem >= 1
        else:
            self.ub_rem = 0
        if not monotone_safe:
            self.commit_len = rs.length(self.req_rope)
        return True

    def demand_zeros_ge(self, rs: RopeStorePlus, k: int) -> bool:
        assert k >= 1
        if rs.leading_zeros(self.rem_x) >= k:
            self.rem_x = rs.suffix(self.rem_x, k)
            z = rs.mk_run(0, k)
            self.req_rope = rs.concat(self.req_rope, z)
            if self.ub_rem > 0:
                self.ub_rem -= k
                assert self.ub_rem >= 1
            return True
        if self.ub_rem == 0 or k < self.ub_rem:
            self.ub_rem = k
        return False

    def demand_zeros_lt(self, rs: RopeStorePlus, k: int) -> bool:
        assert k >= 1
        if rs.leading_zeros(self.rem_x) < k:
            if self.ub_rem == 0 or k < self.ub_rem:
                self.ub_rem = k
            return True
        return False

    def demand_eof(self, rs: RopeStorePlus) -> bool:
        if self.rem_x == 0:
            self.ub_rem = 0
            self.need_eof = True
            self.commit_len = rs.length(self.req_rope)
            return True
        return False

    def demand_peek(self, rs: RopeStorePlus) -> int:
        if self.rem_x == 0:
            self.ub_rem = 0
            self.need_eof = True
            self.commit_len = rs.length(self.req_rope)
            return 2
        b = rs.first_sym(self.rem_x)
        self.rem_x = rs.suffix(self.rem_x, 1)
        r1 = rs.mk_run(b, 1)
        self.req_rope = rs.concat(self.req_rope, r1)
        if b == 0:
            if self.ub_rem > 0:
                self.ub_rem -= 1
                assert self.ub_rem >= 1
            self.commit_len = rs.length(self.req_rope)
            return 0
        self.ub_rem = 0
        self.commit_len = rs.length(self.req_rope)
        return 1


class Highway10PlusEngine:
    """
    Highway #10+ Evaluator combining:
      1. Upgrade 1: Barrier-tracked Underflow Range Coalescing + WordCache Interval Merging
      2. Upgrade 2: `lambda_pos` Polarized Demand Slicing (`PureShift`, `BridgePure`, `Wrapped`, `Split`)
      3. Upgrade 3: Deterministic Poly-Time Plandowski/Lohrey SLP-LCP (`RopeStorePlus`)
    """
    def __init__(self, g: RationalNet, op_cap: int = 10_000_000):
        self.g = g
        self.rs = RopeStorePlus(op_cap=op_cap)
        self.clauses: Dict[int, List[Tuple]] = {}
        self.slices: List[Tuple] = []  # indexed by abs(w)
        self.total_clauses = 0
        self.max_clauses_per_word = 0
        self.max_some_true_per_word = 0
        self.max_underflow_per_word = 0
        self.cache_hits = 0
        self.cache_misses = 0
        self.underflow_coalesced_traces = 0
        self.interval_merges = 0
        self.polarized_slice_hits = 0

    @property
    def ops(self) -> int:
        return self.rs.ops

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
                    np, nq = bicyclic_comp((su[1], su[2]), (sv[1], sv[2]))
                    self.slices.append(("pure", np, nq))
                elif su[0] == "pure":
                    a = (su[1], su[2])
                    if sv[0] == "wrap":
                        self.slices.append(("wrap", bicyclic_comp(a, sv[1]), sv[2], sv[3]))
                    elif sv[0] == "split":
                        self.slices.append(("split", bicyclic_comp(a, sv[1]), sv[2], sv[3], sv[4], sv[5]))
                    else:
                        self.slices.append(("wrap", a, v, (0, 0)))
                elif sv[0] == "pure":
                    b = (sv[1], sv[2])
                    if su[0] == "wrap":
                        self.slices.append(("wrap", su[1], su[2], bicyclic_comp(su[3], b)))
                    elif su[0] == "split":
                        self.slices.append(("split", su[1], su[2], su[3], su[4], bicyclic_comp(su[5], b)))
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
                    mid = bicyclic_comp(post_u, pre_v)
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
        # w < 0: exact anti-homomorphism inverse
        k = s[0]
        if k == "pure":
            return ("pure", s[2], s[1])
        if k == "bpure":
            return ("neg_bpure", s[1], s[2])
        if k == "bgen":
            return ("neg_bgen", s[1])
        if k == "wrap":
            return ("wrap", inv_ps(s[3]), -s[2], inv_ps(s[1]))
        # split
        return ("split", inv_ps(s[5]), -s[4], inv_ps(s[3]), -s[2], inv_ps(s[1]))

    def _recompute_word_stats(self, lst: List[Tuple]) -> None:
        n = len(lst)
        st = sum(1 for c in lst if c[3])
        uf = n - st
        if n > self.max_clauses_per_word:
            self.max_clauses_per_word = n
        if st > self.max_some_true_per_word:
            self.max_some_true_per_word = st
        if uf > self.max_underflow_per_word:
            self.max_underflow_per_word = uf

    def _insert_coalesced(self, w: int, cl: Tuple) -> Tuple:
        """Upgrade 1B: Exact interval merging & EOF subsumption inside `WordCache`."""
        rs = self.rs
        lst = self.clauses.get(w)
        if lst is None:
            self.clauses[w] = [cl]
            self.total_clauses += 1
            self._recompute_word_stats(self.clauses[w])
            return cl

        req_r, ub_r, need_eof, out_some, out_r, out_eof = cl
        if not need_eof and (not out_some or not out_eof):
            tz = rs.trailing_zeros(req_r)
            base_len = rs.length(req_r) - tz
            base_p = rs.prefix(req_r, base_len) if tz > 0 else req_r
            a1 = tz
            hi1: Optional[int] = None if ub_r == 0 else (a1 + ub_r)

            merged_any = True
            while merged_any:
                merged_any = False
                for idx, old in enumerate(lst):
                    o_req, o_ub, o_neof, o_some, o_out, o_oeof = old
                    if o_neof or o_some != out_some or (out_some and o_oeof):
                        continue
                    o_tz = rs.trailing_zeros(o_req)
                    o_blen = rs.length(o_req) - o_tz
                    if o_blen != base_len:
                        continue
                    o_base = rs.prefix(o_req, o_blen) if o_tz > 0 else o_req
                    if not rs.eq_rope(base_p, o_base):
                        continue
                    a2 = o_tz
                    hi2: Optional[int] = None if o_ub == 0 else (a2 + o_ub)
                    # Check adjacent or overlapping: a2 <= hi1 and a1 <= hi2
                    if (hi1 is not None and a2 > hi1) or (hi2 is not None and a1 > hi2):
                        continue
                    if not out_some:
                        new_a = a1 if a1 <= a2 else a2
                        if hi1 is None or hi2 is None:
                            new_hi = None
                        else:
                            new_hi = hi1 if hi1 >= hi2 else hi2
                        a1, hi1 = new_a, new_hi
                        lst.pop(idx)
                        self.total_clauses -= 1
                        self.interval_merges += 1
                        merged_any = True
                        break
                    else:
                        # Compatible right-tail `some = True` clauses:
                        # lo_a <= hi_a and hi_out == lo_out ++ 0^{hi_a - lo_a}
                        if a1 <= a2:
                            lo_a, lo_out, hi_a, hi_out = a1, out_r, a2, o_out
                        else:
                            lo_a, lo_out, hi_a, hi_out = a2, o_out, a1, out_r
                        diff = hi_a - lo_a
                        lo_len = rs.length(lo_out)
                        hi_len = rs.length(hi_out)
                        if hi_len == lo_len + diff and rs.trailing_zeros(hi_out) >= diff and rs.exact_eq_sub(hi_out, 0, lo_out, 0, lo_len):
                            if hi1 is None or hi2 is None:
                                new_hi = None
                            else:
                                new_hi = hi1 if hi1 >= hi2 else hi2
                            a1, hi1, out_r = lo_a, new_hi, lo_out
                            lst.pop(idx)
                            self.total_clauses -= 1
                            self.interval_merges += 1
                            merged_any = True
                            break

            # Rebuild final req_r and ub_r after interval merges
            req_r = rs.concat(base_p, rs.mk_run(0, a1)) if a1 > 0 else base_p
            ub_r = 0 if hi1 is None else (hi1 - a1)
            cl = (req_r, ub_r, False, out_some, out_r, out_eof)

            # Subsumption: if underflow interval covers any `need_eof=True, out=None` clause, drop it!
            if not out_some:
                keep = []
                for old in lst:
                    o_req, _o_ub, o_neof, o_some, _o_out, _o_oeof = old
                    if o_neof and not o_some:
                        o_tz = rs.trailing_zeros(o_req)
                        o_blen = rs.length(o_req) - o_tz
                        if o_blen == base_len:
                            o_base = rs.prefix(o_req, o_blen) if o_tz > 0 else o_req
                            if rs.eq_rope(base_p, o_base) and o_tz >= a1 and (hi1 is None or o_tz < hi1):
                                self.total_clauses -= 1
                                self.interval_merges += 1
                                continue
                    keep.append(old)
                lst[:] = keep

        lst.append(cl)
        self.total_clauses += 1
        self._recompute_word_stats(lst)
        return cl

    def _frag_splice(self, out_some: bool, out_rope: int, out_is_eof: bool, tail: int) -> Optional[int]:
        if not out_some:
            return None
        return out_rope if out_is_eof else self.rs.concat(out_rope, tail)

    def _frag_compose(
        self,
        o_some: bool, o_rope: int, o_eof: bool,
        i_rope: int, i_eof: bool,
    ) -> Optional[Tuple[int, bool]]:
        if not o_some:
            return None
        if o_eof:
            return (o_rope, True)
        return (self.rs.concat(o_rope, i_rope), i_eof)

    def _match_clause_concrete(self, cl: Tuple, x: int) -> Tuple[bool, Optional[int]]:
        req_rope, ub_rem, need_eof, out_some, out_rope, out_is_eof = cl
        rs = self.rs
        if need_eof:
            if not rs.eq_rope(x, req_rope):
                return False, None
            return True, (out_rope if out_some else None)
        if not rs.is_prefix(x, req_rope):
            return False, None
        rem = rs.suffix(x, rs.length(req_rope)) if req_rope != 0 else x
        if ub_rem > 0 and rs.leading_zeros(rem) >= ub_rem:
            return False, None
        return True, self._frag_splice(out_some, out_rope, out_is_eof, rem)

    def _match_clause_sym(
        self, cl: Tuple, frag: Tuple[int, bool], cursor: RopeSpineCursorPlus
    ) -> Tuple[bool, Optional[Tuple[int, bool]]]:
        req_rope, ub_rem, need_eof, out_some, out_rope, out_is_eof = cl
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
            if cur_eof or not rs.is_all_zeros(cur_rope):
                pass
            else:
                if not cursor.demand_zeros_lt(rs, ub_rem - lz_f):
                    cursor.restore(snap)
                    return False, None

        return True, self._frag_compose(out_some, out_rope, out_is_eof, cur_rope, cur_eof)

    def _consume_zeros_sym(self, frag: Tuple[int, bool], k: int, cursor: RopeSpineCursorPlus) -> Optional[Tuple[int, bool]]:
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

    def _apply_pure_shift_sym(self, p: int, q: int, frag: Tuple[int, bool], cursor: RopeSpineCursorPlus) -> Optional[Tuple[int, bool]]:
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
        self, is_pos: bool, p: int, q: int, frag: Tuple[int, bool], cursor: RopeSpineCursorPlus
    ) -> Optional[Tuple[int, bool]]:
        """Upgrade 2: O(1) polarized slice evaluation of `+-Bridge(PureShift(p, q))` (`q > 0`)."""
        rs = self.rs
        self.polarized_slice_hits += 1
        if not is_pos:
            # -Bridge(PureShift(p, q)): if lz(x) >= q -> 0^{p+1} ++ drop(q, x), else 1 ++ x
            f_rope, f_eof = frag
            lz = rs.leading_zeros(f_rope)
            if lz >= q:
                cursor.commit(rs)
                return (rs.concat(rs.mk_run(0, p + 1), rs.suffix(f_rope, q)), f_eof)
            if f_eof or not rs.is_all_zeros(f_rope):
                cursor.commit(rs)
                return (rs.concat(rs.mk_run(1, 1), f_rope), f_eof)
            # f_rope = 0^lz (lz < q), !f_eof
            if cursor.demand_zeros_ge(rs, q - lz):
                cursor.commit(rs)
                return (rs.mk_run(0, p + 1), False)
            cursor.commit(rs)
            return (rs.concat(rs.mk_run(1, 1), f_rope), False)

        # +Bridge(PureShift(p, q)):
        sym, rest_f = self._peek_one_sym(frag, cursor)
        cursor.commit(rs)
        if sym == 2:
            return None
        if sym == 0:
            return self._apply_pure_shift_sym(p, q, rest_f, cursor)
        # sym == 1: succeeds iff -main = PureShift(q, p) returns None, i.e. lz(rest) < q!
        r_rope, r_eof = rest_f
        lz = rs.leading_zeros(r_rope)
        if lz >= q:
            return None
        if r_eof or not rs.is_all_zeros(r_rope):
            return rest_f
        if cursor.demand_zeros_lt(rs, q - lz):
            return rest_f
        # Otherwise lz(cursor.rem_x) >= q - lz: MUST demand those zeros + commit for soundness!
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

    def _peek_one_sym(self, frag: Tuple[int, bool], cursor: RopeSpineCursorPlus) -> Tuple[int, Tuple[int, bool]]:
        rs = self.rs
        f_rope, f_eof = frag
        if f_rope != 0:
            b = rs.first_sym(f_rope)
            return b, (rs.suffix(f_rope, 1), f_eof)
        if f_eof:
            return 2, (0, True)
        sym = cursor.demand_peek(rs)
        return sym, ((0, True) if sym == 2 else (0, False))

    def _trace_and_install(self, w: int, x: int) -> Tuple[Optional[Tuple[int, bool]], int, Tuple]:
        cursor = RopeSpineCursorPlus(x)
        out_frag = self._eval_with_cursor(w, (0, False), cursor)
        rs = self.rs
        if out_frag is None:
            req_r = cursor.req_rope
            ub_r = cursor.ub_rem
            # Upgrade 1A: Barrier-tracked Underflow Range Coalescing!
            if not cursor.need_eof and ub_r > 0:
                r_len = rs.length(req_r)
                if r_len > cursor.commit_len:
                    m = r_len - cursor.commit_len
                    assert rs.is_all_zeros(rs.suffix(req_r, cursor.commit_len)), "commit_len invariant violation!"
                    req_r = rs.prefix(req_r, cursor.commit_len)
                    ub_r = ub_r + m
                    self.underflow_coalesced_traces += 1
            cl = (req_r, ub_r, cursor.need_eof, False, 0, False)
        else:
            cl = (cursor.req_rope, cursor.ub_rem, cursor.need_eof, True, out_frag[0], out_frag[1])
        installed = self._insert_coalesced(w, cl)
        return out_frag, cursor.rem_x, installed

    def _eval_with_cursor(
        self, w: int, frag: Optional[Tuple[int, bool]], cursor: RopeSpineCursorPlus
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
        # pos_bgen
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
        self, w: int, frag: Optional[Tuple[int, bool]], cursor: RopeSpineCursorPlus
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

        lst = self.clauses.get(w)
        if lst is not None:
            for cl in lst:
                self.rs.bump(1)
                ok, res = self._match_clause_sym(cl, frag, cursor)
                if ok:
                    self.cache_hits += 1
                    return res

        conc_x = frag[0] if frag[1] else self.rs.concat(frag[0], cursor.rem_x)
        self.cache_misses += 1
        _, _, installed = self._trace_and_install(w, conc_x)
        self.rs.bump(1)
        ok, res = self._match_clause_sym(installed, frag, cursor)
        assert ok, "Highway #10+ invariant violation: newly traced/coalesced SpineClause must match!"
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

        lst = self.clauses.get(w)
        if lst is not None:
            for cl in lst:
                self.rs.bump(1)
                ok, res = self._match_clause_concrete(cl, x)
                if ok:
                    self.cache_hits += 1
                    return res
        self.cache_misses += 1
        out_frag, rem_x, _ = self._trace_and_install(w, x)
        if out_frag is None:
            return None
        return out_frag[0] if out_frag[1] else self.rs.concat(out_frag[0], rem_x)


# =============================================================================
# 3. Full Runner with Exact RationalNet & Naive evalBStack Verification
# =============================================================================

def run_highway10plus_python(
    name: str,
    term: Any,
    sched: str,
    max_steps: int,
    use_screen_fast: bool = True,
    op_cap: int = 2_000_000,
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

    ev = Highway10PlusEngine(g, op_cap=op_cap)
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
                if use_screen_fast:
                    if tag == "passive":
                        d = 1
                    elif tag == "no-pair":
                        d = 0
                    elif tag == "distinct":
                        pos = any(ev.eval_word(-q[3], ev.eval_word(w, ev.eval_word(a, 0))) is not None for _, a in p[0])
                        d = 1 if pos else -1
                    else:
                        pos = any(ev.eval_word(-q[3], ev.eval_word(w, ev.eval_word(a, 0))) is not None for _, a in p[0])
                        if pos:
                            d = 1
                        else:
                            neg = any(ev.eval_word(-p[3], ev.eval_word(-w, ev.eval_word(a, 0))) is not None for _, a in q[0])
                            d = -1 if neg else 0
                else:
                    pos = any(ev.eval_word(-q[3], ev.eval_word(w, ev.eval_word(a, 0))) is not None for _, a in p[0])
                    neg = any(ev.eval_word(-p[3], ev.eval_word(-w, ev.eval_word(a, 0))) is not None for _, a in q[0])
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

                if verify_naive_steps > 0 and step < verify_naive_steps:
                    pos_n = any(read_naive(-q[3], read_naive(w, read_naive(a, ""))) is not None for _, a in p[0])
                    neg_n = any(read_naive(-p[3], read_naive(-w, read_naive(a, ""))) is not None for _, a in q[0])
                    dn = int(pos_n) - int(neg_n)
                    naive_checked_pns += 1
                    if dn != d:
                        naive_mismatches += 1
                        raise AssertionError(f"NAIVE MISMATCH {name}@{step}: H10+={d} vs naive={dn}")

                if rsgn is not None and rsgn != d:
                    rat_mismatches += 1
                    raise AssertionError(f"RATIONALNET MISMATCH {name}@{step}: H10+={d} vs rat={rsgn}")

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
    except Highway10PlusBudgetExceeded:
        aborted = True

    read_naive.cache_clear()
    g.ev.cache_clear()
    g.ab.cache_clear()
    if rnet is not None:
        rnet.ev.cache_clear()
        rnet.ab.cache_clear()

    n_words = len(ev.clauses)
    final_maxC = max((len(v) for v in ev.clauses.values()), default=0)
    final_maxC_st = max((sum(1 for c in v if c[3]) for v in ev.clauses.values()), default=0)
    final_maxC_uf = max((sum(1 for c in v if not c[3]) for v in ev.clauses.values()), default=0)
    return {
        "name": name,
        "sched": sched,
        "mode": "H10Plus_ScreenFast" if use_screen_fast else "H10Plus_FullAudit",
        "ast": ast_sz,
        "d_max": d_max,
        "u": step,
        "pn": pns,
        "comm": comm,
        "words_cached": n_words,
        "total_clauses": ev.total_clauses,
        "clauses_per_word": round(ev.total_clauses / max(n_words, 1), 3),
        "max_clauses_per_word": final_maxC,
        "peak_clauses_per_word": ev.max_clauses_per_word,
        "max_some_true_per_word": final_maxC_st,
        "peak_some_true_per_word": ev.max_some_true_per_word,
        "max_underflow_per_word": final_maxC_uf,
        "rope_nodes": len(ev.rs.nodes),
        "max_rope_height": ev.rs.max_height,
        "max_rope_bits": ev.rs.max_bits,
        "max_rope_runs": ev.rs.max_runs,
        "lcp_memo_size": len(ev.rs.lcp_memo),
        "lcp_memo_hits": ev.rs.lcp_memo_hits,
        "period_halvings": ev.rs.period_halvings,
        "underflow_coalesced_traces": ev.underflow_coalesced_traces,
        "interval_merges": ev.interval_merges,
        "polarized_slice_hits": ev.polarized_slice_hits,
        "ops": ev.ops,
        "ops_per_u": round(ev.ops / max(step, 1), 2),
        "max_1q_ops": max_1q,
        "unresolved_max_1q": max_1q_unr,
        "unresolved_ops": unr_ops,
        "cache_hits": ev.cache_hits,
        "cache_misses": ev.cache_misses,
        "screen_counts": screen_counts,
        "screen_violations": screen_violations,
        "rat_checked_pns": rat_checked_pns,
        "rat_mismatches": rat_mismatches,
        "naive_checked_pns": naive_checked_pns,
        "naive_mismatches": naive_mismatches,
        "aborted": aborted,
        "pn_hash": f"{pn_hash:016x}",
        "wall_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


def _unit_test_slp_lcp() -> None:
    """Verify deterministic Plandowski Period-Halving & `exact_lcp` against brute-force strings."""
    rs = RopeStorePlus()
    # Build periodic rope ((0,5),(1,2))^{2^k} for k = 0..8 and shifted variants
    base = rs.concat(rs.mk_run(0, 5), rs.mk_run(1, 2))
    r = base
    for _ in range(7):
        r = rs.concat(r, r)
    s = rs.to_str(r)
    assert len(s) == 7 * 128
    # Test overlapping periodic self-equalities & non-periodic mismatches
    for p in (7, 14, 21, 28, 35, 70, 3, 5, 13):
        for oa in (0, 3, 5, 11, 29):
            for ln in (1, 6, 7, 15, 22, 24, 25, 27, 45, 200, len(s) - oa - p):
                if oa + p + ln > len(s):
                    continue
                got = rs.exact_eq_sub(r, oa, r, oa + p, ln)
                exp = (s[oa:oa + ln] == s[oa + p:oa + p + ln])
                assert got == exp, f"eq mismatch p={p} oa={oa} ln={ln}: got={got} exp={exp}"
    # Mutate 1 bit in middle and verify exact_lcp catches exact offset!
    mut_pos = 317
    flip_bit = 1 if s[mut_pos] == "0" else 0
    r_mut = rs.concat(rs.concat(rs.prefix(r, mut_pos), rs.mk_run(flip_bit, 1)), rs.suffix(r, mut_pos + 1))
    assert rs.exact_lcp(r, r_mut) == mut_pos
    assert not rs.eq_rope(r, r_mut)
    assert rs.exact_lcp(r, r) == len(s)
    print(f"  [SLP-LCP UNIT TEST PASSED] period_halvings={rs.period_halvings}, lcp_memo_hits={rs.lcp_memo_hits}, nodes={len(rs.nodes)}", flush=True)


if __name__ == "__main__":
    import dyck_bridge_audit as dba
    import highway8_multislot_solver as h8

    print("=== Track 73B1: Highway #10+ Python Self-Test (3 Upgrades + Exact Parity vs RationalNet & Naive!) ===", flush=True)
    _unit_test_slp_lcp()

    breakers = h8.load_70i1_breakers()
    h1_res = json.loads((ROOT / "sprint_71/08_unresolved_causal_kernel_and_binary_stack_duality_lean/unresolved_kernel_results.json").read_text(encoding="utf-8"))
    evo1563 = json.loads(next(c["term_db"] for c in h1_res["evolved_champions_verified"] if c["name"] == "evo_g5_1563"))
    s1grow = dba.r69g3.make_tc_overlap(3, "ov_s1grow")
    h9s = json.loads((ROOT / "sprint_72/02_rle_dyck_dt_highway9_30k_siege_and_evo1563_bguard_cure/h9_30k_siege_fast.json").read_text(encoding="utf-8"))
    h9_4050 = json.loads(h9s["campaigns"]["se_dpn_12k"]["top_champions"][0]["term_db"])
    h9_4733 = json.loads(h9s["campaigns"]["fifo_12k"]["top_champions"][0]["term_db"])
    h9_457  = json.loads(h9s["campaigns"]["xsched_outer"]["top_champions"][0]["term_db"])
    h9_547  = json.loads(h9s["campaigns"]["xsched_lifo"]["top_champions"][0]["term_db"])
    h10_f = json.loads((ROOT / "sprint_72/04_highway10_slp_rope_spineclause_and_maxc_siege/h10_30k_siege_fast.json").read_text(encoding="utf-8"))
    h10_a = json.loads((ROOT / "sprint_72/04_highway10_slp_rope_spineclause_and_maxc_siege/h10_5k_fullaudit_screen_check.json").read_text(encoding="utf-8"))
    c4274 = json.loads(next(x["term_db"] for c in h10_f["campaigns"].values() for x in c["top_champions"] if x["name"] == "w14_xover_se_dpn_4274"))
    c5456 = json.loads(next(x["term_db"] for c in h10_f["campaigns"].values() for x in c["top_champions"] if x["name"] == "w14_xover_fifo_5456"))
    c555  = json.loads(next(x["term_db"] for c in h10_a["campaigns"].values() for x in c["top_champions"] if x["name"] == "w14_xover_fifo_555"))
    cf15  = json.loads(next(x["term_db"] for c in h10_a["campaigns"].values() for x in c["top_champions"] if x["name"] == "f15_lifo_k8s4c1a2g1t3w4"))

    for nm, tm, sc, steps, rsteps, nsteps in [
        ("TC_S1Grow(k=16)", s1grow, "lifo", 1200, 120, 300),
        ("evo_g5_1563", evo1563, "outer", 1200, 120, 300),
        ("W14:se_dpn_2943", breakers["w14_xover_se_dpn_2943"][1], "se_dpn", 1500, 150, 300),
        ("H9_BREAK:se4050", h9_4050, "se_dpn", 1000, 120, 250),
        ("H9_BREAK:fi4733", h9_4733, "fifo",   1000, 120, 250),
        ("H9_BREAK:ou457",  h9_457,  "outer",  1000, 120, 250),
        ("H9_BREAK:li547",  h9_547,  "lifo",   1000, 120, 250),
        ("72D1:se4274",     c4274,   "se_dpn", 1000, 120, 250),
        ("72D1:fi5456",     c5456,   "fifo",   1000, 120, 250),
        ("72D1:fi555",      c555,    "fifo",   1000, 120, 250),
        ("72D1:f15_lifo",   cf15,    "lifo",   1000, 120, 250),
    ]:
        r_fast = run_highway10plus_python(nm, tm, sc, steps, use_screen_fast=True, verify_naive_steps=nsteps, verify_rat_steps=rsteps)
        r_full = run_highway10plus_python(nm, tm, sc, steps, use_screen_fast=False, verify_naive_steps=0, verify_rat_steps=0)
        assert r_fast["pn_hash"] == r_full["pn_hash"], f"Fast vs Full mismatch on {nm}!"
        if nm == "TC_S1Grow(k=16)":
            assert r_fast["pn_hash"] == "dfef740068a79e0c"
        print(
            f"  {nm:16s} [{sc:6s}] u={r_fast['u']:4d} ab={int(r_fast['aborted'])}{int(r_full['aborted'])} hash={r_fast['pn_hash']} | "
            f"Fast C={r_fast['max_clauses_per_word']:2d}(st={r_fast['max_some_true_per_word']:2d},uf={r_fast['max_underflow_per_word']:2d}) "
            f"Full C={r_full['max_clauses_per_word']:2d}(st={r_full['max_some_true_per_word']:2d},uf={r_full['max_underflow_per_word']:2d}) | "
            f"coal={r_full['underflow_coalesced_traces']:2d}+{r_full['interval_merges']:2d} pol={r_full['polarized_slice_hits']:5d} ph={r_fast['period_halvings']:2d} | "
            f"Fast ops={r_fast['ops']:6d} 1q={r_fast['max_1q_ops']:5d} | rat={r_fast['rat_checked_pns']}/0 naive={r_fast['naive_checked_pns']}/0",
            flush=True,
        )
