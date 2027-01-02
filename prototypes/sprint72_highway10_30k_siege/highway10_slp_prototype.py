#!/usr/bin/env python3
r"""Sprint 72 — Track 72D1: Highway #10 (`SLP-Rope SpineClause Dyck-DT`) Python Reference Implementation.

Highway #10 unifies Track 71A1 (`BitStore` Balanced AVL/SLP Rope) and Track 72B1 (`RLE-Dyck-DT v2`
Canonical `SpineClause` + O(1) Persistent PR #10 `screen` Arena):
  1. Persistent Hash-Consed Balanced AVL/SLP Binary Rope (`RopeStore`):
     - `Empty` (`0`), `Run(bit, len)`, `Cat(left, right, len, runs, first_sym, first_cnt, last_sym, last_cnt, height, h1, pow_b)`.
     - O(1) `leading_zeros(u)`, O(log N) `concat`, `prefix`, `suffix`.
     - **100% Deterministic Zero-Collision Prefix Equality (`is_prefix` / `exact_eq_sub`)**:
       Uses Mersenne-61 Karp-Rabin `hash_slice` ONLY as a sound reject-filter (`h_a != h_b => GUARANTEED unequal`
       in O(log N)); NEVER accepts equality on a hash match alone — every accepted equality is deterministically
       verified via `a == b && oa == ob`, `is_run`, or recursive child-boundary splitting memoized in `exact_eq_cache`!
  2. Single-Rope Canonical `SpineClause`:
     `(req_rope, ub_rem, need_eof, out_some, out_rope, out_is_eof)` — compresses BOTH long `0^k`/`1^m` runs
     AND exponentially-doubled `2^k` alternating `0`/`1` stacks (`w14_xover_se_dpn_4050`, `fifo_4733`, `outer_457`)!
  3. O(1) Persistent Parent-Pointer Arena for PR #10 Causal Birth-Slot `screen(p, q)`.
  4. Honest Zero-Trust Op Accounting (`ops += 1` for EVERY rope concat/split/hash-slice/exact-eq/clause step!).

Strictly isolated inside:
  `d:\Documents\Google Gemini\Bookkeeping Research\sprint_72\04_highway10_slp_rope_spineclause_and_maxc_siege\`
"""
from __future__ import annotations

from functools import cache
import json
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


# =============================================================================
# 1. Deterministic Zero-Collision Balanced AVL/SLP Rope Store (`RopeStore`)
# =============================================================================

M61 = (1 << 61) - 1
BASE_H = 1315423911
INV_BM1 = pow(BASE_H - 1, M61 - 2, M61)


class Highway10BudgetExceeded(Exception):
    pass


class RopeStore:
    """
    Persistent hash-consed AVL-balanced SLP binary rope store.
    Each node tuple:
      (is_run, bit, left, right, length, runs, first_sym, first_cnt, last_sym, last_cnt, height, h1, pow_b)
    Index 0 = EMPTY rope.
    """
    __slots__ = (
        "nodes", "run_intern", "cat_intern", "exact_eq_cache",
        "ops", "op_cap", "max_height", "max_bits", "max_runs",
    )

    def __init__(self, op_cap: int = 10_000_000):
        # index 0 = empty rope
        self.nodes: List[Tuple] = [
            (True, 2, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 1)
        ]
        self.run_intern: Dict[Tuple[int, int], int] = {}
        self.cat_intern: Dict[Tuple[int, int], int] = {}
        self.exact_eq_cache: Set[Tuple[int, int, int, int, int]] = set()
        self.ops = 0
        self.op_cap = op_cap
        self.max_height = 0
        self.max_bits = 0
        self.max_runs = 0

    def bump(self, n: int = 1) -> None:
        self.ops += n
        if self.ops > self.op_cap:
            raise Highway10BudgetExceeded()

    def length(self, u: int) -> int:
        return self.nodes[u][4]

    def runs(self, u: int) -> int:
        return self.nodes[u][5]

    def first_sym(self, u: int) -> int:
        return self.nodes[u][6]

    def first_cnt(self, u: int) -> int:
        return self.nodes[u][7]

    def leading_zeros(self, u: int) -> int:
        nd = self.nodes[u]
        return nd[7] if nd[6] == 0 else 0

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
        # Coalesce adjacent same-bit runs at the seam to keep rope heights tight!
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

    def hash_slice(self, u: int, off: int, ln: int) -> Tuple[int, int]:
        """Exact Karp-Rabin (h1, pow_b) of slice `u[off .. off + ln)` in O(height) = O(log N).
        USED ONLY AS A SOUND REJECT FILTER (`h_a != h_b => GUARANTEED unequal`)!"""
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

    def exact_eq_sub(self, a: int, oa: int, b: int, ob: int, ln: int) -> bool:
        """
        100% DETERMINISTIC ZERO-COLLISION substring equality check `a[oa..oa+ln) == b[ob..ob+ln)`!
        - Never accepts on hash equality alone!
        - Hash inequality is a sound O(log N) reject filter.
        - Accepted pairs are memoized in `exact_eq_cache` so repeated-doubling SLP ropes verify in O(polylog N)!
        """
        if ln == 0:
            return True
        if a == b and oa == ob:
            return True
        na = self.nodes[a]
        nb = self.nodes[b]
        if na[0] and nb[0]:
            return na[1] == nb[1]
        # Canonicalize order for memo cache
        if (a, oa) > (b, ob):
            a, oa, b, ob = b, ob, a, oa
            na, nb = nb, na
        key = (a, oa, b, ob, ln)
        if key in self.exact_eq_cache:
            self.bump(1)
            return True
        # Fast O(1) first-symbol reject when aligned at 0
        if oa == 0 and ob == 0 and na[6] != nb[6]:
            return False
        # Sound O(log N) Karp-Rabin reject filter
        if self.hash_slice(a, oa, ln)[0] != self.hash_slice(b, ob, ln)[0]:
            return False
        self.bump(1)
        # Deterministic decomposition along the taller node's exact child seam!
        if (not na[0]) and (nb[0] or na[10] >= nb[10]):
            llen = self.nodes[na[2]][4]
            if oa + ln <= llen:
                ok = self.exact_eq_sub(na[2], oa, b, ob, ln)
            elif oa >= llen:
                ok = self.exact_eq_sub(na[3], oa - llen, b, ob, ln)
            else:
                mid = llen - oa
                ok = self.exact_eq_sub(na[2], oa, b, ob, mid) and self.exact_eq_sub(na[3], 0, b, ob + mid, ln - mid)
        else:
            llen = self.nodes[nb[2]][4]
            if ob + ln <= llen:
                ok = self.exact_eq_sub(a, oa, nb[2], ob, ln)
            elif ob >= llen:
                ok = self.exact_eq_sub(a, oa, nb[3], ob - llen, ln)
            else:
                mid = llen - ob
                ok = self.exact_eq_sub(a, oa, nb[2], ob, mid) and self.exact_eq_sub(a, oa + mid, nb[3], 0, ln - mid)
        if ok:
            self.exact_eq_cache.add(key)
        return ok

    def is_prefix(self, haystack: int, needle: int) -> bool:
        if needle == 0:
            return True
        if haystack == needle:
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


# =============================================================================
# 2. Highway #10 (`SLP-Rope SpineClause Dyck-DT`) Evaluator
# =============================================================================

class RopeSpineCursor:
    """Tracks the exact minimal SLP-Rope precondition made on the untouched tail `rem_x`."""
    __slots__ = ("rem_x", "req_rope", "ub_rem", "need_eof")

    def __init__(self, x: int):
        self.rem_x = x      # RopeId
        self.req_rope = 0   # RopeId: exact consumed prefix of initial `x`
        self.ub_rem = 0     # 0 = no upper bound, else strict ub on leading zeros of `rem_x`
        self.need_eof = False

    def snapshot(self) -> Tuple[int, int, int, bool]:
        return (self.rem_x, self.req_rope, self.ub_rem, self.need_eof)

    def restore(self, snap: Tuple[int, int, int, bool]) -> None:
        self.rem_x, self.req_rope, self.ub_rem, self.need_eof = snap

    def diff_since(self, rs: RopeStore, snap: Tuple[int, int, int, bool]) -> Tuple[int, bool]:
        """Exact rope pulled from `rem_x` since `snap`, in O(log N) with zero Vec allocation!"""
        old_len = rs.length(snap[1])
        pulled_rope = rs.suffix(self.req_rope, old_len)
        return (pulled_rope, self.need_eof)

    def demand_prefix(self, rs: RopeStore, need: int) -> bool:
        """Demand exact binary rope `need` as prefix of `rem_x` in O(log N)!"""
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
            # First '1' inside `need` discharges any prior upper bound on the preceding 0-run!
            self.ub_rem = 0
        return True

    def demand_zeros_ge(self, rs: RopeStore, k: int) -> bool:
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

    def demand_zeros_lt(self, rs: RopeStore, k: int) -> bool:
        assert k >= 1
        if rs.leading_zeros(self.rem_x) < k:
            if self.ub_rem == 0 or k < self.ub_rem:
                self.ub_rem = k
            return True
        return False

    def demand_eof(self) -> bool:
        if self.rem_x == 0:
            self.ub_rem = 0
            self.need_eof = True
            return True
        return False

    def demand_peek(self, rs: RopeStore) -> int:
        """Returns 0='Z', 1='1', 2='EOF'."""
        if self.rem_x == 0:
            self.ub_rem = 0
            self.need_eof = True
            return 2
        b = rs.first_sym(self.rem_x)
        self.rem_x = rs.suffix(self.rem_x, 1)
        r1 = rs.mk_run(b, 1)
        self.req_rope = rs.concat(self.req_rope, r1)
        if b == 0:
            if self.ub_rem > 0:
                self.ub_rem -= 1
                assert self.ub_rem >= 1
            return 0
        self.ub_rem = 0
        return 1


class Highway10SLPDyckDT:
    """
    Highway #10 (`SLP-Rope SpineClause Dyck-DT`):
      Each `SpineClause` is `(req_rope, ub_rem, need_eof, out_some, out_rope, out_is_eof)`.
    """
    def __init__(self, g: RationalNet, op_cap: int = 10_000_000):
        self.g = g
        self.rs = RopeStore(op_cap=op_cap)
        self.clauses: Dict[int, List[Tuple]] = {}
        self.total_clauses = 0
        self.max_clauses_per_word = 0
        self.cache_hits = 0
        self.cache_misses = 0

    @property
    def ops(self) -> int:
        return self.rs.ops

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
        self, cl: Tuple, frag: Tuple[int, bool], cursor: RopeSpineCursor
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
            if not cursor.demand_prefix(rs, need_from_cur):
                cursor.restore(snap)
                return False, None
            cur_rope = 0
            cur_eof = False

        if need_eof:
            if cur_rope != 0:
                cursor.restore(snap)
                return False, None
            if not cur_eof and not cursor.demand_eof():
                cursor.restore(snap)
                return False, None
            return True, ((out_rope, out_is_eof) if out_some else None)

        if ub_rem > 0:
            # Check leading zeros of `(cur_rope, cur_eof, cursor.rem_x) < ub_rem`!
            lz_f = rs.leading_zeros(cur_rope)
            if lz_f >= ub_rem:
                cursor.restore(snap)
                return False, None
            if cur_eof or not rs.is_all_zeros(cur_rope):
                # Leading 0s strictly bounded by lz_f < ub_rem (no cursor demand needed!)
                pass
            else:
                if not cursor.demand_zeros_lt(rs, ub_rem - lz_f):
                    cursor.restore(snap)
                    return False, None

        return True, self._frag_compose(out_some, out_rope, out_is_eof, cur_rope, cur_eof)

    def _consume_zeros_sym(self, frag: Tuple[int, bool], k: int, cursor: RopeSpineCursor) -> Optional[Tuple[int, bool]]:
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

    def _peek_one_sym(self, frag: Tuple[int, bool], cursor: RopeSpineCursor) -> Tuple[int, Tuple[int, bool]]:
        rs = self.rs
        f_rope, f_eof = frag
        if f_rope != 0:
            b = rs.first_sym(f_rope)
            return b, (rs.suffix(f_rope, 1), f_eof)
        if f_eof:
            return 2, (0, True)
        sym = cursor.demand_peek(rs)
        return sym, ((0, True) if sym == 2 else (0, False))

    def _trace_and_install(self, w: int, x: int) -> Tuple[Optional[Tuple[int, bool]], int]:
        cursor = RopeSpineCursor(x)
        out_frag = self._eval_with_cursor(w, (0, False), cursor)
        if out_frag is None:
            cl = (cursor.req_rope, cursor.ub_rem, cursor.need_eof, False, 0, False)
        else:
            cl = (cursor.req_rope, cursor.ub_rem, cursor.need_eof, True, out_frag[0], out_frag[1])
        lst = self.clauses.get(w)
        if lst is None:
            self.clauses[w] = [cl]
            n = 1
        else:
            lst.append(cl)
            n = len(lst)
        self.total_clauses += 1
        if n > self.max_clauses_per_word:
            self.max_clauses_per_word = n
        return out_frag, cursor.rem_x

    def _eval_with_cursor(
        self, w: int, frag: Optional[Tuple[int, bool]], cursor: RopeSpineCursor
    ) -> Optional[Tuple[int, bool]]:
        if frag is None or w == 0:
            return frag
        self.rs.bump(1)
        op, *args = self.g.words[abs(w)]
        if op == "cat":
            a, b = args if w > 0 else (-args[1], -args[0])
            mid = self._apply_sym(a, frag, cursor)
            if mid is None:
                return None
            return self._apply_sym(b, mid, cursor)
        if op == "raise0":
            k = args[0]
            if w > 0:
                return (self.rs.concat(self.rs.mk_run(0, k), frag[0]), frag[1])
            return self._consume_zeros_sym(frag, k, cursor)
        if op == "X":
            if w < 0:
                return (self.rs.concat(self.rs.mk_run(0, 1), frag[0]), frag[1])
            return self._consume_zeros_sym(frag, 1, cursor)
        main = args[0]
        if w < 0:
            snap = cursor.snapshot()
            y = self._apply_sym(-main, frag, cursor)
            if y is None:
                p_rope, p_eof = cursor.diff_since(self.rs, snap)
                orig_rope = self.rs.concat(frag[0], p_rope) if not frag[1] else frag[0]
                orig_eof = True if frag[1] else p_eof
                return (self.rs.concat(self.rs.mk_run(1, 1), orig_rope), orig_eof)
            return (self.rs.concat(self.rs.mk_run(0, 1), y[0]), y[1])
        sym, rest_frag = self._peek_one_sym(frag, cursor)
        if sym == 2:
            return None
        if sym == 0:
            return self._apply_sym(main, rest_frag, cursor)
        snap = cursor.snapshot()
        y = self._apply_sym(-main, rest_frag, cursor)
        if y is None:
            p_rope, p_eof = cursor.diff_since(self.rs, snap)
            orig_rope = self.rs.concat(rest_frag[0], p_rope) if not rest_frag[1] else rest_frag[0]
            orig_eof = True if rest_frag[1] else p_eof
            return (orig_rope, orig_eof)
        return None

    def _apply_sym(
        self, w: int, frag: Optional[Tuple[int, bool]], cursor: RopeSpineCursor
    ) -> Optional[Tuple[int, bool]]:
        if frag is None or w == 0:
            return frag
        op, *args = self.g.words[abs(w)]
        if op == "raise0":
            self.rs.bump(1)
            k = args[0]
            if w > 0:
                return (self.rs.concat(self.rs.mk_run(0, k), frag[0]), frag[1])
            return self._consume_zeros_sym(frag, k, cursor)
        if op == "X":
            self.rs.bump(1)
            if w < 0:
                return (self.rs.concat(self.rs.mk_run(0, 1), frag[0]), frag[1])
            return self._consume_zeros_sym(frag, 1, cursor)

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
        self._trace_and_install(w, conc_x)
        new_cl = self.clauses[w][-1]
        self.rs.bump(1)
        ok, res = self._match_clause_sym(new_cl, frag, cursor)
        assert ok, "Highway #10 invariant violation: newly traced SLP SpineClause must match!"
        return res

    def eval_word(self, w: int, x: Optional[int]) -> Optional[int]:
        if x is None or w == 0:
            return x
        lst = self.clauses.get(w)
        if lst is not None:
            for cl in lst:
                self.rs.bump(1)
                ok, res = self._match_clause_concrete(cl, x)
                if ok:
                    self.cache_hits += 1
                    return res
        self.cache_misses += 1
        out_frag, rem_x = self._trace_and_install(w, x)
        if out_frag is None:
            return None
        return out_frag[0] if out_frag[1] else self.rs.concat(out_frag[0], rem_x)


# =============================================================================
# 3. Persistent O(1) PR #10 Screen Arena & Full Runner
# =============================================================================

import highway9_dyck_prototype as h9  # reuse PersistentScreenArena cleanly (read-only import!)


def run_highway10_python(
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
    # Safe structural hash-consing (NO `w == -v -> 0` cancellation!)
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

    ev = Highway10SLPDyckDT(g, op_cap=op_cap)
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
                        raise AssertionError(f"NAIVE MISMATCH {name}@{step}: H10={d} vs naive={dn}")

                if rsgn is not None and rsgn != d:
                    rat_mismatches += 1
                    raise AssertionError(f"RATIONALNET MISMATCH {name}@{step}: H10={d} vs rat={rsgn}")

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
    except Highway10BudgetExceeded:
        aborted = True

    read_naive.cache_clear()
    g.ev.cache_clear()
    g.ab.cache_clear()
    if rnet is not None:
        rnet.ev.cache_clear()
        rnet.ab.cache_clear()

    n_words = len(ev.clauses)
    return {
        "name": name,
        "sched": sched,
        "mode": "H10_ScreenFast" if use_screen_fast else "H10_FullAudit",
        "ast": ast_sz,
        "d_max": d_max,
        "u": step,
        "pn": pns,
        "comm": comm,
        "words_cached": n_words,
        "total_clauses": ev.total_clauses,
        "clauses_per_word": round(ev.total_clauses / max(n_words, 1), 3),
        "max_clauses_per_word": ev.max_clauses_per_word,
        "rope_nodes": len(ev.rs.nodes),
        "max_rope_height": ev.rs.max_height,
        "max_rope_bits": ev.rs.max_bits,
        "max_rope_runs": ev.rs.max_runs,
        "exact_eq_memo_size": len(ev.rs.exact_eq_cache),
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


if __name__ == "__main__":
    import dyck_bridge_audit as dba
    import highway8_multislot_solver as h8

    breakers = h8.load_70i1_breakers()
    h1_res = json.loads((ROOT / "sprint_71/08_unresolved_causal_kernel_and_binary_stack_duality_lean/unresolved_kernel_results.json").read_text(encoding="utf-8"))
    evo1563 = json.loads(next(c["term_db"] for c in h1_res["evolved_champions_verified"] if c["name"] == "evo_g5_1563"))
    s1grow = dba.r69g3.make_tc_overlap(3, "ov_s1grow")
    h9s = json.loads((ROOT / "sprint_72/02_rle_dyck_dt_highway9_30k_siege_and_evo1563_bguard_cure/h9_30k_siege_fast.json").read_text(encoding="utf-8"))
    h9_4050 = json.loads(h9s["campaigns"]["se_dpn_12k"]["top_champions"][0]["term_db"])
    h9_4733 = json.loads(h9s["campaigns"]["fifo_12k"]["top_champions"][0]["term_db"])
    h9_457  = json.loads(h9s["campaigns"]["xsched_outer"]["top_champions"][0]["term_db"])
    h9_547  = json.loads(h9s["campaigns"]["xsched_lifo"]["top_champions"][0]["term_db"])

    print("=== Track 72D1: Highway #10 (`SLP-Rope SpineClause Dyck-DT`) Python Self-Test (INCL. ALL 4 H9 BREAKERS!) ===", flush=True)
    for nm, tm, sc, steps, rsteps, nsteps in [
        ("TC_S1Grow(k=16)", s1grow, "lifo", 1200, 120, 300),
        ("evo_g5_1563", evo1563, "outer", 1200, 120, 300),
        ("W14:se_dpn_2943", breakers["w14_xover_se_dpn_2943"][1], "se_dpn", 1500, 200, 300),
        ("H9_BREAK:se4050", h9_4050, "se_dpn", 1000, 150, 250),
        ("H9_BREAK:fi4733", h9_4733, "fifo",   1000, 150, 250),
        ("H9_BREAK:ou457",  h9_457,  "outer",  1000, 150, 250),
        ("H9_BREAK:li547",  h9_547,  "lifo",   1000, 150, 250),
    ]:
        r_fast = run_highway10_python(nm, tm, sc, steps, use_screen_fast=True, verify_naive_steps=nsteps, verify_rat_steps=rsteps)
        r_full = run_highway10_python(nm, tm, sc, steps, use_screen_fast=False, verify_naive_steps=0, verify_rat_steps=0)
        assert r_fast["pn_hash"] == r_full["pn_hash"], f"Fast vs Full mismatch on {nm}!"
        if nm == "TC_S1Grow(k=16)":
            assert r_fast["pn_hash"] == "dfef740068a79e0c"
        print(f"  {nm:18s} [{sc:6s}] u={r_fast['u']:4d} ab={int(r_fast['aborted'])}{int(r_full['aborted'])} hash={r_fast['pn_hash']} | "
              f"cl={r_fast['total_clauses']:4d}({r_fast['clauses_per_word']:.2f}/w,C={r_fast['max_clauses_per_word']}) "
              f"rope(nd={r_fast['rope_nodes']:5d},h={r_fast['max_rope_height']:2d},runs={r_fast['max_rope_runs']:8d}) | "
              f"Fast ops={r_fast['ops']:6d} 1q={r_fast['max_1q_ops']:5d} {r_fast['wall_ms']:6.1f}ms | "
              f"rat={r_fast['rat_checked_pns']}pn/0mm naive={r_fast['naive_checked_pns']}pn/0mm", flush=True)
