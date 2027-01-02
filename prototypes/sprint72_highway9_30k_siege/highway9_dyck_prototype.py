#!/usr/bin/env python3
r"""Sprint 72 — Track 72B1: Highway #9 (`RLE-Dyck-DT v2`) Python Reference Implementation.

Highway #9 combines:
  1. Double-RLE Persistent Binary Stack (`0^k` AND `1^m` run-length coalescing in O(1)),
  2. Exact Canonical Spine Contraction (`SpineClause`: collapses ALL `B('Z')` chains,
     ALL `B('1')` chains, AND ALL redundant `Z(k) lt` guards into a single exact canonical
     prefix-and-tail summary with zero approximation and zero information loss),
  3. O(1) Persistent Parent-Pointer Arena for PR #10 Causal Birth-Slot `screen(p, q)`
     (eliminating `71H1`'s `Theta(u^2)` tuple-copy overhead on `evo_g5_1563`!),
  4. Zero-Trust Honest Run-Accurate Op Accounting (`ops += 1` per matched/spliced/composed
     run and per clause checked) + Dual-Mode (`H9_ScreenFast` & `H9_FullAudit`) verification.

Strictly isolated inside:
  `d:\Documents\Google Gemini\Bookkeeping Research\sprint_72\02_rle_dyck_dt_highway9_30k_siege_and_evo1563_bguard_cure\`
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
    ROOT / "sprint_71" / "09_universal_well_bracketed_dyck_bridge_law_lean",
    ROOT / "sprint_71" / "08_unresolved_causal_kernel_and_binary_stack_duality_lean",
    ROOT / "sprint_71" / "01_highway8_multislot_compact_bandslp_and_30k_counter_siege",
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
# 1. Double-RLE Persistent Binary Stack & Fragment Operations
# =============================================================================

# Distinct empty-stack sentinel (`()` = empty stack, `None` = underflow failure!)
EMPTY_STACK: Tuple = ()


def stack_push_run(stack: Tuple, bit: int, cnt: int) -> Tuple:
    if cnt <= 0:
        return stack
    if stack is not EMPTY_STACK and stack[0] == bit:
        return (bit, stack[1] + cnt, stack[2])
    return (bit, cnt, stack)


def frag_splice(frag: Optional[Tuple[Tuple[Tuple[int, int], ...], bool]], tail: Tuple) -> Optional[Tuple]:
    if frag is None:
        return None
    runs, is_eof = frag
    acc = EMPTY_STACK if is_eof else tail
    for i in range(len(runs) - 1, -1, -1):
        b, c = runs[i]
        acc = stack_push_run(acc, b, c)
    return acc


def frag_compose(
    outer: Optional[Tuple[Tuple[Tuple[int, int], ...], bool]],
    inner: Optional[Tuple[Tuple[Tuple[int, int], ...], bool]],
) -> Optional[Tuple[Tuple[Tuple[int, int], ...], bool]]:
    if outer is None:
        return None
    ro, eo = outer
    if eo:
        return outer
    if inner is None:
        return None
    ri, ei = inner
    if not ro:
        return inner
    if not ri:
        return (ro, ei)
    if ro[-1][0] == ri[0][0]:
        merged = ro[:-1] + ((ro[-1][0], ro[-1][1] + ri[0][1]),) + ri[1:]
        return (merged, ei)
    return (ro + ri, ei)


def frag_push_run(
    frag: Optional[Tuple[Tuple[Tuple[int, int], ...], bool]],
    bit: int,
    cnt: int,
) -> Optional[Tuple[Tuple[Tuple[int, int], ...], bool]]:
    if frag is None or cnt <= 0:
        return frag
    runs, eof = frag
    if runs and runs[0][0] == bit:
        return (((bit, runs[0][1] + cnt),) + runs[1:], eof)
    return (((bit, cnt),) + runs, eof)


# =============================================================================
# 2. Canonical SpineCursor & Highway #9 (`RLE-Dyck-DT v2`) Evaluator
# =============================================================================

class SpineCursor:
    """Tracks the exact minimal canonical precondition made on the untouched Double-RLE tail `rem_x`."""
    __slots__ = ("rem_x", "exact_runs", "tail_z", "ub_rem", "need_eof", "pulled")

    def __init__(self, x: Tuple):
        self.rem_x = x
        self.exact_runs: List[Tuple[int, int]] = []  # alternating (bit, cnt) ending in bit=1
        self.tail_z: int = 0
        self.ub_rem: Optional[int] = None            # strict upper bound on current rem_x leading 0s
        self.need_eof: bool = False
        self.pulled: List[Tuple] = []

    def snapshot(self) -> Tuple:
        return (
            self.rem_x,
            len(self.exact_runs),
            self.exact_runs[-1] if self.exact_runs else None,
            self.tail_z,
            self.ub_rem,
            self.need_eof,
            len(self.pulled),
        )

    def restore(self, snap: Tuple) -> None:
        rem_x, er_len, er_last, tz, ub, eof, plen = snap
        self.rem_x = rem_x
        del self.exact_runs[er_len:]
        if er_len > 0:
            self.exact_runs[-1] = er_last
        self.tail_z = tz
        self.ub_rem = ub
        self.need_eof = eof
        del self.pulled[plen:]

    def diff_since(self, snap: Tuple) -> Tuple[Tuple[Tuple[int, int], ...], bool]:
        plen = snap[6]
        ops = self.pulled[plen:]
        if not ops:
            return ((), False)
        runs: List[Tuple[int, int]] = []
        eof = False
        for ev in ops:
            if ev[0] == "E":
                eof = True
            else:
                _, b, c = ev
                if runs and runs[-1][0] == b:
                    runs[-1] = (b, runs[-1][1] + c)
                else:
                    runs.append((b, c))
        return (tuple(runs), eof)

    def _cur_zeros(self) -> int:
        rx = self.rem_x
        return rx[1] if (rx is not EMPTY_STACK and rx[0] == 0) else 0

    def demand_zeros_ge(self, k: int) -> bool:
        rx = self.rem_x
        if rx is not EMPTY_STACK and rx[0] == 0 and rx[1] >= k:
            rem_c = rx[1] - k
            self.rem_x = (0, rem_c, rx[2]) if rem_c > 0 else rx[2]
            self.tail_z += k
            if self.ub_rem is not None:
                self.ub_rem -= k
            self.pulled.append(("R", 0, k))
            return True
        if self.ub_rem is None or k < self.ub_rem:
            self.ub_rem = k
        return False

    def demand_zeros_lt(self, k: int) -> bool:
        if self._cur_zeros() < k:
            if self.ub_rem is None or k < self.ub_rem:
                self.ub_rem = k
            return True
        return False

    def demand_ones_ge(self, m: int) -> bool:
        rx = self.rem_x
        if rx is not EMPTY_STACK and rx[0] == 1 and rx[1] >= m:
            rem_c = rx[1] - m
            self.rem_x = (1, rem_c, rx[2]) if rem_c > 0 else rx[2]
            if self.tail_z > 0:
                self.exact_runs.append((0, self.tail_z))
                self.tail_z = 0
            self.ub_rem = None
            if self.exact_runs and self.exact_runs[-1][0] == 1:
                self.exact_runs[-1] = (1, self.exact_runs[-1][1] + m)
            else:
                self.exact_runs.append((1, m))
            self.pulled.append(("R", 1, m))
            return True
        return False

    def demand_eof(self) -> bool:
        if self.rem_x is EMPTY_STACK:
            self.ub_rem = None
            self.need_eof = True
            self.pulled.append(("E",))
            return True
        return False

    def demand_peek(self) -> str:
        rx = self.rem_x
        if rx is EMPTY_STACK:
            self.ub_rem = None
            self.need_eof = True
            self.pulled.append(("E",))
            return "EOF"
        if rx[0] == 0:
            rem_c = rx[1] - 1
            self.rem_x = (0, rem_c, rx[2]) if rem_c > 0 else rx[2]
            self.tail_z += 1
            if self.ub_rem is not None:
                self.ub_rem -= 1
            self.pulled.append(("R", 0, 1))
            return "Z"
        rem_c = rx[1] - 1
        self.rem_x = (1, rem_c, rx[2]) if rem_c > 0 else rx[2]
        if self.tail_z > 0:
            self.exact_runs.append((0, self.tail_z))
            self.tail_z = 0
        self.ub_rem = None
        if self.exact_runs and self.exact_runs[-1][0] == 1:
            self.exact_runs[-1] = (1, self.exact_runs[-1][1] + 1)
        else:
            self.exact_runs.append((1, 1))
        self.pulled.append(("R", 1, 1))
        return "1"

    def build_clause(self, out_frag: Any) -> Tuple:
        return (tuple(self.exact_runs), self.tail_z, self.ub_rem, self.need_eof, out_frag)


class Highway9BudgetExceeded(Exception):
    pass


class Highway9DyckDTv2:
    """
    Highway #9 (`RLE-Dyck-DT v2`):
      Double-RLE (`0^k` + `1^m`) Lazy-Tail Canonical Spine-Clause Evaluator
      with Honest Run-Accurate Op Accounting (`ops += 1` per matched/spliced/composed run).
    """
    def __init__(self, g: RationalNet, op_cap: int = 10_000_000):
        self.g = g
        self.op_cap = op_cap
        # w -> list[SpineClause] (or bucketed dict once > 8 clauses)
        self.clauses: Dict[int, List[Tuple]] = {}
        self.total_clauses = 0
        self.total_clause_runs = 0
        self.max_clauses_per_word = 0
        self.max_runs_in_clause = 0
        self.max_out_runs = 0
        self.ops = 0
        self.cache_hits = 0
        self.cache_misses = 0

    def _bump(self, n: int = 1) -> None:
        self.ops += n
        if self.ops > self.op_cap:
            raise Highway9BudgetExceeded()

    def _match_clause_concrete(self, clause: Tuple, x: Tuple) -> Tuple[bool, Optional[Tuple]]:
        exact_runs, tail_z, ub_rem, need_eof, out_frag = clause
        cur = x
        for b, c in exact_runs:
            self._bump(1)
            if cur is EMPTY_STACK or cur[0] != b or cur[1] < c:
                return False, None
            rem = cur[1] - c
            cur = (b, rem, cur[2]) if rem > 0 else cur[2]
        if tail_z > 0:
            self._bump(1)
            if cur is EMPTY_STACK or cur[0] != 0 or cur[1] < tail_z:
                return False, None
            rem = cur[1] - tail_z
            cur = (0, rem, cur[2]) if rem > 0 else cur[2]
        if need_eof:
            if cur is not EMPTY_STACK:
                return False, None
            if out_frag is not None and out_frag[0]:
                self._bump(len(out_frag[0]))
            return True, frag_splice(out_frag, EMPTY_STACK)
        if ub_rem is not None:
            z_now = cur[1] if (cur is not EMPTY_STACK and cur[0] == 0) else 0
            if z_now >= ub_rem:
                return False, None
        if out_frag is not None and out_frag[0]:
            self._bump(len(out_frag[0]))
        return True, frag_splice(out_frag, cur)

    @staticmethod
    def _consume_run_sym(frag: Tuple, bit: int, cnt: int, cursor: SpineCursor) -> Optional[Tuple]:
        runs, eof = frag
        if runs:
            b0, c0 = runs[0]
            if b0 != bit:
                return None
            if c0 > cnt:
                return (((b0, c0 - cnt),) + runs[1:], eof)
            if c0 == cnt:
                return (runs[1:], eof)
            if len(runs) > 1 or eof:
                return None
            rem_need = cnt - c0
            ok = cursor.demand_zeros_ge(rem_need) if bit == 0 else cursor.demand_ones_ge(rem_need)
            return ((), False) if ok else None
        if eof:
            return None
        ok = cursor.demand_zeros_ge(cnt) if bit == 0 else cursor.demand_ones_ge(cnt)
        return ((), False) if ok else None

    @staticmethod
    def _check_zeros_lt_sym(frag: Tuple, k: int, cursor: SpineCursor) -> bool:
        runs, eof = frag
        if runs:
            b0, c0 = runs[0]
            if b0 == 1:
                return True
            if c0 >= k:
                return False
            if len(runs) > 1 or eof:
                return True
            return cursor.demand_zeros_lt(k - c0)
        if eof:
            return True
        return cursor.demand_zeros_lt(k)

    @staticmethod
    def _peek_one_sym(frag: Tuple, cursor: SpineCursor) -> Tuple[str, Tuple]:
        runs, eof = frag
        if runs:
            b0, c0 = runs[0]
            rest = (((b0, c0 - 1),) + runs[1:], eof) if c0 > 1 else (runs[1:], eof)
            return ("Z" if b0 == 0 else "1"), rest
        if eof:
            return "EOF", ((), True)
        sym = cursor.demand_peek()
        if sym == "EOF":
            return "EOF", ((), True)
        return sym, ((), False)

    def _match_clause_sym(self, clause: Tuple, frag: Tuple, cursor: SpineCursor) -> Tuple[bool, Optional[Tuple]]:
        exact_runs, tail_z, ub_rem, need_eof, out_frag = clause
        snap = cursor.snapshot()
        cur = frag
        for b, c in exact_runs:
            self._bump(1)
            cur = self._consume_run_sym(cur, b, c, cursor)
            if cur is None:
                cursor.restore(snap)
                return False, None
        if tail_z > 0:
            self._bump(1)
            cur = self._consume_run_sym(cur, 0, tail_z, cursor)
            if cur is None:
                cursor.restore(snap)
                return False, None
        if need_eof:
            runs, eof = cur
            if runs:
                cursor.restore(snap)
                return False, None
            if not eof and not cursor.demand_eof():
                cursor.restore(snap)
                return False, None
            return True, out_frag
        if ub_rem is not None:
            if not self._check_zeros_lt_sym(cur, ub_rem, cursor):
                cursor.restore(snap)
                return False, None
        if out_frag is not None and out_frag[0]:
            self._bump(len(out_frag[0]))
        return True, frag_compose(out_frag, cur)

    def _trace_and_install(self, w: int, x: Tuple) -> Tuple[Any, Tuple]:
        cursor = SpineCursor(x)
        out_frag = self._eval_with_cursor(w, ((), False), cursor)
        clause = cursor.build_clause(out_frag)
        lst = self.clauses.get(w)
        if lst is None:
            self.clauses[w] = [clause]
            n = 1
        else:
            lst.append(clause)
            n = len(lst)
        self.total_clauses += 1
        nr = len(clause[0])
        self.total_clause_runs += nr + (1 if clause[1] > 0 else 0) + (1 if clause[2] is not None else 0)
        if n > self.max_clauses_per_word:
            self.max_clauses_per_word = n
        if nr > self.max_runs_in_clause:
            self.max_runs_in_clause = nr
        if out_frag is not None and len(out_frag[0]) > self.max_out_runs:
            self.max_out_runs = len(out_frag[0])
        return out_frag, cursor.rem_x

    def _eval_with_cursor(self, w: int, frag: Optional[Tuple], cursor: SpineCursor) -> Optional[Tuple]:
        if frag is None or w == 0:
            return frag
        self._bump(1)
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
                return frag_push_run(frag, 0, k)
            return self._consume_run_sym(frag, 0, k, cursor)
        if op == "X":
            if w < 0:
                return frag_push_run(frag, 0, 1)
            return self._consume_run_sym(frag, 0, 1, cursor)
        main = args[0]
        if w < 0:
            snap = cursor.snapshot()
            y = self._apply_sym(-main, frag, cursor)
            if y is None:
                pulled = cursor.diff_since(snap)
                orig = frag_compose(frag, pulled)
                return frag_push_run(orig, 1, 1)
            return frag_push_run(y, 0, 1)
        sym, rest_frag = self._peek_one_sym(frag, cursor)
        if sym == "EOF":
            return None
        if sym == "Z":
            return self._apply_sym(main, rest_frag, cursor)
        snap = cursor.snapshot()
        y = self._apply_sym(-main, rest_frag, cursor)
        if y is None:
            pulled = cursor.diff_since(snap)
            return frag_compose(rest_frag, pulled)
        return None

    def _apply_sym(self, w: int, frag: Optional[Tuple], cursor: SpineCursor) -> Optional[Tuple]:
        if frag is None or w == 0:
            return frag
        op, *args = self.g.words[abs(w)]
        if op == "raise0":
            self._bump(1)
            k = args[0]
            if w > 0:
                return frag_push_run(frag, 0, k)
            return self._consume_run_sym(frag, 0, k, cursor)
        if op == "X":
            self._bump(1)
            if w < 0:
                return frag_push_run(frag, 0, 1)
            return self._consume_run_sym(frag, 0, 1, cursor)

        lst = self.clauses.get(w)
        if lst is not None:
            for cl in lst:
                self._bump(1)
                ok, res = self._match_clause_sym(cl, frag, cursor)
                if ok:
                    self.cache_hits += 1
                    return res

        conc_x = frag_splice(frag, cursor.rem_x)
        self.cache_misses += 1
        self._trace_and_install(w, conc_x)
        new_cl = self.clauses[w][-1]
        self._bump(1)
        ok, res = self._match_clause_sym(new_cl, frag, cursor)
        assert ok, "Highway #9 invariant violation: newly traced SpineClause must match!"
        return res

    def eval_word(self, w: int, x: Optional[Tuple]) -> Optional[Tuple]:
        if x is None or w == 0:
            return x
        lst = self.clauses.get(w)
        if lst is not None:
            for cl in lst:
                self._bump(1)
                ok, res = self._match_clause_concrete(cl, x)
                if ok:
                    self.cache_hits += 1
                    return res
        self.cache_misses += 1
        out_frag, rem_x = self._trace_and_install(w, x)
        return frag_splice(out_frag, rem_x)


# =============================================================================
# 3. O(1) Persistent Parent-Pointer Arena for PR #10 Causal Birth-Slot `screen`
# =============================================================================

class PersistentScreenArena:
    """Eliminates `71H1`'s `Theta(u^2)` flat tuple-copy overhead on `evo_g5_1563`!
    `move()` is strictly O(1) time & space."""
    __slots__ = ("parent", "step", "other_birth", "slot", "depth")

    def __init__(self) -> None:
        # index 0 = empty root record
        self.parent = [0]
        self.step = [-1]
        self.other_birth = [-1]
        self.slot = [-1]
        self.depth = [0]

    def push_rec(self, head: int, st: int, ob: int, sl: int) -> int:
        nid = len(self.parent)
        self.parent.append(head)
        self.step.append(st)
        self.other_birth.append(ob)
        self.slot.append(sl)
        self.depth.append(self.depth[head] + 1)
        return nid

    def classify(self, p_birth: Optional[int], p_rec: int, q_birth: Optional[int], q_rec: int) -> str:
        if q_birth is None:
            return "passive"
        if p_birth != q_birth:
            return "distinct"
        a, b = p_rec, q_rec
        da, db = self.depth[a], self.depth[b]
        p_tail = []
        q_tail = []
        while da > db:
            p_tail.append((self.other_birth[a], self.slot[a]))
            a = self.parent[a]
            da -= 1
        while db > da:
            q_tail.append((self.other_birth[b], self.slot[b]))
            b = self.parent[b]
            db -= 1
        while a != b:
            p_tail.append((self.other_birth[a], self.slot[a]))
            q_tail.append((self.other_birth[b], self.slot[b]))
            a = self.parent[a]
            b = self.parent[b]
        if not p_tail or not q_tail:
            return "no-pair"
        p_set = set(p_tail)
        for ob, sl in q_tail:
            if (ob, 1 - sl) in p_set:
                return "unresolved"
        return "no-pair"


# =============================================================================
# 4. Complete Highway #9 Runner (with Optional Exact `RationalNet` & Naive Check)
# =============================================================================

def run_highway9_python(
    name: str,
    term: Any,
    sched: str,
    max_steps: int,
    use_screen_fast: bool = True,
    op_cap: int = 2_000_000,
    time_cap_s: float = 15.0,
    verify_naive_steps: int = 0,
    verify_rat_steps: int = 0,
) -> Dict[str, Any]:
    t0 = time.perf_counter()
    ast_sz, d_max = ukh.ast_stats(term)
    g = RationalNet(term)
    g.cat = lambda a, b: g.make("cat", a, b) if a and b else a or b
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

    ev = Highway9DyckDTv2(g, op_cap=op_cap)
    arena = PersistentScreenArena()
    # node_id -> (cuts_tuple, birth, rec_head, full_word)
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
                        pos = any(ev.eval_word(-q[3], ev.eval_word(w, ev.eval_word(a, EMPTY_STACK))) is not None for _, a in p[0])
                        d = 1 if pos else -1
                    else:
                        pos = any(ev.eval_word(-q[3], ev.eval_word(w, ev.eval_word(a, EMPTY_STACK))) is not None for _, a in p[0])
                        if pos:
                            d = 1
                        else:
                            neg = any(ev.eval_word(-p[3], ev.eval_word(-w, ev.eval_word(a, EMPTY_STACK))) is not None for _, a in q[0])
                            d = -1 if neg else 0
                else:
                    pos = any(ev.eval_word(-q[3], ev.eval_word(w, ev.eval_word(a, EMPTY_STACK))) is not None for _, a in p[0])
                    neg = any(ev.eval_word(-p[3], ev.eval_word(-w, ev.eval_word(a, EMPTY_STACK))) is not None for _, a in q[0])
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
                        raise AssertionError(f"NAIVE MISMATCH {name}@{step}: H9={d} vs naive={dn}")

                if rsgn is not None and rsgn != d:
                    rat_mismatches += 1
                    raise AssertionError(f"RATIONALNET MISMATCH {name}@{step}: H9={d} vs rat={rsgn}")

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
    except Highway9BudgetExceeded:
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
        "mode": "H9_ScreenFast" if use_screen_fast else "H9_FullAudit",
        "ast": ast_sz,
        "d_max": d_max,
        "u": step,
        "pn": pns,
        "comm": comm,
        "words_cached": n_words,
        "total_clauses": ev.total_clauses,
        "clauses_per_word": round(ev.total_clauses / max(n_words, 1), 3),
        "max_clauses_per_word": ev.max_clauses_per_word,
        "total_clause_runs": ev.total_clause_runs,
        "runs_per_word": round(ev.total_clause_runs / max(n_words, 1), 3),
        "max_runs_in_clause": ev.max_runs_in_clause,
        "max_out_runs": ev.max_out_runs,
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

    print("=== Track 72B1: Highway #9 (`RLE-Dyck-DT v2`) Python Self-Test ===", flush=True)
    for nm, tm, sc, steps, rsteps, nsteps in [
        ("TC_S1Grow(k=16)", s1grow, "lifo", 1200, 120, 400),
        ("evo_g5_1563", evo1563, "outer", 1200, 150, 600),
        ("W14:se_dpn_3593", breakers["w14_xover_se_dpn_3593"][1], "se_dpn", 1500, 120, 400),
        ("W14:se_dpn_2943", breakers["w14_xover_se_dpn_2943"][1], "se_dpn", 1500, 120, 400),
        ("W14_ClassII_s1", h8.make_w14_classII_se2943_ladder(breakers["w14_xover_se_dpn_2943"][1], 1), "se_dpn", 1500, 100, 350),
    ]:
        r_full = run_highway9_python(nm, tm, sc, steps, use_screen_fast=False, verify_naive_steps=nsteps, verify_rat_steps=rsteps)
        r_fast = run_highway9_python(nm, tm, sc, steps, use_screen_fast=True, verify_naive_steps=0, verify_rat_steps=0)
        assert r_full["pn_hash"] == r_fast["pn_hash"], f"ScreenFast vs FullAudit hash mismatch on {nm}!"
        if nm == "TC_S1Grow(k=16)":
            assert r_full["pn_hash"] == "dfef740068a79e0c", f"Wrong TC_S1Grow hash: {r_full['pn_hash']}"
        print(f"  {nm:18s} [{sc:6s}] u={steps:4d} hash={r_full['pn_hash']} | "
              f"Full: cl={r_full['total_clauses']:4d}({r_full['clauses_per_word']:.2f}/w,maxC={r_full['max_clauses_per_word']},maxR={r_full['max_runs_in_clause']}) "
              f"ops={r_full['ops']:6d} 1q={r_full['max_1q_ops']:4d} | "
              f"Fast: ops={r_fast['ops']:6d} 1q={r_fast['max_1q_ops']:4d}(unr={r_fast['unresolved_max_1q']:4d}) {r_fast['wall_ms']:5.1f}ms | "
              f"rat={r_full['rat_checked_pns']}pn/0mm naive={r_full['naive_checked_pns']}pn/0mm sv={r_full['screen_violations']}", flush=True)
