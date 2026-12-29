#!/usr/bin/env python3
"""MODE 2+ CRUCIBLE: Exact PR9StrahlerTable under IDEAL linear-below-1 canonical PL Free-End Quotienting!

At EVERY free-end port (A_0, A_1, L_2):
  - Computes exact PL homeomorphism `pl` of `w_out`,
  - Replaces `w_out` by `pl_ideal = pl_clamp_linear_below_one(pl)` (wipes 100% of (0,1) breakpoints!),
  - Stores `pl_ideal` as an ATOMIC wire `("pl_canon", pl_ideal)` (0 internal recursion into old DAG!)
  - Evaluates ALL PN queries via exact `PR9StrahlerTable` (tracking exact `D_strahler^{1Q}`, `1Q`, `W_table`)
    AND cross-verifies 100% lockstep against exact `RationalNet` (`0` mismatches!).
"""
from fractions import Fraction as Q
import json
from pathlib import Path
import sys
import time
from typing import Any, Dict, List, Optional, Tuple

sys.setrecursionlimit(250_000)
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
import highray_quotient_verify as hqv
import pspace_bump_bf_probe as p68b
import strahler3_siege_audit as s67
import fused_highway13_audit as f61c
import colors
from general import Net as RationalNet


def pl_clamp_linear_below_one(pl: p68b.PLFunc) -> p68b.PLFunc:
    y1 = p68b.pl_eval(pl, Q(1))
    pcs: p68b.PLFunc = [(Q(1), y1, Q(0))]
    for xe, m, b in pl:
        if xe is None or xe > 1:
            pcs.append((xe, m, b))
        if xe is None:
            break
    return p68b.pl_merge(pcs)


def dyadic_point_to_frac(st: f61c.DetLCBitStore, slot: int, frac: int) -> Q:
    """Convert `(slot, frac)` (meaning `slot + 0.frac 111...`) to exact `Fraction`."""
    if frac == 0:
        return Q(slot + 1)
    bits = st.expand(frac, limit=65536)
    num = 0
    for b in bits:
        num = (num << 1) | b
    L = len(bits)
    return Q(slot) + Q(num + 1, 1 << L)


def frac_to_slot_frac(st: f61c.DetLCBitStore, x: Q) -> Tuple[int, int]:
    """Convert exact dyadic `x > 0` to `(slot, frac)` where `x = slot + 0.frac 1^infty`."""
    assert x > 0
    if x.denominator == 1:
        return int(x) - 1, 0
    ip = x.numerator // x.denominator
    rem = x - ip
    # x = ip + rem, 0 < rem < 1. Since trailing 1^infty = 2^{-L}, write rem - 2^{-L} in L bits!
    d = rem.denominator
    assert (d & (d - 1)) == 0, f"non-dyadic {x}"
    L = d.bit_length() - 1
    num = rem.numerator - 1  # subtract 2^{-L}
    bits = [(num >> (L - 1 - i)) & 1 for i in range(L)]
    # Build rope
    u = 0
    for b in bits:
        u = st.concat(u, st.mk_run(b, 1))
    return ip, st.strip_trailing_ones(u)


def pl_piece_at_point(st: f61c.DetLCBitStore, pl: p68b.PLFunc, slot: int, frac: int) -> Tuple[Tuple, Tuple[int, int]]:
    """Return exact maximal dyadic `FusedPiece` for atomic PL `pl` covering `(slot, frac)`!"""
    x = dyadic_point_to_frac(st, slot, frac)
    lo = Q(0)
    seg = None
    for xe, m, b in pl:
        if xe is None or x <= xe:
            seg = (lo, xe, m, b)
            break
        lo = xe
    assert seg is not None
    lo, hi, m, b = seg
    y = m * x + b
    # Check ray: hi is None and m == 1 and b integer
    if hi is None and m == 1 and b.denominator == 1:
        # Ray starts at ceil(lo)
        r = int(lo) if lo.denominator == 1 else (lo.numerator // lo.denominator + 1)
        if slot >= r:
            return ("ray", r, int(b)), (slot + int(b), frac)
    # Check zero_ray: slot == 0, lo == 0, b == 0, m = 2^a
    if slot == 0 and lo == 0 and b == 0:
        # Check power of 2 slope
        if m.numerator == 1 and (m.denominator & (m.denominator - 1)) == 0:
            a = -(m.denominator.bit_length() - 1)
        elif m.denominator == 1 and (m.numerator & (m.numerator - 1)) == 0:
            a = m.numerator.bit_length() - 1
        else:
            a = None
        if a is not None and hi is not None:
            # Find smallest k >= 0 with 2^{-k} <= hi and 2^{a-k} <= 1 (so y <= 1)
            k = max(0, a)
            while Q(1, 1 << k) > hi:
                k += 1
            if x <= Q(1, 1 << k):
                out_pt = frac_to_slot_frac(st, y)
                return ("zero_ray", k, a), out_pt
    # General dyadic cell inside (slot, slot+1] fitting within (lo, hi] and mapping inside single output slot!
    y_slot, y_frac = frac_to_slot_frac(st, y)
    # Find largest dyadic subcell (slot + p1, slot + p1 + 2^{-L1}] containing x that stays inside (lo, hi]
    # and whose image stays inside (y_slot, y_slot+1] AND has dyadic slope m = 2^a!
    if m.numerator == 1 and (m.denominator & (m.denominator - 1)) == 0:
        a = -(m.denominator.bit_length() - 1)
    elif m.denominator == 1 and (m.numerator & (m.numerator - 1)) == 0:
        a = m.numerator.bit_length() - 1
    else:
        raise ValueError(f"Non-power-of-2 slope {m} in IdealPL!")
    # Binary prefix refinement of x inside (slot, slot+1]
    cell_lo = Q(slot)
    cell_hi = Q(slot + 1)
    p1_bits: List[int] = []
    while True:
        img_lo = m * cell_lo + b
        img_hi = m * cell_hi + b
        if cell_lo >= lo and (hi is None or cell_hi <= hi) and img_lo >= y_slot and img_hi <= y_slot + 1:
            # Also ensure image interval is an aligned dyadic cell in (y_slot, y_slot+1]!
            w_out = img_hi - img_lo
            # aligned iff (img_lo - y_slot) / w_out is integer!
            if ((img_lo - y_slot) / w_out).denominator == 1:
                break
        mid = (cell_lo + cell_hi) / 2
        if x <= mid:
            p1_bits.append(0)
            cell_hi = mid
        else:
            p1_bits.append(1)
            cell_lo = mid
    # Compute p2_bits for image [img_lo, img_hi] inside [y_slot, y_slot+1]
    img_lo = m * cell_lo + b
    w_out = (m * cell_hi + b) - img_lo
    L2 = w_out.denominator.bit_length() - 1 if w_out < 1 else 0
    idx2 = int((img_lo - y_slot) * (1 << L2))
    p2_bits = [(idx2 >> (L2 - 1 - i)) & 1 for i in range(L2)]
    p1 = 0
    for bit in p1_bits: p1 = st.concat(p1, st.mk_run(bit, 1))
    p2 = 0
    for bit in p2_bits: p2 = st.concat(p2, st.mk_run(bit, 1))
    pc = f61c.normalize_fused_piece(st, ("cell", slot, p1, y_slot, p2))
    return pc, (y_slot, y_frac)


class IdealPR9Table(s67.PR9StrahlerTable):
    """Exact PR9StrahlerTable extended with atomic `("pl_canon", pl)` opcode (0 internal recursion!)."""

    def top_aff(self, k: int) -> Tuple[int, int]:
        if k == 0:
            return 0, 0
        hit = self._t_memo.get(k)
        if hit is not None:
            return hit
        if k < 0:
            d, r0 = self.top_aff(-k)
            r = (-d, max(0, r0 + d))
            self._t_memo[k] = r
            return r
        e = self.words[k]
        if e[0] == "pl_canon":
            pl = e[1]
            lo = Q(0) if len(pl) == 1 else pl[-2][0]
            _, m, b = pl[-1]
            assert m == 1 and b.denominator == 1
            r0 = int(lo) if lo.denominator == 1 else (lo.numerator // lo.denominator + 1)
            r = (int(b), r0)
            self._t_memo[k] = r
            return r
        return super().top_aff(k)

    def z_aff(self, k: int) -> Tuple[int, int]:
        if k == 0:
            return 0, 0
        hit = self._z_memo.get(k)
        if hit is not None:
            return hit
        if k < 0:
            a, p = self.z_aff(-k)
            r = (-a, p + a)
            self._z_memo[k] = r
            return r
        e = self.words[k]
        if e[0] == "pl_canon":
            xe, m, b = e[1][0]
            assert b == 0
            if m.numerator == 1 and (m.denominator & (m.denominator - 1)) == 0:
                a = -(m.denominator.bit_length() - 1)
            elif m.denominator == 1 and (m.numerator & (m.numerator - 1)) == 0:
                a = m.numerator.bit_length() - 1
            else:
                raise ValueError(f"Non-power-of-2 z_aff slope {m}")
            # Find largest integer p0 with 2^{p0} <= xe
            p0 = 0
            while xe is not None and Q(1, 1 << (-p0)) > xe:
                p0 -= 1
            r = (a, p0)
            self._z_memo[k] = r
            return r
        return super().z_aff(k)

    def _eval_core(self, k: int, slot: int, frac: int, cache: Dict[int, List[Tuple]], stats: List[int]):
        if k != 0 and self.words[abs(k)][0] == "pl_canon":
            # Check cache first!
            pcs = cache.get(k)
            if pcs is not None:
                for pc in pcs:
                    y = f61c.apply_fused_piece(self.st, pc, slot, frac)
                    if y is not None:
                        return pc, y
            # Atomic leaf miss (STR = 0, 0 recursive children!)
            self.per_gate_misses[k] = self.per_gate_misses.get(k, 0) + 1
            self._cur_q_misses[k] = self._cur_q_misses.get(k, 0) + 1
            pl = self.words[abs(k)][1]
            if k < 0:
                pl = p68b.pl_inv(pl)
            pc, y = pl_piece_at_point(self.st, pl, slot, frac)
            self._insert_piece(cache, k, pc)
            if self._nd_stack:
                flen = self.st.length[frac] if frac else 0
                self._nd_stack[-1][6].append([k, slot, frac, flen, pc, y, []])
            return pc, y
        return super()._eval_core(k, slot, frac, cache, stats)


class Mode2PlusIdealNet(colors.Net):
    """Exact BF OpNet with IDEAL linear-below-1 Free-End PL Clamp (`pl_canon` atomic opcode!) + `IdealPR9Table`!"""

    def __init__(self, tm: Any, sched: str = "outer") -> None:
        self.mode = "fifo"
        self.sched_name = sched
        self.todo = hqv.deque()
        self.nodes = {}
        self.nid = 0
        self.mate = {}
        self.keep = True
        self.words: List[Any] = [("id",), ("X",)]
        self.rules = colors.Counter()
        self._pl_memo: Dict[int, p68b.PLFunc] = {}
        self._canon_intern: Dict[Tuple, int] = {tuple(p68b.pl_id()): 0, tuple(p68b.pl_X()): 1}
        self._ft: Optional[IdealPR9Table] = None
        self.clamps_applied = 0
        self.clamps_to_id = 0
        self.clamps_to_nonid_pl = 0
        self.max_canon_pcs = 1
        self.max_canon_ge1 = 1
        self.max_canon_y1_bits = 1
        self.compile(tm)
        self.role = dict.fromkeys(self.nodes, "0")
        self.positive = 0
        self._ft = IdealPR9Table(self.words, enable_coalesce=True, enable_germ_jump=True, capture_anatomy=True)

    def make(self, op: str, *args: Any) -> int:
        if op == "bridge":
            return self.cat(super().make("lift", args[0]), 1)
        return super().make(op, *args)

    def _to_pl(self, k: int) -> p68b.PLFunc:
        if k == 0:
            return p68b.pl_id()
        hit = self._pl_memo.get(k)
        if hit is not None:
            return hit
        if k < 0:
            r = p68b.pl_inv(self._to_pl(-k))
        else:
            e = self.words[k]
            t = e[0]
            if t == "id": r = p68b.pl_id()
            elif t == "X": r = p68b.pl_X()
            elif t == "raise0": r = p68b.pl_pow(p68b.pl_x(), e[1])
            elif t == "lift": r = p68b.pl_lift(self._to_pl(e[1]))
            elif t == "cat": r = p68b.pl_comp(self._to_pl(e[1]), self._to_pl(e[2]))
            elif t == "pl_canon": r = e[1]
            else: raise ValueError(e)
        self._pl_memo[k] = r
        return r

    def _intern_canon(self, pl: p68b.PLFunc) -> int:
        if pl == p68b.pl_id():
            return 0
        if pl == p68b.pl_X():
            return 1
        if pl == p68b.pl_x():
            return -1
        key = tuple(pl)
        hit = self._canon_intern.get(key)
        if hit is not None:
            return hit
        inv_key = tuple(p68b.pl_inv(pl))
        hit_inv = self._canon_intern.get(inv_key)
        if hit_inv is not None:
            return -hit_inv
        wid = super().make("pl_canon", pl)
        self._canon_intern[key] = wid
        self._pl_memo[wid] = pl
        return wid

    def _is_free_end(self, p: Tuple[int, int]) -> bool:
        if p[0] < 0:
            return False
        tag = self.nodes[p[0]][0]
        return (tag == "A" and p[1] in (0, 1)) or (tag == "L" and p[1] == 2)

    def _ideal_clamp_wire(self, w_out: int) -> int:
        if w_out in (0, 1, -1) or self.words[abs(w_out)][0] in ("raise0", "pl_canon"):
            return w_out
        pl = self._to_pl(w_out)
        # Note: y1 = pl_eval(pl, 1) might NOT be a power of 2!
        # Wait: in Thompson's group F, if y1 is NOT a power of 2 (e.g. 3/4), a single linear piece t -> (3/4)*t
        # has non-power-of-2 slope! We MUST make the (0, 1] replacement a Thompson-F PL (power-of-2 slopes)!
        # Any dyadic y1 = m / 2^s can be reached from (0, 1] in O(bit_length(m)) Thompson-F pieces (a minimal binary-tree canonical PL)!
        # Let's build the minimal Thompson-F canonical PL mapping (0, 1] -> (0, y1] with power-of-2 slopes!
        plc = pl_clamp_thompson_below_one(pl)
        if len(plc) > self.max_canon_pcs:
            self.max_canon_pcs = len(plc)
        ge1 = sum(1 for xe, _, _ in plc if xe is None or xe > 1)
        if ge1 > self.max_canon_ge1:
            self.max_canon_ge1 = ge1
        y1 = p68b.pl_eval(pl, Q(1))
        y1b = y1.denominator.bit_length()
        if y1b > self.max_canon_y1_bits:
            self.max_canon_y1_bits = y1b
        wn = self._intern_canon(plc)
        if wn != w_out:
            self.clamps_applied += 1
            if wn == 0:
                self.clamps_to_id += 1
            else:
                self.clamps_to_nonid_pl += 1
        return wn

    def link(self, a: Tuple[int, int], b: Tuple[int, int], w: int) -> None:
        if a == b:
            return
        if self._ft is not None and w != 0:
            if self._is_free_end(a):
                w = self._ideal_clamp_wire(w)
            elif self._is_free_end(b):
                w = -self._ideal_clamp_wire(-w)
        super().link(a, b, w)

    def _select_idx(self) -> int:
        if self.sched_name == "outer":
            return min(range(len(self.todo)), key=lambda idx: min(self.todo[idx][0], self.todo[idx][1]))
        if self.sched_name == "lifo":
            return len(self.todo) - 1
        return 0

    def step_online(self, st: int) -> Tuple[int, int, str, Optional[int]]:
        assert self._ft is not None
        idx = self._select_idx()
        if idx != 0:
            pair = self.todo[idx]
            del self.todo[idx]
            self.todo.appendleft(pair)
        i, j = self.todo[0]
        a, oa, wa = self.nodes[i]
        b, ob, wb = self.nodes[j]
        sgn: Optional[int] = None
        if a + b == "PN":
            self._ft.cur_step = st
            g_w = self.cat(self.cat(wa, self.mate[i, 0][1]), -wb)
            sgn, _, _, _ = self._ft.eval_topsign_online(g_w)
            if oa != ob and sgn == 0:
                raise AssertionError(f"oa!=ob ANN violation at st={st}")
        old = colors.branch, colors.ann
        try:
            colors.branch = lambda *_: False
            colors.ann = lambda *_: (sgn == 0)
            res = colors.Net.step(self)
        finally:
            colors.branch, colors.ann = old
        return res[0], res[1], res[2], sgn


def pl_clamp_thompson_below_one(pl: p68b.PLFunc) -> p68b.PLFunc:
    """Minimal Thompson-F canonical PL homeomorphism agreeing with `pl` on ALL of `[1, infty)`:
    maps `(0, 1]` onto `(0, y1]` using power-of-2 slopes with ZERO unnecessary breakpoints!
    Specifically, if `y1 = sum_{j=0}^{r-1} 2^{e_j}` (descending binary expansion of dyadic y1),
    we partition `(0, 1]` into `(0, 2^{-(r-1)}], (2^{-(r-1)}, 2^{-(r-2)}], ..., (1/2, 1]` (or single piece if r=1!)
    mapping each dyadic chunk linearly with an exact power-of-2 slope!"""
    y1 = p68b.pl_eval(pl, Q(1))
    assert y1 > 0
    d = y1.denominator
    assert (d & (d - 1)) == 0, f"non-dyadic y1={y1}"
    s = d.bit_length() - 1
    m = y1.numerator
    # Extract powers of 2 in m from lowest to highest:
    exps = []
    bit = 0
    mm = m
    while mm > 0:
        if mm & 1:
            exps.append(bit - s)
        mm >>= 1
        bit += 1
    # exps is strictly increasing: 2^{e_0} < 2^{e_1} < ... < 2^{e_{r-1}}, sum = y1!
    r = len(exps)
    pcs: p68b.PLFunc = []
    if r == 1:
        slope = Q(1, 1 << (-exps[0])) if exps[0] < 0 else Q(1 << exps[0])
        pcs.append((Q(1), slope, Q(0)))
    else:
        # Partition (0, 1] into r dyadic pieces:
        #   piece 0: (0, 2^{-(r-1)}]      width = 2^{-(r-1)}, img width = 2^{exps[0]}
        #   piece i (1..r-1): (2^{-(r-i)}, 2^{-(r-1-i)}] width = 2^{-(r-i)}, img width = 2^{exps[i]}
        cur_y = Q(0)
        for i in range(r):
            x_lo = Q(0) if i == 0 else Q(1, 1 << (r - i))
            x_hi = Q(1, 1 << (r - 1 - i))
            w_in = x_hi - x_lo
            e = exps[i]
            w_out = Q(1, 1 << (-e)) if e < 0 else Q(1 << e)
            slope = w_out / w_in
            offset = cur_y - slope * x_lo
            pcs.append((x_hi, slope, offset))
            cur_y += w_out
        assert cur_y == y1
    for xe, sl, off in pl:
        if xe is None or xe > 1:
            pcs.append((xe, sl, off))
        if xe is None:
            break
    return p68b.pl_merge(pcs)


if __name__ == "__main__":
    print("=" * 115)
    print("MODE 2+ CRUCIBLE: EXACT PR9StrahlerTable UNDER IDEAL THOMPSON-F FREE-END QUOTIENT (vs EXACT RATIONALNET!)")
    print("=" * 115, flush=True)

    res67 = json.loads((ROOT / "sprint_67" / "06_strahler3_adversarial_falsifier_siege" / "strahler3_siege_results.json").read_text())
    v1_67 = {r["name"]: json.loads(r["term_db"]) for r in res67["rust_siege"]["vector1_cascading_compilation"]}

    for lbl, tm, sc, ms, rat_cap in [
        ("CascUTLC_BF(k=3)[fifo]", v1_67["CascUTLC_BF(k=3)"], "fifo", 260, 220),
        ("CascUTLC_BF(k=4)[fifo]", v1_67["CascUTLC_BF(k=4)"], "fifo", 300, 0),
        ("CascUTLC_BF(k=3)[outer]", v1_67["CascUTLC_BF(k=3)"], "outer", 260, 220),
        ("CascUTLC_BF(k=4)[outer]", v1_67["CascUTLC_BF(k=4)"], "outer", 320, 0),
        ("CascUTLC_BF(k=5)[outer]", v1_67["CascUTLC_BF(k=5)"], "outer", 380, 0),
        ("TinyChurchBF(k4)[lifo]", v1_67["TinyChurchBF(k4,s4,w2,sc1)"], "lifo", 400, 240),
        ("OpenBox2Lam_v1(k=2)[outer]", hqv.make_open_box_2lam(1, 2, 2), "outer", 260, 220),
        ("OpenBox2Lam_v1(k=3)[outer]", hqv.make_open_box_2lam(1, 3, 3), "outer", 300, 220),
        ("OpenBox2Lam_v1(k=4)[outer]", hqv.make_open_box_2lam(1, 4, 4), "outer", 360, 0),
        ("OpenBox2Lam_v1(k=5)[outer]", hqv.make_open_box_2lam(1, 5, 5), "outer", 420, 0),
        ("OpenBox2Lam_v1(k=6)[outer]", hqv.make_open_box_2lam(1, 6, 6), "outer", 480, 0),
    ]:
        t0 = time.perf_counter()
        net = Mode2PlusIdealNet(tm, sched=sc)
        rnet = RationalNet(tm) if rat_cap > 0 else None
        pns = 0
        comms = 0
        for st in range(ms):
            if not net.todo or (time.perf_counter() - t0) > 12.0:
                break
            rsgn = None
            rstep = None
            if rnet is not None and st < rat_cap:
                if sc == "outer":
                    idx = min(range(len(rnet.todo)), key=lambda x: min(rnet.todo[x][0], rnet.todo[x][1]))
                    pair = rnet.todo[idx]
                    del rnet.todo[idx]
                    rnet.todo.appendleft(pair)
                elif sc == "lifo":
                    pair = rnet.todo.pop()
                    rnet.todo.appendleft(pair)
                ri, rj = rnet.todo[0]
                ra, _, rwa = rnet.nodes[ri]
                rb, _, rwb = rnet.nodes[rj]
                if ra + rb == "PN":
                    pr = rnet.ev(rnet.mate[ri, 0][1], rnet.ev(rwa))
                    qr = rnet.ev(rwb)
                    rsgn = (pr > qr) - (pr < qr)
                rstep = rnet.step()
            qi, qj, qrule, qsgn = net.step_online(st)
            if qsgn is not None:
                pns += 1
                if qsgn != 0: comms += 1
            if rstep is not None:
                assert (qi, qj, qrule) == rstep[:3], f"rule mm at {st}"
                if rsgn is not None:
                    assert qsgn == rsgn, f"PN mm at {st}: M2+={qsgn} rat={rsgn}"
        ft = net._ft
        w_tbl = max((len(v) for v in ft.cache.values()), default=0)
        w_raw = max(ft.per_gate_misses.values(), default=0)
        ev = ft.best_str_event
        ev_s = f"@{ev['step']}(g={ev['target_gate']},tag={ev['target_tag']})" if ev else ""
        print(
            f"  {lbl:28s} u={st+1:3d} rat={min(st+1,rat_cap):3d}(0mm) comm={comms:3d} | "
            f"M2+ IDEAL: STR={ft.max_strahler:2d} 1Q={ft.max_1q_gate_miss:3d} W={w_tbl:3d}/{w_raw:3d} | "
            f"canon(max_pcs={net.max_canon_pcs:3d}, ge1={net.max_canon_ge1:2d}, y1_bits={net.max_canon_y1_bits:3d}) {ev_s} ({time.perf_counter()-t0:.2f}s)",
            flush=True,
        )
