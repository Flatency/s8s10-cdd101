"""A counterexample to direction-based interning. Python 3.12, no -O."""

from fractions import Fraction
from pathlib import Path
import sys

LAB = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(LAB / "BetaGeneral"))
from general import Net

HEAD = [[[[1, 0], [0, 1]]]]
BODY = [[[[[2, [0, 0]]], [0, [[1, [1]], 1]]]]]
S = [[[[[2, 0], [1, 0]]]]]
TERM = [[HEAD, BODY], S]


def historical(root):
    sys.path.insert(0, str(LAB / "Lineage"))
    sys.argv[1:] = [root]
    from survey import Watch, term

    return Watch(term(TERM))


def verify(old=None):
    g = Net(TERM)
    keys = {i: i for i, (tag, _, _) in g.nodes.items() if tag == "N"}
    pool = {}
    birth = {}
    history = []
    # The point comparisons below are exactly those of general.Net.
    for z in range(1, 788):
        i, j = g.todo[0]
        a, origin_i, w1 = g.nodes[i]
        b, origin_j, w2 = g.nodes[j]
        k, h = keys.get(i), keys.get(j)
        start = g.nid
        history.append((i, j))
        if a + b == "PN":
            w = g.mate[i, 0][1]
            p, q = g.ev(w, g.ev(w1)), g.ev(w2)
            assert ((k == h) != (p == q)) == (z == 787)
            if p != q:
                high, low = (k, h) if p > q else (h, k)
                for slot in (0, 1):
                    u = pool.setdefault((high, low, slot), -1 - len(pool))
                    birth.setdefault(u, z)
                    keys[start + slot + (0 if p > q else 2)] = u
                    keys[start + slot + (2 if p > q else 0)] = high
            if z == 787:
                assert p == q == Fraction(3, 2)
                assert k == -221 and h == -239 and origin_i == origin_j == 17
                print("step", z, "pair", i, j, "origin", origin_i, "keys", k, h)
                print(
                    "point P",
                    g.ev(w1),
                    "projected P",
                    p,
                    "point N",
                    q,
                    "main wire id",
                    w,
                )
        if old:
            assert old.next_id == start
            assert old.mate["port", i, 0][0] == ("port", j, 0)
            assert old.keys.get(i, (None,))[0] == k and old.keys.get(j, (None,))[0] == h
            if a + b == "PN":
                # A bit string is followed by an infinite tail of ones.
                def point(t):
                    s, v = t
                    bits = old.bits.to_str(v)
                    return s + Fraction(1 + int(bits or "0", 2), 1 << len(bits))

                wire = old.mate["port", i, 0][1]
                x, y = old.nodes[i].iv, old.nodes[j].iv
                assert (point(x), point(old._eval(wire, x)), point(y)) == (
                    g.ev(w1),
                    p,
                    q,
                )
            rule = old.step_pair(i, j)
        _, _, r, _, _, _, bit = g.step()
        if old:
            assert old.pool == pool and old.count["key_error"] == int(z == 787)
            if a + b == "PN":
                assert rule == r
            if a + b == "LA":
                assert old.beta[-1] == bit
        if a + b != "PN":
            for m in range(start, g.nid):
                if g.nodes[m][0] in "NP":
                    assert (k is None) != (h is None)
                    keys[m] = h if k is None else k
    assert r == "dup_ann"
    C = lambda x, y, k: pool[x, y, k]
    H = C(4, 8, 0)
    L = C(C(4, 17, 0), C(4, 17, 1), 0)
    T = C(C(4, 17, 0), C(4, 17, 1), 1)
    left = C(H, C(L, T, 1), 0)
    right = C(C(H, L, 0), C(H, T, 0), 1)
    wrap = lambda x: C(-79, C(-63, x, 0), 0)
    assert (H, L, T) == (-7, -13, -14)
    assert (left, right) == (-129, -154)
    assert (wrap(left), wrap(right)) == (k, h)
    print("H L T", H, L, T, "left right", left, right)
    print(
        "keys and first creation steps",
        [
            (u, birth[u])
            for u in [
                H,
                L,
                T,
                C(L, T, 1),
                C(H, L, 0),
                C(H, T, 0),
                left,
                right,
                -63,
                -79,
                -175,
                -189,
                k,
                h,
            ]
        ],
    )
    print("Fraction", dict(g.rules))
    if old:
        print("Sprint 16", dict(old.count))
    return history


if __name__ == "__main__":
    assert __debug__
    verify(historical(sys.argv[1]) if len(sys.argv) > 1 else None)
