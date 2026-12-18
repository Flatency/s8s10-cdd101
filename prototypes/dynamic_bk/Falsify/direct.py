"""22 syntax nodes. An exact 124-step trace and its FIFO counterpart."""

from pathlib import Path
from fractions import Fraction
import sys

LAB = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(LAB / "BetaGeneral"))
from general import Net

TERM = [[[0, [[0, [0, [1]]], 0]]], [[[[[2, 2], [1, 0]]]]]]
# fmt: off
PAIRS=((10, 18), (17, 9), (22, 12), (16, 23), (20, 8), (21, 7), (26, 11), (30, 13), (15, 31),
 (34, 25), (29, 35), (32, 5), (27, 38), (39, 14), (46, 42), (50, 37), (54, 41), (45, 55),
 (58, 48), (52, 59), (56, 4), (57, 3), (43, 62), (63, 47), (51, 66), (67, 61), (74, 70),
 (78, 64), (82, 68), (72, 83), (80, 6), (86, 77), (81, 87), (84, 2), (71, 90), (91, 75),
 (79, 94), (95, 88), (102, 98), (33, 96), (100, 24), (106, 93), (110, 97), (101, 111),
 (0, 104), (108, 76), (99, 114), (115, 103), (118, 49), (116, 36), (107, 122), (123, 113),
 (130, 126), (85, 135), (132, 120), (138, 124), (128, 139), (136, 92), (142, 65), (117, 140),
 (127, 146), (147, 131), (150, 105), (109, 151), (148, 144), (158, 154), (137, 152),
 (156, 112), (163, 89), (164, 160), (170, 121), (174, 125), (129, 175), (155, 168), (172, 159),
 (53, 153), (171, 182), (183, 145), (190, 186), (157, 192), (194, 180), (198, 184), (188, 199),
 (196, 119), (73, 193), (187, 202), (206, 69), (197, 207), (204, 208), (195, 210), (211, 200),
 (218, 214), (222, 212), (216, 223), (221, 167), (179, 227), (224, 209), (226, 230),
 (231, 178), (234, 213), (205, 228), (215, 238), (246, 242), (250, 241), (245, 251),
 (248, 176), (254, 237), (258, 229), (233, 260), (274, 270), (262, 268), (272, 252),
 (267, 278), (283, 261), (286, 265), (284, 288), (294, 290), (292, 276), (302, 289),
 (307, 297), (310, 304), (298, 308), (311, 314), (319, 320))
# fmt: on


def historical(root):
    sys.path.insert(0, str(LAB / "Lineage"))
    sys.argv[1:] = [root]
    from survey import Watch, term

    return Watch(term(TERM))


def verify(short=True, old=None):
    g = Net(TERM)
    assert g.nid == 20
    keys = {i: i for i, (tag, _, _) in g.nodes.items() if tag == "N"}
    pool = {}
    birth = {}
    count = len(PAIRS) if short else 297
    for z in range(1, count + 1):
        if short:
            pair = PAIRS[z - 1]
            g.todo.remove(pair)
            g.todo.appendleft(pair)
        i, j = g.todo[0]
        a, oi, w1 = g.nodes[i]
        b, oj, w2 = g.nodes[j]
        k, h = keys.get(i), keys.get(j)
        start = g.nid
        if a + b == "PN":
            w = g.mate[i, 0][1]
            p, q = g.ev(w, g.ev(w1)), g.ev(w2)
            assert ((k == h) != (p == q)) == (z == count)
            if p != q:
                high, low = (k, h) if p > q else (h, k)
                for slot in (0, 1):
                    u = pool.setdefault((high, low, slot), -1 - len(pool))
                    birth.setdefault(u, (z, i, j, k, h, p, q))
                    keys[start + slot + (0 if p > q else 2)] = u
                    keys[start + slot + (2 if p > q else 0)] = high
            if z == count:
                assert oi == oj == 12
                assert g.ev(w1) == Fraction(1681, 512)
                assert p == q == Fraction(436369, 131072)
                assert (i, j, k, h) == (
                    (319, 320, -23, -21) if short else (570, 635, -39, -37)
                )
                print("step", z, "pair", i, j, "origin", oi, "keys", k, h)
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
            assert old.pool == pool and old.count["key_error"] == int(z == count)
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
    H = C(9, 12, 0)
    a = C(7, C(9, 12, 1), 0)
    b, c = C(5, a, 0), C(5, a, 1)
    d = C(C(3, c, 0), C(3, c, 1), 0)
    L, T = C(b, d, 0), C(b, d, 1)
    left = C(C(H, L, 0), C(H, T, 0), 0)
    right = C(H, C(L, T, 0), 0)
    assert (left, right) == (k, h)
    print("H L T", H, L, T, "left right", left, right)
    for u in [H, L, T, C(L, T, 0), C(H, L, 0), C(H, T, 0), left, right]:
        print(u, *birth[u])
    print("Fraction", dict(g.rules))
    if old:
        print("Sprint 16", dict(old.count))


if __name__ == "__main__":
    assert __debug__
    for short in (True, False):
        verify(short, historical(sys.argv[1]) if len(sys.argv) > 1 else None)
