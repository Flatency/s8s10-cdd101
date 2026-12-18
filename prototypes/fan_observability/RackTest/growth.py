"""Exact FIFO replay of Omega and the six-event recurrence in Growth.md."""
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "BetaGeneral"))
from general import Net
from free import Free

D = [[0, 0]]
OMEGA = [D, D]


def check_state(g, n, keys, high, low):
    """The complete pre-COMM graph, with main ports numbered 0."""
    d = 12 * (n - 1)
    a, b = (0, 3) if n == 1 else (d + 4, d + 5)
    l0, l1, p, r = d + 8, d + 9, d + 10, d + 11
    m = 4 if n == 1 else d + 1
    expected = {a: 'A', b: 'A', l0: 'L', l1: 'L', p: 'P', r: 'N', m: 'N', 7: 'K'}
    assert {i: t for i, (t, _, _) in g.nodes.items()} == expected
    assert list(g.todo) == [(p, m), (l0, a)]
    assert keys == {p: high, r: high, m: low}
    w = g.mate[a, 2][1]
    assert g.ev(w) == Fraction(1, 2**n)
    for i in (p, r):
        assert g.ev(g.nodes[i][2]) == 1 + Fraction(1, 2**n)
    assert g.ev(g.nodes[m][2]) == 1
    assert g.mate[p, 0] == ((m, 0), 0)
    assert g.mate[r, 0] == ((b, 2), 0)
    assert g.mate[a, 2] == ((7, 0), w)
    assert g.mate[7, 1] == ((-1, 0), 0)
    for i, l in enumerate((l0, l1)):
        dest, u = g.mate[l, 0]
        assert dest == (a, i)
        left, right = -u, w
        while left != right:
            kind, t, left = g.words[left]
            tag, s, right = g.words[right]
            assert tag == kind == 'cat' and s == t and min(left, right) > 0
        assert g.mate[l, 1] == ((p, i + 1), 0)
        assert g.mate[l, 2] == ((r, i + 1), 0)
        assert g.mate[m, i + 1] == ((b, i), 0)


def verify(rounds):
    g = Net(OMEGA)
    f = Free()
    keys = {1: (1, 0), 4: (4, 0)}
    high, low = keys[1], keys[4]
    assert g.step()[2] == 'beta'
    assert g.step()[2] == 'dup_lam'
    keys[10] = keys[11] = keys.pop(1)
    for n in range(1, rounds + 1):
        check_state(g, n, keys, high, low)
        for rule in ('dup_comm', 'beta', 'dup_app', 'dup_lam', 'dup_ann', 'dup_ann'):
            i, j = g.todo[0]
            x, y = keys.pop(i, None), keys.pop(j, None)
            start = g.nid
            if rule == 'dup_comm':
                assert (x, y) == (high, low)
                assert not f.equal(x, y)
                high, low = [f.action(x, y, s) for s in (0, 1)]
                keys[start], keys[start + 1] = high, low
                keys[start + 2] = keys[start + 3] = x
                size = 2**(n + 1) - n - 2
                assert high[0] == low[0] == 4
                assert f.length[abs(high[1])] == f.length[abs(low[1])] == size
                diff = f.times(-high[1], low[1])
                assert f.length[abs(diff)] == 2**(n + 1) - 2
                if n <= 10:
                    for key in (high, low):
                        word = f.unpack(key[1])
                        assert len(word) == size
                        assert all(a != -b for a, b in zip(word, word[1:]))
                if n in {1, 2, 3, 10, 20, 40, 80, rounds}:
                    print('round', n, 'COMM step', 6*n - 3, 'letters per word', size)
            elif rule == 'dup_ann':
                assert x == y and x is not None
            elif rule in ('dup_lam', 'dup_app'):
                keys[start + 2] = keys[start + 3] = x or y
            result = g.step()
            assert result[2] == rule
            if rule == 'beta':
                assert result[-1] is False
    check_state(g, rounds + 1, keys, high, low)
    print('steps, ANN, COMM', g.counts(), 'shared nodes', len(f.tree) - 1)


if __name__ == '__main__':
    assert __debug__
    verify(int(sys.argv[1]) if len(sys.argv) > 1 else 80)
