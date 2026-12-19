"""A reachable failure of bottom-up reverse LD normalization.

The free-group key works throughout this prefix. No key controls reduction.
"""
from fractions import Fraction
from functools import lru_cache
from growth import Free, Net

TERM = [[[0,[0,0]]],[[[[[[[1,[1,0]]]],[[[2,0],[1,0]]]],1]]]]


def count(t):
    return 1 if isinstance(t, int) else 1 + sum(map(count, t))


def redex(h, l):
    return (isinstance(h, tuple) and isinstance(l, tuple)
            and h[0] == l[0] and h[2] == l[2])


@lru_cache(None)
def op(h, l, j):
    """Both inputs have already been normalized."""
    if redex(h, l):
        return op(h[0], op(h[1], l[1], j), h[2])
    return h, l, j


def normal(t):
    return isinstance(t, int) or (
        not redex(t[0], t[1]) and normal(t[0]) and normal(t[1])
    )


def decompose(x, y):
    # F(t) = A ▷_1 (B ▷_0 (M ▷_1 t)).
    A = x[0][0]
    B = x[0][1][0]
    M = x[0][1][1][0]
    u, v, j = x[0][1][1][1]
    w = x[1][1]
    assert j == 1

    def F(t):
        return A, (B, (M, t, 1), 0), 1

    assert x == (F((u, v, 1)), (F(u), w, 1), 1)
    assert y == (F(u), (F(v), w, 1), 1)
    assert x != y and normal(x) and normal(y)
    # Expanding F(u ▷_1 v) through the three layers gives F(u) ▷_1 F(v).
    assert op(op(F(u), F(v), 1), (F(u), w, 1), 1) == x
    assert op(F(u), op(F(v), w, 1), 1) == y
    print('normal form sizes', count(x), count(y))


def verify():
    assert count(TERM) == 27
    net = Net(TERM)
    g = Free()
    keys = {i:(i, (i, 0)) for i, (tag, *_) in net.nodes.items() if tag == 'N'}
    for step in range(1, 740):
        i, j = net.todo[0]
        a, _, u = net.nodes[i]
        b, _, v = net.nodes[j]
        x, y = keys.pop(i, None), keys.pop(j, None)
        start = net.nid
        if a+b == 'PN':
            p, q = net.ev(net.mate[i,0][1], net.ev(u)), net.ev(v)
            assert g.equal(x[1], y[1]) == (p == q)
            assert ((x[0] == y[0]) != (p == q)) == (step == 739)
            if step == 739:
                assert (i, j) == (1853, 1895)
                assert p == q == Fraction(49155, 16384)
                assert x[1][0] == y[1][0]
                word = g.unpack(x[1][1])
                assert word == g.unpack(y[1][1]) and len(word) == 46
                print('step', step, 'pair', (i,j), 'point', p)
                print('origin', x[1][0], 'word', word)
                decompose(x[0], y[0])
            if p != q:
                h, l = (x,y) if p > q else (y,x)
                for s in (0,1):
                    k = (op(h[0],l[0],s), g.action(h[1],l[1],s))
                    keys[start+s+(0 if p > q else 2)] = k
                    keys[start+s+(2 if p > q else 0)] = h
        result = net.step()
        if a+b != 'PN':
            for k in range(start, net.nid):
                if net.nodes[k][0] in 'PN':
                    keys[k] = x or y
    assert result[2] == 'dup_ann'
    print('steps, ANN, COMM', net.counts())


if __name__ == '__main__':
    assert __debug__
    verify()
