"""Exact involution and generalized dihedral replays. Python 3.12, no packages."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import sys

LAB = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(LAB / 'BetaGeneral'))
from general import Net

D = [[0, 0]]
COUNTEREXAMPLE = [D, [[0, [0, [1]]]]]


def size(t):
    return 1 if isinstance(t, int) else 1 + sum(map(size, t))


def multiply(*parts):
    """Free product of order-two groups. Letters are original fan numbers."""
    result = []
    for part in parts:
        for v in part:
            if result and result[-1] == v:
                result.pop()
            else:
                result.append(v)
    return tuple(result)


def reflect(h, l):
    """Slot one. Slot zero is the identity."""
    return tuple(2 * a - b for a, b in zip(h, l))


def matrix(word):
    a, b, d, e = 1, 0, 0, 1
    for origin in word:
        c = 3 * origin
        a, b, d, e = a*c+b, a*(1-c*c)-b*c, d*c+e, d*(1-c*c)-e*c
    return a, b, d, e


def affine_image(word, initials):
    """Odd word acting as x -> 2a - x, with independent centers."""
    assert len(word) % 2 == 1
    coeff = Counter()
    for i, letter in enumerate(word):
        coeff[letter] += (-1) ** i
    return tuple(coeff[o] for o in initials)


def replay(term, limit):
    g = Net(term)
    origins = tuple(i for i, (tag, _, _) in g.nodes.items() if tag == 'N')
    state = {i: ((i,), tuple(int(i == j) for j in origins)) for i in origins}
    failures = []
    stats = Counter()
    for step in range(1, limit + 1):
        i, j = g.todo[0]
        a, o, u = g.nodes[i]
        b, r, v = g.nodes[j]
        left, right = state.pop(i, None), state.pop(j, None)
        start = g.nid
        if a + b == 'PN':
            p, q = g.ev(g.mate[i, 0][1], g.ev(u)), g.ev(v)
            x, y = left, right
            for (word, center), origin in ((x, o), (y, r)):
                assert word == word[::-1] and word[len(word) // 2] == origin
                assert center == affine_image(word, origins)
            assert (x[0] == y[0]) == (p == q), (step, i, j, p, q, x, y)
            assert (matrix(x[0]) == matrix(y[0])) == (p == q)
            if (x[1] == y[1]) != (p == q):
                failures.append((step, (i, j), (p, q), (o, r), origins, x, y))
            if p != q:
                high, low, offset = (x, y, 0) if p > q else (y, x, 2)
                state[start + offset] = low
                state[start + offset + 1] = (
                    multiply(high[0], low[0], high[0]),
                    reflect(high[1], low[1]),
                )
                for slot in range(2):
                    state[start + 2 - offset + slot] = high
                stats['COMM'] += 1
            else:
                stats['ANN'] += 1
        g.step()
        if a + b != 'PN':
            for k in range(start, g.nid):
                if g.nodes[k][0] in 'PN':
                    state[k] = left if left is not None else right
                    assert state[k] is not None
    g.ev.cache_clear()
    g.ab.cache_clear()
    return stats, failures


def example():
    assert size(COUNTEREXAMPLE) == 12
    stats, failures = replay(COUNTEREXAMPLE, 69)
    event, = failures
    step, pair, points, roots, origins, left, right = event
    assert (step, pair, points) == (69, (157, 151), (Fraction(19, 16), 1))
    assert roots == (6, 6) and origins == (1, 6, 8)
    assert left[1] == right[1] == (2, -1, 0)
    assert left[0] == (1, 6, 1)
    assert right[0] == (1, 8, 1, 6, 8, 1, 6, 1, 8, 6, 1, 8, 1)
    print('12 nodes, FIFO', step, stats)
    print('pair', pair, 'points', points, 'origins', origins)
    print('positive', left)
    print('negative', right)


direct = [[[0,[[0,[0,[1]]],0]]],[[[[[2,2],[1,0]]]]]]
sample = [[[[[[1,0],[0,1]]]],[[[[[2,[0,0]]],[0,[[1,[1]],1]]]]]],[[[[[2,0],[1,0]]]]]]
old_ld = [[[0,[0,0]]],[[[[[[[1,[1,0]]]],[[[2,0],[1,0]]]],1]]]]

def other_examples():
    r = [[[0,[0,1]]]]
    m0 = [D, [[0, [[1, [[0,1]]]]]]]
    m1 = [D, [[0, [[1, [[1,0]]]]]]]
    cases = [(direct, 297), (sample, 787), ([[D, r], D], 62),
             (m0, 51), (m1, 58), (old_ld, 739)]
    totals = Counter()
    for t, n in cases:
        stats, failures = replay(t, n)
        totals.update(stats)
        print(size(t), 'nodes, FIFO', n, stats,
              'dihedral collisions', [event[0] for event in failures])
    assert totals == Counter(ANN=391, COMM=588)
    print('six extra prefixes', totals)


if __name__ == '__main__':
    assert __debug__
    example()
    other_examples()
