"""Online two-ended, order-preserving peak elimination. No template inputs."""

from collections import Counter
from functools import cache
from fractions import Fraction


# Positive tokens are inverse bridges. 1 = X^-1 and J is addition by 1.
# IDs are interned locally, with even numbers reserved for nontrivial bridges.
J = 3


def inv(w):
    return tuple(-x for x in reversed(w))


def free(w):
    s = []
    for x in w:
        if s and s[-1] == -x:
            s.pop()
        else:
            s.append(x)
    return tuple(s)


class Solver:
    def __init__(self, words):
        self.words = words
        self.Z = {1: ()}
        self.low = {1: True}
        self.length = {1: 1}
        self.data = {0: (), 1: (-1,)}
        self.work = Counter()
        self.jump = cache(self._jump)
        self.longest = 0
        self.bits = 0
        self.fallback = []

    def expand(self, w):
        # colors.Net always emits lift as the second child of cat(Y,lift).
        # Treat that *whole* fan update as u J. Never use J in a wire.
        while len(self.data) <= abs(w):
            i = len(self.data)
            k, *args = self.words[i]
            if k == "raise0":
                v = (1,) * args[0]
            elif k == "cat":
                a, b = args
                if b > 0 and self.words[b][0] == "lift":
                    assert a == -1
                    v = self.get(self.words[b][1]) + (J,)
                else:
                    v = free(self.get(a) + self.get(b))
            elif k == "bridge":
                z = self.get(args[0])
                assert J not in z and -J not in z
                tag = 2 * i
                self.Z[tag] = z
                self.low[tag] = args[1]
                d = self.mass(z)
                self.length[tag] = 1 if not args[1] else None if d is None else 1 + d
                v = (-tag,) if z else (-1,)
            elif k == "lift":
                v = None
            else:
                raise ValueError(k)
            self.data[i] = v
            self.work["flat"] += len(v) if v else 0
        return self.get(w)

    def get(self, w):
        v = self.data[abs(w)]
        assert v is not None
        return v if w >= 0 else inv(v)

    def mass(self, w):
        # First direct bridges, then inverse bridges. No hypothesis about
        # signs of arbitrary mixed words or about exact point size.
        d = 0
        up = False
        for x in w:
            a = self.length.get(abs(x))
            if a is None or up and x < 0:
                return None
            up |= x > 0
            d += a if x < 0 else -a
        return d

    def _jump(self, q):
        # J q = p r on [1,infty), p a high word and r a suffix of q.
        self.work["jumps"] += 1
        self.work["jump_input"] += len(q)
        if len(q) == 1:
            z = self.Z[-q[0]]
            return (z, ()) if not z or min(z) > 0 else ((1,), q)
        h = len(q) // 2
        p, r = self.jump(q[:h])
        b = r + q[h:]
        while p and b:
            if p[-1] == -b[0]:
                p = p[:-1]
                b = b[1:]
                continue
            if p[-1] != 1 or len(b) == len(q):
                break
            u, r = self.jump(b)
            if r == b:
                t = free(p[:-1] + self.Z[-b[0]])
                if t and min(t) < 0:
                    break
                p = t
                b = b[1:]
            else:
                p = p[:-1] + u
                b = r
        return p, b

    def highs(self, w):
        # Integer lower bound before each edge. Extend bridges by identity
        # below zero to make signed J a globally defined bijection.
        a = 1
        for x in w:
            yield a
            if x == J:
                a += 1
            elif x == -J:
                a -= 1
            elif a >= 1 and x == 1:
                a += 1
            elif a >= 2 and x == -1:
                a -= 1
            elif a >= 1 and x > 0:
                a = 1
            elif a > 0:
                a = 0

    def exact(self, w):
        # Total fallback for arbitrary words. Counts generator operations,
        # records max operand size. Not assumed to take constant time.
        x = Fraction(1)
        todo = list(reversed(w))
        while todo:
            a = todo.pop()
            self.work["atoms"] += 1
            if abs(a) == J:
                x += 1 if a > 0 else -1
            elif x > 0:
                if a == 1:
                    x = 2 * x if x <= 1 else x + 1
                elif a == -1:
                    x = x / 2 if x <= 2 else x - 1
                else:
                    z = self.Z[abs(a)]
                    if self.low[abs(a)]:
                        t = inv(z) + (1,) if a > 0 else (-1,) + z
                    elif a > 0:
                        x = 2 * x if x <= 1 else x + 1
                        t = () if x <= 1 else (-J,) + inv(z) + (J,)
                    else:
                        t = (-1,) if x <= 1 else (-J,) + z + (J, -1)
                    todo.extend(reversed(t))
            self.bits = max(
                self.bits, x.numerator.bit_length(), x.denominator.bit_length()
            )
        return (x > 1) - (x < 1)

    def compare(self, w, kind):
        w = free(w)
        while w:
            self.work["rounds"] += 1
            n = len(w)
            self.work["scanned"] += n
            self.longest = max(n, self.longest)
            if min(w) > 0:
                return 1
            if max(w) < 0:
                return -1
            if -J not in w and J in w and min(w[n - 1 - w[::-1].index(J) :]) > 0:
                return 1
            if J not in w and -J in w and max(w[: w.index(-J) + 1]) < 0:
                return -1
            d = self.mass(w)
            if d is not None:
                return (d < 0) - (d > 0)
            L = list(self.highs(w))
            R = list(self.highs(inv(w)))[::-1]
            best = None
            for i in range(n - 1):
                x, y = w[i], -w[i + 1]
                if x < 0 or y < 0:
                    continue
                both = (L[i] >= 1 or x == J) and (R[i + 1] >= 1 or y == J)
                left = x in (1, J) and L[i] >= 1
                right = y in (1, J) and R[i + 1] >= 1
                if both or left or right:
                    best = max(best or (-1, -1), (max(x, y), i))
            if best is None:
                self.fallback.append((kind, len(w)))
                return self.exact(w)
            i = best[1]
            for flip in (0, 1):
                if w[i] in (1, J) and L[i] >= 1:
                    k = i + 1
                    while k < n and w[k] < 0 and w[k] != -J:
                        k += 1
                    q = w[i + 1 : k]
                    if q:
                        p, r = self.jump(q)
                        if r != q:
                            w = free(w[:i] + p + r + w[k:])
                            if flip:
                                w = inv(w)
                            break
                i = n - i - 2
                L, R = R[::-1], L[::-1]
                w = inv(w)
            else:
                w = free(
                    w[:i]
                    + inv(self.Z.get(w[i], ()))
                    + self.Z.get(-w[i + 1], ())
                    + w[i + 2 :]
                )
        return 0

    def decide(self, wa, w, wb):
        return (
            self.compare(self.expand(wa) + self.expand(w) + self.expand(-wb), "fan")
            == 0
        )

    def beta(self, w):
        return self.compare(self.expand(w), "beta") <= 0
