"""Use colors.Net for its compiler and wiring. No role information supplied."""

from peak import Solver
from collections import Counter, deque
from pathlib import Path
import random, sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "Main"))
import colors


class Online(colors.Net):
    def __init__(self, t, mode="fifo", seed=42, check=False):
        self.mode = mode
        self.rand = random.Random(seed)
        self.todo = deque() if mode == "fifo" else []
        self.nodes = {}
        self.nid = 0
        self.mate = {}
        self.keep = True
        self.words = [("id",), ("X",)]
        self.rules = Counter()
        self.compile(t)
        self.role = dict.fromkeys(self.nodes, "0")
        self.positive = 0
        self.s = Solver(self.words)
        self.check = check

    def step(self):
        mode = self.mode
        if mode == "random":
            k = self.rand.randrange(len(self.todo))
            self.todo[k], self.todo[-1] = self.todo[-1], self.todo[k]
            self.mode = "lifo"
        i, j = self.todo[0 if mode == "fifo" else -1]
        a, _, u = self.nodes[i]
        b, _, v = self.nodes[j]
        _, w = self.mate[i, 0]
        # Encode the already computed result for the existing step() API.
        self.role[i] = self.role[j] = "0"
        if a + b == "PN":
            ann = self.s.decide(u, w, v)
            if self.check:
                r = self.s.exact(
                    self.s.expand(u) + self.s.expand(w) + self.s.expand(-v)
                )
                assert ann == (r == 0)
            self.role[j] = "0" if ann else "r"
        if a + b == "LA":
            bit = self.s.beta(w)
            if self.check:
                assert bit == (self.s.exact(self.s.expand(w)) <= 0)
            self.role[j] = "1" if bit else "0"
        t = super().step()
        self.mode = mode
        return t


def alts(m, mode="fifo", plan=None):
    g = Online(colors.source(m, plan), mode)
    ref = colors.Net(m, mode, keep=True, plan=plan)
    while g.todo:
        a = g.step()
        b = ref.step()
        assert a == b, (m, a, b)
    assert not ref.todo and g.nodes == ref.nodes and g.words == ref.words
    s = g.s
    print(
        m,
        mode,
        sum(g.rules.values()),
        s.longest,
        *(s.work[k] for k in ["flat", "rounds", "scanned", "jumps", "atoms"]),
        s.bits,
        Counter(k for k, _ in s.fallback),
        flush=True
    )


if __name__ == "__main__":
    for m in map(int, sys.argv[1:]):
        for mode in ["fifo", "lifo", "random"]:
            alts(m, mode)


def random_check(long=False):
    rng = random.Random(1234 if long else 1218)

    def term(n, h):
        if n < 2:
            return rng.randrange(h)
        if n == 2 or rng.randrange(4) == 0:
            return [term(n - 1, h + 1)]
        k = rng.randrange(1, n - 1)
        return [term(k, h), term(n - k - 1, h)]

    counts = Counter()
    example = None
    for i in range(5000 if long else 2000):
        t = [term(rng.randrange(8, 50) if long else rng.randrange(6, 28), 1)]
        for _ in range(rng.randrange(3)):
            t = [t, [term(rng.randrange(6, 14), 1)]]
        g = Online(t, ["fifo", "lifo", "random"][i % 3], check=not long)
        for k in range(120 if long else 60):
            if not g.todo:
                break
            before = len(g.s.fallback)
            a = g.step()
            counts["steps"] += 1
            if a[2] in ["beta", "dup_ann", "dup_comm"]:
                counts[a[2]] += 1
            if len(g.s.fallback) > before and g.s.fallback[-1][0] == "fan":
                e = (len(str(t)), str(t), g.mode, k + 1, a[2])
                if example is None or e < example:
                    example = e
        for kind, n in g.s.fallback:
            counts[kind + "_fallback"] += 1
    print(counts, example, flush=True)


def witness():
    t = [[[[0, [1]], [1]]], [[[1], [0, 0]]]]
    g = Online(t, "lifo", check=True)
    for _ in range(17):
        g.step()
    i, j = g.todo[-1]
    a, _, u = g.nodes[i]
    b, _, v = g.nodes[j]
    _, w = g.mate[i, 0]
    assert g.step() == (60, 39, "dup_comm", 0, 14, 14, None)
    assert g.s.expand(u) == (-18, 3, -1, -1, 3)
    assert g.s.Z[18] == (1,) and v == w == 0
    print("witness OK")


if __name__ == "__main__" and len(sys.argv) == 1:
    witness()
    random_check()
    random_check(True)
