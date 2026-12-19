"""Exact checks of the two examples and of optional Rust traces."""
from ast import literal_eval
from collections import Counter
from fractions import Fraction
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "BetaGeneral"))
from general import Net

I = [0]
D = [[0, 0]]
C = [[[[0, I]], [1]]]


class Alternate(Net):
    """Mode 0 uses the native rule, mode 1 always lifts, mode 2 also twists."""

    def __init__(self, t, mode):
        self.variant = mode
        super().__init__(t)
        self.c = self.cat(self.cat(self.cat(-1, self.make("lift", -1)), 1), 1)

    def make(self, op, *args):
        if self.variant and op == "bridge":
            v = self.cat(super().make("lift", args[0]), 1)
            if self.variant == 2:
                # step() increments the counter only after the bridge is built.
                v = self.cat(v, self.c if sum(self.rules.values()) % 2 else -self.c)
            return v
        return super().make(op, *args)

    def observe(self):
        i, j = self.todo[0]
        a, _, p = self.nodes[i]
        b, _, q = self.nodes[j]
        w = self.mate[i, 0][1]
        if a + b == "PN":
            return 0, self.ev(w, self.ev(p)), self.ev(q)
        if a + b == "LA":
            return 1, self.ev(w), 1
        if a + b == "PA":
            return 2, self.ev(w, self.ev(p)), 1


def witness():
    for f, mode, value, step, length in [
        (I, 0, Fraction(5, 4), 8, 10),
        (C, 0, Fraction(11, 8), 12, 14),
        (I, 1, Fraction(3, 2), 8, 10),
    ]:
        g = Alternate([[[D], I], [f, I]], mode)
        seen = []
        while g.todo:
            row = g.observe()
            if row and row[0] == 0:
                seen.append((sum(g.rules.values()) + 1, *row[1:]))
            g.step()
        assert seen == [(step, value, value)] and g.counts() == (length, 1, 0)
        print(f"mode={mode} F={'I' if f == I else 'Fc'} step={step} p=q={value} length={length}")


def audit(mode, term, pairs, tests, stats):
    # Rust emits the fan group at a single APP in increasing de Bruijn order.
    g = Alternate(term, mode)
    fans = {i for i, (k, *_) in g.nodes.items() if k == "N"}
    rename = {}
    for start in fans:
        if start - 1 in fans:
            continue
        ids = [start]
        while ids[-1] + 1 in fans:
            ids.append(ids[-1] + 1)
        rename.update(zip(ids, sorted(ids, key=lambda i: g.ev(g.nodes[i][2]))))
    obs = []
    for z, (i, j) in enumerate(pairs, 1):
        pair = rename.get(i, i), rename.get(j, j)
        g.todo.remove(pair)
        g.todo.appendleft(pair)
        row = g.observe()
        if row:
            k, p, q = row
            obs.append((z, k, p * (1 << 92), q * (1 << 92)))
            stats[["PN", "beta", "PA"][k]] += 1
        g.step()
    assert obs == tests, (mode, term, pairs, obs, tests)
    stats["steps"] += len(pairs)
    stats["runs"] += 1
    g.ev.cache_clear()
    g.ab.cache_clear()


if __name__ == "__main__":
    assert __debug__
    witness()
    if len(sys.argv) > 1:
        stats = Counter()
        proc = subprocess.Popen([*sys.argv[1:], "audit"], stdout=subprocess.PIPE, text=True)
        for row in proc.stdout:
            if row.startswith("Stats"):
                print(row.strip())
            else:
                audit(*map(literal_eval, row.split("\t")), stats)
        assert proc.wait() == 0 and stats["runs"] == 3 * int(sys.argv[3])
        print(dict(stats))
