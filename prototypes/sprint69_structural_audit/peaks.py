"""Replay the 69G2 prefixes with published terms. Python standard library only."""
from collections import Counter
from functools import cache
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "pspace_beta/BetaGeneral"))
from general import Net, colors


def cases():
    def load(path):
        return json.loads((ROOT / path).read_text(encoding="utf-8"))

    def items(x):
        if isinstance(x, list):
            for v in x:
                yield from items(v)
        if isinstance(x, dict):
            if x.get("term_db") and "name" in x:
                yield x
            for v in x.values():
                yield from items(v)

    h5 = load("sprint69_highway5_pieceslp/se_dpn_highway5_results.json")
    runs = load("sprint69_highway6_siege/highway6_siege_results.json")["verified_runs"]
    assert len(runs) == 90
    terms = {}
    for r in items([h5, runs]):
        term = json.loads(r["term_db"])
        assert terms.setdefault(r["name"], term) == term
    for index, r in enumerate(runs):
        if r["name"] in terms:
            yield index, r, terms[r["name"]]


def select(g, mode):
    def priority(pair):
        a, b = (g.nodes[i][0] for i in pair)
        if a == "+" or b == "-" or a+b == "HK":
            return 0
        if a+b == "LA":
            return 1
        if a == "H" or b == "K":
            return 2
        return {"PA": 3, "LN": 4}.get(a+b, 5)

    if mode == "se_dpn":
        pair = min(g.todo, key=priority)
    elif mode == "outer":
        pair = min(g.todo, key=min)
    else:
        assert mode in ("fifo", "lifo")
        pair = g.todo[-1 if mode == "lifo" else 0]
    g.todo.remove(pair)
    g.todo.appendleft(pair)
    return pair


def screen(p, q):
    # The first LN is the birth. Each record is (event, opposite birth, slot).
    if not q[0]:
        return "passive"
    if p[0][0][0] != q[0][0][0]:
        return "distinct"
    a, b = p[1], q[1]
    k = 0
    while k < min(len(a), len(b)) and a[k] == b[k]:
        k += 1
    slots = {(birth, r) for _, birth, r in a[k:]}
    if any((birth, 1-r) in slots for _, birth, r in b[k:]):
        return "unresolved"
    return "no-pair"


def evaluator(g):
    # Finite experiment: explicit binary stacks, None denotes failed transport.
    @cache
    def read(w, x):
        if x is None or w == 0:
            return x
        op, *args = g.words[abs(w)]
        if op == "cat":
            a, b = args if w > 0 else (-args[1], -args[0])
            return read(b, read(a, x))
        if op == "raise0":
            z = "0" * args[0]
            if w > 0:
                return z+x
            return x[len(z):] if x.startswith(z) else None
        if op == "X":
            if w < 0:
                return "0"+x
            return x[1:] if x.startswith("0") else None
        assert op == "bridge"
        main = args[0]
        if w < 0:
            y = read(-main, x)
            return "1"+x if y is None else "0"+y
        if not x:
            return None
        if x[0] == "0":
            return read(main, x[1:])
        return x[1:] if read(-main, x[1:]) is None else None

    def sign(p, w, q):
        # Try every marked high cut against the entire opposite history.
        def wins(left, mid, right):
            return any(read(-right[2], read(mid, read(a, ""))) is not None
                       for _, a in left[0])
        pos, neg = wins(p, w, q), wins(q, -w, p)
        assert not (pos and neg)
        return int(pos) - int(neg)
    return sign


def replay(term, mode, steps):
    g = Net(term)
    g.cat = lambda a, b: g.make("cat", a, b) if a and b else a or b
    sign = evaluator(g)
    states = {i: ((), (), 0) for i, (tag, *_) in g.nodes.items() if tag == "N"}
    log, observed = [], {}
    h = 0xcbf29ce484222325

    def move(x, word, mark=False, other=None, slot=None):
        cuts, records, full = x
        cuts = tuple((t, g.cat(v, word)) for t, v in cuts)
        if mark:
            cuts += ((step, 0),)
        if other and other[0] and cuts:
            records += ((step, other[0][0][0], slot),)
        return cuts, records, g.cat(full, word)

    for step in range(steps):
        i, j = select(g, mode)
        op = g.nodes[i][0]+g.nodes[j][0]
        m, w = g.nid, g.mate[i, 0][1]
        p, q = states.pop(i, None), states.pop(j, None)
        d = None
        if op == "PN":
            tag = screen(p, q)
            d = sign(p, w, q)
            if tag == "passive":
                assert d == 1
            elif tag == "no-pair":
                assert d == 0
            elif tag == "distinct":
                assert d != 0
            observed[step] = (tag, d)
            h = ((h ^ (d+2)) * 0x100000001b3) % 2**64
            if d:
                for r in (0, 1):
                    states[m+r] = move(q, -w, other=p, slot=r)
                    states[m+2+r] = move(p, w, other=q, slot=r)
        elif op == "LN":
            states[m+2] = states[m+3] = move(q, g.cat(-w, -1), mark=True)
        elif op == "PA":
            states[m+2] = states[m+3] = move(p, w)
        elif op == "HN":
            states[m] = q
        elif op == "PK":
            states[m+2] = p
        # Use the repository's topology engine. Roles force the computed
        # ANN/COMM wiring, and the beta bit is ignored by the stack evaluator.
        g.role[i], g.role[j] = "0", ("r" if d else "0")
        rule = colors.Net.step(g)[2]
        log.append((i, j, rule, d))
    return observed, log, f"{h:016x}"


def rational(term, mode, log):
    g = Net(term)
    try:
        for i, j, rule, d in log:
            assert select(g, mode) == (i, j)
            if d is not None:
                x = g.ev(g.mate[i, 0][1], g.ev(g.nodes[i][2]))
                y = g.ev(g.nodes[j][2])
                assert d == (x > y) - (x < y)
            assert g.step()[:3] == (i, j, rule)
    finally:
        g.ev.cache_clear()
        g.ab.cache_clear()


def main():
    totals, peaks, terms, classes = Counter(), Counter(), set(), Counter()
    print("row mode steps completedPN peak0 peakOps category sign hash")
    for index, r, t in cases():
        terms.add(json.dumps(t))
        obs, log, digest = replay(t, r["sched"], r["u"])
        classes.update(kind for kind, _ in obs.values())
        assert digest == r["pn_hash"], (index, digest, r["pn_hash"])
        assert sum(d != 0 for _, d in obs.values()) == r["comm"]
        extra = r["pn"] - len(obs)
        assert extra in (0, 1) and (not extra or r["timed_out"])
        pos = r["max_1q_step"]
        tag, d = obs[pos]
        peaks[tag] += 1
        totals.update(steps=len(log), PN=len(obs), COMM=r["comm"], extra=extra)
        print(index, r["sched"], len(log), len(obs), pos, r["max_1q_ops"], tag, d, digest, flush=True)
        if index == 84:
            rational(t, r["sched"], log)
    print("all PN", dict(classes))
    print("terms", len(terms), dict(totals), dict(peaks))
    assert len(terms) == 21 and peaks == {"passive": 23, "no-pair": 14}
    assert totals == {"steps": 25454, "PN": 10082, "COMM": 2898, "extra": 10}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    sys.setrecursionlimit(20000)
    main()
