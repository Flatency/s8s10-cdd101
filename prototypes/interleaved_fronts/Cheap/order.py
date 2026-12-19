"""Order only. Single threaded, no source template. Costs and invariants in README."""
import sys, random
from pathlib import Path
from collections import deque, Counter
LAB = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(LAB / name) for name in ("Relation", "BetaGeneral")]
sys.path.insert(0,str(LAB.parent/'alts1_finite_state'/'Main'))
import colors
from trees import Forest


class Budget(Exception):
    pass


class Probe:
    def __init__(self, words, limit=256, strict=False):
        self.words = words
        self.limit, self.strict = limit, strict
        self.refs = [0, 1]
        self.expr = [('id',), ('bridge', 0)]
        self.table = dict(zip(self.expr, self.refs))
        self.codes = {0:(0,0), 1:(0,1), -1:(1,0)}
        self.nodes = [(0,0)]  # point 1
        self.intern = {(0,0):0}
        self.out = {}
        self.known_high = {-1}
        self.pa_only = set()
        self.stats = Counter()
        self.forest = None

    def make(self, t):
        k = self.table.setdefault(t, len(self.expr))
        if k == len(self.expr):
            self.expr.append(t)
            if t[0] == 'cat':
                self.table['cat', -t[2], -t[1]] = -k
                a, b = self.codes.get(t[1], (None,None))
                c, d = self.codes.get(t[2], (None,None))
                if a is None or c is None:
                    return k
                code = a+max(0,c-b), d+max(0,b-c)
            else:
                code = (0,1) if t[0]=='bridge' else (0,0)
            if max(code) <= (k+10)**3:
                self.codes[k], self.codes[-k] = code, code[::-1]
        return k

    def get(self, k):
        while len(self.refs) <= abs(k):
            op, a, *args = self.words[len(self.refs)]
            if op == 'cat':
                r = self.cat(self.get(a), self.get(args[0]))
            elif op == 'raise0':
                r, f = 0, -1
                while a:
                    if a & 1:
                        r = self.cat(r, f)
                    a >>= 1
                    if a:
                        f = self.cat(f,f)
                self.known_high.add(r)
            elif op == 'bridge':
                assert args == [False]
                r = self.make(('bridge',self.get(a)))
            else:
                assert op == 'lift'
                r = self.make(('lift',self.get(a)))
            self.refs.append(r)
        return self.refs[k] if k>=0 else -self.refs[-k]

    def cat(self, a, b):
        if a == -b:
            return 0
        if not a or not b:
            return a or b
        return self.make(('cat',a,b))

    def point(self, s, t):
        if -s > (len(self.expr)+10)**3:
            raise Budget
        k = self.intern.setdefault((s,t),len(self.nodes))
        if k == len(self.nodes):
            self.nodes.append((s,t))
        return k

    def tick(self):
        self.stats['work'] += 1
        if self.stats['work'] > self.stop:
            raise Budget

    def act(self, w, x):
        self.tick()
        if not w:
            return x
        if (w,x) in self.out:
            self.stats['hit'] += 1
            return self.out[w,x]
        y = self.run(w,x)
        self.out[w,x] = y
        self.out[-w,y] = x
        return y

    def run(self, w, x):
        s, t = self.nodes[x]
        if w in self.codes:
            a, b = self.codes[w]
            if s < -a or (s == -a and not t):
                self.stats['low'] += 1
                return self.point(s+a-b,t)
        op, *p = self.expr[abs(w)]
        if op == 'cat':
            a, b = p
            if w < 0:
                a, b = -b,-a
            return self.act(b,self.act(a,x))
        u, = p
        if op == 'lift':
            if s <= 0:
                return x
            f, z = t
            return self.point(1,(self.cat(f,u if w>0 else -u),z))
        if w < 0:
            # The low certificate of a single inverse bridge always exists.
            assert s >= 0 or (s == -1 and t)
            return self.point(1,(-u,x if s>=0 else t))
        assert s == 1
        f, z = t
        y = z if f == -u else self.act(u,self.act(f,z))
        return y if self.nodes[y][0] >= 0 else self.point(-1,y)

    def compare(self, x, y):
        while x != y:
            self.tick()
            i, x = self.nodes[x]
            j, y = self.nodes[y]
            if i != j:
                return (i>j)-(i<j)
            if i == 1:
                if x[0] == y[0]:
                    x, y = x[1], y[1]
                else:
                    x, y = self.act(*x), self.act(*y)
            elif not x or not y:
                return (x>0)-(y>0)  # zero numerator tail vs a positive one
        return 0

    def mark(self, addr, pa):
        r = self.get(addr)
        assert r
        if pa and r not in self.known_high:
            self.pa_only.add(r)
        if not pa:
            self.pa_only.discard(r)
        self.known_high.add(r)

    def order(self, a, w, b):
        u, v, z = self.get(a), self.get(w), self.get(b)
        p = self.cat(u,v)
        if p == z or self.cat(z,-v) == u:
            self.stats['same'] += 1
            return 0
        if (p in self.known_high and not z) or (not p and z in self.known_high):
            self.stats['high'] += 1
            if (p or z) in self.pa_only:
                self.stats['pa_high'] += 1
            return 1 if p else -1
        self.stop = self.stats['work'] + self.limit
        try:
            value = self.compare(self.act(v,self.act(u,0)),self.act(z,0))
            self.stats['probe'] += 1
            return value
        except (Budget, RecursionError):
            self.stats['extra'] += 1
            if self.strict:
                raise
            if self.forest is None:
                self.forest = Forest(self.words)
            return self.forest.fan(a,w,b)


class Machine(colors.Net):
    def __init__(self, t, mode='fifo', seed=42, limit=256, strict=False):
        self.mode = mode
        self.rand = random.Random(seed)
        self.todo = deque() if mode=='fifo' else []
        self.nodes, self.nid, self.mate = {}, 0, {}
        self.keep, self.words = True, [('id',),('X',)]
        self.rules = Counter()
        self.compile(t)
        self.role = dict.fromkeys(self.nodes,'0')
        self.positive = 0
        self.s = Probe(self.words,limit,strict)

    def step(self):
        mode = self.mode
        if mode == 'random':
            k = self.rand.randrange(len(self.todo))
            self.todo[k], self.todo[-1] = self.todo[-1], self.todo[k]
            self.mode = 'lifo'
        i,j = self.todo[0 if mode=='fifo' else -1]
        a,_,u = self.nodes[i]
        b,_,v = self.nodes[j]
        self.role[i] = self.role[j] = '0'
        answer = None
        if a+b == 'PN':
            answer = self.s.order(u,self.mate[i,0][1],v)
            if answer:
                self.role[j] = 'r'
        start = self.nid
        _,_,rule,*_ = super().step()
        if a+b in ('LN','PA'):
            self.s.mark(self.nodes[start+2][2],a+b=='PA')
        self.mode = mode
        return i,j,rule,answer
