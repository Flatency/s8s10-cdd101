"""TQBF -> signed straight-line program -> closed UTLC and a legal schedule.

Prefix is a string of A or E from outer to inner.  In the matrix, 0 means
the innermost bound variable. Use ('!', x), ('&', x, y), ('|', x, y).
No formula truth value or wire evaluator is used by compile_case or schedule.
"""
from pathlib import Path
from collections import Counter, deque
import heapq
import sys

LAB = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(LAB.parent / 'alts1_finite_state' / 'Main'))
import colors


class Program:
    """Signed register indices, with 1 = c and 2 = c_1."""
    def __init__(self):
        self.ops = [None, 0, 1]
        self.memo = {}

    def mul(self, a, *rest):
        for b in rest:
            k = a,b
            if k not in self.memo:
                self.memo[k] = len(self.ops)
                self.ops.append(k)
            a = self.memo[k]
        return a

    def conj(self, a, b):
        return self.mul(-b, a, b)

    def layered(self, output):
        """Prune dead registers. Expand both signs only as needed. Pad edges."""
        live = {output}
        def ins(i):
            v = self.ops[abs(i)]
            if type(v) is int:
                return ('gen', i)
            a,b = v
            return ('mul', a,b) if i>0 else ('mul',-b,-a)
        for i in reversed(range(3,len(self.ops))):
            for k in (i,-i):
                if k in live:
                    live.update(ins(k)[1:])
        gates, depth, reg, pad = [], [], {}, {}
        def add(v,d):
            gates.append(v)
            depth.append(d)
            return len(gates)-1
        def extend(i,d):
            while depth[i] < d:
                if i not in pad:
                    pad[i] = add(('pass',i),depth[i]+1)
                i = pad[i]
            return i
        for i in sorted(live,key=lambda x:(abs(x),x)):
            v = ins(i)
            if v[0]=='gen':
                reg[i] = add(v,0)
            else:
                a,b = reg[v[1]],reg[v[2]]
                d = max(depth[a],depth[b])
                reg[i] = add(('mul',extend(a,d),extend(b,d)),d+1)
        assert reg[output]==len(gates)-1
        return gates, depth[-1]


def qbf(prefix, matrix, strict=False):
    """Section 3 of README. Circuit construction never expands the 2^n positions."""
    assert set(prefix) <= {'A','E'}
    n = len(prefix)
    p = Program()
    m, conj = p.mul, p.conj
    c,c1 = 1,2
    c2 = conj(c1,c)
    c3 = conj(c2,c)
    b = m(c1,c1,-c2,-c1)
    d = m(c1,c2,c2,-c3,-c2,-c1)
    e = conj(d,b)
    G = m(conj(e,b),-e)
    powers = [c]
    for _ in range(n):
        powers.append(m(powers[-1],powers[-1]))
    def repeat(u,start,end):
        for k in range(start,end):
            u = m(u,conj(u,powers[k]))
        return u
    B,D,T = (repeat(a,0,n) for a in (b,d,G))
    variables = [repeat(conj(repeat(G,0,i),powers[i]),i+1,n) for i in range(n)]
    def negate(u):
        return m(-u,T)
    def conjunction(u,v):
        a = conj(u,D)
        z = conj(v,m(-B,D))
        return m(-a,-z,a,z)
    def disjunction(u,v):
        return negate(conjunction(negate(u),negate(v)))
    todo = [(matrix,False)]
    stack = []
    while todo:
        t,done = todo.pop()
        if type(t) is int:
            assert 0 <= t < n
            stack.append(variables[t])
        elif type(t) is bool:
            stack.append(T if t else m(-T,T))
        elif not done:
            assert (t[0],len(t)) in {('!',2),('&',3),('|',3)}
            todo.append((t,True))
            todo.extend((a,False) for a in reversed(t[1:]))
        elif t[0]=='!':
            stack.append(negate(stack.pop()))
        else:
            y,x = stack.pop(),stack.pop()
            stack.append((conjunction if t[0]=='&' else disjunction)(x,y))
    u, = stack
    for i,q in enumerate(reversed(prefix)):
        u = (conjunction if q=='A' else disjunction)(u,conj(u,-powers[i]))
    h = m(c1,c2,c3,-c1,-c1,-c)
    out = negate(u)
    if strict:
        # On cell zero, turn id/G into G^{-1}/G. All factors have
        # compact support in the interior of the unit interval.
        out = m(out,out,-G)
    return p, conj(out,h)


def source(gates,depth):
    """Make fresh roles for each syntactic APP, in colors.Net.compile postorder."""
    roles = {}
    def app(f,x,role=True):
        t = [f,x]
        roles[id(t)] = role
        return t
    def identity():
        return [0]
    def wrap(t,n):
        for _ in range(n):
            t = app([t],identity())
        return t
    def base(n):
        t = [app([app(0,identity(),False)],[1])]
        for _ in range(n):
            t = [app(t,0)]
        return t
    def compose(f,g):
        return [app(g,app(f,0))]
    def inverse(f):
        s = [app(0,identity(),False)]
        return [app(wrap(s,1),app(app(f,[[1]]),0))]
    def generator(k):
        i = abs(k)-1
        assert i in (0,1)
        if k>0:
            return base(5+i)
        expansion = inverse(compose(base(0),base(0)))
        return compose(inverse(base(3+i)),expansion)
    a = depth+7
    s = [app(0,identity(),'test')]
    body = app(wrap(s,a-1),app(0,wrap(identity(),a),False))
    for i in reversed(range(len(gates))):
        tag,*args = gates[i]
        if tag=='gen':
            t = generator(args[0])
        else:
            t = 0
            assert (tag,len(args)) in {('pass',1),('mul',2)}
            for j in args:
                assert 0 <= j < i
                t = app(i-j,t,False)
            t = [t]
        body = app([body],t,('let',i))
    order = []
    stack = [(body,False)]
    while stack:
        t,done = stack.pop()
        if type(t) is int:
            continue
        if done:
            if len(t)==2:
                order.append(roles[id(t)])
        else:
            stack.append((t,True))
            stack.extend((v,False) for v in reversed(t))
    assert len(order)==len(roles)
    return body,order


def compile_case(prefix,matrix,strict=False):
    p,o = qbf(prefix,matrix,strict)
    gates,depth = p.layered(o)
    return source(gates,depth)


class ScheduleNet(colors.Net):
    """Graph rewrites only. A placeholder bit at the last query is unnecessary."""
    def __init__(self,t):
        self.mode = 'fifo'
        self.todo = deque()
        self.nodes, self.mate = {}, {}
        self.nid = 0
        self.keep = False
        self.rules = Counter()
        self.compile(t)
        self.role = dict.fromkeys(self.nodes,'0')
        self.positive = 0


def schedule(t,order,net_class=ScheduleNet):
    """Yield (net before event, active pair, predicted bit or 'test').

    ScheduleNet never evaluates addresses, and stops before the test.
    A checking net may independently replay the test through termination.
    """
    g = net_class(t)
    apps = {i:role for i,role in zip(
        (i for i,(a,_,_) in g.nodes.items() if a=='A'), order,strict=True)}
    pending = []
    let_index = 0
    while pending or g.todo:
        while g.todo:
            i,j = g.todo.popleft()
            rule = g.nodes[i][0]+g.nodes[j][0]
            kind = apps[j] if rule=='LA' else None
            rank = (4,0) if rule in ('LK','HK') else (3,0) if kind=='test' else (
                (2,kind[1]) if type(kind) is tuple else (1,0) if rule=='LA' else (0,0))
            heapq.heappush(pending,(rank,j,i))
        _,j,i = heapq.heappop(pending)
        rule = g.nodes[i][0]+g.nodes[j][0]
        kind = apps[j] if rule=='LA' else None
        if type(kind) is tuple:
            assert kind==('let',let_index)
            let_index += 1
            kind = True
        if kind=='test':
            assert not pending
        g.todo.append((i,j))
        yield g,(i,j),kind
        if net_class is ScheduleNet:
            if kind=='test':
                return
            old = colors.ann,colors.branch
            colors.ann = lambda a,b: True
            colors.branch = lambda a,b: kind
            try:
                g.step()
            finally:
                colors.ann,colors.branch = old
        else:
            result = g.step()
            assert result[2]!='dup_comm'
            if rule=='LA' and kind!='test':
                assert result[-1]==kind,(i,j,kind,result)


if __name__=='__main__':
    term,roles = compile_case('AE',('|',('&',0,1),('&',('!',0),('!',1))))
    for k,(network,pair,role) in enumerate(schedule(term,roles),1):
        if k==1:
            print('initial',network.nid)
        if role=='test':
            print('test',k,pair,'earlier events',dict(network.rules))
