"""python -B check.py [--long]. Run with assertions enabled."""
from order import Machine, Counter, Budget, random, sys, colors
from general import Net

D = [[0,0]]


def verify(t, limit, mode='fifo', budget=256):
    g = Machine(t,mode,limit=budget)
    ref = Net(t)
    last = None
    for k in range(limit):
        if not g.todo:
            assert not ref.todo
            break
        i,j,r,o = g.step()
        ref.todo.remove((i,j))
        ref.todo.appendleft((i,j))
        if ref.nodes[i][0]+ref.nodes[j][0] == 'PN':
            x = ref.ev(ref.mate[i,0][1],ref.ev(ref.nodes[i][2]))
            y = ref.ev(ref.nodes[j][2])
            assert (x>y)-(x<y) == o, (t,k,i,j,o,x,y)
        else:
            assert o is None
        assert ref.step()[:3] == (i,j,r)
        last = i,j,o
    assert set(g.todo)==set(ref.todo)
    assert {a:b for a,(b,_) in g.mate.items()} == {a:b for a,(b,_) in ref.mate.items()}
    ref.ev.cache_clear()
    ref.ab.cache_clear()
    return g,last


def directions():
    for bit,n,target in [(0,51,(106,100,1)),(1,58,(107,122,-1))]:
        t = [D,[[0,[[1,[[bit,1-bit]]]]]]]
        g,last = verify(t,n)
        assert last == target and not g.s.stats['extra']
        slow,last = verify(t,n,budget=0)
        assert last == target and slow.s.stats['extra']
        print('direction',last,g.counts(),dict(g.s.stats),'forced fallback',slow.s.stats['extra'])


def omega():
    for mode in ['fifo','lifo','random']:
        verify([D,D],180,mode)
        g = Machine([D,D],mode,strict=True)
        for _ in range(60000):
            g.step()
        assert not g.s.stats['work']
        print('omega',mode,g.counts(),dict(g.s.stats))


def trials(long=False):
    rng = random.Random(1234 if long else 1218)

    def term(n,h):
        if n<2:
            return rng.randrange(h)
        if n==2 or rng.randrange(4)==0:
            return [term(n-1,h+1)]
        k = rng.randrange(1,n-1)
        return [term(k,h),term(n-k-1,h)]

    c = Counter()
    count = 5000 if long else 2000
    for i in range(count):
        t = [term(rng.randrange(8,50) if long else rng.randrange(6,28),1)]
        for _ in range(rng.randrange(3)):
            t = [t,[term(rng.randrange(6,14),1)]]
        g,_ = verify(t,120 if long else 60,['fifo','lifo','random'][i%3])
        c.update(g.s.stats)
        for key,k in zip(['steps','ann','comm'],g.counts()):
            c[key] += k
        c['beta'] += g.rules['beta']
    assert c['ann']+c['comm']==sum(c[k] for k in ('same','high','probe','extra','direct','sibling','reflection','path'))
    print('closed',count,dict(c),flush=True)


def alt():
    for m in [2,3,4,8]:
        g = Machine(colors.source(m),strict=True)
        ref = colors.Net(m)
        try:
            for i,j,r,_ in g.run():
                assert ref.step()[:3] == (i,j,r)
        except Budget:
            print('Alt',m,'first unresolved PN at step',g.counts()[0]+1)
        else:
            print('Alt',m,'finished',g.counts())


if __name__=='__main__':
    assert __debug__
    sys.setrecursionlimit(6000)
    directions()
    omega()
    alt()
    trials()
    if '--long' in sys.argv:
        trials(True)
