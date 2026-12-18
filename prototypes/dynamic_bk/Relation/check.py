"""Exact differential checks. No third-party packages, run without -O."""
import sys,random,itertools
from collections import Counter,deque
from online import Machine, LAB
from persistent import lookup,items,Index,cmp,rev,compose
sys.path.insert(0,str(LAB/'BetaGeneral'))
from general import Net
from matrix import matrix
import colors

def run_matrix(rows):
    n=len(rows)
    g=Machine(matrix(rows),strict=True)
    source={i:i for i in g.nodes}
    # Request a specific active pair. Queue scans here are only test infrastructure.
    def commit(p=None):
        if p is not None:
            g.todo.remove(p)
            g.todo.appendleft(p)
        start=g.nid
        i,j,r,w,_,_,bit=g.step()
        if r in ('dup_lam','dup_app'):
            source[start]=source[start+1]=source[i if r=='dup_lam' else j]
        return r,w,bit
    def tag(p):return ''.join(g.nodes[i][0] for i in p)
    top=g.todo.pop()
    while g.todo:commit()
    assert len(g.nodes)==10*n+4
    g.todo.append(top)
    assert commit()[0]=='beta'
    def copy():
        while True:
            p=next((p for p in g.todo if tag(p) in ('LN','PA','PN')),None)
            if not p:return
            commit(p)
    copy()
    uses=sorted((p for p in g.todo if tag(p)=='LA'),key=lambda p:p[1])
    assert len(uses)==n
    for p in uses:assert commit(p)[2] is False
    copy()
    tests=sorted((p for p in g.todo if tag(p)=='LA'),key=lambda p:tuple(source[x] for x in p))
    assert len(tests)==n*n
    for k,p in enumerate(tests):
        i,j=divmod(k,n)
        assert commit(p)[2] is True
        q=g.todo[-1]
        r,w,b=commit(q)
        assert r=='beta' and b==bool(rows[i][j])
        assert lookup(g.s.index.get(w),0)==2*(1-rows[i][j])
    while g.todo:commit()
    assert 2*g.counts()[0]==61*n*n+31*n+2
    assert not g.s.extra.work and not g.s.extra.fallback
    return g

def matrices():
    rng=random.Random(448)
    for n in [1,2,3,4,8,16,32]:
        grids=itertools.product((0,1),repeat=n*n) if n<=2 else ([rng.randrange(2)for _ in range(n*n)]for _ in range(2))
        for k,bits in enumerate(grids,1):
            g=run_matrix([bits[i:i+n]for i in range(0,n*n,n)])
        print('matrix',n,k,g.counts(),dict(g.s.stats),dict(g.s.index.ops),flush=True)

def trials(count=2000):
    rng=random.Random(1218)
    def term(n,h):
        if n<2:return rng.randrange(h)
        if n==2 or rng.randrange(4)==0:return [term(n-1,h+1)]
        k=rng.randrange(1,n-1)
        return [term(k,h),term(n-k-1,h)]
    c=Counter()
    first={}
    for i in range(count):
        t=[term(rng.randrange(6,28),1)]
        for _ in range(rng.randrange(3)):t=[t,[term(rng.randrange(6,14),1)]]
        mode=['fifo','lifo','random'][i%3]
        g=Machine(t,mode)
        ref=Net(t)
        for j in range(60):
            if not g.todo:break
            before=g.s.stats.copy()
            event=g.step()
            pair=event[:2]
            ref.todo.remove(pair);ref.todo.appendleft(pair)
            assert event==ref.step(),(i,j,t)
            c['steps']+=1
            for name in ['gap_fan','gap_beta']:
                if g.s.stats[name]>before[name] and name not in first:first[name]=(t,mode,j+1)
        assert g.nodes==ref.nodes and g.words==ref.words and g.mate==ref.mate
        ref.ev.cache_clear();ref.ab.cache_clear()
        c.update(g.s.stats)
        c.update(x+'_fraction' for x,_ in g.s.extra.fallback)
        c['peak_scans']+=g.s.extra.work['scanned']
        g.s.extra.jump.cache_clear()
    print('closed terms',count,dict(c),first,flush=True)

def alt():
    for m in [2,3,4]:
        for mode in ['fifo','lifo','random']:
            g=Machine(colors.source(m),mode)
            ref=colors.Net(m,mode,keep=True)
            for v in g.run():assert v==ref.step()
            assert not ref.todo and g.words==ref.words and g.nodes==ref.nodes
            print('Alt',m,mode,g.counts(),dict(g.s.stats),dict(g.s.extra.work),flush=True)

if __name__=='__main__':
    assert __debug__
    matrices()
    trials()
    alt()
