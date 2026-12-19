"""Same-origin COMM after complete copies. The trace uses true PN and beta."""
from pathlib import Path
import sys
import random
from collections import Counter
lab=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(lab/'BetaGeneral'),str(lab/'RackTest')]
from general import Net
from free import Free

D=[[0,0]]
I=[0]
Q=[[[0,I],0]]

def check(t,mode,limit=None):
    g,f=Net(t),Free()
    keys={i:(i,0) for i,(tag,*_) in g.nodes.items() if tag=='N'}
    rng=random.Random(22021)
    stats=Counter()
    while g.todo and (limit is None or stats['steps']<limit):
        if mode=='lifo':g.todo.rotate()
        if mode=='random':g.todo.rotate(rng.randrange(len(g.todo)))
        i,j=g.todo[0]
        u,v=keys.pop(i,None),keys.pop(j,None)
        k=g.nid
        if u and v:
            p=g.ev(g.mate[i,0][1],g.ev(g.nodes[i][2]))
            q=g.ev(g.nodes[j][2])
            assert f.equal(u,v)==(p==q)
            if p!=q:
                h,l,d=(u,v,0) if p>q else (v,u,2)
                for r in (0,1):
                    keys[k+r+d]=f.action(h,l,r)
                    keys[k+r+2-d]=h
                stats['same']+=int(h[0]==l[0])
        rule=g.step()[2]
        stats['steps']+=1
        stats[rule]+=1
        if not (u and v):
            for z in range(k,g.nid):
                if g.nodes[z][0] in 'PN':
                    keys[z]=u or v
                    assert keys[z]
        assert stats['steps']<50000
    g.ev.cache_clear()
    g.ab.cache_clear()
    if limit is None:
        assert not g.todo and stats['same']>0
    else:
        assert g.todo and stats['steps']==limit
    return stats

if __name__=='__main__':
    assert __debug__
    sys.setrecursionlimit(10000)
    t=Q
    for n in range(1,9):
        t=[D,t]
        rows=[check(t,m) for m in ('fifo','lifo','random')]
        assert rows[0]==rows[1]==rows[2]
        a=rows[0]
        print(n,a['steps'],a['dup_ann'],a['dup_comm'],a['same'])
    for m in ('fifo','lifo','random'):
        print('Omega',m,check([D,D],m,180)['same'])
