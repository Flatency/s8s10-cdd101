"""Check all three-way signs and reduction invariants. No third-party modules."""
import random,sys
from fractions import Fraction as Q
from trees import Forest,compare,at,P,L,inv
from online import LAB
sys.path.insert(0,str(LAB/'BetaGeneral'))
from general import Net

def audit(t):
    seq=[]
    def rec(t):
        if not t.a:
            seq.append(t is L)
            return
        assert abs(t.a.h-t.b.h)<=1 and t.n==t.a.n+t.b.n
        rec(t.a);rec(t.b)
    rec(t)
    assert len(seq)==t.n and sum(seq)==t.leaves
    rest=1
    cherries=set()
    n=0
    for j,x in enumerate(seq):
        assert rest>0
        if not x and seq[j+1] and seq[j+2]:cherries.add(n)
        n+=x
        rest+=(-1 if x else 1)
    assert rest==0
    return cherries

def check(g,f,w):
    p=f.get(w)
    assert p is not None and p[0].leaves==p[1].leaves
    assert not (audit(p[0]) & audit(p[1]))
    for u,q in [(w,p),(-w,inv(p))]:
        x=g.ev(u,Q(1))
        assert compare(q)==(x>1)-(x<1)

def run():
    rng=random.Random(198)
    checked=0
    for i in range(100):
        g=Net([0])
        f=Forest(g.words)
        def pick():
            return rng.choice([-1,1])*rng.randrange(len(g.words))
        for j in range(80):
            kind=rng.randrange(5)
            a=pick()
            if kind==0:w=g.make('lift',a)
            elif kind==1:w=g.make('raise0',rng.randrange(28))
            elif kind==2:w=g.make('bridge',a,g.ev(a)<=1)
            else:w=g.make('cat',a,pick())
            check(g,f,w);checked+=1
        g.ev.cache_clear()
    print('tree checks',checked,'both signs and reducedness OK')

if __name__=='__main__':
    assert __debug__
    run()
