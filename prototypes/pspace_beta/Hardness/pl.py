"""Exact compactly-supported PL checks, left factor first. No sampling."""
from fractions import Fraction as Q
from itertools import pairwise

class PL(tuple):
    def __new__(cls,pairs):
        out=[]
        for x,y in pairs:
            x,y=Q(x),Q(y)
            if out: assert x>out[-1][0] and y>out[-1][1]
            if len(out)>=2:
                (i,j),(k,l)=out[-2:]
                if (y-l)*(k-i)==(l-j)*(x-k):out.pop()
            out.append((x,y))
        assert out[0]==(0,0) and out[-1]==(1,1)
        return super().__new__(cls,out)
    def __call__(self,x):
        x=Q(x)
        for (i,j),(k,l) in pairwise(self):
            if i<=x<=k:return j+(l-j)*(x-i)/(k-i)
        return x
    def __invert__(self):return PL((y,x) for x,y in self)
    def __mul__(self,b):
        knots=sorted({i for i,j in self}|{(~self)(k) for k,l in b})
        return PL((i,b(self(i)))for i in knots)
    def __pow__(self,n):
        if n<0:return (~self)**(-n)
        a=idn
        for _ in range(n):a=a*self
        return a
    def by(self,x):return ~x*self*x
    def on(self,a,b):
        a,b=Q(a),Q(b)
        return PL(sorted({(Q(0),Q(0)),(Q(1),Q(1))}|
            {(a+(b-a)*x,a+(b-a)*y) for x,y in self}))
    def low(self,k=1):return self.on(0,Q(1,2**k))

idn=PL([(0,0),(1,1)])
c=PL([(0,0),(Q(1,2),Q(1,4)),(Q(3,4),Q(1,2)),(1,1)])
a,b,d,e=(c.low(i) for i in range(4))
g=e*~d
def comm(x,y):return ~x*~y*x*y

def lamps():
    assert g(Q(1,8))==Q(3,16)
    for x in [idn,g]:
        for y in [idn,g]:
            assert comm(x.by(b),y.by(~a*b))==(g if x==y==g else idn)
    j=Q(1,4),Q(1,2)
    B=b*b*~d*~b
    D=b*d*d*~e*~d*~b
    h=b*d*e*~b*~b*~a
    G=D.by(B).by(B)*~D.by(B)
    assert B==a.on(*j) and D==b.on(*j) and G==g.on(*j)
    assert h(Q(9,32))==Q(1,2) and G.by(h)(Q(1,2))==Q(9,16)
    assert (~G).by(h)(Q(1,2))==Q(7,16)
    print('AND table, localized generators, G and h checked as complete PL maps')

def residuals():
    # For a primitive X_m (or its inverse), possible breakpoints are m
    # and m+2 (or m+1). Pull all of them back to the input of the word.
    from pathlib import Path
    import sys
    lab=Path(__file__).resolve().parents[1]
    sys.path[:0]=[str(lab/'OrderTheory'),str(lab/'BetaGeneral')]
    from reduction import source,schedule
    from general import Net
    def atoms(g,w,m=0):
        if not w:return []
        kind,*args=g.words[abs(w)]
        if kind=='X':return [(m,w>0)]
        if kind=='raise0':return [(m,w<0)]*args[0]
        if kind=='lift':return atoms(g,args[0] if w>0 else -args[0],m+1)
        if kind=='cat':l,r=args;u=v=m
        else:
            assert kind=='bridge'
            z,ok=args
            l,r,u,v=(1,z,m,m) if ok else (z,1,m+1,m)
        if w<0:l,r,u,v=-r,-l,v,u
        return atoms(g,l,u)+atoms(g,r,v)
    def back(y,past):
        for m,shrink in reversed(past):
            t=y-m
            if t>0:
                if shrink:y=m+(2*t if t<=1 else t+1)
                else:y=m+(t/2 if t<=2 else t-1)
        return y
    for idx,target in [(1,a),(2,b),(-1,~a),(-2,~b)]:
        t,roles=source([('gen',idx)],0)
        for k,(g,(_,j),_) in enumerate(schedule(t,roles,Net)):
            if k==0:
                app=[i for i in g.nodes if g.nodes[i][0]=='A'][roles.index(('let',0))]
            if j!=app:continue
            (i,port),edge=g.mate[j,1]
            (z,pt),w=g.mate[i,1]
            assert (edge,port,z,pt)==(0,0,i,2)
            knots={Q(0),Q(1),Q(1,32)}
            past=[]
            for m,shrink in atoms(g,w):
                for y in (m,m+(2 if shrink else 1)):knots.add(back(Q(y),past))
                past.append((m,shrink))
            knots.add(max(knots)+1)
            assert all(g.ev(w,t)==t for t in knots if t>=1)
            f=PL((t*32,g.ev(w,t)*32) for t in sorted(knots) if t<=Q(1,32))
            assert f==target
            print(idx,len(past),'atoms',len(knots),'knots, low chart and high identity OK')
            g.ev.cache_clear()
            break
        else:raise AssertionError('let not found')

if __name__=='__main__':
    assert __debug__
    lamps()
    residuals()
