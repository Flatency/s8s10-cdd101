"""Two limits of directed keys. All prefixes use exact Fraction semantics."""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'BetaGeneral'))
from general import Net

def times(*args):
    a=[]
    for v in args:
        for i in v:
            if a and a[-1]==-i:a.pop()
            else:a.append(i)
    return tuple(a)
def action(h,l,s):
    a,g=h
    b,u=l
    return b,times(g,(2*a+1+s,),tuple(-x for x in reversed(g)),u)



D = [[0,0]]
R = [[[0,[0,1]]]]


def count(t):
    return 1 if isinstance(t,int) else 1+sum(map(count,t))


def pair_term(i):
    return [D, [[0, [[1, [[i,1-i]]]]]]]


def abelian(word):
    c = Counter()
    for x in word:
        c[abs(x)] += 1 if x > 0 else -1
    return {x: v for x, v in c.items() if v}


def replay(t, n, target):
    g = Net(t)
    keys = {i:(i,()) for i,(tag,*_) in g.nodes.items() if tag=='N'}
    raw = {i:i for i in keys}
    misses = []
    for step in range(1,n+1):
        i,j = g.todo[0]
        a,_,u = g.nodes[i]
        b,_,v = g.nodes[j]
        x,y = keys.pop(i,None), keys.pop(j,None)
        c,d = raw.pop(i,None), raw.pop(j,None)
        start = g.nid
        if a+b == 'PN':
            p,q = g.ev(g.mate[i,0][1],g.ev(u)),g.ev(v)
            assert (x==y) == (p==q)
            if p!=q and x[0]==y[0] and abelian(x[1])==abelian(y[1]):
                misses.append(step)
            if p!=q:
                h,l = (x,y) if p>q else (y,x)
                rh,rl = (c,d) if p>q else (d,c)
                for s in (0,1):
                    lo = start+s+(0 if p>q else 2)
                    hi = start+s+(2 if p>q else 0)
                    keys[lo] = action(h,l,s)
                    keys[hi] = h
                    raw[lo] = (rh,rl,s)
                    raw[hi] = rh
        result = g.step()
        if a+b!='PN':
            for k in range(start,g.nid):
                if g.nodes[k][0] in 'PN':
                    keys[k] = x or y
                    raw[k] = c if c is not None else d
    assert result[2]=='dup_comm'
    assert (i,j,p,q) == target
    print('syntax',count(t),'step',n,'pair',i,j,'points',p,q,'origin',x[0],y[0])
    return (x,y), (c,d), misses


def directions():
    assert count(pair_term(0))==count(pair_term(1))==15
    left, r0, _ = replay(pair_term(0),51,(106,100,Q(523,512),Q(11,16)))
    right, r1, _ = replay(pair_term(1),58,(107,122,Q(75,64),Q(139,64)))
    assert left==right
    assert left[0][0]==left[1][0]==8
    x, y = 1, 8
    for _ in range(4):
        x, y = (x,y,0), (x,y,1)
    assert r0==r1==(y,x)
    prefix = (3,17,-3,4,17,-4,3,-17,18,-3,4)
    suffix = (-4,3,-18,17,-3,4,-17,18,-4,3,-17,18,-3,4)
    assert left[0][1]==prefix+(18,)+suffix
    assert left[1][1]==prefix+(17,)+suffix
    print('P and N agree across runs, including raw directed trees (y4, x4)')


def commutative():
    t = [[D,R],D]
    assert count(t)==17
    (x,y), _, misses = replay(t,62,(140,134,Q(257,128),Q(1)))
    assert x[0]==y[0]==5
    word = times(tuple(-z for z in reversed(x[1])),y[1])
    assert (len(x[1]),len(y[1]),len(word))==(34,66,74)
    assert not abelian(word)
    assert abelian(x[1])==abelian(y[1])=={4:1,11:1,21:1,22:1}
    assert misses==[62]
    print('lengths',len(x[1]),len(y[1]),len(word),'common abelianization',abelian(x[1]))


if __name__=='__main__':
    assert __debug__
    directions()
    commutative()
