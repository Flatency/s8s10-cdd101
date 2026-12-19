"""Persistent, leaf-oriented AVL trees of partial order isomorphisms.
Coordinates run through the bilateral X orbit with one extra point per octave.
An arc (l,r,d) maps integer labels l <= i < r to i+d. None is infinity.
"""
from collections import Counter
from typing import NamedTuple

def add(x,t):
    return None if x is None else x+t

class Tree(NamedTuple):
    height:int
    count:int
    lo:int
    hi:int
    ylo:int
    yhi:int
    a:object
    b:object
    delta:int
    dx:int=0
    dy:int=0
    flip:bool=False

def arc(l,r,d):
    if l is not None and r is not None and l>=r:return None
    return Tree(1,1,l,r,add(l,d),add(r,d),None,None,d)

def shift(t,x,y):
    if not t or (x==0 and y==0):return t
    return Tree(t.height,t.count,add(t.lo,x),add(t.hi,x),add(t.ylo,y),add(t.yhi,y),
                t.a,t.b,t.delta+y-x,t.dx+x,t.dy+y,t.flip)

def rev(t):
    if not t:return t
    return Tree(t.height,t.count,t.ylo,t.yhi,t.lo,t.hi,t.a,t.b,-t.delta,t.dy,t.dx,not t.flip)

def sons(t):
    a,b=t.a,t.b
    if t.flip:a,b=rev(a),rev(b)
    return shift(a,t.dx,t.dy),shift(b,t.dx,t.dy)

def pair(a,b):
    assert a.hi<=b.lo and a.yhi<=b.ylo
    assert abs(a.height-b.height)<=1
    return Tree(1+max(a.height,b.height),a.count+b.count,a.lo,b.hi,a.ylo,b.yhi,a,b,0)

def balance(a,b):
    if a.height>b.height+1:
        x,y=sons(a)
        if x.height>=y.height:return pair(x,pair(y,b))
        u,v=sons(y)
        return pair(pair(x,u),pair(v,b))
    if b.height>a.height+1:
        x,y=sons(b)
        if x.height<=y.height:return pair(pair(a,x),y)
        u,v=sons(x)
        return pair(pair(a,u),pair(v,y))
    return pair(a,b)

def join(a,b):
    if not a:return b
    if not b:return a
    if a.height>b.height+1:
        x,y=sons(a)
        return balance(x,join(y,b))
    if b.height>a.height+1:
        x,y=sons(b)
        return balance(join(a,x),y)
    return pair(a,b)

def clip(t,l,r):
    if not t:return None
    if l is not None:
        if t.hi is not None and t.hi<=l:return None
        if t.lo is not None and t.lo>=l:l=None
    if r is not None:
        if t.lo is not None and t.lo>=r:return None
        if t.hi is not None and t.hi<=r:r=None
    if l is None and r is None:return t
    if t.height==1:return arc(t.lo if l is None else l,t.hi if r is None else r,t.delta)
    a,b=sons(t)
    return join(clip(a,l,r),clip(b,l,r))

def items(t):
    if not t:return
    if t.height==1:yield t.lo,t.hi,t.delta
    else:
        a,b=sons(t)
        yield from items(a)
        yield from items(b)

def compose(a,b):
    # Invert the product when the left table is larger.
    if a.count>b.count:return rev(compose(rev(b),rev(a)))
    out=None
    for l,r,d in items(a):
        out=join(out,shift(clip(b,add(l,d),add(r,d)),-d,0))
    return out

def lookup(t,i):
    while t:
        if (t.lo is not None and i<t.lo) or (t.hi is not None and i>=t.hi):return None
        if t.height==1:return i+t.delta
        a,b=sons(t)
        t=a if i<a.hi else b

def cmp(t):
    if not t:return None
    z=lookup(t,0)
    if z is not None:return (z>0)-(z<0)
    # A known point before 0 already at/above the target or vice versa.
    a,b=clip(t,None,0),clip(t,1,None)
    if a and a.yhi>0:return 1
    if b and b.ylo<=0:return -1
    return None

def lift(t):
    # Positive labels >=2 come from old labels >=0.
    keep=rev(clip(rev(clip(t,0,None)),0,None))
    # Label 1 is 3/2 and comes from the old label -2 (1/2).
    def up(j):
        if j is not None and j>=0:return j+2
        if j==-2:return 1
    x,y=up(lookup(rev(t),-2)),up(lookup(t,-2))
    a=arc(None,1,0)
    if y is not None:a=join(a,arc(1,2,y-1))
    if x is not None and x!=1:a=join(a,arc(x,x+1,1-x))
    return join(a,shift(keep,2,2))

def tr(d):return arc(None,None,d)
class Index:
    def __init__(self,words,limit=64,size=0):
        self.words=words
        self.size=size
        self.table=[tr(0),tr(-2)]
        self.limit=limit
        self.radius=[0,2]
        self.ops=Counter()

    def cat(self,a,b):
        if not a or not b:return None
        if min(a.count,b.count)>self.limit:
            self.ops['wide']+=1
            return None
        self.ops['cat']+=1
        self.ops['k']+=min(a.count,b.count)
        self.ops['maxmin']=max(self.ops['maxmin'],min(a.count,b.count))
        return compose(a,b)

    def get(self,i):
        while len(self.table)<=abs(i):
            k,*args=self.words[len(self.table)]
            cap=(self.size+len(self.table)+10)**4
            if k=='raise0':rad=2*args[0]
            elif k=='cat':rad=sum(self.radius[abs(j)] for j in args)
            else:rad=self.radius[abs(args[0])]+6
            self.radius.append(min(cap,rad))
            if k=='raise0':t=tr(2*args[0])
            elif k=='cat':t=self.cat(self.get(args[0]),self.get(args[1]))
            elif k=='lift':
                a=self.get(args[0])
                t=lift(a) if a else None
            else:
                assert k=='bridge'
                a,b=args
                v=self.get(a)
                t=None if not v else self.cat(tr(-2),v) if b else self.cat(lift(v),tr(-2))
            if rad>cap and t:
                self.ops['radius']+=1
                h=cap//3
                t=rev(clip(rev(clip(t,-h,h)),-h,h))
            if t:self.ops['maxruns']=max(self.ops['maxruns'],t.count)
            self.table.append(t)
        return self.table[i] if i>=0 else rev(self.table[-i])

    def beta(self,w):return cmp(self.get(w))
    def fan(self,a,w,b):
        if a==b and w==0:return 0
        return cmp(self.cat(self.cat(self.get(a),self.get(w)),self.get(-b)))
