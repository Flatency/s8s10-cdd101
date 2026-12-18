"""Exact reduced F pairs using persistent preorder strings. Left factor acts first.
Costs depend on intersection of interior nodes, not union of leaf sets.
"""
from typing import NamedTuple
from collections import Counter

class Rope(NamedTuple):
    h:int
    n:int
    leaves:int
    total:int
    low:int
    a:object=None
    b:object=None

L=Rope(1,1,1,-1,-1)
P=Rope(1,1,0,1,1)

def pair(a,b):
    assert abs(a.h-b.h)<=1
    return Rope(max(a.h,b.h)+1,a.n+b.n,a.leaves+b.leaves,
                a.total+b.total,min(a.low,a.total+b.low),a,b)
def bal(a,b):
    if a.h>b.h+1:
        x,y=a.a,a.b
        if x.h>=y.h:return pair(x,pair(y,b))
        return pair(pair(x,y.a),pair(y.b,b))
    if b.h>a.h+1:
        x,y=b.a,b.b
        if y.h>=x.h:return pair(pair(a,x),y)
        return pair(pair(a,x.a),pair(x.b,y))
    return pair(a,b)
def join(a,b):
    if not a:return b
    if not b:return a
    if a.h>b.h+1:return bal(a.a,join(a.b,b))
    if b.h>a.h+1:return bal(join(a,b.a),b.b)
    return pair(a,b)
def split(a,n):
    if not n:return None,a
    if n==a.n:return a,None
    if n<a.a.n:
        c,d=split(a.a,n)
        return c,join(d,a.b)
    c,d=split(a.b,n-a.a.n)
    return join(a.a,c),d

def repeat(a,n):
    r=None
    while n:
        if n&1:r=join(r,a)
        n>>=1
        if n:a=pair(a,a)
    return r

def leaf(t,i):
    assert 0<=i<t.leaves
    n=0
    while t.a:
        if i<t.a.leaves:t=t.a
        else:
            n+=t.a.n
            i-=t.a.leaves
            t=t.b
    return n

def at(t,j):
    while t.a:
        if j<t.a.n:t=t.a
        else:j-=t.a.n;t=t.b
    return t

def end(t):
    # First strictly negative prefix sum.
    v=n=0
    while t.a:
        if v+t.a.low<0:t=t.a
        else:
            n+=t.a.n
            v+=t.a.total
            t=t.b
    return n+1

def sons(t):
    _,q=split(t,1)
    return split(q,end(q))
def substitute(t,i,k,what):
    x,q=split(t,i)
    _,y=split(q,k)
    return join(join(x,what),y)
def caret(t,i):
    j=leaf(t,i)
    if j>0 and j+1<t.n and at(t,j-1) is P and at(t,j+1) is L:return j-1

ID=(L,L)
def raise0(k):
    if k==0:return ID
    return (join(repeat(P,k+1),repeat(L,k+2)),join(repeat(pair(P,L),k+1),L))
def inv(g):return g[1],g[0]
X=inv(raise0(1))
def lift(g):
    if g[0] is L:return ID
    return (join(pair(P,L),g[0]),join(pair(P,L),g[1]))
def rank(t):
    if t is L:return 0
    return sons(t)[0].leaves
def compare(g):
    a,b=map(rank,g)
    return (a>b)-(a<b)

class Wide(Exception):pass
def product(f,g,c,limit=None):
    c['products']+=1
    if f[0] is L:return g
    if g[0] is L:return f
    if f[0] is g[1] and f[1] is g[0]:return ID
    a,b=f
    d,e=g
    stack=[(b,d)]
    past=[]
    m=k=0
    while stack:
        u,v=stack.pop()
        if u is not L and v is not L:
            k+=1
            c['forks']+=1
            if limit is not None and k>limit:raise Wide
            l,r=sons(u);s,t=sons(v)
            stack.append((r,t));stack.append((l,s))
            continue
        if u is L and v is not L:a=substitute(a,leaf(a,m),1,v)
        if v is L and u is not L:e=substitute(e,leaf(e,m),1,u)
        w=max(u.leaves,v.leaves)
        m+=w
        past.append(w==1)
        while len(past)>1 and past[-1] and past[-2]:
            i=caret(a,m-2)
            if i is None:break
            j=caret(e,m-2)
            if j is None:break
            a=substitute(a,i,3,L)
            e=substitute(e,j,3,L)
            m-=1
            past.pop()
            c['reductions']+=1
    assert a.leaves==e.leaves==m
    c['maxk']=max(c['maxk'],k)
    c['maxleaves']=max(c['maxleaves'],m)
    return a,e

class Forest:
    def __init__(self,words,limit=None,size=0):
        self.words=words
        self.tab=[ID,X]
        self.c=Counter()
        self.limit=limit
        self.size=size

    def mul(self,a,b):
        if a is None or b is None:return None
        try:return product(a,b,self.c,self.limit)
        except Wide:
            self.c['wide']+=1
            return None
    def get(self,w):
        while len(self.tab)<=abs(w):
            k,*s=self.words[len(self.tab)]
            if k=='cat':p=self.mul(self.get(s[0]),self.get(s[1]))
            elif k=='raise0':p=raise0(s[0])
            else:
                a=self.get(s[0])
                if a is None:p=None
                elif k=='lift':p=lift(a)
                else:
                    assert k=='bridge'
                    p=self.mul(X,a) if s[1] else self.mul(lift(a),X)
            if p and self.limit is not None and p[0].leaves>(self.size+len(self.tab)+10)**4:
                self.c['oversize']+=1
                p=None
            self.tab.append(p)
        p=self.tab[abs(w)]
        return p if w>=0 or p is None else inv(p)
    def beta(self,w):
        p=self.get(w)
        return compare(p) if p else None
    def fan(self,a,w,b):
        if a==b and w==0:return 0
        p=self.mul(self.mul(self.get(a),self.get(w)),self.get(-b))
        return compare(p) if p else None
