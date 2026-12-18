"""General closed terms in lists following Main/colors.py convention."""
from collections import deque,Counter
from fractions import Fraction
from functools import cache
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'alts1_finite_state'/'Main'))
import colors

class Net(colors.Net):
    def __init__(self,t):
        self.mode='fifo'
        self.todo=deque()
        self.nodes={}
        self.nid=0
        self.mate={}
        self.keep=True
        self.words=[('id',),('X',)]
        self.rules=Counter()
        self.compile(t)
        self.role=dict.fromkeys(self.nodes,'0')
        self.positive=0
        self.ev=cache(self._ev)
        self.ab=cache(self._ab)
        self.src=dict(zip(self.nodes,self.nodes))
        self.t=t

    def _ev(self,k,x=Fraction(1)):
        if k==0:return x
        t,*a=self.words[abs(k)]
        inv=k<0
        if t=='cat':
            u,v=a
            if inv:u,v=-v,-u
            return self.ev(v,self.ev(u,x))
        if t=='lift':
            z=-a[0] if inv else a[0]
            return x if x<=1 else 1+self.ev(z,x-1)
        if t=='raise0':
            for _ in range(a[0]):
                x=self.ev(1 if inv else -1,x)
            return x
        u,b=(0,True) if t=='X' else a
        assert t in ('X','bridge')
        if inv:
            if b:x=self.ev(-u,x)
            x=2*x if x<=1 else x+1
            if not b and x>1:x=1+self.ev(-u,x-1)
        else:
            if not b and x>1:x=1+self.ev(u,x-1)
            x=x/2 if x<=2 else x-1
            if b:x=self.ev(u,x)
        return x
    def _ab(self,k):
        if k<0:
            a,b=self.ab(-k)
            return -a,-b
        t,*p=self.words[k]
        if t=='id':return 0,0
        if t=='X':return -1,-1
        if t=='raise0':return (p[0],)*2
        if t=='cat':
            a,b=self.ab(p[0])
            c,d=self.ab(p[1])
            return a+c,b+d
        if t=='lift':
            return 0,self.ab(p[0])[1]
        a,b=self.ab(p[0])
        return (a if p[1] else 0)-1,b-1
    def step(self):
        i,j=self.todo[0]
        a,o,wa=self.nodes[i]
        b,p,wb=self.nodes[j]
        w=self.mate[i,0][1]
        pre=self.nid
        old=colors.branch,colors.ann
        if a+b=='LA':
            y=self.ev(w)
            colors.branch=lambda x,z:y<=1
        if a+b=='PN':
            match=self.ev(w,self.ev(wa))==self.ev(wb)
            colors.ann=lambda x,z:match
        try:
            res=super().step()
        finally:
            colors.branch,colors.ann=old
        if a+b in ('LN','PA','PN'):
            orig=(i,i,j,j) if a+b=='LN' else (j,j,i,i)
            for h,g in zip(range(pre,self.nid),orig):
                self.src[h]=self.src.get(g,g)
        elif a+b=='LK':self.src[pre]=self.src[i]
        elif a=='H' and b=='A':self.src[pre]=self.src[j]
        return res
    def d(self,k):
        if k==0:return ''
        if k<0:return self.d(-k).swapcase()[::-1].translate(str.maketrans('[]',']['))
        t,*p=self.words[k]
        if t=='X':return 'X'
        if t=='raise0':return 'x'*p[0]
        if t=='cat':return self.d(p[0])+self.d(p[1])
        if t=='bridge':
            return ('X'+self.d(p[0])) if p[1] else '['+self.d(p[0])+']X'
        return '['+self.d(p[0])+']'
