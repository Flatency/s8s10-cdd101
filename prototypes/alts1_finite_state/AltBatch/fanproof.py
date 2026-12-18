"""Exact fan decisions in the residual C2/eta ladder.

Conditional on the boundary relations in README.md. No origin tests.
"""
import sys
from collections import Counter
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"Main"))
from portable import I, SBIT_EMPTY

class FanProof:
    def beta_fact(self,w):
        return self.r.x if w is I else self.r.db['B',w,I]

    def trans(self,t,w):
        """Exact action on a particular marked fan. Reject unsupported transport."""
        p,k,c=t
        if w is I:return t
        if c=='W' and w is self.r.rev(self.W[k]):return (p,k,'H')
        if c=='H' and w is self.W[k]:return (p,k,'W')
        if p=='P' and k==2 and self.T:
            if c=='H' and w is self.T:return (p,k,'R')
            if c=='R' and w is self.r.rev(self.T):return (p,k,'H')
        raise ValueError(('transport',t,w.uid))

    def lam(self,t,w):
        p,k,c=t
        r=self.r
        if c=='seed':
            b=self.beta_fact(self.A if p=='P' else self.C)
            target=r.rev(r.cat(r.cat(r.x,b),r.rev(self.F[k-1])))
            assert w is target
            if p=='Q':self.qwire=w
            return (p,k,'H')
        if t==('P',1,'H'):
            assert w is r.cat(self.beta_fact(self.C),r.rev(self.W[1]))
            return ('P',2,'R')
        assert c=='W' and k<self.m and w is self.F[k],(t,w.uid)
        return (p,k+1,'H')

    def app(self,t,w):
        p,k,c=t
        r=self.r
        assert k<self.m
        if w is not self.D[k]:
            assert p=='P' and k==2 and self.T
            z=r.rev(r.cat(r.rev(self.D[2]),self.T))
            if c=='R':assert w is z
            else:assert c=='H' and w is r.cat(self.T,z)
        else:assert c=='H'
        return (p,k+1,'W')

    def decide(self,i,j,w):
        t,u=self.lab[i],self.lab[j]
        tw=self.trans(t,w)
        p,k,c=tw
        q,l,d=u
        assert (k,c)==(l,d),(t,w.uid,tw,u)
        if p==q:
            self.hist['ANN']+=1
            return True,None
        assert 2<=k<=self.m and c in ('H','W')
        uw=self.trans(u,self.r.rev(w))
        assert uw[1:]==t[1:]
        self.hist['COMM']+=1
        return False,[uw,uw,tw,tw]

    def step(self,i,j):
        n,r=self.n,self.r
        a,b=n.nodes[i],n.nodes[j]
        w=n.mate[('port',i,0)][1]
        kind=(a.tag,b.tag)
        no=n.next_id
        flag=None
        ann=None
        labels=None
        if kind==('lam','app'):
            flag=self.fast.G.beta(w)
            assert flag is not None
            n.rope_ops.tmp=(w,flag)
            pts=iter([(int(not flag),SBIT_EMPTY)])
        elif kind==('dupPos','dupNeg'):
            ann,labels=self.decide(i,j,w)
            pts=iter([(0,SBIT_EMPTY),(int(not ann),SBIT_EMPTY)])
        elif kind==('lam','dupNeg'):
            k=self.lam(self.lab[j],w)
            labels=[k,k]
        elif kind==('dupPos','app'):
            k=self.app(self.lab[i],w)
            labels=[k,k]
        elif kind==('nfrcPos','dupNeg'):
            labels=[self.lab[j]]
        elif a.tag=='dupPos' and b.tag in ('frc','nfrcNeg'):
            labels=[self.lab[i]]
        def answer(_):
            assert flag is not None or ann is not None
            return next(pts)
        n.evaluator.eval_from_base=answer
        act=n.step_pair(i,j)
        if ann is not None:assert act==('dup_ann' if ann else 'dup_comm')
        assert r.tmp is None
        if kind==('lam','app') and w is self.qwire:
            self.T=self.beta_fact(w)
        children=[k for k in range(no,n.next_id) if n.nodes[k].tag in ('dupPos','dupNeg')]
        assert len(children)==len(labels or []),(kind,children,labels)
        self.lab.pop(i,None)
        self.lab.pop(j,None)
        self.lab.update(zip(children,labels or []))
        self.fast.ans.append((i,j,act+('' if flag is None else str(int(flag)))))
        self.hist['steps']+=1
        return act
