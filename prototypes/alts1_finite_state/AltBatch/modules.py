"""Finite open-net induction. Every boundary wire is an uninterpreted variable.
Products use only associativity, units and inverse cancellation.
"""
from fanproof import FanProof,I
from types import SimpleNamespace
from collections import Counter
from portable import Engine as P3bNet
from bits import children,branch,ann

class Word:
    lo=0
    ts=999
    sh=0
    def __init__(self,l):self.w=l; self.uid=str(l)

class Letters:
    """An uninterpreted beta operator. Its bit never changes the graph shape."""
    def __init__(self):
        self.mem={():I}
        self.x=self.atom('X')
        self.db={}
        self.tmp=None
        self.ops=0
    def freeze(self,l):
        a=[]
        for x,s in l:
            if a and a[-1]==(x,-s):a.pop()
            else:a.append((x,s))
        return self.mem.setdefault(tuple(a),Word(tuple(a)))
    def atom(self,t):return self.freeze([(t,1)])
    def seq(self,w):return () if w is I else w.w
    def rev(self,w):return self.freeze([(t,-s)for t,s in reversed(self.seq(w))])
    def cat(self,u,v):
        if self.tmp:
            w,_=self.tmp; self.tmp=None
            if w is I:return self.x
            return self.db.setdefault(('B',w,I),self.atom('beta'+str(len(self.db))))
        return self.freeze(self.seq(u)+self.seq(v))
    def lift(self,w,s):
        if self.tmp:return w
        return self.freeze([('lift('+t+')',q)for t,q in self.seq(w)])

class Module(FanProof):
    def __init__(self,stage,last):
        self.stage=stage
        self.last=last
        j=self.j={'base':2,'third':3,'even':4,'odd':5}[stage]
        self.m=j+int(not last)
        self.n=n=P3bNet()
        self.r=r=n.rope_ops=Letters()
        n._x0=r.rev(r.x)
        n._del0_fwd=r.x
        self.F,self.D,self.W=([r.atom(t+str(k))for k in range(j+1)]for t in 'FDW')
        if last:self.D[j]=self.W[j]
        self.A=r.atom('A');self.C=r.atom('C')
        self.T=r.atom('T') if stage=='third' else None
        self.qwire=None
        self.lab={}
        self.hist=Counter()
        self.fast=SimpleNamespace(G=SimpleNamespace(beta=lambda w:False),ans=[])
        self.ids={}
        self.sink=0
        self.setup()

    def cell(self,key,tag,lab=None):
        origin=None if not lab else 900000+int(lab[0]=='Q')
        i=self.ids[key]=self.n.alloc(tag,traj=I if lab else None,orig_id=origin)
        if lab:self.lab[i]=lab

    def pt(self,z):
        if z=='*':
            self.sink+=1
            return ('sink',self.sink,0)
        if z[0]=='@':return ('future',z[1],0)
        return ('port',self.ids[z[:-1]],int(z[-1]))

    def edge(self,a,b,w=I):self.n.link(self.pt(a),self.pt(b),w)
    def controller(self,x,plus):
        self.cell('c'+x,'nfrcPos' if plus else 'nfrcNeg')
        self.edge(x,'c'+x+'0',self.r.atom('control'+x))
        self.edge('c'+x+'1','*',self.r.atom('exit'+x))

    def setup(self):
        j=self.j;r=self.r
        self.cell('L','lam');self.cell('A','app')
        self.edge('L2','A2',self.W[j])
        if self.last:self.edge('L1','A1',self.D[j])
        else:
            self.edge('L1','@A',self.D[j]);self.edge('@L','A1',self.F[j])
        if self.stage=='base':
            for a,b,p,u,v in [('a','b','P','l','k'),('c','d','Q','r','s')]:
                self.cell(a,'lam');self.cell(b,'lam')
                self.cell(p,'dupNeg',(p,1 if p=='P' else 2,'seed'))
                self.cell(u,'app');self.cell(v,'app')
                self.edge(a+'1',p+'0',self.n._x0);self.edge(a+'2',b+'0')
                self.edge(p+'1',v+'0');self.edge(p+'2',u+'0')
                self.edge(u+'1',b+'1');self.edge(v+'2',b+'2');self.edge(u+'2',v+'1')
            self.cell('T','app');self.cell('N','nfrcNeg')
            self.cell('l1','lam');self.cell('a1','app')
            self.edge('a0','T0',self.A);self.edge('N0','T2',r.atom('out'))
            self.edge('N1','*',r.atom('root'))
            self.edge('c0','a10',self.C);self.edge('l10','T1',self.F[0])
            self.edge('l12','a12',self.W[1]);self.edge('l11','A0',self.D[1])
            self.edge('L0','a11',self.F[1])
            return
        odd=j%2==1
        for t,p,q in [('Q','Q',odd),('u','P',odd),('v','P',odd),('P','P',not odd)]:
            k='H' if q else 'W'
            if t=='v' and self.stage=='third':k='R'
            self.cell(t,'dupPos' if q else 'dupNeg',(p,j-1,k))
        self.edge('Q1','u0');self.edge('Q2','v0',self.T or I)
        self.edge('L0','P0' if odd else 'Q0',self.F[j-1])
        self.edge('Q0' if odd else 'P0','A0',self.D[j-1])
        self.edge(*(('v2','P1') if odd else ('P1','v2')),r.atom('Bprev'))
        for x in ('u1','u2','v1'):self.controller(x,odd)
        self.controller('P2',not odd)

    def check(self):
        n=self.n;r=self.r;j=self.j
        beta_inputs=Counter()
        roles={x:'0' for x in n.nodes}
        for name in ('A','a1'):
            if name in self.ids:roles[self.ids[name]]='?'
        roles[self.ids['Q']]='r'
        if j==2:roles[self.ids['d']]='d'
        positives=[]
        for i,t in n.nodes.items():
            for a in range(2 if 'frc' in t.tag else 3):
                assert ('port',i,a) in n.mate
        while n.active_pairs:
            i,k=n._pick_pair('fifo',None)
            initial=n.mate['port',i,0][1]
            assert self.hist['steps']<50
            start=n.next_id
            x,y=roles.pop(i),roles.pop(k)
            event=self.step(i,k)
            marks=children(event,x,y)
            for v in range(start,n.next_id):
                roles[v]=marks[v-start] if v-start<len(marks) else '0'
            if event in ('dup_ann','dup_comm'):
                assert ann(x,y)==(event=='dup_ann')
            if event=='beta':
                self.hist['beta']+=1
                beta_inputs[initial]+=1
                if branch(x,y):positives.append(initial)
            for x,t in self.lab.items():
                assert n.nodes[x].orig_id==900000+int(t[0]=='Q')
        assert n.closed_loops==0
        if j==2:
            ba=self.beta_fact(self.A)
            bc=self.beta_fact(self.C)
            left=r.rev(r.cat(r.cat(r.x,ba),r.rev(self.F[0])))
            right=r.rev(r.cat(r.cat(r.x,bc),r.rev(self.F[1])))
            z=r.cat(r.cat(bc,r.rev(self.W[1])),self.D[1])
            assert beta_inputs==Counter({self.A:1,self.C:1,left:2,right:2,z:1})
            assert positives==[z]
            assert self.T is self.beta_fact(right)
        else:
            z=r.cat(self.F[j-1],r.rev(r.atom('Bprev')))
            if j==3:z=r.cat(z,r.rev(self.T))
            z=r.cat(z,self.D[j-1])
            assert beta_inputs==Counter({z:1})
            assert not positives
        carry=self.beta_fact(z)
        seen=set()
        def follow(x,a,s=0,w=None):
            z,wire=n.mate[('port',x,a)]
            assert z[0]=='port' and z[2]==s,(z,s)
            if w is not None:assert w is wire,(r.seq(w),r.seq(wire))
            return z[1]
        def mark(x,p,c,plus):
            assert x not in seen
            seen.add(x)
            assert self.lab[x]==(p,j,c)
            assert roles[x]==('r' if p=='Q' else '0')
            assert n.nodes[x].tag==('dupPos' if plus else 'dupNeg')
        oldlinks=[]
        if not self.last:
            plus=j%2==0
            (t1,fpos,s1),w1=n.mate[self.pt('@A')]
            (t2,fneg,s2),w2=n.mate[self.pt('@L')]
            assert t1==t2=='port' and s1==s2==0
            assert w1 is r.rev(self.D[j]) and w2 is self.F[j]
            q,p=(fpos,fneg) if plus else (fneg,fpos)
            c='H' if plus else 'W'
            mark(q,'Q',c,plus)
            mark(p,'P','W' if plus else 'H',not plus)
            u=follow(q,1,w=I)
            v=follow(q,2,w=self.T if j==2 else I)
            mark(u,'P',c,plus)
            mark(v,'P','R' if j==2 else c,plus)
            assert follow(v,2,1,carry if plus else r.rev(carry))==p
            for x,a,positive in [(u,1,plus),(u,2,plus),(v,1,plus),(p,2,not plus)]:
                y=follow(x,a)
                assert y not in seen and n.nodes[y].tag==('nfrcPos' if positive else 'nfrcNeg')
                seen.add(y)
                oldlinks.append(n.mate['port',y,1][0])
        def frozen(ep):
            return ep[0]=='sink' or (ep[0]=='port' and ep[2]!=0 and ep[1] not in seen)
        assert all(map(frozen,oldlinks)),oldlinks
        for i in n.nodes:
            if i not in seen:
                other=n.mate['port',i,0][0]
                assert frozen(other),(i,other)
        assert self.hist['steps']==17+2*int(j==2)+8*int(self.last)
        assert self.hist['COMM']==1+int(self.last)
        assert self.hist['ANN']==2-int(j==2)+2*int(self.last)
        assert self.hist['beta']==1+6*int(j==2)
        assert len(seen)==8*int(not self.last)
        assert len(n.nodes)-len(seen)==6-int(j==2)+2*int(self.last)
        print(self.stage,'tip' if self.last else 'step',dict(self.hist),len(seen),'frontier',len(n.nodes)-len(seen),'sealed')

if __name__=='__main__':
    for stage in ('base','third','even','odd'):
        for last in [False,True]:
            Module(stage,last).check()
