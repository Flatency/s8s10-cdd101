"""Finite premises for the AltS1 proof. Python standard library, no hashes."""
import json
from collections import Counter,defaultdict
from pathlib import Path
from fractions import Fraction
from functools import lru_cache

terms=json.loads(Path(__file__).with_name("terms.json").read_text())
F,C=terms["F0R"],terms["C2"]
S=[C,F]
X=((1,()),)
root=(0,0)
def inv(a):return tuple((-s,b) for s,b in reversed(a))
def mul(*xs):
    c=[]
    for x in xs:
        for s,b in x:
            if c and c[-1]==(-s,b):c.pop()
            else:c.append((s,b))
    return tuple(c)
def bridge(w):return ((1,w),)

@lru_cache(None)
def val(w,x=Fraction(1)):
    for s,u in w:
        if s>0:
            if not u or val(u)<=1:
                x=x/2 if x<=2 else x-1
                if u:x=val(u,x)
            else:
                if x>1:x=1+val(u,x-1)
                x=x/2 if x<=2 else x-1
        else:
            if not u or val(u)<=1:
                if u:x=val(inv(u),x)
                x=2*x if x<=1 else x+1
            else:
                x=2*x if x<=1 else x+1
                if x>1:x=1+val(inv(u),x-1)
    return x

# L lambda, A application, P positive fan, N negative fan, + and - erasers.
AUX={"L":"+-","A":"-+","P":"--","N":"++","+":"","-":""}
class Net:
    def new(self,tag,p=None,origin=None):
        self.next+=1;i=self.next
        if tag in 'NP':self.origin[i]=i if origin is None else origin
        self.nodes[i]=(tag,p);return i
    def link(self,a,b,w=()):
        assert a not in self.mate and b not in self.mate and a!=b
        self.mate[a]=(b,w);self.mate[b]=(a,inv(w))
    def trace(self,arcs):
        adj=defaultdict(list)
        for a,b,w in arcs:
            adj[a].append((b,w));adj[b].append((a,inv(w)))
        for a in adj:
            if a[0]<0 or a in self.mate:continue
            assert len(adj[a])==1
            z=a; (y,w),=adj[a]
            while y[0]<0:
                (p,t),(q,u)=adj[y]
                assert p!=q and z in (p,q)
                if p==z:z,y,w=y,q,mul(w,u)
                else:z,y,w=y,p,mul(w,t)
            self.link(a,y,w)
    def __init__(self,t):
        self.next=0;self.nodes={};self.mate={};self.rules=Counter()
        self.origin={};self.meet=[]
        arcs=[];j=0
        def enc(t):
            nonlocal j
            if isinstance(t,int):
                j-=1
                return (j,0),{t:((j,0),0)}
            if len(t)==1:
                h,v=enc(t[0]);i=self.new("L")
                arcs.append(((i,2),h,()))
                a,k=v.pop(0) if 0 in v else ((self.new("-"),0),0)
                arcs.append(((i,1),a,inv(X)*k))
                return (i,0),{x-1:(p,l+1) for x,(p,l) in v.items()}
            f,u=enc(t[0]);a,v=enc(t[1]);i=self.new("A")
            arcs.extend([((i,0),f,()),((i,1),a,())])
            for x,(q,s) in v.items():
                if x not in u:u[x]=(q,s);continue
                p,k=u[x];d=self.new("N",Fraction(1+x))
                arcs.extend([((d,1),p,inv(X)*k),((d,2),q,inv(X)*s)])
                u[x]=((d,0),0)
            return (i,2),u
        out,free=enc(t);assert not free
        arcs.append((root,out,()));self.trace(arcs)
    def pairs(self):
        return [(i,j)for i,(a,_) in self.nodes.items() if a in "LP+"
            for (j,k),w in [self.mate[i,0]] if j and not k]
    def step(self,i,j):
        a,p=self.nodes.pop(i);b,q=self.nodes.pop(j)
        assert self.mate[i,0][0]==(j,0) and a in "LP+" and b in "AN-"
        _,w=self.mate.pop((i,0));del self.mate[j,0]
        if a+b=='PN':
            same=self.origin[i]==self.origin[j]
            ann=val(w,p)==q
            self.meet.append((self.origin[i],self.origin[j],ann))
            assert same==ann,self.meet[-1]
        rm={i,j};arcs=[]
        def proj(a):return (-a[0],a[1]) if a[0] in rm else a
        for v,tag in [(i,a),(j,b)]:
            for k in range(1,len(AUX[tag])+1):
                if (v,k) not in self.mate:continue
                l,h=self.mate.pop((v,k));del self.mate[l]
                arcs.append(((-v,k),proj(l),h))
        r=a+b
        if a=="+" or b=="-":
            v,tag=(j,b) if a=="+" else (i,a)
            for k,t in enumerate(AUX[tag],1):arcs.append(((-v,k),(self.new(t),0),()))
        elif r=="LA" or r=="PN" and val(w,p)==q:
            r="beta" if r=="LA" else "ann"
            for k in [1,2]:arcs.append(((-i,k),(-j,k),bridge(w) if r=="beta" else w))
        elif r=="PN":
            r="comm"
            neg=[self.new("N",val(inv(w),q),self.origin[j]) for _ in range(2)]
            pos=[self.new("P",val(w,p),self.origin[i]) for _ in range(2)]
            for k in range(2):
                arcs.extend([((-i,k+1),(neg[k],0),()),((pos[k],0),(-j,k+1),())])
                for l in range(2):arcs.append(((neg[k],l+1),(pos[l],k+1),w))
        elif r=="LN":
            lc=[self.new("L") for _ in range(2)]
            ff=[self.new(s,1+val(inv(w),q),self.origin[j]) for s in "PN"]
            for k in range(2):
                arcs.extend([((lc[k],0),(-j,k+1),w),((-i,k+1),(ff[k],0),())])
                for l in range(2):arcs.append(((ff[k],l+1),(lc[l],k+1),()))
        else:
            assert r=="PA"
            ac=[self.new("A") for _ in range(2)]
            ff=[self.new(s,val(w,p),self.origin[i]) for s in "NP"]
            for k in range(2):
                arcs.extend([((-i,k+1),(ac[k],0),w),((ff[k],0),(-j,k+1),())])
                for l in range(2):arcs.append(((ac[k],l+1),(ff[l],k+1),()))
        self.rules[r]+=1;self.trace(arcs)
    def run(self,pred=lambda i,j:True):
        before=self.rules.copy()
        while True:
            ij=min(((i,j)for i,j in self.pairs() if pred(i,j)),default=None)
            if ij is None:return self.rules-before
            self.step(*ij)
    def shape(self,i):
        # Choose a spanning forest anchored at all non-fans. Omit root boundary.
        order={i:0};q=[i]
        for x in q:
            for k in range(3):
                if x==i and k==0:continue
                (y,j),w=self.mate[x,k]
                assert y in self.nodes
                if y not in order:order[y]=len(order);q.append(y)
        h={x:()for x in order if self.nodes[x][0] not in 'PN'}
        q=list(h)
        for x in q:
            for k in range(3):
                if x==i and k==0:continue
                (y,j),w=self.mate[x,k]
                if y not in h:h[y]=mul(h[x],w);q.append(y)
        rows=[]
        for x in order:
            tag,p=self.nodes[x]
            p=None if p is None else val(inv(h[x]),p)
            row=[tag,p,self.origin.get(x)]
            for k in range(3):
                if x==i and k==0:continue
                (y,j),w=self.mate[x,k]
                row.append((order[y],j,mul(h[x],w,inv(h[y]))))
            rows.append(tuple(row))
        return tuple(rows)

def main():
    for name,steps in [('B68',33),('B0101',132)]:
        g=Net(terms[name]);cnt=g.run()
        assert sum(cnt.values())==steps
        assert len(g.nodes)==3
        (l,k),w=g.mate[root];assert k==0 and w==() and g.nodes[l][0]=='L'
        (a,k),w=g.mate[l,1];assert k==0 and g.nodes[a][0]=='A'
        (b,k),w=g.mate[a,1];assert k==0 and g.nodes[b][0]=='L'
        assert g.mate[b,1]==((b,2),()) and g.mate[l,2][0]==(a,2)
        print(name,steps,dict(cnt),'meet',g.meet)
    # S applied once as an argument to lambda s. s s. Its first copy will be
    # connected to the function port, the second to the argument port.
    g=Net([[[0,0]],S])
    (wrapper,_),_=g.mate[root]
    (binder,_),_=g.mate[wrapper,0]
    (head,_),_=g.mate[wrapper,1]
    (c,_),_=g.mate[head,0]
    (sr,_),_=g.mate[c,2]
    (dup,_),_=g.mate[c,1]
    (outer,_),_=g.mate[binder,2]
    originals=sorted(i for i,(tag,p) in g.nodes.items() if tag=='N' and i>dup)
    assert len(originals)==2
    g.step(c,head)
    c0=g.run(lambda i,j:j==dup or g.nodes[i][0]=='P' or g.nodes[j][0]=='N')
    assert sum(c0.values())==17
    # Unrolled S0, weighted exactly as computed after the first fan.
    f=Net([[F,[F,0]]])
    # Both F copies inherit the same two source IDs, in compile/postorder.
    assert len(f.origin)==4
    for i,v in zip(sorted(f.origin),originals*2):f.origin[i]=v
    (fr,_),_=f.mate[root]
    (a,_),_=f.mate[fr,2]
    (b,_),_=f.mate[a,1]
    for j in (a,b):
        (l,k),w=f.mate[j,0];assert not k and w==()
        del f.mate[j,0],f.mate[l,0]
        f.link((l,0),(j,0),inv(X)*2)
    assert g.shape(sr)==f.shape(fr)
    print('S0 = lambda x. F (F x), internal application weights X^-2',dict(c0),'meet',g.meet)
    g.meet=[]
    norm=g.run(lambda i,j:i!=binder)
    assert norm==Counter(beta=7,LN=4)
    sn=g.shape(sr);assert len(sn)==19
    g.step(binder,wrapper)
    (first,k),w=g.mate[sr,0];assert k==0 and not w and g.nodes[first]==('N',1)
    clone=g.run(lambda i,j:j!=outer)
    assert clone==Counter(ann=10,comm=8,LN=6,PA=5)
    for j in [0,1]:
        (s,k),w=g.mate[outer,j];assert k==0 and not w and g.shape(s)==sn
    assert len(g.nodes)==2*len(sn)+1
    print('S normal',dict(norm),'two identical copies modulo fan frames',dict(clone),'meet',g.meet)
if __name__=='__main__':main()
