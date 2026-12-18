"""Regenerate static application masks. Verify the S block with extra decorations."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'AltShape'))
from check import Net,F,S,terms,root,val
from collections import Counter
from bits import MASKS,children,branch,ann,F_ROLES,S_ROLES

class Decorated(Net):
    def __init__(self,t,init):
        super().__init__(t)
        assert len(init)==self.next
        self.roles=dict(enumerate(init,1))
    def step(self,i,j):
        x,y=self.roles.pop(i),self.roles.pop(j)
        rule=self.nodes[i][0]+self.nodes[j][0]
        w=self.mate[i,0][1]
        if rule=='LA':assert branch(x,y)==(val(w)<=1)
        if rule=='PN':
            assert ann(x,y)==(val(w,self.nodes[i][1])==self.nodes[j][1])
            rule='ann' if ann(x,y) else 'comm'
        k=self.next+1
        super().step(i,j)
        output=children(rule,x,y)
        for v in range(k,self.next+1):
            self.roles[v]=output[v-k] if v-k<len(output) else '0'
    def shape(self,i):
        order={i:0}
        queue=[i]
        for x in queue:
            for k in range(3):
                if x==i and not k:continue
                (v,_),_=self.mate[x,k]
                if v not in order:order[v]=len(queue);queue.append(v)
        return super().shape(i),''.join(self.roles[x] for x in queue)

def clones():
    from check import X,inv
    g=Decorated([[[0,0]],S],'000'+S_ROLES+'1')
    (wrapper,_),_=g.mate[root]
    (binder,_),_=g.mate[wrapper,0]
    (head,_),_=g.mate[wrapper,1]
    (c,_),_=g.mate[head,0]
    (sr,_),_=g.mate[c,2]
    (dup,_),_=g.mate[c,1]
    (outer,_),_=g.mate[binder,2]
    originals=sorted(i for i in g.origin if i>dup)
    g.step(c,head)
    g.run(lambda i,j:j==dup or g.nodes[i][0]=='P' or g.nodes[j][0]=='N')
    f=Decorated([[F,[F,0]]],F_ROLES*2+'000')
    for i,v in zip(sorted(f.origin),originals*2):f.origin[i]=v
    (fr,_),_=f.mate[root]
    (a,_),_=f.mate[fr,2]
    (b,_),_=f.mate[a,1]
    for j in (a,b):
        (l,k),w=f.mate.pop((j,0));assert not k and w==()
        del f.mate[l,0]
        f.link((l,0),(j,0),inv(X)*2)
    assert g.shape(sr)==f.shape(fr)
    assert g.run(lambda i,j:i!=binder)==Counter(beta=7,LN=4)
    sn=g.shape(sr)
    g.step(binder,wrapper)
    assert g.run(lambda i,j:j!=outer)==Counter(ann=10,comm=8,LN=6,PA=5)
    for j in [0,1]:
        (s,k),w=g.mate[outer,j];assert k==0 and not w and g.shape(s)==sn
    print('S0, Sn and both clones preserve decorations',sn[1])

def constants(name):
    g=Net(terms[name])
    n=g.next
    birth={i:i-1 for i in g.nodes}
    bits={}
    def assign(j,v):
        assert bits.setdefault(birth[j],v)==v
    while g.pairs():
        i,j=min(g.pairs())
        rule=g.nodes[i][0]+g.nodes[j][0]
        if rule=='LA':assign(j,int(val(g.mate[i,0][1])<=1))
        k=g.next+1
        g.step(i,j)
        if rule=='PA':birth[k]=birth[k+1]=birth[j]
    (l,_),_=g.mate[root]
    (a,_),_=g.mate[l,1]
    assign(a,1) # outer E applied to I, after the B combinator is consumed
    return n,tuple(sorted(i for i,v in bits.items() if v))

if __name__=='__main__':
    for idx,name in enumerate(('B68','B0101')):
        count,mask=constants(name)
        assert (count,mask)==MASKS[idx]
        g=Decorated(terms[name],''.join('1' if i in mask else '0' for i in range(count)))
        g.run()
        (l,_),_=g.mate[root]
        (a,_),_=g.mate[l,1]
        assert g.roles[a]=='1'
        print(name,'mask verified',count,len(mask))
    clones()
