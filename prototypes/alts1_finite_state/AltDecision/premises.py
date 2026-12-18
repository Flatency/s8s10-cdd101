"""Exact constants for the signed beta induction, using AltShape/check.py."""
from pathlib import Path
from fractions import Fraction
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'AltShape'))
from check import Net,terms,X,inv,mul,root,bridge,val,F,S

def collect(g,accept=lambda i,j:True):
    bits=[]
    while True:
        ij=min(((i,j)for i,j in g.pairs()if accept(i,j)),default=None)
        if ij is None:return bits
        i,j=ij
        if g.nodes[i][0]=='L' and g.nodes[j][0]=='A':
            bits.append(int(val(g.mate[i,0][1])<=1))
        g.step(*ij)

Z=bridge(inv(X)*2)
H=X
def pq(t):
    values=tuple(val(mul(t,inv(H),inv(Z),inv(X)*k)) for k in (2,3))
    assert min(values)>1
    return values

def test():
    print('initial',pq(()))
    for name,total,positive in [('B68',19,12),('B0101',98,66)]:
        g=Net(terms[name])
        bits=collect(g)
        assert len(bits)==total and sum(bits)==positive
        (l,_),w=g.mate[root]
        assert w==()
        (a,_),ab=g.mate[l,1]
        (_,k),wb=g.mate[l,2]
        assert k==2
        (i,_),ibi=g.mate[a,1]
        assert g.mate[i,1]==((i,2),())
        assert val(inv(ibi))==1 and val(mul(Z,ab))==1
        t=mul(bridge(mul(Z,ab)),inv(wb),X)
        assert val(t)<=1
        print(name,len(bits),sum(bits),val(t),pq(t))
    g=Net([[[0,0]],S])
    (wrapper,_),_=g.mate[root]
    (binder,_),_=g.mate[wrapper,0]
    (head,_),_=g.mate[wrapper,1]
    (c,_),_=g.mate[head,0]
    (sr,_),_=g.mate[c,2]
    (dup,_),_=g.mate[c,1]
    assert g.mate[c,0][1]==() and g.mate[binder,0][1]==()
    g.step(c,head)
    assert not collect(g,lambda i,j:j==dup or g.nodes[i][0]=='P' or g.nodes[j][0]=='N')
    assert g.mate[sr,0][1]==X
    bits=collect(g,lambda i,j:i!=binder)
    assert bits==[0,0,0,1,0,0,1]
    print('S0 to Sn',bits)

if __name__=='__main__':test()
