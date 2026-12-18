"""Exact replay of the two D prefixes and their direct sum. Use Python -B."""
from pathlib import Path
import sys
from fractions import Fraction as F
from itertools import product
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'AltShape'))
from check import Net, val, inv, X, bridge, mul

D = [[0,0]]
M = [[[[[1,[[1,[[0,1]]]]]]],D],D]
N = [[[[[0,[[2,[[1,0]]]]]]],D],D]
PAIRS = ((6,10),(9,4),(5,14),(3,8),(13,2),(16,7),
         (1,12),(22,0),(18,26),(17,28),(34,29))

def compile_word(bits):
    if len(bits) == 1:
        return (M,N)[bits[0]]
    body = 0
    for b in bits:
        body = [body,(M,N)[b]]
    return [body]

def target(pair,b,index,first):
    rename = {1:3,3:1,2:4,4:2} if b else {}
    return tuple((16*index + rename.get(k,k)) if k<16 else first+k-16 for k in pair)

def replay(bits,verbose=False):
    g = Net(compile_word(bits))
    assert g.next == (15 if len(bits)==1 else 16*len(bits)+1)
    g.next += 1 # reserve inactive nfrc id
    history, pending = [], []
    for index,b in enumerate(bits):
        first = g.next
        beta = []
        for step,pair in enumerate(PAIRS,1):
            i,j = [k+1 for k in target(pair,b,index,first)]
            assert (i,j) in g.pairs()
            a,p = g.nodes[i]
            c,q = g.nodes[j]
            w = g.mate[i,0][1]
            ab = a+c
            if verbose:
                print(step, i-1,j-1,ab,p,q,val(w,p) if p else val(w))
            if ab=='LA':
                beta.append(val(w)<=1)
            if step==2:
                W = bridge(w)
                T = bridge(inv(W))
            if step==4:
                assert w == inv(W) and q == 1
            if step==6:
                assert w == inv(W)
            if step==9:
                assert ab=='PN' and p==1+val(W)==F(3,2)
                assert q==(F(3,2),F(5,2))[b] and w==(inv(X),())[b]
                assert (val(w,p)<q)==bool(b)
                u = val(inv(w),q)
                assert u==(F(3,4),F(5,2))[b]
            if step==10:
                assert ab=='LN' and q==u and w==mul(inv(W),inv(T))
            if step==11:
                assert ab=='PN' and w==()
                assert p==1+val(W,val(T,u))==(F(19,16),F(5,2))[b]
                assert q==u
                assert g.origin[i]==g.origin[j]==16*index+13
                pending.append((i,j))
                break
            history.append((pair,ab,val(w)<=1 if ab=='LA' else None,
                            g.next,g.origin.get(i),g.origin.get(j)))
            g.step(i,j)
        assert beta==[True,False,True,False,False]
    assert all(not result for i,j,result in g.meet) and len(g.meet)==len(bits)
    answers=[]
    for i,j in pending:
        assert (i,j) in g.pairs()
        answers.append(int(val(g.mate[i,0][1],g.nodes[i][1])==g.nodes[j][1]))
    assert tuple(answers)==bits
    return tuple(history)

def main():
    assert replay((0,),True)==replay((1,),True)
    for size in range(1,6):
        ref = replay((0,)*size)
        for bits in product((0,1),repeat=size):
            assert replay(bits)==ref
        print('width',size,'common prefix length',len(ref),'answer vectors',2**size)
if __name__=='__main__':
    main()
