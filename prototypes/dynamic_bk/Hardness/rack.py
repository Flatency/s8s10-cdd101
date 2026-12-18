"""Reproduce an unequal-key ANN. Test the free group action on this prefix."""
from pathlib import Path
import sys
from fractions import Fraction as Q
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'BetaGeneral'))
from general import Net
direct=[[[0,[[0,[0,[1]]],0]]],[[[[[2,2],[1,0]]]]]]
sample=[[[[[[1,0],[0,1]]]],[[[[[2,[0,0]]],[0,[[1,[1]],1]]]]]],[[[[[2,0],[1,0]]]]]]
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

def run(t=sample,n=787,hist=False):
    g=Net(t)
    if hist:
        from matrix import external
        prior=external(t)
    k={i:i for i,(a,_,_)in g.nodes.items() if a=='N'}
    raw={}
    val={i:(i,())for i in k}
    fail=[]
    depth=0
    count=0
    for step in range(1,n+1):
        if not g.todo:break
        i,j=g.todo[0]
        a,_,u=g.nodes[i]
        b,_,v=g.nodes[j]
        h,l=k.pop(i,None),k.pop(j,None)
        start=g.nid
        if a+b=='PN':
            count+=1
            p,q=g.ev(g.mate[i,0][1],g.ev(u)),g.ev(v)
            if (h==l)!=(p==q):
                fail.append((step,i,j,h,l,p,q))
            assert (val[h]==val[l])==(p==q),(step,i,j,h,l,'group')
            if p!=q:
                hi,lo=(h,l) if p>q else (l,h)
                for s in range(2):
                    z=raw.setdefault((hi,lo,s),-1-len(raw))
                    val[z]=action(val[hi],val[lo],s)
                    depth=max(depth,len(val[z][1]))
                    k[start+s+(0 if p>q else 2)]=z
                    k[start+s+(2 if p>q else 0)]=hi
        r=g.step()
        if hist:
            assert prior._pick_pair('fifo',None)==(i,j)
            if r[2]=='beta':
                assert prior.evaluator.eval_beta_is_slot0(prior.mate['port',i,0][1])==r[-1]
            assert prior.step_pair(i,j)==r[2] and prior.next_id==g.nid
        if a+b!='PN':
            for r in range(start,g.nid):
                if g.nodes[r][0] in 'NP':k[r]=h if h is not None else l
    print('comparisons, longest reduced word, raw failures',count,depth,fail[:4])
    if t==sample and n==787:
        apply=lambda a,b,s:raw[a,b,s]
        h,l,t=-7,-13,-14
        def ctx(x):return apply(-79,apply(-63,x,0),0)
        x=ctx(apply(h,apply(l,t,1),0))
        y=ctx(apply(apply(h,l,0),apply(h,t,0),1))
        assert fail[0][0]==787 and fail[0][3:]==(x,y,Q(3,2),Q(3,2))
        assert val[x]==val[y]
    if t==direct and n==297:
        apply=lambda a,b,s:raw[a,b,s]
        h,l,t=apply(9,12,0),-15,-16
        x=apply(apply(h,l,0),apply(h,t,0),0)
        y=apply(h,apply(l,t,0),0)
        assert (x,y)==(-39,-37) and val[x]==val[y]
        assert fail==[(297,570,635,x,y,Q(436369,131072),Q(436369,131072))]
        print('equal group key, generator and word length',val[x][0],len(val[x][1]))
    g.ev.cache_clear();g.ab.cache_clear()
if __name__=='__main__':
    assert __debug__
    run(direct,297,'--external' in sys.argv)
    run(sample,787,'--external' in sys.argv)
