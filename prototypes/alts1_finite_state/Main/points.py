"""Independent exact small-instance check of the signed wire DAG.
This diagnostic intentionally performs the point queries the online machine skips.
"""
from fractions import Fraction
from functools import lru_cache
from collections import Counter
from colors import Net, expected
from bits import totals
import sys

def check(m,mode='fifo',seed=42,plan=None):
    if not 2<=m<=4:raise ValueError("The full point diagnostic is intentionally limited to 2..4.")
    net=Net(m,mode,seed,True,plan)
    def band(x):return ((x.denominator-1)//x.numerator).bit_length()
    bands=set()
    height=0
    @lru_cache(maxsize=None)
    def act(w,x):
        if w==0:return x
        tag,*args=net.words[abs(w)]
        if tag=='X':
            if w<0:return 2*x if x<=1 else x+1
            bands.add(band(x))
            return x/2 if x<=2 else x-1
        if tag=='raise0':
            for _ in range(args[0]):x=act(1 if w<0 else -1,x)
            return x
        if tag=='cat':
            a,b=args
            if w<0:a,b=-b,-a
            return act(b,act(a,x))
        if tag=='lift':
            return x if x<=1 else 1+act(-args[0] if w<0 else args[0],x-1)
        assert tag=='bridge'
        a,flag=args
        if flag:
            return act(-1,act(-a,x)) if w<0 else act(a,act(1,x))
        if w<0:x=act(-1,x)
        if x>1:x=1+act(-a if w<0 else a,x-1)
        return x if w<0 else act(1,x)
    count=Counter()
    while net.todo:
        # Read the inputs before the selected two cells leave the net.
        if mode=='random':
            state=net.rand.getstate()
            i,j=net.todo[net.rand.randrange(len(net.todo))]
            net.rand.setstate(state)
        else:i,j=net.todo[0 if mode=='fifo' else -1]
        a,_,u=net.nodes[i]
        b,_,v=net.nodes[j]
        (k,_),w=net.mate[i,0]
        assert k==j
        base=Fraction(1)
        if a+b=='LA':
            image=act(w,base)
            height=max(height,band(image))
            truth=image<=base
            count['beta']+=1
        elif a+b=='PN':
            truth=act(w,act(u,base))==act(v,base)
            count['fan']+=1
        l,r,rule,z,_,_,bit=net.step()
        assert (i,j,w)==(l,r,z)
        if a+b=='LA':assert bit==truth
        elif a+b=='PN':assert (rule=='dup_ann')==truth
    d=sum(plan) if plan is not None else m//2
    assert net.counts()==expected(m,d)
    assert (count['beta'],net.positive)==totals(m,d)
    assert height>=2**(m-1) and all(i in bands for i in range(height))
    print(m,mode,dict(count),act.cache_info().currsize,'exact images, max beta height',height,flush=True)
    act.cache_clear()

if __name__=='__main__':
    for m in map(int,sys.argv[1:]):
        for mode in ('fifo','lifo','random'):check(m,mode)
