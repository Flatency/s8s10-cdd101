"""Exponential height in linear u. The sparse order index never calls a fallback."""
import sys
from online import LAB,Machine
sys.path.insert(0,str(LAB/'BetaGeneral'))
from matrix import I,wrap,Net,external

def tower(m):
    t=[[[[0,I]],[1]]]
    for _ in range(m):
        t=[[[[1,[1,0]]]],t]
    return [[t,wrap(I,m+3)],I]

def test_orders(m):
    # The false APPs in the compiler's postorder allocation. Check against
    # the Fraction oracle without relying on any dynamic-index code.
    for mode in ['fifo','lifo','random','random']:
        g=Net(tower(m))
        apps=[i for i,(a,_,_) in g.nodes.items() if a=='A']
        false=set(apps[:2*m+1])
        assert len(apps)==4*m+7
        import random
        rng=random.Random(101+m+test_orders.count)
        test_orders.count+=1
        while g.todo:
            if mode=='lifo':g.todo.rotate(1)
            if mode=='random':g.todo.rotate(rng.randrange(len(g.todo)))
            _,j,r,w,_,_,b=g.step()
            if r=='beta':
                assert b==(j not in false)
                if j==apps[-1]:
                    assert g.ev(w).numerator==1 and g.ev(w).denominator==1<<((1<<m)+m+3)
        assert g.counts()==(8*m+17,m,0)
        g.ev.cache_clear()
test_orders.count=0

def run(m,small=False,original=False):
    t=tower(m)
    g=Machine(t,strict=True)
    idx=g.s.index
    ref=Net(t) if small else None
    n=external(t) if original else None
    assert g.nid==10*m+24
    # A priority queue would suffice. Avoid scanning todo for the large cases.
    import heapq
    heap=[]
    def collect():
        while g.todo:
            i,j=g.todo.pop()
            a,b=g.nodes[i][0],g.nodes[j][0]
            heapq.heappush(heap,((2 if a=='H' or b=='K' else int(a+b=='LA')),j,i))
    collect()
    last=None
    while heap:
        _,j,i=heapq.heappop(heap)
        g.todo.append((i,j))
        e=g.step()
        collect()
        _,_,r,w,_,_,bit=e
        if r=='beta':last=w
        if ref:
            ref.todo.remove((i,j));ref.todo.appendleft((i,j))
            assert e==ref.step()
        if n:
            assert (i,j) in n.active_pairs
            if r=='beta':assert n.evaluator.eval_beta_is_slot0(n.mate['port',i,0][1])==bit
            assert n.step_pair(i,j)==r and n.next_id==g.nid
    if n:assert not n.active_pairs
    if ref:
        assert ref.ev(last).numerator==1 and ref.ev(last).denominator==1<<((1<<m)+m+3)
        ref.ev.cache_clear()
    assert g.counts()==(8*m+17,m,0)
    assert g.rules['beta']==4*m+7 and g.positive==2*m+6
    assert idx.ops['maxmin']<=8 and not g.s.extra.work
    print('tower',m,g.counts(),dict(g.s.stats),dict(idx.ops),flush=True)

if __name__=='__main__':
    assert __debug__
    for m in range(1,13):
        test_orders(m)
        run(m,True,'--external' in sys.argv)
    for m in [32,64,128,256,512,1024]:run(m)
