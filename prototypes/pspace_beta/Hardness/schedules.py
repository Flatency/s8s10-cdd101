"""Independent scheduling test. No gate predictions. Full Fraction channel and
optional historical 39A per-event check. Run without -O."""
from pathlib import Path
import sys,random
lab=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(lab/'OrderTheory'),str(lab/'BetaGeneral')]
from reduction import compile_case
from general import Net

def external(t):
    from compare import arena,term
    net=arena()
    net.compile_term(term(t),'allAPP','nfrc')
    return net
from fractions import Fraction as Q

def run(prefix,matrix,yes,mode,hist,strict):
    term,roles=compile_case(prefix,matrix,strict)
    g=Net(term)
    h=external(term) if hist else None
    apps=[i for i in g.nodes if g.nodes[i][0]=='A']
    target=apps[roles.index('test')]
    size=g.nid
    rng=random.Random(143)
    ans=when=None
    while g.todo:
        if mode=='lifo':g.todo.rotate()
        if mode=='random':g.todo.rotate(rng.randrange(len(g.todo)))
        i,j=g.todo[0]
        _,_,r,w,_,_,bit=g.step()
        if h:
            assert (i,j) in h.active_pairs
            if r=='beta':assert h.evaluator.eval_beta_is_slot0(h.mate['port',i,0][1])==bit
            assert h.step_pair(i,j)==r and h.next_id==g.nid
        if j==target:
            assert ans is None and r=='beta'
            ans=g.ev(w);when=g.counts()[0]
            assert g.ab(w)==(0,0)
            assert bit==yes and ans==((Q(7,8) if strict else 1) if yes else Q(9,8)),(ans,yes)
    if h:assert not h.active_pairs
    assert ans is not None and g.rules['dup_comm']==g.rules['dup_app']==0
    assert g.rules['beta']==len(apps)
    g.ev.cache_clear();g.ab.cache_clear()
    print(prefix,matrix,mode,'strict' if strict else 'base',size,target,when,ans,g.counts(),g.positive,flush=True)
    return g.counts(),g.positive
if __name__=='__main__':
    assert __debug__
    sys.setrecursionlimit(20000)
    for prefix,matrix,yes in [('A',0,False),('E',0,True)]:
        for strict in (False,True):
            assert len({run(prefix,matrix,yes,mode,'--external' in sys.argv,strict) for mode in ['fifo','lifo','random']})==1
