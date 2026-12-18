"""Cold differential test against ReAssoc39 under the same selected redex."""
from colors import Net,expected,TAGS,source
from bits import totals
import os,sys
from pathlib import Path
sys.path.insert(0,str(Path(os.environ['BK_ROOT'])/'sprint_39'/'01_global_dag_reassoc_alts1'))
import test_reassoc39 as t

def arena():
    e=t.ReAssoc39Net()
    e.bits=e.evaluator.bits=t.t38._mk_bops()
    e._x0=e.rope_ops.mk_bshift(0,1,False)
    e._del0_fwd=e.rope_ops.mk_bshift(0,1,True)
    return e

def term(t0):
    if isinstance(t0,int):return t.d.Var(t0)
    if len(t0)==1:return t.d.Lam(term(t0[0]))
    return t.d.App(term(t0[0]),term(t0[1]))

def compare(m,mode,seed,plan=None):
    spec=Net(m,mode,seed,True,plan)
    n=arena()
    problem=term(source(m,plan))
    if plan is None:
        actual=t.d.make_alt_b68_b0101_s1(m,t.a34.build_extended_alt_env())
        assert problem==actual
        problem=actual
    n.compile_term(problem,'allAPP','nfrc')
    assert n.next_id==spec.nid
    for step,(i,j,r,w,o,p,bit) in enumerate(spec.run(),1):
        assert (i,j) in n.active_pairs,(step,i,j)
        if mode=='fifo':assert n._pick_pair('fifo',None)==(i,j)
        if r in ('dup_ann','dup_comm'):
            assert o==n.nodes[i].orig_id and p==n.nodes[j].orig_id
            assert (o==p)==(r=='dup_ann')
        if r=='beta':
            ref=n.evaluator.eval_beta_is_slot0(n.mate['port',i,0][1])
            assert ref==bit,(m,mode,step,i,j,ref,bit)
        z=n.step_pair(i,j)
        assert r==z,(step,i,j,r,z)
        assert n.next_id==spec.nid
    assert not n.active_pairs
    assert {i:TAGS[v[0]] for i,v in spec.nodes.items()}=={i:c.tag for i,c in n.nodes.items()}
    for (i,j),((h,k),_) in spec.mate.items():
        if i<0 or h<0:continue
        assert n.mate['port',i,j][0]==('port',h,k)
    d=m//2 if plan is None else sum(plan)
    assert spec.counts()==expected(m,d)
    assert (spec.rules['beta'],spec.positive)==totals(m,d)
    print(m,mode,seed,*spec.counts(),*totals(m,d),len(spec.words),
          'alt' if plan is None else ''.join(map(str,plan)),flush=True)

if __name__=='__main__':
    for arg in sys.argv[1:]:
        if arg=='mix':
            from itertools import product
            for m in (2,3,4):
                for i,plan in enumerate(product((0,1),repeat=m)):
                    compare(m,'random',i,plan)
            continue
        m=int(arg)
        for mode,seed in [('fifo',0),('lifo',0),('random',42),('random',712)]:
            compare(m,mode,seed)
