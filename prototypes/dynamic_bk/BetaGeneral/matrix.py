"""N² independent beta bits behind a 10N+4-cell cut. Python 3.10+."""
from general import Net
from itertools import product
import sys,random

I=[0]
def wrap(t,n):
    for _ in range(n):t=[[t],I]
    return t
def comb(z,ts):
    for t in ts:z=[z,t]
    return z
def row(bits):
    depth=2*len(bits)+1
    marked={2*i+3-b for i,b in enumerate(bits)}
    t=depth
    for k in range(depth,0,-1):
        t=[[[0,I]],[t]] if k in marked else [[t],I]
    return [t]
def matrix(rows):
    left=[[comb(0,([1,wrap(row(bs),2)] for bs in rows))]]
    right=[[comb(0,([wrap([[0,I]],3*k+3),[1,wrap(I,2*k+3)]] for k in range(len(rows)) ))]]
    return [left,right]

def external(t):
    from compare import arena,term
    n=arena()
    n.compile_term(term(t),'allAPP','nfrc')
    return n

def verify(rows,orig=False):
    t=matrix(rows)
    g=Net(t)
    m=len(rows)
    n=external(t) if orig else None
    init=g.nid
    def commit(pair=None):
        if pair:
            g.todo.remove(pair)
            g.todo.appendleft(pair)
        i,j,r,w,_,_,bit=g.step()
        if n:
            assert (i,j) in n.active_pairs
            if r=='beta':
                assert n.evaluator.eval_beta_is_slot0(n.mate['port',i,0][1])==bit
            assert n.step_pair(i,j)==r and n.next_id==g.nid
        return r,w
    def tag(pair):return ''.join(g.nodes[i][0] for i in pair)
    top=g.todo.pop()
    while g.todo:commit()
    cut=len(g.nodes)
    assert cut==10*m+4
    prefix=g.counts()[0]
    g.todo.append(top)
    assert commit()[0]=='beta'
    def copy_all():
        while True:
            p=next((q for q in g.todo if tag(q) in ('LN','PA','PN')),None)
            if not p:return
            commit(p)
    copy_all()
    uses=sorted((p for p in g.todo if tag(p)=='LA'),key=lambda p:p[1])
    assert len(uses)==m
    for p in uses:
        r,w=commit(p)
        assert r=='beta' and g.ev(w)==3
    copy_all()
    pairs=sorted((p for p in g.todo if tag(p)=='LA'),key=lambda p:(g.src[p[0]],g.src[p[1]]))
    assert len(pairs)==m*m
    assert g.rules['dup_comm']==(m-1)**2
    signatures={}
    for idx,p in enumerate(pairs):
        i,j=divmod(idx,m)
        r,w=commit(p)
        assert r=='beta' and g.ev(w)==1
        q=g.todo[-1]
        assert tag(q)=='LA'
        r,w=commit(q)
        assert r=='beta' and g.ev(w)==2-rows[i][j],(i,j,g.ev(w),rows)
        src=tuple(g.src[v] for v in q)
        assert signatures.setdefault(j,src)==src
        assert g.ab(w)==(j+1-m,j+1)
    assert g.counts()[0]-prefix==1+m+2*m*m+(m-1)*(11*m+2)
    while g.todo:commit()
    if n:assert not n.active_pairs
    ans=(init,prefix,cut,g.counts()[0])
    assert init==20*m*m+38*m+4
    assert 2*prefix==29*m*m+41*m
    assert 2*ans[-1]==61*m*m+31*m+2
    g.ev.cache_clear();g.ab.cache_clear()
    return ans

def strict(orig):
    t=[[[[0,[1]]],[[0,0]]],[[[0,0]],[[0]]]]
    g=Net(t)
    n=external(t) if orig else None
    for step,(i,j,r,w,_,_,bit) in enumerate(g.run(),1):
        if n:
            assert n._pick_pair('fifo',None)==(i,j)
            if r=='beta':
                assert n.evaluator.eval_beta_is_slot0(n.mate['port',i,0][1])==bit
            assert n.step_pair(i,j)==r
        if step==32:
            assert (i,j,r,g.ab(w),g.ev(w))==(66,60,'beta',(0,0),3/4)
            assert g.d(w)=='[x]XXxx[X]x[[x]X]XXx'
            print('strict',step,i,j,g.ab(w),g.ev(w),g.d(w))
    assert step==38

if __name__=='__main__':
    assert __debug__
    orig='--external' in sys.argv
    strict(orig)
    rng=random.Random(448)
    for m in [1,2,3,4,8,16]:
        samples=product((0,1),repeat=m*m) if m<=2 else ([rng.randrange(2) for _ in range(m*m)] for _ in range(2))
        for k,z in enumerate(samples,1):
            stat=verify([z[i:i+m]for i in range(0,m*m,m)],orig)
        print('N samples init prefix cut total',m,k,*stat,flush=True)
