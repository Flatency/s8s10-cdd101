"""Exact dependency tree sizes and strict rebasing. IDs need not be contiguous."""
from virtual import Cost,direct,sample,TERM,COUNTEREXAMPLE

class Tree:
    """Cost semiring for following the wires. We count all occurrences and
    keep a mask of their support. In particular costs are not set cardinalities.
    """
    def __init__(self,n=0,mask=0):
        self.n=n
        self.mask=mask
    def __add__(self,other):
        if isinstance(other,int):return Tree(self.n+other,self.mask)
        return Tree(self.n+other.n,self.mask | other.mask)
    __radd__=__add__

class Marked(Cost):
    def zero(self):
        self.price=dict.fromkeys(self.mate,Tree())
    def splice(self,arcs,compile_=False):
        if not compile_:
            self.amount=Tree(self.amount.n,self.amount.mask | 1<<self.event)
        super().splice(arcs,compile_)

def clear(g):
    g.ev.cache_clear()
    g.ab.cache_clear()

def replay(t,n):
    g=Marked(t)
    initial=g.nid
    ready=set(g.todo)
    rows=[]
    for k in range(n):
        pair=g.todo[0]
        g.event=k
        rule,sign,created=g.fire(*pair)
        rows.append((pair,rule,sign,created))
    assert sign is not None
    size=g.amount.n
    keep=[k for k in range(n) if (g.amount.mask >> k)&1]
    clear(g)
    def run(order,rebase):
        z=Marked(t)
        rename={i:i for i in range(initial)}
        for h,k in enumerate(order):
            (i,j),r,s,ids=rows[k]
            z.event=k
            u,v,new=z.fire(rename[i],rename[j])
            assert (r,s)==(u,v)
            rename.update(zip(ids,new,strict=True))
            if h==0 and rebase:z.zero()
        c=z.amount.n
        clear(z)
        return c

    assert run(keep,False)==size
    candidates=[k for k in keep if rows[k][0] in ready and rows[k][1]=='beta']
    assert candidates
    k=candidates[-1]
    order=[k]+[h for h in keep if h!=k]
    assert run(order,False)==size
    smaller=run(order,True)
    assert smaller<size
    print('prefix',n,'pruned',len(keep),'moved beta',k+1,
          'tree',size,'after rebase',smaller)

if __name__=='__main__':
    assert __debug__
    for t,n in ((direct,297),(sample,787),(TERM,739),(COUNTEREXAMPLE,69)):
        replay(t,n)
