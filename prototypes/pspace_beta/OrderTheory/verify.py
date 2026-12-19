"""Replay the closed terms from reduction.py in the actual signed-wire net."""
import sys
from fractions import Fraction as Q
from functools import cache
from itertools import product
import random
from reduction import LAB, qbf, source, schedule
sys.path.insert(0,str(LAB / 'BetaGeneral'))
from general import Net


def full_truth(prefix, t):
    def ev(a,env):
        if type(a) is bool:
            return a
        if type(a) is int:
            return env[a]
        if a[0]=='!':
            return not ev(a[1],env)
        x,y = ev(a[1],env),ev(a[2],env)
        return x and y if a[0]=='&' else x or y
    row = [ev(t,env[::-1]) for env in product((False,True),repeat=len(prefix))]
    for q in reversed(prefix):
        row = [(all if q=='A' else any)(row[i:i+2]) for i in range(0,len(row),2)]
    value, = row
    return value


def signed_point(p,out):
    """Independent exact evaluator for the two normalized F generators."""
    @cache
    def ev(i,x):
        assert 0<=x<=1
        if abs(i)<=2:
            width = Q(1,abs(i))
            if x>=width:
                return x
            y = x/width
            if i>0:
                return width*(y/2 if y<=Q(1,2) else y-Q(1,4) if y<=Q(3,4) else 2*y-1)
            return width*(2*y if y<=Q(1,4) else y+Q(1,4) if y<=Q(1,2) else (1+y)/2)
        a,b = p.ops[abs(i)]
        if i<0:
            a,b = -b,-a
        return ev(b,ev(a,x))
    y = ev(out,Q(1,2))
    ev.cache_clear()
    return y


def primitive_words(words,w,level=0):
    """Expand only the short residual pieces needed by the high-ray checker."""
    tag,*args = words[abs(w)]
    if tag=='id':
        return
    if tag=='X':
        yield level,w>0
    elif tag=='raise0':
        for _ in range(args[0]):
            yield level,w<0
    elif tag=='lift':
        yield from primitive_words(words,args[0] if w>0 else -args[0],level+1)
    else:
        if tag=='cat':
            a,b = args
            parts = ((a,level),(b,level))
        else:
            assert tag=='bridge'
            u,bit = args
            parts = ((1,level),(u,level)) if bit else ((u,level+1),(1,level))
        if w<0:
            parts = [(-e,l) for e,l in reversed(parts)]
        for e,l in parts:
            yield from primitive_words(words,e,l)


def check_high_ray(g,expr):
    """Exact PL certificate for identity on [1,infty); no syntax assumptions."""
    # Flatten cat only. A previously proven identity may be skipped if its
    # input for t=1 is at least one. Monotonicity then covers all t>=1.
    todo = [expr]
    keep = []
    while todo:
        w = todo.pop()
        if not w:
            continue
        if abs(w) in g.proven:
            v = Q(1)
            for h in keep:
                v = g.ev(h,v)
            assert v>=1
            continue
        tag,*args = g.words[abs(w)]
        if tag=='cat':
            a,b = args
            todo.extend((b,a) if w>0 else (-a,-b))
        elif keep and keep[-1]==-w:
            keep.pop()
        else:
            keep.append(w)

    # The terminal ray has slope 1. Insert the preimages of every new kink.
    knots = [(Q(1),Q(1))]
    for w in keep:
        for level,shrink in primitive_words(g.words,w):
            for cut in (level,level+(2 if shrink else 1)):
                if cut<=knots[0][1]:
                    continue
                for j,(s,u) in enumerate(knots):
                    if cut==u:
                        break
                    if cut<u:
                        r,v = knots[j-1]
                        knots.insert(j,(r+(s-r)*(cut-v)/(u-v),Q(cut)))
                        break
                else:
                    s,u = knots[-1]
                    knots.append((s+cut-u,Q(cut)))
            def move(t):
                y = t-level
                if y<=0:
                    return t
                if shrink:
                    return level+y/2 if y<=2 else t-1
                return level+2*y if y<=1 else t+1
            knots = [(s,move(t)) for s,t in knots]
    assert all(s==t for s,t in knots), (expr,knots)
    g.proven.add(abs(expr))


class CertifiedNet(Net):
    """Same Fraction semantics, skipping only occurrences with exact certificates."""
    def __init__(self,t):
        self.proven = set()
        super().__init__(t)
        self.certs = 0
    def _ev(self,w,x=Q(1)):
        if x>=1 and abs(w) in self.proven:
            return x
        return super()._ev(w,x)


def replay(prefix,matrix,exact=False,strict=False):
    truth = full_truth(prefix,matrix)
    p,o = qbf(prefix,matrix,strict)
    point = signed_point(p,o)
    assert point==((Q(7,16) if strict else Q(1,2)) if truth else Q(9,16)), (prefix,matrix,point,truth)
    gates,depth = p.layered(o)
    term,order = source(gates,depth)
    trace = [(pair,role) for _,pair,role in schedule(term,order)]
    cls = Net if exact else CertifiedNet
    answer = None
    for k,(g,(i,j),role) in enumerate(schedule(term,order,cls),1):
        if k==1:
            n = g.nid
            let_apps = {idx for idx,kind in zip(
                (idx for idx,(kind,_,_) in g.nodes.items() if kind=='A'), order,strict=True)
                if type(kind) is tuple}
        if k<=len(trace):
            assert trace[k-1]==((i,j),role)
        if j in let_apps and not exact:
            (r,h),main = g.mate[j,1]
            assert not main and h==0 and g.nodes[r][0]=='L'
            (s,l),v = g.mate[r,1]
            assert (s,l)==(r,2)
            check_high_ray(g,v)
            g.certs += 1
        if role=='test':
            assert k==len(trace) and answer is None
            answer = g.ev(g.mate[i,0][1])
            assert g.ab(g.mate[i,0][1])==(0,0)
            assert answer==2*point
    assert k==len(trace)+2 and answer is not None
    assert g.rules['dup_comm']==0 and g.rules['dup_lam']==g.rules['dup_ann']
    assert exact or g.certs==len(gates)
    print('strict' if strict else 'base','raw' if exact else 'cert',prefix,matrix,'SLP',len(p.ops)-1,'layered',len(gates),
          'depth',depth,'init',n,'total',k,'ANN',g.rules['dup_ann'],
          'test',trace[-1][0],answer,truth,flush=True)
    g.ev.cache_clear()
    g.ab.cache_clear()


def direct_generators():
    for idx in (1,-1,2,-2):
        t,roles = source([('gen',idx)],0)
        app_id = None
        for g,(i,j),kind in schedule(t,roles,Net):
            if app_id is None:
                apps = [k for k,(typ,_,_) in g.nodes.items() if typ=='A']
                app_id = apps[roles.index(('let',0))]
            if j==app_id:
                (r,h),w = g.mate[j,1]
                assert (h,w)==(0,0)
                (s,l),v = g.mate[r,1]
                assert (s,l)==(r,2)
                for m in range(257):
                    x = Q(m,256)
                    z = x*abs(idx)
                    y = z if z>=1 else z/2 if z<=Q(1,2) else z-Q(1,4) if z<=Q(3,4) else 2*z-1
                    assert g.ev(v if idx>0 else -v,x/32)==y/(32*abs(idx))
                for u in (Q(1),Q(3,2),Q(2),Q(5),Q(21)):
                    assert g.ev(v,u)==u
                g.ev.cache_clear()
                break
        else:
            raise AssertionError('missing let')
    print('all four UTLC constants checked at 257 low and 5 high points each')


def random_formulas():
    rng = random.Random(23)
    count = 0
    for n in range(1,5):
        def sample(h):
            if not h:
                return rng.randrange(n)
            if rng.randrange(3)==0:
                return ('!',sample(h-1))
            return (rng.choice('&|'),sample(h-1),sample(h-1))
        for _ in range(10):
            qs = ''.join(rng.choice('AE') for i in range(n))
            t = sample(3)
            y = signed_point(*qbf(qs,t))
            assert y==(Q(1,2) if full_truth(qs,t) else Q(9,16)),(qs,t,y)
            count += 1
    print(count,'independent group/Boolean tests, up to four quantified variables')


if __name__=='__main__':
    assert __debug__
    sys.setrecursionlimit(20000)
    direct_generators()
    random_formulas()
    for q in ('A','E'):
        replay(q,0,True)
    eq = ('|',('&',0,1),('&',('!',0),('!',1)))
    for q in ('AE','EA'):
        replay(q,eq)
        replay(q,eq,strict=True)
