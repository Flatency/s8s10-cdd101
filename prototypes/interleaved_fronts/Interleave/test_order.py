"""Compare online decisions to the exact native evaluator, including all PN signs."""
from hybrid import Hybrid, alt, Counter, sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'Cheap'))
import check as reference
sys.path[:0]=[str(Path(__file__).resolve().parents[1]/d) for d in ('Strands',)]
from reflections import COUNTEREXAMPLE, direct, sample, old_ld as TERM

def test():
    records=[(direct,297),(sample,787),(TERM,739),(COUNTEREXAMPLE,69)]
    c=Counter()
    for t,n in records:
        g,_=reference.verify(t,n)
        print('witness',n,g.counts(),dict(g.s.stats))
        c.update(g.s.stats)
    print('four witnesses',dict(c))

if __name__=='__main__':
    assert __debug__
    sys.setrecursionlimit(6000)
    reference.Machine=Hybrid
    test()
    for m in (2,3,4,8,16,32):alt(m)
    for bit,n,last in [(0,51,(106,100,1)),(1,58,(107,122,-1))]:
        t = [reference.D,[[0,[[1,[[bit,1-bit]]]]]]]
        g,z=reference.verify(t,n)
        assert z==last
        print('opposite comparisons',z,dict(g.s.stats))
    reference.omega()
    print('random',flush=True)
    for big in ([False,True] if '--long' in sys.argv else [False]):
        reference.trials(big)
