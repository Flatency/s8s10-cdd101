"""Skip every beta decision, evaluating points only at PN.
CPython, single threaded. Retain an exact DAG of the *modified* wires.
"""
from fractions import Fraction
from pathlib import Path
import sys
lab = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(lab/'BetaGeneral')]
from general import Net, colors


def observe(g):
    i, j = g.todo[0]
    a, _, u = g.nodes[i]
    b, _, v = g.nodes[j]
    if a+b != 'PN':
        return None
    x, y = g.ev(g.mate[i,0][1],g.ev(u)), g.ev(v)
    return (x>y)-(x<y)


class Skip(Net):
    def make(self, op, *args):
        if op == 'bridge':
            return self.cat(super().make('lift', args[0]), 1)
        return super().make(op, *args)

    def step(self):
        answer = observe(self)
        old = colors.branch, colors.ann
        try:
            colors.branch = lambda *_: False  # unused by make()
            colors.ann = lambda *_: answer == 0
            i,j,rule,*_ = colors.Net.step(self)
        finally:
            colors.branch, colors.ann = old
        return i,j,rule,answer

    def clear_loop(self, i):
        """Caller supplies the high-ray certificate. This function does not test it."""
        assert self.nodes[i][0]=='L'
        assert self.mate[i,1][0]==(i,2)
        self.mate[i,1]=(i,2),0
        self.mate[i,2]=(i,1),0


def test(t, limit):
    native, fast = Net(t), Skip(t)
    points = []
    for n in range(limit):
        assert fast.todo==native.todo
        if not native.todo:
            break
        pn = observe(native)
        if pn is not None:
            i,j = fast.todo[0]
            points.append(fast.ev(fast.mate[i,0][1],fast.ev(fast.nodes[i][2])))
        calls = fast.ev.cache_info()
        i,j,r,p = fast.step()
        if pn is None:
            assert calls == fast.ev.cache_info()
        assert p == pn and (i,j,r)==native.step()[:3]
        assert native.nid==fast.nid and native.rules==fast.rules
    assert native.todo==fast.todo and native.mate.keys()==fast.mate.keys()
    assert all(native.mate[k][0]==fast.mate[k][0] for k in fast.mate)
    assert all(w[0]!='bridge' for w in fast.words)
    print('steps, ANN, COMM',fast.counts(),'beta skipped',fast.rules['beta'],
          'finished',not fast.todo,flush=True)
    for g in (native,fast):
        g.ev.cache_clear()
        g.ab.cache_clear()
    return points


def loop():
    # Prepare Fc inside W(D)(Fc I) at the two internal redexes before
    # applying Fc to I. Use *native* bridges before the optional replacement.
    I,D=[0],[[0,0]]
    Fc=[[[[0,I]],[1]]]
    a=Net([[[D],I],[Fc,I]])
    b=Net(a.t)
    lam=[i for i,(kind,*_) in a.nodes.items() if kind=='L']
    outer=lam[-2]
    for g in (a,b):
        for _ in range(2):
            app=g.mate[outer,2][0][0]
            redex=(g.mate[app,0][0][0],app)
            g.todo.remove(redex)
            g.todo.appendleft(redex)
            assert g.step()[2]=='beta'
        assert g.mate[outer,1][0]==(outer,2)
        assert g.ev(g.mate[outer,1][1],Fraction(3,4))==Fraction(1,2)
    Skip.clear_loop(b,outer)
    pts=[]
    while a.todo:
        assert a.todo==b.todo and observe(a)==observe(b)
        if observe(a) is not None:
            i,j=a.todo[0]
            pts.append(tuple(g.ev(g.nodes[j][2]) for g in (a,b)))
        assert a.step()[:3]==b.step()[:3]
    assert not b.todo and pts==[(Fraction(11,8),Fraction(5,4))]
    print('live loop cleared, ANN coordinates',pts)


if __name__=='__main__':
    assert __debug__
    sys.setrecursionlimit(20000)
    loop()
    D=[[0,0]]
    test([D,D],180)
    test([[D,[[[0,[0,1]]]]],D],140)
    for i in (0,1):
        test([D,[[0,[[1,[[i,1-i]]]]]]],120)
    if '--pspace' in sys.argv:
        sys.path.insert(0,str(lab.parent/'pspace_beta'/'OrderTheory'))
        from reduction import compile_case
        for q in ('A','E'):
            t,_=compile_case(q,0,True)
            test(t,100000)
