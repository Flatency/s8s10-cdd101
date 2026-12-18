"""Direction-free certificates on real closed terms. See Bounds.md."""
import sys
from pathlib import Path
from collections import Counter
lab=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(lab/d) for d in ('Cheap','BetaGeneral','Strands')]
from order import Machine, colors, Budget
from general import Net
from reflections import D, COUNTEREXAMPLE, direct, sample, old_ld as TERM

class Chart:
    def __init__(self,nodes,slot):
        self.slot=slot
        self.name={i:i for i,(k,*_) in nodes.items() if k=='N'}
        self.act={}
        self.neq=set()
        self.above=set()
        self.parent={}
        self.size={}
    def find(self,x):
        while x in self.parent:x=self.parent[x]
        return x
    def union(self,x,y):
        x,y=self.find(x),self.find(y)
        if x==y:return
        if self.size.get(x,1)<self.size.get(y,1):x,y=y,x
        self.parent[y]=x
        self.size[x]=self.size.get(x,1)+self.size.get(y,1)
    def move(self,h,l):
        # Two different involutions. A conditional move can also fix l.
        if (h,l) not in self.act:
            y=-1-len(self.act)
            self.act[h,l]=y
            self.act[h,y]=l
        return self.act[h,l]
    def update(self,i,j,first,g,z,sign=None):
        x,y=self.name.pop(i,None),self.name.pop(j,None)
        if z=='dup_comm':
            if sign is None:
                xx,yy=self.move(('conditional',y),x),self.move(('conditional',x),y)
            elif sign>0:
                xx,yy=x,self.move(('known',x),y)
                self.above.update([(x,y),(x,yy)])
            else:
                xx,yy=self.move(('known',y),x),y
                self.above.update([(y,x),(y,xx)])
            for a in [x,xx]:
                for b in [y,yy]:
                    assert a!=b
                    self.neq.update([(a,b),(b,a)])
            for base,u,v in [(first,y,yy),(first+2,x,xx)]:
                self.name[base+self.slot]=u
                self.name[base+1-self.slot]=v
        elif z=='dup_ann':
            # An actual ANN, even when proved in the other chart.
            if self.find(x)!=self.find(y):g.stats['unions']+=1
            self.union(x,y)
        else:
            for h in range(first,g.nid):
                if g.nodes[h][0] in 'PN':
                    self.name[h]=x if x is not None else y
                    assert self.name[h] is not None

class Unknown(Exception):pass

class Lazy(Machine):
    def __init__(self,t,mode='fifo',seed=42,limit=256):
        super().__init__(t,mode,seed,limit=limit,strict=True)
        self.keep=limit is not None
        self.charts=[Chart(self.nodes,s) for s in (0,1)]
        self.stats=Counter()
        self.last_sign=None
    def ask(self,i,j):
        if self.nodes[i][1]!=self.nodes[j][1]:return True,'origin'
        for c in self.charts:
            p,q=c.name[i],c.name[j]
            if p==q:return False,'symbol'
            if c.find(p)==c.find(q):return False,'learned'
            if (p,q) in c.neq:return True,'cross'
        return None,'open'
    def step(self):
        mode=self.mode
        if mode=='random':
            k=self.rand.randrange(len(self.todo))
            self.todo[k],self.todo[-1]=self.todo[-1],self.todo[k]
            self.mode='lifo'
        i,j=self.todo[0 if mode=='fifo' else -1]
        a,_,u=self.nodes[i]
        b,_,v=self.nodes[j]
        sign=None
        self.role[i]=self.role[j]='0'
        if a+b=='PN':
            comm,why=self.ask(i,j)
            for c in self.charts:
                p,q=c.name[i],c.name[j]
                if (p,q) in c.above:sign=1
                if (q,p) in c.above:sign=-1
            if sign is not None:
                self.stats['direction']+=1
                assert comm
            elif comm is not False and self.keep:
                try:
                    sign=self.s.order(u,self.mate[i,0][1],v)
                    if comm is None:
                        comm,why=bool(sign),'geometry'
                    else:assert sign
                except Budget:
                    self.stats['skipped' if comm is not None else 'failure']+=1
            if comm is None:raise Unknown((i,j))
            self.stats[why]+=1
            if comm:self.role[j]='r'
            else:sign=0
        self.last_sign=sign
        first=self.nid
        z=colors.Net.step(self)
        self.mode=mode
        if self.keep and a+b in ('PA','LN'):self.s.mark(self.nodes[first+2][2],a+b=='PA')
        for c in self.charts:c.update(i,j,first,self,z[2],sign)
        return z[:3]

def run(t,n,ref=None,mode='fifo',cls=Lazy):
    g=cls(t,mode)
    if ref is None:ref=Net(t)
    try:
        for k in range(n):
            if not g.todo:break
            z=g.step()
            if isinstance(ref,Net):
                ref.todo.remove(z[:2]);ref.todo.appendleft(z[:2])
                if g.last_sign is not None:
                    i,j=z[:2]
                    x=ref.ev(ref.mate[i,0][1],ref.ev(ref.nodes[i][2]))
                    y=ref.ev(ref.nodes[j][2])
                    assert g.last_sign==(x>y)-(x<y)
            assert z==ref.step()[:3]
        assert set(g.todo)==set(ref.todo)
        assert {p:q for p,(q,_) in g.mate.items()}=={p:q for p,(q,_) in ref.mate.items()}
        return 'ok',g.counts(),dict(g.stats)
    except Unknown as e:
        return 'unknown',g.counts(),e.args,dict(g.stats)
    finally:
        if isinstance(ref,Net):
            ref.ev.cache_clear();ref.ab.cache_clear()

def trials(n):
    import random
    rng=random.Random(1677)
    def term(k,h):
        if k<2:return rng.randrange(h)
        if k==2 or rng.randrange(4)==0:return [term(k-1,h+1)]
        j=rng.randrange(1,k-1)
        return [term(j,h),term(k-j-1,h)]
    total=Counter()
    for i in range(n):
        t=[term(rng.randrange(8,50),1)]
        for _ in range(rng.randrange(3)):t=[t,[term(rng.randrange(6,14),1)]]
        z=run(t,120,mode=['fifo','lifo','random'][i%3])
        assert z[0]=='ok',z
        total.update(z[2])
        total.update(dict(zip(('steps','ann','comm'),z[1])))
    print('random',n,dict(total))

if __name__=='__main__':
    assert __debug__
    sys.setrecursionlimit(6000)
    for t,n in [(direct,297),(sample,787),(TERM,739),(COUNTEREXAMPLE,69),([D,D],180)]:
        result=run(t,n)
        assert result[0]=='ok'
        print('prefix',n,result)
    for m in (2,3,4,8,16,32,64):
        for mode in ['fifo','lifo','random']:
            result=run(colors.source(m),colors.expected(m)[0],colors.Net(m,mode),mode)
            assert result[:2]==('ok',colors.expected(m))
            print(m,mode,result)
    for budget in (256,512):
        result=run(direct,726,mode='lifo',cls=lambda t,mode:Lazy(t,mode,limit=budget))
        print('budget',budget,result)
        assert (result[0],result[1][0])==(('unknown',725) if budget==256 else ('ok',726))
    trials(5000 if '--long' in sys.argv else 200)
