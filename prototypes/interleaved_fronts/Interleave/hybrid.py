"""Exact PN order with sound, incomplete reflection and path certificates."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'Cheap'))
from order import Machine, Probe, colors, Budget, Counter

class Combined(Probe):
    def order(self,a,w,b):
        if self.decision is not None:
            sign,reason=self.decision
            self.stats[reason]+=1
            return sign
        return super().order(a,w,b)


class Chart:
    def __init__(self,nodes,slot):
        self.slot=slot
        self.names={i:i for i,(k,*_) in nodes.items() if k=='N'}
        self.pool={}
        self.parts={}
        self.arcs={}
        self.next={}

    def reflect(self,x,y):
        # x y x, with each argument itself an involution
        if x==y:return y
        if y in self.parts and self.parts[y][0]==x:
            return self.parts[y][1]
        h=self.pool.setdefault((x,y),-1-len(self.pool))
        self.parts[h]=(x,y)
        return h

    def above(self,x,y,fuel):
        # Entries are checked before expanding any adjacency list.
        if (x,y) in self.arcs:return self.arcs[x,y]
        seen={x}
        queue=[x]
        for u in queue:
            for v in self.next.get(u,()):
                if not fuel:return None
                fuel-=1
                if v==y or (v,y) in self.arcs:return 'path'
                if v not in seen:
                    seen.add(v)
                    queue.append(v)
        return None

    def put(self,h,l,reason):
        assert h!=l and (l,h) not in self.arcs
        if (h,l) not in self.arcs:
            self.arcs[h,l]=reason
            self.next.setdefault(h,[]).append(l)

    def update(self,i,j,start,net,z):
        p,q=self.names.pop(i,None),self.names.pop(j,None)
        if z[2]=='dup_comm':
            high,low,offset=(p,q,0) if z[3]>0 else (q,p,2)
            other=self.reflect(high,low)
            self.put(high,low,'direct')
            self.put(high,other,'sibling')
            self.names[start+offset+self.slot]=low
            self.names[start+offset+1-self.slot]=other
            for t in (0,1):self.names[start+2-offset+t]=high
        elif z[2]!='dup_ann':
            for h in range(start,net.nid):
                if net.nodes[h][0] in 'PN':
                    self.names[h]=p if p is not None else q
                    assert self.names[h] is not None

class Hybrid(Machine):
    def __init__(self,t,mode='fifo',seed=42,limit=256,strict=False,slots=(0,1),fuel=8):
        super().__init__(t,mode,seed,limit,strict)
        self.s=Combined(self.words,limit,strict)
        self.fuel=fuel
        self.charts=[Chart(self.nodes,slot) for slot in slots]

    def decide(self,i,j):
        live=[(g,g.names[i],g.names[j]) for g in self.charts]
        for g,p,q in live:
            if p==q:return 0,'reflection'
        for budget in (0,self.fuel):
            for g,p,q in live:
                for x,y,sign in ((p,q,1),(q,p,-1)):
                    reason=g.above(x,y,budget)
                    if reason:return sign,reason

    def step(self):
        mode=self.mode
        if mode=='random':
            k=self.rand.randrange(len(self.todo))
            self.todo[k],self.todo[-1]=self.todo[-1],self.todo[k]
            self.mode='lifo'
        i,j=self.todo[0 if self.mode=='fifo' else -1]
        self.s.decision=self.decide(i,j) if self.nodes[i][0]+self.nodes[j][0]=='PN' else None
        start=self.nid
        try:
            z=super().step()
        finally:
            self.mode=mode
        for g in self.charts:g.update(i,j,start,self,z)
        return z

def alt(m,limit=256):
    g=Hybrid(colors.source(m),strict=True,limit=limit)
    ref=colors.Net(m)
    try:
        for i,j,r,_ in g.run():
            assert ref.step()[:3]==(i,j,r)
    except Budget:
        print('limit',m,g.counts(),ref.step()[2],dict(g.s.stats))
        return False
    assert not ref.todo
    print('finished',m,g.counts(),dict(g.s.stats))
    return True

if __name__=='__main__':
    for m in (2,3,4,8,16,32):
        alt(m)
