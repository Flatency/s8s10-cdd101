"""One-front simulation from Proof.md. Every surviving wire pays per patch.
Replay the projection directly on actual weighted ports, without using group
keys as a reduction oracle. Root controls and erasure are simply not selected.
"""
from pathlib import Path
import sys, random
from collections import Counter
lab=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(lab/n) for n in ('BetaGeneral','Strands')]
from general import Net
from reflections import COUNTEREXAMPLE, direct, sample, old_ld as TERM

class Cost(Net):
    def __init__(self,t):
        super().__init__(t)
        self.zero()

    def zero(self):
        self.price=dict.fromkeys(self.mate,0)

    def splice(self,arcs,compile_=False):
        super().splice(arcs,compile_)
        if compile_:return
        adj={}
        for k,(a,b,_) in enumerate(arcs):
            price=self.oldprice[k] if k<len(self.oldprice) else self.amount
            adj.setdefault(a,[]).append((b,price))
            adj.setdefault(b,[]).append((a,price))
        for a in adj:
            if a[0]<-1:continue
            prev=a
            (step,)=adj[a]
            t=0
            while True:
                cur,c=step
                t+=c
                if cur[0]>=-1:break
                left,right=adj[cur]
                prev,step=cur,right if left[0]==prev else left
            assert self.mate[a][0]==cur
            self.price[a]=t

    def fire(self,i,j):
        self.todo.remove((i,j))
        self.todo.appendleft((i,j))
        self.amount=1+self.price[i,0]
        self.oldprice=[]
        used=set()
        for n in (i,j):
            for k in (1,2):
                a=n,k
                if a in self.mate and a not in used:
                    self.oldprice.append(self.price[a])
                    used.add(self.mate[a][0])
        x=self.nodes[i]
        y=self.nodes[j]
        sign=None
        if x[0]+y[0]=='PN':
            p=self.ev(self.mate[i,0][1],self.ev(x[2]))
            q=self.ev(y[2])
            sign=(p>q)-(p<q)
        start=self.nid
        rule=self.step()[2]
        return rule,sign,list(range(start,self.nid))

D=[[0,0]]
I=[0]

def project(t,mode,limit=90):
    # Term D V. The inner value V can already contain active pairs.
    g=Cost(t)
    v=Cost(t)
    root=next(n for n,(a,*_) in g.nodes.items() if a=='K')
    a=g.mate[root,0][0][0]
    fun=g.mate[a,0][0][0]
    val=g.mate[a,1][0][0]
    h=g.mate[fun,1][0][0]
    assert g.nodes[val][0]=='L' and g.nodes[h][0]=='N'
    for z in (g,v):
        assert z.fire(fun,a)[0]=='beta'
        z.zero()
    # Isolate the closed argument before performing the virtual expansion.
    inner={val}
    while True:
        old=len(inner)
        for (n,k),((b,l),w) in g.mate.items():
            if n in inner and b!=h:inner.add(b)
        if len(inner)==old:break
    assert not ({h,root,-1}&inner)
    refs={i:[i] for i in g.nodes if i!=h}
    refs[-1]=[-1]
    front={h}
    for i in sorted(inner):
        j=v.new(*g.nodes[i])
        v.role[j]='0'
        refs[i].append(j)
    # Materialize the two copies in v. The old argument is copy zero.
    for (n,k),((b,l),w) in list(g.mate.items()):
        if n in inner and b in inner and (n,k)<(b,l):
            v.link((refs[n][1],k),(refs[b][1],l),w)
    del v.nodes[h]
    for k in range(3):
        p,_=v.mate.pop((h,k))
        del v.mate[p]
    (entry,inside),w=g.mate[h,0]
    assert entry==val and inside==0
    for s in (0,1):
        port,u=g.mate[h,s+1]
        v.link((refs[val][s],0),port,v.cat(-w,u))
    v.todo=type(v.todo)((i,j) for i,j in v.todo if h not in (i,j))
    v.zero()
    stat=Counter()
    rng=random.Random(9217)

    def check():
        # Go from every copied/external socket to its first non-frontier
        # neighbour, summing the cost of *every* piece of the actual path.
        visited=set()
        for (n,k) in g.mate:
            if n in front:continue
            for copy,x in enumerate(refs[n]):
                p=(x,k)
                side=copy if n in inner else None
                q=(n,k)
                total=0
                depth=0
                while True:
                    total+=g.price[q]
                    (b,l),_=g.mate[q]
                    if b not in front:break
                    depth+=1
                    if l:
                        assert side is None
                        side=l-1
                        q=b,0
                    else:
                        assert side is not None
                        q=b,side+1
                        side=None
                    assert depth<=4*len(front)
                assert (side is not None)==(b in inner)
                u=(refs[b][side or 0],l)
                assert v.mate[p][0]==u
                assert v.price[p]<=total
                visited.add(p)
                stat['wire_ends']+=1
                stat['strict']+=int(v.price[p]<total)
                stat['max_front_path']=max(stat['max_front_path'],depth)
        assert visited==set(v.mate)

    check()
    for n in range(limit):
        choices=[(i,j) for i,j in g.todo if g.nodes[i][0] in 'LP' and g.nodes[j][0] in 'AN']
        if not choices:break
        i,j=choices[0] if mode==0 else choices[-1] if mode==1 else rng.choice(choices)
        r,s,news=g.fire(i,j)
        stat['events']+=1
        if i in front or j in front:
            stat['front']+=1
            if i in front and j in front:
                assert r=='dup_ann'
                front.difference_update((i,j))
                stat['front_ann']+=1
            else:
                edge,cell=(i,j) if i in front else (j,i)
                assert cell in inner
                assert r in ('dup_comm','dup_lam','dup_app')
                if r=='dup_comm':
                    assert (s>0)==(edge==i)
                    stat['front_comm']+=1
                d=2 if r=='dup_comm' and edge==j else 0
                front.remove(edge)
                inner.remove(cell)
                for b in range(2):
                    refs[news[d+b]]=[refs[cell][b]]
                    front.add(news[2-d+b])
                del refs[cell]
        else:
            inside=i in inner
            assert inside==(j in inner)
            if inside:stat['duplicated']+=1
            else:stat['outside']+=1
            for h1 in news:refs[h1]=[]
            for x,y in zip(refs[i],refs[j],strict=True):
                assert v.price[x,0]<=g.price[i,0]
                rr,ss,newv=v.fire(x,y)
                assert (rr,ss)==(r,s)
                for b,l in zip(news,newv,strict=True):refs[b].append(l)
            if inside:
                inner.difference_update((i,j))
                inner.update(news)
            del refs[i],refs[j]
        check()
    for z in g,v:
        z.ev.cache_clear()
        z.ab.cache_clear()
    return stat

if __name__=='__main__':
    assert __debug__
    sys.setrecursionlimit(8000)
    cases=[D,I,[[[0,I],0]],COUNTEREXAMPLE[1],[[[D,D],0]],
           [[0,[D,D]]], [direct], [sample], [TERM], [[0,[D,I]]]]
    c=Counter()
    depth=0
    for v in cases:
        for mode in range(3):
            row=project([D,v],mode)
            depth=max(depth,row.pop('max_front_path'))
            c.update(row)
    assert min(c[k] for k in ('duplicated','front_ann','front_comm','outside','strict'))>0
    print('virtual projections',3*len(cases),'max_front_path',depth,dict(c))
