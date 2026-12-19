"""AltS1 m>=2, all APP and nfrc. Standalone streaming reduction.

Both modes output every beta bit as well as every rule, without inspecting
any point or wire expression. keep=True retains a lossless signed wire DAG.
"""
from pathlib import Path
from collections import Counter,deque
import json,sys,random
from time import perf_counter
from bits import initial,branch,children,totals,ann

TERMS=json.loads((Path(__file__).resolve().parents[1]/'AltShape/terms.json').read_text())
AUX={'L':'+-','A':'-+','P':'--','N':'++','+':'','-':'','H':'-','K':'+'}
TAGS=dict(zip('LAPN+-HK',('lam','app','dupPos','dupNeg','eraPos','eraNeg','nfrcPos','nfrcNeg')))

def blocks(m,plan=None):
    if m<2: raise ValueError('This specialization requires m>=2.')
    plan=tuple(k%2 for k in range(m)) if plan is None else tuple(plan)
    if len(plan)!=m or any(x not in (0,1) for x in plan):raise ValueError(plan)
    return plan

def source(m,plan=None):
    t=TERMS['BASE2']
    for i in blocks(m,plan):
        t=[TERMS['B0101' if i else 'B68'],[0,t]]
    c=TERMS['C2']
    return [[[[t,c],c]],[c,TERMS['F0R']]]

def expected(m,d=None):
    if d is None:d=m//2
    return (8*m*m+73*m-4+33*(m-d)+132*d,2*m*m+20*m-5+2*(m-d),9*m-6)

class Net:
    def __init__(self,m,mode='fifo',seed=42,keep=False,plan=None):
        if mode not in ('fifo','lifo','random'): raise ValueError(mode)
        if m<2: raise ValueError(m)
        self.mode=mode
        self.rand=random.Random(seed)
        self.todo=deque() if mode=='fifo' else []
        self.nodes={}
        self.nid=0
        self.mate={}
        self.keep=keep
        self.words=[('id',),('X',)]
        self.rules=Counter()
        plan=blocks(m,plan)
        self.compile(source(m,plan))
        self.role=dict(enumerate(initial(plan)))
        assert len(self.role)==self.nid
        self.positive=0

    def make(self,t,*args):
        if not self.keep:return 0
        self.words.append((t,*args))
        return len(self.words)-1
    def cat(self,w,v):
        if not w or not v:return w or v
        if w==-v:return 0
        return self.make('cat',w,v)
    def shift(self,k):
        return 0 if not k or not self.keep else -1 if k==1 else self.make('raise0',k)
    def new(self,t,o=None,w=0):
        i=self.nid
        self.nid+=1
        self.nodes[i]=(t,i if o is None and t in 'PN' else o,w)
        return i
    def link(self,a,b,w):
        if a==b:return
        assert a not in self.mate and b not in self.mate
        self.mate[a]=b,w
        self.mate[b]=a,-w
        if not a[1] and not b[1] and a[0]>=0 and b[0]>=0:
            i,j=a[0],b[0]
            if self.nodes[i][0] not in 'LP+H':i,j=j,i
            assert self.nodes[i][0] in 'LP+H' and self.nodes[j][0] not in 'LP+H'
            self.todo.append((i,j))
    def splice(self,arcs,compile_=False):
        adj={}
        for a,b,w in arcs:
            if not compile_ and a[0]>=-1 and b[0]>=-1:
                self.link(a,b,w)
                continue
            adj.setdefault(a,[]).append((b,w))
            adj.setdefault(b,[]).append((a,-w))
        visited=0
        for a in adj:
            if a[0]<-1 or a in self.mate:continue
            prev=a
            (cur,w),=adj[a]
            while cur[0]<-1:
                visited+=1
                x,y=adj[cur]
                dest,v=y if x[0]==prev else x
                prev,cur=cur,dest
                w=self.cat(w,v)
            self.link(a,cur,w)
        if hasattr(self,'unused_sockets'):
            self.unused_sockets+=sum(k[0]<-1 for k in adj)-visited

    def compile(self,t):
        # Postorder traversal. The family has bounded lambda depth.
        stack=[(t,False)]
        values=[];arcs=[];fresh=-2
        while stack:
            u,done=stack.pop()
            if isinstance(u,int):
                values.append(((fresh,0),{u:((fresh,0),0)}))
                fresh-=1
            elif not done:
                stack.append((u,True))
                stack.extend((v,False) for v in reversed(u))
            elif len(u)==1:
                body,vs=values.pop()
                i=self.new('L')
                arcs.append(((i,2),body,0))
                port,k=vs.pop(0) if 0 in vs else ((self.new('-'),0),0)
                arcs.append(((i,1),port,self.shift(k)))
                values.append(((i,0),{j-1:(p,h+1) for j,(p,h) in vs.items()}))
            else:
                arg,va=values.pop();fn,vf=values.pop()
                i=self.new('A')
                arcs.extend([((i,0),fn,0),((i,1),arg,0)])
                vs={k:q for k,q in vf.items() if k not in va}
                for j,(p,k) in va.items():
                    if j in vf:
                        q,h=vf[j];d=self.new('N',w=self.shift(j))
                        arcs.extend([((d,1),q,self.shift(h)),((d,2),p,self.shift(k))])
                        vs[j]=((d,0),0)
                    else:vs[j]=(p,k)
                values.append(((i,2),vs))
        (root,fv),=values
        assert not fv
        d=self.new('K')
        arcs.extend([((-1,0),(d,1),0),((d,0),root,0)])
        self.splice(arcs,True)

    def step(self):
        q=self.todo
        if self.mode=='random':
            a=self.rand.randrange(len(q))
            q[a],q[-1]=q[-1],q[a]
        i,j=q.popleft() if self.mode=='fifo' else q.pop()
        a,o,wa=self.nodes.pop(i)
        b,p,wb=self.nodes.pop(j)
        dest,w=self.mate.pop((i,0));del self.mate[j,0]
        assert dest==(j,0)
        arcs=[]
        def aux(x,k):return (-x-2,k)
        for x,t in ((i,a),(j,b)):
            for k in range(1,len(AUX[t])+1):
                if (x,k) not in self.mate:continue
                (y,h),v=self.mate.pop((x,k));del self.mate[y,h]
                arcs.append((aux(x,k),aux(y,h) if y in (i,j) else (y,h),v))
        l,r=[aux(i,k) for k in (1,2)],[aux(j,k) for k in (1,2)]
        def patch(x,y,v=0):arcs.append((x,y,v))
        rule=TAGS[a]+'_'+TAGS[b]
        ab=a+b
        roles=self.role.pop(i),self.role.pop(j)
        start=self.nid
        bit=branch(*roles) if ab=='LA' else None
        if a=='+' or b=='-':
            ends,t=(r,b) if a=='+' else (l,a)
            for x,pol in zip(ends,AUX[t]):patch(x,(self.new(pol),0))
        elif ab in ('LA','HK') or (ab=='PN' and ann(*roles)):
            rule={'LA':'beta','HK':'nfrc_ann','PN':'dup_ann'}[ab]
            v=self.make('bridge',w,bit) if ab=='LA' else w
            for t in range(len(AUX[a])):patch(l[t],r[t],v)
        elif ab=='LK':
            h=self.new('L');x=self.new('H');y=self.new('K')
            patch((h,0),r[0],w);patch(l[0],(x,0));patch(l[1],(y,0))
            patch((x,1),(h,1));patch((y,1),(h,2))
        elif a=='H':
            h=self.new(b,p,wb);patch(l[0],(h,0),w)
            for k,pol in enumerate(AUX[b]):
                v=self.new('H' if pol=='+' else 'K')
                patch((v,0),r[k]);patch((h,k+1),(v,1))
        elif ab=='PK':
            h,g=self.new('K'),self.new('K');v=self.new('P',o,wa)
            patch(l[0],(h,0));patch(l[1],(g,0));patch((v,0),r[0],w)
            patch((h,1),(v,1));patch((g,1),(v,2))
        else:
            assert ab in ('PN','PA','LN')
            if ab=='PN':
                rule='dup_comm'
                u,v=self.cat(wb,-w),self.cat(wa,w)
                cs=[self.new('N',p,u) for _ in range(2)]
                fs=[self.new('P',o,v) for _ in range(2)]
            elif ab=='PA':
                rule='dup_app'
                v=self.cat(wa,w)
                cs=[self.new('A') for _ in range(2)]
                fs=[self.new(tag,o,v) for tag in 'NP']
            else:
                rule='dup_lam'
                v=self.cat(self.shift(1),self.make('lift',self.cat(wb,-w)))
                cs=[self.new('L') for _ in range(2)]
                fs=[self.new(tag,p,v) for tag in 'PN']
            for k in range(2):
                if ab=='LN':
                    patch((cs[k],0),r[k],w);patch(l[k],(fs[k],0))
                    for t in range(2):patch((fs[k],t+1),(cs[t],k+1))
                else:
                    patch(l[k],(cs[k],0),w if ab=='PA' else 0)
                    patch((fs[k],0),r[k])
            if ab!='LN':
                for k in range(2):
                    for t in range(2):patch((cs[k],t+1),(fs[t],k+1),w if ab=='PN' else 0)
        self.splice(arcs)
        newroles=children(rule,*roles)
        for k in range(start,self.nid):
            self.role[k]=newroles[k-start] if k-start<len(newroles) else '0'
        if bit:self.positive+=1
        self.rules[rule]+=1
        return i,j,rule,w,o,p,bit
    def run(self):
        while self.todo:yield self.step()
    def counts(self):return sum(self.rules.values()),self.rules['dup_ann'],self.rules['dup_comm']

if __name__=='__main__':
    for m in map(int,sys.argv[1:]):
        for mode in ('fifo','lifo','random'):
            start=perf_counter()
            net=Net(m,mode)
            for _ in net.run():pass
            assert net.counts()==expected(m),(m,net.counts(),expected(m))
            assert (net.rules['beta'],net.positive)==totals(m)
            print(m,mode,net.counts(),totals(m),len(net.nodes),round(perf_counter()-start,3),flush=True)
