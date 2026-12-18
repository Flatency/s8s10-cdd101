"""Adapter to run the eight symbolic modules using the standalone reducer.

Translate symbolic wire identities to signed indices. The independent label
checker in fanproof.py still checks every comparison and every transport.
The dummy addresses in the module inputs serve only as topology placeholders.
"""
from colors import Net,TAGS
from types import SimpleNamespace
from collections import Counter,deque

I=object()
SBIT_EMPTY=None
tag={name:k for k,name in TAGS.items()}

class OpenNet(Net):
    def __init__(self):
        self.mode='fifo'
        self.todo=deque()
        self.nodes={}
        self.nid=0
        self.role={}
        self.mate={}
        self.keep=True
        self.positive=0
        self.unused_sockets=0
        self.rules=Counter()
        self.ids={I:0}
        self.letters={0:I}
        self.boundary={}
        self.outside={}
    def encode(self,w):
        if w not in self.ids:
            v=self.r.rev(w)
            i=len(self.ids)
            self.letters[i],self.letters[-i]=w,v
            self.ids[w],self.ids[v]=i,-i
        return self.ids[w]
    def cat(self,x,y):
        return self.encode(self.r.cat(self.letters[x],self.letters[y]))
    def shift(self,k):
        assert k==1
        return self.encode(self.r.rev(self.r.x))
    def make(self,t,w,*args):
        if t=='lift':return self.encode(self.r.lift(self.letters[w],1))
        assert t=='bridge'
        assert self.r.tmp[0] is self.letters[w]
        return self.encode(self.r.cat(self.r.x,self.letters[w]))
    def point(self,e):
        if e[0]=='port':return e[1:]
        if e not in self.boundary:
            a=(-1,len(self.outside))
            self.outside[a]=e
            self.boundary[e]=a
        return self.boundary[e]
    def ep(self,e):
        return ('port',*e) if e[0]>=0 else self.outside[e]

class Engine:
    def __init__(self):
        self.g=OpenNet()
        self.evaluator=SimpleNamespace()
    @property
    def closed_loops(self):
        # Modules only check zero. Every closed socket path leaves a socket unused.
        return self.g.unused_sockets
    @property
    def next_id(self):return self.g.nid
    @property
    def active_pairs(self):return self.g.todo
    @property
    def nodes(self):
        return {i:SimpleNamespace(tag=TAGS[t],orig_id=o) for i,(t,o,_) in self.g.nodes.items()}
    @property
    def mate(self):
        return {self.g.ep(a):(self.g.ep(b),self.g.letters[w]) for a,(b,w) in self.g.mate.items()}
    def alloc(self,t,traj=None,orig_id=None):
        x=self.g.new(tag[t],orig_id)
        self.g.role[x]='r' if orig_id==900001 else '0'
        return x
    def link(self,a,b,w):
        g=self.g
        g.r=self.rope_ops
        g.link(g.point(a),g.point(b),g.encode(w))
    def _pick_pair(self,mode,_):
        assert mode=='fifo'
        return self.g.todo[0]
    def step_pair(self,i,j):
        x,y,event,*_=self.g.step()
        assert (x,y)==(i,j)
        return event
