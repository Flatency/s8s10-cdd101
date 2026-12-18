"""Online prefix reducer. No role initialization, family parameter, or syntax test."""
import sys
from pathlib import Path
from collections import Counter
from persistent import Index
from trees import Forest
LAB=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(LAB),str(LAB/'Dynamic')]
from Dynamic.test import Online
from peak import Solver

class Oracle:
    def __init__(self,words,size,strict=False,limit=64,tree_limit=64):
        self.index=Index(words,limit,size)
        self.forest=Forest(words,tree_limit,size)
        self.strict=strict
        self.extra=Solver(words)
        self.stats=Counter()
    def answer(self,kind,result,args):
        if result is not None:
            self.stats[kind]+=1
            return result==0 if kind=='fan' else result<=0
        self.stats['gap_'+kind]+=1
        if self.strict:raise ValueError((kind,args,'unresolved'))
        z=getattr(self.forest,kind)(*args)
        if z is not None:
            self.stats['tree_'+kind]+=1
            return z==0 if kind=='fan' else z<=0
        self.stats['peak_'+kind]+=1
        return self.extra.decide(*args) if kind=='fan' else self.extra.beta(*args)
    def decide(self,a,w,b):
        return self.answer('fan',self.index.fan(a,w,b),(a,w,b))
    def beta(self,w):
        return self.answer('beta',self.index.beta(w),(w,))

class Machine(Online):
    def __init__(self,t,mode='fifo',seed=42,strict=False,limit=64,tree_limit=64):
        super().__init__(t,mode,seed)
        self.s=Oracle(self.words,self.nid,strict,limit,tree_limit)
