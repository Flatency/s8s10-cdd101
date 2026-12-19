"""Optional historical Sprint 16 differential check of the proposed keys."""
from pathlib import Path
from collections import Counter
import sys
from replay import M,N,PAIRS,target
root = Path(sys.argv[1])
sys.path.insert(0,str(root/'sprint_16'/'03_pure_fplus_10tag_jez_fusion'))
from ls10_fused_proto import LS10FusedNet, App, Var, Lam, church, parse, BIT_EMPTY

class Watch(LS10FusedNet):
    def __init__(self,t):
        super().__init__(enable_fast_path=False,enable_jez_tier2=True)
        self.compile_term(t,placement='allAPP',root_demand='nfrc')
        self.keys={i:(i,i) for i,c in self.nodes.items() if c.tag=='dupNeg'}
        self.pool={}
        self.count=Counter()
        self.first=None
        self.beta=[]
    def step_pair(self,i,j):
        a,b=self.keys.pop(i,None),self.keys.pop(j,None)
        first=self.next_id
        self.count['steps']+=1
        _,w=self.mate['port',i,0]
        x,y=self.nodes[i],self.nodes[j]
        if x.tag=='lam' and y.tag=='app':
            self.beta.append(self._eval(w,(0,BIT_EMPTY))[0]==0)
        if a and b:
            def number(pt):
                slot,bits=pt
                assert bits.length<10000
                # Canonical finite strings end in zero (or are empty).
                # Each is followed by infinitely many ones.
                return slot,self.bits.to_str(bits)+'2'
            p,q=number(self._eval(w,x.iv)),number(y.iv)
            pred=a[0]==b[0]
            fresh=a[1]==b[1]
            if p==q:
                assert x.orig_id==y.orig_id
                self.count['ann']+=1
            else:
                self.count['comm']+=1
                if p<q:self.count['pos_lower']+=1
                if x.orig_id==y.orig_id:self.count['same_origin_comm']+=1
            if pred!=(p==q):self.count['key_error']+=1
            if fresh!=(p==q):
                self.count['fresh_error']+=1
                if not self.first:self.first=(self.count['steps'],i,j,a,b,p==q)
        r=super().step_pair(i,j)
        if a and b:
            assert (r=='dup_ann')==(p==q)
            if p!=q:
                hi,lo=(a,b) if p>q else (b,a)
                for k in range(2):
                    key=self.pool.setdefault((hi[0],lo[0],k),-1-len(self.pool))
                    self.keys[first+k+(0 if p>q else 2)]=(key,-first-k)
                    self.keys[first+k+(2 if p>q else 0)]=hi
        else:
            for v in range(first,self.next_id):
                if self.nodes[v].tag.startswith('dup'):
                    assert a or b
                    self.keys[v]=a or b
        return r

def term(t):
    if isinstance(t,int):return Var(t)
    if len(t)==1:return Lam(term(t[0]))
    return App(term(t[0]),term(t[1]))

def words(n):
    if n==1:yield from (parse('λx.x x'),church(2),parse('λa.(λx.x x)(λy.y a)'))
    for k in range(1,n):
        for x in words(k):
            for y in words(n-k):
                yield App(x,y)

def main():
    for b,t in enumerate((M,N)):
        g=Watch(term(t))
        rules=[g.step_pair(*target(pair,b,0,16)) for pair in PAIRS]
        print(b,rules,g.beta)
        assert g.beta==[True,False,True,False,False]
        assert rules[8:]==['dup_comm','dup_lam',('dup_comm','dup_ann')[b]]
    total=Counter()
    for n in [2,3,4]:
        for t in words(n):
            for s in ['fifo','lifo']:
                g=Watch(t)
                g.run(schedule=s,max_steps=160,measure_heap=False)
                total.update(g.count)
                total['runs']+=1
                if not g.active_pairs:total['finished']+=1
                if t==App(parse('λx.x x'),App(church(2),church(2))):
                    print('D(CC)',s,g.first)
    print(dict(total))
    assert total['key_error']==0
if __name__=='__main__':main()
