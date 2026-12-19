"""Reduced free words via hash-consed binary concatenation, with inverse pointers.

To multiply, compare the suffix of a and inverse prefix of b. Skip identical
inverse subtrees at once, otherwise descend until matching leaves or a
different pair of letters. In the latter case both residuals are reduced
and may be concatenated. No equality is inferred from hashes alone.
"""
class Free:
    def __init__(self):
        self.length = [0]
        self.tree = [None]
        self.pool = {}
        self.products = {}
        self.generators = {}
        self.visits = 0

    def letter(self, name):
        if name in self.generators:
            return self.generators[name]
        i = self.generators[name] = len(self.tree)
        self.tree.append(None)
        self.length.append(1)
        return i

    def cat(self, a, b):
        if not a or not b: return a or b
        assert a != -b
        if (a,b) in self.pool:
            return self.pool[a,b]
        i = self.pool[a,b] = len(self.tree)
        self.pool[-b,-a] = -i
        self.tree.append((a,b))
        self.length.append(self.length[abs(a)]+self.length[abs(b)])
        return i

    def children(self, a):
        u,v=self.tree[abs(a)]
        return (u,v) if a>0 else (-v,-u)

    def times(self, a, b):
        if not a or not b: return a or b
        if a == -b: return 0
        if (a,b) in self.products:
            return self.products[a,b]
        l,r=[a],[b]
        matched=False
        while l and r:
            self.visits+=1
            x,y=l[-1],r[-1]
            if x == -y:
                l.pop()
                r.pop()
                matched=True
                continue
            m,n=self.length[abs(x)],self.length[abs(y)]
            if m==n==1: break
            if m>=n:
                l.extend(self.children(l.pop()))
            if n>=m:
                u,v=self.children(r.pop())
                r.extend((v,u))
        if not matched:
            z=self.cat(a,b)
        else:
            z=0
            for i in reversed(l): z=self.cat(i,z)
            u=0
            for i in reversed(r): u=self.cat(u,i)
            z=self.cat(z,u)
        self.products[a,b]=z
        self.products[-b,-a]=-z
        return z

    def action(self, h, l, slot):
        o,a=h
        p,b=l
        s=self.letter((o,slot))
        return p,self.times(a,self.times(s,self.times(-a,b)))

    def equal(self,h,l):
        return h[0]==l[0] and self.times(-h[1],l[1])==0

    def unpack(self,a):
        if not a: return ()
        rev={v:2*o+1+s for (o,s),v in self.generators.items()}
        out=[]
        stack=[a]
        while stack:
            t=stack.pop()
            if abs(t) in rev:
                out.append(rev[abs(t)]*(1 if t>0 else -1))
            else:
                u,v=self.children(t)
                stack.extend([v,u])
        return tuple(out)


if __name__=='__main__':
    from random import Random
    r=Random(9817487)
    def slow(w):
        out=[]
        for x in w:
            if out and out[-1]==-x: out.pop()
            else: out.append(x)
        return tuple(out)
    g=Free()
    pool=[(g.letter((i,s)),(2*i+1+s,)) for i in range(5) for s in range(2)]
    for _ in range(25000):
        a,u=r.choice(pool)
        b,v=r.choice(pool)
        if r.randrange(2): a,u=-a,tuple(-x for x in reversed(u))
        if r.randrange(2): b,v=-b,tuple(-x for x in reversed(v))
        z=g.times(a,b)
        w=slow(u+v)
        assert g.unpack(z)==w and g.length[abs(z)]==len(w)
        assert g.equal((1,a),(1,b))==(u==v)
        if len(w)<800: pool.append((z,w))
    print('25,000 products checked')
