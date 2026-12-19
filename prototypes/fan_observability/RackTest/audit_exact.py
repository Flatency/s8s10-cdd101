"""Replay search candidates in Fraction semantics with exact free reduction."""
from ast import literal_eval
from collections import Counter
from pathlib import Path
from subprocess import Popen, PIPE
import sys
BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(BASE / "BetaGeneral"))
from general import Net
from free import Free

def check(term, pairs, tests, stats):
    net = Net(term)
    grp = Free()
    raw = {i:i for i,(tag,*_) in net.nodes.items() if tag=='N'}
    values = {i:(i,0) for i in raw}
    rename = {}
    for i in sorted(raw):
        if i in rename: continue
        ids=[i]
        while ids[-1]+1 in raw: ids.append(ids[-1]+1)
        rename.update(zip(ids,sorted(ids,key=lambda k:net.ev(net.nodes[k][2]))))
    pool={}
    checks=[]
    for step,(a,b) in enumerate(pairs,1):
        i,j=rename.get(a,a),rename.get(b,b)
        net.todo.remove((i,j))
        net.todo.appendleft((i,j))
        x,o,u=net.nodes[i]
        y,s,v=net.nodes[j]
        k,h=raw.pop(i,None),raw.pop(j,None)
        w=net.mate[i,0][1]
        start=net.nid
        if x+y=='PN':
            p,q=net.ev(w,net.ev(u)),net.ev(v)
            checks.append((step,(p>q)-(p<q)))
            assert o==values[k][0] and s==values[h][0]
            assert grp.equal(values[k],values[h])==(p==q),(term,pairs[:step],p,q,values[k],values[h])
            if p==q:
                stats['ANN']+=1
                stats['unequal_raw_ann']+=int(k!=h)
            else:
                stats['COMM']+=1
                high,low=(k,h) if p>q else (h,k)
                for slot in (0,1):
                    t=(high,low,slot)
                    if t not in pool:
                        key=pool[t]=-1-len(pool)
                        values[key]=grp.action(values[high],values[low],slot)
                        stats['max_letters']=max(stats['max_letters'],grp.length[abs(values[key][1])])

                    raw[start+slot+(0 if p>q else 2)]=pool[t]
                    raw[start+slot+(2 if p>q else 0)]=high
        if x+y=='LA':
            p=net.ev(w)
            checks.append((step,(p>1)-(p<1)))
        net.step()
        if x+y!='PN':
            for m in range(start,net.nid):
                if net.nodes[m][0] in 'PN': raw[m]=k if k is not None else h
        stats['steps']+=1
    stats['max_nodes']=max(stats['max_nodes'],len(grp.tree))
    assert checks==tests
    stats['runs']+=1
    net.ev.cache_clear()
    net.ab.cache_clear()

if __name__=='__main__':
    assert __debug__
    stats=Counter()
    proc = Popen([*sys.argv[1:5],'audit',*sys.argv[5:]],stdout=PIPE,text=True)
    for line in proc.stdout:
        if line.startswith('Stats'):
            print(line.strip())
        else:
            check(*map(literal_eval,line.split('\t')),stats)
    assert proc.wait()==0 and stats['runs']==int(sys.argv[3])
    print(dict(stats))
