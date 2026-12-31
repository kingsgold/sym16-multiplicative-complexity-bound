"""Profile only prospective odd tickets. We count representative planes, not successes."""
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[1];sys.path[:0]=[str(R),str(R/'high')]
import frontier,job8
from links import *
def groups(key='sides'):
    known=defaultdict(set)
    for i,h,b,g,w in frontier.gaps(key):
        if b:
            for ids in w.values():
                for j in ids:known[j].add(i)
    return known
def data(keys):
    from collections import defaultdict
    db=defaultdict(list);seven,eight,_,_=rows()
    for i,h,*g in seven:db[profile(expand(g))].append(i)
    for i,h,*g in eight:
        if i not in keys:continue
        x=expand(g);ans={}
        for p in range(1,128):
            y=[v for j,v in enumerate(x) if not (j&p).bit_count()%2]
            t=profile(y)
            if t in db:ans[p]=db[t]
        a=families.actions(g)
        m,r=families.represented(set(ans),a)
        yield i,h,g,ans,len(a),m,r
if __name__=='__main__':
    k=groups()
    for i,h,g,a,gen,m,reps in data(k):
        print(i,len(k[i]),len(a),m,len(reps),sum(b>=128 for p,b,z in reps),len(set(t for v in a.values() for t in v)))
