"""Orbit masses of exceptional nine-cells in the twelve-variable endpoints."""
from pathlib import Path
from collections import Counter
import itertools,math,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import links
from links import expand,read,dump,cols
from geometry import endings
def allocations(sizes,j=0,n=0):
    if not sizes:
        if n==0:yield []
        return
    for k in range(min(n,sizes[0]//(1<<j))+1):
        for tail in allocations(sizes[1:],j,n-k):yield [k,*tail]
def embedding(g,shape):
    colors=cols(g);keys=sorted(colors);sizes=[colors[x] for x in keys]
    for four in allocations(sizes,2,shape[2]):
        lower=[m-4*q for m,q in zip(sizes,four)]
        for two in allocations(lower,1,shape[1]):
            one=[m-2*q for m,q in zip(lower,two)]
            if sum(one)!=shape[0]:raise ValueError('composition')
            blocks=[t for group in (one,two,four) for t,n in zip(keys,group) for _ in range(n)]
            B=expand(blocks);ann=[i for i,t in enumerate(B) if not t]
            if len(ann)!=8:raise ValueError('rank')
            basis=[]
            for i in ann:
                if i not in expand(basis):basis.append(i)
            yield blocks,basis

def counts(shape,forms):
    return tuple(tuple(sorted(sum(((m>>j)&1)<<k for k,m in enumerate(forms)) for j in range(sum(shape[:s]),sum(shape[:s+1])))) for s in range(3))
def order(parts):
    v=1
    for group in parts:
        v*=math.factorial(len(group))//math.prod(math.factorial(t) for t in Counter(group).values())
    return v
def orbit(shape,basis):
    forms=expand(basis)[1:];types=set()
    if len(basis)==1:return counts(shape,basis),order(counts(shape,basis))
    for tup in itertools.permutations(forms,len(basis)):
        if 0 in expand(tup)[1:]:continue
        types.add(counts(shape,tup))
    key=min(types);num=math.prod((1<<len(basis))-(1<<j) for j in range(len(basis)))
    v,r=divmod(order(key)*len(types),num)
    if r:raise ValueError('mass')
    return key,v
def triples(shape,rows):
    seen=set()
    for i,h,*g in rows:
        via=list(embedding(g,shape))
        if len(via)>1:raise ValueError('nonrigid')
        for blocks,basis in via:
            key,m=orbit(shape,basis)
            if key in seen:raise ValueError('duplicate')
            seen.add(key)
            yield [i,*basis,m,*blocks]
def totals(shape,records):
    singles={};pairs={};total=0
    for i,p,q,r,n,*b in records:
        total+=n;v=expand([p,q,r])[1:]
        for x in v:
            key,m=orbit(shape,[x]);singles[key]=m
            for y in v:
                if x<y<(x^y):
                    key,m=orbit(shape,[x,y]);pairs[key]=m
    first=sum(singles.values());dual=sum(pairs.values())
    forms={i for i in range(1,4096) if counts(shape,[i]) in singles}
    if len(forms)!=first:raise ValueError('mass')
    stuck=1024*first+sum(1 for i in forms for j in forms if i<j<(i^j) and (i^j) in forms)
    return [len(records),total,dual,first,stuck]
def packet(rows):
    cert=[];ledger=[]
    for shape in endings(4):
        z=list(triples(shape,rows));summary=totals(shape,z)
        cert.append([*shape[:3],*summary]);cert.extend(z);ledger.append(cert[-len(z)-1])
    return cert,ledger
if __name__=='__main__':
    cert,ledger=packet(links.rows()[2]);print(ledger);print([t[:5] for t in cert if len(t)==17])
