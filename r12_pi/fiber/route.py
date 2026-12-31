"""Route every surviving two-product pair to one or more 8D receipt requests."""
from pathlib import Path
from collections import Counter,defaultdict
import sys
D=Path(__file__).resolve().parent;R=D.parent;sys.path[:0]=[str(D),str(R),str(R/'weave')]
import cuts,actions,frontier
from links import read,dump,expand
def canonical(p,b,u,v):
    r,s,t=sorted(min(j,j^p) for j in (u,v,u^v))
    assert r and r<s<t
    return p,b,r,s
def choices(p,q,u,v):
    for e,z,o in ((p,0,q),(q,0,p),(p^q,p,0)):
        for b,d in enumerate((z,o)):
            yield canonical(e,b,u,(v&511)^(d if v>=512 else 0))
    for e in ((u,v,u^v) if v<512 else (u,)):
        for b in range(2):yield canonical(e,b,p,q)
def inverse(perm,z):
    inv=[None]*512
    for j in range(512):
        x=z^sum(((j&perm[1<<k]).bit_count()%2)<<k for k in range(9));inv[x]=j
    assert None not in inv
    return inv
def section(p,b):
    t=[j for j in range(512) if (j&p).bit_count()%2==b]
    return (t[0],*(t[1<<k]^t[0] for k in range(8)))
def move(key,f,c):
    e,b,u,v=key
    return canonical(f[e],b^((e&c).bit_count()%2),f[u],f[v])
def scatter(root,acts):
    # From the chosen point to every orbit member, transport the
    # eight-cell's origin and basis, not just its slope indices.
    first=section(*root[:2]);maps={root:first};stack=[root]
    while stack:
        a=stack.pop();images=maps[a]
        for f,c,inv in acts:
            k=move(a,f,c)
            if k not in maps:
                maps[k]=(inv[images[0]],*(inv[0]^inv[t] for t in images[1:]));stack.append(k)
    return maps
def initial(key,acts,loc):
    seen={key};stack=[key]
    while stack:
        a=stack.pop()
        if a[:2] in loc:return a
        for f,c,inv in acts:
            z=move(a,f,c)
            if z not in seen:seen.add(z);stack.append(z)
    raise ValueError('orphan')
def rank(x):
    rows=[]
    for t in x:
        for r in rows:t=min(t,t^r)
        if t:rows.append(t)
    return len(rows)
def affine(g):
    x=[v^g[0] for v in expand(g[1:])]
    return len(set(t.bit_count() for t in x)),2 in actions.low(x)
def generate():
    a,d=frontier.current('weave');records=read(d/'exits.txt')
    allflags=read(R/'runs'/a['local_jobs'][0][0]/'checked.txt')
    eligible={i for i,*v in allflags if any(v)}
    offset,_=frontier.current('strip')
    pool=read(R/'runs'/offset['jobs'][0]/'input.txt')
    offers=[{} for row in records];hits=defaultdict(set);sheets={}
    for h,maps,miss,lines,chosen in cuts.active():
        i,s=h[:2];acts=[(f,c,inverse(f,c)) for f,c in maps]
        loc={(v[3],v[4]):v[0] for v in chosen}
        table={};active={x for line in lines for x in line}
        for n,(j,t,p,q,u,v) in enumerate(records):
            if (i,s)!=(j,t):continue
            for key in choices(p,q,u,v):
                if key[0] not in active:continue
                if key not in table:
                    start=initial(key,acts,loc)
                    orbit=scatter(start,acts)
                    best=min(z for z in orbit if z[:2] in loc)
                    e,b,y,z=best;idx=loc[e,b]
                    row=pool[idx];assert row[1:5]==[i,s,e,b]
                    a1,b1=sorted([actions.descend(e,k) for k in (y,z,y^z)])[:2]
                    request=(idx,a1,b1)
                    if idx not in sheets:sheets[idx]=row[5:]
                    if start!=best:orbit=scatter(best,acts)
                    for z,img in orbit.items():table[z]=(request,img)
                req,img=table[key]
                if req[0] in eligible:
                    offers[n].setdefault(req,img);hits[req].add(n)
    assert all(offers)
    return records,sheets,offers,hits
def select(offers,hits,sheets,remaining=None,skip=()):
    score={i:affine(v) for i,v in sheets.items()}
    if remaining is None:remaining=set(range(len(offers)))
    left=set(remaining);items=[];pool=set(hits)-set(skip)
    while left and pool:
        def key(k):
            size,hot=score[k[0]];gain=len(left&hits[k])
            return gain*max(1,size-7)*(1 if hot else 3),gain,size,tuple(-u for u in k)
        k=max(pool,key=key);use=left&hits[k]
        if not use:break
        items.append(k);left-=use;pool.remove(k)
    return items,left
if __name__=='__main__':
    records,sheets,offers,hits=generate();selected,left=select(offers,hits,sheets)
    print(len(records),len(sheets),len(hits),len(selected),len(left),Counter(map(len,offers)))
    print(Counter(affine(sheets[k[0]]) for k in hits));print(Counter(affine(sheets[k[0]]) for k in selected));print([(k,len(hits[k])) for k in selected[:25]])
