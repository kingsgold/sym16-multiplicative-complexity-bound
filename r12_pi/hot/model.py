"""Nonlinear first exits from the fully grown free space of the 92526 table."""
from pathlib import Path
import sys
D=Path(__file__).resolve().parent;R=D.parent;sys.path.insert(0,str(R))
import guard,links
from links import expand,rows,profile,dump,read,families
def weak(g):
    index={profile(expand(b)) for i,h,*b in rows()[0]};x=expand(g)
    return [p for p in range(1,128) if profile([w for j,w in enumerate(x) if not (j&p).bit_count()%2]) in index]
def data():
    seven,eight,nine,q=rows();i=92526
    if i not in q:raise ValueError('no Q')
    g,=[g for j,h,*g in eight if i==j and h];miss=weak(g)
    a,b=3,192;gen=families.actions(g);allmaps=[]
    for t in gen:
        u,v=t[a],t[b]
        if {u,v,u^v}!={a,b,a^b}:raise ValueError('non-invariant plane')
        z=0 if a^b not in (u,v) else u^v^(a^b)
        allmaps.append([*t,*[256+(m^z) for m in t]])
    # A plane not contained in L has a unique nonzero linear member.
    # In mod-constant coordinates the other factor is f plus a linear member.
    remaining={(l,k) for l in [*miss,*range(128,256)] for k in range(256,512) if k<(k^l)}
    n=len(remaining);reps=[]
    for p,r in sorted(remaining):
        if (p,r) not in remaining:continue
        sweep=[(p,r)];remaining.remove((p,r));m=0
        while sweep:
            u,v=sweep.pop();m+=1
            for t in allmaps:
                hit=(t[u],min(t[v],t[v^u]))
                if hit in remaining:remaining.remove(hit);sweep.append(hit)
        reps.append([p,r,m])
    return i,g,a,b,miss,gen,n,reps
def pack(info):
    i,g,a,b,miss,gen,n,reps=info
    return dump([[i,*g,a,b,len(miss),*miss,len(gen)],*[[t[1<<k] for k in range(8)] for t in gen],[n,len(reps)],*reps])
if __name__=='__main__':
    i,g,a,b,miss,gen,n,reps=data()
    print(i,miss,n,len(reps),len(set(r[0] for r in reps)),reps[:3])
