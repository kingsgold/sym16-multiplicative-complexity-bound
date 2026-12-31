"""Stabilizers on subcells, including shifts of their local origin."""
from pathlib import Path
import sys
D=Path(__file__).resolve().parent;sys.path[:0]=[str(D),str(D.parent)]
from choices import *
from links import families
def transformations(maps,p,b):
    # Scatter the action on all ordered slope/side pairs. Every action
    # has the form L_j(X')=L_{I[j]}(X)+<j,off>.
    J=tuple(1<<j for j in range(9));fixed=[];seen={(p,b):(expand(J),0)}
    stack=[(p,b)];inverses={}
    while stack:
        key=stack.pop();t,v=seen[key]
        for f,c in maps:
            rows=[f[t[m]] for m in J];offset=v^sum(((c&t[m]).bit_count()%2)<<j for j,m in enumerate(J))
            nxt=(f[key[0]],key[1]^((c&key[0]).bit_count()%2))
            if nxt not in seen:
                seen[nxt]=(expand(rows),offset);stack.append(nxt)
            if nxt not in inverses:
                g,d=seen[nxt];inv=[0]*512
                for j,u in enumerate(g):inv[u]=j
                inverses[nxt]=inv,d
            inv,d=inverses[nxt]
            U=[inv[j] for j in rows];z=offset^sum(((d&t).bit_count()%2)<<j for j,t in enumerate(U))
            if tuple(U)!=J or z:fixed.append((tuple(U),z))
    answer=set();pivot=p&-p
    for I,off in set(fixed):
        assert expand(I)[p]==p and (off&p).bit_count()%2==0
        cols=[x for j,x in enumerate(I) if 1<<j!=pivot]
        t=[actions.descend(p,v) for v in cols]
        z=(off&(pivot-1))+((off//(pivot*2))*pivot)
        if b:z^=sum(int(bool(v&pivot))<<j for j,v in enumerate(cols))
        answer.add(tuple([*t,z]))
    return [list(t) for t in sorted(answer)]
def reps(v):
    maps=[expand(t[:8]) for t in v]
    return families.represented(set(range(1,128)),maps)[1]
def choose():
    for i,s,header,holes,maps,options in cases():
        picked=choices(options,holes)[8][0]
        for p,o,sheets in options:
            if p not in picked:continue
            for row in sheets:
                W,hot=weight(row)
                if not hot and len(set(W))>=8:
                    gen=transformations(maps,p,row[4]);basis=row[6:]
                    for cols in gen:
                        for j in range(256):
                            t=cols[-1]^sum(((j&x).bit_count()%2)<<k for k,x in enumerate(cols[:-1]))
                            assert W[t]==W[j]
                    yield row,gen
                    break
if __name__=='__main__':
    for row,gen in choose():
        print(row[:5],len(gen),len(reps(gen)),len(set(weight(row)[0])))
