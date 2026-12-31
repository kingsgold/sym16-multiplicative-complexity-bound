"""Find a minimum set of cold affine faces that meets all remaining triples."""
from pathlib import Path
import sys,itertools
D=Path(__file__).resolve().parent;sys.path[:0]=[str(D),str(D.parent)]
from deficits import *
def requirements(options,holes):
    owners={u:p for p,orbit,pair in options for u in orbit}
    return {frozenset(owners[t] for t in z) for z in lines(holes)}
def weight(row):
    a=row[5];z=[v^a for v in expand(row[6:])]
    return [k.bit_count() for k in z],2 in actions.low(z)
def choices(options,holes):
    requirements0=requirements(options,holes)
    candidate={}
    for p,o,sheets in options:
        for y in sheets:
            wt,hot=weight(y)
            if not hot:candidate[p]=max(candidate.get(p,0),len(set(wt)))
    def frontier(m):
        values=[p for p,c in candidate.items() if c>=m]
        if any(not s.intersection(values) for s in requirements0):return []
        for j in range(len(values)+1):
            out=[v for v in itertools.combinations(values,j) if all(s.intersection(v) for s in requirements0)]
            if out:return out
    return {m:frontier(m) for m in (15,14,13,8,7)}
if __name__=='__main__':
    for i,s,header,holes,maps,options in cases():
        print(i,s,{w:L[:4] for w,L in choices(options,holes).items()})
