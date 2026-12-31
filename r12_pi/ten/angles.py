"""Orbits in the translated nine-cell, retaining the original weight labels."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from weights import *
from links import families
def signs(i,s,w,g):
    mask=enc(w);cols={};letters=[];M=expand(g)
    for j in range(16):
        c=sum((v>>j&1)<<k for k,v in enumerate(g));v=1-2*(mask>>j&1)
        cols[c]=cols.get(c,0)+v
    for c,k in cols.items():letters.extend([c]*abs(k))
    # Two single bits can cancel in opposite cosets. Here every retained
    # column is present, and the total absolute multiplicity is 12 or 16.
    assert len(cols)==11 and all(cols.values())
    basis=[sum((v>>j&1)<<k for k,v in enumerate(letters)) for j in range(9)]
    maps=[]
    for t in families.actions(basis):
        valid=[z for z in range(512) if all(cols[c]==cols[t[c]]*(1-2*((c&z).bit_count()%2)) for c in cols)]
        if valid:maps.append((t,valid[0]))
    return maps

def orbits(maps,slopes):
    remain=set(slopes)
    for p in sorted(remain):
        if p not in remain:continue
        stack=[p];remain.remove(p);orbit=[]
        while stack:
            z=stack.pop();orbit.append(z)
            for t,v in maps:
                nxt=t[z]
                if nxt in remain:remain.remove(nxt);stack.append(nxt)
        yield p,orbit
def main():
    known=set()
    for i,s,w,g,H,y in profiles():
        marks=tuple(sorted(Counter(v.bit_count() for v in y).items()))
        if marks in known:continue
        known.add(marks)
        maps=signs(i,s,w,g);o=list(orbits(maps,range(1,256)))
        stats=Counter()
        for p,v in o:
            pair=[[k for j,k in enumerate(y) if (j&p).bit_count()%2==b] for b in [0,1]]
            stats[tuple(sorted((len({x.bit_count() for x in t}),2 in actions.low(t)) for t in pair))]+=1
        print(i,s,len(maps),len(o),dict(stats))
if __name__=='__main__':main()
