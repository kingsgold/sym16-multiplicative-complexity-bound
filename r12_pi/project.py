"""Inspect particular sections of the free closure; no bound is inferred."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from grow import *
def get(g,p):
    z=[x for j,x in enumerate(expand(g)) if not (j&p).bit_count()%2]
    return [z[1<<j] for j in range(len(g)-1)]
if __name__=='__main__':
    for i,h,*g in rows()[1]:
        if i not in (108766,92526):continue
        G,B=sub(g);print(i,len(G),len(B))
        for s in range(1,128):
            pts=mask([int(not (k&s).bit_count()%2) for k in range(256)])
            if len(build([w&pts for w in G]))!=7:continue
            z=get(g,s);E,D=sub(z)
            print(s,len(E),len(D),cols(z))
