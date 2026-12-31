"""Affine weight spectra opposite the remaining two hot nine-cells."""
import sys
from pathlib import Path
D=Path(__file__).resolve().parent;sys.path[:0]=[str(D),str(D.parent)]
from design import extend,labels,scan
from frontier import current,Counter,read,expand
import actions
def enc(w):
    return (w&1023)+3072*(w>>10&1)+61440*(w>>11&1)
def profiles(key='strong',ids=(26272,79007)):
    a,d=current(key)
    for i,p,q,r,m,*c in [v for v in read(d/'after.txt') if len(v)==17]:
        if i not in ids:continue
        g=[enc(sum((x>>j&1)<<k for k,x in enumerate(c))) for j in range(9)]
        for s,w in extend([p,q,r]):
            H=g[:-1]+[enc(w),g[-1]];y=[t^enc(w) for t in expand(g)]
            yield i,s,w,g,H,y
if __name__=='__main__':
    for i,s,w,g,H,y in profiles():
        V=labels(H);weights=Counter(v.bit_count() for v in y)
        print(i,s,w,len(V),len([1 for d,v in V if 256 in v]),actions.low(y),sorted(weights.items()))
