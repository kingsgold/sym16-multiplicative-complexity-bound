"""Profile the initial free space of two candidate hot eight-cells."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from exception import build,mask,rem
from links import *
def seed(g):
    X=expand(g)
    L=[mask([(j>>k)&1 for j in range(256)]) for k in range(8)]
    S=[mask([int(x.bit_count()==i) for x in X]) for i in range(1,17)];B=build(L+S)
    pool=expand(L)
    F=[(i,j) for i,j in families.allplanes(256) if not rem(B,pool[i]&pool[j])]
    assert len(F)==1;u,v=F[0];f=pool[u]&pool[v];E=build(L+[f])
    extended=[]
    for l in range(1,256):
        for c in range(256):
            if c>c^l:continue
            h=pool[l]&(pool[c]^f)
            if not rem(B,h) and rem(E,h):extended.append((l,c))
    return u,v,extended
def weak(g):
    index={profile(expand(b)):i for i,h,*b in rows()[0]};X=expand(g);out={}
    for p in range(1,128):
        t=profile([x for j,x in enumerate(X) if not (j&p).bit_count()%2])
        if t in index:out[p]=index[t]
    return out
if __name__=='__main__':
    for i,h,*g in rows()[1]:
        if i not in (92526,108766):continue
        u,v,new=seed(g);print(i,u,v,len(new),new[:5],weak(g))
