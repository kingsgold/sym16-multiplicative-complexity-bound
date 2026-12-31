"""Opposite nine-dimensional cosets in ten-dimensional parents of a hot cell.
The same labels as in the strong gate, not the later cap snapshot."""
from pathlib import Path
import sys
D=Path(__file__).resolve().parent;R=D.parent;sys.path[:0]=[str(D),str(R),str(R/'ten')]
from angles import signs,orbits
from weights import profiles
import guard
from links import expand,dump,read
def strip(y,p,b):
    words=[w for j,w in enumerate(y) if (j&p).bit_count()%2==b]
    c=words[0];g=[words[1<<i]^c for i in range(8)]
    assert words==[c^x for x in expand(g)]
    return c,g
def packet():
    planes=[];data=[]
    for i,s,w,g,H,y in profiles():
        gen=signs(i,s,w,g)
        for t,v in gen:
            pp=expand([t[1<<j] for j in range(9)])
            assert list(t)==pp
            for x in range(512):
                u=sum(((x&t[1<<j]).bit_count()%2)<<j for j in range(9))
                assert y[u^v].bit_count()==y[x].bit_count()
        reps=list(orbits(gen,range(1,512)))
        data.append([i,s,w,*g,len(gen),len(reps)])
        for t,v in gen:data.append([v,*[t[1<<j] for j in range(9)]])
        for p,orbit in reps:
            data.append([p,len(orbit),len(planes)+1])
            for side in (0,1):
                off,rows=strip(y,p,side)
                planes.append([len(planes)+1,i,s,p,side,off,*rows])
    return [[len(planes)],*planes],[[14],*data]
if __name__=='__main__':
    a,b=packet();print(a[0],len(b))
