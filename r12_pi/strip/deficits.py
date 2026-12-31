"""Classify missing directions by actual side, orbit and weight spectrum."""
from pathlib import Path
import sys,json
D=Path(__file__).resolve().parent;R=D.parent;sys.path[:0]=[str(D),str(R),str(R/'ten')]
import frontier,angles,actions
from links import read,expand,Counter
def cases():
    a,d=frontier.current('strip');runs=R/'runs'/a['jobs'][0]
    z=read(runs/'cosets.txt');sheets=read(runs/'input.txt')
    j=1
    for i,s,n,remaining,_,*holes in read(runs/'summary.txt'):
        header=z[j];ng,k=header[-2:];assert n==k and header[:2]==[i,s]
        maps=[(expand(t),v) for v,*t in z[j+1:j+1+ng]]
        j+=ng+1
        if remaining:
            orbits={p:v for p,v in angles.orbits(maps,range(1,512))}
            yield i,s,header,holes,maps,[(p,orbits[p],sheets[l:l+2]) for p,m,l in z[j:j+n] if p in holes]
        j+=n
    assert j==len(z)
def lines(holes):
    t=set(holes);return [(p,q,p^q) for p in t for q in t if p<q<(p^q) and (p^q) in t]
def greedy(holes,orbits):
    pos={v:p for p,orbit,_ in orbits for v in orbit}
    need={frozenset(pos[u] for u in r) for r in lines(holes)}
    must={next(iter(M)) for M in need if len(M)==1}
    while any(not M&must for M in need):
        tally=Counter(t for M in need if not M&must for t in M)
        must.add(tally.most_common(1)[0][0])
    return must
if __name__=='__main__':
    for i,s,header,holes,maps,options in cases():
        picked=greedy(holes,options)
        print(i,s,len(holes),len(options),len(picked),sorted(picked))
        for p,orbit,sides in options:
            info=[]
            for k,_,_,_,b,c,*g in sides:
                z=[c^v for v in expand(g)]
                info.append((len(set(v.bit_count() for v in z)),2 in actions.low(z)))
            print(' ' if p not in picked else '*',p,len(orbit),info)
