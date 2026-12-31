"""Local diagnostic: which projected second-plane slopes survive both sides?"""
from pathlib import Path
import sys
D=Path(__file__).resolve().parent;R=D.parent;sys.path[:0]=[str(D),str(R),str(R/'patch')]
import weights,links,frontier,blocks
from links import Counter,expand,profile,read
def planes(t):
    return [(p,q,p^q) for p in sorted(t) for q in t if p<q<p^q and p^q in t]
def maps(holes):
    return {x for z in planes(holes) for x in z}
def data():
    import promote
    u,b,k=promote.origins('sheets',0)
    summary=promote.recover(read(u/'cosets.txt'),b,k)
    a,d=frontier.current('parallel')
    bad={profile(expand(g)):i for _,i,h,*g in read(d/'pending8.txt')}
    q={v[1] for v in read(d/'conditional8.txt')}
    for i,s,w,g,H,y in weights.profiles():
        if s>=4:continue
        x=expand(g);aa={p:bad.get(profile([v for j,v in enumerate(x) if not (j&p).bit_count()%2])) for p in range(1,256)}
        weak={p for p,v in aa.items() if v}
        needy={p for p,v in aa.items() if v and v not in q}
        unsafe=weak|set(range(256,512));holes=next(set(z[5:]) for z in summary if z[:2]==[i,s])
        yield i,s,g,H,aa,weak,needy,holes
def measure():
    for i,s,g,H,aa,weak,needy,holes in data():
        lines=planes(holes);ev=Counter(sum(p<256 for p in v) for v in lines)
        B=maps(holes);C=maps(weak|set(range(256,512)))
        F=[p for p in B if p>=256];J=[p for p in B if p<256]
        print(i,s,'holes',len(holes),'miss',len(lines),ev,'common slopes',len(B&C),'odd',len(F),'even',len(J),'weak',len(weak),'needy',len(needy),'8D',Counter(aa[p] for p in J),'weaklines',sum(set(t)<=C for t in lines),'opposite8',sum(set(t)<=needy|set(range(256,512)) for t in lines))
if __name__=='__main__':measure()
