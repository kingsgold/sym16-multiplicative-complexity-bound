"""Upper flags are counted by GL(2,2) masses, not adjacent swaps."""
from pathlib import Path
import sys
D=Path(__file__).resolve().parent;R=D.parent;sys.path[:0]=[str(D),str(R)]
import blocks,frontier,links
from links import expand,read,dump
shape=(10,1,1)
def source(key):
    a,d=frontier.current(key);z=read(d/'after.txt');z=z[z[0][3]+1:]
    assert z[0][:3]==list(shape) and len(z)==z[0][3]+1
    return z
def account(z,summary):
    known={(i,s):not k for i,s,r,k,n,*v in summary}
    assert len(known)==14
    plane={};singles={};flags=0
    for i,p,q,r,m,*c in z[1:]:
        masks=expand([p,q,r])
        for s in range(1,8):
            if known.get((i,s),False):continue
            forms=[w for j,w in enumerate(masks) if j and not (j&s).bit_count()%2]
            assert len(forms)==3 and len(set(forms))==3
            flags+=m
            key,amount=blocks.orbit(shape,forms[:2]);plane[key]=amount
            for v in forms:
                key,amount=blocks.orbit(shape,[v]);singles[key]=amount
    left={m for m in range(1,4096) if blocks.counts(shape,[m]) in singles}
    assert len(left)==sum(singles.values())
    h=len(left);bottom=h*1024+sum(1 for p in left for q in left if p<q<p^q and p^q in left)
    return [[7*z[0][4],*z[0][5:]],[flags,sum(plane.values()),h,bottom]]
def defects(src,cosets,summary):
    raw=dump(src);geom=dump(cosets);s=dump(summary)
    yield 'size',raw,'0\n',s
    yield 'locator',raw,geom,'0\n'
    t=summary[0][:];t[3]+=1;yield 'gaps',raw,geom,dump([t])
    t=cosets[1][:];t[2]=0;yield 'syndrome',raw,dump([cosets[0],t,*cosets[2:]]),s
    t=cosets[1][:];t[3]^=1;yield 'anchor basis',raw,dump([cosets[0],t,*cosets[2:]]),s
    yield 'shape','9\n',geom,s
    t=src[0][:];t[6]+=1;yield 'baseline',dump([t,*src[1:]]),geom,s
    yield 'trailing',raw+'1\n',geom,s
