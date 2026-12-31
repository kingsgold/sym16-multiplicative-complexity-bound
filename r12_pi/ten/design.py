"""For each of two nine-cells, fix its actual basis and add one row.
The 7 nonzero syndromes exhaust all possible ten-dimensional parents."""
from pathlib import Path
import sys,itertools
D=Path(__file__).resolve().parent;sys.path[:0]=[str(D),str(D.parent)]
import scan,links
from scan import read,expand,enc,low,dump
def cases():
    a,d=scan.parent()
    assert a['endpoints'][0]['open_ids']==[108731,108866]
    rows={i:g for k,i,h,*g in read(d/'pending9.txt') if not h}
    for i,p,q,r,m,*cols in read(d/'after.txt')[1:3]:
        yield i,rows[i],[p,q,r],cols,m
def extend(eq):
    c={}
    for w in range(4096):
        z=sum(((w&t).bit_count()%2)<<j for j,t in enumerate(eq))
        if z:c.setdefault(z,w)
    assert len(c)==7
    return list(sorted(c.items()))
def labels(G):
    return sorted(set((d,tuple(sorted(V))) for d,V in low(G) if len(V)=={2:16,3:8}[d]))
def rows():
    for i,g,eq,cols,m in cases():
        G=[enc(sum(((x>>k)&1)<<j for j,x in enumerate(cols))) for k in range(9)]
        assert links.cols(G)==links.cols(g)
        for s,w in extend(eq):
            H=G[:-1]+[enc(w),G[-1]];V=labels(H)
            yield i,s,w,H,V
if __name__=='__main__':
    for i,s,w,H,V in rows():print(i,s,w,len(V),len([1 for d,v in V if 256 in v]))
