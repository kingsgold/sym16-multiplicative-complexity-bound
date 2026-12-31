"""Incidences between exceptional nine-cells inside endpoint (8,4)."""
from pathlib import Path
import sys,json,itertools
D=Path(__file__).resolve().parent;R=D.parent;sys.path.insert(0,str(R))
import links,blocks
from links import expand,read,Counter,dump
A=(8,4,0)
def parent():
    a=json.loads((R/'lead_audit/audit_sides.json').read_text());d=R/a['run']
    assert json.loads((d/'result.json').read_text())==a and a['all_passed']
    return a,d
def basis(p,q):
    b=[4095];span={0,4095}
    for t in range(1,4096):
        if t in span or (t&p).bit_count()%2 or (t&q).bit_count()%2:continue
        span.update([x^t for x in span]);b.append(t)
        if len(b)==10:break
    assert len(b)==10
    return b[1:]+[b[0]]
def enc(w):
    return (w&255)+sum(3<<(8+2*j) for j in range(4) if w>>(8+j)&1)
def low(G):
    eq=[1<<v.bit_count() for v in expand(G)]
    for j in range(len(G)):
        for i in range(len(eq)):
            if i>>j&1:eq[i]^=eq[i^(1<<j)]
    f=[1<<w for w in sorted({u.bit_count() for u in expand(G)}) if w]
    for j,c in enumerate(eq):
        if j.bit_count()<=3:continue
        p=next((v for v in f if (v&c).bit_count()%2),0)
        if p:f=[v^p if (v&c).bit_count()%2 else v for v in f if v!=p]
    for part in expand(f)[1:]:
        deg=max(i.bit_count() for i,c in enumerate(eq) if (part&c).bit_count()%2)
        if deg<2:continue
        V={0}
        for i in range(len(eq)):
            if i.bit_count()!=deg-1:continue
            a=sum(1<<j for j in range(len(G)) if not i>>j&1 and (eq[i|1<<j]&part).bit_count()%2)
            V.update([a^v for v in V])
        yield deg,V
def flagged(G,strong):
    dims=Counter();danger=set()
    for d,V in low(G):
        dims[d,len(V)]+=1
        if len(V)!={2:16,3:8}[d]:continue
        holes=V-strong
        danger.update((a,b) for a in holes for b in holes if a<b<a^b and a^b in holes)
    return dims,danger
def forms(b):
    return [sum(((w&x).bit_count()%2)<<i for i,x in enumerate(b)) for w in range(4096)]
def main():
    a,d=parent();ids={108731,108866}
    pairs={};trips={}
    for i,p,q,r,_,*cols in read(d/'after.txt')[1:3]:
        assert i in ids
        triples=expand([p,q,r])[1:];trips[blocks.orbit(A,[p,q,r])[0]]=i
        for m,n in itertools.combinations(triples,2):
            if m<n<m^n:pairs[blocks.orbit(A,[m,n])[0]]=(m,n)
    print(len(pairs))
    for p,q in pairs.values():
        b=basis(p,q);masks=forms(b);miss={}
        for w in range(1,4096):
            s=masks[w]
            if not s or s>=512 or s in miss:continue
            if w>>8 not in [0,15]:continue
            i=trips.get(blocks.orbit(A,[p,q,w])[0])
            if i:miss[s]=i
        dims,unsafe=flagged([enc(x) for x in b],set(range(1,512))-miss.keys())
        print(p,q,Counter(miss.values()),dims,len(unsafe),sorted(unsafe)[:3])
if __name__=='__main__':main()
