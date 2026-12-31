"""Small independent check of the possible opening products in the support exceptions."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from links import expand,missed,Counter
def supports(g):
    coef=[1<<w.bit_count() for w in expand(g)]
    for j in range(9):
        for i in range(512):
            if i>>j&1:coef[i]^=coef[i^(1<<j)]
    f=sorted({1<<v.bit_count() for v in expand(g)}-{1})
    for i,c in enumerate(coef):
        if i.bit_count()<=3:continue
        p=next((t for t in f if (t&c).bit_count()%2),0)
        if p:f=[u^p if (u&c).bit_count()%2 else u for u in f if u!=p]
    for t in expand(f)[1:]:
        monos=[j for j,c in enumerate(coef) if (c&t).bit_count()%2]
        d=max(z.bit_count() for z in monos)
        if d<=1:continue
        rows={}
        for a in monos:
            if a.bit_count()==d:
                for b in range(9):
                    if a>>b&1:rows[a^(1<<b)]=rows.get(a^(1<<b),0)^(1<<b)
        V={0}
        for x in rows.values():V.update({u^x for u in V})
        yield t,d,V

def mask(pts):
    return sum(v<<j for j,v in enumerate(pts))
def build(rows):
    piv={}
    for w in rows:
        z=w
        while z:
            k=z.bit_length()-1
            if k not in piv:
                piv[k]=z;break
            z^=piv[k]
    return piv
def rem(piv,t):
    result=0
    while t:
        k=t.bit_length()-1
        if k in piv:t^=piv[k]
        else:result|=1<<k;t^=1<<k
    return result
def escapes(g,H):
    x=expand(g);L=[mask([(i>>k)&1 for i in range(512)]) for k in range(9)]
    free=[mask([int(w.bit_count()==k) for w in x]) for k in range(1,17)]
    pool=expand(L);B=build(L+free)
    linear=build(L);M={}
    for _,deg,V in supports(g):
        if deg!=2 or len(V)!=16:continue
        for i in V-{0}:
            for j in V:
                if i<j<i^j:
                    t=pool[i]&pool[j];r=rem(B,t)
                    M.setdefault(r,[]).append((i,j,rem(linear,t)))
    for a,b in sorted(H):
        h=pool[a]&pool[b];K=build(L+[h]);D=build(L+free+[h]);escape=set()
        for s,t,z in M.get(rem(B,h),[]):
            if rem(K,z):escape.add((s,t,'quadratic'))
        cubic={w for _,deg,V in supports(g) if deg==3 and len(V)==8 and a in V and b in V for w in V}
        for j in cubic-{0}:
            if j in (a,b,a^b):continue
            # j(h + w) is allowed for some w iff jh lies in D+jL.
            if rem(build(L+free+[h]+[pool[j]&v for v in L]),h&pool[j]):continue
            for s in range(512):
                t=pool[j]&(pool[s]^h)
                if not rem(D,t) and rem(K,t):escape.add((j,s,'cubic'))
        yield (a,b),escape
def probe(ids):
    for i,h,g,ans in missed(ids):
        print(i,Counter((d,len(v)) for t,d,v in supports(g)))
        hard=set(ans)|set(range(256,512));pairs=set()
        for t,d,v in supports(g):
            if len(v)!={2:16,3:8}[d]:continue
            pairs.update((a,b) for a in v&hard for b in v&hard if a<b<a^b and a^b in hard)
        print(i,len(pairs),sorted(pairs)[:10])
        if not pairs or len(pairs)>80:continue
        bad={k:v for k,v in escapes(g,pairs) if v}
        print(i,'bad',len(bad),list(bad.items())[:8])
if __name__=='__main__':probe({95293,108731,108866})
