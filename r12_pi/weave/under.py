"""Project one common second product across the six actual sides, modulo constants."""
from pathlib import Path
import sys
D=Path(__file__).resolve().parent;R=D.parent;sys.path[:0]=[str(D),str(R),str(R/'ten'),str(R/'strip')]
import cuts,actions,weights
from links import dump,read,Counter,expand
def low(y):
    vals=[w.bit_count() for w in y]
    f=[1<<w for w in sorted(set(vals)) if w!=vals[0]];e=[1<<w for w in vals]
    for j in range(9):
        for i in range(512):
            if i>>j&1:e[i]^=e[i^(1<<j)]
    for j,c in enumerate(e):
        if j.bit_count()<=3:continue
        p=next((z for z in f if (z&c).bit_count()%2),0)
        if p:f=[z^p if (z&c).bit_count()%2 else z for z in f if z!=p]
    ranks=Counter()
    for v in expand(f)[1:]:
        terms={j for j,t in enumerate(e) if (t&v).bit_count()%2}
        d=max(j.bit_count() for j in terms)
        V={0}
        for j in range(512):
            if j.bit_count()!=d-1:continue
            c=sum(k for k in (1<<b for b in range(9)) if not j&k and j|k in terms)
            V.update([z^c for z in V])
        ranks[d,len(V).bit_length()-1]+=1
    return ranks
def flags(maps,chosen,cert):
    # Good[s,b] lists slopes t in ambient coordinates for which
    # s=b,t=c has a seven-cell proof for at least one c.
    good={};queue=[]
    for idx,i,w,p,b,*_ in chosen:
        v=cert[idx];assert len(v)==256
        good[p,b]={t for t in range(1,512) if t!=p and v[actions.descend(p,t)]}
        queue.append((p,b))
    while queue:
        p,b=queue.pop();ok=good[p,b]
        for perm,off in maps:
            key=perm[p],b^((off&p).bit_count()%2)
            if key not in good:good[key]=set()
            target=good[key];n=len(target)
            target.update(perm[t] for t in ok)
            if n<len(target):queue.append(key)
    return good
def remaining(good,bad,line):
    # For h=pq, K/L has one extra variable. Intersect all six conditions.
    # Use a dense bit kernel for additions by the linear term of h on a face.
    p,q,r=line
    checks=[(s,b,k) for s,zero,one in [(p,0,q),(q,0,p),(r,p,0)] for b,k in enumerate([zero,one]) if (s,b) in good and good[s,b]]
    if not checks:raise RuntimeError('no projected cells')
    # h|{r=p+q=0}=p^2=p; h|{r=1}=0
    free=set(range(512))
    for s,b,k in checks:free-={0,s};free-=good[s,b]
    first=free&bad
    linear=[(i,j) for i in first for j in first if i<j<i^j and i^j in first]
    second=set(range(512))
    for s,b,k in checks:second-={k,s^k};second-={t^k for t in good[s,b]}
    mixed=[(i,j) for i in first for j in second if j<(j^i) and j^i in second]
    return linear,mixed
def profiles(label):
    cert={i:[0,*v] for i,*v in read(R/'runs'/label/'checked.txt')}
    for h,maps,bad,lines,chosen in cuts.active():
        i,s,w,*_=h;g=h[3:12];y=[v^weights.enc(w) for v in expand(g)]
        good=flags(maps,chosen,cert)
        ledger=[(t,*remaining(good,bad,t)) for t in lines]
        yield i,s,y,good,bad,ledger,maps,chosen
if __name__=='__main__':
    for i,s,y,good,bad,ledger,maps,chosen in profiles(sys.argv[1]):
        print(i,s,low(y),len(good),min(map(len,good.values())),len(ledger),sum(bool(u or v) for t,u,v in ledger),sum(len(u) for t,u,v in ledger),sum(len(v) for t,u,v in ledger),[(t,len(u),len(v)) for t,u,v in ledger if u or v][:3])
