from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from links import families,expand,missed,Counter
def maps(g,p):
    n=9;I=[1<<j for j in range(n)];J=[v for v in I if v!=p&-p]
    gen=families.actions(g)
    trans={p:I};sub=set();stack=[p];images={}
    while stack:
        a=stack.pop()
        for s in gen:
            b=s[a];t=[s[z] for z in trans[a]]
            if b not in trans:trans[b]=t;stack.append(b)
            if b not in images:images[b]={v:i for i,v in enumerate(expand(trans[b]))}
            v=[images[b][z] for z in t]
            assert expand(v)[p]==p
            if v!=I:sub.add(tuple(v))
    return set(trans),sorted(sub)
def descend(p,v):
    b=p&-p
    z=v^p if v&b else v
    return (z&(b-1))|((z//(b*2))*b)
def plane_orbits(stab,p):
    maps=[expand([descend(p,v) for j,v in enumerate(t) if (1<<j)!=p&-p]) for t in stab]
    remaining=set(families.allplanes(256));out=[]
    for a,b in sorted(remaining):
        if (a,b) not in remaining:continue
        remaining.remove((a,b));stack=[(a,b)];n=0
        while stack:
            c,d=stack.pop();n+=1
            for u in maps:
                v=families.canon(u[c],u[d])
                if v in remaining:remaining.remove(v);stack.append(v)
        out.append([a,b,n])
    return out
def low(x):
    a=[w.bit_count() for w in x]
    gen=[1<<x for x in sorted(set(a)) if x!=a[0]]
    eq=[1<<w for w in a]
    for s in range(len(x).bit_length()-1):
        for i in range(len(x)):
            if i>>s&1:eq[i]^=eq[i^(1<<s)]
    for i,t in enumerate(eq):
        if i.bit_count()<3:continue
        v=next((v for v in gen if (v&t).bit_count()%2),0)
        if v:gen=[z^v if (z&t).bit_count()%2 else z for z in gen if z!=v]
    rank=[]
    for z in expand(gen)[1:]:
        L={0}
        for k in range(len(x).bit_length()-1):
            r=sum(1<<j for j in range(len(x).bit_length()-1) if j!=k and (z&eq[(1<<j)^(1<<k)]).bit_count()%2)
            L.update({e^r for e in L})
        rank.append(len(L).bit_length()-1)
    return sorted(rank)
def profiles(ids):
    for i,h,g,ans in missed(ids):
        todo=set(ans);x=expand(g)
        while todo:
            p=min(todo);orbit,stab=maps(g,p);assert orbit<=todo
            todo-=orbit
            side0=[w for j,w in enumerate(x) if not (j&p).bit_count()%2]
            side1=[w for j,w in enumerate(x) if (j&p).bit_count()%2]
            yield i,g,p,ans[p],orbit,stab,side0,side1
if __name__=='__main__':
    for i,g,p,kind,orbit,stab,a,b in profiles({95293,108731,108866}):
        print(i,p,kind,len(orbit),len(stab),low(a),low(b),Counter(w.bit_count() for w in b))
