"""Locate actual remaining section obligations. A signature match is only a candidate."""
from collections import Counter,defaultdict
from pathlib import Path
import sys,json
R=Path(__file__).resolve().parent;sys.path.insert(0,str(R))
import guard
sys.path[:0]=[str(guard.HOME/'r10_pi'),str(guard.HOME/'r10_pi/pair')]
from geometry import expand,read,profile,dump
import families
def rows():
    d=guard.prior()
    return [read(d/'pending7.txt'),*[ [r[1:] for r in read(d/f'pending{j}.txt')] for j in (8,9)],{v[1] for v in read(d/'conditional8.txt')}]
def cols(g):
    return Counter(sum(((v>>i)&1)<<j for j,v in enumerate(g)) for i in range(16))
def hosts(g):
    sizes=list(cols(g).values());n=sum(t//2 for t in sizes)
    return (n>=4,n>=3 and max(sizes)>=4)
def missed(ids=None):
    _,eight,nine,receipts=rows()
    db=defaultdict(list)
    for i,h,*g in eight:db[profile(expand(g))].append(i)
    tape=read(guard.P/'runs/cascade/proof.txt')
    masks={t[1]:t[3:] for t in tape if t[0]==9}
    for i,h,*g in nine:
        if ids and i not in ids:continue
        X=expand(g);ans={}
        for p,m in enumerate(masks[i],1):
            if m==1:continue
            match=db[profile([v for j,v in enumerate(X) if (j&p).bit_count()%2==0])]
            if not match or (m==2)!=(set(match)<=receipts):raise ValueError('coverage')
            ans[p]=(m,tuple(j for j in match if m==2 or j not in receipts))
        yield i,h,g,ans
def summary():
    unique=Counter();total=Counter();second=Counter()
    for i,h,g,ans in missed():
        keys={t for k,v in ans.values() if k==3 for t in v}
        if h:continue
        total.update(keys)
        if len(keys)==1:unique.update(keys)
        a,b=hosts(g)
        if b:second.update(keys)
        if a or b or len(keys)==0:print(i, 'A' if a else 'B' if b else '-', len(ans),Counter(v for k,v in ans.values() if k==3),list(ans.items()) if a else '')
    print('unique',unique,'all',total,'second',second)
if __name__=='__main__':summary()
