"""Unrounded direction counts, using the audited sides baseline."""
from pathlib import Path
import sys,json
R=Path(__file__).resolve().parent;sys.path.insert(0,str(R))
from links import *
def current(key='sides'):
    a=json.loads((R/'lead_audit'/('audit_'+key+'.json')).read_text());d=R/a['run']
    assert a['all_passed'] and a==json.loads((d/'result.json').read_text())
    return a,d
def gaps(key='sides'):
    a,d=current(key);ids={i for k,i,*r in read(d/'pending9.txt')}
    q={v[1] for v in read(d/'conditional8.txt')};strong={i for i,*r in rows()[1]}-{v[1] for v in read(d/'pending8.txt')}
    for i,h,g,m in missed(ids):
        b=i in a['endpoints'][1]['open_ids']
        w={p:tuple(u for u in lst if u not in (q|strong)) for p,(v,lst) in m.items() if set(lst)-(q|strong)}
        yield i,h,b,g,w
if __name__=='__main__':
    first=Counter();nextcase=Counter()
    for i,h,b,g,w in gaps():
        freq=Counter(w.values());inside=sum(1 for p in w for z in w if p<z<p^z and p^z in w)
        if b or not h:print(i,'B' if b else '-',('hot' if h else '-'),len(w),inside,dict(freq))
        if not h:
            if len(freq)==1:first.update(freq.keys())
            if b:nextcase.update(freq.keys())
    print(first);print(nextcase)
