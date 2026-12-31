"""Compare six-face projections with a raw 10-variable plane walk."""
from pathlib import Path
import sys,json,time,resource,subprocess,re
D=Path(__file__).resolve().parent;R=D.parent;sys.path[:0]=[str(D),str(R),str(R/'sides')]
import under,cuts,sheet
from links import dump,read
def assets():
    s=(R/'ten/check.cpp').read_text()
    header=s[s.index('static set<V> supports'):s.index('static V columns')]
    return {'interpolate.hpp':header.encode(),'check.cpp':(D/'check.cpp').read_bytes(),'probe.py':(D/'probe.py').read_bytes(),'under.py':(D/'under.py').read_bytes()}
def packet(label):
    flags={r[0]:r for r in read(R/'runs'/label/'checked.txt')};out=[[6]]
    for h,maps,bad,lines,chosen in cuts.active():
        out.extend([h[:-1],*[[o,*[perm[1<<i] for i in range(9)]] for perm,o in maps],[len(bad),*sorted(bad)],[len(chosen)]])
        for row in chosen:out.extend([[row[0],*row[3:]],flags[row[0]]])
    return out
def expected(label):
    ledger=[];exceptions=[]
    for i,s,y,good,bad,records,maps,chosen in under.profiles(label):
        assert under.low(y)=={(1,1):1,(2,6):2,(3,5):4}
        ledger.append([i,s,sum(map(len,good.values())),len(records),sum(bool(l or v) for t,l,v in records),sum(len(l) for t,l,v in records),sum(len(v) for t,l,v in records)])
        for (p,q,r),lin,mixed in records:
            exceptions.extend([[i,s,p,q,a,b] for a,b in sorted(lin+[(v,w+512) for v,w in mixed])])
    return ledger,exceptions
def damage(src):
    yield 'count','0\n'
    t=src[1][:];t[1]=0;yield 'cell',dump([src[0],t])
    t=src[1][:];t[3]=t[4];yield 'rank',dump([src[0],t])
    t=src[2][:];t[1]=t[2];yield 'action',dump([*src[:2],t])
    j=src[1][-1]+2;t=src[j][:];t[2]=t[1];yield 'slope',dump([*src[:j],t])
    j+=2;t=src[j][:];t[3]^=1;yield 'section',dump([*src[:j],t])
    j+=1;t=src[j][:];t[1]=3;yield 'side bit',dump([*src[:j],t])
    yield 'trailing',dump(src)+'1\n'
def run(parent,label):
    sheet.budget();start=time.monotonic()
    if not all(re.fullmatch('[a-z0-9-]+',v) for v in [parent,label]):raise ValueError('name')
    p=R/'runs'/label;p.mkdir(parents=True);log=(p/'output.log').open('x',buffering=1)
    for f,v in assets().items():(p/f).write_bytes(v)
    def cmd(args,why=None):
        t=subprocess.run(args,cwd=p,text=True,capture_output=True,timeout=180);log.write(t.stdout+t.stderr)
        if why is None:
            if t.returncode or t.stderr:raise RuntimeError((args,t.returncode,t.stderr[:1500]))
        elif t.returncode!=1 or t.stderr.strip()!='REJECT '+why:raise RuntimeError((why,t.stderr))
    cmd(['g++','-Wall','-march=native','-std=c++17','-O3','check.cpp','-o','check'])
    src=packet(parent);(p/'input.txt').write_text(dump(src));controls=[]
    for j,(why,v) in enumerate(damage(src)):
        f=f'broken{j}.txt';(p/f).write_text(v);cmd(['./check',f,'bad.txt','extra.txt'],why);controls.append(why)
    cmd(['./check','input.txt','accepted.txt','residual.txt'])
    ledger,ex=expected(parent);(p/'ledger.txt').write_text(dump(ledger));(p/'proposed.txt').write_text(dump(ex))
    if read(p/'accepted.txt')!=ledger or read(p/'residual.txt')!=ex:raise RuntimeError('cross table')
    log.write('END CHECKED\n');log.close();meta=dict(auto_submit=False,source=parent,controls=controls,seconds=round(time.monotonic()-start,2),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    (p/'result.json').write_text(json.dumps(meta,indent=2)+'\n');print(label,meta,ledger,flush=True)
if __name__=='__main__':
    mode,a,b,x,y=sys.argv[1:]
    if mode=='build':
        for local in (a,b):cuts.run(local)
    elif mode!='new':raise ValueError('mode')
    for local,upper in [(a,x),(b,y)]:run(local,upper)
