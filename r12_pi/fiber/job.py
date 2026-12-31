"""Project an actual pair of parent signals into a single eight-cell extension."""
from pathlib import Path
import sys,json,re,time,resource,subprocess
D=Path(__file__).resolve().parent;R=D.parent;sys.path[:0]=[str(D),str(R),str(R/'sides')]
import route,guard,sheet
from links import dump,read
def files():
    return {**{f:(D/f).read_bytes() for f in ['check.cpp','solve.cpp','embed.cpp','job.py','route.py']},
        **{f:(guard.HOME/'r10_pi/pair'/f).read_bytes() for f in ['space.hpp','mixed.inc']},
        'invariant.hpp':(guard.P/'other/invariant.hpp').read_bytes()}
def packet():
    records,sheets,offers,hits=route.generate()
    order,left=route.select(offers,hits,sheets)
    assert not left
    profile={i:route.affine(v) for i,v in sheets.items()}
    def key(k):
        size,hot=profile[k[0]]
        return (hot,-size,-len(hits[k]),k)
    order.extend(sorted(set(hits)-set(order),key=key));n=len(order)
    src=[[n],*[[i,p,q,*sheets[i]] for i,p,q in order]]
    uses=[[len(records)],*[[len(hits[k]),*sorted(hits[k])] for k in order]]
    spaces=[h[:12] for h,*_ in route.cuts.active()]
    assert len(records)==7436 and n==253 and len(spaces)==6
    return src,uses,[[6],*spaces,[len(records)],*records],order,offers
def bind(order,offers,proof):
    claims={}
    for j,(k,z) in enumerate(zip(order,proof,strict=True),1):
        assert j==z[0]
        if z[1] in (1,3):claims[k]=j
    chosen=[]
    for j,row in enumerate(offers,1):
        take=min(row.keys()&claims.keys(),key=lambda k:claims[k],default=None)
        chosen.append([j,claims[take],*row[take]] if take else [j,0])
    return chosen
def lower_bad(src):
    raw=dump(src)
    yield 'population','0\n',''
    t=src[1][:];t[2]=t[1];yield 'plane',dump([src[0],t]),''
    t=src[1][:];t[4]=t[5];yield 'rank',dump([src[0],t]),''
    yield 'index',raw,'2 0 0\n'
    yield 'entry',raw,'1 2 1 0 0\n'
    yield 'not free',raw,'1 3 0\n'
    yield 'unknown',raw,'1 4 0\n'
    yield 'trailing',raw,dump([[j,0,0] for j in range(1,len(src))])+'1\n'
def upper_bad(cases,bound,receipts):
    raw=dump(cases)
    yield 'cells','0\n',''
    yield 'pairs',dump([*cases[:7],[0]]),''
    t=cases[8][:];t[3]=t[2];yield 'exit',dump([*cases[:8],t]),''
    yield 'pair id',raw,'0 0\n'
    yield 'locator',raw,'1 -1\n'
    unpaid=next((z[0] for z in receipts if z[1] not in (1,3)),None)
    if unpaid:yield 'unpaid',raw,f'1 {unpaid}\n'
    j=next((j for j,r in enumerate(bound) if r[1]),None)
    if j is not None:
        t=bound[j][:];t[2]=512;yield 'origin',raw,dump([*bound[:j],t])
        t=bound[j][:];t[3]=0;yield 'column',raw,dump([*bound[:j],t])
        t=bound[j][:];t[4]=t[3];yield 'injection',raw,dump([*bound[:j],t])
    yield 'trailing',raw,dump(bound)+'1\n'
def run(label,cap=16000):
    sheet.budget();start=time.monotonic()
    if not re.fullmatch('[a-z0-9-]+',label):raise ValueError('label')
    p=R/'runs'/label;p.mkdir(parents=True);log=(p/'output.log').open('x',buffering=1)
    for f,v in files().items():(p/f).write_bytes(v)
    def cmd(args,sec=180,why=None):
        t=subprocess.run(args,cwd=p,text=True,capture_output=True,timeout=sec);log.write(t.stdout+t.stderr)
        if why is None:
            if t.returncode or t.stderr:raise RuntimeError((args,t.returncode,t.stderr[:1500]))
        elif t.returncode!=1 or t.stderr.strip()!='REJECT '+why:raise RuntimeError((why,t.stderr))
    def compile_one(f):cmd(['g++','-Wall','-march=native','-std=c++17','-O3',f+'.cpp','-o',f])
    compile_one('check');compile_one('embed')
    src,uses,cases,order,offers=packet();n=len(order)
    for f,z in [('input',src),('uses',uses),('pairs',cases),('empty',[[j,0,0] for j in range(1,n+1)])]:(p/(f+'.txt')).write_text(dump(z))
    cmd(['./check','input.txt','empty.txt','initial.txt']);controls=[]
    for j,(why,v,t) in enumerate(lower_bad(src)):
        a=f'bad{j}.in';b=f'bad{j}.proof';(p/a).write_text(v);(p/b).write_text(t);cmd(['./check',a,b,'invalid.txt'],why=why);controls.append('local '+why)
    compile_one('solve');cmd(['./solve','input.txt','uses.txt','proof.txt','ledger.txt',str(cap)],sec=2400)
    cmd(['./check','input.txt','proof.txt','accepted.txt'],sec=3000)
    proof=read(p/'proof.txt');receipts=read(p/'accepted.txt');routing=bind(order,offers,proof);(p/'route.txt').write_text(dump(routing))
    cmd(['./embed','input.txt','accepted.txt','pairs.txt','route.txt','assigned.txt'])
    if read(p/'assigned.txt')!=[t[:2] for t in routing] or [t[:3] for t in proof]!=[t[:3] for t in receipts]:raise RuntimeError('tags')
    for j,(why,v,t) in enumerate(upper_bad(cases,routing,receipts)):
        a=f'spoil{j}.in';b=f'spoil{j}.proof';(p/a).write_text(v);(p/b).write_text(t)
        cmd(['./embed','input.txt','accepted.txt',a,b,'badout.txt'],why=why);controls.append('parent '+why)
    log.write('END CHECKED\n');log.close()
    meta=dict(auto_submit=False,controls=controls,cap=cap,seconds=round(time.monotonic()-start,2),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    (p/'result.json').write_text(json.dumps(meta,indent=2)+'\n')
    print(label,meta,dict(route.Counter(z[1] for z in proof)),dict(route.Counter(tuple(v[:2]) for r,v in zip(routing,cases[8:],strict=True) if not r[1])),flush=True)
if __name__=='__main__':
    for label in sys.argv[1:]:run(label)
