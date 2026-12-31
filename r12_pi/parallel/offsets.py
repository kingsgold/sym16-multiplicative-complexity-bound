"""Parallel sheets for the second endpoint; pointwise actions from the nine-cell."""
from pathlib import Path
import sys,os,subprocess,json,resource,re,time
D=Path(__file__).resolve().parent;R=D.parent;sys.path.insert(0,str(R))
import links,guard,actions
from links import expand,dump,read
def budget():
    if os.nice(0)<10 or os.sched_getaffinity(0)!={0} or resource.getrlimit(resource.RLIMIT_AS)[0]!=3221225472:raise RuntimeError('budget')

def cases(group):
    out=[]
    for i,g,p,kind,orbit,stab,x,y in actions.profiles({24,263,948,9896,19391,19810,20877}):
        if not set(kind[1])&{69526,96455,97245}:continue
        if 2 in actions.low(y):raise ValueError('hot opposite')
        b=p&-p;maps=[]
        for u in stab:
            c=[x for j,x in enumerate(u) if 1<<j!=b];offset=sum(int(bool(v&b))<<j for j,v in enumerate(c))
            maps.append([*[actions.descend(p,v) for v in c],offset])
        reps=actions.plane_orbits(stab,p);out.append((i,p,g,maps,reps))
    if group!='residual' or len(out)!=9:raise ValueError('group')
    return out
def packet(rows):
    data=[[len(rows)]]
    for i,p,g,a,r in rows:data.extend([[i,p,*g,len(a)],*a,[len(r)],*r])
    return dump(data)

def files():
    v=(guard.P/'other/verify.cpp').read_text()
    if v.count('1<=n&&n<=8,')!=1:raise RuntimeError('population')
    v=v.replace('1<=n&&n<=8,','n==9,')
    return {'verify.cpp':v.encode(),**{f:(guard.P/'other'/f).read_bytes() for f in ['search.cpp','view.hpp','invariant.hpp']},'offsets.py':(D/'offsets.py').read_bytes(),
            **{f:(R/f).read_bytes() for f in ['guard.py','links.py','actions.py']},
            **{f:(guard.HOME/'r10_pi/pair'/f).read_bytes() for f in ['mixed.inc','space.hpp']}}

def damage(rows):
    i,p,g,a,r=rows[0];origin=packet(rows);empty=dump([[j,q,0,0,0] for j,q,*_ in rows])
    yield 'count','10\n',''
    lines=[list(map(int,t.split())) for t in origin.splitlines()];v=lines[1][:];v[3]=v[2];yield 'rank',dump([lines[0],v]),''
    v=lines[2][:];v[-1]=256;yield 'offset',dump([*lines[:2],v]),''
    v=lines[2][:];v[0]=v[1];yield 'isometry',dump([*lines[:2],v]),''
    j=len(a)+3;v=lines[j][:];v[2]+=1;yield 'mass',dump([*lines[:j],v]),''
    yield 'label',origin,f'0 {p} 0 0 0\n'
    yield 'slope',origin,f'{i} {p} 1 0 0\n'
    yield 'paid',origin,f'{i} {p} 2 1 0 1 1\n'
    yield 'trailing',origin,empty+'0\n'

def run(group,label,cap):
    budget();start=time.monotonic()
    if not re.fullmatch('[a-z0-9-]+',label):raise ValueError('label')
    p=R/'runs'/label;p.mkdir(parents=True);log=(p/'output.log').open('x',buffering=1)
    for f,b in files().items():(p/f).write_bytes(b)
    rows=cases(group);(p/'input.txt').write_text(packet(rows));(p/'empty.txt').write_text(dump([[i,q,0,0,0] for i,q,*_ in rows]))
    def cmd(args,why=None,timeout=150):
        res=subprocess.run(args,cwd=p,capture_output=True,text=True,timeout=timeout);log.write(res.stdout+res.stderr)
        if why is None:
            if res.returncode or res.stderr:raise RuntimeError((args,res.returncode,res.stderr[:1150]))
        elif res.returncode!=1 or res.stderr.strip()!='REJECT '+why:raise RuntimeError((why,res.stderr))
    def build(f):cmd(['g++','-Wall','-O3','-march=native','-std=c++17',f+'.cpp','-o',f])
    build('verify');controls=[];cmd(['./verify','input.txt','empty.txt','initial.txt'])
    for j,(why,source,tape) in enumerate(damage(rows)):
        a=f'bad{j}.in';b=f'bad{j}.txt';(p/a).write_text(source);(p/b).write_text(tape);cmd(['./verify',a,b,'reject.txt'],why);controls.append(why)
    build('search');cmd(['./search','input.txt','proof.txt','ledger.txt',str(cap)],timeout=1600);print(label,read(p/'ledger.txt'),flush=True)
    cmd(['./verify','input.txt','proof.txt','accepted.txt'],timeout=2000)
    for z,t,v in zip(read(p/'ledger.txt'),read(p/'proof.txt'),read(p/'accepted.txt'),strict=True):
        if z[:4]!=v[:4] or t[:5]!=v:raise ValueError('ledger')
    log.write('END CHECKED\n');log.close();meta=dict(group=group,auto_submit=False,cap=cap,controls=controls,seconds=round(time.monotonic()-start,2),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    (p/'result.json').write_text(json.dumps(meta,indent=2)+'\n');print(label,meta,flush=True)
if __name__=='__main__':
    for label in sys.argv[3:]:run(sys.argv[1],label,int(sys.argv[2]))
