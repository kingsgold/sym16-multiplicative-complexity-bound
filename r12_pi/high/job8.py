"""Cold wide closures. Derive every face from the last complete r10 complement."""
from pathlib import Path
import os,sys,json,re,time,subprocess,resource,shutil
D=Path(__file__).resolve().parent;R=D.parent;sys.path.insert(0,str(R))
import links,guard
from links import read,dump,expand,profile,families
GROUPS={'main':[18976,57136,83166,85119,90737,105982,106939,107134,107381],
        'aux':[665,685,51630,51631,69520,85118,101795],
        'pair':[18976,83166]}
def rows(group):
    seven,eight,_,prior=links.rows();db={profile(expand(g)) for i,h,*g in seven};out=[]
    for i,h,*g in eight:
        if i not in GROUPS[group]:continue
        if not h or i in prior:raise ValueError('condition')
        x=expand(g);weak=[p for p in range(1,128) if profile([v for j,v in enumerate(x) if not (j&p).bit_count()%2]) in db]
        out.append((i,g,weak))
    if [t[0] for t in out]!=GROUPS[group]:raise ValueError('family population')
    return out
def pack(pool):
    lines=[[len(pool)]]
    for i,g,weak in pool:
        generators=families.actions(g);total,reps=families.represented(set(weak),generators)
        lines.append([i,*g,len(weak),*weak,len(generators)])
        lines.extend([t[1<<j] for j in range(8)] for t in generators)
        lines.append([total,len(reps)]);lines.extend(reps)
    return dump(lines)
def assets(group):
    return {**{f:(guard.P/'lift'/f).read_bytes() for f in ('check.cpp','solve.cpp','view.hpp')},'job8.py':(D/'job8.py').read_bytes(),
            **{f:(guard.HOME/'r10_pi/pair'/f).read_bytes() for f in ('families.py','space.hpp','mixed.inc')},
            **{f:(R/f).read_bytes() for f in ('links.py','guard.py')}}

def damage(src):
    rows=[list(map(int,s.split())) for s in src.splitlines()];i=rows[1][0];m=rows[1][-1]
    yield 'population','0\n',''
    v=rows[1][:];v[8]=v[7];yield 'anchor',dump([rows[0],v]),''
    v=rows[1][:];v[10]=128;yield 'slope',dump([rows[0],v]),''
    v=rows[2][:];v[0]=v[1];yield 'isometry',dump(rows[:2]+[v]),''
    v=rows[3+m][:];v[-1]+=1;yield 'mass',dump(rows[:3+m]+[v]),''
    yield 'verdict',src,f'{i} 3 0\n'
    yield 'dependent',src,f'{i} 2 1 1 1\n'
    yield 'trailing',src,dump([[x,0,0] for x in metadata(rows)])+'0\n'

def metadata(rows):
    k=1;ids=[]
    for j in range(rows[0][0]):
        ids.append(rows[k][0]);k+=1+rows[k][-1];k+=1+rows[k][1]
    if k!=len(rows):raise ValueError('trailing')
    return ids

def run(group,label,cap):
    if os.nice(0)<10 or os.sched_getaffinity(0)!={0} or resource.getrlimit(resource.RLIMIT_AS)[0]!=3221225472:raise RuntimeError('budget')
    if not re.fullmatch('[a-z0-9-]+',label):raise ValueError('label')
    p=R/'runs'/label;p.mkdir(parents=True);start=time.monotonic();log=(p/'output.log').open('x',buffering=1)
    mode='Q'
    for f,z in assets(group).items():(p/f).write_bytes(z)
    pool=rows(group);ids=[t[0] for t in pool];src=pack(pool);(p/'input.txt').write_text(src)
    def cmd(args,why=None,timeout=180):
        res=subprocess.run(args,cwd=p,text=True,capture_output=True,timeout=timeout);log.write(res.stdout+res.stderr)
        if why is None:
            if res.returncode or res.stderr:raise RuntimeError((args,res.returncode,res.stderr[:1024]))
        elif res.returncode!=1 or res.stderr.strip()!='REJECT '+why:raise RuntimeError((why,res.stderr))
    def build(f):cmd(['g++','-Wall','-O3','-march=native','-std=c++17',f+'.cpp','-o',f])
    build('check');controls=[];empty=dump([[i,0,0] for i in ids]);(p/'empty.txt').write_text(empty)
    cmd(['./check','input.txt','empty.txt','initial.txt',mode])
    for k,(why,source,c) in enumerate(damage(src)):
        a=f'bad{k}.in';b=f'bad{k}.txt';(p/a).write_text(source);(p/b).write_text(c);cmd(['./check',a,b,'negative.txt',mode],why);controls.append(why)
    build('solve');cmd(['./solve','input.txt','proof.txt','ledger.txt',str(cap),mode],timeout=1700);print(label,'generator',time.monotonic()-start,flush=True)
    cmd(['./check','input.txt','proof.txt','accepted.txt',mode],timeout=2400)
    for i,cert,ledger,verified in zip(ids,read(p/'proof.txt'),read(p/'ledger.txt'),read(p/'accepted.txt'),strict=True):
        if i!=cert[0] or not cert[:3]==ledger[:3]==verified:raise ValueError('disagreement')
    log.write('END CHECKED\n');log.close();info=dict(group=group,auto_submit=False,controls=controls,cap=cap,
       seconds=round(time.monotonic()-start,2),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    (p/'result.json').write_text(json.dumps(info,indent=2)+'\n');print(label,info,read(p/'accepted.txt'),flush=True)
if __name__=='__main__':
    for name in sys.argv[3:]:run(sys.argv[1],name,int(sys.argv[2]))
