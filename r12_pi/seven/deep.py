"""Try demand three inside the 108766 seven-dimensional face with mask 15."""
from pathlib import Path
import sys,re,resource,json,time,subprocess
D=Path(__file__).resolve().parent;R=D.parent;sys.path[:0]=[str(R),str(R/'sides')]
import guard,links,sheet
from links import families,expand,read,dump

def data():
    g,=[g for i,h,*g in links.rows()[1] if i==108766 and h]
    x=[v for j,v in enumerate(expand(g)) if not (j&15).bit_count()%2]
    z=[x[1<<k] for k in range(7)]
    if expand(z)!=x or z[6]!=65535:raise RuntimeError('face')
    gen=families.actions(z);todo=set(families.allplanes(128));reps=[]
    for a,b in sorted(todo):
        if (a,b) not in todo:continue
        todo.remove((a,b));stack=[(a,b)];m=0
        while stack:
            p,q=stack.pop();m+=1
            for t in gen:
                w=families.canon(t[p],t[q])
                if w in todo:todo.remove(w);stack.append(w)
        reps.append([a,b,m])
    return [[1],[108766,*z,63,*range(1,64),len(gen)],*[[t[1<<j] for j in range(7)] for t in gen],[2667,len(reps)],*reps]

def files():
    return {**{f:(D/f).read_bytes() for f in ['check.cpp','solve.cpp','view.hpp','deep.py']},
            **{f:(guard.HOME/'r10_pi/pair'/f).read_bytes() for f in ['space.hpp','mixed.inc','families.py']},
            **{f:(R/f).read_bytes() for f in ['guard.py','links.py']}}

def defects(rows):
    src=dump(rows);j=rows[1][-1]+3
    yield 'population','2\n',''
    v=rows[1][:];v[7]=v[6];yield 'anchor',dump([rows[0],v]),''
    v=rows[1][:];v[9]=64;yield 'slope',dump([rows[0],v]),''
    v=rows[2][:];v[0]=v[1];yield 'isometry',dump([*rows[:2],v]),''
    v=rows[j][:];v[2]+=1;yield 'mass',dump([*rows[:j],v]),''
    yield 'root',src,'0 1 0\n'
    yield 'dependent',src,'108766 2 1 1 1\n'
    yield 'targets',src,'108766 2 1 1 2\n'
    yield 'trailing',src,'108766 0 0 1\n'

def run(label,cap):
    sheet.budget();start=time.monotonic()
    if not re.fullmatch('[a-z0-9-]+',label):raise ValueError('name')
    p=R/'runs'/label;p.mkdir(parents=True);log=(p/'output.log').open('x',buffering=1)
    for f,blob in files().items():(p/f).write_bytes(blob)
    rows=data();(p/'input.txt').write_text(dump(rows));(p/'empty.txt').write_text('108766 0 0\n')
    def cmd(args,why=None,timeout=150):
        q=subprocess.run(args,cwd=p,text=True,capture_output=True,timeout=timeout);log.write(q.stdout+q.stderr)
        if why is None:
            if q.returncode or q.stderr:raise RuntimeError((args,q.returncode,q.stderr[:1400]))
        elif q.returncode!=1 or q.stderr.strip()!='REJECT '+why:raise RuntimeError((why,q.stderr))
    def build(f):cmd(['g++','-Wall','-std=c++17','-O3','-march=native',f+'.cpp','-o',f])
    controls=[];build('check');cmd(['./check','input.txt','empty.txt','initial.txt','S'])
    for j,(reason,a,b) in enumerate(defects(rows)):
        x=f'bad{j}.in';y=f'bad{j}.txt';(p/x).write_text(a);(p/y).write_text(b);cmd(['./check',x,y,'reject.txt','S'],reason);controls.append(reason)
    build('solve');cmd(['./solve','input.txt','proof.txt','ledger.txt',str(cap)],timeout=700);print(label,read(p/'ledger.txt'),flush=True)
    cmd(['./check','input.txt','proof.txt','accepted.txt','S'],timeout=1250)
    if read(p/'accepted.txt')!=[read(p/'proof.txt')[0][:3]]:raise RuntimeError('disagree')
    log.write('END CHECKED\n');log.close();meta=dict(auto_submit=False,cap=cap,controls=controls,seconds=round(time.monotonic()-start,2),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    (p/'result.json').write_text(json.dumps(meta,indent=2)+'\n');print(label,meta,flush=True)
if __name__=='__main__':
    for label in sys.argv[2:]:run(label,int(sys.argv[1]))
