"""One paid extension after a free ninth generator, no mandatory first affine gate."""
from pathlib import Path
import sys,re,time,json,subprocess,resource
D=Path(__file__).resolve().parent;R=D.parent;sys.path[:0]=[str(D),str(R),str(R/'sides')]
import model,sheet,guard
from links import read,dump

def files():
    return {**{f:(D/f).read_bytes() for f in ['trial.py','model.py','check.cpp','solve.cpp']},
            **{f:(guard.HOME/'r10_pi/pair'/f).read_bytes() for f in ['space.hpp','mixed.inc']},
            'view.hpp':(guard.P/'lift/view.hpp').read_bytes(),**{f:(R/f).read_bytes() for f in ['guard.py','links.py']}}

def damage(origin):
    z=[list(map(int,s.split())) for s in origin.splitlines()]
    yield 'population','0\n',''
    t=z[1][:];t[8]=t[7];yield 'anchor',dump([z[0],t]),''
    t=z[1][:];t[9:11]=[1,2];yield 'free plane',dump([z[0],t]),''
    t=z[1][:];t[12]=128;yield 'slope',dump([z[0],t]),''
    t=z[2][:];t[0]=t[1];yield 'isometry',dump(z[:2]+[t]),''
    m=z[1][-1]+3;t=z[m][:];t[2]+=1;yield 'mass',dump(z[:m]+[t]),''
    yield 'root',origin,'1 1 0\n'
    yield 'first gate',origin,'92526 2 1 1 2\n'
    yield 'trailing',origin,'92526 0 0 1\n'

def run(name,cap):
    sheet.budget();start=time.monotonic()
    if not re.fullmatch('[a-z0-9-]+',name):raise ValueError('name')
    p=R/'runs'/name;p.mkdir(parents=True);log=(p/'output.log').open('x',buffering=1)
    for f,blob in files().items():(p/f).write_bytes(blob)
    src='1\n'+model.pack(model.data());(p/'input.txt').write_text(src);(p/'empty.txt').write_text('92526 0 0\n')
    def cmd(args,why=None,timeout=150):
        q=subprocess.run(args,cwd=p,text=True,capture_output=True,timeout=timeout);log.write(q.stdout+q.stderr)
        if why is None:
            if q.returncode or q.stderr:raise RuntimeError((q.returncode,q.stderr[:1400]))
        elif q.returncode!=1 or q.stderr.strip()!='REJECT '+why:raise RuntimeError((why,q.stderr))
    def build(f):cmd(['g++','-Wall','-std=c++17','-O3','-march=native',f+'.cpp','-o',f])
    controls=[];build('check');cmd(['./check','input.txt','empty.txt','initial.txt'])
    for j,(reason,a,b) in enumerate(damage(src)):
        x=f'bad{j}.in';y=f'bad{j}.txt';(p/x).write_text(a);(p/y).write_text(b);cmd(['./check',x,y,'reject.txt'],reason);controls.append(reason)
    build('solve');cmd(['./solve','input.txt','proof.txt','ledger.txt',str(cap)],timeout=1600);print(name,read(p/'ledger.txt'),flush=True)
    cmd(['./check','input.txt','proof.txt','accepted.txt'],timeout=2700)
    if read(p/'accepted.txt')!=[read(p/'proof.txt')[0][:3]]:raise RuntimeError('disagree')
    log.write('END CHECKED\n');log.close();meta=dict(auto_submit=False,cap=cap,controls=controls,seconds=round(time.monotonic()-start,2),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    (p/'result.json').write_text(json.dumps(meta,indent=2)+'\n');print(name,meta,flush=True)
if __name__=='__main__':
    for label in sys.argv[2:]:run(label,int(sys.argv[1]))
