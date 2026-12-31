"""Seven-cells on *both* sides of the remaining directions. No hot hypothesis on their parent."""
from pathlib import Path
import sys,time,resource,json,subprocess,re
D=Path(__file__).resolve().parent;R=D.parent;sys.path[:0]=[str(D),str(R),str(R/'sides'),str(R/'patch'),str(R/'strip')]
import sheet,guard,frontier,build,angles
from links import dump,read,expand
def assets():
    use=build.assets()
    out={f:use[f] for f in ('maketree.hpp','readtree.hpp','cube.cpp','factor.cpp','quotient.cpp','view.cpp','linear.cpp','project.cpp','review.cpp')}
    for f,a in [('tree.cpp','check(demand(x)&&!productive(x,8),"hot");'),('filter.cpp','assert(x.need()&&!x.hot().a);')]:
        src=use[f].decode()
        if src.count(a)!=1 or src.count('n<=64')!=1:raise ValueError('tree source')
        out[f]=src.replace(a,'').replace('n<=64','n<=512').encode()
    out['cuts.py']=(D/'cuts.py').read_bytes()
    return out
def active():
    a,d=frontier.current('patch');b,e=frontier.current('strip')
    assert a['strip']==b['run']
    u=R/'runs'/b['jobs'][0];geo=read(u/'cosets.txt');rows=read(u/'input.txt');j=1
    for i,s,n,m,k,*bad in read(d/'summary.txt'):
        h=geo[j];na=h[-2];assert h[:2]==[i,s] and h[-1]==n
        maps=[(expand(t),v) for v,*t in geo[j+1:j+na+1]];j+=na+1
        if m:
            lines={(p,q,p^q) for p in bad for q in bad if p<q<(p^q) and p^q in bad}
            assert len(lines)==m
            needed={v for l in lines for v in l}
            chosen=[]
            for p,z,r in geo[j:j+n]:
                if p in needed:
                    assert rows[r][1:5]==[i,s,p,0] and rows[r+1][1:5]==[i,s,p,1]
                    chosen.extend(rows[r:r+2])
            yield h,maps,set(bad),sorted(lines),chosen
        j+=n
    assert j==len(geo)
def tables():
    z=[[v[0],*v[5:]] for h,m,b,l,chosen in active() for v in chosen]
    assert 1<=len(z)<=512 and len({t[0] for t in z})==len(z)
    return [[len(z)],*z]
def run(label):
    sheet.budget();start=time.monotonic()
    if not re.fullmatch('[a-z0-9-]+',label):raise ValueError('name')
    p=R/'runs'/label;p.mkdir(parents=True);log=(p/'output.log').open('x',buffering=1)
    for f,v in assets().items():(p/f).write_bytes(v)
    def cmd(args,sec=180,why=None):
        t=subprocess.run(args,cwd=p,text=True,capture_output=True,timeout=sec);log.write(t.stdout+t.stderr)
        if why is None:
            if t.returncode or t.stderr:raise RuntimeError((args,t.returncode,t.stderr[:1500]))
        elif t.returncode!=1 or t.stderr.strip()!='REJECT '+why:raise RuntimeError((why,t.stderr))
    def compile_one(f):cmd(['g++','-Wall','-march=native','-std=c++17','-O3','-I',str(R),f+'.cpp','-o',f])
    compile_one('tree');src=tables();n=src[0][0];(p/'input.txt').write_text(dump(src))
    controls=[]
    for j,(why,v) in enumerate(build.tree_bad(n).items()):
        a=f'damaged{j}.bin';(p/a).write_bytes(v);cmd(['./tree','input.txt',a,'bad.txt'],why=why);controls.append('tree '+why)
    compile_one('filter');cmd(['./filter','input.txt','tree.bin','flags.txt'],sec=1400);cmd(['./tree','input.txt','tree.bin','checked.txt'],sec=1400)
    if (p/'flags.txt').read_bytes()!=(p/'checked.txt').read_bytes():raise RuntimeError('flags')
    log.write('END CHECKED\n');log.close();meta=dict(auto_submit=False,controls=controls,seconds=round(time.monotonic()-start,2),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    (p/'result.json').write_text(json.dumps(meta,indent=2)+'\n');print(label,n,meta,flush=True)
if __name__=='__main__':
    for label in sys.argv[1:]:run(label)
