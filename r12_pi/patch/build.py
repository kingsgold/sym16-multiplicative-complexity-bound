"""Coarsen each shifted 8D problem by verified 7D certificates before closure."""
from pathlib import Path
import sys,json,resource,time,subprocess,re
D=Path(__file__).resolve().parent;R=D.parent;sys.path[:0]=[str(D),str(R),str(R/'strip'),str(R/'sides')]
import guard,pickers,sheet,frontier
from links import families,dump,read,expand

def assets():
    return {**{f:(D/f).read_bytes() for f in ['tree.cpp','check.cpp','filter.cpp','search.cpp','build.py']},
        **{f:(R/'strip'/f).read_bytes() for f in ['deficits.py','choices.py','pickers.py']},
        **{f:(guard.P/'other'/f).read_bytes() for f in ['view.hpp','invariant.hpp']},
        **{f:(guard.HOME/'r10_pi/pair'/f).read_bytes() for f in ['mixed.inc','space.hpp','families.py']},
        **{f:(guard.HOME/'r06_pi'/f).read_bytes() for f in ['maketree.hpp','readtree.hpp']},
        **{f:(guard.HOME/'r05_pi'/f).read_bytes() for f in ['cube.cpp','factor.cpp','quotient.cpp','view.cpp','linear.cpp','project.cpp','review.cpp']}}

def tables(items):return [[len(items)],*[[v[0],*v[5:]] for v,g in items]]

def packet(items,flags):
    payload=[[len(items)]];info={}
    for (row,gen),f in zip(items,flags,strict=True):
        key=row[0];assert f[0]==key and len(f)==256
        images=[expand(t[:8]) for t in gen];missing={p for p in range(1,256) if not f[p]}
        # Propagate all covered directions first. No residual orbit may
        # have an already verified member on any plane.
        done=set(range(1,256))-missing;stack=list(done)
        while stack:
            p=stack.pop()
            for t in images:
                if t[p] not in done:done.add(t[p]);stack.append(t[p])
        todo={(p,q) for p,q in families.allplanes(256) if p not in done and q not in done and p^q not in done}
        count=len(todo);reps=[]
        for a,b in sorted(todo):
            if (a,b) not in todo:continue
            queue=[(a,b)];todo.remove((a,b));m=0
            while queue:
                p,q=queue.pop();m+=1
                for t in images:
                    z=families.canon(t[p],t[q])
                    if z in todo:todo.remove(z);queue.append(z)
            reps.append([a,b,m])
        assert sum(r[2] for r in reps)==count
        payload.extend([[key,*row[5:],len(gen)],*gen,[len(reps)],*reps])
        info[key]=[255-len(missing),count,len(reps)]
    return payload,info

def tree_bad(n):
    return {'side':b'\x03','truncated':b'\x01','bad kernel':bytes([1,1,0,0]),'opcode':bytes([1,9]),'cell price':bytes([1,4]),'trailing':bytes(255*n+1)}

def pair_bad(data,items):
    text=dump(data);i=data[1][0]
    yield 'population','0\n',''
    v=data[1][:];v[2]=v[3];yield 'rank',dump([data[0],v]),''
    v=data[2][:];v[8]=256;yield 'offset',dump([*data[:2],v]),''
    v=data[2][:];v[1]=v[0];yield 'isometry',dump([*data[:2],v]),''
    j=data[1][-1]+2;v=data[j][:];v[0]+=1;yield 'orbits',dump([*data[:j],v]),''
    yield 'label',text,'0 1 0\n'
    yield 'paid',text,f'{i} 2 1 1 1\n'
    yield 'trailing',text,dump([[r[0],0,0] for r,g in items])+'1\n'

def run(label,cap):
    sheet.budget();start=time.monotonic()
    if not re.fullmatch('[a-z0-9-]+',label):raise ValueError('name')
    p=R/'runs'/label;p.mkdir(parents=True);log=(p/'output.log').open('x',buffering=1)
    for f,v in assets().items():(p/f).write_bytes(v)
    def cmd(args,sec=180,why=None):
        t=subprocess.run(args,cwd=p,text=True,capture_output=True,timeout=sec);log.write(t.stdout+t.stderr)
        if why is None:
            if t.returncode or t.stderr:raise RuntimeError((args,t.returncode,t.stderr[:1500]))
        elif t.returncode!=1 or t.stderr.strip()!='REJECT '+why:raise RuntimeError((why,t.stderr))
    def build(f):cmd(['g++','-Wall','-march=native','-std=c++17','-O3','-I',str(R),f+'.cpp','-o',f])
    build('tree');build('check');items=list(pickers.choose());n=len(items);(p/'input.txt').write_text(dump(tables(items)))
    controls=[]
    for j,(why,v) in enumerate(tree_bad(n).items()):
        a=f'damaged{j}.bin';(p/a).write_bytes(v);cmd(['./tree','input.txt',a,'bad.txt'],why=why);controls.append('tree '+why)
    build('filter');cmd(['./filter','input.txt','tree.bin','flags.txt'],sec=420);cmd(['./tree','input.txt','tree.bin','checked.txt'],sec=420)
    if (p/'flags.txt').read_bytes()!=(p/'checked.txt').read_bytes():raise RuntimeError('flags')
    data,info=packet(items,read(p/'flags.txt'));(p/'reps.txt').write_text(dump(data));print(label,info,flush=True)
    empty=dump([[r[0],0,0] for r,g in items]);(p/'empty.txt').write_text(empty);cmd(['./check','reps.txt','checked.txt','empty.txt','initial.txt'])
    for j,(why,v,t) in enumerate(pair_bad(data,items)):
        a=f'bad{j}.in';b=f'bad{j}.proof';(p/a).write_text(v);(p/b).write_text(t);cmd(['./check',a,'checked.txt',b,'reject.txt'],why=why);controls.append('pair '+why)
    build('search');cmd(['./search','reps.txt','proof.txt','ledger.txt',str(cap)],sec=2100);cmd(['./check','reps.txt','checked.txt','proof.txt','accepted.txt'],sec=2400)
    for v,z in zip(read(p/'accepted.txt'),read(p/'proof.txt'),strict=True):
        if v[:3]!=z[:3] or v[3:]!=info[z[0]]:raise RuntimeError('receipts')
    log.write('END CHECKED\n');log.close();meta=dict(auto_submit=False,controls=controls,cap=cap,seconds=round(time.monotonic()-start,2),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    (p/'result.json').write_text(json.dumps(meta,indent=2)+'\n');print(label,meta,read(p/'accepted.txt'),flush=True)
if __name__=='__main__':
    for label in sys.argv[2:]:run(label,int(sys.argv[1]))
