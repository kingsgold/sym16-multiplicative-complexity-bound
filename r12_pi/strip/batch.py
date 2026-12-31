"""Fresh r06 tree builds on pairs of affine sections; references disabled."""
from pathlib import Path
import sys,json,time,re,resource,subprocess
D=Path(__file__).resolve().parent;R=D.parent;sys.path[:0]=[str(D),str(R),str(R/'sides')]
import plan,sheet,guard,counts
from links import dump,read

def assets():
    return {**{f:(D/f).read_bytes() for f in ['solve.cpp','verify.cpp','incidence.cpp','counts.py','plan.py','batch.py']},
        **{f:(R/'ten'/f).read_bytes() for f in ['weights.py','angles.py','design.py','scan.py']},
        **{f:(R/f).read_bytes() for f in ['links.py','frontier.py','blocks.py','guard.py']},
        **{f:(guard.HOME/'r06_pi'/f).read_bytes() for f in ['maketree.hpp','readtree.hpp']},
        **{f:(guard.HOME/'r05_pi'/f).read_bytes() for f in ['cube.cpp','factor.cpp','quotient.cpp','view.cpp','linear.cpp','project.cpp','review.cpp']}}

def bad(rows,geometry):
    src=dump(rows);geo=dump(geometry);n=rows[0][0]
    yield 'count','0\n',geo,b''
    yield 'cosets',src,'0\n',b''
    v=geometry[1][:];v[1]=8;yield 'identity',src,dump([geometry[0],v]),b''
    v=geometry[2][:];v[1]=v[2];yield 'action',src,dump([*geometry[:2],v]),b''
    j=geometry[1][-2]+2;v=geometry[j][:];v[1]+=1;yield 'orbit mass',src,dump([*geometry[:j],v]),b''
    v=rows[1][:];v[5]^=1;yield 'section',dump([rows[0],v]),geo,b''
    for key,s in [('root',b'\x02'),('truncated',b'\x01'),('bad kernel',bytes([1,1,0,0])),('opcode',bytes([1,9])),('cell price',bytes([1,4])),('trailing',bytes(n+1))]:
        yield key,src,geo,s

def run(label,key='cap'):
    sheet.budget();start=time.monotonic()
    if not re.fullmatch('[a-z0-9-]+',label):raise ValueError('label')
    p=R/'runs'/label;p.mkdir(parents=True);log=(p/'output.log').open('x',buffering=1)
    for f,v in assets().items():(p/f).write_bytes(v)
    def cmd(args,sec=180,why=None):
        t=subprocess.run(args,cwd=p,text=True,capture_output=True,timeout=sec);log.write(t.stdout+t.stderr)
        if why is None:
            if t.returncode or t.stderr:raise RuntimeError((t.returncode,t.stderr[:1400]))
        elif t.returncode!=1 or t.stderr.strip()!='REJECT '+why:raise RuntimeError((why,t.stderr))
    def build(f):cmd(['g++','-Wall','-O3','-std=c++17','-march=native','-I',str(R),f+'.cpp','-o',f])
    build('verify');rows,geo=plan.packet();n=rows[0][0]
    (p/'input.txt').write_text(dump(rows));(p/'cosets.txt').write_text(dump(geo));(p/'empty.bin').write_bytes(bytes(n))
    cmd(['./verify','input.txt','cosets.txt','empty.bin','initial.txt','zero.txt']);controls=[]
    for j,(why,a,b,c) in enumerate(bad(rows,geo)):
        x=f'bad{j}.in';y=f'bad{j}.geo';z=f'bad{j}.bin';(p/x).write_text(a);(p/y).write_text(b);(p/z).write_bytes(c)
        cmd(['./verify',x,y,z,'rejected.txt','blank.txt'],why=why);controls.append(why)
    build('solve');cmd(['./solve','input.txt','tree.bin','ledger.txt'],sec=2400)
    cmd(['./verify','input.txt','cosets.txt','tree.bin','accepted.txt','summary.txt'],sec=1600)
    ledger=read(p/'ledger.txt');verified=read(p/'accepted.txt')
    if len(ledger)!=n or [t[:5] for t in ledger]!=verified:raise RuntimeError('tree disagreement')
    build('incidence');src=counts.source(key);(p/'triples.txt').write_text(dump(src))
    summary=read(p/'summary.txt');expected=counts.account(src,summary)
    cmd(['./incidence','triples.txt','cosets.txt','summary.txt','coverage.txt'])
    if read(p/'coverage.txt')!=expected:raise RuntimeError('flags')
    for j,(why,a,b,c) in enumerate(counts.defects(src,geo,summary)):
        x=f'neg{j}.txt';y=f'neg{j}.geo';z=f'neg{j}.tsv';(p/x).write_text(a);(p/y).write_text(b);(p/z).write_text(c)
        cmd(['./incidence',x,y,z,'no.txt'],why=why);controls.append('upper '+why)
    log.write('END CHECKED\n');log.close();meta=dict(key=key,auto_submit=False,controls=controls,seconds=round(time.monotonic()-start,2),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    (p/'result.json').write_text(json.dumps(meta,indent=2)+'\n');print(label,meta,sum(t[1] for t in ledger),[r[:5] for r in read(p/'summary.txt')],flush=True)
if __name__=='__main__':
    for label in sys.argv[1:]:run(label)
