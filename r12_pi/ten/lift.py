"""Eliminate a projected support exception by a different anchored lift."""
from pathlib import Path
import sys,subprocess,resource,json,time,re
D=Path(__file__).resolve().parent;R=D.parent;sys.path[:0]=[str(D),str(R),str(R/'sides')]
import design,scan,links,sheet,guard
from links import read,dump,expand

def assets():
    head=(R/'verify.cpp').read_text().split('int main(int argc,')[0].replace('#include "../r06_pi/polar.hpp"','')
    return {**{f:(D/f).read_bytes() for f in ['check.cpp','design.py','scan.py','lift.py']},
            **{f:(R/f).read_bytes() for f in ['links.py','blocks.py','guard.py','verify.cpp']},'mask.hpp':head.encode(),
            'reference.cpp':(guard.HOME/'r05_pi/review.cpp').read_bytes(),'polar.hpp':(guard.HOME/'r06_pi/polar.hpp').read_bytes()}

def packet():
    a,d=scan.parent();q={r[1] for r in read(d/'conditional8.txt')}
    low=[[i,int(i in q),*g] for k,i,h,*g in read(d/'pending8.txt')];assert len(q)==37
    return [[len(low)],*low,[2],*[[i,*g,*eq,m,*c] for i,g,eq,c,m in design.cases()]]

def produce():
    a,d=scan.parent();q={r[1] for r in read(d/'conditional8.txt')};output=[];ledger=[]
    candidates={i:ans for i,h,g,ans in links.missed({108731,108866})}
    rows=list(design.rows())
    for i,g,eq,cols,m in design.cases():
        missing=candidates[i];assert all(set(t)<=q for k,t in missing.values())
        masks=[2 if p in missing else 1 for p in range(1,256)]
        _,bad=scan.flagged(g,set(range(1,256))-missing.keys());risks={s for a,b in bad for s in (a,b,a^b)}
        # Each pair of doubles on the ambient cell gives a slope whose
        # entire fibre is obtained by adding the 3 incidence equations.
        for s in risks:
            reps=[(1<<a)+(1<<b) for a in range(8,12) for b in range(a+1,12) if cols[a]^cols[b]==s]
            assert reps and all((t>>8).bit_count()==2 for t in [reps[0]^u for u in expand(eq)])
        output.extend([[i,*masks],[len(bad)],*[list(t) for t in sorted(bad)],[8*len(risks),7]])
        ncrit=0
        for key,s,w,H,V in rows:
            if key!=i:continue
            assert all(256 not in v for t,v in V)
            output.append([w,len(V)]);output.extend([[t,*v[1:]] for t,v in V]);ncrit+=len(V)
        ledger.append([i,m,len(missing),len(bad),len(risks),8*len(risks),7,ncrit])
    return output,ledger

def defects(src,proof):
    raw=dump(src);tape=dump(proof)
    yield 'population','91\n',''
    v=src[1][:];v[1]=3;yield 'lower row',dump([src[0],v]),''
    v=src[-2][:];v[10]=257;yield 'double block',dump([*src[:-2],v]),''
    v=src[-2][:];v[14]=255;yield 'column',dump([*src[:-2],v]),''
    v=src[-2][:];v[14]^=1;yield 'embedding',dump([*src[:-2],v]),''
    v=proof[0][:];v[3]=1;yield 'mask',raw,dump([v])
    yield 'plane count',raw,dump([proof[0],[0]])
    yield 'plane',raw,dump([*proof[:2],[1,2]])
    first=2+proof[1][0];yield 'lift total',raw,dump([*proof[:first],[0,7]])
    yield 'parents',raw,dump([*proof[:first],[proof[first][0],6]])
    yield 'syndrome',raw,dump([*proof[:first+2],proof[first+1]])
    yield 'supports',raw,dump([*proof[:first+1],[proof[first+1][0],1]])
    j=next(k for k,v in enumerate(proof) if len(v) in (8,16));v=proof[j][:];v[-1]^=1
    yield 'support vector',raw,dump([*proof[:j],v])
    yield 'trailing',raw,tape+'0\n'

def run(name):
    sheet.budget();start=time.monotonic()
    if not re.fullmatch('[a-z0-9-]+',name):raise ValueError('label')
    p=R/'runs'/name;p.mkdir(parents=True);log=(p/'output.log').open('x',buffering=1)
    for f,v in assets().items():(p/f).write_bytes(v)
    def cmd(args,why=None):
        t=subprocess.run(args,cwd=p,text=True,capture_output=True,timeout=180);log.write(t.stdout+t.stderr)
        if why is None:
            if t.returncode or t.stderr:raise RuntimeError((args,t.returncode,t.stderr[:1400]))
        elif t.returncode!=1 or t.stderr.strip()!='REJECT '+why:raise RuntimeError((why,t.stderr))
    cmd(['g++','-Wall','-std=c++17','-O3','-march=native','-I',str(R),'check.cpp','-o','check'])
    src=packet();(p/'input.txt').write_text(dump(src));proof,ledger=produce()
    (p/'proof.txt').write_text(dump(proof));(p/'ledger.txt').write_text(dump(ledger))
    cmd(['./check','input.txt','proof.txt','accepted.txt']);controls=[]
    if read(p/'accepted.txt')!=ledger:raise ValueError('ledger')
    for j,(why,s,t) in enumerate(defects(src,proof)):
        x=f'bad{j}.in';y=f'bad{j}.txt';(p/x).write_text(s);(p/y).write_text(t);cmd(['./check',x,y,'reject.txt'],why);controls.append(why)
    log.write('END CHECKED\n');log.close();info=dict(auto_submit=False,controls=controls,seconds=round(time.monotonic()-start,2),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    (p/'result.json').write_text(json.dumps(info,indent=2)+'\n');print(name,info,ledger,flush=True)
if __name__=='__main__':
    for label in sys.argv[1:]:run(label)
