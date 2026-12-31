"""On the audited complement a sum-free set of odd-ticket cuts suffices."""
from pathlib import Path
import sys,re,time,resource,json,subprocess
D=Path(__file__).resolve().parent;R=D.parent;sys.path[:0]=[str(D),str(R),str(R/'ten'),str(R/'sides')]
import scan,frontier,links,blocks,guard,sheet,join
from links import dump,read,expand,profile

def assets():
    v=(R/'verify.cpp').read_text().split('int main(int argc,')[0]
    return {'mask.hpp':v.encode(),**{f:(R/f).read_bytes() for f in ['verify.cpp','visit.cpp','links.py','blocks.py','guard.py','frontier.py']},
            'scan.py':(R/'ten/scan.py').read_bytes(),'polar.hpp':(guard.HOME/'r06_pi/polar.hpp').read_bytes(),
            **{f:(D/f).read_bytes() for f in ['mix.py','check.cpp']}}

def parents(key,labels):
    if not re.fullmatch('[a-z0-9_]+',key):raise ValueError('parent')
    a,d=frontier.current(key);qual={r[1] for r in read(d/'conditional8.txt')};odd={r[1] for r in read(d/'odd8.txt')};sides=[]
    for label in labels.split('+'):
        if not re.fullmatch('[a-z0-9-]+',label):raise ValueError('name')
        p=R/'runs'/label;group=json.loads((p/'result.json').read_text())['group']
        if group=='aux':qual.update(i for i,k,m in read(p/'accepted.txt') if k==1)
        elif group=='residual':sides.extend((i,s) for i,s,k,*rest in read(p/'accepted.txt') if k==1)
        else:raise ValueError('kind')
    return a,d,qual,odd-qual,sides

def packet(d,q,odd,sides):
    low=[[i,h,2 if i in q else 3 if i in odd else 4,*g] for k,i,h,*g in read(d/'pending8.txt')]
    high=[]
    for k,i,h,*g in read(d/'pending9.txt'):
        bonus=[[p,t,*map] for j,p in sides if i==j for t,map in join.transfer(g,p)]
        high.append([i,h,*g,len(bonus),*(x for row in bonus for x in row)])
    return [low,high]

def count(d):return (2**d-1)*(2**d-2)//6

def produce(groups):
    low,high=groups;db={};proof=[];ledger=[]
    for i,h,k,*g in low:
        t=profile(expand(g));db[t]=max(k,db.get(t,1))
    for row in high:
        i,h,*_=row;g=row[2:11];x=expand(g);masks=[db.get(profile([v for j,v in enumerate(x) if not (j&p).bit_count()%2]),1) for p in range(1,256)]
        if len(row)!=12+11*row[11]:raise ValueError('bonus format')
        for k in range(12,len(row),11):masks[row[k+1]-1]=1
        gap={p for p,k in enumerate(masks,1) if k>=3};n=len(gap);missing=masks.count(4)
        can=not h and not missing and not any(s^t in gap for s in gap for t in gap)
        if can:can=not scan.flagged(g,{q for q,m in enumerate(masks,1) if m==1})[1]
        cost=[0]*4
        if can:
            dep=count(10)-16*count(8);odd=8*(count(8)-count(7));lift=count(10)-dep-odd
            cost=[128*n,n*dep,n*lift,n*odd]
        extra=[n,missing,*cost];proof.append([i,int(can),*masks,*extra]);ledger.append([i,int(can),*extra])
    return proof,ledger

def damage(groups,proof):
    a,b=groups;raw=join.payload(groups)
    yield 'eight','93\n',''
    t=a[0][:];t[2]=5;yield 'entry',str(len(a))+'\n'+dump([t]),''
    t=a[0][:];t[-1]=t[-2];yield 'basis',str(len(a))+'\n'+dump([t]),''
    t=b[0][:];t[1]^=1;yield 'nine hot',join.payload([a])+str(len(b))+'\n'+dump([t]),''
    j=next((j for j,r in enumerate(b) if r[11]),None)
    if j is not None:
        v=b[j][:];v[13]=256;yield 'slope',join.payload([a])+str(len(b))+'\n'+dump([*b[:j],v]),dump(proof[:j])
        v=b[j][:];v[14]=0;yield 'map',join.payload([a])+str(len(b))+'\n'+dump([*b[:j],v]),dump(proof[:j])
    t=proof[0][:];t[2]=0;yield 'eligibility',raw,dump([t])
    j=next(j for j,r in enumerate(b) if r[1]);t=proof[j][:];t[1]=1;yield 'unsupported',raw,dump([*proof[:j],t])
    j=next((j for j,r in enumerate(proof) if r[1] and r[-1]),0);t=proof[j][:];t[-1]+=1;yield 'mass',raw,dump([*proof[:j],t])
    yield 'trailing',raw,dump(proof)+'1\n'

def run(key,parents_label,label):
    sheet.budget();start=time.monotonic()
    if not re.fullmatch('[a-z0-9-]+',label):raise ValueError('name')
    p=R/'runs'/label;p.mkdir(parents=True);log=(p/'output.log').open('x',buffering=1)
    for f,v in assets().items():(p/f).write_bytes(v)
    def cmd(args,why=None):
        t=subprocess.run(args,cwd=p,text=True,capture_output=True,timeout=180);log.write(t.stdout+t.stderr)
        if why is None:
            if t.returncode or t.stderr:raise RuntimeError((args,t.returncode,t.stderr[:1400]))
        elif t.returncode!=1 or t.stderr.strip()!='REJECT '+why:raise RuntimeError((why,t.stderr))
    for f in ['check','visit']:cmd(['g++','-Wall','-O3','-march=native','-std=c++17','-I',str(R),f+'.cpp','-o',f])
    a,d,q,odd,sides=parents(key,parents_label);groups=packet(d,q,odd,sides);src=join.payload(groups);(p/'input.txt').write_text(src)
    proof,ledger=produce(groups);(p/'proof.txt').write_text(dump(proof));(p/'ledger.txt').write_text(dump(ledger));controls=[]
    cmd(['./check','input.txt','proof.txt','accepted.txt'])
    if read(p/'accepted.txt')!=ledger:raise RuntimeError('disagree')
    for j,(why,x,y) in enumerate(damage(groups,proof)):
        s=f'bad{j}.in';t=f'bad{j}.txt';(p/s).write_text(x);(p/t).write_text(y);cmd(['./check',s,t,'reject.txt'],why);controls.append(why)
    won={t[0] for t in ledger if t[1]};left=[r[:11] for r in groups[1] if r[0] not in won];cert,summary=blocks.packet(left)
    (p/'after.in').write_text(join.payload([left]));(p/'after.txt').write_text(dump(cert));cmd(['./visit','after.in','after.txt','after.out'])
    if read(p/'after.out')!=summary:raise RuntimeError('mass disagreement')
    for j,(why,s) in enumerate(join.upper_bad(cert)):
        t=f'broken{j}.txt';(p/t).write_text(s);cmd(['./visit','after.in',t,'reject.txt'],why);controls.append('upper '+why)
    log.write('END CHECKED\n');log.close();info=dict(key=key,parents=parents_label,auto_submit=False,controls=controls,seconds=round(time.monotonic()-start,2),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    (p/'result.json').write_text(json.dumps(info,indent=2)+'\n');print(label,info,sorted(won),summary,flush=True)
if __name__=='__main__':
    for a,b in zip(sys.argv[2::2],sys.argv[3::2],strict=True):run(sys.argv[1],a,b)
