"""Combine linear receipts and translated sheets before the 12D visit."""
from pathlib import Path
import sys,re,time,subprocess,resource,json
R=Path(__file__).resolve().parent;sys.path[:0]=[str(R),str(R/'sides')]
import guard,links,actions,sheet,blocks
from links import read,dump,expand
FILES=['verify.cpp','solve.cpp','visit.cpp','guard.py','links.py','actions.py','blocks.py','join.py']
def transfer(g,p):
    gen=links.families.actions(g);maps={p:[1<<j for j in range(9)]};stack=[p]
    while stack:
        a=stack.pop()
        for s in gen:
            if s[a] not in maps:
                maps[s[a]]=[s[u] for u in maps[a]];stack.append(s[a])
    return sorted(maps.items())

def layers(high,sides):
    _,eight,nine,old=links.rows()
    if old&high:raise ValueError('duplicate')
    low=[[i,h,int(i in old or i in high),*g] for i,h,*g in eight];top=[]
    for i,h,*g in nine:
        bonus=[]
        for j,p in sides:
            if j!=i:continue
            right=[w for a,w in enumerate(expand(g)) if (a&p).bit_count()%2];kind=1+int(2 in actions.low(right))
            bonus.extend([[p,q,kind,*f] for q,f in transfer(g,p)])
        if len({z[1] for z in bonus})!=len(bonus):raise ValueError('double direction')
        top.append([i,h,*g,len(bonus),*(x for t in bonus for x in t)])
    return [low,top]

def receipts(parents):
    high=set();sides=[]
    for label in parents.split('+'):
        if not re.fullmatch('[a-z0-9-]+',label):raise ValueError('label')
        p=R/'runs'/label;group=json.loads((p/'result.json').read_text())['group']
        if group=='walls':sides.extend((i,q) for i,q,k,*_ in read(p/'accepted.txt') if k==1)
        else:high.update(i for i,k,v in read(p/'accepted.txt') if k==1)
    return high,sides

def payload(groups):return ''.join(str(len(g))+'\n'+dump(g) for g in groups)

def lower_bad(groups,proof):
    a,b=groups;src=payload(groups)
    yield 'eight','91\n',''
    v=a[0][:];v[2]=2;yield 'entry','92\n'+dump([v]),''
    v=b[0][:];v[10]=v[9];yield 'basis',payload([a])+'155\n'+dump([v]),''
    v=b[0][:];v[1]^=1;yield 'hot',payload([a])+'155\n'+dump([v]),''
    u=next((j for j,row in enumerate(b) if row[11]),None)
    if u is not None:
        v=b[u][:];v[13]=256;yield 'lift',payload([a])+'155\n'+dump([*b[:u],v]),dump(proof[:u])
        v=b[u][:];v[14]=3-v[14];yield 'side type',payload([a])+'155\n'+dump([*b[:u],v]),dump(proof[:u])
    v=proof[0][:];v[2]=4;yield 'receipt',src,dump([v])
    j=next(j for j,v in enumerate(b) if v[1]);v=proof[j][:];v[1]=1;yield 'unsupported',src,dump([*proof[:j],v])
    yield 'trailing',src,dump(proof)+'0\n'

def upper_bad(cert):
    yield 'shape','9 4 0\n'
    yield 'count','8 4 0 156\n'
    j=next(j for j,v in enumerate(cert) if len(v)==17)
    for k,x,msg in [(0,0,'identity'),(1,1,'anchor'),(5,255,'column'),(4,0,'orbit size')]:
        v=cert[j][:];v[k]=x;yield msg,dump([*cert[:j],v])
    v=cert[j][:];v[5]^=1;yield 'embedding',dump([*cert[:j],v])
    v=cert[0][:];v[5]+=1;yield 'incidence',dump([v,*cert[1:]])
    yield 'trailing',dump(cert)+'0\n'

def run(parents,label):
    sheet.budget();start=time.monotonic()
    if not re.fullmatch('[a-z0-9-]+',label):raise ValueError('label')
    p=R/'runs'/label;p.mkdir(parents=True);log=(p/'output.log').open('x',buffering=1)
    for f in FILES:(p/f).write_bytes((R/f).read_bytes())
    def cmd(args,why=None):
        q=subprocess.run(args,cwd=p,capture_output=True,text=True,timeout=250);log.write(q.stdout+q.stderr)
        if why is None:
            if q.returncode or q.stderr:raise RuntimeError((args,q.returncode,q.stderr[:1300]))
        elif q.returncode!=1 or q.stderr.strip()!='REJECT '+why:raise RuntimeError((why,q.stderr))
    for f in ['verify','visit','solve']:cmd(['g++','-Wall','-O3','-std=c++17','-march=native','-I',str(R),f+'.cpp','-o',f])
    groups=layers(*receipts(parents));(p/'input.txt').write_text(payload(groups));controls=[]
    cmd(['./solve','input.txt','proof.txt']);cmd(['./verify','input.txt','proof.txt','accepted.txt'])
    for j,(why,src,out) in enumerate(lower_bad(groups,read(p/'proof.txt'))):
        a=f'bad{j}.in';b=f'bad{j}.txt';(p/a).write_text(src);(p/b).write_text(out);cmd(['./verify',a,b,'reject.txt'],why);controls.append('lower '+why)
    added={i for i,k,*_ in read(p/'accepted.txt') if k};old=links.rows()[2];left=[r for r in old if r[0] not in added]
    for key,pool in [('before',old),('after',left)]:
        cert,expected=blocks.packet(pool);(p/(key+'.in')).write_text(payload([pool]));(p/(key+'.txt')).write_text(dump(cert))
        cmd(['./visit',key+'.in',key+'.txt',key+'.out'])
        if expected!=read(p/(key+'.out')):raise RuntimeError('summary')
        print(label,key,len(pool),expected,flush=True)
    for j,(why,s) in enumerate(upper_bad(cert)):
        b=f'broken{j}.txt';(p/b).write_text(s);cmd(['./visit','after.in',b,'reject.txt'],why);controls.append('upper '+why)
    log.write('END CHECKED\n');log.close();info=dict(parents=parents,controls=controls,auto_submit=False,seconds=round(time.monotonic()-start,2),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    (p/'result.json').write_text(json.dumps(info,indent=2)+'\n');print(label,info,sorted(added),flush=True)
if __name__=='__main__':
    for parent,name in zip(sys.argv[1::2],sys.argv[2::2],strict=True):run(parent,name)
