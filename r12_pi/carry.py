"""Preserve the previous affine transfers, remove certified strong rows from 8D."""
from pathlib import Path
import sys,re,time,subprocess,resource,json
R=Path(__file__).resolve().parent;sys.path[:0]=[str(R),str(R/'sides')]
import guard,links,join,blocks,sheet
from links import read,dump,expand
from join import payload,upper_bad

def prior():
    a=json.loads((R/'lead_audit/audit_sides.json').read_text());d=R/a['run']
    if not a['all_passed'] or a!=json.loads((d/'result.json').read_text()):raise ValueError('parent')
    return a,d
def files(n):
    result={k:(R/k).read_bytes() for k in [*join.FILES,'carry.py']}
    for f in ('verify.cpp','solve.cpp'):
        if result[f].count(b'm==92')!=1:raise RuntimeError('drift')
        result[f]=result[f].replace(b'm==92',f'm=={n}'.encode())
    return result
def receipts(parents):
    strong=set();extra=set()
    for label in parents.split('+'):
        if not re.fullmatch('[a-z0-9-]+',label):raise ValueError('run')
        p=R/'runs'/label;meta=json.loads((p/'result.json').read_text())
        for i,k,n in read(p/'accepted.txt'):
            if k==1:(extra if 'group' in meta else strong).add(i)
    return strong,extra
def layers(strong,extra):
    p,d=prior();original={i for i in p['conditional8']['added']}
    if strong-{92526,108766} or extra&original:raise RuntimeError('type')
    a,b=join.layers(original|extra,[(r['id'],r['p']) for r in p['cosets'] if r['status']=='conditional'])
    return [[r for r in a if r[0] not in strong],b]

def lower_bad(groups,proof):
    a,b=groups;src=payload(groups)
    yield 'eight','93\n',''
    v=a[0][:];v[2]=2;yield 'entry',str(len(a))+'\n'+dump([v]),''
    v=b[0][:];v[10]=v[9];yield 'basis',payload([a])+'155\n'+dump([v]),''
    v=b[0][:];v[1]^=1;yield 'hot',payload([a])+'155\n'+dump([v]),''
    u=next((j for j,row in enumerate(b) if row[11]),None)
    if u is not None:
        v=b[u][:];v[13]=256;yield 'lift',payload([a])+'155\n'+dump([*b[:u],v]),dump(proof[:u])
        v=b[u][:];v[14]=3-v[14];yield 'side type',payload([a])+'155\n'+dump([*b[:u],v]),dump(proof[:u])
    v=proof[0][:];v[2]=4;yield 'receipt',src,dump([v])
    j=next(j for j,v in enumerate(b) if v[1]);v=proof[j][:];v[1]=1;yield 'unsupported',src,dump([*proof[:j],v])
    yield 'trailing',src,dump(proof)+'0\n'

def run(parents,label):
    sheet.budget();start=time.monotonic()
    if not re.fullmatch('[a-z0-9-]+',label):raise ValueError('label')
    p=R/'runs'/label;p.mkdir(parents=True);log=(p/'output.log').open('x',buffering=1)
    groups=layers(*receipts(parents));
    for f,blob in files(len(groups[0])).items():(p/f).write_bytes(blob)
    def cmd(args,why=None):
        q=subprocess.run(args,cwd=p,capture_output=True,text=True,timeout=250);log.write(q.stdout+q.stderr)
        if why is None:
            if q.returncode or q.stderr:raise RuntimeError((args,q.returncode,q.stderr[:1300]))
        elif q.returncode!=1 or q.stderr.strip()!='REJECT '+why:raise RuntimeError((why,q.stderr))
    for f in ['verify','visit','solve']:cmd(['g++','-Wall','-O3','-std=c++17','-march=native','-I',str(R),f+'.cpp','-o',f])
    (p/'input.txt').write_text(payload(groups));controls=[]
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
