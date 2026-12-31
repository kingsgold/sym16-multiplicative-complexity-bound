"""Add independently certified 8D sheets to the exact offset replay."""
from pathlib import Path
import sys,time,json,resource,subprocess,re
D=Path(__file__).resolve().parent;R=D.parent;sys.path[:0]=[str(D),str(R),str(R/'strip'),str(R/'sides')]
import build,counts,angles,links,frontier,sheet
from links import expand,dump,read

def assets():
    v=(R/'strip/verify.cpp').read_text()
    for a,b in [('ostream&summary){','ostream&summary,istream&boost){'),
                ('int total=get(source);','int total=get(source);int n_extra=get(boost);check(n_extra>=0&&n_extra<=total,"patch");set<int> extra_ids;for(int j=0;j<n_extra;j++){int id=get(boost);check(id>0&&id<=total&&extra_ids.insert(id).second,"patch id");}'),
                ('check(!tree.refs,"reference");','if(extra_ids.erase(j)){check(!mark,"duplicate payment");paid.insert(h.root(p));}\n                check(!tree.refs,"reference");'),
                ('check(rows==total,"population");','check(extra_ids.empty()&&rows==total,"population");'),
                ('tape.peek()==EOF,"trailing"','tape.peek()==EOF&&!(boost>>extra),"trailing"'),
                ('check(argc==6,"args");','check(argc==7,"args");ifstream boost(argv[6]);'),('run(source,geom,tape,ledger,summary);','run(source,geom,tape,ledger,summary,boost);')]:
        if v.count(a)!=1:raise RuntimeError('binding '+a)
        v=v.replace(a,b)
    return {'verify.cpp':v.encode(),'incidence.cpp':(R/'strip/incidence.cpp').read_bytes(),'promote.py':(D/'promote.py').read_bytes(),
            'counts.py':(R/'strip/counts.py').read_bytes(),'reference.cpp':(R/'strip/verify.cpp').read_bytes()}

def origins(labels,slot):
    z,d=frontier.current('strip');u=R/'runs'/z['jobs'][slot];prior=read(u/'accepted.txt');boost=set()
    for label in labels.split('+'):
        if not re.fullmatch('[a-z0-9-]+',label):raise ValueError('label')
        for i,k,*_ in read(R/'runs'/label/'accepted.txt'):
            if k==1:
                if i in boost or prior[i-1][1]:raise ValueError('overlap')
                boost.add(i)
    return u,prior,boost

def recover(geo,prior,boost):
    paid={v[0] for v in prior if v[1]}|boost;data=[];j=1
    for _ in range(geo[0][0]):
        i,s,*_=geo[j];ng,n=geo[j][-2:];j+=1
        maps=[(expand(t),v) for v,*t in geo[j:j+ng]];j+=ng;miss=[]
        for t,entry in zip(angles.orbits(maps,range(1,512)),geo[j:j+n],strict=True):
            p,orbit=t;z,m,l=entry;assert p==z and len(orbit)==m
            if l not in paid and l+1 not in paid:miss.extend(orbit)
        j+=n;bad=set(miss);gaps=sum(1 for a in bad for b in bad if a<b<a^b and a^b in bad)
        data.append([i,s,n,gaps,len(bad),*sorted(bad)])
    assert j==len(geo)
    return data

def run(key,labels,slot,label):
    sheet.budget();start=time.monotonic()
    if not re.fullmatch('[a-z0-9-]+',label):raise ValueError('name')
    p=R/'runs'/label;p.mkdir(parents=True);log=(p/'output.log').open('x',buffering=1)
    for f,v in assets().items():(p/f).write_bytes(v)
    def cmd(args,sec=180,why=None):
        t=subprocess.run(args,cwd=p,text=True,capture_output=True,timeout=sec);log.write(t.stdout+t.stderr)
        if why is None:
            if t.returncode or t.stderr:raise RuntimeError((args,t.returncode,t.stderr[:1500]))
        elif t.returncode!=1 or t.stderr.strip()!='REJECT '+why:raise RuntimeError((why,t.stderr))
    for f in ['verify','incidence']:cmd(['g++','-Wall','-O3','-std=c++17','-march=native','-I',str(R),f+'.cpp','-o',f])
    u,prior,boost=origins(labels,slot);geo=read(u/'cosets.txt');summary=recover(geo,prior,boost);controls=[]
    (p/'extra.txt').write_text(dump([[len(boost),*sorted(boost)]]))
    cmd(['./verify',str(u/'input.txt'),str(u/'cosets.txt'),str(u/'tree.bin'),'base.txt','summary.txt','extra.txt'],sec=1000)
    if prior!=read(p/'base.txt') or summary!=read(p/'summary.txt'):raise RuntimeError('mask disagreement')
    src=counts.source(key);(p/'triples.txt').write_text(dump(src));expected=counts.account(src,summary)
    cmd(['./incidence','triples.txt',str(u/'cosets.txt'),'summary.txt','coverage.txt'])
    if read(p/'coverage.txt')!=expected:raise RuntimeError('flags')
    for j,(why,a,b,c) in enumerate(counts.defects(src,geo,summary)):
        x=f'neg{j}.txt';y=f'neg{j}.geo';z=f'neg{j}.tsv';(p/x).write_text(a);(p/y).write_text(b);(p/z).write_text(c)
        cmd(['./incidence',x,y,z,'no.txt'],why=why);controls.append('upper '+why)
    log.write('END CHECKED\n');log.close();info=dict(auto_submit=False,key=key,labels=labels,slot=slot,controls=controls,seconds=round(time.monotonic()-start,2),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    (p/'result.json').write_text(json.dumps(info,indent=2)+'\n');print(label,info,expected,[r[:5] for r in summary],flush=True)
