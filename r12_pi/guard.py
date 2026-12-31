"""Read-only lock of prior tracks. This workspace alone is excluded."""
from pathlib import Path
from hashlib import blake2b
import json,sys
R=Path(__file__).resolve().parent
HOME=R.parent
P=HOME/'r11_pi';LOCK=R/'prior.lock'
def prior():
    prev=None
    for name in ('r11_pi','lift','affine','odd'):
        a=json.loads((P/'lead_audit'/('audit_'+name+'.json')).read_text())
        if not (a['all_passed'] and a['cold_reproduced'] and a['independent_cpp'] and len(a['controls'])>=3 and not a['auto_submit']):raise ValueError(name)
        if a['prior']!='lead_audit/check_20261229T160816.164571Z':raise ValueError('r10 baseline')
        if name in ('affine','odd') and a['parent']!=prev:raise ValueError('parent')
        if json.loads((P/a['run']/'result.json').read_text())!=a:raise ValueError('snapshot')
        prev=a['run']
    d=P/prev
    if not (a['five_step_covered'] and all(t['planes']==174251 and t['receipts']==1023 and t['demand6'] and not t['open'] for t in a['endpoints'])):raise ValueError('five')
    if a['layer9']['covered']!=109106 or a['conditional8']['total']!=28 or 108766 not in a['conditional8']['added']:raise ValueError('boundary')
    for degree,size in [(7,108),(8,92),(9,155)]:
        rows=[list(map(int,s.split())) for s in (d/f'pending{degree}.txt').read_text().splitlines()]
        off=int(degree>7)
        if len(rows)!=size or len({v[off] for v in rows})!=size or any(len(r)!=degree+2+off for r in rows):raise ValueError('population')
        if degree==9 and sum(r[2] for r in rows)!=7:raise ValueError('hot')
    return d
def verify(initialize=False):
    prior();lines=[]
    for root in sorted(HOME.iterdir()):
        if root==R:continue
        for p in [root] if root.is_file() else sorted(root.rglob('*')):
            if p.is_symlink():raise ValueError('unexpected symlink')
            if not p.is_file():continue
            h=blake2b(digest_size=32)
            with p.open('rb') as fd:
                for buf in iter(lambda:fd.read(1<<20),b''):h.update(buf)
            lines.append(h.hexdigest()+'  '+str(p.relative_to(HOME))+'\n')
    text=''.join(lines)
    if initialize:
        with LOCK.open('x') as f:f.write(text)
    if not lines or LOCK.is_symlink() or LOCK.read_text()!=text:raise ValueError('change in archived track')
    return len(lines)
if __name__=='__main__':print('protected',verify(sys.argv[1:]==['init']))
