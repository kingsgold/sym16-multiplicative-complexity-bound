"""Fresh labels only. Build optional translated sheets, propagate, then cold-audit."""
from pathlib import Path
import re,sys
R=Path(__file__).resolve().parent;sys.path.insert(0,str(R/'lead_audit'))
import audit
if __name__=='__main__':
    suffix,mode,left,right,a,b=sys.argv[1:]
    if not re.fullmatch('[a-z0-9_]+',suffix):raise ValueError('gate')
    if mode=='sides':
        for group in [left,right]:audit.sheet.run('walls',group.split('+')[-1],32000)
    if mode in ('sides','new'):
        for group,label in [(left,a),(right,b)]:audit.join.run(group,label)
    elif mode!='existing':raise ValueError('mode')
    sys.argv=[sys.argv[0],left,right,a,b];audit.main(audit.report,'audit_'+suffix+'.json')
