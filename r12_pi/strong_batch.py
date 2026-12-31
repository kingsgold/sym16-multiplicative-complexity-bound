"""Complete the second nonlinear search, recompute propagation, then run the gate."""
from pathlib import Path
import sys
R=Path(__file__).resolve().parent;sys.path.insert(0,str(R/'lead_audit'))
import strong
if __name__=='__main__':
    a,b,c,d,x,y=sys.argv[1:]
    for label in (a,b):strong.local.trial.run(label,200000)
    A=a+'+'+c;B=b+'+'+d
    for u,v in [(A,x),(B,y)]:strong.carry.run(u,v)
    sys.argv=[sys.argv[0],A,B,x,y];strong.main(strong.report,'audit_strong.json')
