"""After the affine audit, test a strong 92526 bound using two fresh builds."""
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[1];sys.path[:0]=[str(R/'lead_audit'),str(R/'hot')]
import audit,trial
if __name__=='__main__':
    a,b,x,y,one,two=sys.argv[1:]
    sys.argv=[sys.argv[0],a,b,x,y];audit.main(audit.report,'audit_sides.json')
    for name in (one,two):trial.run(name,36000)
