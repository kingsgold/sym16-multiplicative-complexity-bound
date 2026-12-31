"""One slot: A from the sides baseline, then B from the stronger ledger."""
from pathlib import Path
import sys
R=Path(__file__).resolve().parent;sys.path.insert(0,str(R/'lead_audit'))
import ten,cap
if __name__=='__main__':
    a,b,c,d,x,y=sys.argv[1:]
    for label in (a,b):ten.lift.run(label)
    sys.argv=[sys.argv[0],a,b];ten.main(ten.report,'audit_ten.json')
    for label in (c,d):cap.ticket.run('endpoint',label,56000)
    for local,upper in ((c,x),(d,y)):cap.propagate.run('strong',local,upper)
    sys.argv=[sys.argv[0],'strong',c,d,x,y];cap.main(cap.report,'audit_cap.json')
