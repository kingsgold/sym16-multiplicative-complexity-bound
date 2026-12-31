"""Nine opposite sheets on seven remaining non-hot representatives."""
from pathlib import Path
import sys
D=Path(__file__).resolve().parent;R=D.parent;sys.path.insert(0,str(R/'lead_audit'))
import parallel_gate as gate
if __name__=='__main__':
    a,b,x,y=sys.argv[1:]
    for label in [a,b]:gate.offsets.run('residual',label,84000)
    for local,upper in [(a,x),(b,y)]:gate.mix.run('cap',local,upper)
    sys.argv=[sys.argv[0],'cap',a,b,x,y];gate.main(gate.report,'audit_parallel.json')
