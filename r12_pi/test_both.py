"""The last two A-cells have different nonlinear free closures. Test distinct sufficient conditions."""
from pathlib import Path
import sys
R=Path(__file__).resolve().parent;sys.path[:0]=[str(R/'hot'),str(R/'seven')]
import trial,deep
if __name__=='__main__':
    x,y,a,b=sys.argv[1:]
    for label in [x,y]:deep.run(label,125000)
    for label in [a,b]:trial.run(label,200000)
