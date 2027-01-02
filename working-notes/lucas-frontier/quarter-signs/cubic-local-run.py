"""Recheck the two centers of even parity and the three other centers
using the existing general closed-orbit checker. Requires SymPy."""
from pathlib import Path
from runpy import run_path

if __name__=='__main__':
    assert __debug__
    run=run_path(str(Path(__file__).with_name('closed-orbit.py')))['run']
    for p in (709,853):
        for c in (None,1,-1,2,-2):
            print(p,2,8,c,run(p,p//12,8,c),flush=True)
