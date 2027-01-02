"""Reproduce both versions of the projected local calculation."""
from pathlib import Path
from runpy import run_path

if __name__=='__main__':
    assert __debug__
    for source in ('closed-orbit.py','orbit-descent.py'):
        run=run_path(str(Path(__file__).with_name(source)))['run']
        for c in (None,1,-1,2,-2):
            z=run(937,3,8,c)
            if source=='orbit-descent.py' and not isinstance(z[1],str):
                z=z[0],z[1][0],len(z[1])
            print(source,c,z,flush=True)
