"""Endpoints, small orders, and direct checks of the constructions."""
import sys
from pathlib import Path
sys.path.append(str(Path(__file__).resolve().parent.parent))
from ordinary import ordinary,lengths,rows
from verify import check
from family import make

if not __debug__:raise RuntimeError('assertions required')
P=rows(100)
P.pop(1)
assert (0,0) not in P and len(set(P+[(-x,-y) for x,y in P]))==200
print('Rows through 100 are distinct up to sign after omitting index 1.')
bad=[]
for h in range(11,315):
    try:lengths(h)
    except ValueError:
        bad.append(h)
        print('Alternative:',check(make('hexagon',h)))
        continue
    if h<51 or h in (100,201,314):print(check(ordinary(h)))
assert bad==[18,20,22,26,42]
print('Cubic successes from 11 to 314 except',bad)
