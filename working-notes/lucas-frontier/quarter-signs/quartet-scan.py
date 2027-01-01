"""Survey subsequent supports, using both implementations in the sibling directory."""
import sys
from pathlib import Path
if not __debug__: raise SystemExit('Leave assertions enabled')
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sieve'))
from count_bases import support
from math import prod
import rational_halves as a, audit_rational_halves as b, composite_halves as c, audit_composite_halves as d
for n in range(671,751,2):
 p=support(n)
 if prod(p)!=n: continue
 m,k=(a,b) if len(p)==1 else (c,d)
 print(n,k.audit(n),flush=True)
 print(n,m.check(n),flush=True)
