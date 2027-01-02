"""Survey subsequent supports, using both implementations in the sibling directory."""
import sys
from pathlib import Path
if not __debug__: raise SystemExit('Leave assertions enabled')
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sieve'))
from count_bases import support
from math import prod
import rational_halves as a, audit_rational_halves as b, composite_halves as c, audit_composite_halves as d
from multiprocessing import Pool

def check(n):
 ps=support(n)
 m,k=(a,b) if len(ps)==1 else (c,d)
 return n,k.audit(n),m.check(n)

if __name__=='__main__':
 with Pool(3,maxtasksperchild=4) as pool:
  seq=(n for n in range(751,1001,2) if prod(support(n))==n)
  for n,k,m in pool.imap(check,seq):
   print(n,k,flush=True)
   print(n,m,flush=True)
