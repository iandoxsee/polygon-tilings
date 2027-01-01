"""Independent square test on the tail-cost regions. No character filters."""
from pathlib import Path
from math import gcd,isqrt
import runpy
d=runpy.run_path(str(Path(__file__).with_name('tail-cost.py')))
def seq(n,p,q):
    # Pair of consecutive terms by powering the companion matrix.
    if n==1: return 1,p
    a,b=seq(n//2,p,q)
    z=b*b-q*a*a
    if n%2==0: return a*(2*b-p*a),z
    return z,b*(p*b-2*q*a)
def run():
    counts=0
    for n,h in d['regions']():
        U=int(d['bounds'](h)[1]*1024)+1
        Q=d['cap'](2*h)
        indices=[n//r for r in d['factors'](n)]
        for p in range(1,min(2*d['cap'](h)+1,U//512)+1):
            for q in range(-Q,Q+1):
                if not q or gcd(p,q)>1 or (q==1 and p<=2):continue
                if p*1024*U > U*U+q*1024**2:continue
                a=abs(seq(n,p,q)[0])
                # Remove every prime occurring in an earlier term or in Delta.
                for i in [p*p-4*q]+[seq(j,p,q)[0] for j in indices]:
                    while (g:=gcd(a,i))>1:a//=g
                if a==isqrt(a)**2:raise ArithmeticError((p,q,n))
                counts+=1
        if n in (630,660,840):print('Through',n,counts,flush=True)
    print('Direct recurrence checks',counts,'no odd failures')
    if counts!=1277811:raise ArithmeticError(counts)
run()
