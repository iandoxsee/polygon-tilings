"""Independent numerical stress test using quadrature and explicit ledger witnesses.
Run from this directory with the earlier sibling sieve checkout."""
import csv
import math
import runpy
from sympy import factorint,totient
from collections import Counter
from pathlib import Path

def integrate(t):
    # Midpoints in the reciprocal coordinate. This is a diagnostic.
    vals=[]
    for a,b,mult in [(.225,.53,1),(.53,1.24,2),(1.24,1.55,1)]:
        N=50000
        length=(1/a-1/b)/N
        for j in range(N):
            x=t/(1/b+(j+.5)*length)
            vals.append(mult*length*min(x/2,1-x/2))
    return math.fsum(vals)

def main():
    r=1/.53-1/1.24
    z=(.5*(integrate(1)-math.log(2))+integrate(1.4)/6-(r+1/.225-1/1.55)/12)/r
    print('Quadrature margin',z)
    assert .11927<z<.11928
    with open('residual40.csv') as f:
        prior={int(x['index']):x['unsettled'] for x in csv.DictReader(f) if int(x['index'])>1000}
    with open('ledger41.csv') as f:rows=list(csv.reader(f))[1:]
    assert len(rows)==len(prior)==840 and list(prior)==[int(x[0]) for x in rows]
    earlier=runpy.run_path('index-census.py')['inventory']()
    pending=set()
    counts=Counter()
    for n,d,c in rows:
        n=int(n)
        primes=factorint(n)
        assert all(j==1 for j in primes.values())
        if c=='prior':assert prior[n]=='complex'
        if 'open' in [d,c]:
            o=n//math.gcd(n,2)
            if o in earlier:counts['earlier']+=1
            else:
                pending.add(o)
                counts['pairs']+=1
        else:counts['profiles']+=1
        if d!='open':
            m=int(d);k=n//m
            assert n%m==0 and k>=30
            old=sum(4*k/p+math.log(2) for p in primes if m%p)
            assert 4*.119*k>old/2+4*(1 if m>1 else 1.5)+44/k+8+math.log(m//math.gcd(m,6))
        if c not in ('prior','open'):
            m=int(c);k=n//m
            assert n%m==0 and 30%m==0 and k>=30
            # Direct pairings for either sign on the real axis.
            def fee(N):
                ps=factorint(N)
                return 2**(len(ps)-2)*math.log(min(ps))
            loss=max(fee(n),fee(n//2 if n%2==0 else 2*n))+math.log(n)
            assert 4*int(totient(n))-loss>int(totient(m))*(.6761*4*k+10.15*9.5)
    assert pending=={1155,1365,1785,1995,2145,2415}
    print(counts,'odd supports requiring new arithmetic',sorted(pending))
    assert counts==dict(profiles=820,earlier=8,pairs=12)
    for n in pending:assert n in prior and 2*n in prior

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Leave assertions on')
    main()
