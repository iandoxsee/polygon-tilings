"""Exact cross-checks. Run beside audit_sparse_steps.py with Python 3 + SymPy."""
from math import gcd
from collections import Counter
from sympy import factorint, primerange
from audit_sparse_steps import verify

def midpoint(m):
    unit = [j for j in range(1, m) if gcd(j,m)==1]
    lower = [j for j in unit if 2*j<m]
    upper = [j for j in lower if 4*j>m]
    js = [j for j in unit if j%2]
    assert sorted(abs(4*y-m) for y in lower)==js
    rows = {}
    totals = set()
    for x in range(1,m):
        d=gcd(x,m)
        h=m//d
        y=d*pow(x,-1,h)
        l=2*y+m
        t=x+((1-x)*pow(m,-1,8)%8)*m
        F=sum(j*t//(4*m) for j in js)%2
        D=sum(4*(j*x%m)<m for j in lower)%2
        C=sum(j*l//m for j in upper)%2
        A=sum(2*(j*y%m)<m for j in lower if 4*j<m)%2
        vals=F^D,D^A,A^C
        assert rows.setdefault(d,vals)==vals
        totals.add((d,F))
    assert len(totals)>len(rows)
    return len(rows)

def fold(m,q):
    # Compare opposite pairs in the odd prefix and in its proposed complement.
    left=right=0
    def toggle(word,t):
        return word^(1<<min(t%q,-t%q))
    for K in range(m):
        if K%2 and gcd(K,m)==1:
            left=toggle(left,K)
            right=toggle(right,2*((m-K)//2))
        z=(m-K-1)//2
        direct=0
        for j in range(1,z+1):
            if gcd(j,m)==1:
                direct=toggle(direct,2*j)
        assert left==right==direct
    return m

if __name__=='__main__':
    out=[verify(q) for q in primerange(101,252)]
    print('Primes 101..251',Counter(x[0] for x in out),'row pairs',sum(x[1] for x in out))
    ms=[m for m in range(15,502,2) if len(f:=factorint(m))>1 and max(f.values())==1]
    print('Radicals and gcd classes',len(ms),sum(map(midpoint,ms)))
    print('Folds',sum(fold(m,max(factorint(m))) for m in ms))
