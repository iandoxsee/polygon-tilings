"""Finite tests of the sparse sine sign lemma and the size restriction.
This is a smoke test only. Pure Python 3.10+.
"""
from itertools import combinations
from math import gcd
from fractions import Fraction

def signs(n, a):
    G = [i for i in range(1, (n+1)//2) if gcd(i,n)==1]
    rows = {j:sum(((a*(j*x%n)//n)%2)<<k for k,x in enumerate(G)) for j in G}
    return G,rows

def compute(a,r,lower,upper):
    least, where = 1,None
    hits, checked = 0,0
    last = None
    for n in range(lower,upper+1):
        G,rows=signs(n,a)
        d = len(G)
        for size in range(1,r+1):
            # Multiply by one label's inverse to put 1 in the support.
            for rest in combinations(G[1:], size-1):
                x=rows[1]
                for j in rest:
                    x ^= rows[j]
                checked += 1
                m = min(x.bit_count(),d-x.bit_count())
                if not m:
                    hits += 1
                    last = n,(1,)+rest
                elif m < least*d:
                    least, where = Fraction(m,d),(n,(1,)+rest)
    print(f"a={a}, r={r}, n={lower}..{upper}, normalized tests={checked}, constant={hits}, last={last}, min positive={least} at {where}")

if __name__=="__main__":
    compute(5,3,31,360)
    compute(7,4,31,154)
    compute(3,3,31,180)
    for n in [27,81,243,729]:
        G,rows=signs(n,3)
        assert rows[1] ^ rows[n//3-1] ^ rows[n//3+1] == (1<<len(G))-1
