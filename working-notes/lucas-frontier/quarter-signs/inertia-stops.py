"""Exhaust the minimal odd subgroups at the remaining two stops."""
from math import gcd
from sympy import factorint, cyclotomic_poly, symbols
from runpy import run_path
from pathlib import Path
rank=run_path(str(Path(__file__).with_name('inertia-primes.py')))['rank']
for n in (679,903):
    U=[i for i in range(1,n//2+1) if gcd(i,n)==1]
    d=len(U)
    fold=lambda a:min(a%n,-a%n)
    m=sum((int(x)%2)<<i for i,x in enumerate(reversed(cyclotomic_poly(n,symbols('X'),polys=True).all_coeffs())))
    def r(a):
        z=sum(1<<(a*j%n) for j in range(1,n,2))
        while z.bit_length()>=m.bit_length():z^=m<<(z.bit_length()-m.bit_length())
        return z
    R={i:r(i) for i in U}
    for p in factorint(d):
        if p==2:continue
        subgroups={tuple(sorted(fold(j**k) for k in range(p))) for j in U[1:] if fold(j**p)==1}
        assert subgroups
        for S in sorted(subgroups):
            a=S[1]
            assert pow(a,p,n)==1 or pow(a,p,n)==n-1
            lift=a if pow(a,p,n)==1 else n-a
            t=rank(R[i]^r(i*lift%n) for i in U)
            assert t<d-d//p
            print(n,'order',p,'generator',a,'rank',t,'target',d-d//p)
