"""Exact traces plus numerical norms. Run without -O with SymPy and mpmath.
Ian Doxsee used Astra 6.3 extensively.
"""
from audit_twin_norm import term
from sympy import mobius
from math import prod
from fractions import Fraction as F
from math import gcd
from sympy import jacobi_symbol,factorint,totient
from functools import lru_cache
from mpmath import mp
mp.dps=95
@lru_cache(None)
def chi(a,D): return int(jacobi_symbol(a,D))
def tformula(m,D):
    k=m//D
    def ep(j):return 1 if D%4==3 or j%4==1 else -1
    if D%4==3:t=F((1-chi(2,D))*sum(a*chi(a,D) for a in range(1,D)),2*D)
    else:t=-F(sum((-1)**(j//2)*chi(j,D)*j for j in range(1,4*D,2)),8*D)
    t*=k*ep(k)
    for p in factorint(m):
        if D%p:t*=1-F(chi(p,D),p*ep(p))
    return t
def direct(m,D,ram):
    # Full trace of z^j is a Ramanujan sum. Expand 1/g and z/(z^2+delta).
    plus = D%4 == 1
    poly = [(-1)**j if plus else j for j in range(m)]
    total = sum(chi(a,D)*sum(ram[(a*(m//D)+2*j+1)%m]*v
                for j,v in enumerate(poly)) for a in range(D))
    return F(total,4*D if plus else -2*D*m)

def path(b,D,limit=None):
    x = 0
    counts = [0]*4
    for j in range(1,8*b+1):
        if limit is not None and j>limit:
            return x
        counts[x] += 1
        if gcd(j,b)>1 or (D%4 == 1 and j%2 == 0):
            continue
        sign = chi(j%D,D)*(-1)**(j//2 if D%4 == 1 else j)
        x ^= 1 if sign > 0 else 2
    assert x == 0 and counts.count(0) <= 1
    return counts

def check():
    traces = products = doubles = 0
    for m in [*range(15,226,2),315,385]:
        f = list(factorint(m))
        if len(f)<2:
            continue
        d = int(totient(m))//2
        ram = [int(mobius(m//gcd(j,m)))*2*d//int(totient(m//gcd(j,m))) for j in range(m)]
        mp.dps = 3*m+60
        z = mp.exp(2j*mp.pi/m)
        Z = [z**i for i in range(m)]
        for mask in range(2**len(f)):
            D = prod(p for i,p in enumerate(f) if mask>>i & 1)
            t = tformula(m,D)
            assert direct(m,D,ram) == t and t.denominator%2
            assert t.numerator%2**(len(f)-1) == 0
            traces += 1
            path(m,D)
            if m>115 and len(f)<3:
                continue
            delta = 1 if D%4 == 1 else -1
            n = m if delta == 1 else 2*m
            u = 11 if D == 1 else 3
            Q = u*u*D
            g = sum(chi(a,D)*Z[a*(m//D)] for a in range(D))
            T = [u*g*chi(a,D)*(Z[a]+delta*Z[-a]) for a in range(1,m//2+1) if gcd(a,m)==1]
            base = int(mp.nint(mp.fprod(T).real))
            assert abs(base) == Q**(d//2)
            for P in range(2,30,2):
                if gcd(P,Q)>1:
                    continue
                hit = ((d//2)*(Q%8 in (3,5)) + P//2*(t.numerator//2))%2
                factors = []
                for s in [-1,1]:
                    N = mp.fprod(y+s*P for y in T)
                    A = int(mp.nint(N.real))
                    assert abs(A-N)<mp.mpf('1e-30')
                    assert hit == (A%8 in (3,5))
                    factors.append(A)
                a,b = factors
                assert gcd(a,b)==1
                C = F(1)
                for i in range(2**len(f)):
                    j = prod(p for k,p in enumerate(f) if i>>k&1)
                    for h in ([1,2] if n%2 == 0 else [1]):
                        C *= F(term(P,Q,n//(h*j)))**int(mobius(h*j))
                assert C == a*b
                products += 1
                if P*P >= 4*Q:
                    continue
                angle = mp.asin(P/(2*mp.sqrt(Q)))/mp.pi
                x = path(m,D,m*angle*(2 if delta==1 else 1))
                assert (x == 3) == (a*base<0 and b*base<0)
                assert (x == 0) == (a*base>0 and b*base>0)
                if x == 3 and not hit and abs(base)%8 == 1:
                    assert abs(a)%8 == abs(b)%8 == 7
                    if gcd(n,a*b)==1:
                        doubles += 1
                        for v in (a,b):
                            assert gcd(v,P*P-4*Q)==1
                            assert all(gcd(v,term(P,Q,n//p))==1 for p in factorint(n))
                        if (P,Q,m)==(4,121,105):
                            print('Example',a,b)
    print(traces,'exact traces,',products,'norm pairs,',doubles,'signed two-witness certificates')
    for D,b in [(1,1),(3,3),(3,15),(1,105),(5,5),(35,35)]:
        print('D, b, state lengths:',D,b,path(b,D))

if __name__ == '__main__':
    check()
