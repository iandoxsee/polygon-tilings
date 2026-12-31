"""Exact tests for the two norm arguments. Requires Python 3.10+ and SymPy.
Run without -O. Ian Doxsee used Astra 6.3 extensively.
"""
from collections import Counter
from math import gcd, isqrt, prod
from sympy import factorint, isprime

def kernel(x):
    return prod(p for p, a in factorint(x).items() if a % 2)

def term(P, Q, n):
    # (U_i,U_{i+1}) from left to right by doubling.
    u, v = 0, 1
    for bit in bin(n)[2:]:
        u, v = u*(2*v-P*u), v*v-Q*u*u
        if bit == '1':
            u, v = v, P*v-Q*u
    return u

count = Counter()
def check(kind, P, Q, n):
    D = P*P-4*Q
    assert D and P and Q and gcd(P,Q)==1
    sign = 'real' if D>0 else 'complex'
    f = abs(term(P,Q,n))
    assert f
    for w in [abs(D)] + [abs(term(P,Q,n//int(p))) for p in factorint(n)]:
        while (d:=gcd(w,f))>1:
            f //= d
            w = d
    assert isqrt(f)**2 != f,(P,Q,n)
    count[kind,sign] += 1
    # Independent direct computation and complete factorization in a small range.
    if f.bit_length() > 60:
        return
    seq = [0,1]
    for i in range(2,n+1):
        seq.append(P*seq[-1]-Q*seq[-2])
    assert seq[-1]==term(P,Q,n)
    old = D*prod(seq[1:-1])
    fresh = abs(seq[-1])
    while (d:=gcd(fresh,old))>1:
        fresh //= d
    assert fresh==f
    fac=factorint(f)
    assert all(isprime(p) for p in fac) and prod(p**e for p,e in fac.items())==f
    hit = [p for p,e in fac.items() if e%2 and p%8 in (3,5)]
    assert hit,(P,Q,n,fac)
    count['fully factored',sign]+=1
    l = max(factorint(n))
    if l%8 in (1,7) or seq[-1]%l:
        assert len(hit)>=2,(P,Q,n,fac,l)
        count["two required",sign]+=1

def run():
    for q in range(-35,36,2):
        Q=16*q
        for P in range(1,52,2):
            if gcd(P,Q)!=1:
                continue
            D=P*P-4*Q
            s=kernel(abs(q))*(kernel(D) if Q<0 else 1)
            for m in range(5,260,2):
                if m%s or kernel(m)!=m: continue
                if isprime(m) and m%4==3 and P%8 not in (1,7): continue
                check('sixteen',P,Q,m if q%4==1 else 2*m)
    for p,r in [(3,7),(3,11),(3,19),(7,11),(11,19)]:
        for a,b in [(1,1),(1,2),(2,1),(2,2),(3,1)]:
            m=p**a*r**b
            if m>3000:continue
            for d in (p,r,p*r):
                if d%8 not in (3,5):continue
                for u in [1,3,5]:
                    Q=d*u*u
                    for P in range(4,104,4):
                        if gcd(P,Q)==1:
                            check('four divides P',P,Q,m if Q%4==1 else 2*m)
    for p in (3,5,11,13,19,29):
        for r in (3,5,7,11,13,17,19,23,29,31,37,41):
            if pow(r,(p-1)//2,p)!=p-1: continue
            for a,b in [(1,1),(2,1),(1,2)]:
                m=p**a*r**b
                if m>5000:continue
                for u in (1,3):
                    for P in range(2,72,4):
                        if gcd(P,p*u)==1:
                            check('P twice odd',P,p*u*u,m if p%8==5 else 2*m)
    for key,val in sorted(count.items()):print(key,val)
    print('All checks passed')

if __name__=='__main__':
    assert term(3,16,5)==-95
    assert term(1,16,5)==209
    run()
