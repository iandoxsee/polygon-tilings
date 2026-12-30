"""Python 3.10+, SymPy, NumPy, and audit_paired.py from this directory.
Independent checks of reflection-grid.md. Ian Doxsee used Astra 6.3 extensively.
"""
from math import gcd, isqrt
from sympy import divisors, mobius, primepi, factorint
from audit_paired import bit


def verify_count(X):
    def prime_to_six(n):
        return n - n//2 - n//3 + n//6
    Q = sum(mobius(i)*prime_to_six(X//i**2)
            for i in range(1,isqrt(X)+1) if gcd(i,6)==1)
    return Q-primepi(X)+1


def grid(M):
    ds = divisors(M)
    def weight(p):
        h = (p*p-1)//8
        return h & -h
    W = sum(map(weight,factorint(M)))
    k = W.bit_length()+1
    L = 1 << (k-1)
    assert k<=8  # length bound on the series in audit_paired.py
    D = L-1-W
    period = 24*L
    flip = next(j for j in [1+8*L,1+16*L] if j%3==2)
    multipliers = [pow(13,a,period)*s % period
                   for a in range(D+1) if (a&D)==a for s in [1,flip]]
    def f(u):
        return sum(bit(d*u%period,k) for d in ds)%2
    vals = {i:f(i)^f(1) for i in range(1,period,2) if i%3}
    assert all(sum(vals[m*u%period] for m in multipliers)%2==1 for u in vals)
    assert len(set(multipliers))*sum(vals.values())>=len(vals)
    if M==5*11*23*41:
        assert [(m*7%period,vals[m*7%period]) for m in multipliers] == [
            (7,0),(71,1),(91,0),(155,0)]
    return len(vals)


def direct(n):
    # Product over X^n=1, using X=z^3. Work from the digit directly.
    A = set(range(n//3+1,n-n//3))
    A2 = {2*i%n for i in A}
    B = A2 ^ {4*i%n for i in A}
    for i in A:
        B ^= {(j+i)%n for j in A2}
    lo,hi = {1:(1,2),5:(3,0),7:(1,3),11:(3,1)}[n%12]
    assert {i for i in B if 0<i<=n//2} == {
        i for i in range(1,n//2+1)
        if (i%4==lo if i<=n//3 else (i-hi)%4 in (0,1))}
    def dot(v):
        return sum(i*v%n in A for i in B if 0<i<=n//2)%2
    for k in range(1,8):
        assert (dot(pow(2,k,n))^dot(pow(2,-1-k,n))) == bit(n,k)^bit(n,k+1)


def late(n):
    # No floor sums, no period tables, no AP formula. Read B from five
    # translations of A^4 in the group ring. Sum via NumPy over the half range.
    import numpy as np
    pairs = [0]*27
    for d in divisors(n)[1:]:
        def in_A(j):
            r = j%d
            return (r>d//3)&(r<d-d//3)
        for start in range(1,d//2+1,250000):
            stop = min(start+250000,d//2+1)
            idx = np.arange(start,stop,dtype=np.int64)
            B = np.zeros(stop-start, dtype=bool)
            for c in range(-2,3):
                B ^= in_A((idx-c*pow(3,-1,d))*pow(4,-1,d))
            row = idx[B]
            for k in range(1,27):
                for j in (k,-k-1):
                    pairs[k] ^= int(in_A(row*pow(2,j,d)).sum())%2
    return [i+1 for i,x in enumerate(pairs) if x]


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    assert verify_count(20_000_000)==4_808_665
    print("Independent count: 4,808,665")
    for d in range(5,500,2):
        if d%3:
            direct(d)
    print("Progressions and trace differences agree through d=499")
    checked = sum(grid(M) for M in [5,7,11,17,31,73,5*7,5*13*17,
                                      11*23*41,5*11*23*41,13*31*41*47,257*7])
    print("Translated grid checks",checked)
    assert late(9_139_319)==[27]
    print("Independent first separator 27 at 9,139,319")
