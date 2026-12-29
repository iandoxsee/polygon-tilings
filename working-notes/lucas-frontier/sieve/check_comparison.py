"""Sample the unconditional reciprocity identity on actual Lucas sequences.

Python 3.10+, SymPy. No import of either elimination program. All checks
use integer arithmetic, including the locations of the negative embeddings.
"""
from math import gcd, prod
from sympy import cyclotomic_poly, divisors, mobius, jacobi_symbol


def data(P, Q, n):
    u = [0, 1]
    for _ in range(2, n+1):
        u.append(P*u[-1] - Q*u[-2])
    top, bottom = [prod(u[d] for d in divisors(n) if mobius(n//d) == s)
                   for s in (1, -1)]
    assert top % bottom == 0
    # Let theta = arccos(|P|/(2 sqrt(Q))). The signs at |P| are those
    # of sin(j theta), so the number of changes is floor(n theta/pi).
    signs = [(-x if P < 0 and j%2 == 0 else x) < 0
             for j,x in enumerate(u) if j]
    assert all(u[1:])
    return top // bottom, sum(a != b for a,b in zip(signs,signs[1:]))


def unit_table(trace, mod, N):
    # E_(2a+1) = 1 + sum_{i=1}^a (z^i + z^(-i)).
    prev, curr, value = 2, trace % mod, 1
    yield value
    for _ in range(1, N):
        value = (value + curr) % mod
        prev, curr = curr, (trace*curr - prev) % mod
        yield value


def bit(x, d):
    sign = int(jacobi_symbol(x, d))
    assert sign in (-1, 1)
    return int(sign < 0)


def check(P, Q, M, p):
    n = M*p
    N = n//2 if M % 4 == 2 else n
    m = N//p
    s = 1 if N == n else -1
    norm, cutoff = data(P,Q,n)
    d = abs(norm)
    assert d % 2 and d > 1 and gcd(d,Q) == 1
    trace = s*(P*P-2*Q)*pow(Q,-1,d) % d
    ref = int(cyclotomic_poly(N, 2))
    neg = []
    for j in range(1,(N+1)//2):
        if gcd(j,N) == 1:
            negative = j <= cutoff if N==n else N-2*j <= cutoff
            if negative:
                neg.append(j)
    assert (norm < 0) == bool(len(neg)%2)
    count = 0
    for i,unit in enumerate(unit_table(trace,d,N)):
        r = 2*i+1
        if gcd(r,N)>1:
            continue
        ref_unit = pow(2,-i,ref)*(2**r-1) % ref
        arch = sum(j*r//N for j in neg)%2
        assert arch == bit(unit,d)^bit(ref_unit,ref)
        if d%p == 0:
            if m == 1:
                assert unit%p == r%p
            if r%(2*m) == 1 and m>1:
                assert unit%p == 1
            if m==12:
                if r%24 in (1,11):
                    assert unit%p == 1
                if r%24 in (13,23):
                    assert unit%p == p-1
        count += 1
    print(P,Q,M,p,int(d%p==0),len(neg),count)


if __name__ == "__main__":
    print("P Q M p divides_norm negative_embeddings tests")
    for args in [(1,2,1,29),(1,22,1,29),(29,214,2,29),(-1,30,3,29),
                 (9,26,4,29),(-1,10,6,29),(3,14,8,31),(1,2,12,29),
                 (5,18,12,37),(1,14,12,47),(9,38,12,59)]:
        check(*args)
