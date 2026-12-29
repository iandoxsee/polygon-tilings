"""Exact independent check on small Lucas inputs. Run python3 -B audit_binary_arithmetic.py.
Use positive P since negating P preserves divisors and the absolute angle.
"""
from math import gcd,isqrt
from collections import Counter


def conductors(bound):
    for p in range(7,bound//4+1,2):
        if any(p%i == 0 for i in range(2,isqrt(p)+1)):
            continue
        f = p
        while 4*f <= bound:
            n = 4*f
            while n <= bound:
                yield p,n
                n *= 2
            f *= p


def jacobi(a,n):
    assert n > 0 and n % 2
    a %= n
    sign = 1
    while a:
        while not a % 2:
            a //= 2
            if n%8 in (3,5):
                sign = -sign
        if a%4 == n%4 == 3:
            sign = -sign
        a,n = n%a,a
    return sign if n == 1 else 0


def test_symbols(P,Q,n,p,K,C,stripped,tally):
    # The local sign comparison before imposing failure. Compute all signs
    # and the residue of the cyclotomic unit E_r(zeta^x) exactly.
    z = (P*P-2*Q)*pow(Q,-1,C)%C
    traces = [2,z]
    for j in range(2,n):
        traces.append((z*traces[-1]-traces[-2]) % C)
    mask = []
    for j in range(1,n//2,2):
        if j%p == 0:
            continue
        if not P%2:
            ref = Q%4 == 1
        elif not Q%2:
            ref = False
        else:
            ref = (3*j<n) if Q%4 == 1 else (6*j>n)
        if ref != (j<=K):
            mask.append(j)
    d=2*(n & -n)
    r=1+d*((2*pow(d,-1,p))%p)
    for x in (1,3,5,7):
        if not x%p:
            continue
        sign = (-1)**sum((r*x*j//n-x*j//n)%2 for j in mask)
        value = 1+sum(traces[x*i%n] for i in range(1,(r+1)//2))
        assert jacobi(value,C) == jacobi(value,stripped) == sign, (P,Q,n,p,x)
        tally["unit_symbols"] += 1
        if C != stripped:
            assert value%p == 1
            tally["symbols_with_old_p"] += 1
        if sign < 0:
            tally["negative_symbols"] += 1


def evaluate(P,Q,sizes,tally):
    # For positive P, U_j has the sign of sin(j theta). Non-torsion
    # makes every sign nonzero, so a sign change counts one crossing.
    bound = max(n for p,n in sizes)
    U = [0,1]
    K = [0,0]
    for j in range(2,bound+1):
        U.append(P*U[-1]-Q*U[-2])
        assert U[-1]
        K.append(K[-1]+((U[-1] < 0) != (U[-2] < 0)))
    V = [2*U[i+1]-P*U[i] for i in range(bound//2+1)]
    for p,n in sizes:
        tally["pairs"] += 1
        # The cyclotomic factor for n=2^b p^a is the indicated trace ratio.
        C,rem = divmod(V[n//2],V[n//(2*p)])
        assert not rem and C%2
        C = norm = abs(C)
        if C%p==0:
            tally["p_divides_norm"] += 1
        while C%p==0:
            C //= p
        if Q <= 30:
            test_symbols(P,Q,n,p,K[n],norm,C,tally)
        if isqrt(C)**2 != C:
            continue
        tally["no_witness"] += 1
        def rank(k):
            return sum(j%p != 0 for j in range(1,k+1,2))
        actual = rank(K[n])
        if P*Q % 2:
            expected = n//(3 if Q%4==1 else 6)
            assert actual == rank(expected), (P,Q,p,n,K[n],expected)
            tally["odd_ref"] += 1
        else:
            assert actual in (0,rank(n//2)), (P,Q,p,n,K[n])
            tally["endpoint"] += 1


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    tally=Counter(no_witness=0)
    sizes = list(conductors(256))
    for Q in range(1,501):
        if Q%4 == 2:
            continue
        for P in range(1,isqrt(4*Q-1)+1):
            if gcd(P,Q) == 1 and P*P%Q != 0:
                tally["sequences"] += 1
                evaluate(P,Q,sizes,tally)
    print(len(sizes),dict(sorted(tally.items())))
