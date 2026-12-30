"""Exact checks for three-anchors.md. Standard library only, Python 3.9+."""
from itertools import product
from math import gcd, isqrt, prod

ANCHORS = (41, 397, 389)
ORDERS = (7, 9, 13)
TRACES = (14, 193, 176)
ZEROS = (2, 2, 1)


def isprime(n):
    return n > 1 and all(n % i for i in range(2, isqrt(n)+1))


def bit(x, p):
    assert x % p
    return int(pow(x % p, (p-1)//2, p) == p-1)


def rho(r, h):
    return next(j % 3 for j in range(6) if r % h in (pow(2,j,h), -pow(2,j,h) % h))


def audit_tables():
    assert prod(ANCHORS) == 6331753
    for i, (p, h, x) in enumerate(zip(ANCHORS, ORDERS, TRACES)):
        assert isprime(p) and p % 4 == 1
        assert (x+2)*(-625) % p == 4
        tr = [2,x]
        for _ in range(2,h+1):
            tr.append((x*tr[-1] - tr[-2]) % p)
        assert tr[h] == 2 and 2 not in tr[1:h]
        y = tr[(h+1)//2]
        T = [0,1]
        for _ in range(2,h+1):
            T.append((y*T[-1] - T[-2]) % p)
        f = [bit(T[pow(2,j,h)],p) for j in range(6)]
        assert f == ([0,0,1]*2 if i < 2 else [0,0,0,1,1,1])
        for j in range(6):
            assert f[j] ^ f[(j+1) % 6] ^ f[(j+3) % 6] ^ f[(j+4) % 6] == 0
        for r in range(1,h):
            if gcd(r,h) == 1:
                j = next(k for k in range(6) if r in (pow(2,k,h), -pow(2,k,h) % h))
                assert bit(T[r],p) == f[j]
        print(p,h,x,y,f)
    columns = [tuple(rho(r,h) for h in ORDERS) for r in ANCHORS]
    assert columns == [(0,2,1),(1,0,2),(2,1,0)]
    allowed = [r for r in range(819) if gcd(r,819) == 1 and
               len({rho(r,h) for h in ORDERS}) == 1 and rho(r,7)]
    assert len(allowed) == 32
    print("Allowed reduced classes modulo 819:", len(allowed))


def lucas(j, p):
    # U_j(2,-625) modulo p by binary matrix powers.
    def mul(m,n):
        a,b,c,d=m
        x,y,z,w=n
        return ((a*x+b*z)%p,(a*y+b*w)%p,(c*x+d*z)%p,(c*y+d*w)%p)
    v=(1,0,0,1)
    t=(2,625,1,0)
    while j:
        if j & 1:
            v=mul(v,t)
        t=mul(t,t)
        j//=2
    return v[2]


def cyclotomic_character(factors,p):
    # All U_d in the Mobius product are nonzero here. A Legendre bit
    # is identical for an element and its inverse.
    n=prod(r**e for r,e in factors)
    answer=0
    for choose in product((0,1),repeat=len(factors)):
        d=n//prod(r for (r,e),take in zip(factors,choose) if take)
        answer ^= bit(lucas(d,p),p)
    return answer


def audit_family():
    count=0
    for exponents in product(range(1,4), repeat=3):
        for two in range(6):
            for tail in ((),((59,5),),((347,7),(409,2))):
                factors=list(zip(ANCHORS,exponents))+list(tail)
                if two:
                    factors.append((2,two))
                answers=[]
                for p,h,b in zip(ANCHORS,ORDERS,ZEROS):
                    lower=[(r,e) for r,e in factors if r!=p]
                    L=sum((e-2)*rho(r,h) for r,e in lower) % 3
                    observed=cyclotomic_character(lower,p)
                    assert observed == int(L != b)
                    answers.append(observed)
                assert any(answers)
                count+=1
    print("Independent cyclotomic comparisons:", count, "triples")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Leave assertions enabled")
    audit_tables()
    audit_family()
