"""Python 3.10+ and SymPy. Independent small checks of individual.md."""
from math import gcd, isqrt
from sympy import factorint, jacobi_symbol, divisors
from functools import cache
from math import prod


@cache
def phi_two(m):
    return ((1<<m)-1)//prod(phi_two(d) for d in divisors(m) if d<m)


def signatures(m):
    primes = factorint(m)
    q = max(primes)
    d = m//(q**primes[q])
    paired = d > 1 and ((q-1) % d == 0 or (q+1) % d == 0)
    modulus = phi_two(m)
    js = [j for j in range(1, m//2+1) if gcd(j, m) == 1]
    cuts = [0]*(len(js)+1)
    J = 0
    r = 1
    for _ in range(64):
        r += 2
        while gcd(r, m)>1 or paired and gcd(r+2*d, m)>1:
            r += 2
        tests = [r, r+2*d] if paired else [r]
        bit = sum(jacobi_symbol((1<<t)-1, modulus)==-1 for t in tests) % 2
        J = 2*J+bit
        b = 0
        for i, j in enumerate(js, 1):
            b ^= sum(t*j//m for t in tests) % 2
            cuts[i] = 2*cuts[i]+b
    return [(m, i, 'P' if c==J else 'S') for i,c in enumerate(cuts)
            if c == J or c^cuts[-1] == J]


def direct(P,Q,N):
    u = [0,1]
    for i in range(2,N+1):
        u.append(P*u[-1]-Q*u[-2])
    count = 0
    for m in range(25,N//2+1,2):
        for n in (m,2*m):
            y = abs(u[n])
            for z in [P*P-4*Q] + [u[n//p] for p in factorint(n)]:
                while (d:=gcd(y,z))>1:
                    y //= d
            assert isqrt(y)**2 != y, (P,Q,n)
            count += 1
    return count


if __name__ == "__main__":
    hits = [h for m in range(5,1002,2) for h in signatures(m)]
    print("Surviving signatures through 1001",hits)
    assert hits == [(5,1,'P'),(7,2,'S'),(9,1,'S'),(13,5,'P'),(15,1,'P'),(23,6,'S')]
    count = 0
    for Q in range(2,80,4):
        for P in range(1,isqrt(4*Q)+1,2):
            if gcd(P,Q) == 1:
                count += direct(P,Q,600)
    print("Direct Lucas term checks",count)
