"""Feed the stdout of lucas-sieve.cpp on stdin. Standard Python, assertions on."""
import sys
from math import gcd, isqrt

def prime(t):
    return t >= 2 and all(t % i for i in range(2, isqrt(t)+1))

def period(c, p):
    a, b = 0, 1
    terms = []
    while not terms or (a, b) != (0, 1):
        terms.append(a)
        a, b = b, (2*c*b+a) % p
    return terms

def witness(c, q, r):
    divisors = [i for i in range(1, r+1) if r % i == 0
                and all((r//i) % (j*j) for j in range(2, isqrt(r//i)+1))]
    for p in range(3, 10000, 2):
        if p == q or not prime(p):
            continue
        u = period(c, p)
        t = len(u)
        seen = set()
        a = 1
        while a not in seen:
            seen.add(a)
            value = q
            for i in divisors:
                value = value * u[i*a % t] * u[i*a*q % t] % p
            if pow(value, (p-1)//2, p) != p-1:
                break
            a = a*q % t
        else:
            return p, t, len(seen)
    raise ValueError((c, q, r))

cases = sorted(tuple(map(int, line.split())) for line in sys.stdin)
assert len(set(cases)) == len(cases) == 15
for c, q, r in cases:
    assert q % 8 == 1 and prime(q) and r > 2 and gcd(r,q) == 1
    a, b = 0, 1
    for _ in range(1, r):
        assert pow(b, (q-1)//2, q) == 1
        a, b = b, (2*c*b+a) % q
    assert b == 0
    print(c, q, r, *witness(c,q,r))
