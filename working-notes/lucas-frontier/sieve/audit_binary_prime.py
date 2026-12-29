"""Proof tables and direct spot checks for binary-prime.md. Python 3.10+."""
from math import gcd, isqrt


def reference(n, p, r):
    return sum(2 * pow(r, -1, v) > v for v in (n, n//2, n//p, n//(2*p))) % 2


def prefix(n, p, r, k):
    return sum(r*j//n for j in range(1, k+1, 2) if j % p) % 2


# Proof table 1: small odd primes.
for B in (8, 16, 32):
    for p in (3, 5):
        n = B*p
        possible = list(range(n//2))
        for r in range(1, n, 2):
            if r % p:
                possible = [k for k in possible if prefix(n,p,r,k) == reference(n,p,r)]
        assert possible == ([5, 6] if n == 24 else [])
        print("Index", n, "surviving cutoffs", possible)


# Proof table 2: the period is 12B. Representatives need not be prime.
for B in (8, 16, 32):
    total = 0
    for p in range(5, 12*B+5, 2):
        if p % 3 == 0 or p % B == 1:
            continue
        n = B*p
        assert any(prefix(n,p,r,n//4) != reference(n,p,r)
                   for t in (1, 2, 3) for a in range(B) if (t+a)%2
                   for r in [t+a*p])
        total += 1
    print("B", B, "excluded residue classes", total)


# Proof table 3: period 8*7*9 in B for K_7+K_9.
def special(B, m):
    return (B//8 + sum(7*u//B + 9*u//B for u in range(1, B//4, 2))
            + sum((9*u//B in (1, 3)) + (7*u//B in (4, 6))
                  for u in range(m, B, 4))) % 2


for b in range(3, 9):
    print("B",2**b,"two parities",special(2**b,1), special(2**b,3))
    assert all(special(2**b,m) == 0 for m in (1, 3))


# Additional checks only. Lift to 1 mod 2B and positive representatives.
def tests(B, h):
    n = B*(1+B*h)
    t = 2*(h & -h)
    for a in ((8, -8) if t == 4 else (t,)):
        r = (1-(a-1)*B*h) % (2*n)
        if r % (2*B) != 1:
            r = (r+n) % (2*n)
        assert r % (2*B) == 1
        yield r


def check_return(B, h):
    p = 1+B*h
    n = B*p
    signs = [(prefix(n,p,r,n//4),reference(n,p,r)) for r in tests(B,h)]
    if h%4 == 2:
        (x,y),(z,w) = signs
        assert x == z and y != w
    else:
        assert signs == [(0, 1)]


for B in (8, 16, 32, 64, 128):
    for h in [*range(1, 48), 64, 96, 128, 256]:
        check_return(B,h)

for B in (64, 128, 256, 512):
    for p in range(3, 128, 2):
        n = p*B
        if p%8 in (3,5):
            r = 1+n//8
            assert (prefix(n,p,r,n//4),reference(n,p,r)) == (0,1)
        # Project the quarter by counting actual fibres.
        mask = set()
        for j in range(1,n//4,2):
            if j%p:
                mask ^= {min(j%B, -j%B)}
        predicted = {j for j in range(1,B//2,2)
                     if (j<B//4) ^ (min(j*pow(p,-1,B)%B,-j*pow(p,-1,B)%B)<B//4)}
        assert predicted == mask
        s = 1+B//2
        assert (sum(s*min(j*pow(p,-1,B)%B,-j*pow(p,-1,B)%B)//B for j in mask)%2 == 1) == (p%8 in (3,5))
print("Supplementary checks passed")

# Example. Strip the discriminant and every earlier term to full multiplicity.
def no_witness_1_6(limit):
    u = [0, 1]
    while len(u) <= limit:
        u.append(u[-1]-6*u[-2])
    for n in range(1, limit + 1):
        x = abs(u[n])
        for y in [23, *u[1:n]]:
            while (g := gcd(x, y)) > 1:
                x //= g
        if isqrt(x)**2 == x:
            yield n


assert list(no_witness_1_6(30)) == [1, 2, 8]
print("U(1,6) through 30 lacks witnesses at 1, 2 and 8")
