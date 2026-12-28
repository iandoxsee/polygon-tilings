"""Independent replay with a sieve, a primitive root and iterative floor sums."""
from itertools import combinations
from math import gcd
assert __debug__

limit = 1_000_000
spf = list(range(limit+1))
for j in range(2,1001):
    if spf[j] == j:
        for i in range(j*j,limit+1,j):
            if spf[i] == i:
                spf[i] = j

def factors(x):
    out = set()
    while x > 1:
        out.add(spf[x])
        x //= spf[x]
    return out

def J(q,u):
    # Sum over n terms starting at offset b, with successive numerators
    # b, a+b, 2a+b, ... . Exchange the axes after removing quotients.
    a = u if u%2 else u+q
    n,b,m,z = q//2-q//6,a*(q//6+1),q,0
    while True:
        c,a = divmod(a,m)
        d,b = divmod(b,m)
        z += n*(n-1)//2*c+n*d
        n,b = divmod(a*n+b,m)
        if not n:
            return z%2
        a,m = m,a

def check(q):
    fs = factors(q-1)
    g = next(i for i in range(2,q) if all(pow(i,(q-1)//p,q)!=1 for p in fs))
    fs.remove(2)
    k = min(4,((q-1)&(1-q))//2)
    shifts = [j*((q-1)//(2*k)) for j in range(k)]
    for p in sorted(fs):
        shifts += [x+(q-1)//p for x in shifts]
    if not fs:
        shifts += [x+2 for x in shifts]
    h = [pow(g,x,q) for x in shifts]
    return any(sum(J(q,u*t%q) for t in h)%2 for u in range(1,min(q,100)))

def direct(m):
    unit = [j for j in range(m//6+1,m//2+1) if gcd(j,m)==1]
    more = spf[m]!=m
    nonzero = False
    for u in range(1,2*m,2):
        if gcd(u,m)!=1:
            continue
        b = sum(j*u//m for j in unit)%2
        nonzero |= bool(b)
        more |= b != int(pow(u,(m-1)//2,m)!=1)
        if more and nonzero:
            return True
    return False

primes = [p for p in range(7,limit+1,2) if spf[p]==p]
for p in primes:
    if p>300:
        break
    for u in range(1,p):
        assert J(p,u)==sum((u if u%2 else u+p)*j//p for j in range(p//6+1,p//2+1))%2
missing = [q for q in primes if not check(q)]
print(len(primes),"primes tested. Direct checks needed for",missing)
count = 0
for q in missing:
    small = [p for p in range(5,q) if spf[p]==p]
    levels = [q]+[p*q for p in small]+[p*r*q for p,r in combinations(small,2)]
    assert all(direct(m) for m in levels)
    count += len(levels)
print(count,"direct levels passed.")
