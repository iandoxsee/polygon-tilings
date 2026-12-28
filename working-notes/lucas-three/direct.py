"""Direct first-appearance test. Python 3.10+ with assertions enabled."""
from collections import Counter
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")
failures = Counter()
tested = Counter()
samples = {}
boundary = Counter()

def square(x):
    return isqrt(x)**2 == x

def clean(x, p):
    while x % p == 0:
        x //= p
    return x

def run(P, C, N):
    D = P*P+4*C
    if gcd(P,C) != 1 or D <= 0:
        return
    f = [0,1]
    tested['sequences'] += 1
    for n in range(2, N+1):
        f.append(P*f[-1] + C*f[-2])
        if n < 3:
            continue
        # By strong divisibility a prime present earlier is in some f[n/p].
        # Factor only the index. Remove all copies of each shared prime.
        y = f[n]
        for p in primes[n]:
            z = f[n//p]
            while (a := gcd(y,z)) > 1:
                y //= a
        if n <= 28:
            for x in f[1:n]:
                assert gcd(y,x)==1
            z=f[n]
            for x in f[1:n]:
                while (a:=gcd(z,x))>1:
                    z//=a
            assert z==y
        tested['terms'] += 1
        if n in (25,50,125,250):
            tested['at 25,50,125,250'] += 1
        if n==3:
            assert y == P*P+C
        if n==10:
            assert y == clean(P**4+5*P*P*C+5*C*C,5)
        if n==6:
            assert y == clean(clean(P*P+3*C,2),3)
        if n==12:
            assert y == clean(clean(P**4+4*P*P*C+C*C,2),3)
        if n in (3,6,10):
            boundary[n]+=square(y)
        if square(y):
            failures[n]+=1
            samples.setdefault(n,(P,C,y))
            assert n in (3,6,10), (P,C,n,y)

N=512
primes=[[] for _ in range(N+1)]
for j in range(2,N+1):
    if not primes[j]:
        for k in range(j,N+1,j):
            primes[k].append(j)
for C in range(-197,402,4):
    for P in range(1,160,2):
        run(P,C,160)
for P in range(161,1000,2):
    run(P,-1,512)
print("P odd 1..159, C = 3 mod 4 in [-197,399], n=3..160")
print("Plus C=-1, odd P=161..999, n=3..512. Only coprime pairs with D>0.")
print(dict(tested))
print("Failures by index",dict(failures))
print("First examples (P,C,new part)",samples)
assert failures==boundary and set(failures)=={3,6,10}
