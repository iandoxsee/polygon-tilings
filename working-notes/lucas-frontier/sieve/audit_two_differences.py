"""Run without -O under Python 3.10 or later. No third-party dependencies."""
from math import gcd
from random import Random
from itertools import product
rng = Random(816)

def diff(F, s):
    return [v ^ F[(x+s)%len(F)] for x,v in enumerate(F)]

def test_windows(M,p,q,K,w):
    B = M//p
    assert B<q
    F = [0]*q
    for j in range(-K,K+1):
        F[j%q] ^= int(gcd(j,M)==1)
    A = diff(diff(F,M),B)
    windows = [0]*q
    for step,other in ((1,M),(p,B)):
        W = [0]*q
        H = K//step
        for a in (-H,H+1):
            for j in range(a-B,a):
                W[(j*step)%q] ^= int(gcd(j,B)==1)
        windows = [x^y for x,y in zip(windows,diff(W,other))]
    assert windows==A
    # Check commutation after explicitly rotating the original input.
    rotated = [F[(x*w)%q] for x in range(q)]
    inv = pow(w,-1,q)
    X = diff(diff(A,w*B),w*M)
    Y = diff(diff(diff(diff(rotated,B),M),inv*B),inv*M)
    assert Y == [X[(w*x)%q] for x in range(q)]

def test_terms():
    ps = (5,7,11)
    n = rng.randrange(1,5)
    shifts = [rng.randrange(385) for _ in range(n)]
    color = rng.randrange(2)
    def f(x):
        return color ^ (sum(gcd(x+c,385)==1 for c in shifts)%2)
    a = rng.randrange(385)
    L = rng.randrange(1,900)
    coords = [[None]+sorted({(-c)%p for c in shifts}) for p in ps]
    coeff = {}
    for t in product(*coords):
        val = color ^ (sum(all(x!=(-c)%p for p,x in zip(ps,t)) for c in shifts)%2)
        z = val-sum(b for h,b in coeff.items() if all(i is None or i==j for i,j in zip(h,t)))
        if z:
            coeff[t] = z
    assert all(f(x)==sum(b for t,b in coeff.items() if all(i is None or x%p==i for i,p in zip(t,ps))) for x in range(a,a+L))

for _ in range(500):
    M,p,q = rng.choice(((15,3,11),(35,5,23),(105,7,19),(231,11,29),(385,11,37)))
    test_windows(M,p,q,rng.randrange(M*q//2+1),rng.randrange(1,q))
for _ in range(200):
    test_terms()
print("500 window and commutation checks, 200 signed expansions")
