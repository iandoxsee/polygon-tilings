"""Exact integer audit of the arithmetic examples. Python 3.10+, assertions on."""
from math import gcd, isqrt, prod


def primes(x):
    d = 2
    while d*d <= x:
        if x % d == 0:
            yield d
            while x % d == 0:
                x //= d
        d += 1
    if x > 1:
        yield x


def divisors(n):
    ds = [1]
    for p in primes(n):
        ds += [p*d for d in ds]
    assert max(ds) == n
    return ds


def units(m):
    return [i for i in range(1, m) if gcd(i, m) == 1]


def fits(m, a, L, X):
    assert L > 1 and gcd(m, L) == 1
    for d in divisors(m)[1:]:
        b = L*(m//d)
        for u in units(d):
            bit = sum(((u-1)*j+a)//d + u*j//d + j//d + a//d for j in X)
            goal = sum(2*pow(t, -1, v) > v for v in divisors(d)[1:] for t in [b, b*u])
            if (goal-bit) % 2:
                return False
    return True


def audit15():
    U = units(15)
    found = []
    for a in range(15):
        for l in U:
            for t in range(256):
                X = [j for i,j in enumerate(U) if t >> i & 1]
                if fits(15, a, l+15, X):
                    found.append((a,l,X))
    print('All ordinary solutions (a, L mod 15, X)', found)
    assert found == [(a,l,x) for a,x in [(5,[4,7,8,13]),(9,[2,7,8,11])] for l in [7,8]]


def selected(h,q,k,m):
    X, Y = set(), set()
    for i in range(1,k+1):
        if gcd(i,h*q) == 1:
            X ^= {q*i % m}
    a = k//q
    y = (k if q%(2*h) == 1 else -k-1) % (2*h)
    for i in range(min(a,y)+1,max(a,y)+1):
        if gcd(i,h) == 1:
            Y ^= {i % m}
    assert X == Y
    return X


def check(b,P,Q):
    h,q = 105,211
    H,N = h<<b,h*q
    n = N<<b
    assert P > 0 and P*P < 4*Q and Q%8 == (6+4*b)%8 and gcd(P,Q) == 1
    terms = dict.fromkeys(divisors(n))
    x,y = 0,1
    changes = 0
    first = None
    for i in range(1,n+1):
        assert y
        if i in terms:
            terms[i] = y
        if first is None and y%q == 0:
            first = i
        changes += i > 1 and ((x < 0) != (y < 0))
        x,y = y,P*y-Q*x
    assert first == H
    # Sign changes count floor(n*theta/pi) exactly, since 0 < theta < pi/2.
    k = changes if not b else (N-1-changes)//2
    assert k == 4253
    num = den = 1
    for d,v in terms.items():
        if len(list(primes(n//d)))%2:
            den *= v
        else:
            num *= v
    A, rem = divmod(num,den)
    assert rem == 0 and A > 0 and A % (q*q) == q
    R = A//q
    assert R%8 == 1 and isqrt(R)**2 != R
    for l in primes(P*Q*(4*Q-P*P)*n):
        if l != 2:
            assert pow(R,l//2,l) == 1
    X = selected(h,q,k,15)
    assert X == {4,7,8,13} and fits(15,k//q,h//15,X)
    assert not fits(21,k//q,h//21,selected(h,q,k,21))
    print('n, P, Q, k',n,P,Q,k,'passes 15, fails 21, A/q positive nonsquare')


def switches():
    m,z,a = 15,1000,5
    h0 = prod([3,5,7,11,13])
    U = units(m)
    switch = {v:next(i for i in range(z//2+1,z+1) if i%m == v and list(primes(i)) == [i]) for v in U}
    def interval(h):
        S = set()
        for i in range(a+1,z+1):
            if gcd(i,h) == 1:
                S ^= {i%m}
        return S
    start = interval(h0)
    for t in range(256):
        X = {v for i,v in enumerate(U) if t >> i & 1}
        assert interval(h0*prod(switch[v] for v in start^X)) == X
    print('All 256 interval vectors constructed at 15')


if __name__ == '__main__':
    audit15()
    switches()
    check(0,477,83870)
    check(1,185,26594)
