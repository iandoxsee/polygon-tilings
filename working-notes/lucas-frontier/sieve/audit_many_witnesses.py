"""Integer recurrence and order-block check. Python 3."""
from math import gcd, isqrt

def primes(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n

def v(n, p):
    assert n
    t = 0
    while n % p == 0:
        t += 1
        n //= p
    return t

def strip(x, y):
    x = abs(x)
    assert x and y
    while (d := gcd(x, y)) != 1:
        x //= d
    return x

def lehmer(A, T, N):
    W = [0, 1, 1, A-T]
    for i in range(4, N+1):
        W.append((A-2*T)*W[-2] - T*T*W[-4])
    return W

def newpart(W, n, bad):
    x = strip(W[n], bad)
    for p in primes(n):
        x = strip(x, W[n//p])
    return x

def lucas(P, Q, n):
    U = [0,1]
    while len(U) <= n:
        U.append(P*U[-1]-Q*U[-2])
    return U

def sample(A,T,s):
    x, y = 2, A-2*T
    for _ in range(s//2):
        x, y = y, (A-2*T)*y - T*T*x
    return x, T**s

def run():
    tests = blocks = rows = complex_rows = 0
    for T in (-12,-4,4,12):
        for A in range(-39,40,2):
            if gcd(A,T) != 1:
                continue
            W = lehmer(A,T,60*35)
            for m in (15,21,33,35,39,55,65,77,105,165):
                for n in (m,2*m):
                    x = newpart(W,n,2*n*A*(A-4*T)*T)
                    assert isqrt(x)**2 != x
                    tests += 1
            for s in (2,4,6,10,12,18,30,60):
                P,Q = sample(A,T,s)
                D = P*P-4*Q
                for n in (3,5,7,11,15,21,35):
                    if gcd(n,s) != 1:
                        continue
                    U = lucas(P,Q,n)
                    assert W[n*s] == W[s]*U[n]
                    rem = newpart(U,n,D)
                    used = 1
                    loss = 0
                    for d in range(1,s+1):
                        if s%d or any(d%(p*p)==0 for p in primes(d)):
                            continue
                        h = n*d
                        if len(list(primes(h//gcd(h,2)))) < 2:
                            continue
                        x = newpart(W,h,2*h*A*(A-4*T)*T)
                        assert gcd(x,used) == 1 and isqrt(x)**2 != x
                        used *= x
                        # Find the whole part of rem supported on primes of x.
                        y = rem // strip(rem,x)
                        if isqrt(y)**2 == y:
                            loss += 1
                        else:
                            blocks += 1
                    assert loss <= sum(1 for p in primes(s) if p>2 and
                                       v(s,p)%2 and p%n in (1,n-1))
                    rows += 1
                    complex_rows += (D<0)
    print("Lehmer checks, sampled rows, complex rows, odd blocks:",tests,rows,complex_rows,blocks)
    U = lucas(1,16,15*59)
    assert U[15] == 82309425 and U[15] == 3*25*11*19*59*89
    assert all(gcd(U[i],59*89)==1 for i in range(1,15))
    assert v(U[15],59)==1 and v(U[15*59],59)==2
    P,Q = sample(9,4,118)
    assert v(lucas(P,Q,15)[15],59)==2
    print("At index 15, valuation at 59 rises from 1 to 2 under stride 59.")

if __name__ == "__main__":
    run()
