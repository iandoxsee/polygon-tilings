"""Mixed-index arithmetic checks for complex-pade.md, Python 3 standard library."""
from math import gcd, isqrt, prod


def primes(n):
    ps = []
    for p in range(2, isqrt(n)+1):
        if n % p == 0:
            ps.append(p)
            while n % p == 0:
                n //= p
    if n > 1:
        ps.append(n)
    return ps


def checks(P, Q, N):
    delta = P*P - 4*Q
    U, V = [0, 1], [2, P]
    C = [1, 1]
    for n in range(2, N+1):
        U.append(P*U[-1] - Q*U[-2])
        V.append(P*V[-1] - Q*V[-2])
        d = prod(C[j] for j in range(2,n) if n%j == 0)
        assert U[n] and U[n] % d == 0
        C.append(U[n]//d)
        assert gcd(V[n], Q) == 1
    mixed = old = negative = old_square = 0
    for n in range(2, N+1):
        ps = primes(n)
        if sum(p%2 for p in ps) < 2:
            continue
        mixed += 1
        t = n // prod(ps)
        assert gcd(Q**t, V[2*t]) == 1
        negative += C[n] < 0
        q = ps[-1]
        d = gcd(C[n], n)
        assert d in (1, q)
        for l in ps:
            if d != l:
                assert C[n] % l == 1
        if d == 1:
            assert C[n] % n == 1
            assert C[n] > 0 or isqrt(-C[n])**2 != -C[n]
        else:
            old += 1
            H = n
            while H%q == 0:
                H //= q
            assert H == next(j for j in range(1,n+1) if U[j]%q == 0)
            assert gcd(P*Q*delta,q) == 1 and C[n]%(q*q)
            chi = 1 if pow(delta,(q-1)//2,q) == 1 else -1
            assert (q-chi)%H == 0
            assert (C[n]//q-chi)%n == 0
            if isqrt(abs(C[n])//q)**2 == abs(C[n])//q:
                old_square += 1
                assert chi*C[n] > 0
    return mixed, old, negative, old_square


if __name__ == '__main__':
    cases = [checks(P,Q,420) for Q in range(2,21) for P in range(1,10)
             if P*P < 4*Q and gcd(P,Q) == 1]
    print(f'{len(cases)} complex sequences')
    print('mixed, old-prime, negative, old-prime times signed square')
    print(*(sum(col) for col in zip(*cases)))


def multiply(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def divide(a, b):
    assert b[-1] == 1
    n = len(a) - len(b) + 1
    z = a[:]
    c = [0]*n
    for i in range(n-1, -1, -1):
        c[i] = z[i+len(b)-1]
        for j, u in enumerate(b):
            z[i+j] -= c[i]*u
    return c, z[:len(b)-1]


def cyclo(b):
    c = [-1]+[0]*(b-1)+[1]
    for j in range(1,b):
        if b%j == 0:
            c, rem = divide(c, cyclo(j))
            assert not any(rem)
    return c


def branch(b,q):
    from fractions import Fraction
    G = cyclo(b)
    g = len(G)-1
    assert q%b in (1,b-1)
    chi = 1 if q%b == 1 else -1
    num = [0]*(q*g+1)
    num[::q] = G
    F, rem = divide(num,G)
    assert not any(rem)
    k = 0 if chi == 1 else g//2
    assert (2*k+(q-1)*g//2)%b == 0
    top = [0]*(2*k) + F
    top[0] -= chi*q
    assert not any(divide(top,G)[1])
    # Taylor lift through the second order, in the quotient by G^3.
    M = multiply(G,multiply(G,G))
    u = [Fraction(x,chi*q) for x in divide(top,M)[1]]
    u2 = divide(multiply(u,u),M)[1]
    f = [a/2-c/8 for a,c in zip(u,u2)]
    f[0] += 1
    assert all(((4*q)**3*x).denominator == 1 for x in f)
    u[0] += 1
    assert divide(multiply(f,f),M)[1] == u
    return chi


if __name__ == '__main__':
    branches = [branch(b,q) for b in range(3,24) if prod(primes(b)) == b
                for q in range(3,60,2) if primes(q) == [q] and q%b in (1,b-1)]
    print(f'{len(branches)} branches, {branches.count(-1)} with negative sign')
