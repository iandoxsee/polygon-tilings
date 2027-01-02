"""Exact audit of the digit test, including terms with a known square lift."""
from itertools import count
from math import gcd, isqrt, lcm, prod
from sympy import factorint, isprime, primitive_root
from sympy.ntheory.modular import crt


def terms(P, Q, n, mod=None):
    u = [0, 1]
    while len(u) <= n:
        v = P*u[-1] - Q*u[-2]
        u.append(v if mod is None else v % mod)
    return u


def layers(u):
    # Divide by signed earlier layers, independent of the lcm formula.
    f = [1]*len(u)
    for j in range(2, len(u)):
        inherited = prod(f[d] for d in range(2, j) if j % d == 0)
        f[j], rem = divmod(u[j], inherited)
        assert not rem
    return f


def primitive(u, n):
    old = lcm(*(abs(u[n//p]) for p in factorint(n)))
    last, rem = divmod(abs(u[n]), old)
    assert not rem
    return last//gcd(n, last)


def choose(n, P):
    for k in count(1):
        p = 8*n*k+1
        if isprime(p) and P % p:
            return p


def local(n, P, p):
    z = pow(int(primitive_root(p)), (p-1)//n, p)
    q = P*P*z*pow(1+z, -2, p) % p
    # Recover signed earlier factor mod p using only proper indices.
    u = terms(P, q, n, p)
    assert u[n] == 0 and all(u[1:n]) and (P**2-4*q) % p
    f = [1]*n
    for j in range(2, n):
        v = prod(f[d] for d in range(2, j) if j % d == 0)
        f[j] = u[j]*pow(v, -1, p) % p
    old = prod(f[j] for j in range(2, n) if n % j == 0) % p
    b = old*int(primitive_root(p)) % p
    # Lift via finite differences, with target b*p^2, first to p^2 then p^3.
    for step in (p, p*p):
        x = terms(P, q, n, step*p)[n]
        y = terms(P, q+step, n, step*p)[n]
        assert (y-x) % step == (p*p*b-x) % step == 0
        q += step*(((p*p*b-x)//step)*pow((y-x)//step, -1, p) % p)
    assert terms(P, q, n, p**3)[n] == p*p*b
    return q, b, old


def verify():
    total = 0
    for n in range(31, 251):
        P = (-1)**n*(n % 17+1)
        p = choose(n, P)
        q, b, old = local(n, P, p)
        # Arbitrary signed representatives, with distinct changes of height.
        for z in (-1, 1, n):
            Q = q+z*p**3
            while gcd(P, Q) != 1:
                Q += p**3
            u = terms(P, Q, n)
            T = primitive(u, n)
            assert T % p**2 == 0 and T % p**3
            assert pow(T//p**2, (p-1)//2, p) == p-1
            assert isqrt(T)**2 != T
            assert (u[n]//p**2) % p == b and (u[n]//layers(u)[n]) % p == old
            total += 1
    print(total, 'signed cases at every n from 31 to 250')
    # One coefficient across a block, using only the local constraints.
    for start in (31, 101):
        data = {}
        for n in range(start, start+25):
            p = next(j for j in count(1+8*n, 8*n) if j not in data and isprime(j))
            data[p] = (n, local(n, 1, p)[0])
        q = int(crt([p**3 for p in data], [e[1] for e in data.values()])[0])
        u = terms(1, q, start+24)
        for p, (n, _) in data.items():
            T = primitive(u, n)
            assert T % p**2 == 0 and pow(T//p**2, (p-1)//2, p) == p-1
        print('shared Q of', q.bit_length(), 'bits checked at', start, 'through', start+24)
    # A naturally occurring tiny recovered representative, with no CRT choice.
    P, Q, n, p = 3, 2, 364, 1093
    u = terms(P, Q, n)
    T = primitive(u, n)
    assert p > 8*max(P**2/4, abs(Q))**2 and u[n] % p**2 == 0
    assert all(i % p for i in u[1:n])
    assert T % p**2 == 0 and T//p**2 % p == 558
    assert pow(558, (p-1)//2, p) == p-1
    print('tiny representative passes the square lift and fails the next digit')


if __name__ == '__main__':
    verify()
