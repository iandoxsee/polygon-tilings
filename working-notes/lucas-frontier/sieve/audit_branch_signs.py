"""Finite checks for branch-signs.md. Run with Python 3 and assertions enabled."""
from itertools import product
from math import comb, gcd, isqrt


def factor(n):
    out = {}
    q = 2
    while q*q <= n:
        if n % q == 0:
            out[q] = 1
            while n % q == 0:
                n //= q
                out[q] *= q
        q += 1
    if n > 1:
        out[n] = n
    return out


def assignments(a, b, s, rho, p):
    h = (p-1)//2
    A, B = a**s, rho*b**s
    Z, M = A+B, A*B
    eps = 1 if M % 2 and h % 2 else 2
    F = factor(abs(a*b))
    for bits in product([False, True], repeat=len(F)):
        d0 = 1
        for q, x in zip(F, bits):
            if x:
                d0 *= F[q]
        d = d0**s
        for q in F:
            m = d if d % q else M//d
            if q == 2:
                if m*Z**h % 8 != 1:
                    break
            elif pow((2//eps)*m*Z**h, (q-1)//2, q) != 1:
                break
        else:
            yield d0


def truncation(a, b, s, rho, p):
    # Compute the local square root modulo a^(s(h+1)) without assuming
    # there is a global square. Use a direct binomial convolution.
    h = (p-1)//2
    A, B = a**s, rho*b**s
    C = (A**p-B**p)//(A-B)
    u = (A**(h+1)-B**(h+1))//(A-B)
    v = (A**h-B**h)//(A-B)
    assert C == u*u-A*B*v*v and gcd(u,v) == 1
    R = sum(comb(2*i,i)*A**i*B**(h-i)*4**(h-i) for i in range(h+1))
    assert R*R < C*16**h
    for q, Q in factor(a).items():
        mod = Q**(s*(h+1))
        w = B**h
        # Lift one digit at a time by Newton's formula.
        err = w*w-C
        assert err % Q**s == 0
        power = Q**s
        if q == 2:
            power //= 4
        while power < mod:
            half = 2 if q == 2 else 1
            w = (w - (err//half)*pow(2*w//half, -1, power*power)) % (power*power)
            err = w*w-C
            power = power*power//half
            assert err % power == 0
        assert (2*(4**h*w-R)) % mod == 0
    return C


def check():
    for h, p in enumerate([5, 3]):
        assert sorted(assignments(21,20,p,1,p)) == [[1,4,105,420],[5,20,21,84]][h]
        assert sorted(assignments(21,20,p,-1,p)) == [[1],[21]][h]
    tested = retained = filtered = 0
    for a in range(3,55):
        for b in range(1,a):
            if gcd(a,b)!=1 or a*b % 4 == 2:
                continue
            for p, rho, mul in product([3,5,7,11,13], (1,-1), (1,2)):
                s = mul*p
                C = truncation(a,b,s,rho,p)
                D = list(assignments(a,b,s,rho,p))
                tested += 1
                if all(gcd(a,d) in (1,a) for d in D):
                    retained += 1
                    assert isqrt(C)**2 != C
                    A, B = a**s, rho*b**s
                    if (A-B) % p or A*B % 4 in (0,3):
                        filtered += 1
                        while C % p == 0:
                            C //= p
                        assert isqrt(C)**2 != C
    print('Truncations', tested, 'nonsquare tests', retained, 'off-index checks', filtered)


if __name__ == '__main__':
    assert __debug__
    check()
