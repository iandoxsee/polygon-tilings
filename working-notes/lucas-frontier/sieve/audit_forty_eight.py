"""Check the shared-coordinate identity, ranks' local obstruction, and samples.
Python standard library. These arithmetic checks do not replace the proof.
"""
from fractions import Fraction
from math import gcd, isqrt


def add(a, P, Q):
    if P is None or Q is None:
        return P or Q
    x, y = P
    u, v = Q
    if x == u and y == -v:
        return None
    if x == u:
        slope = Fraction(3*x*x + 2*a*x - 24, 2*y)
    else:
        slope = Fraction(y-v, x-u)
    w = slope**2 - a - x - u
    z = slope*(x-w)-y
    assert z*z == (w+a)*(w*w-24)
    return w, z


def v3(n):
    assert n
    e = 0
    while n % 3 == 0:
        e += 1
        n //= 3
    return e


def test(a, G, degree, coordinate, answer):
    x, y = G
    assert y*y == (x+a)*(x*x-24)
    R = G
    while degree > 1:
        assert degree % 2 == 0
        R = add(a, R, R)
        degree //= 2
    assert R[0] == coordinate
    e = v3(isqrt(coordinate.denominator))
    print("Curve with a =", a, "x =", coordinate, "e =", e, "test =", answer)
    P = None
    for n in range(1, 31):
        P = add(a, P, R)
        u, d = P[0].as_integer_ratio()
        v = isqrt(d)
        assert v*v == d and v % 6 == 0 and v3(v) == e + v3(n)
        assert ((u*u-1) % (3**(2*v3(v))) == 0) == answer


for s in range(1, 40, 2):
    for t in range(1, 40):
        if gcd(s,t) > 1:
            continue
        B = s*t
        D = s**4 + 4*t**4
        C = abs(s**4 - 4*t**4)
        assert D*D - C*C == 16*B**4
        assert gcd(B,D) == 1
        for sign in [1,-1]:
            assert D + sign*4*B**2 == (s*s + sign*2*t*t)**2
for u in range(16):
    for v in range(16):
        if (u%2 or v%2):
            for sign in [1,-1]:
                assert (2*u**4 + sign*8*u*u*v*v - 4*v**4) % 16 not in {0,1,4,9}
test(4, (5,3), 2, Fraction(7777,6**2), True)
test(-4, (-4,8), 4, Fraction(91528321,3420**2), False)
