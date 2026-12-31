"""Audit column-derivative.md. Python 3.9+ beside audit_outside.py. No packages."""
from math import gcd
from audit_outside import check

Z = [1]
for _ in range(6):
    a = Z[-1] * 2
    Z.append(a ^ 11 if a >= 8 else a)
assert len(set(Z)) == 7


def mul(a, b):
    return Z[(Z.index(a) + Z.index(b)) % 7] if a and b else 0


def audit(b, generator, exp2, exp5):
    d = 49*b
    l = {pow(3, j, 49): j for j in range(42)}
    r = {pow(generator, j, b): j for j in range(b-1)}
    assert len(l) == 42 and len(r) == b-1

    def weight(x):
        return Z[3 * (l[x % 49] + r[x % b]) % 7]

    assert weight(-1) == 1 and weight(2) == Z[exp2] and weight(5) == Z[exp5]
    assert weight(1 + d//7) != 1  # wild conductor at 7
    assert weight(1 + 49 * ((generator-1)*pow(49, -1, b) % b)) != 1

    def tau(x):
        return (r[x % b] + (l[x % 49] if b == 43 else 0)) % 2

    assert not tau(-1)

    def trace(R, x):
        # Trace of zeta_d/eta_{dR,x} using the parity of each Ramanujan sum.
        out = 0
        for k in range((d*R-1)//2):
            y = R + (4*k+3)*x
            if y % 7 == 0 and y % 49 and y % b and gcd(y, R) == 1:
                out ^= 1
        return out

    s = [0, 0]
    base = full = twice = 0
    for x in range(1, d//2+1):
        if gcd(x, d) > 1:
            continue
        if 4*x > d:
            s[tau(x)] ^= weight(x)
        if trace(1, x):
            base ^= weight(x)
        v = x + d * ((1-x)*pow(d, -1, 5) % 5)
        if trace(5, v):
            full ^= weight(x)
        if trace(5, 2*v):
            twice ^= weight(x)
    assert s == [1, 1] and base
    assert full == mul(base, 1 ^ weight(5))
    assert twice == mul(full, Z[-exp2]) and full and twice and full ^ twice

    # Weighted columns for Q=20 in both index parities.
    f = d*5
    cols = [[0, 0], [0, 0]]
    for x in range(1, f):
        if gcd(x, f) > 1:
            continue
        if (x + (f+8*x)//(4*f) - (f+4*x)//(4*f)) % 2:
            for delta in (0, 1):
                bit = int(x % 5 in (2, 3)) ^ (delta * (l[x % 49] % 2))
                cols[delta][bit] ^= weight(x)
    assert all(x == y for x, y in cols)
    print('d, eta columns, T0, U columns, readings', d, s, base, cols, [full ^ twice, twice])
    for P in (1, 3, 7, 9, 11, 13):
        for m in (1, 3, 5):
            for j in (1, 2):
                check(P, 20, j*d*m)
    print('36 recurrence checks')


if __name__ == '__main__':
    audit(29, 2, 4, 6)
    audit(43, 3, 5, 1)
