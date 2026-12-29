"""Direct check of the twelve certificates. Use Python 3 and SymPy."""
from math import gcd
from sympy import isprime, n_order
from audit_moving import check, insert

# m, odd-order multiplier, auxiliary prime, image of zeta
EXAMPLES = [
    (29, 16, 59, 4), (77, 23, 463, 266), (87, 16, 349, 16),
    (113, 16, 227, 4), (145, 16, 1451, 1024), (231, 100, 463, 9),
    (337, 128, 3371, 1024), (339, 16, 3391, 1402),
    (385, 221, 2311, 729), (435, 16, 1741, 16),
    (565, 16, 3391, 729), (693, 64, 4159, 729),
]


def direct(m, g, ell, z):
    assert isprime(ell) and (ell-1) % m == 0 and n_order(z, ell) == m
    d = int(n_order(g, m))
    assert d > 1 and d % 2 and g in {pow(2, i, m) for i in range(m)}
    U = [k for k in range(1, m//2+1) if gcd(k, m) == 1]

    def fold(j):
        return min(j % m, -j % m)

    def delta(f, x):
        return {j: f[j] ^ f[fold(x*j)] for j in U}

    def rank(f):
        rows = {}
        for k in U:
            insert(sum(f[fold(k*j)] << i for i, j in enumerate(U)), rows, True)
        return len(rows)

    s = g if g % 2 else g+m
    signs = {j: (s*j//m) % 2 for j in U}

    def bit(y):
        v = (pow(y, (1-s)//2, ell)*(1-pow(y, s, ell))*pow(1-y, -1, ell)) % ell
        assert v
        return int(pow(v, (ell-1)//2, ell) != 1)

    finite = {j: bit(pow(z, j, ell)) for j in U}
    target = len(U)//d*(d-1)
    arch = rank(delta(signs, g))
    aux = rank(delta(finite, g))
    assert 0 < arch < target == aux

    A = {pow(i, 1 << m.bit_length(), m) for i in range(1,m) if gcd(i,m)==1}
    T = [j for j in U if pow(j, 1 << m.bit_length(), m) == 1]
    assert len(A)*len(T) == len(U)
    c = {a: sum(signs[fold(a*t)] for t in T) % 2 for a in A}
    support = sorted(a for a in A if c[a] != c[a*pow(g,-1,m) % m])
    assert support
    return target, arch, aux, support


if __name__ == '__main__':
    assert __debug__
    assert sum(bool(check(m)) for m in range(3, 1001, 2)) == 466
    print('m, g, ell, z, target, signatures, finite, weight')
    for m, g, ell, z in EXAMPLES:
        assert not check(m)
        target, arch, aux, support = direct(m, g, ell, z)
        print(m, g, ell, z, target, arch, aux, len(support))
        if m == 29:
            print('  Support:', support)
