"""Check actual rank tests for mixed odd conductors. Requires SymPy."""
from sympy import n_order
from sympy import factorint, totient
from audit_moving import data, insert, full


def vp(x, p):
    a = 0
    while x % p == 0:
        a += 1
        x //= p
    return a


def base_three(a, t):
    v = int(totient(t))
    v //= v & -v
    w = 1 + vp(int(n_order(2, v)), 3) if v > 1 else 1
    return a >= 2*w and 3**(a-2*w) >= t


def check(m, p, a, t):
    z = 1 + m//p
    assert z % t == 1 % t and pow(z, p, m) == 1
    A, ix, rows = data(m)
    ok = insert(1 ^ (1 << ix[z]), rows)
    if m <= 500:
        target, actual = full(m, (z,))
        assert (target == actual) == ok
    if p == 3 and base_three(a, t):
        assert ok, (p, a, t)
    return ok


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    count = good = simpler = 0
    misses = []
    for m in range(9, 1600, 2):
        for p, a in factorint(m).items():
            if a < 2 or m == p**a:
                continue
            t = m//(p**a)
            count += 1
            if check(m, p, a, t):
                good += 1
            else:
                misses.append((p, a, t))
            if p == 3 and base_three(a, t):
                simpler += 1
    print('mixed layers, full, covered by the direct p=3 bound:', count, good, simpler)
    print('first failures (p,a,t):', misses[:8])
