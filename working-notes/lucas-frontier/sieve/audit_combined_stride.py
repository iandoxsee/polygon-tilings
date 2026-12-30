"""Combine orbit membership with the depth-three criterion.
Ian Doxsee used Astra 6.3 extensively.
"""

from verify_edge_support import verify
from audit_square_orbits import orbit, fold
from audit_edge_support import test, sign, wedge, order
from sympy import factorint, divisors
from math import gcd
from multiprocessing import Pool


def check(n):
    ps = factorint(n)
    r = order(2, n)
    a = sign(n, r)
    b = a if wedge(n, ps) else gcd(8 * a, r)
    x = [int(bool(test(n, ps, t, b))) for t in range(3)]
    if b == 1 or sum(x) == 3:
        return x, x
    J = orbit(n, 6)
    h = gcd(b, *[j for j in divisors(r) if fold(pow(2, j, n), n) in J])
    verify(n, ps, (h,))
    y = [v or int(bool(test(n, ps, t, h))) for t, v in enumerate(x)]
    if x != y:
        print(n, r, b, h, x, y, flush=True)
    return x, y


if __name__ == "__main__":
    S = [
        n
        for n in range(35, 1201, 2)
        if n % 3 and len(factorint(n)) >= 2 and max(factorint(n).values()) == 1
    ]
    with Pool(3) as p:
        Z = p.map(check, S)
    counts = [list(map(sum, zip(*x))) for x in zip(*Z)]
    print(counts)
    assert counts == [[130, 132, 88], [144, 146, 112]]
