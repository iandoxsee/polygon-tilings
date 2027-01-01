"""Independent checks of the orbit and absolute-symbol arguments."""
from math import gcd, prod
from check_linear import factor, trace

if not __debug__:
    raise RuntimeError("enable assertions")


def orbit_checks():
    primes = [p for p in range(7, 512, 4)
              if factor(p) == (p,) and len(factor((p-1)//2)) == 1]
    count = 0
    for p in primes:
        # The norm on the orbit from 1 at p², evaluated by CRT directly.
        n = p*p
        for e in (1, 2, 4, 8, 16):
            inv = pow(n, -1, 2*e)

            def h(y):
                return sum((y+n*((r-y)*inv % (2*e)))//(e*n)
                           for r in range(1, max(e, 2), 2)) % 2

            word = [h(1+j*p) for j in range(p)]
            observed = set()
            for s in range(2, p, 2):
                d = sum(x != word[(j+s) % p] for j, x in enumerate(word))
                assert d == (s if e == 1 else s//2 if s % 4 == 0 else p-s//2)
                assert d not in observed
                observed.add(d)
                count += 1
    print("Orbit primes, cyclic distances", len(primes), count)


def signed_product(m, j, e):
    # Sign parity and exponent of 2 in the product over inverse pairs.
    reps = [i for i in range(1, (m+1)//2) if gcd(i, m) == 1]
    angles = [i*j*(e//2) % m for i in reps]
    return sum(m < 4*a < 3*m for a in angles) % 2, angles.count(0)


def norm_checks():
    count = 0
    for d in (15, 21, 33, 35, 39, 65, 77, 105, 165):
        for n in (3, 5, 7, 11, 13, 15, 21, 33, 35, 55, 77):
            if gcd(n, d) > 1:
                continue
            for r in (1,) + factor(n*d):
                m = n*d//r
                for e in (4, 8, 16):
                    a, b = signed_product(m, d, e)
                    for h in range(1, n+1):
                        if n % h:
                            continue
                        x, y = signed_product(m, h, e)
                        assert a == x and (b-y) % 2 == 0
                        count += 1
    print("Absolute norm cases including removed primes", count)


def divisor_checks():
    count = 0
    for n in range(3, 71, 2):
        if prod(factor(n)) != n:
            continue
        for d in range(15, 111, 2):
            if gcd(n, d) > 1 or len(factor(d)) < 2 or prod(factor(d)) != d:
                continue
            for e in (2, 4, 8, 16):
                H = e*n
                if H <= d+1:
                    continue
                # Unlike check_linear.trace, retain the inversion constant.
                def G(m, E):
                    f = trace(m, E)
                    bit = prod(p-1 for p in factor(m))//2 % 2
                    return lambda j: f(j) ^ bit

                g = G(d, H)
                assert g(d-2) ^ g(H-d-2)
                # Direct divisor-level trace, including h=n, must detect.
                hit = False
                for u in range(1, n+1):
                    if n % u == 0:
                        f = G(u*d, e)
                        hit = any(f(k+d*j) for k in range(1, e, 2)
                                  for j in range(u) if gcd(j, u) == 1)
                        if hit:
                            break
                assert hit, (d, n, H)
                count += 1
    print("Squarefree odd parts above the linear bound", count)


if __name__ == "__main__":
    orbit_checks()
    norm_checks()
    divisor_checks()
