"""Check the mixed divisor restriction from the original Ramanujan tests at all simple projections."""
from math import gcd, prod
from check_linear import factor, trace, same


def accepted(n, d, e):
    g = trace(n*d, e)
    return same(g(k+d*j) for k in range(0 if e == 1 else 1, e, 2)
                for j in range(n) if gcd(j, n) == 1)


def divisor_ok(d, q, power, e, m):
    t = (q-1) & (1-q)
    primes = [p for p in factor(m) if pow(p, t, power) != 1]
    for v in range(3, d+1, 2):
        if d % v:
            continue
        for s in (1, -1):
            if (v-s) % (power*e) == 0 and all(
                    pow(s*v, (p-1)//((p-1) & (1-p)), p) == 1 for p in primes):
                return True
    return False


def run():
    if not __debug__:
        raise RuntimeError("enable assertions")
    tests = hits = 0
    for q in (3, 5, 7, 11, 19):
        for power in (q*q, q**3) if q < 7 else (q*q,):
            for m in (3, 5, 7, 11, 17, 15, 21, 35, 85):
                if m % q == 0:
                    continue
                levels = [power*v for v in range(1, m+1) if m % v == 0]
                for e in (1, 2, 4, 8):
                    for d in range(3, 401, 2):
                        if gcd(power*m, d) != 1 or prod(factor(d)) != d:
                            continue
                        tests += 1
                        if not all(accepted(n, d, e) for n in levels):
                            continue
                        hits += 1
                        assert divisor_ok(d, q, power, e, m), (power, m, d, e)
    print("Mixed tests and passing inputs satisfying the divisor restriction", tests, hits)


if __name__ == "__main__":
    run()
