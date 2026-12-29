"""Exact top-layer certificate at odd prime powers, using SymPy."""
from math import isqrt
from sympy import primerange, primitive_root
from binary import poly_gcd
from odd import signs
from cross import witness


def check(limit):
    tests = good = largest = examples = 0
    failures = []
    for p in primerange(3, isqrt(limit)+1):
        f = p*p
        while f <= limit:
            n = (f-f//p)//2
            g = int(primitive_root(f))
            g += f if g%2 == 0 else 0
            E = signs(f, g, n, False)
            quotient, rem = divmod((1<<n)-1, (1<<(n//p))-1)
            # The integer quotient has ones spaced n/p apart and no carries.
            assert not rem and quotient.bit_count()==p
            deficit = poly_gcd(E, quotient).bit_length()-1
            tests += 1
            largest = max(largest, f)
            if deficit:
                failures.append((p, f, deficit))
            elif pow(2, p-1, f) != 1:
                good += 1
                if f < 100000:
                    # A squarefree coefficient chosen to satisfy the local tests.
                    for r in (3, 5, 7):
                        if r != p and pow(r,p-1,f)!=1:
                            witness(8, r, f)
                            examples += 1
            f *= p
    print("limit",limit,"prime powers tested",tests,"largest",largest)
    print("nonzero relative deficiency (p,f,deficit)",failures)
    print("also meeting the sufficient test at 2",good)
    print("direct Lucas checks",examples)


if __name__ == "__main__":
    check(250000)
