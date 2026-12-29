"""Direct test of 12p below the range of the residue proof. Requires SymPy."""
from math import gcd
from sympy import cyclotomic_poly, jacobi_symbol


def direct(p):
    n = 12*p
    R = int(cyclotomic_poly(n, 2))
    # The old bit vanishes for r = 1 mod 24. No sign assumptions needed.
    remaining = set(range(n//2))
    for r in range(25,2*n,24):
        if gcd(r,n) != 1:
            continue
        bit = int(jacobi_symbol(pow(2,(1-r)//2,R)*(2**r-1),R) == -1)
        if bit:
            remaining.discard(0)
        for k in range(1,n//2):
            if gcd(k,n)==1:
                bit ^= (r*k//n)%2
            if bit:
                remaining.discard(k)
    print(n,"surviving cutoffs",sorted(remaining))
    assert not remaining


if __name__ == "__main__":
    for p in (29,31,37):
        direct(p)
