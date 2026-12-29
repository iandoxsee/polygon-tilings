"""Exact algebra checks for sign-extension.md. Python 3 and SymPy."""
from sympy import symbols, cancel, primerange
from collections import Counter


def norm_identity():
    P, Q, xi = symbols("P Q xi")
    delta = P**2 - 4*Q
    for sign, r, l2 in [(-1, delta, Q/delta), (1, P**2, -Q/P**2)]:
        value = r*(1-l2*(xi-2))
        assert cancel(value - (P**2 - 2*Q + sign*Q*xi)) == 0


def product(p):
    # Coefficients of z^j lambda^k eta^l, reducing l modulo p.
    t = {(0,0,0):1}
    for i in range(p):
        g = Counter(t)
        for (j,k,l),v in t.items():
            g[j+1,k+1,(l+i)%p] += v
            g[j-1,k+1,(l-i)%p] -= v
        t = g
    # At every intermediate nonzero z exponent the polynomial in
    # eta vanishes at a primitive pth root, by equal coefficients.
    for j in range(-p+1,p):
        if j:
            for k in range(p+1):
                assert len({t[j,k,l] for l in range(p)}) == 1
    assert t[0,0,0] == 1
    assert t[p,p,0] == 1 and t[-p,p,0] == -1


if __name__ == "__main__":
    assert __debug__
    norm_identity()
    for p in primerange(3,32):
        product(p)
        print("checked p =", p)
