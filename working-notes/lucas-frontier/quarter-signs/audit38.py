"""Independent rational checks of scale choices and the decimal comparison."""
from fractions import Fraction as F


def series(x, n=20):
    """Bounds on ln x for 1 <= x <= 2 by the atanh series with geometric tail."""
    assert 1 <= x <= 2
    u = F(x-1, x+1)
    z = sum(2*u**(2*j+1)/(2*j+1) for j in range(n))
    return z, z + 2*u**(2*n+1)/((2*n+1)*(1-u*u))


def ln(x):
    assert x >= 1
    x = F(x)
    e = 0
    while x >= 2:
        x /= 2
        e += 1
    return tuple(a + e*b for a, b in zip(series(x), series(2)))


def audit():
    # Signed packing after paying one unit for rounding each positive mark.
    a, b, center, slack = map(F, ("0.997", "1.499", "0.74", "0.745"))
    assert a-slack-F(1, 10000) >= F(1, 4)
    assert b-a-F(1, 10000) >= F(1, 2)
    assert center + F(1, 10000) <= slack
    assert 1000*(1-a) >= 1 and 1000*(F(3, 2)-b) >= 1
    assert 1000*6 == 6000
    # Bound on the winning weighted count.
    eps = F(1, 26)
    log10lo, log10hi = ln(10)
    threshold, offset = F(".93"), F("1.28")
    assert eps*(10*log10lo+offset) >= threshold
    assert threshold-eps*offset >= F(".88")
    assert offset/(2*F(".88")) < center
    assert sum(F(1, i*i) for i in range(1, 6)) + F(1, 5) <= F(5, 3)
    assert 3*F(5, 3)/(4*threshold**2) < 2*center
    # Loss in the test for a repeated primitive divisor.
    assert 12/eps >= 300
    assert F(3, 1000) + F(1, 10**6) <= F(".015")
    radical = F(".982") - 6*F("2.015")*eps
    assert radical == F(".517")
    assert (1+F(".02")+F(3,300))/2 < radical
    # The constraints with one spare power for each coefficient.
    beta, lam, kappa = 10, 5, 11
    g, t, mask, hub, digit = 17, 33, 89, 102, 103
    assert kappa >= beta+1
    assert hub >= mask+kappa+2 and mask+g >= hub+4
    assert t >= g+beta+lam+1
    assert mask-2*t >= g+6
    assert digit >= hub+1
    assert digit == 4*kappa + 2*beta + 2*lam + 29
    # Double-log certificate. For N=2^(1443*b^100), ln ln N differs
    # from 100*s^103 by less than ln(1443 ln 2) + 100 ln 2.
    l2, u2 = ln(2)
    assert 1443*l2 > 1 and ln(1443*u2)[1] + 100*u2 < 77
    # For D = number of decimal digits, log10 D differs from
    # ln ln N / ln 10 by less than one (1 < ln 10 < 3, D >= 2).
    assert 10**1031 < F(10**1032)/log10hi - 1
    assert (10**1032+77)/log10lo + 1 < 5*10**1031
    # Previous cutoff, s=ceil(exp(320)). See scale38.md for the envelope.
    assert 29881*log10hi < 68800+ln(99/log10hi)[0]
    assert 68800+ln(101/log10lo)[1] < 29882*log10lo
    print("Signed packing, variance, radical and exponent budgets passed.")
    print("Digits of the digit count: 29882 before, 1032 now.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are checked.")
    audit()
