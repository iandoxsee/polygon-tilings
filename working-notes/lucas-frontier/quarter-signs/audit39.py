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
    beta, lam, kappa = 9, 5, 10
    g, t, mask, hub, digit = 16, 31, 84, 96, 97
    assert kappa >= beta+1
    assert hub >= mask+kappa+2 and mask+g >= hub+4
    assert t >= g+beta+lam+1
    assert mask-2*t >= g+6
    assert digit >= hub+1
    assert digit == 4*kappa + 2*beta + 2*lam + 29
    # Double-log certificate. For N=2^(1443*b^100), ln ln N differs
    # from 100*s^97 by less than ln(1443 ln 2) + 100 ln 2.
    l2, u2 = ln(2)
    assert 1443*l2 > 1 and ln(1443*u2)[1] + 100*u2 < 77
    # For D = number of decimal digits, log10 D differs from
    # ln ln N / ln 10 by less than one (1 < ln 10 < 3, D >= 2).
    assert 10**971 < F(10**972)/log10hi - 1
    assert (10**972+77)/log10lo + 1 < 5*10**971
    # Radius comparison at the maximum packet dimension. With beta = S^-8
    # the left coefficient would be 1/S + 4 instead of 5/S.
    S = 10**10
    assert F(5, S) < 1 < 4 + F(1, S)
    assert 3-F(S**70,2)+1002*S**53+S**69+S**21 <= -S**69
    assert F(10**1032,log10hi) - 1 > 10**1031
    assert (10**1032+77)/log10lo + 1 < 5*10**1031
    print("Signed packing, variance, radical, radius, cost and scale budgets passed.")
    print("Digits of the digit count: 1032 before, 972 now.")


def spectral():
    """Audit *numerical implications* of the separate, unformalized spectral argument."""
    from math import prod, gcd
    p = [q for q in range(2, 128) if all(q % j for j in range(2, q))]
    lo, hi = ln(10)
    assert 36 < 16*lo < 16*hi < 37
    assert prod(p[:9]) == 223092870 < 10**16 // 10**7
    assert prod(p[10:15]) > 10**7
    assert sum(F(1,q) for q in p[9:14]) < F(142,1000)
    assert ln(prod(p[:30]))[0] > 100
    assert prod(F(q,q-1) for q in p[:30]) < 9
    assert ln(10**7)[1] < 17
    assert F(83,100)/ln(4)[1] > F(58,100)
    assert ln(58)[0]>4 and (1+F(17,4))/58 < F(142,1000)
    # Baker-Wuestholz constant and the two archimedean cases
    C = 18*6*8*64**4*ln(8)[1]*5*F('1.58')
    assert C*(1+ln(2)[1]/36) + 1 < 250000000000
    assert 2*9*250000000000*37 < F('.017')*10**16
    assert 4*101*100*250000000000 < F('.017')*10**43
    assert 43*hi < 100
    # Rotation: in the cyclic group of order 144, at most 24 roots
    # in the ground field, hence at most two cosets of mu_12.
    for d in range(1,145):
        if 144%d or d%12: continue
        if sum(gcd(j,d)==1 for j in range(d))<=8:
            assert d <= 24
    # Spectral constants at b = sqrt(3)
    assert F(7)**2 < 3*F('4.05')**2
    assert 4 < 3*(2-F('.845'))**2
    assert ln(41472)[1] < 11 and ln(144)[1]<5
    assert 16+2*ln(2)[1]+ln(8)[1]/2 < 19
    assert ln(8)[1]+ln(12)[1]<6
    assert F('4.05')/F('.845') < F('4.8')
    assert (1500*3/F(36)+140*3+300/F(36))/100000 < F('.006')
    assert F(1,6)-F('.142')-F('.017')-F('.006') > F('.001')
    print("Draft only: spectral arithmetic and final positive margin passed.")


def stress():
    """Falsification checks for the draft. Do not assume spectral inequalities."""
    from math import gcd
    # Enumerate abstract cyclic orders for every squarefree split m and all
    # possible old ranks, without requiring the primes to split over Q.
    checked = old = 0
    for r in range(1, 801):
        for k in range(1, 601):
            m = r // gcd(r,k)
            if any(m % (i*i) == 0 for i in range(2, 29)):
                continue
            n = m*k
            checked += 1
            assert n % r == 0
            if r < n:
                old += 1
                assert gcd(n//r, m) == 1
                q = next(i for i in range(2, n//r + 1) if (n//r) % i == 0)
                assert k % q == 0
                assert (k//q - k*pow(q,-1,m)) % r == 0
    print("Cyclic order tests:", checked, "including", old, "old ranks.")
    # Check the small-prime LTE allowance by an independent recurrence.
    # For p not dividing Q, product over the two conjugate factors is
    # (a^n-1)(a^-n-1) = 2 - V_(2n)/Q^n. Compare its integer numerator.
    def vp(x,p):
        assert x
        i = 0
        while x%p == 0:
            x //= p
            i += 1
        return i
    cases = 0
    for P in range(1,15):
        for Q in range(-14,15):
            D = P*P-4*Q
            if not Q or not D or gcd(P,Q)>1:
                continue
            v0,v1 = 2,P
            f=[0]
            for j in range(1,145):
                v0,v1=P*v1-Q*v0,(P*P-Q)*v1-P*Q*v0
                f.append(2*Q**j-v0)
            if not all(f[1:]):
                continue
            for p in [q for q in range(2,abs(6*D)+1) if (6*D)%q==0 and Q%q and
                      all(q%i for i in range(2,q))]:
                cap = vp(f[24],p)
                for j in range(1,145):
                    assert vp(f[j],p) <= cap + 2*vp(j,p)
                    cases += 1
    print("Small or discriminant prime norm tests:", cases)



if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are checked.")
    audit()
    spectral()
    stress()
