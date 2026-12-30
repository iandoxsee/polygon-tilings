"""Rigorous upper list at u=3 for the draft. Python 3.10+, no dependencies.
This checks only inequalities on coefficients, not the height argument."""
from fractions import Fraction as F
from math import gcd, isqrt

def log_interval(x):
    """Bound ln x for rational 1 <= x <= 2 by the positive atanh series."""
    assert 1 <= x <= 2
    z = (x - 1)/(x + 1)
    total = sum(2*z**j/j for j in range(1, 32, 2))
    return total, total + 2*z**33/(33*(1-z*z))

D, E = log_interval(F(2))

def binary(x):
    exponent = 0
    while x >= 2:
        exponent += 1
        x /= 2
    low, high = log_interval(x)
    return exponent + low/E, exponent + high/D

def candidates():
    for Q in range(-10, 11):
        if Q == 0 or Q % 4 == 2:
            continue
        l,L = binary(F(abs(Q)))
        for P in range(1, 128):
            disc = P*P-4*Q
            if disc <= 0 or gcd(P,Q)!=1 or (P*Q)%2:
                continue
            # Irrational or integral real root, bounds valid in both cases.
            den = 10**12
            r = isqrt(disc*den**2)
            w = binary((P+F(r,den))/2)[0]
            W = binary((P+F(r+1,den))/2)[1]
            assert w > F(1,2)
            if l*l > 2*W-F(1,4) or max(0,w-L)**2 > W-F(1,4):
                continue
            assert L*L < 2*w-F(1,4) and max(0,W-l)**2 < w-F(1,4)
            if isqrt(disc)**2 == disc:
                # For the integral pairs left, the two unsplit gaps are 1/2.
                root=(P+isqrt(disc))//2
                assert root==3 and abs(Q)==3
                continue
            yield P,Q

if __name__=='__main__':
    result=list(candidates())
    print('remaining normalized pairs:', len(result))
    for q in sorted({q for p,q in result}):
        print('Q =', q, ' |P| =', *[p for p,Q in result if Q==q])
    assert len(result)==54
