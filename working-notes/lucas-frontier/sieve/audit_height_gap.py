"""Diagnostic arithmetic for height-gap.md. No claim about proving the inequality by sampling."""
from fractions import Fraction as R
from math import ceil, floor


def check(d,t):
    r=ceil(4*d/t)
    s=floor((2-t)*r)
    k=ceil(18*r/t)
    assert r>=8 and 2*(2*r+2)+1 <= 2**r
    assert (2*r+2-s)*k > 8*r*s
    assert k<=19*r/t
    assert s*(R(1,2)+t)-r-R(d,2)>=t*r/2
    assert 2*s+25*r/t<=28*r/t
    # Upper bound log2(r+1) by r in the archimedean and polynomial estimates.
    assert 2+r+k+d+2*s<=25*r/t
    assert 1+d+2*r+2*k<=40*r/t
    assert 40*r/t<=180*d/t**2


if __name__=='__main__':
    for d in range(1,101):
        for i in range(1,101):
            check(d,R(i,200))
    print('10000 parameter checks')
    # a=2^12001*3^3000, b=5^4500. W lies strictly between these bounds.
    lo,hi=12001+3000*R(3,2),12001+3000*R(8,5)
    assert 2**3 < 3**2 and 3**5 < 2**8
    assert (12001-hi/2)**2>700*hi
    assert hi/4<12001<3*lo/4
    assert hi/4<4500*2 and 4500*R(5,2)<3*lo/4 and 5**2<2**5
    print('both weight splits and height gap checked')
