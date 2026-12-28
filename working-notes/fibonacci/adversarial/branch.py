from mpmath import mp
from fractions import Fraction
from math import gcd
mp.dps=42
# Canonical log eta, series summed directly, no modular transformations.
def eta(z):
    q=mp.exp(2*mp.pi*1j*z)
    t=q
    ans=mp.pi*1j*z/12
    while abs(t)>mp.mpf('1e-39'):
        ans+=mp.log(1-t)
        t*=q
    return ans
def ded(a,c):
    return Fraction(sum((2*r-c)*(2*(r*a%c)-c) for r in range(1,c)),4*c*c)
count=0
for a,b,c,d in [(271,20790,630,48331), (211,16590,1680,132091), (1,0,90,1),(-89,90,-90,91)]:
    if c<0:
        a,b,c,d=d,-b,-c,a
    for v in {1,3,5,15,45,c}:
        if c%v:continue
        for t in [1,2]:
            if b*v%t:continue
            h=c*t//v
            k=b*v//t
            assert a*d-k*h==1
            phi=Fraction(a+d,h)-12*ded(a,h)
            assert phi.denominator==1
            # Balance Im(z) and Im(Gz), using exact center -d/h.
            z=(mp.mpc(0,1)-d)/h
            w=(mp.mpc(0,1)+a)/h
            err=abs(eta(w)-eta(z)-mp.pi*1j*int(phi)/12)
            assert err<mp.mpf("1e-30"),err
            count+=1
print(count)
