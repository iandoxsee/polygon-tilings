from fractions import Fraction as F
from sympy import primerange
data=[(1,6,19000000),(12,1,3200000),(15,2,2600000),(20,3,3900000),(21,2,3500000),(28,3,6100000)]
for a,d,stop in data:
    B=F(16**4*32*d)/F(314,100)**2
    lower=1
    best=0
    for p in primerange(2,200):
        if a*d%p==0:continue
        if lower>B and p>7:break
        best=max(best,B)
        B*=F(p,p-1)**4
        lower*=p
    assert lower>B and best<=stop and (16**4*32*d)<stop*(314/100)**2
    print(a,d,best.numerator//best.denominator+1,stop)
