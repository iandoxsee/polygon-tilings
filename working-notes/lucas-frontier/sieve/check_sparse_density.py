from decimal import Decimal as D,getcontext
from math import isqrt,gcd
from fractions import Fraction as F
getcontext().prec=80
def eval_pairs():
    for p in range(1,128):
      for q in range(-10,11):
        disc=p*p-4*q
        if not q or q%4==2 or p*q%2 or disc<=0 or gcd(p,q)>1:continue
        W=((p+D(disc).sqrt())/2).ln()/D(2).ln()
        L=D(abs(q)).ln()/D(2).ln()
        r=L/(2*W)
        first=2*W*(1-(1-r*r).sqrt())
        second=2*W*(1-(1-max(D(0),1-2*r)**2).sqrt())
        if first>D('.5') or second>1:continue
        if isqrt(disc)**2==disc:
            assert abs(q)==3 and W*2>1
            continue
        assert abs(q) in [3,4,5,7,8,9]
        yield first,p,q
A=(2,3,4,5,7,10,12)
E=sorted({F(i,a) for a in A for i in range(a+1)})
assert sum(y-x for x,y in zip(E,E[1:]) if sum(int((x+y)*a/2) for a in A)%2)==F(2,15)
pairs=sorted(eval_pairs())
print(D(52)/225,len(pairs))
for x,p,q in pairs[:7]:print(x,p,q)
print(sum(x<=D(52)/225 for x,p,q in pairs))
