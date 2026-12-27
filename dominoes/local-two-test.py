"""Check rational squared weights without square-class arguments."""
from fractions import Fraction
from sympy import isprime
def check(n,y):
    h=(n-1)//2
    for t in range(1,25000):
        p=2*n*t+1
        if y.denominator%p==0 or not isprime(p):continue
        Y=y.numerator*pow(y.denominator,-1,p)%p
        for b in range(2,p):
            z=pow(b,2*t,p)
            if all(pow(z,j,p)!=1 for j in range(1,n)):break
        assert pow(z,n,p)==1
        B={1}
        for j in range(1,h+1):
            u=(2+pow(z,j,p)+pow(z,-j,p))%p
            C=(2+Y*u)%p
            # The two branches of Z^2-CZ+1 are reciprocal.
            d=(C*C-4)%p
            if not d or pow(d,p//2,p)!=1:break
            from sympy import sqrt_mod
            R=(C+int(sqrt_mod(d,p)))*((p+1)//2)%p
            assert (R*R-C*R+1)%p==0
            B|={v*R%p for v in B}
            if len(B)<2**j:break
        if len(B)==2**h:return p
    raise ArithmeticError((n,y))
for y in map(Fraction,['4','4/9','12','20/3','36','28/5']):
    print(y,max(check(n,y) for n in range(3,18)))
