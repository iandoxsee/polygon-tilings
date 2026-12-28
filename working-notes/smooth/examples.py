"""Reproduce the boundary calculations in section 5 using only rational arithmetic."""
from fractions import Fraction as F
from math import gcd
assert __debug__

def double_x(a,b,c,x,y):
    """Curve y^2 = x^3 + a x^2 + b x + c."""
    assert y**2 == x**3+a*x*x+b*x+c
    return F(3*x*x+2*a*x+b,2*y)**2-a-2*x

def factor(n,R,Q):
    # Compute the Lehmer terms with the factor alpha+beta removed at even indices.
    # U_{k+2}=P U_{k+1}-Q U_k, and P^2=R.
    values={1:1,2:1}
    atom={}
    for i in range(3,n+1):
        values[i]=(1 if i%2==0 else R)*values[i-1]-Q*values[i-2]
        f=values[i]
        for d in atom:
            if i%d==0:
                f,rem=divmod(f,atom[d])
                assert rem==0
        atom[i]=f
    return atom[n]

def phi(n):
    return sum(gcd(n,i)==1 for i in range(1,n+1))

# A prime factor p satisfies p<=9 when phi is at most 8.
indices=[2**a*3**b*5**c*7**d for a in range(5) for b in range(3)
         for c in range(2) for d in range(2)]
for m,last in [(4,12),(6,18),(8,30)]:
    assert max(n for n in indices if phi(n)<=m)==last

assert double_x(24,36,0,150,1980)==F(312,55)**2
assert double_x(0,-9,9,15,57)==F(1491,361)
assert double_x(-1,-13,22,11,33).denominator%11==0
for z in range(1,20):
    assert factor(12,z*z,-1)==z**4+4*z*z+1
    X=3+3*z
    assert 9*factor(18,1,-z)==X**3-9*X+9
    assert factor(30,4*z,-1)==256*z**4+448*z**3+224*z**2+32*z+1

# In the quadratic ring y^2 = F(a), express a pair (r,s) as r+s*y.
for a in range(1,16):
    f=factor(30,4*a,-1)
    def mul(p,q):
        (r,s),(t,u)=p,q
        return (r*t+f*s*u,r*u+s*t)
    def add(*v):
        return tuple(map(sum,zip(*v)))
    def scale(k,v):
        return tuple(k*i for i in v)
    h=F(1+16*a,a*a),F(1,a*a)
    X=add((5,0),scale(F(1,8),h))
    Y=scale(F(1,32),add(scale(a,mul(h,h)),(-256*a-224,0),scale(-16,h)))
    xx=mul(X,X)
    assert mul(Y,Y)==add(mul(xx,X),scale(-1,xx),scale(-13,X),(22,0))
    if a==1:
        assert f==31**2 and [r+31*s for r,s in (X,Y)]==[11,33]
print("Totient boundaries, point doubles and three curve substitutions checked.")
