from fractions import Fraction as F
from math import gcd
from functools import lru_cache
from sympy import divisors,mobius
def A(a,v):return F(a%v,v)-F(1,2) if a%v else F(0)
@lru_cache(None)
def D(v,c,e):return v*sum(A(c*i,v)*A(e*i,v) for i in range(v))
def T(m,c,e):return sum(int(mobius(m//v))*D(v,c,e) for v in divisors(m))
def U(m,c,e):return (D(m,c,e)-D(m,c,2*e))/2
def I(m,c,e):return (T(m,c,e)-T(m,c,2*e))/2
def B(m,c,e):return sum(int(mobius(m//v))*(m//v)*U(v,c,e) for v in divisors(m))
def val(f):
 if f==0:return 99
 return (f.numerator&-f.numerator).bit_length()-(f.denominator&-f.denominator).bit_length()
if __name__=='__main__':
 for m in [4,8,12,20,28,60,84,140,24,40,120,48,80,240,96,160]:
  print('===',m)
  for a in [0,1,2]:
   print(a, [min([val(func(m,x,2**a)-func(m,1,2**a)) for x in range(1,min(30,m),2) if gcd(x,m)==1]) for func in (D,T,U,I,B)], [func(m,1,2**a) for func in (D,T,U,I,B)])
