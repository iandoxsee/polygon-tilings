"""Independent finite diagnostics, not a proof of the asymptotic claim."""
from itertools import product
from math import gcd, prod
from sympy import cyclotomic_poly, Symbol, divisors, jacobi_symbol, factorint, totient, Poly
x=Symbol("x")
def sqf(a): return prod(int(p) for p,e in factorint(a).items() if e%2)
cases=bits=0
for M in range(3,401,4):
 if sqf(M)!=M: continue
 for C,u in product((1,3,5),range(1,51)):
  if gcd(u,M*C)!=1:continue
  delta=sqf(u*u+M*C*C)
  cases+=1
  for S,T in product(divisors(delta),divisors(M)):
   U=M//T
   assert jacobi_symbol(S*T,U)*jacobi_symbol((delta//S)*U,T)==1
   bits+=1
print(cases,bits)
# Work in Z[z]/(Phi_M), at a pair of rational roots with ab=-M.
roots=0
for M in [3,7,11,15,35,39]:
 f=Poly(cyclotomic_poly(M,x),x)
 A=[j for j in range(M) if jacobi_symbol(j,M)==1]
 for s in [5,7,9,11,25,35]:
  if gcd(s,M)>1: continue
  d=int(totient(s)); co=Poly(cyclotomic_poly(s,x),x).all_coeffs()[::-1]
  for e,v in product((0,1,2),(1,3)):
   L=2**max(e-1,0)*v
   if M%v: continue
   a,b=M,-1
   D=Poly(1,x)
   for i in A:
    val=sum(c*(a**L)**(d-j)*(((-1)**(e>0))*b**L)**j*x**((i*(j-d//2))%M) for j,c in enumerate(co))
    D=(D*Poly(val,x)).rem(f)
   E=Poly(sum(c*x**((-j)%M) for j,c in enumerate(D.all_coeffs()[::-1])),x)
   n=M*s*v*2**e
   k=int(totient(n))
   coeff=Poly(cyclotomic_poly(n,x),x).all_coeffs()
   target=sum(c*a**(k-j)*b**j for j,c in enumerate(coeff))
   assert (D*E).rem(f) == Poly(target,x)
   assert all((int(c)-(j==0))%2==0 for j,c in enumerate(D.all_coeffs()[::-1]))
   roots+=1
print(roots)
