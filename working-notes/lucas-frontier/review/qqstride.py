from math import gcd,isqrt,prod
from sympy import mobius,factorint
from collections import Counter
C=Counter()
N=495
old={m:[m//p for p in factorint(m)] for m in range(7,N+1,2)}
for D in range(5,130,4):
 if not mobius(D):continue
 for h in range(1,16,2):
  Q=h*h*D
  for P in range(4,201,4):
   if gcd(P,Q)>1 or P**2<=4*Q:continue
   C['parameters']+=1
   U=[0,1]
   for _ in range(2,N+1):U.append(P*U[-1]-Q*U[-2])
   for m in range(D,N+1,2*D):
    if m==5:continue
    A=U[m]
    B=(P*P-4*Q)*prod(U[t] for t in old[m])
    while (z:=gcd(A,B))>1:A//=z
    assert isqrt(A)**2!=A
    C['all']+=1
    if len(old[m])==1:C['prime or prime power']+=1
    if any(m%(p*p)==0 for p in (m//d for d in old[m])):C['non-squarefree']+=1
print(C)
