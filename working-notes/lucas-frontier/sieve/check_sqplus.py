"""Finite checks for opposite-sign comparison. Only arithmetic and binary identities."""
from sympy import primerange, divisors, mobius
from math import gcd
def rank(rows):
 basis={}
 for row in rows:
  while row and row.bit_length() in basis:row^=basis[row.bit_length()]
  if row:basis[row.bit_length()]=row
 return len(basis)
def checks(q):
 d=q//2;rg=range(1,d+1)
 def ab(i):return min(i%q,-i%q)
 def C(i):return ab(i)%2
 def test(i):return int(6*ab(i)<q)
 def row(a,x):return (a*ab(x)//q)%2
 g=next(i for i in rg if ab(pow(3,i,q))==1)
 gen=g==d
 R=[sum(row(a,i)<<i for i in rg) for a in range(1,2*q,2) if a!=q]
 full=rank(R)==d
 for x in rg:
  for a in range(1,2*q,2):assert a==q or C(a*x)^C(x)==row(a,x)^row(a,2*x)
  assert C(x)^C(3*x)==1^test(x)
 n=0
 for k in [3,5,7,25,35,55,175]:
  if gcd(k,3*q)!=1:continue
  ed=[int(e) for e in divisors(k) if mobius(k//e)!=0]
  if not any(sum(ab(v)==u for v in ed)%2 for u in rg):continue
  B=[sum(row(e,i) for e in ed)%2 for i in range(q)]
  for i in rg:
   for j in rg:
    if i!=j: assert (B[(i+j)%q]^B[(i-j)%q])==sum(int(ab(e*i)<ab(e*j)) for e in ed)%2
  if not gen or not full:continue
  for m in range(d+1):
   lookup=[i for i in rg if (i<=m)!=(i<=q//3)]
   if not lookup:continue
   n+=1
   U=[sum(B[i*t%q] for t in lookup)%2 for i in range(q)]
   E=[U[(i+1)%q]^U[i-1]^U[i]^U[3*i%q] for i in rg]
   if len(set(E[1:]))>1:continue
   assert E[1]==0
   assert all(U[3*i%q]==(C(i)*(U[3]^E[0])^E[0]) for i in rg)
   def lo(x):return sum(int(ab(x*pow(e,-1,q)) in lookup) for e in ed)%2
   assert sum(lo(i) for i in rg)<=2
 return n, int(gen and full)
c=[checks(q) for q in primerange(7,140)]
print('primes,eligible,cutoffs',len(c),sum(x[1] for x in c),sum(x[0] for x in c))
