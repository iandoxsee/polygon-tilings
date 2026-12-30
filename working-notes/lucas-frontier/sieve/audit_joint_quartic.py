"""Two-prime norm test. Requires SymPy. Ian Doxsee used Astra 6.3 extensively."""
from sympy import primerange,primitive_root
from math import gcd
from functools import lru_cache
@lru_cache(None)
def ix(p):
 a=int(primitive_root(p))
 return {pow(a,j,p): j for j in range(p-1)}
def test(p,q,b=4,u=1):
 N=p*q
 def i(j):
  return (ix(p)[j%p]+u*ix(q)[j%q])%b
 assert i(2)==0 and i(-1)==0
 # coefficients in normal basis η_J (N squarefree), collect primitive ζ^e coeff at e=1,
 # nonprimitive e divisible by p projects by summing all lifts of e mod q w/ e' coprime to p
 # compute direct parity of root-power list
 # total for each T(X^j) via even powers. for e non-primitive mod N find even t giving tj=0 vs 1
 k=0
 for j in range(1,N//2+1):
  if gcd(j,N)!=1:continue
  h=0
  for t in (j,3*j):
   for v in (1,p*pow(p,-1,q),q*pow(q,-1,p)):
    h^=int(v*pow(t,-1,N)%N%2==0)
  k^=h<<i(j)
 return k

def order(k,b):
 # valuation at X=1 by repeated finite differences
 if not k:return b
 steps=0
 while k:
  k^=((k<<1)&((1<<b)-1))|(k>>(b-1))
  steps+=1
  assert steps<=b
 return b-steps

if __name__=='__main__':
 if not __debug__:raise RuntimeError("Enable assertions")
 for b in [4,8,16]:
  count=hits=0
  for p in primerange(5,100):
   if (p-1)%b:continue
   for q in primerange(p+1,220):
    if (q-1)%b or pow(p,q//2,q)!=q-1:continue
    for u in range(1,b,2):
     if ((p-1)//2+u*((q-1)//2))%b or (ix(p)[2]+u*ix(q)[2])%b:continue
     w=gcd(ix(p)[3]+u*ix(q)[3],b)
     k=test(p,q,b,u)
     count+=1
     if w<b:
      assert order(k,b)==w
      hits+=1
     else:assert k in (0,(1<<b)-1)
     if (p,q) in [(5,13),(13,37),(13,109)]:print(p,q,u,w,bin(k))
  print(b,count,hits)
 for q in primerange(7,100000):
  if q%120 in (13,37):
   assert pow(q,2,5)==4 and pow(2,q//2,q)==q-1 and pow(3,q//2,q)==1
