"""Check the folded divisor sum and parity count, without assuming failure."""
from math import gcd,prod
from random import Random
rng=Random(61)
def mag(x,n):return min(x%n,-x%n)
def fold(x,n):return min(x%n,n-1-x%n)
counts=[0,0]
for factors in [(7,11),(11,17),(7,11,13),(7,11,13,17)]:
 m=prod(factors)
 for p in factors:
  divisors=[i for i in range(1,m//p+1) if (m//p)%i==0]
  for d in (3,6):
   R=m//d
   for _ in range(20):
    K=rng.randrange(m//2+1)
    S=[i for i in range(min(K,R)+1,max(K,R)+1) if gcd(i,m)==1]
    f=[0]*(p//2+1)
    for i in S:f[mag(i,p)]^=1
    for y in range(1,p//2+1):
     g=sum((mag(y*pow(a,-1,p),p)<=fold(K//a,p))^(mag(y*pow(a,-1,p),p)<=p//d) for a in divisors)
     assert f[y]==g%2
     counts[0]+=1
    K=R+rng.choice([-1,1])*rng.randrange(1,1+m//(d*(d+3)))
    X={mag(i*d,m) for i in range(min(K,R)+1,max(K,R)+1) if gcd(i,m)==1}
    D=max(d*K-m,m-d*(K+1))
    for u in range(1+d,100,d):
     if (u+1)*D>=m:break
     if gcd(u,m)!=1:continue
     assert sum(mag(u*x,m) in X for x in X)==sum(gcd(x,m)==1 for x in range(D%d,1+D//u,d))
     counts[1]+=1
print("Projection bits and progression counts",counts)
