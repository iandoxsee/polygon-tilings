"""Test the transport formulas for odd P and C = 3 mod 4."""
from math import gcd
from collections import Counter
from functools import cache

if not __debug__:
    raise RuntimeError("Enable assertions")

def jac(x,n):
    assert n%2==1 and n>0
    s=1
    x%=n
    while x:
        k=(x&-x).bit_length()-1
        x>>=k
        if k%2 and n%8 in (3,5):
            s=-s
        if x%4==n%4==3:
            s=-s
        x,n=n%x,x
    return s if n==1 else 0

def odd(z):
    return z//(z&-z)

@cache
def seq(P,C):
    u,v=[0,1],[2,P]
    for x in (u,v):
        for j in range(2,520):
            x.append(P*x[-1]+C*x[-2])
    return u,v

a,b=seq(1,1)
counts=Counter()
for P in range(1,23,2):
 for C in range(-37,49,4):
  if P*P+4*C<=0 or gcd(P,C)>1:continue
  u,v=seq(P,C)
  z=jac(2,abs(C))
  E=jac(-C,P)
  A=jac(-1,odd(u[3]))
  Z=jac(2,odd(u[3]))
  def R(t): return jac(-1,t)*(-z)**(t%3==2)
  for m in range(1,36,2):
   for t in range(34):
    g=gcd(m,t)
    if g==1 and t%2:
     assert jac(v[t]//P,odd(v[m]//P))*jac(a[t],odd(a[m]))==R(t)**(m%3==0),('T',P,C,t,m)
     counts['T']+=1
    if t%2:
     for r in [2,4,8]:
      alt=E*jac(2,P) if r==2 else -jac(-2,P)
      if m%3==0:alt*=jac(-2,P) if r==2 else -jac(-2,P)
      if g%3==0:
       alt=E*jac(-1,odd(v[3])) if r==2 else 1
      assert jac(u[r*t],odd(v[r*m]))*jac(a[r*t],odd(b[r*m]))==alt,('H',P,C,t,m,r)
      counts['H']+=1
    delta=(R(g)*A**(m%3==0)) if g%3 else Z*z**((g//3-1)//2)
    assert jac(v[2*t],odd(u[m]))*jac(b[2*t],odd(b[m]))==delta,('U',P,C,t,m,g)
    counts['U']+=1
print(dict(counts))
