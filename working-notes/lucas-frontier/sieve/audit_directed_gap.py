from math import gcd
def go(p,e,L):
 q=L*p+e
 m=p*q
 for t in range(2,p):
  r=1-e*(t+(t%2)*p)*q
  s=0
  for K in range(m//2+1):
   if K%p:
    s^=(r*K//m+r*K//p+K//p)%2
   J=K//q
   T=K%p if e==1 else p-1-K%p
   C=K//p+(e==-1)
   ans=(C*(J+p//2)+sum((J<y*t%p<y<=T or T<y<y*t%p<=J) for y in range(1,p)))%2
   assert s==ans,(p,e,q,r,K,t,J,T,s,ans)
for e in [-1,1]:
 for p in [5,7,11,13,17,19,23]:
  for L in [2,4,6]:go(p,e,L)

print("Paired slope comparisons",sum((p-2)*(p*(L*p+e)//2+1) for e in (-1,1)
      for p in [5,7,11,13,17,19,23] for L in [2,4,6]))
count=0
for p in [5,7,11,17,19,31,43,61,101]:
 for A in range(p-2):
  for B in range(A+2,p):
   for r in range(1,p-1):
    if r*(B-A-1)>=p+A:break
    t=1+pow(r,-1,p)
    actual=sum(x<t*x%p<=B for x in range(A+1,B))
    assert actual==max(0,B//(r+1)-A//r)
    count+=1
print("Directed counts",count)
