from sympy import primerange,primitive_root,factorint
def check(p,d):
 h=p//2;s=p//d;t=p//(9-d)
 mask=(1<<h)-1
 g=primitive_root(p)
 iv=[0]*(h+1);x=1; B=0
 for i in range(h):
  n=min(x,p-x)
  iv[n]=i
  if n<=s:B|=1<<i
  x=x*g%p
 def rot(y,i):return ((y>>i)|(y<<(h-i))) & mask
 H=[0]
 for i in iv[1:]:H.append(H[-1]^rot(B,i))
 bad=[]
 for r in factorint(h):
  j=h//r
  a0,b0=H[s]^rot(H[s],j),H[t]^rot(H[t],j)
  for a in range(h+1):
   if H[a]^rot(H[a],j)!=a0:continue
   for b in (h-a,h-a-1):
    if b>=0 and (a,b)!=(s,t) and H[b]^rot(H[b],j)==b0:
     bad.append((r,a,b))
 return bad
from itertools import product

def check_residual(p,d,D,B):
 h=p//2;s=p//d;t=p//(9-d)
 def H(j,y):
  return sum(min(i*y%p,-i*y%p)<=s for i in range(1,j+1))%2
 Y=[(H(D,y)^H(s,y),H(B,y)^H(t,y)) for y in range(p)]
 for q in range(2,p-1):
  if not all(Y[y]==Y[q*y%p] for y in range(1,p)):continue
  assert q*q%p==p-1
  for u,v in product((s,p-1-s),repeat=2):
   def A(y):return int(y%p<=u)+int((y*pow(q,-1,p))%p<=v)
   def C(y):return int(y%p<=h)+int((y*pow(q,-1,p))%p<=h)
   e=1 if (D+B==s+t) else -1
   def f(y):return sum(A(i*y*e) for i in range(1,D+1))+sum(A(i*y) for i in range(1,s+1))
   def g(y):return sum(A(i*y*e)+C(i*y) for i in range(B+1,h+1))+sum(A(i*y)+C(i*y) for i in range(t+1,h+1))
   assert len({f(y)%2 for y in range(1,p)})>1 or len({g(y)%2 for y in range(1,p)})>1

if __name__=='__main__':
 from sys import argv
 lower,upper=map(int,argv[1:]) if argv[1:] else (7,20000)
 count=0
 for p in primerange(lower,upper+1):
  count+=1
  for d in (3,6):
   bad=check(p,d)
   if bad:print(p,d,bad,flush=True)
   for _,D,B in bad:check_residual(p,d,D,B)
 print(count,'primes checked')

def check_crossings():
 from math import gcd
 n=0
 for l,r in [(7,11),(11,7),(17,7),(19,7),(29,7)]:
  W=l*r
  m=l*W
  for d in (3,6):
   h=l//2
   R=m//d
   s=l//d
   t=l//(9-d)
   u,v=R%l,R//r%l
   def A(y):return int(y%l<=u)+int(y*pow(r,-1,l)%l<=v)
   def C(y):return int(y%l<=h)+int(y*pow(r,-1,l)%l<=h)
   for K in range(m//2+1):
    if K%W not in (R%W,W-1-R%W): continue
    D=K//W
    B=h-(2*K+W)//(2*W)
    e=1 if D+B==s+t else -1
    X=[j for j in range(min(K,R)+1,max(K,R)+1) if gcd(j,m)==1]
    def G(a):return sum(a*j//m for j in X)%2
    pairs=set()
    for a in range(2,2*l,2):
     slope=1+a*W
     x=-pow(a,-1,l)
     y=-x
     f=sum(A(i*x*e) for i in range(1,D+1))+sum(A(i*x) for i in range(1,s+1))
     g=sum(A(i*y*e)+C(i*y) for i in range(B+1,h+1))+sum(A(i*y)+C(i*y) for i in range(t+1,h+1))
     pairs.add(((G(slope)+f)%2,(G(slope)+G(2*slope+m)+g)%2))
     n+=1
    assert len(pairs)==1,(l,r,d,K)
 print('crossing comparisons',n)

if __name__=='__main__':
 check_crossings()
