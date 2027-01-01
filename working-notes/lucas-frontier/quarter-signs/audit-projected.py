"""Projected circular signatures and split or nonsplit local tests.
Binary integers represent polynomials in ascending bit order."""
import numpy as np
from math import prod
if not __debug__:
    raise RuntimeError('Run with assertions enabled')
def deg(x):return x.bit_length()-1
def div(x,y):
 q=0
 while deg(x)>=deg(y):
  k=deg(x)-deg(y);x^=y<<k;q^=1<<k
 return q,x
def gcd(x,y):
 while y:x,y=y,div(x,y)[1]
 return x
def mul(x,y):
 r=0
 while x:
  t=x&-x
  r^=y<<deg(t);x^=t
 return r
from math import isqrt,lcm
from functools import lru_cache
def prime(p):return p>=2 and all(p%k for k in range(2,isqrt(p)+1))
@lru_cache(None)
def cycl(n):
 z=(1<<n)+1
 for m in range(1,n):
  if n%m==0:z,r=div(z,cycl(m));assert not r
 return z
def profile(p):
 d=p//2; tw=d&-d; w=d//tw
 g=next(k for k in range(3,2*p,2) if pow(k,d,p)==p-1 and all(pow(k,2*d//i,p)!=1 for i in range(3,w+1,2) if w%i==0 and prime(i)))
 a=[pow(g,i,p) for i in range(d)]
 r=[min(t,p-t) for t in a]
 S=sum((g*t//p%2)<<i for i,t in enumerate(r))
 Z=gcd((1<<d)+1,S)
 bad=[i for i in range(1,w+1,2) if w%i==0 and gcd(Z,cycl(i))!=1]
 B=1
 for i in bad:B=mul(B,cycl(i))
 for _ in range(tw.bit_length()-1): B=mul(B,B)
 return g,r,deg(Z),bad,B
def traces(p,l):
 b=(l-1 if l%p==1 else l+1)//p
 def mult(t,j):
  x,y=2,t
  for s in bin(j)[2:]:
   z=(x*y-t)%l
   x,y=((x*x-2)%l,z) if s=='0' else (z,(y*y-2)%l)
  return x
 for t in range(3,l):
  a=mult(t,b)
  if a!=2 and mult(a,p)==2:break
 else:raise AssertionError
 x,y=2,a;T=[]
 for _ in range(p//2):
  T.append(y);x,y=y,(a*y-x)%l
 assert len(set(T))==p//2 and y==x
 return T
def test(p,l,r,B):
 d=p//2
 T=traces(p,l);T=[T[j-1] for j in r]
 # for small ranges brute
 sq=bytearray(l)
 for j in range(1,l//2+1):sq[j*j%l]=1
 A=mul(3,B)
 I=[j for j in range(d) if A>>j&1]
 def allow(v):
  cand=list(range(l))
  for k in range(d):
   ts=[T[(j+k)%d] for j in I]
   target=0 if not v else sum(sq[(v-t)%l] for t in ts)%2
   tsset=set(ts)
   cand=[x for x in cand if x in tsset or sum(sq[(x-t)%l] for t in ts)%2==target]
   if len(cand)==(1 if v else 2):break
  return cand
 return [allow(0),allow(1),allow(l-1)]

def packed(p,l,T,h):
    # A coset contributes a single bit equal to the sign of the product.
    # A zero in the coset makes that whole constraint optional.
    sq=np.zeros(l,dtype=np.uint8)
    sq[np.arange(1,(l+1)//2,dtype=np.int64)**2%l]=1
    R=int.from_bytes(np.packbits(sq,bitorder='little').tobytes(),'little')
    mask=(1<<l)-1
    m=(p//2)//h
    P=[mask]*6
    target=[(1<<2)|(1<<(l-2)),2,1<<(l-1)]
    for k in range(m):
        bits=holes=0
        for t in T[k::m]:
            bits ^= ((R<<t)|(R>>(l-t)))&mask
            holes |= 1<<t
        a,b=bits|holes,(mask^bits)|holes
        for j,v in enumerate((None,1,l-1)):
            neg=v is not None and not ((bits>>v)&1)
            P[2*j]&=b if neg else a
            P[2*j+1]&=a if neg else b
        if k>=14 and [P[2*i]|P[2*i+1] for i in range(3)]==target:
            return True
    return False

def run(p,h,limit):
    d=p//2
    g,r,k,bad,B=profile(p)
    assert prime(p) and d%h==0 and h%2==1
    J=sum(1<<i for i in range(0,d,d//h))
    # This sparse multiple of the exact-order annihilator suffices.
    assert div(J,B)[1]==0
    print('p',p,'generator',g,'defect',k,'bad',bad,
          'codimension',d-deg(B),'block size',h,flush=True)
    for c in (1,-1):
        signs=sum((3*i>p if c==1 else 6*i<p)<<j for j,i in enumerate(r))
        assert div(mul(signs,mul(3,B)),(1<<d)+1)[1]
    good=[]
    count=0
    for j in range(2,limit//p+2,2):
        for l in (j*p-1,j*p+1):
            if l>limit or not prime(l):continue
            count+=1
            T=traces(p,l)
            if not packed(p,l,[T[t-1] for t in r],h):continue
            if not good:
                assert test(p,l,r,B)==[[2,l-2],[1],[l-1]]
            good.append(l)
    L=prod(good)
    k=d//2
    def covers(b):
        g=2*k+2-d
        e=(7*d+5+(k+1)*b+g-1)//g
        M=1<<e
        return L>(1<<b)*M*(M*M+(4<<b))
    b=-1
    while covers(b+1):b+=1
    print('limit',limit,'tested',count,'accepted',len(good),
          'first',good[0],'product bits',L.bit_length(),'Q exponent',b,flush=True)

if __name__=='__main__':
    run(337,3,500000)
    run(1009,9,3000000)
    run(1021,3,3000000)
    for p,l,P,Q,rank0,r in [(337,673,3,8,14,7),(1009,2017,1,8,126,7),
                             (1021,8167,1,8,4083,1361)]:
        assert Q*(P*P-4*Q)%l and prime(r) and rank0%r==0 and (6*p)%r
        x,y=0,1
        for j in range(1,rank0+1):
            x,y=y,(P*y-Q*x)%l
            assert (x==0)==(j==rank0)
