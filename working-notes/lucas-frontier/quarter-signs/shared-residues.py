"""Shared residue certificate for the old cubic component at 7*29*43.
Run with Python 3.10+, SymPy and assertions enabled.
"""
from itertools import product
from math import comb
from sympy import primitive_root, Matrix, isprime
def periods(p,d,l):
 R=[[pow(int(primitive_root(p)),i+j*d,p) for j in range((p-1)//d)] for i in range(d)]
 def pair(a,b):
  v=[0]*p
  for i in a:
   for j in b:v[(i+j)%p]+=1
  assert all(len({v[i] for i in row})==1 for row in R)
  return [v[row[0]]-v[0] for row in R]
 M=[pair(R[0],row) for row in R]
 # Find a homomorphism from the period algebra to the prime field.
 pol=list(map(int,Matrix(M).charpoly().all_coeffs()))
 def val(x):
  y=0
  for c in pol:y=(y*x+c)%l
  return y
 roots=[i for i in range(l) if val(i)==0]
 print(p,roots)
 for L in product(roots,repeat=d):
  if (sum(L)+1)%l:continue
  if all((L[i]*L[j]-sum(a*b for a,b in zip(L,pair(R[i],R[j]))))%l==0 for i,j in product(range(d),repeat=2)):break
 else:raise ValueError
 return [[(p-1)//d if k%p==0 else L[next(t for t in range(d) if k%p in R[(t-i)%d])] for k in range(148)] for i in range(d)]
def polys(l):
 p7=next(i for i in range(2,l) if pow(i,7,l)==1)
 V=[[pow(p7,(2**j)*k,l) for k in range(148)] for j in range(3)]
 W=periods(29,4,l);Z=periods(43,2,l)
 binom=[[comb(i,j)%l for j in range(i+1)] for i in range(148)]
 for a,b,c in product(range(3),range(4),range(2)):
  def tr(k):
   if k<0:return pow(p7,(2**a)*k,l)*W[(b+2)%4][-k]*Z[1-c][-k]%l
   return V[a][k]*W[b][k]*Z[c][k]%l
  t=[sum(w*tr(i-2*j) for j,w in enumerate(row))%l for i,row in enumerate(binom)]
  poly=[1]
  for j in range(1,148):poly.append(-sum(t[j-k]*poly[k] for k in range(j))*pow(j,-1,l)%l)
  yield poly
def screen(l):
 results=[]
 Ps=list(polys(l))
 def code(x):
  w=0
  if x!=None:
   for i,P in enumerate(Ps):
    z=0
    for a in P:z=(z*x+a)%l
    assert z
    w|=(pow(z,l//2,l)==l-1)<<i
  return ((w<<8)^(w>>16)^(w<<16)^(w>>8))&((1<<24)-1)
 for c in [None,-1,1]:
  V=[]
  for x in [None]+list(range(l)):
   y=code(c)^code(x)
   if (y^(y>>1))&0x555555:continue
   if (y^y>>2^y>>4^y>>6)&0x030303:continue
   V.append((x,hex(y)))
  print(l,c,V)
  results.append(V)
 return results

from math import gcd
def check(n):
 U=[i for i in range(1,n//2+1) if gcd(i,n)==1]
 D=len(U)
 for c in (0,1,-1,2):
  h=sum((3 if c==-1 else 6)*i<n for i in U) if abs(c)==1 else 0
  cuts=[j for j in range(D+1) if c==2 or j!=h and (j-h)%D]
  for a in U:
   if gcd(a,n)!=1:continue
   v=0;w=[0]
   for i in U:
    v^=(3*a*i//n-a*i//n)%2;w.append(v)
   if v:continue
   b=sum(gcd(2+i*j,n)==1 for i in (3*a,a) for j in range(1,n,2))%2 if c==2 else 0
   cuts=[j for j in cuts if w[j]^w[h]==b]
   if not cuts:break
  assert not cuts
  print(n,"cut test",c,"last multiplier",a)

def mul(u,v):
 w=[sum(a*b for j,a in enumerate(u) for k,b in enumerate(v) if j+k==i) for i in range(5)]
 for j in (4,3):w[j-1]-=w[j];w[j-2]+=2*w[j];w[j-3]+=w[j]
 return tuple(w[:3])
def shift(u):
 a,b,c=u
 return a-2*b+3*c,-c,b-c
def norm(u):return mul(u,mul(shift(u),shift(shift(u))))[0]
def tr(u):return 3*u[0]-u[1]+5*u[2]

def detector(p):
 z=next(i for i in range(2,p) if pow(i,7,p)==1)
 bits=0
 for i in range(3):
  t=(pow(z,2**i,p)+pow(z,-2**i,p))%p
  r=pow(281-236*t+12*t*t,p//2,p)
  assert r in (1,p-1)
  if r!=1:bits|=255<<(8*i)
 return bits

def cycle(w):
 return ((w&65535)<<8)^(w>>16)

def stride(w):
 return w^((w&0x0f0f0f)<<4)^((w&0xf0f0f0)>>4)

def main():
 assert __debug__
 check(8729)
 w=(281,-236,12)
 assert (tr(w),tr(mul(w,shift(w))),norm(w))==(1139,295539,(29*43)**2)
 assert tuple(a%4 for a in w)==(1,0,0)
 for p in [29,43]:
  roots=[t for t in range(p) if (t**3+t*t-2*t-1)%p==0]
  assert len(roots)==3
  row=[pow(t+1,p//2,p) for t in roots]
  assert set(row)=={1,p-1}
  print("unit residues",p,row)
 ids=set(range(3))
 for p in (197,239):
  assert isprime(p) and pow(p,21,8729)==1 and p%7==1
  assert all(pow(p,i,8729) not in (1,8728) for i in (1,3,7))
  S=screen(p)
  assert [x for x,h in S[0] if int(h,16)==0]==[None,2,p-2]
  assert S[1]==[(p-1,'0x0')]
  if p==239:assert len(S[0])==3
  assert S[2][0]==(1,'0x0') and len(S[2])==2
  y=int(S[2][1][1],16)
  d=detector(p)
  candidates=[d,cycle(d),cycle(cycle(d))]
  assert len(set(candidates))==3 and d^cycle(d)^cycle(cycle(d))==0
  assert stride(y) and stride(y) in candidates
  i=candidates.index(stride(y))
  print("prime",p,"detector",hex(d),"stride",hex(stride(y)),"required shift",i)
  ids&={i}
 assert not ids
 print("No common nonzero class")
if __name__=='__main__':main()
