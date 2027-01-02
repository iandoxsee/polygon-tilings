"""Two one-prime detectors. Run with assertions from this directory."""
from itertools import product
from pathlib import Path
from runpy import run_path
from sympy import isprime
rows=[[pow(3,i+7*j,43) for j in range(6)] for i in range(7)]
def pair(a,b):
 v=[0]*43
 for i in a:
  for j in b:v[(i+j)%43]+=1
 return [v[r[0]]-v[0] for r in rows]
table=[[pair(a,b) for b in rows] for a in rows]
def mul(a,b):
 out=[0]*7
 for i,x in enumerate(a):
  for j,y in enumerate(b):
   if x*y:
    for k,t in enumerate(table[i][j]):out[k]+=x*y*t
 return out
def norm(a):
 b=a
 for j in range(1,7):
  b=mul(b,a[j:]+a[:j])
 assert len(set(b))==1
 return abs(b[0])

def septic():
 w=[-79,-70,-90,-81,-35,-96,-84]
 assert norm(w)==7**4
 loc=[34,47,53,73,76,50,61]
 assert sum(loc)%79==78
 assert all((loc[i]*loc[j]-sum(x*y for x,y in zip(loc,table[i][j])))%79==0
            for i,j in product(range(7),repeat=2))
 t=[];e=[1];v=[-1]*7
 for j in range(1,8):
  v=mul(v,w)
  t.append(-sum(v))
  c=sum((-1)**(i-1)*t[i-1]*e[j-i] for i in range(1,j+1))
  assert c%j==0 and c>0
  e.append(c//j)
 assert any(all((a-b)%4==0 for a,b in zip(mul(x,x),w)) for x in product(range(2),repeat=7))
 bits=[int(pow(sum(x*y for x,y in zip(loc,w[j:]+w[:j])),39,79)==78) for j in range(7)]
 assert sum(bits)==4
 span={0}
 for j in range(7):
  row=sum(t<<k for k,t in enumerate(bits[j:]+bits[:j]))
  span|={z^row for z in span}
 assert len(span)==8
 print("903 detector",bits,"rank 3")
def cubic():
 n=679;p=4073
 logs=[{pow(g,i,q):i for i in range(q-1)} for g,q in [(3,7),(5,97)]]
 t=[2,9]
 for i in range(2,n+1):t.append((9*t[-1]-t[-2])%p)
 assert t[n]==2 and t[97]!=2 and t[7]!=2
 L=[0]*3
 for i in range(1,340):
  if i%7 and i%97:L[(logs[0][i%7]+logs[1][i%97])%3]+=t[i]
 V=[252859600,269495100,261415000]
 bits=[pow(sum(x*y for x,y in zip(L,V[j:]+V[:j])),p//2,p) for j in range(3)]
 assert sorted(bits)==[1,p-1,p-1]
 print("679 detector",bits,"rank 2")
 return t
def residues(n,p):
 assert isprime(p)
 if n==679:
  t=cubic()
  def val(x,i):return (x-t[i])%p
  H=[1,326,326**2%n]
 else:
  septic()
  assert pow(2,26,79)!=1 and pow(p,3,n)==1
  def mul3(x,y):
   a,b,c=x;d,e,f=y
   return ((a*d+2*(b*f+c*e))%p,(a*e+b*d+2*c*f)%p,(a*f+b*e+c*d)%p)
  Z=[(1,0,0)]
  for _ in range(n):Z.append(mul3(Z[-1],(40,46,15)))
  assert len(set(Z))==n and Z[-1]==Z[0]
  t=[tuple((a+b)%p for a,b in zip(Z[i],Z[-1-i])) for i in range(n)]
  def val(x,i):
   a,b,c=t[i];a=x-a
   return (a**3-2*b**3-4*c**3-6*a*b*c)%p
  H=[i for i in range(1,n//2+1) if min(i**3%n,-i**3%n)==1]
  assert len(H)==9 and 79 in H
 from math import gcd
 U=[i for i in range(1,n//2+1) if gcd(i,n)==1]
 # Bit x denotes the residue x. Infinity uses bit p.
 mask=(1<<(p+1))-1
 Y={i:sum((pow(val(x,i),p//2,p)==p-1)<<x for x in range(p)) for i in U}
 zeros={i:sum((val(x,i)==0)<<x for x in range(p)) for i in U}
 def fold(i):return min(i%n,-i%n)
 for c in [None,1,p-1]:
  ok=mask
  B={i:b^(mask if c!=None and b>>c&1 else 0) for i,b in Y.items()}
  for i in U:
   for j in H:
    k=fold(i*j)
    ok&=~((B[i]^B[k])&~(zeros[i]|zeros[k]))
  good=[x for x in range(p+1) if ok>>x&1]
  assert good==([2,p-2,p] if c==None else [c])
  assert not any(ok&zeros[i] or ok&(B[1]^B[i]) for i in U)
  print(n,p,c,good,"infinity coded by",p)

if __name__=='__main__':
 assert __debug__
 run=run_path(str(Path(__file__).with_name("paired-core.py")))["run"]
 for n,g,k,p in [(679,326,62,4073),(903,209,130,79)]:
  run(n,g,k,None,full_odd_start=True)
  residues(n,p)
