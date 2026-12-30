from functools import lru_cache
import itertools,math
U=[1,2,4,5,7,8]
def states(T):
 d=18*T
 units=[i for i in range(d) if math.gcd(i,d)==1]
 base={frozenset([1])}
 out={}
 while base:
  cur=base.pop()
  for i in units:
   nxt=cur^frozenset(x*i%d for x in cur)
   if nxt not in out:
    out[nxt]=out.get(cur,())+(i,)
    base.add(nxt)
 return out
def shrink(S,d):
 R=set()
 for x in S:R^={x%d}
 return tuple(sorted(R))
def bits(y,t,S):
 return tuple(sum((x*t0//t+9-((y*x-1)%9+1))//9 for x in S)%2 for t0 in range(t+1))
@lru_cache(None)
def ref(S,b,t):
 result=0
 for d in S:
  for m in (3,9):
   c=next(c for c in range(m*t) if (c*d+1)%t==0 and (c*d*(b+t)+b)%m==0)
   result^= 2*c>=m*t
 for m in (3,9):
  c=next(c for c in range(m*t) if (c+1)%t==0 and (c*(b+t)+b)%m==0)
  result ^= 2*c==m*t-1
 return result
@lru_cache(None)
def test(S,t):
 W=[bits(y,t,S) for y in range(9)]
 if t==1:
  old=[]
  for k in range(5):
   for A in itertools.product(range(2),repeat=6):
    if all(sum(W[(z-i)%9][-1] for i in range(k) for z in (w,-w))%2 ^ A[U.index(w)] ^ A[U.index(9-w)]==int(w!=1) for w in [1,2,4]):
     old.append((k,-1,A))
 else:old=test(shrink(S,9*t),t//2)
 new=[]
 B=[b for b in range(0 if t==1 else 1,18,2)]
 for k,f,A in old:
  for g in ([0] if t==1 else [2*f,2*f+1]):
   if k==4 and t>1 and g>=t//2:continue
   X=[]
   for i in range(k+1):
    for z in U:
     w=W[(z-i)%9]
     for j in range(t if i<k else g+1):
      if w[j] ^ (w[j+1] if i<k or j<g else A[U.index(z)]): X.append((i,z,j))
   v=sum(z+i//3+int(i%3==0 or i%3==1 and 2*j<t) for i,z,j in X) if t>1 else 0
   if all((sum((b*z+i*t+j)//9 for i,z,j in X)+v-(ref(S,b,t) if (b+t)%3 else sum(i//3 if (b+t)%9 else i for i,z,j in X)))%2==0 for b in B):
    new.append((k,g,A))
 return new

def literal_checks():
 # Compare the inverse and counting routines to the defining operations.
 for M in [5,7,11,13,17,19,23,35,55,77,385,455,5005]:
  divisors=[d for d in range(1,M+1) if M%d==0]
  for t in (1,2):
   S=shrink(divisors,18*t)
   for y in range(9):
    assert bits(y,t,S)==tuple(sum(math.gcd(x,M)==1 and (x-M*y)%9==0
      for x in range(1,M*u//t+1))%2 for u in range(t+1))
   for a in range(2-(t==2),19,2):
    r=t+a*M
    if r%3==0:continue
    assert ref(S,a*M%18,t)==sum(2*pow(r,-1,d*m)>d*m
       for d in divisors for m in (3,9))%2
 # Verify uniqueness of the level-9 vector.
 assert [A for A in itertools.product(range(2),repeat=3)
  if all(sum(r*z//9*v for z,v in zip([1,2,4],A))%2==
         sum(2*pow(r,-1,m)>m for m in (3,9))%2
         for r in range(1,18,2) if r%3)]==[(0,1,1)]

if __name__=='__main__':
 literal_checks()
 masks=states(2)
 good=[S for S in masks if test(tuple(sorted(S)),2)]
 projections=sorted({shrink(S,9) for S in good})
 assert all(set(S)!={9-z for z in S} for S in projections)
 print(len(masks),'states,',len(good),'surviving, projections', projections)
 masks4=states(4)
 windows={4*k+h for S in masks4 for k,h,A in test(tuple(sorted(S)),4)}
 assert windows=={5,6,11,12}
 print(len(masks4),'states modulo 72, floor(4K/M) in',sorted(windows))
