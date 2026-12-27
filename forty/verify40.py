from itertools import product
from math import isqrt
def norm(p):
 x,y=p
 return x*x+x*y+y*y
def sub(p,q):return tuple(a-b for a,b in zip(p,q))
def length(p,q):
 d=norm(sub(p,q))
 assert isqrt(d)**2==d
 return isqrt(d)
def triangle(p,q,r):
 a,b,c=length(p,q),length(q,r),length(r,p)
 assert sorted([a,b,c])==[5,7,8]
def check():
 cands=set()
 for m in (1,2):
  for a in range(1,41):
   for b in range(a+1,41):
    if m*m*a*b!=40:continue
    for sign in [-1,1]:
     s=a*a+b*b+sign*a*b
     if isqrt(s)**2==s:cands.add((a,b,isqrt(s),sign))
 assert cands=={(5,8,7,-1)}
 sol={(i,j,k)for i,j,k in product(range(9),repeat=3) if i*j and 5*i+8*j+7*k==40}
 assert sol=={(2,2,2),(5,1,1)}
 P=(30,5);J=(35,0);K=(32,8);L=(27,8);Q=(27,0)
 triangle(J,(40,0),K);triangle(J,L,K);triangle(Q,J,P)
 assert length(J,P)+length(P,L)==length(J,L) and length(Q,P)==7
 A=(0,0);C=(0,5);D=(8,0);R=(8,5);P=(16,0);Q=(0,10)
 triangle(A,C,D);triangle(C,D,R);triangle(C,R,Q);triangle(D,R,P)
 assert length(P,Q)==14 and length(P,R)==length(R,Q)==7
 for x in [7,14]:
  assert [(a,b,c) for a,b,c in product(range(3),repeat=3) if 5*a+8*b+7*c==x]==[(0,0,x//7)]
 print('Candidate, side counts, both local diagrams and segment arithmetic verified.')
if __name__=='__main__':check()
