from sympy import primerange
def vals(p,odd=False):
 d=(p-1)//2
 def fold(x):return min(x%p,-x%p)
 H=[1]
 while (a:=fold(H[-1]*2))!=1:H.append(a)
 C={};g=[];c=[]
 for a in range(1,d+1):
  if a in C:continue
  for b in H:C[fold(a*b)]=a
 S=set(range(p//3+1,d+1)) if odd else set(range(1,d+1,2))
 for b in H[1:]:
  g.append(sum(fold(j*b) in S for j in S)%2)
  c.append((1<<C[fold(b+1)])^(1<<C[fold(b-1)]))
 return H,[None]+g,[None]+c
def test(p,odd=False):
 H,g,c=vals(p,odd)
 r=len(H)
 for j in range(1,r):
  for k in range(j+1,r):
   if (k-j)%2==0 and g[j]!=g[k] and c[j]==c[k]:return True
 return False

def identities():
 from sympy import symbols, cancel
 q,r,t,x,y,v,a,b,c,f,z,u=symbols('q r t x y v a b c f z u')
 # Translate e to 0. Put x_0 = x, x(A) = x q². Mixed ordinate terms cancel.
 rhs=x*q**2*(x*q**2-r)*(x*q**2-t)*(q**2-1) + x*(x-r)*(x-t)*(q**2-q**4)
 rhs+=q**2*(r+t-x-x*q**2)*(x*q**2-x)**2
 assert cancel(rhs)==0
 M=u*(f-b)*(f-c)
 xx=M*(z-a)/(z-f)
 R=u*(a-b)*(f-c)
 T=u*(a-c)*(f-b)
 h=cancel(xx.diff(z)**2/(xx*(xx-R)*(xx-T)))
 A,B,C,F=(1/(z-v) for v in (a,b,c,f))
 assert cancel(R*h-(A-B)*(F-C))==0
 assert cancel(T*h-(A-C)*(F-B))==0
 # Check all three digit formulas without assuming a relation on a modulo 2.
 from sympy import Poly, fraction
 for z0,exponent in [(0,1),(-1,2),(1,4)]:
  aa=a**2-2
  dd=(a-aa)*(1-z0*a)*(1-z0*aa)
  digit=cancel((dd.subs(a,aa)-dd**2)/(2*dd**2))
  num,den=fraction(cancel(digit-(1+1/(1+a)**exponent)))
  assert Poly(num,a,modulus=2).is_zero
  assert not Poly(den,a,modulus=2).is_zero
if __name__=='__main__':
 identities()
 for odd in (False,True):
  ps=[p for p in primerange(17,500) if (odd or p%8 in(3,5))]
  yes=[p for p in ps if test(p,odd)]
  print('odd center?',odd,len(yes),'of',len(ps),'unresolved',sorted(set(ps)-set(yes)))
 H,g,c=vals(109)
 assert len(H)==18 and g[4]==0 and g[6]==1 and c[4]==c[6]==514
