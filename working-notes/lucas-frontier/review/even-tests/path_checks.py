from checks import omega,correction,F,gcd,divisors,mobius
def ded(a,c):
 if c==1:return F(0)
 a%=c
 return F(a*a+c*c+1-3*a*c,12*a*c)-ded(c,a)
def weight(m):
 return [(v//t,int(mobius(m//v))*w) for v in divisors(m) if (m//v)%2 for t,w in zip([1,2,4,8],[2,-5,4,-1])]
def target(m,a,B,L,D):
 if L<0:return target(m,-a,-B,-L,-D)
 if L==0:return -sum(F(w*n*B,12) for n,w in weight(m))
 return sum(w*(ded(a,L//n)-F(n*(a+D),12*L)) for n,w in weight(m))
def odd_path(n,d):
 if d<0:return odd_path(-n,-d)
 if d==1:return [(i,1) for i in range(0,n+(1 if n>=0 else -1),1 if n>=0 else -1)]
 c=pow(n,-1,d)
 if c%2==1:a=(n*c-1)//d
 else:c=d-c;a=(n*c+1)//d
 return odd_path(a,c)+[(n,d)]
def cost(m,path):
 return sum((a*e-b*c)*omega(m,c,e) for ((a,c),(b,e)) in zip(path,path[1:]))
for m in [24,40,48,56,120]:
 d=m
 while not d%2:d//=2
 h=2*d
 for x,y,z in [(1,1,1),(1,-1,2),(0,1,-2),(1,0,0)]:
  a,B,L,D=1+x*y*m*m,x*m+z*m*(1+x*y*m*m),m*y,1+y*z*m*m
  path=odd_path(B,D)
  assert cost(m,path)==target(m,a,B,L,D)
  assert cost(m,[(b,c+h*b) for b,c in path])==target(m,a-h*B,B,L+h*(a-D)-h*h*B,D+h*B)
 print('Path',m,'passed')
