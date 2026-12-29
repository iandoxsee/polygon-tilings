"""Independent checks. Run from this directory with Python 3.10+ and SymPy."""
import math,ast,sympy as s
from itertools import product
from pathlib import Path
X=s.symbols("X")
ncert=0
for line in Path("../gen.txt").read_text().splitlines():
 m_,data=line.split(maxsplit=1)
 m=int(m_)
 rows=ast.literal_eval(data)
 phi=s.Poly(s.cyclotomic_poly(m,X),X)
 n=phi.degree()//2
 # Trace matrix, using sums over all primitive roots divided by 2
 def ram(j):
    t=m//math.gcd(m,j)
    return int(s.mobius(t)*n*2/s.totient(t))
 def b(i):
    return (i,-i) if i else (0,)
 disc=int(s.Matrix(n,n,lambda i,j:sum(ram(a+c) for a in b(i) for c in b(j))//2).det())
 bound=math.isqrt(disc*math.factorial(n)**2)//(n**n)
 # Real residue degree is size of remaining residue-unit orbit modulo sign
 wanted=set()
 for r in s.primerange(2,bound+1):
    d=m//math.gcd(r,m)
    f=len({min(pow(r,i,d),(-pow(r,i,d))%d) for i in range(m)})
    if r**f <= bound: wanted.add(r**f)
 # Compute norms by multiplying on Q[X]/Phi_m, determinant is square
 for t,N,cs in rows:
    assert t==N and len(cs)==n
    wanted.remove(t)
    a=s.Poly(sum(c*X**(j%m) for i,c in enumerate(cs) for j in b(i)),X).rem(phi)
    cols=[]
    for _ in range(2*n):
        cols.append([a.nth(i) for i in range(2*n)])
        a=(a*s.Poly(X,X)).rem(phi)
    assert s.Matrix(cols).det(method='domain-ge')==N**2
    ncert+=1
 assert not wanted
 # Sign test from actual signs at representative embeddings
 raw=next(x for x in Path('../descent.md').read_text().splitlines() if x.startswith(f'| {m} | '))
 a,u,w=[int(x) for x in raw.split('|')[2:5]]
 U=[x for x in range(1,m) if math.gcd(x,m)==1]
 rep=lambda x:min(x%m,(-x)%m)
 assert {rep(pow(a,i,m)) for i in range(n)}==set(map(rep,U))
 q=max(s.factorint(m))
 d=m//q
 if q%d in {1%d,(-1)%d}: assert w%d in {1%d,(-1)%d}
 actions=[[1,pow(a,n//r,m)] for r in s.factorint(n)]
 # Signs of sin and cos from residues mod 2m, m
 def neg(j):
    return sum(((j*y*u)%(2*m)>m)^((j*y)%(2*m)>m) for y in map(math.prod,product(*actions)))%2
 bits=[sum(neg(j*x) for j in U if m<4*j<2*m)%2 for x in (1,w)]
 assert bits[0]!=bits[1]
 assert bits==[int(z) for z in raw.split('|')[5].split(',')]
 print(m,bound,len(rows),bits)
print(ncert,"norms checked")
count=extra=0
for p in s.primerange(7,10001):
 N=(p-1)//2
 h=N & (-N)
 ord2=s.n_order(2,p)
 if h<4 or ord2%4: continue
 step=h//2 if ord2%8==0 else h//4
 g=int(s.primitive_root(p))
 if not g%2:g+=p
 # label embeddings by primitive powers, accumulate dyadic projection by hand
 q=[0]*h
 e=[0]*h
 x=1
 for i in range(N):
    q[i%h]^=int(p<4*x<3*p)
    e[i%h]^=int(x*g%(2*p)>p)
    x=x*g%p
 r=[q[i]^q[i-1] for i in range(h)]
 f=[e[i]^e[i-step] for i in range(h)]
 assert sum(f)%2==0
 assert any(sum(bit*f[(shift+j)%h] for j,bit in enumerate(r))%2==1 for shift in range(h))
 if ord2%8==0: count+=1
 else: extra+=1
print(count,"prime sign tests")
print(extra,"additional order-four difference tests")
