"""An explicit example. Run next to variable.py and variable-obstruction.py."""
from math import gcd, prod
from runpy import run_path
from sympy import factorint,isprime
from variable import floors, frac

orig=run_path('variable-obstruction.py')
L,R=4,8
tests,rows=orig['basis'](L)
ps=[]
for _ in range(3):
    low=(L*R+1)*prod(ps)*(1 if ps else 8)
    M=8*L*R
    ps.append(orig['prime'](M*((low+M-1)//M)+1,M))
h=prod(ps)
C=h
D=R*L*C+1
while not isprime(2*C*D*h-1):D+=R
q=2*C*D*h-1
ds=[1]
for p in ps:ds += [p*d for d in ds]

# Certify primality of q by an element of order q+1 modulo each prime divisor.
f={int(p):2 for p in ps}
f[2]=1
for p,e in factorint(D).items():f[int(p)]=f.get(int(p),0)+int(e)
assert prod(p**e for p,e in f.items())==q+1
assert all(p<2**64 and isprime(p) for p in f)
def trace(a,n):
    x,y=2,a
    for bit in bin(n)[2:]:
        z=(x*y-a)%q
        if bit=='0': x,y=(x*x-2)%q,z
        else: x,y=z,(y*y-2)%q
    return x
for a in range(3,10000):
    if (gcd(q,a*a-4)==1 and trace(a,q+1)==2 and
        all(gcd(q,trace(a,(q+1)//p)-2)==1 for p in f)):break
else:raise AssertionError
print('primes',ps,'q',q)
print('q+1 factors',f,'trace seed',a)
def target(a,b):
    r=a*pow(b,-1,q)%q
    return int(2*pow(r,-1,q)>q)^int(pow(r,(q-1)//2,q)==q-1)
def actual(a,b):
    r=a*pow(b,-1,q)%q
    out=0
    for d in ds:
        j=k//(h//d)
        t=pow(d,-1,q)
        out^=floors(q,t*r,j)^floors(q,t,j)
    return out
raw=[(-1,1)]+tests
word=sum(target(a,b)<<i for i,(a,b) in enumerate(raw))
def vec(x):
    F=lambda a,b:frac(L,-1,1,2,x,1,2*L-1,a,b)
    return ((1-x//L)%2)+2*sum((F(a,b)^F(1,1))<<j for j,(a,b) in enumerate(tests))
v=word^vec(L//2-1)^vec(L-1)
cells=set()
while v:
    y,other=rows[v.bit_length()]
    v^=y
    cells^=other
coords=sorted(cells)+[0]*(len(ds)-2-len(cells))+[L-1]
prev,lo=8,4*L-2
for d,x in zip(sorted(ds)[1:],coords):
    u=(lo*d+prev-1)//prev
    nxt=u+(x-u)%(L*R)
    assert (nxt+1)*prev<=(lo+1)*d
    prev,lo=d,nxt
offset=h+(4*L-3)*(h-1)//(8*L)
# k = h(RA + 1 + z) in the last subcell, RA + 2 divisible by C.
upper=(lo+1)*q
A=(upper-1-L*offset)//(L*h*R)
A-=(A+2*pow(R,-1,C))%C
k=h*A*R+offset
assert 0<2*C*(upper-L*k)<q
assert (4*L-2)*h*q<=8*L*k<(4*L-1)*h*q
assert 0<((q-1)*k)%(2*h*q)<h*q<((q+1)*k)%(2*h*q)
assert L*(q+1)*k//(h*q)%(L*R)==2*L-1
assert all(d*k//h%R==1 for d in ds)
assert [L*d*k//(h*q)%(L*R) for d in sorted(ds)[1:]]==coords
assert word==sum(actual(a,b)<<i for i,(a,b) in enumerate(raw))
seen=set()
for s in ds:
    for a,b in raw:
        for u,v in [(a,s*b),(2*h*s*a,b)]:
            assert actual(u,v)==target(u,v)==target(a,b)
            seen.add(u*pow(v,-1,q)%q)
print('k',k,'distinct adaptive tests passed',len(seen))
