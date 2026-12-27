import sympy as s
from math import gcd,lcm
from functools import lru_cache
@lru_cache(None)
def row(m,l):
    g=pow(int(s.primitive_root(l)),(l-1)//m,l)
    assert pow(g,m,l)==1 and all(pow(g,m//q,l)!=1 for q in s.factorint(m))
    vals=[]
    for i in range(1,min(m//2+1,500)):
        if gcd(i,m)==1:
            vals.append(2+pow(g,i,l)+pow(g,-i,l))
            if len(vals)>=25:break
    return vals
@lru_cache(None)
def primes(m):
    out=[]
    for k in range(1,100000):
        l=m*k+1
        if s.isprime(l):
            out.append(l)
            if len(out)==20:return out
    raise Exception()
def survives(m,a,b):
    if m in [3,4,6]:return True
    for l in primes(m):
        Z={pow(4*b*b+a*a*y,(l-1)//2,l) for y in row(m,l)}
        if 1 in Z and l-1 in Z:return False
    return True
for b,M in [(2,[8,16]),(3,[18])]:
 survivors=[(a,m) for a in range(1,16*b) if gcd(a,b)==1 for m in M if survives(m,a,b)]
 print(b,survivors)
 assert not survivors
for x in [3,5,7,9,11,13,15]:
    p=5 if x==15 else 3 if x==9 else x
    q=8 if x==15 else 4 if x==3 else 2
    V={i for i in [1,p,p*p,p**3] if s.totient(i)<=2*(q-1)}
    S={i*j for k in range(1,q) for e in (-1,1) for j in s.divisors(p**k+e) for i in V if i*j>2}
    survivors=[m for m in sorted(S) if survives(m,x,1)]
    print(x,len(S),max(S),survivors)
    assert survivors==[3,4,6]
for x in [2,6,10,14]:
 survivors=[m for m in [3,4,5,6,8,10,12] if survives(m,x,1)]
 print(x,survivors)
 assert survivors==([3,4,5,6] if x==2 else [3,4,6])
for x in [4,8,12]:
 S={m for r in range(1,500) if s.totient(420*r)<=72*s.totient(420) for m in s.divisors(420*r) if m>2}
 survivors=[m for m in sorted(S) if survives(m,x,1)]
 print(x,len(S),max(S),survivors)
 assert survivors==([3,4,6,8,18] if x==4 else [3,4,6])
def finish(a,ords):
 N=2*lcm(*ords)
 for k in range(1,100000):
    p=1+N*k
    if not s.isprime(p):continue
    z=pow(int(s.primitive_root(p)),k,p)
    assert pow(z,N,p)==1 and all(pow(z,N//q,p)!=1 for q in s.factorint(N))
    X=[a*(pow(z,j*N//(2*m),p)+pow(z,-j*N//(2*m),p))%p for m in ords for j in range(1,m//2+1) if gcd(m,j)==1]
    if not all(pow(t*t+4,p//2,p)==1 for t in X):continue
    roots=[(t+int(s.sqrt_mod(t*t+4,p)))*((p+1)//2)%p for t in X]
    B={1}
    for y in roots:B|={b*y*y%p for b in B}
    print(a,N,p,z,roots,len(B))
    if len(B)==1<<len(X):return
 raise Exception()
finish(2,[3,4,5,6])
finish(4,[3,4,6,8,18])
