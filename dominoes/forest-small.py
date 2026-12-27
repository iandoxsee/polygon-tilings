import sympy as s
from math import gcd,lcm
from fractions import Fraction
def chi(x,l):
    z=pow(x,(l-1)//2,l)
    return -1 if z==l-1 else z
def primitive(m):
    return [j for j in range(1,m+1) if gcd(j,m)==1]
def prime_data(m):
    for i in range(1,5000):
        l=i*m+1
        if l>2 and s.isprime(l):
            w=pow(int(s.primitive_root(l)),i,l)
            assert pow(w,m,l)==1 and all(pow(w,m//q,l)!=1 for q in s.factorint(m))
            yield l,w
def check(a):
    # After Galois conjugation use the angle 1/a at the designated position.
    out=set()
    for m in range(1,201):
        M=lcm(a,m)
        if M>200 or m==2:continue
        R=set(j for j in primitive(m) if m==1 or j<m/2)
        U=primitive(M)
        for count,(l,w) in enumerate(prime_data(M)):
            d=[chi((5-pow(w,t,l)-pow(w,-t,l))**2-4,l) for t in range(M)]
            for j in list(R):
                signs={d[(M//a*t)%M]*d[(M//m*t*j)%M] for t in U}
                if 1 in signs and -1 in signs:R.remove(j)
            if not R or count==32:break
        out |= {Fraction(j,m)%1 for j in R}
    return sorted(out)
for a in [1,12,15,20,21,28]:
 print(a,list(map(str,check(a))))
def last():
 from itertools import product
 modes=check(1)
 M=lcm(*(x.denominator for x in modes))
 for l,w in prime_data(M):
    roots=[]
    for a in modes:
        i=int(a*M)
        V=(5-pow(w,i,l)-pow(w,-i,l))%l
        if chi(V*V-4,l)!=1:break
        r=int(s.sqrt_mod(V*V-4,l))
        roots.append((V+r)*((l+1)//2)%l)
    if len(roots)!=len(modes):continue
    B={1}
    for z in roots:
        B|={z*b%l for b in B}
    print(M,l,w,roots,len(B))
    if len(B)==2**len(modes):return
 raise Exception
last()
