"""Verify the first odd degree in Z³, retaining also the even Jordan factors.
Binary integer bit j is the coefficient of X^j in F_2[[X]].
"""
from collections import Counter
def w(b,primes):
    # b = exact exponent of 3 in L, primes are the other primes
    d={3**b:3**b,3**(b-1):-3**(b-1)}
    for p in primes:
        d={v*r:e*a for v,e in d.items() for r,a in [(1,-1),(p,p)]}
    J=sum(v*e for v,e in d.items())
    d[1]=d.get(1,0)-J
    return d
def expansion(d,n):
    mask=(1<<(n+1))-1
    a=1
    for v,e in d.items():
        for k in range(v,n+1,v):
            i=k
            while i<=n:
                if e & (1<<(i//k).bit_length()-1):
                    a=(a^(a<<i))&mask
                i*=2
    return a
for b in range(1,10):
    for primes in [(5,7),(5,7,11),(5,17,31,103),(5,),(7,),(13,)]:
        if b==1 and len(primes)<2:continue
        u=w(b,primes)
        v=w(b-1,primes) if b>1 else {}
        z={i:3*(u.get(i,0)-v.get(i,0)) for i in set(u) | set(v)}
        j=3**max(0,b-2)
        y=expansion(z,j)
        assert all((y>>i)%2==0 for i in range(1,j,2)) and (y>>j)%2
        if b==6 and primes==(5,):
            x=expansion(u,3*j)
            print('V_3645 nonzero degrees through 243:',[i for i in range(3*j+1) if x>>i&1])
            print('Z^3 nonzero degrees through 81:',[i for i in range(j+1) if y>>i&1])
print('all 51 pass')
