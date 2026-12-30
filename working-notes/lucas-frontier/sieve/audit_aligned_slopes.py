"""Check §1 and §2 identities independently of the Lucas comparisons."""
from math import gcd

def check(m,s):
    v,d=2*m,s-1
    n=v*s
    L=[j for j in range(1,n//2) if gcd(j,n)==1]
    l=(-pow(v,-1,d))%d
    if l%2:
        l+=d
    r,t=(1+l*n)//d,(1+l*v)//d
    A=n//2-1
    def J(a):
        u=pow(a,-1,n)
        return sum(n<4*((w*u)%n)<3*n for w in range(1,m+1) if m%w==0)%2
    assert J(r)==1 and J(A)==0
    for a in (r,t,*(i for i in range(1,30,2) if gcd(i,m)==1)):
        assert J(a*A)==J(a)
        assert sum(a*j//n for j in L)%2==0
        assert sum(a*j//v+j//v for j in L)%2==0
        for j in L:
            k=n//2-j
            assert (a*k//n-a*A*j//n+A*j//n)%2==0
            assert (a*k//v+k//v-a*j//v-j//v)%2==0
    for j in range(v):
        assert r*j//n==l*j//d==t*j//v
    return len(L)

cases=[(m,s) for m in (15,21,33,35,55,77,105,143,385,1001,5005)
       for s in (4,6,8,10,12,16,18,20,24,32)
       if gcd(s-1,m)==1 and pow(2*m,6,s)==0]
print(len(cases),"indices,",sum(check(m,s) for m,s in cases),"positions")
