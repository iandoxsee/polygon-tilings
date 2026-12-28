"""Diagnostic checks of Parts III and IV. Standard Python 3, assertions enabled."""
from math import gcd, isqrt, prod
from collections import Counter

if not __debug__:
    raise RuntimeError('Run with assertions enabled')

def jac(a,n):
    assert n>0 and n%2
    s=1
    while n>1:
        a%=n
        if not a:return 0
        while a%2==0:
            a//=2
            if n%8 in (3,5):s*=-1
        if a%4==n%4==3:s*=-1
        a,n=n,a
    return s

def odd(x):return x//(x&-x)

def bit(m,a):
    assert a%2 and gcd(m,a)==1
    return sum(a*i//m+2*a*i//m for i in range(m//6+1,m//3+1))%2

counts=Counter()
for B in range(1,18):
    if B%4==2:continue
    F,V=[0,1],[2,B]
    for seq in F,V:
        for i in range(2,1025):
            seq.append(B*seq[-1]+seq[-2])
    for m in range(1,50,2):
        for t in range(51):
            g=gcd(t,m)
            u,v=m//g,t//g
            if B%2:
                if g==1:
                    q=jac(V[2*t],odd(V[m]))*jac(F[4*t],odd(F[m]))
                    assert q*jac(-1,odd(V[m]))*jac(-1,m)*(-jac(2,B))**(m%3==0)==jac(-2,B)
                    counts['twice (1)']+=1
                if m%3:
                    assert jac(2*V[2*t],V[m])==jac(3,u)*(-1)**bit(u,4*v+u)
                    counts['twice (3)']+=1
            else:
                assert jac(2*V[2*t],odd(V[m]))==1
                counts['twice (4)']+=1
            if t%2==0:continue
            for a in range(2,6):
                r=2**(a-1)
                s=jac(F[r*t]//F[r],odd(V[r*m]))
                if B%2:
                    if g==1:
                        assert s*jac(V[t],odd(F[m]))==(jac(-1,t) if m%3 else jac(2,B))
                        counts['higher (1)']+=1
                    if m%3:
                        expected=(-1)**(a-2+bit(u,v)+bit(u,2*v+u))*jac(-2,B)*jac(-1,t)*jac(3,m)
                        assert jac(F[r*t],V[r*m])==expected,(B,a,m,t)
                        counts['higher (2)']+=1
                else:
                    assert s==1
                    counts['higher (3)']+=1
    if B%2:
        C=[0,1]
        for n in range(2,1025):
            c,rem=divmod(F[n],prod(C[j] for j in range(1,n) if n%j==0))
            assert not rem
            C.append(c)
            if n%2==0:
                expected=(n==2 and isqrt(B)**2==B) or (n==6 and B==1)
                assert (isqrt(c)**2==c)==expected,(B,n,c)
                counts['even primitive factors (including mixed multiples of nine)']+=1
for p in range(5,150):
    if any(p%i==0 for i in range(2,isqrt(p)+1)):continue
    def saw(i):return 2*(i%p)-p if i%p else 0
    def D(t):return sum(saw(i)*saw(t*i) for i in range(1,p))
    J=[D(i)-D(i*pow(2,-1,p)) for i in range(p)]
    def j(x,y):return J[x*pow(y,-1,p)%p]
    for t in range(1,p):
        assert (j(3*t,1)-j(t,1)-8*p*(bit(p,3*t+p*(1-t%2))+(p%8 in (3,5))))%16==0
        if t!=1:
            assert j(t,1)+j(1,t)==j(t-1,t)-j(t-1,1)
        counts['signed identities']+=1
for label,num in counts.items(): print(label,num)
