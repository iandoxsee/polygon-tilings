"""Arithmetic replay for Part II. Uses the Python standard library only."""
from math import gcd, isqrt, prod
from functools import cache
if not __debug__:raise RuntimeError('Enable assertions')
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
def odd(n):return n//(n&-n)
def f(m,a):
    assert a%2 and gcd(m,a)==1
    return sum(a*i//m+2*a*i//m for i in range(m//6+1,m//3+1))%2
def L(B,limit):
    F=[0,1]
    for _ in range(2,limit+1):F.append(B*F[-1]+F[-2])
    return F
count=eq2=primitive=nonunit=0
for B in range(1,16):
    F=L(B,2000)
    for m in range(1,120,2):
        for a in range(1,120,2):
            if gcd(a,m)>1:continue
            assert jac(F[a],odd(F[m]))==(-1)**(B%2*f(m,a))
            count+=1
            if B==1 and m%3:
                def saw(i):return 2*(i%m)-m if i%m else 0
                def ded(q):
                    x=(a*pow(q,-1,m))%m
                    return sum(saw(i)*saw(i*x) for i in range(1,m))
                v=ded(1)-ded(2)-ded(3)+ded(6)
                assert (v-4*m*m*(2*f(m,a)-2*(m%8 in (3,5))))%16==0
                eq2+=1
    if B%2==0:continue
    C=[0,1]
    for i in range(2,len(F)):
        c,rem=divmod(F[i],prod(C[j] for j in range(1,i) if i%j==0))
        assert not rem
        C.append(c)
        if i%2 and i%9:
            assert isqrt(c)**2!=c
            primitive+=1
for B in (1,3,5):
    F=L(B,22000)
    for n,w in ((5,1),(5,5),(35,1),(35,5),(55,11),(77,1),(385,1),(385,5)):
        for l in (1,3):
            for g in range(1,n):
                if n%g:continue
                for a in range(1,20,2):
                    if gcd(a,n//g*F[l*w*g])>1:continue
                    R=F[l*w*g*a]//F[l*w*g]
                    s=1
                    for d in range(1,n+1):
                        if n%d:continue
                        h=gcd(d,g)
                        m=d//h; v=g//h
                        s*=jac(R,F[w*d])
                        if l==3:s*=jac(R,odd(F[3*w*d]))
                        s*=(-1)**(f(m,l*v*a)+f(m,l*v))
                    assert s==1
                    nonunit+=1
print('symbols',count,'Dedekind',eq2,'primitive',primitive,'products',nonunit)
