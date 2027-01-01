"""Exact symbolic certificate for the conductor-eight proof. No search or input files."""
from math import gcd
from fractions import Fraction as Q

def normalize(*v):
    g=gcd(*v)
    if next(x for x in v if x)<0:g=-g
    return tuple(x//g for x in v)

def compose(m,n):
    a,b,c,d=m
    e,f,g,h=n
    return normalize(a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)

def valid(m):
    a,b,c,d=m
    det=abs(a*d-b*c)
    assert det>0
    for p in (2,3,5):
        while det%p==0:det//=p
    assert det==1,m

def at(m,x,p):
    a,b,c,d=m
    u,v=(a,c) if x==p else (a*x+b,c*x+d)
    assert u%p or v%p
    return u*pow(v,-1,p)%p if v%p else p

def scale(k):return (k,0,0,1)
def recip(k):return (0,k,1,0)
def roots(m):
    a,b,c,d=m
    return tuple(sorted((normalize(a,b),normalize(c,d))))

def op(label,m):
    valid(m)
    return {(label,roots(m))}

def zero(m):
    # f(x)=f(-x)=f(30/x), f(2x)=f(x)+D(S(x)).
    valid(m)
    a,b,c,d=m
    if normalize(a,b)>normalize(c,d):a,b,c,d=compose(recip(30),m)
    # Sign of each row may be chosen independently.
    if a<0 or a==0 and b<0:a,b=-a,-b
    if c<0 or c==0 and d<0:c,d=-c,-d
    correction=False
    while a%2==b%2==0:a//=2;b//=2;correction=not correction
    while c%2==d%2==0:c//=2;d//=2;correction=not correction
    r={('f',normalize(a,b,c,d))}
    return r^op('D',m) if correction else r

def F(m,i,j):
    # i is the coordinate mod 3, j mod 5. Infinity is encoded by p.
    valid(m)
    if i==3:return F(compose(scale(3),m),0,at(scale(3),j,5))
    if i==2:return F(compose(scale(-1),m),1,at(scale(-1),j,5))
    if i==1:
        u=(-1,1,0,1)
        v=(2,-2,1,0)
        return J(compose(u,m),0,at(u,j,5)) ^ F(compose(v,m),0,at(v,j,5))
    if j==5:return zero(compose(scale(5),m))
    if j==0:return zero(m)
    if j>2:return F(compose(scale(-1),m),0,5-j)
    w=recip(6 if j==1 else -6)
    return {('b' if j==1 else 'c',min(normalize(*m),compose(w,m)))}

def J(m,i,j):
    return F(m,i,j)^F(compose(scale(2),m),at(scale(2),i,3),at(scale(2),j,5))

def row(n,m):
    valid(m)
    if n==0:
        return (F(m,0,1)^F(compose((-1,0,1,1),m),0,2)
                ^op('E',compose((2,3,0,1),m))^op('D',compose((2,3,1,1),m)))
    if n<=24:
        i,j=divmod(n-1,6)
        r=J(m,i,j)
        for t in ((1,-1,0,1),(1,-1,1,0)):
            r^=F(compose(t,m),at(t,i,3),at(t,j,5))
        return r
    r=set()
    if 25<=n<=28:
        for j in range(6):r^=F(m,n-25,j)
    else:
        assert 29<=n<=34
        for i in range(4):r^=F(m,i,n-29)
    return r

FIRST=[
 (0,(1,-2,0,1)),(0,(1,1,0,-1)),(9,(1,0,0,-1)),
 (10,(0,1,1,-1)),(15,(0,1,-1,1))]
SECOND=[
 (0,(0,1,1,-1)),(0,(0,2,1,0)),(0,(0,3,-1,0)),(0,(1,-1,0,1)),
 (0,(1,1,-1,0)),(0,(2,0,0,-1)),(0,(2,2,-1,-2)),(0,(3,0,-1,-2)),
 (8,(0,1,-1,-2)),(9,(0,1,-1,0)),(10,(0,1,-2,1)),(11,(1,-1,0,-1)),
 (12,(0,1,1,-2)),(12,(1,0,-1,2)),(15,(0,1,2,-1)),
 *[(j,(0,1,-1,2)) for j in range(25,34)],
 (29,(1,-2,0,-1)),(31,(0,1,-1,0)),(31,(1,0,-1,-2)),
 (32,(1,2,-1,0)),(33,(0,1,-1,1))]
def add(rows):
    r=set()
    for i,m in rows:r^=row(i,m)
    return r

def check():
    assert add(FIRST)==op('D',(2,-1,0,1))
    print('First certificate verified. D vanishes.')
    total=add(SECOND)^zero((4,-3,1,-1))^zero((1,3,1,2))
    total={k for k in total if k[0]!='D'}
    expect=set()
    for t in [(2,1,0,1),(4,-3,0,1),(1,-1,3,-1),(1,0,3,4)]:
        expect^=op('E',t)
    assert total==expect,(total,expect)
    assert len(SECOND)==29
    print('Second certificate verified. Two f terms and four E terms.')
    a=(11,-15,3,-4)
    assert compose(a,(1,3,1,2))==normalize(4,-3,1,-1)
    for x in (Q(-1,2),Q(0)):
        assert (4*x-3)/(x-1)==2*(x+3)/(x+2)
    print('Change of variables and complementary choices verified.')
if __name__=='__main__':
    assert __debug__
    check()
