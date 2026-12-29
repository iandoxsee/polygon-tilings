"""A Lucas input passing even the paired tests used at the four residues."""
from fractions import Fraction as F
from math import gcd
from sympy import divisors,mobius
from check_comparison import bit

P,Q,N,q=5831,8502022,7027801,241
s=11*q
D=N//s
k=33281
assert gcd(P,Q)==1 and Q%4==2 and P*P<4*Q and N==s*s


def atan_bounds(v):
    x=F(1,v)
    a=sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(6))
    return a,a+x**13/13


# Machin's identity and alternating Taylor bounds. The arguments lie in (0,1).
a,b=atan_bounds(5)
c,d=atan_bounds(239)
lo,hi=16*a-4*d,16*b-4*c
x,y=hi*k/N,lo*(k+1)/N
assert 0<x<y<1
assert (1-x**2/2)**2>F(P*P,4*Q)>(1-y**2/2+y**4/24)**2


def mod_term(j,m):
    # Binary powering of the companion matrix using X^2 = P X - Q.
    def mul(x,y):
        a,b=x
        c,d=y
        return ((a*c-Q*b*d)%m,(a*d+b*c+P*b*d)%m)
    z=(1,0)
    for t in bin(j)[2:]:
        z=mul(z,z)
        if t=='1':z=mul(z,(0,1))
    return z[1]


def val(j):
    x=mod_term(j,q**6)
    assert x
    v=0
    while x%q==0:
        v+=1
        x//=q
    return v


assert all(mod_term(i,q) for i in range(1,121)) and not mod_term(121,q)
assert sum(mobius(N//i)*val(i) for i in divisors(N))==1
trace=(P*P-2*Q)*pow(Q,-1,q)%q
assert trace==80


def local(m,r):
    a,b=2,trace
    for _ in range((N//m)%121):
        a,b=b,(trace*b-a)%q
    c=a
    a,b,u=2,c,1
    for _ in range((r//2)%121):
        u=(u+b)%q
        a,b=b,(c*b-a)%q
    return bit(u,q)


positions=[j for j in range(1,k+1) if gcd(j,N)==1]


def row(m,r):
    f=sum(j*r//m+j//m for j in positions)%2
    J=sum(2*pow(r,-1,N//w)>N//w for w in divisors(s))%2 if m==N else 0
    return f,J,local(m,r)


def passes(m,r):
    return sum(row(m,r))%2==0


half=(s+1)//2
quarter=pow(4,-1,s)
for t in [1,-1,2,-2,half,-half,quarter,-quarter]:
    assert passes(s,t%s+s*(1-t%s%2))
print('N',N,'k',k,'old prime',q,'first at 121, all selected lower tests pass')
print('r, real bit, reference bit, old bit, real bit downstairs, old bit downstairs')
for t in [1,-1,half,-half]:
    r=1+((t*half%s)*2)*D
    for v in [r,2*r+N]:
        top,low=row(N,v),row(N//q,v)
        print(v,*top,low[0],low[2])
        assert top[2]==low[2] and sum(top)%2==sum(low)%2==0
for r in range(3,100,2):
    if gcd(N,r)==1 and not passes(N,r):
        assert r==5 and row(N,r)==(0,0,1)
        print('Additional test',r,'at N gives',*row(N,r))
        break
else:raise AssertionError
