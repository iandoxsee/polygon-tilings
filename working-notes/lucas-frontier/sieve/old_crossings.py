"""An actual Lucas cutoff passing the unpaired four-slope tests with an old prime."""
from math import gcd
from sympy import divisors
from check_comparison import bit,data

P,Q,N,q=61,6686,12321,37
s=111
D=N//s
norm,k=data(P,Q,N)
trace=(P*P-2*Q)*pow(Q,-1,q)%q
assert (k,trace)==(4661,23) and norm%(q*q)==q
assert gcd(P,Q)==1 and Q%4==2 and P*P<4*Q
x,y=0,1
for j in range(1,10):
    x,y=y,(P*y-Q*x)%q
    assert (x==0)==(j==9)


def local(m,r):
    # The trace at the place above q is trace(z^(N/m)).
    x,y=2,trace
    for _ in range(N//m):
        x,y=y,(trace*y-x)%q
    c=x
    x,y,total=2,c,1
    for _ in range(r//2):
        total=(total+y)%q
        x,y=y,(c*y-x)%q
    return bit(total,q)


def row(m,r):
    f=sum(j*r//m+j//m for j in range(1,k+1) if gcd(j,N)==1)%2
    J=sum(2*pow(r,-1,N//w)>N//w for w in divisors(s))%2 if m==N else 0
    return f,J,local(m,r)


def passes(m,r):
    return sum(row(m,r))%2==0


half=(s+1)//2
quarter=pow(4,-1,s)
for t in [1,-1,2,-2,half,-half,quarter,-quarter]:
    assert passes(s,t%s+s*(1-t%s%2))
print('N',N,'k',k,'old prime',q,'first at 9, all selected lower tests pass')
print('r, real bit, reference bit, old bit')
for t in [1,-1,half,-half]:
    r=1+((t*half%s)*2)*D
    for v in [r,2*r+N]:
        print(v,*row(N,v))
        assert passes(N,v)
r=1+(s-1)*D
assert r==12211
top=row(N,r)
low=row(N//q,r)
assert top==(1,0,1) and low==(0,0,1)
print('Extra level',N//q,'at',r,'gives',*low)
assert sum(top+low)%2==1
