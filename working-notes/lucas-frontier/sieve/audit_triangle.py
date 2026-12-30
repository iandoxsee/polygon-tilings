"""Sign and digit checks for the extra triangle in cycle.md."""
from fractions import Fraction
from audit_one_unit import Q, one, z, eq, mul, divmod2
from audit_plus import invmod

indices = (2,3,4,5,15)
cuts = sorted({Fraction(i,n) for n in (*indices,6,24) for i in range(n//2+1)})
for u,v in zip(cuts,cuts[1:]):
    t=(u+v)/2
    if sum(j*t//1 for j in indices)%2:
        assert (6*t<1) != (6*min(4*t%1,-4*t%1)<1)

x=Q(2)
E=[z,x]
for _ in range(14):
    E.append(x*E[-1]+E[-2])
L=sum((sum(E[1:j],z)*E[j].inv() for j in indices),z)
A=(one+x).inv()
B=(one+E[4]).inv()
a=A+A*A
b=B+B*B
g=Q(0xd,0x1e)
eq(g+g*g,L*(one+a+b))
eq(L*(a+b),Q(0x3c1,0xf5a))
eq(L*a*a*(one+E[4]*(x+E[4]).inv()+a)+g*(one+A),Q(0x136,0x395))

mod=0x4504014
assert not divmod2(mod,0x395)[1] and not divmod2(mod,0xf5a)[1]
assert not mod&0xaaaaaaa
e,f,psi=0,2,1
out={}
for i in range(1,241):
    psi^=f
    p=2*i+1
    if p%6==1 and p%5:
        log=mul(invmod(psi,mod),(psi&0xaaaaaaa)>>1)
        def bit(a,b):
            return divmod2(mul(a,log),b)[1]>>(b.bit_length()-2)
        pair=(bit(0x136,0x395),bit(0x3c1,0xf5a))
        assert out.setdefault(p%120,pair)==pair
    e,f=f,divmod2((f<<1)^e,mod)[1]
assert (e,f,psi)==(0,2,1)
for pair in [(0,0),(1,0),(0,1),(1,1)]:
    print(pair,sorted(p for p in out if out[p]==pair))
