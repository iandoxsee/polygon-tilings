"""Exact tests for the fourth-root and square-root norm formulas.
The e=0 branch and Q=-3 at e=1 are extra checks. The mod 3 test at
e>=2 gives sign (-1)^j, not always +1. Run with Python 3 and SymPy.
"""
from math import gcd, comb
from sympy import Poly, cyclotomic_poly, divisors, mobius, symbols, factorint
from functools import lru_cache
x = symbols("x")
pairs = [(8,3),(8,-3),(10,3)]

def trace_coeffs(s):
    f = Poly(cyclotomic_poly(s,x),x)
    j = int(f.degree())//2
    v = [int(f.nth(k)) for k in range(2*j+1)]
    c = [0]*(j+1)
    for k in range(j,-1,-1):
        c[k] = v[j+k]
        for i in range(k+1):
            v[j-k+2*i] -= c[k]*comb(k,i)
    assert not any(v) and abs(c[0])==1
    return c

@lru_cache(None)
def U(P,Q,n):
    if n==0: return 0
    if n==1: return 1
    if n==2: return P
    k=n//2
    a,b=U(P,Q,k),U(P,Q,k+1)
    return b*b-Q*a*a if n%2 else a*(2*b-P*a)

def homogeneous(P,Q,n):
    a=b=1
    for d in divisors(n):
        h=int(mobius(n//d))
        if h==1: a*=U(P,Q,d)
        if h==-1: b*=U(P,Q,d)
    assert a%b==0
    return a//b

def check(P,Q,e,s,c):
    j=len(c)-1
    delta=P*P-4*Q
    # D=A+B sqrt(R), with T=k sqrt(R)/3^l. Keep numerators exact.
    if e>=2:
        l=2**(e-2)
        R=-delta//4
        k=-2*U(P,Q,2*l)*(Q//3)**l
        denpow=l*j
    elif e==1:
        assert j%2==0
        R=-Q*(delta//4)
        l,k,denpow=1,2,j//2
    else:
        assert j%2==0
        R=Q
        l,k,denpow=1,P,j//2
    A=B=0
    for i,h in enumerate(c):
        term=h*k**i*R**(i//2)
        m=denpow-i*l
        if m<0:
            assert term%3**(-m)==0
            term//=3**(-m)
        else:
            term*=3**m
        if i%2: B+=term
        else: A+=term
    assert A*A-R*B*B==homogeneous(P,Q,2**e*s)
    if R>0: assert A>0
    if e>=2:
        assert R%3==2
        assert (A*A+R*B*B)%3==(-1)**j%3 and (2*A*B)%3==0
        assert A%2==1 and B%2==0
    else:
        assert R%3==0 and A%3
    if e==0: assert A%2==1 and B%2==0
    if P==10 and e in (1,2) and len(factorint(s))>=2:
        for t in range(13):
            if (t*t-R)%13==0:
                assert pow(A+B*t,6,13)==1
    return (A,B,R)

def chi13(v):
    return {1:1,12:-1}[pow(v,6,13)]

# Primitive 12th roots and their normalized Mobius factors.
for xi in (2,6,7,11):
    assert pow(xi,6,13)==12 and pow(xi,4,13)!=1
    for d in range(1,25):
        if gcd(d,6)>1: continue
        a=(pow(xi,d,13)-1)*pow(xi,-((d-1)//2),13)
        assert chi13(a)==chi13(xi-1)*(1 if d%12 in (1,11) else -1)

assert {(x*x+22*v*v)%8 for x in range(1,8,2) for v in range(8)}=={1,7}
assert all((11*r)%8 not in (1,7) for r in (1,7))
def eighth(P,Q,e,s,c):
    # i=1,-1 among primitive eighth roots. Product of the two
    # conjugate trace factors in Q(sqrt(2)). Use the quadratic
    # equation for their arguments with 3^l cleared.
    l=2**(e-3)
    j=len(c)-1
    H=(Q//3)**l*(2*U(P,Q,2*l+1)-P*U(P,Q,2*l))
    # Inputs u,v have u+v=H*sqrt(2), uv=H^2-2*9^l.
    B=H*H-2*9**l
    # Reduce 3^(lj) psi_s(u/3^l) to x+y*u mod u^2-H sqrt(2) u+B.
    def add(x,y): return (x[0]+y[0],x[1]+y[1])
    def mul(x,y): return (x[0]*y[0]+2*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
    x,y=(0,0),(0,0)
    for i in range(j,-1,-1):
        x,y=add((c[i]*3**(l*(j-i)),0),mul((-B,0),y)),add(x,mul((0,H),y))
    A,C=add(add(mul(x,x),mul((0,H),mul(x,y))),mul((B,0),mul(y,y)))
    assert A*A-2*C*C==homogeneous(P,Q,2**e*s)
    assert A>0 and A%3==1 and C%3==0

if __name__=='__main__':
    counts=[0,0,0,0]
    octets=0
    for s in list(range(5,171))+[175,245,289,385,625,1001]:
        if gcd(s,6)>1: continue
        c=trace_coeffs(s)
        for P,Q in pairs:
            for e in range(7):
                if e<=1 and (len(c)-1)%2: continue
                check(P,Q,e,s,c)
                if e>=3:
                    eighth(P,Q,e,s,c)
                    octets+=1
                counts[min(e,2)+int(e>=2 and (len(c)-1)%2)]+=1
    print('Norm checks e=0, e=1, e>=2 j even, e>=2 j odd:',counts)
    print('Eighth-root identities only:',octets)
    print('Local tests mod 2, 3, 8 and 13 passed with the indicated sign correction.')
