"""Check the quadratic norm descent with independent homogeneous evaluations.
Python 3.10+ and SymPy. These are tests, not a bound on all failures."""
from math import gcd
from sympy import Poly, cyclotomic_poly, divisors, mobius, symbols, totient
x = symbols('x')
# Negative squarefree radicand and 3T at l=1 with positive sign.
data = {(8,3):(-39,-29,-8), (8,-3):(-57,35,8), (10,3):(-66,-47,-10)}

def trace_polynomial(s):
    f = Poly(cyclotomic_poly(s,x), x)
    j = int(totient(s))//2
    psi = [0]*(j+1)
    # x^j (x+1/x)^e has coefficient binomial(e,b) at j-e+2b.
    from math import comb
    a = [int(f.nth(i)) for i in range(2*j+1)]
    for e in range(j,-1,-1):
        psi[e] = a[j+e]
        for b in range(e+1):
            a[j-e+2*b] -= psi[e]*comb(e,b)
    assert not any(a)
    for t in (1,-1):
        assert abs(sum(c*t**i for i,c in enumerate(psi)))==1
    return psi

def norm(P,Q,psi,l,sign):
    R,A,B = data[P,Q]
    H = (P*P-2*Q)*(Q//3)
    a,b = -1,0
    for _ in range(1,l):
        a,b,A,B = A,B,H*A-9*a,H*B-9*b
    A,B = sign*A,sign*B
    # Horner evaluation with denominator 3^l.
    a,b,den = 1,0,1
    for c in reversed(psi[:-1]):
        den *= 3**l
        a,b = a*A+R*b*B+c*den,a*B+b*A
    if (P,Q)==(10,3):
        assert any((a+i*b)%13 in {1,3,4,9,10,12} for i in (-5,5))
    if (P,Q)==(8,-3):
        assert a%2==1 and b%2==0
    return a*a-R*b*b

def homogeneous(n,P,Q):
    # Independently compute Phi_n(a,b) using the divisibility sequence.
    U = [0,1]
    for _ in range(2,n+1):
        U.append(P*U[-1]-Q*U[-2])
    num,den = 1,1
    for d in divisors(n):
        h = mobius(n//d)
        if h==1: num *= U[d]
        if h==-1: den *= U[d]
    assert num%den==0
    return num//den

count=0
for s in list(range(5,62))+[121,175,289]:
    if gcd(s,6)>1: continue
    psi=trace_polynomial(s)
    for e,f in [(0,1),(1,1),(2,1),(0,2),(1,3),(3,2)]:
        n=2**e*3**f*s
        for P,Q in data:
            assert norm(P,Q,psi,2**max(e-1,0)*3**(f-1),-1 if e else 1)==homogeneous(n,P,Q)
            count+=1
print('Quadratic norm and applicable local tests passed for',count,'cases.')
