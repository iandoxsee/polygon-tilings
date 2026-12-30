"""Finite checks of the sign projection and self-pairing arguments.
Python 3 + SymPy. No claim about the largest failing index."""
from sympy import primerange, primitive_root, totient, divisors, cyclotomic_poly, Poly, symbols
from math import gcd, acos, pi
def rem(a,b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a
def poly_gcd(a,b):
    while b: a,b=b,rem(a,b)
    return a
def rotate(x,t,d):
    return (x << t | x >> (d-t)) & ((1<<d)-1)
def rank(x,d):
    return d+1-poly_gcd(x,(1<<d)+1).bit_length()
def bits(l):return sum(int(a)<<i for i,a in enumerate(l))
def signature(q):
    d=q//2
    g=int(primitive_root(q))
    if g%2==0:g+=q
    xs=[pow(g,i,q) for i in range(d)]
    row=bits(g*x//q%2 for x in xs)
    G=poly_gcd(row,(1<<d)+1)
    t=next(int(i) for i in divisors(d) if rem((1<<int(i))+1,G)==0)
    return d,g,xs,row,t
def check(q):
    d,g,xs,row,t=signature(q)
    def v(x):return min(x%q,-x%q)
    delta=d-rank(row,d)
    # Probe the whole orthogonal space on small examples.
    if delta<=10:
        G=poly_gcd(row,(1<<d)+1)
        a=(1<<d)+1
        b=0
        while a:
            s=a.bit_length()-G.bit_length()
            assert s>=0
            a ^= G<<s
            b ^= 1<<s
        for t0 in range(1<<delta):
            X=0
            for i in range(delta):
                if t0>>i&1:X^=b<<i
            X=bits(X>>(-i%d)&1 for i in range(d))
            assert all((X&rotate(row,i,d)).bit_count()%2==0 for i in range(d))
            assert rotate(X,t,d)==X
    tests=0
    # Compare actual trace signs to the short interval expression.
    for k in [5,7,11,35,55,77]:
        if gcd(k,q)>1:continue
        E=divisors(k)
        for P,Q in [(1,3),(3,5),(5,7),(1,5)]:
            for sig in (-1,1):
                u=sig*(P*P/Q-2)
                beta=acos(u/2)/(2*pi)
                ref=1 if (sig*Q)%4==3 else -1
                cutoff=q//(6 if ref==1 else 3)
                a=bits(sum((v(e*x)<=int(q*min((e*beta)%1,1-(e*beta)%1))) ^ (v(e*x)<=cutoff) for e in E)%2 for x in xs)
                # Direct sign count using primitive k-th roots in the product.
                b=bits(sum((min(y,q*k-y)<q*k*beta) ^ (min(y,q*k-y)<q*k/(6 if ref==1 else 3)) for j in range(k) if gcd(j,k)==1 for y in [(k*x+q*j)%(q*k)])%2 for x in xs)
                assert a==b,(q,k,P,Q,sig)
                tests+=1
    return tests
if __name__=='__main__':
    print(sum(check(q) for q in primerange(7,250)),'trace projections checked')

def extended():
    # Direct product sign counts vs. a separate Möbius calculation with
    # vanishing reference prefixes, including the exceptional factor 3.
    from fractions import Fraction
    n=0
    for q in primerange(7,110):
        for k in (3,5,15,21,35,105):
            if k%q==0:continue
            E=list(map(int,divisors(k)))
            J=[j for j in range(1,k) if gcd(j,k)==1]
            def fold(t,m):return min(t%m,-t%m)
            def word(v):
                a,b=v.numerator,v.denominator
                for x in range(1,q//2+1):
                    direct=sum(b*fold(k*x+q*j,q*k)<a*q*k for j in J)%2
                    projected=sum(b*fold(e*x,q)<fold(e*a,b)*q for e in E)%2
                    assert direct==projected,(q,k,x,v)
            for v in (Fraction(1,3),Fraction(1,6),Fraction(0),Fraction(1,2),
                      Fraction(112,997),Fraction(454,997),Fraction(329,997)):
                word(v)
                n+=1
    return n
if __name__=='__main__':print(extended(),'rational-angle projection checks')
