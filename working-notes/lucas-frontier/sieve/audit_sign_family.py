"""Independent modular checks for the two-inert-prime test. Python 3."""
from itertools import product, combinations
from math import prod

def U(P, d, m):
    # Apply the companion matrix by repeated squaring.
    a,b,c,f = P%m, -3%m, 1, 0
    x,y = 1,0
    while d:
        if d&1:
            x,y = (a*x+b*y)%m, (c*x+f*y)%m
        a,b,c,f = (a*a+b*c)%m, b*(a+f)%m, c*(a+f)%m, (c*b+f*f)%m
        d >>= 1
    return y

def symbol(P, powers, m):
    # Direct product for the cyclotomic factor, without T or a sign table.
    n = prod(p**e for p,e in powers.items())
    val = 1
    primes = list(powers)
    for size in range(len(primes)+1):
        for subset in combinations(primes,size):
            d = n//prod(subset)
            val = val*pow(U(P,d,m), (-1)**size, m)%m
    return pow(val,(m-1)//2,m)

def r(p):
    return next(j for j in range(3) if (p-5**j)%18==0 or (p+5**j)%18==0)

count = hits = 0
for P in [10,160]:
    assert P%17 in (10,7)
    for a,e in product(range(1,5),[1,8]):
        for bs in product([0,1,2],repeat=4):
            k = {p:b for p,b in zip((7,13,19,31),bs) if b}
            pred = all(r(p) for p in k) and (a+sum((b+1)*r(p) for p,b in k.items()))%3!=2
            assert symbol(P,{17:e,**k},5)==1
            assert symbol(P,{5:a,**k},17)==(16 if pred else 1)
            count += 1
            hits += int(pred)
print('predictions, conflicts:',count,hits)

# Check the unscaled norm and Frobenius calculation independently of
# existence of a global square, for both parities and discriminant signs.
from sympy import cyclotomic_poly, divisors, mobius, symbols, totient

x = symbols('x')
def trace_value(n, tr2, l):
    c = list(map(int, cyclotomic_poly(n,x,polys=True).all_coeffs()))
    j = len(c)//2
    # Pairs represent a+b*T in the residue field, T^2=tr2.
    val = (c[j],0)
    old, cur = (2,0), (0,1)
    for i in range(1,j+1):
        val = tuple((v+c[j-i]*u)%l for v,u in zip(val,cur))
        old, cur = cur, ((tr2*cur[1]-old[0])%l,(cur[0]-old[1])%l)
    return val

def mul(u,v,t,l):
    a,b=u
    c,d=v
    return (a*c+t*b*d)%l,(a*d+b*c)%l

def power(u,r,t,l):
    v=(1,0)
    while r:
        if r&1: v=mul(u,v,t,l)
        r,u=r//2,mul(u,u,t,l)
    return v

from math import gcd
cases = {}
for P,Q in [(1,5),(10,3),(8,-3),(3,-2),(1,7),(1,2),(7,5)]:
    delta=P*P-4*Q
    for sig in [1,-1]:
        for l in [5,7,11,13,17,19]:
            if Q%l==0: continue
            t=(P*P if sig==1 else -delta)*pow(Q,-1,l)%l
            if pow(t,l//2,l)!=l-1: continue
            for h in [3,5,7,9,15]:
                if h%l==0: continue
                n=h if sig==1 else 2*h
                def u(d):
                    a,b=1,0
                    for i in range(d): a,b=P*a-Q*b,a
                    return b
                ch=prod(pow(u(d),int(mobius(n//d)),l) for d in divisors(n)
                        if mobius(n//d))%l if all(u(d)%l for d in divisors(n)) else 0
                if not ch: continue
                A=trace_value(h,t,l)
                j=int(totient(h))//2
                assert (A[0]**2-t*A[1]**2)%l==ch*pow(-sig*Q,-j,l)%l
                T=trace_value(l*h,t,l)
                assert T==power(A,l-1,t,l)
                z=power(T,(l+1)//2,t,l)
                assert z[1]==0 and z[0]*pow(Q,j*(l//2),l)%l==pow(ch*(-sig)**j,l//2,l)
                key=(sig,delta>0)
                cases[key]=cases.get(key,0)+1
assert len(cases)==4
print('unscaled norm and Frobenius checks (sign, real roots):', cases)
