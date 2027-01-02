"""Compare the trace product modulo Phi_N with a CRT primitive-basis expansion."""
from functools import cache,reduce
from operator import xor
from math import gcd,prod
from sympy import factorint,n_order,cyclotomic_poly,Symbol
from itertools import product

def check(n):
    factors=factorint(n)
    assert n%2 and max(factors.values())==1
    Q=tuple(factors)
    phi=prod(q-1 for q in Q)
    # Phi_N modulo two as a bit vector
    poly=cyclotomic_poly(n,Symbol('z'),polys=True)
    mod=sum((int(a)%2)<<i for i,a in enumerate(reversed(poly.all_coeffs())))
    assert mod.bit_length()==phi+1
    # Linear reduction by monomials. remainders[i] is Z^(phi+i) modulo Phi_N.
    remainders=[mod^(1<<phi)]
    for _ in range(n-phi+7):
        b=remainders[-1]<<1
        remainders.append(b^mod if b>>phi else b)
    mask=(1<<phi)-1
    def red(u):
        a=u&mask
        u>>=phi
        while u:
            b=u&-u
            a^=remainders[b.bit_length()-1]
            u^=b
        return a
    def add(it):return reduce(xor,it,0)
    D=set()
    j=1
    while j not in D:
        D.update([j,n-j]);j=2*j%n
    d=len(D)
    r=phi//d
    orders={p:int(n_order(2,p)) for p in Q}
    low={p:a&-a for p,a in orders.items()}
    piv={max(Q,key=low.get),min(Q,key=low.get)}
    assert (d//len({i%prod(piv) for i in D}))%2
    # A primitive monomial is represented by its actual exponent in [0,N).
    J={p:(n//p)*pow(n//p,-1,p) for p in Q}
    @cache
    def prim(a):
        zeros=[p for p in Q if a%p==0]
        return sum(1<<((a+sum(i*J[p] for i,p in zip(S,zeros)))%n)
                   for S in product(*(range(1,p) for p in zeros)))
    T=[None]*n
    for a in range(n):
        if T[a] is not None:continue
        orbit={a*g%n for g in D}
        u=add(prim(a*g%n) for g in D)
        direct=red(add(1<<(a*g%n) for g in D))
        assert red(u)==direct
        for i in orbit:T[i]=(u,direct)
    # The two methods use the product before and after normalizing the shifts.
    shifts=(4,-4,8,-8,1,-1,2,-2)
    test=clean=zero=cz=0
    for c in range(1,n//2+1):
        if gcd(c,n)!=1:continue
        test+=1
        a=next(s for s in shifts[:4] if gcd(4*c+s,prod(piv))==1)
        h=(4*c+a+sum(J[q] for q in Q if (4*c+a)%q==0))%n
        assert T[(4*c+a)%n][0]>>h&1
        A=add(T[(4*c+s)%n][0] for s in shifts)
        B=add(T[(i+j)%n][1] for i in (1,2) for j in (c,-c,4*c,-4*c))
        # red is linear and reduction of each individual T was checked above.
        assert add(T[(4*c+s)%n][1] for s in shifts)==B and bool(A)==bool(B)
        ok=all(len({i%(n//p) for i in (1,-1,2,-2,c,-c,4*c,-4*c)})==8 for p in Q)
        clean+=ok
        if not B:
            assert any(T[(4*c+s)%n][0]>>h&1 for s in shifts if s!=a)
            zero+=1
            cz+=ok
    assert 2*test==phi
    return n,r,test,zero,clean,cz

if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    rows=[check(n) for n in range(33,501,2) if max(factorint(n).values())==1]
    print('33..500 conductors',len(rows),'labels',sum(v[2] for v in rows))
    print('N r labels zero collision_free zero_collision_free')
    for n in (679,3*5*7*11,5*7*11*13,3*5*7*11*13,16385,65535):
        print(*check(n),flush=True)
