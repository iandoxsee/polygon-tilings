"""Folded rank check by direct binary elimination. Python 3.10+."""
from math import gcd

def dist(m,x):
    return min(x%m,-x%m)

def orbit_data(m,g):
    seen=set()
    for x in range(1,m//2+1):
        if x in seen:continue
        y=x;e=0
        while dist(m,y) not in seen:
            seen.add(dist(m,y));e+=1
            y=g*y%m
        assert dist(m,y)==x
        yield m//gcd(m,x),e,1 if y==x else -1

def predicted(m,q):
    if q==3:
        n=m
        while n%3==0:n//=3
        return int(n<m)+sum(1 for _ in orbit_data(n,3))
    total=0
    for d,e,sign in orbit_data(m,2):
        order=2**e-sign
        g=gcd(order,3)
        assert order%d==0
        total+=(1 if g==1 else 2 if order%(3*d)==0 else 0)
    return total

def row(m,q,v):
    out=0
    for x in (1+v,1-v,v,3*v) if q==3 else (1+v,1-v,2*v,4*v):
        y=dist(m,x)
        if y:
            out^=1<<y
    return out

def direct(m,q):
    piv={}
    for v in range(1,m//2+1):
        w=row(m,q,v)
        while w and w.bit_length() in piv:
            w^=piv[w.bit_length()]
        if w:piv[w.bit_length()]=w
    return m//2-len(piv)

def lower(r,q):
    # Folded lower equations with g and M free, so rejection implies
    # inconsistency for the original lower system at every inverse.
    def f(v):return v%r%2
    def H(v):return sum(f(c*pow(v,-1,r))<<c for c in range(1,r//2+1))
    b=r//q
    piv={};bad=0
    for v in range(2,r//2+1):
        w=row(r,q,v) ^ (dist(r,v)>b) ^ (dist(r,v)>1)
        t=H(1+v)^H(1-v)
        while w and w.bit_length() in piv:
            c,d=piv[w.bit_length()]
            w^=c;t^=d
        if w:piv[w.bit_length()]=w,t
        else:bad|=t
    return r//2-bad.bit_count()

def verify_columns(m,q):
    for v in range(2,m//2+1):
        for j in range(1,m):
            if gcd(j,m)>1: continue
            def B(u):return (((u-1)*j+m//q)//m+u*j//m)%2
            def g(t):return ((t*j%m)^(t%m))%2
            z=g(1+v)^g(1-v)^((dist(m,v)>m//q)^(dist(m,v)>1))
            z^=(g(v)^g(3*v)) if q==3 else (g(2*v)^g(4*v))
            if q==3 and m%3==0:z^=int(v*j%m==m//3)^int(v==m//3)
            assert z==B(1+v)^B(1-v),(m,q,v,j)

if __name__=='__main__':
    for m in range(3,1201,2):
        for q in (3,4):
            assert direct(m,q)==predicted(m,q),(m,q,direct(m,q),predicted(m,q))
            if m<=105:verify_columns(m,q)
    print('Rank agreement at both cutoffs for every odd modulus from 3 to 1199')
    print('Column identities checked for every odd modulus from 3 to 105')
    for q in (3,4):
        primes=[r for r in range(5,501,2) if all(r%d for d in range(2,int(r**.5)+1))]
        print('Denominator',q,'lower rejection at all labels:',[r for r in primes if not lower(r,q)])

def raw_check(r,q):
    # Confirm exclusions against the unfurled prime-level inverse targets and
    # the original floors. Test all nonzero parameter residues and both cuts.
    T={u:sum(((2*pow(u*l,-1,r)>r) ^ (2*pow(l,-1,r)>r)) << l
             for l in range(1,r)) for u in range(2,r)}
    for b in (r//q,r-1-r//q):
        piv={};bad=0
        for u,t in T.items():
            w=sum((((((u-1)*j+b)//r)^(u*j//r))&1)<<j for j in range(1,r))
            while w and w.bit_length() in piv:
                c,d=piv[w.bit_length()]
                w^=c;t^=d
            if w:piv[w.bit_length()]=w,t
            else:bad|=t
        assert bad==(1<<r)-2,(r,b)

if __name__=='__main__':
    for q,primes in [(3,[41,193,307,433]),(4,[19,31,43,127,251,257,283,331,337,397])]:
        for r in primes:raw_check(r,q)
    print('All 14 listed prime-level exclusions agree with original floors at both cutoffs')

def boundary_check(r,l,q):
    piv={}
    for v in range(1,r//2+1):
        for w in (row(r,q,v),(1<<v)^(1<<dist(r,l*v))):
            while w and w.bit_length() in piv:
                w^=piv[w.bit_length()]
            if w:piv[w.bit_length()]=w
    assert len(piv)==r//2,(r,l,q)

if __name__=='__main__':
    for r in range(5,200,2):
        if all(r%d for d in range(2,int(r**.5)+1)):
            for l in range(2,r-1):
                for q in (3,4):boundary_check(r,l,q)
    print('Boundary uniqueness checked for every prime below 200 and every scaling other than 0, +1, -1')
