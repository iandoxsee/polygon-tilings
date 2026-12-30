"""Small independent checks for block-dichotomy.md. Python 3, SymPy.
Ian Doxsee used Astra 6.3 extensively. Keep assertions enabled.
"""
from math import gcd, prod
from sympy import factorint, primerange, isprime

def lucas(p,q,b,m=0):
    u = [0,1]
    while len(u)<=b:
        x = p*u[-1]-q*u[-2]
        u.append(x % m if m else x)
    return u

def exclusive(n,p,q,l):
    # At a witness the reduced trace is that of a primitive n-th root.
    # Chebyshev recurrence also works for order dividing l+1.
    z = (p*p*pow(q,-1,l)-2)%l
    t = [2,z]
    for j in range(2,n+1):
        t.append((z*t[-1]-t[-2])%l)
    assert t[n]==2 and 2 not in t[1:n]
    ids = [j for j in range(1, n//2+1) if gcd(j,n)==1]
    assert len(set(t[j] for j in ids))==len(ids)
    assert [j for j in ids if (p*p-q*(2+t[j]))%l==0]==[1]
    # The reduction matrix uses t[i*j]. An entry vanishes iff i*j = ±1.
    for j in ids:
        a = pow(j,-1,n)
        assert (p*p-q*(2+t[(j*a)%n]))%l==0
    return len(ids)

def old_or_new():
    count = [0]*4
    for p in range(1,5):
        for q in range(-4,5):
            if gcd(p,q)>1 or not q or p*p in [q,2*q,3*q,4*q]:
                continue
            u = lucas(p,q,65)
            c = [1]*66
            seen = set(factorint(abs(p*p-4*q)))
            for n in range(2,66):
                y = prod(c[d] for d in range(2,n) if n%d==0)
                c[n],rem = divmod(u[n],y)
                assert not rem
                new = {l for l,e in factorint(abs(u[n])).items() if e%2 and l not in seen}
                seen.update(factorint(abs(u[n])))
                if n<=12:
                    continue
                largest = max(factorint(n))
                w = {l for l,e in factorint(abs(c[n])).items() if e%2 and l not in (2,largest)}
                assert new==w
                for l in w:
                    assert (l-1)%n==0 or (l+1)%n==0
                    exclusive(n,p,q,l)
                count[0]+=1
                count[1]+=len(w)
                count[2]+=not new
                count[3]+=p*p<4*q
    print("indices / witness reductions / misses / complex indices",count)

def neighbors():
    # Test the simultaneous polynomial congruence including the possible return.
    counts = [0,0]
    for p,q in [(1,-1),(2,-1),(1,2),(3,4),(3,-4),(2,3)]:
        u = lucas(p,q,400)
        c = [1]*401
        for n in range(2,401):
            c[n]=u[n]//prod(c[d] for d in range(2,n) if n%d==0)
            fac=factorint(n)
            for r,e in fac.items():
                h=n//r**e
                if r==2 or h<=2:
                    continue
                d=prod((b-1)*b**(a-1) for b,a in fac.items())//2
                m=(p*p-4*q)*u[r-1]*u[r+1]
                hits=[s for s in (1,-1) if (r-s)%h==0]
                if hits:
                    assert m%c[h]==0
                    m//=c[h]
                    assert (c[n]-hits[0]*r*q**d)%c[h]==0
                assert (c[n]-q**d)%m==0
                counts[bool(hits)]+=1
    print("both neighbors / one exceptional order",counts)

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    old_or_new()
    neighbors()
    n,l = 607,3643
    q = -1422*8*prod(primerange(2,n+1))
    assert isprime(l) and isprime(n)
    u=lucas(1,q,n,l*l)
    assert u[n]==105*l and all(x%l for x in u[1:n])
    assert (1-4*q)%l and exclusive(n,1,q,l)==303
    print("607 passed", u[n])
