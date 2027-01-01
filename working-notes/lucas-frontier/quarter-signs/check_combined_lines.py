"""Integer audit of combined-lines.md. Run with Python 3.10+."""
from math import gcd, isqrt
from fractions import Fraction
from itertools import combinations

def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n)+1))

def chi(x, l):
    a = pow(x, (l-1)//2, l)
    return -1 if a == l-1 else a

def score(g, p, q, l):
    return chi((g-1)*(pow(g,p*q,l)-1)*(pow(g,p,l)-1)*(pow(g,q,l)-1),l)

def direct():
    cases = old = 0
    ps = [p for p in range(5, 50) if prime(p)]
    for P,Q in [(2,-1),(10,1),(18,5),(1,2),(1,3),(4,7)]:
        u = [0,1]
        for _ in range(2,2501):
            u.append(P*u[-1]-Q*u[-2])
        for p,q in combinations(ps,2):
            v,r = divmod(u[p*q],u[p]*u[q])
            assert r == 0
            if v%q == 0:
                old += 1
                assert q%p in (1,p-1)
            assert v%p
            for l in range(5,130,4):
                if not prime(l) or Q%l == 0:
                    continue
                roots = [x for x in range(1,l) if (x*x-P*x+Q)%l == 0]
                if len(roots)!=2: continue
                g = roots[0]*pow(roots[1],-1,l)%l
                if pow(g,p*q,l)==1: continue
                assert chi(v,l)==score(g,p,q,l)
                cases += 1
    print("Recurrence comparisons",cases,"old primes observed",old)

def reflect():
    count = families = 0
    for R in (43, 79, 97):
        s = 4
        l = R*s+1
        assert prime(l) and prime(R)
        g = next(t for t in range(2,l) if pow(t,2*R,l)!=1 and pow(t,4,l)!=1)
        gamma = pow(g,R*pow(R,-1,s),l)
        zeta = g*pow(gamma,-1,l)%l
        assert pow(gamma,2,l)==l-1 and pow(zeta,R,l)==1 and zeta!=1
        for A in range(-5,6):
            for B in range(1,5):
                if not A or gcd(A,B)!=1: continue
                for a in (1,3,5):
                    for b in (1,3,7):
                        h=B*b-A*a
                        if h%R==0 or (abs(A)==B and h%4): continue
                        u,v = -a*pow(B,-1,R)%R,-b*pow(A,-1,R)%R
                        U,V = pow(gamma,a,l),pow(gamma,b,l)
                        families += 1
                        for x in range(R):
                            if x in (u,v): continue
                            t = s*(x*pow(s,-1,R)%R)
                            tr = s*((u+v-x)*pow(s,-1,R)%R)
                            p,q = a+B*t,b+A*t
                            pr,qr = a+B*tr,b+A*tr
                            assert (p*q-pr*qr)%(l-1)==0
                            z = pow(zeta,x-u,l)
                            prod = ((U*pow(z,B,l)-1)*(V*pow(z,A,l)*pow(zeta,A*(u-v),l)-1)
                                    *(U*pow(z,-B,l)*pow(zeta,B*(v-u),l)-1)*(V*pow(z,-A,l)-1))
                            assert chi(prod,l)==score(g,p,q,l)*score(g,pr,qr,l)!=0
                            count += 1
    print("Reflections",count,"across",families,"affine residue classes")

def twisted():
    tests=[l for l in range(17,33,4) if prime(l)]
    assert len(tests)>=2
    labels=set()
    for l in tests:
        for w,c in [(1,1),(2,1),(-3,4)]:
            for t in range(l-1):
                assert sum(score(3,j,2*j+1,l)*chi(w*j+c,l)
                           for j in range(t,l*(l-1),l-1))==0
        freqs = {Fraction(i,l*(l-1)) for i in range(1,l*(l-1)) if i%l}
        assert not labels & freqs
        labels |= freqs
    assert min(b-a for a,b in zip(sorted(labels),sorted(labels)[1:]))>=Fraction(1,32**4)
    print("Centered twist tests",tests,"separated frequencies",len(labels))

if __name__=='__main__':
    assert __debug__
    direct()
    reflect()
    twisted()
