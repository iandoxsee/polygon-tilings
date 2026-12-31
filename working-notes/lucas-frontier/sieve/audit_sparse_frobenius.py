"""Finite checks for sparse-frobenius.md. Python 3.10+, standard library.
Ian Doxsee used Astra 6.3 extensively. These are tests, not asymptotic proofs.
"""
from math import gcd, prod
from random import Random

def primes(n):
    for p in range(2, n+1):
        if n % p == 0 and all(p % i for i in range(2, p)):
            yield p

def prime(n):
    return n > 1 and all(n % i for i in range(2, int(n**.5)+1))

def slices():
    cases = shared = phases = 0
    for n in range(3, 101):
        units = [j for j in range(1,n) if gcd(n,j)==1]
        for d in range(1, int(n**.5)+1):
            g = gcd(n,d)
            vset = [1+d*k for k in range(n) if gcd(n,1+d*k)==1]
            assert len(vset)==g*len(units)//sum(gcd(j,g)==1 for j in range(g))
            # Work with an actual primitive (nd)th root in a prime field.
            p = n*d+1
            while not prime(p):
                p += n*d
            factors = list(primes(n*d))
            z = next(x for x in range(2,p) if pow(x,n*d,p)==1
                     and all(pow(x,n*d//l,p)!=1 for l in factors))
            eta = pow(z,n,p)
            for v in range(1,n*d,d):
                X = pow(z,v,p)
                assert pow(X,n,p)==eta
                A = prod(1-pow(X,d*(n//l),p) for l in primes(n)) % p
                assert bool(A)==(v in vset)
            pairs = set()
            for u in units:
                if 2*u>=n:
                    continue
                if 2*(d*u%n)>n:
                    u = -u
                b,a = divmod(d*u,n)
                pair = a, pow(eta,b,p)
                assert a and pair not in pairs
                pairs.add(pair)
                for v in vset:
                    assert pair[1]*pow(z,v*a,p)%p==pow(z,v*d*u,p)
                    phases += 1
            cases += 1
            shared += g>1
    return cases,shared,phases

def clusters():
    rng = Random(146)
    count = 0
    for _ in range(5000):
        n = rng.randrange(11,250)
        w = rng.randrange(1,10)
        t = rng.randrange(1,13)
        if t*(w+1)>=n:
            continue
        T = sorted(rng.sample(range(n),t))
        # Find a gap, lift to the line, then split at every remaining gap.
        cut = next(i for i in range(t) if (T[i]-T[i-1]-1)%n >= w)
        lifted = T[cut:] + [x+n for x in T[:cut]]
        lo = -rng.randrange(w+1)
        seen = set()
        start = lifted[0]
        for i,x in enumerate(lifted):
            if i+1<t and lifted[i+1]-x<=w:
                continue
            interval = {(j+lo)%n for j in range(start,x+w+1)}
            assert len(interval)==x+w+1-start<=t*(w+1)
            assert not (interval & seen)
            seen.update(interval)
            if i+1<t:
                start = lifted[i+1]
        assert all((x+i+lo)%n in seen for x in T for i in range(w+1))
        count += 1
    return count

def filters():
    count = 0
    for P in range(1,7):
        for Q in range(-6,7):
            if not Q or gcd(P,Q)>1 or P*P in (Q,2*Q,3*Q,4*Q):
                continue
            U = [0,1]
            C = [1,1]
            old = set()
            for n in range(2,17):
                U.append(P*U[-1]-Q*U[-2])
                L = [C[i] for i in range(2,n) if n%i==0]
                C.append(abs(U[n])//prod(L))
                def valuations(x):
                    p = 2
                    while p*p<=x:
                        v = 0
                        while x%p==0:
                            x //= p
                            v += 1
                        if v:
                            yield p,v
                        p += 1
                    if x>1:
                        yield x,1
                fac = dict(valuations(abs(U[n])))
                J = prod(p for p,v in fac.items() if v%2 and p not in old
                         and (P*P-4*Q)%p)
                for mask in range(1<<len(L)):
                    l = prod(x for i,x in enumerate(L) if mask>>i&1)
                    sf = prod(p for p,v in valuations(C[n]*l) if v%2)
                    assert sf//gcd(sf,n*l)==J
                    count += 1
                old.update(fac)
    return count

if __name__=="__main__":
    print("slices, shared factors, phase evaluations",slices())
    print("cluster cuts",clusters())
    print("exact filters",filters())
