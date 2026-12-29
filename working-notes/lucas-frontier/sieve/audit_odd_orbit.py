"""Check the concrete t=7 rows and build t=9 certificates by CRT. Python 3."""
from math import gcd, isqrt, prod


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n)+1))


def factors(n):
    p, output = 2, {}
    while p*p <= n:
        while n % p == 0:
            n //= p
            output[p] = output.get(p, 0)+1
        p += 1
    if n > 1:
        output[n] = 1
    return output


def bit(x,l):
    y = pow(x, (l-1)//2, l)
    assert y in (1,l-1)
    return int(y != 1)


def terms(P,Q,N):
    u = [0,1]
    for i in range(2,N+1):
        u.append(P*u[-1]-Q*u[-2])
    return u


def cyc(u,n,ps):
    # Compute numerator and denominator separately.
    d = [(n,0)]
    for p in ps:
        d += [(j//p, 1-b) for j,b in d]
    a,b = [prod(u[j] for j,k in d if k == b) for b in [0,1]]
    assert a%b == 0
    return a//b


def direct(u,n,ps,D):
    a = abs(u[n])
    old = abs(D)*prod(u[n//p] for p in ps)
    while (d := gcd(a,old)) > 1:
        a //= d
    return isqrt(a)**2 != a


def table(P,Q,L,expected):
    u = terms(P,Q,1500)
    D = P*P-4*Q
    assert abs(u[7]) == prod(L) and gcd(7*Q*D,prod(L)) == 1
    units = (1,2,4)
    for l,word in zip(L,expected):
        assert prime(l) and l%8 == 1
        assert tuple(bit(u[i]*u[8]**i,l) for i in units) == word
    detected = hit = 0
    for n in range(3,len(u)):
        ps = factors(n)
        if any(p%7 not in (2,3,4,5) for p in ps):
            continue
        C = cyc(u,n,ps)
        m = prod(ps)
        j = (n//m)*pow(m,-1,7) % 7
        i = units.index(j if j in units else 7-j)
        result = [bit(C,l) for l in L]
        assert result == [(f[i]+sum(f))%2 for f in expected]
        assert result[0] == result[1] and any(result)
        detected += 1
        q = max(ps)
        rem = n//q**ps[q]
        syms = [bit(q,l) for l in L]
        if (q-1)%rem and (q+1)%rem or syms[0]!=syms[1] or not any(syms):
            assert direct(u,n,ps,D)
            hit += 1
    print((P,Q), "character checks, direct witnesses",detected,hit)


def crt(pairs):
    M = prod(l for l,x in pairs)
    return sum((M//l)*pow(M//l,-1,l)*x for l,x in pairs) % M


def nine():
    G = [1,2,4,5,7,8]
    tests = []
    for l in range(73,50000,72):
        if not prime(l):
            continue
        z = next(g for g in range(2,l) if pow(g,9,l)==1 and pow(g,3,l)!=1)
        E = lambda j:(pow(z,j,l)-pow(z,-j,l))*pow(z-pow(z,-1,l),-1,l)
        f = {j:bit(E(j),l) for j in G}
        if f[4]==0 or (tests and f!=tests[0][2]):
            continue
        tests.append((l,z,f))
        if len(tests)==7:
            break
    assert len(tests)==7
    checks = 0
    for fixedP in [True,False]:
        pairs = []
        rows = G+[1]
        for (l,z,f),v in zip(tests,rows):
            tr = (pow(z,v,l)+pow(z,-v,l))%l
            pairs.append((l,pow(tr,-2,l) if fixedP else tr))
        x = crt(pairs)
        P,Q = (1,x) if fixedP else (x,1)
        assert (P*P<4*Q)==fixedP
        u = terms(P,Q,320)
        for n in range(3,len(u)):
            ps = factors(n)
            if any(p==3 or p*p%9==1 for p in ps):
                continue
            s = n//prod(ps)
            C = cyc(u,n,ps)
            w = tests[0][2]
            for p in ps:
                w = {j:w[j]^w[p*j%9] for j in G}
            b = [bit(C,l) for l,z,f in tests]
            assert any(b) and b[0]==b[-1] and b==[w[v*s%9] for v in rows]
            checks += 1
    print("order-nine test primes", [l for l,z,f in tests], "checks",checks)


if __name__=='__main__':
    table(37,5,[281,5209,1721],[(1,1,0),(1,1,0),(0,1,0)])
    table(22,225,[41,113,3137],[(1,1,0),(0,0,1),(0,1,1)])
    nine()
