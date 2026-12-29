"""Integer certificates for quadratic descent. Python 3.10+, SymPy."""
from pathlib import Path
from ast import literal_eval
from math import gcd, prod, factorial, isqrt
from sympy import symbols, primerange, factorint, resultant, discriminant, cyclotomic_poly, Poly

ROWS = {
    # m: (generator of real Galois group, u, inverse of g)
    7:(2,3,2), 11:(2,3,2), 13:(2,3,2), 17:(3,3,2), 19:(2,3,5),
    21:(2,5,2), 23:(2,3,5), 33:(5,5,4), 35:(2,3,4), 39:(2,5,2)
}
z = symbols("z")
cert = {int(line.split()[0]):literal_eval(line.split(maxsplit=1)[1])
        for line in Path(__file__).with_name("gen.txt").read_text().splitlines()}


def degree(p,m):
    d = m//gcd(m,p)
    if d == 1:
        return 1
    return next(i for i in range(1,d) if pow(p,i,d) in (1,d-1))


def minkowski(m,h):
    # xi = z + z^-1. Trace polynomials T_i(xi)=z^i+z^-i.
    T = [2,z]
    for _ in range(2,h+1):
        T.append((z*T[-1]-T[-2]).expand())
    phi = Poly(cyclotomic_poly(m,z),z)
    R = phi.nth(h)+sum(phi.nth(h+i)*T[i] for i in range(1,h+1))
    assert R.as_poly(z).degree() == h
    d = int(discriminant(R,z))
    bound = isqrt(d*factorial(h)**2)//(h**h)
    targets = {p**degree(p,m) for p in primerange(2,bound+1) if p**degree(p,m)<=bound}
    known = set()
    for t,n,c in cert[m]:
        assert t in targets-known and len(c)==h
        elem = c[0]+sum(c[i]*T[i] for i in range(1,h))
        assert abs(resultant(R,elem,z))==n
        for b in known:
            while n%b==0:
                n//=b
        assert n==t
        known.add(t)
    assert known==targets
    return bound,len(targets)


def verify(m,a,u,w):
    units = [i for i in range(1,m//2+1) if gcd(i,m)==1]
    h = len(units)
    assert prod(factorint(m))==m and gcd(m,2*u*w)==1 and u%2
    assert degree(a,m)==h and gcd(a,m)==1
    q = max(factorint(m))
    d = m//q
    assert ((q-1)%d and (q+1)%d) or ((w-1)%d==0 or (w+1)%d==0)
    T = [pow(a,h//r,m) for r in factorint(h)]
    T = [min(t,m-t) for t in T]
    S = [1]
    for t in T:
        S += [(t*s)%m for s in S]
    def bit(x):
        return sum(j*x*u//m-j*x//m for j in units if 4*j>m)%2
    values = [sum(bit(x*s) for s in S)%2 for x in (1,w)]
    assert values[0]!=values[1]
    return h,*minkowski(m,h),T,values


def direct():
    counts = {m:0 for m in ROWS}
    for Q in list(range(1,402,2))+[29*41,29*41*13]:
        for P in range(4,261,4):
            if P*P<=4*Q or gcd(P,Q)>1:
                continue
            U=[0,1]
            for n in range(2,401):
                U.append(P*U[-1]-Q*U[-2])
            for m in ROWS:
                if any(b%2 and p%m in (1,m-1) for p,b in factorint(Q).items()):
                    continue
                for n in range(m,401,m):
                    if prod(factorint(n))!=m:
                        continue
                    b=U[n]
                    for old in [P*P-4*Q]+[U[n//p] for p in factorint(n)]:
                        while (g:=gcd(b,old))>1:
                            b//=g
                    assert isqrt(b)**2 != b, (P,Q,n,b)
                    if (P,Q,n)==(72,1189,35):
                        print("Example new part",b)
                    counts[m]+=1
    print("Direct recurrence tests",counts,"total",sum(counts.values()))


def prime_tests():
    count = 0
    for p in primerange(7,10001):
        for t in (2,3):
            def b(x,u):
                return sum(j*x*u//p - j*x//p for j in range(p//4+1,p//2+1))%2
            def nonconstant(u):
                first = b(t,u)^b(1,u)
                return any((b(t*x,u)^b(x,u))!=first for x in range(2,p))
            assert any(nonconstant(u) for u in range(3,2*p,2) if u!=p)
            count += 1
    print("Prime period tests passed",count)


if __name__ == "__main__":
    print("m degree Minkowski-floor targets generators real-bits")
    for m,args in ROWS.items():
        print(m,*verify(m,*args), flush=True)
    direct()
    prime_tests()
