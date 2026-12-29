"""Period test and independent floor checks for dualproj.md. Requires SymPy."""
from math import gcd
from random import Random

from sympy import factorint, primerange, primitive_root


def periods(p):
    """Extra periods of V modulo the span of the constant and Legendre bits."""
    h = p//2
    mask = (1 << (2*h))-1
    v = int(primitive_root(p))
    labels = [1]
    for i in range(1, 2*h):
        labels.append(labels[-1]*v % p)
    idx = {u:i for i,u in enumerate(labels)}

    def T(b,r):
        i = idx[r % p]
        return (b >> i) ^ ((b << (p-1-i)) & mask)

    H = int(''.join(str(int(x>h)) for x in labels[::-1]),2)
    I = int(''.join(str(int(labels[-i]>h)) for i in reversed(range(2*h))),2)
    U = I ^ T(I,2)
    generators = [labels[h//ell] for ell in factorint(h)]
    allowed = (0,mask,mask//3,2*(mask//3))
    A = B = V = 0
    for g in range(h):
        for e in (0,1):
            if e:
                B ^= T(H,g-h)
                V ^= T(I^A,g-h)
            if g>0:
                for r in generators:
                    if T(V,r)^V in allowed:
                        yield (g,e,r)
        A ^= T(H,g+1)
        V ^= T(U^B,g+1)


def audit_periods(p):
    """Independent modulus arithmetic, all possible nontrivial shifts."""
    h = p//2

    def H(x):
        return int(x%p > h)

    def I(x):
        return H(pow(x,-1,p))

    found = set()
    for g in range(1,h):
        for e in (0,1):
            F = [0]
            for x in range(1,p):
                first = sum(I(i*x)+I(2*i*x) for i in range(1,g+1))
                second = sum(I(j*x)+sum(H(i*j*x) for i in range(1,g+1))
                             for j in range(-h,-h+g+e))
                F.append((first+second)%2)
            for r in range(2,h+1):
                values = {(pow(x,h,p),F[x]^F[r*x%p]) for x in range(1,p)}
                if len(values)==2:
                    found.add((g,e))
    assert found=={(g,e) for g,e,_ in periods(p)}
    return len(found)


def check_remaining(p,digits):
    """Try all oriented vectors from two prefixes using (3) and (4)."""
    h = p//2
    grid = range(1,p)
    H = [int(x>h) for x in range(p)]
    I = [0]+[H[pow(x,-1,p)] for x in grid]
    L = [int(pow(x,h,p)!=1) for x in range(p)]

    def constant(f):
        bit = f(1)%2
        return all(f(x)%2==bit for x in range(2,p))

    for d in range(2,p-1):
        D = [H[i]^H[d*i%p] for i in range(p)]
        P = [I[i]^I[d*i%p] for i in range(p)]
        for u in range(p):
            for v in range(p):
                A = [int(i<=u)^int(i*d%p<=v) for i in range(p)]
                for E in (0,1):
                    if not constant(lambda x: E*L[x]+sum(A[z]*H[x*z%p] for z in grid)):
                        continue
                    for g,e in digits:
                        if not constant(lambda x: E*L[x]+P[x]+sum(A[i*x%p] for i in range(1,g+1))):
                            continue
                        assert not constant(lambda x: P[x]+P[2*x%p]+sum(
                            A[i*x%p]^D[i*x%p] for i in range(-h,-h+g+e))), (p,d,u,v,E,g,e)


def audit_slopes(p,r,a,b,seed):
    """Check the identity before using any hypothesis from the sign laws."""
    rng = Random(seed)
    N = p**a*r**b
    M = N//p
    h = p//2

    def H(x):
        return int(x%p>h)

    def I(x):
        return H(pow(x,-1,p))

    def J(s):
        return sum(2*pow(s,-1,N//w)>N//w for w in (1,p,r,p*r))%2

    positions = set([0,N//2,p*r//2,p*r-1,p*r])
    for j in range(p):
        u = (j*M)//2
        positions.update([max(0,u-1),u,min(N//2,u+1),rng.randrange(N//2)])
    positions = sorted(positions)
    rows = dict()
    for t in range(2,2*p,2):
        s = 1+t*M
        d = 2*s+N
        single = J(s)
        paired = single^J(d)
        base = both = 0
        start = 1
        for k in positions:
            for j in range(start,k+1):
                if gcd(j,N)!=1:
                    continue
                single ^= s*j//N % 2
                paired ^= (s*j//N+d*j//N) % 2
                base ^= t*j//p % 2
                both ^= (t*j//p+2*t*j//p) % 2
            start = k+1
            rows[k,-pow(t,-1,p)%p] = (single^base,paired^both)
    for k in positions:
        g,e = divmod(2*k//M,2)
        values = set()
        for x in range(1,p):
            actual = sum(rows[k,j*x%p][0] for j in range(-h,-h+g+e))
            actual += sum(rows[k,i*x%p][1] for i in range(1,g+1))
            expected = 0
            for y in (x,x*pow(r,-1,p)%p):
                expected += sum(I(i*y)+I(2*i*y) for i in range(1,g+1))
                expected += sum(I(j*y)+sum(H(i*j*y) for i in range(1,g+1))
                                for j in range(-h,-h+g+e))
            values.add((actual+expected)%2)
        assert len(values)==1,(p,r,a,b,k)
    return len(rows)


if __name__=='__main__':
    print("direct slope comparisons",sum(audit_slopes(p,r,a,b,17) for p,r,a,b in
       [(7,3,2,1),(7,3,3,2),(7,13,2,1),(11,5,2,1),(11,23,2,1),
        (13,7,2,1),(13,17,2,1),(17,3,3,1),(19,3,2,2),(29,7,2,1),
        (37,3,2,2),(41,5,2,1)]))
    print("direct periods through 43, exceptional digits",sum(audit_periods(p)
          for p in primerange(7,44)))
    count = 0
    for p in primerange(7,5001):
        pairs = list(periods(p))
        if pairs:
            print("prime and exceptional digit, bit, shift",p,pairs)
            check_remaining(p,{(g,e) for g,e,_ in pairs})
            print("none passes the two-prefix check")
        count+=1
    print("primes through 5000",count)
