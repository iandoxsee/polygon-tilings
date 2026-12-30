"""Independent orbit membership check, Python 3.10+ (standard library).

Ian Doxsee used Astra 6.3 extensively. This verifies group-algebra
membership only. Sign recovery and the elliptic descent are separate.
Run python3 verify_orbit_rows.py beside orbit_quartets.txt, or give the
path to that file as the single argument.
"""
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path
import sys


def factors(x):
    primes = []
    p = 2
    while p*p <= x:
        if x%p == 0:
            primes.append(p)
            while x%p == 0:
                x //= p
        p += 1
    if x > 1:
        primes.append(x)
    return primes


def prime(x):
    return x >= 2 and all(x%i for i in range(2,isqrt(x)+1))


def local_generators(n):
    """CRT generators, odd lifts, one for each prime coordinate."""
    for p in factors(n):
        orders = [(p-1)//q for q in factors(p-1)]
        a = next(i for i in range(2,p) if all(pow(i,e,p)!=1 for e in orders))
        stride = 2*(n//p)
        yield 1 + stride*((a-1)*pow(stride,-1,p)%p)


def auxiliary_roots(n, count):
    if count:
        for i in range(1,50):
            l = 4*n*i + 1
            if not prime(l):
                continue
            # A primitive n-th root, without computing a generator modulo l.
            for a in range(2,l):
                z = pow(a,4*i,l)
                if all(pow(z,n//p,l)!=1 for p in factors(n)):
                    yield l,z
                    break
            count -= 1
            if not count:
                return


class Span:
    def __init__(self):
        self.pivots = {}

    def reduce(self,x):
        while (v := self.pivots.get(x & -x)):
            x ^= v
        return x

    def add(self,x):
        x = self.reduce(x)
        if x:
            self.pivots[x & -x] = x
        return x


def fixed_free(primes):
    """Inertia/Frobenius wedges in exterior square of the sign quotient."""
    pairs = list(combinations(range(len(primes)),2))
    def wedge(i,x):
        return sum(1<<k for k,(a,b) in enumerate(pairs)
                   if (a==i and x[b]) or (b==i and x[a]))
    span = Span()
    for i,p in enumerate(primes):
        # Quotient out (-1) wedge e_i, then use Frobenius away from p.
        span.add(wedge(i,[q%4==3 for q in primes]))
        span.add(wedge(i,[pow(p,(q-1)//2,q)==q-1 for q in primes]))
    return len(span.pivots)==len(pairs)


def orbit(n,extra):
    primes = factors(n)
    assert n == prod(primes) and len(primes)>1 and gcd(n,6)==1
    # Match where the original certificate invokes the fixed-space test.
    good = fixed_free(primes) and (len(primes)==2 or n in (595,665))
    # Reverse order from the primary verifier. Each position labels {x,-x}.
    X = [x for x in range(n//2,0,-1) if gcd(x,n)==1]
    d = len(X)
    labels = {s*x%n:i for i,x in enumerate(X) for s in (-1,1)}
    generators = list(local_generators(n))
    def bit(a):
        return 1 << labels[a%n]

    # A translation-stable span generated from a small collection of seeds.
    # Moving all generating vectors generates all conjugate rows by linearity.
    permutations = {}
    def shift(g,v):
        if g not in permutations:
            permutations[g] = [bit(g*x) for x in X]
        perm = permutations[g]
        out = 0
        while v:
            t = v & -v
            out |= perm[t.bit_length()-1]
            v -= t
        return out

    span = Span()
    def insert(seed):
        todo = [seed]
        while todo:
            v = span.add(todo.pop())
            if v:
                todo.extend(shift(g,v) for g in generators)

    twists = generators+[i*j%n for i,j in combinations(generators,2)]
    def use(seed,finite):
        if good:
            insert(seed)
            return
        # No cancellation on ordinary characters. Use permitted products of
        # differences directly, including the extra difference on the Lucas class.
        for g in twists:
            v = seed ^ shift(g*g%n,seed)
            if not finite or n!=221:
                v ^= shift(g,v)
            for h in generators:
                insert(v ^ shift(h,v))

    if good:
        # Sum over the odd-order subgroup. The translates give all its cosets.
        odd = d
        while odd%2==0:
            odd //= 2
        insert(sum(bit(x) for x in X if pow(x,odd,n) in (1,n-1)))

    roots = list(auxiliary_roots(n,extra))
    for f in range(2,n+1):
        if n%f:
            continue
        # E_ab(Z) = E_a(Z) E_b(Z^a). CRT generators and their translates
        # suffice. Lifts differing by f may introduce the constant sign row,
        # already killed by differences or in the span of the coset sums.
        for a in local_generators(f):
            if n!=221:
                sign = sum(1<<j for j,x in enumerate(X)
                           if (a*(x%f))%(2*f)>f)
                use(sign,False)
            for l,z in roots:
                w = pow(z,n//f,l)
                assert pow(w,f,l)==1
                row = 0
                for i,x in enumerate(X):
                    y = pow(w,x,l)
                    # Evaluate the entire real unit before taking its symbol.
                    u = (pow(y,(1-a)//2,l)*(1-pow(y,a,l))*pow(1-y,-1,l))%l
                    assert u
                    if pow(u,(l-1)//2,l)!=1:
                        row |= 1<<i
                use(row,True)
    return {x for x in X if not span.reduce(bit(1)^bit(x))}


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    path = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('orbit_quartets.txt')
    rows = [list(map(int,line.split())) for line in path.read_text().splitlines() if line.strip()]
    assert len(rows)==len({r[0] for r in rows})==113
    for n,extra,size,a,b,c,f in rows:
        J = orbit(n,extra)
        assert len({a,b,c,f})==4 and {a,b,c,f} <= J, (n,size,J)
        assert len(J)==size, (n,size,len(J))
    print("Orbit sizes and memberships verified for",len(rows),"quartets")
