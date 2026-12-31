"""Check consecutive cutoffs from split-four.md with polynomial traces over F2.
Python 3.10+, no packages. Ian Doxsee used Astra 6.3 extensively.
"""
from functools import cache
from math import gcd, lcm, prod


def prime_exponents(n):
    p = 2
    while p*p <= n:
        a = 0
        while n%p == 0:
            n //= p
            a += 1
        if a:
            yield p, a
        p += 1
    if n > 1:
        yield n, 1


# A polynomial over F2 is an integer with one bit per coefficient.
def divide(f, d):
    q = 0
    while f.bit_length() >= d.bit_length():
        i = f.bit_length() - d.bit_length()
        f ^= d << i
        q ^= 1 << i
    return q, f


@cache
def cyclotomic(m):
    f = (1 << m) ^ 1
    for d in range(1, m):
        if m%d == 0:
            f, r = divide(f, cyclotomic(d))
            assert not r
    return f


@cache
def traces(m, e):
    """Return sum x^i/(1+x^e) over primitive mth roots, for i=0..m-1."""
    assert m > 1 and m%2 and gcd(m, e)==1
    f = cyclotomic(m)
    d = f.bit_length()-1
    derivative = sum(f & (1 << j) for j in range(1,d+1,2)) >> 1
    # Euclidean algorithm for the inverse of the denominator modulo f.
    a, b, u, v = (1 << (e%m)) ^ 1, f, 1, 0
    while a != 1:
        assert a
        if a.bit_length() < b.bit_length():
            a, b, u, v = b, a, v, u
        shift = a.bit_length()-b.bit_length()
        a ^= b << shift
        u ^= v << shift
    assert divide(u ^ (u << (e%m)), f)[1] == 1
    h = 0
    for i in range(d):
        if (derivative >> i)&1:
            h ^= u << i
    h = divide(h, f)[1]
    # Lagrange interpolation gives the trace as the leading coefficient.
    out = []
    for _ in range(m):
        out.append(h >> (d-1))
        h = divide(h << 1, f)[1]
    return out


def test(n, d0, q):
    """True if the local symbols contradict constancy, using §3 directly."""
    two = n & -n
    N = n//two
    e = max(4, two)
    m = lcm(N, d0) if N > 1 else lcm(3, d0)
    trace = traces(m, e%m)
    u = ([0 if q%4==1 else e//2] if q%2 else [e//4, 3*e//4])
    lifts = [0] if two==1 else [2] if two==2 else range(1, e, 2)
    first = None
    for ell in lifts:
        for j in range(1,N+1):
            if gcd(j,N)!=1:
                continue
            bit = 0
            for shift in u:
                k = (e//2-ell-shift)%e
                r = j*(m//N)
                bit ^= trace[(k+r)%m]
                if N > 1:  # V, relabel t^2 as t in the second binomial
                    bit ^= trace[(k+r*pow(2,-1,m))%m]
                else:  # V', coefficient at k/3 mod e, S^-1 term vanishes
                    assert k%2 and two>=8
                    bit ^= trace[(k*pow(3,-1,e)%e)%m]
            if first is None:
                first = bit
            elif bit != first:
                return True
    return False


def screen(q, degree=16):
    """Use Q/4 for Q>0 or Q*discriminant/4 for Q<0, up to an odd square.
    Degree 16 reproduces runs.md. Degree 8 uses SplitDegree.degree_eight.
    """
    assert q and q%4 and degree in (8,16)
    d0 = prod(p for p,a in prime_exponents(abs(q)) if p!=2 and a%2)
    sigma = lambda m: prod(1+p for p,_ in prime_exponents(m))
    total, top, residual = 0, 0, []
    for N in range(1, (degree*sigma(d0))**2 + 1, 2):
        D = d0//gcd(d0,N)
        phi = prod((p-1)*p**(a-1) for p,a in prime_exponents(N))
        J = sum(a>=2 for _,a in prime_exponents(N))
        if phi > degree*(2**J)*sigma(D):
            continue
        bound = (2*N*D if N>1 else 6*lcm(3,d0)) * (1 if q%2 else 2)
        two = 1
        while two < bound:
            n = two*N
            if n>12:
                total += 1
                top = max(top,n)
                if not test(n,d0,q):
                    residual.append(n)
            two *= 2
    return total, top, sorted(residual)


if __name__ == '__main__':
    import sys
    if '--cross-check' in sys.argv:
        from audit_split_four import ram, wave
        polynomial = traces

        @cache
        def traces(m, e):
            out = polynomial(m, e)
            w = wave(m)
            assert out == [ram(m,i)^w[i*pow(e,-1,m)%m] for i in range(m)]
            return out

    for q, expected in [(1,(55,2880,[])), (2,(68,5760,[16,24])),
                        (3,(241,179200,[])), (6,(274,358400,[16,20,24]))]:
        result = screen(q)
        assert result == expected
        print("Q =", 4*q, "times an odd square:", result)
    print("Distinct trace tables:", traces.cache_info().misses)

    if '--extended' in sys.argv:
        # Columns are the first indices after all remaining exceptions
        # in the test, for q equal to d, -d or ±2d up to odd squares.
        for d, expected in [(1,[13,13,25]), (3,[13,13,25]), (5,[25,25,49]),
                            (7,[31,25,49]), (11,[61,61,121]),
                            (13,[25,35,49]), (15,[25,25,49])]:
            starts = []
            for q in [d, -d, 2*d, -2*d]:
                count, top, remaining = screen(q, degree=8)
                print("class",q,"candidates",count,"largest",top,"remaining",remaining)
                starts.append(max(remaining, default=12)+1)
            assert starts == expected + [expected[-1]]
        print("Distinct trace tables including earlier checks:", traces.cache_info().misses)
