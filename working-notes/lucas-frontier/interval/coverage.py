"""Prime coverage from composite.md. Python 3.10+, standard library."""
from collections import defaultdict
from fractions import Fraction as F
from math import prod, isqrt
from itertools import product


def powers(b):
    return [1 << i for i in range(b + 1)]


def prime_list(N):
    sieve = bytearray([1])*(N+1)
    for j in range(2, isqrt(N)+1):
        if sieve[j]:
            sieve[j*j::j] = bytes((N-j*j)//j+1)
    return [p for p in range(2, N+1) if sieve[p]]


def distribution(h, a, scale):
    # Integer multiplicities out of h equally likely outcomes.
    # For h >= 2^a, normalize h to 2^(a-1) and send lower bins to 0.
    if h < 1 << a:
        xs = powers(h.bit_length()-1)
        return {x: (scale if x == h else h*scale//(2*x))
                for x in xs if x >= scale}
    H = 1 << (a-1)
    counts = {x: (scale if x == H else scale*H//(2*x)) for x in powers(a-1)}
    counts[0] = h - scale*H
    return counts


def success(h, S, T):
    # S is the fixed index set, T the prime factors of D.
    a = len(S)+2
    H = min(h, 1 << (a-1))
    eps = prod(T)%4 == 3
    dist = defaultdict(int)
    for z, val in distribution(h, a, 2).items():
        c = z if eps else int(h < 1 << a)
        dist[z, c] += val
    for r in sorted(S|T):
        nxt = defaultdict(int)
        for z, val in distribution(h, a, 1).items():
            for (s,c), wt in dist.items():
                nxt[s + (z if r in S else 0), max(c, z if r in T else 0)] += wt*val
        dist = nxt
    assert sum(dist.values()) == h**(1+len(S|T))
    return F(sum(v for (s,c),v in dist.items() if s+c < H), sum(dist.values()))


def exact(S, T):
    k = len(S|T)+1
    a = len(S)+2
    total = sum(success(h,S,T)/(2*h) for h in powers(a-1)[2:])
    xs = [F(1, 2**i) for i in range(a,a+k+1)]
    coeff = [F(0)]*(k+1)
    for x in xs:
        poly = [success(x.denominator, S, T)]
        for y in xs:
            if x == y:
                continue
            poly = [(u-y*v)/(x-y) for u,v in zip([0]+poly,poly+[0])]
        for i,w in enumerate(poly):
            coeff[i] += w
    z = F(1, 2**(a+k+1))
    assert sum(c*z**i for i,c in enumerate(coeff)) == success(z.denominator,S,T)
    return total+sum(c*xs[0]**(i+1)/(2*(1-F(1,2**(i+1)))) for i,c in enumerate(coeff))


def brute(h,S,T):
    # Independent enumeration over all exponent assignments modulo h.
    from math import gcd
    odds = sorted(S|T)
    passed = tried = 0
    for xs in product(range(h), repeat=1+len(odds)):
        z = gcd(2*xs[0],h)
        odd = {r:gcd(i,h) for i,r in zip(xs[1:], odds)}
        c = max([1] + [odd[r] for r in T] + ([z] if prod(T)%4 == 3 else []))
        passed += z + sum(odd[r] for r in S) + c < h
        tried += 1
    return F(passed, tried)


def empirical(ps,S,T):
    def accepts(p):
        if p in S|T or p%8 != 1:
            return False
        h = ((p-1)&(1-p))//2
        def cost(r):
            c = 1
            while c < h and pow(r,(p-1)//(2*c),p)==1:
                c *= 2
            return c
        z = cost(2)
        c = max([1] + [cost(r) for r in T] + ([z] if prod(T)%4==3 else []))
        return z+sum(cost(r) for r in S)+c < h
    return sum(map(accepts,ps))


if __name__ == "__main__":
    ps = prime_list(1_000_000)
    print("all primes through 1,000,000", len(ps))
    print("S | D | exact density | decimal | primes meeting test outside S,D | proportion")
    for S,T in [(set(),set()),({3},set()),(set(),{3}),(set(),{29,41}),
                ({3,5,7,11},{29,41}),({3,5},{3,5}),({5},{5}),
                ({3,5,7},{7,11,17}),({3,5,7,11,13,17,19,23},{29,41})]:
        for h in [4,8,16]:
            if h**(len(S|T)+1) <= 100000:
                assert brute(h,S,T) == success(h,S,T)
        z = exact(S,T)
        count = empirical(ps,S,T)
        print(sorted(S),prod(T),z,round(float(z),8),count,round(count/len(ps),8),sep=" | ")
