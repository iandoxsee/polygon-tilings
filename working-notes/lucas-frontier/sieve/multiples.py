"""Finite residue and interval partitions for the fixed-multiplier theorem.
Python 3.10+, no third-party imports. Run with assertions enabled.
"""
from fractions import Fraction
from functools import lru_cache
from math import gcd, lcm

# Each tuple gives the odd-part or full conductor multiplier and final test height.
CASES = [(3, 5), (4, 7), (5, 4), (7, 5), (8, 11), (9, 7), (11, 7), (13, 7), (12, 19)]


def squarefree_divisors(m):
    return [i for i in range(1, m+1) if m % i == 0 and
            all(i % (a*a) for a in range(2, i+1) if a*a <= i)]


def tests(m, h):
    for a in range(1, h+1):
        for b in range(1, h+1):
            if max(a, b) == h and gcd(a, b) == gcd(a*b, m) == 1:
                yield a, b


def cells(m, h):
    denominators = [m] + [a for a in range(1,h+1) if gcd(a,m)==1]
    grid = sorted({Fraction(i, d) for d in denominators for i in range((d+1)//2)}
                  | {Fraction(1,2)})
    return list(zip(grid, grid[1:]))


def small_residue(m,a,b):
    if m % 2 == 0:
        return a*pow(b,-1,2*m) % (2*m)
    u = a*pow(b,-1,m) % m
    return u if u%2 else u+m


def floor_bit(n,k,u,a,b):
    # n represents t*p. u=floor(a*z) uses the original real cutoff z.
    if n%2:
        c = (b-a)*pow(n,-1,2*b) % (2*b)
    else:
        c = -a*pow(n,-1,b) % b
        if c%2:
            c += b
    v = sum(c*j//b for j in range(1,k%(4*b)+1))
    for i in range(1,u+1):
        y = i*n*pow(a,-1,b) % b
        v += (k-y)//b - (i*n-a*y)//(a*b)
    return v%2


def make_test(m, a, b, z):
    r = small_residue(m,a,b)
    terms = [(w,m//w) for w in squarefree_divisors(m)]
    u = int(z*a)
    fixed = 0
    for w,t in terms:
        fixed += sum(j*r//t for j in range(1,1+int(z*t)))
        if t == 2:
            fixed += (r-1)//2
        if t > 2:
            fixed += (2*(b*pow(a,-1,t) % t) > t)

    @lru_cache(None)
    def evaluate(p,k):
        v = fixed
        for w,t in terms:
            n = t*p
            v += floor_bit(n,k//w,u,a,b)
            v += (2*((-b*pow(n,-1,a)) % a) >= a)
        return v%2

    return r, lambda p,k: evaluate(p%(2*a*b), k%(4*b*m))


def search(m, limit):
    # Need p>H and t*p>2H for every t=m/w (w squarefree).
    # Here p>=29. In particular for m=12 the minimum t is 2.
    if limit >= 29 or 29*min(m//w for w in squarefree_divisors(m)) <= 2*limit:
        raise ValueError("Height exceeds the proved range")
    # State consists of p residue, k residue, interval, and the old-prime
    # correction bits already forced on classes modulo 2m.
    P, K = 1, m
    initial = [{1:0,0:t} for t in range(2)] if m==12 else [{1:0}]
    states = [(0,k,z,w,start) for start in initial for k in range(K) for z,w in cells(m,1)]
    for h in range(2,limit+1):
        if gcd(h,m) > 1:
            continue
        T, L = lcm(P,2*h), lcm(K,4*h*m)
        intervals = [(z,w,[make_test(m,a,b,z) for a,b in tests(m,h)])
                     for z,w in cells(m,h)]
        new = []
        for p0,k0,x,y,known in states:
            for z,w,checks in intervals:
                if z < x or z >= y:
                    continue
                for p in range(p0,T,P):
                    if gcd(p,T)>1:
                        continue
                    for k in range(k0,L,K):
                        bits = known.copy()
                        for residue, f in checks:
                            v = f(p,k)
                            if m == 12:
                                sign = int(residue>m)
                                residue %= m
                                if residue > m//2:
                                    residue = m-residue
                                v ^= sign*bits[0]
                            if bits.setdefault(residue,v) != v:
                                break
                        else:
                            new.append((p,k,z,w,bits))
        states, P, K = new, T, L
        print(m,h,P,K,len(states),flush=True)
        if not states:
            return
    raise AssertionError((m,states[:2]))


if __name__ == "__main__":
    print("M height p_modulus cutoff_modulus survivors")
    for m,h in CASES:
        search(m,h)
