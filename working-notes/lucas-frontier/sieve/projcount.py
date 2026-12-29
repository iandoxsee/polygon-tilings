"""Separate projected characters using E_r(zeta_105) and conjugates of E_3.
Python 3.10+, standard library. No assumptions about a basis of units.
"""
from collections import Counter
from math import gcd, isqrt, prod


def prime(p):
    return p > 1 and all(p % k for k in range(2, isqrt(p)+1))


def reference(h, units):
    # Verify the displayed factorization of Phi_h(2) by the Mobius formula.
    primes = (29191, 106681, 152041)
    assert all(prime(p) for p in primes)
    numerator = (2**105-1)*(2**3-1)*(2**5-1)*(2**7-1)
    denominator = (2**15-1)*(2**21-1)*(2**35-1)
    assert numerator == denominator * prod(primes)
    assert all(pow(2,h,p)==1 and all(pow(2,h//l,p)!=1 for l in (3,5,7))
               for p in primes)
    divisors = [d for d in range(2,h+1) if h%d == 0]
    values = {}
    for r in units:
        total = 0
        for p in primes:
            value = pow(2,(1-r)//2,p)*sum(pow(2,j,p) for j in range(r)) % p
            symbol = pow(value,(p-1)//2,p)
            assert symbol in (1,p-1)
            total ^= int(symbol==p-1)
        # Independent comparison using the Mersenne inverse formula.
        assert total == sum(2*pow(r,-1,d)>d for d in divisors)%2
        values[r] = total
    # E_3 = 1+xi is also a unit. Compute reference at all its conjugates.
    extra = {}
    for s in units:
        total = 0
        for p in primes:
            value = (1 + pow(2,s,p) + pow(2,-s,p)) % p
            symbol = pow(value,(p-1)//2,p)
            assert symbol in (1,p-1)
            total ^= int(symbol==p-1)
        extra[s] = total
    return values,extra


def main():
    h = 105
    places = [j for j in range(1,h//2+1) if gcd(j,h)==1]
    units = [r for r in range(1,2*h,2) if gcd(r,h)==1]
    lifts = [r for r in units if r<h]
    D = len(places)
    J,extra = reference(h,units)
    assert D == len(lifts) == 24
    print("Reference comparisons:",len(J))
    words = Counter()
    extended = set()
    for a in range(D):
        for b in range(a+1,D,2):
            signs = {r: sum(r*j//h for j in places[a:b])%2 for r in units}
            for s in lifts:
                word = []
                for r in units:
                    y = (s*r)%(2*h)
                    bit = J[y]^J[s]^signs[y]^signs[s]
                    direct = sum((s*r*j//h)+(s*j//h) for j in places[a:b])%2
                    assert signs[y]^signs[s] == direct
                    word.append(bit)
                words[tuple(word)] += 1
                for z in lifts:
                    t = s*z % (2*h)
                    negative = sum(h < 3*(t*j%h) < 2*h for j in places[a:b])%2
                    assert negative == sum((3*t*j//h)+(t*j//h) for j in places[a:b])%2
                    word.append(extra[t]^negative)
                extended.add(tuple(word))
    print("Orbit entries:",sum(words.values()))
    print("Distinct restrictions:",len(words))
    print("Multiplicity histogram:",sorted(Counter(words.values()).items()))
    print("Distinct restrictions including conjugates of E_3:",len(extended))
    assert len(words)==3444 and sum(words.values())==len(extended)==3456


if __name__ == "__main__":
    main()
