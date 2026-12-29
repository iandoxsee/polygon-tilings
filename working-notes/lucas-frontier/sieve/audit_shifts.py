"""Use every odd multiplier, direct elimination and list differences."""
from math import gcd
from sympy import primerange
from shifts import masks, minimum


def direct(q):
    h = q // 2
    rows = {}
    for r in range(1, 2*q, 2):
        if r == q:
            continue
        v = sum((r*j//q % 2) << j for j in range(1, h+1))
        v |= int(2*pow(r, -1, q) > q)
        while v > 1 and v.bit_length()-1 in rows:
            v ^= rows[v.bit_length()-1]
        if v == 1:
            return []
        if v:
            rows[v.bit_length()-1] = v
    words = [1]  # constant term for the augmented column
    for j in range(1, h+1):
        if j in rows:
            words = [x | (((rows[j] & x).bit_count() % 2) << j) for x in words]
        else:
            words += [x | (1 << j) for x in words]
    return [sum(1 << i for i in range(1,q) if (x >> min(i,q-i)) & 1)
            for x in words]


def weight(q, words):
    return min(sum(((x >> i) ^ (x >> ((i-1) % q)) ^
                    (x >> ((i-s) % q)) ^ (x >> ((i-s-1) % q))) & 1
                   for i in range(q))
               for w in words for x in (w,w+1) for s in range(1,q))


def certificate():
    xs = [1,2,4,5,6,14,15,16,17,18,23,25,26,27,29,30,
          33,34,35,36,38,40,41,42,43,44,47,48,50,51,53,55]
    def J(x):
        return int(2*pow(x,-1,113) > 113)
    counts = [sum(3*(x*y % 113)//113 % 2 for x in xs) for y in range(1,57)]
    target = sum(J(3*x) ^ J(x) for x in xs)
    assert target % 2 and all(v % 2 == 0 for v in counts)
    print('113 column counts', *counts)
    print('113 reference count', target)


def multiple(q, primes, k):
    # Compare the projected prefix with inclusion-exclusion by direct counts.
    b = 1
    divisors = [1]
    for p in primes:
        b *= p
        divisors += [p*d for d in divisors]
    def bit(x):
        return (1 << (x%q)) ^ (1 << (-x%q))
    actual = 0
    for j in range(1,k+1):
        if gcd(j,q*b)==1:
            actual ^= bit(j*pow(b,-1,q))
    expected = 0
    for d in divisors:
        u = (k//d)%q
        for i in range(1,min(u,q-1-u)+1):
            expected ^= bit(i*d*pow(b,-1,q))
    assert actual == expected
    steps = {min(pow(d,-1,q), -pow(d,-1,q)%q) for d in divisors}
    w = actual
    for s in steps:
        w = sum((((w>>j)^(w>>((j-s)%q))) & 1)<<j for j in range(q))
    assert w.bit_count() <= len(divisors)*(1<<len(steps))


if __name__ == '__main__':
    certificate()
    for q in primerange(73, 501):
        words = direct(q)
        assert sorted(words) == sorted(masks(q)[1])
        if words:
            assert weight(q, words) == minimum(q, words)
    print('direct solutions and minima agree at all primes 73 through 500')
    for q in [73,113,199,211,241]:
        for primes in ([3],[3,5],[3,5,7]):
            for k in range(0,q*3//2,7):
                multiple(q,primes,k)
    print('direct projections and weight bounds agree')
