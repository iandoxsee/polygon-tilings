"""Finite regression tests for coefficient-signs.md. Standard library only."""
from itertools import combinations
from math import gcd, isqrt, prod


def intervals(M):
    # Coefficient of h has center 0 or -1/2.
    for length in range(M + 1):
        yield tuple(range(-(length // 2), (length + 1) // 2))


def word(M, h, T):
    return tuple(sum(gcd(y + h*t, M) == 1 for t in T) % 2 for y in range(M))


def test_words():
    count = 0
    for M in (3, 5, 7, 11, 13, 15, 21, 33, 35, 105):
        for h in (1, 2, 4, 17, 19*19):
            if gcd(h, M) != 1:
                continue
            seen = set()
            for T in intervals(M):
                w = word(M, h, T)
                if len(T) in (0, M):
                    assert not any(w)
                else:
                    assert len(set(w)) == 2
                    assert w not in seen
                    seen.add(w)
                    seen.add(tuple(1-x for x in w))
                count += 1
    print("Centered interval words", count)


def test_constant():
    count = 0
    for q, h, M in ((5,25,3), (7,49,5), (11,121,7), (13,169,15),
                    (17,289,13), (19,361,17), (43,43,5), (73,73,7)):
        assert h > 8*M
        half = (M*h-1)//2
        bits = [0]*h
        constant = []
        units = [y for y in range(1,h) if y % q]
        for k in range(half+1):
            if k and gcd(k,M*h)==1:
                bits[k%h] ^= 1
                bits[-k%h] ^= 1
            if all(bits[y]==bits[1] for y in units):
                constant.append(k)
            count += 1
        assert constant == [0,half]
    print("Single-prefix cutoffs checked", count)


def test_fold():
    count = 0
    for q,h,M,s in ((17,289,15,5), (19,19,15,3), (13,13,5,5),
                    (19,19,15,25), (17,17,15,17), (17,17,1,17), (17,289,1,1)):
        m = M*h
        N = s*m
        for d in (3,6):
            before = [0]*h
            after = [0]*h
            for j in range(1,N//d+1):
                if gcd(j,N)==1:
                    before[j%h] ^= 1
                    before[-j%h] ^= 1
            K = m*min(s%d, (-s)%d)//d if s%3 else 0
            for j in range(1,K+1):
                if gcd(j,m)==1:
                    after[j%h] ^= 1
                    after[-j%h] ^= 1
            assert len({before[y]^after[y] for y in range(h) if y%q}) == 1
            count += 1
    print("Reference folds checked", count)


def test_turns():
    # Sample translated windows at the four cuts. Check for each source
    # residue that an admissible comparison survives, as in section 4.
    count = 0
    q, h, M = 17, 17**5, 5
    i = 4
    while (i*i+1)%h:
        d = gcd(i*i+1,h)
        i = next(j for j in range(i, i+17*d, d) if (j*j+1)%(17*d)==0)
    assert h > 4000*M*M and (i*i+1)%h==0
    for k in (1, h//6+7, h//3-1, 2*h+11, M*h//2-1):
        for k0 in (M*h//3, M*h//6):
            cuts = {y%h for y in (-k,k+1,-k0,k0+1)}
            for c in cuts:
                for j in range(5):
                    for start in (c-10*M,c):
                        ok = set()
                        for y in range(start,start+10*M):
                            if y*(y+j*i*M)%q and all((i*y-b)%h >= j*M for b in cuts):
                                ok.add(y%M)
                        assert len(ok)==M
                        count += 1
    print("Quarter-turn window checks", count)


def lucas_factor(P,Q,n,support):
    # Homogeneous cyclotomic factor via Mobius inversion of U_n.
    required = {}
    for r in range(len(support)+1):
        for S in combinations(support,r):
            required[n//prod(S)] = r%2
    num, den, a, b = 1, 1, 0, 1
    for t in range(1,n+1):
        a, b = b, P*b-Q*a
        if t in required:
            if required[t]:
                den *= a
            else:
                num *= a
    assert num % den == 0
    return abs(num//den)


def test_lucas():
    for P,Q,q,p in ((1,4,17,13), (2,3,17,13), (1,3,19,17), (2,5,17,13)):
        for d in (1,2):
            n = d*p*q*q
            C = lucas_factor(P,Q,n,[p,q]+([2] if d==2 else []))
            assert C%2
            while C%q == 0:
                C //= q
            assert isqrt(C)**2 != C
            print("Nonsquare after removing q", (P,Q,n))


if __name__ == "__main__":
    test_words()
    test_constant()
    test_fold()
    test_turns()
    test_lucas()
