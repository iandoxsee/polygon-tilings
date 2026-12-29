"""Examples and small tests of the rotation argument. Run with Python 3.10+."""
from math import isqrt

def isprime(x):
    return x > 1 and all(x % k for k in range(2, isqrt(x) + 1))

def cls(x, q):
    return min(x % q, -x % q)

q = 26874031
assert isprime(q)
e = (q - 1) // 2
assert e == 3 * 5 * 895801 and q > 18**4
assert pow(2, 223950, e // 3) == e // 3 - 1
u = 10559170
assert 1 < u < q and pow(u, 3, q) == 1
steps = [[cls(p * u**j, q) for j in range(3)] for p in (1, 3)]
assert len(set(steps[0] + steps[1])) == 6
print("Six steps up to sign", steps)
print("Possible odd p in exceptional classes",
      [x for x in [u, q-u, u*u%q, (-u*u)%q] if x%2 and isprime(x)])

def tests(q, s):
    """Try all interval lengths independently, even those incompatible with one cutoff."""
    u = next(a for a in range(2, q) if pow(a, s, q) == 1)
    H = [pow(u, j, q) for j in range(s)]
    assert len(set(H)) == s
    h = (q-1)//2
    full = (1<<h)-1
    def bit(x):
        return 1 << (cls(x,q)-1)
    tests3 = [sum(bit(j) for j in range(1,h+1) if 3*cls(a*j,q)>q)
              for a in range(1,h+1)]
    pairs = survivors = missed = 0
    for p in range(3,q,2):
        if not isprime(p) or pow(p,2*s,q)==1:
            continue
        def masks(a):
            m = orbit = 0
            yield m, orbit
            for j in range(1,h+1):
                m ^= bit(a*j)
                for t in H:
                    orbit ^= bit(a*j*t)
                yield m, orbit
        index = {}
        for m, orbit in masks(p):
            index.setdefault(orbit, []).append(m)
        for m, orbit in masks(1):
            pairs += h+1
            for other in index.get(orbit, []) + index.get(orbit^full, []):
                F = other^m
                if F in (0, full):
                    continue
                survivors += 1
                if len({(F & J).bit_count() % 2 for J in tests3}) == 1:
                    missed += 1
                    print("interval exception",q,p,m.bit_count(),other.bit_count())
    return pairs, survivors, missed

for s in (3,5,7):
    checks = [(q,tests(q,s)) for q in range(7,201) if isprime(q) and q%s==1]
    print("s =",s,"length pairs, nonconstant with constant orbit sum, also pass E3:",
          tuple(sum(res[j] for q,res in checks) for j in range(3)))
    print("Exceptions to dropping size bound in the interval lemma:",
          [q for q,res in checks if res[2]])
