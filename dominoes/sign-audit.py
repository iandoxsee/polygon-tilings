"""Independent small-block verification and enumeration. Python 3.10+.
Read sign-families.py output on stdin. Run sign-audit.cpp separately.
"""
from math import gcd, lcm, prod, isqrt
from itertools import combinations
import sys

X = 2**32-1

def prime_factors(a):
    p = 2
    while p*p<=a:
        while a%p==0:
            yield p
            a //= p
        p += 1
    if a>1:
        yield a

def primitive(j):
    p = tuple(set(prime_factors(j)))
    num = den = 1
    for i in range(len(p)+1):
        for group in combinations(p,i):
            a,b = 0,1
            for _ in range(j//prod(group)):
                a,b = b,a+2*b
            if i%2:
                den *= a
            else:
                num *= a
    assert num%den==0
    return num//den

def allowed(x):
    return x%7!=0 and x%30!=0

def small(m):
    s = lcm(2,m)
    x = primitive(m)
    bits = set()
    if m%2==0:
        powers = set(prime_factors(m//2))
        if len(powers)==1:
            bits.update(powers)
    for p in set(prime_factors(m)):
        while x%p==0:
            bits ^= {p}
            x //= p
    outside = 1
    # Trial division in increasing order. A composite cannot divide the
    # remainder since each of its prime divisors would have come first.
    k = 1
    while True:
        for p in (k*s-1,k*s+1):
            if p*p>x or p>X//s:
                if isqrt(x)**2!=x:
                    if x>X//s:
                        return None
                    assert p*p>x
                    outside *= x
                    bits ^= {x}
                if outside>X//s:
                    return None
                assert outside>1
                return (m,outside,bits)
            while x%p==0:
                bits ^= {p}
                outside = outside//p if outside%p==0 else outside*p
                x //= p
        k += 1

rows = [row for m in range(3,67) if allowed(m) and (row:=small(m))]
assert len(rows)==32
for a,b in combinations(rows,2):
    assert gcd(a[1],b[1])==1
# The product of the outside kernels must divide n.
h = 0
budget = 1
for u in sorted(row[1] for row in rows):
    budget *= u
    if budget>X:
        break
    h += 1

actual = {}
for size in range(h+1):
    for group in combinations(rows,size):
        if prod(row[1] for row in group)>X:
            continue
        d = lcm(2,*(row[0] for row in group))
        if not allowed(d):
            continue
        bits = set()
        for _,_,b in group:
            bits ^= b
        # Start at the lcm and fix its exponent parities, one prime at a time.
        delta = bits.copy()
        for p in prime_factors(d//2):
            delta ^= {p}
        base = d*prod(delta)
        if base>X or not allowed(base):
            continue
        limit = isqrt(X//base)
        bad = prod(p for p in (2,3,5) if base%p)
        count = limit-limit//7-limit//bad+limit//(7*bad)
        assert base not in actual
        actual[base] = (count,tuple(row[0] for row in group))
given = {}
for line in sys.stdin:
    parts = line.strip().split("\t")
    if len(parts)==3 and parts[0].isdigit():
        b,c,ms = parts
        assert int(b) not in given
        given[int(b)] = (int(c),tuple(map(int,ms.split(","))) if ms!="-" else ())
assert actual==given
print("max subset size tested",h,"families",len(actual),"splits",sum(c for c,_ in actual.values()))

# Include only positive widths. Directly count one full period and the tail.
whole,tail = divmod(X,210)
passed = whole*sum(allowed(n) for n in range(1,211))+sum(allowed(n) for n in range(1,tail+1))-1
assert passed-sum(c for c,_ in actual.values())==3558620114
