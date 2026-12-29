"""Seven necessary sign conditions for m=p and 2p. Standard Python 3.10+."""
from math import gcd
from itertools import product

tests = [(1,2), (1,4), (1,6), (1,12), (2,1), (4,1), (4,3)]


def prefix(p, k, above, a, b):
    # p can be any positive representative modulo 48. k is modulo 24.
    c = ((b-a)*pow(p, -1, 2*b)) % (2*b)
    base = sum(c*j//b for j in range(1, k+1))
    if a == 4 and above:
        j0 = p*pow(4,-1,b) % b
        base += (k-j0)//b - (p-4*j0)//(4*b)
    return base % 2


def target(p, a, b):
    # Inverse of the multiplier is (b+tp)/a. For p > 24 the comparisons
    # with p/2 for these seven cases depend only on t.
    return int(2*((-b*pow(p,-1,a)) % a) >= a)


def survivors():
    v = [(p,k,z,e) for p,k,z,e in product(range(1,49), range(24),range(2),range(2))
         if gcd(p,6) == 1]
    print("initial", len(v))
    for a,b in tests:
        def match(p,k,z,e):
            return prefix(p,k,z,a,b)^ (e*prefix(p,p//2,1,a,b)) == target(p,a,b)
        v = [row for row in v if match(*row)]
        print(f"{a}/{b}",len(v))
    assert not v


if __name__ == "__main__":
    survivors()
