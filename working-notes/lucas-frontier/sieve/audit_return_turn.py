"""Small illustrations for return-turn.md. Python 3 and SymPy."""
from math import gcd
from sympy import divisors, primerange, sqrt_mod


def check(q, h, i):
    steps = [r*d % q for d in divisors(h) for r in (1, i)]
    signed = set(steps + [q-x for x in steps])
    assert len(signed) == 2*len(steps)
    assert all(2*x % q not in signed for x in steps)
    if q > 5000 or h*q > 100000:
        return 0, 0
    # Follow each cutoff and update the original interval mask.
    mask = 0
    diff = 0
    def pair(x):
        return min(x % q, -x % q)
    tested = 0
    stationary = 0
    for k in range(h*q//2+1):
        if gcd(k, h*q) == 1:
            mask ^= 1 << pair(k)
            diff ^= (1 << pair(k)) ^ (1 << pair(k*i))
        if mask:
            tested += 1
            if not diff:
                stationary += 1
    return tested, stationary


if __name__ == "__main__":
    assert __debug__
    count = tested = stationary = 0
    for q in primerange(17, 100000):
        if q % 8 != 1:
            continue
        h = (q-1)//8
        while h % 2 == 0:
            h //= 2
        if h > 1:
            for d in divisors(h)[1:]:
                a,b = check(q, d, int(sqrt_mod(-1, q)))
                tested += a
                stationary += b
                count += 1
    print("descent examples", count)
    print("nonzero cutoffs", tested, "rotation invariant", stationary)
