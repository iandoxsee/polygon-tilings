"""Independent checks for the descent and the boundary list. Python 3.10+."""
from math import gcd, isqrt, log
from pathlib import Path
from ast import literal_eval

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def prime_divisors(n):
    for k in range(2, isqrt(n) + 1):
        if n % k == 0:
            yield k
            while n % k == 0:
                n //= k
    if n > 1:
        yield n


def check_list():
    # q^2 divides n and n/q <= 30 imply q <= 30, n <= 900.
    expected = []
    for n in range(31, 901):
        repeated = [q for q in prime_divisors(n) if n % (q*q) == 0]
        if repeated and all(n//q <= 30 for q in repeated):
            expected.append(n)
    code = Path(__file__).with_name("MinimalIndices.lean").read_text()
    saved = code.split("def repeatedBases : List ℕ :=", 1)[1].split("/--", 1)[0]
    assert expected == literal_eval(saved.strip())
    print(len(expected), "minimal nonsquarefree indices", expected)


def full_parts(p, q, cap):
    # Directly strip every factor which occurs in the discriminant or
    # any preceding nonzero term. No rank law or square test is used.
    prev, curr, earlier = 0, 1, abs(p*p-4*q)
    assert earlier
    for j in range(1, cap+1):
        x = abs(curr)
        assert x
        while (d := gcd(x, earlier)) != 1:
            x //= d
        yield j, curr, x
        earlier *= x
        prev, curr = curr, p*curr-q*prev


def check_powers():
    count = 0
    for p in range(-5, 6):
        for q in range(-7, 8):
            if not p*q or gcd(p, q) != 1 or p*p in (q, 2*q, 3*q, 4*q):
                continue
            base = {i:(u, x) for i, u, x in full_parts(p, q, 8*64)}
            v, w = 2, p
            for t in range(1, 9):
                v, w = w, p*w-q*v
                assert gcd(v, q**t) == 1
                assert v*v-4*q**t == (p*p-4*q)*base[t][0]**2
                for m, u, x in full_parts(v, q**t, 64):
                    assert base[t*m][0] == base[t][0] * u
                    if m >= 2 and all(m % l == 0 for l in prime_divisors(t)):
                        assert base[t*m][1] == x, (p, q, t, m)
                        count += 1
    print(count, "primitive parts matched including all multiplicities")
    a = list(full_parts(1, -1, 14))[-1][-1]
    b = list(full_parts(3, 1, 7))[-1][-1]
    assert (a,b) == (29,377)
    print("Control without shared support, t = 2 and m = 7", a, b)


if __name__ == "__main__":
    check_list()
    check_powers()
    print("Log coefficients", 110*log(2), 1443*log(2)*0.999999)
