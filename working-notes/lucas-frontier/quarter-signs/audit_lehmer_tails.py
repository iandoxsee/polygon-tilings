"""Check individual final factors by exact arithmetic, including the two-witness application."""
from math import gcd, isqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError("enable assertions")


def odd_part(n):
    while n % 2 == 0:
        n //= 2
    return n


def sf(n):
    d = 3
    while d*d <= n:
        while n % (d*d) == 0:
            n //= d*d
        d += 2
    return n


def terms(A, t, stop):
    w = [0, 1, 1, A-t, A-2*t]
    for j in range(5, stop+1):
        w.append((A-2*t)*w[j-2]-t*t*w[j-4])
    c = w.copy()
    for d in range(3, stop+1):
        for m in range(2*d, stop+1, d):
            c[m], rem = divmod(c[m], c[d])
            assert rem == 0
    return w, c


def fresh(y, n):
    while (g := gcd(y, n)) != 1:
        y //= g
    return y


def run():
    cuts = {int(row[0]): list(map(int, row[1:]))
            for line in Path(__file__).with_name('joint-table.txt').read_text().splitlines()
            if line[0].isdigit() for row in [line.split()]}
    count = pairs = doubles = 0
    for t in (4, 8, 12, 20, 24, 28, 40, 56, 72, 88):
        for A in range(4*t+1, 4*t+181, 2):
            if gcd(t, A) > 1:
                continue
            d = sf(odd_part(t)*A)
            if d not in cuts:
                continue
            pairs += 1
            B = A-4*t
            w, c = terms(A, t, 502)
            v, other = terms(B, -t, 502)
            P, Q = A-2*t, t*t
            a, b = 0, 1
            for n in range(1, 252):
                a, b = b, P*b-Q*a
                assert a == w[2*n]
                if n % 2 and n >= 3:
                    assert a == w[n]*v[n]
                    assert c[2*n] == other[n]
            limits = []
            for u, factors in [(t, c), (-t, other)]:
                kind = 2 if t % 8 == 0 else int((u//4*A) % 4 == 3)
                cut = cuts[d][kind]
                limits.append(cut)
                for n in range(cut+1, 503):
                    y = fresh(factors[n], n)
                    assert gcd(y, A*B) == 1
                    assert isqrt(y)**2 != y, (A, t, n, u)
                    count += 1
            for n in range(31, 252, 2):
                if n > limits[0] and 2*n > limits[0]:
                    assert gcd(c[n], c[2*n]) == 1
                    doubles += 1
    print("Lehmer pairs up to sign, individual tail factors, two-witness cases",
          pairs, count, doubles)


if __name__ == "__main__":
    run()
