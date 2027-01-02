"""Audit sign switches by direct floor parity on primitive trace labels."""
from math import gcd
from collections import Counter

def audit(n):
    labels = [a for a in range(1, (n + 1) // 2) if gcd(n, a) == 1]
    for h, j in [(1, 0), (2, 1), (3, 1), (6, 1)]:
        steps = 4 * h
        for d in range(1, n + 1):
            if (d - n - h) % (h*h):
                continue
            # Remove common prime divisors outside h.
            u = gcd(d, n)
            while (g := gcd(u, h)) > 1:
                u //= g
            if u != 1:
                continue
            r = 1 + steps*((n - 1 - d)//(d*steps))
            while r > 0 and gcd(r, n) != 1:
                r -= steps
            if r <= 0:
                continue
            s = 1 + steps*((n - d)//(d*steps)+1)
            while gcd(s, n) != 1:
                s += steps
            assert r*d < n < s*d
            dist = max(n-r*d, s*d-n)
            for sign in (-1, 1):
                c = h-j if sign > 0 else j
                positions = sorted((sign*(h*a-j*n),a) for a in labels
                                   if 0 < sign*(h*a-j*n)*dist < n)
                switched = 0
                counted = 0
                last = 0
                for m, a in positions:
                    bit = (r*a//n + s*a//n) % 2
                    switched += bit
                    counted += sum(gcd(k,n)==1 and (k-c)%h==0
                                   for k in range(last+1,m//d+1))
                    assert switched == counted, (n,h,j,sign,d,r,s,a)
                    last = m//d
                    yield h,sign,bit

if __name__ == '__main__':
    data = Counter(x for n in range(31, 501) for x in audit(n))
    print(sum(data.values()), 'prefix counts checked')
    print(sum(cnt for (_,_,bit),cnt in data.items() if bit), 'individual sign switches')
    print(dict(sorted(data.items())))
