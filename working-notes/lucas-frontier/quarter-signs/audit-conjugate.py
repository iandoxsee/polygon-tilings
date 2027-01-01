"""Independent conjugate calculation. No Newton recursion or elliptic curve code."""
from math import isqrt

def prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p)+1))

def order(a, p, fold=False):
    k, x = 1, a % p
    while x != 1 and (not fold or x != p-1):
        x = (x*a) % p
        k += 1
    return k

def run(p):
    d = (p-1)//2
    mask = (1<<d)-1
    def fold(x):
        return min(x % p, (-x) % p)

    # eta_j for 1 <= j <= d are self-dual. 1 = sum eta_j in characteristic two.
    def eta(x):
        return (1 << fold(x)) >> 1
    def conj(a):
        v = 0
        while a:
            t = a & -a
            v |= eta(2*t.bit_length())
            a ^= t
        return v
    def orbit(c):
        if c == 0:
            a = sum(eta(i) for i in range(1,d+1) if i%4 in (1,2))
        else:
            a = mask ^ sum(eta(i) for i in range(1,d+1) if i%3 in (0,p%3))
        product = a*c
        for i in range(1,d+1):
            if a & eta(i):
                product ^= eta(i+1) ^ eta(i-1)
        assert product == mask
        seq = [a]
        for _ in range(d-1):
            seq.append(conj(seq[-1]))
        return seq

    pivot = {}
    z = orbit(0)
    for row in z[1:]:
        w = row ^ z[0]
        while w:
            i = w.bit_length()
            if i not in pivot:
                pivot[i] = w
                break
            w ^= pivot[i]
    h = sum(1<<i for i in range(d) if fold(pow(2,i,p))%4 in (1,2))
    g = mask
    while h:
        if h.bit_length()>g.bit_length():
            g,h = h,g
        g ^= h << (g.bit_length()-h.bit_length())
        if not g:
            g,h = h,0
    assert (g==1)==(len(pivot)==d-1)
    if len(pivot) != d-1:
        return None
    def first(c):
        a = z if c == 0 else orbit(1)
        if c == 1 and p%3 == 1:
            assert (a[0] & a[1]).bit_count()%2 == 0
            six = sum(eta(6*i) for i in range(2,d+1,3))
            assert (six & a[0]).bit_count()%2 == 1
        pair = a[0] ^ a[1]
        t = (d+1)//2
        for k in range(2, t):
            if (pair & (a[k] ^ a[t])).bit_count() % 2:
                return k
        return 0
    return first(0), first(1)

if __name__ == '__main__':
    count = cert = safe = case2 = extra = largest = kmax = 0
    for p in range(19,3001,4):
        d = (p-1)//2
        if not prime(p) or order(2,p,True) != d:
            continue
        count += 1
        ans = run(p)
        if prime(d) and order(2,d) == d-1:
            assert ans
            safe += 1
        if ans is None:
            continue
        cert += 1
        largest = p
        assert ans[0]
        assert ans[1]
        case2 += 1
        extra += d%24 == 15
        kmax = max(kmax,*ans)
    print('Primes 19..3000 with odd d and inert 2:',count)
    print('Passing rank, even P:',cert)
    print('Also covered by odd-P theorem:',case2)
    print('Safe with 2 primitive modulo d:',safe)
    print('Of these, in the additional d = 15 mod 24 class:',extra)
    print('Largest prime and maximum first successful k:',largest,kmax)
