"""Second implementation for odd-radical.md. Python 3.9+ with NumPy."""
from math import prod
import numpy as np

LIMIT = 10000


def radicals():
    # Sieve out all multiples of odd prime squares.
    prime = np.ones(LIMIT+1, dtype=bool)
    ok = np.arange(LIMIT+1) % 2 == 1
    for p in range(2,LIMIT+1):
        if prime[p]:
            prime[2*p::p] = False
            ok[p*p::p*p] = False
    for m in np.flatnonzero(ok & ~prime):
        pf = [p for p in range(3,m+1,2) if m%p == 0 and prime[p]]
        assert len(pf) >= 2 and prod(pf) == m
        yield int(m), pf


def characters(m, v, old):
    # Here v is m itself or the returning prime. Work with signs of
    # sine quotients by reducing positions modulo twice the conductor.
    a = np.arange(1, m//2+1, dtype=np.int64)
    j = a[np.gcd(a,m) == 1]
    assert j.size % 2 == 0
    lengths = np.arange(j.size+1) if old else np.arange(2,j.size,2)
    count = lengths.size
    for i in range(1,v):
        r = pow(2,10,v)*i % v
        if r % 2 == 0:
            r += v
        if lengths.size == 0:
            break
        if np.gcd(v,r) != 1:
            continue
        bit = old and pow(r,(v-1)//2,v) == v-1
        signs = ((r*j % (2*v)) > v) ^ ((j % (2*v)) > v)
        summed = np.concatenate(([0], np.cumsum(signs)))
        lengths = lengths[summed[lengths] % 2 == bit]
    assert lengths.size == 0, (m,v,lengths)
    return count


def shifts(m, primes):
    ds = [1]
    for p in primes:
        ds += [d*p for d in ds]
    a = np.arange(m)
    div = np.gcd(a,m)
    units = a[div == 1]
    t = np.array([pow(int(x),-1,m) for x in units])
    half = (t*pow(2,-1,m)) % m
    first = np.zeros(m,dtype=bool)
    both = np.zeros(m,dtype=bool)
    for d in ds:
        first[units] ^= 2*(t % d) > d
        both[units] ^= (2*(t % d) > d) ^ (2*(half % d) > d)
    need = a[(div > 1) & (div < m)]
    for bits in (first,both):
        missing = need.copy()
        for x in units[bits[units]]:
            if not missing.size:
                break
            y = (missing-x)%m
            missing = missing[(div[y] != 1) | bits[y]]
        assert not missing.size, (m,missing)
    return need.size


def main():
    nr = npref = ns = nq = 0
    for m, primes in radicals():
        nr += 1
        npref += characters(m,m,False)
        ns += shifts(m,primes)
        q = primes[-1]
        if any((q-e) % (8*(m//q)) == 0 for e in (-1,1)):
            nq += 1
            characters(m,q,True)
    print(nr,npref,ns,nq)


if __name__ == '__main__':
    assert __debug__
    main()
