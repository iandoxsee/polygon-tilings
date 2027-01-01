"""Independent determinant audit by elimination modulo 2^64."""
import numpy as np
from sympy import primitive_root, primerange

def data(p):
    d, g = p // 2, int(primitive_root(p))
    a = [pow(g,i,p) for i in range(d)]
    return [1+a[-1]-p] + [x-y for x,y in zip(a[1:],a)]

def matrix_v(p):
    h = data(p)
    m = np.array(h+[-x for x in h],dtype=np.int64).view(np.uint64)
    idx = np.arange(len(h))
    A = m[idx[:,None]-idx]
    v = 0
    while A.size:
        rows = np.flatnonzero(A[:,0]&1)
        if not rows.size:
            v += 1
            if v >= 64:
                raise ArithmeticError('insufficient precision')
            A[:,0] >>= 1
            continue
        j = rows[0]
        A[[0,j]] = A[[j,0]]
        A[1:,1:] -= A[1:,:1]*(A[0,1:]*np.uint64(pow(int(A[0,0]),-1,2**64)))
        A = A[1:,1:]
    return v


# Binary polynomials packed into integers
def divide(a,b):
    q = 0
    while a.bit_length() >= b.bit_length():
        k = a.bit_length()-b.bit_length()
        q ^= 1<<k
        a ^= b<<k
    return q,a

def gcd(a,b):
    while b:
        a,b = b,divide(a,b)[1]
    return a

def binary(h):
    return int.from_bytes(np.packbits(np.array(h,dtype=np.int64)&1, bitorder="little"),"little")

def coeffs(q):
    return np.array([int(c) for c in bin(q)[2:][::-1]],dtype=np.int64)

def first_lift(p):
    h = data(p)
    d = len(h)
    a,b = (1<<d)+1,binary(h)
    g = gcd(a,b)
    k = g.bit_length()-1
    if not k:
        return 0,True
    u = coeffs(divide(a,g)[0])
    t = coeffs(divide(b,g)[0])
    D = np.zeros(2*d+1,dtype=np.int64)
    c = np.convolve(u,h)
    D[:len(c)] += c
    D[:len(t)] -= t
    D[d:d+len(t)] -= t
    assert not (D&1).any()
    return k,gcd(binary(D//2),g)==1

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    from collections import Counter
    import sys
    primes = list(primerange(17,10001))
    if len(sys.argv)==1:
        print(*primes)
        sys.exit(0)
    rows = [tuple(map(int,row.split())) for row in open(sys.argv[1])]
    assert [p for p,v in rows]==primes
    print("Counts by v:", sorted(Counter(v for p,v in rows).items()))
    print("Largest v:",max((v,p) for p,v in rows))
    lifted = []
    direct = 0
    for p,v in rows:
        k,sharp = first_lift(p)
        assert v >= k and (k == v) == sharp
        if not sharp: lifted.append((p,k,v))
        if p <= 1100 or not sharp and p <= 3000:
            assert matrix_v(p) == v
            direct += 1
        if p in (73,89,127,257,337,1009,1021):
            print("matrix and polynomial",p,v)
    print("first lift checks",len(rows),"direct determinants",direct)
    print("above first bound, p k v",lifted)
    for H in [17,33,2**10,2**32,2**64,2**100]:
        total = deficient = old = 0
        for p,v in rows:
            t = v+2
            m = (2*H**t).bit_length()-1
            assert 2**m <= 2*H**t < 2**(m+1)
            if p-1>12*t*m:
                total += 1
                deficient += v>0
            M = ((2*(4*H)**t)**4-1).bit_length()
            old += p-1>48*M*(t*(t+1)//2)
        print("H0",H,"basic",old,"sharper",total,"including v>0",deficient)
