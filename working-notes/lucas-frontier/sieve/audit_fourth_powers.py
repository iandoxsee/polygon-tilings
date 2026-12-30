"""Fourth-power test. Python 3.9+ and SymPy. Ian Doxsee used Astra 6.3 extensively.

Compute T by direct polynomial inversion and binary elimination in the real
basis. Independently use the formula with nonprimitive powers from the note.
All sets in the output are supports of binary rows.
"""
from math import gcd, prod
from sympy import cyclotomic_poly, factorint


def reduce(a, M):
    while a.bit_length() >= M.bit_length():
        a ^= M << (a.bit_length() - M.bit_length())
    return a


def inverse(a, M):
    u, v, b = 1, 0, M
    while a:
        if a.bit_length() < b.bit_length():
            a, b, u, v = b, a, v, u
        d = a.bit_length() - b.bit_length()
        a ^= b << d
        u ^= v << d
    assert b == 1
    return reduce(v, M)


def digit(D, G):
    poly = cyclotomic_poly(D, polys=True)
    modulus = sum((int(c) % 2) << k for k,c in enumerate(reversed(poly.all_coeffs())))
    vecs = {}
    for k, j in enumerate(G):
        v = reduce((1 << j) ^ (1 << (D-j)), modulus)
        mask = 1 << k
        while v.bit_length() in vecs:
            r, s = vecs[v.bit_length()]
            v ^= r
            mask ^= s
        assert v
        vecs[v.bit_length()] = v, mask
    v = inverse(3 ^ (1 << (D-1)), modulus)
    mask = 0
    while v:
        r, s = vecs[v.bit_length()]
        v ^= r
        mask ^= s
    return {j for k,j in enumerate(G) if mask >> k & 1}


def folded(D, G):
    S = set()
    for j in range(D//3+1,D//2+1):
        m = D // gcd(j,D)
        S ^= {a for a in G if (a-3*j)%m == 0 or (a+3*j)%m == 0}
    return S


def order2(D):
    k, x = 1, 2
    while x not in (1,D-1):
        k, x = k+1, 2*x%D
    return k


def audit(D, g, h, a, expected):
    primes = sorted(factorint(D))
    assert prod(primes)==D and gcd(D,6*a)==1
    q = max(primes)
    assert (q+1)%(D//q) and (q-1)%(D//q)
    G = [j for j in range(1,D//2+1) if gcd(j,D)==1]
    d = order2(D)
    assert len(G)==d*h
    idx = {}
    for i in range(h):
        x = pow(g,i,D)
        for _ in range(d):
            key = min(x,D-x)
            assert key not in idx
            idx[key] = i
            x = 2*x%D
    assert sorted(idx)==G

    def row(entries, m=h):
        bits = set()
        for t in entries:
            bits ^= {t%m}
        return bits

    def mul(A, B):
        return row(i+j for i in A for j in B)

    def signs(b):
        return row(idx[j] for j in G if j*b//D%2)

    def shift(Z, i):
        return row(j+i for j in Z)

    S = digit(D,G)
    assert S == folded(D,G)
    T = row(idx[j] for j in S)
    R = signs(3)
    assert mul(T,T)==shift(mul(R,R),2*idx[3])
    W = mul(mul(signs(a),signs(a)), T)
    assert sorted(W)==expected and shift(W,4)!=W
    # Contrast the older odd quotient on the full conductor.
    odd = h // (h & -h)
    assert not row(R,odd) and not row(T,odd)
    if D in (1261,2321):
        assert not mul(R,R) and not mul(T,T)
        # Every proper useful conductor is one prime, with no odd part.
        assert all((p-1)//2//order2(p) in (1,2) for p in primes)
    if odd>1:
        # Check the fourth difference against each allowed multiplier
        # separately. Joint injectivity is proved in the text.
        V = W ^ shift(W,4)
        for i in range(h):
            if i%odd:
                assert V ^ shift(V,i)
    print(D, 'h',h,'g',g,'a',a,'R',sorted(R),'T',sorted(T),
          'A',sorted(signs(a)),'W',sorted(W))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    audit(533,3,8,3,[0,2,3,5])
    audit(949,5,12,3,[0,2,3,5,6,8,9,11])
    audit(1261,5,12,5,[0,4,6,10])
    audit(2321,13,10,5,[2,4,7,9])


def shape(moduli):
    """Compute dimension from all mixed-difference equations by elimination."""
    from itertools import product
    elems = list(product(*(range(m) for m in moduli)))
    pos = {x:i for i,x in enumerate(elems)}
    def add(x,y):
        return tuple((a+b)%m for a,b,m in zip(x,y,moduli))
    def difference(x,w):
        return w ^ {add(x,z) for z in w}
    pivots = {}
    for g,h,j in product(elems,repeat=3):
        row = difference(j,difference(h,difference(add(g,g),{elems[0]})))
        for t in elems:
            mask = sum(1 << pos[add(t,z)] for z in row)
            while mask.bit_length() in pivots:
                mask ^= pivots[mask.bit_length()]
            if mask:
                pivots[mask.bit_length()] = mask
    s = sum(m%4==0 for m in moduli)
    t = sum(m%4==2 for m in moduli)
    dim = len(elems)-len(pivots)
    assert dim == 2**(s+t) + s*(1+s+t)
    print(moduli, "mixed-difference dimension",dim)


if __name__=='__main__':
    for residue_groups in [(4,4),(4,2,2),(8,2),(3,4)]:
        shape(residue_groups)


def returning(p, q, b, c, involution, expected):
    D = p*q
    assert q%p in [1,p-1]
    G = [j for j in range(1,D//2+1) if gcd(j,D)==1]
    def key(i):
        i %= D
        return min(i,D-i)
    labels = {}
    for i in G:
        j = i
        while j not in labels:
            labels[j] = i
            j = key(2*j)
    assert len(set(labels.values()))==b
    C = {labels[i] for i in G if i%p in (1,p-1)}
    assert len(C)==c and involution in C
    assert labels[key(involution*involution)]==1
    assert (involution==1) == (c%2==1)

    def row(xs):
        bits = set()
        for x in xs:
            bits ^= {min(labels[key(x)],labels[key(x*involution)])}
        return bits
    S = [i for i in G if 3*i>D]
    assert all(sum(i%p in (j,p-j) for i in S)%2==0 for j in range(1,p//2+1))
    T = row(digit(D,G))
    W = row(x*x*y for x in row(S) for y in T)
    assert sorted(W)==expected and row(81*x for x in W)!=W
    print(D,'returning case, projected W',sorted(W))


if __name__=='__main__':
    returning(31,61,15,5,1,[1,5,11,13,17,19,39,45,53,65])
    returning(31,311,30,10,201,[25,27,29,41,45,111])
