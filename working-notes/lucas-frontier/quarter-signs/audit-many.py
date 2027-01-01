"""Check norm operators in the full cyclotomic residue algebra. Standard Python."""
from functools import reduce
from itertools import combinations
from math import isqrt
from operator import xor


def bits(x):
    while x:
        yield (x & -x).bit_length()-1
        x &= x-1


def add(xs):
    return reduce(xor, xs, 0)


def basis(pairs):
    piv = {}
    for x, y in pairs:
        while x:
            k = x.bit_length()
            if k not in piv:
                piv[k] = x, y
                break
            u, v = piv[k]
            x ^= u
            y ^= v
    return piv


def solve(piv, x):
    y = 0
    while x:
        u, v = piv[x.bit_length()]
        x ^= u
        y ^= v
    return y


def rank(rows):
    return len(basis((x,0) for x in rows))


def parity(x):
    return x.bit_count() % 2


def left(rows):
    n = len(rows)
    piv = {}
    result = []
    for j,x in enumerate(rows):
        y = 1 << j
        while x:
            k = x.bit_length()
            if k not in piv:
                piv[k] = x,y
                break
            u,v = piv[k]
            x ^= u
            y ^= v
        else:
            result.append(y)
    return result


def rem(x, y):
    while x.bit_length() >= y.bit_length():
        x ^= y << (x.bit_length()-y.bit_length())
    return x


def gcd(x, y):
    while y:
        x,y = y,rem(x,y)
    return x


def setup(p):
    assert all(p % j for j in range(2,isqrt(p)+1))
    d = p//2
    f = 1
    while pow(2,f,p) not in (1,p-1):
        f += 1
    r = d//f
    assert f % 2 == 0
    g = next(i for i in range(3,p,2)
             if all(pow(i,(p-1)//j,p) != 1 for j in range(2,p) if (p-1)%j == 0))
    assert pow(g,d,p) == p-1
    def orbit(j):
        return sum(1 << (j*pow(2,k,p)%p) for k in range(2*f))
    O = [orbit(pow(g,i,p)) for i in range(r)]
    phi = (1<<p)-1
    assert add(O) == phi-1
    # Select one dyadic factor by its values on a basis of idempotents.
    factor = phi
    for o in O:
        q = gcd(factor,o)
        if q != 1:
            factor = q
    assert factor.bit_length() == 2*f+1
    roots = [rem(o,factor) for o in O]
    assert all(x in (0,1) for x in roots)
    def project(a):
        c = [a[pow(g,i,p)] for i in range(r)]
        assert add(o for o,b in zip(O,c) if b) == sum(a[i]<<i for i in range(p))
        return sum(add(c[j]*roots[(j+i)%r] for j in range(r))<<i for i in range(r))

    # Product of f conjugates of E_g. Work mod 8 with cyclic exponents.
    def mul(a,b):
        w = (64*p).bit_length()
        m = (1 << (p*w))-1
        def pack(x): return sum(t<<(i*w) for i,t in enumerate(x))
        x = pack(a)*pack(b)
        x = (x & m)+(x >> (p*w))
        return [(x >> (i*w)) & 7 for i in range(p)]
    def norm(k):
        if k==1:
            return [int(min(i,p-i) <= g//2) for i in range(p)]
        a = norm(k//2)
        v = pow(2,-(k//2),p)
        b = mul(a,[a[i*v%p] for i in range(p)])
        if k%2:
            v = pow(2,1-k,p)
            b = mul(b,[int(min(i*v%p,-i*v%p)<=g//2) for i in range(p)])
        return b
    a = norm(f)
    a[0] -= 1
    a = [(x-a[0])%8 for x in a]
    assert all(x%2==0 for x in a)
    a = [x//2 for x in a]
    u = mul(a,a)
    c = [(x+y-u[0])%4 for x,y in zip(a,u)]
    assert all(x%2==0 for x in c)
    b = project([x%2 for x in a])
    n = project([x//2 for x in c])
    assert parity(b) and not parity(n)
    mask = (1<<r)-1
    def rot(x,j):
        return ((x>>j)|(x<<(r-j))) & mask
    piv = basis((rot(b,i),rot(n,i)) for i in range(r))
    if len(piv)!=r:
        print(p,f,r,"insufficient digit span")
        return None
    H = [solve(piv,1<<j) for j in range(r)]
    assert add(H)==0
    C = {0}
    x = 0
    for i in range(2*r):
        x ^= rot(b,i%r)
        C.add(x)
    C = {x^y for x in C for y in C}
    Z = {x^y for x in C for y in C}
    W = {}
    for z in Z:
        hz = solve(piv,z)
        cols = [(h if z>>j&1 else 0) ^ (hz & (1<<j)) for j,h in enumerate(H)]
        assert add(cols)==0
        if rank(cols)==r-1:
            rows = [sum((col>>i&1)<<j for j,col in enumerate(cols)) for i in range(r)]
            W[z], = left(rows)
    return f,r,b,n,H,C,W,g,factor


if __name__ == '__main__':
    for p in (97,241,257,353,433,577,641,673,1153,1217,1601,1889,2017,2689,3361,4481,5441):
        data = setup(p)
        if data:
            f,r,b,n,H,C,W,g,_ = data
            print(p, f, r, g, hex(b),hex(n),hex(H[0]),len(C),len(W),rank(W.values()),flush=True)
