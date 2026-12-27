"""Aztec 3-pillows via a signed adjacency determinant. No product formula used."""
import sys


def determinant(a):
    prev = 1
    for k in range(len(a)):
        if not a[k][k]:
            i = next(i for i in range(k+1, len(a)) if a[i][k])
            a[k], a[i] = a[i], a[k]
        for i in range(k+1, len(a)):
            b = a[i][k]
            for j in range(k+1, len(a)):
                a[i][j], rem = divmod(a[i][j]*a[k][k] - b*a[k][j], prev)
                assert rem == 0
        prev = a[k][k]
    return abs(prev)


def weighted(n, horizontal):
    w = 2*n
    top = [1+min(x//3, w-1-x) for x in range(w)]
    bot = [1-y for y in top[::-1]]
    base = [(x,y) for x,y in enumerate(bot) if (x+y)%2]
    d = len(base)
    values = {p: [int(j == i) for j in range(d)] for i,p in enumerate(base)}
    zero = [0]*d
    rows = []
    for y in range(min(bot), max(top)+1):
        for x in range(y%2, w, 2):
            if not bot[x] <= y <= top[x]:
                continue
            left = values.get((x-1,y), zero)
            right = values.get((x+1,y), zero)
            down = values.get((x,y-1), zero)
            up = [b-horizontal*(l+r) for b,l,r in zip(down, left, right)]
            if y == top[x]:
                rows.append(up)
            else:
                values[x,y+1] = up
    assert len(rows) == d
    return determinant(rows)


def polynomial(n):
    # The number of dominoes equals the sum of upper half-column heights.
    d = sum(1+min(x//3, 2*n-1-x) for x in range(2*n))
    # Only even powers occur. A base larger than the unweighted count
    # packs the coefficients, taking its square root for the edge weight.
    total = weighted(n, 1)
    h = 1 << ((total.bit_length()+1)//2)
    base = h*h
    number = weighted(n, h)
    z = [0]*(d+1)
    assert d%2 == 0
    for j in range(0,d+1,2):
        number, z[d-j] = divmod(number, base)
    assert number == 0 and z[0] == 1 and not any(z[1::2])
    assert sum(z) == total
    while not z[-1]:
        z.pop()
    return z


def quotient(a, b):
    # Low-degree first. The divisor has constant term one.
    v = b[:]
    q = []
    for k in range(len(b)-len(a)+1):
        c = v[k]
        q.append(c)
        for j,x in enumerate(a):
            v[k+j] -= c*x
    return None if any(v) else q


def main(limit):
    assert limit >= 6
    z = {n: polynomial(n) for n in range(1,limit+1)}
    assert [sum(z[n]) for n in range(1,6)] == [2,5,20,117,1024]
    assert z[1] == [1,0,1] and z[2] == [1,0,3,0,1]
    for m in z:
        for n in z:
            q = quotient(z[m], z[n])
            assert (q is not None) == ((n+3) % (2 if m == 1 else m+3) == 0), (m,n)
            if q is not None:
                assert min(q) >= 0
    print(f'Pillows: all {limit**2} ordered pairs through order {limit} agree')


if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 12)
