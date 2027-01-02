"""Independent check in F_2[z]/Phi_p, no rational function simplifications."""
from fractions import Fraction
from math import gcd, isqrt
from functools import cache


def real():
    grid = sorted({Fraction(i,j) for j in range(1,19) for i in range(j//2+1)})
    for a,b in zip(grid,grid[1:]):
        x = (a+b)/2
        def neg(*l):
            return sum(int(i*x) for i in l)%2
        # Decreasing cos on the folded interval. Only differences of signs matter.
        def fold(i):
            return min(i*x%1,-i*x%1)
        h,k,l,m = map(fold,(1,2,7,11))
        R,T = (h-l)*(k-m),(h-m)*(k-l)
        assert R*T*(R-T)
        for u,v in [(1-neg(18),neg(4,5,9)),(0,neg(1,4,9,12))]:
            low = min(0,R,T)
            assert (v==0 if low==0 else u==0 if low==R else u==v)
    print("real intervals checked (refined grid)", len(grid)-1)


def even(p):
    # For each product use the permutation of sign classes induced by i*j.
    def pair(i,j):
        return sum((i*k%p%4 in (2,3)) and (j*k%p%4 in (2,3))
                   for k in range(1,p//2+1))%2
    def test(i,j,k,l):
        return pair(i,k)^pair(i,l)^pair(j,k)^pair(j,l)
    return test(1,2,7,11), test(7,2,1,11)


def audit(p):
    d,f,n = p//2,p//4,p//24
    signs = {pow(j,2,p) for j in range(1,d+1)}
    one = (1<<p)-2
    def eta(i):
        return (1<<(i%p)) ^ (1<<(-i%p))
    def mul(x,y):
        # Cyclic convolution, then clear constant coefficient using Phi_p.
        if x.bit_count()<y.bit_count():
            x,y = y,x
        v = 0
        while y:
            j = (y&-y).bit_length()-1
            y &= y-1
            v ^= (x<<j & (one+1)) ^ (x>>(p-j))
        return v^(one+1 if v&1 else 0)
    @cache
    def s(i):
        return sum(1<<(i*j%p) for j in range(1,p,2))
    def arm(i,j):
        a = s(i+j)^s(i-j)
        assert mul(a,eta(i)^eta(j)) == eta(j)
        return a
    D = sum(eta(i) for i in range(1,d+1) if i in signs)
    def tr(x):
        # Orbit sums form complementary idempotents, possibly exchanged.
        assert x&1 == 0
        return tuple((x & w & ((1<<(d+1))-1)).bit_count()%2 for w in (D,D^one))
    def scalar(x):
        a,b = tr(x)
        assert a==b
        return a
    def total(x):
        a,b = tr(x)
        return a^b
    X,Y = s(1)^s(3),s(1)^s(2)
    X3 = mul(X,mul(X,X))
    assert X3 == sum(1<<j for j in range(1,p) if j%12 not in (0,5,8,9))
    assert scalar(X3)==1-n%2 and total(X)==1 and total(mul(Y,mul(Y,Y)))==n%2
    r,t,h = arm(1,7)^arm(2,11),arm(1,11)^arm(2,7),arm(1,2)^arm(7,11)
    u,v,w = one^s(18)^s(2),s(4)^s(5)^s(9)^s(2),s(1)^s(4)^s(9)^s(12)
    M = [[scalar(mul(a,c)^mul(b,e)) for c,e in [(r^t,r^one),(r,r^h)]]
         for a,b in [(u,v),(0,w)]]
    assert M==[[1,n%2],[1,1-n%2]]
    def terminal(fn):
        a,b,c,e = map(fn,(1,2,7,11))
        return mul(a^b,c^e),mul(c^b,a^e)
    assert list(map(scalar,terminal(eta)))==[int(13 not in signs)]*2
    assert tuple(map(total,terminal(lambda i:s(i)^s(2*i))))==even(p)
    return int(77 in signs and 13 not in signs),int(any(even(p)))


if __name__ == "__main__":
    real()
    # The parity test is periodic with period 16*7*11.
    rows = [p for p in range(9,1234,8) if gcd(p,77)==1]
    print("even sufficient test, unit classes 1 mod 8:",sum(any(even(p)) for p in rows),"/",len(rows))
    counts = {17: [0,0,0], 41: [0,0,0]}
    for p in range(41,3000,24):
        if any(p%i==0 for i in range(2,isqrt(p)+1)):
            continue
        if next(i for i in range(1,p) if pow(2,i,p) in (1,p-1))!=p//4:
            continue
        a,b = audit(p)
        row = counts[p%48]
        row[0] += 1
        row[1] += a
        row[2] += a*b
    print("p < 3000, mod 48: matrix checked, also aligned and infinity nonzero, also even sufficient")
    print(counts)
    print("No circular rank or odd-center check.")
