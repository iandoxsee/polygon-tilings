"""Direct tests of the corrected descent and prime comparison. No dependencies."""
from collections import Counter
from functools import cache
from math import gcd,isqrt,prod

if not __debug__:
    raise RuntimeError("Enable assertions")
counts = Counter()


@cache
def pair(B,n):
    """Fast doubling gives F_n and F_{n+1}."""
    if n == 0:
        return 0,1
    a,b = pair(B,n//2)
    c,d = a*(2*b-B*a),a*a+b*b
    return (d,c+B*d) if n%2 else (c,d)


def F(B,n):
    return pair(B,n)[0]


def V(B,n):
    a,b = pair(B,n)
    return 2*b-B*a


def jac(x,m):
    assert m > 0 and m%2
    x %= m
    sign = 1
    while x:
        shift = (x&-x).bit_length()-1
        x >>= shift
        if shift%2 and m%8 in (3,5):
            sign = -sign
        if x%4 == m%4 == 3:
            sign = -sign
        x,m = m%x,x
    return sign if m == 1 else 0


def f(p,a):
    a %= p
    a += (1-a%2)*p
    assert gcd(a,p)==1
    return sum(a*i//p+2*a*i//p for i in range(p//6+1,p//3+1))%2


for B in (1,3,5,7,11):
    for r in (2,4,8,16):
        for t in range(3,50,6):
            for m in range(t+2,100,2):
                if gcd(t,m) != 1:
                    continue
                k = abs(m-2*t)
                assert V(B,t)%8 == 4
                assert V(B,r*m)%8 == V(B,r*k)%8
                assert F(B,m)%4 == F(B,k)%4 == 1
                counts["failed old mod-8 claim"] += (F(B,m)%8 != F(B,k)%8)
                def S(j):
                    return (jac(F(B,r*t)//F(B,r),V(B,r*j))*
                            jac(V(B,t),F(B,j)))
                assert S(m) == S(k) == jac(-1,t)
                counts["corrected descent steps"] += 1

for p in range(5,100):
    if any(p%d == 0 for d in range(2,isqrt(p)+1)):
        continue
    assert any(f(p,x) for x in range(1,p))
    assert any(f(p,x)^f(p,2*x) for x in range(1,p))
    for B in (1,3,7):
        for r in (2,4,8):
            for L in (1,3):
                den = prod(V(B,r*m) for m in (1,p))
                if L == 3:
                    den *= prod(V(B,3*r*m)//2 for m in (1,p))
                baseline = jac(F(B,L*r*p),den)
                assert baseline == jac(3,p)
                for t in range(1,2*p,2):
                    v = L*t
                    bit = (f(p,v)^f(p,2*v)) if v%p else 0
                    assert baseline*jac(F(B,r*v),den) == (-1)**bit
                    counts["prime symbol comparisons"] += 1
                counts["nonunit baselines"] += 1

for p in range(5,4096,2):
    if any(p%d == 0 for d in range(2,isqrt(p)+1)):
        continue
    v = p-1 if p%4 == 1 else p+1
    k = (v&-v)//2
    assert f(p,k+p)^f(p,2*k+p)
    assert jac(V(1,k),F(1,p)) == -1
    counts["explicit prime witnesses"] += 1

for p in range(13,8192,4):
    if any(p%d == 0 for d in range(2,isqrt(p)+1)):
        continue
    x,y = 0,1
    for rank in range(1,p+2):
        x,y = y,(x+y)%p
        if not x:
            break
    assert not x
    cofactor = rank//(rank&-rank)
    if cofactor not in (1,3) or rank%4:
        continue
    for w in (1,p):
        s = w*rank//2
        def Fmod(k):
            x,y = 0,1
            for z in bin(k)[2:]:
                c,d = x*(2*y-x)%p,(x*x+y*y)%p
                x,y = (d,(c+d)%p) if z=="1" else (c,d)
            return x
        a = Fmod(s)
        assert a and Fmod(w)
        for t in (1,3,5,11,p,p+2):
            b = Fmod(s*t)
            assert (a*(-1)**(t//2)-b)%p == 0
            assert jac(a,p) == jac(b,p)
            counts["rank-twist comparisons"] += 1

for key,value in counts.items():
    print(key,value)
