"""Check the gcd formulas against signed-grid determinants and modular gcds.

Polynomials use increasing powers of u = t^2. Only Python's standard library
is required. Run from the pillows folder, with assertions enabled.
"""
from math import gcd
import sys
from check import polynomial, quotient
from factors import small

if not __debug__:
    raise RuntimeError("Enable assertions")


def multiply(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return c


def power(f,k):
    assert k >= 0
    a = [1]
    for _ in range(k):
        a = multiply(a,f)
    return a


def split(n):
    if n <= 3:
        return {'Z':[1],'S':[1],'L':[1]}
    z = polynomial(n-3)[::2]
    s = small(n)[::2]
    w = quotient(s,z)
    assert w and len(w)%2 and w[0] == 1
    b = [1]
    for i in range(1,len(w)//2+1):
        a = w[i]-sum(b[j]*b[i-j] for j in range(1,i))
        assert a >= 0 and a%2 == 0
        b.append(a//2)
    assert multiply(s,multiply(b,b)) == z
    return {'Z':z,'S':s,'L':b}


def ones(n):
    return n//2-1 if n%2 == 0 else 0


def twos(n):
    return int(n%7 == 0) + int(n%12 == 0) + 2*int(n%30 == 0)


def prediction(m,n,kind,base):
    g = gcd(m,n)
    if kind == 'S':
        return base
    def a(j):
        if kind == 'Z':
            return ones(j)
        return (ones(j)-int(j%4 == 0))//2
    scale = 2 if kind == 'Z' else 1
    result = multiply(base,power([1,1],min(a(m),a(n))-a(g)))
    result = multiply(result,power([1,2],scale*(min(twos(m),twos(n))-twos(g))))
    for d,e,f in [(15,20,[1,5,5]), (16,24,[1,6,7])]:
        if g%d and g%e and ((m%d == 0 and n%e == 0) or (n%d == 0 and m%e == 0)):
            result = multiply(result,power(f,scale))
    return result


def coprime(a,b):
    # Degree-preserving reduction gives an upper bound on the gcd degree.
    if len(a) == 1 or len(b) == 1:
        return True
    for p in (1000000007,1000000009,998244353):
        if (a[-1]*b[-1])%p == 0:
            continue
        x,y = [v%p for v in a], [v%p for v in b]
        while len(y)>1:
            inv = pow(y[-1],-1,p)
            while len(x) >= len(y):
                c = x[-1]*inv%p
                k = len(x)-len(y)
                for j,v in enumerate(y):
                    x[k+j] = (x[k+j]-c*v)%p
                while x and not x[-1]:
                    x.pop()
            x,y = y,x
        if y:
            return True
    return False


def verify(limit=30):
    assert limit >= 24
    polys = {n:split(n) for n in range(1,limit+1)}
    checks = 0
    for n in range(4,limit+1):
        for m in range(4,n+1):
            for kind in ('Z','S','L'):
                h = prediction(m,n,kind,polys[gcd(m,n)][kind])
                a = quotient(h,polys[m][kind])
                b = quotient(h,polys[n][kind])
                assert a and b and min(a+b) >= 0 and coprime(a,b), (m,n,kind,h)
                if kind == 'Z' and (m,n) in ((7,12),(15,20),(16,24)):
                    print('GCD at shifted indices',m,n,h)
                checks += 1
    print('Verified',checks,'polynomial gcds through shifted index',limit)


if __name__ == '__main__':
    verify(int(sys.argv[1]) if len(sys.argv)>1 else 30)
