"""Integer checks for three-cycle.md. Run with Python 3."""
from itertools import product
from math import gcd, isqrt, prod


def prime(n):
    return n >= 2 and all(n%i for i in range(2,isqrt(n)+1))


def bit(n,l):
    z = pow(n,(l-1)//2,l)
    assert z in (1,l-1)
    return int(z != 1)


def factor(k,a,b):
    return {1:a-b,2:a+b,3:a*a+a*b+b*b}[k]


def allowed(p):
    return (p%60==1 and p%7 in (2,4) and prime(p)
            and bit(p,29)==bit(p,421)==0)


def words():
    tests = [(29,8,22,(1,9,25),('100','001','001')),
             (421,177,245,(1,121,361),('010','011','011'))]
    out = {}
    for l,a,b,js,expected in tests:
        assert prime(l) and l%4==1
        assert (a+b-1)%l==(a*b-2)%l==0
        assert tuple(j%7 for j in js)==(1,2,4)
        assert all((j-1)%((l-1)//7)==0 for j in js)
        for k in (1,2,3):
            f = [bit(factor(k,pow(a,j,l),pow(b,j,l)),l) for j in js]
            assert ''.join(map(str,f))==expected[k-1]
            out[k,l] = (a,b,tuple(z^(sum(f)%2) for z in f))
    return out


def check_patterns(rows,primes):
    count = 0
    for es in product(range(5), repeat=4):
        if not any(es):
            continue
        m = prod(p for p,e in zip(primes,es) if e)
        s = prod(p**e for p,e in zip(primes,es))//m
        pos = (1,2,4).index(s*pow(m,-1,7)%7)
        terms = [(s,1)]
        for p,e in zip(primes,es):
            if e:
                terms += [(d*p,-sign) for d,sign in terms]
        for k in (1,2,3):
            detected = False
            for l in (29,421):
                a,b,g = rows[k,l]
                c = 1
                for d,sign in terms:
                    v = factor(k,pow(a,d,l),pow(b,d,l))
                    c = c*pow(v,sign,l)%l
                assert bit(c,l)==g[pos]
                detected |= bool(g[pos])
            assert detected
            count += 1
    print("paired modular checks",count)

def direct(primes):
    # Remove the discriminant and earlier primes via strong divisibility.
    u = [0,1]
    for i in range(2,3*max(primes)+1):
        u.append(u[-1]-2*u[-2])
    for p in primes:
        for k in (1,2,3):
            n = p*k
            old = 7*abs(u[k])
            if k>1:
                old *= abs(u[p])
            value = abs(u[n])
            while (g:=gcd(value,old))>1:
                value //= g
            assert isqrt(value)**2 != value
    print("direct witness checks", 3*len(primes))


if __name__=="__main__":
    primes = [p for p in range(61,50000,60) if allowed(p)][:4]
    print("first four primes",primes)
    assert len(primes)==4 and primes[:2]==[3061,3301]
    check_patterns(words(),primes)
    direct(primes)
