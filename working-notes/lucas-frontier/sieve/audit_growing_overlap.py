"""Illustrate divisor collisions and verify no-wrap counts independently."""
from math import gcd, isqrt


def prime(n):
    return n > 1 and all(n % i for i in range(2, isqrt(n)+1))


def illustration():
    v = 5767169
    q = 10*v+3
    assert prime(v) and prime(q)
    assert v-1 == 11*2**19 and 2**5 % 11 == 10
    M, B = 3*q, 16**4
    assert q % v == 3 and M % v == 9 and 18*B+2 < v
    assert all(j*u % v not in (2,v-2)
               for j in range(1,2*B+1) for u in (3,q,M))
    m, K = v*M, (B+1)*M
    assert 100*K < 2*m
    print("v, q, B, m, upper cutoff:", v,q,B,m,K)
    for s in range(1,100):
        if gcd(s,m)>1 or (s+1)*K>=m:
            continue
        X = K//s
        count = X-X//3-X//v-X//q+X//(3*v)+X//(3*q)+X//(v*q)-X//m
        if count % 2:
            print("odd example, multiplier and overlap:",s,count)
            break
    else:
        raise AssertionError


def direct():
    cases = 0
    for m in (3*5*7, 5*7*11, 3*5*7*11, 3*5*7*11*13):
        H = m//2
        for K in (1,2,3,5,9,19,23,31,41,67,93,128,231):
            if 2*K >= H:
                continue
            for tail in (False, True):
                X, b = (2*K-1, 2*m) if tail else (K,m)
                S = {i for i in (range(H-K+1,H+1) if tail else range(1,K+1))
                     if gcd(i,m)==1}
                for s in range(1,min(251,m//X)):
                    if (s+1)*X>=m or gcd(s,b)>1:
                        continue
                    actual = sum(min(s*x % m, -s*x % m) in S for x in S)
                    predicted = sum(gcd(i,b)==1 for i in range(1,X//s+1))
                    assert actual == predicted, (m,K,s,tail)
                    cases += 1
    print("direct counts:",cases)


if __name__ == '__main__':
    illustration()
    direct()
