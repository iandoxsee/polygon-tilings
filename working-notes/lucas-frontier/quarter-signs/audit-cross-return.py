"""Pure modular recurrence audit for CrossReturn.lean."""
from math import gcd, isqrt
from collections import Counter

if not __debug__:
    raise RuntimeError('Assertions must be enabled')


def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


def hit(a,d):
    return a%d in (1,d-1)


def cross(p,q,d,s):
    return (q-s*p)%d == (p*q-s)%d == (q-s*p+p*q-s)%(2*d) == 0


def reason(p,q,l,d):
    if hit(p,d): return 'p'
    if p>l+1 and hit(q,d): return 'q'
    if cross(p,q,d,1): return 'plus'
    if cross(p,q,d,-1): return 'minus'


def term(P,Q,j,l):
    a,b=0,1
    while j:
        a,b=b,(P*b-Q*a)%l
        j-=1
    return a


def test():
    stats=Counter()
    ps=[p for p in range(3,200) if prime(p)]
    for l in [5,7,11,13,17,19,23,29,31,37,41,43]:
        pairs=[]
        for p in ps:
            for q in ps:
                if q<=max(p,l+1): continue
                a,b=[reason(p,q,l,d) for d in (l-1,l+1)]
                if a and b and ('plus' in (a,b) or 'minus' in (a,b)):
                    pairs.append((p,q,a,b))
        squares={a*a%l for a in range(1,l)}
        for p,q,a,b in pairs[:6]:
            for A in range(l):
                for B in range(l):
                    if A==B==0: continue
                    v=(2*term(A,B,p+1,l)-A*term(A,B,p,l))%l
                    y=term(A,B,q,l)*term(v,pow(B,p,l),q,l)%l
                    assert y in squares
                    stats[a,b]+=1
    print(dict(stats), sum(stats.values()))
    for p,q in [(29,521),(19,571)]:
        t=q if q%3==1 else -q
        assert pow(t,5,11)==10
        assert all(reason(p,q,11,d) for d in (10,12))
        assert not any(pow(t,(l-1)//2,l)==l-1 and
                       all(hit(p,d) or hit(q,d) for d in (l-1,l+1))
                       for l in range(3,q-1,2) if prime(l))
        P=1
        Q=next(B for B in range(8,8*q,8) if term(P,B,p,q)==0)
        assert (P*P-4*Q)%q
        assert all(term(P,Q,j,q) for j in range(1,p))
        print('P Q rank q',P,Q,p,q)


if __name__=='__main__':
    test()

