"""Exact checks of the two-period proof, Python 3, standard library."""
from math import gcd
from random import Random
from itertools import product
rng = Random(28)


def mask(d,q,k):
    y = [0]*q
    for j in range(-k,k+1):
        y[j%q] ^= int(gcd(d,j)==1)
    return y


def split_tests():
    checks=0
    for p,w,s,sign in product((5,7,11),(3,5,15),(4,8),(-1,1)):
        if gcd(p,w)>1:
            continue
        q=s*p*w+sign  # primality unnecessary
        for k in (0,1,q//2,p*w*q//6,p*w*q//3,p*w*q//2,rng.randrange(p*w*q)):
            y=mask(p*w,q,k)
            left=mask(w,q,k)
            right=mask(w,q,k//p)
            for x in range(q):
                assert y[p*x%q]==left[p*x%q]^right[x]
                checks+=1
    print("Split identity",checks)


def word(z,lists,d):
    return sum(gcd(i*z+v,d)==1 for i,L,U in lists for v in range(L,U+1))%2


def lifts():
    checks=0
    for w in (3,5,15,35):
        p=79
        slopes=[i for i in (1,3,5,7) if i%w]
        for _ in range(30):
            lists=[]
            for i in slopes:
                for _ in range(2):
                    L=rng.randint(-100,15)
                    lists.append((i,L,L+rng.randrange(50)))
            for z in range(w):
                # Among the lifts some first difference agrees even when
                # the words themselves have different values.
                reduced=word(z+1,lists,w)^word(z,lists,w)
                start=rng.randrange(p)
                length=1+2*sum(i for i,_,_ in lists)
                assert any(word(y+1,lists,w*p)^word(y,lists,w*p)==reduced
                           for y in (z+j*w for j in range(start,start+length)))
                checks+=1
            assert sum(word(z,lists,w) for z in range(w))%2==0
    print("Difference lifts",checks)


def gaps():
    checks=0
    for n in range(2,40):
        # All integer comparisons, including both signs of q-sa.
        p=2500*n**7+1
        w=3
        for s,sign in product((4,8,12,20,104,400),(-1,1)):
            q=s*p*w+sign
            for i,j in product(range(1,n+1,2),repeat=2):
                m=6*i*j
                assert m%s
                t=p*w*m%q
                assert min(t,q-t)>m*384*n**5*w
                checks+=1
            assert 2*(6*n*n+192*n**5)*w*6*n*n<q
            assert n*(4608*n**5*w+12)<q-1
    print("Separation bounds",checks)
    # With an even multiplier the denominator can absorb the factor four.
    assert 6*1*2%4==0


if __name__=="__main__":
    split_tests()
    lifts()
    gaps()
