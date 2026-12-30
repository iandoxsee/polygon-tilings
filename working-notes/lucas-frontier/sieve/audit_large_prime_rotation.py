"""Finite precondition and identity checks. Standard Python 3."""
from math import gcd,isqrt
from random import Random

assert __debug__


def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))


def prefix(q,d,k):
    z = bytearray(q)
    for i in range(-k,k+1):
        if gcd(i,d)==1:
            z[i%q] ^= 1
    return z


def add(x,y):
    return bytearray(a^b for a,b in zip(x,y))


def delta(x,j):
    j %= len(x)
    return add(x,x[j:]+x[:j])


def turn(x,j):
    return bytearray(x[j*r%len(x)] for r in range(len(x)))


def mixed(x,j):
    return delta(delta(x,1),j)


def progressions(q,w,p,j,k,l):
    a = w*p
    Y,E,Z = (add(prefix(q,d,k//f),prefix(q,d,l//f)) for d,f in [(a,1),(w,1),(w,p)])
    assert Y==add(E,turn(Z,pow(p,-1,q)))
    diff = delta(add(Y,E),1)
    # Outside global list changes only endpoints divisible by p can contribute.
    for x,hit in enumerate(diff):
        if not hit:
            continue
        possible = False
        for h in (k,l):
            left = -(h+x)//q + int((h+x)%q!=0)
            right = (h-x)//q
            if (x-h)%q==0 or (x+h+1)%q==0:
                possible = True
            if (x+left)%p==0 or (x+right+1)%p==0:
                possible = True
        assert possible
    sym = add(Y,turn(Y,j))
    A = mixed(Y,j)
    assert mixed(sym,j) == bytearray(A[x]^A[(j*x-1)%q] for x in range(q))
    if j%p==0 and j*j==q-1:
        b=j//p
        assert b%w==0
        G = add(E,turn(Z,b))
        assert add(G,turn(G,j))==sym
        assert sum(delta(add(G,E),1))<=4*b
    return Z


def checks():
    rng = Random(1647)
    trials = near = 0
    for q in range(13,1200,4):
        if not prime(q):
            continue
        j = next(x for x in range(1,q) if (x*x+1)%q==0)
        ps = [p for p in range(3,(q-1)//4+1,2) if (q-1)%p==0 and prime(p)]
        for p in ps:
            options = [1]+[w for w in ps if w<p]
            for w in options:
                h=p*w
                for l in (0,h*q//6,h*q//3):
                    for k in (0,1,q//2,q, rng.randrange(h*q//2)):
                        progressions(q,w,p,j,k,l)
                        trials += 1
            s=(q-1)//p
            for u in range(1,p):
                if u*u>=p:
                    break
                for v in range(1,100):
                    M,r=divmod(u*u+p*p*v*v,q)
                    if r or M>=p:
                        continue
                    assert s%p==0 and isqrt(s//p)**2==s//p
                    assert q==1+(p*(v//u))**2
                    near += 1
    print(trials,'split and mixed checks,',near,'short ratios')
    q,w,p,j=4357,3,11,66
    assert prime(q)
    Z=progressions(q,w,p,j,10000,0)
    rotated=turn(Z,6)
    print('Example, runs of ones on x=0,...,4356')
    print([(x,y-1) for x,y in zip([i for i,z in enumerate(rotated) if z and not rotated[i-1]],
                                  [i for i,z in enumerate(rotated) if not z and rotated[i-1]])])


if __name__=='__main__':
    checks()
