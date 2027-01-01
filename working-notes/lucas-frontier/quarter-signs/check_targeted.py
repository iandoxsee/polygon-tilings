"""Finite algebra checks for targeted.md. Python 3.10+, standard library."""
from math import prod,isqrt


def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))


def primitive_check():
    h=127
    M=2**h-1
    N=M//2
    # Lucas-Lehmer primality check.
    assert prime(h)
    t=4
    for _ in range(h-2):
        t=(t*t-2)%M
    assert t==0
    fac={3:3,7:2,19:1,43:1,73:1,127:1,337:1,5419:1,92737:1,
         649657:1,77158673929:1}
    assert prod(q**a for q,a in fac.items())==N and all(map(prime,fac))
    g=next(j for j in range(2,100) if all(pow(j,2*N//q,M)!=1 for q in fac))
    offsets=[1]
    for q in fac:
        u=pow(g,N//q,M)
        offsets.extend([x*u%M for x in offsets])
    assert len(offsets)==len({min(x,M-x) for x in offsets})==2**len(fac)
    for a in range(1,100):
        count=sum(4*min(a*x%M,-a*x%M)>M for x in offsets)
        if count%2:
            print('Mersenne exponent',h,'generator',g,'argument',a,
                  'terms',len(offsets),'negative cosines',count)
            return
    raise AssertionError


if __name__=='__main__':
    assert __debug__
    primitive_check()

from math import gcd
from check_box_sieve import homogeneous

P,Q=56,15
# Each entry is (rank, test prime, normalized word or None for zero
# after two differences). The slots are the folded labels 1,2,4.
DATA=[(9,953,'001'),(9,31439897,'001'),(18,19,'011'),
      (18,3331,'010'),(18,473419,'001'),
      (3,3121,None),(4,1553,None),(6,11,None),(6,281,None),
      (8,17,None),(12,9646561,None),(24,3150529,None)]
OTHER=[3,5,7,769]


def bit(x,l):
    assert x%l
    return int(pow(x,(l-1)//2,l)!=1)


def test_fixed():
    assert len({l for m,l,w in DATA}|set(OTHER))==16
    assert P*P-4*Q==4*769 and all(map(prime,OTHER))
    for m,l,w in DATA:
        assert prime(l) and P*Q*(P*P-4*Q)%l!=0
        u=[0,1]
        for j in range(4*m+1):
            u.append((P*u[-1]-Q*u[-2])%l)
        assert u.index(0,1)==m and u[4*m]==0 and bit(u[4*m+1],l)==0
        assert u[4*m+1]==pow(u[m+1],4,l)
        G=[a for a in range(1,4*m) if gcd(a,4*m)==1]
        f={a:bit(u[a],l) for a in G}
        if w:
            assert all(f[a]==int(w[[1,2,4].index(min(a%9,-a%9))]) for a in G)
        else:
            assert all(f[a]^f[b]==f[a*b%(4*m)] for a in G for b in G)
        print('rank',m,'prime',l,'word',w or 'multiplicative sign')
    words=[w for m,l,w in DATA if w]
    patterns={''.join(str(int(w[i])^int(w[j])) for w in words)
              for i in range(3) for j in range(i)}
    print('patterns',sorted(patterns))
    assert patterns=={'11101','11011','00110'}
    checked=0
    for n in range(31,750,2):
        if any(n%p==0 and (p%9 not in (2,4,5,7) or p in OTHER or
               any(l==p for m,l,w in DATA)) for p in range(2,n+1) if prime(p)):
            continue
        c=homogeneous(P,Q,n)
        assert c%8==1
        assert ''.join(str(bit(c,l)) for m,l,w in DATA if w) in patterns
        if sum(n%p==0 for p in range(2,n+1) if prime(p))>=2:
            assert all(not bit(c,l) for m,l,w in DATA if w is None)
            assert all(not bit(c,l) for l in OTHER)
        checked+=1
    print('homogeneous comparisons',checked)


if __name__=='__main__':
    test_fixed()
