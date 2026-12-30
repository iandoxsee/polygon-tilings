"""Independent elementary checks for edge-cycle.md. Keep assertions enabled.
Ian Doxsee used Astra 6.3 extensively.
"""
from itertools import product
from math import prod
from sympy import primerange


def cycle(values):
    return tuple(zip(values, values[1:]+values[:1]))


def check_local():
    for ds in product(range(4), repeat=4):
        w = [1+4*d for d in ds]
        U = prod((a+b)//2 for a,b in cycle(w))
        assert U % 8 == (1+4*(ds[0]+ds[2])*(ds[1]+ds[3])) % 8
    for cut in product(range(2), repeat=4):
        assert sum(i != j for i,j in cycle(cut)) % 2 == 0


def check_gram(p):
    d = (p-1)//2
    mag = lambda t:min(t%p,-t%p)
    # Expansion in Z of 1/(Z+1/Z) at primitive p-th roots over F_2.
    # 1/(1+Z^2) = sum_{0<k<p, odd k} Z^(2k).
    v = {(1+2*k)%p for k in range(1,p,2)}
    assert v=={-t%p for t in v}
    # Multiplying by Z+1/Z gives the sum of all nonconstant powers.
    assert ({(t+1)%p for t in v}^{(t-1)%p for t in v})==set(range(1,p))
    # Trace of paired nonconstant powers is 1. Trace of 1 is d mod 2.
    # The constant coefficient of the product is the intersection count.
    # Compute the remaining support explicitly by binary rotations.
    mask = sum(1<<t for t in v)
    gram = {}
    for m in range(1,d+1):
        total=0
        for a in v:
            k=m*a%p
            total ^= ((mask<<k)&((1<<p)-1)) | (mask>>(p-k))
        gram[m] = ((total>>1).bit_count()//2+d*(total&1))%2
        overlap = sum(mag(m*i)%2 for i in range(1,d+1,2))%2
        assert overlap == gram[m]

    H=set()
    a=1
    while a not in H:
        H.add(a)
        a=mag(2*a)
    # Check (3) through Frobenius exponents directly. For every nonidentity
    # relative step m satisfying (3), the sine ratio norm is just a sign.
    tests=0
    for m in range(2,d+1):
        if mag((1+m)*pow(1-m,-1,p)) not in H:
            continue
        assert {mag((1+m)*h) for h in H} == {mag((1-m)*h) for h in H}
        tests+=1
    return d, tests


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_local()
    rows=[check_gram(p) for p in primerange(17,500)]
    print("local expansions, cuts:",4**4,2**4)
    print("primes, trace products, cross-edge norms:",len(rows),
          sum(a for a,b in rows),sum(b for a,b in rows))
