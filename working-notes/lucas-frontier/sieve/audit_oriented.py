"""Python 3.10+ and SymPy. The finite experiment in oriented.md."""
from math import gcd
from sympy import mobius, primerange, primitive_root


def projection(T,q):
    return {j for j in range(1,(q+1)//2) if (j in T) != (q-j in T)}


def corr(T,a,q):
    return sum(a*x%q in T for x in T)%2


def example():
    q = 29
    assert len({pow(2,i,q) for i in range(28)}) == 28
    # Multiply the three factors as binary polynomials.
    E = {0}
    for factor in ((0,2),(0,4,12),(0,2,3)):
        prod = set()
        for d in factor:
            prod ^= {i+d for i in E}
        E = prod
    assert {i for i in range(14) if (i in E)!=(i+14 in E)} == {0,1,2,5,7,8,9,12}
    B = {pow(2,i,q) for i in E}
    assert all(corr(B,a,q)==0 for a in range(1,q))
    T = set()
    for j in range(83,17*q//2+1):
        if gcd(j,17*q)==1:
            T ^= {(-j if j%2 else j)%q}
    assert T == {1,2,8,10,11,12,14,15,18,21,22,24,25,26}
    Y = projection(T,q)
    assert Y == projection(B,q) == {1,2,3,4,5,7,10,12}
    for r in range(1,2*q,2):
        if r != q:
            for t in range(1,q):
                assert sum(r*t*x//q + t*x//q for x in Y)%2 == 0
    assert corr(T,1,q)==0 and corr(T,4,q)==1


def test(M,q):
    # Equality on square classes is equivalent to constancy of the
    # correlation at all even shifts and separately at all odd shifts.
    # Equivalently T XOR its one-step shift has zero autocorrelation.
    g = int(primitive_root(q))
    v = q-1
    logs = {pow(g,i,q):i for i in range(v)}
    assert len(logs)==v
    full = (1<<v)-1
    half = (1<<(v//2))-1

    def rotate(A,i):
        return ((A<<i)|(A>>(v-i)))&full

    T = 0
    n = 0
    m = M*q
    for j in range(m//2,0,-1):
        if gcd(j,m)!=1:
            continue
        T ^= 1<<logs[(-j if j%2 else j)%q]
        Y = (T ^ (T>>(v//2))) & half
        if Y==0 or Y==half:
            continue
        n += 1
        P = T ^ rotate(T,1)
        assert any((P & rotate(P,i)).bit_count()%2 for i in range(1,v//2+1)), (M,q,j-1)
    return n


if __name__=='__main__':
    assert __debug__
    example()
    pairs = prefixes = 0
    for q in primerange(5,201):
        for M in range(3,q,2):
            if mobius(M):
                prefixes += test(M,q)
                pairs += 1
    print(pairs,'pairs,',prefixes,'distinct cutoff lengths with nonconstant projection')
