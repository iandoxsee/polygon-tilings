"""Finite checks for the new, as opposed to inherited, sign dimensions."""
from math import gcd, isqrt

def binary_rank(rows):
    basis = {}
    for v in rows:
        while v:
            key = v.bit_length()
            if key not in basis:
                basis[key] = v
                break
            v ^= basis[key]
    return len(basis)

def check(q,j,k,l):
    M = q**j
    labels = [i for i in range(1, M//2+1) if i%q]
    def point(a):
        a %= M
        return min(a, M-a)
    def bit(i):
        return 1<<i
    distances = {}
    w = sum(map(bit, labels))
    for i in labels:
        for h in range(1,k):
            if gcd(h,k) != 1:
                continue
            r = (i*k-h*M)%(k*M)
            r = min(r,k*M-r)
            assert r not in distances
            distances[r] = i
            if l*r < k*M:
                w ^= bit(i)
    old = {}
    for i in labels:
        y = i%(M//q)
        y = min(y,M//q-y)
        old[y] = old.get(y,0) | bit(i)
    assert len(old)*q == len(labels)
    tau = 1 + M//q
    table = [[bit(point(b*i)) for i in labels] for b in labels]
    results = []
    for r in sorted(distances):
        w ^= bit(distances[r])
        if w.bit_count()%2:
            continue
        subset = [i for i,v in enumerate(labels) if w & bit(v)]
        rows = [sum(t[i] for i in subset) for t in table]
        added = binary_rank(list(old.values()) + rows)-len(old)
        diff = [v ^ rows[labels.index(point(b*tau))] for b,v in zip(labels,rows)]
        assert added == binary_rank(diff)
        results.append(added)
    assert min(results)>=isqrt(M//k)
    print(q,j,k,l,'even vectors',len(results),'minimum new rank',min(results))
    return len(results)

def shifts(q,j,k,l):
    # Check all dilations of the illustrated reference jump for two grid sizes.
    M=q**j
    B=isqrt(M//(10**6*k))
    rows=[i for i in range(B,2*B) if i%q]
    # x = 61/500. Work with denominator 500*l*b*q.
    worst=0
    for b in rows:
        den=500*l*b*q
        bad=set()
        for c in rows:
            for v in [500*b*q*k,-500*b*q*k,61*k*l*b*q,-61*k*l*b*q]:
                a=(500*c*q-v)%den
                step=500*l*b
                for r in (a//step,(a//step)+1):
                    if abs(a-r*step)*M<=28*k*B*den:
                        bad.add(-r*pow(k*c,-1,q)%q)
        assert len(bad)<q
        worst=max(worst,len(bad))
    print('shift check',q,j,'B',B,'most excluded',worst)

if __name__=='__main__':
    assert __debug__
    print('total',sum(check(q,j,5,l) for q,j in [(7,2),(11,2),(7,3),(19,2)] for l in (3,6)))
    for j in (3,4):
        shifts(503,j,5,3)


    def sign_word(i,b):
        M=503**3
        bit=1
        for h in range(1,5):
            v=(5*b*i-h*M)%(5*M)
            d=min(v,5*M-v)
            bit ^= int(500*d<61*5*M) ^ int(3*d<5*M)
        return bit
    i=503**3//(15*7)
    assert i==1212033
    table=[[sign_word(y,b) for b in range(5,10)]
           for y in (i,i+1,i+503**2,i+1+503**2)]
    assert table==[[1,1,1,0,1],[1,1,0,0,1],[1,0,1,1,1],[1,0,1,1,1]]
