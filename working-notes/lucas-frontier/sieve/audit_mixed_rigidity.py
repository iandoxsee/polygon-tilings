"""Direct checks for mixed_rigidity.md. Uses SymPy for the primes."""
from math import gcd
from sympy import primerange, primitive_root


def mask_test(q):
    g = int(primitive_root(q))
    g += q if g % 2 == 0 else 0
    h = q // 2
    # columns of sign values over all translates, using positive representatives
    cols = [0] + [
        sum(((x*y*g//q + x*y//q) % 2) << (x-1) for x in range(1,h+1))
        for y in range(1,q)
    ]
    assert all(cols[i] == cols[q-i] for i in range(1,q))
    pivots = {}
    for w in cols:
        while w:
            i = w.bit_length()
            if i not in pivots:
                pivots[i] = w
                break
            w ^= pivots[i]
    # The full bit is one at every conjugate of this sign.
    delta = h - len(pivots)
    count = 0
    extra = 0
    for p in primerange(3,q):
        v = 0
        legal = ((q - (-1)**h) // 2) % p == 0
        for k in range(p*q):
            if k % p:
                v ^= cols[k%q]
            if legal:
                assert v != (1 << h) - 1, (p,q,k)
            if (v == 0) != (k in (0,p*q-1,p*q//2)):
                assert v == 0 and delta > 0, (p,q,k)
                # E=0. At the other prime the simple slope 3 suffices here.
                assert (p,q,k) in [(17,29,82),(17,29,410)]
                assert sum(3*j//p + j//p for j in range(1,k+1)
                           if j%p and j%q)%2 == 1
                extra += 1
            count += 1
    return delta,count,extra


def profile(ell,r,a,b):
    V = ell**a * r**b
    W = ell*r
    M = V//ell
    ends, mids, references, paired = set(), set(), set(), set()
    for t in range(2,2*ell,2):
        s = 1+t*M
        d = 2*s+V
        def reference(R):
            return sum(2*pow(R,-1,V//w)>V//w for w in {1,r,ell,W}) % 2
        refs = reference(s), reference(d)
        references.add(refs[0])
        paired.add(refs[0]^refs[1])
        single, both = 0, 0
        boundary, middle = [], []
        for k in range(V):
            if gcd(k,W)==1:
                single ^= (s*k//V) % 2
                both ^= (s*k//V+d*k//V) % 2
            if k%W in (0,W-1):
                boundary.append(single)
            if k%W==W//2:
                middle.append(both)
        ends.add(tuple(boundary))
        mids.add(tuple(middle))
    assert len(ends)==len(mids)==1
    if r==1 or r%ell not in (1,ell-1):
        assert len(references)==2
        assert (len(paired)==1) == (ell==5 and r!=1)
    else:
        assert len(references)==len(paired)==1
    return (ell-1)*V


def inverse_test(p,q,a):
    M=p**(a-1)
    W=p*q
    V=W*M
    checks=0
    def reference(R):
        return sum(2*pow(R,-1,V//w)>V//w for w in (1,p,q,W))%2
    changed=[]
    for t in range(2,2*W,2):
        s=1+t*M
        if gcd(t*s,W)!=1:
            continue
        u=(-t*pow(s,-1,W))%W
        v=1+M*(u+W*(u%2))
        assert s*v%V==1
        diff=reference(s)^reference(v)
        pair_diff=diff^reference(2*s+V)^reference(2*v+V)
        changed.append([diff,pair_diff])
        single=pair=0
        for k in range(V//2+1):
            if gcd(k,W)==1:
                bit=(s*k//V+v*k//V)%2
                single^=bit
                pair^=bit^(((2*s+V)*k//V+(2*v+V)*k//V)%2)
            if k%W in (0,W-1):
                assert single==0,(p,q,a,t,k)
            if k%W==W//2:
                assert pair==0,(p,q,a,t,k)
            checks+=1
    assert any(x for x,_ in changed) and any(y for _,y in changed)
    return checks


if __name__ == '__main__':
    masks = [(q,*mask_test(q)) for q in primerange(7,252)]
    print("projection through 251, cutoffs",sum(n for _,_,n,_ in masks))
    print("prime, positive sign deficiency, extra zero cutoffs",[(q,d,e) for q,d,_,e in masks if d])
    print("direct top slopes, positions",sum(
        profile(ell,r,a,b) for ell in primerange(7,24)
        for r,a,b in [(1,2,0),(1,3,0),(3,2,1),(3,2,2),(5,2,2),(7,2,2),(11,3,1),(13,2,1),(19,2,1)]
        if ell!=r))
    print("inverse pairs, positions",sum(inverse_test(*args) for args in
          [(3,7,2),(3,7,4),(3,11,3),(5,7,2),(5,7,3),(5,11,2),(5,11,3),(5,19,3),(7,13,2),(7,13,3),(7,29,2),
           (11,23,2),(13,53,2),(17,67,2)]))
