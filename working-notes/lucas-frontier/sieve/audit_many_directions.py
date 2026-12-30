"""Exact finite checks for many-directions.md. Python 3, standard library only."""
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt
from random import Random

assert __debug__
rng = Random(12931)


@lru_cache(None)
def cyclotomic(n):
    f = [-1] + [0]*(n-1) + [1]
    for d in range(1,n):
        if n % d:
            continue
        g = cyclotomic(d)
        out = [0]*(len(f)-len(g)+1)
        for i in reversed(range(len(out))):
            out[i] = f[i+len(g)-1]
            for k,v in enumerate(g):
                f[i+k] -= out[i]*v
        assert not any(f)
        f = out
    return tuple(f)


def forms(n):
    poly = cyclotomic(2*n)
    f = len(poly)-1
    v = (1,) + (0,)*(f-1)
    rows = []
    for i in range(n):
        rows.append(v)
        v = tuple(a-v[-1]*b for a,b in zip((0,)+v[:-1],poly[:-1]))
    assert v==(-1,)+(0,)*(f-1)
    for u,w in combinations(rows,2):
        # gcd of the 2 by 2 minors tests independence at every prime.
        g = 0
        for a,b in combinations([k for k in range(f) if u[k] or w[k]],2):
            g = gcd(g,u[a]*w[b]-u[b]*w[a])
            if g==1:
                break
        assert g==1
    return rows


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            j = x.bit_length()
            if j not in pivots:
                pivots[j] = x
                break
            x ^= pivots[j]
    return len(pivots)


def inversion(m):
    v = 1 % m
    for _ in range(m):
        if v == (-1)%m:
            return True
        v = 2*v%m
    return False


def trial(q,h,s):
    assert all(q%p for p in range(2,isqrt(q)+1))
    assert q%8 in (1,7) and (q-(-1)**(q//2))%h==0
    d = (q-1)//2
    m = d//(d&-d)
    assert m%s==0 and inversion(m//s) and not inversion(m)
    n = s if d%2 else 2*s
    rows = forms(n)
    j = next(u for u in range(2,q) if pow(u,n,q)==q-1 and
             len({pow(u,i,q) for i in range(2*n)})==2*n)
    H = [pow(j,i,q) for i in range(n)]
    for i,v in enumerate(rows):
        assert sum(c*pow(j,k,q) for k,c in enumerate(v))%q==H[i]
    # Make an even word with zero orbit sum. Test the mixed identity at
    # every argument, using nonempty subsets of the directions.
    def fold(x):
        return min(x%q,(-x)%q)
    values = [rng.randrange(2) for _ in range(d+1)]
    Y = [values[fold(x)]^values[fold(j*x)] for x in range(q)]
    def diff(word,k):
        return [y^word[(i+k)%q] for i,y in enumerate(word)]
    subsets = set(range(1,1<<n)) if n<=6 else set(rng.randrange(1,1<<n) for _ in range(32))
    for subset in subsets:
        total = [0]*q
        for hi in H:
            word = Y
            for k,hk in enumerate(H):
                if (subset>>k)&1:
                    word = diff(word,hi*pow(hk,-1,q)%q)
            total = [v^word[hi*x%q] for x,v in enumerate(total)]
        assert not any(total)

    # Update the exact symmetric masks one unit position at a time.
    bits = [0]*n
    inv = [pow(i,-1,q) for i in H]
    def toggle(k):
        if k%q and gcd(k,h)==1:
            for i,hinv in enumerate(inv):
                bits[i] ^= 1 << (fold(k*hinv)-1)
    refs = [bits.copy()]
    for k in range(1,h*q//3+1):
        toggle(k)
        if k in (h*q//6,h*q//3):
            refs.append(bits.copy())
    bits = [0]*n
    allbits = (1<<d)-1
    nonconstant = dependent = zero_sums = 0
    for k in range(h*q//2+1):
        toggle(k)
        for ref_index,ref in enumerate(refs):
            dilates = [x^y for x,y in zip(bits,ref)]
            if dilates[0] in (0,allbits):
                continue
            nonconstant += 1
            dependent += rank([allbits]+dilates)<=n
            total = 0
            for x in dilates:
                total ^= x^allbits
            zero_sums += total==0
            if total == 0:
                print("  surviving (q,k,l)", q,k,[0,h*q//6,h*q//3][ref_index])
    assert dependent == zero_sums == {241:2,281:1}.get(q,0)
    print(q,h,s,n,len(subsets)*q,nonconstant,dependent,zero_sums)


if __name__=='__main__':
    for n in range(2,101):
        forms(n)
    print("Form pairs checked",sum(n*(n-1)//2 for n in range(2,101)))
    print("q h s n mixed_inputs nonconstant dependent_mod_constants zero_sums_of_F")
    for row in [(79,5,3),(241,5,3),(271,17,5),(761,5,5),(239,5,7),(281,5,7)]:
        trial(*row)
