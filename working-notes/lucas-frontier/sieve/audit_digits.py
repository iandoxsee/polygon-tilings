"""Cross-check the reductions in digits.md against actual indices and cutoffs.
Run with Python 3.10+ and SymPy, with assertions enabled. No Lean tables read.
"""
from math import gcd
from sympy import primerange, jacobi_symbol

# Signed numerators, positive denominators. The first two tests justify folding.
TESTS = [(1,1),(-1,1),(-2,1),(-1,2),(-3,1),(-3,2),
         (1,3),(2,3),(-2,3),(1,4),(3,4)]


def multiplier(p,a,v):
    z = a*pow(v,-1,p)%p
    return z+p*(z%2)


def height_bit(n,r):
    return int(2*pow(r,-1,n)>n)


def check_blocks(n,p,m):
    """Compare every cutoff to a raw Jacobi symbol and unreduced floor sum."""
    D = n//m
    assert D%m == 0 and m>2
    R = (2**n-1)//(2**(n//p)-1)
    size = (n+1)//2
    first = None
    passes = [True]*size
    if m==p and p>=11:
        lifts = sorted({multiplier(p,a,v) for a,v in TESTS})
    else:
        lifts = [l for l in range(1,2*m if p!=2 else m)
                 if gcd(l,m)==1 and l*D%2==0]
    for l in lifts:
        r = 1+l*D
        symbol = int(jacobi_symbol(pow(2,(1-r)//2,R)*(pow(2,r,R)-1),R)==-1)
        # Build G from its definition. Compare differences to eliminate
        # the complete blocks and the old prime.
        model = []
        raw = []
        for k in range(size):
            if k%p:
                symbol ^= (k*r//n)%2
            raw.append(symbol)
            d,b = k//D, k%m
            bit = sum((l*u+d)//m for u in range(1,b+1) if u%p)%2
            bit ^= int(2*(l%m)<=m)
            if m>p:
                bit ^= int(2*(l%(m//p))<=m//p)
            model.append(bit)
        if first is None:
            first, base = raw, model
        for k in range(size):
            assert raw[k]^first[k] == model[k]^base[k], (n,m,l,k)
            passes[k] &= raw[k]==first[k]
    return size*(len(lifts)-1), {k for k,v in enumerate(passes) if v}


def check_small(n,p):
    R = (2**n-1)//(2**(n//p)-1)
    kmax = (n-1)//2
    candidates = {(k,e) for k in range(kmax+1) for e in range(1 if p==2 else 2)}
    for r in range(3,34,2):
        if r%p==0:
            continue
        bit = int(jacobi_symbol(pow(2,(1-r)//2,R)*(2**r-1),R)==-1)
        assert bit == height_bit(n,r)^height_bit(n//p,r)
        prefix = [0]
        for k in range(1,kmax+1):
            prefix.append(prefix[-1]^((r*k//n)%2 if k%p else 0))
        candidates = {(k,e) for k,e in candidates if prefix[k]^e*prefix[-1]==bit}
        if not candidates:
            return r
    raise AssertionError((p,n,candidates))


def formula(p,b,d,a,v):
    """Evaluate using congruence classes, independently of direct lifting."""
    c = (-a*p)%(2*v)
    val = sum(c*j//v for j in range(1,b+1))
    if a<0:
        A = -a
        if A*b>v*d:
            val += b//v-d//A
        if A*b>p+v*d:
            assert (A,v) in ((3,1),(3,2))
            val += b-(p+d)//3 if v==1 else (b+1)//2-(p+2*d+3)//6
        target = int(c%v==0 or 2*(c%v)>v)
    else:
        for i in range(1,(a*b+v*d)//p+1):
            s = i*p*a%v
            val += (b-s)//v-(i*p-v*d-1-a*s)//(a*v)
        target = int(2*(c%v)>=v)
    return val%2,target


def check_fractions(limit):
    cases = [0,0,0]
    edges = [0,0,0]
    for p in primerange(11,limit+1):
        for b in range(1,p//2+1):
            for d in range(b):
                if (b-d)%2==0:
                    continue
                for stage, tests in enumerate((TESTS[2:6],TESTS[6:9],TESTS[9:])):
                    good = True
                    for a,v in tests:
                        l = multiplier(p,a,v)
                        bit = sum((l*j+d)//p for j in range(1,b+1))%2
                        assert formula(p,b,d,a,v)==(bit,int(2*(l%p)>p)), (p,b,d,a,v)
                        cases[stage] += 1
                        edges[stage] += int((a*b+v*d)%p==0)
                        good &= (bit^(2*(l%p)>p)) == b*(b+1)//2%2
                    if not good:
                        break
                    if stage==0:
                        assert 3*b>p+2*d
                        assert (p%12,b%4,d%12) in [(1,2,5),(5,2,9),(7,1,2),(11,1,6)]
                    elif stage==1:
                        assert b+3*d>=p and (p%12,b%12,d%12) in [(1,6,5),(5,2,9)]
                    else:
                        raise AssertionError((p,b,d))
    print("fraction checks by stage",cases,"including exact endpoints",edges)


if __name__ == "__main__":
    for n,p in [(16,2),(32,2),(64,2),(128,2),(27,3),(25,5),(125,5)]:
        print("direct exclusion",n,"last odd test",check_small(n,p))
    total = 0
    for p, powers, blocks in [(2,[8,9,11],[4,16]),(3,[4,5,6,7],[3,9]),
                              (5,[4,5],[25]),(7,[2,3,4],[7])] + [
                               (p,[2,3] if p<20 else [2],[p]) for p in primerange(11,60)]:
        for a in powers:
            survivors = set(range((p**a+1)//2))
            for m in blocks:
                count, left = check_blocks(p**a,p,m)
                total += count
                survivors &= left
            assert not survivors, (p,a,survivors)
    print("raw symbol and floor differences",total)
    check_fractions(199)
