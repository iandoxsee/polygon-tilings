"""Independent numerical check against the exact lcm quotient. Python 3, SymPy, mpmath."""
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt, lcm
from mpmath import mp
from sympy import factorint, kronecker_symbol, totient

def disc(d):
    s = -1 if d < 0 else 1
    for p,k in factorint(abs(d)).items():
        if k%2:
            s *= p
    return s if s%4 == 1 else 4*s

@lru_cache(None)
def chi(d,j):
    return int(kronecker_symbol(d,j))

def check(P,Q,n):
    D = P*P-4*Q
    def aligned(f):
        return n%abs(f) == 0 if n%2 else 2*n%abs(f)==0 and n%abs(f)!=0
    entries = [(disc(D),False),(disc(Q),True),(disc(D*Q),True)]
    flags = (D<0 and n%abs(disc(D))==0, Q>0 and aligned(disc(Q)), D*Q<0 and aligned(disc(D*Q)))
    if not any(flags):
        return None
    assert sum(flags) in (1,3)
    seq = [0,1]
    for i in range(2,n+1):
        seq.append(P*seq[-1]-Q*seq[-2])
    L,rem = divmod(abs(seq[n]),lcm(*(abs(seq[n//p]) for p in factorint(n))))
    assert not rem and L
    g = gcd(L,n)
    T = L//g
    mp.dps = len(str(L))*4+80
    a,b = (P+mp.sqrt(D))/2,(P-mp.sqrt(D))/2
    if abs(a)<abs(b):
        a,b=b,a
    t = mp.sqrt(Q)
    w = mp.expjpi(mp.mpf(1)/n)
    blocks,counts = {},Counter()
    for j in range(2*n):
        if gcd(j,n)!=1:
            continue
        key = tuple(chi(f,j)*((-1)**j if flip and n%2 else 1)
                    for (f,flip),keep in zip(entries,flags) if keep)
        assert 0 not in key
        z = w**j
        blocks[key] = blocks.get(key,1)*(a/z+b*z-2*t)
        counts[key]+=1
    assert len(blocks)==(4 if all(flags) else 2)
    assert set(counts.values())=={2*int(totient(n))//len(blocks)}
    prod = assigned = 1
    for v in blocks.values():
        x = abs(v)**2
        X = int(mp.nint(x))
        assert X and abs(x-X)<mp.mpf('1e-35')
        A = gcd(X,T**4)
        u = isqrt(isqrt(A))
        assert u**4==A and gcd(u,assigned)==1
        assigned *= u
        prod *= X
    assert prod==L**4 and assigned==T
    return (n%2,flags,g!=1)

if __name__=='__main__':
    data = Counter()
    for P,Q in [(1,2),(1,3),(1,9),(1,-1),(3,4),(-3,1),(5,6),
                (7,5),(1,-3),(2,-1),(-2,5),(1,5),(3,2),(1,4)]:
        for n in range(31,121):
            key = check(P,Q,n)
            if key:
                data[key]+=1
    print('Block product and coprimality checks:',sum(data.values()))
    print('Odd indices:',sum(v for (o,f,g),v in data.items() if o))
    print('Nontrivial correction:',sum(v for (o,f,g),v in data.items() if g))
    print('By active tests:',dict(Counter({f:sum(v for (_,k,_),v in data.items()
                                             if f==k) for _,f,_ in data})))
    for n in (10**10,10**17):
        mp.dps = 40
        floor_phi = n/(1+mp.log(n,2))
        err = 16*mp.sqrt(2*n)*mp.log(2*n)+16*(1+mp.log(n))+4*mp.log(3)
        base = floor_phi - 32 - 3*(err+4*mp.log(n)+8*mp.log(8))
        print(n,'margin / log H (rounded down)',int(mp.floor(base)),
              'with exceptional loss',int(mp.floor(base-4*10**12*mp.log(4*n))))

    n = mp.mpf(2048)
    for lower,c in [('0.185','3.05'),('0.345','3.90')]:
        surplus = mp.sqrt(n)*(mp.mpf(lower)*n**mp.mpf('0.4')-mp.mpf(c))
        surplus -= 8+(mp.log(n)+2*mp.log(8))/mp.mpf('0.48')
        assert surplus>0
        print('Real coefficient surplus at 2048, c =',c,':',mp.nstr(surplus,8))
    # Full primitive part for real pairs irrespective of the three tests.
    primes = {n:list(factorint(n)) for n in range(90,501)}
    count = 0
    for P in range(1,17):
        for Q in range(-16,17):
            if not Q or P*P<=4*Q or gcd(P,Q)!=1:
                continue
            seq = [0,1]
            for i in range(2,501):
                seq.append(P*seq[-1]-Q*seq[-2])
            for n,ps in primes.items():
                L = abs(seq[n])//lcm(*(abs(seq[n//q]) for q in ps))
                assert 4*(L//gcd(L,n))>max(P*P,4*abs(Q))**4
                count+=1
    print('Real reconstruction inequalities at 90 through 500:',count)
