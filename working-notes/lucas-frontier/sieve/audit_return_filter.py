"""Finite checks of the coefficient-independent return test. Requires SymPy."""
from math import gcd
from sympy import isprime, legendre_symbol, primerange

def both(q,l):
    return all(q % L in {1,L-1} for L in (l-1,l+1))

def vanish(L, support):
    S = {1}
    for p in support:
        if gcd(p,L) != 1:
            continue
        S ^= {min(p*x % L, -p*x % L) for x in S}
    return not S

def main():
    tests = [3,5,7,11]
    survivors = [i for i in range(1,9240) if gcd(i,9240)==1 and i%8 in (1,7)]
    assert sum(gcd(i,9240)==1 for i in range(1,9240))==1920
    sizes = [len(survivors)]
    for l in tests:
        assert all(both(q,l) for q in survivors)
        survivors = [q for q in survivors if legendre_symbol((1 if q%4==1 else -1)*q,l)==1]
        sizes.append(len(survivors))
    assert sizes == [960,480,240,120,60]
    p,q = 13,141961
    assert isprime(q) and (q-1)%(8*p*p)==0
    assert [legendre_symbol(l,q) for l in tests] == [1,1,1,-1]
    print('Residue classes, after imposing 8 then each of 3,5,7,11:',sizes)
    for L,s in [(30,4),(32,8)]:
        # Check arbitrary choices of s unit classes, merging equal parity states.
        states={frozenset({1})}
        for _ in range(s):
            states={S ^ frozenset(min(i*x%L,-i*x%L) for x in S)
                    for S in states for i in range(1,L) if gcd(i,L)==1}
        assert states == {frozenset()}
    # Direct test on traces, independent of whether a Lucas failure exists.
    # R_q(x) = 1 + D_1(x)+...+D_{(q-1)/2}(x) for odd prime q.
    checks=0
    for l in primerange(3,44):
        q=47
        for y in range(l):
            D=[2,y]
            for _ in range(73): D.append((y*D[-1]-D[-2])%l)
            # Use a safe common order multiple for the trace recurrence.
            L=l-1 if pow((y*y-4)%l,(l-1)//2,l)!=l-1 else l+1
            def base(e):
                return (1+sum(D[(e*i)%L] for i in range(1,(q+1)//2)))%l
            for support in [(3,),(5,),(7,),(11,),(13,),(17,),(3,5),(7,11,13),
                            (7,11,13,17,19,23,29,31)]:
                if any(gcd(p,L)>1 for p in support) or not vanish(L,support):
                    continue
                terms={1:1}
                for r in support:
                    terms={**{k:-v for k,v in terms.items()}, **{k*r:v for k,v in terms.items()}}
                val=1
                for e,s in terms.items():
                    val=val*pow(base(e),s,l)%l
                assert legendre_symbol(val,l)==1
                checks+=1
    print('Trace evaluations satisfying product test:',checks)

if __name__=='__main__':
    main()
