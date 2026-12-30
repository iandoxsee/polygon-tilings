"""Small checks of cubic-collision.md. Python 3.10+ with SymPy."""
from sympy import primerange,isprime,sqrt_mod,factorint
from collections import Counter


def cls(x,q):
    return min(x%q,-x%q)


def orbits(q):
    # Hash by the entire parity word over cubic orbits, without truncation.
    z=(-1+int(sqrt_mod(-3,q)))*pow(2,-1,q)%q
    assert pow(z,3,q)==1 and z!=1
    h=q//2
    words={}
    mask=0
    for i in range(h+1):
        if i:
            mask^=1<<min(i,cls(z*i,q),cls(z*z*i,q))
        words.setdefault(mask,[]).append(i)
    full=mask
    counts=Counter()
    for word,Ds in words.items():
        for D in Ds:
            for bit in (0,1):
                for L in words.get(word^(bit*full),[]):
                    if L<=D:continue
                    if bit:
                        assert D==0 and L==h,(q,D,L)
                    else:
                        assert L-D in (2,4),(q,D,L)
                        assert any(cls(g*(D+L+1),q)==cls(2*z+1,q)
                                   for g in (1,3)),(q,D,L)
                        counts[L-D]+=1
    return counts


def intervals(p,q):
    kmax=(p*q-1)//2
    count=Counter()
    # Enumerate all K with the two possible small-prime endpoints by CRT.
    for J in (0,p//2):
        for t in {J,p-1-J}:
            lo=J*q
            hi=min(kmax+1,(J+1)*q)
            for K in range(lo+(t-lo)%p,hi,p):
                D=min(K%q,q-1-K%q)
                L=K//p
                if K in (0,kmax):continue
                e=1 if (p*p+p+1)%q==0 else -1
                if D!=L and not(abs(D-L) in (2,4) and
                        any(cls(g*(D+L+1),q)==cls(2*p+e,q) for g in (1,3))):
                    continue
                v=(p-2)//3
                assert p==3*v+2 and q==p*v+v+1
                assert (D,L) in ((v,v),(v+1,v-1))
                F=set(range(1,D+1))^{cls(p*x,q) for x in range(1,L+1)}
                a=p if D==L else 2
                corr=len(F&{cls(a*x,q) for x in F})
                assert corr==v and corr%2==1
                count[D-L]+=1
    return count


if __name__=="__main__":
    p,q=105143,1078657
    assert isprime(p) and isprime(q) and (p*p+p+1)%q==0
    assert q%p not in (1,p-1)
    assert q-1==3*128*2809 and p-1==2*52571
    assert pow(2,1378,2809)==2808 and pow(2,26285,52571)==52570
    assert pow(2,1378,3)==1
    print("Example",p,q)
    n=0
    counts=Counter()
    for q in primerange(67,3000):
        if q%3==1:
            counts.update(orbits(q))
            n+=1
    print("Small cubic moduli and unequal lengths",n,counts)
    n=0
    counts=Counter()
    for p in primerange(350,4000):
        for e in (1,-1):
            for q in factorint(p*p+e*p+1):
                if q>104976 and q%p not in (1,p-1):
                    counts.update(intervals(p,q))
                    n+=1
    print("Prime pairs and nonterminal cases before correlation",n,counts)
