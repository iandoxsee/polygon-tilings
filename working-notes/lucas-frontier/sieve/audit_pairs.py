"""Cross-check the two new arguments. Python 3.10+ and SymPy.
The brute force first pass below uses neither C++ nor the list matching rule.
"""
from math import gcd
from pathlib import Path
from sympy import jacobi_symbol, primerange
from pair_finish import score, bit


def raw(n,p,q,r):
    # Build Phi_n(2) using the four nonzero Mobius terms.
    R = (2**n-1)*(2**(n//(p*q))-1)//((2**(n//p)-1)*(2**(n//q)-1))
    sym = int(jacobi_symbol(pow(2,(1-r)//2,R)*(pow(2,r,R)-1),R)==-1)
    vals = [sym]
    for j in range(1,(n+1)//2):
        if gcd(j,n)==1:
            sym ^= (j*r//n)%2
        vals.append(sym)
    return vals


def old_and_shifted(p,a,c):
    n = p**a*2**c
    A = n//(2*p)
    count = 0
    for t in range(2,2*p,2):
        old = raw(n,p,2,1+2*t*A)
        shifted = raw(n,p,2,1+(2*t+p)*A)
        if t==2:
            first = old
            second = shifted
            continue
        for k in range(n//2):
            b,d = k%(2*p),k//A
            if b==p:
                b-=1
            O = [u for u in range(1,b+1,2) if u!=p]
            def F(l,e):
                return sum((l*u+e)//p for u in O)%2
            def ref(l):
                return int(2*(l%p)>p)^int(2*(2*l%p)>p)
            delta = old[k]^first[k]
            assert delta == F(t,d//2)^F(2,d//2)^ref(t)^ref(2)
            assert delta^shifted[k]^second[k] == F(2*t,d)^F(4,d)
            count += 2
    return count


def parity_tests(p):
    count = 0
    for d in range(p):
        for b in range(p//2+1):
            O = lambda x: min(b,(x+1)//2)
            for e in (d,d//2):
                values = []
                for a in [-1,1,-2,2]:
                    r = a%p
                    r += r%2*p
                    values.append(sum((r*j+e)//p for j in range(1,2*b,2))%2)
                assert values==[O(e)%2,O(p-1-e)%2,(O(e//2)+O((p+e)//2))%2,
                                (O((p-e-1)//2)+O((2*p-e-1)//2))%2]
                # Choose -1/2 when 2e<p and +1/2 otherwise.
                r = ((-1 if 2*e<p else 1)*pow(2,-1,p))%p
                r += r%2*p
                bit = sum((r*j+e)//p for j in range(1,2*b,2))%2
                c = -1 if p%4==1 else 1
                assert bit == (b+sum(c*j//2 for j in range(1,2*b,2)))%2
                count += 5
    return count


def lifted(p,q,a,c):
    n = p**a*q**c
    D = n//p
    W = D//(p*q)
    count = 0
    for T in [1,2,3,4,7]:
        if gcd(T,p*q)!=1:
            continue
        for L in range(1,p):
            l = L+((L+T+1)%2)*p
            vals = raw(n,p,q,T+l*D)
            if L==1:
                first = vals
                continue
            for k in range(len(vals)):
                b,g = k%(p*q),T*k//D
                assert vals[k]^first[k] == score(p,q,b,g,T,W%T,L)^score(p,q,b,g,T,W%T,1)
                count += 1
    return count


def brute(p,s):
    # Enumerate the two independent endpoint digits with all even lifts.
    def sig(t,B,d):
        return (sum((t*i+d)//p for i in range(1,B+1))+int(t%p>p//2))%2

    for d in range(p//2+1):
        for B in range(p):
            for L in range(p//2+1):
                first = sig(2,B,d)^sig(2*s,L,d)
                if all(sig(t,B,d)^sig(t*s,L,d)==first for t in range(4,2*p,2)):
                    yield (p,s,d,B,L)


def replace(p,q):
    count = 0
    for T in [2,3,4,7]:
        if gcd(p*q,T)!=1:
            continue
        small = p+q%(p*T)
        while small%T!=q%T:
            small+=p
        for b in range(0,p*q,max(1,p*q//25)):
            B,L = b%p,b//q
            other = L*small+(B-L*small)%p
            for g in range((p*T+1)//2):
                for W in range(1,T):
                    if gcd(W,T)!=1:
                        continue
                    def diff(u,x,t):
                        return score(p,u,x,g,T,W,t)^score(p,u,x,g,T,W,1)
                    for t in range(2,p):
                        delta = diff(q,b,t)
                        assert delta==diff(small,other,t)
                        if T==2:
                            r = t+p*(t%2)
                            assert delta==bit(p,q,B,L,g,r)^bit(p,q,B,L,g,p+1)
                            for s,x,y,rr in [(q,p-1-B,p-1-L,-r),(-q,p-1-B,L,-r)]:
                                assert delta==bit(p,s,x,y,g,rr)^bit(p,s,x,y,g,-p-1)
                        count+=1
    return count


if __name__=="__main__":
    print("half-step comparisons",sum(old_and_shifted(*args) for args in [
        (3,2,2),(5,2,3),(7,2,2),(11,2,2),(11,2,3),(11,3,2),(13,2,3),(19,2,2)]))
    print("six test formulas",sum(parity_tests(p) for p in primerange(11,101)))
    print("odd-pair comparisons",sum(lifted(*args) for args in [
        (5,3,2,1),(5,3,3,2),(7,5,2,1),(11,3,2,2),(13,7,2,1),(17,13,2,1),
        (5,13,2,2),(7,19,2,1),(11,41,2,1),(17,47,2,1)]))
    print("residue replacements",sum(replace(*args) for args in [
        (5,3),(5,43),(7,73),(11,137),(17,251)]))
    rows = [tuple(map(int,s.split())) for s in Path(__file__).with_name("residue_rows.txt").read_text().splitlines()]
    assert len(rows)==len(set(rows))
    for p in primerange(5,48):
        for s in range(2,p//2+1):
            assert set(brute(p,s))=={r for r in rows if r[:2]==(p,s)}
    print("direct first pass matches for every residue through p=47")
