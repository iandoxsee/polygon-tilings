"""Finish the two-odd-prime screen, allowing all exponents. Python 3.10+."""
from fractions import Fraction
from math import gcd
from pathlib import Path


def floors(k,l,g,p):
    # Sum floor((l*j+g)/p) for j=1,...,k, peeling off complete p-blocks.
    assert l%p
    a,b = divmod(k,p)
    full = (l-1)*((p-1)//2)+g+l
    return a*full + p*l*(a*(a-1)//2) + b*l*a + sum((l*j+g)//p for j in range(1,b+1))


def score(p,q,b,g,T,W,L):
    # Make T+l*D odd. Only W mod T is needed.
    l = L+((L+T+1)%2)*p
    value = floors(b,l,g,p)-floors(b//q,l*q,g,p)
    # Remove multiples of p that are not multiples of q.
    h = b//p
    value -= l*(h*(h+1)//2) + h*(g//p)
    inv = pow(l,-1,p)
    iq = pow(q,-1,p)
    for i in range(1,g+1):
        if i%p==0:
            continue
        r = -i*inv%p
        end = (i*W%T)*p*q//T
        value += (end+p-r)//p - (end//q+p-r*iq%p)//p
    for w in (1,q):
        c = -pow(p*p*(q//w)*W,-1,T)%T
        value += 2*((c*p-T*l*w*pow(T*T,-1,p))%(p*T))>=p*T
    return value%2


def valid(p,q,b,g,T,W):
    base = score(p,q,b,g,T,W,1)
    return all(score(p,q,b,g,T,W,L)==base for L in range(2,p))


def bit(p,s,B,L,g,t):
    def upper(r):
        return 2*(r%p)>p

    def f(u,J):
        inv = pow(u,-1,p)
        return (sum((u*j+g)//p for j in range(1,J+1))
                + upper(u*pow(4,-1,p))
                + sum(upper(i*inv) for i in range(1,g+1,2)))

    return (f(t,B)+f(t*s,L))%2


def survivors(path):
    for line in Path(path).read_text().splitlines():
        p,s,d,B,L = map(int,line.split())
        for g in range(2*d,min(2*d+2,p)):
            first = bit(p,s,B,L,g,2)
            if all(first==bit(p,s,B,L,g,t) for t in range(4,2*p,2)):
                yield p,s,d,B,L,g


def restore(rows):
    # Restore both signs of q and both orientations of b.
    for p,s,d,B,L,g in rows:
        for t,u in [(s,B),(p-s,p-1-B)]:
            for x,y in [(u,L),(p-1-u,p-1-L)]:
                yield p,t,x,y,Fraction(g,2),Fraction(g+1,2)


def refine(rows,T,three):
    for p,s,B,L,x,y in rows:
        # A representative q >= p realizes any B,L. For actual q=3
        # require the exact endpoint constraint instead.
        for q in ([3] if three else range(p+s,(T+1)*p,p)):
            if q%p!=s or gcd(q*p,T)>1:
                continue
            off = (B-q*L)%p
            if off>=q:
                continue
            b = q*L+off
            for i in range(int(x*T),int(y*T)+1):
                lo,hi = max(x,Fraction(i,T)),min(y,Fraction(i+1,T))
                if lo<hi and any(valid(p,q,b,i,T,W)
                                 for W in range(1,T) if gcd(W,T)==1):
                    yield p,s,B,L,lo,hi


def finish(path):
    rows = list(survivors(path))
    print("T=2 folded",len(rows),"remaining (p,s)",sorted({r[:2] for r in rows}))
    rows = set(restore(rows))
    print("after both reflections",len(rows))
    for three,tests in [(False,[3]),(True,[4,7])]:
        cur = rows
        for T in tests:
            cur = set(refine(cur,T,three))
            print("q=3" if three else "q other than 3","T",T,"rows",len(cur))
        if cur:
            raise AssertionError(sorted(cur)[:3])


if __name__=="__main__":
    finish(Path(__file__).with_name("residue_rows.txt"))
