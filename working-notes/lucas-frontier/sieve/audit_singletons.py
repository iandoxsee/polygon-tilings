"""Second check of coefficient inequalities and exact small Lucas failures.
Run with Python 3.11+. Decimal.ln is correctly rounded. The proof of the
candidate list uses the separate rational calculation in singleton_audit.py."""
from decimal import Decimal as D, getcontext
from math import gcd, isqrt, prod
from sympy import factorint, divisors, mobius
from singleton_audit import candidates

getcontext().prec = 60
def compare():
    result = set()
    for Q in range(-12,13):
        for P in range(1,140):
            disc = P*P-4*Q
            if not Q or gcd(P,Q)>1 or P*Q%2 or Q%4==2 or disc<=0:
                continue
            a = (P+D(disc).sqrt())/2
            W = a.ln()/D(2).ln()
            L = D(abs(Q)).ln()/D(2).ln()
            if isqrt(disc)**2 == disc:
                # Original gaps at both ends for integer roots.
                def gap(v):
                    return min(abs(D(int(j)).ln()/a.ln()-D('0.5'))
                               for j in divisors(v) if gcd(j, v//j)==1)
                u = (P+isqrt(disc))//2
                bias = gap(u)+gap(abs(Q)//u)
            else:
                bias = 2*min(abs(D(int(j)).ln()/(2*a.ln())-D('0.5'))
                             for j in divisors(abs(Q)) if gcd(j,abs(Q)//j)==1)
            if 2*W*(1-(1-bias**2).sqrt())>1:
                continue
            if 4*W*(1-(1-(L/(2*W))**2).sqrt())>1:
                continue
            result.add((P,Q))
    assert result == set(candidates())
    print("Original square-root tests agree on", len(result), "pairs.")

def sample():
    tests = {}
    for n in range(13, 601):
        m = prod(factorint(n))
        phi = prod(p-1 for p in factorint(m))
        if 2*(n//m) < phi:
            continue
        tests[n] = (m, phi, [(d,int(mobius(n//d))) for d in divisors(n)])
    counts = [0,0]
    missing = set()
    for P in range(1,21):
        for Q in range(-16,17):
            disc = P*P-4*Q
            if not Q or gcd(P,Q)>1 or not disc:
                continue
            if P*P % Q == 0 and abs(P*P//Q-2)<=2:
                continue
            U = [0,1]
            for _ in range(2,601):
                U.append(P*U[-1]-Q*U[-2])
            for n,(m,phi,terms) in tests.items():
                if disc<0 and P*Q%2 and (n//m)%3:
                    continue
                counts[int(disc<0)] += 1
                x,r = divmod(prod(abs(U[d]) for d,e in terms if e==1),
                             prod(abs(U[d]) for d,e in terms if e==-1))
                assert r==0 and x
                while (g:=gcd(x,n))>1:
                    x//=g
                # Cross-check without cyclotomic values. An earlier rank
                # divides a maximal proper divisor; remove its entire support.
                y = abs(U[n])
                old = abs(disc)*prod(abs(U[n//p]) for p in factorint(m))
                while (g:=gcd(y,old))>1:
                    y//=g
                assert x==y
                if isqrt(y)**2==y:
                    missing.add((P,Q,n))
    print("indices 13..600, twice t at least phi(m), real and eligible nonreal:",counts)
    print("all misses:",sorted(missing))
if __name__=='__main__':
    compare()
    sample()
