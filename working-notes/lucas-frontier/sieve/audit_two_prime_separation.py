"""Exact binary checks for the two-prime separation argument. Python 3.9+."""
from math import gcd


def prime(q):
    return q >= 2 and all(q % i for i in range(2,int(q**0.5)+1))


def W(z,n):
    return min(z%n,-z%n)%2


def deficiency(q):
    h = q//2
    rows = {}
    for a in range(2,h+1):
        r = sum((W(a*j,q)^W(j,q))<<(j-1) for j in range(1,h+1))
        while r:
            i = r.bit_length()
            if i not in rows:
                rows[i] = r
                break
            r ^= rows[i]
    return h-1-len(rows)


def audit(p,q):
    h = q//2
    n = p*q
    assert h > 3*(p-1) and q > (p-1)**2
    J = [j for j in range(1,n//2+1) if gcd(j,n) == 1]
    full = (1<<h)-1
    seen = {0:[0]}
    total = mask = 0
    for i,j in enumerate(J,1):
        mask ^= 1 << (min(j%q,-j%q)-1)
        key = min(mask,full^mask)
        for a in seen.get(key,[]):
            if a == 0 and i == len(J):
                continue
            I = J[a:i]
            total += 1
            l, rem = divmod(I[0]+I[-1],q)
            assert rem == 0 and 1 <= l < p
            assert all(x+y == l*q for x,y in zip(I,reversed(I)))
            V = [2*x-l*q for x in I[len(I)//2:]]
            assert len(I)==2*len(V) and V[-1]<p
            assert V == list(range(2-l%2,V[-1]+1,2))
            found = False
            table = {}
            for k in [0,1]:
                for s in range(-(p//2),p//2+1):
                    u = k*q+s
                    f = sum(W(2*u*x,n) for x in I)%2
                    g = sum(W(u*l+k*v,p)+W(u*l-k*v,p) for v in V)%2
                    assert f == g
                    if u%n:
                        if table.setdefault(u%p,f) != f:
                            found = True
            assert found
        seen.setdefault(key,[]).append(i)
    assert mask == 0
    return len(J), total


if __name__ == '__main__':
    pairs = cells = tests = admitted = 0
    for q in range(5,602,2):
        if not prime(q):
            continue
        delta = deficiency(q)
        K = delta+1
        for p in range(3,q,2):
            if q//2 <= 3*(p-1) or q <= (p-1)**2:
                break
            if not prime(p):
                continue
            d,b = audit(p,q)
            pairs += 1
            cells += d
            tests += b
            admitted += int(delta==0 or q>16*p*K**3*(K+1))
    print(pairs,'conductors through q=601,',cells,'cells,',tests,
          'proper constant projections separated,',admitted,'meet the explicit rank criterion')
