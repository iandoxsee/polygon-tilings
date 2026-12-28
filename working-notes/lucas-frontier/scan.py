"""Find failures without factoring sequence terms. Python 3.10+.
We use positive P because changing its sign only changes signs of terms.
"""
from collections import Counter
from math import gcd, isqrt

def failures(P, Q, N):
    # In a coprime Lucas sequence any prime that divides U_n divides
    # precisely the terms indexed by multiples of its first index.
    delta = P*P-4*Q
    U = [0,1]
    for n in range(2,N+1):
        U.append(P*U[-1]-Q*U[-2])
        assert U[n]
        new = abs(U[n])
        mask = delta
        for r in divisors[n]:
            mask *= U[n//r]
        while (g := gcd(new,mask)) > 1:
            new //= g
        if isqrt(new)**2 == new:
            yield n,new

N = 150
divisors = [[] for _ in range(N+1)]
for p in range(2,N+1):
    if not divisors[p]:
        for n in range(p,N+1,p):
            divisors[n].append(p)

results = {}
for P in range(1,201):
    for Q in range(-200,201):
        if not Q or gcd(P,Q)>1 or P*P in (Q,2*Q,3*Q,4*Q):
            continue
        delta = P*P-4*Q
        sign = 'real' if delta>0 else 'complex'
        group = 'even P' if P%2==0 else 'odd pair' if Q%2 else '4 divides Q' if Q%4==0 else 'Q = 2 mod 4'
        row = results.setdefault((sign,group), [0, Counter(), []])
        row[0] += 1
        for n,new in failures(P,Q,N):
            if delta>0 and Q>0 and isqrt(Q)**2==Q:
                if isqrt(Q)%4==2:
                    assert n<5
                if P%4==0:
                    assert n<5 or n%2==0
            if n>=13:
                row[1][n] += 1
                row[2].append((n,P,Q,new))

print("1 <= P <= 200, 1 <= |Q| <= 200, coprime, nondegenerate. Indices 13 through",N)
print("Each row gives number of sequences, exception counts by index and")
print("up to three examples at the largest indices as (index, P, Q, remaining part).")
for key,(total,counts,examples) in sorted(results.items()):
    print(key,total,dict(sorted(counts.items())),sorted(examples,reverse=True)[:3])
print("Total sequences:",sum(v[0] for v in results.values()))
