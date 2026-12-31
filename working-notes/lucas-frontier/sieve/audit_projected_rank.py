"""Projected rank diagnostics and exact modular-line checks. Python 3, no dependencies.
Ian Doxsee used Astra 6.3 extensively. Finite checks, not asymptotic bounds.
"""
from math import gcd,isqrt
from collections import Counter,defaultdict

def rank(rows):
    pivots={}
    for y in rows:
        while y and y.bit_length() in pivots:
            y ^= pivots[y.bit_length()]
        if y: pivots[y.bit_length()]=y
    return len(pivots)

def projected(n):
    G=[x for x in range(1,n//2+1) if gcd(x,n)==1]
    f=lambda x:min(x%n,-x%n)
    q=2
    m=n
    for p in range(2,n+1):
        while m%p==0:
            m//=p
            q=p
    m=n
    while m%q==0: m//=q
    ms=[1]+([m] if q>2 and 2<m<=q+1 else [])
    for D in sorted({(1,),tuple(a for a in G if f(a*a)==1)}):
        cos={a:min(f(a*d) for d in D) for a in G}
        reps=sorted(set(cos.values()))
        assert len(D)*len(reps)==len(G)
        for ref in (0,3):
            # Fixed irrational test angle sqrt(2)/5, plus optional rational reference.
            F=lambda x:(25*x*x<2*n*n) ^ (ref!=0 and ref*x<n)
            H={a:sum(F(f(a*d)) for d in D)%2 for a in G}
            assert all(H[a]==H[cos[a]] for a in G)
            rows={a:sum(H[f(a*x)]<<i for i,x in enumerate(reps)) for a in reps}
            for M in ms:
                J=[a for a in G if (a-1)%M==0 or (a+1)%M==0]
                if all(cos[b]==1 for b in J): continue
                # Method one: all quotient translates and actual inertia differences.
                r=rank(rows[a]^rows[cos[f(a*b)]] for a in reps for b in {cos[c] for c in J})
                # Method two: unrestricted rows, subtract first row in each inertia fiber.
                base={}
                full=[]
                for a in G:
                    row=sum(H[f(a*x)]<<i for i,x in enumerate(G))
                    full.append(row ^ base.setdefault(min(a%M,-a%M),row))
                assert rank(full)==r
                yield M!=1,r

def lines(n):
    # Exhaust all x,e and all allowed B, aggregating hit lists by e.
    tested=0
    for B in range(1,isqrt((n-1)//8)+1):
        codes=set()
        for x in range(n):
            by_e=defaultdict(list)
            for i in range(B+1,2*B+1):
                for w in range(-2*B,2*B+1):
                    by_e[(i*x-w)%n].append((i,w))
            for hits in by_e.values():
                t=len(hits)-1
                if t==0: continue
                d,r=min((j-i,u-w) for (i,w),(j,u) in zip(hits,hits[1:]))
                assert 0<t*d<=B and t*abs(r)<=4*B and (r-d*x)%n==0
                assert all((i-hits[0][0])*r==(w-hits[0][1])*d for i,w in hits)
                tested+=1
            for d in range(1,B+1):
                r=(d*x+n//2)%n-n//2
                if abs(r)>4*B:continue
                z=r+x//(n//gcd(n,d))
                assert -4*B<=z<5*B and (d,z) not in codes
                codes.add((d,z))
        assert len(codes)<=9*B*B
    return tested

if __name__=='__main__':
    stats=Counter()
    for n in range(13,301):
        for inertia,r in projected(n):
            stats['inertia' if inertia else 'unrestricted']+=1
            stats['zero rank']+=int(r==0)
    print(dict(stats))
    print('modular-line lists with at least two hits:',sum(lines(n) for n in range(9,301)))
