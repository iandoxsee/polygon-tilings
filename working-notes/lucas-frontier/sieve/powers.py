"""Test all positive exponents on a given set of distinct odd primes."""
from math import gcd,lcm
from compress import lists,target


def translates(group, p, modulus, order):
    u=1
    out=set()
    for _ in range(order):
        out.update(x*u%modulus for x in group)
        u=u*p%modulus
        if u==1:
            break
    return out


def certificate(primes,period=60,bounds=(45,101,260)):
    P=sorted(set(primes))
    if len(P)<2 or any(p<3 or not p%2 for p in P) or period<1:
        raise ValueError("Supply at least two distinct odd primes and a positive period.")
    q=P[-1]
    tests=[r for r in range(3,max(bounds)+1,2) if all(pow(p,period,r)==1 for p in P)]
    modulus=2*lcm(*tests)
    def orbit(base,p):
        return translates(base,p,modulus,period)

    # States are (paired, q occurs in the filter, multiplier, v=1 term).
    # Without an old prime the multiplier is N/rad(N).
    group={1}
    for p in P:
        group=orbit(group,p)
    rows={(False,True,u,False) for u in group}
    rows.add((False,True,1,True))
    # With a possible old q, the multiplier is M/rad(M).
    for a in (q-1,q+1):
        small={1}
        for p in P[:-1]:
            e=0
            while a%p==0:
                a//=p
                e+=1
            small=translates(small,p,modulus,e)
            if not small:
                break
        rows.update((True,False,u,False) for u in small)
        rows.update((True,True,u,False) for u in orbit(small,q))

    def counts():
        return len(rows),sum(row[0] for row in rows)
    log=[counts()]
    for bound in bounds:
        def matches(pair,include,u,one):
            left=[]
            right=[]
            for r in tests:
                if r>bound:
                    break
                vals={u%(2*r)}
                for p in P if include else P[:-1]:
                    vals^={p*x%(2*r) for x in vals}
                if pair:
                    right.append((r,vals))
                    vals={q*x%(2*r) for x in vals}
                left.append((r,vals))
            goal=sum(target(v,r,one,False)<<i for i,(r,v) in enumerate(left))
            a=lists(left,True)
            if not pair:
                return any(goal in c for c in a)
            b=lists(right,False)
            return any((goal^v) in b[e] for e in range(2) for v in a[e])
        rows={row for row in rows if matches(*row)}
        log.append(counts())
        if not rows:
            break
    return not rows,log


if __name__=="__main__":
    for P in [(2003,4007),(2003,16048037),(11,23),(3,5)]:
        print(P,certificate(P),flush=True)
    print((101,103,107),certificate((101,103,107),12,(55,115,315,819)))
