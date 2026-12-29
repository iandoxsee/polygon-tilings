"""Finite closure for products of primes in any specified unit classes.
Python 3.10+, standard library. The closure can grow exponentially.
"""
from math import gcd
from compress import lists, target


def move(state,p,m):
    return frozenset(v*p%m for v in state)


def closure(m,allowed):
    # Each step appends a new prime of residue p, with any positive exponent.
    # Repeated classes are allowed, even for different primes.
    reached=set()
    work=[frozenset({1})]
    while work:
        u=work.pop()
        for p in allowed:
            v=u^move(u,p,m)
            start=v
            while True:
                if v not in reached:
                    reached.add(v)
                    work.append(v)
                v=move(v,p,m)
                if v==start:
                    break
    return reached


def verify(D,allowed,cap):
    if D<=1 or D%2==0 or not allowed or any(gcd(p,D)!=1 for p in allowed):
        raise ValueError("Expected an odd modulus and nonempty set of unit classes")
    m=2*D
    lifts={p%m if p%2 else (p+D)%m for p in allowed}
    tests=[r for r in range(3,cap+1,2) if D%r==0]
    states=closure(m,lifts)

    def read(u):
        rows=[]
        for r in tests:
            vals=set()
            for v in u:
                vals^={v%(2*r)}
            rows.append((r,vals))
        goal=sum(target(v,r,False,False)<<i for i,(r,v) in enumerate(rows))
        return goal,lists(rows,True),lists(rows,False)

    table={u:read(u) for u in states}
    for u in states:
        goal,left,right=table[u]
        for g in (goal,goal^((1<<len(tests))-1)):
            if any(g in a for a in left):
                return len(states),False
        for q in lifts:
            top=move(u,q,m)
            g,a,_=table[top] if top in table else read(top)
            if any((g^v) in right[e] for e in range(2) for v in a[e]):
                return len(states),False
    return len(states),True


if __name__=="__main__":
    D=9*5*7*11*13*19
    for s in range(1,D):
        if pow(s,3,D)==1 and all(s%d!=1 for d in [9,7,13,19]) and s<pow(s,2,D):
            print(D,s,pow(s,2,D),*verify(D,{s,pow(s,2,D)},260))
    print("smaller example",*verify(77805,{30046,68506},260))
