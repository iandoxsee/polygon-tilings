"""Direct binary trace checks for one-sided-dyadic.md. Standard Python only."""
from math import gcd

def logs(n,b):
    table={}
    x=1
    while x not in table:
        table[x]=len(table)
        x=x*b%n
    assert len(table)==sum(gcd(i,n)==1 for i in range(n))
    return table

def root(polynomial):
    values=[1]
    for _ in range(6):
        x=2*values[-1]
        values.append(x^polynomial if x>=8 else x)
    return values

def check(p,b,t):
    D=49*p
    U=logs(49,3)
    V=logs(p,b)
    def chi(x):
        return (U[x%49]+t*V[x%p])%7
    assert chi(-1)==0 and chi(1+7*p)!=0 and any(chi(1+49*j)!=0 for j in range(1,p) if (1+49*j)%p)
    signs=[x for x in range(1,D//2+1) if 3*x>D]
    s=[0]*7
    for x in signs:
        if gcd(x,D)==1:
            s[chi(x)]+=1
    # Binary Ramanujan sums reduce to the exact-conductor valuation test.
    def c(j):
        return int(j%7==0 and j%49!=0 and j%p!=0)
    for poly in (11,13):
        z=root(poly)
        def pairing(coeff,offset,orient):
            v=0
            for j,u in enumerate(coeff):
                if u%2: v ^= z[(offset+orient*j)%7]
            return v
        assert (pairing(s,0,1)==0) != (pairing(s,0,-1)==0)
        # Trace eta_{D,c} * g beta. Halve exponents by multiplying both by 2.
        for m in (1,5):
            a=2*pow(m,-1,D)
            row=[0]*7
            for g in range(1,D//2+1):
                if gcd(g,D)==1:
                    row[chi(g)] ^= sum(c(a+3*g*x)+c(a-3*g*x) for x in signs)%2
            assert pairing(row,0,1)==pairing(s,chi(a)-chi(3),-1)
    print(D,s)

for args in [(29,2,1),(43,3,1),(71,7,6),(113,3,1)]:
    check(*args)

def simultaneous():
    # Powers of X mod X^6+X+1. The 63 distinct powers exhaust nonzero classes.
    z=[1]
    for i in range(62):
        t=z[-1]<<1
        z.append(t ^ (67 if t>=64 else 0))
    assert set(z)==set(range(1,64))
    Z=z[::3]
    u,v=logs(49,3),logs(43,3)
    D=49*43
    pairs=[(1,17,8),(3,3,23),(5,17,34),(9,7,23)]
    seen=set()
    for t,r,reading in pairs:
        assert t%7 and r%21 and (t,r) not in seen
        seen.update((t*k%21,r*k%21) for k in [1,2,4,8,16,32])
        left=right=0
        for x in range(D//3+1,D//2+1):
            if gcd(x,D)==1:
                j=(t*u[x%49]+r*v[x%43])%21
                left ^= Z[j]
                right ^= Z[-j]
        assert (left,right)==(0,reading)
    image={tuple((t*i+r*j)%21 for t,r,_ in pairs)
           for i in range(21) for j in range(21)}
    assert len(image)==441 and len(seen)==21
    print('Joint orbit',len(image),'of',2**len(seen))
simultaneous()
