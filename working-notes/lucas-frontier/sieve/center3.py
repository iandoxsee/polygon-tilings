"""Direct four-floor check of the central-minus-one obstruction at m=3s."""
from math import gcd
from pair_span import prime

def entry(d,u,a,j):
    return (((u-1)*j+a)//d+u*j//d+j//d+a//d)%2

def high(d,t):
    return int(2*(t%d)>d)

def top(s,u,c,e):
    return sum(high(d,e*(pow(u,-1,d)-1)) if e else
               high(d,c*pow(u,-1,d))^high(d,c)
               for d in (3,s,3*s))%2

def small():
    # Exhaust all binary vectors at m=15, both signs, both cutoffs.
    U=[i for i in range(1,15) if gcd(i,15)==1]
    for a in [6,8]:
        rows=[(d,u) for d in (3,5,15) for u in range(1,d) if gcd(u,d)==1]
        cols=[sum(entry(d,u,a,j)<<i for i,(d,u) in enumerate(rows)) for j in U]
        for e in (-1,1):
            def goal(d,u):
                if d==15:
                    return top(5,u,1,e)
                w=pow(15//d,-1,d)
                return high(d,w*pow(u,-1,d))^high(d,w)
            v=sum(goal(d,u)<<i for i,(d,u) in enumerate(rows))
            for mask in range(1<<len(U)):
                r=v
                for j,col in enumerate(cols):
                    if mask>>j&1:r^=col
                assert r

def check(s):
    m=3*s
    ks=(2,-2,pow(2,-1,s),-pow(2,-1,s))
    rows=[(1+3*pow(3,-1,s)*(k-1))%m for k in ks]
    U=[j for j in range(1,m) if gcd(j,m)==1]
    assert (len(set(rows))==4)==(s>=7)
    for a in [(m-3)//2,(m+1)//2]:
        for j in U:
            assert sum(entry(m,u,a,j) for u in rows)%2==0
    for e in (-1,1):
        assert sum(top(s,u,1,e) for u in rows)%2==int(s>=7)
    bad=set()
    for c in U:
        z=2*c*pow(3,-1,s)%s
        z=min(z,s-z)
        reject=(6*z<s and z%2==1) or (s<6*z<2*s and z%2==0)
        assert sum(top(s,u,c,0) for u in rows)%2==int(reject)
        if reject:bad.add(z)
    r=s//6
    assert len(bad)==r+r%2

if __name__=='__main__':
    small()
    primes=[s for s in range(5,1001,2) if prime(s)]
    for s in primes:check(s)
    print('Both signs excluded directly at 15. Four-row tests passed for',len(primes),'primes.')
