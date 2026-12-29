"""High prime powers and residual exponents for deep-digits.md.
Run with Python 3.10+ and assertions enabled, alongside compress.py.
"""
from math import gcd, prod
from itertools import product
from compress import check

PRIMES = (2,3,5,7,11,13)
DEPTHS = (7,4,3,2,2,2)


def divisors(m):
    return [i for i in range(1,m+1) if m%i == 0]


def high(p, i):
    # Each bit of a Python integer represents one lift.
    t = p**i
    L = [a if p==2 or a%2==0 else a+t for a in range(1,t) if a%p]
    all_bits = (1<<len(L))-1
    rows = [[sum((((l*j+d)//t)%2)<<u for u,l in enumerate(L))
             for j in range(2*t)] for d in range((t+1)//2)]
    sets = divisors(prod(PRIMES)//p)
    assert len(sets)==32
    for S in sets:
        W = divisors(p*S)
        goal = sum((sum(0<2*(w*l%t)<=t for w in W)%2)<<u
                   for u,l in enumerate(L))
        assert goal not in (0,all_bits), (p,t,S)
        B = t*S
        # The floor sum changes only at these positions.
        indices = [j%(2*t) for j in range(1,B) if gcd(j,B)==1]
        for d,row in enumerate(rows):
            x = goal
            for j in indices:
                x ^= row[j]
                assert x!=0 and x!=all_bits, (p,t,S,d,j)
    print("prime",p,"t",t,"supports",len(sets),"no survivors",flush=True)


def residual():
    fs=[]
    for exps in product(*(range(2*i) for i in DEPTHS)):
        f={p:a for p,a in zip(PRIMES,exps) if a}
        n=prod(p**a for p,a in f.items())
        if f.get(2)==1 or n<=(15 if n%2 else 30):
            continue
        fs.append(f)
    print("residual",len(fs),flush=True)
    for R in (17,29,41,59,89,131):
        fs=[f for f in fs if not check(f,R)]
        print("slope bound",R,"survivors",len(fs),flush=True)
    print("remaining conductors",sorted(prod(p**a for p,a in f.items()) for f in fs))
    assert sorted(prod(p**a for p,a in f.items()) for f in fs)==[21,36]


if __name__ == '__main__':
    assert __debug__
    for p,i in zip(PRIMES,DEPTHS):
        high(p,i)
    residual()
