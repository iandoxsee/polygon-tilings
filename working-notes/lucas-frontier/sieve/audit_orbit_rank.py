"""Finite checks for orbit-rank.md. Standard library only."""
from fractions import Fraction
from math import gcd, lcm
from collections import Counter
from itertools import combinations

def times_x(a,modulus):
    b=a<<1
    return b^modulus if b>=1<<(modulus.bit_length()-1) else b

def cycle(a,modulus):
    out=[a]
    while (b:=times_x(out[-1],modulus))!=a:
        assert b not in out
        out.append(b)
    return out

def sign(a,b):
    return (-1)**((a&b).bit_count()%2)

def gram(weights):
    N=len(weights)
    row=[sum(w*sign(a,b) for b,w in enumerate(weights)) for a in range(N)]
    assert sum(x*x for x in row)==N*sum(w*w for w in weights)
    assert row[0]==1
    return row

def run():
    # x^3+x+1, x^4+x+1, x^5+x^2+1, x^6+x+1 and x^7+x+1
    fields=[0b1011,0b10011,0b100101,0b1000011,0b10000011]
    stats=Counter()
    for mod in fields:
        N=1<<(mod.bit_length()-1)
        nonzero=cycle(1,mod)
        assert len(nonzero)==N-1
        for step in range(1,N):
            if (N-1)%step:continue
            orbit=nonzero[::step]
            r=len(orbit)
            w=[Fraction(int(x in orbit),r) for x in range(N)]
            table=gram(w)
            assert sum(z*z for z in table[1:])==Fraction(N,r)-1
            if step==1:
                assert set(table[1:])=={-Fraction(1,r)}
            if (N,r)==(16,5):
                print('Orbit length 5',sorted(Counter(table[1:]).items()))
            stats['orbit distributions']+=1
        for i in range(N):
            for j in range(N):
                assert sign(i,j)==sign(i^1,j)*sign(1,j)
                stats['sign additions']+=1
    for h,j in combinations(range(2,9),2):
        a,b=2**h-1,2**j-1
        # Simultaneous rotation by one on the two nonzero cycles.
        left=set((x,y) for x in range(a) for y in range(b))
        num=0
        while left:
            x,y=next(iter(left))
            orbit={((x+t)%a,(y+t)%b) for t in range(lcm(a,b))}
            assert orbit<=left and len(orbit)==lcm(a,b)
            left-=orbit
            num+=1
        assert num==gcd(a,b)
        stats['paired cycles']+=1
    print(dict(stats))

def primes(n):
    return [p for p in range(2,n+1) if all(p%i for i in range(2,int(p**.5)+1))]

def rem(a,b):
    while a.bit_length()>=b.bit_length():
        a ^=b<<(a.bit_length()-b.bit_length())
    return a

def gcd2(a,b):
    while b:
        a,b=b,rem(a,b)
    return a

def dyad(q):
    d=(q-1)//2
    def gen(a):
        return all(pow(a,d//p,q) not in (1,q-1) for p in primes(d) if d%p==0)
    u=next(a for a in range(2,q) if gen(a))
    logs={}
    x=1
    for i in range(d):
        logs[min(x,q-x)]=i
        x=x*u%q
    assert len(logs)==d
    g=sum(1<<logs[a] for a in range(1,d+1,3))
    aug=(1<<d)-1
    deg=gcd2(aug,g).bit_length()-1
    c=gcd2(aug,1^(1<<logs[3])).bit_length()-1
    assert deg>=c
    return d,deg,c
def dyadic_checks():
    total=0
    for q in primes(320):
        if q%24!=23: continue
        # Dense cyclic coefficients lifted modulo 4. For the binary
        # reduction, divide by Phi_q as a final independent step.
        d=(q-1)//2
        phi=(1<<q)-1
        # Rotation on q slots and reduction by Phi_q.
        def shift(x,a):
            a%=q
            return rem(((x<<a)|(x>>(q-a)))&phi,phi)
        for a in range(1,d+1):
            g=rem(sum(1<<(a*j%q) for j in range(1,q,3)),phi)
            assert rem(g^shift(g,a)^shift(g,-a),phi)==1
            g2=rem(sum(1<<(2*a*j%q) for j in range(1,q,3)),phi)
            for b in [-2,-1,1,2]:
                u={0:b,a:-1,q-a:-1}
                diff=[0]*q
                for i,c in u.items():
                    diff[2*i%q]-=c
                    for j,h in u.items():
                        diff[(i+j)%q]+=c*h
                assert all(x%2==0 for x in diff)
                half=sum(((x//2)%2)<<j for j,x in enumerate(diff))
                target=1 if abs(b)==2 else 1^g^(g2 if b==1 else 0)
                rhs=shift(target,2*a)^shift(target,-2*a)^(target if b%2 else 0)
                assert rem(half,phi)==rem(rhs,phi)
                total+=1
        dyad(q)
    assert dyad(311)==(155,10,0)
    print('Dyadic factors',total,'q=311 (degree, gcd degree, degree from 3)',dyad(311))
if __name__=='__main__':
    assert __debug__
    run()
    dyadic_checks()
