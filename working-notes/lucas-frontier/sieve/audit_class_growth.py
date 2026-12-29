"""Integer audits of the class-growth draft. Python 3.10+ with SymPy."""
from itertools import combinations
from math import gcd
from random import Random
from sympy import isprime, primitive_root

def dot(v):
    return sum(t*t for t in v)

def diff(x,y):
    return tuple(a-b for a,b in zip(x,y))

def energy(v):
    p=len(v)
    total=tuple(map(sum,zip(*v)))
    def norm(x):
        return dot(tuple(p*t-s for t,s in zip(x,total)))
    lengths=[norm(x) for x in v]
    E=sum(lengths)
    assert E>0 and p>400
    if 5*max(lengths)<=3*E:
        j=lengths.index(min(lengths))
        branch=0
    else:
        out=v[lengths.index(max(lengths))]
        others=v.copy()
        others.remove(out)
        other_total=tuple(map(sum,zip(*others)))
        small=[dot(tuple((p-1)*t-s for t,s in zip(x,other_total))) for x in others]
        # T = sum(small)/(p-1)^2 divided by E/p^2
        if p**3*sum(small)<=16*E*(p-1)**2:
            ref=min(others,key=lambda u:dot(diff(out,u)))
            branch=1
        else:
            ref=others[small.index(min(small))]
            branch=2
        j=v.index(ref)
    value=sum(dot(diff(x,v[j]))**4 for x in v)
    assert value*(p*(p-1))**4<=E**4
    return branch

def energy_tests():
    rng=Random(238)
    stats=[0]*3
    for p in (401,409,503,997):
        assert isprime(p)
        for i in range(180):
            v=[tuple(rng.randrange(-4,5) for _ in range(3)) for _ in range(p)]
            if i%6==1:v[0]=(p*10,0,0)
            if i%6==2:v[0]=(p,0,0)
            if i%6==3:v=[(1,2,3)]+[(0,0,0)]*(p-1)
            if i%6==4:v=[(p,0,0),(p//6,0,0)]+[(0,0,0)]*(p-2)
            if i%6==5:v=[(p,0,0),(p//4,0,0)]+[(0,0,0)]*(p-2)
            stats[energy(v)]+=1
    print("Energy branches:",*stats)
    assert min(stats)>0

def dyadic():
    # Constant and linear coefficient at trace a=0 or 1.
    stats=[0,0]
    for a in (0,1):
        for e in range(4,10):
            n=(1+2*a)*2**e
            t=[(2,0),(a,1)]
            for j in range(2,n//2+1):
                t.append((a*t[-1][0]-t[-2][0],a*t[-1][1]+t[-1][0]-t[-2][1]))
            for P in range(1,15):
                if P%2!=a:continue
                for Q in range(-13,14,2):
                    if gcd(P,Q)!=1 or (P<3 and Q==1):continue
                    sign=1 if Q%4==3 else -1
                    def coeff(j):
                        x,y=t[j]
                        B=(P*P-2*Q-Q*x,-Q*y)
                        R=(2+x,y) if a==0 else (-1+sign*x,sign*y)
                        if a==0:R=tuple(sign*z for z in R)
                        return B,R
                    B0,R0=coeff(1)
                    for j in range(1,n//2):
                        if gcd(j,n)!=1:continue
                        B,R=coeff(j)
                        assert (B[0]*R0[0]-B0[0]*R[0])%8==0
                        assert (B[1]*R0[0]+B[0]*R0[1]-B0[1]*R[0]-B0[0]*R[1])%8==0
                        stats[a]+=1
    print("Dyadic tests, pure powers of two and triples:",*stats)

def split_tests():
    inputs=[(2,-1),(4,1),(5,4),(9,8),(2,5),(1,3),(1,5),(3,4)]
    total=trials=0
    for n in (17,20,21,24,25,27,28,29,32,35,36,39,40,44,45,48,49,55,63):
        reps=[i for i in range(1,n//2+1) if gcd(i,n)==1]
        for P,Q in inputs:
            short={sum(1<<j for j in I) for r in range(1,4) for I in combinations(range(len(reps)),r)}
            total+=len(short)
            for b in range(1,5000):
                if not short:break
                l=b*n+1
                if not isprime(l):continue
                z=pow(int(primitive_root(l)),b,l)
                vals=[]
                for j in reps:
                    x=(pow(z,j,l)+pow(z,-j,l))%l
                    B=P*P-2*Q-Q*x
                    sign=1 if Q%4==3 else -1
                    R=1 if Q%4==0 else sign*(2+x) if P%2==0 else -1+sign*x
                    vals.append(pow(B*R,l//2,l))
                if 0 in vals:continue
                trials+=1
                bits=sum((v==l-1)<<i for i,v in enumerate(vals))
                short={e for e in short if (bits&e).bit_count()%2==0}
            if short:
                print("Unresolved",P,Q,n,len(short))
                return
    print("Short products excluded, split-prime rows:",total,trials)

if __name__=="__main__":
    assert __debug__
    energy_tests()
    dyadic()
    split_tests()
