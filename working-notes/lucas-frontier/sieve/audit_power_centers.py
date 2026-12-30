"""Finite tests of the comparison formulas. Uses SymPy. No Lucas failure is assumed."""
from math import gcd
from fractions import Fraction as Q
from random import Random
from sympy import isprime

rng=Random(8192)

def folded(y,D):
    return min(y%D,-y%D)

def bit(D,K,t,v,j):
    r=folded(v*j,D)
    return (r<=K) ^ bool(t and t*r<D)

def choices():
    for d in (3,4,6):
        for t in (0,3,6):
            if d==t:continue
            for sig in (-1,1):
                yield d,t,sig
    for t in (3,6):
        yield 2,t,-1
        yield 1,t,1

def setup(D,d,t,sig,s):
    c=Q(1,d) if d>1 else Q(0)
    T=Q(1,t) if t else Q(0)
    if d>2:
        R=2*c if sig>0 else 1-2*c
        if t and (c-T)*sig>0:
            R=min(R,abs(c-T))
    else:
        R=T
    K=int(D*(c+sig*Q(104,100)*R/s))
    return c*D,T*D,K

def whole():
    tests=rows=0
    for M,q in ((5,11),(9,17),(15,29),(27,53),(25,101),(7,13)):
        for power in (1,2,3):
            D=M*q**power
            for d,t,sig in choices():
                s=600-(d>2)
                c,T,K=setup(D,d,t,sig,s)
                low=int(min(K,c))+1
                high=int(max(K,c))
                if high-low<30:continue
                rows+=1
                for j in range(low,high+1):
                    if gcd(j,D)!=1:continue
                    if d>2:
                        g=gcd(d,D)
                        h=d//g
                        y=abs(h*j-D//g)
                        assert gcd(y,D//g)==1
                        assert y%d in {sig*(h*v-D//g)%d for v in range(1,g+1) if gcd(v,g)==1}
                    for v in (s,s+12):
                        w=v*abs(c-j)
                        if d==1:
                            prediction=(w<=K)^(w<T)
                            assert bit(D,K,t,v//2,j)==((w<=2*K)^True)
                        elif d==2:
                            prediction=True^(w<T)
                        else:
                            # Start at -c. Only the first positive macroscopic
                            # boundary of the two prefixes can be crossed.
                            f=(w<=c+K) if sig>0 else (w>=D-c-K)
                            g0=bool(t and c<T)
                            if t and (c-T)*sig>0:
                                g0=(w>c-T) if sig>0 else (w<T-c)
                            prediction=f^g0
                        assert bit(D,K,t,v,j)==prediction,(D,d,t,sig,j,v)
                        tests+=1
    print('Integer rows, position checks:',rows,tests)
    assert tests>0

def examples():
    for d,t,sig in choices():
        s=12000-(d>2)
        for b in range(1,25):
            if d==1 and gcd(b,6)!=1:continue
            if d==2 and (b%2 or b%3==0):continue
            if d>2 and not (b%d in (0,1)):continue
            for a in range(2*b+1,10*b+10):
                M=b*s-a
                if M%2==0 or gcd(M,s*(s+12)*b)!=1:continue
                if d>2 and b%d!=int(gcd(d,M)>1):continue
                q=next(i*M+1 for i in range(2,500,2) if isprime(i*M+1))
                yield d,t,sig,s,b,a,M,q
                break

def rational():
    rows=checks=nuisance=ties=0
    seen=set()
    for d,t,sig,s,b,a,M,q in examples():
        for power in (1,2):
            D=M*q**power
            c,T,K=setup(D,d,t,sig,s)
            lo=int(min(c,K))+1
            hi=int(max(c,K))
            seen.add((d,t,sig))
            rows+=1
            positions=set(range(lo,min(hi+1,lo+150)))
            positions.update(rng.randint(lo,hi) for _ in range(150))
            positions.update(hi-i for i in range(20))
            if d==1:
                for u in (a,a+12*b):
                    positions.update(w*(K//u+i) for w in (b,2*b) for i in range(-10,11))
            for h in ((b,2*b) if d==1 else (b,)):
                v0=pow(h,-1,D)*a%D
                v1=pow(h,-1,D)*(a+12*b)%D
                assert (v0-s*b//h)%M==(v1-(s+12)*b//h)%M==0
                for j in positions:
                    if not lo<=j<=hi or gcd(j,D)>1:continue
                    left=bit(D,K,t,v0,j)
                    right=bit(D,K,t,v1,j)
                    if d==1:
                        assert (a+12*b+h)*K<D
                        for v,u in ((v0,a),(v1,a+12*b)):
                            assert (folded(v*j,D)<=K)==(j%h==0 and j//h*u<=K)
                        assert (folded(v0*j,D)<T)==(folded(v1*j,D)<T)
                        nuisance+=left!=right
                    else:
                        assert left==right,(D,d,t,sig,j)
                        k=-a*j*pow(D,-1,b)%b
                        if (a+d*k+b)%(d*b)==0:ties+=1
                    checks+=1
    assert set(choices())==seen and checks and nuisance and ties
    print('Rational rows, positions, changing F bits, negative ties:',rows,checks,nuisance,ties)

if __name__=='__main__':
    whole()
    rational()
