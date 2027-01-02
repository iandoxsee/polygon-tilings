"""Check the sign identity before imposing even exponents on the primitive part."""
from math import gcd, lcm, acos, pi, sqrt
from sympy import factorint, jacobi_symbol
from geometry31 import W

def signs(trace, modulus, rr):
    if modulus==1:
        return [1]*len(rr)
    a,b = 2,trace
    val = 1
    j = 0
    out = []
    for r in rr:
        while j < r//2:
            val = (val+b)%modulus
            a,b = b,(trace*b-a)%modulus
            j += 1
        sym = int(jacobi_symbol(val,modulus))
        assert sym
        out.append(sym)
    return out

def test(n):
    labels = [a for a in range(1,(n+1)//2) if gcd(a,n)==1]
    rr = [1+24*i for i in range(n//gcd(n,12)) if gcd(1+24*i,n)==1]
    w = W(n)
    dy = signs((-5*pow(2,-1,w))%w,w,rr)
    for P in range(1,8):
        for Q in range(P**2//4+1,17):
            if gcd(P,Q)!=1 or P**2==Q:
                continue
            x = acos(P/(2*sqrt(Q)))/pi
            assert min(abs(x-a/n) for a in labels)>1e-11
            seq = [0,1]
            for i in range(2,n+1):
                seq.append(P*seq[-1]-Q*seq[-2])
            A = abs(seq[-1])//lcm(*(abs(seq[n//p]) for p in factorint(n)))
            corr = gcd(A,n)
            mod = A//gcd(2,A)
            assert mod%2
            real = signs((P*P*pow(Q,-1,mod)-2)%mod,mod,rr)
            for i,r in enumerate(rr):
                if P%2==0:
                    neg = (lambda a: Q%4==1)
                elif Q%4==1:
                    neg = (lambda a: 3*a<n)
                elif Q%4==3:
                    neg = (lambda a: 6*a>n)
                else:
                    neg = (lambda a: False)
                parity = sum(a*r//n for a in labels if (a/n<x)!=neg(a))
                assert (-1)**parity == real[i]*(dy[i] if Q%4==2 else 1), (n,P,Q,r)
                yield corr
if __name__=='__main__':
    from collections import Counter
    data=Counter(t for n in range(31,81) for t in test(n))
    print(sum(data.values()),'sign identities;',data[2],'at t=2;',sum(v for k,v in data.items() if k>2),'at odd return')
