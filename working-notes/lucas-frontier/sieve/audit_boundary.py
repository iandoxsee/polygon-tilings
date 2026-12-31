"""Audit the saved difference on original quarter sums. Python 3.10+."""
from audit_reflection import factors, val
from math import gcd
from audit_blocks import prime

def bits(k, p):
    r=k//p
    s=(1-2*r*pow(r,-1,p))%k
    s+=k*(s%2==0)
    J=[j for j in range(k//4+1,k//2+1) if gcd(j,k)==1]
    seen={}
    for t in range(1,k):
        bit=sum(2*t*j*s//k-2*t*j//k for j in J)%2
        d=gcd(t,k)
        if d in seen and seen[d]!=bit:return
        seen[d]=bit
    raise AssertionError((k,p))

if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    constant=[]
    for p in range(3,20001,2):
        if not prime(p):continue
        def f(a):return (a*pow(2,-1,p)%p ^ pow(a,-1,p))&1
        if all(f(a)==f(1) for a in range(2,p)):constant.append(p)
    assert constant==[3,5,11]
    print("Constant parity through 20000",constant)
    n=0
    for k in range(15,5001,2):
        ps=factors(k)
        if len(ps)>=3:
            for p in ps:
                if p>=13:
                    bits(k,p)
                    n+=1
    print("No local sign period",n)
    k=97*5*13
    assert [val(t,97)-val(t,65) for t in [2,3]]==[2,2]
    J=[j for j in range(k//4+1,k//2+1) if gcd(j,k)==1]
    for u in range(3,2*k,2):
        if gcd(u,k)>1:continue
        for x in range(1,25):
            w=[sum(j*x*t*u//k-j*x*t//k for j in J)%2 for t in [1,2,3,6]]
            if sum(w)%2:
                print('Boundary example',k,x,u,w)
                break
        else:continue
        break
    else:raise AssertionError(k)
