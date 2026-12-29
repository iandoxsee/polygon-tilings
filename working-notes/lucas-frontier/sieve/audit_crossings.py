"""Direct sign equations for every cutoff, plus independent reference symbols."""
from math import gcd,prod
from sympy import factorint,divisors,cyclotomic_poly,jacobi_symbol

def test(n):
    primes=factorint(n)
    s=prod(p for p in primes if p!=2)
    even=n%2==0
    q=max(primes)
    h=n//(q**primes[q])
    possible=q%h in (1,h-1)
    assert min(primes.values())>=2 and len(factorint(s))>=2
    a=4*s if even else s
    D=n//s
    half=(s+1)//2
    quarter=pow(4,-1,s)
    ts=[half,-half,quarter,-quarter] if even else [1,-1,half,-half]
    r=[1+((t*half%s)*2)*D for t in ts]
    if not even:r+=[2*x+n for x in r]
    v=[n//w for w in divisors(prod(primes))]
    J=[sum(2*pow(x,-1,m)>m for m in v)%2 for x in r]
    if n<=4000:
        ref=int(cyclotomic_poly(n,2))
        assert J==[int(jacobi_symbol((pow(2,x,ref)-1)*pow(2,(1-x)//2,ref),ref)==-1)
                    for x in r]
    assert J==([1,1,0,0] if even else [1,0,0,1,0,1,0,1]),(n,J)
    # Lower signs of -1, of 2 (lifted), and of the half slopes and their doubles.
    lower=[(a,2*a-1)]
    if even: lower.append((a,2*s+1))
    for t in [1,-1,2,-2,half,-half,quarter,-quarter]:
        lower.append((s,t%s+s*(1-t%s%2)))
    tests=lower+[(n,x) for x in r]
    f=[0]*len(tests)
    k0=k1=0
    for k in range((n+1)//2):
        if gcd(k,n)==1:
            for i,(m,x) in enumerate(tests): f[i]^=(k*x//m+k//m)%2
        if any(f[:len(lower)]):continue
        k0+=1
        diff=[x^y for x,y in zip(J,f[len(lower):])]
        # Require constancy only, separately in the paired and first tests.
        if even:
            assert len(set(diff))==2,(n,k,J,f)
        else:
            if len(set(diff[:4]))==1:
                k1+=1
                bit=[x^y for x,y in zip(diff,diff[4:])]
                assert len(set(bit))==2,(n,k,J,f)
    return possible,(n+1)//2,k0,k1

if __name__=='__main__':
    values={5**2*3**2*7**2,4*3**2*5**2*7**2,3**2*17**2,3**2*37**2,
            4*3**2*37**2,3**2*5**2*11**2,3**2*5**2*7**2*11**2,
            3**3*5**3*7**2,8*3**3*5**3*7**2}
    for n in range(225,30001):
        f=factorint(n)
        if min(f.values())>=2 and len(f)-(2 in f)>=2:values.add(n)
    for parity in [1,0]:
        rows=[test(n) for n in sorted(values) if n%2==parity]
        print('odd' if parity else 'even',len(rows),'levels, including',sum(i[0] for i in rows),
              'with possible old prime, formal zero-error tests only')
        print('cutoffs',sum(i[1] for i in rows),'passing lower tests',sum(i[2] for i in rows))
        if parity:print('also passing first slopes up to a constant',sum(i[3] for i in rows))
