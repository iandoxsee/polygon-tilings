"""Tail check, n >=607. Python 3.10+. Keep assertions enabled."""
import runpy
from pathlib import Path
from math import prod, gcd, isqrt
from fractions import Fraction as F
from functools import cache
d = runpy.run_path(str(Path(__file__).with_name('explicit-cost.py')))
factors,low,up,cap,bounds = [d[s] for s in ('factors','low','up','cap','bounds')]
def poly(k,L):
    # Old part (X^k-1)/Phi, with +1 substituted for even indices.
    # Formal power series through the exact degree.
    j=k
    for p in L:j=j//p*(p-1)
    deg=k-j
    a=[1]+[0]*deg
    divs=[(1,1)]
    for p in L:
        divs += [(p*v,-s) for v,s in divs]
    for v,s in divs[1:]:
        step=k//v
        if s==-1:
            for i in range(deg,step-1,-1): a[i]-=a[i-step]
        else:
            for i in range(step,deg+1): a[i]+=a[i-step]
    assert abs(a[deg])==1
    return sum(map(abs,a))
def regions(supports=False):
    C=640 if supports else 256
    end=20000 if supports else 12000
    for n in range(607,2*end):
        m=gcd(n,2); k=n//m
        if k>=end:continue
        L=[p for p in factors(n) if p!=2]
        if supports and (k<651 or prod(L)!=k):continue
        t=len(L)
        assert t<=5
        A=F(k*11,12)-sum(k//p for p in L)-6
        num=F(23*C,12)+(3+t+m-1)*up
        if A>0 and A*low/2>num:continue
        phi=k
        for p in L:phi=phi//p*(p-1)
        B=phi-F(k,12)-6
        assert B>0
        # ceil(log2 ||old||_1)
        lg=(poly(k,L)-1).bit_length()
        H=(F(23*C,12)+(3+m-1+lg)*up)/B
        if A>0:H=min(H,num/A)
        if H>=low/2:yield n,H
def u(n,p,q):
    a,b=0,1
    for bit in bin(n)[2:]:
        a,b=a*(2*b-p*a),b*b-q*a*a
        if bit=='1':a,b=b,p*b-q*a
    return a
def exact(n,p,q):
    from math import lcm
    y=abs(u(n,p,q))
    v=lcm(*(u(n//r,p,q) for r in factors(n)))
    y,rem=divmod(y,v)
    assert y and not rem
    while (g:=gcd(y,n))>1:
        y//=g
    return isqrt(y)**2!=y
def legendre_mask(n,p,q,l,indices,r):
    # Use l=1 mod 4, so the signs of the factors do not matter.
    y=1
    for j in indices:
        a,b=0,1
        for bit in bin(j)[2:]:
            a,b=a*(2*b-p*a)%l,(b*b-q*a*a)%l
            if bit=='1': a,b=b,(p*b-q*a)%l
        y=y*a%l
        if not y: return 0
    test=lambda a: pow(a,(l-1)//2,l)==l-1
    return int(test(y))+2*int(test(y*r))
def filters(n):
    idx=[n]
    r=1
    for p in factors(n):
        idx+=[i//p for i in idx]
        h=n
        while h%p==0:h//=p
        if h<=p+1:
            assert r==1
            r=p
    for l in [13,17,29,37,41,53,61,73,89,97,101,109,113,137,149,157,173,181,193,197,229,233,241,257,269,277,281,293,313,317,337,349,353]:
        assert l%4==1 and all(l%d for d in range(2,isqrt(l)+1))
        vals=[legendre_mask(n,1,q,l,idx,r) for q in range(l)]
        if sum(v.bit_count() for v in vals)<l//3: continue
        yield l,vals
def test(n,H):
    upper=bounds(H)[1]
    v=1024
    u=int(upper*v)+1
    qm=cap(2*H)
    count=direct=0
    tests=[]
    if qm>80:
        for l,vals in filters(n):
            tests.append((l,vals))
            if len(tests)>=14:break
    for p in range(1,2*cap(H)+2):
        if p*v>2*u: continue
        qlo=max(-qm,-((u*u-p*u*v)//(v*v)))
        selected=[(l,pow(p,-2,l),vals) for l,vals in tests if p%l]
        for q in range(qlo,qm+1):
            if q==0 or gcd(p,q)!=1 or (q==1 and p<=2): continue
            count+=1
            eliminated=0
            for l,inv,vals in selected:
                eliminated|=vals[q*inv%l]
                if eliminated==3:break
            if eliminated!=3:
                direct+=1
                assert exact(n,p,q),(n,p,q)
    return count,direct
def run(supports=False):
    assert __debug__
    a=b=i=0
    for n,H in regions(supports):
        c,e=test(n,H)
        if c>10000:print(n,c,'direct',e,flush=True)
        a+=c;b+=e;i+=1
    print('Indices',i,'largest',n,'tested triples',a,'local exclusions',a-b,'exact checks',b)
    print('Odd-multiplicity failures 0')

if __name__=='__main__':
    run()
