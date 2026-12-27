"""Check the conjugate averages using integer interval endpoints."""
from math import gcd, factorial
B=8192
Q=10**6
R=10**12
# x = u/v in [-pi,pi], or in [0,3] for cosh.
# Integer floors for the 13 terms through degree 24, in units 1/R.
# Sum of roundoff below 13/R. Taylor error <= 3.15^26/26! < 1/R.
assert 315**26*R < 100**26*factorial(26)
def trig(u,v,sign):
    p=sign*u*u
    q=v*v
    num=R
    den=1
    s=R
    for j in range(1,13):
        num*=p
        den*=q*(2*j)*(2*j-1)
        s+=num//den
    return s
def hyp(u):
    return trig(u,Q,1)
def heights(lam):
    # The nearby integer u is just a guess. Both bracketing tests are exact.
    from math import cos,acosh,pi
    out=[]
    for j in range(B//2+1):
        # |pi - 3141592653589/10^12| < 1/R. Include angle and Taylor errors.
        C=(4+lam)*R//2-trig(2*3141592653589*j,B*R,-1)
        u=round(Q*acosh(2+lam/2-cos(2*pi*j/B)))
        assert hyp(u-1)+40<C<hyp(u+1)-40
        out.append(u)
    return out+out[-2:0:-1]
def test(lam,num,den):
    t=heights(lam)
    assert len(t)==B
    # Upper estimates of Q * abs(t/L - num/den) at the grid points.
    L=t[0]
    v=[max((Q*abs((x+s)*den-num*(L-s)))//(den*(L-s))+1 for s in (-1,1)) for x in t]
    # The periodic function has Lipschitz constant at most 6.
    err=(6*Q+B-1)//B
    U=(sum(v)+B-1)//B+err
    print('weight, integral upper times million',lam,U)
    # For n >= 100000, n/phi(n) <= 3*n^(1/10).
    assert (U+5400)*5*den < num*Q
    ph=list(range(100000))
    for p in range(2,len(ph)):
        if ph[p]==p:
            for n in range(p,len(ph),p):
                ph[n]-=ph[n]//p
    fail=[]
    for n in range(1,len(ph)):
        if n==2:continue
        if (U*ph[n]**2+6*Q*n)*5*den < num*Q*ph[n]**2:continue
        total=sum(v[(j*B)//n]+err for j in range(n) if gcd(j,n)==1)
        if total*5*den>=num*Q*ph[n]:fail.append(n)
    print(fail)
    assert fail==([1,12,15,20,21,28] if lam==1 else [1])
test(1,17,10)
test(2,5,4)
