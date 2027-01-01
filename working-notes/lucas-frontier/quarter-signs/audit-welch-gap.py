"""Exact constants for the sign-correlation argument. Only integer arithmetic."""
from math import factorial
from itertools import combinations

def params(d,H):
    m=d*(d-1)//2
    a=next(j for j in range((d+1)//2,d+1)
           if (2*j-d)**2*(m-1)>=d*(m-d))
    J=2*H-1
    D=factorial(H-2)*4**(H-2)*16**((H-2)*(H+1))
    return a,J,D

def exponent(d,H,b):
    a,J,D=params(d,H)
    g=a*J-d*H
    if g<=0:return None
    u=(D-1).bit_length()
    return max(b+3,6+2*u+8*H,((2*H+5+u)*d+(2+b)*a*J+g-1)//g)

def optimize(p,bits):
    d=p//2
    best=None
    for H in range(2,50):
        def wins(b):
            E=exponent(d,H,b)
            if E is None:return False
            m=1<<((E+1)//2)
            return (1<<b)*m*(m*m+(4<<b)) < 1<<(bits-1)
        if not wins(0):continue
        lo,hi=0,bits
        while hi>lo+1:
            mid=(lo+hi)//2
            if wins(mid):lo=mid
            else:hi=mid
        E=exponent(d,H,lo)
        a,J,D=params(d,H)
        m=1<<((E+1)//2)
        assert m*m>=max(8<<lo,64*D**2*16**(2*H))
        assert (m*m)**(a*J-d*H)>=((4**H)*32*D)**d*(4<<lo)**(a*J)
        cand=(lo,-H,a,E)
        if best is None or cand>best:best=cand
    b,minusH,a,E=best
    print(p,'d',d,'a',a,'H',-minusH,'E',E,'Q exponent',b)

for p,bits in [(73,9812),(89,8449),(127,5646),(257,2597)]:
    optimize(p,bits)

def multiply(x,y):
    z=[0]*(len(x)+len(y)-1)
    for i,u in enumerate(x):
        for j,v in enumerate(y):
            z[i+j]+=u*v
    return z

def determinant(mat):
    """Bareiss elimination."""
    mat=[r[:] for r in mat]
    n=len(mat)
    if not n:return 1
    sign=prev=1
    for i in range(n-1):
        if not mat[i][i]:
            j=next((j for j in range(i+1,n) if mat[j][i]),None)
            if j is None:return 0
            mat[i],mat[j]=mat[j],mat[i]
            sign*=-1
        pivot=mat[i][i]
        for j in range(i+1,n):
            for k in range(i+1,n):
                mat[j][k],rem=divmod(pivot*mat[j][k]-mat[j][i]*mat[i][k],prev)
                assert rem==0
        prev=pivot
    return sign*mat[-1][-1]

def verify_pade(H,slopes):
    a,J,D=params(36,H)
    f=[1]
    for c in slopes:
        f=multiply(f,[1,-4*c])
    series=[1]
    for j in range(1,J):
        val=f[j] if j<len(f) else 0
        coeff,rem=divmod(val-sum(series[i]*series[j-i] for i in range(1,j)),2)
        assert rem==0 and abs(coeff)<=4*16**j
        series.append(coeff)
    mat=[[series[i-j] for j in range(H-1)] for i in range(H+1,J)]
    V=[(-1)**k*determinant([r[:k]+r[k+1:] for r in mat]) for k in range(H-1)]
    assert any(V) and max(map(abs,V))<=D
    VS=multiply(V,series)
    assert not any(VS[H+1:J])
    U=VS[:H+1]
    assert all(abs(u)<=5*D*16**j for j,u in enumerate(U))
    R=multiply(U,U)
    for j,v in enumerate(multiply(f,multiply(V,V))):
        R[j]-=v
    assert not any(R[:J])
    assert 0<sum(map(abs,R))<64*D**2*16**(2*H)

count=0
for H in [2,3,4,7,13,20,24,26]:
    for slopes in list(combinations([1,2,3,4],2))+[(1,2,3,4)]:
        verify_pade(H,slopes)
        count+=1
print('Exact Hankel minor checks on integer slope models',count)
