"""Integer checks of the factorization and the sign change. Python 3, SymPy."""
from math import gcd, isqrt, log2, sqrt
from sympy import divisors, factorint, mobius, totient

def values(P,Q,n):
    u = [0,1]
    for i in range(2,n+2):
        u.append(P*u[-1]-Q*u[-2])
    return u

def cyc(P,Q,m,s):
    u = values(P,Q,m*s)
    num = den = 1
    for j in divisors(m):
        if mobius(m//j)==1:
            num *= u[j*s]
        else:
            den *= u[j*s]
    assert num%den==0
    return num//den, 2*u[s+1]-P*u[s]

def split(Z,M,m):
    # W_1 = 1, W_3 = Z + sqrt(M), W_(i+2) = Z W_i - M W_(i-2).
    a,b = [(1,0),(Z,1)], (1,0)
    for j in range(5,m+1,2):
        a.append(tuple(Z*a[-1][k]-M*a[-2][k] for k in (0,1)))
    def mul(pair,u,v):
        x,y = pair
        return (u*x+M*v*y,u*y+v*x)
    den=1
    for j in divisors(m):
        x,y=a[j//2]
        if mobius(m//j)<0:
            den*=x*x-M*y*y
            y=-y
        b=mul(b,x,y)
    assert all(t%den==0 for t in b)
    return tuple(t//den for t in b)

def check():
    tested=hard=multi=0
    for Q,q in [(67,67),(127,127),(128,2),(243,3),(343,7),(512,2),
                (65537*9,65537),(65537*3,65537),(2**17*5,2)]:
        ff=factorint(Q)
        F=log2(Q)
        f=log2(q**ff[q])
        g=F-f
        assert ff[q]%2 and ((g==0 and f>=6) or (f>=16 and 4*g<=f))
        P0=2*isqrt(Q)
        for P in list(range(P0+1,P0+25))+list(range(Q-10,Q+10)):
            D=P*P-4*Q
            if D<=0 or gcd(P,Q)>1 or P*Q%2 or isqrt(D)**2==D:
                continue
            if sum(a%2 for a in ff.values())==2:
                if not any(l>2 and pow(q,(l-1)//2,l)==l-1 for l in factorint(D)):
                    continue
                multi+=1
            W=log2((P+sqrt(D))/2)
            score=lambda h,e:4*h*(1-sqrt(1-4*e*e))
            if W<1.5*F:
                assert score(W/2,(f-g)/(4*W))>1
                assert score(W,.5-g/(2*W))>1
                hard+=score(W,abs(.5-f/(2*W)))<=1
            else:
                assert score(W,1/6)>1
            for m in (5,13,15,21,35):
                s=m
                C,Z=cyc(P,Q,m,s)
                M=Q**s
                u,v=split(Z,M,m)
                assert u*u-M*v*v==C and C%2==1 and u%2==1
                assert (u-pow(Z,int(totient(m))//2,M))%M==0
                assert gcd(v,M)==1 and v%Z==0
                assert isqrt(C)**2!=C
                tested+=1
    print("cyclotomic checks, pairs with small direct imbalance, two-prime square classes",tested,hard,multi)

    # Synthetic products in the opposite-sign branch. These are NOT Lucas failures.
    count=0
    for q in (2,3,5,127):
        M=q**7
        for c in range(1,50):
            for e in range(1,12):
                R,S=M*c*c,e*e
                if gcd(R,S)>1 or (R+S)%2==0:
                    continue
                u,y,v=R+S,R-S,2*c*e
                assert u*u-M*v*v==y*y and (u+y)%(4 if q==2 else q)==0
                assert e*e-M*c*c==-y<0
                count+=1
    print("synthetic negative norms",count)

if __name__=='__main__':
    check()
