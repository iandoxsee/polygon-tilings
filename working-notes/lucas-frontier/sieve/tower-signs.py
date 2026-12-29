"""Independent finite checks for tower-signs.md. Python 3.10+, SymPy."""
from math import gcd
from sympy import primerange, jacobi_symbol


def seq(P,Q,L):
    u=[0,1]
    while len(u)<=L:
        u.append(P*u[-1]-Q*u[-2])
    return u


def term(P,Q,n,m):
    # Binary powering of the companion matrix modulo m.
    a,b,c,d=1,0,0,1
    e,f,g,h=P,-Q,1,0
    while n:
        if n&1:
            a,b,c,d=[i%m for i in (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)]
        e,f,g,h=[i%m for i in (e*e+f*g,e*f+f*h,g*e+h*g,g*f+h*h)]
        n//=2
    return c


if __name__=="__main__":
    assert __debug__
    count=steps=both=cases=0
    for P in range(1,10):
        for Q in range(-10,17):
            if Q==0 or gcd(P,Q)>1 or (Q==1 and P<=2):
                continue
            u=seq(P,Q,102)
            cuts=[d for d in primerange(5,101) if abs(u[d])%4==3]
            assert all(abs(u[d])%2 for d in primerange(5,101))
            count+=len(cuts)
            cases+=1
            for p in primerange(5,501):
                if (P*P-4*Q)%p==0:
                    continue
                good={}
                for d in cuts:
                    if p%d not in [1,d-1]:
                        continue
                    sign=1 if p%d==1 else -1
                    M=abs(u[d])
                    assert gcd(Q*u[d+1],M)==1 and (pow(Q,d,M)-u[d+1]**2)%M==0
                    assert jacobi_symbol(Q,M)==1
                    k=1
                    for a in [1,2,3,6,11,20]:
                        k=term(P,Q,p**(a-1),M)
                        x=term(P,Q,p**a,M)
                        assert jacobi_symbol(k*x,M)==sign
                        steps+=1
                    good[sign]=d
                both+=len(good)==2
    print("sequences, admissible (sequence, d), quotient signs, certified (sequence, p):",
          cases,count,steps,both)
    for P,Q in [(1,2),(1,3),(1,4),(2,5),(3,7),(3,8)]:
        u=seq(P,Q,121)
        E=[d for d in primerange(5,121) if abs(u[d])%4==3]
        for p in primerange(5,500):
            a=[d for d in E if (p-1)%d==0]
            b=[d for d in E if (p+1)%d==0]
            if a and b and (P*P-4*Q)%p:
                print(P,Q,p,a[0],b[0],u[a[0]],u[b[0]])
                break

    # Independent odd Lehmer recurrence. If Z_0=0, Z_1=1 for parameters
    # A-2Q, Q^2 then W_(2j+1)=Z_(j+1)+Q Z_j.
    def W(A,Q,n,M):
        j=n//2
        return (term(A-2*Q,Q*Q,j+1,M)+Q*term(A-2*Q,Q*Q,j,M))%M

    checked=flips=0
    for A in range(1,14):
        for Q in range(2,13):
            if A>=4*Q or gcd(A,Q)>1:
                continue
            z=seq(A-2*Q,Q*Q,45)
            for d in primerange(5,80):
                j=d//2
                M=abs(z[j+1]+Q*z[j])
                assert M%2
                if M%4!=3:
                    continue
                for p in primerange(5,250):
                    if p%d not in [1,d-1]:
                        continue
                    sign=1 if p%d==1 else -1
                    correction=int(jacobi_symbol(Q,M))**((p-1)//2)
                    for a in [1,2,5,12]:
                        x=W(A,Q,p**a,M)
                        y=W(A,Q,p**(a-1),M)
                        assert x==sign**a*pow(Q,(p**a-1)//2,M)%M
                        assert jacobi_symbol(x*y,M)==sign*correction
                        checked+=1
                        flips+=correction<0
    print("Lehmer identities, nontrivial corrections:",checked,flips)

    # Check the change of roots at even indices using integer recurrences.
    transfers=0
    for A in range(1,12):
        for Q in range(2,10):
            if gcd(A,Q)>1 or A>=4*Q:
                continue
            T=[2,A-2*Q]
            for i in range(1,8):
                T.append((A-2*Q)*T[-1]-Q**2*T[-2])
            for k in (1,2,4,8):
                C=2*Q**k-T[k]
                assert gcd(C,Q)==1 and 0<C<4*Q**k
                for p in (5,7,11,13):
                    for a in (1,2):
                        M=1000000007
                        x,y=p**a,p**(a-1)
                        z=seq(A-2*Q,Q*Q,k*x+1)
                        def original(j):
                            if j%2:
                                return z[j//2+1]+Q*z[j//2]
                            return z[j//2]
                        left=(W(C,Q**k,x,M)*original(2*k*y)*original(k*x))%M
                        right=((-1)**((x-y)//2)*W(C,Q**k,y,M)*original(2*k*x)*original(k*y))%M
                        assert left==right
                        transfers+=1
    print('Even-index transfers:',transfers)
