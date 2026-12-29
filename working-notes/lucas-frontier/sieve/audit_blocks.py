"""Direct real-sign tests for the mixed squarefree proof. Python 3.10+, SymPy."""
from math import gcd
from sympy import isprime, jacobi_symbol, mobius


def S(v,j,r):
    return (r*j//v+j//v)%2


def block(h,q):
    assert h%3==0 and q%(2*h)==1 and q%8==3
    D=(q-1)//(2*h)
    r=(3*q+1)//2
    first=second=C=checked=0
    sums=[0]
    for K in range(1,h*q//2+1):
        i,v=divmod(K,q)
        u,t=divmod(i,3)
        live=int(gcd(K,h)==1)
        C ^= live
        if live:
            a=S(q,K,q+2)
            b=S(q,K,r)^S(3*q,K,r)^S(3,K,r)
            assert a==(K+i+int(v>D*h))%2
            assert b==((K+u+1)%2,0,(K+u)%2)[t]
            first^=a
            second^=b
        if K<=h:
            sums.append(C)
        if C==sums[i] and t!=1:
            assert first==second
            checked+=1
    return checked


def H(v,a):
    return int(2*pow(a,-1,v)>v)


def target(q,d,r):
    if d==1:
        return H(q,3*r)^H(q,3)^int(int(jacobi_symbol(r,q))<0)
    return H(3*q,r)^H(q,r)


def C(k):
    return (k-k//3)%2


def bit(q,d,r,J,k):
    z=(r+3*q*(r%2==0))//3%2 if d==3 else 0
    a=z*C(k)
    if r%2==0:
        a ^= sum(i for i in range(1,k+1) if i%3)%2
    for w in (1,r):
        for i in range(1,J*w//(20*d)+1):
            a^=C(k)^C((i*d*q-1)//w)
    return a


def small():
    count=0
    for u in (17,29,41,53,77,89,101,113):
        allowed={(J,k) for J in range(30) for k in range(6)}
        sizes=[]
        for r in (2,4,5,10):
            for d in (1,3):
                allowed={(J,k) for J,k in allowed if bit(u,d,r,J,k)==target(u,d,r)}
                sizes.append(len(allowed))
                for q in (u,u+120,u+600):
                    assert target(u,d,r)==target(q,d,r)
                    R=r+(r%2==0)*d*q
                    s=0
                    for K in range(3*q//2+1):
                        if K%3:
                            s^=S(d*q,K,R)
                            if d==3:
                                s^=S(3,K,R)
                        assert s==bit(u,d,r,20*K//q,K%6)
                        count+=1
        assert not allowed
        print(u,*sizes)
    print('Direct small-level comparisons',count)
    for p in [17,19,23]:
        answers=[]
        for k in range(p//2+1):
            for e in [0,1]:
                if all((sum(r*j//p for j in range(1,k+1))+H(p,r)
                       +e*int(int(jacobi_symbol(r,p))<0))%2==0
                       for r in range(1,2*p,2) if r!=p):
                    answers.append((k,e))
        print('Prime',p,answers)
        assert answers==([(6,1)] if p==23 else [])


if __name__=='__main__':
    assert __debug__
    small()
    pairs=[(h,2*h*d+1) for h in range(15,360,6) if mobius(h)
           for d in range(1,21,2) if (2*h*d+1)%8==3 and isprime(2*h*d+1)]
    print('Parameter pairs, admissible cutoff tests:',len(pairs),sum(block(*p) for p in pairs))
