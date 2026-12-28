from sympy import factorint
from math import gcd,prod
from collections import Counter
C=Counter()
def cat(x,m,y,n):
    assert gcd(n,m)==1
    return x+m*((y-x)*pow(m,-1,n)%n)
def square(M,R,F):
    h=M//R
    if R==2:return 1,1+M//2
    if h==1:
        q=max(F);u=cat(M//q-1,M//q,-3*pow(2,-1,q),q)
        return u,u+2
    if h==2:
        d=M//4;u=cat(1,4,-2,d)
        return u,u+4
    if h%2:
        d=1; c=2*h+1 if h%3==0 else 3
        r=(-h)%4;t=4
    elif h%4==0:
        d=2;c=2 if h%3==0 else 6
        r=1;t=2
    else:
        d=4;c=4 if h%3==0 else 12
        r=1;t=2
    for p in F:
        if p>2:
            j=next(j for j in range(1,p) if (h*j-d)%p and (h*j+c)%p)
            if h==3 and p==3:assert j==1
            r=cat(r,t,j,p);t*=p
    return (h*r-d)//2,(h*r+c)//2
def extra(M,R,F,q):
    a=F[q];e=M//q**a;r=R//q;f=max(a-1,1)
    if q==3 and e==2:
        return 1,(3**(a-1)+4+3*(-1)**a)//2
    if 2*r>2*q**f:
        u=1
    elif e==2:
        j=1 if q**f%4==3 else 3
        u=(q**f-j)//2
    elif e==4 and q==3:
        u=q**f-2
    elif e==6 and q==5:
        u=(5**f-3)//2
    else:
        w=(2*q*e+1)*q**f*e//(2*r)
        u=next(j for j in range(w-e+1,w+1) if gcd(j*(j+e),M)==1)
    return u,u+e
for M in range(10,100001,2):
    F=factorint(M);R=prod(F);h=M//R
    ds=[(1,1)]
    for p in F:ds+= [(p*j,-s) for j,s in ds]
    def bit(u):
        return sum(s*((2*u-1)//(h*j)) for j,s in ds)%2
    def test(u,v,e):
        assert u>0 and v>0 and gcd(u*v,M)==1 and (v-u)%e==0 and bit(u)!=bit(v),(M,u,v,e)
        if M%4==0:
            if u%4==3:u=(-u)%M
            if v%4==3:v=(-v)%M
        assert bit(u)!=bit(v) and (v-u)%e==0
        a,b=pow(u,-1,M),pow(v,-1,M)
        if a%4==3:a+=M
        if b%4==3:b+=M
        if (a-b)%(2*e) and e>1:b+=M
        assert a%4==1 and b%4==1 and (a-b)%(2*e)==0
        if R==2:assert a%8==1 and b%8==1
    test(*square(M,R,F),1)
    C['square']+=1
    q=max(F);e=M//q**F[q]
    if q>2 and ((q-1)%e==0 or (q+1)%e==0):
        test(*extra(M,R,F,q),e)
        C['extra']+=1
        C['case '+str((F[q]==1,h==2,M%4==0))]+=1
print(C)
