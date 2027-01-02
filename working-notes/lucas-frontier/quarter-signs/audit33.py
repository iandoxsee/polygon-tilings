"""Exact finite simulations of the simultaneous local barrier for split layers."""
from math import gcd, lcm
from itertools import count
from sympy import Poly, symbols, divisors, isprime, sqrt_mod, nthroot_mod, factorint
from sympy.ntheory.modular import crt

X=symbols('X')
def forms(n,b):
    u=[Poly(0,X),Poly(1,X)]
    for _ in range(2,n+1):
        u.append(u[-1]*Poly(X,X)-u[-2]*b)
    F={}
    for j in divisors(n)[1:]:
        F[j]=u[j]
        for a in divisors(j)[1:-1]:
            F[j]=F[j].exquo(F[a])
    c,fs=F[n].factor_list()
    assert c==1 and len(fs)==2 and all(e==1 for _,e in fs)
    return [list(map(int,f.all_coeffs())) for f,_ in fs]

def val(f,x,y=1):
    a=0
    for i,c in enumerate(f):
        a=a*x+c*y**i
    return a

def deriv(f,x):
    return val([c*(len(f)-1-i) for i,c in enumerate(f[:-1])],x)

def root(n,b,f,h,m=1,skip=(),marked=True):
    d=len(f)-1
    for k in count(1):
        p=1+2*n*k*m
        if p in skip or not isprime(p) or p<=d: continue
        # Generate traces of order-2n roots without factoring the secondary prime.
        s=int(sqrt_mod(b,p))
        for j in count(2):
            z=pow(j,(p-1)//(2*n),p)
            if all(pow(z,2*n//r,p)!=1 for r in factorint(2*n)): break
        for i in range(1,n):
            if gcd(i,n)!=1:continue
            a=s*(pow(z,i,p)+pow(z,-i,p))%p
            if val(f,a)%p:continue
            if not marked: return p,a
            target=m*m*pow(val(h,a),-1,p)%p
            t=nthroot_mod(target,d,p)
            if t: return p,a,int(t)
    raise ValueError

def lift(f,h,p,a,t,m,K):
    # f(x,1)t^d=p², h(x,1)t^d=m².
    d=len(f)-1
    assert val(f,a)%p==0 and (val(h,a)*pow(t,d,p)-m*m)%p==0
    den=pow(deriv(f,a)*pow(t,d,p),-1,p)
    hd=pow(d*val(h,a)*pow(t,d-1,p),-1,p)
    for j in range(1,K):
        R=p**j
        a+=R*((p*p-t**d*val(f,a))//R*den%p)
        t+=R*((m*m-t**d*val(h,a))//R*hd%p)
    return p**K,a*t,t

def first_probe(n,P,Q,T):
    from probe33 import probes, jac
    for j,(B,N) in enumerate(probes(n,32),1):
        D=Q+B*P*P
        t=jac(D,N)
        assert t==jac(D*Q,T)
        if t==-1:return j
    raise AssertionError((n,P,Q))

def simulate(n,b,K=5):
    f,h=forms(n,b)
    p,a,t=root(n,b,f,h)
    r,c,s=root(n,b,h,f,p)
    entries=[(2*n,1,0),lift(f,h,p,a,t,r,K),lift(h,f,r,c,s,p,K)]
    skip=[p,r]
    for A,B in [(f,h),(h,f)]:
        u,x=root(n,b,A,B,skip=skip,marked=False)
        if val(A,x)%(u*u)==0: x+=u
        entries.append((u*u,x,1))
        skip.append(u)
    mods,xs,ys=zip(*entries)
    P,D=map(int,crt(mods,xs))
    q=int(crt(mods,ys)[0])
    while P<=2*b*q or gcd(P,b*q)>1:P+=D
    F,H=val(f,P,q),val(h,P,q)
    W=2*n*(p*r)**K
    assert (F-p*p)%W==(H-r*r)%W==0
    for A,u in zip([F,H],skip[2:]):
        assert A%u==0 and A%(u*u)
    Q=b*q*q
    U=[0,1]
    for _ in range(2,n+1):U.append(P*U[-1]-Q*U[-2])
    O=lcm(*(U[n//p] for p in factorint(n)))
    assert U[n]==O*F*H and gcd(n,F*H)==1
    for u in skip:
        assert not any(x%u==0 for x in U[1:n])
        assert (P*P-4*Q)%u
    return n,b,p,r,skip[2],skip[3],first_probe(n,P,Q,F*H),q.bit_length()

def full(n,K=5):
    u=[Poly(0,X),Poly(1,X)]
    for _ in range(2,n+1):
        u.append(u[-1]-u[-2]*Poly(X,X))
    F={}
    for j in divisors(n)[1:]:
        F[j]=u[j]
        for a in divisors(j)[1:-1]:
            F[j]=F[j].exquo(F[a])
    f=list(map(int,F[n].all_coeffs()))
    def primes():
        for i in count(1):
            p=2*n*i+1
            if not isprime(p): continue
            for j in count(2):
                z=pow(j,(p-1)//n,p)
                if all(pow(z,n//r,p)!=1 for r in factorint(n)): break
            x=z*pow((z+1)**2,-1,p)%p
            assert val(f,x)%p==0 and deriv(f,x)%p
            yield p,x
    it=primes()
    p,x=next(it)
    r,y=next(it)
    inv=pow(deriv(f,x),-1,p)
    for j in range(1,K):
        R=p**j
        x+=R*((p*p-val(f,x))//R*inv%p)
    if val(f,y)%(r*r)==0:y+=r
    a,D=map(int,crt([2*n,p**K,r*r],[0,x,y]))
    Q=a-D
    U=[0,1]
    for _ in range(2,n+1):U.append(U[-1]-Q*U[-2])
    T=val(f,Q)
    assert T*lcm(*(U[n//a] for a in factorint(n)))==U[n]
    assert (T-p*p)%(2*n*p**K)==0 and T%r==0 and T%(r*r)
    for u in [p,r]:
        assert not any(x%u==0 for x in U[1:n]) and (1-4*Q)%u

    return first_probe(n,1,Q,T)

if __name__=='__main__':
    hits=[full(n) for n in range(31,81)]
    print('All 50 unpartitioned tests passed, including the simple outside prime.')
    data=[]
    for n in range(31,81):
        b=1 if n%2 else 2 if n%8==4 else next((j for j in factorint(n) if j%4==3),None) if n%4==2 else None
        if b:data.append(simulate(n,b))
    print(len(data),'simultaneous fifth-power precision tests, including both outside witnesses.')
    print('Largest coefficient q bit count:',max(d[-1] for d in data))
    print('Maximum first probe over both stress tests:',max(hits+[d[-2] for d in data]))
