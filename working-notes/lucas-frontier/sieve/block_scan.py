"""One-parameter test from block-scan.md. Python 3.9+ and SymPy.
Ian Doxsee used Astra 6.3 extensively. Run with assertions enabled.
"""
from math import prod
from sympy import factorint, jacobi_symbol, primerange
from audit_block import lucas

def modulus(q,u):
    assert q>=5 and u>=2
    # At q prime the real trace polynomial is 1 + sum_{i=1}^h T_i.
    b=8*q
    a=1+b*u
    x,y=2,a
    z=b+a
    for _ in range(2,(q+1)//2):
        x,y=y,a*y-b*b*x
        z=b*z+y
    return z

def trace(z,i,m):
    x,y=2,z
    for b in bin(i)[2:]:
        t=(x*y-z)%m
        if b=='0':
            x,y=(x*x-2)%m,t
        else:
            x,y=t,(y*y-2)%m
    return x

def product(a,b,m):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]=(c[i+j]+x*y)%m
    return c

def trace_poly(k,m):
    x,y=[2],[0,1]
    for i in range(1,k):
        t=[0]+y
        for j,v in enumerate(x):
            t[j]=(t[j]-v)%m
        x,y=y,t
    return y

def block(p,Q,n,q,u):
    M=modulus(q,u)
    t=(u+pow(8*q,-1,M))%M
    # Each factor is monic in X. Divide before evaluating, even at a nonunit.
    terms=[(1,1)]
    for r in factorint(n):
        if r!=q:
            terms += [(d*r,-e) for d,e in terms]
    a,b=[1],[1]
    for d,e in terms:
        f=trace_poly(n//(q*d),M)
        f[0]=(f[0]-trace(t,pow(d,-1,q),M))%M
        if e>0:
            a=product(a,f,M)
        else:
            b=product(b,f,M)
    c=[0]*(len(a)-len(b)+1)
    assert b[-1]==1
    for i in reversed(range(len(c))):
        v=c[i]=a[i+len(b)-1]
        for j,x in enumerate(b):
            a[i+j]=(a[i+j]-v*x)%M
    assert not any(a)
    A=p*p-2*Q
    value,scale=0,1
    for x in reversed(c):
        value=(value*A+scale*x)%M
        scale=scale*Q%M
    return int(jacobi_symbol(value,M))

def independent():
    rows=hits=misses=zeros=0
    for p,Q in [(1,-1),(2,-1),(1,2),(1,-4),(3,4),(2,3)]:
        U=lucas(p,Q,65)
        seen=set(factorint(abs(p*p-4*Q)))
        for n in range(2,66):
            fs=factorint(abs(U[n]))
            fresh=[(l,e) for l,e in fs.items() if l not in seen]
            seen.update(fs)
            q=max(factorint(n))
            if n<=12 or q<5:
                continue
            misses+=not any(e%2 for l,e in fresh)
            for u in range(2,10):
                got=block(p,Q,n,q,u)
                rows+=1
                if not got:
                    zeros+=1
                ans=1
                for l,e in fresh:
                    eta=(p*p*pow(Q,-1,l)-2)%l
                    val=1+8*q*(u-trace(eta,n//q,l))
                    ans*=int(jacobi_symbol(val,l))**e
                assert got==ans,(n,p,Q,u,got,ans)
                hits+=got==-1
    print("rows / negative / zero / indices missing a witness",rows,hits,zeros,misses)

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    independent()
    for n in [607,667,3*5*7*11,3**4*5**3,607*2]:
        q=max(factorint(n))
        for p,Q in [(1,-1422*8*prod(primerange(2,608))),(2,-1),(1,2),(3,4)]:
            print(n,p,Q if abs(Q)<100 else "large",next((u for u in range(2,32) if block(p,Q,n,q,u)==-1),None))
