"""Direct finite-field tests of the proposed transfer. No reciprocity tables."""
from functools import cache
from math import isqrt
from collections import Counter
if not __debug__: raise RuntimeError("Run with assertions enabled")

@cache
def factor(n):
    assert n>0
    out=[]
    p=2
    while p*p<=n:
        e=0
        while n%p==0:
            n//=p
            e+=1
        if e:out.append((p,e))
        p+=1 if p==2 else 2
    if n>1:out.append((n,1))
    return out

def jac(x,p):
    s=pow(x,p//2,p)
    assert s in (1,p-1)
    return 1 if s==1 else -1

def correction(H):
    sign=1
    for p,e in factor(H):
        assert p%8 in (1,7)
        u=next(i for i in range(p) if (i*i-2)%p==0)
        assert jac(2+u,p)==jac(2-u,p)
        sign*=jac(2+u,p)**e
    return sign

@cache
def ops(p):
    # F_p or F_{p^2} as coordinate pairs; a+b*sqrt(d).
    f=1 if p%8==1 else 2
    d=0 if f==1 else next(i for i in range(2,p) if jac(i,p)<0)
    def mul(x,y):
        a,b=x
        c,g=y
        return (a*c+d*b*g)%p,(a*g+b*c)%p
    def power(x,n):
        y=(1,0)
        while n:
            if n%2:y=mul(y,x)
            x=mul(x,x)
            n//=2
        return y
    def char(x):
        a,b=x
        return jac(a if f==1 else a*a-d*b*b,p)
    for a in range(1,p):
        z=power((a,f-1),(p**f-1)//8)
        if power(z,4)==(p-1,0):break
    else: raise ValueError("No root")
    reps=[power(z,i) for i in (1,3,5,7) if i<=i*p%8]
    assert len(reps)*f==4
    return f,reps,mul,power,char

def norm_scaled(param,w,d):
    # Absolute norm of H^|w| (alpha^w - zeta^d).
    t,H,s=param
    if w<0:t=-t
    a,b=1,0
    for _ in range(abs(w)):
        a,b=a*t+2*b*s,a*s+b*t
    h=H**abs(w)
    if d%4==0:
        return ((a-(-1)**(d//4)*h)**2-2*b*b)**2
    if d%2==0:
        return (a*a+2*b*b+h*h)**2-8*a*a*b*b
    # Complex conjugation sends zeta^d to zeta^-d.
    sign=1 if d%8 in (1,7) else -1
    return (a*a+2*b*b-2*sign*b*h+h*h)**2-2*(2*a*b-sign*a*h)**2

def B(p,z,param,u,v):
    t,H,s=param
    f,reps,mul,power,char=ops(p)
    r=power(z,3)
    sqrt2=((z[0]-r[0])%p,(z[1]-r[1])%p)
    if u<0:t=-t
    a=mul(((t+s*sqrt2[0])%p,s*sqrt2[1]%p),(pow(H,-1,p),0))
    b,c=power(a,abs(u))
    e,g=power(z,v%8)
    return (b-e)%p,(c-g)%p

@cache
def places(param,w,d):
    t,H,s=param
    result=[]
    for p,e in factor(norm_scaled(param,w,d)):
        if p==2 or H%p==0:continue
        f,reps,_,_,_=ops(p)
        roots=[z for z in reps if B(p,z,param,w,d)==(0,0)]
        # The places where the binomial vanishes have equal valuation.
        # At each Galois conjugate the equation is alpha^w=zeta^k.
        # Only one k modulo 8 can match at an odd prime.
        assert roots and e%(len(roots)*f)==0
        for z in roots:
            result.append((p,z,e//(len(roots)*f)))
    return result

def S(param,u,v,w,d):
    sign=1
    for p,z,e in places(param,w,d):
        f,_,_,_,char=ops(p)
        sign*=char(B(p,z,param,u,v))**e
    return sign

counts=Counter()
for t,H,s in [(1,7,5),(23,7,17),(7,17,13),(17,7,13),(31,49,41)]:
    assert t*t+H*H==2*s*s
    chi=correction(H)
    if t*H%8!=1:t=-t
    if s*H%4!=1:s=-s
    lam=s*H%8
    assert lam in (1,5) and t*H%8==1
    param=(t,H,s)
    print("Signed parameters",param,"chi",chi,"dyadic exponent",lam)
    for w in range(-4,5):
        for d in range(8):
            if w%2==d%2==0 or norm_scaled(param,w,d)>10**13:continue
            for u in range(-10,11):
                for v in range(8):
                    delta=u*d-w*v
                    if delta%2==0:continue
                    correction_sign=chi**(w!=0)*(-1)**(lam==5 and d%2==0 and (d-2*delta)%8!=0)
                    observed=S(param,u,v,w,d)
                    predicted=correction_sign*S((1,1,1),u,v,w,d)
                    assert observed==predicted,(param,u,v,w,d,observed,predicted)
                    counts["all"]+=1
                    counts["negative"]+=observed<0
                    counts["negative correction"]+=correction_sign<0
print(dict(counts))
