"""Four cyclic inertia certificates. Python 3.10+ and SymPy, with assertions."""
from math import gcd, prod, factorial, isqrt
from sympy import primitive_root, primerange, isprime

def rank(rows):
    b={}
    for t in rows:
        while t and t.bit_length() in b:t^=b[t.bit_length()]
        if t:b[t.bit_length()]=t
    return len(b)

def trace_root(n,l):
    if l%n==1:
        z=pow(int(primitive_root(l)),(l-1)//n,l)
        return (z+pow(z,-1,l))%l
    # Work with the trace of a norm-one element in the quadratic field.
    assert l%n==n-1
    r=next(j for j in range(2,l) if pow(j,l//2,l)==l-1)
    def mul(x,y):
        a,b=x;c,d=y
        return ((a*c+r*b*d)%l,(a*d+b*c)%l)
    def power(x,m):
        if m==0:return (1,0)
        t=power(mul(x,x),m//2)
        return mul(t,x) if m%2 else t
    for a in range(1,l):
        z=power((a,1),(l*l-1)//n)
        if all(power(z,j)!=(1,0) for j in range(1,n) if not n%j):
            return 2*z[0]%l
    raise ValueError(l)

def screen(n,h,l,gen=2):
    a=trace_root(n,l)
    t=[2,a]
    for _ in range(n):t.append((a*t[-1]-t[-2])%l)
    assert t[n:]==[2,a] and len(set(t[:n//2+1]))==n//2+1
    fold=lambda i:min(i%n,-i%n)
    U={i for i in range(1,n//2+1) if gcd(i,n)==1}
    D=list(dict.fromkeys(fold(pow(gen,j,n)) for j in range(len(U))))
    H=D[::len(D)//h]
    assert len(H)==h
    parts={tuple(sorted(t[fold(i*j)] for j in H)) for i in U}
    assert len(parts)*h==len(U)
    chi=[2]*l
    for i in range(1,l):chi[i*i%l]=1
    chi[0]=0
    for c in [None,1,-1]:
        cand=list(range(l))+[None]
        for part in parts:
            data=[(a,1 if c is None else chi[(c-a)%l]) for a in part]
            assert all(b for _,b in data)
            def ok(x):
                v=0
                for a,b in data:
                    u=1 if x is None else chi[(x-a)%l]
                    if not u:continue
                    w=1 if u==b else 2
                    if v and v!=w:return False
                    v=w
                return True
            cand=[x for x in cand if ok(x)]
        assert cand==([2,l-2,None] if c is None else [c%l])
        for x in cand:
            S={chi[((1 if x is None else x-t[i])*(1 if c is None else c-t[i]))%l] for i in U}
            assert S in ({1},{2})
    return t

def cyclic(p,d):
    g=int(primitive_root(p))
    I=[[pow(g,i+d*j,p) for j in range((p-1)//d)] for i in range(d)]
    def V(l):
        z=pow(int(primitive_root(l)),(l-1)//p,l)
        return [sum(pow(z,i,l) for i in row)%l for row in I]
    ls=[l for l in primerange(1000000,1300000) if l%p==1][:4]
    M=prod(ls)
    u=[(M//l*pow(M//l,-1,l),V(l)) for l in ls]
    v=[sum(a*b[i] for a,b in u)%M for i in range(d)]
    def norm(x):
        assert len(x)==d and 2*((p-1)*max(map(abs,x)))**d<M
        t=prod(sum(x[i]*v[(j+i)%d] for i in range(d)) for j in range(d))%M
        return min(t,M-t)
    return I,norm

def run(n,h,p,d,X):
    q=n//p
    assert isprime(p) and isprime(q) and not (p-1)%(2*d)
    I,norm=cyclic(p,d)
    B=isqrt(factorial(d)**2*p**(d-1))//d**d
    def f(l):return next(j for j in range(1,d+1) if pow(l,j,p) in I[0])
    split={l for l in primerange(B+1) if l!=p and f(l)!=d and l**f(l)<=B}
    extra=0
    if p==277:
        assert split=={2,13,19,37,41,59,61} and f(2)==1
        Y=[(-2,-2,-1),(-4,-2,-3),(-5,-2,-2),(-1,-1,0),(-1,0,0),(-4,-3,2)]
        for l,y in zip(sorted(split-{2}),Y,strict=True):
            b=norm(y)
            assert b and b%l==0 and f(l)==1 and (b//l).bit_count()==1
        extra=3
    else:assert not split
    goal=d+d//f(q)+extra
    # Rational generators, conjugate period elements, and 2 - eta_1
    # (as the norm to L in the last case), all supported on S.
    for x in X:
        a=norm(x)
        assert a
        for b in [p,q]+([2] if extra else []):
            while not a%b:a//=b
        assert a==1,(p,x,a)
    rows=[]
    aux=[]
    for l in primerange(100000):
        if l%n not in (1,n-1):continue
        t=screen(n,h,l)
        aux.append(l)
        for k in range(d):
            E=[[t[j*q] for j in I[(i+k)%d] if j<p//2+1] for i in range(d)]
            values=[-1,q,prod(2-a for a in E[0])]
            if extra:values.append(2)
            for x in X:
                for j in range(d):
                    values.append(sum(x[i]*sum(E[(i+j)%d]) for i in range(d)))
            assert all(a%l for a in values)
            rows.append(sum(1<<i for i,a in enumerate(values) if pow(a,l//2,l)==l-1))
        if rank(rows)>=goal:break
        if len(aux)>=12:break
    print(n,'L',p,d,'bound',B,'rank',rank(rows),'target',goal,'aux',aux,flush=True)
    assert rank(rows)==goal

if __name__=='__main__':
    assert __debug__
    run(689,13,13,6,[(2,0,1,0,-1,1),(1,0,0,0,0,0)])
    run(745,37,5,2,[(-4,-19),(1,0)])
    run(901,13,53,2,[(-7,-5),(-3,-4)])
    run(831,23,277,3,[(-2,-1,2),(-4,-3,-3),(-8,-7,-7),(-10,-10,-9),(-1,0,1),(-27,-26,-22)])
