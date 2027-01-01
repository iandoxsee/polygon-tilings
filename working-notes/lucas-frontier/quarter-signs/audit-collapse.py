"""Exact finite local obstruction certificates. Python 3 + NumPy, no floating point."""
from math import isqrt, prod
import numpy as np

if not __debug__:
    raise RuntimeError("Assertions required")

def prime(l):
    return l>=2 and all(l%i for i in range(2,isqrt(l)+1))

def rank(vec):
    basis={}
    for u in vec:
        while u:
            j=u.bit_length()
            if j not in basis:
                basis[j]=u
                break
            u^=basis[j]
    return len(basis)

def traces(p,l):
    # Search for a generator trace by projecting from the whole torus.
    split=(l%p==1)
    b=(l-1 if split else l+1)//p
    assert b*p in (l-1,l+1)
    def mult(t,j):
        x,y=2,t
        for s in bin(j)[2:]:
            z=(x*y-t)%l
            if s=='0':x,y=(x*x-2)%l,z
            else:x,y=z,(y*y-2)%l
        return x
    for t in range(3,l):
        a=mult(t,b)
        if a!=2 and mult(a,p)==2:
            break
    else:
        raise AssertionError((p,l))
    x,y=2,a
    T=[]
    for i in range(p//2):
        T.append(y)
        x,y=y,(a*y-x)%l
    assert len(set(T))==p//2 and y==x
    return T

def masks(l,T):
    # Bit x of plus[j] means x-T[j] is a square or zero.
    squares=np.zeros(l,dtype=np.uint8)
    squares[np.arange(1,(l+1)//2,dtype=np.int64)**2%l]=1
    A=int.from_bytes(np.packbits(squares,bitorder='little').tobytes(),'little')
    mask=(1<<l)-1
    assert A.bit_count()==(l-1)//2
    targets=[None,1,l-1]
    possible=[mask]*6
    for t in T:
        u=((A<<t)|(A>>(l-t)))&mask
        plus=u|(1<<t)
        minus=mask^u
        for j,c in enumerate(targets):
            a,b=2*j,2*j+1
            if c is not None:
                assert t!=c
                if not (u>>c)&1:a,b=b,a
            possible[a]&=plus
            possible[b]&=minus
    return [possible[2*j]|possible[2*j+1] for j in range(3)]

def direct(l,T):
    sq={i*i%l for i in range(1,l)}
    def test(x,c):
        return len({((x-t)*(1 if c is None else c-t))%l in sq for t in T if x!=t})<=1
    return [sum(1<<x for x in range(l) if test(x,c)) for c in (None,1,l-1)]

def verify(p,limit):
    assert prime(p)
    d=p//2
    assert rank([(1<<d)-1]+[sum(((i*a//p)%2)<<(i-1) for i in range(1,d+1))
                              for a in range(1,p,2)])==d
    f=next(j for j in range(1,d+1) if pow(2,j,p) in (1,p-1))
    good=[]
    checked=0
    for k in range(2,limit//p+2,2):
        for l in (k*p-1,k*p+1):
            if l>limit or not prime(l):continue
            T=traces(p,l)
            z=masks(l,T)
            if checked<4:assert z==direct(l,T)
            checked+=1
            if z==[(1<<2)|(1<<(l-2)),2,1<<(l-1)]:good.append(l)
    L=prod(good)
    # For |Q| <= 2^b and M=2^e, require M^(2k+2-d) >= 2H(4)|Q|^(k+1).
    def covers(b):
        k=d//2
        g=2*k+2-d
        e=(7*d+5+b*(k+1)+g-1)//g
        M=1<<e
        return L>(1<<b)*M*(M*M+(4<<b))
    b=0
    while covers(b+1):b+=1
    assert covers(b)
    print('p',p,'dyadic places',d//f,'tested',checked,'accepted',len(good),
          'product bits',L.bit_length(),'Q exponent',b,flush=True)

if __name__=='__main__':
    for p in (73,89,127,257):
        verify(p,250000)
    for p,l,P,Q,h in [(73,293,3,8,294),(89,179,1,8,20),
                      (127,509,1,8,510),(257,1543,1,8,193)]:
        assert (Q*(P*P-4*Q))%l and prime(l) and l%p in (1,p-1)
        x,y=0,1
        for i in range(1,h+1):
            x,y=y,(P*y-Q*x)%l
            assert (x==0)==(i==h)
        assert any(prime(r) and h%r==0 and 6*p%r for r in range(5,h+1))
        print('tower',p,l,P,Q,h)
