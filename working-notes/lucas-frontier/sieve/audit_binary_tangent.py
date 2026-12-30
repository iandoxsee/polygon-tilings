"""Compare the two-coset test to direct inversion in F2[X]/Phi_p."""
from math import isqrt
if not __debug__:
    raise SystemExit('Run without -O')

def divrem(x,y):
    q=0
    while x.bit_length()>=y.bit_length():
        t=x.bit_length()-y.bit_length()
        q ^= 1<<t
        x ^= y<<t
    return q,x

def mul(x,y):
    z=0
    while y:
        j=y&-y
        z^=x<<(j.bit_length()-1)
        y^=j
    return z

def inv(x,M):
    a,b=0,1
    y=M
    while x:
        q,r=divrem(y,x)
        y,x=x,r
        a,b=b,a^mul(q,b)
    assert y==1 and divrem(a,M)[1]==a
    return a

def check(p,t):
    M=(1<<p)-1
    f=lambda x:min(x%p,-x%p)
    H={f(pow(t,j,p)) for j in range(1,p)}
    assert len(H)%2==1
    w={j:inv((1<<j)|(1<<(p-j)),M) for j in range(1,p//2+1)}
    bits={}
    for j in range(1,p//2+1):
        C={f(i*j) for i in H}
        bits[j]=sum(f(k) in C for k in range(3,p,4))%2
    ok=[]
    for b in bits.keys()-H:
        test=all(bits[j]!=bits[f(b*j)] for j in bits)
        s=0
        for j in H:s^=w[j]^w[f(b*j)]
        assert (s==1)==test
        if test:ok.append(b)
    return ok

assert 5 in check(277,113) and 2 in check(349,64)
for p in range(13,300,2):
    if any(p%i==0 for i in range(3,isqrt(p)+1,2)):continue
    d=next(i for i in range(1,p) if pow(2,i,p)==1)
    if d%8==4:assert 2 in check(p,4)
print('Original sets and small doubling sets verified')
