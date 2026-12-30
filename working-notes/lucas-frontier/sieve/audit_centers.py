"""Independent trace checks in F2[z]/(1+z+...+z^(p-1)). Python 3.10+."""
from math import isqrt


def audit(p):
    cyclo=(1<<p)-1
    def normalize(a):
        # First reduce by z^p=1. Then drop the top term.
        a=(a&cyclo)^(a>>p)
        return a^cyclo if (a>>(p-1)) else a
    def mul(a,b):
        x=0
        while b:
            i=b.bit_length()-1
            x^=a<<i
            b^=1<<i
        return normalize(x)
    def inv(a):
        u,v,w,b=a,cyclo,1,0
        while u!=1:
            assert u
            if u<v:
                u,v,w,b=v,u,b,w
            k=u.bit_length()-v.bit_length()
            u^=v<<k
            w^=b<<k
        assert mul(w,a)==1
        return w
    def tr(a):
        assert all((a>>i^a>>(p-i))&1==0 for i in range(1,p//2+1))
        return (p//2*(a&1)+(a>>1).bit_count()//2)%2
    u=normalize(2^(1<<(p-1)))
    A=inv(1^u)
    D=A
    J=0
    found=False
    J=mul(mul(A,A),A)
    D=mul(A,A)
    for k in range(2,p.bit_length()+1):
        J^=mul(mul(D,D),D)
        D=mul(D,D)
        m=1<<k
        y=mul(mul(A,D)^J,A^D)
        if tr(y):
            assert 2*m+2<p
            found=True
            break
    assert found
    def poly(b):
        x=0
        for j in reversed(range(b.bit_length())):
            x=mul(x,u)^((b>>j)&1)
        return x
    plus=tr(mul(poly(0xf6),inv(poly(0x1510))))
    assert plus==int(min(p%144,-p%144) in (5,11,13,17,19,25,29,37,41,49,65,71))


if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    for p in range(13,1000,2):
        if all(p%j for j in range(3,isqrt(p)+1,2)):
            audit(p)
    print('Both trace tests agree through 997.')
