"""Dyadic class obstruction for block ratios. Ian Doxsee used Astra 6.3 extensively."""
from sympy import n_order, isprime
from audit_annihilator import gcd2, rem, period


def row(q):
    d=(q-1)//2
    f=int(n_order(2,q))
    if f%2==0:
        f//=2
    t=f&-f
    h=d//f
    a=next(i for i in range(3,q,2) if n_order(i,q)==2*d)
    signs=0
    i=1
    for j in range(d):
        r=min(i,q-i)
        signs |= ((a*r//q)%2) << ((-j)%d)
        i=i*a%q
    target=sum(1<<(j*t) for j in range(h))
    return h,t,a,signs,target,gcd2(signs,1+(1<<d)).bit_length()-1


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    data=[(109,3,11,0,1,12,4),(277,3,5,4,6,0,0),
          (3061,15,13,4,1,238826407,72700245),(3301,5,17,4,5,248,0),
          (5101,3,11,4,1,5,4),(5197,3,7,4,6,0,0),
          (6037,3,5,2,3,9,0),(6301,3,17,6,7,15,1)]
    for q,h,a,k,b,v,w in data:
        assert isprime(q)
        h1,t,a1,S,L,k1=row(q)
        S2=sum(((S>>j)&1)<<(2*j) for j in range(S.bit_length()))
        vals=h1,t,a1,k1,period(q),rem(S,L),rem(S2,L)
        assert vals==(h,2,a,k,b,v,w)
        print(q,*vals)
