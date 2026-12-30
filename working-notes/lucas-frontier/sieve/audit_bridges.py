"""Check the auxiliary primes of twelve.md independently with character bitsets."""
from math import gcd, isqrt


def audit(n,t,l,rad):
    assert not any(l%i==0 for i in range(2,isqrt(l)+1))
    assert (l-1)%n==0
    if rad:
        p,q,a,b=rad
        assert n%(p*q)==0 and (l-1)%(8*n)==0 and a*a-p*b*b==q
        roots=[x for x in range(1,l) if x*x%l==p]
        assert len(roots)==2
        assert all(pow(a+b*x,(l-1)//2,l)==l-1 for x in roots)

    powers=[0]*n
    for h in range(2,l):
        u=pow(h,(l-1)//n,l)
        if len({pow(u,j,l) for j in range(n)})==n:break
    else:
        raise AssertionError(n)
    traces={i:(pow(u,i,l)+pow(u,-i,l))%l for i in range(1,n) if gcd(i,n)==1}
    # Bit z of rotate(e) means z-e is a nonzero square.
    mask=(1<<l)-1
    squares=sum(1<<(i*i%l) for i in range(1,(l+1)//2))
    assert squares.bit_count()==(l-1)//2
    for c in (0,1,-1):
        def character(e):
            pos=((squares<<e)|(squares>>(l-e)))&mask
            neg=mask^pos^(1<<e)
            a=pow((1+c*e)%l,(l-1)//2,l)
            assert a
            if a==l-1:return neg,pos|(1<<l)
            return pos|(1<<l),neg

        hits=(1<<(l+1))-1
        allpos=allneg=hits
        for i,e in traces.items():
            pos,neg=character(e)
            allpos &= pos
            allneg &= neg
            for j in range(1,n):
                if i*pow(t,j,n)%n==i:break
                P,N=character(traces[i*pow(t,j,n)%n])
                hits &= ~((P&neg)|(N&pos))
        expect=(1<<2)|(1<<(l-2))|(1<<l) if c==0 else 1<<(-c%l)
        assert hits==expect==allpos|allneg
    print(n,l,'all three twists passed')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    for args in [(145,16,5801,(5,29,7,2)),(183,34,367,None),
                 (205,16,13121,(5,41,11,4)),(221,35,15913,(13,17,15,4)),
                 (435,16,13921,(5,29,7,2)),(445,16,7121,(5,89,13,4))]:
        audit(*args)
