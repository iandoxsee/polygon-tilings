"""Verify the example in free-residues.md by exact arithmetic. Python 3."""
from math import gcd, isqrt


def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))


def bit(a,l):
    v = pow(a,(l-1)//2,l)
    assert v in (1,l-1)
    return int(v!=1)


def eligible(p):
    return (p%791==1 and p%19 in (7,11) and prime(p)
            and bit(p,457)==bit(p,120233)==0)


def verify():
    assert pow(7,2,19)==11 and pow(7,3,19)==1
    assert gcd(19*791*457*120233,30)==1
    for l,g,d,ws in [(457,42,1,("110","101","011")),
                     (120233,70231,791,("010","100","010"))]:
        assert prime(l) and l%8==1
        assert (2*g*g+3*g+2)%l==0
        assert pow(g,19*d,l)==1
        assert all(pow(g,19*d//p,l)!=1 for p in range(2,19*d+1)
                   if (19*d)%p==0 and prime(p))
        js = [1+d*((a-1)*pow(d,-1,19)%19) for a in (1,7,11)]
        print("test prime, powers",l,js)
        for k,w in enumerate(ws):
            ts = [pow(g,j,l) for j in js]
            assert w==''.join(str(bit([t-1,t+1,t*t+t+1][k],l)) for t in ts)
    out = {}
    for p in range(1,10000001,1582):
        if eligible(p):
            out.setdefault(p%30,p)
            if len(out)==8:
                break
    assert len(out)==8
    print("first primes by residue",sorted(out.items()))


if __name__=="__main__":
    verify()
