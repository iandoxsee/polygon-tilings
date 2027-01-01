"""Pure powers of two as ranks at the fixed sequence (56,15)."""
from check_antipodal import prime, rank, terms, ch, v2
from math import prod

def test():
    count=0
    for k,l in [(3,151),(5,25087),(6,127),(9,350719)]:
        d=2**k
        assert prime(l) and l%4==3 and rank(56,15,l)==d
        assert 15*769%l
        u=terms(56,15,4*d+2,l)
        for c in range(k):
            t=1<<max(c-1,0)
            D=d//t
            def sign(a):
                j=t*(a%(2*D))
                return ch(u[j] if c==0 else 2*u[j+1]-56*u[j],l)
            for a in range(1,2*D,2):
                assert sign(a+D)==-sign(a)!=0
                assert sign(-a)*sign(a)==sign(-1)*sign(1)
                if a%4==1 and a!=1:
                    assert v2(a-1)==v2(a*a-1)-1
                count+=1
            if D>=8:
                # Apply all equal-weight shifts from each starting point.
                v=[sign(a) for a in range(1,2*D,2)]
                for i in range(D//4):
                    v=[v[j]*v[(5*j+2)%D] for j in range(D)]
                assert set(v)=={-1}
        print("k, prime, exact rank, odd target:",k,l,d,d//4)
    print("Shift and inversion checks",count)


if __name__=='__main__':
    assert __debug__
    test()
