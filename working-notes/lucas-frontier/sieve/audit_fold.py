"""Check the separating multipliers directly, independent of the rounding proof."""
from math import gcd, isqrt


def W(n,j):
    return min(j%n,(-j)%n)&1


def check(q,H,l,V,inside=False):
    d=q*H
    n=q*d
    assert V>0 and V<d and l%2==V%2 and gcd(V,d)==1
    positions=[j for j in range((l*d-V)//2, (l*d+V)//2+1) if gcd(j,n)==1]
    def row(u):
        return sum(W(n,2*u*j) for j in positions)%2

    if not inside:
        assert q*V*V<=(q-2)*d
        r=1 if V<=2 else max(i for i in range(1,q,2) if i*(V-1)<=q*(V-2))
        start=r*d//(2*V)
        u=next(j for j in range(start+1,start+q+1) if j*l%q==(q-r)//2)
        assert row(u)==1
    else:
        X=[x for x in range(1,min(isqrt(H),V)+1)
           if gcd(x,d)==1 and x%2==V%2 and x*(x+2)<=H and V*(H+2*x)<(2*q-1)*x*H]
        if not X:return False
        x=max(X)
        start=d//(2*x)
        u=next(j for j in range(start+1,start+q+1) if j*l%q==(q-1)//2)
        assert row(u-q)!=row(u)
    return True


if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required")
    totals=[0,0]
    for q in (5,7,11,13,17,19,23,29,31):
        for H in (3,9,27,81,3*q,3*q*q):
            for l in range(1,q):
                for V in range(2-l%2,isqrt((q-2)*H)+1,2):
                    if gcd(V,q*H)==1:
                        totals[0]+=check(q,H,l,V)
                for V in range(2-l%2,min(q*H,2*q*isqrt(H)),2):
                    if gcd(V,q*H)==1:
                        totals[1]+=check(q,H,l,V,True)
    for V in range(115,1210):
        if gcd(V,67*201)==1:
            assert check(67,201,2-V%2,V,True)
    print('Reflected gaps tested for outer and interior pairs', totals)
