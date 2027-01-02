"""Rational arithmetic audit of the degree-30 bounds. Requires audit39.py."""
from math import gcd, lcm
from fractions import Fraction as F
from audit39 import ln


def phi(n):
    return sum(gcd(i,n)==1 for i in range(n))


def main():
    R,Y=F(2738,285),F(18,19)
    b=F(19,10)
    a=F(3,16)/b
    assert R==1/a-1/b and Y==2-2/b
    assert b/a > 19 and ln(F(62,10))[0] > F('1.8') and ln(11)[0]-ln(10)[1] < F('.1')
    assert sum(F(1,i) for i in range(1,11))-ln(11)[1] > F('.5')
    assert F(19,36)*F('.6')+F(3,36) <= F('.4') and F(3,2)*ln(2)[0] > F('1.02')
    assert ln(b/a)[1] < 3
    assert F(3,2)+ln(1125)[1]/2 < F('5.02')
    assert F(4) + 2*F('.249')*Y*2+(F('.249')*Y)**2 < 5
    assert R/Y< F('10.15') and R/Y/15<F('.6761')
    assert (1-F('.6761'))*14/15 > F('.302')
    for d,K,A in [(1,110,'10.269'), (3,143,'13.564'), (5,159,'15.097'), (15,192,'18.393')]:
        r=30*d
        assert ln(4*r*r*phi(r))[1] < F(A)
        assert R*F(A) < Y*K
        assert all(phi(lcm(30,t))>16 or 60%t==0 for t in range(1,r+1) if r%t==0)
    # A squarefree m contributes no higher powers of 2,3,5 to the conductor.
    for m in [1,2,3,5,6,10,15,30]:
        for d in [1,3,5,15]:
            assert gcd(lcm(30,m),30*d)==30
    print("Degree 30 rotation, band, fourth-power bonus and branch constants passed.")


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Use without -O")
    main()
