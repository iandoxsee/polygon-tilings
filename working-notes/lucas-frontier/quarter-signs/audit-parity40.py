"""Rational bounds and exact Lucas tests for the hypotheses of parity40.md."""
from math import gcd, isqrt, exp
from fractions import Fraction as F
from audit39 import ln


def constants():
    two, two_hi = ln(2)
    # K_+(9/4). Gamma_0 = gamma + log(2 pi).
    q, ell = F(4,9), F(5,9)
    def xlog(x):
        if x < 1:
            a,b=ln(1/x)
            return -x*b,-x*a
        a,b=ln(x)
        return x*a,x*b
    D = xlog(F(2))[1] - 2*xlog(1+q)[0] + xlog(2*q)[1]
    K = -(F('.5772') + ln(F('6.28318'))[0]) + (
        -xlog(q)[0]-xlog(ell)[0] + D/2 + 2*two_hi*(F(1,2)-q))/ell
    assert K < F('-.84')
    assert F(9,4)*F(935,1065) > F('1.415')
    assert F('1.415')**2>2
    assert F('1.4968')**2 <= F(9,4)*F('.935')*F('1.065')
    assert 2*F('.84089')**4 < 1
    assert (F('1.4968')*(1+F('.84089'))-2)/F('1.25')>F('.604')
    # 2 h(mark)-H/4 <= log(sqrt(2)*(sqrt(1+sqrt(2))+1/sqrt(1+sqrt(2))))
    assert ln(4+4*F('1.415'))[1]/2 < F('1.14')
    assert 6*two_hi + F('1.5')*two_hi + F('.3') < F('5.6')
    assert 7*two_hi + F('.3') < F('5.2')
    assert F('.052')*31 > F('1.5')
    # Real-root C12. log(e/4) <= log(24).
    assert F('1.732')**2 < 3
    assert 7/(2*F('1.732')-2) < F('4.8')
    assert F('4.8')*(F('2.5')*two_hi+ln(24)[1]+ln(12)[1]+
                          ln(8)[1]+ln(12)[1]-4*F('.962')) < 40
    print('Degree 8 and 12 inequalities verified.')


def term(P,Q,n):
    # Return U_n via the binary ladder on (U_j,U_{j+1}).
    u,v=0,1
    for bit in bin(n)[2:]:
        a=u*(2*v-P*u)
        b=v*v-Q*u*u
        u,v=(a,b) if bit=='0' else (b,P*b-Q*a)
    return u


def check():
    for P in range(1,10):
        for Q in range(-10,11):
            a,b=0,1
            for n in range(201):
                assert term(P,Q,n)==a
                a,b=b,P*b-Q*a
    counts=[0,0]
    for p in range(31,800):
        if any(p%j==0 for j in range(2,isqrt(p)+1)):continue
        for real in (0,1):
            if real and p<83 or not real and (p<61 or p>=352):continue
            H=((41+ln(p)[1])/(F('.2')*p-F('5.8')) if real else
               F('5.6')/(F('.052')*p-F('1.5')))
            if H<F(1,3):continue
            A=int(exp(float(H)))+1
            assert ln(A)[0]>H
            count=0
            for P in range(1,2*A):
                # Both roots have modulus < A exactly when |Q| < A^2
                # and Q > P*A - A^2 (P>0). Keep either sign of Q.
                lo=max(1-A*A,P*A-A*A+1)
                hi=A*A-1
                if real: hi=min(hi,(P*P-1)//4)
                else: lo=max(lo,P*P//4+1)
                for Q in range(lo,hi+1):
                    if not Q or P*P==Q or gcd(P,Q)!=1:continue
                    U=abs(term(P,Q,p))
                    assert U>0
                    clean=U//gcd(p,U)
                    assert isqrt(clean)**2!=clean,(P,Q,p)
                    count+=1
            counts[real]+=count
            if count: print('real' if real else 'complex',p,A,count)
    print('Prime-index tests of the reduced pair:',counts,'(complex, real).')
    print('No square primitive parts in the tested boxes.')


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    constants()
    check()
