"""Jacobi checks in the doubled-exponent proof. Python 3.10+ and Sympy."""
from math import gcd
from sympy import (jacobi_symbol, cyclotomic_poly, Poly, symbols,
                   divisors, mobius, isprime, totient)


def sign(v):
    assert v
    return 1 if v > 0 else -1


def check(h,P,Q,e):
    m = h // 3
    D = next(i for i in range(1,100,2) if i%3 and isprime(2*h*i+e))
    k = D*h
    j = k+e
    q = 2*k+e
    V,U = [2,P], [0,1]
    for i in range(2*max(j,k)):
        for f in V,U:
            f.append(P*f[-1]-Q*f[-2])

    def A(t):
        num,den = 1,1
        for d in divisors(t):
            if mobius(t//d)>0:
                num *= U[d]
            elif mobius(t//d)<0:
                den *= U[d]
        assert num%den == 0
        return num//den

    A1,A2 = A(h), A(2*h)
    T = A1*A2
    assert T%8 == 5
    for d in (h,m,j,k,D*m):
        v = V[2*d]
        g = abs(v)
        assert v%4 == 1 and gcd(v,T*Q) == 1
        expect = (-sign(A2) if d in (h,k) else
                  sign(A1) if d in (m,D*m) else
                  sign(A2)*(-1 if T<0 and V[2]<0 else 1))
        assert jacobi_symbol(v,abs(T)) == expect
        assert jacobi_symbol(T,g) == expect*(-1 if T<0 and v<0 else 1)
        for H in (h,2*h):
            f = Poly(cyclotomic_poly(H,symbols('x'))).all_coeffs()
            u = int(totient(H))//2
            # Evaluate A_H(alpha^q,beta^q) directly in symmetric pairs.
            def power(i):
                if i==0:
                    return 2,P
                if i==1:
                    return P,P*P-2*Q
                # V_{2i}=V_i^2-2Q^i, V_{2i+1}=V_i V_{i+1}-PQ^i.
                t = i//2
                a,b = power(t)
                x = (a*a-2*pow(Q,t,g))%g
                y = (a*b-P*pow(Q,t,g))%g
                z = (b*b-2*pow(Q,t+1,g))%g
                return (y,z) if i%2 else (x,y)
            num = int(f[u])*pow(Q,u*q,g)
            for l in range(1,u+1):
                num += int(f[u-l])*pow(Q,(u-l)*q,g)*power(2*l*q)[0]
            an = num*pow(A(H),-1,g)%g
            assert jacobi_symbol(an,g) == jacobi_symbol(T,g)


def check_return():
    # Test (3) separately, on lifts that really make q return at H.
    # Impose the predicted character of Z_1 but no square condition on A_n.
    hits = {}
    auxiliary = set()
    for h in (15,21,33,39,51,57,69,105):
        for D in (1,5,7,11,13):
            for e in (1,-1):
                k = D*h
                j,q = k+e,2*k+e
                if not isprime(q) or (e == 1 and q%8 != 3):
                    continue
                delta = int(jacobi_symbol(2,q))
                for c in range(1,q):
                    # P = 1. First index of q by the integer recurrence.
                    x,y = 0,1
                    for i in range(1,2*h+1):
                        if y == 0:
                            break
                        x,y = y,(y-c*x)%q
                    if y or i not in [h,2*h]:
                        continue
                    b = int(i==2*h)
                    if jacobi_symbol(c,q) != (-1)**b:
                        continue
                    Q = next(v for v in range(2,4*q,4) if v%q == c)
                    if jacobi_symbol(1-2*Q,q) != e:
                        continue
                    V = [2,1]
                    for _ in range(2*max(k,j)):
                        V.append(V[-1]-Q*V[-2])
                    def C(d):
                        return (-1)**(b*d)*sign(V[2*d])
                    ds = (h,h//3,j)
                    expect = (-1,-1,1) if e == 1 else (delta*C(h),C(h//3),C(j)*C(1))
                    assert tuple(jacobi_symbol(e*q,abs(V[2*d])) for d in ds) == expect
                    U = [0,1]
                    for _ in range(2*max(k,j)):
                        U.append(U[-1]-Q*U[-2])
                    m = h//3
                    for r in divisors(D):
                        small = U[2*r*m]//U[2*m]
                        large = U[2*r*h]//U[2*h]
                        W = U if b else V
                        cos = W[r*h]//W[r*m]
                        assert small%4 == large%4 == cos%4 == 1
                        assert small%q == ((1 if r%3 == 1 else -1)*pow(Q,m*(r-1),q))%q
                        assert large%q == r*pow(Q,h*(r-1),q)%q
                        assert cos%q == (2*(-1 if b==0 else 1)*pow(Q,r*m,q))%q
                        if q%8 == 1:
                            assert jacobi_symbol(small,q) == 1
                            assert jacobi_symbol(cos,q) == (-1)**b
                            if r%3 == 2:
                                auxiliary.add((q,Q,b,r))
                    key = q%8,b
                    hits[key] = hits.get(key,0) + 1
                    if hits[key] >= 12:
                        break
    print('Return tests grouped by (q mod 8, b)',hits)
    assert len(hits) == 6
    print('Auxiliary tests with q=1 mod 8, r=2 mod 3:',len(auxiliary))
    assert auxiliary


if __name__ == '__main__':
    cases = 0
    for h in [15,21,33,39,51,57,69,105]:
        for P,Q in [(1,2),(1,6),(3,10),(5,14),(7,18),(11,34),(3,22)]:
            for e in (-1,1):
                check(h,P,Q,e)
                cases += 1
    print(cases,'parameter sets, 5 exponents, both parities')
    check_return()


def residual_angle():
    # A model of just the surviving sign requirements. It is not a Lucas example.
    h,q,num,den = 31209,62417,22,61
    assert isprime(q) and q == 2*h-1 and q%8 == 1 and gcd(h*q,den) == 1
    m,j = h//3,h-1
    def sine(i):
        return (-1)**(i*num//den)
    def cosine(i):
        return (-1)**((2*i*num+den)//(2*den))
    def C(i):
        return cosine(2*i)
    from math import prod
    L = prod(sine(i) for i in divisors(h))
    M = prod(cosine(i) for i in divisors(h))
    assert L == M == C(m) == C(j)*C(1) == 1
    assert C(h) == -1 and cosine(h)*cosine(m) == 1 and sine(h)*cosine(m) == -1
    assert prod(sine(i) for i in divisors(h*q)) == -1
    assert 0 < 2*(j*num%den) < den < 2*(j*num%den + num)
    assert (h*num//den)%3 == 2
    print('Residual angle passes selected sign tests:',h,q,num,den)


if __name__ == '__main__':
    residual_angle()
