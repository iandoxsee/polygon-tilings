"""Checks for trace-transfer.md. Python 3 with SymPy, assertions enabled."""
from math import gcd
import sympy as S
X = S.Symbol("X")


def trace_poly(h):
    # X^{-phi(h)/2} Phi_h(X) in the trace variable.
    F = S.Poly(S.cyclotomic_poly(h,X),X)
    d = F.degree()//2
    R, a, b = F.nth(d), S.Integer(2), X
    for i in range(1,d+1):
        R += F.nth(d+i)*b
        a,b = b,S.expand(X*b-a)
    return S.Poly(R,X)


def signature(h,P,Q,c,primes):
    R = trace_poly(h).diff()

    def D(m,t,l):
        a,b,u,v=2,t,0,1
        for _ in range(m):
            a,b,u,v=b,(t*b-a)%l,v,(t*v-u)%l
        return a,u

    def bit(l,t):
        x,w = D(c,t,l)
        a = int(R.eval(x)*w*R.eval(t)) % l
        assert a
        return int(pow(a,(l-1)//2,l)!=1)

    z = 1
    rows=[]
    while True:
        row = []
        for l in primes:
            t = (P*P*pow(Q,-1,l)-2)%l
            u = D(z,t,l)[0]
            row.append(bit(l,u))
        rows.append(tuple(row))
        z = z*c%h
        if z in (1,h-1):
            return rows


def check_examples():
    for h,P,Q in [(35,5,8),(75,2,5),(25,6,5)]:
        R = trace_poly(h)
        C = int(R.eval(S.Rational(P*P,Q)-2)*Q**R.degree())
        primes = [int(l) for l in S.factorint(abs(C)) if l>2 and h%l]
        print(h,P,Q,C,primes)
        good=total=0
        for c in range(1,h):
            if gcd(c,h)>1:
                continue
            rows=signature(h,P,Q,c,primes)
            if c==2:
                q = {35:37,75:677,25:127}[h]
                target=tuple(int(pow(q,(l-1)//2,l)!=1) for l in primes)
                assert S.isprime(q) and q%h==c and C%q and target not in rows
                print(" c=2 rows",rows,"missing",target)
            total += 2**len(primes)
            good += 2**len(primes)-len(set(rows))
        print(" certified",S.Rational(good,total))


def check_table():
    rows=[]
    for C in (1,3,5,7):
        x=C-2
        a,b=0,1
        values=[]
        for j in range(24):
            if gcd(j,24)==1:
                values.append(a)
            a,b=b,(x*b-a+(2 if (j+1)%3==0 else -1))%8
        assert (a,b)==(0,1)
        rows.append(values)
    print("mod 8", rows)


def check_integral():
    count=0
    for h in range(3,27):
        R=trace_poly(h)
        x=S.Poly(X,X)
        d,e=S.Poly(2,X),x
        for j in range(1,2*h+1):
            d,e=e,(x*e-d).rem(R*R)
            if gcd(j,h)>1:
                continue
            ratio=R.compose(d).rem(R*R).exquo(R)
            assert all(a%j==0 for a in ratio.all_coeffs())
            if j<h:
                if j==1:
                    T={}
                T[j]=S.Poly(ratio.as_expr()/j,X)
            else:
                assert ratio==T[j%h].mul_ground(j)
            count+=1
        for c,B in T.items():
            assert (B+T[h-c]).rem(R).is_zero
    print("Integral transfer polynomials",count)


if __name__ == "__main__":
    check_table()
    check_examples()
    check_integral()
