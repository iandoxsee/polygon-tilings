"""Direct checks of the unconditional inequality. Python 3 with SymPy."""
from math import gcd, log, sqrt, prod
from sympy import factorint, totient, divisors, divisor_count


def radical(x):
    return prod(factorint(abs(x)))


def test(p, q, limit):
    D = p*p-4*q
    A = (abs(p)+sqrt(D))/2 if D > 0 else sqrt(q)
    h = log(A)
    u, v = [0, 1], [2, p]
    first = set(factorint(abs(D)))
    simple = [0, 1]
    for j in range(2, limit+1):
        for w in [u, v]:
            w.append(p*w[-1]-q*w[-2])
        f = factorint(abs(u[j]))
        simple.append(prod(x for x, a in f.items() if a == 1 and x not in first))
        first.update(f)
        if j%2:
            continue
        m = j//2
        z = [v[m]**2, -D*u[m]**2, -4*q**m]
        assert sum(z) == 0 and u[m]*v[m] == u[j]
        g = gcd(*z)
        assert 4%g == 0
        a,b,c = sorted(abs(x)//g for x in z)
        assert a+b == c and gcd(a,b) == 1
        R = radical(a*b*c)
        ds = divisors(j)
        assert R*R <= 4*(q*D)**2*abs(u[j])*prod(simple[i] for i in ds)
        loss = sum(max(0, int(totient(d))*h-log(simple[d])) for d in ds)
        bound = 2*max(0, log(c)-log(R))+8*h+log(2048)+2*int(divisor_count(j*j))*log(2*j)
        assert loss <= bound+1e-8
        if (p,q,j)==(2,-1,30):
            assert (u[15],v[15],simple[30])==(195025,551614,1)
            print("Pell", [(d,simple[d]) for d in ds])
    return limit//2


if __name__ == "__main__":
    assert __debug__
    print("triples",sum(test(p,q,30) for p in range(1,7) for q in range(-7,8)
          if q and gcd(p,q)==1 and p*p not in (q,2*q,3*q,4*q)))
