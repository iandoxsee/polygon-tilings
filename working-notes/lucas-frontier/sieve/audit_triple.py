"""Test both triple quotients using integer Lucas terms, independent of Lean."""
from math import prod, gcd
from audit_realization import primes


def lucas(P,Q,h):
    U,V = [0,1],[2,P]
    for i in range(2,6*h+1):
        for W in [U,V]:
            W.append(P*W[-1]-Q*W[-2])
    X,r = divmod(V[3*h],V[h])
    Y,t = divmod(U[3*h],U[h])
    assert r == t == 0 and X*Y*U[2*h] == U[6*h]
    assert X == V[h]**2-3*Q**h and Y == V[h]**2-Q**h
    assert X < Y and X%4 == Y%4 == 1
    return X,Y


def first(q,c):
    x,y = 0,1
    for i in range(1,q+2):
        if y == 0:
            return i
        x,y = y,(y-c*x)%q
    raise AssertionError


def run():
    hits = [0,0]
    signs = set()
    for q in range(5,1001,12):
        if list(primes(q)) != [q]:
            continue
        for c in range(1,q):
            H = first(q,c)
            b = 1-H%2
            h = H >> b
            if h < 3 or h%2 == 0 or (q+1)%(6*h) or prod(primes(h)) != h:
                continue
            assert pow(c,q//2,q) == (1 if b == 0 else q-1)
            for P in [1,3,5]:
                if P == q:
                    continue
                Q = next(j for j in range(10,24*q,4) if j%q == c*P*P%q and gcd(P,j)==1)
                X,Y = lucas(P,Q,h)
                hits[b] += 1
                signs.add((b, X > 0, Y > 0))
                assert pow(X,q//2,q) == 1 and pow(Y,q//2,q) == q-1
                assert any(pow(abs(Z),q//2,q) != (1 if abs(Z)%4 == 1 else q-1)
                           for Z in [X,Y])
    print('Returning examples tested at b = 0, 1:',hits)
    print('Sign patterns (b, X positive, Y positive):',sorted(signs))
    assert all(hits) and len(signs) == 6


def angles():
    # Sample rational angles, in units of pi/den.
    # Test formula (2) from the adjacent and two quotient signs.
    total = 0
    for h in range(15,100,6):
        if prod(primes(h)) != h:
            continue
        for D in range(1,40,2):
            q = 2*h*D-1
            if list(primes(q)) != [q] or D%3 == 0:
                continue
            chi2 = 1 if q%8 == 1 else -1
            chi4 = 1 if D%4 == 1 else -1
            den = 4*D*h+2
            for z in range(1,den//2,2):
                if gcd(z,den) != 1:
                    continue
                def sine(t):
                    assert t*z%den
                    return (-1)**(t*z//den)
                def cosine(t):
                    assert (t*z+den//2)%den
                    return (-1)**((t*z+den//2)//den)
                if (q-1)*z%(2*den) >= den:
                    continue
                if (q+1)*z%(2*den) == den:
                    continue
                if ((q+1)*z%(2*den) > den) != (chi2 == 1):
                    continue
                if cosine(D*h) != cosine(h) or cosine(h)*cosine(h//3) != chi2:
                    continue
                for b in (0,1):
                    if sine((D*h)<<b)*sine(h<<b) != chi4:
                        continue
                    assert sine(h)*cosine(h//3) == -chi4
                    total += 1
    print('Angle and sign tests:',total)
    assert total > 0


if __name__ == '__main__':
    run()
    angles()
