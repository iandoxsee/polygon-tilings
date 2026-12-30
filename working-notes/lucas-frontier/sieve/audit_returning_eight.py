"""Independent checks for returning-eight.md. Python 3.10+, SymPy, assertions enabled."""
from math import gcd
from sympy import primerange, divisors, factorint

def trace(z, j, q):
    a, b = 2, z
    for bit in bin(j)[2:]:
        a, b = ((a*b-z)%q, (b*b-2)%q) if bit == "1" else ((a*a-2)%q, (a*b-z)%q)
    return a

def unit(z, r, q, H):
    a, b, y = 2, z, 1
    for _ in range((r%(2*H))//2):
        y += b
        a, b = b, (z*b-a)%q
    return y%q

def check(M,q,e):
    H, m = 8*M, M*q
    n, A = 8*m, 4*m-1
    l = next(i for i in (2,4) if (1+n*i)%3 == 0)
    r, u = (1+l*n)//3, (1+2*l*m)//3
    J = lambda b: sum(n//4 < d*pow(b,-1,n)%n < 3*n//4 for d in divisors(m))%2
    assert (J(r), J(r*A), J(A)) == (1,1,0)
    for j in range(1,2*m,2):
        if gcd(j,m)==1:
            assert r*j//n == u*j//(2*m)
            x = 4*m-j
            assert (A*r*x//n + A*x//n + r*j//n)%2==0
            assert (A*u*x//(2*m) + A*x//(2*m) + u*j//(2*m))%2==0
    count = 0
    for z in range(q):
        if trace(z,H,q)!=2 or any(trace(z,H//p,q)==2 for p in factorint(H)):
            continue
        count += 1
        g = trace(z,3,q)
        lower = unit(trace(g,4,q),u,q,H//4)
        for sign in (1,-1):
            upper = unit(sign*g,r,q,H)
            assert upper*pow(lower,-1,q)%q == (sign*z-1)*(z*z-3)%q
    assert count
    return count

if __name__ == "__main__":
    for M in (5,7,11,35):
        for e in (1,-1):
            q = next(q for q in primerange(5,100000)
                     if (q-e)%(16*M)==0 and (q+e)%3==0)
            print(M,q,e,check(M,q,e))
    for i in range(-2000,2001):
        s = i*(i*i-3000000)
        if s:
            assert ((i if s>0 else -i)-1000)*(i*i-3000000)>0
