"""Orthogonal checks of composite.md and joint.md. Python 3.10+, standard library."""
from math import gcd, prod, isqrt
from itertools import combinations


def factors(n):
    ans = []
    t = 2
    while t*t <= n:
        if n % t == 0:
            ans.append(t)
            while n%t == 0:
                n //= t
        t += 1
    return ans + ([n] if n>1 else [])


def lucas(P,Q,n):
    # Fast doubling of the first-kind sequence.
    x,y = 0,1
    for digit in f"{n:b}":
        a,b = x*(2*y-P*x), y*y-Q*x*x
        x,y = (a,b) if digit == "0" else (b,P*b-Q*a)
    return x


def witness(P,Q,n):
    # Homogeneous cyclotomic factor using Mobius inversion.
    fs = factors(n)
    num,den = 1,1
    for i in range(len(fs)+1):
        vals = prod(lucas(P,Q,n//prod(J)) for J in combinations(fs,i))
        if i%2:
            den *= vals
        else:
            num *= vals
    a, rem = divmod(num,den)
    assert a > 0 and rem == 0
    while (g := gcd(a,n*(P*P-4*Q))) > 1:
        a //= g
    assert isqrt(a)**2 != a, (P,Q,n)
    return a.bit_length()


def joint(m,D):
    # Compare exact signs upstairs with simultaneous differences downstairs.
    S = [r for r in factors(D) if m%r]
    L = m*prod(S)
    assert len(S)>=2 and D%4==1 and D==prod(factors(D))
    def neg(t):
        return sum(pow(t,(r-1)//2,r)!=1 for r in factors(D))%2
    J = [j for j in range(1,L//2+1) if gcd(j,L)==1]
    at = [(j,neg(j),int(m<4*(j%m)<3*m)) for j in J]
    R = [j for j in range(1,m//2+1) if gcd(j,m)==1 and 4*j>m]
    X = [next(x for x in range(i,2*L,m) if x%2 and gcd(x,L//m)==1)
         for i in range(m)]
    U = [next(u for u in range(i,2*L,m) if u%2 and gcd(u,L)==1 and not neg(u))
         for i in range(1,m) if gcd(i,m)==1]
    q = max(factors(m))
    old = (q-1)%(m//q)==0 or (q+1)%(m//q)==0
    def sines(x,u):
        ans = char = upper = 0
        for j,c,b in at:
            v = (j*x*u%(2*L)>L) != (j*x%(2*L)>L)
            ans ^= v
            char ^= c & v
            upper ^= b & v
        assert ans == char == 0
        return upper
    ones = 0
    for u in U:
        T = [sum(j*x*u//m-j*x//m for j in R)%2 for x in range(m)]
        for r in S:
            z = pow(r,-1,m)
            T = [T[x]^T[x*z%m] for x in range(m)]
        for x in X:
            assert sines(x,u) == T[x%m]
            if old:
                assert T[q*x%m]==0
            ones += T[x%m]
    return len(X)*len(U),ones


def cost(p,a):
    h = (p-1 & 1-p)//2
    c = 1
    while c < h and pow(a,(p-1)//(2*c),p)==1:
        c *= 2
    return c


if __name__ == "__main__":
    print("m D inputs disagreements")
    for m,D in [(5,21),(7,65),(7,165),(11,21),(15,77),(21,65),
                (21,385),(33,105),(35,209),(35,1189),(35,429),(39,105)]:
        pairs,ones = joint(m,D)
        print(m,D,pairs,ones)
        if ones:
            for scale in (1,3):
                Q = scale*scale*D
                P = (isqrt(4*Q)//4+1)*4
                while gcd(P,Q)>1:
                    P += 4
                for n in [m,m*min(factors(m)),m*max(factors(m))]:
                    witness(P,Q,n)
    print("index | bits in part coprime to index and discriminant")
    for j in range(5):
        for rs in combinations([3,5,7,11],j):
            n = 17*prod(rs)
            print(n,witness(72,1189,n))
    totals = [0,0,0]
    for p in range(17,300,8):
        if factors(p) != [p]:
            continue
        h = (p-1 & 1-p)//2
        z = cost(p,2)
        for d in range(1, 2800//p+1,2):
            fs = factors(d)
            if d != prod(fs) or p in fs:
                continue
            v = z+sum(cost(p,a) for a in fs)
            if v+1 >= h:
                continue
            for D in sorted({1,3,5,7,21,29,41,1189,p,d,p*d}):
                c = max([1,z if D%4==3 else 1] +
                        [cost(p,a) for a in factors(D) if a!=p])
                if v+c >= h:
                    continue
                Q = 9*D
                P = 4*(isqrt(4*Q)//4+1)
                while gcd(P,Q)>1:
                    P += 4
                n = p*d
                branch = 0 if D in [1,p] else 1 if D%4==1 and n%D==0 else 2
                for k in [n,n*min([p]+fs)]:
                    if k<=4000:
                        witness(P,Q,k)
                        totals[branch] += 1
    print("three field cases",totals)
