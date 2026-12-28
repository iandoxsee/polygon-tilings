"""Exact-arithmetic audit of the four parts. Python 3.10+, SymPy 1.14.
Run with assertions enabled. No floating point sums or root approximations.
"""
from collections import Counter
from itertools import product
from math import gcd, prod
from random import Random

from sympy import Matrix, Poly, Symbol, cyclotomic_poly, eye, jacobi_symbol, zeros
from sympy.matrices.normalforms import hermite_normal_form

if not __debug__:
    raise RuntimeError("Assertions are required")
counts = Counter()
X = Symbol("X")
rng = Random(495731)


def signature(H):
    # All eigenvalues are real and nonzero. Descartes gives equality.
    coeff = [c for c in H.charpoly().all_coeffs() if c]
    return 2 * sum(int(a)*int(b) < 0 for a,b in zip(coeff,coeff[1:])) - H.rows


def gauss_phase(H):
    # Return the RHS of (3) relative to the normalized 1D sum at |det H|.
    n = H.rows
    D = abs(int(H.det()))
    assert D % 2 and H == H.T
    a, b = 0, 0
    entries = [list(map(int, row)) for row in H.tolist()]
    for y in product(range(2), repeat=n):
        j = sum(entries[r][s] for r in range(n) if y[r] for s in range(n) if y[s])
        da, db = [(1,0),(0,-1),(-1,0),(0,1)][j % 4]
        a, b = a+da, b+db
    for _ in range(n):
        a, b = a-b, a+b
    for _ in range(((signature(H)-n)//2 - ((D-1)//2)%2) % 4):
        a, b = -b, a
    assert b == 0 and abs(a) == 2**n
    return a // 2**n


def lattice(H):
    # Reconstruct the LHS as a polynomial in a primitive D-th root.
    # Compare modulo Phi_D, so even the choice of sign is checked exactly.
    D = abs(int(H.det()))
    det = int(H.det())
    assert D % 2 and D <= 301
    diag = [int(d) for d in hermite_normal_form(H).diagonal()]
    assert prod(diag) == D
    counts["noncyclic discriminant groups"] += gcd(*map(int,H.adjugate())) != 1
    counts["even forms"] += all(d % 2 == 0 for d in H.diagonal())
    cnt = Counter()
    adj = H.adjugate()
    for v in product(*(range(d) for d in diag)):
        z = Matrix(v)
        j = int((z.T*adj*z)[0]) * (1 if det > 0 else -1)
        cnt[j % D] += 1
    s = gauss_phase(H)
    for k in range(D):
        cnt[k*k % D] -= s
    poly = Poly.from_dict({(k,):v for k,v in cnt.items()}, X, domain="ZZ")
    assert poly.rem(Poly(cyclotomic_poly(D,X),X,domain="ZZ" )).is_zero, (H,D,s)
    counts["independent lattice sums"] += 1


def lucas(P,C,n):
    a,b = 0,1
    for _ in range(n):
        a,b = b,P*b+C*a
    return a, 2*b-P*a


def last(P,C,n):
    # Divide by all earlier divisor factors, independently of the norm.
    factors = {}
    for k in range(2,n+1):
        if n % k == 0:
            divisor_product = prod(y for d,y in factors.items() if k % d == 0)
            q,r = divmod(lucas(P,C,k)[0],divisor_product)
            assert r == 0 and q > 0
            factors[k] = q
    return factors[n]


def ring(m):
    # Recover the monic real polynomial by triangular substitution.
    Q = Poly(cyclotomic_poly(m,X),X)
    k = Q.degree()//2
    f = [0]*(k+1)
    for j in range(k,-1,-1):
        f[j] = Q.nth(k+j)
        Q -= Poly(f[j]*X**(k-j)*(X**2+1)**j,X)
    assert Q.is_zero and f[-1] == 1
    T = zeros(k)
    for i in range(1,k):
        T[i,i-1] = 1
    T[:,-1] = Matrix([-c for c in f[:-1]])
    powers = [eye(k)]
    for _ in range(2*k):
        powers.append(powers[-1]*T)
    W = Matrix(k,k,lambda i,j:powers[i+j][-1,0])
    assert abs(W.det()) == 1 and W*T == T.T*W
    V = [2*eye(k),T]
    for _ in range(m):
        V.append(T*V[-1]-V[-2])
    assert V[m:m+2] == V[:2]
    return T,W,V

def case(m,T,W,V,P,C,a,x,u):
    n = m*2**a
    k = T.rows
    I = eye(k)
    r = 2**max(0,a-1)
    b = lucas(P,C,2*r)[1]
    v = C if not a else (-C)**r
    A = last(P,C,n)
    B = b*I+v*T
    both = v % 4 == 3
    H = -I-T if both else T-I
    assert B.det() == A and A % 2 and gcd(v,A) == 1
    assert all(z % 4 == 0 for z in B-H)
    assert abs((T-I).det()) == 1 and (-I-V[2]) == (T-I)*(-I-T)
    assert abs(H.det()) % 2
    t = (-b*pow(v,-1,A)) % A
    assert gcd(A,*map(int,B.adjugate())) == 1
    E = lambda y: (1 if u>0 else -1)*(I+sum(
        (V[(y*j)%m] for j in range(1,abs(u)//2+1)), zeros(k)))
    U = E(x)
    F = U*E(x*((m+1)//2)) if both else U
    assert abs(F.det()) == 1
    def ev(M,z):
        return int(sum(M[i,0]*z**i for i in range(k)))
    f = ev(F,t)
    assert all(z.is_integer for z in B.inv()*(F-f*I))
    real = sum(j*x*u//m + j*x//m for j in range(m)
               if m<6*j and 2*j<m and gcd(m,j)==1)
    bit = (-1)**(real % 2)
    assert jacobi_symbol(f,A) == bit
    # Check both local ratios and their signature comparison separately.
    for R,c in [(B,f),(H,ev(F,-1 if both else 1))]:
        D = abs(int(R.det()))
        assert gauss_phase(W*R*F)*gauss_phase(W*R) == jacobi_symbol(c,D)
        if R == H:
            assert jacobi_symbol(c,D) == 1
            if both:
                assert (c-ev(U,-1)**2) % D == 0
        if D <= 101 and k<=4 and counts["small trace forms"] < 48:
            lattice(W*R)
            lattice(W*R*F)
            counts["small trace forms"] += 2
    change = signature(W*B*F)-signature(W*B)-signature(W*H*F)+signature(W*H)
    assert change % 8 == (0 if bit == 1 else 4)
    counts["Lucas comparisons"] += 1
    counts["conjugate needed in formula"] += both
    counts["wrong if conjugate deleted"] += int(both and jacobi_symbol(ev(U,t),A)!=bit)
    counts["nontrivial reference quotient"] += abs(int(H.det())) != 1
    counts["nonunit argument"] += gcd(x,m)!=1


def independent(m,T,W,V,b,v,x,u):
    # The extension includes b=1 mod 4, where the single-factor
    # comparison uses the complementary set of real places.
    assert b > 2*abs(v) and gcd(b,v)==1 and b%2 and v%2
    I = eye(T.rows)
    B = b*I+v*T
    A = int(B.det())
    both = (b-v)%4 == 0
    H = (-I-T if both else T-I)*(1 if b%4 == 3 else -1)
    assert all(i%4 == 0 for i in B-H)
    assert A>0 and A%2 and gcd(A,v)==1
    t = (-b*pow(v,-1,A)) % A
    E = lambda y: (1 if u>0 else -1)*(I+sum(
        (V[(y*j)%m] for j in range(1,abs(u)//2+1)), zeros(T.rows)))
    F = E(x)*E(x*((m+1)//2)) if both else E(x)
    f = sum(F[j,0]*t**j for j in range(T.rows))
    complement = not both and b%4 == 1
    places = [j for j in range(1,m) if 2*j<m and gcd(j,m)==1
              and ((6*j>m) != complement)]
    bit = (-1)**(sum(j*x*u//m + j*x//m for j in places)%2)
    assert jacobi_symbol(f,A) == bit == gauss_phase(W*B*F)*gauss_phase(W*B)
    assert gauss_phase(W*H*F) == gauss_phase(W*H)
    counts["general linear forms"] += 1
    counts["complementary interval"] += complement


def worked_example():
    T,W,V = ring(15)
    I = eye(4)
    B,H = 3*I-T,-I-T
    E = lambda x:I+sum((V[(x*j)%15] for j in range(1,7)),zeros(4))
    U,Z = E(3),E(24)
    F = U*Z
    assert (B.det(), H.det()) == (31,-5)
    for R, residues in [(B,[19,13,30]),(H,[3,3,4])]:
        for G,c in zip([U,Z,F],residues):
            assert all(s.is_integer for s in R.inv()*(G-c*I))
    assert [signature(W*G) for G in [B*F,B,H*F,H]] == [0,0,2,-2]
    assert jacobi_symbol(19,31) == 1 and jacobi_symbol(30,31) == -1
    assert sum(j*h//15 for h in [3,39] for j in [4,7]) == 29
    print("Worked example at Fibonacci index 30 passed")


if __name__ == "__main__":
    worked_example()
    for H in [Matrix([[0,3],[3,0]]), Matrix.diag(-9,3), Matrix.diag(3,3,3),
              Matrix([[2,1],[1,2]]), Matrix.diag(-1), Matrix.diag(1)]:
        lattice(H)
    for k in range(1,6):
        done = 0
        while done < 30:
            H = Matrix(k,k,lambda i,j:rng.randint(-3,3))
            H = H+H.T
            for j in range(k):
                H[j,j] += rng.randint(0,1)
            if H.det() % 2 and abs(H.det()) <= 301:
                lattice(H)
                done += 1
    for m in [5,7,9,11,13,15,17,19,21,25,27]:
        T,W,V = ring(m)
        for P,C in [(1,1),(1,3),(3,-1),(5,-3)]:
            for a in [0,1,2]:
                for x,u in [(1, -1), (-3, 2*m+1), (5, m+2), (1, m-2), (3, -m-2)]:
                    if x % m:
                        case(m,T,W,V,P,C,a,x,u)
        for b,v in [(5,1),(5,-1),(7,3),(7,-3),(13,5),(13,-5),(15,7),(15,-7)]:
            for x,u in [(1,m+2),(-3,2*m+1),(1,-1),(3,-m-2)]:
                independent(m,T,W,V,b,v,x,u)
    assert counts["wrong if conjugate deleted"] and counts["nontrivial reference quotient"]
    for key in sorted(counts):
        print(key, counts[key])
