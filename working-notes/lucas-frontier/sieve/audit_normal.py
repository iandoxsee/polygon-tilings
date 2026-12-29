"""Independent Taylor recursion, determinant valuations, exact contact and adjacency."""
from math import factorial
from sympy import Rational, Matrix, cyclotomic_poly, symbols, mobius
X = symbols('X')

def val(n):
    t = abs(int(n))
    assert t
    return (t & -t).bit_length()-1

def series(poly, L):
    f = [Rational(1)]
    for i in range(1,L+1):
        f.append((Rational(poly.coeff(X,i))-sum(f[j]*f[i-j] for j in range(1,i)))/2)
        assert (4**i*f[-1]).q == 1
    return lambda j: f[j] if j>=0 else Rational(0)

def det(f,s,k):
    t = Matrix([[f(s+i-j) for j in range(k)] for i in range(k)]).det(method='domain-ge')
    assert val(t.p)-val(t.q)==-k*s-sum(val(factorial(s+i)//factorial(i)) for i in range(k))

def pair(f,a,b):
    S=a+b
    M=Matrix([[f(i-j) for j in range(1,b+1)] for i in range(a+1,S+1)])
    B=[Rational(1)]+(list(M.inv()*Matrix([-f(i) for i in range(a+1,S+1)])) if b else [])
    B=[v*M.det(method='domain-ge') for v in B]
    C=[sum(B[j]*f(i-j) for j in range(b+1)) for i in range(S+2)]
    A=C[:a+1]
    assert not any(C[a+1:S+1]) and C[S+1] and B[0]
    assert all((x*4**(a*b+S)).q==1 for x in A+B)
    return A,B

def conv(A,B,i):
    return sum(x*B[i-j] for j,x in enumerate(A) if 0<=i-j<len(B))

polys=[cyclotomic_poly(n,X) for n in range(3,40) if mobius(n)]
polys += [1+c*X+i*X**2+3*X**3-X**7 for c in [-5,-1,1,3] for i in [-2,0,5]]
count = 0
for F in polys:
    f=series(F,22)
    for k in range(1,9):
        for s in range(10):
            det(f,s,k)
            count+=1
    for a,b in [(1,1),(2,5),(5,2),(7,7),(11,8)]:
        A,B=pair(f,a,b)
        L,D=pair(f,a-1,b-1)
        R=[conv(A,D,i)-conv(L,B,i) for i in range(a+b)]
        assert R[-1] and not any(R[:-1])
assert series(1+X**2,2)(1)==0
print(count,'valuations and',len(polys)*5,'adjacent pairs passed')
