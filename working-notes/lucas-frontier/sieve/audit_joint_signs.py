"""Independent binary-polynomial checks for joint-signs.md. Python 3.9+."""
from math import gcd, prod
from functools import lru_cache

def cubic(primes, roots, weights, expected):
    D = prod(primes)
    logs = []
    for p, base in zip(primes, roots):
        table = {pow(base,i,p):i%3 for i in range(p-1)}
        assert len(table)==p-1
        logs.append(table)
        residues = {min(pow(2,i,p),p-pow(2,i,p)) for i in range(p-1)}
        assert len(residues)==(p-1)//2
    def f(x):
        return sum(w*t[x%p] for p,t,w in zip(primes,logs,weights))%3
    assert f(2)==f(-1)==0
    count = [0]*3
    for x in range(D//3+1,D//2+1):
        if gcd(x,D)==1:
            count[f(x)]+=1
    assert len({n%2 for n in count})>1 and count==expected
    print("D =",D,"sign counts",count)
    return f

# Binary polynomials encoded by their coefficient bits.
def divide(a,b):
    q = 0
    while a.bit_length()>=b.bit_length():
        d = a.bit_length()-b.bit_length()
        q ^= 1<<d
        a ^= b<<d
    return q,a

@lru_cache(None)
def cyclotomic(n):
    a = (1<<n)^1
    for d in range(1,n):
        if n%d==0:
            a,r = divide(a,cyclotomic(d))
            assert r==0
    return a

def inverse(a,M):
    u,v,b = 1,0,M
    while a:
        if a.bit_length()<b.bit_length():
            a,b,u,v = b,a,v,u
        d = a.bit_length()-b.bit_length()
        a ^= b<<d
        u ^= v<<d
    assert b==1
    return divide(v,M)[1]

def compare(D,m):
    # Work in F_2[z]/Phi_N, with z a primitive Nth root.
    N = D*m
    M = cyclotomic(N)
    def xi(j):
        return (1<<(j%N))^(1<<(-j%N))
    def T(j):
        return inverse(1^xi(j),M)
    def check_zero(a):
        assert divide(a,M)[1]==0
    folded = 0
    for j in range(D//3+1,D//2+1):
        folded ^= xi(3*j*m)
    check_zero(T(m)^folded)
    digit = trace = 0
    for j in range(1,N,D):
        if gcd(j,N)==1:
            digit ^= T(j)
            trace ^= xi(j)
    check_zero(trace^xi(m*pow(m,-1,D)))
    for d in range(1,m+1):
        if m%d==0 and (m//d)%3!=0:
            digit ^= T(m*pow(d,-1,D))
    check_zero(digit)
    print("N =",N,"folded digit and both lift identities agree")

if __name__=='__main__':
    f = cubic([7,13],[3,2],[1,1],[4,5,3])
    assert f(5)==2
    g = cubic([7,13,19],[3,2,2],[1,2,2],[68,71,77])
    def jacobi(r):
        return prod(1 if pow(r,(p-1)//2,p)==1 else -1 for p in [7,13,19])
    assert g(11)==0
    assert [jacobi(x) for x in (-1,2,11)]==[1,1,-1]
    for m in [1,3,5,15]:
        compare(91,m)
    for m in [1,11]:
        compare(1729,m)
