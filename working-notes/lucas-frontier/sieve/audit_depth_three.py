"""Direct sign masks and binary lifts. Run with Python 3 and SymPy."""
from math import gcd
from sympy import primerange

def even(x, k):
    if k == 1:
        return ((x+1)//4-(x+3)//8) % 2
    m = 1 << k
    return sum((t*x+2*m)//(4*m) for t in range(1, m, 2)) % 2

def odd(x, k):
    m = 1 << k
    a = (m-(-1)**k)//3
    return sum(((3*i+2)*x)//(3*m)-((3*i+1)*x)//(3*m)
               for i in range(a, m//2)) % 2

def check():
    lift = [x for x in range(24) if gcd(x, 6) == 1]
    for k in range(3, 16):
        m = 1 << k
        w = 4*m+(-1)**k
        lift = [y for x in lift for y in (x,x+3*m) if odd(y,k)==odd(y,k-2)]
        assert len(lift)==8
        assert set(lift)=={s*u%(6*m) for s in (1,-1)
                          for u in (1,5,w,w*pow(5,-1,6*m))}
    print("Odd centers: eight lifts at each level through 15.")
    for k in range(3, 11):
        A = 2 << k
        for x in range(1,A,2):
            assert even(x+A,k)^even(x,k)==int(x%8 in (3,5))
    print("Even centers: full shift table through level 10.")
    tests = 0
    for p in primerange(17, 2000):
        r = 1
        while pow(2,r,p) not in (1,p-1):
            r += 1
        S = range(1,p//2+1,2)
        T = range(p//3+1,p//2+1)
        def direct(mask,k):
            a = pow(2,k,p)
            return sum(min(a*i%p,-a*i%p) in mask for i in mask)%2
        for k in range(1,10):
            assert direct(S,k)==even(p,k)
            assert direct(T,k)==odd(p,k)
            tests += 2
        if p%8 in (3,5):
            u, = (a for a in (-3,3,-5,5) if (p-a)%16==0)
            k = ((p-u)&-(p-u)).bit_length()-2
            assert 3<=k<r and direct(S,k)!=direct(S,k-2)
        if all(direct(T,k)==direct(T,k-2) for k in range(3,r)):
            assert p==(1<<r)+(-1)**r or (r%4==2 and 5*p==(1<<r)+1)
            print("Odd center orbit test survives at",p,"order",r)
    print(tests,"floor/mask comparisons.")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
