"""Exact lower certificates for both split products. Python 3 and SymPy."""
from math import gcd, isqrt, factorial
from functools import lru_cache
from sympy import factorint, kronecker_symbol, totient

def align(n,f):
    return n%f==0 if n%2 else 2*n%f==0 and n%f!=0

def targets():
    # At h >= 24, (h/8)^d >= 3^d > n.
    ds = {n:int(totient(n))//2 for n in range(31,2048)}
    assert all(3**d>n for n,d in ds.items())
    band = {h:[(n,d) for n,d in ds.items() if h**d<=64**d*n*n]
            for h in range(5,24**2)}
    for P in range(1,24):
        for Q in range(-144,145):
            if not Q or gcd(P,Q)!=1 or P*P<=4*Q: continue
            q=abs(Q)
            h2=P*P+4*q if Q<0 else P*P
            if h2>=24**2:continue
            D=Q if Q>0 else Q*(P*P-4*Q)
            v=-1 if D<0 else 1
            for p,e in factorint(abs(D)).items():
                if e%2:v*=p
            disc=v if v%4==1 else 4*v
            y=h2-3*q
            for n,d in band[h2]:
                if not align(n,abs(disc)):continue
                if y**(2*d) > n*n*(4*h2)**d:continue
                yield P,Q,n,disc,h2

S = 10**12

@lru_cache(100000)
def chi(d,j):
    return int(kronecker_symbol(d,j))

@lru_cache(100000)
def cos_upper(i,n):
    # cos(pi*i/(2n)), 0<=i<=2n. Round the angle down. Evaluate
    # the even Taylor polynomial through degree 16, rounding each term up.
    assert 0<=i<=2*n
    t=3141592653589*i//(2*n)
    a=S
    for k in range(2,17,2):
        a-= ((-1)**(k//2+1)*t**k)//(factorial(k)*S**(k-1))
    return min(S,a)

def test():
    from fractions import Fraction
    def atan(x,m):
        return sum(Fraction((-1)**j,(2*j+1)*x**(2*j+1)) for j in range(m))
    assert Fraction(3141592653589,S)<16*atan(5,12)-4*atan(239,5)
    count=0
    fails=[]
    for P,Q,n,disc,h2 in targets():
        count+=1
        vals=[1,1]
        h=isqrt(h2*S*S)
        r=isqrt(abs(Q)*S*S)
        for j in range(2*n):
            if gcd(j,n)!=1:continue
            flag=chi(disc,j%abs(disc))*(-1 if n%2 and j%2 else 1)
            assert abs(flag)==1
            i=(2*j+(n if Q<0 else 0))%(4*n)
            c=cos_upper(min(i,4*n-i),n)
            low=h*S-2*c*(r+int(c>=0))
            assert low>0
            vals[int(flag>0)]*=low
        den=S**(2*int(totient(n)))
        if min(vals)<=den*n*n:
            u=[0,1]
            for _ in range(2,n+1):
                u.append(P*u[-1]-Q*u[-2])
            from math import lcm
            L=abs(u[-1])//lcm(*(abs(u[n//p]) for p in factorint(n)))
            g=gcd(n,L)
            if min(vals)<=den*g*g: fails.append((P,Q,n,L//g,g))
    print(count,'pairs and indices needing class products')
    print('uncertified blocks:',fails)
    assert not fails and count==3313
if __name__=='__main__':test()
