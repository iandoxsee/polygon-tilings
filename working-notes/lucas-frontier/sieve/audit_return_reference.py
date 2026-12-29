"""Direct full-field Jacobi check, without projecting or using inverse bits."""
from sympy import divisors,mobius,isprime,jacobi_symbol,legendre_symbol
from math import prod,gcd

def audit(m,D):
    h=3*m
    q=2*D*h+1
    N=h*q
    assert isprime(q) and q%8==3 and mobius(N) and m>=5
    num=prod((1<<d)-1 for d in divisors(N) if mobius(N//d)==1)
    den=prod((1<<d)-1 for d in divisors(N) if mobius(N//d)==-1)
    R=num//den
    assert R*den==num and R%8==7
    def unit(v,r):
        # Evaluate the character of E_r(zeta_v) at the top reference.
        # zeta_N = 2 and zeta_v = 2^(N/v). Denominator inversion leaves
        # the Jacobi character unchanged. Powers of 2 have character +1.
        a=(N//v*r)%N
        assert a!=0 and N%v==0
        return int(jacobi_symbol((1<<a)-1,R)*jacobi_symbol((1<<(N//v))-1,R))
    r=(3*q+1)//2
    assert unit(q,q+2)==unit(q,r)==1
    assert legendre_symbol(q+2,q)==legendre_symbol(r,q)==-1
    assert unit(3*q,r)*unit(3,r)==-1
    # Evaluate local values directly at a primitive cube root modulo q.
    z=next(pow(x,(q-1)//3,q) for x in range(2,q) if pow(x,(q-1)//3,q)!=1)
    E=lambda x:sum(pow(x,i+(1-r)//2,q) for i in range(r))%q
    assert legendre_symbol(E(z)*E(pow(z,q,q)),q)==1
    assert legendre_symbol(E(1),q)==-1

if __name__=='__main__':
    L=[]
    for m in range(5,50,2):
        if not mobius(3*m):continue
        for D in range(1,30,2):
            q=6*m*D+1
            if q%8!=3 or q*3*m>70000 or not isprime(q):continue
            audit(m,D)
            L.append((m,D))
    print('Full reference and local tests',len(L),L)
