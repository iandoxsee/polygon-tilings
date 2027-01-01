"""Independent recurrence and direct square checks of the Padé split example."""
from math import gcd, isqrt, lcm, prod

def mul(a,b):
    result=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            result[i+j]+=x*y
    return result

def atom(primes):
    """Recover A_n(P^2,1) by Möbius inversion from the recurrence."""
    n=prod(primes)
    u,v=[0],[1]
    num,den=[1],[1]
    for j in range(1,n+1):
        tmp=[0]+v
        for i,c in enumerate(u):
            tmp[i]-=c
        u,v=v,tmp
        if n%j:
            continue
        if sum((n//j)%p==0 for p in primes)%2:
            den=mul(den,u)
        else:
            num=mul(num,u)
    assert den[-1]==1
    quotient=[]
    while len(num)>=len(den):
        lead=num[-1]
        quotient.append(lead)
        offset=len(num)-len(den)
        for j,c in enumerate(den):
            num[offset+j]-=c*lead
        assert num.pop()==0
    quotient.reverse()
    assert not any(num) and not any(quotient[1::2])
    return quotient[::2]

def bound(n,k,s):
    L=2*s*k
    J=2*L-2*k+1
    N=2*L-k+2
    D=2**(2*k)*(32*n*n)**J
    H=(2*N*D)**(4*s)
    assert H**(k+1)>(2*N*D)**J
    assert (2*L+1)*(2*s-1)<2*J*s
    return 2*N*H*5**k

def large_test():
    n=105
    f=atom((3,5,7))
    k=(len(f)-1)//2
    C=bound(n,k,3)
    T=2**(C.bit_length()//3+1)
    B0=lcm(*range(1,101))
    def primary(p):
        v=1
        while v<T:
            v*=p
        return v
    P=2*B0*prod(primary(p) for p in (2,3,5))
    Q=3*P*P//2+1
    assert Q>C*C and T**20>Q**3 and gcd(P,Q)==1
    assert all(n>p*(p+1) for p in (3,5,7))
    for p in (5,7):
        face=1
        for j in range(1,n//p+1):
            if (n//p)%j:
                continue
            a,b=2,P%B0
            for _ in range(j):
                a,b=b,(P*b-Q*a)%B0
            u,v=0,1
            for _ in range(p):
                u,v=v,(a*v-pow(Q,j,B0)*u)%B0
            face=face*u%B0
        assert face==1
    A=0
    power=1
    S=P*P
    for c in reversed(f):
        A=A*S+c*power
        power*=Q
    assert A>0 and A%B0==1 and isqrt(A)**2!=A
    print("n",n,"P bits",P.bit_length(),"Q bits",Q.bit_length(),
          "A bits",A.bit_length(),"positive nonsquare, all moduli through 100 pass")

if __name__=='__main__':
    large_test()

def pade(f,k,s):
    """Find an actual approximant by rational elimination."""
    from fractions import Fraction
    L=2*s*k
    J=2*L-2*k+1
    series=[Fraction(1)]
    for j in range(1,J):
        v=Fraction(f[j] if j<len(f) else 0)
        series.append((v-sum(series[i]*series[j-i] for i in range(1,j)))/2)
        assert (4**j)%series[j].denominator==0
    mat=[[series[i-j] for j in range(L-k+1)] for i in range(L+1,J)]
    pivots=[]
    for col in range(L-k+1):
        row=len(pivots)
        z=next((i for i in range(row,len(mat)) if mat[i][col]),None)
        if z is None:
            continue
        mat[z],mat[row]=mat[row],mat[z]
        mat[row]=[x/mat[row][col] for x in mat[row]]
        for i in range(len(mat)):
            if i!=row:
                mat[i]=[x-mat[i][col]*y for x,y in zip(mat[i],mat[row])]
        pivots.append(col)
    free=next(j for j in range(L-k+1) if j not in pivots)
    w=[Fraction(0)]*(L-k+1)
    w[free]=1
    for i,j in enumerate(pivots):
        w[j]=-mat[i][free]
    coeff=mul(w,series)
    assert not any(coeff[L+1:J])
    v=coeff[:L+1]
    scale=lcm(*(x.denominator for x in w+v))
    v,w=[int(x*scale) for x in v],[int(x*scale) for x in w]
    residual=[x-y for x,y in zip(mul(v,v),mul(f,mul(w,w)))]
    assert any(residual) and not any(residual[:J])
    return v,w,L,J

def root_lift(value,p,m):
    """Lift a local root independently of the series coefficients."""
    z=1
    if p==2:
        assert value%8==1
        for e in range(3,m+1):
            if (z*z-value)%2**(e+1):
                z+=2**(e-1)
    else:
        for e in range(1,m):
            z=next(z+i*p**e for i in range(p) if ((z+i*p**e)**2-value)%p**(e+1)==0)
    assert (z*z-value)%p**m==0
    return z

def evaluate(f,x):
    return sum(c*x**j for j,c in enumerate(f))

def local_tests():
    from math import comb
    total=0
    for primes in [(5,7),(2,3,7),(3,11),(2,5,7)]:
        f=atom(primes)
        k=(len(f)-1)//2
        rows=[f[::-1]]
        for c in range(5):
            rows.append([sum(f[j]*comb(j,i)*c**(j-i) for j in range(i,len(f)))
                         for i in range(len(f))])
        for row in rows:
            if row[0]!=1:
                continue
            assert sum(map(abs,row))<=5**(2*k)
            v,w,L,J=pade(row,k,2)
            assert sum(map(abs,v+w))<bound(prod(primes),k,2)
            for p,e in [(2,3),(2,6),(3,2),(5,1),(11,3)]:
                x=p**e
                r=J*(e-2 if p==2 else e)
                z=root_lift(evaluate(row,x),p,r)
                V=evaluate(v,x)
                W=evaluate(w,x)
                assert any((V+sign*z*W)%p**r==0 for sign in (-1,1))
                total+=1
    print("Padé and local root checks",total)

if __name__=='__main__':
    local_tests()
