"""Audits for the two-cutoff argument. Python 3.10+, SymPy."""
from math import gcd,prod
from sympy import factorint, nextprime, jacobi_symbol, divisors, mobius

def words(a):
    # x in (0,1/2), so the first indices are 0,-1,1,-2,2,...
    v=0
    old={0:0}
    mask=(1<<a)-1
    for j in range(1,a+1):
        i=(j//2)*(-1 if j%2==0 else 1)
        v^=sum((gcd(z+i,a)==1)<<z for z in range(a))
        if j<a:
            assert v not in old and (v^mask) not in old,(a,j,old.get(v))
        else:
            assert v==(mask if a<=2 else 0)
        old[v]=j
    return a+1

def dimension(q):
    # S_r with r varying already spans all translates by the cocycle identity.
    piv={}
    for r in range(1,2*q,2):
        if r==q:continue
        v=sum(((r*j//q)%2)<<(j-1) for j in range(1,q//2+1))
        while v:
            i=v.bit_length()
            if i not in piv:
                piv[i]=v
                break
            v^=piv[i]
    return len(piv)

def masks(a,q):
    B=[0]
    for j in range(1,a*q//2+1):
        v=B[-1]
        if gcd(j,a*q)==1:
            v^=1<<(min(j%q,q-j%q)-1)
        B.append(v)
    allbits=(1<<(q//2))-1
    cnt=0
    for i in range(4):
        ref=B[a*q*i//6]
        for j,v in enumerate(B):
            if (v^ref) not in [0,allbits]:
                continue
            if a>2:
                assert v==ref
            dist=abs(6*j-a*q*i)
            if i in [0,3]:
                dist=min(6*j,3*a*q-6*j)
                if a>2 and a%2 and i==0:
                    assert j==0 or (a%2 and j==a*q//2),(a,q,j)
            assert dist<=24*a,(a,q,i,j)
            cnt+=1
    return len(B)*4,cnt

def arithmetic(P,Q,N,s):
    n=N if s==1 else 2*N
    q=max(factorint(N))
    e=factorint(N)[q]
    h=N//q**e
    assert q>=5 and (s==1 or N%2) and (N%2 or N%4==0)
    U=[0,1]
    for j in range(2,n+1):
        U.append(P*U[-1]-Q*U[-2])
    assert all(U[1:])
    top,bot=(prod(U[d] for d in divisors(n) if mobius(n//d)==b) for b in (1,-1))
    assert top%bot==0
    norm=abs(top//bot)
    assert norm%2==1 and gcd(norm,Q)==1
    # Count sign changes, also for the suffix. No angle approximation.
    k=sum(U[j]*U[j-1]<0 for j in range(2,n+1))
    arch=[]
    for j in range(1,(N+1)//2):
        if gcd(j,N)!=1:continue
        neg=j<=k if s==1 else N-2*j<=k
        if P%2==0:
            ref=Q%4==1
        elif Q%2==1:
            ref=3*j<N if s*Q%4==1 else 6*j>N
        else:
            ref=False
        if neg!=ref:arch.append(j)
    oldref=(P%2==0 and s==-1 and h==1) or (
        P%2==1 and Q%2==1 and s*Q%4==1 and h==3)
    if Q%4==2:
        assert any(b>=2 for b in factorint(N).values())
    # Trace at zeta_q. Compute E_r by its symmetric Laurent polynomial.
    z=s*(P*P-2*Q)*pow(Q,-1,norm)%norm
    x,y=2,z
    for _ in range(N//q):
        x,y=y,(z*y-x)%norm
    z=x
    x,y,t=2,z,1
    for r in range(1,2*q,2):
        if r!=q:
            lhs=(-1)**sum(j*r//q+j//q for j in arch)
            rhs=int(jacobi_symbol(t,norm))*(int(jacobi_symbol(r,q)) if oldref else 1)
            assert lhs==rhs,(P,Q,N,s,r,lhs,rhs)
        t=(t+y)%norm
        x,y=y,(z*y-x)%norm
    return q-1, int(oldref), int(P*P<4*Q), int(norm%q==0)

if __name__=='__main__':
    assert __debug__
    sq=[a for a in range(1,150) if prod(factorint(a))==a]
    print('Words:',sum(map(words,sq)))
    rows=[masks(a,int(nextprime(12*a))) for a in sq if a<=45]
    print('Folded comparisons, matches up to constants:',*map(sum,zip(*rows)))
    rows=[]
    for N in [5,7,9*5,3*7,3*25,15,20,28,40,60,84,100,120,125,175,225,245,315]:
        for P,Q in [(1,-1),(1,3),(1,5),(2,-1),(2,3),(2,5),(4,1),(3,4),(5,4),
                    (7,3),(13,5),(1,2),(3,2),(5,6),(11,6)]:
            if Q%4==2 and max(factorint(N).values())<2:continue
            for s in ([1,-1] if N%2 else [1]):
                rows.append(arithmetic(P,Q,N,s))
    print('Inputs, symbols, extra reference, complex, returns:',len(rows),*map(sum,zip(*rows)))
    for q in [29,181,193,197,229,257,397,2689]:
        d=dimension(q)
        print('Prime, dimension, deficiency:',q,d,q//2-d)
    for q,H,r,D in [(181,15,5,0),(2689,3,391,2)]:
        assert next(j for j in range(1,q) if pow(r,j,q)==1)==H
        assert q//2-dimension(q)==D
        assert q>12*H and (not D or q>24*H*(D+1)**2*(D+2))
