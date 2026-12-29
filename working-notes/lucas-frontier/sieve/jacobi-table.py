"""Check the Jacobi table with direct integer recurrence. Python 3.10+, SymPy."""
from math import gcd
from sympy import divisors, jacobi_symbol, factorint


def check(P,Q,L):
    u=[0,1]
    for i in range(1,3*L+1):
        u.append(P*u[-1]-Q*u[-2])
    A={}
    ct=[0]*7
    for n in range(3,L+1,2):
        D=divisors(n)
        A[n]=u[n]
        for d in D[1:-1]:
            A[n],rem=divmod(A[n],A[d])
            assert rem==0
        fac=factorint(n)
        if len(fac)<2:
            continue
        assert A[n]%4==1 and A[n]>1
        k=P%2==0 and Q%4==1
        B={}
        for l,e in fac.items():
            m=n//l**e
            a=next(iter(factorint(m))) if len(fac)==2 else 1
            B[l]=int(jacobi_symbol(A[m]*(a if k else 1),l))
        for j in range(1,2*n+1):
            c=gcd(n,j)
            v=n//c
            F=factorint(v)
            sign=0 if v==1 else B[next(iter(F))] if len(F)==1 else 1
            J=int(jacobi_symbol(u[j],A[n]))
            assert J==sign,(P,Q,n,j,B,J,sign,A[n])
            V=int(jacobi_symbol(2*u[j+1]-P*u[j],A[n]))
            assert V==(-1 if v==1 and Q%8==4 and all(e==1 for e in fac.values()) else 1)
            if v!=1:
                assert jacobi_symbol(u[j]//u[c],A[n])==1
            ct[J+1]+=1
            ct[3]+=1
            ct[4]+=len(fac)>2
            ct[5]+=any(x>1 for x in fac.values())
            ct[6]+=V<0
    return ct


if __name__=='__main__':
    assert __debug__
    rows=[check(P,Q,130) for P in range(1,12) for Q in range(-12,13)
          if gcd(P,Q)==1 and Q and P*P>4*Q and (P%2==0 or Q%4==0)]
    print('Sequences, U symbols (-,0,+), pairs, three primes, repeated, negative V:')
    print(len(rows),*[sum(c) for c in zip(*rows)])
