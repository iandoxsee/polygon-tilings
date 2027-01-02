"""Independent checks of the power substitution, cut crossing and integral tail."""
from math import gcd, isqrt, prod
from fractions import Fraction as Fr
from sympy import Poly, cyclotomic_poly, factorint, totient, symbols, jacobi_symbol
from probe33 import layer
from audit34 import adaptive

X=symbols('X')
def sample(P,Q,r):
    a,b=2,P
    for i in range(r):
        a,b=b,P*b-Q*a
    return a,Q**r

def substitution():
    checks=negative=correct=0
    for n in range(31,501):
        t=prod(factorint(n))
        if t==2:t=4
        r=n//t
        if r==1:continue
        for P in range(1,7):
            for Q in range(-8,9):
                if Q==0 or gcd(P,Q)!=1 or P*P in (Q,4*Q):continue
                V,q=sample(P,Q,r)
                F=layer(P,Q,n)
                assert V and gcd(V,q)==1 and F==layer(V,q,t)
                g=gcd(n,F)
                assert g==gcd(t,F) and (g==1 or g in factorint(n))
                if n//t >=2:assert max(V*V,abs(q)) >=2**r
                D=int(totient(t))//2
                core=prod(p for p,e in factorint(abs(Q)).items() if e*r*D%2)
                assert abs(q)**D==core*isqrt(abs(q)**D//core)**2
                negative+=F<0
                correct+=g>1
                checks+=1
    print(checks,'signed substitutions including',negative,'negative and',correct,'corrected')

def tail():
    checks=0
    for t in range(3,101):
        f=Poly(cyclotomic_poly(t,X),X)
        d=int(totient(t))//2
        c=[Fr(1)]
        for j in range(1,d+1):
            c.append((Fr(int(f.nth(j)))-sum(c[i]*c[j-i] for i in range(1,j)))/2)
            assert (4**j*c[-1]).denominator==1
        L=[int(4**d*v) for v in c]
        W=Poly(sum(v*X**i for i,v in enumerate(L)),X)**2-16**d*f
        assert W and all(W.nth(i)==0 for i in range(d+1))
        assert max(abs(v) for v in W.all_coeffs()) <= (d+1)*144**d+64**d
        for a,b in [(2,1),(3,2),(5,-4),(7,3),(8,-5)]:
            r=1
            while 4*12**d*abs(b)**r >= a**r or a**r <= (d+1)*144**d+64**d:r+=1
            A,B=a**r,b**r
            y=sum(v*A**(d-i)*B**i for i,v in enumerate(L))
            F=layer(A+B,A*B,t)
            assert y>0 and F>0
            m=abs(B)**d
            assert (y*y-16**d*F)%(m*abs(B))==0
            # Exact real comparison without approximating the square root.
            assert (y-m)**2<16**d*F<(y+m)**2 and y*y!=16**d*F
            checks+=1
    print(checks,'integral tail identities and strict inequalities')

def crossing():
    tests=0
    for n in range(31,61):
        A,k,Z=adaptive(n)
        Q=8*abs(Z)
        # Vary the numerator, including near the crossing.
        for P in [3, isqrt((A*Q-1)//k)]:
            while gcd(P,Q)>1:P-=1 if P>1000 else -1
            C=A*Q-k*P*P
            assert C>0 and P>1
            F=layer(P,Q,n)
            assert gcd(F,n)==1 and F%8==1
            assert jacobi_symbol(Z,C)==jacobi_symbol(F,C)==-1
            assert isqrt(abs(F))**2!=abs(F)
            tests+=1
    print(tests,'two-coefficient sign crossings')

def bounds():
    for t,R in [(7,1),(7,2),(15,6),(21,1)]:
        d=int(totient(t))//2
        s=len(factorint(R))+1
        C=(4*d*s)**(212*d**4*s)*R**(20*d**3)*(5**d*t*R)**(50*d**4)
        k=(2*C).bit_length()
        assert 2**(k-1) <= 2*C < 2**k
        print('base',t,'rad(Q)',R,'all branches for r >= 2^'+str(k))
if __name__=='__main__':
    substitution()
    tail()
    crossing()
    bounds()
