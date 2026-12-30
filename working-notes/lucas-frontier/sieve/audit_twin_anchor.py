"""Direct enumeration for the two-step collision. Python 3 and SymPy."""
from sympy import primerange,isprime
def mag(x,t):return min(x%t,-x%t)
def fold(x,t):return min(x%t,t-1-x%t)
def bit(y,j):return int(y<=j)
def mask(x,u,I,J):
    return (bit(mag(x,u),I)^bit(mag(x,u),u//3)^
            bit(mag(x*pow(2,-1,u),u),J)^bit(mag(x*pow(2,-1,u),u),u//3))
n=twins=hits=0
for p in primerange(17,3000):
    h=p//2
    for d in (3,6):
        s=p//d
        f=g=0
        for j in range(1,s+1):
            g^=1<<mag(2*j,p)
        initial=g
        for J in range(h+1):
            if J:f^=1<<mag(2*J,p)
            b=(f^initial)^((2<<(s))-2)
            I=b.bit_length()-1 if b else 0
            if b==(2<<I)-2 and abs(J-s)>1:
                assert (d,I,J)==(3,h,p//6)
            n+=1
    q=p+2
    if not isprime(q):continue
    z=(p+1)//6
    for t,u,K in ((p,q,6*z*z-4*z),(q,p,6*z*z+4*z)):
        twins+=1
        assert [k for k in range(u*(t//6),u*(t//6+1)) if k%t==t//2]==[K]
        I,J=fold(K,u),K//t
        assert {I,J}=={u//6-1,u//6+1}
        for x in range(1,u//2+1):
            assert mask(x,t,t//2,t//6)==0 if x<=t//2 else True
            assert mask(x,u,I,J)==((x>u//6)^(mag(6*x,u) in (2,5)))
            hits+=1
        assert any(mask(2*x,u,I,J)!=mask(5*x,u,I,J) for x in range(1,u))
print("Doubled intervals, twin orientations, other-prime positions:",n,twins,hits)
