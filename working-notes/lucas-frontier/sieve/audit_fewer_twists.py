"""Exact finite steps in fewer-twists.md. Standard library only."""
from math import gcd, isqrt
assert __debug__
p=2**16-2**12+2**8-2**4+1
assert p==61681 and all(p%d for d in range(2,isqrt(p)+1))
assert next(j for j in range(1,41) if pow(2,j,p)==1)==40
def tests(n,r):
    assert r%2 and gcd(n,r)==1
    J=[j for j in range(1,n//2) if gcd(j,n)==1]
    return J,[j for j in J if (j*r//n)%2]
for r,sgn,neg,k in [(9,1,[7,17],[0,1,2,7,8]), (13,-1,[11,17],[5,6])]:
    J,rows=tests(40,r)
    assert rows==neg
    actual=pow(2,(1-r)//2,p)*(2**r-1)%p
    assert pow(actual,(p-1)//2,p)==sgn%p
    allowed=[i for i in range(len(J)+1) if (-1)**len(set(J[:i])&set(neg))==sgn]
    assert allowed==k
    print(40,r,neg,allowed)
J,neg=tests(60,13)
assert neg==[7,17] and J==[1,7,11,13,17,19,23,29]
assert all(j+k==30 for j,k in zip(J,reversed(J)))
assert len(set(neg)&set(J[:4]))==len(set(neg)&set(J[4:]))==1
for P in range(4):
    for Q in range(4):
        if P%2==Q%2==0: continue
        x=((P*P-2*Q)%4,-Q%4)
        if Q==0:
            assert x==(1,0)
        if P%2==0:
            assert x==((-2*Q)%4,-Q%4)
        if Q==2:
            assert x==(5%4,-2%4)
# (H-Q(z+1/z))(H+Q(z+1/z)) = H^2-Q^2(2+z^2+z^-2).
# Keep the Laurent coefficients in ascending powers beginning with -2.
assert [sum(i+j==k for i in (-1,1) for j in (-1,1)) for k in range(-2,3)]==[1,0,2,0,1]
print(60,13,neg,"one in each half")
