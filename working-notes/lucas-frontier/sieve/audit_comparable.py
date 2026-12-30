"""Test the three overlap witnesses directly in the group modulo sign."""
from math import gcd, isqrt
assert __debug__


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))


def overlap(A,a,m):
    assert gcd(a,m)==1
    return sum(1 for x in A if a*x%m in A or -a*x%m in A)


count = [0,0,0]
for p in range(5,600,2):
    if not prime(p): continue
    for q in range(p+2,3*p,2):
        if not prime(q) or q%p in [1,p-1]: continue
        m=p*q
        A=set(range(1,p))
        assert overlap(A,1-p,m)==1
        count[0]+=1
        if q<2*p: continue
        A=set(range(1,2*p,2))-{p}
        assert overlap(A,1-2*p,m)==1
        assert A=={m-2*x for x in range((m-1)//2-p+1,(m+1)//2) if gcd(x,m)==1}
        count[1]+=1
        A=set(range(1,2*p))-{p}
        assert overlap(A,1-q,m)==1
        count[2]+=1
print("Direct overlap checks by case",count)
p,q=11,29
A=set(range(1,22))-{11}
a=1-q
m=p*q
assert [x for x in sorted(A) if a*x%m in A or -a*x%m in A]==[12]
assert a*12%m==m-17
