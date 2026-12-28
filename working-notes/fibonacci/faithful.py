"""Exact check for the small three-prime case and examples in faithful.md."""
from math import factorial, isqrt
assert __debug__

def factors(d):
    fs = []
    t = 2
    while t*t <= d:
        if d%t == 0:
            fs.append(t)
            while d%t == 0:
                d //= t
        t += 1
    if d > 1:
        fs.append(d)
    return fs

def prime(q):
    return q > 1 and all(q%p for p in range(2,isqrt(q)+1))

def order(n):
    # n odd
    phi = n
    for p in factors(n):
        phi = phi//p*(p-1)
    k = phi
    for p in factors(phi):
        while k%p == 0 and pow(2,k//p,n)==1:
            k //= p
    return k

def shifts(q,fs):
    terms = [1]
    for p in fs:
        r = next(i for i in range(2,q) if pow(i,(q-1)//p,q)!=1)
        s = pow(r,(q-1)//p,q)
        assert s != 1 and pow(s,p,q)==1
        terms += [x*s%q for x in terms]
    return terms

def J(q,u):
    u += q*(u%2==0)
    return sum(u*j//q for j in range(q//6+1,q//2+1))%2

count = applicable = 0
for q in range(7,factorial(8)+1,4):
    d = q//2
    if not prime(q):
        continue
    fs = factors(d)
    if len(fs)!=3:
        continue
    count += 1
    k = order(d)
    if k%2 or pow(2,k//2,d)!=d-1:
        continue
    applicable += 1
    terms = shifts(q,fs)
    assert any(sum(J(q,t*u%q) for t in terms)%2 for u in range(1,d+1))
print("Three-prime d through q = 8!:",count)
print("Of these, all with inversion passed the direct AJ test:", applicable)

assert prime(251) and order(125)==25*order(5)==100
q = 2*7*29**7+1
assert prime(q) and q>factorial(14)
d = q//2
assert order(7)==3 and order(d)==3*28*29**6
print("Examples checked:",251,q)

q = 1000589
D = (q-1)//4
assert prime(q) and prime(D) and order(D)==D-1
assert all(x*x%q not in (1,q-1) for x in (2,3))
print("Even sign group example checked:", q)
