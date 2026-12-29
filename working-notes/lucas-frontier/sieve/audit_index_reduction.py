"""Cross-check the cutoff and the sampling example without factoring terms."""
from math import gcd, isqrt

def repeated(n):
    return [d for d in range(2, isqrt(n)+1) if n%(d*d)==0 and
            all(d%i for i in range(2, isqrt(d)+1))]

extra=[n for n in range(31,901) if repeated(n) and
       all(n//p<=30 for p in repeated(n))]
assert len(extra)==28
print(extra)

def rows(P,Q,n):
    a=[0,1]
    v=[2,P]
    for j in range(2,n+1):
        for u in (a,v):
            u.append(P*u[-1]-Q*u[-2])
    new=abs(a[n])
    for t in [P*P-4*Q]+a[1:n]:
        while (d:=gcd(t,new))>1:
            new//=d
    return v,new
v,original=rows(1,-4,18)
assert v[3]==13
assert rows(1,-4,6)[1]==13
assert original==rows(13,-64,6)[1]==19**2
print('Original at 6: 13. Original at 18 and sampled at 6:',original)
