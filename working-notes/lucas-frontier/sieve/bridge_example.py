"""Run in the sieve directory with the dependencies of adaptive.py."""
from runpy import run_path
from math import gcd

data = run_path("adaptive.py")
h,q,k,ds = (data[key] for key in ("h","q","k","ds"))
assert (q+1)%(2*h)==0 and len(data["seen"])==80
u = 9
r = 1+(2*h+1-u)*q
assert gcd(r,h*q)==1 and r%(2*h)==u
# Direct paired floors by inclusion-exclusion.
# Keep each slope as an integer without modular normalization.
def floor_sum(m, r, n):
    # n positive positions and the zero position
    n += 1
    b = total = 0
    while True:
        total += n*(n-1)//2*(r//m) + n*(b//m)
        r,b = r%m,b%m
        if r*n+b < m:
            return total
        n,b = divmod(r*n+b,m)
        m,r = r,m

real = sum(floor_sum(h*q,r*w,k//w)+floor_sum(h,r*w,k//w)+floor_sum(h,w,k//w)
           for w in ds)%2
target = sum(2*pow(r,-1,d*q)>d*q for d in ds)%2
assert (real,target)==(0,1)
print("u",u,"real",real,"target",target)
