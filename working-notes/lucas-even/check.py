"""Reproduce the finite local certificate and test initial segments. Python 3.10+."""
from math import gcd,isqrt
from collections import Counter

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

M=2*5*13*257
assert M==33410

def params(y):
    t=abs(y*y-4*y-4)
    H=y*y+4*y-4
    s=y*y+4
    assert t*t+H*H==2*s*s
    assert gcd(t,H)==1
    return t,H,s

def X(x,j,p):
    # X_j at parameter x, with norm -1. Handles x=0 too.
    a,b=1,x
    for _ in range(j):
        a,b=b,(a+2*x*b)%p
    return a

def atom(j,x):
    if j==4: return 2*x*x+1
    if j==6: return 4*x*x+3
    if j==7: return 64*x**6+80*x**4+24*x*x+1
    if j==10: return 16*x**4+20*x*x+5
    if j==12: return 4*(2*x*x+1)**2-3
    if j==30: return 256*x**8+448*x**6+224*x*x*x*x+32*x*x+1
    raise ValueError(j)

# Verify the atom formulas by polynomial interpolation. Both sides after
# clearing the denominator have degree at most 20 (largest case L=30).
for z in range(21):
    U=[0,1]
    for j in range(2,31):
        U.append(2*z*U[-1]+U[-2])
    Tr=[1]+[U[j+1]-z*U[j] for j in range(1,30)]
    assert atom(6,z)*Tr[1]==Tr[3]
    assert atom(7,z)==U[7]
    assert atom(10,z)*Tr[1]==Tr[5]
    assert atom(12,z)*Tr[2]==Tr[6]
    assert atom(30,z)*Tr[3]*Tr[5]==Tr[1]*Tr[15]

t,H,s=params(3)
print("P,C",2*t,H*H,"t,H,s",t,H,s)
assert s%5 and s%13==0
assert t*pow(H,-1,257)%257==76
p=257
assert all(p%q for q in range(2,isqrt(p)+1))
orbit={15,51,52,76,181,205,206,242}
assert {76,p-76}<=orbit
assert all(X(y,j,p) in orbit for y in orbit for j in (3,5))
values=sorted({atom(30,y)%p for y in orbit})
assert all(pow(v,p//2,p)==p-1 for v in values)
print("Index 30 prime",p,"orbit",sorted(orbit),"values",values)

for y in range(13):
    if pow(2*(y*y+1),6,13)==12: continue
    assert (X(y,7,13)**2+1)%13==0
    assert atom(7,X(y,7,13))%13==6
assert pow(6,6,13)==12
for y in range(72):
    if y%2:assert atom(6,y)%8==7
    if y%3:
        assert X(y,3,3) and X(y,5,3)
        assert atom(10,y)%3==2 and atom(12,y)%9==6
        assert X(y,4,3)==2
assert atom(4,1)%5==3
assert [(2*i*i-1)%5 for i in (3,2)]==[2,2]
assert all(pow(v,2,5)==4 for v in (3,2))
print("Small-radical and power-of-two tests passed")

N=160
indices=[[] for _ in range(N+1)]
for k in range(2,N+1):
    if not indices[k]:
        for j in range(k,N+1,k):
            indices[j].append(k)

def fresh_part(t,H,n):
    # Independently remove every prime appearing in an earlier term.
    U=[0,1]
    for j in range(2,n+1):
        v=2*t*U[-1]+H*H*U[-2]
        U.append(v)
        if j<=2: continue
        y=v
        for q in indices[j]:
            z=U[j//q]
            while (g:=gcd(y,z))>1:
                y//=g
        z=y
        while (g:=gcd(z,4*(t*t+H*H)))>1:
            z//=g
        assert (isqrt(z)**2==z)==(isqrt(y)**2==y)
        yield j,z

for i in range(4):
    a,b,c=params(3+i*M)
    assert a%M in (t,M-t) and (b-H) % M == (c-s) % M == 0
    assert all(isqrt(y)**2!=y for j,y in fresh_part(a,b,N))
print("First four progression pairs checked through",N)

def exceptional(j,s):
    if j&(j-1)==0:
        return j>=16 and s%5==0
    if j==7: return s%13!=0
    for start,steps in [(30,[3,5])]:
        if j%start: continue
        w=j//start
        for p in steps:
            while w%p==0:
                w//=p
        if w==1:return True
    return False

counts=Counter()
pairs=0
for a in range(1,350,2):
    for b in range(1,350,2):
        if gcd(a,b)!=1:continue
        c=isqrt((a*a+b*b)//2)
        if 2*c*c!=a*a+b*b: continue
        pairs+=1
        for j,y in fresh_part(a,b,N):
            if isqrt(y)**2==y:
                counts[j]+=1
                assert exceptional(j,c),(a,b,j)
print("Conic pairs with t,H below 350:",pairs,"observed failures by index",dict(sorted(counts.items())))
