def prime(p):
    return p>1 and all(p%d for d in range(2,p) if d*d<=p)

u,v = [0,1],[2,4]
for i in range(2,133):
    u.append(4*u[-1]-5*u[-2])
    v.append(4*v[-1]-5*v[-2])

for q,H,r in [(359,18,2),(1319,33,4)]:
    assert prime(q) and q%8==7
    assert pow(5,(q-1)//2,q)==1
    assert next(i for i in range(1,133) if u[i]%q==0)==H
    assert (q+1)%(2*r*H)==0
    assert v[r*H]<0 and pow(v[r*H],(q-1)//2,q)==1
    print(q,H,r,v[r*H])

N=1009
checked=forced=0
for B in range(1,501):
    divs=[r for r in range(1,B+1) if B%r==0]
    if any(b>4*a for a,b in zip(divs,divs[1:])):continue
    for d in range(1,N//2+1):
        # Test the open first-quadrant condition for angles pi*d/N
        if all(0 < 2*(r*d%(2*N)) < N for r in divs):
            checked+=1
            assert 2*B*d<N
            for r in range(1,2*B+1):
                if (2*B)%r:continue
                for p in (2,3,5,7,11,13):
                    if (r+1)%p:continue
                    c=(r+1)//p
                    for a in (0,p,2*p):
                        for sign in (-1,1):
                            x=a*N+sign*d
                            s=(r*x//(p*N)-x//(p*N))%2
                            assert s==(a*c)%2
                            forced+=1
print('angles',checked,'signs',forced)

# Check the sufficient conditions for C = 1 modulo eight or four.
# Compute Phi_n from U_d by exact division over the divisor lattice.
from math import gcd

def rad(n):
    r = 1
    p = 2
    while p*p <= n:
        if n%p == 0:
            r *= p
            while n%p == 0:
                n //= p
        p += 1
    return r*n

counts = [0]*5
for P in range(1,10):
    for Q in range(1,36):
        if gcd(P,Q)>1 or P*P>=4*Q or P*P%Q==0:
            continue
        U = [0,1]
        C = [0,1]
        for n in range(2,601):
            U.append(P*U[-1]-Q*U[-2])
            x = U[n]
            for d in range(2,n//2+1):
                if n%d == 0:
                    assert x%C[d] == 0
                    x //= C[d]
            C.append(x)
        for q in [3,7,11,19,23,31,43,47,59,67,71,79]:
            if Q*(P*P-4*Q)%q == 0:
                continue
            H = next(i for i in range(1,q+2) if U[i]%q==0)
            if H<=2:
                continue
            h = H
            while h%2==0:
                h //= 2
            n = H*q
            while n<len(U):
                assert C[n]%q == 0 and C[n]%(q*q) != 0
                tests = [P%2==0, pow(Q,n//rad(n),8)==0, P*Q%2==1 and n%9==0,
                         q%8==7 and Q%4==0, q%8==7 and P*Q%2==1 and h!=3]
                for i,condition in enumerate(tests):
                    if condition:
                        assert C[n]%(8 if i<3 else 4)==1, (P,Q,n,H,q,i)
                        counts[i] += 1
                n *= q
print("congruence checks by case (overlap allowed)",counts)

# Example and exact rational angle grid for the repeated-power deduction.
q = 199
assert prime(q)
a, b = 0, 1
for j in range(1,26):
    a, b = b, b-8*a
    assert (a%q==0) == (j==25)
assert a == -18597632759 and 3100*a*a > 4*8**25

chains = steps = 0
N = 10007
for q in range(7,400,8):
    if not prime(q):
        continue
    for H in range(3,(q+1)//2+1):
        if (q+1)%(2*H):
            continue
        R = (q+1)//(2*H)
        ds = [d for d in range(1,R+1) if R%d==0]
        if any(y>4*x for x,y in zip(ds,ds[1:])):
            continue
        chain = [1]
        for d in range(2,(q+1)//2+1):
            if d > 3*chain[-1]:
                break
            if (2*d)%H and (q%(2*d) in (1,2*d-1)):
                chain.append(d)
        L = chain[-1]
        if q+2*L>8*R*L:
            continue
        chains += 1
        # delta_i/pi = u/N. Parity determines delta_(i+1) modulo 2 pi.
        for u in range(1,1+N//(2*R)):
            z = (q*u+N)%(2*N)-N
            if 2*R*abs(z)>=N:
                continue
            if all(4*min((d*R*u)%N,(-d*R*u)%N)<N for d in chain):
                assert q*u==z
                steps += 1
print("chains and admissible steps",chains,steps)

# Rank-four example and the shorter obstruction at q=199.
P, Q = 11, 113
u, v = [0,1], [2,P]
for j in range(2,15):
    u.append(P*u[-1]-Q*u[-2])
    v.append(P*v[-1]-Q*v[-2])
assert u[1:5]==[1,11,8,-1155] and u[4]%7==0
assert P*P-4*Q==-331 and 331*u[4]**2>Q**4
assert v[14] == 1068234028337*v[2] and v[2] == -105
ls = [2,11,23,109,113,331,631]
assert all(prime(l) and l%7 in (1,2,4) for l in ls)
for x in (P,Q,331,u[1],u[2],u[3],u[6],v[1],v[3],v[4]):
    assert x
    for l in ls:
        while x%l==0:
            x //= l
    assert abs(x)==1
assert (1-2*8)%3==0 and pow(3,99,199)==198
print("rank-four tests and the prime three at q=199 passed")
