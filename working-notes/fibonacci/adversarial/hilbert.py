from math import gcd
from sympy import isprime, factorint
from collections import Counter
from functools import cache
cnt=Counter()
@cache
def prep(m):
    units=[u for u in range(1,2*m,2) if gcd(u,m)==1]
    js=[j for j in range(1,m//2+1) if j*6>m and gcd(j,m)==1]
    J={x%m:sum((j*x)//m for j in js)%2 for x in range(1,2*m,2)}
    return units,J
def ev(N,P,C,A,V):
    a=(N&-N).bit_length()-1
    m=N>>a
    if m<=3:return
    if A.bit_length()>68:return
    factors=factorint(A)
    assert A>0 and 2 not in factors
    assert all(isprime(l) for l in factors)
    q=max(factorint(m))
    d=m//q**factorint(m)[q]
    if a==0:r0,r1=P*P+2*C,C
    elif a==1:r0,r1=P*P+2*C,-C
    else:
        r=2**(a-1)
        r0,r1=V[r]**2-2*C**r,C**r
    assert r0%4==3
    double=(r1%4==3)
    cnt['factors']+=1
    cnt['M' if double else 'L']+=1
    if C<0:cnt['negC']+=1
    if q in factors:cnt['old_q']+=1
    if q in factors and d>1:cnt['old_q_d_gt_1']+=1
    if q in factors and (P**2+4*C)%q==0:cnt['old_q_delta']+=1
    if q in factors and m%(q*q)==0:cnt['old_q_square_index']+=1
    units,J=prep(m)
    tests={(h,u):J[h]^J[(h*u)%m] for h in range(1,m) for u in units}
    for l,e in factors.items():
        # trace in F_l even in inert case
        xi=(-r0*pow(r1,-1,l))%l
        tr=[2,xi]
        while len(tr)<=m:
            tr.append((tr[-1]*xi-tr[-2])%l)
        assert tr[m]==2
        k=tr[1:].index(2)+1
        assert k==m//l**factorint(m).get(l,0)
        assert ((l-1)%k==0 or (l+1)%k==0)
        if N%l==0:
            assert l==q and ((l-1)%(N//l**factorint(N)[l])==0 or (l+1)%(N//l**factorint(N)[l])==0)
        if e%2==0:continue
        cnt['places']+=1
        bits={}
        for h in range(1,m):
            v=1
            for u in range(1,2*m,2):
                if u>1:v=(v+tr[(h*(u//2))%m])%l
                if (h,u) not in tests:continue
                assert v!=0
                if h%k==0:assert v==u%l
                bits[h,u]=int(pow(v,(l-1)//2,l)!=1)
        half=(m+1)//2
        for (h,u),b in bits.items():
            if double:b^=bits[(h*half)%m,u]
            tests[h,u]^=b
            if l==q and h%d:
                assert d>1 and b==(bits[(h*(m//d))%m,u]^(bits[(h*(m//d)*half)%m,u] if double else 0))
                assert J[(h*(m//d))%m]^J[(h*u*(m//d))%m]==0
                cnt['frob_checks']+=1
    assert not any(tests.values()),(N,P,C,A)
    cnt['symbols']+=len(tests)
for P in range(1,14,2):
    for C in range(-19,20,2):
        if gcd(P,C)!=1 or P**2+4*C<=0: continue
        U=[0,1]
        V=[2,P]
        A=[1,1]
        for n in range(2,126):
            U.append(P*U[-1]+C*U[-2])
            V.append(P*V[-1]+C*V[-2])
            v=U[n]
            for j in range(2,n):
                if n%j==0:
                    v,rem=divmod(v,A[j]);assert rem==0
            A.append(v)
            if n>=13:ev(n,P,C,v,V)
    print(P,cnt,flush=True)
