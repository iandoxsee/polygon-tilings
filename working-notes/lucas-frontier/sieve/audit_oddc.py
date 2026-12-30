"""Finite checks for the cross-index proof. No class field or height inputs."""
from math import gcd, prod

def primes(n):
    return [i for i in range(2,n+1) if all(i%j for j in range(2,int(i**.5)+1))]

def divs(k):
    return [i for i in range(1,k+1) if k%i==0]

def check_local(q):
    # In F_l at a place over a divisor of U_q, eta_1=P^2/Q-2.
    # Check both split and nonsplit cases without choosing a q-th root.
    counts=[0,0]
    for ell in primes(140):
        if ell%q not in [1,q-1]: continue
        for Q in (3,5,7,9,15):
            for P in range(1,8,2):
                if P*P>=4*Q or gcd(P,Q)!=1 or Q%ell==0:continue
                tr=(P*P*pow(Q,-1,ell)-2)%ell
                a=[2,tr]
                for i in range(2,q+1):a.append((tr*a[-1]-a[-2])%ell)
                if a[q]!=2 or tr==2:continue
                for k in (1,2,3,5,6,10,15,30):
                    if k%q==0:continue
                    vals={prod(pow((2-a[(e*i)%q])%ell,(ell-1)//2,ell) for e in divs(k))%ell for i in range(1,q)}
                    # For character bits the sign of each Moebius exponent is immaterial.
                    assert len(vals)==1 and 0 not in vals
                    counts[ell%q!=1]+=1
    return counts

def rank(rows):
    d={}
    for r in rows:
        while r:
            i=r.bit_length()
            if i not in d:
                d[i]=r
                break
            r^=d[i]
    return len(d)

def shifts(row,q):
    d=q//2
    for i in range(1,d+1):
        v=0
        for j in range(1,d+1):
            if row>>(j-1)&1:
                k=j*i%q
                v^=1<<(min(k,q-k)-1)
        yield v

def test(q):
    d=q//2
    g=next(x for x in range(3,2*q,2) if gcd(x,q)==1 and all(pow(x,i,q) not in (1,q-1) for i in range(1,d)))
    row=sum(1<<(i-1) for i in range(1,d+1) if g*i//q%2)
    delta=d-rank(shifts(row,q))
    squared=0
    for i in range(1,d+1):
        if row>>(i-1)&1:
            u=i*i%q
            squared^=1<<(min(u,q-u)-1)
    assert d-rank(shifts(squared,q))<=2*delta
    return delta

if __name__=='__main__':
    local=[check_local(q) for q in primes(67) if q>3]
    print('local Legendre checks (split, nonsplit)',list(map(sum,zip(*local))))
    defects=[test(q) for q in primes(500) if q>3]
    print('squared signature rows checked',len(defects),'max single-row defect',max(defects))
