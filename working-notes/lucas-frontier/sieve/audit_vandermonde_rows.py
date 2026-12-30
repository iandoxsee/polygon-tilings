"""Arithmetic and combinatorial illustrations for vandermonde-rows.md."""
from math import gcd, isqrt


def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))


def odd(n):
    return n//(n&-n)


def example():
    p,q,h,j=18899,357191101,175,5527665
    assert prime(p) and prime(q)
    assert q==p*p+p+1 and p%4==3 and p-1>3*(4*h-1)
    assert odd(q-1)%h==0 and odd(q-1)%7==0
    assert all(pow(2,k,7)!=6 for k in range(3))
    moduli=((p-1)//2,odd(q-1)//h)
    assert moduli==(9449,510273)
    for d in moduli:
        assert pow(2,j,d)==d-1
    print("Common inversion",p,q,h,j,moduli)


def check_rows(p,q,h):
    """Every prefix tested using exact bit vectors indexed by cosets."""
    assert prime(p) and prime(q) and q>p
    assert p-1>3*(4*h-1) and h%2==1 and (q-1)%h==0
    B=[w for w in range(1,q) if pow(w,2*h,q)==1]
    assert len(B)==2*h<q-1
    label={}
    count=0
    for x in range(1,q):
        if x not in label:
            for w in B:
                label[w*x%q]=1<<count
            count+=1
    full=(1<<count)-1
    rows=[0]*p
    nonconstant=0
    passed=[]
    for K in range(p*q//2+1):
        if gcd(K,p*q)==1:
            for z in (K,-K):
                s=z%p
                nonconstant-=int(rows[s] not in (0,full))
                rows[s]^=label[z%q]
                nonconstant+=int(rows[s] not in (0,full))
        if nonconstant==0:
            passed.append(K)
    assert passed==[0,p*q//2]
    print("All cutoffs",p,q,h,p*q//2+1,"survivors",passed)


def check_folds(p,q,a,b,c):
    """Compare the arithmetic row projection against the folded indicator."""
    m=p*q
    n=(2**c)*(p**a)*(q**b)
    period=m if c<=1 else 2*m
    length=n//2 if c==1 else n
    full={s for s in range(1,m//2+1) if gcd(s,m)==1}
    counted=full.copy() if c==1 else set()
    for k in range(length//2+1):
        if gcd(k,period)==1:
            counted^={min(k%m,(-k)%m)}
        r=k%period
        k0=min(r,period-1-r)
        limit=k0 if c<=1 else (m-k0-1)//2
        predicted=set()
        for s in full:
            x=s if c<=1 else -s*pow(2,-1,m)%m
            if (min(x%m,(-x)%m)<=limit)^(c>=1):
                predicted.add(s)
        assert counted==predicted
    return length//2+1


if __name__=="__main__":
    example()
    for case in [(11,13,1),(37,43,3),(43,67,3),(59,61,5),
                 (83,113,7),(131,199,11),(223,307,17)]:
        check_rows(*case)
    total=sum(check_folds(3,5,a,b,c) for a,b in [(1,1),(2,1),(1,2),(2,2)]
              for c in range(5))
    print("Directly checked prefix and suffix folds",total)
