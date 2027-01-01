"""Check bounds using published product bit lengths, with no floating point."""
from math import factorial

def search(p,m,bits,k=2):
    d=p//2
    a=next(j for j in range((d+1)//2,d+1) if (2*j-d)**2*(m-1)>=d*(m-d))
    best=None
    for H in range(k,120):
        J=2*H-k+1
        g=a*J-d*H
        if g<=0: continue
        D=2**(2*k+(H-k)*(2*H+1))*factorial(H-k)*(8*4**k)**(H-k)*(H-k+1)*5**(H-k)
        u=(D-1).bit_length()
        def E(b):return max(b+3,2*(3+k)+2*u+4*H,((3+k+u)*d+(2+b)*a*J+g-1)//g)
        def covers(b):
            M=1<<((E(b)+1)//2)
            return (1<<b)*M*(M*M+(4<<b))<1<<(bits-1)
        if not covers(0):continue
        l,h=0,bits
        while l+1<h:
            mid=(l+h)//2
            if covers(mid):l=mid
            else:h=mid
        e=E(l)
        cand=(l,-H,e)
        if best is None or cand>best:best=cand
    b,negH,e=best
    H=-negH
    h=H-k
    M=1<<((e+1)//2)
    D=2**(2*k+h*(2*H+1))*factorial(h)*(8*4**k)**h*(h+1)*5**h
    assert M*M >= max(8<<b, (8*2**k*D*4**H)**2)
    J=2*H-k+1
    # Test the original norm inequality directly with integer powers.
    assert a*J>d*H
    assert (M*M)**(a*J-d*H) >= (8*2**k*D)**d * (4<<b)**(a*J)
    assert (1<<b)*M*(M*M+(4<<b)) < 1<<(bits-1)
    print(f"p={p} d={d} k={k} m={m} a={a} H={H} E={e} productBits={bits} b={b}")

for p,bits in [(73,9812),(89,8449),(127,5646),(257,2597)]:
    d=p//2
    search(p,d*(d-1)//2,bits)
for p,bits in [(337,4298),(1009,8273)]: search(p,(p//2)*7//2,bits)

from math import comb
search(1021,comb(510,3)//256,8340,3)

# Independent denominator checks on rational models. Include lower rank by
# retaining just q independent moment rows, with zero rows in the remainder.
from fractions import Fraction
from itertools import combinations, permutations
from math import prod

def mul(a,b):
    z=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            z[i+j]+=x*y
    return z

def det(matrix):
    return sum((-1)**sum(x>y for x,y in combinations(perm,2)) *
               prod(matrix[i][j] for i,j in enumerate(perm))
               for perm in permutations(range(len(matrix))))

def audit_minors(k,h):
    H=k+h
    f=[1]
    for i in range(1,2*k+1):
        f=mul(f,[1,-i])
    S=[Fraction(1)]
    for i in range(1,2*H-k+1):
        v=f[i] if i<len(f) else 0
        S.append((Fraction(v)-sum(S[a]*S[i-a] for a in range(1,i)))/2)
        assert (4**i*S[-1])%2==0
    C=[[1],[-2,1]]
    for c in range(2,h+1):
        pol=mul(C[-1],[-2,1])
        for j,x in enumerate(C[-2]):
            pol[j]-=x*(2 if c==2 else 1)
        C.append(pol)
    matrix=[]
    for b in range(h):
        row=[]
        for c in range(h+1):
            row.append(sum(x*S[k+1+j] for j,x in enumerate(mul(C[b],C[c]))))
            assert (row[-1]*4**(k+1+b+c))%2==0
        matrix.append(row)
    counts=[0]*(h+1)
    for q in range(h+1):
        for rows in combinations(range(h),q):
            for cols in combinations(range(h+1),q+1):
                v=[0]*(h+1)
                for j,c in enumerate(cols):
                    w=(-1)**j*det([[matrix[i][a] for a in cols if a!=c] for i in rows])
                    v[c]=w*2**(2*k+h*(2*H+1))
                    assert v[c]%4**(k+c)==0
                if not any(v):continue
                counts[q]+=1
                assert all(sum(a*b for a,b in zip(matrix[i],v))==0 for i in rows)
                V=[0]*(h+1)
                for c in cols:
                    for i,x in enumerate(C[c]):
                        V[h-i]+=v[c]*x
                assert all(z%4**(H-i)==0 for i,z in enumerate(V))
                series=mul(V,S)
                U=series[:H+1]
                assert all(x%1==0 for x in U)
                if q==h: assert not any(series[H+1:2*H-k+1])
                residual=[a-b for a,b in zip(mul(U,U),mul(f,mul(V,V)))]
                assert all(x%1==0 for x in residual) and any(residual)
    assert all(counts)
    return sum(counts),counts[h]

models=[audit_minors(k,h) for k in (1,2,3) for h in range(6)]
print("Nonzero signed minor systems",sum(a for a,b in models),
      "including",sum(a-b for a,b in models),"reduced rank systems")
