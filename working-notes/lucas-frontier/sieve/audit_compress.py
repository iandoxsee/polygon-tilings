"""Independent small-index checks. Needs SymPy and check_comparison.py."""
from math import gcd,prod
from sympy import factorint,divisors,jacobi_symbol,cyclotomic_poly,primefactors
from check_comparison import data,unit_table,bit
from compress import residues,shape,target,lists,check


def direct(n):
    f=factorint(n)
    kind,q=shape(f)
    m=n//q if kind=="paired" else n
    a=prod(primefactors(m))
    vals=[n//w for w in divisors(a)]
    ref=prod([int(cyclotomic_poly(n,2)),int(cyclotomic_poly(m,2)) if kind=="paired" and m%q else 1])
    rr=[r for r in range(3,34,2) if gcd(r,n)==1]
    for V in set([n,m]):
        vrows=[]
        for r in rr:
            c=residues(factorint(V),factorint(m),r)
            allv=[V//w%(2*r) for w in divisors(a)]
            assert c=={v for v in allv if allv.count(v)%2}
            if V==n:
                val=pow(2,(1-r)//2,ref)*(2**r-1)
                assert target(c,r,1 in vals,2 in vals)==bit(val,ref)
            vrows.append((r,c))
        possible=lists(vrows,V==n)
        u=e=0
        for j in range(1,(V+1)//2 if V==n else V):
            if gcd(j,m)==1:
                e^=1
                u^=sum(((j*r//V)%2)<<i for i,r in enumerate(rr))
            assert u in possible[e]
    return len(rr)


def actual(n,P,Q):
    N=n//2 if n%4==2 else n
    kind,q=shape(factorint(N))
    assert kind=='paired'
    M=N//q
    norm,k0=data(P,Q,n)
    mod=abs(norm)
    if mod<=1:return (0,0)
    trace=(1 if N==n else -1)*(P*P-2*Q)*pow(Q,-1,mod)%mod
    # Evaluate E_r at z and at z^q directly in the Lucas norm ring.
    prev,t=2,trace
    for _ in range(1,q):
        prev,t=t,(trace*t-prev)%mod
    ref=int(cyclotomic_poly(N,2))
    if M%q:
        ref*=int(cyclotomic_poly(M,2))
    k=k0 if n==N else (N-k0-1)//2
    entries=[j for j in range(1,k+1) if gcd(j,M)==1]
    count=0
    for i,(u,v) in enumerate(zip(unit_table(trace,mod,N),unit_table(t,mod,N))):
        r=2*i+1
        if gcd(r,N)>1:continue
        arch=sum(j*r//N+j*r//M+j//M for j in entries)%2
        y = k%M
        actual2=sum(j*r//N for j in entries)+sum(j*r//M for j in range(1,y+1) if gcd(j,M)==1)
        assert actual2%2==arch
        reference=bit(pow(2,-i,ref)*(2**r-1),ref)
        assert arch==reference^bit(u*v,mod),(P,Q,n,q,M,k,r,arch,reference,bit(u*v,mod))
        count+=1
    return count,count*int(mod%q==0)


if __name__=="__main__":
    print("direct tests",sum(direct(n) for n in range(4,601) if n%4!=2))
    cases=[actual(n,P,Q) for n in range(12,351)
           if shape(factorint(n//2 if n%4==2 else n))[0]=='paired'
           for P,Q in [(1,2),(3,10),(-1,6),(5,14),(7,18)]]
    print("paired reciprocity tests",sum(x for x,y in cases),"including old primes",sum(y for x,y in cases))
