"""Supplementary checks for audit-q3.md. Python 3.10+, no third-party packages."""
from collections import deque
from math import gcd, prod
from itertools import product
from random import Random

def primes(B):
    return [p for p in range(2,B+1) if all(p%i for i in range(2,int(p**0.5)+1))]

def times(L,M,p):
    a,b,c,d=L
    s,t,u,v=M
    return ((a*s+b*u)%p,(a*t+b*v)%p,(c*s+d*u)%p,(c*t+d*v)%p)

def projective_key(M,p):
    k=pow(next(u for u in M if u),-1,p)
    return tuple(k*t%p for t in M)

def unipotent_word(p):
    """Find an explicit word whose p-th power is scalar, independently of the orbit proof."""
    gens=[(2,-3,1,-1),(2,0,0,1),(-1,0,0,1),(-1,3,-1,2),(1,0,0,2)]
    E=(1,0,0,1)
    # A deterministic random walk quickly finds a word in most cases.
    # Always verify the word, then use exhaustive search as fallback.
    if p>5:
        rng=Random(p)
        M=E
        for i in range(1,50*p+1):
            M=times(rng.choice(gens),M,p)
            a,b,c,d=M
            if (a!=d or b or c) and ((a-d)**2+4*b*c)%p==0:
                z=E
                for _ in range(p):
                    z=times(z,M,p)
                assert projective_key(z,p)==E
                return i
    queue=deque([(E,0)])
    seen={E}
    while queue:
        M,i=queue.popleft()
        for g in gens:
            N=times(g,M,p)
            key=projective_key(N,p)
            if key in seen:continue
            seen.add(key)
            a,b,c,d=N
            if ((a-d)**2+4*b*c)%p==0:
                x=E
                for _ in range(p):
                    x=times(x,N,p)
                assert projective_key(x,p)==E
                return i+1
            queue.append((N,i+1))
    return 0

def check_J(ps):
    """Evaluate J on projective points using the paired B-product alone."""
    K=prod(ps)
    ds=[prod(s) for s in product(*[(1,p) for p in ps])]
    def J(c,e):
        # 1/2 weight over +/- i means one signed representative per pair.
        # 1/d and the Mobius signs disappear in bits.
        def parity(d,t):
            a=t%d
            return (a-(d if 2*a>d else 0))%2
        return sum(parity(d,c*i)*parity(d,e*i)
                   for d in ds for i in range(1,d//2+1))%2
    def crt(vals):
        return sum(x*(K//p)*pow(K//p,-1,p) for x,p in zip(vals,ps))%K
    points=product(*(range(p+1) for p in ps))
    n=0
    for slots in points:
        c=crt(1 if x==p else x for p,x in zip(ps,slots))
        e=crt(int(x!=p) for p,x in zip(ps,slots))
        scale=prod(p for p,x in zip(ps,slots) if x==p)
        t=crt(scale*x for x in slots)
        v=J(c,e)
        assert v==J(t,1)
        assert v==sum((K<4*(t*j%K)<3*K) for j in range(K//4+1,K//2+1) if gcd(j,K)==1)%2
        n+=1
    return n

def jacobi(a,n):
    assert n%2 and n>0
    sign=1
    a%=n
    while a:
        while a%2==0:
            a//=2
            if n%8 in (3,5):sign=-sign
        if a%4==n%4==3:sign=-sign
        a,n=n%a,a
    return sign if n==1 else 0

def check_quotients():
    total=0
    for A in range(2,32,2):
        for B in range(-31,32,2):
            if gcd(A,B)!=1 or A*A<=4*B: continue
            T=[0,1]
            for _ in range(184):
                T.append(A*T[-1]-B*T[-2])
            for v in range(3,38,2):
                assert jacobi(B,T[v])==1
                for u in range(1,37):
                    if gcd(u,v)!=1: continue
                    expected=jacobi(u,v) if B%4==1 else 1
                    if u%2==0:expected*=jacobi(T[v+1],T[v])
                    assert jacobi(T[u],T[v])==expected
                    total+=1
    return total

def check_signs():
    count=0
    for m in range(5,50,2):
        s=3 if m%3 else 1
        L=8*m*s
        chi=lambda j: j%12 in [5,7]
        # At the odd level the sign of the denominator leaves the quarter word.
        # Check the signed real pairing, including character cancellation, directly.
        js=[j for j in range(1,L//2) if gcd(j,L)==1]
        iset=[i for i in range(m//4+1,m//2+1) if gcd(i,m)==1]
        for h in range(1,m):
            if gcd(h,m)!=1:continue
            u=next(v for v in range(h,h+16*s*m,m)
                   if gcd(v,L)==1 and not chi(v) and v%16 in (1,15)
                   and (s==1 or v%(16*s)==1))
            for x in range(1,m*2,2):
                if gcd(x,s)!=1 or x%m==0:continue
                def T(a):return sum(i*a*u//m-i*a//m for i in iset)%2
                E=lambda j:j*x*u//L-j*x//L
                assert sum(E(j) for j in js if chi(j))%2==0
                got=sum(E(j) for j in js if m<4*(j%m)<3*m)%2
                t=x*pow(2,-1,m)%m
                expected=T(x)^T(t)
                if s>1:
                    w=pow(s,-1,m)
                    expected^=T(x*w)^T(t*w)
                assert got==expected,(m,s,h,u,x,got,expected)
                count+=1
    return count

if __name__=='__main__':
    assert __debug__
    ps=primes(1000)
    lengths={p:unipotent_word(p) for p in ps if p>=5}
    assert [p for p,n in lengths.items() if n==0]==[5]
    print('Unipotent words for',len(lengths)-1,'primes, longest',max(lengths.values()))
    print('Projective J points:',sum(check_J(ps) for ps in [(3,5),(3,7),(3,11),(3,5,7),(3,5,11),(3,7,13),(3,5,7,11)]))
    print('Jacobi checks:',check_quotients())
    print('Odd-level character/norm pairings:',check_signs())
