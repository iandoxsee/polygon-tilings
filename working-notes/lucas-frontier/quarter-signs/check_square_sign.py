"""Exact checks for square-sign.md. Standard library, Python 3.10+."""
from math import gcd,isqrt

def primes(n):
    return [p for p in range(3,n+1,2) if all(p%j for j in range(2,isqrt(p)+1))]

def polyrem(a,b):
    while a and a.bit_length()>=b.bit_length():
        a^=b<<(a.bit_length()-b.bit_length())
    return a

def pgcd(a,b):
    while b:a,b=b,polyrem(a,b)
    return a

def deficit(p,e):
    N=p**e
    d=N//p*(p-1)//2
    fs=[r for r in [2]+primes(p) if (2*d)%r==0]
    r=next(r for r in range(3,2*N,2) if r%p and all(pow(r,2*d//j,N)!=1 for j in fs))
    bits=[]
    x=1
    for _ in range(d):
        bits.append((x*r//N)%2)
        x=(x*r)%N
    assert x==N-1
    word=int(''.join(map(str,bits)),2)
    top=((1<<d)-1)//((1<<(d//p))-1)
    return pgcd(word,top).bit_length()-1,pgcd(word,(1<<(d//p))^1).bit_length()-1

def rank(rows):
    base={}
    for x in rows:
        while x:
            j=x.bit_length()
            if j not in base:
                base[j]=x;break
            x^=base[j]
    return len(base)

def direct(p,e):
    N=p**e
    units=[a for a in range(1,(N+1)//2) if a%p]
    words=[sum((r*x//N%2)<<i for i,x in enumerate(units)) for r in range(1,2*N,2) if r%p]
    old=[sum(int(x%(N//p) in [j,N//p-j])<<i for i,x in enumerate(units))
         for j in range(1,(N//p+1)//2) if j%p]
    return len(units)-rank(words+old),rank(words+old)-rank(words)

def mask(p,e,M,den):
    N=p**e
    a=1
    for q in [2]+primes(M):
        if M%q==0:a*=q
    # An irrational sample radius sqrt(2)/6 plus optional rational reference.
    def count(x):
        return sum(int(18*(a*x+j*N)**2<(M*N)**2)^int(den*abs(a*x+j*N)<=M*N)
                   for j in range(-2*M,2*M+1) if gcd(j,a)==1)%2
    Y=[count(i) for i in range(N)]
    for x in range(N):
        lhs=sum(int(18*j*j<(M*N)**2)^int(den*abs(j)<=M*N)
                for j in range(a*x-(2*M)*N,a*x+(2*M+1)*N,N) if gcd(j,a)==1)%2
        assert Y[x]==lhs
    B=isqrt(N)//8
    S=N//p
    u=[x for x in range(N) if x%p and (x+1)%p]
    def row(i):
        return sum((Y[i*x%N]^Y[i*(x+1)%N]^Y[i*(x+S)%N]^Y[i*(x+S+1)%N])<<j
                   for j,x in enumerate(u))
    return B,rank(row(i) for i in range(B+1,2*B+1) if i%p)

if __name__=='__main__':
    assert __debug__
    for p in primes(23):
        assert direct(p,2)==deficit(p,2)
    for p in primes(7):
        assert direct(p,3)==deficit(p,3)
    for e,n in [(2,211),(3,43)]:
        print('power',e,'through',n,flush=True)
        data=[(p,*deficit(p,e)) for p in primes(n)]
        print('nonzero deficits (p, new, old)', [t for t in data if t[1] or t[2]],flush=True)
    for p,e,M,c in [(53,2,3,3),(73,2,5,6),(101,2,15,3),(17,3,3,3),(11,4,7,6)]:
        print('mask',p,e,M,c,'B and rank',mask(p,e,M,c),flush=True)

# Check the dyadic trace after scaling as a congruence in F_2[X]/(Phi_M(X)).
def trace_check(M):
    poly={}
    for d in range(1,M+1):
        if M%d:continue
        u=(1<<d)^1
        for k,v in poly.items():
            if d%k:continue
            q=0
            while u:
                shift=u.bit_length()-v.bit_length()
                assert shift>=0
                q^=1<<shift
                u^=v<<shift
            u=q
        poly[d]=u
    total=sum(1<<j for j in range(M) if gcd(j,M)==1)
    assert polyrem(total,poly[M])==1
    assert {(M-2*j)%(2*M) for j in range(M) if gcd(j,M)==1}=={
            j for j in range(2*M) if gcd(j,2*M)==1}
if __name__=='__main__':
    for M in range(1,128,2):
        if all(M%(d*d) for d in range(2,isqrt(M)+1)):trace_check(M)
    print('Trace parity and paired jump labels through M=127 checked.')
