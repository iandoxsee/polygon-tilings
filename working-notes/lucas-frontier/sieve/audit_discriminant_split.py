"""Independent local test and small recurrence check. Python 3."""
from math import gcd,isqrt
def primes(n):
    p=2
    while p*p<=n:
        if n%p==0:
            yield p
            while n%p==0: n//=p
        p+=1
    if n>1: yield n
def symbol(a,p):
    return 1 if pow(a,(p-1)//2,p)==1 else -1
def candidates(P,Q,j,power=False):
    b=(Q & -Q).bit_length()-1
    odd=Q//2**b
    ds=[1] if Q>0 else [1,-1]
    for p in primes(abs(odd)):
        x=abs(odd)
        k=0
        while x%p==0:
            k+=1
            x//=p
        if k%2: ds += [p*d for d in ds]
    ls=list(primes(P*P-4*Q))
    return [d for d in ds if (d*(1 if power else 1+2**(b-2)*odd)-P**j)%8==0 and
            all(symbol(d*(2*P)**j,l)==1 for l in ls)]
def possible(P,Q,j,power=False):
    """Linear version using bit columns. Assumes Δ>0 and 8|Q."""
    ls=list(primes(P*P-4*Q))
    def bits(z):
        code=(int(z%4==3)<<1) | int(z%8 in (3,5))
        for l in ls: code=2*code+int(symbol(z,l)==-1)
        return code
    def rhs():
        code=bits((P**j)*(1 if power else 1+Q//4)) >> len(ls)
        for l in ls: code=2*code+int(symbol((2*P)**j,l)==-1)
        return code
    cols=[]
    if Q<0: cols.append(bits(-1))
    x=abs(Q)
    for q in primes(abs(Q)):
        cnt=0
        while x%q==0:
            x//=q
            cnt+=1
        if q!=2 and cnt%2: cols.append(bits(q))
    basis={}
    def reducebits(b):
        while b and b.bit_length() in basis:
            b ^= basis[b.bit_length()]
        return b
    for col in cols:
        z=reducebits(col)
        if z: basis[z.bit_length()]=z
    return reducebits(rhs())==0

def factor(P,Q,m):
    U=[0,1]
    for i in range(2,m+1):
        U.append(P*U[-1]-Q*U[-2])
    a,c=1,1
    for d in range(1,m+1):
        if m%d==0:
            if len(list(primes(m//d)))%2: c*=U[d]
            else: a*=U[d]
    assert a%c==0
    return a//c
def run():
    counts=[0,0,0,0]
    for Q in range(-192,193,8):
        if not Q: continue
        for P in range(1,80,2):
            if P*P<=4*Q or gcd(P,Q)>1: continue
            counts[0]+=1
            r=[candidates(P,Q,j) for j in (0,1)]
            for j in [0,1]:
                assert bool(r[j])==possible(P,Q,j)
                assert bool(candidates(P,Q,j,True))==possible(P,Q,j,True)
            if not any(r): counts[1]+=1
            for m in [3,5,7,11,13,15,21,33,35,105]:
                j=int(m in [3,7,11])
                C=factor(P,Q,m)
                if not r[j]:
                    assert isqrt(C)**2!=C, (P,Q,m)
                    counts[2]+=1
            for p,k in [(3,2),(3,3),(5,2),(7,2),(11,2)]:
                if not candidates(P,Q,(p//2)%2,True):
                    x,y=0,1
                    for i in range(1,p**k+1):
                        x,y=y,P*y-Q*x
                        if i==p**(k-1): den=x
                    C=x//den
                    assert x%den==0 and isqrt(C)**2!=C, (P,Q,p,k)
                    counts[3]+=1
    print("pairs, both tests empty, nonsquare tests, power tests",counts)
    for Q in [56,-24,80,112,176,-16]:
        for P in range(1,600,2):
            if P*P<=4*Q or gcd(P,Q)>1: continue
            if all(not candidates(P,Q,j) for j in (0,1)):
                print(P,Q,list(primes(P*P-4*Q)))
                break
if __name__=='__main__': run()
