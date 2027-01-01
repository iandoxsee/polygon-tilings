"""Finite checks for rank.md using Python 3 and integer arithmetic."""
from math import gcd, isqrt

def prime(n):
    return n>=2 and all(n%a for a in range(2,isqrt(n)+1))

def check_chain():
    chain = [73,521,1049,1433,6569,19273,43481,129529,1042121,1543513,3216233]
    for i,p in enumerate(chain):
        assert prime(p) and p%16==9
        if i:
            def fits(q):
                return pow(q,8,73)==1 and all(pow(q,(s-1)//2,s)==(s-1 if j==i-1 else 1)
                        for j,s in enumerate(chain[:i]))
            assert fits(p)
            assert not any(fits(q) and prime(q) for q in range(chain[i-1]+16,p,16))
    print("Chain of", len(chain), "primes checked")

# F_64 = F_2[w]/(w^6+w^3+1). The order of 2 mod 9 is 6.
def mul(a,b):
    c=0
    while b:
        if b&1:c^=a
        b>>=1
        a<<=1
        if a&64:a^=73
    return c

W=[1]
for _ in range(8): W.append(mul(W[-1],2))
assert len(set(W))==9 and mul(W[-1],2)==1
log={pow(5,i,73):i for i in range(72)}
assert len(log)==72 and log[2]==8 and log[3]==6

def projected_word(m,sign):
    # Coefficients of 1 and x0 after setting other x variables to zero.
    c=d=0
    for j in range(m//4+1,m//2+1):
        if gcd(m,j)>1: continue
        b=log[j%73]
        v=W[(b*sign)%9]
        c^=v
        if b%2:d^=v
    return c,d

def actual_test(m,S):
    pos=[j for j in range(m//4+1,m//2+1) if gcd(j,m)==1]
    multipliers=[1]
    for s in [2]+S:
        multipliers += [a*s for a in multipliers]
    for x in range(1,m):
        if gcd(x,m)==1 and sum(m<4*(a*x*j%m)<3*m for a in multipliers for j in pos)%2:
            return x
    return None

if __name__=='__main__':
    check_chain()
    for sign in [1,-1]:
        c,_=projected_word(73,sign)
        assert c and c==W[sign*2%9]^W[sign*4%9]^W[sign*6%9]^W[sign*8%9]
        assert projected_word(73*521,sign)==(0,c)
        assert projected_word(73*5,sign)[0]==mul(c,1^W[sign%9])!=0
        print("Character",sign,"seed",c,"first edge and full rank extension passed")
    assert prime(293) and 293%73==1 and 293%5==3
    for m,S in [(73*521,[3]),(73*5,[293])]:
        x=actual_test(m,S)
        assert x is not None
        print("Autocorrelation test detected at level",m,"for S =",S,"at x =",x)

def disconnected_example():
    seed,isolated=73,1753
    assert isolated%seed==1 and prime(isolated)
    values=[]
    m=seed*isolated
    for sign in [1,-1]:
        c=0
        for j in range(m//4+1,m//2+1):
            if gcd(m,j)==1 and pow(j,(isolated-1)//2,isolated)==isolated-1:
                c^=W[sign*log[j%seed]%9]
        values.append(c)
    assert values==[22,22] and mul(*values)==48
    L=[isolated,seed]
    for p in [4297,4937,22073,33289,60617]:
        assert prime(p) and p%16==9 and pow(p,8,73)==1
        assert all(pow(p,(s-1)//2,s)==(s-1 if s==L[-1] else 1) for s in L)
        L.append(p)
    print("Disconnected seed residual and edges checked")
if __name__=='__main__':
    disconnected_example()
