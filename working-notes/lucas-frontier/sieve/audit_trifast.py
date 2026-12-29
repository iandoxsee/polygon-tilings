"""Direct projections, transported endpoints and small-prime exhaustion.
Python 3.10+, SymPy. Run with assertions enabled from the sieve directory.
"""
from math import gcd
from random import Random
from sympy import divisors, primerange, jacobi_symbol
from audit_transport import tests, floors, target

L,R=60,120


def pair(m,q,c,k,d):
    """Unfiltered Jacobi sign contribution along multiples of d."""
    return [floors(q,c*d*a*pow(b,-1,q),k//d)^floors(q,c*d,k//d)
            for a,b in tests]


def word(m,q,c,k):
    vec=[0]*len(tests)
    for d in divisors(m):
        x=pair(m,q,c,k,int(d))
        vec=[a^b for a,b in zip(vec,x)]
    vec[0]=sum(k//d-k//(d*q) for d in divisors(m))%2
    return vec


def lift_endpoint(m,q,c,V,C,B):
    coarse=L*B//q
    u=L*c*B//q
    u0=coarse*C+(u-coarse*C)%(L*R)
    low=(V*u0+L*C-1)//(L*C)
    b=low+(B-low)%(m*R)
    assert L*b//V == coarse and L*C*b//V==u0
    assert 2*b<m*V
    return b


def audit():
    rnd=Random(999133)
    total=0
    for m in [3,5,7,15,21,35]:
        for _ in range(75):
            p=2*rnd.randrange(1,10**12)+1
            e=rnd.choice([1,-1])
            c=rnd.choice([2,6,10,7230,4*rnd.randrange(10**16)+2])
            q=m*p*c+e
            if gcd(q,L)!=1:
                continue
            C=L*R+c%R
            V=m*C*(L*R+p%R)+e
            assert gcd(V,m*R)==1 and target(q)==target(V)
            assert jacobi_symbol(2,q)==jacobi_symbol(2,V)
            for k in [0,q-1,q,q+1,m*q//2,rnd.randrange(m*q//2+1)]:
                b=lift_endpoint(m,q,c,V,C,k)
                a=(V*(L*k//q)+L-1)//L
                a+=(k-a)%(m*R)
                assert 2*a<m*V
                assert word(m,q,c,k)==word(m,V,C,b)
                assert word(m,q,pow(m,-1,q),k)==word(m,V,pow(m,-1,V),a)
                total+=1
    print('transfers checked, both prefixes',total)


def direct():
    checks=0
    rng=Random(776)
    for q in primerange(121,700):
        e=(-1)**(q//2+1)
        for p in primerange(5,100):
            h=p*3
            if (q-e)%h: continue
            c=(q-e)//h
            for k in [q-1,q,q+1,rng.randrange(h*q//2+1)]:
                A=k//p
                B=min(k%(3*q), 3*q-1-k%(3*q))
                a=word(3,q,pow(3,-1,q),A)
                b=word(3,q,c,B)
                s=pow(h,-1,q)
                if not s%2:s+=q
                for i,(num,den) in enumerate(tests):
                    r=(-1 if i==0 else num*pow(den,-1,q))%q
                    if not r%2:r+=q
                    val=sum((s*r*j)//q+(s*j)//q for j in range(1,k+1)
                            if gcd(j,h*q)==1)%2
                    assert val==a[i]^b[i]
                    checks+=1
    print('top projections checked',checks)


def small():
    count=0
    for q in primerange(5,241):
        for p in primerange(5,q):
            if (q+(-1)**(q//2))%(3*p): continue
            count+=1
            full=[int(2*pow(r,-1,q)>q)^int(int(jacobi_symbol(r,q))<0)
                  for r in range(1,q)]
            c=(q+(-1)**(q//2))//(3*p)
            words=[]
            for d in [pow(3,-1,q),c]:
                if not d%2:d+=q
                v=[0]*(q-1)
                seen={tuple(v)}
                for j in range(1,3*q//2+1):
                    if j%3==0:continue
                    for r in range(1,q):
                        v[r-1]^=(((r if r%2 else r+q)*d*j//q)+d*j//q)%2
                    seen.add(tuple(v))
                words.append(seen)
            assert all(tuple(t^x for t,x in zip(full,row)) not in words[1]
                       for row in words[0]),(p,q)
    print('small pairs eliminated',count)


if __name__=='__main__':
    small()
    direct()
    audit()
