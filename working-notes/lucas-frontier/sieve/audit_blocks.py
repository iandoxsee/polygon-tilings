"""Exact floor checks for block-reflection.md and prime examples for tree_extension.md.
Run with Python 3.10+ and assertions enabled. Extensive use of Astra 6.3.
"""
from itertools import combinations
from math import gcd, prod, isqrt

def prime(n):
    return n>=2 and all(n%p for p in range(2,isqrt(n)+1))

def high(p):
    return (p%32==17 and prime(p) and pow(3,(p-1)//2,p)==p-1
            and pow(18,(p-1)//8,p)==1)

def chain(n):
    path=[17]
    while len(path)<n:
        t=path[-1]+1
        t+=(9-t)%16
        while not (prime(t) and all((pow(t,(p-1)//2,p)==p-1)==(p==path[-1])
                                    for p in path)):
            t+=16
        path.append(t)
    return path

def upper(k):
    return [j for j in range(k//4+1,k//2+1) if gcd(j,k)==1]

def reflect():
    # Include every split up to complement. Always check the first mismatch
    # directly rather than relying on projective transformations.
    count=wide=0
    for k in range(15,4001,2):
        ps=[p for p in range(3,k+1,2) if k%p==0 and prime(p)]
        if len(ps)<2 or prod(ps)!=k:continue
        js=upper(k)
        for i in range(len(ps)-1):
            for rest in combinations(ps[1:],i):
                a=ps[0]*prod(rest)
                b=k//a
                s=(1-2*b*pow(b,-1,a))%k
                assert s%a==a-1 and s%b==1
                assert any(sum(2*x*j*s//k-2*x*j//k for j in js)%2
                           for x in range(1,k)),(a,b)
                count+=1
                wide+=1<i+1<len(ps)-1
    return count,wide

def example(a,b):
    A,B=prod(a),prod(b)
    k=A*B
    assert all(high(p) for p in a) and all(prime(r) and r%4==3 for r in b)
    odd=prod((p-1)//16 for p in a)
    e=odd*pow(odd,-1,16)
    # g projects 3 onto the part of order a power of two at A.
    g=(1+B*((pow(3,e,A)-1)*pow(B,-1,A)%A))%k
    assert pow(g,8,A)==A-1 and g%B==1
    u=g if g%2 else g+k
    js=upper(k)
    shifts=[1,2] if B%3==0 else [1,2,3,6]
    for x in range(1,k):
        bits=[sum(x*h*j*u//k-x*h*j//k for j in js)%2 for h in shifts]
        if sum(bits)%2:
            print('K, x, u, bits',k,x,u,bits)
            return
    raise AssertionError((a,b))

if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    print('Splits, including wide splits',reflect())
    print('First high primes',[p for p in range(5,5001) if high(p)])
    print('Path',chain(9))
    example([17],[7])
    example([17],[19])
    example([17,1361],[7])
    example([17,1361],[3,7])

# Fast doubling using U_{2k} and U_{2k+1}.
def term(p,q,n):
    a,b=0,1
    for bit in bin(n)[2:]:
        c,d=a*(2*b-p*a),b*b-q*a*a
        a,b=(c,d) if bit=='0' else (d,p*d-q*c)
    return a

def witness(p,q,factors):
    n=prod(factors)
    w=abs(term(p,q,n))
    assert w
    for z in [p*p-4*q]+[term(p,q,n//r) for r in set(factors)]:
        while (d:=gcd(w,z))>1:w//=d
    assert isqrt(w)**2!=w,(p,q,n)

if __name__=='__main__':
    runs=0
    for factors in [[17,7],[17,19],[17,7,7],[17,17,7],[17,41],
                    [17,41,89],[17,1361,7],[17,1361,3,7]]:
        for p,q in [(4,3),(2,-3),(10,3)]:
            witness(p,q,factors)
            runs+=1
    print('Direct recurrence checks',runs)
