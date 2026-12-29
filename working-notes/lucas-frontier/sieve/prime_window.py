"""Test the prime-level sign criterion. Python 3.10+ and SymPy."""
from math import gcd,prod
from itertools import combinations
from sympy import factorint,primerange,primitive_root


def mod(a,b):
    n=b.bit_length()
    while a.bit_length()>=n:
        a^=b<<(a.bit_length()-n)
    return a


def bgcd(a,b):
    while b:
        a,b=b,mod(a,b)
    return a


def filters(q):
    for c in (q-1,q+1):
        ps=[p for p,e in factorint(c).items() if e>=2]
        for k in range(1,len(ps)+1):
            for subset in combinations(ps,k):
                a=prod(subset)
                if a>2:yield a


def data(q):
    n=(q-1)//2
    g=int(primitive_root(q))
    if g%2==0:g+=q
    log=[-1]*(n+1)
    bits=bytearray((n+7)//8)
    x=1
    for i in range(n):
        log[min(x%q,q-x%q)]=i
        y=(x*g)%(2*q)
        if (x>q)!=(y>q):bits[i//8]|=1<<(i%8)
        x=y
    assert x==q-1 or x==2*q-1
    assert min(log[1:])>=0
    return bgcd(1|(1<<n),int.from_bytes(bits,'little')),log


def window(q,a,G,log):
    odd=a//gcd(2,a)
    piv={}
    for i in range(1,(q-1)//(4*a)+1,2):
        if i%odd==0:continue
        u=mod(1<<log[i],G)
        v=1
        while u:
            l=u.bit_length()
            if l not in piv:
                piv[l]=(u,v)
                break
            w,z=piv[l]
            u^=w
            v^=z
        if not u and v:return i
    return 0


def direct(q,a):
    # Odd lift of each multiplier. Each row has at most q-1 bits.
    mask=0
    lookup=[]
    for r in range(3,2*q,2):
        if r==q:continue
        val=int(pow(r,q//2,q)!=1)
        mask=mask*2+val
        lookup.append(r)
        if len(lookup)>=48 and mask:break
    row=0
    assert mask
    for j in range(1,a*q):
        if gcd(j,a*q)>1:continue
        u=0
        for r in lookup:u=(u<<1)|((r*j//q+j//q)%2)
        row^=u
        if row==mask:return j
    return None


def run(limit):
    n=full=short=largest=worst=0
    rest=[]
    for q in primerange(5,limit+1):
        fs=list(filters(q))
        if not fs:continue
        n+=1
        G,log=data(q)
        worst=max(worst,G.bit_length()-1)
        for a in fs:
            i=window(q,a,G,log)
            if i==1:full+=1
            elif i:short+=1
            else:rest.append((q,a,G.bit_length()-1))
            largest=max(largest,i)
    print('limit',limit,'primes',n,'pairs',full+short+len(rest))
    print('full',full,'short',short,'largest multiplier',largest,'maximum deficiency',worst)
    print('outside window (q, a, deficiency)',rest)
    print('unresolved (q, a, cutoff)',[(q,a,k) for q,a,_ in rest if (k:=direct(q,a)) is not None])


if __name__=='__main__':
    import sys
    run(int(sys.argv[1]) if len(sys.argv)>1 else 10000)
