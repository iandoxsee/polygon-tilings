"""Direct checks of translated sums and a nonvacuous example. Python 3.10+ and SymPy. Run without -O."""
from math import isqrt
from collections import Counter
from multiprocessing import Pool
import audit_sparse_steps as sparse


def prime(n):
    return n > 1 and all(n%d for d in range(2,isqrt(n)+1))


def overlap(p,J,v):
    return sum(min(v*x%p,-v*x%p)<=J for x in range(1,J+1))


def trial(p,q,e,J,t,b):
    # Sweep K to avoid recomputing the full sine sum at each cutoff.
    L=J*q
    R=min((J+1)*q-1,p*q//2)
    columns={}
    for j in range(2,2*p,2):
        u=j*q+b
        if u%p==0:
            continue
        v=-pow(j,-1,p)%p
        s=0
        w=(v-e*pow(3,-1,p))%p
        for x in range(1,R+1):
            if x%p and x%q:
                s^=(u*x//(p*q))%2
            if x<L or x%p!=t:
                continue
            if b==1:
                pred=overlap(p,J,v)
            else:
                pred=sum(p<3*(a*w%p)<2*p for a in range(1,3*x//q+1) if a%3)
                target=J if e==1 else p-1-J
                # The orientation correction includes multiples of three.
                pred+=sum((y<=t) != (y<=target)
                          for a in range(1,3*x//q+1) if (y:=v*a%p))
            bit=(s+pred)%2
            assert bit==columns.setdefault(x,bit),(p,q,e,J,t,b,j,x)
    return len(columns)*(p-2)


def bits_gcd(a,b):
    while a and b:
        if a<b:
            a,b=b,a
        a ^= b << (a.bit_length()-b.bit_length())
    return a|b


def example():
    for p in range(20001,30000,2):
        if not prime(p):
            continue
        h=p//2
        odd=h
        while odd%2==0:
            odd//=2
        z=1
        for j in range(odd):
            if z==odd-1:
                break
            z=2*z%odd
        else:
            continue
        q=next((c*p+e for c in range(10,101,2) if c%3 and c%8
                for e in (-1,1) if prime(c*p+e)),None)
        if not q:
            continue
        for g in range(3,100,2):
            x=1
            signature=0
            for i in range(h):
                s,x=divmod(g*x,p)
                signature |= (s%2)<<i
                if x in (1,p-1):
                    break
            if i==h-1 and x==p-1:
                if bits_gcd(signature,1|(1<<h))==1:
                    return p,q,g,j
                break
    raise AssertionError


def spanning_end(A,degree):
    # Need 33 disjoint sets of ROW INDICES, each spanning the quotient.
    piv={}
    blocks=0
    for x in range(1,len(A)-9):
        row=A[x]^A[x+9]
        while row:
            i=row.bit_length()
            if i in piv:
                row^=piv[i]
            else:
                piv[i]=row
                if len(piv)==degree:
                    blocks+=1
                    if blocks==33:
                        return x
                    piv.clear()
                break
    raise AssertionError((len(A),degree,blocks))


def certify(p):
    g=int(sparse.primitive_root(p))
    if g%2==0:
        g+=p
    G=sparse.divisor(p,g)
    degree=G.bit_length()-1
    if degree==0:
        return "full",0,degree
    if (p-1)//sparse.period(G,p//2)>=128:
        return "period",0,degree
    end=spanning_end(sparse.columns(p,g,G),degree)
    return "rows",end,degree


def verify():
    primes=[p for p in sparse.ps if 20000<=p<=104976]
    with Pool(4) as pool:
        out=list(pool.imap(certify,primes,8))
    types,ends,degrees=zip(*out)
    print("primes, cases:",len(primes),sorted(Counter(types).items()))
    print("max last row, degree:",max(ends),max(degrees))


if __name__=="__main__":
    n1=n3=wrong=0
    for p in (5,7,11,13,17,19):
        for c in range(2,21,2):
            for e in (-1,1):
                q=c*p+e
                if not prime(q):
                    continue
                for J in range(p//2+1):
                    t=J if e==1 else p-1-J
                    if 0<J<p//2:
                        n1+=trial(p,q,e,J,p-1-t,1)
                    if c%3:
                        n3+=trial(p,q,e,J,t,3)
                        if t!=p-1-t:
                            wrong+=trial(p,q,e,J,p-1-t,3)
    print("one-step, three-step aligned and reversed:",n1,n3,wrong)
    print("p, q, primitive root, inversion exponent:",example())
    verify()
