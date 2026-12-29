"""Exact weights for the uniform test. Requires Python 3.10+ and SymPy."""
from sympy import primerange, primitive_root, factorint


def capacity(p):
    h=p//2
    n=h&-h
    m=h//n
    mask=(1<<(2*h))-1
    v=int(primitive_root(p))
    labels=[1]
    for i in range(1,2*h):
        labels.append(labels[-1]*v%p)
    idx={u:i for i,u in enumerate(labels)}

    def T(b,r):
        i=idx[r%p]
        return (b>>i) | ((b<<(2*h-i))&mask)

    def primitive(b):
        for ell in factorint(m):
            b ^= T(b,labels[2*h//ell])
        return b

    H=primitive(int(''.join(str(int(x>h)) for x in labels[::-1]),2))
    I=primitive(int(''.join(str(int(labels[-i]>h)) for i in reversed(range(2*h))),2))
    U=I^T(I,2)
    allowed=(0,mask,mask//3,2*(mask//3))

    def budget(X,limit,space):
        """Largest w <= limit with (1+T_z)^w X outside space, or -1."""
        if X in space:
            return -1
        if limit==0:
            return 0
        w=0
        for i in reversed(range(limit.bit_length())):
            if w+(1<<i)<=limit:
                updated=X^T(X,labels[m<<i])
                if updated not in space:
                    X=updated
                    w+=1<<i
        return w

    best=budget(U,n-1,(0,mask))
    if best<0:
        return n,0
    S=O=V=0
    for g in range(h):
        for e in (0,1):
            if e:
                O ^= T(H,g-h)
                V ^= T(I^S,g-h)
            if g>0:
                best=budget(V,best,allowed)
                if best<0:
                    return n,0
        S ^= T(H,g+1)
        V ^= T(U^O,g+1)
    return n,best+1


def independent(p):
    """Form convolutions at actual residues and divide by Phi_m modulo two."""
    from sympy import Poly, Symbol, cyclotomic_poly
    from functools import lru_cache

    h=p//2
    n=h&-h
    m=h//n
    v=int(primitive_root(p))
    # Use the inverse generator to vary the encoding independently.
    points=[pow(v,j,p) for j in range(p-1)]
    X=Symbol('X')
    cyclo=Poly(cyclotomic_poly(m,X),X,modulus=2)
    divisor=sum((int(c)%2)<<i for i,c in enumerate(reversed(cyclo.all_coeffs())))

    def mult(word):
        if not word:
            return 2*n
        count=0
        while count<2*n:
            q=0
            while word.bit_length()>=divisor.bit_length():
                j=word.bit_length()-divisor.bit_length()
                q ^= 1<<j
                word ^= divisor<<j
            if word:
                break
            word=q
            count+=1
        return count

    @lru_cache(None)
    def shifted(a,inverted):
        if inverted:
            return sum((pow(a*x,-1,p)>h)<<i for i,x in enumerate(points))
        return sum((a*x%p>h)<<i for i,x in enumerate(points))

    best=2*n-int(m==1)-mult(shifted(1,True)^shifted(2,True))
    for g in range(1,h):
        for e in (0,1):
            word=0
            for i in range(1,g+1):
                word ^= shifted(i,True)^shifted(2*i%p,True)
            for j in range(-h,-h+g+e):
                word ^= shifted(j%p,True)
                for i in range(1,g+1):
                    word ^= shifted(i*j%p,False)
            best=min(best,2*n-2*int(m==1)-mult(word))
    assert capacity(p)==(n,max(0,best)),(p,n,best)


if __name__=='__main__':
    for p in primerange(7,258):
        independent(p)
    print("independent multiplicities checked through 257")
    exceptions=[]
    count=0
    for p in primerange(7,5001):
        n,c=capacity(p)
        if c!=n:
            exceptions.append((p,n,c))
        count+=1
    print("primes",count,"full threshold",count-len(exceptions))
    print("exceptions (p, n, threshold)",exceptions)
