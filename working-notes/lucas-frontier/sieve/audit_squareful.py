"""Direct signs and inverse bits vs. the reduced equations in squareful.md."""
from math import gcd, isqrt


def check(m,s):
    N = m*s
    h = m//2
    divs = [d for d in range(1,m+1) if m%d == 0]
    assert m%2 == 1 and s%m == 0 and s%2 == 1
    assert len(divs)>=4 and all(m%(i*i) for i in range(2,isqrt(m)+1))
    assert all(s%p or m%p==0 for p in range(2,s+1) if all(p%j for j in range(2,isqrt(p)+1)))
    def reference(r):
        return sum(2*pow(r,-1,N//w)>N//w for w in divs)%2
    dirs = (1,-1,2,-2)
    labels = [(-pow(x,-1,m))%m for x in dirs]
    labels = [a+m if a%2 else a for a in labels]
    r = [1+a*s for a in labels]
    t = [2*z+N for z in r]
    J = [reference(z) for z in r]
    L = [reference(z)^j for z,j in zip(t,J)]
    assert J == [0,1,1,0] and L == [1,1,0,0]

    # Each bit represents a residue in the partial sums.
    A = [[0] for _ in dirs]
    O = [[0] for _ in dirs]
    for i,x in enumerate(dirs):
        for u in range(1,h+1):
            A[i].append(A[i][-1] ^ ((1<<(u*x%m)) if gcd(u,m)==1 else 0))
            y = 2*u-1
            O[i].append(O[i][-1] ^ ((1<<(y*x*pow(2,-1,m)%m)) if gcd(y,m)==1 else 0))
    F = [0]*4
    G = [0]*4
    low = [0]*4
    dbl = [0]*4
    eligible = 0
    for k in range(N//2+1):
        if gcd(k,m) == 1:
            for i in range(4):
                F[i] ^= (r[i]*k//N)%2
                G[i] ^= (t[i]*k//N)%2
                low[i] ^= (((labels[i]+m)*k//m)+(k//m))%2
                dbl[i] ^= (((2*labels[i]+m)*k//m)+(k//m))%2
        b = k%m
        d = k//s
        l = (2*k+s)//(2*s)
        band = (1<<(b+1))-1
        end = (1<<(h+1))-1
        # Subtract the lower level that need not vanish at an arbitrary cutoff.
        vals = [F[i]^low[i]^((A[i][d]&band).bit_count()%2) for i in range(4)]
        assert len(set(vals))==1
        sums = [F[i]^G[i]^low[i]^dbl[i]^((O[i][l]&(end^band)).bit_count()%2)
                for i in range(4)]
        assert len(set(sums))==1
        if any(low+dbl):
            continue
        eligible += 1
        assert F!=J or [a^b for a,b in zip(F,G)]!=L
    return N//2+1,eligible


if __name__ == '__main__':
    assert __debug__
    cases = [(m,m) for m in (15,21,33,35,39,51,55,77,105,165,231,385)]
    cases += [(15,45),(15,75),(21,147),(35,175),(105,315)]
    result = [check(m,s) for m,s in cases]
    print("cases, all cutoffs, lower-compatible",len(cases),*map(sum,zip(*result)))


def even(m,N):
    D = N//(2*m)
    assert N%(4*m*m)==0 and m%2==1
    assert all(D%p or (2*m)%p==0 for p in range(2,isqrt(N)+1)
               if all(p%j for j in range(2,isqrt(p)+1)))
    ds = [j for j in range(1,m+1) if not m%j]
    assert len(ds)>=4 and all(m%(i*i) for i in range(2,isqrt(m)+1))
    X = [1,2*m-1,m+2,m-2]
    aa = [(-pow(x,-1,2*m))%(2*m) for x in X]
    R = [1+a*D for a in aa]
    targets = [sum(N<4*(w*pow(r,-1,N)%N)<3*N for w in ds)%2 for r in R]
    assert targets == [1,1,0,0]
    table = [[0] for x in X]
    for i,x in enumerate(X):
        for j in range(1,m):
            table[i].append(table[i][-1]^((1<<(x*j%(2*m))) if gcd(j,2*m)==1 else 0))
    F = [0]*4
    lower = [0]*4
    neg = character = 0
    for k in range(N//2):
        if gcd(k,2*m)==1:
            neg ^= 1
            character ^= ((2*m+1)*k//(4*m)+k//(4*m))%2
            for i in range(4):
                F[i] ^= (R[i]*k//N)%2
                lower[i] ^= ((aa[i]*k//(2*m)) + k//(2*m))%2
        b = k%(2*m)
        c = min(b,2*m-1-b)
        d = k//D
        mask = (1<<(b+1))-1
        assert len({F[i]^lower[i]^((table[i][d]&mask).bit_count()%2) for i in range(4)})==1
        assert neg or character or any(lower) or F!=targets
        if k<2*m:
            U = [j for j in range(1,c+1) if gcd(j,2*m)==1]
            assert len(U)%2==neg and sum(j%4==3 for j in U)%2 == character
    return N//2


if __name__ == "__main__":
    cases = [(m,4*m*m) for m in (15,21,33,35,39,51,55,77,105,165,231)]
    cases += [(15,8*15*15),(15,4*15*45),(21,32*21*21),(105,8*105**2)]
    print("even cases, cutoffs",len(cases),sum(even(m,N) for m,N in cases))
