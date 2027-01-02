"""Check (1), its transformation to g and the complete sums (2).
Use F_p[Z]/(Z^2-aZ+1), including the split quadratic algebra.
No testing of the Lucas theorem or proof by enumeration is intended.
"""
from math import isqrt, sqrt
from numpy.fft import fft

def prime(p):
    return all(p % d for d in range(2, isqrt(p)+1))

def character(x,p):
    a = pow(x,(p-1)//2,p)
    return -1 if a == p-1 else a

def generator(p, split):
    size = p-split
    for a in range(p):
        if character(a*a-4,p) != split:
            continue
        table = [(1,0)]
        for k in range(size):
            b,c = table[-1]
            z = ((-c) % p, (b+a*c) % p)
            if z == (1,0):
                break
            table.append(z)
        if len(table)==size:
            return a,table
    raise ValueError(p,split)

def audit(p,split):
    a,table = generator(p, split)
    N = len(table)
    def mul(x,y):
        b,c = x
        u,v = y
        return (b*u-c*v)%p, (b*v+c*u+a*c*v)%p
    def sub(x,y):
        return (x[0]-y[0])%p, (x[1]-y[1])%p
    def add(x,y):
        return (x[0]+y[0])%p, (x[1]+y[1])%p
    peak = 0
    count = 0
    for j in range(1,N):
        # Independent direct evaluation in the quadratic algebra.
        den = sub(table[0], table[j])
        norm = mul(den,sub(table[0],table[-j]))
        assert norm[1]==0 and norm[0]!=0
        inv = mul((pow(norm[0],-1,p),0), sub(table[0],table[-j]))
        gs = [mul(sub(z,table[(j-k)%N]),inv) for k,z in enumerate(table)]
        assert all(not u[1] for u in gs)
        spectrum = fft([character(u[0],p) for u in gs])
        peak = max(peak, max(abs(spectrum))/sqrt(p))
        # U(1+2k) = sum of powers of lambda from -k to k.
        value = (1,0)
        for k in range(N):
            assert value == gs[-j*k%N]
            value = add(value, add(table[j*(k+1)%N],table[-j*(k+1)%N]))
        count += N
        assert peak <= 3+1/sqrt(p)+1e-9
    return count,peak

if __name__ == '__main__':
    for split,label in [(1,'split'),(-1,'inert')]:
        count = 0
        peak = 0
        for p in range(3,252,2):
            if prime(p) and p-split > 2:
                total,ratio = audit(p,split)
                peak = max(peak,ratio)
                count += total
        print(f'{label}: {count} algebra identities and Fourier coefficients, max normalized magnitude {peak:.8f}')
