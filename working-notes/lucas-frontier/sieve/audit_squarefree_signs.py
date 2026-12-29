"""Finite checks for squarefree-signs.md. Standard Python 3, assertions enabled."""
from functools import lru_cache
from math import gcd, isqrt, prod


@lru_cache(None)
def factors(n):
    fs = {}
    q = 2
    while q*q <= n:
        while n % q == 0:
            n //= q
            fs[q] = fs.get(q,0)+1
        q += 1
    if n > 1:
        fs[n] = 1
    return fs


@lru_cache(None)
def divisors(n):
    return [d for d in range(1,n) if n % d == 0]


def monic_divide(f, g):
    assert g[-1] == 1
    f = list(f)
    h = [0]*(len(f)-len(g)+1)
    for i in reversed(range(len(h))):
        c = f[i+len(g)-1]
        h[i] = c
        for j,t in enumerate(g):
            f[i+j] -= c*t
    assert not any(f)
    return h


@lru_cache(None)
def trace_polynomial(m):
    # Start with all nonidentity mth roots in opposite pairs.
    # Use X = z+1/z and the recurrence for z^i+z^(-i).
    total = [1]+[0]*(m//2)
    a, b = [2], [0,1]
    for i in range(m//2):
        for j,t in enumerate(b):
            total[j] += t
        c = [0]+b
        for j,t in enumerate(a):
            c[j] -= t
        a, b = b, c
    for d in divisors(m):
        if d>1:
            total = monic_divide(total,trace_polynomial(d))
    return total


def homogeneous_part(m,D,M):
    c = trace_polynomial(m)
    r = (len(c)-1)//2
    assert len(c)==2*r+1 and c[-1]==1 and abs(c[-2])==1 and c[0]==1
    u = sum(c[2*i]*D**i*M**(r-i) for i in range(r+1))
    v = sum(c[2*i+1]*D**i*M**(r-1-i) for i in range(r))
    return u,v


def T(j,P,Q):
    a,b = 0,1
    for i in range(j):
        a,b = b,P*b-Q*a
    return a


def prime_part(P,m,D,M,twist):
    h = (m-1)//2
    if not twist:
        return T(h+1,P,M), T(h,P,M), 1
    # Alternate the two scaled recurrences to avoid irrational values.
    first, second = [0,1], [2,1]
    for j in range(2,h+2):
        first.append(D**(j%2)*first[-1]-M*first[-2])
        second.append(D**((j-1)%2)*second[-1]-M*second[-2])
    return (second[h+1],second[h],D-4*M) if h%2 else (first[h+1],first[h],1)


def test(P,Q,m,j,C):
    delta = P*P-4*Q
    D = (P*P,delta,P*P*delta)[j]
    M = (Q,-Q,-Q*Q)[j]
    b = factors(abs(M))[2]
    N = abs(M)*D//(2**b)
    assert D%8==1 and N%2==1
    if len(factors(m))==1:
        u,v,scale = prime_part(P,m,D,M,j)
        D0 = D if j else 1
    else:
        u,v = homogeneous_part(m,D,M)
        D0,scale = D,1
    Y2 = scale*C
    assert Y2 == u*u-M*D0*v*v
    assert u%2 and v%2 and gcd(u,Y2)==1
    assert M<0 or u>0
    w = pow(P,(m-1)//2,8) if j==0 and m==next(iter(factors(m))) else 1
    if b>2:
        assert u%8==w
    H = {1}
    for q,a in factors(N).items():
        if a%2:
            H |= {h*q%8 for h in H}
    if M>0:
        allowed = {h*(1+2**(b-2)*N)%8 for h in H}
    else:
        allowed = {s*h*(1-2**(b-2)*N)%8 for h in H for s in (-1,1)}
    predicted = b==2 or w not in allowed
    additional = False
    if j==0 and Q<0 and b==3 and isqrt(abs(Q)//8)**2==abs(Q)//8:
        if len(factors(m))>=2:
            assert u%3==1 and M*D*v%3==0
            additional = True
        elif (Q%3 and P%3 and P%24 not in (1,23)) or (Q%3==0 and P%24 not in (7,17)):
            additional = True
    if predicted or additional:
        while True:
            g = gcd(C,2**j*m)
            if g==1:
                break
            C //= g
        assert isqrt(C)**2!=C, (P,Q,m,j)
    return predicted,additional


def check_five():
    count = 0
    for P in range(5):
        for Q in [2,3]:
            for p,k in [(3,2),(3,3),(3,4),(7,1),(7,2),(11,1),(19,1),(23,2)]:
                s = p**(k-1)
                Z = (2*T(s+1,P,Q)-P*T(s,P,Q))%5
                M = pow(Q,s,5)
                assert T(p,Z,M)%5 in (2,3)
                count += 1
    print('Residue checks modulo five',count)


def main():
    check_five()
    for P,Q,n,y in [(19,72,3,17),(37,144,3,35),(3,-16,3,5),(5,-144,3,13),
                    (1,-8,3,3),(3,-8,5,19),(7,-72,3,11)]:
        assert gcd(P,Q)==1 and P*P>4*Q and T(n,P,Q)==y*y
    ms = [m for m in range(3,120,2) if max(factors(m).values())==1] + [165,385]
    cases = [(P,Q) for P in range(1,50,2)
             for b in (2,3,4) for a in (1,3,5,7,9,11,15,25,49)
             for Q in (a*2**b,-a*2**b) if gcd(P,Q)==1 and P*P>4*Q]
    total = criterion = three = offindex = 0
    for P,Q in cases:
        indices = [m*2**j for m in ms for j in range(3 if Q%8 else 2)]
        seq = [0,1]
        for i in range(2,max(indices)+1):
            seq.append(P*seq[-1]-Q*seq[-2])

        @lru_cache(None)
        def cyclo(n):
            C,r = divmod(seq[n],prod(cyclo(d) for d in divisors(n)))
            assert not r
            return C

        for m in ms:
            for j in range(3 if Q%8 else 2):
                a,b = test(P,Q,m,j,cyclo(m*2**j))
                total += 1
                criterion += a
                three += b
                offindex += a or b
    print('Coefficient pairs',len(cases),'identities',total,'mod 8 passes',criterion,
          'mod 3 passes',three,'off-index checks',offindex)


if __name__=='__main__':
    assert __debug__
    main()
