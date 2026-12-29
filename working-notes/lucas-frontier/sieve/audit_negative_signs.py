"""Independent finite tests for negative-signs.md. Run with assertions enabled."""
from math import gcd, isqrt
from audit_branch_signs import factor


def lucas(P, Q, n):
    first, second = 0, 1
    for _ in range(n):
        first, second = second, P*second-Q*first
    return first


def assignments(Z, M, h, primes):
    eps = 1 if M % 2 and h % 2 else 2
    ds = [1]
    for q in primes:
        a = 1
        while M % (a*q) == 0:
            a *= q
        ds.extend([a*d for d in ds])
    keep = set()
    for d in ds:
        for q in primes:
            m = d if d % q else M//d
            if q == 2:
                if m*Z**h % 8 != 1:
                    break
            elif pow((2//eps)*m*Z**h,(q-1)//2,q) != 1:
                break
        else:
            keep.add(d)
    return keep


def check():
    kept = offindex = power2 = odd = 0
    for P in range(1,43):
        for Q in range(-90,0):
            if gcd(P,Q)!=1 or (P % 2 and Q % 4):
                continue
            factors = factor(-Q)
            q = min(factors,default=1)
            case1 = len(factors)==1 and q==2 and (P-Q)%8!=7
            case2 = (len(factors)==1 and q%4==3 and
                     pow(2*P,(q-1)//2,q)==1)
            for p,k in [(3,2),(3,3),(5,2),(5,3),(7,2),(11,2),(13,2)]:
                s = p**(k-1)
                Z = 2*lucas(P,Q,s+1)-P*lucas(P,Q,s)
                M = Q**s
                ds = assignments(Z,M,(p-1)//2,factors)
                if case1 or case2:
                    assert ds <= {1}
                if ds - {1}:
                    continue
                C, rem = divmod(lucas(P,Q,p*s),lucas(P,Q,s))
                assert not rem and C > 0 and C % 2 == 1
                assert isqrt(C)**2!=C, (P,Q,p,k)
                kept += 1
                if (P*P-4*Q) % p or Q % 4 in (0,3):
                    while C % p == 0:
                        C //= p
                    assert isqrt(C)**2!=C, (P,Q,p,k)
                    offindex += 1
                    power2 += case1
                    odd += case2
    print('Nonsquares', kept, 'off-index',offindex, 'power-of-two family',power2,
          'odd-prime family', odd)


def doubles():
    checked = {}
    for P in range(1,60):
        for Q in range(-120,121):
            delta = P*P-4*Q
            if (Q==0 or gcd(P,Q)!=1 or (P % 2 and Q % 4) or delta<=0):
                continue
            odd = set(factor(abs(Q))) - {2}
            if any(q % (4 if Q%2==0 else 8) != (3 if Q%2==0 else 7) for q in odd):
                continue
            for r,z in factor(delta).items():
                if isqrt(z)**2 == z:
                    continue
                if Q % 2 == 0 and r % 8 != 1:
                    break
                if any(pow(r,(q-1)//2,q) != 1 for q in odd):
                    break
            else:
                for j in (1,2,3):
                    if j==1 and (Q<0 or (isqrt(Q)**2!=Q and Q&(Q-1))):
                        continue
                    for p,k in ((3,2),(3,3),(5,2),(7,2),(11,2),(13,2)):
                        s = 2**(j-1)*p**(k-1)
                        L = 2*lucas(P,Q,s+1)-P*lucas(P,Q,s)
                        M = -Q**s
                        Lp = 2*lucas(P,Q,s*p+1)-P*lucas(P,Q,s*p)
                        C, r = divmod(Lp,L)
                        assert not r and C>0 and C%2
                        while C%p==0:
                            C //= p
                        assert isqrt(C)**2!=C, (P,Q,p,k,j)
                        key = (Q%2,j)
                        checked[key] = checked.get(key,0)+1
    print('Even-index checks by parity of Q and exponent of 2', checked, sum(checked.values()))



def positive():
    count = 0
    for P in range(1,78):
        for Q in range(2,min(180,(P*P+3)//4)):
            if gcd(P,Q)!=1:
                continue
            factors = factor(Q)
            if len(factors)!=1 or Q==2:
                continue
            q = min(factors)
            for p in (3,5,7,11,13,17):
                for s in (1,p):
                    h = (p-1)//2
                    if q==2:
                        b = Q.bit_length()-1
                        Z = P if s==1 else P-Q
                        if b*s>=3 and (Z**h-1-2**(b*s-2))%8==0:
                            continue
                    else:
                        if P%2 or p%4!=3 or pow(2*P,(q-1)//2,q)!=q-1:
                            continue
                        if (P*P-4*Q)%p==0 and Q%4!=3:
                            continue
                    C,r = divmod(lucas(P,Q,s*p),lucas(P,Q,s))
                    assert not r
                    while C % p==0:
                        C //= p
                    assert isqrt(C)**2!=C, (P,Q,p,s)
                    count += 1
    print('Positive product checks',count)



if __name__ == '__main__':
    assert __debug__
    check()

    doubles()
    positive()
