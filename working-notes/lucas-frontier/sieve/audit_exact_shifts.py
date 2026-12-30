"""Compare the shifts with the original floors, without assuming failure."""
from math import isqrt


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def divisors(n):
    return [d for d in range(2, n + 1, 2) if not n % d]


def audit(p, q, b, tau, D):
    h = p // 2
    H = 2*p*b // D
    C = (b*h + sum(p*b-D*i//2 for i in range(1,H+1) if i % p)) % 2

    def W(x):
        return abs((x + h) % p - h) % 2

    G = [sum(W(i*y*(h+1)) for i in range(1,H+1)) % 2 for y in range(p)]
    F = [(C + G[y] + G[(y+D)%p]) % 2 for y in range(p)]
    X = 2*p*b-tau
    toggle = q+tau == p*D and X < q
    T = p*X // q
    direct = []
    for k in range(1,p):
        r = (q+tau)//D + k*q
        y = pow(k,-1,p)
        raw = sum(r*x//(p*q) for x in range(1,2*p*b,2) if x % p)
        assert raw % 2 == F[y]
        if toggle:
            assert (r//p+r*X//(p*q)) % 2 == 1-(tau*k % p <= T)
        if r % p:
            direct.append(raw % 2)
    if D % p and H % p not in (0,h,p-1) and (q % p != tau % p or not C):
        assert any(direct)
    B = b & -b
    if D == 8*B and p % 8 in (1,7):
        assert C == 0 and any(direct)
    return int(toggle)


if __name__ == '__main__':
    count = toggles = 0
    for p in range(5,75,2):
        if not prime(p):
            continue
        for q in range(p+2,251,2):
            if not prime(q):
                continue
            for b in range(1,q//(2*p)+1):
                for tau in (-1,1):
                    for D in divisors(q+tau):
                        toggles += audit(p,q,b,tau,D)
                        count += 1
    print(count, 'shift tests including', toggles, 'special toggle tests')


def audit_window(p, q, b):
    X = 2*p*b
    M = (q+p)//(2*p)
    count = 0
    for j in range(q//X+1, min(2*q//X,p//2)+1):
        count += 1
        if all(sum((k*q+j)*x//(p*q) for x in range(1,X,2) if x%p) % 2 == 0
               for k in range(1,p) if (k*q+j)%p):
            assert abs(q-2*p*M)<j and M%j == 0
            assert (M//j - b*(p//2+1))%2 == 0
    return count


if __name__ == '__main__':
    print(sum(audit_window(p,q,b)
              for p in range(5,125,2) if prime(p)
              for q in range(p+2,501,2) if prime(q)
              for b in range(1,q//(2*p)+1)), 'single-layer tests')


def audit_three():
    count = 0
    for p in range(7,84,2):
        if not prime(p):
            continue
        for A in range(2,70):
            delta = 1 if A%2 else -1
            q = 2*p*A + delta
            if not prime(q):
                continue
            for b in range(1,A):
                if (A-b)%(4*(b&-b)):
                    continue
                if 2*A<=3*b and (p<17 or A%3==0):
                    continue
                X = 2*p*b + delta
                def mismatch(k):
                    r = k*q+3
                    raw = sum(r*x//(p*q) for x in range(1,2*p*b,2) if x%p)
                    return r%p and (raw+r*X//(p*q)+r//p)%2
                assert any(mismatch(k) for k in range(1,p))
                count += 1
    return count


if __name__ == '__main__':
    print(audit_three(), 'toggle exclusions')
