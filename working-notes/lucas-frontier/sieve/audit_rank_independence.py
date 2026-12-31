"""Evaluate the joint residue test at actual ranks. Python standard library."""
from math import gcd, isqrt

D = 49 * 43
pairs = [(1, 17), (3, 3), (5, 17), (9, 7)]
def logs(m):
    return {pow(3, k, m): k for k in range(42)}
u, v = logs(49), logs(43)
assert len(u) == len(v) == 42
z = [1]
for _ in range(62):
    x = z[-1] << 1
    z.append(x ^ (67 if x >= 64 else 0))
Z = z[::3]
assert len(set(z)) == 63

def exponents(g):
    return tuple((a*u[g%49] + b*v[g%43]) % 21 for a,b in pairs)

def reading(gs):
    out = [0]*4
    for g in gs:
        for i, e in enumerate(exponents(g)):
            out[i] ^= Z[e]
    return tuple(out)

units = [g for g in range(1, D//2+1) if gcd(g, D) == 1]
negative = [g for g in units if 3*g > D]
assert reading(negative) == (0,0,0,0)
required = {reading((2*h*pow(3*g, -1, D))%D for g in negative) for h in units}
assert len(required) == 441 and (0,0,0,0) not in required

def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))

def trace(x,k,q):
    # eta_k from x = eta_1 by doubling.
    a,b = 2,x
    for digit in bin(k)[2:]:
        ab = (a*b-x)%q
        a,b = ((a*a-2)%q,ab) if digit=='0' else (ab,(b*b-2)%q)
    return a

def rank(P,Q,q):
    # This direct recurrence is only for the small demonstration primes.
    assert Q*(P*P-4*Q)%q
    a,b = 0,1
    for j in range(1,q+2):
        if not b:
            return j
        a,b = b,(P*b-Q*a)%q
    raise AssertionError

def test(q,x):
    assert prime(q) and trace(x,D,q)==2
    assert all(trace(x,D//p,q)!=2 for p in [7,43])
    def bit(g):
        # u_3 = 1 + eta_1, also works at inert roots.
        t = pow(1+trace(x,g,q),(q-1)//2,q)
        assert t in (1,q-1)
        return t==q-1
    label = reading(g for g in units if bit(g))
    return label, label != (0,0,0,0) and label not in required

if __name__ == '__main__':
    for sign in [1,-1]:
        for j in range(2,200,2):
            q = j*D+sign
            if not prime(q): continue
            for P,Q in [(1,2),(3,5),(1,3),(2,-1),(1,-1)]:
                H = rank(P,Q,q)
                if H%D: continue
                x = trace((P*P*pow(Q,-1,q)-2)%q,H//D,q)
                label, passed = test(q,x)
                assert passed and test(q,trace(x,2,q))[1]
                print(f'q={q}, P={P}, Q={Q}, H={H}, eta={x}, vector={label}, n={H*q}')
                break
            else: continue
            break
        else: raise AssertionError
