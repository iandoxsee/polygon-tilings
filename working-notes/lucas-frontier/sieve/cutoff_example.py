"""An actual coefficient pair for each parity of the index in the L=4 example.
Reproduce with mpmath and SymPy. No factorization of a Lucas term is required.
"""
from math import prod, gcd
from sympy import isprime
from mpmath import mp, iv

ps = (769, 25601, 649678849)
q = 5653329084826908601
h = prod(ps)
k = 32382005954290149265831858209641081
N = h*q
assert all(isprime(p) for p in (*ps, q)) and (q+1)%(2*h)==0


def trace(t, n):
    """If z + 1/z = t, return z^n + 1/z^n modulo q."""
    x, y = 2, t
    for bit in bin(n)[2:]:
        a, b, c = (x*x-2)%q, (x*y-t)%q, (y*y-2)%q
        x, y = (a,b) if bit=='0' else (b,c)
    return x


def term(P, Q, n):
    """Matrix powering to check first appearances independently."""
    def mul(A,B):
        a,b,c,d=A
        e,f,g,j=B
        return tuple(v%q for v in (a*e+b*g,a*f+b*j,c*e+d*g,c*f+d*j))
    A, B = (1,0,0,1),(P,-Q,1,0)
    while n:
        if n%2:
            A=mul(A,B)
        B=mul(B,B)
        n//=2
    return A[2]


def example(beta):
    H = h*2**beta
    divisors = (*ps,2) if beta else ps
    for seed in range(3,1000):
        t = trace(seed,(q+1)//H)
        if trace(t,H)==2 and all(trace(t,H//p)!=2 for p in divisors):
            break
    else:
        raise AssertionError("No generating trace")
    P = 3**80
    residue = P*P*pow(2+t,-1,q)%q
    mp.dps = iv.dps = 120
    mid = mp.pi*(2*k+1)/(2*N)
    trig = mp.sin if beta else mp.cos
    approx = int((P/(2*trig(mid)))**2)
    Q = approx+(residue-approx)%q
    Q += q*((2+4*beta-Q)%8)
    if Q%3==0:
        Q += 8*q
    assert Q%8==2+4*beta and gcd(P,Q)==1 and P*P<4*Q
    assert term(P,Q,H)==0
    assert all(term(P,Q,H//p)!=0 for p in divisors)
    # Verify the angle via monotonicity at two rational multiples of pi.
    # The search above uses rounded midpoints. Only the interval bounds matter.
    trig = iv.sin if beta else iv.cos
    def bound(j):
        return 4*Q*trig(iv.pi*j/N)**2-P*P
    if beta:
        assert bound(k)<0 and bound(k+1)>0
    else:
        assert bound(k)>0 and bound(k+1)<0
    for j in (k,k+1):
        assert 0<((q-1)*j)%(2*N)<N<((q+1)*j)%(2*N)
    assert (q+1)*(k+1)//(2*N)==(q-1)*k//(2*N)
    print("beta",beta,"first index",H,"cutoff",k)
    print("P",P,"Q",Q)



def adaptive():
    # Re-evaluate the largest-prime projection outside the five original tests.
    from variable import floors
    ds=[1]
    for p in ps:
        ds += [p*d for d in ds]
    for r in (h,2*h,3):
        bit=0
        for d in ds:
            step=pow(d,-1,q)
            j=k//(h//d)
            bit ^= floors(q,r*step,j) ^ floors(q,step,j)
        target = int(2*pow(r,-1,q)>q)^int(pow(r,(q-1)//2,q)==q-1)
        print("extra multiplier",r,"real",bit,"required",target)
        assert (bit==target)==(r==h)


if __name__ == "__main__":
    for beta in (0,1):
        example(beta)
    adaptive()
