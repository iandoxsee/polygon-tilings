"""Certificate for paired-27.md. Python 3.9+, no dependencies."""
from functools import cache

S = 27


def check(W, e, h):
    m = S*W
    C = -e*h
    q0 = (e + h*(m//3)) % (2*m)
    D = (q0*W) % (2*S)
    ts = [t for t in range(2,2*S,2) if t%3 and (1+t*D)%3]
    assert len(ts) in (9,18)

    def normalized(f):
        bits = [f(t) % 2 for t in ts]
        return tuple(x ^ bits[0] for x in bits)

    @cache
    def vector(T, b, g, lower):
        Z = W if lower else D

        def entry(t):
            L = T*(e*t + C*S//3) if lower else T*t
            inv = pow(L,-1,S)
            frozen = sum((L*j+g)//S for j in range(1,b+1) if j%3)
            correction = sum((-i*inv)%S <= (i*Z//T)%S
                             for i in range(1,g+1) if i%3)
            return frozen + correction

        return normalized(entry)

    @cache
    def goal(T):
        def entry(t):
            v = -t*pow(1+t*D,-1,S) % S
            return sum((2*(v%l)>l if T==1 else 1+(v%l)) for l in (S,S//3))
        return normalized(entry)

    def xor(a,b):
        return tuple(x^y for x,y in zip(a,b))

    for b in range(S):
        first = {tuple(vector(T,b,T*d//2,False) for T in (1,2))
                 for d in range(S)}
        second = {tuple(xor(vector(T,b,T*w//2,True),goal(T)) for T in (1,2))
                  for w in range(2*S)}
        assert first.isdisjoint(second), (W,e,h,b)

    # Direct comparison of (1) against the digit formulas at illustrative
    # positive representatives. Primality is irrelevant for this identity.
    q = q0 + 2*m
    c = 1 + C*(m//3)
    N = m*q
    assert c*q % (2*m) == e%(2*m)
    for T in (1,2):
        def r(t):
            return T*(1+t*W*q) + (T==2)*N

        def reference(t):
            return sum(2*pow(r(t),-1,v)>v for v in (N,N//3))

        assert goal(T) == normalized(reference)
        for k in [2, 33, 130, 256, 555, 1234, 2301, 5693]:
            if k >= N//2:
                continue
            y = k%m
            assert vector(T,k%S,T*k//(W*q),False) == normalized(
                lambda t: sum(r(t)*j//N for j in range(1,k+1) if j%3))
            assert vector(T,k%S,T*y//W,True) == normalized(
                lambda t: sum(r(t)*c*j//m + c*j//m for j in range(1,y+1) if j%3))

    print("W, e, h, tests per slope, disjoint pairs of lists",W,e,h,len(ts),S)


if __name__ == "__main__":
    assert __debug__
    for W in (1,3,9,27):
        for e in (1,-1):
            for h in (-2,0,2):
                check(W,e,h)
