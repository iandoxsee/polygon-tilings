"""Check the divisor examples by generating the exact multipliers. Requires SymPy."""
from math import gcd
from sympy import isprime, factorint


def checks(h, q, Q, certificates):
    assert isprime(q) and q % h == 1
    A = 1
    for p, e in factorint(h).items():
        assert e >= 2
        if p != 2:
            A *= p
    u, v = 0, 1
    for j in range(1, h+1):
        assert bool(v) == (j < h)
        u, v = v, (v-Q*u) % q
    print('first occurrence at', h, 'for P=1, Q=', Q, 'mod', q)
    for e in [2, 3, 4]:
        N, s = h*q**e, A*q
        offsets = [1, 2] if h % 2 else [2, 4]
        T = [sign*pow(y,-1,s) % s for sign in [-1,1] for y in offsets]
        T = [t + (t % 2)*s for t in T]
        trials = [(N, 1+t*(N//s)) for t in T]
        if h % 2:
            trials += [(N, 2*r+N) for _,r in trials]
            trials += [(s, r) for r in [2*s-1, 2+s]+[s+2*t for t in T]]
        else:
            trials += [(4*s, 8*s-1), (4*s, 2*s+1)]
        trials += [(s, t+s) for t in T]
        residues = {}
        for m,r in trials:
            assert gcd(r,2*m)==1 and N%m==0
            c = h//gcd(h,N//m)
            x = min(r%c,-r%c)
            d = certificates[c][x]
            assert (d % c == x or -d % c == x) and d%2==1 and gcd(d,A)==1
            assert (q+1)%(2*d)==0
            residues.setdefault(c,set()).add(x)
        if e==2:
            for c in sorted(residues):
                print('modulus',c,'used classes up to sign',sorted(residues[c]))


checks(49,217169,300146,{49:{5:5,6:1905,8:57,9:9,12:2413,16:1143,20:127,22:855},
                        7:{1:1,2:5,3:3}})
checks(100,129401,273202,{100:{19:819,21:21,39:39,41:1659},
                         5:{1:1,2:3},20:{1:1,9:9}})
