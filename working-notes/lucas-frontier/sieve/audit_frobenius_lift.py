"""Finite checks for frobenius-lift.md. Run with Python 3 and assertions enabled."""
from math import gcd
from random import Random


def merge(pairs, n=0, l=0):
    r = {}
    for a,b in pairs:
        k = a % n if n else a
        r[k] = r.get(k, 0) + b
    return {k: (v % l if l else v) for k,v in r.items() if v and (not l or v % l)}


def product(*args):
    r = {0:1}
    for f in args:
        r = merge((a+b,c*d) for a,c in r.items() for b,d in f.items())
    return r


def power(f, k):
    assert k >= 0
    return product(*([f]*k))


def add(*args):
    return merge(t for f in args for t in f.items())


def scale(f, a):
    return merge((i,a*c) for i,c in f.items())


def sub(f, j):
    return merge((i*j,c) for i,c in f.items())


def quotient(f, g, l):
    delta = add(f,scale(g,-1))
    assert all(c % l == 0 for c in delta.values())
    return {i:c//l for i,c in delta.items()}


def correction(f, l):
    return quotient(sub(f,l),power(f,l),l)


def at(f, x, l):
    return sum(c*pow(x,i,l) for i,c in f.items()) % l


def derivative(f):
    return merge((i-1,c*i) for i,c in f.items())


def check_derivative():
    count = 0
    for P,Q in [(2,-1),(5,4),(1,2),(3,5)]:
        B = {0:P*P-2*Q,1:-Q,-1:-Q}
        refs = [{0:1}] + [{0:2*t,1:t,-1:t} for t in (1,-1)] + [
            {0:-1,1:t,-1:t} for t in (1,-1)]
        for l in (7,11,13,17,19,23,29,31,37,41,43):
            if P*Q*(P*P-4*Q) % l == 0:
                continue
            for x in range(1,l):
                if at(B,x,l) or pow(x,6,l) == 1:
                    continue
                for R in refs:
                    f = product(B,R)
                    E = correction(f,l)
                    assert at(f,x,l) == 0
                    assert at(derivative(E),x,l) == at(derivative(f),x,l) != 0
                    count += 1
    return count


def check_nonsplit():
    count = 0
    for P,Q in [(2,-1),(5,4),(1,2),(3,5)]:
        B = {0:P*P-2*Q,1:-Q,-1:-Q}
        for l in (7,11,13,17,19,23,29,31,37,41,43):
            if P*Q % l == 0 or pow(P*P-4*Q,(l-1)//2,l) != l-1:
                continue
            # Evaluate at x in F_{l^2}, written in basis 1,x with x+x^-1=c.
            c = (P*P-2*Q)*pow(Q,-1,l) % l
            if c in (1,l-1):
                continue
            def value(f):
                a,b = 0,0
                for i,t in f.items():
                    u,v = 1,0
                    for _ in range(i % (l+1)):
                        u,v = -v % l,(u+c*v) % l
                    a,b = (a+t*u)%l,(b+t*v)%l
                return a,b
            assert value(B) == (0,0)
            for R in [{0:1},{0:2,1:1,-1:1},{0:-1,1:-1,-1:-1}]:
                f = product(B,R)
                E = correction(f,l)
                target = product({l-1:1},sub(derivative(f),l))
                assert value(derivative(E)) == value(target) != (0,0)
                count += 1
    return count


def check_squares():
    count = 0
    for n in (11,17,31,49):
        for l in (5,7,11,13):
            if gcd(l,n) != 1:
                continue
            d = (l-1)//2
            for a in (1,2,-2):
                for js in ((1,), (1,2), (1,2,5)):
                    h = [{-j:1,0:1,j:a} for j in js]
                    f = [power(g,2) for g in h]
                    y = product(*h)
                    F = product(*f)
                    W = quotient(product(y,sub(y,l)),power(F,d+1),l)
                    E = [correction(g,l) for g in f]
                    first = scale(product(W,*(power(g,d) for g in f[1:])),2)
                    terms = [product(E[i],*(power(f[k],l) for k in range(1,len(js)) if k!=i))
                             for i in range(len(js))]
                    T = add(first,scale(product(power(f[0],l-d),add(*terms[1:])),-1))
                    lhs = product(power(f[0],d), T)
                    assert merge(lhs.items(),n,l) == merge(terms[0].items(),n,l)
                    count += 1
    return count


def check_blocks():
    rng = Random(20261229)
    count = 0
    for n in (47,64,121,229):
        for l in (5,7,11):
            d = (l-1)//2
            for _ in range(24):
                f = {k:rng.randrange(1,l) for k in (-2,-1,0,1,2)}
                T = {k:rng.randrange(1,l) for k in rng.sample(range(n),min(7,(n-1)//(4*d+1)))}
                A = power(f,d)
                B = merge(product(A,T).items(),n,l)
                cells = {(i+j)%n for i in T for j in range(-2*d,2*d+1)}
                gap = min(set(range(n))-cells)
                block = {}
                for i in range(gap+1,gap+n+1):
                    if i % n in cells:
                        block[i] = B.get(i%n,0)
                    elif block:
                        # Ordinary long division, highest to lowest degree.
                        lo = min(block)
                        for k in range(max(block),lo+4*d-1,-1):
                            c = block[k]*pow(A[2*d],-1,l) % l
                            for j,v in A.items():
                                block[k+j-2*d] -= c*v
                        assert all(c % l == 0 for c in block.values())
                        block = {}
                        count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("Root derivatives", check_derivative())
    print("Nonsplit root derivatives", check_nonsplit())
    print("Cyclic identities from artificial squares", check_squares())
    print("Separate block divisions", check_blocks())
