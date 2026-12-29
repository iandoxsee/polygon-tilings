"""Audit the cofactor criterion directly using binary sign polynomials."""
from math import gcd
from sympy import factorint, n_order, primerange, primitive_root, totient


def test(q, P, h):
    odd = h // (h & -h)
    if n_order(2, P) != P-1:
        return False
    if odd > 1 and gcd(n_order(2, odd), P-1) > 1:
        return False
    d = int(totient(2*h))
    return q*q*d**d > (2*h)**(2*d)


def deficiency(q):
    g = int(primitive_root(q))
    if g%2 == 0:
        g += q
    h = (q-1)//2
    bits = bytearray((h+7)//8)
    x = 1
    for j in range(h):
        z,x = divmod(g*x,q)
        bits[j//8] |= (z%2) << (j%8)
    A,B = (1<<h)|1, int.from_bytes(bits,"little")
    while B:
        while A and A.bit_length() >= B.bit_length():
            A ^= B << (A.bit_length()-B.bit_length())
        A,B = B,A
    return A.bit_length()-1


def main():
    rows = {}
    for q in primerange(7,50000):
        n = (q-1)//2
        for P,e in factorint(n).items():
            h = n//P
            if P==2 or e>1 or h>20:
                continue
            if not test(q,P,h):
                continue
            delta = deficiency(q)
            assert delta <= h-(h & -h)
            rows.setdefault(h,[]).append((q,delta))
    print("h  count  max_q  max_defect  positive_defects  example_if_positive")
    for h,row in sorted(rows.items()):
        positive = [r for r in row if r[1]]
        print(h,len(row),max(row)[0],max(d for _,d in row),len(positive),
              positive[:1])
    print("total",sum(map(len,rows.values())))
    print("large examples (q,P,h) passing the arithmetic test")
    for h in (4,7,8,16):
        d=int(totient(2*h))
        start=max(50000,int((2*h/d**.5)**d))//(2*h)
        from sympy import nextprime,isprime
        P=start
        while True:
            P=int(nextprime(P))
            q=2*h*P+1
            if isprime(q) and test(q,P,h):
                print(q,P,h)
                break


if __name__=="__main__":
    main()
