"""Check the middle-third transform as a binary polynomial identity."""
from math import gcd


def test(m,b):
    def shift(word,t):
        return ((word<<t)|(word>>(m-t)))&((1<<m)-1)
    # Compute the transform of a translated indicator directly in F2[X]/(X^m-1).
    a=pow(b,-1,m)
    P=0
    for j in range(m):
        if m<3*(a*j%m)<2*m:
            P^=1<<(3*j%m)
    residue=P^shift(P,b)^shift(P,2*b%m)^(1<<b)
    # Either word vanishes at every nonidentity mth root.
    assert residue in (0,(1<<m)-1)


if __name__=='__main__':
    examples=0
    moduli=0
    for m in range(5,301,2):
        if m%3==0:continue
        moduli+=1
        for b in range(1,m):
            if gcd(b,m)>1:continue
            test(m,b)
            examples+=1
    print("odd moduli coprime to three",moduli)
    print("translated middle-third transforms",examples)
