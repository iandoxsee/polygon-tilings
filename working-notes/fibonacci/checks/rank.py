"""Independent lower bound on Fibonacci square-class rank. Python >=3.10."""
from math import isqrt
from sys import argv

def check(n):
    if n<12 or not __debug__:
        raise ValueError("Use n>=12 with assertions enabled")
    # Rows are quadratic character tests, dropping every prime with ANY zero.
    # F1=F2=1, F3*F6=16, F12=144 give four independent relations.
    basis={}
    p=2*n+1
    tried=kept=0
    while len(basis)<n-4 and p<1000*n:
        p+=2
        if any(p%i==0 for i in range(3,isqrt(p)+1,2)):
            continue
        tried+=1
        squares=bytearray(p)
        for i in range(1,p//2+1):
            squares[i*i%p]=1
        a,b=0,1
        row=bytearray((n+7)//8)
        for i in range(n):
            if not b:
                break
            if not squares[b]:
                row[i//8]|=1<<(i%8)
            a,b=b,(a+b)%p
        else:
            kept+=1
            x=int.from_bytes(row,"little")
            assert (x & 2051)==0 and (x & 36) in (0,36)
            while x:
                i=x.bit_length()
                if i not in basis:
                    basis[i]=x
                    break
                x^=basis[i]
    assert set(range(1,n+1))-basis.keys()=={1,2,3,12}
    print(n,'indices,',tried,'primes tried,',kept,'retained, last prime',p)
    print('rank',len(basis),'kernel dimension',n-len(basis),'square subsets',2**(n-len(basis)))

if __name__=="__main__":
    check(int(argv[1]) if len(argv)>1 else 8192)
