"""Small-orbit comparisons independent of the lattice estimates. Python 3 + SymPy."""
from math import gcd
from sympy import primerange,primitive_root

def prime_certificate(k,b):
    # If l is any prime factor, ord_l(b) is divisible by 2^(2k).
    q=3*4**k+1
    assert pow(b,(q-1)//2,q)==q-1 and (4**k+1)**2>q
    assert q>(8000*9*3*2)**2
    if k==33:assert q>(8000*9*3)**3
    print('Certified prime, base:',q,b)

def check(q,m,a):
    # Every prefix, all four reference angles, both additive bits.
    r=pow(int(primitive_root(q)),(q-1)//m,q)
    assert r!=1 and pow(r,m,q)==1
    half=q//2
    full=(1<<half)-1
    group=[pow(r,i,q) for i in range(m)]
    label=[0]*q
    count=0
    for j in range(1,half+1):
        if not label[j]:
            for u in group:
                label[j*u%q]=label[-j*u%q]=1<<count
            count+=1
    assert count*m==half
    ones=(1<<count)-1
    A=[0]
    B=[0]
    for i in range(1,a*q//2+1):
        t=i%q
        w=gcd(i,a*q)==1
        A.append(A[-1]^(1<<(min(t,q-t)-1) if w else 0))
        B.append(B[-1]^(label[t] if w else 0))
    hit=bad=0
    for k in [a*q*j//6 for j in range(4)]:
        for v,w in zip(A,B):
            for ref,mask in [(B[k],A[k]),(B[k]^ones,A[k]^full)]:
                if w==ref:
                    hit+=1
                    bad+=v!=mask
                    if v!=mask and not found[m]:
                        found[m]=True
                        print("Nonzero invisible at q,m,a,reference,cutoff,bit:",q,m,a,k,A.index(v),int(mask!=A[k]))
    return 8*len(A),hit,bad

if __name__=='__main__':
    assert __debug__
    prime_certificate(18,11)
    prime_certificate(33,5)
    found={3:False,5:False,7:False}
    for m in [3,5,7]:
        rows=[check(q,m,a) for q in primerange(73,1000) if (q-1)%m==0
              for a in range(1,min(20,q//12)+1)]
        print('Orbit size, pairs, comparisons, invisible, nonzero invisible:',
              m,len(rows),*map(sum,zip(*rows)))
