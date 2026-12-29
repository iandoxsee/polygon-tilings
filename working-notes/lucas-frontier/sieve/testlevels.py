"""Check two-level restrictions. These checks look only at a necessary system."""
from math import prod
from sympy import primerange,divisors,factorint

def trial(q,a):
    h=q//2
    R=list(map(int,divisors(a)))
    H=[0]+[int(x>h) for x in range(1,q)]
    DI=[0]+[sum(H[(w*pow(x,-1,q))%q] for w in R)%2 for x in range(1,q)]
    DU=[DI[x]^DI[2*x%q] for x in range(q)]
    assert all(DI[q-i]==DI[i] for i in range(1,q))
    def mask(F,u):
        return sum(F[i*u%q]<<(i-1) for i in range(1,h+1))
    S=[0]; O=[0]
    C=(1<<h)-1
    for i in range(1,h+1):
        S.append(S[-1]^mask(DI,i))
        O.append(O[-1]^mask(DU,i-h-1))
    assert S[h] in (0,C) and O[h] in (0,C)
    # Check the convolution identity even when neither necessary test passes.
    # W(z)=DU(1/(2z)). Compute W*W directly and via the short sum.
    inv=[0]+[pow(x,-1,q) for x in range(1,q)]
    W=[0]+[DU[inv[2*x%q]] for x in range(1,q)]
    short=[0]+[sum(DU[i*x%q] for i in range(1,q//4+1))%2 for x in range(1,q)]
    for z in range(1,h+1):
        square=sum(W[i]*W[z*inv[i]%q] for i in range(1,h+1))%2
        diag=sum(W[i] for i in range(1,h+1) if (i*i)%q in (z,q-z))%2
        assert square==diag==sum(short[inv[2*w*z%q]] for w in R)%2
    if (q,a)==(29,17):
        assert S[6]==0 and O[6]&1==0 and (O[6]>>3)&1==1
    ans=[1,0,0,0]
    for g in range(1,h):
        if S[g] not in (0,C):continue
        assert a*g*(g+1)//2>=q
        ans[1]+=1
        print("first-only",q,a,g)
        if g%2!=h%2: continue
        ans[2]+=1
        l=g+g%2
        if l>=h or O[l] not in (0,C):continue
        t=h-l
        assert 2*a*t*(t+1)//2>=q
        u=abs(g+l-h)
        assert u==0 or 2*a*u*u>=q
        if q%8 in [1,7] and (q-(-1)**h)%(8*a)==0:
            assert u>0 or (q%8==1 and q<=8*a*a)
        ans[3]+=1
        print("survivor",q,a,g,l)
    return ans

if __name__=='__main__':
    assert __debug__
    for restricted in [True,False]:
        data=[]
        for q in primerange(7,620 if restricted else 120):
            for a in range(3,q,2):
                if restricted and (q%8 not in [1,7] or (q-(-1)**(q//2))%(2*a)):continue
                if prod(factorint(a))!=a:continue
                data.append(trial(q,a))
        print('Arithmetic restrictions, pairs, first list, with parity, with second:',restricted,*map(sum,zip(*data)))
