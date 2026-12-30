from math import gcd
def audit(M,e,L):
    H=8*M
    q=2*H*L+e
    rs=[(1+e*q)//2,(1-3*e*q)//2]
    target=sum(2*pow(r,-1,m*q)>m*q for r in rs for m in range(4,H+1,4) if H%m==0)%2
    assert target==1
    for h in [H,H//2]:
        i=-1
        total=0
        all_totals=[]
        for K in range(H*q//2):
            if K//q!=i:
                i=K//q
                P=[0]
                for x in range(1,2*h+1):
                    f=((x+i)//(2*h)+(-3*x+i)//(2*h)+1)%2
                    P.append(P[-1]^(f if gcd(x,H)==1 else 0))
                assert P[-1]==sum(gcd(x,H)==1 for x in range(1,i+1))*(M%3==0)%2
                assert P[i]==sum(gcd(x,H)==1 for x in range(1,i//3+1))%2
            if gcd(K,H)==1:
                total^=sum(r*K//(h*q)+r*K//h+K//h for r in rs)%2
            periods,y=divmod(e*K-(e<0),2*h)
            expected=(P[y]+P[i]+P[-1]*(periods+L*(H//h)))%2
            assert expected==total,(H,h,K,q,e,i,expected,total)
            all_totals.append(total)
        if h==H:
            for K,total in enumerate(all_totals):
                i=K//q
                if not M%3 and sum(gcd(x,H)==1 for x in range(1,i+1))%2:continue
                end=(2*H+i)//3
                if (end-e*K+(e<0))%(2*H)<=H:
                    assert not(total and all_totals[-1-K])
    return H*q
if __name__=='__main__':
    print(sum(audit(M,e,L) for M in [3,5,7,11,15,21,35] for e in [1,-1] for L in (1,2)))
