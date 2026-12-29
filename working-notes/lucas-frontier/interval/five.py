from cross import factors, gcd, isqrt, witness

for p in [3,5]:
    c=0
    for a in range(2,6):
        f=p**a

        def ok(t):
            return t==p or pow(t,p-1,f)!=1

        for u in range(1,8000//f+1,2):
            if u%p==0 or not all(map(ok, factors(u))):
                continue
            for D in [1,3,5,7,21,29,41,1189]:
                if not all(map(ok,factors(D))):
                    continue
                P=4*(isqrt(4*D)//4+1)
                while gcd(P,D)>1:
                    P+=4
                witness(P,D,u*f)
                c+=1
    print(p,c)
