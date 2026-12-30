"""Direct checks of the inversion and two-margin identity."""
def check(p, A, B):
    C = p-1-B
    def N(a,b,t):
        return sum(x<t*x%p<=b for x in range(a+1,b+1))
    def F(t):
        return sum(A<i*t%p<=B for i in range(1,A+1))
    for t in range(2,p):
        v=t*pow(t-1,-1,p)%p
        assert F(t)+N(A,B,t)==F(v)+N(A,B,v)
        assert N(A,B,t)==(p//2-A-C+N(0,A,pow(t,-1,p))+N(0,C,t)
                          +sum(t*x%p>B for x in range(1,A+1)))
        if C>=A and (t+1)*C<p:
            assert N(A,B,t)==p//2-A-C+C//t
    return p-2

count=sum(check(p,a,b) for p in (5,7,11,13,17,19,23,29,31,37,41)
          for a in range(p) for b in range(a,p))
assert (16-1)*(28-1)%101==1
assert [sum(3<i*t%101<=61 for i in range(1,4)) for t in (16,28)]==[3,2]
print(count, "interval and multiplier comparisons passed")

# Verify the two unequal windows without any primality or size asymptotics.
windows=0
for p in (43,101,257,509):
    for A in range(1,16):
        for B in range(2*A*A+1,p-1):
            C=p-1-B
            for x in range(B//(2*A)+1, (4*A*B+min(B,C*A))//(4*A*A)+1):
                assert sum(A<i*x%p<=B for i in range(1,A+1)) == A-(x*A>B)
            windows+=1
print(windows, "unequal window checks passed")

# The prefix at a zero margin, and the last power-of-two obstruction.
prefixes=blocks=0
for p in range(5,401,2):
    if any(p%d==0 for d in range(2,int(p**0.5)+1)):continue
    P=[0]*p
    for k in range(1,p//2+1):
        for t in range(2,p):
            P[t]^=int(t*k%p<k)
        if k==1:continue
        assert any(P)
        prefixes+=1
        if k%4==1 and p%4==1:
            d=(k-1)&(1-k)
            c=(-pow(p,-1,d))%d
            t=(c*p+1)//d
            assert c%4==3 and sum(t*j//p for j in range(1,k+1))%2==1
            blocks+=1
print('Boundary prefixes and dyadic blocks:',prefixes,blocks)
