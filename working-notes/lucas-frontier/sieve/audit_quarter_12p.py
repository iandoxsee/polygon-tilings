from math import gcd, isqrt
assert __debug__
count=0
for p in [*range(5,3001,2),8191,12289,65537]:
    if any(p%j==0 for j in range(2,isqrt(p)+1)):continue
    eps=(-1)**(p//2)
    d=((p-eps)&-(p-eps))//2
    r=3*p+d
    assert gcd(12*p,r)==1
    for start in (0,3*p):
        assert sum(r*j//(12*p) for j in range(start,start+3*p) if gcd(j,12*p)==1)%2==1
    for t in range(1,d,2):
        a=(3*p-1+t)//4 + (p-1-t)//4
        b=((3*p+d)*t)//(4*d)+((p-d)*t)//(4*d)
        assert (a+b)%2==(1+(3*t<d and (t-eps)%4==0))%2
    count+=1
print('Both half parities and crossing contributions verified for',count,'primes')
