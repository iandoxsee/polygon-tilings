from math import gcd
Z = [z for z in range(24) if gcd(z, 24) == 1]
W = (4, 8, 12, 24)
for b in [4, 6]:
    assert sum(2*pow(b+1, -1, m)>m for m in W)%2 == 1
    for D in Z:
        assert sum(2*((-b*pow(D*(b+1), -1, m))%m)>=m for m in W)%2 == 1
for z in Z:
    for i in range(12):
        g = (4*z+i)//24
        if i < 4:
            assert (g+(6*z+i)//24)%2 == (7*z//24)%2
        assert (g+5*z//24)%2 == int(i<4 and z%6==5)
print('All 16 inverse rows and 96 sign comparisons passed.')
