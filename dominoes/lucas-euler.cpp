// Independent replay of lucas-sieve.cpp using the full progression
// sieve and Euler's criterion from paley-sieve.cpp.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U = uint64_t;
constexpr U limit = (U(1)<<32)-1;
bool square(U x, U q) {
    U a=1;
    for (U e=q/2; e; e/=2, x=x*x%q) if (e%2) a=a*x%q;
    return a==1;
}
int main() {
    vector<bool> composite(limit/8+1);
    for (U d=3; d*d<=limit; d+=2)
        for (U n=d*d; n<=limit; n+=8*d) composite[n/8]=true;
    U checked=0;
    #pragma omp parallel for reduction(+:checked) schedule(dynamic,65536)
    for (U q=9; q<=limit; q+=8) {
        if (composite[q/8]) continue;
        ++checked;
        for (U c=1;c<=15;c+=2) {
            if ((c*c+1)%q==0)continue;
            U x=1, y=2*c%q;
            for (U j=1;;++j) {
                if (!x) {
                    #pragma omp critical
                    cout << c<<" "<<q<<" "<<j<<endl;
                    break;
                }
                if (j>1 && !square(x,q))break;
                U next=(x+2*c*y)%q;
                x=y;
                y=next;
                if (j>=q+1)abort();
            }
        }
    }
    cerr<<checked<<" primes per parameter\n";
    if(checked!=50817342)abort();
}
