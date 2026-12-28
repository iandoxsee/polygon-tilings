// Check the necessary condition in paley-rank.md up to 2^32-1.
// g++ -O3 -std=c++17 paley-sieve.cpp -o paley-sieve
#include <cstdint>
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
    // Position j represents 8j+1. Mark multiples of every odd d up to sqrt(limit).
    vector<bool> composite(limit/8+1);
    for (U d=3; d*d<=limit; d+=2) {
        for (U n=d*d; n<=limit; n+=8*d) composite[n/8]=true;
    }
    U checked=0, peak=0, count=0;
    for (U q=9; q<=limit; q+=8) {
        if (composite[q/8]) continue;
        ++checked;
        U x=1, y=2;
        for (U j=1; ; ++j) {
            if (!x) {
                ++count;
                cout << "survivor q=" << q << " r=" << j << endl;
                break;
            }
            if (!square(x,q)) {
                if (peak<j) peak=j;
                break;
            }
            U next=(x+2*y)%q;
            x=y;
            y=next;
            if (j>=q) return 1;
        }
    }
    cout << "primes " << checked << " survivors " << count
         << " latest rejection index " << peak << endl;
}
