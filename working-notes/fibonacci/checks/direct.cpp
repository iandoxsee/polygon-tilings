// Direct first-appearance test, independent of cyclotomic and character identities.
// g++ -O3 -std=c++17 direct.cpp -lgmpxx -lgmp -o direct && ./direct
#include <gmpxx.h>
#include <iostream>
#include <vector>
#include <stdexcept>
using namespace std;
int main() {
    constexpr int limit=131072;
    vector<mpz_class> F(limit+1);
    vector<vector<int>> primes(limit+1);
    F[1]=1;
    for (int i=2;i<=limit;++i) {
        F[i]=F[i-1]+F[i-2];
        if(primes[i].empty())
            for(int j=i;j<=limit;j+=i) primes[j].push_back(i);
    }
    vector<int> failures;
    int nine=0;
    for(int i=3;i<=limit;++i) {
        // gcd(F_i,F_j)=F_gcd(i,j), so every earlier prime dividing F_i
        // occurs in some F_(i/p). Remove all its powers, even if it lifts.
        mpz_class fresh=F[i], common;
        for(int p:primes[i]) {
            const auto& older=F[i/p];
            do {
                mpz_gcd(common.get_mpz_t(),fresh.get_mpz_t(),older.get_mpz_t());
                if(common==1) break;
                mpz_divexact(fresh.get_mpz_t(),fresh.get_mpz_t(),common.get_mpz_t());
            } while(true);
        }
        if(i%9==0) ++nine;
        if(mpz_perfect_square_p(fresh.get_mpz_t())) {
            cout<<"exception "<<i<<", first-appearance part "<<fresh<<endl;
            failures.push_back(i);
        }
    }
    if(failures!=vector<int>({6,12})) throw runtime_error("exceptions differ");
    cout<<"Passed 3 through "<<limit<<", including "<<nine<<" multiples of nine."<<endl;
}
