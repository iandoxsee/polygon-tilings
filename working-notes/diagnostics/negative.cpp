// Exhaustive diagnostic for primitive divisors of odd multiplicity.
// g++ -std=c++17 -O3 negative.cpp -lgmpxx -lgmp -o negative
#include <chrono>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
int main(int argc, char **argv) {
  if (argc != 6) {
    cerr << "Usage: negative P_min P_max C_bound N output_threshold\n";
    return 2;
  }
  int pmin = stoi(argv[1]), pmax = stoi(argv[2]), B = stoi(argv[3]),
      N = stoi(argv[4]), low = stoi(argv[5]);
  if (pmin < 1 || pmax > 1000000 || pmax < pmin || B < 1 || N < 3)
    return 2;
  vector<vector<int>> dv(N + 1);
  for (int m = 2; m <= N; m++)
    for (int n = m + m; n <= N; n += m)
      dv[n].push_back(m);
  vector<mpz_class> A(N + 1);
  mpz_class t, u, v, z, den;
  unsigned long long count[6] = {0};
  map<pair<int, int>, long> fails;
  auto start = chrono::steady_clock::now();
  cout << "# P C n class characteristic_failure\n";
  for (int p = pmin; p <= pmax; ++p) {
    for (int c = -B; c <= B; ++c) {
      if (!c || 1LL * p * p + 4LL * c >= 0 || (p == 1 && c == -1) ||
          gcd(p, c) != 1)
        continue;
      int type = (p & 1) ? (c % 4 + 4) % 4 : (p % 4 == 2 ? 4 : 5);
      count[type]++;
      u = 1;
      v = p;
      A[2] = p;
      for (int n = 3; n <= N; n++) {
        t = p * v + c * u;
        swap(u, v);
        swap(v, t);
        den = 1;
        for (int d : dv[n])
          den *= A[d];
        if (n <= 24 && !mpz_divisible_p(v.get_mpz_t(), den.get_mpz_t()))
          return 3;
        mpz_divexact(A[n].get_mpz_t(), v.get_mpz_t(), den.get_mpz_t());
        z = abs(A[n]);
        for (unsigned long g; (g = mpz_gcd_ui(nullptr, z.get_mpz_t(), n)) > 1;)
          mpz_divexact_ui(z.get_mpz_t(), z.get_mpz_t(), g);
        if (mpz_perfect_square_p(z.get_mpz_t())) {
          // For n>2 only a discriminant prime of rank n can be new and divide
          // n.
          mpz_class absval = abs(A[n]);
          bool ch = !dv[n].empty() || mpz_perfect_square_p(absval.get_mpz_t());
          auto &f = fails[{type, n}];
          if (n >= low || f < 2)
            cout << p << " " << c << " " << n << " " << type << " " << ch
                 << "\n";
          f++;
        }
      }
    }
    if ((p - pmin + 1) % 8 == 0) {
      cerr << "p " << p << " pairs " << accumulate(count, count + 6, 0ULL)
           << " elapsed "
           << chrono::duration<double>(chrono::steady_clock::now() - start)
                  .count()
           << "\n";
      cout.flush();
    }
  }
  for (int i = 0; i < 6; i++)
    cout << "# pairs " << i << " " << count[i] << "\n";
  for (auto const &[key, n] : fails)
    cout << "# fail " << key.first << " " << key.second << " " << n << "\n";
  cout << "# finished\n";
}
