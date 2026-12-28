// Direct diagnostic for coprime (P,H) and the nine starting indices.
// g++ -O3 -std=c++17 square.cpp -lgmpxx -lgmp -o square
#include <array>
#include <chrono>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <numeric>
using namespace std;
int main(int argc, char **argv) {
  if (argc != 2)
    return 1;
  const int B = atoi(argv[1]);
  if (B < 1 || B > 100000)
    return 2;
  const array<int, 9> rows{7, 9, 14, 15, 16, 18, 20, 24, 30};
  mpz_class u[31], M, old, newpart, D;
  u[0] = 0;
  u[1] = 1;
  unsigned long long pairs = 0, fail = 0;
  auto start = chrono::steady_clock::now();
  for (int p = 1; p <= B; p++) {
    for (int h = 1; h <= B; h++) {
      if (gcd(p, h) != 1)
        continue;
      pairs++;
      unsigned long c = 1UL * h * h;
      D = 1UL * p * p + 4 * c;
      for (int j = 2; j <= 30; j++)
        u[j] = p * u[j - 1] + c * u[j - 2];
      for (int n : rows) {
        newpart = u[n];
        old = D;
        for (int q : {2, 3, 5, 7})
          if (n % q == 0)
            old *= u[n / q];
        for (;;) {
          mpz_gcd(M.get_mpz_t(), old.get_mpz_t(), newpart.get_mpz_t());
          if (M == 1)
            break;
          mpz_divexact(newpart.get_mpz_t(), newpart.get_mpz_t(), M.get_mpz_t());
        }
        if (mpz_perfect_square_p(newpart.get_mpz_t())) {
          cout << p << " " << h << " " << n << " " << newpart << endl;
          fail++;
        }
      }
    }
    if (p % 200 == 0)
      cerr << "P " << p << " pairs " << pairs << " seconds "
           << chrono::duration<double>(chrono::steady_clock::now() - start)
                  .count()
           << endl;
  }
  cout << "pairs " << pairs << " terms " << pairs * 9 << " failures " << fail
       << endl;
}
