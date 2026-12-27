// Bound exceptions among ordered pairs of primes for all exponents.
#include "periods.hpp"
#include <cassert>
#include <iostream>
#include <numeric>
#include <unordered_map>
using namespace std;
using pell::tests;
using I = long long;
using Mask = unsigned long long;
constexpr int base = 480;
vector<I> unresolved(int B) {
  vector<I> count(base * base);
  auto tab = tests(B);
  assert(tab.size() <= 64);
  vector<int> units, inv(B), bad(B);
  vector<Mask> chi(B);
  for (I u = 1; u < B; u++)
    if (gcd(u, (I)B) == 1) {
      units.push_back(u);
      I a = B, b = u, x = 0, y = 1;
      while (b) {
        I d = a / b;
        a -= d * b;
        swap(a, b);
        x -= d * y;
        swap(x, y);
      }
      inv[u] = (x % B + B) % B;
      assert(u * inv[u] % B == 1);
      for (auto &t : tab) {
        int c = t.pell[u % t.pell.size()];
        assert(c);
        chi[u] = (chi[u] << 1) | (c < 0);
      }
    }
  vector<int> next(B, -1);
  unordered_map<Mask, int> head;
  head.reserve(units.size());
  // One representative per pair of opposite units.
  for (I p : units) {
    if (p > B / 2)
      break;
    head.clear();
    for (I u : units) {
      if (u > B / 2)
        break;
      // Product of the sign vectors at u and up, with minus encoded as 1.
      Mask z = chi[u] ^ chi[u * p % B];
      int &k = head[z];
      // Earlier equal vectors give all possible ratios, up to signs.
      for (int v = k; v; v = next[v]) {
        int f = u * inv[v] % B;
        for (int j : {f, B - f, inv[f], B - inv[f]})
          bad[j] = p;
      }
      next[u] = k;
      k = u;
    }
    for (int j : units)
      if (bad[j] == p || j == 1 || j == B - 1) {
        count[p % base * base + j % base]++;
        count[(B - p) % base * base + j % base]++;
      }
  }
  cout << B << " units " << units.size() << " unresolved pairs "
       << accumulate(count.begin(), count.end(), 0LL) << endl;
  return count;
}
int main() {
  auto x = unresolved(110880), y = unresolved(106080);
  I total = 0, miss = 0;
  for (size_t j = 0; j < x.size(); j++)
    miss += x[j] * y[j];
  int L = lcm(110880, 106080);
  for (int i = 1; i < L; i++)
    if (gcd(i, L) == 1)
      total++;
  cout << "Joint unresolved " << miss << " of " << total * total << endl;
  return miss != 2403393888LL || total * total != 19568944742400LL;
}
