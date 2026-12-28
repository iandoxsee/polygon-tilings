// Direct column transfer for weighted dominoes and raw orientation moments.
// g++ -O3 -std=c++17 cycle.cpp -o cycle && ./cycle
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using I = int64_t;
constexpr I p = 1000003;
using Poly = vector<I>;
using Row = array<I, 4>;
I power(I a, I n) {
  I z = 1;
  for (; n; n >>= 1, a = a * a % p)
    if (n & 1)
      z = z * a % p;
  return z;
}
Poly multiply(Poly const &a, Poly const &b) {
  Poly c(a.size() + b.size() - 1);
  for (size_t i = 0; i < a.size(); i++)
    for (size_t j = 0; j < b.size(); j++)
      c[i + j] = (c[i + j] + a[i] * b[j]) % p;
  return c;
}
// Least lag polynomial for the prefix via Berlekamp--Massey.
Poly least(const Poly &a) {
  Poly c{1}, b{1};
  int l = 0, r = 1;
  I prev = 1;
  for (int n = 0; n < (int)a.size(); n++) {
    I d = a[n];
    for (int j = 1; j <= l; j++)
      d = (d + c[j] * a[n - j]) % p;
    if (!d) {
      ++r;
      continue;
    }
    Poly old = c;
    I f = (p - d) * power(prev, p - 2) % p;
    if (c.size() < b.size() + r)
      c.resize(b.size() + r);
    for (int j = 0; j < (int)b.size(); j++)
      c[j + r] = (c[j + r] + f * b[j]) % p;
    if (2 * l <= n) {
      l = n + 1 - l;
      b = old;
      prev = d;
      r = 1;
    } else
      ++r;
  }
  assert((int)c.size() == l + 1);
  return c;
}
struct Edge {
  int from, to;
  Row w;
};
void test(int k, int num, int den) {
  int masks = 1 << k;
  I x = num * power(den, p - 2) % p;
  vector<Edge> edges;
  for (int i = 0; i < masks; i++) {
    auto fill = [&](auto &&self, int used, int out, int d) -> void {
      if (used + 1 == masks) {
        I w = power(x, d);
        edges.push_back(
            {i, out, {w, w * d % p, w * d * d % p, w * d * d * d % p}});
        return;
      }
      int f = (~used) & (used + 1);
      self(self, used | f, out | f, d);
      if (2 * f < masks && !(used & 2 * f))
        self(self, used | f | 2 * f, out, d + 1);
    };
    fill(fill, i, 0, 0);
    int seam=1|(masks/2);
    if (!(seam & i)) fill(fill,i|seam,0,1);
  }
  vector<Row> curr(masks), next(masks);
  curr[0][0] = 1;
  array<Poly, 4> seq;
  int length = 9 * (1 << (k / 2)) + 23;
  for (int l = 0; l < 2*length; l++) {
    for (int j = 0; j < 4; j++)
      if (l%2==0) seq[j].push_back(curr[0][j]);
    fill(next.begin(), next.end(), Row{});
    for (auto const &e : edges) {
      auto const &a = curr[e.from];
      if(!(a[0]|a[1]|a[2]|a[3])) continue;
      auto const &w = e.w;
      auto &b = next[e.to];
      b[0] += a[0] * w[0];
      b[1] += a[1] * w[0] + a[0] * w[1];
      b[2] += a[2] * w[0] + 2 * a[1] * w[1] + a[0] * w[2];
      b[3] += a[3] * w[0] + 3 * a[2] * w[1] + 3 * a[1] * w[2] + a[0] * w[3];
    }
    // At most 2 F_(k+1) incoming configurations per mask.
    for (auto &r : next)
      for (auto &z : r)
        z %= p;
    curr.swap(next);
  }
  cout << k << " " << num << "/" << den << " " << length;
  Poly q = least(seq[0]), expect{1};
  for (int j = 0; j < 4; j++) {
    expect = multiply(expect, q);
    auto actual = least(seq[j]);
    cout << " " << actual.size() - 1;
    assert(actual == expect);
    assert(int(q.size())-1 == (k==15 && num==den ? 120 : 1<<(k/2)));
  }
  cout << endl;
}
int main() {
  cout << "cycle weight even_lengths deg0 deg1 deg2 deg3" << endl;
  for (int k : {3,5,9,15})
    for (auto [a,b] : vector<pair<int,int>>{{1,1},{2,1},{4,1},{2,3}})
      test(k,a,b);
}
