// Upper bound on the density of variable primes left unresolved.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using I = long long;

#include "periods.hpp"
using pell::Test;
using pell::tests;
const I unit = 1LL << 32;
I lost(int f, int p, int B, const vector<Test> &tests, vector<int> &seen,
       int tag) {
  bool exceptional = p % 8 == 1 && (p - 1) % f == 0;
  vector<int> todo = {1};
  seen[1] = tag;
  I risk = 0;
  while (!todo.empty()) {
    I v = todo.back();
    todo.pop_back();
    bool square = false, other = !exceptional;
    int extra = 0;
    for (const auto &t : tests) {
      I a = t.pell.size();
      int s = t.pell[v % a] * t.pell[v * p % a] * t.pell[v * f % a] *
              t.pell[v * f * p % a];
      if (s == -1)
        square = true;
      if (B % t.q == 0) {
        if (s * t.chi[p % t.q] == -1)
          other = true;
      } else if (s)
        extra++;
      if (square && other)
        break;
    }
    // If L itself is not certified nonsquare, charge the full class.
    if (!square)
      return unit;
    // Each usable independent prime outside B halves the surviving fraction.
    if (!other)
      risk += unit >> min(extra, 32);
    for (int y : {f, p}) {
      int w = (v * y) % B;
      if (seen[w] != tag) {
        seen[w] = tag;
        todo.push_back(w);
      }
    }
  }
  return min(unit, risk);
}
int main() {
  constexpr int B = 720720;
  auto ts = tests(B);
  vector<int> seen(B);
  int tag = 0;
  vector<I> combined(B);
  for (int f : {2, 3, 5, 7, 11, 13}) {
    if (B % f)
      continue;
    int n = 0, m = 0;
    I r = 0;
    for (int p = 1; p < B; p++)
      if (gcd(p, B) == 1) {
        n++;
        I u = lost(f, p, B, ts, seen, ++tag);
        r += u;
        combined[p] = min(unit, combined[p] + u);
        if (u == unit)
          m++;
      }
    cout << B << " " << f << " " << m << " " << r << " " << n << " "
         << 100. - 100. * r / (n * unit) << "%" << endl;
  }
  I cnt = 0;
  for (I i : combined)
    cnt += i;
  cout << "Combined numerator " << cnt << " over " << 138240 * unit << endl;
  if (tag != 6 * 138240 || cnt != 962075725240LL ||
      1000 * cnt >= 2 * 138240 * unit)
    return 1;
}
