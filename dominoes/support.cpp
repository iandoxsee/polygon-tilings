// Certify nonsquare Sylvester-Pell factors for all exponents on each support.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using I = long long;
using Factors = vector<int>;
bool prime(int q) {
  if (q < 2)
    return false;
  for (int j = 2; j * j <= q; j++)
    if (q % j == 0)
      return false;
  return true;
}
struct Test {
  int q;
  vector<int> chi, pell;
  Test(int modulus, int B) : q(modulus), chi(q, -1) {
    chi[0] = 0;
    for (I i = 1; i < q; i++)
      chi[i * i % q] = 1;
    int a = 0, b = 1;
    do {
      pell.push_back(chi[a]);
      int c = (a + 2 * b) % q;
      a = b;
      b = c;
    } while ((a || b != 1) && int(pell.size()) <= B);
    if (B % pell.size())
      pell.clear();
  }
};
vector<Test> tests(int B) {
  vector<Test> out;
  for (int q = 3; q <= B + 1; q += 2) {
    if ((B % (q - 1) && B % (q + 1)) || !prime(q))
      continue;
    Test t(q, B);
    if (!t.pell.empty())
      out.push_back(t);
  }
  return out;
}
bool passes(const Factors &ps, int B, const vector<Test> &table,
            vector<int> &seen, int tag) {
  vector<I> divs = {1};
  for (int p : ps) {
    int n = divs.size();
    for (int i = 0; i < n; i++)
      divs.push_back(divs[i] * p);
  }
  I p = ps.back(), m = divs.back() / p;
  bool second = (p - 1) % m == 0 || (p + 1) % m == 0;
  vector<int> todo = {1};
  seen[1] = tag;
  while (!todo.empty()) {
    I x = todo.back();
    todo.pop_back();
    bool one = false, other = !second;
    for (const Test &t : table) {
      int sign = 1;
      for (I k : divs) {
        sign *= t.pell[(x * k) % t.pell.size()];
        if (!sign)
          break;
      }
      if (sign < 0)
        one = true;
      if (sign * t.chi[p % t.q] < 0)
        other = true;
      if (one && other)
        break;
    }
    if (!one || !other)
      return false;
    for (int f : ps) {
      int y = x * f % B;
      if (seen[y] != tag) {
        seen[y] = tag;
        todo.push_back(y);
      }
    }
  }
  return true;
}
vector<Factors> targets;
vector<int> primes;
int limit, up;
void collect(Factors ps, I r, int start) {
  if (r % 14 == 0 || r % 30 == 0)
    return;
  if (ps.size() >= 2)
    targets.push_back(ps);
  for (int i = start; i < int(primes.size()); i++) {
    int p = primes[i];
    if (p > up && p * r > limit)
      break;
    ps.push_back(p);
    collect(ps, p * r, i + 1);
    ps.pop_back();
  }
}
int main() {
  limit = 100000;
  up = 29;
  for (int p = 2; p <= max(limit / 2, up); p++)
    if (prime(p))
      primes.push_back(p);
  collect({}, 1, 0);
  cout << "targets " << targets.size() << endl;
  for (int B : {110880, 44928, 56000, 84672, 137280, 114240, 127680, 154560,
                389760, 416640}) {
    auto table = tests(B);
    vector<int> seen(B);
    int tag = 0;
    vector<Factors> left;
    for (const auto &ps : targets)
      if (!passes(ps, B, table, seen, ++tag))
        left.push_back(ps);
    targets.swap(left);
    cout << "period " << B << " primes " << table.size() << " remaining "
         << targets.size() << endl;
    if (targets.empty())
      return 0;
  }
  for (auto ps : targets) {
    I r = 1;
    for (int p : ps)
      r *= p;
    cout << r << " ";
  }
  cout << endl;
  return 1;
}
