#pragma once
#include <vector>
namespace pell {
using std::vector;
using I = long long;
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

} // namespace pell
