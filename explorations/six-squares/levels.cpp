#include <algorithm>
#include <iostream>
#include <limits>
using namespace std;
constexpr int n = 23, K = 1 << n;
int area[K], width[K], height[n + 1], ending[n * (n + 1) * (2 * n + 1) / 6 + 1],
    W, H, S;
// Bit i-1 represents the square of side i. All sets here are nonempty
// whenever we ask for their largest member.
int largest(int mask) {
  return numeric_limits<unsigned>::digits - __builtin_clz(mask);
}
// Branch on the set of edges starting at the current level.
void visit(int y, int remaining);
void row(int y, int w, int choices, int rest) {
  if (w == 0) {
    if (rest == 0) {
      cout << W << " " << H;
      for (int i = 1; i <= n; i++)
        if (S >> (i - 1) & 1)
          cout << " " << i << "," << height[i];
      cout << endl;
    } else
      visit(y + 1, rest);
    return;
  }
  // Fill the available width with a subset in decreasing order.
  choices &= (1 << min({w, H - y, n})) - 1;
  while (width[choices] >= w) {
    int i = largest(choices);
    int bit = 1 << (i - 1);
    choices -= bit;
    height[i] = y;
    ending[y + i] += i;
    row(y, w - i, choices, rest - bit);
    ending[y + i] -= i;
  }
}
void visit(int y, int remaining) {
  // Below the next ending level no new square can start.
  while (y < H && !ending[y])
    ++y;
  if (y + largest(remaining) > H)
    return;
  row(y, ending[y], remaining, remaining);
}
int main() {
  for (S = 1; S < K; S++) {
    int i = 1 + __builtin_ctz(S);
    area[S] = area[S & (S - 1)] + i * i;
    width[S] = width[S & (S - 1)] + i;
    int m = largest(S);
    for (W = m + 1; W * m <= area[S]; ++W)
      if (area[S] % W == 0) {
        H = area[S] / W;
        row(0, W, S, S);
      }
  }
}
