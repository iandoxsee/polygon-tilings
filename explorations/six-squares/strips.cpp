#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
constexpr int limit = 11;
constexpr int total = limit * (limit + 1) * (2 * limit + 1) / 6;
int n = 8;
int W, H, mult[limit + 1], lefts[limit + 1], sky[2 * total + 1];
int X[limit + 1][2], Y[limit + 1][2];
map<vector<int>, int> countBySet;
bool paired;
// The vertical coordinate test is done during insertion.
bool valid() {
  if (!paired)
    return true;
  for (int sign : {-1, 1}) {
    int offset = -1;
    for (int s = 1; s <= n; s++)
      if (mult[s]) {
        int r =
            (X[s][0] - sign * X[s][mult[s] - 1] + (sign < 0 ? s : 0) + W) % W;
        if ((offset >= 0 && r != offset) || (sign == 1 && 2 * r % W)) {
          offset = -2;
          break;
        }
        offset = r;
      }
    if (offset >= 0)
      return true;
  }
  return false;
}
void rec(int depth, int area) {
  if (!area) {
    if (valid()) {
      vector<int> sizes;
      for (int s = 1; s <= n; s++)
        if (mult[s])
          sizes.push_back(s);
      countBySet[sizes]++;
      cout << W << " " << H;
      for (int s : sizes)
        for (int j = 0; j < mult[s]; j++)
          cout << " " << s << "," << X[s][j] << "," << Y[s][j];
      cout << endl;
    }
    return;
  }
  int h = *min_element(sky, sky + W), begin = 0, end = 1;
  if (depth) {
    int x = 0;
    while (x < W && (sky[x] != h || sky[(x + W - 1) % W] == h))
      x++;
    if (x < W) {
      begin = x;
      end = x + 1;
    } else
      end = W;
  }
  for (int x = begin; x < end; x++) {
    for (int s = 1; s <= n && h + s <= H; s++) {
      if (sky[(x + s - 1) % W] != h)
        break;
      if (!lefts[s])
        continue;
      int i = mult[s] - lefts[s];
      // A singleton must sit at mid-height if any pair needs swapping.
      if (paired && mult[s] == 1 && 2 * h + s != H)
        continue;
      if (paired && !i && 2 * h + s > H)
        continue;
      if (i) {
        if (h + Y[s][0] + s != H)
          continue;
        int d = abs(X[s][0] - x);
        if ((h == Y[s][0] && (d == s || W - d == s)) ||
            (!d && h == Y[s][0] + s))
          continue;
      }
      X[s][i] = x;
      Y[s][i] = h;
      lefts[s]--;
      for (int j = 0; j < s; j++)
        sky[(x + j) % W] += s;
      rec(depth + 1, area - s * s);
      for (int j = 0; j < s; j++)
        sky[(x + j) % W] -= s;
      lefts[s]++;
    }
  }
}
// In a strip with the height-reversing symmetry, all singletons have
// the same parity as H. Width W must be the sum of bottom tile widths.
// Two copies of a size can both touch the bottom only if they span H.
bool feasible() {
  if (!paired)
    return true;
  int width = 0;
  for (int s = 1; s <= n; s++)
    if (mult[s] == 1) {
      if ((s + H) % 2)
        return false;
      if (s == H)
        width += s;
    } else if (mult[s] == 2)
      width += (s == H ? 2 : 1) * s;
  return width >= W;
}
void choose(int s, int area, int largest, bool pairs) {
  if (s <= n) {
    for (int i = 0; i <= 2; i++) {
      mult[s] = lefts[s] = i;
      choose(s + 1, area + s * s * i, i ? s : largest, pairs || i == 2);
    }
  } else if (area) {
    paired = pairs;
    for (W = largest + 1; W * largest <= area; W++)
      if (area % W == 0) {
        H = area / W;
        if (feasible())
          rec(0, area);
      }
  }
}
int main(int argc, char **argv) {
  if (argc == 2)
    n = atoi(argv[1]);
  if (argc > 2 || n < 1 || n > limit)
    return 1;
  choose(1, 0, 0, false);
  for (auto [S, c] : countBySet) {
    for (int s : S)
      cerr << s;
    cerr << " " << c << endl;
  }
}
