#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
constexpr int n = 8;
int W, H, mult[n + 1], lefts[n + 1], X[n + 1][2], Y[n + 1][2], sky[2 * 204 + 1];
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
        rec(0, area);
      }
  }
}
int main() {
  choose(1, 0, 0, false);
  for (auto [S, c] : countBySet) {
    for (int s : S)
      cerr << s;
    cerr << " " << c << endl;
  }
}
