// An exhaustive search at two horizontal scales. Coordinates are lower left
// corners.
#include <algorithm>
#include <cassert>
#include <cstring>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
const int N = 1500;
int top, area, scale;
struct P {
  int x, y;
  P operator+(P q) const { return {x + q.x, y + q.y}; }
  P operator-(P q) const { return {x - q.x, y - q.y}; }
  P operator*(int s) const { return {x * s, y * s}; }
  bool operator==(P q) const { return x == q.x && y == q.y; }
};
P U = {1, 0}, V = {0, 1};
// Low two bits count quarter turns after an optional reflection in the x axis.
P lin(int g, P p) {
  if (g & 4)
    p.y = -p.y;
  for (int i = 0; i < (g & 3); i++)
    p = {-p.y, p.x};
  return p;
}
int mul(int g, int f) { return ((g ^ f) & 4) | ((g + ((g & 4) ? -f : f)) & 3); }
P off(int g) {
  P p = lin(g, {scale, 1});
  return {(p.x - scale) / 2, (p.y - 1) / 2};
}
int A, W, H, B, group;
int id(P p) {
  int y = (p.y % H + H) % H;
  int x = p.x - B * ((p.y - y) / H);
  return y * W + (x % W + W) % W;
}
P pt(int i) { return {i % W, i / W}; }
int plusT[N][N], diffT[N][N], linT[8][N], offT[8][8];
bool clash[8][8][N];
int gs[9], ng, sh[8];
struct Orb {
  int n, p[8];
};
Orb current[8];
bool possible[8][N][9]; // remaining side, remaining area, count on side
bool rem[8][N];
bool fits(int s, int i) {
  for (int t = s + 1; t <= top; t++)
    for (int k = 0; k < current[t].n; k++)
      if (clash[s][t][diffT[i][current[t].p[k]]])
        return false;
  return true;
}
void fillit(int s, int left) {
  if (!s) {
    assert(!left);
    cout << scale << " " << group << " " << W << " " << B << " " << H;
    for (int i = 1; i <= top; i++) {
      cout << " " << current[i].n;
      for (int j = 0; j < current[i].n; j++)
        cout << " " << current[i].p[j];
    }
    cout << "\n";
    return;
  }
  // Try the least residue in each orbit. The largest tile is anchored at zero.
  bool *allow = possible[s][left];
  Orb &o = current[s];
  int shift[8];
  for (int j = 1; j < ng; j++)
    shift[j] = plusT[sh[gs[j]]][offT[gs[j]][s]];
  for (int i = 0; i < (s == top ? 1 : A); i++) {
    if (!fits(s, i))
      continue;
    o.n = 1;
    o.p[0] = i;
    bool ok = true;
    for (int j = 1; j < ng && ok; j++) {
      int x = plusT[shift[j]][linT[gs[j]][i]];
      if (x < i) {
        ok = false;
        break;
      }
      bool dup = false;
      for (int k = 0; k < o.n; k++) {
        if (x == o.p[k]) {
          dup = true;
          break;
        }
        if (clash[s][s][diffT[x][o.p[k]]]) {
          ok = false;
          break;
        }
      }
      if (!ok)
        break;
      if (!dup) {
        if (!fits(s, x)) {
          ok = false;
          break;
        }
        o.p[o.n++] = x;
      }
    }
    if (ok && allow[o.n])
      fillit(s - 1, left - scale * s * s * o.n);
  }
}
bool compatible(int i) { return i == 0 || !clash[top][top][i]; }
void solve(vector<int> generators) {
  for (int g : generators) {
    if (id(lin(g, {W, 0})) || id(lin(g, {B, H})))
      return;
  }
  for (int i = 0; i < A; i++) {

    for (int j = 0; j < A; j++) {
      plusT[i][j] = id(pt(i) + pt(j));
      diffT[i][j] = id(pt(i) - pt(j));
    }
    for (int g = 0; g < 8; g += scale)
      linT[g][i] = id(lin(g, pt(i)));
  }
  for (int g = 0; g < 8; g += scale)
    for (int s = 1; s <= top; s++)
      offT[g][s] = id(off(g) * (s - top));
  for (int s = 1; s <= top; s++)
    for (int t = s; t <= top; t++) {
      memset(clash[s][t], 0, A);
      for (int x = 1 - scale * s; x < scale * t; x++)
        for (int y = 1 - s; y < t; y++)
          clash[s][t][id({x, y})] = true;
      if (s == t)
        for (P d : {U * scale, V, U * (-scale), V * -1})
          clash[s][t][id(d * s)] = true;
    }
  // Generator shifts on the lower left corners of the largest squares.
  vector<int> poss[2] = {{0}, {0}};
  for (int k = 0; k < (int)generators.size(); k++) {
    int g = generators[k];
    poss[k].clear();
    for (int i = 0; i < A; i++)
      if (compatible(i)) {
        int t = 0, gp = 0;
        do {
          t = plusT[i][linT[g][t]];
          gp = mul(g, gp);
        } while (gp);
        if (!t)
          poss[k].push_back(i);
      }
  }
  // Close under composition and require consistent shifts modulo translations.
  for (int a : poss[0])
    for (int b : poss[1]) {
      fill(sh, sh + 8, -1);
      sh[0] = 0;
      gs[0] = 0;
      ng = 1;
      bool ok = true;
      for (int i = 0; i < ng && ok; i++)
        for (int k = 0; k < (int)generators.size(); k++) {
          int g = generators[k], u = mul(g, gs[i]),
              t = plusT[k ? b : a][linT[g][sh[gs[i]]]];
          if (!compatible(t)) {
            ok = false;
            break;
          }
          if (sh[u] != -1) {
            if (sh[u] != t) {
              ok = false;
              break;
            }
          } else {
            sh[u] = t;
            gs[ng++] = u;
          }
        }
      if (ok) {
        fillit(top, A);
      }
    }
}
void run(int factor) {
  scale = factor;
  vector<vector<int>> gens = {
      {}, {2}, {scale == 1 ? 4 : 6}, {5}, {1}, {2, 4}, {2, 5}, {1, 4}};
  for (int choice = 0; choice < 8; choice++) {
    group = choice;
    if (scale == 2 && choice != 2 && choice != 5)
      continue;
    int K = vector<int>{1, 2, 2, 2, 4, 4, 4, 8}[choice];
    memset(rem, 0, sizeof rem);
    memset(possible, 0, sizeof possible);
    // Dynamic programming for the possible total areas of sizes 1 through s.
    rem[0][0] = true;
    for (int s = 1; s <= top; s++)
      for (int v = 0; v < N; v++)
        if (rem[s - 1][v])
          for (int k = 1; k <= K; k *= 2) {
            int t = v + scale * k * s * s;
            rem[s][t] = possible[s][t][k] = true;
          }
    for (A = scale * area; A <= K * scale * area; A++)
      if (rem[top][A]) {
        for (W = scale * (top + 1); W <= A; W += scale)
          if (A % W == 0) {
            H = A / W;
            for (B = 0; B < W; B++) {
              bool ok = true;
              for (int j = 1; j * H <= top; j++) {
                int x = B * j % W;
                x = min(x, W - x);
                if ((j * H < top && x < scale * top) ||
                    (j * H == top && x == 0)) {
                  ok = false;
                  break;
                }
              }
              if (ok)
                solve(gens[choice]);
            }
          }
      }
  }
}
int main(int argc, char **argv) {
  top = (argc == 2 && string(argv[1]) == "7") ? 7 : 6;
  area = top * (top + 1) * (2 * top + 1) / 6;
  run(1);
  run(2);
}
