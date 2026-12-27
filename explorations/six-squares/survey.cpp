// An exhaustive search at two horizontal scales. Coordinates are lower left
// corners.
#include <algorithm>
#include <cassert>
#include <cstring>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
const int N = 2300;
int top, area, scale;
bool take[10];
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
int plusT[N][N], diffT[N][N];
using Bits = unsigned long long;
constexpr int chunk = (N + 63) / 64;
Bits can[10][10][N][chunk];
int generation[10][10][N], epoch;
P pt(int i) { return {i % W, i / W}; }
int linT[8][N], offT[10][10];
bool clash[10][10][N];
int gs[10], ng, sh[8];
struct Orb {
  int n, p[8];
};
Orb current[10];
bool possible[10][N][10]; // remaining side, remaining area, count on side
bool rem[10][N];
void fillit(int s, int left) {
  if (s && !take[s]) {
    current[s].n = 0;
    fillit(s - 1, left);
    return;
  }
  if (!s) {
    assert(!left);
    cout << scale << " " << group << " " << W << " " << B << " " << H;
    for (int i = 1; i <= top; i++)
      if (take[i]) {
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
  // Intersect masks of legal residues against every previously placed tile.
  // Build masks on demand. A new epoch invalidates them for a new lattice.
  Bits free[chunk];
  int blocks = (A + 63) / 64;
  fill(free, free + blocks, ~0ULL);
  if (A % 64)
    free[blocks - 1] = (1ULL << (A % 64)) - 1;
  if (s == top) {
    free[0] = 1;
    blocks = 1;
  }
  for (int t = top; t > s; t--)
    for (int j = 0; j < current[t].n; j++) {
      int p = current[t].p[j];
      auto &mask = can[s][t][p];
      if (generation[s][t][p] != epoch) {
        generation[s][t][p] = epoch;
        fill(mask, mask + blocks, 0ULL);
        for (int d = 0; d < A; d++)
          if (!clash[s][t][d]) {
            int i = plusT[p][d];
            mask[i / 64] |= 1ULL << (i % 64);
          }
      }
      Bits any = 0;
      for (int z = 0; z < blocks; z++)
        any |= free[z] &= mask[z];
      if (!any)
        return;
    }
  for (int z = 0; z < blocks; z++)
    for (Bits leftbits = free[z]; leftbits; leftbits &= leftbits - 1) {
      int i = 64 * z + __builtin_ctzll(leftbits);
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
          if (s != top && !(free[x / 64] >> (x % 64) & 1)) {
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
  // plusT and diffT form the addition and subtraction tables modulo the
  // periods.
  epoch++;
  for (int i = 0; i < A; i++) {
    for (int j = 0; j < A; j++) {
      int x = i % W + j % W, y = i / W + j / W;
      if (y >= H) {
        y -= H;
        x -= B;
      }
      if (x >= W)
        x -= W;
      if (x < 0)
        x += W;
      int p = y * W + x;
      plusT[i][j] = p;
      diffT[p][i] = j;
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
      if (!take[s])
        memcpy(rem[s], rem[s - 1], sizeof rem[s]);
      else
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
              // For nine sizes and the half-turn group, exchanging axes
              // changes the vertical step from H to gcd(W,B). Retain a
              // larger step and use x reflection to put B in [0,W/2].
              if (top == 9 && choice == 1 &&
                  (B > W - B || gcd(W, B) > H))
                continue;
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
  if (argc != 2)
    return 1;
  for (char digit : string(argv[1])) {
    int s = digit - '0';
    if (s <= top || s > 9)
      return 1;
    take[s] = true;
    top = s;
    area += s * s;
  }
  if (string(argv[1]).size() < 6)
    return 1;
  run(1);
  run(2);
}
