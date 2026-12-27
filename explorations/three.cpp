// Verify the three-length exclusions in three.md. Use g++ -O3 -std=c++17.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using I = long long;
using Row = array<int, 7>;
using E = array<int, 7>;
using R = vector<int>;
vector<Row> rows;
map<Row, int> ids;
int code(Row a) {
  auto [p, ok] = ids.emplace(a, rows.size());
  if (ok)
    rows.push_back(a);
  return p->second;
}
int length(const Row &a) { return accumulate(a.begin(), a.end(), 0); }

vector<int> why;
// False only with a checked combination of input rows. "why" holds
// the row IDs with positive multipliers for the most recent rejection.
// The fraction-free tableau only proposes weights. We do not rely on
// correct pivot choices, progress or optimality to certify exclusions.
bool test(const R &rs) {

  int m = rs.size(), n = m + 14;
  I a[48][9] = {};
  assert(n < 48);
  int base[48], nb[7];
  iota(nb, nb + 7, 0);
  iota(base, base + n, 7);
  for (int i = 0; i < n; i++) {
    a[i][6] = 1;
    if (i < m) {
      auto c = rows[rs[i]];
      for (int j = 0; j < 6; j++)
        a[i][j] = c[6] - c[j];
      a[i][7] = 12 - length(c) + 2 * c[6];
    } else {
      int k = (i - m) / 2, s = ((i - m) % 2 ? 1 : -1);
      for (int j = 0; j < 6; j++)
        a[i][j] = s * ((j == k) - (k == 6));
      a[i][7] = 10 + (s == 1) - 2 * s * (k == 6);
      a[i][8] = -1;
    }
  }
  a[n][6] = -1;
  I den = 1;
  for (int q = 0; q < 100; q++) {

    int p = -1;
    for (int j = 0; j < 7; j++)
      if (a[n][j] < 0 && (p < 0 || nb[j] < nb[p]))
        p = j;
    if (p < 0) {
      if (a[n][7] > 10 * den || (a[n][7] == 10 * den && a[n][8] >= 0))
        return true;
      why.clear(); // Check the weighted turn bound directly on the original
                   // rows.
      array<I, 7> coeff = {};
      I need = 0;
      for (int j = 0; j < 7; j++)
        if (7 <= nb[j] && nb[j] < 7 + m) {
          auto c = rows[rs[nb[j] - 7]];
          I v = a[n][j];
          assert(v >= 0 && v < 10000000);
          if (v)
            why.push_back(rs[nb[j] - 7]);
          need += v * (length(c) - 2);
          for (int k = 0; k < 7; k++)
            coeff[k] += c[k] * v;
        }
      sort(coeff.begin(), coeff.end());
      I mx = coeff[5] + coeff[6];
      if (need > mx || (need == mx && coeff[0] != coeff[6]))
        return false;
      return true;
    }
    int b = -1;
    for (int i = 0; i < n; i++)
      if (a[i][p] > 0) {
        if (b < 0) {
          b = i;
          continue;
        }
        I v = a[i][7] * a[b][p] - a[b][7] * a[i][p];
        if (!v)
          v = a[i][8] * a[b][p] - a[b][8] * a[i][p];
        if (v < 0 || (!v && base[i] < base[b]))
          b = i;
      }
    assert(b >= 0);
    I d = a[b][p];
    for (int i = 0; i <= n; i++)
      if (i != b) {
        I v = a[i][p];
        for (int j = 0; j < 9; j++)
          if (j != p)
            a[i][j] = (a[i][j] * d - a[b][j] * v) / den;
        a[i][p] = -v;
      }
    a[b][p] = den;
    den = d;
    swap(base[b], nb[p]);
  }
  return true;
}
// Edge 2j is traversed from j to j+1. Edge 2j+1 is reversed.
int leftend(int e) { return (e / 2 + e % 2) % 7; }
int rightend(int e) { return (e / 2 + 1 - e % 2) % 7; }
string w;
vector<int> adj[7], stars[7][14][14];
struct Rec {
  E e;
  R r;
};
vector<Rec> opts;
void init() {
  opts.clear();
  for (int i = 0; i < 7; i++) {
    adj[i].clear();
    for (int j = 0; j < 14; j++)
      if (w[j / 2] == w[i])
        adj[i].push_back(j);
  }
  for (int i = 0; i < 7; i++)
    for (int a : adj[(i + 6) % 7])
      for (int b : adj[i]) {
        auto &v = stars[i][a][b];
        v.clear();
        int x = w[(a / 2 + ((a & 1) ? 6 : 1)) % 7] - 'A',
            y = w[(b / 2 + ((b & 1) ? 1 : 6)) % 7] - 'A';
        Row c = {};
        c[i]++;
        c[rightend(a)]++;
        c[leftend(b)]++;
        // Retain every simple path in the graph of lengths.
        auto dfs = [&](auto &&self, int t, int seen) -> void {
          if (count(c.begin(), c.end(), 0) < 4)
            return;
          if (t == y) {
            v.push_back(code(c));
            return;
          }
          for (int j = 0; j < 7; j++) {
            int h = w[(j + 6) % 7] - 'A', u = w[j] - 'A';
            if (h != t && u != t)
              continue;
            int z = h + u - t;
            if (seen >> z & 1)
              continue;
            c[j]++;
            self(self, z, seen | (1 << z));
            c[j]--;
          }
        };
        dfs(dfs, x, 1 << x);
      }
}
void branch(E &es, const R &r, int pos) {
  if (pos == 8) {
    opts.push_back({es, r});
    return;
  }
  int i = pos % 7;
  for (int b : adj[i]) {
    if (i == 0 && b != es[0])
      continue;
    es[i] = b;
    for (int t : stars[i][es[pos - 1]][b]) {
      R s = r;
      if (find(r.begin(), r.end(), t) == r.end()) {
        s.push_back(t);
        if (!test(s))
          continue;
      }
      branch(es, s, pos + 1);
    }
  }
}
int rev(int j, int p) { return 2 * j + (p & 1); }
using U = uint64_t;
using Bits = vector<U>;
struct T {
  int a, b, c;
};
T triple(E e, int j) {
  int l = e[(j + 6) % 7], r = e[j];
  return {2 * rightend(l) + 1 - l % 2, 2 * j, 2 * leftend(r) + 1 - r % 2};
}
void run() {
  init();
  E e;
  for (int j : adj[0]) {
    e[0] = j;
    branch(e, {}, 1);
  }
  int n = opts.size(), sz = (n + 63) / 64;

  // Row and directed edge incidence masks, indexed by first-ring record.
  vector<Bits> inv(rows.size()), slot(98, Bits(sz));
  for (int k = 0; k < n; k++) {
    U bit = U(1) << (k % 64);
    for (int j = 0; j < 7; j++)
      slot[14 * j + opts[k].e[j]][k / 64] |= bit;
    for (int t : opts[k].r) {
      inv[t].resize(sz);
      inv[t][k / 64] |= bit;
    }
  }
  int joint = 0, walk = 0;
  for (auto &z : opts) {
    Bits possible(sz, ~U(0));
    if (n % 64)
      possible.back() = (U(1) << (n % 64)) - 1;
    int g[14][14] = {};
    auto support = [&](int j) {
      int ed = z.e[j];
      auto &s = slot[14 * (ed / 2) + rev(j, ed)];
      for (int i = 0; i < sz; i++)
        if (s[i] & possible[i])
          return true;
      return false;
    };
    bool done = false;
    for (int j = 0; j < 7; j++)
      if (!support(j))
        done = true;
    if (done)
      continue;
    for (int i = 0; i < sz && !done; i++) {
      U bits = possible[i];
      while (bits) {
        int k = i * 64 + __builtin_ctzll(bits);
        bits &= bits - 1;
        R y = z.r;
        for (int t : opts[k].r)
          if (find(y.begin(), y.end(), t) == y.end())
            y.push_back(t);
        if (test(y)) {
          for (int j = 0; j < 7; j++) {
            auto [a, b, c] = triple(opts[k].e, j);
            g[a][b] |= 1 << c;
            g[c ^ 1][b ^ 1] |= 1 << (a ^ 1);
          }
        } else {
          // Eliminate every untested record containing the missing rows
          // of this witness. Earlier words of the bitset were tested already.
          R ban;
          for (int t : why)
            if (find(z.r.begin(), z.r.end(), t) == z.r.end())
              ban.push_back(t);
          for (int p = i; p < sz; p++) {
            U v = possible[p];
            if (!v)
              continue;
            for (int t : ban)
              v &= inv[t][p];
            possible[p] &= ~v;
          }
          bits &= possible[i];
          for (int j = 0; j < 7; j++)
            if (!support(j)) {
              done = true;
              break;
            }
          if (done)
            break;
        }
      }
    }
    if (done)
      continue;
    joint++;
    for (int j = 0; j < 7; j++) {
      auto [a, b, c] = triple(z.e, j);
      Row r = {};
      r[a / 2]++;
      r[b / 2]++;
      r[c / 2]++;
      // A simple path in the ordered-pair graph suffices. Both
      // end corners have already been included in the angle row.
      bool used[14][14] = {};
      auto path = [&](auto &&self, int x, int y) -> bool {
        if ((g[x][y] >> a & 1) && (g[y][a] >> b & 1))
          return true;
        if (used[x][y])
          return false;
        used[x][y] = true;
        for (int t = 0; t < 14; t++)
          if (g[x][y] >> t & 1) {
            r[t / 2]++;
            if (count(r.begin(), r.end(), 0) >= 4) {
              R q = z.r;
              q.push_back(code(r));
              if (test(q) && self(self, y, t))
                return true;
            }
            r[t / 2]--;
          }
        used[x][y] = false;
        return false;
      };
      if (!path(path, b, c)) {
        done = true;
        break;
      }
    }
    if (!done)
      walk++;
  }
  cout << w << " " << opts.size() << " " << joint << " " << walk << endl;
  assert(walk == 0);
}
int main(int argc, char **argv) {
#ifdef NDEBUG
#error Assertions required
#endif
  bool quick = argc == 2 && string(argv[1]) == "--quick";
  if (argc != 1 && !quick)
    return 1;
  cout << "word first joint walk" << endl;
  for (string pattern :
       {"AAABBCC", "AAABCBC", "AAABCCB", "AABABCC", "AABACBC", "AABCABC",
        "AABCACB", "AABCBCB", "ABABCAC", "ABABABC", "ABACABC"}) {
    w = pattern;
    if (quick && w == "ABABABC")
      continue;
    run();
  }
}
