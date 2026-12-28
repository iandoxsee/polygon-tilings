// A necessary sign test for odd Lucas coefficients. C++17.
// ./levels 5 1000000001   checks odd m in [5,1000000001).
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using I = int64_t;
int interval(I m, I t) {
  // Sum floor(t*i/m), m/6 < i < m/2, by horizontal slices.
  I sum = 0;
  for (I j = 1; 2 * j < t; ++j)
    sum += m / 2 - max(m / 6, (j * m - 1) / t);
  return sum % 2;
}
int main(int argc, char **argv) {
  if (argc != 3)
    return 2;
  I start = atoll(argv[1]), end = atoll(argv[2]);
  if (start < 5 || start % 2 == 0 || start >= end || end > 10000000001LL)
    return 2;
  vector<int> primes;
  for (int n = 3; I(n) * n < end; n += 2) {
    bool prime = true;
    for (int p : primes) {
      if (p * p > n)
        break;
      if (n % p == 0) {
        prime = false;
        break;
      }
    }
    if (prime)
      primes.push_back(n);
  }
  const I lim = 401, block = 1 << 17;
  vector<vector<int>> table(lim);
  for (int t = 3; t < lim; t += 2)
    for (int m = 0; m < 12 * t; ++m)
      table[t].push_back(m % 2 ? interval(m, t) : 0);
  I count = 0, hard = 0, mt = 0, mc = 0;
  vector<I> d, spf(block);
  for (I lo = start; lo < end; lo += 2 * block) {
    fill(spf.begin(), spf.end(), 0);
    // Each slot stores a linked list of distinct sieving primes.
    vector<pair<int, int>> nodes(1);
    for (I p : primes) {
      if (p * p >= lo + 2 * block)
        break;
      I m = (lo + p - 1) / p * p;
      if (!(m % 2))
        m += p;
      for (; m < lo + 2 * block; m += 2 * p) {
        I i = (m - lo) / 2;
        nodes.push_back({int(p), int(spf[i])});
        spf[i] = nodes.size() - 1;
      }
    }
    for (I m = lo; m < min(end, lo + 2 * block); m += 2) {
      I u = m, q = 0;
      d.clear();
      d.push_back(m);
      auto factor = [&](I p) {
        q = p;
        I n = d.size();
        for (I j = 0; j < n; ++j)
          d.push_back(d[j] / p);
        while (u % p == 0)
          u /= p;
      };
      for (int j = spf[(m - lo) / 2]; j != 0; j = nodes[j].second)
        factor(nodes[j].first);
      if (u > 1)
        factor(u);
      int need = d.size() == 2 ? 3 : 1;
      for (I t = 3; t < min(I(20001), 2 * m); t += 2) {
        if (gcd(m, t) > 1)
          continue;
        int parity = 0;
        for (I v : d)
          parity ^= t < lim ? table[t][v % (12 * t)] : interval(v, t);
        if (m <= 10000) {
          int check = 0;
          for (I i = m / 6 + 1; i <= m / 2; i++)
            if (gcd(m, i) == 1)
              check ^= (i * t / m) & 1;
          assert(parity == check);
        }
        if (parity)
          need &= ~1;
        if (need & 2) {
          I a = t % q, b = 1;
          for (I j = q / 2; j; j /= 2) {
            if (j % 2)
              b = (__int128(b) * a) % q;
            a = (__int128(a) * a) % q;
          }
          if (parity != (b != 1))
            need &= ~2;
        }
        if (!need) {
          if (t > mt) {
            mt = t;
            mc = m;
          }
          break;
        }
      }
      if (need) {
        cout << "open " << m << " mask " << need << endl;
        hard++;
      }
      count++;
    }
    if (((lo - start) / (2 * block)) % 128 == 127)
      cerr << lo + 2 * block << " checked " << count << " open " << hard
           << " max " << mt << " at " << mc << endl;
  }
  cout << "checked " << count << " open " << hard << " max " << mt
       << " first at " << mc << endl;
}
