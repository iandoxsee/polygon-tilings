// C++17. Finite certificate for odd-radical.md, sections 2, 3 and 4.
// Each assertion is necessary. Compile with assertions enabled.
#ifdef NDEBUG
#error Assertions required
#endif

#include <algorithm>
#include <cassert>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using std::gcd;
using std::vector;
constexpr int bound = 10000;

// Return the largest prime for an eligible radical, or zero otherwise.
int largest(int m) {
    int count = 0, q = 0;
    for (int p = 3; p <= m; p += 2) {
        if (m % p) continue;
        m /= p;
        if (m % p == 0) return 0;
        q = p;
        ++count;
    }
    return count >= 2 ? q : 0;
}

int inverse(int x, int m) {
    int a = m, b = x, u = 0, v = 1;
    while (b) {
        int t = a / b;
        a -= t*b;
        u -= t*v;
        std::swap(a,b);
        std::swap(u,v);
    }
    int y = (u % m + m) % m;
    assert(a == 1 && x*y % m == 1);
    return y;
}

// All prefix lengths count units, not positions. Delete any prefix
// that gives an odd sum for at least one multiplier.
int prefixes(int m, const vector<int>& units, const vector<int>& order) {
    int half = int(units.size())/2;
    vector<int> candidates;
    for (int i = 2; i < half; i += 2) candidates.push_back(i);
    int total = int(candidates.size());
    for (int r : order) {
        if (candidates.empty()) break;
        if (r%2 == 0) r += m;
        int j = 0, parity = 0;
        vector<int> keep;
        for (int i : candidates) {
            while (j < i) parity ^= (r*units[j++]/m) % 2;
            if (!parity) keep.push_back(i);
        }
        candidates.swap(keep);
    }
    assert(candidates.empty());
    return total;
}

// Count units through 2t, then look up the two bits at t = 1/x.
// Labels are -1 at nonunits. The two unequal pairs may be different.
int shifts(int m, const vector<int>& units, const vector<int>& order) {
    vector<int> F(m), label(m,-1);
    int parity = 0;
    for (int t = 1; t < m; ++t) {
        parity ^= (gcd(2*t-1,m) == 1);
        parity ^= (gcd(2*t,m) == 1);
        F[t] = parity;
    }
    for (int x : units) {
        int t = inverse(x,m);
        int half = (t%2 ? t+m : t)/2;
        label[x] = F[t] + 2*(F[t] ^ F[half]);
    }
    int total = 0;
    for (int s = 1; s < m; ++s) {
        if (gcd(s,m) == 1) continue;
        ++total;
        int differences = 0;
        for (int x : order) {
            int y = (s+m-x)%m;
            if (label[y] == -1) continue;
            differences |= label[x] ^ label[y];
            if (differences == 3) break;
        }
        assert(differences == 3);
    }
    return total;
}

// A q that returns with odd valuation has a prescribed local bit.
// Compute this bit by explicitly marking quadratic residues.
bool returning(int m, int q) {
    if (q%8 != 1 && q%8 != 7) return false;
    int sign = q%8 == 1 ? 1 : -1;
    if ((q-sign) % (m/q) != 0) return false;
    vector<int> bit(q,1);
    for (int x = 1; x < q; ++x) bit[x*x % q] = 0;

    vector<int> candidates(m/2+1);
    std::iota(candidates.begin(),candidates.end(),0);
    for (int r = 3; r < 2*q && !candidates.empty(); r += 2) {
        if (r == q) continue;
        int parity = bit[r%q], j = 1;
        vector<int> keep;
        for (int k : candidates) {
            while (j <= k) {
                if (gcd(j,m) == 1) parity ^= (r*j/q+j/q) % 2;
                ++j;
            }
            if (!parity) keep.push_back(k);
        }
        candidates.swap(keep);
    }
    assert(candidates.empty());
    return true;
}

int main() {
    int radicals = 0, lengths = 0, offsets = 0, returns = 0;
    for (int m = 15; m <= bound; m += 2) {
        int q = largest(m);
        if (!q) continue;
        ++radicals;
        vector<int> units;
        for (int i = 1; i < m; ++i) if (gcd(i,m) == 1) units.push_back(i);
        auto order = units;
        // Only the order of searching for a witness changes.
        std::shuffle(order.begin(),order.end(),std::mt19937(m));
        lengths += prefixes(m,units,order);
        offsets += shifts(m,units,order);
        returns += returning(m,q);
    }
    std::cout << "radicals " << radicals << "\nproper even prefix lengths " << lengths
              << "\nshifts " << offsets << "\npossible returns " << returns << "\n";
}
