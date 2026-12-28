// Compile with a C++17 compiler. No external libraries or floating point arithmetic.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

int main() {
    int checked = 0, restricted = 0, largest_y = 0, worst_level = 0;
    std::vector<int> levels;
    for (int d = 5; d <= 100000; d += 2) levels.push_back(d);
    std::vector<int> smooth {1};
    for (int p : {3,5,7,11,13,17,19}) {
        const auto previous = smooth;
        for (int x : previous) smooth.push_back(x*p);
    }
    for (int d : smooth) if (d > 100000) levels.push_back(d);
    for (int d : levels) {
        std::vector<int> primes;
        int b = d;
        for (int p = 3; p*p <= b; p += 2) {
            if (b % p != 0) continue;
            primes.push_back(p);
            while (b % p == 0) b /= p;
        }
        if (b > 1) primes.push_back(b);
        const int q = primes.back();
        int r = d;
        while (r % q == 0) r /= q;
        const bool restrict_y = ((q-1) % r == 0 || (q+1) % r == 0);
        std::vector<unsigned char> unit(d/4+1, 1);
        for (int p : primes)
            for (int j = p; j <= d/4; j += p) unit[j] = 0;

        int witness = 0;
        for (int y = 2; y <= d/2; ++y) {
            if (restrict_y && (y-1)%r && (y+1)%r) continue;
            if (std::gcd(y,d) != 1) continue;
            int parity = 0;
            int residue = 0;
            for (int j = 1; j <= d/4; ++j) {
                residue += y;
                if (residue >= d) residue -= d;
                if (4*std::min(residue,d-residue) > d) parity ^= unit[j];
            }
            if (parity) { witness = y; break; }
        }
        if (!witness) {
            std::cerr << "Unresolved level " << d << '\n';
            return 1;
        }
        if (witness > largest_y) { largest_y = witness; worst_level = d; }
        ++checked;
        restricted += restrict_y;
    }
    std::cout << "All " << checked << " levels, including all odd levels 5 through 99999, passed.\n";
    std::cout << "Conditional residue restriction applied at " << restricted << " levels.\n";
    std::cout << "Largest first successful multiplier " << largest_y
              << " at level " << worst_level << ".\n";
}
