# Letting both primes grow

**Update.** The [combined residue tests](combined.md) reduce the limiting upper bound on unresolved pairs below one in a trillion, still allowing all positive exponents.

**Proposed result for Guo and Tao’s [Conjecture 10](https://arxiv.org/abs/2605.28195v1).** Write n for one more than the width. For more than **99.98% of pairs of primes** p and f, Stanley’s explicit denominator has simple roots for **every** n = pᵃ fᵇ with positive exponents. More precisely, among ordered distinct primes at most X the lower limiting proportion is at least

    1 − 2,403,393,888 / 19,568,944,742,400 = 0.99987718…

There is also a separate result at small fixed primes. For a set of primes p of lower relative density above **99.8%**, simplicity holds simultaneously for all six choices f = 2, 3, 5, 7, 11, 13 and all positive exponents. These percentages concern primes and prime pairs. They do not give a percentage of all widths.

![How two modular tests narrow the exceptions](density.svg)

The reason to study this case is that a width bound can miss every collision involving two sufficiently large primes. Here neither prime needs an upper bound. The proof uses fixed residue classes and the prime number theorem in arithmetic progressions. It gives rigorous lower bounds, without assuming random behavior of Pell numbers.

## The shared reduction

Use the [prime support argument](support.md), including the proof for prime powers and the small-order exceptions. Exclude finitely many small values of either variable prime as needed. They have zero relative density. In particular we may avoid 14 and 30 as divisors of n, and take all variable primes larger than the auxiliary primes below.

Every mixed order m in the proof is pfv, where v is a product of powers of p and f. For the Pell numbers P, its norm is

    L = P(v) P(vpf) / (P(vp) P(vf)).

The earlier argument needs an odd prime outside {p,f} appearing to odd order in L. Since L is odd and only the larger prime can divide L among the two, it suffices to exclude a square L and, when relevant, a square L times that larger prime.

## Both primes variable

Assume p > f. The exceptional case p dividing L requires f dividing p−1 or p+1, by the order argument in [Section 4](support.md#4-certifying-all-exponents-at-once). Such pairs have density zero. Even counting integers up to X gives at most the sum of 2(X/f + 1) over 2 ≤ f ≤ X, of order X log X. The number of prime pairs has order X²/(log X)². The same reasoning works with the primes exchanged. Only the square test for L remains.

Fix a period B. For each odd trial prime ℓ where the Pell pair returns to (0,1) after a period dividing B, record the vector component χℓ(P(u)) for every unit u modulo B. Here χ is the quadratic character. None vanish. Indeed if P(u) vanishes modulo ℓ then the standard recurrence or its two-root formula gives P(ku) = 0 modulo ℓ for all positive k. Choosing ku = 1 modulo B contradicts P(1) = 1.

Call this sign vector S(u). Put Dₚ(u) = S(u) S(up), multiplying componentwise. The signs of L at all trial primes are the components of Dₚ(v) Dₚ(vf). Thus if

    Dₚ(u) differs from Dₚ(uf) for every unit u modulo B,

some component detects a nonsquare for every exponent pair. Testing every unit is a safe enlargement of the possible v.

[The checker](pairs.cpp) groups units by identical Dₚ. Equal vectors at u and w leave the ratio u/w unresolved. This tests all ratios without iterating separately over all triples p, f, u. Since B is even, units are odd and P(−u) = P(u) for these indices by the backwards recurrence. Thus opposite units give identical vectors. The code uses one of each opposite pair, includes both signs of every ratio and its inverse, and always includes ±1. The sign vector is packed exactly into a machine word.

| Period B | Units | Ordered residue pairs left unresolved |
|---:|---:|---:|
| 110,880 | 23,040 | 942,720 |
| 106,080 | 24,576 | 8,864,800 |

To fail both tests a pair must be unresolved for each period. Group the two lists by both coordinates modulo the gcd, 480. Multiply matching group counts and sum. By the Chinese remainder theorem this counts exactly the unresolved unit pairs modulo the least common multiple. The result is the fraction at the top. The prime number theorem in arithmetic progressions makes each fixed reduced residue class equally frequent in the limit. Removing the diagonal and the density-zero divisibility exceptions does not affect the bound.

## One fixed small prime

Now take f from the stated list and p larger than 13. Here f dividing p±1 need not be rare. The extra multiplier p is necessary to test only when p = 1 modulo 8 and f divides p−1.

* For odd f all four Pell indices are odd. The residues P(j) modulo 8 for j = 1, 3, 5, 7 modulo 8 are 1, 5, 5, 1. The recurrence repeats these values and they are multiplicative on odd indices. Hence L = 1 modulo 8.
* For f = 2, doubling gives L = X(vp)/X(v), with X(j) the companion sequence in [the original argument](README.md). For even v the recurrence gives X(j) = 1 for j = 0 modulo 4 and 3 for j = 2 modulo 4, both statements modulo 8. Again L = 1 modulo 8. For odd v, v is a power of p and X(vp) = 1 modulo p by Frobenius, excluding p as a factor.
* In the remaining cases pL square requires p = 1 modulo 8. Then 2 is a square modulo p, so the two Pell roots lie in the prime field. The same order argument gives f dividing p−1.

Take B = 720,720. For each unit residue of p close the set starting at 1 under multiplication by p and f modulo B. This includes every possible v. A zero Pell factor makes its trial prime unusable for that v. If any v lacks a nonsquare witness for L, conservatively charge the entire residue class as unresolved.

For the second test, if required, χℓ(p) is known whenever ℓ divides B. A negative sign for pL at one such usable prime settles that v. Otherwise at each usable trial prime outside B, failure requires one specified value of χℓ(p), namely χℓ(L). For h distinct such primes the proportion among primes in this residue class satisfying all h signs is exactly 2⁻ʰ in the limit, by the Chinese remainder theorem and equidistribution over the larger fixed modulus. No independence assumption between different v or f is needed.

[The second checker](density.cpp) adds these fractions over v and over f by a union bound, capping the charge per residue at one and rounding each 2⁻ʰ upwards to at least 2⁻³². Over 138,240 unit classes the resulting upper bound on the unresolved proportion is

    962,075,725,240 / (138,240 × 2³²) < 0.002.

## Replay

From the dominoes directory run the following with assertions enabled. Both use [the same period tables](periods.hpp). The trial-prime selection is a shortcut, since only successfully checked witnesses are used.

```sh
g++ -std=c++17 -O3 pairs.cpp -o /tmp/tilings-pairs
/tmp/tilings-pairs
g++ -std=c++17 -O3 density.cpp -o /tmp/tilings-density
/tmp/tilings-density
```

The programs verify finite counts. The field-theoretic reduction, exponent coverage and density argument require mathematical review. Unresolved classes are not counterexamples.
