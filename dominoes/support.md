# Repeated roots at unbounded widths

**Proposed computer-assisted theorem.** Let n be one more than the width, and let rad(n) be the product of its distinct prime factors. Suppose at least one of the following holds.

* rad(n) ≤ 100,000.
* Every prime divisor of n is at most 29.
* n is a prime power.

Then Stanley's explicit denominator for width n − 1 has repeated roots **if and only if** 14 or 30 divides n. In particular this covers every width through 99,999. The exponents in all three families are unrestricted.

![Examples of testing four widths](widths.svg)

This is a partial result on [Guo and Tao, Conjecture 10](https://arxiv.org/abs/2605.28195v1). Their Theorem 4 proves the positive direction. Assume henceforth that neither divisibility holds. We use the [notation, norm formula and prime-power estimates](README.md) of the first note. The new point is to test primes against an individual reduced denominator m, even if those primes divide the larger n.

## 1. Separating the factors

Let K = ℚ(ζ_{2n}), where ζ denotes a primitive root of unity with positive argument 2π divided by the indicated order. The indices satisfy 1 ≤ j < n/2. Put

    cⱼ = cos(jπ/n) + √(1 + cos²(jπ/n))
    dⱼ = 6 + 2 cos(2πj/n)
    m = n / gcd(n,j).

By Guo and Tao's Lemma 3 a collision needs a nontrivial relation with exponents in {−1,0,1} among the cⱼ. For odd n the support must also be even.

Group indices by the square class of dⱼ in K. Each class must satisfy its own relation. Indeed square the relation and apply each automorphism of the field obtained by adjoining the square roots of the dⱼ to K, fixing K. Since cⱼ = cos(jπ/n) + √dⱼ/2, the square cⱼ² goes to itself or its reciprocal according to the sign character of √dⱼ. Take real logarithms. Multiply by a chosen sign character and average over the automorphisms. Only matching characters survive, since a nontrivial character sums to zero. Two characters agree exactly when the ratio of the radicals belongs to K. This handles the trivial character too. A class of size one or two cannot contribute, since the cⱼ are distinct and greater than one.

**Abelian field observation.** Suppose F is a subfield of K and a in F is nonzero with √a in K. For every automorphism σ of K, the quotient σ(√a)/√a belongs to F. Indeed each automorphism fixing F acts by the same sign on numerator and denominator because K/ℚ is abelian. Thus σ(a)/a is a square in F. In particular the parities of the valuations of a are constant on any orbit of prime ideals of F. We use the contrapositive for a ratio of two d values. Passing to K can ramify the primes used in this argument, which is why we compare parities in F.

## 2. A test local to each reduced denominator

Write Fₘ = ℚ(ζₘ + ζₘ⁻¹). Say m is good if φ(m)/2 ≥ 3 and the norm Lₘ of dⱼ from Fₘ has an odd prime factor ℓ not dividing m with odd exponent.

**Within one order.** All d values with reduced denominator m are conjugate in Fₘ. There is a prime of Fₘ above ℓ with odd valuation on one such value u, by the norm formula for valuations. It divides none of the other values. To see this, lift to the cyclotomic field of order m. The roots of unity retain their orders upon reduction because ℓ does not divide m. Equality of z + z⁻¹ and w + w⁻¹ forces w to be z or its inverse. This identifies exactly one index in the half-range.

For a second value v, the quotient u/v therefore has odd valuation there, and zero valuation at a conjugate prime belonging to a third value. The abelian field observation forbids equality of the two square classes in K. Consequently the stabilizer of any such class in Gal(K/ℚ) is precisely the subgroup fixing Fₘ.

**Between two good orders.** A common class for orders m and h would force equal stabilizers, hence Fₘ = Fₕ. Put g = gcd(m,h). Every unit modulo m congruent to 1 modulo g extends to a unit modulo 2n equal to 1 modulo h, by the Chinese remainder theorem and lifting units. Thus it must be ±1 modulo m. For g ≤ 2 this contradicts the degree bound. Otherwise only +1 is possible. Reduction of units is onto, so φ(m) = φ(g) = φ(h). From the product formula for φ the only distinct possibilities are g and 2g with g odd.

In that case ℓ misses both orders. Reducing in the cyclotomic field of order 2g separates all the values of both orders by the same root argument. The quotient of values of different orders has odd valuation at the prime belonging to the numerator and zero at a conjugate belonging to another numerator conjugate. Again apply the observation in the common real field. Thus the classes are disjoint.

## 3. Small orders and seven

The prime-power estimates in [Sections 2 and 3 of the first note](README.md) supply goodness at prime powers of degree at least three, except m = 7. Section 4 below supplies it at mixed orders of degree at least three. It remains to check how the other values can cluster.

* Orders 3, 4 and 6 contribute rational values 5, 6 and 7 respectively. All three cannot share a class. That would require 6 dividing n and √(5/7) in K. The latter forces ramification at 7, hence 7 divides n, contrary to the exclusion of multiples of 14.
* The four orders 5, 8, 10, 12 each contribute two values. Their norms are 29, 34, 41, 33 respectively. Use the odd primes 29, 17, 41, 11 respectively. Each appears just once in its norm and divides no other exceptional norm, including L₇ = 169. It divides none of the exceptional orders. In the compositum of the two real fields being compared the odd valuation persists by unramifiedness. At the conjugate prime for the other value of the same order, the ratio with a value of a different exceptional order has valuation zero. The observation therefore separates different orders. None of these classes can meet a good order either, since their class orbits have size at most two.
* If 7 divides n, then n is odd. The three seventh classes form an orbit of size one or three. In the latter case, meeting a good class would force equality of the real fields as above, leaving only orders 7 and 14, neither an available good order. In the former case they cannot meet a good class. Among the remaining orders only 3 could contribute an extra index.

For the last group use Guo and Tao's identity c(1/7) = c(2/7)c(3/7), where the argument denotes j/n. After substitution the two exponents for sevenths are between −2 and 2, and the possible exponent for thirds is between −1 and 1. [seventh.py](seventh.py) rules out every nonzero resulting vector by rational bounds, explained in [the finite test](finite.md). Hence the only possible nontrivial relation uses precisely the three sevenths, and no other class can contribute. This violates the even-support requirement.

## 4. Certifying all exponents at once

Write m = rv, with r = rad(m) having at least two primes. Then v ranges over products of those primes, including 1. With α = 1 + √2, β = 1 − √2 and P the Pell sequence, the norm formula becomes

    Lₘ = ∏ over k dividing r of P(vk) raised to μ(r/k)
       = Φᵣ(αᵛ, βᵛ),

where Φ is the homogeneous cyclotomic polynomial. This follows by Möbius inversion since only squarefree complementary divisors contribute. Lₘ is odd. Indeed the exponent of 2 in P(j) equals that in j, by the odd-index recurrence and P(2j) = 2Xⱼ P(j) with Xⱼ odd. In the signed sum of these exponents the constant term cancels, and any dependence on whether k is even cancels over an odd prime factor of r.

If an odd prime p dividing r divides Lₘ, reduce in the field of p² elements. Both α and β are units. Modulo p we have Φᵣ = Φ(r/p) raised to p−1, where Φ(r/p) denotes the cyclotomic polynomial of index r/p. This follows by dividing that polynomial evaluated at pth powers by itself before reduction. Thus (α/β)ᵛ has order exactly r/p. Frobenius fixes or interchanges α and β, so r/p divides p−1 or p+1. In particular p must be the largest prime of r, since a larger prime would be at least p+2.

Consequently if there is no required odd valuation away from m, either Lₘ is a square or p Lₘ is a square for that possible largest prime. Test multipliers d = 1 and, when indicated, d = p. For each d it suffices to find an odd test prime q for which

    χq(d) ∏ over k dividing r of χq(P(vk)) = −1,

where χq is the quadratic character modulo q. A zero factor makes the test inconclusive. Otherwise division and multiplication have the same effect on signs. The displayed sign therefore proves d Lₘ is a nonsquare.

### Reproduce the modular calculation

From the repository root run `python3 check.py --full`, or from this directory run

```sh
python3 seventh.py
g++ -std=c++17 -O3 support.cpp -o /tmp/tilings-support
/tmp/tilings-support
```

[The checker](support.cpp) generates increasing prime lists for all required mixed radicals, skipping multiples of 14 or 30. The largest possible prime is at most 50,000. Both target conditions are inherited by divisors. For each proposed period B the checker builds character tables by marking nonzero squares modulo trial-division primes. It only uses a table when the Pell pair returns to (0,1) at a period dividing B. The selection of candidate primes with q−1 or q+1 dividing B is just a search shortcut.

Starting at 1, close under multiplication by every prime of r modulo B. These residues cover every possible v. A radical is removed only when every reachable residue has a negative-sign witness for every required multiplier. Different residues and multipliers can use different primes. Unresolved radicals restart with the next period. All products used as indices fit signed 64-bit integers since r ≤ 6,469,693,230 and B ≤ 416,640.

| B | Radicals still unresolved out of 48,224 |
|---:|---:|
| 110880 | 297 |
| 44928 | 94 |
| 56000 | 74 |
| 84672 | 45 |
| 137280 | 29 |
| 114240 | 13 |
| 127680 | 6 |
| 154560 | 5 |
| 389760 | 3 |
| 416640 | 0 |

This establishes the required norm property in the stated ranges. The program verifies the finite modular step. The field and orbit arguments require separate mathematical review. A proof for unrestricted prime supports remains open here.
