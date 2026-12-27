# Finite check for the domino denominator

**Proposed finite certificate.** For 1 ≤ k ≤ 2999 Stanley’s explicit denominator has repeated roots exactly when 14 or 30 divides n = k+1. [Guo–Tao](https://arxiv.org/abs/2605.28195) prove the positive families and describe numerical experiments through k = 50.

Use their criterion. A collision needs an identity ∏ cⱼ^eⱼ = 1 with eⱼ in {−1,0,1}, at least one nonzero, where cⱼ = cos(jπ/n) + √(1 + cos²(jπ/n)), 1 ≤ j < n/2. For even k the support must also have even size. Put ζ = exp(2πi/n) and dⱼ = 6 + ζʲ + ζ⁻ʲ in K = ℚ(ζ). Work with cⱼ² = (dⱼ−2 + (2cos(jπ/n))√dⱼ)/2. To make sure the cosine belongs to the field, use **K′ = ℚ(exp(πi/n))** and primes splitting in K′.

Every automorphism of K′(√d₁,…)/K′ sends cⱼ² to itself or its reciprocal according to the sign character of √dⱼ. Take real logarithms after applying each automorphism to the squared identity. Orthogonality of distinct sign characters separates the relation by square class of dⱼ (including the trivial class). Thus we only need to inspect groups of equal square classes, which can be safely enlarged by partial tests.

Run `python3 widths.py 3000` with SymPy. At primes p = 1 mod 2n reduce ζ to the square of a primitive 2n-th root, discarding primes where any dⱼ vanishes. Equal square classes have equal quadratic characters after reduction, since the square root of the ratio must be a local unit. The program groups indices by their vectors of characters, using at most 32 primes. It prints each nonsingleton group once, as fractions j/n. Singletons cannot support a relation, nor can pairs since the cⱼ are strictly decreasing and greater than 1.

The only larger groups observed are {1/7,2/7,3/7} with or without 1/3. Substitute Guo–Tao’s c(1/7) = c(2/7)c(3/7). Run `python3 seventh.py` to exclude all remaining nontrivial exponents by exact rational intervals. The roots of x³−x²−2x+1 are twice the cosines at π/7, 3π/7 and 5π/7, as follows from the 14th cyclotomic polynomial. The single possible relation has odd support and occurs only for odd n among the tested cases since multiples of 14 were skipped. Thus it fails the parity condition. This finite computation leaves the general conjecture open.

Use Python with assertions enabled and SymPy 1.14.0. Here is the expected log of first occurrences.

```text
7 ('1/7', '2/7', '3/7')
105 ('1/7', '2/7', '1/3', '3/7')
132 ('1/12', '5/12')
136 ('1/8', '3/8')
145 ('1/5', '2/5')
410 ('1/10', '3/10')
checked through n = 3000
```
