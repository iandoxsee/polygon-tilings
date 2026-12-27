# Simple domino denominators for almost all products of k primes

**Extension.** The [mixed-order cutoff](all-powers.md) now gives the prime-tuple conclusion for all positive powers simultaneously. It uses the fixed-exponent norm estimate proved below.

**Proposed theorem for review.** Write n for the width plus one. Fix any positive integer k. Among n ≤ X with **exactly k distinct prime factors**, the proportion for which Stanley's explicit denominator Qₙ₋₁ has only simple roots tends to one as X tends to infinity. The same holds counting prime factors with multiplicity.

There is a second version in which powers matter. Choose an ordered tuple of k distinct primes uniformly from the primes up to X. Fix any positive integer A in advance. With probability tending to one we get simple roots **simultaneously** for all

    n = p₁^a₁ ⋯ pₖ^aₖ,     1 ≤ aᵢ ≤ A.

The first rule counts widths. The second counts tuples and tests several widths per tuple. The [earlier numerical bound for pairs](density.md) allows every exponent at once. This argument gives no uniformity as A or k grows, no useful finite cutoff and no claim for a random unrestricted integer. It concerns [Guo and Tao, Conjecture 10](https://arxiv.org/abs/2605.28195v1), before any cancellation of the denominator.

![An exponent box and the shrinking upper bound from successive square tests](one.svg)

## 1. The arithmetic target

We work with any sampling rule for distinct primes p₁,…,pₖ under which, for each **fixed** modulus D, their residues tend jointly to independent uniform units modulo D. Section 5 verifies this for both rules above after negligible exceptions and random ordering of factors.

We may discard primes ≤ 13. By [the separation argument, Sections 1–2](support.md) it suffices that for each divisor m > 2 of n, the norm Lₘ have an odd valuation at some odd prime outside m. Indeed all the real fields then have degree at least three and all the relevant square classes are distinct. The [prime power argument](README.md) covers divisors with only one prime.

For a mixed divisor relabel its r ≥ 2 primes and fix its exponents eᵢ ≥ 1. By [the norm formula](README.md) and [Section 4 of the support argument](support.md), Lₘ is an odd positive integer, with

    B = ∏ᵢ {eᵢ−1, eᵢ},     M(b) = ∏ᵢ pᵢ^bᵢ,
    Lₘ = ∏_{b in B} P(M(b)) ^ ((−1)^Σᵢ(eᵢ−bᵢ)),
    P(j) = (αʲ − βʲ)/(2√2),     α = 1+√2,     β = −1/α.

If there is no required valuation, then d Lₘ is a square for some squarefree product d of a subset of these primes, possibly 1. We show that each square event has limiting probability zero. There are only finitely many choices of subset, exponents and multiplier for fixed k and A.

## 2. Auxiliary primes with a long period

We need arbitrarily large primes ℓ ≡ 1 modulo 8 with

    ℓ − 1 = sR,     R prime,     R > ℓ^0.53,     αˢ ≠ 1 in the field of ℓ elements.

Here 2 has a square root in the field. Either choice will work for the primes we construct. All logarithms are natural.

Sum log(ℓ−1) over primes in the indicated progression up to Y, initially without the other conditions. The prime number theorem in arithmetic progressions gives (1+o(1))Y/4. Expand each logarithm by prime powers dividing ℓ−1. Terms for powers qʲ with j ≥ 2 contribute o(Y). After division by Y they are dominated by the summable weights (log q)/qʲ by counting integers, and each fixed term tends to zero. The first power of 2 also contributes o(Y).

For odd primes q ≤ Y^0.40 use the Bombieri–Vinogradov theorem in its prime-counting form for moduli 8q. Even with a factor log Y on the errors their sum is o(Y), since 8Y^0.40 is below Y^(1/2)/(log Y)^C for any fixed C eventually. Writing π(Y;D,a) for the count in a progression, we get

    Σ (log q) π(Y;8q,1)
      = Li(Y) Σ (log q)/(4(q−1)) + o(Y)
      = (0.40 + o(1)) Y/4.

For Y^0.40 < q ≤ Y^0.53 the Brun–Titchmarsh inequality gives an upper bound

    Σ (log q) 2Y / (4(q−1) log(Y/(8q)))
      = (2 log(0.60/0.47) + o(1)) Y/4.

Both evaluations use Mertens' estimate Σ_{q≤u} (log q)/(q−1) = log u + O(1) over primes. In the second, partial summation gives the integral of 2/(1−t) from 0.40 to 0.53 with t = log q / log Y.

Since 0.40 + 2 log(0.60/0.47) < 1, at least a positive multiple of Y/log Y primes ℓ remain with a factor R > Y^0.53. For these s ≤ Y^0.47. If αˢ = 1 for either choice of square root, ℓ divides the nonzero integer norm of (1+√2)ˢ−1 from ℚ(√2). The product of the absolute norms over positive s ≤ Y^0.47 has logarithm O(Y^0.94), since each logarithm is O(s). This removes only o(Y/log Y) primes. In particular R and s are coprime, and s/√ℓ tends to zero along the resulting primes.

## 3. The sign test

Fix one auxiliary prime. For now sample pᵢ as uniform units modulo ℓ(ℓ−1) and condition on their residues modulo ℓ and s. The multiplier d has fixed quadratic character modulo ℓ. The remaining variables xᵢ = pᵢ mod R are independent uniform elements of G, the multiplicative group of the field of R elements.

In the field of ℓ elements write α = γζ with γˢ = 1 and ζ of order R, by coprimality and the order condition. All M(b) are odd. With χ the quadratic character modulo ℓ,

    χ(P(M(b))) = F_b(x^b),     x^b = ∏ᵢ xᵢ^bᵢ,
    F_b(z) = χ((c_b ζ^z + c_b⁻¹ ζ^(−z))/(2√2)),     c_b = γ^M(b).

Each c_b is fixed under the conditioning. No numerator vanishes, since α^(2M(b)) has a nontrivial component of odd order R and cannot be −1. A zero vector b gives P(1) = 1 and can be omitted. Inversion leaves signs unchanged. The key estimate is

    E_{x in Gʳ} ∏_{b in B, b ≠ 0} F_b(x^b) = o(1)

as ℓ grows, uniformly in the conditioning. In particular the probability of the sign +1 for d Lₘ is at most 2/3 for every sufficiently large auxiliary prime.

### Isolating one corner of the box

Choose a vector a in B parallel to no other nonzero vector in B. If all eᵢ = 1 take the all-ones vector. Otherwise choose j with eⱼ ≥ 2, take aⱼ = eⱼ−1 and put every other coordinate at its maximum eᵢ. Scaling down violates the minimum at j and scaling up violates a maximum elsewhere.

For each of the h other nonzero vectors b choose a fixed integer vector v_b with b·v_b = 0 and a·v_b > 0. For example, use (b·b)a − (a·b)b. Fix K ≥ 2. Take h+1 blocks of K positive integers each, successive entries in increasing order separated by a ratio greater than 2^(h+1). Keep the list fixed as ℓ grows and take R larger than all the entries and all the integer multiplier products defined below. These are bounded independently of ℓ.

Remove the other vectors one by one. At each stage the integrand is a product of functions of x^u for the remaining vectors u, each bounded by one. To remove b, average the integrand over the substitutions

    xᵢ ↦ xᵢ t^(v_b,ᵢ)

for t in the next block. Each substitution preserves uniform measure. The b factor is unchanged. Cauchy–Schwarz in x drops this factor and bounds the squared absolute mean by the mean square of the remaining block average. Expanding gives diagonal cost at most 1/K and off-diagonal terms with two copies of each remaining factor, shifted by distinct t,t′. Thus at each step

    |current mean|² ≤ 1/K + max |next mean|,

with the maximum over distinct pairs from that block. All functions are real. Earlier shifts merely multiply arguments by constants and leave this reasoning valid.

After h steps only the target remains, as a product A(z) of 2^h terms F_a(mz), where z = x^a. Here m denotes a multiplier formed by choosing one member of each selected pair, raising it to the positive exponent a·v_b of its block and multiplying the results. The variable z is uniform on a subgroup H of G of index at most g = a₁ ≥ 1, since H contains all gth powers.

Use the final block to average A(t^g z) over t. This preserves the mean on H. Cauchy–Schwarz with the indicator of H gives

    |E_H A|² ≤ [G:H] E_{z in G} |E_t A(t^g z)|².

Again the diagonal costs at most 1/K inside the bound. Each off-diagonal full-group mean now involves 2^(h+1) multipliers, with exponent g for the last block. The largest multiplier m* uses the larger entry from every pair. Every other multiplier is smaller by a factor greater than 2^(h+1), so m* exceeds their sum.

### Bounding the final mean

As z runs over G, ζ^z runs over the order R subgroup of the field of ℓ elements, omitting 1. Including 1 costs at most 2/R. The full subgroup is parametrized uniformly by yˢ for y nonzero in that field. The product of signs is the quadratic character of

    ∏_m (c_a y^(sm) + c_a⁻¹ y^(−sm)) / (2√2)^(number of factors).

Multiply by the square y^(2s Σm) to get a polynomial proportional to y^(s Σm) ∏_m (c_a y^(2sm) + c_a⁻¹), of degree 3s Σm = O(s) for fixed blocks and exponents. The binomial c_a y^(2sm*) + c_a⁻¹ has 2sm* distinct nonzero roots over the algebraic closure for sufficiently large ℓ, since 2sm* < ℓ. The other binomials together have fewer roots. A simple root survives, so the polynomial is not a constant times a square. The Weil bound for a quadratic character sum of a degree D polynomial with this property is at most (D−1)√ℓ in absolute value over the field. This gives a normalized bound O(s/√ℓ + 1/R) tending to zero, uniformly in c_a.

First take the upper limit as ℓ grows for the fixed finite blocks. The final squared mean has upper limit at most g/K. Iterate the preceding squared-mean inequalities back through the fixed h stages, then let K grow. This proves the key estimate.

## 4. Why repeated tests work

Choose any fixed number J of sufficiently large auxiliary primes in succession, each new R larger than every earlier ℓ. Work modulo the least common multiple of all the ℓ(ℓ−1). Under the uniform unit law, condition on all earlier residues and the current residues modulo s and ℓ. The new R is coprime to all these moduli. Its residues remain independent uniform units by the Chinese remainder theorem. Section 3 therefore bounds the probability of passing all J tests by (2/3)^J, even though the small factors s can overlap.

The residue hypothesis gives this same upper bound on the limiting upper probability of a square for actual prime tuples. First let X grow with J fixed, then let J grow. Taking the finite union from Section 1 proves the claim.

## 5. Two ways to sample widths

For independently chosen primes up to X the residue hypothesis follows from the prime number theorem in fixed progressions. Conditioning on distinctness has negligible effect.

For integers up to X use Landau's classical asymptotic. For fixed k the counts with k distinct prime factors and with k prime factors counted with multiplicity are each asymptotic to

    (X/log X) (log log X)^(k−1) / (k−1)! .

Here is why the required joint distribution follows without needing a uniform version of that theorem. Fix a modulus D and an ordered list of k unit classes. Pick 0 < δ < 1/k. Count ordered factorizations with one prime above X^δ and k−1 distinct smaller primes in the specified positions and classes. For product u of the smaller primes, the count in the large position is at least

    (1−o(1)) X / (u φ(D) log X)

uniformly, by the fixed progression theorem since X/u ≥ X^(1−(k−1)δ) and the lower cutoff has relative cost O(X^(kδ−1)) for fixed δ and D. In each small position the sum of reciprocals is asymptotic to (log log X)/φ(D) by partial summation. Requiring distinct small primes does not affect the leading term, since the sum of reciprocal squares converges. There are k choices of the large position.

Divide by k! times Landau's count, corresponding to giving each squarefree integer a random ordering of its factors and discarding the remaining integers. This gives lower limiting mass at least 1/φ(D)^k for each prescribed tuple. These lower bounds sum to one, proving both equidistribution and negligibility of the discarded integers in either population. For k = 1 the same conclusion is immediate.

## Scope of review

This is an analytic argument. No finite computation verifies the limiting claim. The main steps needing review here are the moving prime component of the period, uniformity in the other residues, and the reduction to square classes in the linked notes. No priority claim is intended.
