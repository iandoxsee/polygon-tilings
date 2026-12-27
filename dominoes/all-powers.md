# Density one for all powers of a fixed number of primes

**Proposed theorem for independent review.** Fix k ≥ 1. Choose an ordered tuple of k distinct primes uniformly among the primes up to X. With probability tending to one as X grows, Stanley's explicit domino denominator Qₙ₋₁ has simple roots **simultaneously for every**

    n = p₁^a₁ ⋯ pₖ^aₖ,     a₁,…,aₖ ≥ 1.

The same tuples work for arbitrary nonempty subsets of their primes. The exponents may depend on the primes and be arbitrarily large. This concerns [Guo and Tao's Conjecture 10](https://arxiv.org/abs/2605.28195v1). The width is n−1.

This combines the [fixed-exponent density argument](one.md) with a new cutoff for mixed Sylvester–Pell factors. The cutoff also gives a finite sufficient test for a given prime set under a simple divisibility restriction. There is no effective exceptional fraction at any particular X here, and k is fixed. The unrestricted conjecture remains open in these notes.

## The key example

Take p = 317, q = 331. For mixed divisors m write m = pqv, v = pⁱqʲ. The cutoff below is (p−1)(q−1)/2 = 52,140. Since even 317² exceeds it, just three cases need individual tests.

~~~text
                        exponent of q in m
                        1       2       3       4   …
 exponent of p     1    test    test    bound   bound
        in m       2    test    bound   bound   bound
                   3    bound   bound   bound   bound
                   4    bound   bound   bound   bound
                   ⋮      ⋮       ⋮       ⋮       ⋮
~~~

For each remaining v, the table gives four Pell residues modulo ℓ. Their product has the same quadratic character as the ratio P(v)P(vpq)/(P(vp)P(vq)), since the denominators are units.

| v | ℓ | P(v), P(vp), P(vq), P(vpq) | Product mod ℓ |
|---:|---:|---|---:|
| 1 | 13 | 1, 10, 3, 8 | 6 |
| 317 | 19 | 5, 16, 17, 18 | 8 |
| 331 | 19 | 3, 17, 1, 5 | 8 |

Each product is a nonsquare. Check the table by starting at (0,1) and iterating (a,b) ↦ (b,a+2b) modulo ℓ. Neither prime divides the other plus or minus one. Together with the prime-power result, the reduction in Section 2 gives simple roots for all widths 317ᵃ331ᵇ−1 with a,b ≥ 1.

## 1. A nonsquare cutoff

Let m be odd with at least two distinct prime factors. Write r = rad(m) for their product and v = m/r. Then

**If v ≥ φ(r)/2, the norm Lₘ is not a square.**

Write α = 1+√2, β = 1−√2 = −1/α and P(j) = (αʲ−βʲ)/(2√2). From [the norm formula](README.md),

    Lₘ = ∏_{d|r} P(vd)^μ(r/d).

Put J = φ(r)/4. This is an integer at least 2, since r contains at least two distinct odd primes. With t = αᵛ and z = t⁻², every vd is odd, so P(vd) = tᵈ(1+zᵈ)/(2√2). The constant factors cancel and Σ d μ(r/d) = φ(r). Consequently

    √Lₘ = t^(2J) F(z),
    F(z) = ∏_{d|r} (1+zᵈ)^(μ(r/d)/2) = Σ_{i≥0} cᵢ zⁱ.

Take the branch positive at zero. Approximate the square root by the rational number

    A = c_J + Σ_{0≤i<J} cᵢ ( t^(2J−2i) + t^(−2J+2i) ).

The paired powers are integral traces, since the conjugate of t is −1/t. The argument below checks both the denominator and the accuracy of A.

### Why A misses every integer

Put H = F²−1. It is a power series with integer coefficients, zero constant term and linear coefficient μ(r) = ±1. Expand

    F = Σ_{j≥0} bⱼ Hʲ,     bⱼ = binom(1/2,j).

The 2-adic valuation of bⱼ drops by 1+ν₂(j) at each step j ≥ 1, by the ratio of consecutive terms. Also 4ʲ bⱼ is integral. For instance, for j ≥ 1 it equals (−1)^(j−1) times twice the (j−1)st Catalan number.

In cᵢ the contribution bᵢ μ(r)ⁱ has strictly lower valuation than all the contributions from j < i. Hence ν₂(cᵢ) = ν₂(bᵢ) and 4ⁱ cᵢ is integral. In A, the unpaired term c_J has uniquely lowest valuation, which is negative. Thus A belongs to 4^(−J) times the integers and is nonintegral. Its distance to any integer is at least 4^(−J).

### Why the error is smaller

The binomial coefficients of exponents ±1/2 all have absolute value at most one. At z = 1/2 this gives the uniform estimate

    Σ |cᵢ| 2^(−i) ≤ ∏_{d odd, d≥1} (1−2^(−d))⁻¹ < 4.

Indeed −log(1−x) ≤ 2x for 0 ≤ x ≤ 1/2, and the sum of 2·2^(−d) over the positive odd d is 4/3 < log 4.

The series tail and added conjugates are bounded separately. Factor |cᵢ| 2^(−i) out of each term. For i ≥ J+1 the remaining factor 2ⁱ t^(2J−2i) is largest at J+1, and for i < J the remaining factor 2ⁱ t^(−2J+2i) is largest at J−1. Thus

    |√Lₘ − A| < 4 (2^(J+1) + 2^(J−1)) / t² = 10 · 2^J / t².

If v ≥ 2J then t² ≥ (17+12√2)^J > 32^J > 10·8^J for J ≥ 2. This puts the error below 4^(−J), proving the cutoff.

## 2. A finite reduction for prime supports

Let S be any finite set of primes larger than 13, with no distinct p,q in S satisfying q | p−1 or q | p+1. The [support argument, Section 4](support.md#4-certifying-all-exponents-at-once) gives two facts for every mixed order m supported on S. The norm is odd, and if p divides both m and Lₘ then r/p divides p−1 or p+1. The latter is impossible under our hypothesis.

Thus a nonsquare Lₘ supplies an odd valuation at an odd prime outside m. The [prime-power argument](README.md) already handles orders with a single prime. All real cyclotomic degrees in question are at least three. The separation argument in [Sections 1–2](support.md) now proves simplicity for all nontrivial products on S if we can verify nonsquareness just for

    r a product of at least two distinct primes from S,
    m = rv,   every prime of v divides r,   1 ≤ v < φ(r)/2.

This is a finite sufficient criterion. Failure to obtain a witness does not by itself imply repeated roots.

## 3. Why the cutoff works uniformly for almost every tuple

For fixed k ≥ 2 discard tuples with any prime at most X^(k/(k+1)). Their proportion tends to zero by the prime number theorem. Also discard tuples containing a pair with q | p±1. Even among integers there are O(X log X) such pairs up to X by summing 2(X/q+1) over q. Their proportion among prime pairs tends to zero. A finite union over positions suffices.

For any mixed divisor m using exponents eᵢ ≥ 1 on its support, write E = Σ(eᵢ−1) there. If E ≥ k+1, then

    v > X^k ≥ r > φ(r)/2,

so the cutoff handles all such m at once. If E ≤ k, each eᵢ ≤ k+1. The [fixed-exponent argument, Sections 1–4](one.md) proves that for each fixed mixed exponent vector the square event for Lₘ has limiting probability zero. We use that intermediate norm assertion directly. A finite union over subsets and the remaining vectors gives nonsquareness for all these orders with probability tending to one.

Consequently the finite criterion holds for almost every tuple. This proves the proposed result. For k = 1 use the prime-power theorem directly. There is no exchange of a limit with an infinite union of exceptional sets.

## Review scope

The cutoff in Section 1 is elementary given the norm formula. Section 3 depends on the analytic argument of the earlier draft, including its character-sum estimate. The worked example uses no density theorem. None of these mathematical steps has been formally verified or independently refereed.
