# Divisibility and gcds of Aztec 3-pillow polynomials

**Start with the [gcd theorem](gcd.md).** It predicts the entire common polynomial for every pair of orders, conditional on the product formula below. If the shifted indices are coprime, the only possible nonconstant gcd is (1+2t²)². This occurs precisely when one shifted index is a multiple of 7 and the other is a multiple of 12 or 30. For general indices there are also two irrational matches, at primitive orders 15 and 20, and 16 and 24.

The [finite part of the proof](spectrum.py) and [independent determinant comparisons](gcd_check.py) run with Python 3.10 or later and the standard library. From this directory run

```sh
python3 -B spectrum.py
python3 -B gcd_check.py 36
python3 -B check.py
python3 -B factors.py
```

The first command verifies the finite spectrum classification. The second checks 1,683 gcds. The last two test the divisibility criteria. Keep Python assertions enabled.

## When does one polynomial divide another?

An Aztec 3-pillow of order n has two central rows of 2n squares. Going up one row moves the left endpoint three squares right and the right endpoint one square left. Complete the lower half by a half-turn. Let Zₙ(t) count domino tilings, weighted by t for each vertical domino.

**Proposed consequence of an external product formula.** For positive m,n put M=m+3 and N=n+3. In ℤ[t],

* for m ≥ 2, Zₘ divides Zₙ exactly when M divides N,
* for m = 1, Z₁ divides Zₙ exactly when N is even.

Every quotient in these cases has nonnegative integer coefficients. Thus Z₁ divides Z₃ although 4 does not divide 6. Specializing to t=1 loses information even for m ≥ 2. For example Z₂(1)=5 divides Z₃(1)=20 although 5 does not divide 6.

[Forest Tong](https://arxiv.org/abs/1406.0669) asked about the forward implication for the numbers at t=1, also [Lai, Problem 29](https://arxiv.org/abs/2109.01466). [David Ihle’s Mathebeweise project](https://github.com/Xaragan/Mathebeweise/tree/2fe05b536b7b8ab257f3522e67293772ca7d3a35) reports Lean proofs of the product formula and that implication. The proposed extensions are the weighted converse, the exceptional orders for each factor, and the gcd formulas. We take the product formula as a hypothesis. We inspected the theorem statement and have not rebuilt the Lean development.

The [two-factor classification](factors.md) treats the small and square parts separately.

## Product input and sufficiency

For a triple T of distinct Nth roots of unity put A(T) = |∑ᵤ∈T u|². By [Pillow.product_formula](https://github.com/Xaragan/Mathebeweise/blob/2fe05b536b7b8ab257f3522e67293772ca7d3a35/Mathebeweise/Pillow/Main.lean#L363), in orbit notation,

    Zₙ(t) = ∏ [1 + A(T)t²],

over triples up to common rotation by Nth roots. The source gives the Nth power over all triples. A triple with nontrivial stabilizer is equilateral and contributes 1. All other orbits have size N. Both constant terms are one.

When M divides N, include the Mth roots among the Nth roots. Two triples of Mth roots equivalent under the larger group already differ by an Mth root, by comparing one matched pair. Cancel the corresponding factors. The product left over is Galois invariant, with algebraic integer coefficients, hence integral. Its real coefficients are nonnegative.

Now A(T)=1 iff the triple contains an antipodal pair. Indeed, add the negative of the sum as a fourth unit vector. Four unit complex numbers summing to zero pair off as opposites. To see this, group them into two pairs and negate the second pair. Two unit vectors with prescribed nonzero sum are unique up to interchange by their common chord midpoint. A zero sum already gives an opposite pair. This proves the criterion. Since Z₁=1+t², the small-order statement follows. Removing a single such factor again gives a nonnegative integral quotient. Also, for every even M, divisibility forces N even.

## Recovering the index from one factor

Assume M ≥ 5 and Zₘ divides Zₙ. Take the triple consisting of 1 and its two immediate neighbors among the Mth roots. Its squared sum is

    A = (1 + 2 cos(2π/M))².

One complex zero of 1+At² must come from a factor of Zₙ, so A is also a triple value for N and in particular belongs to ℚ(ζ_N), with ζ_j = exp(2πi/j).

Put g = gcd(M,N). Every unit a modulo M that is 1 modulo g acts on ζ_M by raising it to a while fixing ζ_N. Indeed solve the two congruences a modulo M and 1 modulo N for the exponent of an automorphism of ℚ(ζ_lcm(M,N)). It must fix A. Since 1+2 cos(2π/M)>1 and 1+2 cos θ ≥ −1, equality of the squares forces equality of the cosines. Thus a is ±1 modulo M.

If g > 2 only +1 occurs. Reduction of units modulo M to units modulo g is surjective by the Chinese remainder theorem, so φ(M)=φ(g). By the prime factor formula for φ, either M=g or M=2g with g odd. The latter is impossible since M even forces N even. If g ≤ 2 all units modulo M are ±1, so φ(M) ≤ 2. For M ≥ 5 this leaves only M=6.

## The exceptional field at M=6

Here N is even and the required value is A=4. Suppose 3 does not divide N. For the three unordered pairs of a witnessing triple let d₁,d₂,d₃ be the orders of their ratios. The sum of the three real parts of these ratios is (4−3)/2. Average over the automorphisms of ℚ(ζ_N) to obtain

    ∑ μ(dᵢ)/φ(dᵢ) = 1/2.

Indeed a ratio of order d ranges uniformly over primitive dth roots, whose sum is μ(d) by Möbius inversion. Every dᵢ is greater than one and prime to three.

For odd d the summand is at most 1/24. A positive value requires at least two distinct primes ≥5,7. A multiple of four gives zero. For d twice an odd number the maximum is 1/4 at d=10, and otherwise it is at most 1/6. At most two orders are twice odd, since the quotient of two elements of such orders has odd order. If either of the two largest terms falls below 1/4 the sum is at most 1/4+1/6+1/24 < 1/2. With two orders 10, the remaining ratio is a nontrivial fifth root, contributing −1/4. This too is impossible. Hence 3 divides N, completing the proof.

## Independent finite check

Run `python3 check.py` here. The program constructs the signed bipartite adjacency matrix with horizontal entries h, upward entries 1 and downward entries −1 at even cells. Each elementary face has negative sign product and the board has no holes. The planar determinant rule therefore counts tilings in absolute value. Eliminate each non-bottom odd variable using the even cell immediately below. This leaves the even top equations on the odd bottom variables, with only unit pivots removed.

Every row has even length. Counting cells in odd-numbered rows shows that the number of vertical dominoes is even. The upper half also has even area, so the total number of dominoes and hence the horizontal count are even. First evaluate at h=1 to obtain the total T. Choose h a power of two with h² > T. Evaluation at h then packs the horizontal counts in base h² without carries. Reverse the coefficients to count vertical dominoes and check their sum against T. Divide the polynomials directly for every ordered pair through order 12. The tests use no roots of unity. The finite counts can also be compared with [OEIS A112833](https://oeis.org/A112833).
