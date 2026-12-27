# Divisibility of the two pillow factors

[Tong, p. 3](https://arxiv.org/abs/1406.0669) also observed divisibility for the two parts of Propp's factorization. Here is a consequence of the [product formula](README.md) including a proposed classification of polynomial divisibility. The input and factor split are due to [David Ihle's project](https://github.com/Xaragan/Mathebeweise/blob/2fe05b536b7b8ab257f3522e67293772ca7d3a35/Mathebeweise/Pillow/Propp.lean#L92).

Index the factors by **shifted order** N=n+3 ≥ 4. On triples modulo rotation, complex conjugation is an involution. Put the factors 1+A(T)t² from the fixed orbits into S(N), and take one factor from each two-cycle for L(N). Thus

    Zₙ(t) = S(N) L(N)².

These polynomials have nonnegative integer coefficients by Galois invariance. The fixed triples have two equal cyclic gaps, i.e. they are rotations of {1,ζ^j,ζ^(−j)} with 1 ≤ j < N/2. This follows because conjugation reverses the gap sequence. The two-cycle factors are well defined because conjugation preserves A. At t=1 the fixed product is the “small” factor of Propp's conjecture. In Ihle's proof its cube is the product over symmetric triples containing 1. Every nontrivial contributing rotation class has three such representatives. See [small_eq_prod](https://github.com/Xaragan/Mathebeweise/blob/2fe05b536b7b8ab257f3522e67293772ca7d3a35/Mathebeweise/Pillow/Small.lean#L169). The positive square root of the remaining quotient is then L(N)(1).

Embedding Mth roots in Nth roots when M divides N preserves and reflects equivalence by rotation, and commutes with conjugation. Thus **both factors divide separately**, with nonnegative integral polynomial quotients by the same Galois argument. This includes Tong's separate numerical divisibilities. It is a short corollary of the existing product structure.

See also the [gcd formula for each factor](gcd.md), including the two irrational matches between incomparable primitive orders.

## Proposed converses

S(M) divides S(N) exactly when M divides N. Match the factor from j=1 at order M to a factor at order N. Its positive square root 1+2 cos(2π/M) is at least one, and no permitted j at order N gives −1. Equality of cosines gives j/N=1/M.

For L(M) dividing L(N) the proposed complete answer is as follows.

| M | Permitted N ≥ 4 |
|---:|---|
| 4, 5 | all |
| 6 | even N ≥ 6 |
| 7 | multiples of 7, 12 or 30 |
| ≥ 8 | multiples of M |

For M ≥ 9 use the triple with exponents 0,1,3. Its gaps 1,2,M−3 are distinct. The value A equals three plus twice the sum of cosines at indices 1,2,3. Under multiplication by any unit a the three indices remain distinct up to sign. By strict decrease of cosine on [0,π], equality with the original sum requires preservation of {±1,±2,±3}. Then a=±1. Indeed ±2 would introduce 4, and ±3 would introduce 6, with 3 a nonunit at M=9. The unit argument in [the main proof](README.md) applies unchanged. For the parity step, even M ≥ 6 has a nonsymmetric triple containing an antipodal pair, for instance exponents 0,1,M/2. Its value 1 forces N even.

For 4 and 5 all triples are symmetric. For 6, 7 and 8 enumerate the possible unordered distinct positive gaps adding to M. They give respectively

    L(6) = 1+t²,   L(7) = 1+2t²,   L(8) = (1+t²)(1+3t²).

In fact each distinct gap multiset gives one two-cycle. An antipodal pair gives the first factor, and the other values follow from the cosine sums or the check below. It remains to decide when a triple can have value 2 or 3.

## A finite test for any order N

Rotate a triple to 1,x,y. Its exact order d is the least common multiple of the orders of x,y, hence divides N. A value v=2 or 3 gives a vanishing sum of at most seven roots of unity,

    3−v + x + 1/x + y + 1/y + x/y + y/x = 0.

Partition the terms into minimal nonempty zero sums. By the short-relations lemma below, within each block the ratio of any two terms has order dividing 210. Regard terms as monomials in x,y. Their exponents are the six vertices of the hexagon |u|,|w|,|u+w| ≤ 1, with its center included when v=2.

The differences within blocks span two dimensions. Otherwise every block lies on a line in a single direction. A supporting line parallel to that direction cannot touch just one vertex, since there are no singleton blocks. Thus it contains a pair of adjacent vertices forming a zero sum. Their ratio is x, y or x/y up to inversion, forcing an antipodal pair and v=1.

Take two independent differences. Their absolute determinant k is at most four, by bilinearity and checking the six vertices of the doubled hexagon containing both. Raising the two monomial ratios to 210 and eliminating one variable at a time gives x^(210k)=y^(210k)=1. Hence d divides one of 210, 420, 630, 840.

For each such divisor d, [factors.py](factors.py) enumerates sorted positive gaps a,b,c summing to d with gcd(a,b,d)=1. Write B for the sum of the six roots at exponents ±a,±b,±c. The trace of ζ_d^i is the sum of q μ(d/q) over q dividing gcd(i,d), by inclusion-exclusion on primitive roots. We test the mean of B for −1 or 0 and require the variance over conjugates to vanish. All conjugates are real, making this exact. Running `python3 factors.py` gives precisely these possibilities.

| v | d | One witnessing gap triple |
|---:|---:|---|
| 2 | 7 | 1,2,4 |
| 2 | 12 | 1,4,7 |
| 2 | 30 | 1,11,18 |
| 3 | 8 | 1,2,5 |

All are nonsymmetric. Every witness embeds at each multiple of its exact order. This proves the small cases subject to the finite test.

### Short-relations lemma

Here is the needed case of [Mann's theorem on linear relations between roots of unity](https://doi.org/10.1112/s0025579300005210). Divide a minimal relation of at most seven terms by its first term and let h be the joint order. For any prime p dividing h, expand the relation in powers 0 through p−1 of a primitive hth root over the field of (h/p)th roots. If p² divides h, the degree is p and each coefficient vanishes. Minimality then puts every term in the same residue class, contradicting the choice of h. Otherwise use a primitive pth root instead as generator. Its degree is p−1, so the p coefficients are equal by the prime cyclotomic polynomial. If zero, the same minimality contradiction applies. Hence all p groups are occupied and p ≤ 7. Thus h divides 210.

The default check also computes S from the fixed factors by exact traces, obtains L by taking the power-series square root of Z/S using the independent determinant for Z, and tests both tables through order 12. For a longer test including shifted order 30 run `python3 -B -c "from factors import compare; compare(27)"` in this directory.
