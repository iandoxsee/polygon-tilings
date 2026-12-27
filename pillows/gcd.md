# Common factors of two weighted Aztec 3-pillows

**Proposed theorem, conditional on [Ihle's product formula](README.md#product-input-and-sufficiency).** The fixed factor satisfies a strong divisibility law. For the full polynomial and the paired factor there are four explicit corrections. Two are rational triple values. The other two come from incomparable primitive orders 15 and 20, and 16 and 24.

Use shifted indices N = n+3 throughout. Write F(N) = Zₙ(t) and u = t². Use the [factor split](factors.md) F(N) = S(N)L(N)². Extend all three polynomials by 1 at indices 1, 2 and 3. Normalize gcds to have constant term 1.

## Formula

For M,N ≥ 4 put g = gcd(M,N). For any function f write

    Δf = min(f(M), f(N)) − f(g).

Use brackets for indicators in the following definitions.

    a(j) = j/2 − 1 if j is even, and 0 otherwise
    b(j) = (a(j) − [4 divides j])/2
    c(j) = [7 divides j] + [12 divides j] + 2[30 divides j].

Let E(d,e) be 1 if d divides one of M,N and e divides the other, **and neither d nor e divides g**. Otherwise it is 0. Define

    K = (1+2u)^Δc · (1+5u+5u²)^E(15,20) · (1+6u+7u²)^E(16,24).

Then in ℤ[t],

    gcd(S(M),S(N)) = S(g)
    gcd(L(M),L(N)) = L(g) · (1+u)^Δb · K
    gcd(F(M),F(N)) = F(g) · (1+u)^Δa · K².

Each quotient by the corresponding gcd has nonnegative integer coefficients. Over the complex numbers the gcd simply takes the smaller multiplicity of each factor 1+Au with A positive. The residual products are Galois stable with algebraic integer coefficients. This proves the assertion on coefficients and gives the same normalized gcd after substituting t² for u.

### Examples

| M,N | g | gcd of F(M) and F(N) |
|---|---:|---|
| 7,12 | 1 | (1+2u)² |
| 15,20 | 5 | F(5) · (1+5u+5u²)² |
| 16,24 | 8 | F(8) · (1+u)⁴ · (1+6u+7u²)² |

In particular, **coprime shifted indices** have a nonconstant gcd precisely when one is divisible by 7 and the other by 12 or 30. In that case the gcd is (1+2u)².

## 1. Reduce to incomparable orders

For a triple of roots of unity write A for the squared magnitude of its sum. Its primitive order d is the least common multiple of the orders of all pair ratios. Rotate one point to 1. The resulting triple belongs to the dth roots and contributes at every multiple of d, with identical multiplicity per rotation class. It contributes nowhere else. Its symmetry under conjugation modulo rotation is also independent of the ambient order.

Cancel all classes of primitive orders dividing g. Any further common factor must arise from equal positive A at primitive orders d dividing M and e dividing N, neither dividing g. Thus **neither divides the other**. Conversely every such match contributes subject to multiplicity. The equilateral triple has A = 0 and contributes 1.

For S there is a direct argument. Its values are (1+z+1/z)² for a root z of order at least three, indexed up to inversion. Two such values can agree by equal signed square roots only if z agrees up to inversion. Opposite signs would require the two cosines to sum to −1. Average over all conjugates. For order d ≥ 3 the mean cosine μ(d)/φ(d) is at least −1/2, with equality only at d = 3. Indeed φ(d) ≤ 2 leaves 3, 4 and 6. Thus opposite signs can only give the zero value. This proves the first formula.

## 2. Rational values and their multiplicities

A rational A is an integer, since it is an algebraic integer. For the three pair ratios of orders dᵢ > 1 the mean of A over conjugates is 3 + 2Σ μ(dᵢ)/φ(dᵢ) ≤ 6. Value 1 occurs exactly for an antipodal pair, by the [unit-vector argument](README.md#product-input-and-sufficiency). There are j/2 choices of the pair and j−2 choices of the third point at even order j, with j triples per orbit. This gives a(j). Exactly one is symmetric when 4 divides j and none otherwise, giving b(j) in L.

Here is the entire remaining positive rational spectrum, with one row per sorted primitive gap multiset. A row with three distinct gaps gives two rotation classes exchanged by conjugation. A repeated gap gives one fixed class.

| A | Primitive order | Sorted gaps |
|---:|---:|---|
| 2 | 7 | 1,2,4 |
| 2 | 12 | 1,4,7 |
| 2 | 30 | 1,11,18 |
| 2 | 30 | 6,7,17 |
| 3 | 8 | 1,2,5 |
| 4 | 6 | 1,1,4 |

To prove completeness, write the triple as 1,x,y. The relation

    3 − A + x + 1/x + y + 1/y + x/y + y/x = 0

has at most nine terms, expanding the constant with its sign. Partition it into minimal zero sums. The [short-relations lemma](factors.md#short-relations-lemma) works unchanged with rational signs and nine terms, as the primes up to nine still have product 210. Within each block the ratios of the underlying monomials have order dividing 210.

The within-block exponent differences have rank two. Otherwise a supporting line parallel to their common direction meets the hexagon of the six nonconstant monomials in an edge, since a single extreme vertex cannot cancel. Its two terms cancel, giving an antipodal pair, already excluded. The center terms do not affect this argument. The absolute determinant k of two independent differences is at most four, since they lie in the doubled hexagon and the bound holds at its vertices. Elimination gives x^(210k) = y^(210k) = 1.

The function `rational()` in [spectrum.py](spectrum.py) checks all sorted primitive gaps at divisors of 210k for 1 ≤ k ≤ 4. Its trace test is explained below. This proves the table and excludes 5 and 6. Values 3 and 4 each have just one primitive order. Only 1 and 2 give rational corrections, with the stated exponents.

## 3. Which primes can distinguish two irrational matches?

Suppose the common A is irrational. Let p be a prime whose exponent is larger in d than in e. Then A belongs to the field of (d/p)th roots. Indeed, any automorphism of the dth-root field fixing these roots extends to one fixing the eth roots by the Chinese remainder theorem, since gcd(d,e) divides d/p. We will apply the same reasoning with d and e exchanged.

Write [x] = x + 1/x from now on. Label the three points by their exponents modulo p in the dth roots. They cannot all have the same label by primitivity. The six ratios in A−3 have labels given by differences.

* If p² divides d, expand in the basis 1,ζ_d,…,ζ_d^(p−1) over the (d/p)th-root field. Each nonzero label group must sum to zero. If p is odd and the labels are distinct this gives A = 3. If two labels agree, the two ratios pointing from the singleton to the repeated label cancel, giving an antipodal pair. Both conclusions contradict irrationality. The case p = 2 is treated below.
* If p divides d exactly once, decompose each point as a pth root times a (d/p)th root. Use the pth-root exponents as labels, equivalent up to a unit. In the expansion A−3 = Σ Cᵢ ζ_p^i the coefficients C₁,…,Cₚ₋₁ must be equal, by the prime cyclotomic polynomial. They are sums of the remaining root components.

For p ≥ 5 in the second case, a repeated label leaves an empty nonzero group and hence a cancelling pair. With three distinct labels, an empty nonzero group gives A = 3. Thus p ≤ 7. At p = 7 each nonzero group is a singleton, and the common value is real by conjugation, hence ±1, giving rational A. At p = 5 any three labels can be put in the order 0,1,2 by an affine relabeling. Let x,y be the remaining components of the successive ratios. The coefficient of label 2 is xy, so again the common value is real of modulus one and A is rational.

Consequently the only possible primes of discrepancy are 2 and 3. Since d and e are incomparable, after exchanging them we have

    d = 3 · 2^b · q,     e = 2^a · q,     0 ≤ b < a,     gcd(q,6) = 1.

The exponent of 3 is exactly one by the prime-square argument.

## 4. The two shapes from the factor 3

Set ω = exp(2πi/3). The coefficients C₁ and C₂ at d are conjugate and equal, hence real.

If the three labels are distinct, the three ratios in the cyclic direction of label difference 1 have the form ω times three roots with product one. Their remaining components have real sum. Their second elementary symmetric function is the conjugate of their sum, so their monic cubic has root 1. They are therefore 1,v,1/v. Since ω + ω² = −1, we obtain

    U(v) = 2 − [v].

If two labels agree, rotate the singleton to 1 and conjugate if necessary. The other two points are ωx,ωy where x+y is real. If this sum vanishes the triple contains an antipodal pair. Otherwise the two unit vectors are conjugate by uniqueness for their prescribed sum. Write them as v,1/v. This gives

    V(v) = 3 + [v²] − [v].

In both cases d = 3 ord(v), since the remaining components of the ratios generate the group of order ord(v), prime to three, and their projections to the cube roots generate that group too.

## 5. Comparing the larger power of 2

Suppose first a ≥ 2. At e the label group of odd differences must sum to zero by the prime-square argument. Rotate the unique point of one parity to 1 and call the other two points x,y. Then [x]+[y] = 0, hence y = −x or −1/x. The first gives an antipodal pair, so y = −1/x. The order of x has full 2-part, and x generates all ratios since −1 is a power of x. Put w = x². We have

    W(w) = 3 − [w],     e = 2 ord(w).

Now h = ord(w) is even and prime to three, and ord(v) divides h with power-of-two quotient. The equations W = U and W = V are respectively

    1 − [w] + [v] = 0,      −[w] − [v²] + [v] = 0.

Each has at most six terms. Within every minimal block the monomial ratios have order dividing 30. The within-block differences span two dimensions. Indeed, project the exponent lattice onto a nonzero linear functional annihilating all such differences if their span has smaller rank. No projection value can occur just once. The first equation has projected values 0, ±r, ±s. If both r and s are nonzero the center is alone, and if just one vanishes the extremes are alone. The second has ±r, ±s, ±2s. With s nonzero the pair ±r cannot cover all four distinct other values. With s zero the extremes are alone. This proves the rank claim.

All exponents lie in the diamond with vertices (±1,0),(0,±2). Two differences have absolute determinant k at most eight by checking its doubled vertices. Therefore h divides 30k for 1 ≤ k ≤ 8. Conjugate w to ζ_h and write v = w^i. The exact function `even_case()` gives the whole list.

| Shape | h | i | Conclusion |
|---|---:|---|---|
| V | 4 | 0 | rational value |
| V | 8 | 1,7 | d = 24, e = 16 |
| U | 10 | 2,8 | d = 15, e = 20 |

### When a = 1

Here b = 0. Rotate the e-triple to 1,−x,−y for qth roots x,y, so A = 3 − [x] − [y] + [x/y]. Equating with U or V gives a signed vanishing sum of qth roots. The U relation has nine terms with sum of signs 1, and the V relation ten terms with sum of signs −2.

Partition into minimal signed zero sums. Inside a block the underlying ratios have order dividing 35 by the short-relations lemma, since gcd(q,6) = 1 and the length is at most ten. After normalizing a term to 1, all underlying roots are thus 35th roots. A minimal block involving only fifth roots or only seventh roots is an opposite-sign cancellation of identical terms or a complete prime cycle of one sign. This follows from the prime cyclotomic polynomial.

A minimal block using both primes needs at least ten terms. Group by the seventh-root exponent with coefficients in the fifth-root field. All seven coefficients are equal and nonzero, since zero would contradict minimality. At least one group is a singleton. Scale its signed term to 1. Any group representing 1 by more than one signed fifth root has at least four terms. Indeed its coefficient vector differs from that of 1 by a constant integer vector, and internal cancellations contradict minimality. If all groups are singletons the block uses only the seventh roots after normalization. Otherwise at least 6+4 terms are required.

Cancellations and prime cycles alone cannot give either required sign sum in the available length. Two cycles of length five give 0 or ±10 and a five-cycle plus a seven-cycle is too long. Thus the U case is impossible. The V case must be a single block of length ten. As both v and v² occur, ord(v) = q divides 35. The function `mixed()` checks q = 1,5,7,35 directly and finds no irrational match between primitive orders 2q and 3q.

## 6. Multiplicities of the two exceptional matches

The same computation compares all primitive gap multisets at the two surviving order pairs.

| Orders | Gaps at first order | Gaps at second order | Equation for B = A−3 |
|---|---|---|---|
| 15,20 | 1,4,10 | 3,4,13 | B²+B−1 = 0 |
| 15,20 | 2,5,8 | 1,8,11 | B²+B−1 = 0 |
| 16,24 | 1,6,9 | 5,6,13 | B²−2 = 0 |
| 16,24 | 2,3,11 | 1,6,17 | B²−2 = 0 |

In each pair the two matched values are conjugate and different, since both roots occur by Galois invariance and the check found only two matches. Each gap multiset has three distinct entries and therefore occurs once in L and twice in F. The products of the two linear factors are 1+5u+5u² and 1+6u+7u² respectively. A match remains after cancellation precisely under the stated E condition. This proves the formula.

## 7. What the programs check

Run `python3 -B spectrum.py` in this folder. This is the finite part of the proof. It needs no floating point or external algebra system. At common modulus h the trace of ζ_h^i is Σ r μ(h/r) over r dividing gcd(h,i), by inclusion-exclusion. For each real expression P tested, every conjugate is real, so the trace of P² vanishes exactly when P does. Filtering by trace and squared trace cannot remove equal values. The primitive gap enumeration uses 1 ≤ a ≤ b ≤ c, a+b+c = d and gcd(a,b,d) = 1. The [earlier finite lemma](factors.md#a-finite-test-for-any-order-n) uses the same convention.

Run `python3 -B gcd_check.py 36` for a separate check. It computes F directly from the signed grid determinant, obtains S from the fixed factors and recovers L by exact square root. It checks 1,683 gcds including diagonal pairs for shifted indices 4 through 36. For each prediction it divides both polynomials exactly, then verifies that the two quotients are coprime modulo a prime preserving their degrees. A nonconstant common factor over the rationals would survive that reduction by Gauss's lemma. This second computation tests the result over a finite range. The proof for all orders depends on the arguments above and on the external product identity.
