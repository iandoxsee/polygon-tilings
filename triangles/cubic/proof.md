# The ordinary hexagon problem by a cubic recurrence

**Proposed computer-assisted theorem.** For each n ≥ 9, some convex hexagon admits a tiling by n equilateral triangles of n−4 distinct sizes. Consequently the upper bound in [Christian Richter, arXiv:1903.10431v1, Theorem 1(e)](https://arxiv.org/abs/1903.10431v1) is attained throughout this range. The repeated sizes here may occur with the same orientation. The stronger t-perfect problem has a separate partial result in [the main note](../proof.md).

The only substantial Diophantine input is a standard explicit lower bound for nonzero linear forms in logarithms. A two-pass reduction with rational numbers then takes the finite check down to a few hundred orders. The accompanying Python programs use only integers in the certificates. As with any new computer-assisted argument, independent review is desirable.

## 1. The construction

Write h=n and suppose h ≥ 11. Make integer rows

    P₀ = P₁ = (1,0),   P₂ = (0,1),    Pᵢ₊₃ = Pᵢ₊₂ − Pᵢ.
    H = h+4,   sᵢ = det(Pᵢ,P_H),     Q = s_{h+1}.

The test for this template is

    |sᵢ|,  0 ≤ i ≤ h−1,  i ≠ 1,    are nonzero and all distinct.           (1)

Indeed Pᵢ₊₅ = −Pᵢ−Pᵢ₊₁, so s_h = −s_{h−1}. Hence Q = −s_{h−1}−s_{h−2} ≠ 0, and we can change all signs to make Q positive. Put x=s₀, y=s₂. Form the scalar list

    v₀,…,v₄ = 0,0,−x,x−y,x,     vᵢ₊₅ = −vᵢ−vᵢ₊₁     (0 ≤ i < h).

Afterwards increase v_{h+2} by Q. Use triples as in Section 2 of the main note, with colors given by index modulo 3.

| White | Black |
|---|---|
| (0,2,4) | (0,1,2), (2,3,4) |
| (i,i+1,i+5), 0 ≤ i < h | (i,i+4,i+5), 0 ≤ i < h |
| (h,h+1,h+2), (h+2,h+3,h+4) | (h,h+2,h+4) |

Every pair has the same multiplicity in both lists. For differences 1 and 4 the middle block leaves precisely the end imbalances canceled by the caps. Pairs of difference 5 match within the block, and those of difference 2 match in the caps.

Before increasing v_{h+2}, the middle black sums are vᵢ₊₄−vᵢ₊₁ = sᵢ. Indeed the first three are x,x,y, and the recurrence follows from

    z⁵+z+1 = (z²+z+1)(z³−z²+1),     z⁴−z = z(z−1)(z²+z+1).

Extend the unmodified recurrence as needed. The two right white sums before the increase are −s_{h+1} and −s_{h+3}, since vᵢ+vᵢ₊₁+vᵢ₊₂ = vᵢ₊₂−vᵢ₊₅. Both equal −Q because s_{h+3}−s_{h+1}=−s_{h−1}−s_h. After the increase all white sums are zero except the root (h−3,h−2,h+2) of sum Q. The left black sums are −s₀ and −s₃. The right black sum after the increase is s_h since its difference from the first right white sum is v_{h+4}−v_{h+1}.

The three black triples sharing a pair with the root are at i=h−7,h−3,h−2, with sums respectively

    s_{h−7},   s_{h−3}+Q = s_{h−1}−s_{h−2},   s_{h−2}+Q = −s_{h−1}.

All are nonzero by (1). Every other middle black sum is unchanged. The oriented boundary argument of Section 2 of the main note now gives an exact dissection of the large triangle. Explicitly, order a triple's scalar values by color and subtract them from the similarly ordered root values. If the first two differences are a,b and the triple sum is d, take the tile with vertices (a,b),(a+d,b),(a,b+d) in a 60° basis.

Each of the three root indices occurs in three black triples, hence a positive-length tile separates the two corner tiles on each side. Removing the three indicated corners leaves a convex hexagon tiled with h triangles. The repeated sizes are exactly one triple (s₀, s₁, −s₀) and two pairs (s₃, −s₃) and (s_{h−1}, s_h). This gives h−4 distinct sizes.

## 2. Three angle estimates

We prove (1) at all h ≥ 315. Write f(z)=z³−z²+1. It is irreducible over the rationals by the rational root test, with roots a real and b,c conjugate, Im b > 0. Put κ=|b| and θ=arg b. Simple substitution and the coefficient identities give

    −0.755 < a < −0.754,    |a|=κ⁻²,    1.15 < κ < 1.16,
    Re b=(1−a)/2,   0.73 < Im b < 0.76.

By the generating functions (1−z²)/(1−z+z³) and z²/(1−z+z³),

    Pᵢ = Σ_{r=a,b,c} rⁱ C_r,   C_r = (r²−1,1)/f′(r).

Here each component of C_r has modulus < 2 and

    |det(C_b,C_c)| = |b²−c²|/|f′(b)|² > 0.04.

For instance |f′(b)|=|b−a||b−c| lies between 2 and 4. Other pair determinants have modulus ≤ 8.

The rows Pᵢ, excluding i=1, are nonzero and distinct up to sign. Indeed det(Pᵢ,C_b) has leading term cⁱ det(C_c,C_b), with relative error ≤ 200κ^(−3i), below 0.01 for i ≥ 30. Its modulus therefore grows strictly thereafter. At i=100 it exceeds 0.039·1.15^100, larger than 16·1.16^30, an upper bound through 30. The indices through 100 are checked directly in `test.py`.

A failure of (1) means

    det(U,P_H)=0,   U=Pᵢ + εPⱼ,   i≤H−5.

For a pair take i>j≥0, ε=±1, and exclude index 1 from both. For one row take ε=0 and j=0, allowing i=0. Set δ=i−j. In particular U ≠ 0. We obtain

    |sin((H−i)θ)|                                  ≤ 10⁶ κ^(−δ),          (2)
    |sin((H−j)θ − arg(b^δ+ε))|                     ≤ 10⁶ κ^(−i−2j),       (3)
    |sin(Hθ + arg det(U,C_b) − π/2)|                     ≤ 10⁶ κ^(−3H).         (4)

For (3), put G_r=rⁱ+εrʲ. The terms for (b,c),(c,b) in the determinant add to a quantity of modulus

    2 |det(C_b,C_c)| |G_b| κ^H |sin((H−j)θ − arg(b^δ+ε))|.

Here |G_b| ≥ κⁱ/8. The remaining terms have total modulus ≤ 32(κ^(H−2j)+κ^(i−2H)), giving (3). Separating the contribution of εbʲ in the same computation gives (2), since i+2j ≥ δ. For (4), the b,c terms of det(U,P_H) sum to twice the real part of b^H det(U,C_b). The quarter turn in (4) converts that cosine to a sine up to sign.

For U=(u,v) real, w=u−(b²−1)v satisfies |v|≤|w| and |u|≤4|w| since |Im b²|>1. Thus |det(U,C_a)| ≤ 10|w| ≤ 40|det(U,C_b)|, sufficient for (4).

None of the three sines vanish in the supposed failure. For the first, b^(H−i) cannot be real. A real number in the embedded field ℚ(b) is rational, since otherwise it generates this whole cubic field and forces b to be real. The power is a unit and its absolute value exceeds 1. For (3), reality of (b^δ+ε)b^(j−H) would give a rational algebraic integer, yet its modulus lies strictly between 0 and 2·1.15^(−5)<1. Here b is a unit since f has constant term 1. For (4), vanishing would force det(U,C_a)=0 from the original determinant. This is impossible since U is nonzero rational and a² is irrational.

## 3. A first bound on H

We spell out the quantitative input to keep the ensuing finite calculation auditable. We use the standard explicit Baker–Wüstholz theorem on linear forms in logarithms, e.g. A. Baker and G. Wüstholz, *Logarithmic Forms and Diophantine Geometry*, Cambridge University Press, 2007, Chapter 9. In the form needed here, for at most three nonzero logarithms of algebraic numbers in a field of degree d ≤ 6, with integer coefficients of magnitude ≤ B, B ≥ 10, a nonzero linear combination Λ satisfies

    log|Λ| > −10²⁰ log B · ∏ max(1,h(α),|log α|).

Here h(α) denotes the absolute logarithmic Weil height, with natural logarithms. This deliberately weak constant dominates 18(k+1)! k^(k+1) (32d)^(k+2) log(2kd) for 1 ≤ k ≤ 3. Each height factor dominates the modified height max(h(α),|log α|/d,1/d). A term with logarithm zero may be omitted.

Write one of the sines as sin(mθ+φ). In the three cases the values of η=exp(2iφ) are

    1,    (c^δ+ε)/(b^δ+ε),    −det(U,C_b)/det(U,C_c).

These and b/c lie in the splitting field of f of degree at most 6. For t=0,δ,i respectively, h(η) ≤ 100(t+1), and h(b/c) ≤ 2. To see this, each root has height < 1. Apply h(xy),h(x/y) ≤ h(x)+h(y) and h(x+y) ≤ h(x)+h(y)+log 2. The two integer components of U are at most 2^(i+1) in magnitude by the recurrence, and the determinant is [u−(b²−1)v]/(3b²−2b) or its conjugate.

Taking principal logs and choosing ℓ so that

    Λ = m log(b/c) + log η − 2ℓ log(−1)

has imaginary part in [−π,π], the coefficients are bounded by 10H. This pure imaginary form is nonzero by the preceding paragraph. Since |sin(mθ+φ)| ≥ |Λ|/π, the displayed theorem gives

    log|sin(mθ+φ)| > −10²⁴(t+1) log(10H).

With A=10²⁶ log(10H), inequalities (2)–(4) imply

    δ ≤ A,   i ≤ A(δ+1),   H ≤ A(i+1).

Consequently H ≤ 4A³ and H < 10^100 by monotonicity of H/log³(10H) for large H.

## 4. Two finite reductions

The accompanying `reduce.py` certifies lower bounds

    ||mτ−μ|| > 10^(−B),      τ=θ/π,   μ=−φ/π                           (5)

for the distance to the nearest integer. The three phases are taken in the order (2)–(4). The use of the letter B in this section is independent of the coefficient bound above.

| Maximal m | B | E | Phase indices checked |
|---|---:|---:|---|
| 10^100 | 112 | 2000 | first, then second for 1 ≤ δ < E and ε=±1 |
| 10^35 | 50 | 940 | as above, then third for all allowed i < E |

For the first phase use m ≥ 5. For the second use m ≥ δ+5. For a single row the second sine is already the first and δ=i. For the third phase use m ≥ max(i+5, ⌈E/3⌉).

In each row 10⁶·1.15^(−E) < 10^(−B). Since |sin πx| ≥ 2||x||, the first checks force δ < E, and the second force i < E. In the first pass this gives H ≤ 2000·10²⁶ log(10H) < 10^35 by H < 10^100. The second pass therefore applies. After the first two checks of that pass, the third check contradicts (4) for H ≥ ⌈940/3⌉ = 314. This is more than sufficient for all h ≥ 315.

### Integer certificate for (5)

Let D=2^P with P=900 and 400 respectively. The program constructs integers x and y approximating Dτ and Dμ with absolute errors at most 2^40, allowing whole turns. Set M equal to the upper bound on m. If (5) failed we would have, for some integer z,

    |mx−y−zD| ≤ e = (M+1)·2^40 + ⌊D/10^B⌋ + 1.

The program finds a rational p/q near x/D by continued fractions, with q > M and gcd(p,q)=1. It checks

    L = M|qx−pD| + qe < D/2.

Necessarily |qy−kD| ≤ L where k=mp−zq. Thus k must be the nearest integer to qy/D, and m must then be the unique residue kp⁻¹ modulo q in [0,q). Testing that residue against the prescribed m range and the original integer inequality suffices. In the logged computations no residue needed this last comparison. The choice of p/q is immaterial provided the displayed conditions are checked.

### Angle errors

The setup bisects the unique real root of f in (−1,0) and forms intervals for b using Re b=(1−a)/2 and |b|²=a²−a. All intervals have integer endpoints in units 1/D and use outward rounding. For the second phase the argument is taken from b^δ+ε. For the third it is taken from [u−(b²−1)v] times the conjugate of f′(b), a positive multiple of det(U,C_b). The quarter turn uses exactly D/2.

For each complex number the routine `phase` takes the two lower endpoints as coordinates. It checks that the sum of the interval widths is at most 2^30/D times their maximum absolute coordinate. The change in argument modulo a whole turn is therefore at most 2^31/D radians, by integrating along the straight displacement. Reduce the angle of the endpoint pair by quadrant and exchange of coordinates to atan(t) with 0 ≤ t ≤ 1. With J=1024 and j=⌊Jt⌋, write

    atan(t) = atan(j/J) + atan((Jt−j)/(J+jt)).

The last argument is at most 1/J. Table entries above 1/2 use atan(t)=π/4−atan((1−t)/(1+t)), and π uses Machin's formula 16 atan(1/5)−4 atan(1/239).

In `atan_small`, 0 ≤ t ≤ 2^(−r), r ≥ 1. The scaled first power is rounded down with error < 1 unit. The rounded square has error ≤ 2 units, and every scaled odd power has error ≤ 4 units by induction, since multiplication by the rounded square contracts by at least a factor four and incurs at most three more units of error. Division by the odd denominator introduces at most one more unit. There are at most 452 terms, with alternating-series tail < 1 unit at the full cutoff, or ≤ 4 units when a rounded power becomes zero. Thus each small arctangent errs by < 3000 units and π by < 60,000. Even allowing all quadrant adjustments and final division by the approximate π, the resulting scaled angle error, including the interval displacement, is < 2^40. This establishes the error budget in (5).

## 5. Completion and reproduction

Run from this directory with unoptimized Python 3.10 or newer.

    python3 reduce.py
    python3 test.py
    python3 ordinary.py 100 | python3 ../verify.py

The second computation checks (1) for 11 ≤ h ≤ 314. It succeeds except at 18, 20, 22, 26, 42, where the alternate generator in the main note provides direct coordinates checked by the geometry verifier. Richter's Theorem 1(e) covers 9 and 10. This completes the proposed ordinary result without any need for Laurent's theorem or a large search through orders.
