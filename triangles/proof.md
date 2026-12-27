# Consecutive near-perfect dissections into equilateral triangles

*Research note for review. Existence is certified by explicit coordinates or mathematical arguments. The upper bounds used to infer optimality are those of [Christian Richter, arXiv:1903.10431v1](https://arxiv.org/abs/1903.10431v1), Theorems 1 and 2. The literature and priority of these constructions need independent review.*

## Main result

A **t-perfect** tiling has no two tiles that are translates. Equilateral triangles of opposite orientations may occur at a common size. All boards here are convex.

**Proposed theorem.** For each of the following orders there is a t-perfect tiling attaining the indicated number of distinct tile sizes. These ranges are infinite, with no unknown cutoff.

| Board | Orders n in the construction | Distinct lengths |
|---|---|---|
| Hexagon | 11, 14, 15 and every n ≥ 17 | n−4 |
| Trapezoid | 14, 17, 18 and every n ≥ 20 | n−4 |
| Parallelogram | 15, 18, 19 and every n ≥ 21 | n−4 |
| Triangle | 15, 18, 19 and every n ≥ 21 | n−5 |

Use Sections 1–3 below for the construction, the polynomial and endpoint facts from Sections 4–5, and the [effective reduction](effective.md) to certify the recurrence for every h ≥ 1200. The remaining orders are checked directly in Section 6. The Laurent argument in Section 4 also gives an independent proof with an unspecified threshold.

An independent [cubic recurrence](cubic/proof.md) gives ordinary hexagons with n−4 sizes, allowing translates.

Together with Richter's Theorems 1–2, these results give the ordinary hexagon optimum n−4 for every n ≥ 9 and the t-perfect triangle optimum n−5 for n=15 or n ≥ 17. No new impossibility computation is needed for either conclusion.

### Why this recurrence

The geometric starting point is a list of intersections of three lines in the triangular lattice directions. A vertex where three lines concur imposes a zero sum on three line parameters. Three lines bounding a tile give a signed side length instead. Pair a periodic run of intersections at indices (i,i+2,i+7) with tiles at (i,i+5,i+7). The first condition propagates the parameters by a seven-step recurrence, and the tile lengths are differences of parameters three indices apart. The two irrelevant degrees of freedom in the line offsets cancel. This leaves a five-step recurrence. At the two ends the finite lists of triples in Section 2 impose boundary conditions. Reading the recurrence backwards gives a two-component choice at one end and a single linear condition at the other. A determinant picks a solution without dividing by any length. The only remaining difficulty is to prove the lengths have exactly the intended coincidences.

## 1. A five-dimensional recurrence

Use coordinates in a unit basis at 60°. Write (x,y,s) for the triangle with vertices (x,y), (x+s,y), (x,y+s). Its length is |s|, and s is its signed length. Two such triangles are translates exactly when their signed lengths agree.

Fix h ≥ 9. We will make a hexagon with n = h+2 triangles. Define

    a₀,…,a₄ = 1,0,−1,−1,1
    aᵢ = aᵢ₋₁ − aᵢ₋₂ + aᵢ₋₄ − aᵢ₋₅        (i ≥ 5)
    P(d) = (a_d, a_{d+1})
    W = P(h−1) − P(h−2) − P(h−3) + P(h−4)
    sᵢ = det(W,P(h−i))                       (0 ≤ i ≤ h)
    Q = s₁ − s₃ − s₀.

We may divide all sᵢ and Q by a common divisor and simultaneously change signs so Q > 0. The following test is imposed *before* that normalization. The numbers

    {sᵢ : 0 ≤ i < h, h−i ≠ 4,5},    X = s₁−s₃,    Y = s₁+s₆,    Q          (1)

must all be nonzero with pairwise distinct absolute values. There are h+1 numbers in (1). The recurrence implies

    sᵢ₊₅ = sᵢ₊₄ − sᵢ₊₂ + sᵢ₊₁ − sᵢ,
    s₁ − s₂ − s₃ + s₄ = 0.                                              (2)

Extend the s sequence forward four places by (2). Its last five entries (s_h,…,s_{h+4}) are (u,v,0,0,u) for some u,v. Indeed, for d = 0,1,2,3,4 the rows P(d) are (1,0), (0,−1), (−1,−1), (−1,1), (1,1). Equivalently, if s_h = u and s_{h−1} = −v, then s_{h−2} = −u−v, s_{h−3} = −u+v, s_{h−4} = u+v and s_{h−5} = u−v.

## 2. Making the triangles

Take the following list of scalar values indexed by 0 through h+6.

    v₀,…,v₆ = 0, 0, −s₀, −s₃, −s₄−Q, 0, Q+s₀
    vᵢ₊₇ = −vᵢ−vᵢ₊₂      (0 ≤ i < h).

Here the subscripted v denotes an indexed sequence, independent of the endpoint scalars u,v in Section 1. For triples of indices let a bar denote the substitution i ↦ h+6−i on all three entries. Consider the following two lists of unordered triples.

| White | Black |
|---|---|
| 015, 126 | 012, 135, 246 |
| (i,i+2,i+7), 0 ≤ i < h | (i,i+5,i+7), 0 ≤ i < h |
| barred 012, 135, 246 | barred 015, 126 |

The three-digit notation always denotes a triple of single digits. Every triple contains one index in each residue class modulo 3.

**Pair balance.** Every pair of indices occurs equally often in white and black. Indeed the long pairs of difference 7 cancel within each row of the middle block. For difference 2 the white middle pairs have lower indices 0 to h−1, the black ones 5 to h+4. For difference 5 their lower indices are 2 to h+1 and 0 to h−1 respectively. The two end blocks cancel exactly these differences, as direct listing shows. Other pairs cancel inside the end blocks.

**Triple sums.** A triple's weight is the sum of its three v values. The white triple 126 has weight Q and all other white triples have weight 0. The middle black weights are exactly s₀,…,s_{h−1}. The other black weights in the table's order are

    −s₀, −s₃, −s₄,       v, u.                                            (3)

To verify, extend the v recurrence indefinitely. The middle weights are vᵢ₊₅−vᵢ₊₂. They agree with the first five sᵢ by substitution and satisfy (2) since

    z⁷+z²+1 = (z²+z+1)(z⁵−z⁴+z²−z+1)

and z⁵−z² is divisible by z²+z+1. For the barred triples 012,135,246,015,126 respectively the weights reduce by the same substitution to

    s_h−s_{h+4}, −s_{h+3}, −s_{h+2}, s_{h+1}−s_{h+3}, s_h−s_{h+2}.

**Exact coverage.** Work in the affine plane x+y+z = Q, with coordinates x,y specifying the 60° basis. Put r = (v₆,v₁,v₂). For each triple, order its indices j₀,j₁,j₂ by residue and put pᵢ = rᵢ−v_{jᵢ}. A triple with weight s gives the triangle (p₀,p₁,s). Its three vertices in the affine plane are p+s e₀, p+s e₁ and p+s e₂, where the eᵢ are the ordinary coordinate vectors. Take the cyclic orientation in this order. Both signs of s give the same orientation. White triangles are points except for 126, which gives the whole triangle x,y,z ≥ 0.

On the line x=p₀, the oriented side has one endpoint determined solely by indices j₀,j₁ and the other by j₀,j₂. The starting and ending roles are fixed by the cyclic order. The same holds on the other two families of lines. By pair balance the white and black lists give identical total oriented intervals on every line. Indeed, after all endpoints on a line are sorted, the signed endpoint counts determine the interval multiplicities uniquely, starting with zero at the far left. A degenerate triangle contributes zero. Thus the oriented boundaries of the black triangles add to the boundary of the whole white triangle. The winding number about any point off these boundaries counts covering triangles, because all orientations agree. Hence their interiors are disjoint, all are contained, and by closedness they fill the board. This proves coverage without geometric assumptions on the signs obtained from the recurrence.

## 3. One dissection gives four extremal boards

Each black triple sharing an index with 126 has an edge on a board side. Its weight is positive since the interior lies on the board side of that line. On each such line the weights incident to the index sum to Q by pair balance, so they account for the full length. The following list gives the side lengths in order, with the middle tile between the other two.

| Board line | Lengths |
|---|---|
| y=0 | C = −s₀, B = −s₃, A = s₁ |
| z=0 | C, D = s₂, E = −s₄ |
| x=0 | A, F = s₆, E |

In particular X = Q−C = A+B, Y = Q−E = A+F, and D = X+Y−Q. Remove the three corner tiles of lengths A,C,E. Their pairwise sums are less than Q, so the remaining polygon is a genuine hexagon. Its inequalities are

    0 ≤ x ≤ X,    0 ≤ y ≤ Y,    A ≤ x+y ≤ Q.

It has h+2 tiles. The remaining signed lengths are the sᵢ for 0 ≤ i < h except i=1, with three more values −s₃, v, u. Exactly four lengths are doubled, each with both signs. The four pairs involve indices 3, h−1, h−2 and h−3 in the middle list, paired respectively with the extra −s₃, the extra v, and the terms at h−4 and h−5. This follows from (1)–(3). In particular the tile of size D occurs just once and has positive sign.

Add (0,0,A), (X,0,−X), (0,Y,−Y) to the hexagon. The latter two attach across the sides of lengths X and Y after the first tile restores the corner at the origin. This yields the trapezoid

    x ≤ X,    y ≤ Y,    0 ≤ x+y ≤ Q.

The three new sizes are distinct and new by (1), since A was removed. Adding (X,Y,−D) to the trapezoid produces the triangle x ≤ X, y ≤ Y, x+y ≥ 0 and adds only the opposite of the unique tile of size D. Alternatively adding (X,−X,Q) produces the parallelogram −X ≤ y ≤ Y, 0 ≤ x+y ≤ Q with one further new size. Thus all four statements follow whenever (1) holds.

## 4. Reducing eventual success to endpoint checks

Here we use one substantial external result, Laurent's theorem on algebraic tori. Its needed consequence is that the integer zeros of a finite sum of products of nonzero algebraic numbers raised to integer linear forms in several variables are a finite union of cosets of subgroups of the integer lattice. Indeed, map the lattice to the torus by the monomials and apply Laurent to the intersection of the image with the linear equation. See M. Laurent, *Équations diophantiennes exponentielles*, Invent. Math. 78 (1984), 299–327. We use no effective bound from this theorem.

Let T shift a column (s₀,…,s₄) one step according to (2). Its characteristic polynomial is

    f(z) = z⁵−z⁴+z²−z+1.

Its five roots λᵢ are distinct, with Galois group S₅. Indeed f is irreducible modulo 2 by the linear and irreducible quadratic tests. Modulo 3 it factors into the distinct irreducibles (z²+z−1)(z³+z²−1). By the Frobenius cycle-type criterion, the group contains a 5-cycle and a permutation of type (2,3), whose cube is a transposition. Conjugating that transposition by the 5-cycle generates S₅. If a product of integer powers of the roots is a root of unity, the five exponents must be equal. Otherwise a transposition of two unequal exponents would imply that the ratio of those roots is a root of unity. All ratios would then be roots of unity by Galois symmetry, impossible since the roots have different moduli. The root separation facts are checked in Section 5.

Write e = (1,0,0,0,0) and let E have rows (1,0), (0,1), (0,0), (0,0), (1,0). Directly from (2),

    P(d) = e T^{−d} E = Σᵢ λᵢ^{−d} cᵢ,

for algebraic two-component row vectors cᵢ. This holds for all integers by extending backwards. Every two cᵢ are independent. Some pair must be since P(0),P(1) are independent, and the Galois group permutes these uniquely determined vectors doubly transitively. In particular no cᵢ vanishes. Set

    L(z)=z−z²−z³+z⁴,   R(z)=z−z³,   S(z)=z+z⁶,   J(z)=z−z³−1.
    V_g(h)=Σᵢ g(λᵢ) λᵢ^{−h} cᵢ.

Then W=V_L(h). The rows for testing (1) are P(d) for 1 ≤ d ≤ h with d ≠ 4,5, plus V_R(h), V_S(h), V_J(h). Each test value is the determinant of W and its corresponding row. Vanishing or equality up to sign thus gives a zero determinant involving one row, or a sum or difference of two distinct rows.

If infinitely many orders failed, one such fixed type of equation would have solutions with h arbitrarily large. It is an exponential polynomial in h and up to two indices. By Laurent's theorem it would hold on an infinite arithmetic ray with h increasing, all indices in their allowed ranges and, for two ordinary indices, ordered strictly. To justify this detail, split the exclusions 4 and 5 into intervals and choose one coset containing infinitely many of the solutions. The intersection of its affine span with the resulting linear inequalities is a rational polyhedron unbounded in h. A rational recession direction increasing h can be scaled to lie in the subgroup. Starting at any admissible solution in the coset gives the required ray.

Parameterize the ray by a nonnegative integer t. Let H > 0 denote the slope of h and D the slope of any ordinary index d. Then 0 ≤ D ≤ H. Products on the ray have exponential bases of the form λᵢ^{−H} λⱼ^{−D}, i ≠ j, with D=H for V rows. Equality of such bases requires equality of their exponent vectors, since the combined support has at most four coordinates. Terms with different bases are independent as sequences of t by the Vandermonde determinant.

* If 0 < D < H, the two exponents identify the ordered roots uniquely. The coefficient of the corresponding term is nonzero because L(λᵢ) ≠ 0 and det(cᵢ,cⱼ) ≠ 0. A second row can contribute to that base only when it has the same slope. In that case the two row indices differ by a nonzero constant, so their two coefficients cannot cancel because λⱼ is not a root of unity.
* If D = 0, group the constant rows into a single row U. The only terms with bases λᵢ^{−H} arise from this group. Their vanishing implies det(cᵢ,U)=0 for all i, hence U=0, excluded by the right-end check in Section 5.
* All remaining rows have slope H and are V_g(h) with g among the four types zʲ (j ≥ 0 fixed), R, S, J. Combine the one or two rows into V_G(h) with the relevant signs. Here each unordered pair of roots contributes one base. Vanishing of its coefficient requires L(λᵢ)G(λⱼ) = L(λⱼ)G(λᵢ). Consequently G is proportional to L modulo f. The left-end check below precludes this.

This proves eventual success of (1) subject only to the two elementary checks.

## 5. Endpoint checks

The accompanying `endpoints.py` verifies all finite statements in this section by integer and rational arithmetic. For the roots of g(z)=z⁵−z⁴+z³−z+1, the reciprocal of f, use disks of radius 0.0001 centered at

    −0.8899,    0.1589 ± 1.1509i,    0.7861 ± 0.4633i.

The linear term in the Taylor expansion about each center dominates the sum of the constant and all higher terms on the circle, so Rouché's theorem gives one root per disk. All distances between distinct roots exceed 0.8. Write ρ for the root near 0.1589+1.1509i. Its modulus lies between 1.16 and 1.17. The other three roots outside this conjugate pair have modulus less than 0.92.

**Right end.** The rows P(d), d ≥ 1 excluding 4,5, are nonzero and distinct up to sign. To see this, the generating series of a_d is

    (1−z)/(1−z+z²−z⁴+z⁵),

so a_d = Σᵣ Cᵣ rᵈ over the roots of g, where Cᵣ = r³(r−1)/g′(r). The root bounds give |C_ρ| > 0.05 and |Cᵣ| < 4 on the three smaller roots. In

    a_{d+1} − ρ a_d

the ρ term disappears. The conjugate term has modulus exceeding 0.1·1.16ᵈ and the other terms total less than 30·0.92ᵈ. For d ≥ 41 the relative error is below 0.04, so the modulus increases strictly since 1.16·0.96 > 1.04. At d=100 it exceeds 500, while every d below 41 gives less than 500. Testing d through 100 proves the assertion.

**Left end.** None of the polynomials zʲ (j ≥ 0), R, S, J nor any sum or difference of two distinct ones is proportional to L modulo f. If j ≥ 100 is the largest exponent among the monomials, at the real root of f of absolute value between 1.12 and 1.13 the modulus of the combination exceeds 0.1·1.12ʲ−4. This follows by comparing with the next smaller power, or bounding a single other fixed polynomial by 4. At a root of f of modulus between 0.85 and 0.87 the combination has modulus below 4, whereas |L| = |z(1−z)(1−z²)| exceeds 0.025. Since |L| is below 6 at the real root, proportionality is impossible. For j ≤ 100 take the remainder modulo f and subtract its fourth-degree coefficient times L. Testing that these vectors are nonzero and distinct up to sign finishes the check.

## 6. Finite checks

For h from 9 through 1200, `small.py` evaluates (1) with exact integers. In terms of hexagon order n=h+2, the only failures are 12, 13, 14, 16, 17, 27, 41. For n=14, 17, 27, 41, the file `special.json` supplies alternate coordinates. The program checks all four boards at each such order by direct geometry. The remaining failures 12, 13, 16 are outside the claimed construction. Together with the [effective result](effective.md) this proves the table above, subject to verification of the computer-assisted steps.
