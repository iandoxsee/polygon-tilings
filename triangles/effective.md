# A finite threshold for the five-dimensional recurrence

**Proposed computer-assisted result.** The test (1) in [the main note](proof.md) succeeds for **every h ≥ 1200**. In particular all four types of optimal t-perfect tilings there exist for every order in the corresponding infinite ranges. We use the construction, the polynomial facts, and the two endpoint checks of the main note. The optional Laurent argument is unnecessary here.

The proof has three steps. A collision forces three small trigonometric quantities, one at each of three different scales. A linear-forms-in-logarithms bound makes the search finite. An exact rational approximation argument then reduces the threshold to 1200. The same reduction method is illustrated in [a simpler cubic example for ordinary hexagons](cubic/proof.md).

## 1. Organizing the determinant

Maintain the notation of the main note. In particular

    f(z)=z⁵−z⁴+z²−z+1,     g(z)=z⁵−z⁴+z³−z+1,
    L(z)=z−z²−z³+z⁴,   R(z)=z−z³,   S(z)=z+z⁶,   J(z)=z−z³−1.

Use r for roots of g, so that 1/r is a root of f. Write

    C_r = r³(r−1)/g′(r),      A_r = C_r (1,r),
    P(i) = Σ rⁱ A_r,          V_F(h)= Σ F(1/r) r^h A_r,
    W = V_L(h).

These formulas follow from the generating function in Section 5 of the main note. The rows tested against W are P(i) for 1 ≤ i ≤ h, i ≠ 4,5, and V_R(h),V_S(h),V_J(h). Failure requires

    det(U,W)=0,       U = Σ [F(1/r) rⁱ + εrʲ] A_r.                         (1)

Use exactly one of the following conventions.

* For one or two ordinary rows P, take F=1. For one row use ε=0, j=0. For a pair use i>j and ε=±1. All ordinary row indices are in the tested set.
* For one or two special rows V, take i=h, ε=0, j=0. Here F is R,S,J or the sum or difference of two distinct ones.
* For a mixed pair take i=h, F one of R,S,J, and j the ordinary index, with ε=±1. This includes j=h.

Let δ=i−j ≥ 0. Write ρ for the dominant root with positive imaginary part from Section 5 of the main note, κ=|ρ|, θ=arg ρ, z=1/ρ. Thus 1.16<κ<1.17 and each other root except the conjugate has modulus below 0.92. Put

    B = F(z)ρ^δ+ε.

## 2. Bounds for the three phases

For the supposed collision we claim

    |sin((h−i)θ + arg L(z) − arg F(z))| ≤ 10¹⁵ κ^(−δ),                   (2)
    |sin((h−j)θ + arg L(z) − arg B)|    ≤ 10¹⁵ κ^(−i),                   (3)
    |sin(hθ + arg[L(z) det(U,A_ρ)] − π/2)| ≤ 10¹⁵ κ^(−h).                (4)

Only use (4) in the ordinary-row case. For special or mixed cases (3) already bounds h because i=h.

Here are details of the error estimates. For every r,

    |F(1/r)|, |L(1/r)| ≤ 20,    |C_r| < 10,    |det(A_r,A_s)| < 300.

These follow using the disks in Section 5, |1/r| < 1.13, |r| < 1.17 and root separation greater than 0.8. Moreover

    |det(A_ρ,A_conj(ρ))| > 0.005,    |L(z)| > 1/2,
    |F(z)| > 1/20,                     |B| > κ^δ/20.

The determinant bound follows from |C_ρ| > 0.05 and Im ρ > 1.15. The polynomial inequalities for L and the ten possible F are checked by interval arithmetic in `effective.py`, which also verifies that |R(z)|, |S(z)|, |J(z)| all exceed 1.05. For |B|, in a mixed pair use |z|^δ ≤ 1, and in an ordinary pair use δ ≥ 1 and |z| < 0.87. The single-row cases follow at once.

In (1) the two terms pairing ρ with its conjugate sum to a real number with modulus

    2 |det(A_ρ,A_conj(ρ))| · κ^(h+j) |L(z)| |B|
      · |sin((h−j)θ + arg L(z) − arg B)|.

Every other nonzero term has at least one smaller root. Its absolute value is at most 21·20·300·κ^h, since either the U factor uses the smaller root or the W factor does and i ≤ h. There are at most 25 terms. This gives (3). To obtain (2) separate the ε term of U even for the dominant pair. The new error terms are each bounded by 21·20·300·κ^(h+j). The leading modulus now uses κ^(h+i)|F(z)| in place of κ^(h+j)|B|. These estimates have ample slack with the factor 10¹⁵.

For ordinary rows U=(u,v) is a nonzero rational row by the right-end check in Section 5. Set w=uρ−v. Then |u| ≤ |w| and |v| ≤ 3|w| since Im ρ > 1.15. In det(U,W), pairing just the two dominant terms now gives twice the real part of

    ρ^h L(z) C_ρ w.

This explains the quarter turn in (4). The three other terms total at most 3·20·10·5|w|, proving (4).

**Nonvanishing.** The three sines under consideration are all nonzero. For (2), vanishing would imply that ρ^(h−i)L(z)/F(z) is real, hence rational. Indeed ℚ(ρ) has prime degree 5, so any nonrational element generates this nonreal field. It follows that z^(h−i)F(z) is proportional to L modulo f. This is ruled out by the left-end check of Section 5 since F=1 or i=h. For (3) the same argument instead gives proportionality of

    z^(h−i) F(z) + ε z^(h−j)

to L. This, too, was excluded, using distinct exponents in the ordinary-pair case. For (4) vanishing means that two conjugates of r^h L(1/r) C_r (ur−v) sum to zero. The Galois group is S₅ as checked in Section 4. Thus every pair of root indices would have its two corresponding values summing to zero. This forces all values to vanish, contradicting the nonzero value at ρ.

## 3. Explicit initial bound

Use the Baker–Wüstholz linear-forms theorem as in [the cubic proof](cubic/proof.md#3-a-first-bound-on-h), now allowing the whole splitting field of degree 120. More precisely, for a nonzero linear form Λ with integer coefficients of magnitude at most D₀ ≥ 10 in k ≤ 3 logarithms of algebraic numbers α in a field of degree d ≤ 120, use

    log|Λ| > −10²⁵ log D₀ · ∏ max(1,h_W(α),|log α|).

Here h_W denotes the absolute logarithmic Weil height. The constant dominates 18(k+1)! k^(k+1) (32d)^(k+2) log(2kd) in the theorem, and the height factors dominate the modified heights. See A. Baker and G. Wüstholz, *Logarithmic Forms and Diophantine Geometry*, Cambridge University Press, 2007, Chapter 9.

Write a sine as sin(mθ+φ), and η=exp(2iφ). For (2), (3), (4) respectively one may use

    Z = L(z)/F(z),   L(z)/B,   L(z) C_ρ (uρ−v),
    η = Z/conj(Z),   Z/conj(Z),  −Z/conj(Z).

For t=0,δ,i respectively, h_W(η) ≤ 10⁴(t+1), and h_W(ρ/conj(ρ)) ≤ 2. For details, each root and inverse root has height below 1 by the disks. Use h_W(xy), h_W(x/y) ≤ h_W(x)+h_W(y), and h_W(x+y) ≤ h_W(x)+h_W(y)+log 2. Thus the polynomial values of L and F have heights below 50, C_ρ below 100, B below δ+55. For ordinary rows the integer entries of U are bounded by 2·4^(i+1) by the recurrence.

Use principal logs, omit zero logarithms, and choose ℓ to put the imaginary part of

    Λ=m log(ρ/conj(ρ)) + log η − 2ℓ log(−1)

in [−π,π]. The coefficients are bounded by D₀=10h. Since Λ is nonzero and purely imaginary and |sin(mθ+φ)| ≥ |Λ|/π, we obtain

    log|sin(mθ+φ)| > −10³¹(t+1) log(10h).

Setting A=10³³ log(10h) gives

    δ ≤ A,    i ≤ A(δ+1),    h ≤ A(i+1).

In the cases i=h the last statement is automatic. Thus h ≤ 4A³ and so h < 10^120 by monotonicity of h/log³(10h) beyond this bound.

## 4. Certified reduction

The program `effective.py` checks that for all relevant integer m in the indicated ranges,

    ||mτ−μ|| > 10^(−b),     τ=θ/π,    μ=−φ/π,                           (5)

where double bars denote distance to the nearest integer. There are two passes.

| Upper bound M on m | b | E | Dyadic precision in bits |
|---|---:|---:|---:|
| 10^120 | 135 | 2600 | 1100 |
| 10^42 | 55 | 1200 | 500 |

In each pass 10¹⁵·1.15^(−E) < 10^(−b). For (2) check the ten phases for 0 ≤ m ≤ M, forcing δ < E since |sin πx| ≥ 2||x||. For (3) with ε=0 the sine equals that in (2) and δ=i. For ordinary pairs check (3) with 1 ≤ δ < E and δ ≤ m ≤ M. For mixed pairs check 0 ≤ δ < E with m=δ exactly since i=h. In every case i < E follows. In the first pass this already gives

    h ≤ 2600·10³³ log(10h) < 10^42.

The second pass then applies. For any surviving collision with h ≥ 1200 we now have i < 1200, so only ordinary rows remain. Check (4) for all these single rows and pairs and 1200 ≤ m ≤ M. This contradicts (4) for h ≥ 1200.

### Certificate details

The root enclosure is verified directly. Newton iteration first proposes a Gaussian integer center p scaled by D=2^precision. On the circle |t|=100 the program checks that the linear term of the polynomial D⁵ g((p+t)/D) dominates the sum of absolute values of all other terms. Rouché's theorem isolates a root within distance 100/D of p/D, inside the original disk for ρ. All further operations on complex numbers use a pair of outward-rounded dyadic intervals. The inverse is evaluated as z=1−ρ²+ρ³−ρ⁴. The program uses arg(F(z)·conj(L(z))) and arg(B·conj(L(z))) for the first two offsets. For the last offset it subtracts the argument of L(z) C_ρ (uρ−v) from π/2, multiplying the complex number by |g′(ρ)|² before taking the argument to avoid division.

The integer rational-approximation certificate and the angle routines are shared with [Section 4 of the cubic proof](cubic/proof.md#4-two-finite-reductions), in `cubic/reduce.py`. To recall, with x,y integer approximations to Dτ,Dμ of errors ≤ 2^40 the failure of (5) would require

    |mx−y−kD| ≤ e = (M+1)·2^40 + ⌊D/10^b⌋ + 1.

For mixed pairs m is fixed and this is tested directly. Otherwise a rational p/q near x/D with q>M and coprime p,q gives

    |qy−(mp−kq)D| ≤ M|qx−pD|+qe < D/2,

where the strict inequality is verified. The nearest integer to qy/D then determines m modulo q, leaving at most one candidate to test. The test counts in the log cover this continued-fraction calculation. The 6E mixed-pair tests per pass use the direct inequality and are separate. For the largest precision here the arctangent routine has at most 552 terms. With the same per-term error bound of five units the total for a small arctangent is still below 3000 units and the final bound of 2^40 units remains valid.

## 5. Reproduction

Run in this directory with unoptimized Python 3.10 or newer. The first checks the root disks and endpoint facts, the second the two passes above. The third covers the remaining orders and directly verifies the special coordinates.

    python3 endpoints.py
    python3 effective.py
    python3 small.py
