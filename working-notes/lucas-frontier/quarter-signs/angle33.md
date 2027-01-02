# Arithmetic recovery in the nonreal region

[Earlier recovery](half-depth.md) · [Real roots](audit32.md) · [Exact checks](angle33.py) · [Lean reductions](Angle33.lean)

**Paper result with an integer calculation.** At every admissible nonreal pair ($P^2<4Q$), write $T$ for the primitive part, retaining all multiplicities. Then

* $T>64Q^4$ for **every** $n>30030$.
* For $Q\le2980$ and **every** $n>30$, if $T$ is square then $T>64Q^4$. There are exactly 121 normalized exceptions to the size bound in this height range, all nonsquares.

Consequently a nonreal failure above 30 where the modulus $m=\sqrt T$ does **not** exceed $8Q^2$ can only occur at $31\le n\le30030$, $Q\ge2981$. Together with [real-root recovery](audit32.md) this lowers the uniform index cutoff for unique recovery from $10^{17}$ to $30031$. It does not eliminate large-modulus square lifts. No ABC estimate is used.

## Angular estimate without compounding the near-zero cost

Write $z=\alpha/\beta$ for the ratio of the two complex roots, $H=\sqrt Q$, $\phi=\varphi(n)$, $d=\phi/2$, $W=2^{\omega(n)-1}$ and $L=|\Phi_n(\alpha,\beta)|=H^\phi|\Phi_n(z)|$. Here $Q\ge2$ and $z$ has modulus one and is not torsion. We claim
$$
 L\ge H^\phi\frac{|1-z^n|}{2 n^{W-1}}.                       \tag{1}
$$

First suppose the argument of $z$ is within $\pi/n$ of a primitive $n$th root. For any proper divisor $j\mid n$ the distance in angle from that root to the nearest $j$th root of unity is at least $2\pi/n$. Thus $|1-z^j|\ge2j/n$ by the chord bound. The Möbius product for $\Phi_n$ has $W-1$ other numerator terms and $W$ denominator terms, each denominator at most two. This proves (1) there. On a complementary closed arc the function $\log|\Phi_n(e^{it})|$ is concave, being a sum of logarithms of absolute sines plus constants. Both endpoints already satisfy the lower bound with $|1-z^n|=2$. This proves the claim everywhere. In particular if $|1-z^n|\ge1/D$, it suffices that
$$
 128 Q^4 n^W D < H^\phi                                         \tag{2}
$$
since $T=L/\gcd(n,L)$. [Angle33.large](Angle33.lean) checks this implication from the layer bound.

## All heights from index 30031

The primitive polynomial of $z$ is $Q X^2-(P^2-2Q)X+Q$. It has degree two and yields absolute logarithmic height $\log H$. Let $r=1$ if $Q\ge2981$ and 12 otherwise. Then $\gamma=z^r$ remains nonreal of degree two and $2h(\gamma)=r\log Q>8$. Put $b=n/\gcd(n,2)$. Apply [P. M. Voutier, *Primitive divisors of Lucas and Lehmer sequences, III*, Theorem 2](https://arxiv.org/pdf/1211.3108) to $b\log\gamma-k\pi i$, choosing the principal logarithm and nearest integer $k$ to $b\arg\gamma/\pi$ for even $n$, nearest even integer for odd $n$. In both cases $|k|\le b$, the linear form is nonzero and has absolute value at most $\pi/2$ or $\pi$ respectively. The chord bound gives
$$
 r|1-z^n|\ge |1-\gamma^n|>\tfrac12 H^{-rE},
 \quad E=\min\{72.8\log^2 b,\ 178.88(\tfrac12\log b+1.18)^2\}.
$$
These two alternatives are parts (ii) and (i) respectively with degree two. Thus (2) follows if
$$
 \phi> 8+rE+\frac{W\log n+\log(256r)}{\log H}.               \tag{3}
$$

* For $n\ge 2^{20}$, use $\phi>n/(1.8\log\log n+1)$ by Voutier Lemma 6(ii), and $W\le1.5n^{1/3}$ by checking the factors at primes below 8 and using $2\le p^{1/3}$ thereafter. It suffices to dominate $8+873.6\log^2 n+3(1.5n^{1/3}\log n+9)$ since $\log H>1/3$. At $2^{20}$ the lower bound exceeds 182000 and the cost is below 178000, using $\log n<14$ and $\log\log n<2.64$. Dividing by the lower bound gives decreasing terms thereafter by differentiation.
* For $30031\le n<2^{20}$, at most seven primes divide $n$, so $W\le64$ and $\phi>n/6$ by the first seven primes. Suppose first $Q\ge2981$, so $\log H>4$. From $n=65536$ the cost is below $8+72.8\log^2 n+(64\log n+7)/4$, smaller than $n/6$ at 65536 using $\log n<12$, and thereafter by the same monotonicity. For $30031\le n<65536$, [midrange](angle33.py) checks (3) with the second bound on $E$, $\log n<12$, and rational upper bounds on $\log b$ by positive Taylor sums for the exponential. The minimum certified surplus exceeds 158.
* For $2\le Q\le2980$ and $n<2^{20}$, the following rational certificates give $|1-z^n|>2\cdot10^{-15}$. Thus (2) follows at $n\ge30031$ from $\phi>n/6$ since $\log(128\cdot 10^{15})<40$ and $8+3(64\cdot14+40)<5000$.

## Angular certificates for the entire remaining low-height range

Put $N=2^{20}$ and $x=\arccos(|P|/(2\sqrt Q))/\pi$. For every one of the 131838 normalized pairs with $2\le Q\le2980$, [verify](angle33.py) finds a reduced rational $a/b$ with
$$
 N<b\le10^{15},\qquad |x-a/b|<1/(2Nb).
$$
Then for every $1\le n\le N$ and integer $k$, $|an-bk|\ge1$ implies $|nx-k|>1/(2b)$. This step is [Angle33.farey](Angle33.lean). Since $z=e^{\pm2\pi i x}$ the chord bound gives the required estimate.

Floating-point computations only propose rationals. The certificate compares $P^2/Q$ to $2+2\cos(2\pi t)$ at both rational endpoints using scaled integers with scale $S=10^{44}$. Machin's formula and alternating arctangent sums certify the rounding of $\pi$. The angle rounds down with error below $2/S$, so the cosine changes by at most $2/S$. At the rounded argument the cosine expansion through degree 56 has error below $1/S$. Each of the 28 nonconstant terms is obtained from its predecessor with a rounding loss below $1/S$. From the second step onward multipliers are at most $(22/7)^2/12<1$, and from step three at most $1/3$. Hence each term has error below $3/S$ and the trace error is below $512/S$.

For each $31\le n\le30030$, $Q\le2980$, if $Q^{d-4}\ge64\cdot10^{15} n^W$ then the strict angle bound gives $T>64Q^4$ by (1). **This size bound alone does not imply nonsquareness.** For the residual small-modulus cases [small](angle33.py) computes the exact lcm quotient of the recurrence and checks nonsquareness. This computation and the analytic estimates are outside Lean.

## Locating each possible small modulus at the remaining indices

For $31\le n\le30030$, $Q\ge2981$, suppose $T\le64Q^4$. In (1) keep the factors $j$ in the numerator bounds $2j/n$. This replaces $n^{W-1}$ by
$$
 C=\operatorname{rad}(n)^{W/2}\quad(\omega(n)\ge2),
$$
since each prime occurs in half the positive Möbius divisors. With a single prime use $C=n$, a harmless overestimate. The same improvement holds on the complementary arcs by concavity. The totient sieve in [small](angle33.py) checks
$$
 64n C<2981^{d-4},\qquad 805 C<2981^{d-6}\quad\text{if }d>6.
$$
Here $d\ge6$ with equality only at 36 and 42 in this range. On the complementary arcs $L\ge Q^d/C>64nQ^4$, impossible. Thus $x$ lies within $1/(2n)$ of a **primitive** label $a/n$. There $4|nx-a|\le |1-z^n|\le128 n C Q^{4-d}$. Hence
$$
 |x-a/n|\le32C Q^{4-d},\qquad
 |P^2/Q-4\cos^2(\pi a/n)|\le128\pi C Q^{4-d}.
$$
For $d>6$ the right side is strictly below $1/(2Q^2)$ since $256\pi<805$. Consequently the reduced fraction $P^2/Q$ **itself** must be an ordinary continued-fraction convergent of the trace by Legendre's criterion. Only labels bounding a surviving [angular cut](geometry32.md) need be used. This test no longer needs the unknown primitive primes, square root, or even a height cutoff to define its target numbers. The inequality still holds in degree six but need not imply the convergent test. Neither the list of convergents nor the remaining square check has been exhausted.
