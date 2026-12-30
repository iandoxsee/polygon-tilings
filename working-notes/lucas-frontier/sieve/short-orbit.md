# Short orbit sums detect coincident steps

**Proof draft for independent review.** The [period test](six-symmetries.md) uses equality along each orbit. Here we only know the parity of each orbit sum. In the case of equal interval steps, an apparent cancellation forces a short line segment. Its extreme points then contradict the parity of multiplicative overlaps.

![For four points on a line, two of the largest ratios occur only once.](short-orbit.svg)

## 1. A test at the smaller prime

Let $P,Q$ be coprime nonzero integers with $Q\equiv2\bmod4$. Put $U_0=0$, $U_1=1$, $U_{j+2}=PU_{j+1}-QU_j$. Take primes $5\le p<q$, $q=2p\pm1$. Let $e$ be the odd part of $p-1$. Suppose some divisor $s>1$ of $e$ satisfies
$$
          2^j\equiv-1\pmod{e/s}\quad(j\ge0),\qquad p>(2s)^{3\varphi(2s)}. \tag{1}
$$
Modulus one is allowed. Then for every $a,b\ge1$, $c\ge0$, there is a prime outside $P^2-4Q$ first dividing $U$ at $2^c p^a q^b$ with odd valuation. This adds an alternative test in [the two neighbours proof](twice-neighbors.md). For instance $p=106279$, $q=212557$ have the same odd part $53139=3\cdot17713$ of their predecessors. The exponent $4428$ gives $-1$ modulo $17713$, and every exponent giving $-1$ there is even since the order is $8856$. Modulo three it must be odd. Thus neither full inversion test works, while $s=3$ gives the bound $46656$. Other tests may also cover the example.

Here is exactly where the new test enters. More generally take $q\equiv\pm1\bmod p$ in the remaining complex-root cases of [the common cutoff calculation](cubic-collision.md#1-two-projections-and-a-common-cutoff), with **even** old valuation at $q$. A missing witness forces, on $G=\mathbb F_p^\times/\{\pm1\}$,
$$
 F(x)=f_D(x)+f_L(x/q)=f_D(x)+f_L(x),\qquad
 D=\min(K\bmod p,p-1-(K\bmod p)),\quad L=\lfloor K/q\rfloor ,
$$
up to rescaling. Here $f_d$ selects the first $d$ opposite pairs and signs are counted modulo two. We need $D=L$.

* Pairing at conductor $p$ gives zero multiplicative autocorrelation, as in the first fact after (1) in [the common cutoff calculation](cubic-collision.md#1-two-projections-and-a-common-cutoff), interchanging the primes. Equivalently, project the whole-group overlap of [the comparable case](comparable.md#1-two-consequences-of-a-missing-witness) by summing on fibers. Evenness of the old valuation is essential.
* The lower sine-unit equations give zero inner product with every translate of $B(x)=[p/3<(x\bmod p)<2p/3]$ and of the odd-weight primitive-root signature.
* Under (1) the sum on each orbit of the subgroup of order $s$ in $G$ is constant across the orbits. Indeed apply [the orbit equation](small-rotation.md#1-the-orbit-equation) for $c\le1$ or [the conductor-four projection](full-quarter.md#1-what-is-visible-at-conductor-four) for $c\ge2$, interchanging the coordinates as in the proof of (2) in [the common cutoff calculation](cubic-collision.md#1-two-projections-and-a-common-cutoff). There is no exceptional odd valuation to preserve. Project the oriented conjugate differences first to the full unit group modulo its subgroup of odd order $s$. Its quotient has even order with odd part $e/s$, so the inversion argument still kills each difference on then identifying opposite classes. This gives the asserted constancy. No endpoint separation or size comparison between the primes is needed in this projection.

The lemma below makes $F$ constant, hence zero by the odd-weight signature. For $q=2p\pm1$ the preliminary cases and exclusion of an odd old valuation are in [§1 of the neighbours proof](twice-neighbors.md#1-projections). That proof now applies from $D=L$ at $p$ onward. For $q=4p\pm1$ the [fourfold proof](fourfold.md#1-two-lengths-at-the-larger-prime) likewise excludes odd old valuation independently and uses only this identity at $p$. Its conclusion also follows under (1). For other $q\equiv\pm1\bmod p$ the conclusion here is only the smaller-prime cutoff identity under the stated valuation hypothesis.

## 2. The interval lemma

Let $p$ be prime, $h=(p-1)/2$, $s\mid h$, $s\ge2$, $p>(2s)^{3\varphi(2s)}$. Let $H\le G$ have order $s$. Take $F=f_D+f_L$ with $0\le D,L\le h$. Suppose the three sums
$$
 \sum_{u\in H}F(x/u),\qquad
 \sum_{y\in G}F(y)F(xy),\qquad
 \sum_{y\in G}F(y)B(xy)
$$
are each independent of $x\in G$ modulo two. Then $F$ is constant. This lemma allows even $s$ and has no hypothesis on powers of two.

Write $[v]=X^v+X^{-v}$ in characteristic two. Lift a generator of $H$ to an element $w$ of order $2s$ modulo $p$. Taking the additive Fourier sum against $X^{2x}$ on nonzero residues gives, at every nonidentity $p$th root of unity,
$$
 \sum_{i=0}^{s-1}\frac{[w^i U]+[w^i V]}{[w^i A]}=c,\qquad
 A=1,\quad U=2D+1,\quad V=2L+1. \tag{2}
$$
Indeed adding the center to each interval preserves their sum, and the geometric series gives the fraction. The bit $c$ is the common orbit sum.

We recall the [lifting argument](small-rotation.md#2-separating-the-rotations) with the bound needed here. Clear the denominators. The equation also holds at 1, so terms cancel in pairs modulo $p$ by separability of $X^p-1$. Now take $A,U,V$ as independent vectors over $\mathbb Q(\zeta)$ for a primitive $2s$th root $\zeta$, replacing $w$ by $\zeta$. Each difference of paired exponents is an integral row over $\mathbb Z[\zeta]$ of Euclidean length at most $2s$ in every embedding. Each term used exactly $s$ unit summands. Every nonzero minor has absolute norm at most $(2s)^{3\varphi(2s)}$ by Hadamard, so stays nonzero under reduction $\zeta\mapsto w$. Quotient by the row span. Every integral vector killed there reduces to zero, by Cramer's rule using a nonzero pivot minor. Evaluation thus factors through the image lattice, free abelian as a finitely generated torsion-free group. The cancellations give (2) in the fraction field of its Laurent ring over $\overline{\mathbb F}_2$, where $X^v$ denotes the monomial of a lattice vector $v$.

## 3. A segment and its rotations

The denominator directions $\zeta^i A$ lie on distinct rational lines because no $\zeta^{i-j}$ for $0<|i-j|<s$ is rational. Their binomials are pairwise coprime. In a coordinate along a primitive generator of one line its factors are linear up to units, and setting that coordinate to a nonzero constant leaves the other binomials nonzero. Thus $([U]+[V])/[A]$ is Laurent.

If $U,V$ both lie on the rational line of $A$, this polynomial is supported on that line, by separating cosets of the line. All its rotations are supported on different lines, so (2) makes it constant. Specialize back to the nonidentity $p$th roots. A polynomial constant at all of them has constant coefficients off zero modulo $X^p-1$, by subtracting the constant and dividing by $1+X+\cdots+X^{p-1}$. Hence $F$ is constant.

Otherwise suppose $U$ is off the line. Divisibility of $[U]+[V]$ by $[A]$ requires even multiplicity in each coset modulo $2\mathbb Z A$, by reducing modulo $1+X^{2A}$. Since $U$ and $-U$ are in distinct cosets, we may change the sign of $V$ to obtain $U-V=2tA$. Swap endpoints if necessary to take $t\ge0$. If $t=0$ we are done. Otherwise put $C=(U+V)/2=U-tA$, $k=t-1$. The quotient consists of the segment
$$
             C+xA,\qquad x=-k,-k+2,\ldots,k, \tag{3}
$$
and its negative. These are disjoint and avoid zero. Each of the other $s-1$ rotated pairs of segments meets (3) in at most two points, since the directions differ. Every point must cancel in (2), so $t\le2(s-1)$.

Embed the vector space of exponents additively in $\mathbb C$, linearly over $\mathbb Q(\zeta)$ with $A=1$. Such an injection exists by choosing a basis and independent complex images. Each $C+x$ must be a root-of-unity multiple of a **different** $C+y$ by the cancellation just proved. Equality of lengths requires $x+y=-2\operatorname{Re} C$. Thus the finite list is paired by reflection, its center is zero, $C$ is purely imaginary and $t$ is even. In particular
$$
          C+k=\eta(C-k),\qquad C=k(\eta+1)/(\eta-1)
$$
for some nonidentity $2s$th root $\eta$. This identity also holds before the embedding, with the scalar on the right multiplying $A$, by injectivity.

## 4. An overlap of odd size

After multiplication by $\eta-1$, the points of (3) become
$$
               b_x=(k+x)\eta+(k-x).
$$
All complex conjugates have absolute value at most $2k$. Consequently any equality modulo $p$ of two ratios up to sign lifts to the same equality over $\mathbb C$. The difference of cross products has absolute norm at most $(8k^2)^{\varphi(2s)}<p$ since $k\le2s-3$ and $(2s-3)^2\le s^3$. The same bound suffices for the individual points and their pairwise sums and differences, so they remain nonzero and distinct up to sign. Reduction uses the same $\zeta\mapsto w$ as before. By (2)'s unrotated Fourier formula, $F$ is the indicator of these $t$ classes after a common scaling, up to a constant. Indeed the Fourier exponents in (3) are twice the original positions, and agreement at nonidentity roots suffices as in §3.

The overlap parity of these classes is therefore constant. It is zero since $h>t^2$ and some multiplier is absent. If $t\ge4$, the ratios of greatest absolute value before reduction are precisely the four ratios of $C\pm k$ to $C\pm1$. In $\mathbb C^\times/\{\pm1\}$ they form, up to scaling, a list $1,a,b,ab$, where $a$ and $b$ compare the two outer and the two inner points, respectively. Neither is 1. Even multiplicity throughout forces $ab=1$ and $a=b$, so each pair has ratio $\pm i$. The two points $C\pm k$ would then be perpendicular as vectors from zero, giving $|C|=k$. The inner pair likewise gives $|C|=1$, impossible. Thus a ratio has odd multiplicity, and the lifting of ratio coincidences preserves that contradiction modulo $p$.

For $t=2$, the two distinct classes have ratio $u$. The last hypothesis makes $B(x)+B(ux)$ constant. It cannot be one since $B$ occupies less than half of $G$. It cannot be zero either. The complementary prefix of length $d=\lfloor p/3\rfloor$ has nonzero sum of squares $d(d+1)(2d+1)/6$ modulo $p$, so its invariance would imply $u^2=1$ in the field. This finishes the proof.

Ian Doxsee used Astra 6.3 extensively. The interval argument and its arithmetic inputs are proof drafts pending independent review, without an end-to-end Lean verification.

[ExtremeRatio.lean](ExtremeRatio.lean) checks the even-multiplicity implication for the four ratios in a group and the incompatibility of the two perpendicularities. The identification of the four largest ratios, lifting and Lucas reduction are outside those lemmas. From the [Lean project](../../lean/) run

~~~sh
lake build FirstPrimes.QuarterObstruction
lake env lean ../lucas-frontier/sieve/ExtremeRatio.lean
~~~
