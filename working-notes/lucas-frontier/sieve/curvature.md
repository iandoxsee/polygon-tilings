# A second tangent resolves the even first coefficients at 277 and 349

**Computer-assisted proof draft for independent review.** Fix nonzero coprime integers $P,Q$. Assume the roots of $X^2-PX+Q$ are distinct with nontorsion ratio, and put $U_0=0,U_1=1,U_{i+2}=PU_{i+1}-QU_i$. A witness at $n$ is a prime outside $P^2-4Q$ that first divides the sequence at $n$ and has odd valuation there.

**Claim.** For $p=277,349$ and even $P$ there is a witness at $p$ and $2p$. Together with the [odd coefficient proof](orbits.md) and [sampling](index-reduction.md), this gives witnesses at all $2^a p^b$ with $a\ge0,b\ge1$, for every admissible pair of coefficients. It works for real and nonreal roots, with either parity of the valuation above $p$ in the cyclotomic factor.

**Why the previous test stopped.** Repeated halving brings a hypothetical point down to a prescribed tangent direction at two. At these primes a known global divisor already has that direction. Subtract it. The leading terms cancel, exposing a derivative of the original tangent vector that the same binary test can exclude.

![A known divisor shares the first direction. Subtraction exposes the next digit.](curvature.svg)

## 1. Input from the two-orbit proof

Use [§§1–6 of the two-orbit argument](orbits.md) through the stage immediately before the last tangent test. We spell out precisely what is needed.

Write $s=1$ at $p$ and $s=-1$ at $2p$. Put $z=s(P^2/Q-2)$ and $K=\mathbb Q(\zeta_p)^+$, $\eta_i=\zeta_p^i+\zeta_p^{-i}$. For the indicated multiplier $\tau$ of odd order $r$ take the two orbits of trace indices
$$
 I=\{\tau^j,b\tau^j:0\le j<r\}
$$
modulo sign. Let $g=r-1$.

| $p$ | $\tau$ | $r$ | $b$ | $g$ | Dyadic places |
|---:|---:|---:|---:|---:|---:|
|277|113|23|5|22|3|
|349|64|29|2|28|1|

Under failure, the relative unit calculation and [sextic bridge](orbits.md#3-linking-the-orbits-at-277-and-349) give a point $A$ above $z$ on
$$
 Z^2=\prod_{i\in I}(z-\eta_i).
$$
Alternatively, the [odd-degree comparison](odd-bridge.md) gives the needed square ratios by explicit cubic norm certificates. In both versions the factors $sQ(z-\eta_i)$ all have the same square class in $K$. This is where the earlier arithmetic proof is essential. Let $z_0$ be the member of $\{2,-2\}$ congruent to $z$ modulo eight. It exists since $P$ is even and $Q$ is odd. Both centers give points by the squares $2+\eta_i$ and the square ratios of $2-\eta_i$. Fix one point $C$ above $z_0$. The points $A,C$ are fixed by $\tau$, since an odd order action cannot exchange two sheets over a rational abscissa. Put
$$
 t=z-z_0=2^m h,\qquad m\ge3,\qquad h\in\mathbb Z_2^\times .
$$
The case $t=0$ is excluded by nondegeneracy.

Write $f=\eta_{b\tau^{r-1}}$, $B=\prod_{a\ne f}(f-a)$ with $a$ ranging over the other branch values. Use the odd model
$$
 x=B/(z-f),\qquad y=B^g Z/(z-f)^{g+1},\qquad
 y^2=F(x)=\prod_{a\ne f}(x-B/(a-f)).
$$
Write $(x_0,y_0)$ for $C$, $D=-B/(z_0-f)^2$, and $\infty$ for the branch at $f$ in this model. The roots of $F$ are distinct modulo two, and $D,x_0,y_0$ are dyadic units. Let $J$ be the Jacobian and $J_i$ the formal subgroup at depth $i$ simultaneously over every dyadic place as in the [local proof](local-audit.md).

Here are the descent inputs, for global $\tau$-fixed classes.

1. By reversing the sheet of $A$ if necessary we can arrange $y(A)/y_0\equiv1\bmod4$ simultaneously at all dyadic places. This uses the center columns in the earlier deep case. Thus $[A-C]\in J_{m-1}$.
2. A class in $J_i$ for $i\ge2$ admits a global fixed half in $J_{i-1}$. The projected units supply global divisibility. The local torsion rank forces the fixed half to agree locally with the formal half.
3. A fixed global class in $J_1$ has a global fixed half. Its leading tangent must therefore pass the [binary test](orbits.md#5-local-tests-for-an-invariant-half) with local torsion columns. The allowed directions form a binary vector space.

The original test used only the direction of $[A-C]$ after $m-2$ halvings. We use these same three facts twice.

## 2. Formal coordinates to one extra digit

Use column vectors
$$
 V(x)=(1,x,\ldots,x^{g-1})^t,\qquad
 S=\frac{F'(x_0)D}{y_0^2}.
$$
A key numerical fact in both rows is $S\equiv1\pmod2$, verified below. In particular $F'(x_0)$ is a unit. Define $F_1(x)=(F(x)-F(x_0))/(x-x_0)$. Near $C$ take the parameter $a$ given by
$$
 y-y_0=a F_1(x),\qquad
 x-x_0=2a y_0+a^2 F_1(x).
$$
These identities follow from the curve equation. They remain valid at the opposite point $\iota C=(x_0,-y_0)$, where $a=-2y_0/F'(x_0)$. Implicit differentiation gives
$$
 \frac{dx}{2y}=\frac{da}{1-a^2 F_1'(x)}.
$$

Let $\log$ denote the formal logarithm for the basis $x^j dx/(2y)$, $0\le j<g$. Its restriction to $[R-C]$, where $R$ has parameter $a\in 2\mathcal O$, is the integral from zero to $a$ of $V(x)\,da/(1-a^2F_1'(x))$. Therefore
$$
 \log[R-C]=a V(x_0)+y_0 a^2 V'(x_0)+O(2^{3i})\qquad (v_2(a)\ge i\ge1). \tag{1}
$$
For the precision, the coefficients of the integrand are integral and its odd-degree coefficients are even. Indeed $x$ is a power series in $a^2$ modulo two. The linear coefficient is $2y_0 V'(x_0)$. After integration, a term of degree $j\ge3$ has valuation at least $ji$ for odd $j$ and $ji+1-v_2(j)$ for even $j$. Both bounds are at least $3i$.

For clarity, the formal logarithm here detects depth and reduces to the ordinary tangent on each $J_i/J_{i+1}$. At each place take $g$ smooth lifted points with pairwise distinct abscissas modulo two and unit $F'$. They exist since the residue degrees are 46 and 174, respectively. In characteristic two each residue value of $F$ has a square root, and one can avoid the roots and critical points and lift by Hensel. Their movements in the parameters just used give formal coordinates by the Vandermonde determinant. In characteristic zero the formal primitive of the invariant differentials with zero constant term is additive, since its difference under addition has zero differential and zero constant term. Pullback to the curve gives the dualizing forms above by Abel–Jacobi duality. In these coordinates the primitives are the sums of the respective integrals. Formula (1) proves convergence on $J_1$ and shows that the leading map in every depth is the invertible Vandermonde matrix. This also justifies using ordinary vector subtraction and division by two on the logarithms of existing formal classes.

## 3. Subtract a known class

Let $X$ be the global fixed class obtained by halving $[A-C]$ exactly $m-2$ times, so $X\in J_1$. Put
$$
 T=[\iota C-C]=-2[C-\infty].
$$
The left expression proves $T$ is fixed even though the chosen branch at infinity moves. Both $X$ and $T$ are formal at every dyadic place.

Write $v=D/y_0$. To evaluate the parameter of $A$ put $j=(y(A)/y_0-1)/2$. Then $j$ is even at every place, and
$$
 j+j^2=\frac{tS}{4}+O(2^{2m-2}),\qquad
 j\equiv 2[m=3]\pmod4 .
$$
Thus, using $a=(x(A)-x_0)/(y(A)+y_0)$,
$$
 2^{2-m}a\equiv 2v h(1+2[m=3])\pmod8.
$$
Here and below $[m=3]$ is one when $m=3$ and zero otherwise. The quadratic term of (1) for $A$ has valuation at least $2(m-1)$ before scaling, hence at least $m$ afterwards. For $T$ the parameter is $-2v/S$. Consequently
$$
 \begin{aligned}
 \log X &\equiv 2v h(1+2[m=3]) V(x_0) \pmod8,\\
 \log T &\equiv -2(v/S)V(x_0)+4y_0(v/S)^2 V'(x_0) \pmod8.
 \end{aligned}
$$
Modulo four these agree. This explains why the direction $v V(x_0)$ passes the old test. In particular $X-T\in J_2$. Halve it once by input 2 to get a global fixed class in $J_1$. Its leading vector, computed as $(\log X-\log T)/4$ modulo two, is
$$
 W_\kappa=v\left[\left(\frac{S-1}{2}+\kappa\right)V(x_0)+D V'(x_0)\right]\pmod2,\qquad \kappa\in\mathbb F_2 . \tag{2}
$$
The unknown scalar $\kappa=(h+1)/2+[m=3]\bmod2$ is a **single bit across all places** since $h$ is rational. The vector cannot vanish since $g\ge2$ and $V(x_0),V'(x_0)$ are independent. It must pass input 3. Neither choice does.

## 4. Reproducing the new test

Both implementations use the same earlier orbit pairs and the untwisted curve. They recompute the ranks and test both choices in (2). The relevant rank data are as follows.

| $p$ | Global columns, rank | Local torsion rank | Tangent rank | Extra center rank | First direction | Second directions |
|---:|---:|---:|---:|---:|:---:|:---:|
|277|5940|132|2904|2|allowed|both excluded|
|349|9576|56|4816|0|allowed|both excluded|

The second directions are local doubles in the tangent calculation. The obstruction is the joint test of the digits of their halves against global units, real signs and local two-torsion. No independent assumption on the valuation parity above $p$ enters this calculation.

The [first implementation](curvature.py) uses symmetric Laurent polynomials, the [existing point generator](points.cpp) and the identity
$$
 S=\sum_{i\in I}\frac{1}{z_0-\eta_i}-\frac{2(g+1)}{z_0-f}.
$$
Indeed this is the logarithmic derivative of $F(x(z))$. Modulo two the sum of $A_i=1/\eta_i$ is one in both rows. Since $z_0\equiv2\bmod4$ and $g+1$ is odd,
$$
 (S-1)/2\equiv \frac{\sum_i A_i-1}{2}+1/f\pmod2.
$$
The square of the first term on the right modulo two is $1+\sum_{i<j}A_i A_j$. To verify this, apply $(\sigma u-u^2)/2$ to $u=\sum_i A_i$ with $\sigma$ doubling indices. For $u\equiv1\bmod2$ this gives $((u-1)/2)^2$ modulo two, while each reciprocal contributes $A_i^4$ and the cross products occur once. Finally $D/x_0\equiv1/f$.

The [second implementation](audit_curvature.py) works in the trace power basis. It computes $S$ directly modulo four from $D\sum_e (x_0-e)^{-1}$ over the roots of the odd model, and forms the derivative vector by the product rule. It uses [different point generation](trace_points.cpp), independent arithmetic and a different elimination matrix. The center $z_0=2$ used in this calculation represents either sign modulo four.

Run [the checks](verify_curvature.sh) in the containing directory with Python 3.10 or later and a C++17 compiler on x86-64 supporting carryless multiplication. See the [primary output](curvature.txt) and [replay](audit-curvature.txt).

This proves the claim subject to the cited orbit descent and the finite checks. The calculations share the proof, including the local geometry, the relative unit argument and the original sextic bridge. These need independent mathematical review. There is no end-to-end Lean certification. The second-tangent argument works in any genus at least two with the stated descent inputs and $S\equiv1$, but it only proves an exclusion when the new vector fails. It gives no general rank theorem for arbitrary primes.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof, checks and exposition.
