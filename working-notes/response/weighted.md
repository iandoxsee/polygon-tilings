---
title: "Weighted domino recurrences on widths supported by a finite set of primes"
subtitle: "An explicit classification for 2, 3 and 5 · Research draft for review"
author: "Ian Doxsee"
geometry: margin=0.9in
fontsize: 11pt
colorlinks: true
header-includes: |
  \setlength{\emergencystretch}{4em}
  \raggedbottom
---

# 1. Statements and dependencies

Weight vertical dominoes by $x>0$, horizontal ones by 1. Include the empty board. On a rectangle of width $k=n-1\ge2$ write $Z_l(x)$ for the sum of weights at length $l$, and $Q(z)$ for the reduced denominator with constant term 1 of its generating function in length. Zero counts at untileable lengths are included.

**Proposed theorem A.** Let $n=2^a3^b5^c$ for arbitrary nonnegative exponents. At every positive rational $x$ the minimum recurrence order is
$$
 \deg Q=2^{\lceil k/2\rceil}
 \begin{cases}
 3/4& x=1,\quad 30\mid n,\\
 1&\text{otherwise}.
 \end{cases}
$$
For every integer $r\ge0$ the unnormalized moment $(x\partial_x)^rZ_l$ has denominator $Q^{r+1}$. For example, width 29 has order 24,576 at 1 and 32,768 at every other positive rational weight. This does not resolve the unrestricted rational-weight classification.

**Odd cylinder counterpart.** On $C_m\times P_{2l}$, with vertical edges around the cycle and $m=3^b5^c\ge3$, the order in $l$ is $2^{(m-1)/2}$ times $15/16$ when $x=1$ and $15\mid m$, and the full order otherwise. The same moment law holds.

**Proposed theorem B.** For any finite set of primes $S$, only finitely many positive weights with $x^2\in\mathbb Q$ can lower the ordinary order **anywhere** among rectangles with $n$ supported on $S$. A single even integer $B_S$ works for all these weights and widths, in the sense that
$$
 \frac{\deg Q}{2^{\lceil k/2\rceil}}
 \quad\text{depends only on }x\text{ and }\gcd(n,B_S).
$$
Moreover, the moment denominator law holds for every such weight once $n$ is sufficiently large in this family. The exceptional set and threshold are ineffective here. The restriction on the **prime support of the width parameter** is essential to the proof.

Theorem A uses the companion [nine-family and doubling drafts](https://github.com/iandoxsee/polygon-tilings/tree/main/working-notes/nine) and the small exact calculation in [the orientation paper, §4](https://github.com/iandoxsee/polygon-tilings/blob/main/working-notes/response/response.pdf) (R). Theorem B instead uses the Faltings argument in [the smooth-index draft, §§2–3](https://github.com/iandoxsee/polygon-tilings/blob/main/working-notes/smooth/smooth.pdf) (S). These inputs need independent review. Neither theorem requires our full ordinary-width classification.

# 2. Separating a block

For $1\le j<n/2$ set $A_j=2\cos(\pi j/n)$, $c_j=(xA_j+\sqrt{4+x^2A_j^2})/2$. By the weighted rectangle product, each exponential base is obtained by choosing $c_j$ or $-1/c_j$ independently and giving the product both signs if $n$ is even. All amplitudes are positive, so the order counts distinct signed bases. An equality of magnitudes is equivalent to an equality of subset products of the $c_j^2$.

Group positions by the reduced denominator $d$ of $j/n$. Write $x^2=4H/R$ for relatively prime positive integers $H,R$. With $\zeta_n=e^{2\pi i/n}$ put
$$
 D_j=R+H(2+\zeta_n^j+\zeta_n^{-j}),\qquad
 B_d=\prod_{j:\operatorname{den}(j/n)=d}D_j.
$$
The product is the homogeneous cyclotomic factor for the roots of $T^2-\sqrt R T-H$. Pair opposite exponents to see this directly. If an odd prime $\ell\nmid n$ occurs to odd valuation in $B_d$, then $\ell\nmid HR$ since vanishing with $\ell\mid R$ would require a root of order two. Indeed $\ell\mid H$ is impossible by coprimality. Reduction preserves the order of the root of unity. Thus $\ell$ is unramified in $K=\mathbb Q(\zeta_{2n},\sqrt R,\sqrt H)$. At a prime over $\ell$ at most one $D_j$ vanishes since equality of two traces forces $i\equiv\pm j\bmod n$. Its valuation there is odd. That radical has an independent sign change over $K$, by the multiquadratic square-class criterion. Conjugation gives the same assertion at each position in the block.

As $c_j>1$ is then taken to $-1/c_j$, its exponent in any multiplicative relation must be zero. Even a single independent position suffices for the exact moment law by R §2. In brief, branches at one signed base have equal amplitudes and share the sign of this position. Their logarithmic slopes have the form $b_i+t$ with $t\ne0$ negated by conjugation while all $b_i$ are fixed. Even powers cannot cancel, since no slope vanishes. For odd powers the two sums at $t$ and $-t$ cannot both vanish by strict monotonicity. This keeps every pole at order $r+1$.

# 3. The two small factors at five

For a rational weight take coprime $P,h>0$ with $x=2h/P$, so $R=P^2,H=h^2$. The factors at 5 and 10 are
$$
 P^4+3P^2h^2+h^4,\qquad P^4+5P^2h^2+5h^4 .
$$
Both are odd. A prime other than 5 in either has exact root-ratio order 5 or 10, respectively. This follows by reduction of the cyclotomic polynomial away from its index, with nonzero roots by coprimality. Hence it divides neither 2 nor 3, since Frobenius forces the order to divide $\ell\pm1$. Without a prime of odd valuation outside 5, the factor would be $d y^2$ with $d=1$ or 5.

Put $t=P/h$ and $s=y/h^2$. For the respective $(A,B)=(3,1),(5,5)$ the equation $t^4+At^2+B=ds^2$ maps to
$$
 Y^2=X^3+AdX^2+Bd^2X,\qquad X=dt^2,\quad Y=d^2ts .
$$
The four curves have rank upper bound zero by PARI/GP **ellrank**. Here are all finite rational points from **elltors**, as checked in **five.gp** using PARI/GP 2.17.2.

| Index | $d$ | Finite points |
|---|---|---|
| 5 | 1 | $(0,0),(-1,\pm1)$ |
| 5 | 5 | $(0,0),(5,\pm25)$ |
| 10 | 1 or 5 | $(0,0)$ |

The only positive $X$ forces $P=h=1$, $x=2$ at 5. For $5^b$ and $2\cdot5^b$ apply the same test to $\alpha^w,\beta^w$ with $w=5^{b-1}$ and original roots $\alpha,\beta$. The new parameters are $P'=\alpha^w+\beta^w$ and $h'=h^w$. They are positive and coprime since $w$ is odd and $P'\equiv P^w\bmod h$. If $w>1$, equality $P'=h'=1$ is impossible by the recurrence for the power sums starting at $2,P$. The factor at the sampled index equals the desired one by $\Phi_{d}(\alpha^w,\beta^w)=\Phi_{dw}(\alpha,\beta)$ for $d=5,10$. This covers all powers.

The factorization itself is classical. Compare Bremner and Tzanakis, [On squares in Lucas sequences, §3.2](https://arxiv.org/abs/math/0610732), equation (8), on the whole term at 10. We use the special second parameter and separate square tests for the two individual factors.

# 4. Completing the explicit calculation

Leave aside $d=3,4,6,8,12$. For all remaining divisors of $n$ the following list gives the inputs.

* For powers of 5 and their doubles apply §3.
* For powers of 2 starting at 16 use the nine-family paper. For $3^j$ and $2\cdot3^j$ with $j\ge2$ use its 9 and 18 rows. For $2^i3^j$ with $i\ge2,j\ge1$ use 24, 36 or 48, except for 12.
* For $2^i5^j$ with $i\ge2,j\ge1$ use 20 or 40. For $2^i3^j5^s$ with $j,s\ge1$ use 15, 30 or 60. The 36, 40, 48 and 60 rows are in the doubling paper.

The primitive odd-multiplicity prime provided at each such index occurs with its full valuation in that block. For indices at least 9 it is greater than 5 by the order test. Thus §2 removes all these blocks except $(d,x)=(5,2),(18,4),(30,1)$.

For the five small blocks alone use the exact resultant calculation in R §4 and **small.gp**. It excludes any rational-weight collision. For the three exceptions the following finite tests suffice. Include all small positions even if some are absent.

| Weight | Extra block | Common denominator | Distinct products | Total |
|---|---|---|---:|---:|
| 2 | 5 | 120 | 512 | 512 |
| 4 | 18 | 72 | 1,024 | 1,024 |
| 1 | 30 | 120 | 1,536 | 2,048 |

The program **five.gp** takes a primitive $N$th root modulo a prime $p\equiv1\bmod N$ and either root of each reciprocal quadratic with trace $2+x^2A_j^2$ in $\mathbb F_{p^2}$. Changing a root to its inverse scales the entire subset-product set by a common factor. At these integer weights the original roots are algebraic units. Reduction therefore gives lower bounds on the numbers of distinct products.

For the last row, [Guo and Tao](https://arxiv.org/abs/2605.28195), equations (5) and (8)–(9), give the identities $c(1/30)=c(11/30)c(1/3)$ and $c(7/30)=c(13/30)c(1/3)$ with the angle fraction as argument. On these five positions, group one pair of thirtieth choices by their total $i$ (numerators 1 and 11) and the other pair by $j$ (7 and 13). The remaining exponent of $c(1/3)$ has at most $2+[i=1]+[j=1]$ values. Summing over $0\le i,j\le2$ gives 24 choices out of 32. This attains the modular lower bound after multiplying by $2^6$. Equality forces every assignment of the six additional bits to give a disjoint copy of all 24 products. The same ratio therefore holds on every sublist containing the five required positions. Both overall signs are available since $30\mid n$.

For moments use the single-position argument whenever a block was removed. The exceptions at 18 and 30 imply that 9 or 15 respectively is present and removed. At 5 with $x=2$ either another large block is removed or $n=5$ and the two slopes have unequal magnitudes. The all-small cases were checked in R §4.

**Odd cylinders.** The weighted cycle formula for even lengths has one mode for each odd numerator below $m$ over $2m$, by $2\sin(2\pi j/m)=2\cos(\pi|m-4j|/(2m))$ for $1\le j\le(m-1)/2$. Each base is now a product of $c_i^{\pm2}$ with positive amplitudes as in R, with slopes doubled. Only even denominators occur. The same separation applies. The four thirtieth positions at weight one have 15 products out of 16 by the ratio of the two identities and the final modular check in **five.gp**. If $15\mid m$ the factor at 10 also separates, and the small position at 6 with product 7 separates at weight 1. At weight 4 that product is 13. Thus the moment argument applies even when block 18 is exceptional. In the remaining case $m=3$ the single slope is nonzero. For the cycle product see the companion boundary calculation or [the cylinder derivation](https://github.com/iandoxsee/polygon-tilings/blob/main/dominoes/manuscript.md#5-odd-cylinders).

# 5. A common bound for varying weights

Take $S$ finite, enlarged to include 2. By S §§2–3 applied to Lehmer parameters $(R,-H)$, there are only finitely many triples $(R,H,d)$ with $\varphi(d)\ge10$, $d$ supported on $S$, for which $B_d$ has no odd-exponent prime outside $S$. Indeed the roots have real, unequal absolute values and the order test in S identifies the valuation at a primitive prime. Equivalently one can use the even-valuation condition (1) of S directly. For rational $x$ the Lucas square-parameter row already works at $\varphi(d)\ge6$.

Take $B_S$ to be the lcm of 2, the exceptional indices and all supported $d$ with smaller totient. This is finite. Section 2 excludes every position with denominator not dividing $B_S$ from any integer relation. Inside a width parameter $n$ the remaining list is contained in the list for $\gcd(n,B_S)$, and the overall sign convention agrees. Each removed position doubles the order. Interpret the normalized order of an empty list as one.

For each divisor of $B_S$, only finitely many $x$ can give a collision. Each nonzero signed sum of the logarithms $\operatorname{arsinh}(xA_j/2)$ has nonzero Taylor series by the Vandermonde determinant on $A_j^2$. The corresponding product minus one is therefore a nonzero algebraic function with finitely many zeros. There are finitely many subset comparisons. Finally $n>B_S$ supplies an independent position of denominator $n$ itself. This proves theorem B.

The order of **unnormalized** moments is addressed throughout. No recurrence for expectations divided by $Z_l$ is asserted. These are proposed arguments, with no claim of priority. Ian Doxsee used Astra 6.3 extensively in this research program. ChatGPT and Codex assisted with the mathematics, computations, Lean development and exposition.
