# The full transfer matrix and even cylinders

**Proposed consequences of [Theorem A](manuscript.md) for independent review.** We treat two different ways of varying a cylinder. For the first, the number of rows stays fixed and the circumference varies. For the second, the circumference stays fixed and the length varies. The classical product and transfer matrix are inputs to this work. We seek exact counts after all eigenvalue coincidences. These notes were developed with extensive use of Astra.

## 1. Which boundary conditions are we counting?

The $2^k$ states of a strip record the subsets of a column already occupied by dominoes from its left. Define $T=T_k$ by $T_{A,B}=1$ if $A,B$ are disjoint and all consecutive runs of their complement in the column have even length. Otherwise the entry is zero. Thus $T$ is real symmetric. The usual rectangle counts are the empty-to-empty entries of $T^l$. Closing the ends gives $\operatorname{tr}(T^m)$ perfect matchings of $C_m\times P_k$ for $m\ge3$.

For a real symmetric matrix the degree of the minimal polynomial is its number of distinct eigenvalues. That degree is the minimum order of **one recurrence working for every pair of boundary states**. It need not be the order of any particular entry.

| Rows | Matrix dimension | Empty-to-empty order | Proposed common order | Distinct absolute eigenvalues |
|---:|---:|---:|---:|---:|
| 4 | 16 | 4 | 14 | 9 |
| 6 | 64 | 8 | 32 | 19 |
| 8 | 256 | 16 | 146 | 81 |
| 13 | 8,192 | 112 | 1,026 | 513 |

## 2. Two trace formulas

Put $n=k+1$, $h=\lfloor k/2\rfloor$, $A_j=2\cos(j\pi/n)$ and $c_j=c(j/n)$ as in the [manuscript](manuscript.md). Thus $c_j-c_j^{-1}=A_j$. For $m\ge3$ the trace equals

$$
\begin{cases}
2^{[k\ {\rm odd}]}\prod_{j=1}^h (c_j^m+2+c_j^{-m}),&m\ {\rm even},\\
\prod_{j=1}^h(c_j^m-c_j^{-m}),&m\ {\rm odd},\ k\ {\rm even},\\
0,&m,k\ {\rm odd}.
\end{cases}
$$

For odd $m$ and even $k$, use the [odd cylinder identity](manuscript.md#5-odd-cylinders) $D_{2m-1}(k)/D_{m-1}(k)$ and transpose the rectangles. The ratio $p_{2m-1}(A_j)/p_{m-1}(A_j)$ equals $c_j^m-c_j^{-m}$. If both dimensions are odd there is an odd number of vertices.

For even $m=2r$, repeat the Pfaffian construction of Section 5 of the manuscript, reversing the edge across one fixed seam on every cycle. The central face now has an odd number of clockwise edges and every square still has odd clockwise parity. This replaces the cyclic shift by the signed shift whose $m$th power is $-I$. The sine parameters are now $w_a=2\sin((2a+1)\pi/m)$ for $0\le a<r$ and their negatives. The same path determinant calculation yields

$$
\operatorname{tr}(T^m)=\prod_{a=0}^{r-1}p_k(w_a).
$$

In detail the minor recurrence is unchanged, so a mode contributes $p_k(w_a)$ for even $k$ and $i p_k(w_a)$ for odd $k$. Opposite modes give a positive square in either case.

Now $p_k(w)=w^{[k\ {\rm odd}]}\prod_{j=1}^h(w^2+A_j^2)$ by the path eigenvalues. The numbers $\eta_a=\exp(2\pi i(2a+1)/m)$ are the roots of $X^r+1$. Thus $\prod_a w_a=\prod_a|1-\eta_a|=2$ and

$$
\prod_a(w_a^2+A_j^2)
=\prod_a(c_j-\eta_a/c_j)(c_j-\eta_a^{-1}/c_j)
=(c_j^r+c_j^{-r})^2.
$$

This gives the first line.

## 3. Counting the distinct eigenvalues

The result also applies to the tensor power $T^{\otimes t}$, $t\ge1$, corresponding to $t$ independently evolving strips. Its traces are the $t$th powers of the preceding traces. For ordinary $T$ use $t=1$.

Form $R$ from $(2t+1)^h$ by the following substitutions.

* If $7\mid n$, replace a factor $(2t+1)^3$ by $(2t+1)^3-(2t)^3$.
* If $30\mid n$, replace a factor $(2t+1)^5$ by $(4t+1)(16t^2+6t+1)$.

Then $R$ counts distinct absolute eigenvalues. The **degree of the minimal polynomial** is

$$
2R-B,\qquad
B=\begin{cases}
0 & k\ {\rm odd},\\
2^h & k\ {\rm even},\ 7\nmid n,\\
6\cdot2^{h-3} & k\ {\rm even},\ 7\mid n.
\end{cases}
$$

For example, at width six the ordinary matrix has $2(27-8)-6=32$ distinct eigenvalues. Its tensor square has $2(125-64)-6=116$.

**Proof.** For positive eigenvalue magnitude $z$, even traces give its total multiplicity $M_z$, while odd traces give $S_z$, the multiplicity of $z$ minus that of $-z$. These expansions are unique by Vandermonde independence on the distinct positive squares, even if we start at $m=3$ or 4. The even expansion uses

$$
z=\prod_j c_j^{b_j},\qquad -t\le b_j\le t,
\qquad
M_z=2^{t[k\ {\rm odd}]}\sum_{b\ {\rm giving}\ z}
\prod_j\binom{2t}{t+b_j}.
$$

All these contributions are positive. They sum to $2^{kt}$, so no zero eigenvalue is missing. Translating the exponent box by $t$ in every coordinate, [Theorem A and the box count](manuscript.md#4-counting-ordered-tuples-on-rectangles) give the stated $R$ with the overall sign omitted and the power parameter set to $2t$.

For odd $k$ all $S_z$ vanish, giving both signs. For even $k$, the odd trace expansion contributes zero at $b$ unless every $t-b_j$ is even. In that case its signed coefficient is

$$
\prod_j(-1)^{(t-b_j)/2}\binom{t}{(t-b_j)/2}.
$$

Its magnitude never exceeds the corresponding even coefficient, with strict inequality if any coordinate is interior. Indeed $\binom{2t}{2a}$ counts all selections of $2a$ objects from $t$ pairs, while $\binom{t}{a}$ counts only selections of whole pairs. Thus a magnitude represented by even one point with an interior coordinate has both signs. A unique corner has only one sign.

For even $k$, thirtieths are absent since $n$ is odd. With no sevenths all $2^h$ corners are unique by Theorem A. With sevenths, the extreme triples $\pm(t,-t,-t)$ have the same image under $(a,b,c)\mapsto(a+b,a+c)$ as the interior origin. Each of the other six corners is the unique point in the box with its image, since neither direction of the step $(1,-1,-1)$ is feasible. This gives exactly $B$ magnitudes with only one sign. The formula follows. It also gives the minimum recurrence order for the cylinder counts to power $t$ as the **circumference** varies, since the trace has positive multiplicities.

## 4. Fixed even circumference

Now let the circumference $m$ be fixed and vary the length $k$ through all integers $k\ge0$, with the empty count one. For $t\ge1$, the proposed minimum order for the $t$th powers of these counts is

| Circumference | Order |
|---|---|
| $m=4a$ | $(2t+1)^a$ |
| $m=4a+2$, $7\nmid(2a+1)$ | $(t+1)(2t+1)^a$ |
| $m=4a+2$, $7\mid(2a+1)$ | $(t+1)(2t+1)^{a-3}((2t+1)^3-(2t-1)^3)$ |

For ordinary counts this is the upper bound $2^{[m\equiv2\bmod4]}3^{\lfloor m/4\rfloor}$, multiplied by **26/27 exactly when $m\equiv14\pmod{28}$**. The upper bound was already recorded by Perepechko in [OEIS A028487](https://oeis.org/A028487). The 52-term recurrence at circumference 14 is also present in [jOEIS A028485](https://github.com/archmageirvine/joeis/blob/ff37c7d5ffe0e381fee394e5c6cc874cf42b21b2/src/irvine/oeis/a028/A028485.java). These examples are prior work.

**Proof.** For $m=4a$ the parameters $w_j$ in Section 2 are the $a$ numbers $2\cos(\pi u)$ for $u=1/m,3/m,\ldots,(2a-1)/m$, each twice. All reduced denominators are divisible by four. By Theorem A there is no relation. Each contributes $2t+1$ counts.

For $m=4a+2$ the parameters are $2$ once and the $a$ numbers $2\cos(\pi j/(2a+1))$ twice. We must check that the extra factor $c(0)=1+\sqrt2$ is multiplicatively independent of the others, since zero was excluded from Theorem A.

Put $q=2a+1$. The field $F=\mathbb Q(\zeta_{2q})=\mathbb Q(\zeta_q)$ is unramified at 2. At each prime over 2, $A_j=\zeta_{2q}^j+\zeta_{2q}^{-j}$ is a unit because $\zeta_q^j$ retains its odd order greater than one. The polynomial $X^2-A_j X-1$ therefore has unit discriminant there. Each extension obtained by adjoining $c(j/q)$ is unramified above 2, as is their compositum. This compositum cannot contain $\sqrt2$. Flipping $\sqrt2$ alone sends $1+\sqrt2$ to its negative reciprocal. Taking absolute values forces its exponent in any relation to vanish.

The extra position therefore contributes $t+1$. On the remaining positions the only possible relation is at sevenths. One step along it reverses the sign. As there is no independent overall sign in the expansion of these path factors, use steps of two in the integer box $[0,2t]^3$. Exactly $(2t-1)^3$ points have such a predecessor. This proves the last line of the table.

## 5. A weighted result independent of Theorem A

Give each domino within a column weight $x>0$ as in the [weighted note](weights.md). Use the same transfer matrix, replacing a nonzero entry by $x$ raised to the number of such dominoes in the column. Write $R_t(n;x)$ for the number of distinct eigenvalue magnitudes of its tensor power and $B_t(n;x)$ for the number of magnitudes occurring with just one sign. The degree is $2R_t-B_t$.

The trace formulas of Section 2 hold with $c_j$ replaced by $c_x(j/n)$. To see this directly in the Pfaffian, multiply the radial path matrix by $x$. A pair of opposite cycle modes then contributes $x^k p_k(w/x)$ to the matching count. For even circumference the preceding calculation uses $xA_j$ in place of $A_j$. For odd circumference and even $k$ the zero mode contributes $x^{k/2}$. For each $j$, the paired modes contribute

$$
\prod_{a=1}^{(m-1)/2}\left(4\sin^2(2\pi a/m)+x^2 A_j^2\right)
=\frac{c_x(j/n)^m-c_x(j/n)^{-m}}{xA_j}.
$$

Indeed the two signs of $2a$ exhaust the nonzero residues modulo odd $m$. Multiplying over $j$ cancels the zero mode since $\prod_j A_j=1$ at even width.

Let $g=\gcd(n,B_x)$ for the modulus of the weighted note, $h_g=\lfloor(g-1)/2\rfloor$. The resulting laws are

$$
R_t(n;x)=(2t+1)^{h-h_g}R_t(g;x),\qquad
B_t(n;x)=2^{h-h_g}B_t(g;x).
$$

At $g=1$ use a one-state matrix with sole eigenvalue 1.

In fact the support bound says coincident magnitudes must agree on every coordinate outside $I_g$, giving the first formula. At odd width both signs always occur. At even width an outside coordinate permits just one sign only at its two endpoints, by the coefficient comparison in Section 3. At an endpoint it changes the sign uniformly, preserving single-sign status. This gives the second formula. For transcendental $x$ we get the explicit degree $2(2t+1)^h-[k\ {\rm even}]2^h$.

## 6. Computational cross-check and literature

Run [extensions.js](extensions.js) with Node.js 18 or newer.

```sh
node dominoes/extensions.js
```

The program constructs transitions from disjoint masks and computes traces by following each start state back to itself, independently of the trigonometric expansion. Hankel ranks modulo 10,009 of the trace and even-trace sequences give lower bounds on the numbers of distinct eigenvalues and magnitudes. They agree with the formulas for widths 1 through 8 and the full degree for the width-six tensor square. At width six, weights 2 and √5 both give 46 distinct eigenvalues and 27 magnitudes, meeting the collision-free bounds. Specializing the weight can only merge terms in the signed expansion, so those bounds hold at all positive weights. A separate profile calculation uses the actual edges of the cycle. For circumferences 4, 6, 8, 10, 12, 14, 16 it gives ranks 3, 6, 9, 18, 27, 52, 81. For these examples the lower bounds meet upper bounds obtained from the product and known identities alone. For a modular rank below the predicted bound the test would be inconclusive.

The starting points for a full priority check include [Lieb (1967)](https://doi.org/10.1063/1.1705163) on the dimer transfer matrix, [Rasmussen and Ruelle (2012)](https://doi.org/10.1088/1742-5468/2012/10/P10002) on refined spectra and [Karavaev and Perepechko (2014)](https://www.mathnet.ru/eng/mm3533) on cylinders. These are bibliographic leads. We have not checked their full texts for overlap with the degree formulas, and claim no priority.
