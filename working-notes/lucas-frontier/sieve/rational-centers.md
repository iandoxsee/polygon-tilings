# A gap around the quarter cutoff

**Proof draft.** An interval has even overlap with every translate of itself and constant overlap with the signs of certain cyclotomic units. Near a quarter of a circle we can subtract a known sign pattern. Only a short interval remains. Dilation moves this interval next to zero, where overlaps count integers in one residue class.

Take nonzero coprime integers $P,Q$ with $Q\equiv2\bmod4$ and $U_0=0,U_1=1,U_{i+2}=PU_{i+1}-Q U_i$. A witness is a prime outside $P^2-4Q$ first dividing the sequence at the indicated positive index and occurring there to odd valuation. Consider
$$
 n=2^c\prod_{p\mid m}p^{a_p},\qquad
 m\text{ odd squarefree},\quad \omega(m)=k\ge2,\quad c\ge0,\quad a_p\ge1.
$$
Fix $k$ and $0<\varepsilon<1$. Assume $m$ sufficiently large in terms of these two parameters. Suppose a witness is missing and the [possible exceptional valuation](separated-signs.md#1-just-one-possible-old-prime) above the largest prime $q$ of $m$ is even. This holds in particular if $n/q^{a_q}$ divides neither $q-1$ nor $q+1$.

Let $K$ be the [folded cutoff](separated-signs.md#2-a-short-sum-of-interval-indicators) at conductor $m$. Our conclusions are
$$
 |K-m/4|>m^{1-\varepsilon}
$$
and, for $d=3,6$ when $3\nmid m$,
$$
 |K-m/d|\le m^{1-\varepsilon}
 \quad\Longrightarrow\quad
 \{1\le j\le K:(j,m)=1\}=\{1\le j<m/d:(j,m)=1\}.
$$
The [subsequent argument](third-cutoff.md) rules out both exact patterns and also covers multiples of three. These restrictions on the location of a possible failure require no order-of-two condition on the index primes.

![A short change at a quarter becomes one arithmetic progression near zero.](rational-centers.svg)

## 1. Two orthogonality statements

Work on $G=(\mathbb Z/m)^\times/\{\pm1\}$ and put $F(x)=[|x|_m\le K]$, where $|x|_m$ denotes the magnitude of a least absolute residue. All inner products below are taken modulo two.

The [arithmetic calculation](separated-signs.md#1-just-one-possible-old-prime) treats real roots and the indices $m,2m,4m$ separately. In the remaining cases put $K_j=\mathbb Q(\zeta_j+\zeta_j^{-1})$ and
$$
 Z=\operatorname{Norm}_{K_n/K_m}
 \big(P^2-2Q-Q(\zeta_n+\zeta_n^{-1})\big).
$$
By that calculation all odd valuations of $Z$ are even under our assumption and $Z\equiv1\bmod4$ at two. Its negative signs are $F$ up to translation and possible complementation. Replace $Z$ by the appropriate conjugate and write its signs as $F+e$ for a constant bit $e$.

Pair $Z$ with each conjugate, and separately with each real-field unit. At odd places the valuations in these pairs are even. At two the quadratic algebra for $Z$ is split or unramified and the other entry a unit. Hilbert reciprocity therefore gives zero inner product of $F+e$ with its translates and with all unit signatures. Since $|G|$ is even, complementation preserves autocorrelation. In particular $F$ has even weight.

For $d=3,4,6$ coprime to $m$, put $T_d(x)=[|x|_m<m/d]$. Write $z=\zeta_m$. Each $T_d$ is the signature, up to a constant, of a specific unit.

| $d$ | Element | Identity |
|---|---|---|
| 3 | $z+z^{-1}+1$ | $z^{-1}(1-z^3)/(1-z)$ |
| 4 | $z+z^{-1}$ | $z^{-1}(1+z^2)$ |
| 6 | $z+z^{-1}-1$ | $z^{-1}(1+z^3)/(1+z)$ |

These are real units since $\Phi_m(1)=\Phi_m(-1)=1$ for such $m$, and the signs follow from the cosine. The same facts apply to translates. It follows that
$$
 \langle F,T_d(u\,\cdot)\rangle
 =e\,|T_d|\pmod2\qquad(u\in G).
$$
A **constant** overlap suffices. We need not know the norm sign of the unit.

## 2. The short interval

Suppose $|K-m/d|\le m^{1-\varepsilon}$. Let $W=F+T_d$, the indicator of their symmetric difference. By §1
$$
 \sum_{j\in W}F(uj)\quad\text{is constant modulo two as }u\in G\text{ varies}. \tag{1}
$$
Here $j$ denotes the positive representative of a selected pair. If $W$ is nonempty, all its $j$ lie on the same side of $m/d$. Replace $j$ by $b=|dj-m|$. Since $d$ is a unit, this is a common rescaling modulo sign. The resulting list is exactly
$$
 1\le b\le D,\quad b\equiv c_0\bmod d,\quad (b,m)=1,
$$
where $D$ is the largest selected $b$, $c_0=m$ or $-m$ modulo $d$, and $D\le d m^{1-\varepsilon}$. Indeed the original interval has no gaps except at nonunits, and $(dj-m,m)=(j,m)$. Thus (1) holds on this rescaled list as well.

Along a hypothetical unbounded sequence of counterexamples take a subsequence with $D$ fixed or $D\to\infty$, fixing $d,c_0$ as well. If $D$ is fixed, choose a unit $s$ just above $K/D$ so that $K<sD<m-K$ but $sb\le K$ for every smaller listed $b$. This is possible since $K/m\to1/d<1/2$ and the available interval has length proportional to $m$. Inclusion-exclusion counts $L\varphi(m)/m+O(2^k)$ units in any interval of length $L$, with $\varphi(m)/m\ge2^{-k}$. Compared with $s=1$ the hit count drops by one.

If $D\to\infty$, take units
$$
              1.1K/D<s<1.3K/D .
$$
For every listed $b$, $0<sb<1.3K<m-K$ for large $m$. Thus the hit count is exactly
$$
 \#\{1\le b\le K/s:b\equiv c_0\bmod d,\ (b,m)=1\}.
$$
It takes both parities by the [reciprocal counting argument](power-gap.md), since $K\asymp m$, $K/D\gg m^\varepsilon$ and $D\to\infty$. Both cases contradict (1). Hence $F=T_d$.

## 3. The exact quarter

If $F=T_4$, the sign vector of $Z$ is either the lower or upper quarter of the positive representatives. For odd integers $u,x$ with $(u,m)=1$ and $m\nmid x$, use the unit
$$
 E_u(z^x)=(z^x)^{(1-u)/2}(1-z^{ux})/(1-z^x).
$$
It is a unit also for nonunit $x$ since the geometric quotient has conjugate numerator and denominator at the reduced conductor. Its sign bit at $j$ is $\lfloor uxj/m\rfloor+\lfloor xj/m\rfloor\bmod2$ by the sine formula.

The full sum of these bits is zero. For nonunit $x$ the relative degree from the reduced conductor is even. For unit $x$ the norm sign is the permutation sign of multiplication by $u$ on the units modulo $m$, as in [the norm calculation](sampled-quarter.md#2-why-an-odd-multiple-of-m-is-impossible). Each cycle has length dividing $\operatorname{lcm}_{p\mid m}(p-1)$, which divides $\varphi(m)/2$. Thus the number of cycles is even.

Consequently §1 forces zero sum on the upper quarter in either case. This contradicts [QuarterObstruction.witness](../../lean/FirstPrimes/QuarterObstruction.lean), which produces one multiplier $u$ and two arguments $x$ with different such sums for every odd squarefree composite $m$.

The [finite checks](audit_rational_centers.py) illustrate the identities. Only the quoted quarter obstruction is invoked here as a Lean theorem. No end-to-end verification or priority is claimed. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proofs and checks.
