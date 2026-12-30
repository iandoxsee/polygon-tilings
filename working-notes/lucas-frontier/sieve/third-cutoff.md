# Gaps at one third and one sixth, including multiples of three

**Proof draft.** We close the two exact cases left by [the quarter argument](rational-centers.md). The outer third and its preimage under doubling partition the outer sixth. An existing Lean obstruction for the latter interval then applies. To reach that exact pattern from nearby cutoffs, choose the test multiplier to be $-1$ modulo the denominator. This keeps the rational center fixed up to sign even when its denominator divides the modulus.

Fix $k\ge2$ and $0<\varepsilon<1$. Take nonzero coprime integers $P,Q$ with $Q\equiv2\bmod4$, and let $U_0=0,\ U_1=1,\ U_{i+2}=P U_{i+1}-Q U_i$. Write
$$
 n=2^c\prod_{p\mid m}p^{a_p},\qquad c\ge0,\quad a_p\ge1,\quad
 m\text{ odd squarefree},\quad 2\le\omega(m)\le k .
$$
Suppose no prime outside $P^2-4Q$ first divides the sequence at $n$ to odd order, and the [possible old valuation](separated-signs.md#1-just-one-possible-old-prime) over the largest prime $q\mid m$ is even. The latter condition holds in particular when $n/q^{a_q}$ divides neither $q-1$ nor $q+1$.

**Conclusion.** For all sufficiently large $m$ depending only on $k,\varepsilon$, the [folded cutoff](separated-signs.md#2-a-short-sum-of-interval-indicators) $K$ satisfies
$$
 \left|K-\frac m d\right|>m^{1-\varepsilon}
 \qquad(d=3,4,6).
$$
The case $d=4$ was already known within this project. No congruence condition on $p-1$ or $q-1$ enters the proof. The gaps still leave intervals of length proportional to $m$.

![At 35, doubling pulls the outer third back to the gap between one sixth and one third.](third-cutoff.svg)

## 1. The exact obstruction

Use the arithmetic in [the quarter argument, §1](rational-centers.md#1-two-orthogonality-statements). On $G=(\mathbb Z/m)^\times/\{\pm1\}$ put $F(j)=[|j|_m\le K]$ with $|j|_m$ the magnitude of the least absolute residue. All inner products are binary. We have even overlap of $F$ with every multiplicative translate of itself. Moreover $F+e$ is orthogonal to every unit signature of the real cyclotomic field of conductor $m$, for a constant bit $e$.

In particular $F$ is orthogonal to the following vectors on representatives $0<j<m/2$.
$$
 L_{x,u}(j)=\lfloor uxj/m\rfloor+\lfloor xj/m\rfloor\bmod2,
 \qquad x,u\text{ odd},\quad m\nmid x,\quad (u,m)=1.
$$
Indeed these are the signs of the sine units evaluated at the $x$th power of the standard root of unity, and have even total weight by [the full norm calculation](rational-centers.md#3-the-exact-quarter). This works also for nonunit $x$. All translates remain in this family because a multiplier has an odd representative.

Let $B_d(j)=[|j|_m>m/d]$. We cannot have $F=1+B_6$. Otherwise for every $x,u$ as above,
$$
 \sum_{\substack{m/6<j<m/2\\(j,m)=1}} L_{x,u}(j)=0.
$$
This is exactly [SignAudit.SignLaw](../../lean/FirstPrimes/SignAudit.lean) at parameters $m,m/q,q,0$. It contradicts [AllSigns.composite](../../lean/FirstPrimes/AllSigns.lean). Its hypotheses hold since $m$ is odd, squarefree, greater than five, and has largest prime $q>3$. In particular the version of that theorem that permits a factor of three matters here.

Nor can $F=1+B_3$. Indeed $B_3$ would then be orthogonal to every $L_{x,u}$, as would its translate by two. But
$$
                   B_6(j)=B_3(j)+B_3(2j).
$$
For $0<j<m/2$, the second summand selects $m/6<j<m/3$, the first $m/3<j<m/2$. The boundary $m/3$ is never a unit for the moduli here. Their disjoint union gives the same contradiction. For $d=4$ use the [quarter obstruction](rational-centers.md#3-the-exact-quarter) directly.

## 2. A short difference without dividing by three

Write $C=m/d$, $T_d=1+B_d$. By §1 it suffices to prove that $|K-C|\le m^{1-\varepsilon}$ forces $F=T_d$. On this range let $W$ comprise the unit representatives strictly between the cutoffs, including the larger endpoint if it is an integer. Equivalently $W$ is the symmetric difference of $F$ and $T_d$.

The overlap of $F$ with translates of $T_d$ is constant. As in the [previous table](rational-centers.md#1-two-orthogonality-statements), the signs of $z+z^{-1}+a$ for $a=1,0,-1$ give $B_3,B_4,B_6$ respectively, where $z=\exp(2\pi i/m)$. It suffices that the **ratio of any two conjugates** is a unit, since its signature is the difference of the two words. This holds even if $3\mid m$. In the table's formulas each factor $1-z^v$ is nonzero and has unit ratio to its conjugates by the geometric quotient at the reduced conductor. The factors $1+z^v$ are units by the same argument or the odd order of $z^v\ne1$. Thus $F+e$ pairs to zero with every difference of translates, and the bit $e$ contributes zero by equal weights. Since $F$ has even self-overlap, we obtain
$$
              \sum_{j\in W} F(sj)\quad\text{constant modulo two for }(s,m)=1. \tag{1}
$$

Suppose $W$ is nonempty. Write $g=(d,m)$, $h=d/g$, $M=m/g$, so $(M,d)=1$. With $\sigma$ the sign of $K-C$, each $j\in W$ has the form
$$
 j=C+\sigma b/h,\qquad b=|h j-M|>0.
$$
Put $D=\max b\le h m^{1-\varepsilon}$. The exact list of $b$ consists of
$$
 1\le b\le D,\qquad (b,M)=1,\qquad
 b\bmod d\in R=\{\sigma(hv-M)\bmod d:(v,g)=1\}.
$$
Indeed the last condition is precisely integrality of $j$ and coprimality to $g$, since $d=hg$. Coprimality to $M$ is equivalent to $(b,M)=1$. This includes the case $g=3$ with two allowed residue classes.

## 3. Moving only one boundary

Choose positive integers $s\equiv-1\bmod d$ with $(s,M)=1$. These are units at $m$. Then $sj\equiv -C+\sigma sb/h\bmod m$, as an identity of real quantities modulo integer multiples of $m$. Set
$$
 X=\begin{cases}h(K+C)&\sigma=1,\\
                 h(m-C-K)-1&\sigma=-1.\end{cases}
$$
For $1.1X/D<s<1.3X/D$ there is just one transition in $F(sj)$.

* If $\sigma=1$, the starting point $-C$ is inside $[-K,K]$. The final point is below $m-K$ because $-C+1.3(K+C)<m-K$ for large $m$. A hit is equivalent to $sb\le X$.
* If $\sigma=-1$, reverse the sign and start at $C>K$. The final point is below $m+K$ because $C+1.3(m-C-K)<m+K$ for large $m$. A **miss** is equivalent to $sb\le X$, since $h(m-C-K)$ is an integer.

Both strict bounds follow from $K/m\to1/d$ and $3\le d\le6$. Thus (1) would give constant parity for the count of listed $b\le X/s$.

Pass to a subsequence fixing $d,g,R,\sigma$. If $D\to\infty$, apply [the reciprocal counting lemma](power-gap.md#2-counting-lemma) with $N=X/D$, modulus $d$, coprimality filter $M$, and prescribed class $-1$ for $s$. Indeed $N\gg m^\varepsilon$ and $X/N=D$ is polynomially bounded in $N$. The same lemma holds for the nonempty union $R$ of classes. In its proof replace $f_v$ by the parity counting membership in the union, and use the scaled union $a^{-1}R$ in the inclusion-exclusion step. This periodic function takes both bits on open intervals since an eligible integer exists by CRT and each eligible integer gives a single jump. The first coordinate is still uniform independently of the others. Thus both parities occur, a contradiction.

Otherwise pass to a subsequence with $D$ fixed. Use instead $s$ just below and just above $X/D$, within a fixed sufficiently small relative tolerance so that $sb<X$ for $b<D$. The same transition formulas hold throughout. Both choices exist by inclusion-exclusion, since an interval of length $Y$ has $Y\varphi(M)/(dM)+O(2^k)$ eligible $s$. Exactly the term $D$ changes. This proves the claim.

## Checks and limits

[ThirdCutoff.lean](ThirdCutoff.lean) verifies the split into two masks and the impossibility that both pair trivially with every indicated floor difference. It uses the existing theorem at exponent bit zero. The doubling interpretation, arithmetic reduction and asymptotic estimates are on paper. The [finite checks](audit_third_cutoff.py) verify the split and find an odd pairing at each of 107 moduli. They check 296,512 hit counts in the short lists, including moduli divisible by three. Run the script with Python 3. From the [Lean project](../../lean/) run

~~~sh
lake build FirstPrimes.AllSigns
lake env lean ../lucas-frontier/sieve/ThirdCutoff.lean
~~~

Both new declarations use only the standard axioms. No priority claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematics, checks and Lean.
