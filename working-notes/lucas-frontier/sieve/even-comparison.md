# One interval for every sine unit

**Lean-checked comparison.** Let $P,Q$ be coprime integers, $Q>0$, $Q\equiv2\bmod4$. Write $\alpha+\beta=P$, $\alpha\beta=Q$. For every odd $m>3$ choose $s=1$ at index $m$ or $s=-1$ at index $2m$. Set
$$
 D=\left|\prod_{\zeta\text{ primitive of order }m}(\alpha-s\beta\zeta)\right|,
 \qquad R=|\Phi_m(2)|.
$$
For odd $m$, negating the primitive roots gives the primitive roots of order $2m$. Both $D$ and $R$ are odd positive integers. No discriminant inequality is needed.

![A prefix and a suffix on the real places at conductor 15](even-comparison.svg)

There exist integers $t,r$ and one cutoff $0\le k<m/2$ satisfying
$$
 P^2-2Q-sQt\equiv0\pmod D,\qquad 5-2r\equiv0\pmod R
$$
with the following property. For **every** factorization $D=l z^2$ in natural numbers, every integer $x$ with $m\nmid x$, and every odd integer $u$ prime to $m$,
$$
 \left(\frac{E(t,x,u)}l\right)\left(\frac{E(r,x,u)}R\right)
 =(-1)^{\sum_{j\in I}
 (\lfloor xuj/m\rfloor+\lfloor xj/m\rfloor)}.
$$
The symbols are Jacobi symbols. Take positions $0<j<m/2$ prime to $m$. Keep $j\le k$ for $s=1$ and $j>k$ for $s=-1$ to form $I$. Define $V_0=2$, $V_1=T$, $V_{j+2}=TV_{j+1}-V_j$. Then
$$
 E(T,x,u)=\operatorname{sgn}(u)\left(1+\sum_{i=1}^{(|u|-1)/2}V_{|x|i}\right).
$$

**Why this is useful.** Put $x=m/d$ for any divisor $d>1$. This tests a unit from level $d$ with the same cutoff that worked at level $m$. With $l=1$ only the reference symbol remains. With $l=q$ there is just one extra symbol, even if $q$ divides $z$ as well.

**Example.** For $P=1,Q=2,m=15$, the traces are $2\cos(2\pi j/15)$ for $j=1,2,4,7$. The form $-3-2\cdot\mathrm{trace}$ is negative at the first three positions. With the opposite sign, $-3+2\cdot\mathrm{trace}$ is negative at the last three. These are separate choices of $k$ for the two indices.

## Proof map

1. Pair each primitive root with its inverse. Their two factors multiply to $P^2-2Q-sQ(\zeta+\zeta^{-1})$. Taking absolute values avoids assuming positivity. The reference follows by taking roots 2 and 1.
2. The form and $5-2(\zeta+\zeta^{-1})$ have coprime coefficients and agree modulo four. Apply the [matrix comparison](../../lean/FirstPrimes/MovingCut.lean) in both directions to obtain the Jacobi identity and coprimality with the entire first modulus.
3. The reference has positive values. The other form varies monotonically because the cosine decreases on $[0,\pi]$. Its negative signs therefore give one interval independent of the tests. Remove the square using multiplicativity and coprimality.

The checked declaration is [FirstPrimes.EvenComparison.lucas](EvenComparison.lean). [Axiom output](even-comparison-lean.txt) lists only the three standard axioms. This proof stops before showing that a missing primitive prime forces $D$ to be a square up to a returning prime in this family. It also leaves the [all-unit projection](projections.md) and the exclusion of possible cutoffs to separate arguments.

From the [Lean project](../../lean/) with its dependencies available, run

~~~sh
lake build FirstPrimes.MovingCut
lake env lean ../lucas-frontier/sieve/EvenComparison.lean
~~~

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, exposition and formalization.
