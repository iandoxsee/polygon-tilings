# Odd overlap near either end, without a signature condition

**Proof draft for review.** Fix $k\ge2$ and $0<\epsilon<1$. Let $m$ be odd squarefree with between two and $k$ prime factors, $H=(m-1)/2$ and $G=(\mathbb Z/m)^\times/\{\pm1\}$. Let $A_K$ be the image in $G$ of the units from 1 through $K$, with $0<K<H$.

**Interval theorem.** For all sufficiently large $m$ depending only on $k,\epsilon$, if
$$
                     \min(K,H-K)\le m^{1-\epsilon},
$$
some $s\in G$ has $|A_K\cap s A_K|$ odd. There are no congruence assumptions and some prime factors may stay small.

**Consequence for two primes.** Fix any real $C>1$. Take coprime nonzero integers $P,Q$ with $Q\equiv2\bmod4$, and $U_0=0,U_1=1,U_{n+2}=P U_{n+1}-Q U_n$. Let $p<q$ be odd primes with
$$
              q\le p^C,\qquad q\not\equiv\pm1\bmod p.
$$
Assume at $p$ that either a power of two is $-1$ modulo the odd part of $p-1$ (allow modulus one), or $(p-1)/t_p\ge64$ in the [signature period test](sparse-steps.md#2-the-period-from-a-single-prime). For all sufficiently large $p$ depending only on $C$, **every** index
$$
                 n=2^c p^a q^b,\qquad a,b\ge1,\quad c\ge0
$$
has a prime outside $P^2-4Q$ dividing $U_n$ for the first time and to odd order. This uses the linked Lucas proof drafts. The comparison can be any fixed power and the larger prime needs no sign test. The [short proof for $q<3p$](comparable.md) has no asymptotic threshold.

The key is to choose multipliers small enough to avoid reduction modulo $m$. An overlap then counts ordinary integers up to a moving limit $X/s$. Deleting multiples of each large prime introduces a much slower moving limit. We show that the parity of the first count cannot keep following the others.

![Small multipliers give ordinary counts without wraparound.](power-gap.svg)

## 1. Reduction to counts

Pass to the shorter end. Complementation preserves overlap parity since $|G|$ is even. At the far end multiply the complement by $-2$. We now have the positive integers up to $X$ prime to $B$, where
$$
     (X,B)=(K,m)\quad\text{or}\quad(2(H-K)-1,2m).
$$
Indeed $m-2j$ runs through the positive odd numbers in the second range. For any $s\ge1$ coprime to $B$ with $(s+1)X<m$, the overlap count is exactly
$$
                    \#\{1\le j\le X/s:(j,B)=1\}.                 \tag{1}
$$
For $x,y$ in the list, $sx\equiv\pm y\bmod m$ implies $sx=y$ by size. Conversely every eligible $x\le X/s$ gives a hit. When $X(X+1)<m$ choose $s$ equal to the largest member of the list. Only 1 can give a hit, since any larger member times $s$ would exceed that largest member.

Suppose the conclusion fails along an unbounded sequence of $m$. Then $\sqrt m/2\le X\le 2m^{1-\epsilon}$. Put $N=\lfloor m^{\min(1/4,\epsilon/2)}\rfloor$. All $N\le s\le 2N$ satisfy the size restriction eventually. In particular $X/N\to\infty$ and $X/N\le N^D$ for a fixed $D$. Apply the next lemma with $I=[1,2]$ and $d=1$.

## 2. Counting lemma

Let $N\to\infty$, $X/N\to\infty$, $X/N\le N^D$ for fixed $D$, and let $I$ be a fixed interval of positive length bounded away from zero and infinity in the positive reals. Let $B$ vary over positive squarefree integers with boundedly many prime factors. Fix $d\ge1$ coprime to $B$ and a residue $c\bmod d$. Both parities of
$$
                  \#\{1\le j\le X/s:(j,B)=1,\ j\equiv c\bmod d\}
$$
occur for integers $s$ coprime to $B$ with $s/N\in I$, for all sufficiently large $N$. We may even restrict $s$ to any one fixed residue modulo $d$.

### Reciprocal phases

Write $e(z)=\exp(2\pi i z)$. We give a van der Corput argument. For fixed positive integer $b$ and fixed $s_0$,
$$
 \frac1N\sum_{\substack{s/N\in I\\s\equiv s_0\bmod b}} e(Y/s)=o(1)
 \quad\text{if}\quad |Y|/N\to\infty,\quad |Y|/N\le N^D.       \tag{2}
$$
By conjugation take $Y>0$. Fix an integer $l>D$. Choose a multiple $h$ of $b$ asymptotic to $N(N/Y)^{1/l}$. This tends to infinity and is $o(N)$. For fixed $J$, averaging over shifts $s\mapsto s+jh$ for $1\le j\le J$ changes the normalized sum by $O(Jh/N)=o(1)$.
Expand
$$
 \frac{Y}{s+jh}=\sum_{i=0}^l\frac{(-1)^iY h^i}{s^{i+1}}j^i+o(1)
$$
uniformly since the remainder is $O_{I,J,l}((Y/N)(h/N)^{l+1})$. The coefficient of $j^l$ differs by $o(1)$ from $(-1)^l(s/N)^{-l-1}$.

Let $W_J(\lambda)$ be the maximum absolute mean of $e(F(j))$ over $1\le j\le J$ for polynomials of degree at most $l$ with coefficient at degree $l$ fixed at $\lambda$. The lower coefficients range over a compact torus, so this is continuous. For irrational $\lambda$ we have $W_J(\lambda)\to0$. In degree one use geometric summation. In higher degree average over $L$ consecutive shifts for fixed $L$, with error $O(L/J)$. By Cauchy–Schwarz the squared mean is at most $1/L+o(1)$ since all off-diagonal differences have degree $l-1$ with fixed irrational leading coefficient $l(i-j)\lambda$, and induction is uniform in the lower coefficients. Then let $L\to\infty$.

Thus the limsup in absolute value of (2) is bounded, for each $J$, by the Riemann integral
$$
                b^{-1}\int_I W_J((-1)^l z^{-l-1})\,dz .
$$
The argument is irrational except on a countable set, so bounded convergence proves (2).

### The coprimality filter

Suppose the lemma fails along a subsequence. Fix the number of primes dividing $B$ and pass to a further subsequence on which each ordered prime is constant or tends to infinity. Write $B=b_0 M$ for the fixed part and the product of the growing primes. Restrict $s$ to a single class modulo $b=2db_0$ satisfying the requested congruence modulo $d$ and $s\equiv1\bmod b_0$. Among these $s$ the fraction divisible by a prime of $M$ tends to zero.

Write $f_v(z)=\#\{1\le j\le z:(j,b_0)=1,\ j\equiv v\bmod d\}\bmod2$. This function is $b$-periodic because two complete periods of residues have even count. It takes both values on intervals of positive length since eligible integers exist by the Chinese remainder theorem. Inclusion-exclusion gives the desired parity as
$$
                         \sum_{a\mid M} f_{c/a}(X/(as)),              \tag{3}
$$
with modular division modulo $d$. Label the bounded number of divisors by prime subsets. Pass to another subsequence so each residue $c/a$ is fixed and each $X/(aN)$ tends to a finite limit or to infinity.

When the limit is finite, choose a common open subinterval of $I$ on which all such terms are eventually constant. Indeed for positive finite limit $v$ keep the closure away from the finitely many points where $v/z$ is integral, and a zero limit gives the zero bit. Replace $I$ by this subinterval. For the remaining terms put $z_a=X/(a\cdot b\cdot s)\bmod1$. These include $a=1$. Take the empirical distribution of this vector over the indicated $s$. By compactness pass to a weak limit on the torus.

Each coordinate is uniform in the limit by (2) at every nonzero integer frequency. Moreover the **first coordinate is uniform independently of all the others together**. Indeed for a fixed frequency vector $(h_a)$ with $h_1\ne0$, the phase in (2) has
$$
                Y=\frac Xb\left(h_1+\sum_{a>1}\frac{h_a}a\right)
                    \sim Xh_1/b ,
$$
since each other divisor tends to infinity. A fixed multiplicative constant in the bound is harmless by increasing $D$. Thus the mixed Fourier coefficients vanish whenever $h_1\ne0$. This characterizes the product of uniform measure with the other marginal, by density of trigonometric polynomials. No independence among the other coordinates is asserted.

The bits $f_{c/a}(bz_a)$ have finitely many discontinuities in each coordinate, of limiting measure zero. Their joint probabilities therefore converge. The bit at 1 has both values with positive probability independently of the rest. Each parity in (3) has positive limiting probability. Discarding the negligible fraction of $s$ sharing a prime with $M$ cannot remove either parity, a contradiction.

## 3. The Lucas deduction

Use [the two projections](comparable.md#1-two-consequences-of-a-missing-witness) with $m=pq$. The size comparison $q<3p$ there first identifies the excluded residues as $2p\pm1$ and later shortens the list. Here we exclude those residues directly. Thus if a witness is missing then the folded interval has even overlap with every translate and
$$
              \lfloor K/q\rfloor=0\quad\text{or}\quad(p-1)/2 .
$$
In the first case $K<q$. In the second $H-K\le(q-1)/2$. Now $q\le m^{C/(1+C)}$, so the interval theorem with $\epsilon=1/(1+C)$ leaves only $K=0,H$. The same [final two-prime argument](comparable.md#2-three-multipliers) applies without the size comparison once these exact endpoints are known.

[NoWrap.lean](NoWrap.lean) proves the exact hit list for a general sublist up to $D$ with $sD+X<m$. For (1) take $D=X$. The [finite checks](audit_power_gap.py) test both kinds of lists. Neither establishes a numerical threshold in the asymptotic theorem. Run from the [Lean project](../../lean/) after building the stated import.

~~~sh
lake build FirstPrimes.QuarterObstruction
lake env lean ../lucas-frontier/sieve/NoWrap.lean
~~~

For very large $q$ relative to $p$, the proof can run out of small multipliers. A separate limitation is that we still use the projection at $p$ to place the cutoff near an end. The analytic argument and the cited arithmetic are paper drafts without end-to-end Lean verification. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and checks. No priority claim is made.
