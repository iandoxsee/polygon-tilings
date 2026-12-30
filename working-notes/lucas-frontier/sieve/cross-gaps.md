# An overlap triangle for the returning prime

**Proof draft for independent review.** Assume the [returning-prime hypotheses](lower-overlap.md) with odd radical $m=Mq$, $M\ge5$, $E=1$. Fix a bound for the number of prime factors of $m$ and fix $\varepsilon>0$. For all sufficiently large $m$ a missing witness requires

$$
                         K>m^{1-\varepsilon}.
$$

With no bound on the number of primes, §4 instead gives $K>m^{2/3-\varepsilon}$. This removes the simultaneous restriction on the smaller cutoff $D$ at the **zero end**. The analogous half-end problem stays open. The argument allows arbitrary exponents under the linked hypotheses.

The idea is to compare **three** overlaps. On the large circle two count the same list. On the small circle, terms cancel in pairs because each numerator can be replaced by another one up to sign modulo its denominator.

![Three overlap counts with multipliers s/t, 2/t and 2/s](cross-gaps.svg)

## 1. Replace squares by mixed terms

Keep $D=\min(K\bmod M,M-1-(K\bmod M))$ and $J=\lfloor K/q\rfloor$. Let $F_T$ be the prefix through $T$ on the units modulo sign at $M$. For units $a,b$ define
$$
 B_b(a)=\#\{1\le y\le J:(y,M)=1,\quad |a y/b|_M\le D\}\pmod2,
$$
where division takes place modulo $M$. If $a,b$ are also units modulo $q$ and $a\not\equiv\pm b\bmod M$, then
$$
                      A_m(K,a/b)=B_b(a)+B_a(b).                 \tag{1}
$$
Indeed the projection of the large prefix to $M$ is $Y=F_D+F_J$ by removing multiples of $q\equiv\pm1\bmod M$. Its self-overlap vanishes away from the identity by [the projection law](inertia-overlap.md#5-a-test-at-the-smaller-primes-alone). Expanding gives the mixed terms plus $A_M(D,a/b)+A_M(J,a/b)$, which equals the left side by [the exact overlap formula](lower-overlap.md).

## 2. A triangle of multipliers

Let $t\ge5$ be odd, $s=t+2$, both coprime to $m$. Write $\|x\|$ for distance to the nearest integer. Assume
$$
 2s<M,\qquad 2sK<m,\qquad
 \|bD/M\|>sJ/M\quad (b=2,t,s).                                 \tag{2}
$$
Then
$$
 A_m(K,s/t)+A_m(K,2/t)+A_m(K,2/s)=0.                           \tag{3}
$$
To see this, for any ordered pair of distinct vertices $a,b$ from $\{2,t,s\}$ write $a y+kM$ for a multiple of $b$. Its quotient by $b$ lands in the prefix precisely if
$$
                        |k+a y/M|_b\le bD/M ,
$$
where distance to $b\mathbb Z$ also makes sense on the reals. Since $a y/M\le sJ/M$ and $|k|_b$ is integral, (2) makes this equivalent to $|k|_b\le bD/M$. Thus the answer at each $y$ depends only on $a$ modulo $b$ up to sign, by $k\equiv-a y/M\bmod b$ with modular division. At each vertex $b$ the other two vertices agree up to sign modulo $b$. The six terms in (1) therefore cancel in pairs.

But the same overlaps upstairs have no wrap. The congruence $a x\equiv\pm b y\bmod m$ with $1\le x,y\le K$ requires $a x=b y$. Since the vertices are pairwise coprime, each overlap counts the positive integers through $K/\max(a,b)$ coprime to $m$. Two counts in (3) cancel, leaving
$$
                   \#\{1\le j\le K/t:(j,m)=1\}=0\pmod2.        \tag{4}
$$

## 3. Avoid the resonances

Suppose there are counterexamples along an unbounded sequence. We may take $0<\varepsilon<1/4$ by weakening the counterexample. For large $m$ we have $0<K<(m-1)/2$ since a constant prefix cannot satisfy the inertia law with $E=1$. By [the two endpoint estimates](lower-overlap.md#4-a-uniform-consequence-at-both-ends), §§4–5 there, first with exponent loss $\varepsilon/2$ and then with $\eta=\varepsilon/2$,
$$
 q\le K\le m^{1-\varepsilon},\qquad
 \min(D,(M-1)/2-D)>M m^{-\varepsilon/2}.
$$
In particular $M\ge m^\varepsilon$, while $J/M\le m^{-\varepsilon}$. Take $N=\lfloor m^{\varepsilon/4}\rfloor$, and $N\le t\le 2N$. All size conditions in (2) and the distance condition for $b=2$ now hold.

Pass to a subsequence with $\alpha=D/M$ tending to $\alpha_0\in[0,1/2]$, and fix the bounded primes of $m$ as in [the coprimality filter](power-gap.md#the-coprimality-filter). Restrict $t$ to $-1$ modulo a fixed multiple of two, all these bounded primes and, if $\alpha_0$ is rational, its denominator. Thus both $t$ and $s$ avoid the bounded primes, and all but $o(N)$ choices also avoid the growing primes.

For irrational $\alpha_0$ the fractions $t\alpha$ and $s\alpha$ are individually equidistributed modulo one on this progression, by geometric summation at every fixed nonzero frequency. This still holds for rational $\alpha_0$ if $N|\alpha-\alpha_0|\to\infty$, since at any resonant frequency the normalized sum is $O(1/(N|\alpha-\alpha_0|))$. Hence the remaining distance conditions discard only $o(N)$ choices. Otherwise pass to a subsequence with $N(\alpha-\alpha_0)\to L$ finite. Writing $z=t/N$, the two phases tend uniformly modulo one to $-\alpha_0+Lz$ and $\alpha_0+Lz$. Restrict to a fixed open subinterval of $(1,2)$ away from their finitely many integral values, unless $\alpha_0=L=0$. In that last case $s\alpha=o(1)$ and $t\alpha>sJ/M$ by the lower bound for $D$, so both distances still suffice.

Finally $K/N\to\infty$ since $K\ge q>\sqrt m$ and $K/N$ is bounded by a fixed power of $N$. The [reciprocal-phase counting proof](power-gap.md#the-coprimality-filter) realizes both parities in (4) with positive limiting proportions on the chosen subinterval and fixed progression, passing to a further subsequence as there. In detail the fixed progression replaces the one used there for sampling $t$, and geometric restrictions have removed only $o(N)$ points from it. The periodic count through $K/t$ for the bounded primes takes both values and is independent in the limit of the inclusion-exclusion terms with growing denominators. This contradicts (4).

The proof used small $J$ essentially. Near the half, the short list becomes an odd list, for which the divisibility by two in the triangle changes the counting argument. No conclusion for general central cutoffs follows.

Run `python3 audit_cross_gaps.py` for direct tests of the triangle cancellations and the no-wrap counts. The tests do not verify the asymptotic argument. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and verification.

## 4. Allowing unboundedly many primes

For arbitrary support size we get $K>m^{2/3-\varepsilon}$ uniformly for large $m$. Suppose otherwise, taking $0<\varepsilon<1/12$. By [the earlier estimate](lower-overlap.md#4-a-uniform-consequence-at-both-ends) we may take $K\ge q>\sqrt m$, hence $M\ge m^{1/3+\varepsilon}$. Take $N=\lfloor\sqrt K m^{\varepsilon/4}\rfloor$. Thus $N/M$, $N/q$ and $\rho=3NK/m$ are all polynomially small. For $N\le t\le2N$ all size conditions hold.

On this range at least $N m^{-o(1)}$ choices have odd count in (4), $t$ odd and $t,t+2$ units, even prescribing $t\equiv-1\bmod b$ for any $b=m^{o(1)}$. Indeed take units $j$ in $[0.6K/N,0.8K/N]$. There are $(K/N)m^{-o(1)}$ by inclusion-exclusion. Each gives two adjacent intervals on which $\lfloor K/t\rfloor$ equals $j$ and $j-1$. One has odd count and both have length comparable to $N^2/K$. Each interval is used at most twice. On the chosen progression (include two in the modulus), every remaining prime $p\mid m$ forbids two residues, so inclusion-exclusion gives density factor $\prod(1-2/p)\ge3^{-\omega(m)}$ and error at most $3^{\omega(m)}$, subpolynomial since $m\ge\omega(m)!$.

If $D\le2J$, (1) at $a=t,b=1$ has no wrap downstairs. Its two terms count units through $\min(J,D/t)$ and $\min(D,J/t)$. Take both adjacent intervals just constructed. At most $O(J+1)=o((K/N)m^{-o(1)})$ pairs meet a change of either lower count, since $J\le K/q$ and $N/q$ is polynomially small. This contradicts the change upstairs.

Otherwise the condition at vertex 2 can be dropped except for $O(J)$ integers $t$. Indeed for each $y\le J$ the bit $[|ty/2|_M\le D]$ on odd $t$ changes at most once, since $ty<M$ and the representative has magnitude $ty/2$ or $(M-ty)/2$ according to the parity of $y$. Hence $B_2(t)=B_2(t+2)$ outside this exceptional set, negligible since $J/N\le K/(qN)\le N/q$.

It remains to avoid the two bad events $\|t\alpha\|\le\rho$ and $\|(t+2)\alpha\|\le\rho$ for $\alpha=D/M$, with the following refinement near zero. If no polynomial saving holds in the number of bad integers, pass to a subsequence with $N m^{-o(1)}$ bad. Two nearby bad arguments then yield $\alpha=a/b+\delta$ in lowest terms with $b=m^{o(1)}$ and $|\delta|\le2\rho$. If $N|\delta|\ge1/(10b)$, count separately in each residue class modulo $b$. There are $O(1+N|\delta|)$ relevant integers to approach per class, each costing $O(1+\rho/(b|\delta|))$ points. The total is $O(b(1+N|\delta|)(1+\rho/(b|\delta|)))$, polynomially smaller than $N$, impossible.

Thus $N|\delta|<1/(10b)$. For $b>1$ use the progression $t\equiv-1\bmod b$, so both arguments stay at least $1/(2b)$ from integers. For $b=1$ necessarily $a=0$ and both distances exceed $sJ/M$ since $D>2J$ and $s=t+2$. This suffices for (3) and contradicts the many odd counts in every case.

[TriangleLock.lean](TriangleLock.lean) verifies the expansion of the mixed terms, the stability inequality after scaling by M, and the cancellation of the three parities. It does not prove the estimates used to find a suitable multiplier.
