# One tested prime among a growing number of index primes

**Proof draft for independent review.** Let $P,Q$ be nonzero coprime integers with $Q\equiv2\bmod4$, and put $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. A witness is a prime outside $P^2-4Q$ first dividing $U$ at the indicated positive index and occurring there to odd valuation.

Fix $0<\epsilon<1$. Let $m$ be odd squarefree with $k=\omega(m)\ge2$ and
$$
              2^k\le\frac{\log m}{(\log\log m)^3}.
$$
Choose **any** prime $v\mid m$ with $v\ge m^\epsilon$. Put $M=m/v$, $L=2^{k-1}$ and $B=(4L)^L$. Assume the following two tests.

1. Some power of two is $-1$ modulo the odd part of $v-1$, allowing modulus one, or $(v-1)/t_v\ge 2L4^L$ for the [signature period](sparse-steps.md#2-the-period-from-a-single-prime).
2. Either the residues $\pm d,\pm2d$ for $d\mid M$ are all distinct modulo $v$, **or** for every $u\mid M$ with $u>1$ we have
$$
           ju\not\equiv\pm2\bmod v \qquad (1\le j\le2B). \tag{1}
$$

**Claim.** For $m$ sufficiently large depending only on $\epsilon$, every index $2^c N$ with $c\ge0$ and odd $N$ of radical $m$ has a witness. Equivalently $m$ and $2m$ work for every stride supported on their respective primes by [sampling](index-reduction.md). No order test at the largest prime is needed if another prime qualifies.

The main idea is to use only the interval with step $M$. Its length is essentially $K/M$ for a cutoff $K$ on the full radical. Even a weak bound on this one length pushes the full prefix close enough to an endpoint that ordinary integer counts suffice. Condition (1) permits coincidences among other steps. For example, if $M=3q$ and $q\equiv3\bmod v$, steps 3 and $q$ coincide. The only divisor residues to test in (1) are 3 and 9. For $v>18B+2$ they pass automatically.

![The single divisor under test and the two endpoint regions](growing-overlap.svg)

## 1. One denominator

Use the real-root, ordinary squarefree and stride-two results as in [the even-conductor proof](full-quarter.md#1-what-is-visible-at-conductor-four). Assume failure in a remaining complex case. If $v$ is not the largest prime $q$, either residue test gives $q\not\equiv\pm1\bmod v$, ruling out the only possible old prime of odd valuation by the [order argument](separated-signs.md#1-just-one-possible-old-prime). If $v$ is largest use the usual projection at $v$, including the old valuation bit.

Here are the precise inputs from the earlier drafts. On the units modulo $m$ up to sign, signs of the norm to conductor $m$ agree up to complement and common rescaling with the prefix through some $0\le K\le H=(m-1)/2$, by [the folding argument](separated-signs.md#2-a-short-sum-of-interval-indicators). Projecting to opposite pairs at $v$ gives the word
$$
 F(x)=\sum_{\substack{|j|\le K\\j\equiv x\bmod v}}[(j,M)=1]\pmod2 .
$$
Under test 1 this word is constant by [the quadratic extension](sign-extension.md#3-how-the-two-signs-are-recovered) or [the conductor-four argument](full-quarter.md#1-what-is-visible-at-conductor-four), respectively for $c\le1$ or $c\ge2$. The alternate period proof uses [sparse differences](sparse-steps.md#4-varying-the-number-of-differences) with $B_0=1$. As in [the smaller-prime projection](cubic-collision.md#1-two-projections-and-a-common-cutoff), the reason to choose the largest prime in these comparisons was to fix a possible odd old valuation under conjugation. With none, every prime coordinate is available. None of the constancy arguments requires $v>M$.

The lower sine test identifies the constant with the old valuation bit, which must be zero. Indeed if the largest prime returns, it forces $v\ge 4M-1$ as in [the return congruence](return-turn.md#2-how-the-return-forces-a-symmetry) and [the even case](full-quarter.md#1-what-is-visible-at-conductor-four). A range of at least $M$ consecutive nonzero residues then has fixed bounds on $i$ in $|x+iv|\le K$. Each fixed $i$ contributes an even $\varphi(M)$ ones over $M$ such positions, precluding constant one. We obtain a signed square and, by [pairing the norm with every conjugate](comparable.md#1-two-consequences-of-a-missing-witness), even overlap of the full prefix with every translate.

If the first residue option holds, [individual separation](endpoint-descent.md#2-why-the-intervals-separate) gives $\lfloor K/M\rfloor\in\{0,(v-1)/2\}$. Indeed $B=m^{o(1)}<v$ by the size bound on $k$. This already gives $\min(K,H-K)<M$. We now prove the slightly weaker bound
$$
              \min(K,H-K)\le (B+1)M \tag{2}
$$
under (1), without separating the other steps.

Set $A_d=d$, $U_d=d(2\lfloor K/d\rfloor+1)$ for $d\mid M$. Include zero in $F$ by the same formula, giving zero since $M>1$. By inclusion-exclusion and a geometric sum against $X^{2x}$, for every nonidentity $v$th root in the algebraic closure of the binary field,
$$
       \sum_{d\mid M}\frac{X^{U_d}+X^{-U_d}}{X^{A_d}+X^{-A_d}}=0. \tag{3}
$$

Lift as in [the rotation proof](small-rotation.md#2-separating-the-rotations). Treat all $2L$ exponents as distinct formal basis vectors, even at coincidences. Clear denominators. The resulting polynomial vanishes at 1 too, so each exponent modulo $v$ occurs evenly by separability. Pair equal evaluated exponents and quotient the rational space by the span of their difference rows. Each row has Euclidean length at most $2\sqrt L$, so every minor has absolute value at most $B$. In particular a nonzero pivot minor stays nonzero modulo $v$. Row reduction therefore shows that evaluation modulo $v$ still factors through the image lattice of integral vectors, which is free abelian. Equation (3) holds in the fraction field of its Laurent ring because the paired exponents now agree formally. All $A_d$ stay nonzero.

We also need a quantitative consequence. If two basis images are nonzero and proportional, their ratio in lowest terms has numerator and denominator at most $B$ in absolute value. Indeed take a free coordinate nonzero on these images after row reduction. Each entry there is a minor divided by the common pivot determinant, by Cramer's rule, including the entries $0,1$ of free basis vectors.

Choose a primitive generator of the line through $A_M$, of coordinate $z$, so $A_M$ has positive length $b$. Look at a primitive root of order the odd part of $b$. The denominator has vanishing order $2^{1+\nu_2(b)}$. Unless $U_M$ is an integral multiple of $A_M$, the numerator cancels at most half that order. Indeed an off-line numerator does not vanish identically there. For an on-line exponent $a\ne0$ vanishing requires the odd part of $b$ to divide $a$, and its vanishing order is $2^{1+\nu_2(a)}$. The zero numerator is already an integral multiple case.

A pole of the remaining order would require another denominator on the same line, of absolute length $b'$ divisible by the odd part of $b$ and with $2^{1+\nu_2(b')}\ge2^{\nu_2(b)}$. Thus $b\mid 2b'$. Writing $j=2b'/b$ gives $1\le j\le2B$ by the minor bound. Evaluation gives $2d=\pm jM\bmod v$, contrary to (1) for $u=M/d$. So $U_M=a A_M$ for an integer $|a|\le B$. Reducing modulo $v$ gives
$$
             2\lfloor K/M\rfloor+1\equiv a\bmod v .
$$
The left side lies between 1 and $v$, proving (2).

## 2. Short prefixes with many primes

We extend [the short-prefix theorem](power-gap.md) to $2^k\le\log m/\log\log m$. For each fixed $\eta>0$ and sufficiently large such $m$, a prefix with $0<K<H$ and $\min(K,H-K)\le m^{1-\eta}$ has odd overlap with some translate.

As in [the no-wrap reduction](power-gap.md#1-reduction-to-counts), pass to the shorter side and put $(X,b)=(K,m)$ or $(2(H-K)-1,2m)$. For $s$ prime to $b$ and $(s+1)X<m$ the overlap is
$$
                \#\{1\le j\le X/s:(j,b)=1\}. \tag{4}
$$
If $X(X+1)<m$ use the largest member of the list for $s$ and obtain exactly one hit. Otherwise $X\ge\sqrt m/2$. Put $N=\lfloor m^{\min(1/4,\eta/2)}\rfloor$. Throughout $N\le s\le2N$ the size condition holds eventually, and $X/N\gg m^{1/4}$.

We compare the sign of (4), namely
$$
             \Psi(s)=\prod_{d\mid b}(-1)^{\lfloor X/(ds)\rfloor},
$$
with its continuous average on the same interval. The product follows by inclusion-exclusion modulo two. Put $W=\tau(b)\le2\log m/\log\log m$.

### Reciprocal sums with a power saving

Write $e(x)=\exp(2\pi i x)$. For every fixed $A>1$ there exists $\delta>0$ such that for $a\le N^{1/8}$ a positive integer and $|Y|/N\le N^A$,
$$
 \frac aN\sum_{N\le aj\le2N} e(Y/(aj))-
 \frac1N\int_N^{2N}e(Y/t)\,dt=O_A(N^{-\delta}). \tag{5}
$$
For $|Y|/N\le N^{1/2}$ ordinary Riemann comparison costs $O(aN^{-1/2})$ by total variation. Otherwise the integral is $O(N^{-1/2})$ by integration by parts. We include details of the discrete estimate for uniformity.

Put $Z=N/a$. On a subinterval of $[Z,2Z]$ consider a phase with monotone derivative of order $r$ of absolute size comparable to $U/Z^r$, with $Z^\theta\le U\le Z^{r-\theta}$ and fixed $0<\theta\le1/3$. The sum divided by $Z$ is $O(Z^{-\delta'})$ for some $\delta'>0$ depending on $r,\theta$ and the comparison constants. For $r=1$ use the first derivative test. Indeed successive phase increments are monotone, have absolute size between a constant times $Z^{\theta-1}$ and $O(Z^{-\theta})$, and summation by parts against the inverse of $e(\text{increment})-1$ costs $O(Z^{1-\theta})$.

For $r\ge2$ take
$$
 R=\lfloor\min(Z^{1-\theta/4}, Z^{r-\theta/2}/U)\rfloor .
$$
Average the sum over $R$ shifts, extending by zero outside the interval. Cauchy–Schwarz and expansion bound the squared normalized sum by a constant times $1/R$ plus the average absolute normalized correlation at shifts $1\le h\le R$. Here $R\gg Z^{\theta/2}$, and shifts $h<RZ^{-\theta/4}$ cost $O(Z^{-\theta/4})$. For the others the difference phase has monotone derivative of order $r-1$ with size comparable to $(Uh/Z)/Z^{r-1}$ by integration of the original derivative. The new parameter $Uh/Z$ lies between $Z^{\theta/4}$ and $Z^{r-1-\theta/4}$ for large $Z$. Induction finishes. Apply this with phase $Y/(aj)$, $U=|Y|/N$, $\theta=1/3$ and any fixed integer $r>8A/7+1$. This proves (5).

### Replacing the parity function

Take $R=\lceil(\log m)^8\rceil$. Approximate the period-two square wave $f(y)=(-1)^{\lfloor y\rfloor}$ by its Fejér mean of order $R^2$, a trigonometric polynomial of absolute value at most one and coefficient absolute sum $O(\log R)$ since the nonconstant coefficients of $f$ are $O(1/|j|)$. Outside $\|y\|\le1/(2R)$ the error is $O(1/R)$ by the kernel tail. Here $\|y\|$ is distance to an integer. Explicitly the period-one kernel
$$
       F_T(x)=T^{-1}\left|\sum_{j=0}^{T-1}e(jx)\right|^2
$$
has integral one and is at most $1/(4T\|x\|^2)$ away from integers. Use $F_{R^2}(y/2)$ for the period-two convolution. On the exceptional strip use the majorant $O(F_R(y)/R)$ for its indicator, by the sine formula.

Omit factors with $X/(Nd)<1$, which equal one throughout. For every other factor the continuous proportion of $s$ with $\|X/(ds)\|\le1/(2R)$ is $O(1/R)$ by substitution, since $X/(Nd)\ge1$. The discrete normalized count on $s=aj$ is also $O(1/R+N^{-\delta})$ by (5) on the majorant, whose coefficient absolute sum is bounded. Indeed its continuous mean has the same $O(1/R)$ bound by substitution and periodicity. Thus replacing all factors costs $O(W/R+WN^{-\delta})$ in either average by telescoping.

The product of the approximants has coefficient absolute sum at most $(C\log R)^W=m^{o(1)}$. Every resulting frequency in (5) has $|Y|\le WR^2 X$, bounded by a fixed power of $N$ depending only on $\eta$. Even nearly cancelling frequencies cause no difficulty because (5) compares the two averages directly. Applying it termwise therefore proves
$$
 \frac aN\sum_{N\le aj\le2N}\Psi(aj)
   =\frac1N\int_N^{2N}\Psi(t)\,dt + O(W/R+m^{-\delta''})
$$
for some fixed $\delta''>0$.

### Both parities occur

Between successive integer positions of $y=X/t$ the sign changes across each integer coprime to $b$. In $[X/(2N),X/N]$ there are $\gg (X/N)/W$ such integers by inclusion-exclusion with error $O(W)$ and $\varphi(b)/b\ge1/W$. Every such interior jump has adjacent intervals of length one with opposite signs, ignoring the two ends. Each such interval is counted at most twice. Substitution back to $t$ gives continuous proportions $\gg1/W$ for both signs.

Finally impose $(s,b)=1$ by inclusion-exclusion over $a\mid b$. Divisors $a>N^{1/8}$ contribute $O(W N^{-1/8})$ in the sum normalized by $N$, counting both the integral coefficient and the discrete terms. For the others apply the preceding comparison to $(1\pm\Psi)/2$ with weight $\mu(a)/a$. The main terms are at least a constant times $1/W^2$, while $O(W^2/R)+m^{-\delta''/2}$ is smaller. Thus both signs occur. This proves the overlap assertion.

## 3. Returning to the sampled sequence

Apply §2 with $\eta=\epsilon/2$, since $(B+1)M\le m^{1-\epsilon/2}$ eventually. Even overlaps force $K=0,H$. Now use [the endpoint conclusion](separated-signs.md#3-why-these-two-cutoffs-suffice). Its inverse-slope bound is uniform here. If every odd prime repeats use [square exclusion](squareful.md). Otherwise for the product $S$ of the singletons and largest singleton $w$ the [reflection bounds](reflection-bound.md) give $m\le S^3$ and
$$
 \sqrt w\le256\cdot3^k(3+2\log w)^{2^{k+1}} .
$$
These imply $\log m=O(k 2^k\log\log m)=o(\log m)$, impossible. Thus no dominant prime or dominant singleton is needed in this range.

The [finite checks](audit_growing_overlap.py) compare 3,105 no-wrap counts directly and verify the illustration. The illustrated pair tests only the residue criterion and bound (2). It does not meet the asymptotic prime-count hypothesis. They do not determine an effective threshold. The proof depends on the linked arithmetic arguments and has no end-to-end Lean verification. No priority claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks.
