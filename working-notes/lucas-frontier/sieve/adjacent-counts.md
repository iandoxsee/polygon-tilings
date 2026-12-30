# Consecutive crossings with small prime factors

**Proof draft for independent review.** Adopt the [returning-prime hypotheses and odd lists](directed-lists.md). The coefficients are coprime, $Q\equiv2\bmod4$, the roots nonreal, the odd radical is $m=Mq$ with $M\ge5$ and largest prime $q$, and $n$ lies outside $m,2m,4m$. A witness is missing, and $q$ has odd valuation in the cyclotomic factor. Recall
$$
 D=\min(K\bmod M,M-1-(K\bmod M)),\qquad Z=M-2D-2,
 \quad X=m-2K-2,\quad Y=M-2\lfloor K/q\rfloor-2 .
$$

Fix $\varepsilon>0$, a bound on the number of prime factors of $m$ and any $C>\log 2$ (natural logarithms). Assume $X\le m^{1-\varepsilon}$. For sufficiently large $m$ depending only on these parameters,
$$
 \min(Z/M,1-Z/M)>\exp\left(-C\log M/\log\log M\right).
$$

[Previously](directed-lists.md) we had $C=10$ and required every prime factor of $M$ to grow at least as a fixed power of $m$. Now even a factor of three is allowed. Section 4 gives a limitation on extending this method into the interior by testing multiples of a proposed denominator.

**Idea.** Compare two multipliers whose neighbors share the same factors with the modulus. Only the matching of the factors is needed. This restricts the multipliers to a progression, so we compare the two consecutive reciprocal phases directly.

![Two multipliers share factors at both neighbors](adjacent-counts.svg)

## 1. Keep the common divisors

Take two units $u,w$ modulo $m$ with
$$
   (u-1,m)=(w-1,m),\qquad (u+1,m)=(w+1,m),
   \qquad q\nmid u\pm1,\quad M\nmid u\pm1 .
$$
Here both signs are required. Then the sum
$$
   N_m(X,u)+N_M(Y,u)+N_M(Z,u)
$$
has the same parity at $u$ and $w$, where $N_d(L,u)$ counts positive odd units $y\le L$ whose odd representative after multiplication by $u$ modulo sign lies below $y$.

Indeed the [directed comparison](directed-lists.md#1-keep-one-direction) works unchanged with the following checks. At either conductor $d=m,M$, the factors $1-z^{1\pm u}$ have unit ratio to the corresponding factors for $w$ for primitive $z$ of order $d$. The roots in each pair have the same order greater than one, so powering one to obtain the other and conversely gives integral quotients by geometric sums. At the exceptional place the reduction has order $M$ and neither denominator vanishes. In the full upper sign calculation the product over lifts $x\equiv i\bmod M$ for $a=1\pm u,1\pm w$ is still
$$
 \prod_{(x,m)=1,\ x\equiv i\bmod M}(1-z^{ax})=
 \frac{1-v^{ai}}{1-v^{eai}},\qquad v=z^q,\quad e=q\bmod M=\pm1
$$
when $z$ has order $m$ and $i$ is a unit modulo $M$. This uses only $q\nmid a$ to permute the lifts and $M\nmid a$ to divide. The product for the two signs is independent of the multiplier. There are no comparison ties. This justifies the same reciprocity and complementation argument.

## 2. A two-phase estimate

Let $P\to\infty$, $D_0>\log 2$ and
$$
 \exp(D_0\log P/\log\log P)\le T=P^{o(1)}.
$$
Use $s$ in a fixed progression and $aT<s<bT$ for fixed $0<a<b$. We need the following uniform distribution statements modulo one.

* $A/s$ is uniform in the limit if $|A|/T\to\infty$ and $|A|\ll P$. The same holds with $s-1$.
* The normalized exponential sum for $A/s+B/(s-1)$ tends to zero if $\max(|A|,|B|)=P^{1-o(1)}$ and both are $O(P)$.

For the second assertion write $x=s/T$ and
$$
 V=\max(|A+B|/T,|B|/T^2),\qquad
 \frac{A/s+B/(s-1)}{V}=\frac{\alpha}{x}+\frac{\beta}{x(x-1/T)},
 \qquad \max(|\alpha|,|\beta|)=1.
$$
Here $V=P^{1-o(1)}$. For a single phase take $V=|A|/T$, $\alpha=\pm1,\beta=0$. Fixed Fourier frequencies can be absorbed into the coefficients. If $V$ is bounded by a fixed power of $T$, use the [fixed-order reciprocal differencing argument](power-gap.md#reciprocal-phases) on the single phase. Otherwise pass to subsequences with $\log V/\log T\to\infty$.

Choose $1<\lambda<D_0/\log2$, and set $\ell=\lceil\lambda\log V/\log T\rceil$. Then $\ell\to\infty$ and $\ell\le(\lambda/D_0+o(1))\log\log P$. After division by $(-1)^\ell\ell!x^{-\ell-2}$ the $\ell$th derivative of the normalized phase in $x$ is
$$
                 \alpha x+(\ell+1)\beta+O_{a,b}(\ell^2/T).
$$
This follows by differencing the derivatives of the two shifted reciprocals. Outside a set of length $O_{a,b}(1/\ell)$ we have $|\alpha x+(\ell+1)\beta|\ge 1/\ell$. Indeed unless $|\alpha|=1$ the second term dominates. On each remaining interval the derivative has constant sign and magnitude between $\exp(-O(\ell\log\ell))$ and $\exp(O(\ell\log\ell))$.

In the progression parameter apply $\ell-2$ van der Corput differences with shifts through $R=\lfloor T V^{-1/\ell}\rfloor$, discarding shifts below $R V^{-1/\ell^2}$ each time. On each remaining interval keep only the intersection of the translated ranges. By integrating the derivative over the shift box, the final second derivative is comparable up to $\exp(O(\ell\log\ell))=T^{o(1)}$ to $V T^{-\ell}\prod_i h_i$, where $h_i$ are the retained shifts. After multiplication by $T^2$ this lies between $T^{1/\lambda+o(1)}$ and $T^{2/\lambda+o(1)}$. The second derivative estimate saves a fixed power after normalization by $T$ since $2/\lambda<2$. For example the standard estimate with second derivative between $L$ and $HL$ in absolute value is $O(TH\sqrt L+1/\sqrt L)$, and here $H=T^{o(1)}$.

As in [the original estimate](directed-lists.md), the normalized supremum $B_i$ after $i$ retained differences satisfies
$$
 B_i^2\ll R^{-1}+V^{-1/\ell^2}+B_{i+1}
$$
with an implied constant independent of $\ell$. Iterating gives $B_0\ll\exp(-c\log T/(\ell 2^\ell))$ on each of the at most two retained intervals, for some $c>0$. Since $\lambda\log 2/D_0<1$, this tends to zero. The discarded exceptional interval costs $o(1)$, proving both assertions.

## 3. Apply the estimate

Suppose a counterexample sequence exists. The [previous simultaneous bounds](lower-overlap.md#5-simultaneous-separation-of-two-endpoints) with arbitrary small fixed losses imply $X\ge q$, $M\ge m^\varepsilon$, $1\le Y\le X/q$ and $D,Z=M^{1-o(1)}$ eventually. Pass to a subsequence with a fixed product $B$ of bounded prime factors of $M$, all other factors tending to infinity. Use $P=M$ and any $\log2<D_0<C$.

If $Z/M$ violates the claimed bound, put $T=M/Z$. Choose integers $s$ in $(5T/4,7T/4)$ divisible by $B$. Remove choices for which $s,s-1,2s-1$ meet a growing prime of $m$. This costs $o(T)$ terms. Then $u=2s-1$ is admissible in §1, with $(u+1,m)=B$ and $(u-1,m)=1$. Here $B<M$ eventually. The upper count and the count through $Y$ vanish by size. Thus $N_M(Z,2s-1)$ has constant parity. But the [first crossing](directed-lists.md#3-the-two-ends) gives
$$
       N_M(Z,2s-1)=U_M(M/(s-1))-U_M(M/s),
$$
where $U_M$ counts positive odd units through the given real bound. Indeed a hit is $(s-1)y<M<sy$ since $sy<2M$. Ties would require a unit $y\mid M$ and hence $y=1$, impossible here.

If instead $1-Z/M$ violates the bound, put $T=M/(2D+2)$. Use even $s$ in the same interval with $(s,m)=1$, fixing $s\equiv1\bmod B$ and omitting $o(T)$ choices. By the [exact overlap law](lower-overlap.md), the ordinary overlap through $D$ has the same parity as the ordinary overlap through $J$, since the odd list through $X$ has no hits at even $s$. The overlap through $J$ has parity $\varphi(M)/2$ since its complement is the odd list through $Y$ after scaling, also with no hits. Thus the count of positive units through $D/s$ has fixed parity, by $(s+1)D<M$.

In either case use inclusion-exclusion over the growing prime factors, keeping fixed the condition of being prime to $B$ and, for the first case, odd. Each count parity is periodic in the real bound with common period $4B$ and takes both values, since 1 is counted. The main coordinates are $M/(s-1),M/s$ or $D/s$. Every other numerator is $o(M)$ in the first case and $o(D)$ in the second. There are boundedly many coordinates. Pass to limits of their scales divided by $T$. Those with bounded limits become constant as step functions on a smaller fixed subinterval of $s/T$ avoiding their limiting jumps, including the zero-limit case by positivity. The others are individually uniform modulo $4B$ by §2. In a weak subsequential limit the main coordinates are jointly uniform and independent of all remaining coordinates. Indeed every Fourier combination using a main coordinate has a surviving coefficient of size $M^{1-o(1)}$ at one of the two shifts, so §2 gives cancellation. All discontinuities have measure zero. Both parities therefore occur with positive limiting proportions, a contradiction.

## 4. A limitation of testing multiples of the denominator

Let $M=p$ prime. The [directed law](directed-lists.md#1-keep-one-direction) requires $N_p(Z,2s-1)$ constant for small $s\ge2$. For $F(s)=\sum_{1\le y\le Z,\ y\text{ odd}}\lfloor sy/p\rfloor$ this is $F(s)-F(s-1)$, by counting the multiples of $p$ strictly between $(s-1)y$ and $sy$.

Can we test just the first several multiples of a denominator $d$ with $Z/p$ near $r/d$? There is a uniform barrier. **For every** $0<r<d$ and $R\ge2$, there are arbitrarily large pairs of primes $p<q$ with $q\equiv1\bmod p$ and formal cutoffs $K$ meeting $q\le X\le m^{1-\varepsilon_0}$ for an absolute $\varepsilon_0>0$ and $|Z/p-r/d|<2/p$, such that
$$
 N_m(X,a/b)\equiv N_p(Y,a/b)\equiv N_p(Z,a/b)\equiv0\pmod2
 \qquad(1\le a,b\le R,\quad a\ne b).
$$
In particular an arbitrary test budget depending on $d$ alone is insufficient. These are cutoffs for the indicated equations, not realizations by Lucas sequences. They need not pass any larger family of tests.

Let $L=\operatorname{lcm}(1,\ldots,2R)$. Choose any sufficiently large prime $p\equiv1\bmod 4dL^2$ by Dirichlet's theorem. Take the least prime $q\equiv1\bmod 4Lp$. By [Linnik's theorem](adaptive.md) $q\ll(4Lp)^A$ with an absolute $A\ge1$. Take
$$
 Z=r(p-1)/d-1,\quad Y=4L\lfloor\sqrt{p}/(8L)\rfloor-1,\quad X=Yq+Z-Y,\quad K=(m-2-X)/2.
$$
These give the prescribed lists. Indeed $0<Z-Y<2q-2$ is even, so $\lfloor K/q\rfloor=(p-Y-2)/2$, and $X\equiv Z\bmod p$ gives $K\bmod p=(p-Z-2)/2$. This even gives $Y\sim\sqrt p/2$. Since $L$ is fixed and $p$ can be as large as desired, $m\le p^{2A+2}$ and $X/m\le p^{-1/2}$ eventually, so $\varepsilon_0=1/(4A+4)$ suffices.

All three lengths are $-1\bmod 4L$. On the first two short lists [no wrap](directed-lists.md#1-keep-one-direction) gives either zero or a count of positive odd units through the length divided by $b$ after reducing $a/b$. The latter has even parity. More explicitly for length $T=X$ the counts have bounds $X/b,X/(bp),X/(bq),X/(bpq)$. The first and third give even counts since $\lfloor X/q\rfloor=Y$ and $X,Y\equiv-1\bmod4b$. For the second use $X=Z+pY((q-1)/p)$ and $4L\mid(q-1)/p$, so $\lfloor X/p\rfloor$ is divisible by $4b$. The last count is zero. For $T=Y$ there is no deletion.

For the third list choose an odd lift $t$ of $a/b$ modulo $p$. We have
$$
 N_p(Z,a/b)=F((t+1)/2)-F((t-1)/2).
$$
Both arguments have form $s=(h+cp)/v$ with $v=2b$ and $h=a\pm b$. We show $F(s)$ is even. Negate $s$ when necessary to have $0<h\le2R$, since $F(-s)+F(s)=-(Z+1)/2$ is even. The sum of $\lfloor cy/v\rfloor$ on odd $y\le Z$ is even by blocks of length $4v$, pairing positions $2v$ apart. Moving from $cy/v$ to $sy/p$ adds one for each integer $j$ with $1\le j\le h-1$, $cy+j\equiv0\bmod v$, $y>jp/h$. For a given $j$ this counts odd positions in
$$
                  j(p-1)/h<y\le Z
$$
with that congruence. The left endpoint and $Z+1$ are both multiples of $4v$ by construction, so the count is even, including for empty intervals. This proves the barrier.

The [finite checks](audit_adjacent_counts.py) exercise the new gcd condition and the barrier. The analytic and arithmetic arguments remain proof drafts. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematics and verification.

[Lean](AdjacentCounts.lean) checks the numerator identity for combining shifted reciprocal phases and the threshold substitution in §4. Neither the analytic proof nor the arithmetic comparison is formalized here.
