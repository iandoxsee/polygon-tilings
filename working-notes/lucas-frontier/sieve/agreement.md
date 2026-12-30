# A long progression of equal neighbors

**Update.** The [mixed difference argument](symmetry.md) strengthens the first bound to a full logarithm. The progression and character argument below gives a separate route and explicit exceptional sets.

**Proof draft for independent review.** Consider a coprime nonzero integer pair $P,Q$ with $P^2<4Q$ and nontorsion ratio of the roots. In $U_0=0,U_1=1,U_{i+2}=PU_{i+1}-QU_i$, let $q$ be an odd prime outside $Q(P^2-4Q)$ first dividing at $H=2^c h$ with $h\ge5$ odd. Let $a=\operatorname{rad}(h)$ and let $\delta$ be the codimension of the [sine signatures](period-switch.md) at $q$. A witness first divides the sequence at the specified index, avoids the discriminant and has odd valuation.

**Proposed theorem.** Failure at any $Hq^b$, $b\ge1$, requires

$$ \delta \ \ge\ \tfrac12\log_2 q-O(\log\log q). $$

The constants are absolute. This replaces the [seventh root of a logarithm](split-period.md) by a logarithm. We also obtain a much larger bound for most primes in §4, with the same quantifiers over all sequences, first indices and exponents. There is no matching general upper bound on $\delta$ here. The theorem alone proves neither that failures exist nor that only finitely many exist.

**Idea.** The projection is a sum of long lists of coprimality tests. Moving by one cancels all but four entries. Use a different small prime to make each of the four entries vanish. This forces agreement at neighboring positions on a long progression. If the projection had few distinct multiplicative translates, it would be a function of a character of small order, for which such agreement is impossible.

![Four boundary terms disappear on one common progression.](agreement.svg)

## 1. A progression independent of the length of the lists

By the [return comparison](period-switch.md#2-the-projected-word), $q=sa+\epsilon$, $4\mid s$, $\epsilon=\pm1$. On nonzero residues modulo $q$ we have the even binary function

$$ Y(y)=\sum_{k\in(k_1,k_2)}\ \sum_{v:\ |y+vq|\le k} u(y+\epsilon v),\qquad
 u(z)=[(z,a)=1]. $$

Here both occurrences are counted, $k_1$ is the moving cutoff and $k_2=0,\lfloor hq/6\rfloor$ or $\lfloor hq/3\rfloor$. By [the parity test](period-switch.md#3-one-complete-period) neither constant is possible and $Y+1$ belongs to the $\delta$-dimensional orthogonal complement. For the constant zero use a nonsquare multiplier. For the constant one the arithmetic lower bound on $q$ leaves an entire odd period on which the word has even sum.

In $1\le y\le(q-1)/2$ there are at most three intervals on which both lists of $v$ are fixed. Choose a longest one. For two consecutive positions in it, the difference $Y(y+1)+Y(y)$ is a sum of at most four terms $u(y+v_j)$ because moving by one shifts each consecutive list by $\epsilon$. If $a$ has at least four distinct prime factors, let $D$ be the product of its four smallest. Assign one to each term and impose $y\equiv-v_j$ modulo its assigned prime. This gives a progression of step $D$ and length at least $(q-1)/(6D)-2$ on which $Y(y+1)=Y(y)$.

## 2. Character oscillation on a progression

Let $t$ be the number of distinct dilates of $Y$. Its stabilizer is the kernel of a character $\chi$ of exact order $t$ by cyclicity. Since $Y+1$ belongs to a translation-invariant binary space of dimension $\delta$, we have $t\le2^\delta-1$. Write $f(y)=(-1)^{Y(y)}$ on the nonzero residues, with real mean $m$ and variance $V=1-m^2>0$. Fourier expansion on the quotient gives

$$ f(y)=m+\sum_{j=1}^{t-1}c_j\chi^j(y),\qquad
 \sum_{j=1}^{t-1}|c_j|\le\sqrt{t V}. $$

For any progression of $L\le q$ terms of nonzero step modulo $q$ avoiding $0,-1$, one has

$$ \left|\sum_y f(y)f(y+1)-Lm^2\right|
 \ll (2\sqrt{tV}+tV)\sqrt q\log(2q). $$

Here are details of the standard character estimate used in this step. For $0\le i,j<t$ not both zero and any $b\bmod q$, the mixed Weil bound gives
$$
 \left|\sum_{y\ne0,-1}\chi^i(y)\chi^j(y+1)e^{2\pi i by/q}\right|\le2\sqrt q.
$$
For $b=0$ this is the Jacobi sum estimate. For $b\ne0$ one can use the Riemann hypothesis for curves with rank-one coefficients (Deligne, *La conjecture de Weil II*, Publ. Math. IHÉS 52, 1980). On the line punctured at $0,-1$, take the two Kummer factors and the additive Artin–Schreier factor. They have finite monodromy, are tame at both finite punctures, and have total Swan conductor one at infinity. The additive factor ensures geometric nontriviality. The compactly supported degree-zero and degree-two groups vanish, and the Euler characteristic formula gives dimension two in degree one. The trace formula and the weight bound give the displayed estimate, including triviality of one of the Kummer factors. Completing the progression costs $O(\log(2q))$ since the normalized sum of absolute Fourier coefficients is bounded by the harmonic sum by geometric summation. Expanding the two copies of $f$ proves the inequality.

On the progression of §1 the left side is $LV$. Both signs occur and each has proportion at least $1/t$, so $tV\ge 4(1-1/t)\ge2$. Consequently

$$ L\ll t\sqrt q\log(2q),\qquad
 t\gg\frac{\sqrt q}{D\log(2q)}
 \quad\text{when }q/D\text{ is sufficiently large}. \tag{1} $$

In particular this controls the order of the permutation acting on the orbit of the actual word. Dimension alone can lose this information.

## 3. All primes

If $a$ has fewer than four distinct prime factors, expanding $u$ by inclusion-exclusion gives a constant plus at most $16$ cyclic intervals. Indeed each divisor $d\mid a$ contributes one progression of multiples of $d$ inside each symmetric prefix. Reduction modulo $q$ removes whole cycles up to a constant. The [interval rank theorem](rank-cover.md) gives $\delta+1\gg\sqrt q$, since the translates of $Y$ span at most $\delta+1$ dimensions.

Otherwise we may assume $\delta\le\log_2 q$. By [splitting a period](split-period.md), each prime in $D$ is at most $2500(3\delta+2)^7$. Thus $D\ll(\log q)^{28}$, and (1) implies
$$ 2^\delta\gg \sqrt q/(\log q)^{29}. $$
Taking logarithms proves the proposed bound.

## 4. A single exceptional set independent of the sequence

Put $B=\sqrt{\log X\log\log X}$. Outside at most $O(X\exp(-B/20))$ primes in $[X,2X]$, failure requires

$$ \delta>\exp(B/4). $$

The quantifier is simultaneous over all the return data of the theorem. This bounds the exceptional set for the **implication**. To turn it into a bound on failures themselves one still needs control of the actual deficiencies.

If $a$ has fewer than 40 distinct prime factors, the fixed-interval argument of §3 already suffices, now with at most $2^{40}$ intervals. The implied constant is very poor. Otherwise $D\le a^{1/10}$ by ordering the prime factors. Hence (1) gives $t\ge X^{1/3}$ for large $X$.

Suppose $\delta\le\exp(B/4)$. The integer $t$ divides $q-1$ and also the order of an invertible linear map in dimension $\delta$ over the binary field, namely the action of a generator on the orthogonal complement. By the order formula for the general linear group, every odd prime dividing $t$ divides
$$ M=\prod_{1\le j\le \lfloor\exp(B/4)\rfloor}(2^j-1). $$
There are $O(\exp(B/2))$ distinct prime divisors. If any prime above $Z=\exp B$ dividing $M$ divides $q-1$, the number of such $q$ is $O(X\exp(-B/2))$ by counting multiples up to $2X$.

In all remaining cases $q-1$ has a divisor $d\ge X^{1/3}$ with every prime factor at most $Z$, namely $t$. Count even the composite candidates $q$. For $\lambda=3\log\log X/(10B)$ the count is at most
$$
 2X\sum_{\substack{d\ge X^{1/3}\\p\mid d\Rightarrow p\le Z}}d^{-1}
 \le 2X\exp(-B/10)\prod_{p\le Z}(1-p^{\lambda-1})^{-1}.
$$
Here $p$ always denotes a prime. The logarithm of the product is $O(Z^\lambda\log\log Z)=o(B)$ by Mertens' reciprocal prime sum. This proves the stated bound.

**Power tradeoff.** For every fixed $0<\eta<1/16$, outside an upper relative proportion $O(\eta)$ of primes the necessary bound can instead be taken to be $\delta>X^\eta$. This time take $Z=X^{4\eta}$, with the product defining $M$ running to $X^\eta$. The large-prime exception costs $O(X^{1-2\eta})$. For the remaining primes consider
$$
 W(q)=\sum_{p\le Z}v_p(q-1)\log p.
$$
A divisor as above requires $W(q)\ge(\log X)/3$. The contribution to $\sum_{X\le q\le2X,\ q\ {\rm prime}}W(q)$ from powers $p^j\le\sqrt X$ is
$$
 \ll \frac X{\log X}\sum_{p\le Z}\sum_{j\ge1}\frac{\log p}{\varphi(p^j)}
 \ll \frac{X\log Z}{\log X}
$$
by Brun–Titchmarsh and Mertens' estimate. Higher powers contribute $O(\sqrt X Z\log X)$ by counting all multiples of the first power above $\sqrt X$ for each $p$. Divide by $(\log X)/3$ and use the prime number theorem to obtain the claim with an absolute implied constant. In particular any exponent tending to zero gives a density-one implication by first comparing it with a fixed $\eta$ and then sending $\eta$ to zero.

[Finite checks](audit_agreement.py) cover the progression, orbit and character identities. This is a paper argument, conditional on the linked drafts, without end-to-end Lean certification. No priority claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument and checks.
