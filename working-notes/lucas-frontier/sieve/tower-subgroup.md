# A power saving for whole towers of prime powers

**Proposed theorem for independent review.** There is an absolute constant $c>0$ with the following property. Fix a coprime nondegenerate Lucas sequence $U_0=0$, $U_1=1$, $U_{j+2}=P U_{j+1}-Q U_j$ with $P^2<4Q$, and an integer $B\ge0$. Among primes $p\le X$, at most
$$
 O_{P,Q,B}(X^{1-c})
$$
have **even one pair** $0\le b\le B$, $a\ge1$ for which $U_{2^b p^a}$ lacks a prime outside $P^2-4Q$ first occurring there to odd valuation. The same conclusion holds for the coprime nondegenerate complex-root Lehmer sequences of the [tower theorem](tower-signs.md), with the constant depending on $A,Q,B$.

The exponent $a$ need not be bounded in terms of $X$. We still allow infinitely many exceptional prime bases. The result addresses one family of indices in [Granville's question, §7](https://arxiv.org/abs/1212.6306). It leaves real roots, products of distinct odd primes and the removal of all exceptional bases for sufficiently large indices outside its scope.

## Why keep the exponent modulo a small period?

The [previous test](tower-signs.md#2-a-test-that-forgets-the-exponent) looked at $p\equiv1,-1\bmod d$ and worked without knowing $a$. Keep just $a$ modulo $d-1$, and every pair of opposite nonzero residues modulo $d$ gives opposite answers. Thus **half the residues fail** for each fixed exponent class.

For example, at $P=1,Q=2$, the test $d=7$ uses $U_7=7$. Knowing $a\bmod6$ lets us test all three pairs $\pm1,\pm2,\pm3$. Many such tests can share an exponent period because a positive proportion of primes in a suitable range have $d-1$ composed of smaller prime powers. The cost of trying every exponent class modulo this shared period is small enough to retain a power saving.

![Opposite residues modulo seven under the test at exponent one.](tower-subgroup.svg)

## 1. Opposite residues

Use the conventions and [quotient reduction](tower-signs.md#1-why-the-quotient-suffices) for $A=(\alpha+\beta)^2$, $Q=\alpha\beta$, $0<A<4Q$, $(A,Q)=1$ and $g=\alpha/\beta$ of infinite order. Write $W_j=(\alpha^j-\beta^j)/(\alpha-\beta)$ at odd $j$ and use denominator $\alpha^2-\beta^2$ at even $j$. For Lucas sequences $A=P^2$. We first take $B=0$. For odd $p\nmid AQ(A-4Q)$, failure at $p^a$ requires
$$
 B_a=W_{p^a}/W_{p^{a-1}}=\sigma y^2,\qquad \sigma\in\{1,-1\}.
$$

Let $d>3$ be a prime with $M=|W_d|\equiv3\bmod4$. Call such $d$ usable. We have $(Q,M)=1$. For any nonzero residue $r\bmod d$ choose a positive odd representative $j$ and put
$$
 F_d(r)=\left(\frac{Q^{-(j-1)/2}W_j}{M}\right),
$$
where the numerator is evaluated modulo $M$ before taking the Jacobi symbol. Then
$$
 F_d(r)\in\{1,-1\},\qquad F_d(-r)=-F_d(r). \tag{1}
$$

Here are the details including coprimality. With $S_j(Z)=1+\cdots+Z^{j-1}$, we have $W_j=\beta^{j-1} S_j(g)$. Work modulo $M$ in the ring of integers of a field containing the roots. The roots are units there and $S_d(g)=0$, $g^d=1$. The normalized numerator $g^{-(j-1)/2} S_j(g)$ has period $2d$, which gives independence of the odd lift. Choosing $1\le j<2d$ gives $S_{2d-j}(g)=-g^{-j} S_j(g)$. Thus negation changes the numerator by a factor of $-1$, whose symbol is $-1$. These congruences descend to rational integers by contraction of $(M)$. At a prime over any $\ell\mid M$, the reduced $g$ has order $d$ or 1. In the former case $S_j(g)$ cannot vanish since $d\nmid j$. In the latter, $S_d(1)=0$ forces $\ell=d$ and $S_j(1)=j$ is a unit. This proves (1).

For $p\ne d$, write $r=p\bmod d$. Multiplying the two nonzero Jacobi symbols in the quotient gives
$$
 \left(\frac{B_a}{M}\right)=
 \left(\frac Q M\right)^{(p-1)/2} F_d(r^a)F_d(r^{a-1}). \tag{2}
$$
The omitted factor $p^{a-1}$ in the exponent of the first symbol is odd. At failure (2) must equal $\sigma$. Fix $\sigma$ and $p\bmod4$ so the first factor is fixed. In the last two factors exactly one of the two arguments changes sign when $r$ is replaced by $-r$. This gives the opposite answer. The two residues are compared with the same class modulo four throughout.

For an even positive integer $L$, fix $a\bmod L$. On the subgroup $r^L=1\bmod d$, the right side of (2) is now determined. This subgroup contains $-1$ and has size $(L,d-1)$. Exactly half its residues are forbidden. In particular if $d-1\mid L$ every nonzero residue is tested.

## 2. What a fixed period already gives

For any fixed even $L$ this proves
$$
 O_{A,Q,L}\!\left(X/(\log X)^{1+\tau(L)/4-o(1)}\right)
$$
exceptions at $B=0$, where $\tau$ counts divisors. Indeed for primes $d>3$ the fraction usable in each fixed reduced progression is $1/2$ by [the sign equidistribution argument](tower-signs.md#3-where-the-usable-primes-come-from). One may refine that progression by the fixed eventual period of the recurrence modulo four. Consequently
$$
 \sum_{\substack{d\le Y\\d\ {\rm usable}}}
 \frac{(L,d-1)}{2d}
 =\left(\frac{\tau(L)}4+o(1)\right)\log\log Y
$$
by expanding $(L,d-1)=\sum_{k\mid L,\ d\equiv1\bmod k}\varphi(k)$ and using partial summation. Discard $p\le\sqrt X$ and forbid zero at every prime $5\le d\le Y=X^{1/(10(L+1))}$ as well. With $\nu_d$ the number of forbidden residues, the full Euler product $\prod_d(1-\nu_d/d)^{-1}$ has exponent $1+\tau(L)/4+o(1)$ on $\log X$. Under its normalized weights the mean log denominator is at most $(1+L/2)(1+o(1))\log Y$, so more than half the mass lies at denominators up to $\sqrt X$. The [large sieve](tower-signs.md#4-counting-entire-exceptional-towers) gives the assertion after summing over $4L$ choices. Thus even fixed periods give any prescribed logarithmic saving.

We will now let $L$ grow. No equidistribution theorem in a growing progression is needed in the rest of the proof.

## 3. Many test primes share one period

Fix a sufficiently small absolute $\delta>0$, with $\delta<1/4$. Put
$$
 Y=(\log X)^{1+\delta},\qquad H=\lfloor Y^{1-2\delta}\rfloor,\qquad L=H!.
$$
Then $\log L\le H\log H=o(\log X)$. We claim that for all sufficiently large $X$ there are $\gg Y/\log Y$ usable primes $Y/2<d\le Y$ with $d-1\mid L$.

There are $(1/4+o(1))Y/\log Y$ usable primes in this interval by §3 of the tower theorem. If $d-1\nmid L$, at least one prime power $q^e\mid d-1$ exceeds $H$, since the largest powers of distinct primes are pairwise coprime. The number of integers lost to powers with $e\ge2$ is at most
$$
 Y\sum_{\substack{e\ge2,\ q\ {\rm prime}\\q^e>H}}q^{-e}
 \le YH^{-1/4}\sum_{e\ge2,\ q\ {\rm prime}}q^{-3e/4}
 =o(Y/\log Y).
$$
For $e=1$ write $d=bq+1$, where $q>H$ and $b\le Y/H$. The following elementary upper sieve is uniform in these $b$,
$$
 \#\{H<q\le Y/b : q,\ bq+1\ {\rm prime}\}
 \ll \frac{b}{\varphi(b)}\frac{Y/b}{(\log Y)^2}. \tag{3}
$$

To verify it, write $T=Y/b\ge H$. At each odd prime $s\le T^{1/10}$ forbid $q\equiv0$ and $bq+1\equiv0$ modulo $s$. Both values being tested exceed the sieve limit. There are $\nu_s=2$ forbidden residues if $s\nmid b$ and one otherwise. The [large-sieve inequality](tower-signs.md#4-counting-entire-exceptional-towers) gives $O(T)$ divided by the sum of $\prod_{s\mid m}\nu_s/(s-\nu_s)$ over squarefree products $m\le\sqrt T$ of these primes. As in §2, the mean log denominator under the full product weights is at most $(1/5+o(1))\log T$. Thus the truncated sum is at least half of
$$
 \prod_s(1-\nu_s/s)^{-1}
 \gg (\log T)^2\prod_{\substack{s\mid b\\s>2,\ s\ {\rm prime}}}\frac{s-2}{s-1}
 \gg (\log T)^2\frac{\varphi(b)}b .
$$
The first inequality uses Mertens' product estimate, and the second uses $(s-2)/(s-1)=(1-1/s)(1-1/(s-1)^2)$ and convergence of the last product. Since $\log T\gg\log Y$ uniformly, this proves (3).

Summing (3) costs $O((\delta+1/\log Y)Y/\log Y)$ with an absolute implied constant. Indeed $\sum_{b\le z}1/\varphi(b)\ll1+\log z$ by expanding $b/\varphi(b)=\sum_{r\mid b}\mu^2(r)/\varphi(r)$ and using $\sum_r\mu^2(r)/(r\varphi(r))<\infty$. Choose $\delta$ small enough for this loss to leave a positive proportion of the usable primes. This proves the claim.

## 4. Spending the shared period

Let $\mathcal D$ be the set from §3, of size $D\gg Y/\log Y$. Discard primes $p\le\sqrt X$ and the fixed primes dividing $A Q(A-4Q)$. For each choice of $p\bmod4,\sigma,a\bmod L$, forbid zero and half the nonzero residues at every $d\in\mathcal D$. The number of forbidden residues is $\nu_d=(d+1)/2$. Each large-sieve weight $\nu_d/(d-\nu_d)$ is at least one.

Set $k=\lfloor(\log X)/(2\log Y)\rfloor$. The product of any $k$ distinct primes from $\mathcal D$ is at most $\sqrt X$. Keeping these terms alone in the large-sieve denominator gives the lower bound
$$
 \binom Dk\ge(D/k)^k
 \ge X^{\delta/(2(1+\delta))+o(1)},
$$
since $D/k\gg(\log X)^\delta$. The numerator is $O(X)$. Summing over the $4L=X^{o(1)}$ choices proves the theorem with any fixed $0<c<\delta/(2(1+\delta))$. Finally apply [the finite transfer](tower-signs.md#5-every-fixed-power-of-two-as-a-multiplier) for each $b\le B$. The choice of $\delta$ is absolute, while the onset of the estimates can depend on each transformed sequence.

## Inputs and status

The prime number theorem in fixed progressions and Vinogradov’s equidistribution theorem enter through the usable-prime count. The sieve input is the classical additive large sieve at reduced fractions with denominator at most $\sqrt T$, as derived for residue exclusions in [the tower note](tower-signs.md#4-counting-entire-exceptional-towers). For background see H. Davenport, *Multiplicative Number Theory*, 3rd edition, revised by H. L. Montgomery, and H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53. The upper bound (3) is included to specify its uniformity and the absolute loss. The [local audit](audit-subgroup.py) checks 15,392 direct quotient symbols by binary powering, including 1,408 nontrivial correction signs, and 19,032 subgroup counts. It also compares three odd lifts of each input, including 41 cases with composite modulus. Run the script with Python 3.10+ and SymPy. The analytic estimates are paper arguments pending independent review. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proofs, checks and exposition. No priority claim is made.
