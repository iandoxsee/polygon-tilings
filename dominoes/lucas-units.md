# Finiteness of primitive squares with one free prime in real Lucas sequences

**Proposed theorem for independent review.** Take any fixed integers $P,Q$ with $|Q|=1$, $P\ne0$ and $P^2-4Q>0$. Write

$$
U_0=0,\quad U_1=1,\quad U_{n+2}=P U_{n+1}-Q U_n.
$$

Let $\alpha,\beta$ be the two characteristic roots and let $C_m=\Phi_m(\alpha,\beta)$ be the homogeneous cyclotomic factor for $m>2$. For **any fixed finite set of primes $S$**, only effectively finitely many indices $m>2$ supported on $S$ and at most one additional prime have $|C_m|$ a square. All exponents may vary. This includes Fibonacci $(1,-1)$, Pell $(2,-1)$ and the sequence with $(3,1)$.

~~~text
Allowed index      2^a × 3^b × 5^c × p^d   for any prime p
                        |
                only finitely many squares
                        |
             bounds need not be practical
~~~

This concerns the primitive factor, which can be square even when the complete term is not. It complements the [density argument](lucas-density.md). The proof uses trace estimates, an integer differential operator and an effective lower bound for logarithms. Section 4 uses the [paired trace estimate](pell-next.md) for two varying primes. We used Astra extensively. We have not established priority.

For $m>2$ the total degree is even, so simultaneous negation of both roots changes nothing. We may take $P>0$, $\alpha=(P+\sqrt{P^2-4Q})/2$, $\beta=Q/\alpha$. Then $\alpha\ge(1+\sqrt5)/2$ and $C_m>0$ by pairing conjugate primitive roots of unity. Both roots are algebraic units.

## 1. Fixed multiplier, varying prime

Fix an integer $a\ge1$ and consider $m=ap$ with $p>\max(2,a)$ prime. We show that $p$ is effectively bounded if $C_{ap}$ is square. Denote by $B_a=\Phi_a(\alpha,\beta)$ the homogeneous evaluation, **including** $B_1=\alpha-\beta$ and $B_2=\alpha+\beta$. These are nonzero algebraic integers. Let $\zeta$ be a primitive $a$th root, $K=\mathbb Q(i,\alpha,\zeta)$ and $x=(\alpha/\beta)^p$. Using $\Phi_a(X^p)=\Phi_a(X)\Phi_{ap}(X)$ gives

$$
\prod_{j\in(\mathbb Z/a)^\times}(1-\zeta^j/x)
  =\alpha^{-p\varphi(a)} B_a C_{ap}.
$$

At $a=1$ the product consists of $1-1/x$. At a prime of $K$ away from $aB_a$ at most one factor has positive valuation since the primitive roots remain distinct. Under the square assumption each such valuation is therefore even.

Take $w=1-\zeta/x$ and $F=K(\sqrt w)$. Its degree and absolute discriminant are effectively bounded in terms of $a,P,Q$. Indeed locally divide $w$ by a square so its valuation is zero or one. The discriminant of the resulting quadratic order bounds the relative discriminant, which thus divides $(4aB_a)$ in $K$. Use the tower rule, with the trivial extension allowed as well. Adjoining $i$ ensures all embeddings are complex even for $a=1,2$.

At the indicated embedding choose the square root with positive real part. Then $u=1+\sqrt w$ is an algebraic unit as the product with $1-\sqrt w$ is $\zeta/x$. Also

$$
0<|u/2-1|=\frac{1}{2|x||u|}\le \alpha^{-2p}/2 .
$$

We detail why this contradicts effective bounds for sufficiently large $p$, with all implied constants depending only on $a,P,Q$. Use Lemma 3.5 and Proposition 3.10 of [Bérczes, Evertse and Győry](https://arxiv.org/abs/1301.7168), as in the [Pell argument](pell-prime.md#2-explicit-logarithmic-bound).

* Write $s=[F:\mathbb Q]/2-1$. Use $\log|\cdot|$ at one embedding per complex pair, dropping the last coordinate. The unit lattice has determinant $2^{-s}R_F$ by Dirichlet's theorem, with $R_F$ the usual regulator. Lemma 3.5 bounds this determinant above and away from zero effectively, by the discriminant and degree bounds.
* By Minkowski's second theorem there are $s$ independent units $\epsilon_j$ whose product of log-vector sup norms is at most the determinant. Each nonzero log vector has norm bounded away from zero effectively. Indeed the height of a nontorsion unit is bounded below in bounded degree by Lemma 3.9 there, and above by $(s+1)$ times its log-vector norm since the omitted coordinate is minus the sum of the rest. Thus all chosen units have bounded height. Their sublattice index $I$ is at most $s!$ by expanding its determinant.
* Every conjugate of $u$ has magnitude at most $3\alpha^p$, and at least $\alpha^{-2p}/(3\alpha^p)$ by its product with the companion $1-\sqrt w$. Hence $u^I=\xi\prod_j\epsilon_j^{n_j}$ with $\xi$ a root of unity and $|n_j|\ll p$ by Cramer's rule. The zero-rank case uses empty products.
* Apply Proposition 3.10 to $(u/2)^I-1=\xi\,2^{-I}\prod_j\epsilon_j^{n_j}-1$. This is nonzero because $u$ is a unit. All heights, degree and number of factors are bounded, so its logarithmic absolute value is at least $-C\log(2p)$ for an effective constant $C$. But its absolute value is $O(\alpha^{-2p})$ by the displayed estimate and bounded $I$.

This bounds $p$ effectively. No discriminant bound uniform as $a$ varies is needed here.

## 2. Fixed radical and the remaining prime powers

Write $R=\operatorname{rad}(m)$, $v=m/R$, $T=\alpha^v$, $\tau=Q^v$, $z=T^{-2}$. The trace $T^j+\tau^j T^{-j}$ is an integer for every nonnegative $j$. We have $C_m=T^{\varphi(R)}\Phi_R(\tau z)$ by reciprocity.

If $4\mid\varphi(R)$, take $J=\varphi(R)/4$. Expand $\sqrt{C_m}=T^{2J}\sqrt{\Phi_R(\tau z)}$. Truncate through the constant term in $T$ and complete positive powers to traces. Exactly as in [Section 1 of the paired argument](pell-next.md#1-a-pair-of-trace-approximations), the rational trace approximation is at distance at least $4^{-J}$ from any integer. The last coefficient has uniquely lowest 2-adic valuation by the linear coefficient $\pm1$ of the squarefree cyclotomic polynomial. The error is bounded by $2e^{16}(9/10)^{-J-1}T^{-2}$. This proves an effective cutoff for each such fixed $R$.

If $R=2$ and $v\ge4$, $C_m=(\alpha^{v/2}+\beta^{v/2})^2-2$ since $v$ is a power of two. This lies strictly between consecutive squares.

For $R=q$ or $2q$ with $q$ an odd prime we prove the useful **uniform** assertion that $v\ge\max(17,q)$ excludes squares. This also treats the even values of $\varphi(R)$ not divisible by four, since those remaining radicals have one odd prime. Let $h=(q-1)/2$, $H=\lfloor h/2\rfloor$ and $\sigma=\tau$ for $R=q$, $\sigma=-\tau$ for $R=2q$. Then

$$
\sqrt{C_m}=T^h(1-\sigma z^q)^{1/2}(1-\sigma z)^{-1/2},\qquad
(1-\sigma z)^{-1/2}=\sum_{j\ge0} c_j z^j,\qquad
c_j=\sigma^j\binom{2j}{j}/4^j .
$$

Take $D$ to be the sum through $j=H$ in the denominator series times $T^h$, replacing each **positive** power of $T$ by its trace, leaving a constant untouched. Thus $4^H D$ is integral. The discarded series and the included conjugates contribute an error at most $2T^{-1}/(1-T^{-2})$. The numerator contributes at most $2T^{h-2q}$, so $|\sqrt{C_m}-D|<4/T<4^{-H}$ under the stated bounds, using $\log\alpha>0.48$ and $H\le q/4$.

For even $h$ the constant term $c_H$ has strictly lower 2-adic valuation than all preceding coefficients, so $D$ is not integral. For odd $h$ there is no constant and we must exclude **exact** equality. The first-order error is

$$
\sqrt{C_m}-D=(c_{H+1}-\tau c_H)T^{-1}+E,\qquad |E|<4T^{-3}.
$$

Indeed the remaining two tails start at most at $T^{-3}$ in size and $h-2q\le-5$. The coefficient has magnitude at least $|c_H|/(2H+2)\ge1/((2H+1)(2H+2))$, by the ratio of consecutive coefficients and the largest binomial coefficient in row $2H$. This dominates the error after multiplication by $T^{-1}$ since $T^2>4(2H+1)(2H+2)$. Hence equality is impossible. The argument works for either sign of $Q$ and for either radical.

In particular, for $m=q^b$ or $2q^b$ with $b\ge2$ and $q\ge17$, the condition $v\ge q$ holds automatically.

## 3. Assembly

If all primes belong to $S\cup\{2\}$ there are finitely many radicals, handled by Section 2. Otherwise let $p$ be the single outside prime, odd, and write $R=rp$ with $r$ drawn from a fixed finite list of squarefree integers. The cases $r=1,2$ give $p^b$ or $2^c p^b$. For $b\ge2$ these are covered by the uniform estimate of Section 2 or by the fixed-radical cases. When $r=1$ and $b=1$, Section 1 applies.

For **any fixed $r\ge2$** we also need a bound for $v$ independent of $p$ when $b=1$. The following reduction covers this and all other exponents. Write $f=2\varphi(r)$ and in the [earlier uniform argument](pell-support.md#1-the-uniform-estimate) take

$$
T=\alpha^v,\qquad \tau=Q^v,\qquad F(X)=\Phi_r(\tau X^2),\qquad z=T^{-1}.
$$

With these substitutions that proof applies for $\alpha>2$, but Fibonacci has $\alpha<2$. To include it, impose $v\ge10^7 r^8$, set $w=\lfloor v/2\rfloor$ and use **$w$ for the numerical scale parameter** of that argument. Here are the checks needed for the substitution.

* $w\ge10^6r^8$ and $z<2^{-w}$, since $\alpha^2>2$. The square root is $T^{f(p-1)/4}(F(z^p)/F(z))^{1/2}$, and $T^i+\tau^i T^{-i}$ is integral. $F$ is of degree $f$, divides $1-X^{4r}$, and has coefficient $\pm1$ at $X^2$.
* If $fp\le w$, use Section 2. For $r=2$ the radical is $2p$ with $v\ge\max(17,p)$. Otherwise $4\mid\varphi(rp)$ and $J=\varphi(rp)/4=f(p-1)/8<w/8$. The trace error there is less than $4^{-J}$ by $T>2^w$.
* For $fp>w$, [Sections 2–5 of the uniform proof](pell-support.md#2-retaining-a-gap-in-the-error) use only the quoted polynomial properties, trace integrality and the bound on $z$. Use $w$ in every size parameter of those sections, including the choices of $h$ and $A$. The sign $\tau$ still uses the actual exponent $v$. The same integer row gives the contradiction.

Thus only finitely many $v$ remain per $r$. For each of them apply Section 1 with $a=rv$, allowing the finitely many primes $p\le a$ separately. This proves the proposed theorem. For large $r$ a [quadratic cutoff](pell-next.md#6-real-lehmer-ratios-with-unit-product) is also available. The argument does not settle the square question for all indices of any of these sequences.

## 4. A consequence for two varying primes

Consider $m=p^a q^b$ with distinct primes and $a,b\ge1$. There are effectively only finitely many squares $C_m$ in the following ranges:

* $a,b\ge2$, or $\max(a,b)\ge4$ for all the sequences of this note.
* $a+b\ge4$ whenever $|P|\ge2$.

Indeed we may restrict to $p,q\ge10001$, since fixing either smaller prime leaves the case of Sections 1–3. If $a,b\ge2$ then $v\ge pq$ and $4\mid\varphi(pq)$. In Section 2, $J<pq/4$ and $2v\log\alpha>0.96pq$, so the trace error is below $4^{-J}$. If $b\ge4$ then $v\ge q^3\ge2(q-1)^2$, which suffices for the [paired trace bound](pell-next.md#6-real-lehmer-ratios-with-unit-product) at $r=q$ even for Fibonacci. If $|P|\ge2$ then $\alpha\ge1+\sqrt2$ under our discriminant and sign assumptions. Now $b\ge3$ already suffices because $v\ge(q-1)^2$. Exchange the primes for the other ordering.

## Reproduction

Run `python3 dominoes/lucas-units-test.py` with assertions enabled. The [checker](lucas-units-test.py) generates integer terms and trace values independently. It compares $C_m$ with both ends of the rational interval around the trace approximation for 329 examples with seven parameter pairs. This checks the formulas in Section 2. It does not check the logarithmic or differential-operator proofs.
