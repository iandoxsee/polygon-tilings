# Opposite signs help the second approximation

**Proof draft for independent review.** Fix coprime integers $P,Q$ with $P^2>4Q>0$. Write $U_0=0,\ U_1=1,\ U_{k+2}=P U_{k+1}-Q U_k$. A witness is a prime outside $\Delta=P^2-4Q$ first dividing the sequence at the indicated positive index and occurring there to odd order.

**Prime-power coefficients.** Suppose $Q$ is a prime power at least 64. Every sufficiently large odd squareful index $n$ has a witness, with the possible exception of powers of a single prime $p\equiv3\bmod4$. Squareful means every prime of $n$ occurs at least twice. This includes all sufficiently large $p^2$ for $p\equiv1\bmod4$ and odd squareful products with at least two primes. The threshold may depend on the sequence.

The proof below treats nonsquare $Q$ when $PQ$ is even. For square $Q$ and $PQ$ even, use [three positive roots](three-roots.md). For $PQ$ odd use [the existing theorem](../../lean/proof.md). Together these also cover all sufficiently large odd indices with $s\ge\varphi(m)$ and $4\mid\varphi(m)$ in the notation of §1. For example $n=p^3r$ works for any distinct odd primes $p>r$ once $n$ is large enough, since $s=p^2>(p-1)(r-1)$.

The possible exception can also be removed in any of the following cases, taking $P>0$ by alternating signs.

* Both coefficients are odd, by the [existing project theorem](../../lean/proof.md).
* $Q$ odd, $P$ even and $Q\equiv1\bmod4$.
* $Q$ odd, $P$ even and $(2P/q)=-1$ at its unique prime $q$.
* $Q$ a power of two and $P\not\equiv1\bmod8$.

For example take $P=126,Q=127$. The dominant root is close to 127, so the ordinary and 127-adic weights are nearly equal. This makes the [direct reciprocal estimate](reciprocal.md) inconclusive. But $(2P/127)=-1$, and this note covers **every sufficiently large odd squareful index** of this sequence.

![Near cancellation in the original equation gives a surviving finite weight after taking square roots of both characteristic roots.](opposite.svg)

**Idea.** The direct estimate fails when the signs at infinity and the coefficient prime disagree and the two places have nearly equal weights. Factor the same cyclotomic value using square roots of the characteristic roots. The disagreement forces a negative relative norm. Consequently the two real signs in this new equation cancel each other exactly. The prime responsible for the first disagreement cannot split in the new quadratic extension. Its contribution now has no competitor.

## 1. A more general coefficient test

Assume $P>0$ and $PQ$ even. Let $q^a$ be the full power of a prime in $Q$ with $a$ odd. Write
$$
 f=\log_2(q^a),\qquad g=\log_2(Q/q^a),\qquad F=f+g.
$$
Assume either $f\ge6,\ g=0$ or $f\ge16,\ 0\le g\le f/4$. Write $Q_0$ for the product of the primes occurring to odd exponent in $Q$. Use the following finite condition.

> Among positive divisors $d$ of $Q_0$, the only ones with $(d/\ell)=1$ at every odd prime $\ell\mid\Delta$ are $1,Q_0$.

Both always pass since $Q\equiv(P/2)^2$ there. The condition is automatic for $Q=q^a t^2$ with $q\nmid t$. In general it is a binary linear test on the primes of $Q_0$.

We prove the witness statement whenever $n$ is sufficiently large and odd, with
$$
 m=\operatorname{rad}(n),\qquad s=n/m\ge\varphi(m),\qquad 4\mid\varphi(m).
$$
Every odd squareful $n>1$ meets these conditions unless it is a power of one prime congruent to three modulo four.

## 2. What the approximation needs

Use the [two-ended Padé argument](reciprocal.md#1-align-the-signs) for $\Phi_m$ of degree $2h=\varphi(m)$ as $m\to\infty$. If $\Phi_m(x)=z^2$ in a number field, at each small place compare $z$ with the series $\sqrt{\Phi_m(x)}$ starting at $+1$. At large places compare $z/x^h$ with the corresponding series at $1/x$. Use the normalized logarithmic weights of that note. At either end let $\eta$ be half the absolute signed sum divided by the total weight $H$, the height of $x$ in bits. Here the series converge at all relevant places for large $s$.

If these **actual signs** give $\eta\ge\eta_0>0$ at both ends, then
$$
 \limsup\frac{H}{\varphi(m)}
 \le\frac{1}{4(1-\sqrt{1-4\eta_0^2})}. \tag{1}
$$
Indeed the two majority signs in §1 of that proof match combined weight at least $(1+2\eta_0)H$. This is the only use of the gap in §§2–4 there. Taking the minimum over all assignments would lose the information needed here. Apply (1) separately on subsequences with each type of sign assignment.

Let $\alpha>\beta>0$ be the roots and put $W=\log_2\alpha>F/2$. If they are rational they are coprime integers. The power $q^a$ must divide $\alpha$, since $f>g$. For $x=(\beta/\alpha)^s$ the small finite weights sum to at most $sg$ out of $sW$, and at the large end $q$ alone has weight $sf$. Thus both imbalances are at least $1/4$. Since $W\ge f\ge6$, (1) excludes a square of $\Phi_m(x)$, as $s\ge\varphi(m)$. The homogeneous factor differs by the square $\alpha^{2hs}$. Henceforth the roots are irrational.

## 3. Which sign can disagree?

Set $A=\alpha^s,\ B=\beta^s,\ M=Q^s,\ Z=A+B$. Assume
$$
 C=\Phi_m(A,B)=y^2,\qquad y>0.
$$
Here and below a two-argument cyclotomic polynomial denotes homogenization. We have $C$ odd. At two either one root vanishes or the roots coincide and $\Phi_m(1)$ is odd. Split the factor as
$$
 D=\Phi_m(\sqrt A,\sqrt B)=\prod_i(Z-\xi_i\sqrt M)=u+v\sqrt M,\qquad
 D'=u-v\sqrt M,\quad DD'=C.
$$
The $\xi_i$ are the $h$ traces of primitive $m$th roots of unity modulo inversion. Changing the sign of $\sqrt B$ gives $D'$ and the product identity follows since $m$ is odd. Both factors are positive since $Z>2\sqrt M$.

The symmetric coefficients are rational integers by Galois invariance. Hence $u,v$ are integers with $u\equiv Z^h\bmod M$ and $Z\mid v$ because $h$ is even. Thus $u$ is odd, also when $P$ is even since then $Z$ is even and $u^2-Mv^2=y^2$. We have $\gcd(u,y)=1$. An odd common prime cannot divide $M$ and would force both a ratio of the square roots and its negative to be $m$th roots of unity, impossible in odd characteristic. Neither $v$ nor $u-y$ vanishes, since $v\equiv-\mu(m)Z^{h-1}\bmod M$ is a unit at every prime of $Q$.

The coprime positive integers $R=(u+y)/2,\ S=(u-y)/2$ have $RS=M(v/2)^2$. Thus
$$
 R=d c^2,\qquad S=(M/d)e^2,\qquad v=2ce
$$
for rational $c,e$ and a positive squarefree $d\mid Q_0$. Here $c$ is integral. Even at two the valuation parity of the product is that of $M$.

At any odd $\ell\mid\Delta$, $M$ becomes a square of the common reduced root $A=B$. The identity
$$
 R(u\pm\sqrt M v)=(R\pm\sqrt M v/2)^2
$$
also holds with $S$ replacing $R$. At least one of $R,S$ is a unit and its square class modulo $\ell$ is $d$, since $M$ is a square unit there. One of the two factors $u\pm\sqrt M v$ reduces to $A^h\Phi_m(-1)=A^h$, a nonzero square even when $\ell\mid m$. Thus $(d/\ell)=1$. The condition in §1 gives $d=1$ or $Q_0$.

In $K_0=\mathbb Q(\alpha)$ use $x=B/A$, $z=y/A^h$. Then $\Phi_m(x)=z^2$ and $H=sW$. At the small real place the sign is positive. Each prime $l\mid Q$ splits by the distinct reduced roots, one a unit and one zero. The small place at $l$ has weight $s v_l(Q)\log_2(l)/2$. The other end is the conjugate picture since $z/x^h=y/B^h$.

At the small place over $q$ the sign is negative exactly when $q\mid R$. Indeed $u\equiv A^h\bmod q$, so $y$ has the opposite residue precisely then for odd $q$. At two use modulo four instead. The unit among $R,S$ is odd and the other is divisible by four for large $s$. Also $u\equiv A^h\bmod4$, and the convergent branch with constant term one is $1\bmod4$ by the binomial series. Because $v_q(M)$ is odd, $q\mid R$ is equivalent to $q\mid d$, hence to $d=Q_0$.

## 4. The opposite signs force a useful norm

If $W\ge3F/2$, the total finite weight is at most a third of the whole. Thus $\eta\ge1/6$. Since $W\ge9$, we have $4W(1-\sqrt{8/9})>1$ and (1) excludes a square.

If $d=1$, the real place and $q$ agree. Only weight at most $sg/2$ can disagree. Since $W>F/2$, the imbalance is at least $1/2-g/F\ge3/10$. Again (1) is impossible since $H/\varphi(m)\ge W>3$ and $4W(1-4/5)>1$.

It remains to consider $W<3F/2$ and $d=Q_0$. The field $K=K_0(\sqrt Q)$ is quadratic over $K_0$, since the order of $Q$ at either place above $q$ is odd. Neither of those places splits. In $K$ put
$$
 Y=c\sqrt d+e\sqrt{M/d},\qquad Y^2=D.
$$
The second radical is rational while the first changes sign under the nonidentity automorphism $\tau$ of $K/K_0$. Hence $Y\tau(Y)=S-R=-y$.

Apply (1) now to
$$
 x'=\sqrt M/A,\qquad z'=Y/A^{h/2},\qquad
 \Phi_m(x')=(z')^2,\qquad H'=sW/2 .
$$
Here $h$ even is essential. At the two small real embeddings $x'$ has absolute value below one, the positive Taylor branch is positive for either sign of $x'$, and the two values of $z'$ have opposite signs. Their weights are equal, so they cancel. At the small place over $q$ there is only one sign, of weight $sf/4$, since $(x')^2=x$. All other small finite places together have weight $sg/4$. At the other end we can exchange $\alpha,\beta$ while fixing $\sqrt Q$. This sends $z'$ to $z'/(x')^h$ because $AB=M$. Thus at both ends
$$
 \eta\ \ge\ \frac{f-g}{4W}.
$$
Consequently (1) is impossible provided
$$
 2W\left(1-\sqrt{1-\frac{(f-g)^2}{4W^2}}\right)>1.
$$
The left side is at least $(f-g)^2/(4W)$. For $g=0$ we have $f^2\ge6F$, and in the other range $(f-g)^2\ge9f^2/16\ge 9f>6F$. Both are strictly greater than $4W$. This finishes the contradiction.

## 5. Witnesses and exceptions

For growing $m$, a failure at an index involving two different odd primes forces the positive homogeneous factor to be a square by the [real-root return argument](return-rank.md). For $m=p$ growing, an old prime $p$ would require $p\mid\Delta$ by cyclotomic reduction, impossible eventually. Every other prime of the factor has original order $n$ and unchanged valuation. The case of bounded $m$ is covered by the [fixed-support theorem](free-prime.md). These two alternatives suffice by passing to a subsequence in any hypothetical unbounded list of failures.

For $Q$ a prime power the remaining single-prime case $p\equiv3\bmod4$ follows under the extra conditions stated at the outset. For odd $Q\equiv1\bmod4$ and even $P$ use [Granville, Corollary 6.4](https://arxiv.org/abs/1212.6306) with $c=-Q$. The factor cannot be an ordinary square. For odd $Q$ and $(2P/q)=-1$, or even $Q$ and $P\not\equiv1\bmod8$, use the [positive-product tests](negative-signs.md#positive-q-and-the-first-power-of-p). In the even case $Q\equiv0\bmod8$ and the exponent is at least two. As before $p\mid\Delta$ need not be considered for growing $p$.

**Scope.** Two unrelated primes to the first power, such as $n=pr$, lie outside the size condition. The odd coefficient exponent at $q$ prevents splitting. Adjoining a square root without that check can destroy the argument. This is a paper proof drawing on other project drafts. The [Lean height theorem](gap-theorem.md) and [verified determinant lemma](normal-lean.md) do not certify (1) or this application. No priority claim is made.

**Checks.** Run [audit_opposite.py](audit_opposite.py) with Python 3 and SymPy. It checks the split product against 740 cyclotomic values from the recurrence, including cases where the direct imbalance estimate is too small. It separately tests 846 synthetic negative norms. Those examples test the algebra without assuming an actual failure of the witness statement.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and checks.
