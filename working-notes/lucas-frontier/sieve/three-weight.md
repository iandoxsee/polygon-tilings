# Every sufficiently large squareful index when a power of three dominates

**Proof draft for independent review.** Fix coprime nonzero integers $P,Q$ with nontorsion ratio of the roots of $X^2-PX+Q$. A witness is a prime outside $P^2-4Q$ first dividing $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$ at the stated positive index with odd valuation.

Suppose
$$
 Q=3^a R,\quad a\ge1,\quad R>0,\quad 3\nmid R,\qquad
 \log_2(3^a/R)>\sqrt{2\log_2 Q-1/4}.                         \tag{1}
$$
Then **every sufficiently large squareful index** has a witness. Squareful means every prime present occurs at least twice. In particular this covers every sufficiently large perfect square. There is no bound on the primes of the index, their number or their exponents. The starting point may depend on the sequence.

For example (1) holds for every power of three from 9 onward. It also allows any fixed $R$ coprime to three once $a$ is large enough. It misses $Q=3$. The new case is odd coefficients and nonreal roots. For these coefficients the [previous general squareful result](third-power.md) used at least three copies of the largest prime. The [one-character result](one-character.md) already handles important subcases, including pure powers of three when that prime is $3\bmod4$.

![Three prime divisors of the term at 100, and their first appearances](three-weight.svg)

For $P=1,Q=9$ at $n=100=2^2 5^2$, the prime 199 divides no earlier positive term and $U_{100}\equiv38009=191\cdot199\pmod{199^2}$. The discriminant is $-35$. Run `python3 -B audit_three_weight.py` for [the example and threshold calculations](audit_three_weight.py). This is a direct check at one index, independent of the unknown starting point.

**Idea.** At a hypothetical failure there are three possible forms of the cyclotomic factor. In the most expensive one a cyclic quartic field forces the signs over each coefficient prime to split three against one. We choose which sign to match at three. Even if every other prime votes the other way, enough weight remains to apply the reciprocal polynomial estimate.

## 1. Set up the three alternatives

Use [the real proof](squareful-real.md) for real roots, and [the complex proof](squareful-complex.md) for even $PQ$ or $3\mid t$, where $m=\operatorname{rad}(n)$ and $t=n/m$. Indeed $t\ge m\ge\varphi(m)$. We can therefore assume odd coefficients, complex roots $\alpha,\beta$, and $3\nmid t$. Along a hypothetical unbounded sequence of failures the largest prime $q$ tends to infinity by [fixed-support finiteness](free-prime.md). Assume at least two distinct odd prime divisors by [the one odd prime result](mixed-binary.md).

Set
$$
  B=\log_2 Q,\qquad \lambda=\log_2(3^a/R)/B,\qquad
  z=(\beta/\alpha)^t,\quad H=h_2(z)=tB/2 .
$$
The two root ideals are coprime and conjugate, so each prime dividing $Q$ splits in the root field. On each of the two lists of places where $z$ is small or large, three accounts for fraction $f=(1+\lambda)/2$ of the total logarithmic weight $H$. Base extension preserves those fractions. There is no weight at infinity. See [the weight calculation](reciprocal.md#7-any-number-of-prime-factors).

The [sign reduction](complex-pade.md#3-how-to-force-the-sign) gives
$$
 C_n=\Phi_m(\alpha^t,\beta^t)=Y^2\quad\text{or}\quad \chi qY^2,
 \qquad\chi=((P^2-4Q)/q)
$$
with the last symbol a Legendre symbol. At a return $q$ first occurs at $n/q^{v_q(n)}$, which tends to infinity since every fixed positive-index term is nonzero. We already have $q^2\mid n$. Hence the congruence calculations in [quartic return, §1](quartic-return.md#1-only-two-possible-residue-classes) give $q\equiv\chi\bmod24$. We use those calculations after the sign reduction, without invoking the large-constant height hypothesis of that theorem.

## 2. What each sign split costs

Put $g(x)=1/[4(1-\sqrt{1-x^2})]$ for $0<x\le1$. On each list normalize weight to one. We use the [averaged reciprocal estimate](squareful-real.md#4-a-height-comparison-for-the-selected-product), including its [complex version](squareful-complex.md#3-no-weight-is-lost-at-infinity). For the selected reciprocal product of degree $D$ below, a square root at $z$ matching the positive series at zero and the normalized positive series at infinity with combined weight at least $1+x$ gives $\limsup H/D\le g(x)$. This is the estimate with $\rho=x$, taking a limit from below for $x=1$. Each selected product is supported on a positive fraction of the pairs of inverse $q$th roots, with all primitive $m/q$ rotations. Its degree is divisible by four. The dyadic determinant and averaged bounds in that proof apply to precisely these products.

**Ordinary square.** Here $\Phi_m(z)$ is a square in the root field since $\varphi(m)$ is even. In that field each list has one place over three of weight $f$, so the distance of every subset weight from $1/2$ is at least $\lambda/2$. The [original reciprocal estimate](reciprocal.md) with its two independent majority signs gives $\limsup H/\varphi(m)\le g(\lambda)$. We have $H/\varphi(m)\ge B/2$.

**Negative return.** Now $q\equiv-1\bmod24$. Use [one character, §§1–3](one-character.md#1-a-component-detected-by-a-single-unit) up to the orientation step. Since $q\mid t$, its second sampled angle is available. The proof gives a nontrivial binary field component $V$ of square products on which the class $h_3$ of three acts nontrivially. This part uses the nonzero overlap with the sine unit of index three, the half-ideal argument and the signature of that same unit. The hypothesis on all coefficient primes in the earlier theorem serves to orient at **all** primes, which we do not require.

Take $S\in V$ of relative weight in $[1/4,2/3]$ by the variance argument there. Write $S=(1+h_3)T$ by invertibility. Multiply a root for $T$ by its $h_3$ translate, dividing out duplicate factors as in that proof. At every place above three the two local signs agree because the automorphism fixes the place. Consequently the corrected root for $S$ matches at every such place at both ends. This gives combined weight at least $2f=1+\lambda$. Here $D/\varphi(m)$ is the relative weight, so $H/D\ge3B/4$ and $\limsup H/D\le g(\lambda)$.

**Positive return.** Now $q\equiv1\bmod24$. Use [quartic return, §§2–4](quartic-return.md#2-four-pieces). Its four polynomials $F_j$ have degree $d_0=\varphi(m)/4$. The ratio root $\theta$ lies in the real quartic field and has norm $-1$. These steps use the return, congruences and dyadic correction established there. Stop before its height estimate. Then $Y'=\theta F_0(z)$ squares to $F_0(z)F_1(z)$, of degree $D=\varphi(m)/2$ divisible by four. Here the degree refers to the polynomial product.

Over each coefficient prime the four small-place signs have product $-1$, giving a three-to-one split with equal individual weights. Conjugating the root field while fixing the real quartic field sends $Y'$ to $Y'/z^{d_0}$ by reciprocity. Hence the large-place list has exactly the same proportions. Choose the sign giving three matches above three. The combined weight is at least
$$
          2\left(\tfrac34 f+\tfrac14(1-f)\right)=1+\lambda/2 .
$$
Thus $H/D\ge B$ and $\limsup H/D\le g(\lambda/2)$.

Condition (1) is exactly $B>g(\lambda/2)$ by squaring, since $B>1$. Also $g(\lambda/2)\ge4g(\lambda)$ by rationalizing. All three alternatives are impossible.

## 3. Three can carry less than half

Here is a broader sufficient condition for the same conclusion. Use $Q=3^a R$ as before with $a\ge1$, $R>0$ prime to three. Write
$$
  u=\min_{v\mid Q,\ (v,Q/v)=1}|2\log_Q v-1| .
$$
There is no zero since the two complementary divisors are coprime and $Q>1$. Require
$$
               f=\log_Q(3^a)\ge 1/3,\qquad B>g(u/2).           \tag{2}
$$
When $f>1/2$ we have $u=2f-1$, so this includes (1). For example $Q=3^6 5^8$ has $f$ between $0.338$ and $0.340$, $B>28$ and $g(u/2)<20$. Here three carries only the smaller share.

For the ordinary square the gap is at least $u/2$, since each subset on one list takes whole prime powers. For the positive return group together primes with the same majority sign. Their combined weight is $\log_Q v$ for such a divisor $v$. Orient for the heavier group, whose weight is at least $(1+u)/2$. Thus the preceding two arguments work with $u$ in place of $\lambda$.

For the negative return we only need the new range $1/3\le f<1/2$. Orient the roots for **every** $S\in V$ to match at three, by the same $1+h_3$ construction. The orientation is unique. At every contributing place the resulting sign is a character of the additive group $V$. Indeed multiplying roots for two subsets and removing the common factors gives the oriented root for their symmetric difference, since the local normalized series multiply with precisely the same common factors and the sign at three is positive. This works at infinity in the polynomial variable as well, by dividing out the leading power first.

Write $x(S)$ for the match weight on both lists minus one, equivalently the mean of the two normalized signed weights. Uniformly over $V$ its expectation is at least $f$, since a sign character has mean zero or one. At zero it is one. Here $N=|V|\ge8$ since the nontrivial scalar image has odd order dividing $(q-1)/2$ prime to three and divides $N-1$. Over nonzero $S$ the average is at least
$$
                (N f-1)/(N-1)\ge(8f-1)/7\ge5/21.
$$
We can retain $x(S)\ge5/21-o(1)$ with relative weight bounded below along a subsequence. Indeed if the coordinate orbit size $b$ stays bounded each positive relative weight is at least $1/b$. Otherwise pass to $b\to\infty$. Variance $1/(4b)$ around $1/2$ from [one character, §3](one-character.md#3-orient-the-square-root-and-control-the-degree) lets us discard weights below $1/4$ at cost $o(1)$ since $|x(S)|\le1$.

Now $u\le1-2f\le1/3$ by taking $v=3^a$, so $5/21>u/\sqrt2$. Rationalizing gives $2g(5/21)<g(u/2)$. Even the crude degree bound $D\le\varphi(m)$ yields
$$
             \liminf H/D\ge B/2>g(5/21)\ge\limsup H/D,
$$
using the averaged estimate first with any fixed $x<5/21$ close to $5/21$, then passing to the limit.

**Beyond squareful indices.** For odd coefficients and nonreal roots with $3\nmid t$ the same proof works whenever $q^2\mid n$ and $t/\varphi(m)\ge c$ with fixed $c>g(u/2)/B$, assuming $f\ge1/3$. Simply replace the lower bounds involving $B$ by the same bounds with $cB$. This form also applies to $Q=3$ with $c>g(1/2)/\log_2 3$, which exceeds one.

**Status.** This is a synthesis of paper arguments. It relies on the cited local, class field, sign and approximation proofs. Neither this implication chain nor the underlying analytic estimates have been checked end to end in Lean. The result leaves general squarefree indices and [Granville's eventual assertion](https://arxiv.org/abs/1212.6306) open. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the arguments and checks.
