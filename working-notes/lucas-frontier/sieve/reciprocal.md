# Using both ends of a reciprocal polynomial

**Proposed theorem.** When the input $z$ is small at some places and large at others, a reciprocal polynomial lets us use both sets. Each set has its own majority sign. One parity choice lets us match these majorities independently. Symmetry also cuts the number of coefficients in the auxiliary system roughly in half. Together these changes divide the asymptotic height threshold of the [one-end calculation](normal.md) by four when the two gaps are equal.

![The ratios 13 over 33 and 33 over 13 have gaps 0.2336 and 0.1858. Their average passes the combined test.](reciprocal.svg)

## The bound

All logarithms are to base two. Let $F\in\mathbb Z[X]$ vary through reciprocal polynomials
$$
 F(X)=X^{2h}F(1/X),\qquad d=2h\longrightarrow\infty,
$$
with $F(0)=1$, odd linear coefficient and all roots on the unit circle. Assume $\log\|F\|_\infty=o(d)$ where the norm is the maximum modulus on that circle. This includes $F=\Phi_m$ for squarefree $m>2$, as explained below.

Let $z\ne0$ lie in a number field $K$, with $H=h_2(z)>0$. Use ordinary real absolute values, squared complex moduli and $(N\mathfrak p)^{-v_{\mathfrak p}}$ at finite places, and divide logarithms by $[K:\mathbb Q]$. At the small places take the positive weights $-\log|z|_v/[K:\mathbb Q]$. At the large places take $\log|z|_v/[K:\mathbb Q]$. Each list has sum $H$. For either list the gap is the minimum distance of a subset sum divided by $H$ from $1/2$, as in the [height bound](height-gap.md). Write
$$
 \eta=\tfrac12\big(\eta(z)+\eta(1/z)\big)
$$
for the average of the two gaps. Both $K$ and $z$ may vary.

Fix $0<\eta_0\le1/2$ and suppose $\eta\ge\eta_0$. If $F(z)$ is a square in $K$ along the family, then
$$
 \limsup \frac Hd\ \le\ \frac{1}{4(1-\sqrt{1-4\eta_0^2})}.
 \tag{1}
$$
In particular, an eventual strict margin above this threshold rules out squares. The simpler condition $\liminf (H/d)\eta_0^2>1/8$ suffices.

## 1. Align the signs

Write $F(z)=y^2$ and let $f=\sqrt F$ have constant term one. At small places consider the pair $(z,y)$. At large places use $(1/z,y/z^h)$, also a point on $Y^2=F(X)$. In each list label a place by the sign that makes its second coordinate equal to $\pm f$ at the first. Use the convergent series at infinite places, and at finite places when the first coordinate has absolute value strictly less than $|4|_v$. Assign either sign in the remaining cases. The denominator bound $4^j[X^j]f\in\mathbb Z$ follows from the binomial expansion.

Take majority signs $\sigma_0,\sigma_\infty$ independently, breaking ties arbitrarily. The combined weight matching the chosen signs is at least $(1+2\eta)H$. Choose $e\in\{0,1\}$ with $(-1)^e\sigma_0=\sigma_\infty$, then $\kappa\in\{0,1\}$ such that $h+e+\kappa$ is even. Put
$$
 D=(h+e+\kappa)/2,\quad L(X)=(1-X)^e(1+X)^\kappa,\quad g(X)=L(X)f(X).
$$
The extra sign in reversing $L$ is exactly $(-1)^e$.

## 2. Two symmetric approximations

Choose integers $A=B+D$ and $B\ge1$. Set $s=A+B+1$. We need pairs of polynomials $U,V$ of grades $2A,2B$ with
$$
 U(X)=X^{2A}U(1/X),\quad V(X)=X^{2B}V(1/X),\qquad U-Vg=O(X^s).
 \tag{2}
$$
Here grade is an upper bound for degree used in the reversal. To see why there is a unique solution up to scale, put
$$
 t=\frac{X}{(1+X)^2},\quad
 F(X)=(1+X)^{2h}G(t).
$$
Indeed the polynomials $X^j(1+X)^{2h-2j}$ for $0\le j\le h$ form an integer basis of the symmetric polynomials of grade $2h$, by their triangular initial coefficients. Thus $G\in\mathbb Z[t]$, $G(0)=1$ and $[t]G=[X]F-2h$ is odd.

Write $U=(1+X)^{2A}a(t)$ and $V=(1+X)^{2B}b(t)$. Since $1-4t=((1-X)/(1+X))^2$, (2) becomes the ordinary Padé condition
$$
 a(t)-b(t)\sqrt{(1-4t)^e G(t)}=O(t^s),\qquad
 \deg a\le A,\quad \deg b\le B.
$$
The expression under the radical still has constant term one and odd linear coefficient. The [odd-coefficient determinant lemma and its application in §§1–2](normal.md) therefore give uniqueness up to scale, $b(0)\ne0$ and **exact** order $s$. Apply the same construction with $A-1,B-1$ to obtain $a_-,b_-$ with exact order $s-2$. The determinant $ab_- -a_-b$ has degree at most $s-2$ and order exactly $s-2$ since $b(0)\ne0$. Thus it is a nonzero monomial.

Consequently the two expressions
$$
 U(z)-\sigma_0 y L(z)V(z),\qquad
 U_-(z)-\sigma_0 y L(z)V_-(z)
$$
cannot both vanish. In fact $UV_- -U_-V$ itself is a nonzero constant times $X^{s-2}$, since the factor $(1+X)^{2(s-2)}$ exactly cancels the denominator of $t^{s-2}$.

## 3. Keeping the coefficients small

Use $t$ for the proof of exact contact, but solve (2) directly in $X$ to bound the coefficients. For $U$ use the basis
$$
 X^j+X^{2A-j}\ (0\le j<A),\qquad X^A.
$$
Use the analogous basis for $V$. There are $s+1$ columns and $s$ rows indexed by $i=0,\ldots,s-1$. An entry in a column starting at degree $j$ vanishes if $i<j$, and otherwise has denominator dividing $4^{i-j}$. In each maximal minor every nonzero product therefore has denominator dividing $4^{AB+A}$. Indeed, if the omitted column starts at degree $j_*$, the sum of the exponents is
$$
 \frac{s(s-1)}2-\frac{A(A+1)}2-\frac{B(B+1)}2+j_*=AB+j_*\le AB+A.
$$
All entries have modulus at most $8\sqrt{\|F\|_\infty}$ by Cauchy's estimate on circles tending to the unit circle and the bound on $L$. Consequently the signed maximal minors multiplied by $4^{AB+A}$ supply a nonzero integer pair with maximum absolute coefficient bounded by
$$
 M=4^{AB+A}s!\left(8\sqrt{\|F\|_\infty}\right)^s .
$$
The same bound covers the smaller pair. For $A+B=O(d)$, $\log M\le 2AB+o(d^2)$.

## 4. Use the product formula

Use a nonvanishing expression from §2, writing $U',V'$ for its pair, $A',B'$ for its parameters and $s'=A'+B'+1$. At a large place it becomes exactly
$$
 z^{2A'}\left(U'(1/z)-\sigma_\infty(y/z^h)L(1/z)V'(1/z)\right)
$$
by symmetry and $2A'-2B'=h+e+\kappa$. Thus at either end the normalized input $x$ is small, and the same contact bound applies at every matching place.

At finite places use the bound $\max(1,|z|_v)^{2A'}$ by integrality and $y^2=F(z)$. At matching places multiply this by $|x|_v^{s'} |4|_v^{-s'}$. This follows from the tail of (2) and the denominator bound whenever $|x|_v<|4|_v$. Otherwise this extra factor is at least one. The normalized finite cost is at most $2s'$ bits.

At infinite places, in ordinary modulus the bound is
$$
 5(2A+1) M\sqrt{\|F\|_\infty}\max(1,|z|)^{2A'},
$$
with the additional factor $|x|^{s'}$ at matching places by Schwarz's lemma applied to $U'-V'g$ on the unit disk. The displayed bound follows from $|L|\le4$ there, including at neutral places $|z|=1$. The logarithmic cost after summing is at most $2AB+o(d^2)$, accounting for both complex embeddings.

Since $s'(1+2\eta)-2A'\ge 2(A+B)\eta-D$ for either pair, the product formula with $S=2(A+B)$ gives
$$
 H(S\eta-D)\le 2AB+o(d^2)
 =\frac{S^2-4D^2}{8}+o(d^2),\qquad D=d/4+O(1).
$$
For any fixed $u>1/(4\eta_0)$ take $B$ so that $S=ud+O(1)$, possible since $S=4B+2D$ and $u>1/2$. Division gives
$$
 \limsup\frac Hd\le \frac{u^2-1/4}{8(u\eta_0-1/4)}.
$$
For $\eta_0<1/2$ take $u=(1+\sqrt{1-4\eta_0^2})/(4\eta_0)$. For $\eta_0=1/2$ let $u$ decrease to $1/2$. This proves (1).

## 5. Repeated primes in Lucas indices

For squarefree $m>2$ the polynomial $\Phi_m$ is reciprocal of even degree with constant term one and linear coefficient $-\mu(m)=\pm1$. The required norm condition is elementary. On $|X|=1-1/m$, the Möbius product for $\Phi_m$ gives modulus at most $(2m)^{\tau(m)}$, where $\tau$ counts positive divisors. Cauchy's estimate bounds each coefficient by $4(2m)^{\tau(m)}$. Thus the logarithm of the norm is $o(\varphi(m))$ by the standard divisor bound $\tau(m)=m^{o(1)}$ and $m/\varphi(m)\le\tau(m)$.

Take coprime integral characteristic roots $a,b$ with $|a|>|b|>0$. Write $P=a+b$, $Q=ab$, $U_j=(a^j-b^j)/(a-b)$ and $W=\log|a|$. A witness first divides $U$ at the given positive index with odd valuation, outside the discriminant $(a-b)^2$.

**Criterion.** For each of $|a|,|b|$ find the minimum of $|\log v/W-1/2|$ over unitary divisors $v$ of that number. A unitary divisor is a positive divisor coprime to its complementary divisor. Let $\eta$ be the average of these two minima. If
$$
 4W\left(1-\sqrt{1-4\eta^2}\right)>1,
 \tag{3}
$$
then there is a witness at every sufficiently large $n=2^j p^k$ with $p$ an odd prime, $j\ge0$ and $k\ge2$. A simpler sufficient condition is $W\eta^2>1/8$.

Indeed for growing $p$ put $t=2^{\max(j-1,0)}p^{k-1}\ge p$, $z=(-1)^{[j>0]}(b/a)^t$ and $F(X)=1+\cdots+X^{p-1}$. The homogeneous factor $\Phi_n(a,b)$ is $a^{t(p-1)}F(z)$ by the cyclotomic identities. The prefactor is a square. The gaps for $z$ and $1/z$ in $\mathbb Q$ are exactly the two minima above, by the [weight calculation](height-gap.md). Since $H/d=tW/(p-1)>W$, (1) rules out a square for all sufficiently large $p$, uniformly in both exponents.

To obtain a witness, use the [order and return argument](return-rank.md). For large $p$ the index prime 2 cannot divide the factor since the reduced ratio would have odd order $p^k>3$. The index prime $p$ can be assumed prime to $PQ(a-b)^2$. Its appearance would force the ratio to have order $2^j$, impossible for $j=0,1$ under this exclusion. For $j\ge2$ such a return already gives a witness by the return theorem. Otherwise every prime in the positive factor is new and off the discriminant, with its valuation unchanged in $U_n$. Thus nonsquareness suffices. The remaining bounded primes $p$ give bounded radical and are covered for large $n$ by the [fixed-support argument](free-prime.md).

**Example.** With $a=33,b=13$ we have $(P,Q)=(46,429)$. The small-place gap is $\log(13)/W-1/2\approx0.23357$, and the large-place gap is $1/2-\log(3)/W\approx0.18580$. Neither reaches a quarter, so the [three-quarter test](square-index.md) misses both orientations. But
$$
 W\eta^2=\frac{\log^2(13/3)}{4\log 33}>\frac16>\frac18,
$$
since $13/3>4$ and $33<64$. Hence the criterion applies. This illustrates the two-ended argument without claiming priority for this sequence.

## 6. Real quadratic roots

The same criterion (3) applies to nonsquare $P^2-4Q>0$, with $P,Q$ nonzero coprime integers. Write $a,b$ for the conjugate roots of $X^2-PX+Q$ with $|a|>|b|$. Take $K=\mathbb Q(a)$, $W=\log|a|$, and now use
$$
 \eta=\min_{v\parallel |Q|}\left|\frac{\log v}{2W}-\frac12\right|,
$$
where $v\parallel |Q|$ denotes a unitary divisor.

Indeed the principal ideals $(a),(b)$ are coprime, as a common prime ideal would divide $P,Q$. Every rational prime dividing $Q$ therefore splits, with exactly one prime ideal over it dividing $(b)$ and the other dividing $(a)$, since conjugation exchanges these ideals. For $z$ as in §5 the small finite weights are thus $t/2$ times the logarithms of the full prime powers dividing $|Q|$. The remaining small weight is at the real embedding where $|b/a|<1$ and equals $t(2W-\log|Q|)/2$. This gives $H=tW$. Conjugation exchanges the two lists of weights, so both gaps equal the displayed minimum. The prefactor $a^{t(p-1)}$ is a square in $K$. Thus a rational square value of the homogeneous factor would again force $F(z)$ to be a square in $K$, and the same proof yields the witness conclusion.

**Example.** For $(P,Q)=(18,5)$ we have $a=9+2\sqrt{19}$, so $16<a<25$ and $W>4$. The gap $1/2-\log(5)/(2W)$ is strictly below a quarter since $a<25$. But $5^3<2^7$ gives $\eta>5/24$, whence $W\eta^2>4(5/24)^2>1/8$. This covers all sufficiently large indices $2^j p^k$ with $k\ge2$ for this sequence.

## 7. Any number of prime factors

**Real roots.** Under the same condition (3) with the gaps of §5 or §6, every sufficiently large $n$ with
$$
 t=n/\operatorname{rad}(n)\ \ge\ \varphi(\operatorname{rad}(n))
$$
has a witness. This includes all sufficiently large squareful numbers, where each prime occurs at least twice. It allows arbitrary changes in the primes and in their number.

Indeed use $m=\operatorname{rad}(n)$, $F=\Phi_m$, $d=\varphi(m)$ and $z=(b/a)^t$. If $m$ grows, $d$ tends to infinity and $H/d=tW/d\ge W$. For $m>2$ the homogeneous factor is $a^{td}F(z)$ with an even exponent $td$, so the same proof of nonsquareness works. To pass to a witness use [the real return argument](balanced-pade.md#3-from-a-nonsquare-to-a-witness). The remaining bounded radicals are covered by [fixed support](free-prime.md). More precisely the argument works whenever $\liminf tW/d$ along the chosen indices exceeds the right side of (1).

**Complex roots.** Use coprime nonzero integer coefficients with negative discriminant and nontorsion ratio, $W=\frac12\log Q$, and the gap formula of §6. The coprime-ideal calculation is unchanged and there is no weight at infinity. Thus (3) again excludes squares in the displayed range for growing radicals. In particular (3) holds for **every prime power $Q$**, since then $\eta=1/2$ and $W\ge1/2$.

Among squareful $n\le X$ for these complex sequences, at most $O_{P,Q}(X^{3/10})$ can lack a witness. Indeed [the complex sign and count arguments](complex-pade.md#3-how-to-force-the-sign) leave only returns for large $n$, since [indices with one odd prime](mixed-binary.md) and [powers of two](free-prime.md) already have eventual witnesses. The return exponent is at least two by squarefulness, and its complementary index is squareful too. In §4 of the count use $\theta=1/2$, since squareful integers up to $Y$ number $O(\sqrt Y)$ by summing over representations $u^2v^3$. We have no exclusion of all signed prime times square values.

Run `python3 -B audit_reciprocal.py` for [exact tests](audit_reciprocal.py) of the coefficient systems, sign reversal, adjacent determinants and examples. This is a paper argument awaiting independent review. Ian Doxsee used Astra 6.3 extensively.
