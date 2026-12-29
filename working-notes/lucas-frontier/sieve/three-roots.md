# Three positive square roots force one local match

**Proof draft for independent review.** Take coprime positive integers $P,Q$ with $P^2>4Q$. Assume
$$
 Q=t^2,\qquad t=\ell^b,\qquad b\ge1,\qquad
 \ell\text{ prime},\qquad 2\mid Pt .
$$
Negative $P$ can be replaced by $|P|$ since the signs of alternate terms change. Write $\alpha>\beta>0$ for the roots of $X^2-PX+Q$, $\Delta=P^2-4Q$, and
$$
 U_j=(\alpha^j-\beta^j)/(\alpha-\beta).
$$
A witness first divides $U$ at the stated index, avoids $\Delta$ and occurs to odd valuation there.

**Claim.** Let $n>1$ be odd, $m=\operatorname{rad}(n)$ the product of its distinct primes, and $s=n/m$. Suppose
$$
 4\mid\varphi(m),\qquad s\ge\varphi(m)/2.
$$
There is a witness at $n$, with one qualification for a prime radical $m=p$ and odd $t$, where we require $p\nmid\Delta$.

In particular this covers the following indices without a size threshold.

* **Every odd squareful index with at least two distinct primes**, for either parity of $t$. Squareful means each prime in the index occurs at least twice.
* **Every $p^k$ with $p\equiv1\bmod4$ prime and $k\ge2$** for $t$ even. If in addition either $P+2t$ or $P-2t$ is a square, we include **all odd primes** $p$ in this assertion, by §4.

For example, take $(P,Q)=(17,64)$, with $P-2t=1$. Every odd squareful index greater than one works. For $(P,Q)=(11,16)$ neither $P\pm2t$ is a square, but we still get every prime power in the second bullet's first sentence and all mixed squareful indices. The first bullet also applies to $(P,Q)=(10,9)$.

For $t=2$ the [earlier Lehmer argument](lehmer-even.md) already treats every $n\ge5$. For odd $t$ and prime radical with $p\nmid\Delta$, [Granville, Corollary 6.4](https://arxiv.org/abs/1212.6306) already excludes squares even without the hypothesis $p\equiv1\bmod4$, since his $c=-Q$ is 3 modulo four. For odd $t$ with $4\mid P$ see also [the quarter-interval argument](quarter-lift.md), which includes discriminant primes. The present argument uses the same proof at prime and composite radicals under the stated assumptions.

![Each row lists the three signs. At least one is positive, so the expansion agrees at both the real and finite places.](three-roots.svg)

**Idea.** At the real place we need a positive square root. At the prime $\ell$ dividing $Q$ we need the square root with prescribed leading term. These two choices can conflict. Instead of trying to prescribe either sign, factor the cyclotomic value again. Its two factors and their product now give **three** signs, and their product is positive. A single match suffices for the integer approximation.

## 1. Three cyclotomic values

Write $h=\varphi(m)/2$. Until §4 we have $h=2r$ even. Let
$$
 A=\alpha^s,\quad B=\beta^s,\quad
 C=\Phi_m(A,B),\quad C_\pm=\Phi_m(\sqrt A,\pm\sqrt B)
$$
using positive real square roots and homogeneous cyclotomic polynomials. Since $m$ is odd,
$$
 C=\Phi_n(\alpha,\beta)=C_+ C_-.
$$
The first equality uses that every prime of $s$ divides $m$.

Use any of the three pairs $(a,c)=(A,B),(\sqrt A,\sqrt B),(\sqrt A,-\sqrt B)$. Both
$$
 D=(a+c)^2,\qquad T=ac
$$
are rational integers. In the first case $D=(A+B)^2$ and $T=t^{2s}$. In the other two cases $D=A+B\pm2t^s$ and $T=\pm t^s$. Since $A+B\equiv P^s\bmod\ell$, we have $\ell\nmid D$. Also $D$ is even when $t$ is odd, by the trace recurrence and the condition on $P$.

Pairing primitive roots of unity with their inverses gives
$$
 \Phi_m(a,c)=D^h F(T/D),\qquad
 F(X)=\prod_i\big(1-(2+\zeta^i+\zeta^{-i})X\big),
$$
where $\zeta$ has order $m$ and $i$ runs over units up to sign. The polynomial is integral by Galois invariance. Thus the three values are integers and positive since $a>|c|$ and $T/D<1/4$ when $T>0$. They are odd. For even $t$ this follows by reduction at two. For odd $t$ the original roots coincide modulo two and $\Phi_m(1)=1$ or an odd prime, so $C$ is odd. The factors $C_+,C_-$ are coprime. Indeed an odd prime common to them avoids $Q$ and would give an element $\sqrt A/\sqrt B$ and its negative both of order dividing $m$ in the residue field, impossible.

Suppose there is no witness. Then $C=y^2$ by [the return theorem](return-rank.md) at a composite radical. At a prime radical $p$, every prime other than $p$ dividing $C$ has order $p^k$ for the original root ratio by cyclotomic reduction, and is a first divisor with valuation unchanged. An occurrence of $p$ requires $p\mid\Delta$. If $t$ is even, [the prime-index Jacobi descent](squarefree-signs.md#prime-mp) applied with trace $A+B$ and product $AB$ excludes $p$ times a square since $4\mid AB$. This descent only needs the divisibility by four, with no upper bound on its exponent. Thus we again have $C=y^2$. Coprimality now gives $C_\pm=y_\pm^2$, with $y,y_+,y_->0$ and $y=y_+y_-$.

## 2. At least one sign agrees

At $\ell$ use reduction modulo $\ell$ if odd and modulo four at two. Every $T$ vanishes in this modulus, since $s$ is odd and at least $2r+1\ge3$. For each pair the positive root $Y$ of its value satisfies
$$
 Y\equiv\sigma D^r
$$
with a unique $\sigma\in\{1,-1\}$. The three values of $D$ reduce to $(A+B)^2,A+B,A+B$, respectively. Thus $y=y_+y_-$ implies $\sigma=\sigma_+\sigma_-$ for the original pair. At least one of the three signs equals $+1$. Fix such a pair.

This is where the single prime divisor of $t$ matters. If there are two such primes, the positive signs at them can select different pairs.

## 3. The integer error

Write $f(X)=\sqrt{F(X)}=\sum c_i X^i$ with constant term one. As in [the mixed-index argument](mixed-signs.md#3-a-single-integer-error), the linear coefficient of $F$ is $-2h-\mu(m)$, which is odd. Consequently $4^i c_i$ is integral and
$$
 v_2(c_i)=s_2(i)-2i
$$
where $s_2$ counts ones in the binary expansion. Put $X=T/D$ and form the integer
$$
 E=4^r\left(Y-D^r\sum_{i=0}^r c_i X^i\right).
$$
At $\ell$ the convergent series gives $Y/D^r$ by the matching sign. At two when $t$ is even we have $v_2(T)\ge s\ge2r+1$ and $s\ge5$ if $r=1$ since then $m=5$. Thus the series is one modulo four. The tail gives
$$
 |T|^{r+1}\mid 2E.
$$
At odd $\ell$ this uses integrality of the coefficients there. At two the first omitted coefficient costs at most one bit after scaling by $4^r$, and the extra powers of $T$ absorb the later denominators.

Also $E\ne0$. If $T$ is odd, $D$ is even and the last term $c_r T^r$ has strictly smallest two-adic valuation inside the parentheses. If $T$ is even, the first omitted term dominates all later ones at two since $v_2(T)>1+s_2(r+1)$, as proved in the mixed-index argument.

At the real place the same series branch continued along the real axis gives $Y/D^r$ by positivity. Write $L_m=\max_{|z|=1}|\Phi_m(z)|$. The [contour estimate](mixed-signs.md#4-bound-the-real-error-along-a-cut) gives
$$
 \left| f(X)-\sum_{i=0}^r c_i X^i\right|
 \le\frac{4\sqrt{L_m}}{\pi}\,
 \frac{|X|^{r+1}}{\min(1,1-4X)}.
$$
For clarity, that proof integrates along both sides of the cut $[1/4,\infty)$, with $|f(w)|\le w^r\sqrt{L_m}$ there. For $X<0$ the proof uses $w-X\ge w$. For $0<X<1/4$ replace this by $w-X\ge w(1-4X)$, which explains the only change. Our arguments always have $X<1/4$.

Combining with divisibility and nonvanishing and using $L_m\le 2^{4r}$ yields
$$
 (a-|c|)^2=D\min(1,1-4X)
 \le\frac8\pi 4^r\sqrt{L_m}\le\frac8\pi16^r. \tag{1}
$$
But $s\ge2r+1$. For $t\ge3$ we have $\alpha>6$ since at $t=3$ the even trace is at least eight, and for $t\ge4$ we have $P\ge2t+1$. Also $\Delta\ge13$. Hence for any of the three pairs
$$
 (a-|c|)^2\ge(\alpha^{s/2}-\beta^{s/2})^2
 \ge\Delta\alpha^{s-2}
 >13\cdot6^{2r-1}>\frac8\pi16^r.
$$
The second inequality uses $(\beta/\alpha)^{s/2}\le\beta/\alpha$. When $t=2$, $\alpha\ge4$ and $\beta/\alpha\le1/4$, so the lower bound $4^{2r+1}(1-1/8)^2$ also suffices. This contradiction proves the claim for even $h$.

**A test with smaller strides.** The proof of (1) only needs the square conclusion in §1, $4\mid\varphi(m)$ and, if $\ell=2$, $bs\ge4$ and $bs>1+s_2(r+1)$. Thus one may instead test whether $(\alpha^{s/2}-\beta^{s/2})^2>(8/\pi)4^r\sqrt{L_m}$. This can apply even to products of distinct odd primes, but for a fixed recurrence it cannot cover unbounded squarefree indices.

For instance let $m=n=pq$ for distinct odd primes $p,q$, with the preceding conditions on $b$ if $\ell=2$. A sufficient condition is
$$
 P-2t>\frac8\pi 4^{(p-1)(q-1)/4}\sqrt{pq}.
$$
Indeed $\Phi_{pq}(X)=(1-X^{pq})(1-X)/((1-X^p)(1-X^q))$. Below degree $pq$ each exponent has at most one representation $ip+jq$ with $i,j\ge0$. The coefficients therefore have absolute value at most one and $L_m\le pq$. Also $(\sqrt\alpha-\sqrt\beta)^2=P-2t$. For $n=15$ the seven nonzero coefficients give $L_{15}\le7$, so $P-2t\ge109$ suffices. For $(P,Q)=(141,256)$ the factor is $138786396194874145$. The exponential dependence on $p,q$ is a limitation of this test.

## 4. A rational trace for the extra prime powers

Assume $t=2^b$, $P+2t$ or $P-2t$ square, $n=p^k$ with $p\equiv3\bmod4$ and $k\ge2$. We may suppose $t\ge4$ by [the Lehmer theorem](lehmer-even.md). Integral roots would be $t^2,1$ by coprimality, already covered by [the integer-root sign criterion](branch-signs.md) since the larger root has just one prime divisor.

Choose $x=\sqrt\alpha$ and $z=\pm\sqrt\beta$ with $x+z$ integral. Then $xz=\pm t$, and $x,z$ are conjugate quadratic integers since $\alpha$ is irrational. Now $h=(p-1)/2$ is odd. Section 1 still gives three positive integer square roots, for the pairs
$$
 (a,c)=(x^{2s},z^{2s}),\quad (x^s,z^s),\quad(x^s,-z^s).
$$
At two, embed the quadratic field so $x$ is a unit and $z$ is not. This is possible by the distinct residues of the two roots and conjugacy. Compare the roots $Y$ with $a^h$ modulo four. The latter are odd and again the product of the last two comparison values is the first. Fix a pair with positive sign.

Here we use an approximation in the quadratic field to avoid dividing by an irrational half-power of $D$. Put $w=c/a$ and $G(w)=1+\cdots+w^{2h}$. With $c_i=4^{-i}\binom{2i}{i}$ let
$$
 H=4^h\left(Y-\sum_{i=0}^h c_i a^{h-i}c^i\right),
 \qquad N=H\overline H
$$
where the bar denotes quadratic conjugation. This gives integral $N$. At two the series for $\sqrt{G(w)}$ begins with the stated coefficients through degree $2h$, since $G(w)=(1-w^p)/(1-w)$. It equals $Y/a^h$ by the sign choice. We have $v_2(w)\ge2s$ and $s\ge p$. The first omitted term after scaling costs at most one bit and strictly dominates the rest. Indeed its coefficient before scaling has valuation $s_2(h+1)-2(h+1)$, and at any later degree $j$ the valuation is at least $-2j$. Thus $H\ne0$ and $|ac|^{h+1}\mid2N$, as $|ac|$ is a power of two.

At infinity write $K=\sqrt p+h+1$. On the unit disk the analytic square root of $G$ has modulus at most $\sqrt p$, and $c_i\le1$. The difference from the truncation vanishes to order $h+1$, so Schwarz's lemma bounds it by $K|w|^{h+1}$. In the conjugate expression the magnitudes of $a,c$ exchange, giving the crude bound $4^h a^h K$. Therefore
$$
 |ac|^{h+1}\le2|N|\le 2\cdot16^h K^2 a^{2h}|w|^{h+1},\qquad
 \alpha^p\le a^2\le 2\cdot4^{p-1}K^2 .
$$
For $p\ge7$ this is impossible since $\alpha\ge(9+\sqrt{17})/2>6.5$. Indeed $(6.5/4)^7>(\sqrt7+4)^2/2$ and $K(p+1)/K(p)\le(p+1)/p$.

For $p=3$ sharpen the first bound using
$$
 |\sqrt{1+w+w^2}-1-w/2|
 =\frac{3w^2/4}{\sqrt{1+w+w^2}+1+w/2}\le 3w^2/4
$$
for $-1<w<1$. Thus $K^2$ can be replaced by $3K/4$ and $2\cdot16\cdot3K/4<6.5^3$, again impossible.

Without the square condition on $P\pm2t$, the chosen $x,z$ need not form a conjugate pair. The common-sign argument alone does not justify this last norm estimate in a larger field.

## Checks and limits

Run [audit_three_roots.py](audit_three_roots.py) with Python 3. It compares the split product against ordinary recurrence values and checks nonsquareness at 1,758 mixed indices, 1,055 prime powers from the even-$h$ case and 112 instances of §4, counting coefficient-index combinations. This is a paper proof, without a Lean formalization or priority claim. It requires real roots. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, checks and exposition.
