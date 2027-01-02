# A candidate seventeen-digit bound for simple primitive divisors

**Research draft for independent review.** This argument uses [OpenAI, The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/paper.pdf) (EMW), especially Theorem 3.5, Lemma 2.7 and §§15.2–15.4. The calculations below are my proposed application. The numerical implications and a counting lemma have [Lean checks](Spectral39.lean). The spectral and arithmetic arguments have no end-to-end Lean proof here. The separate [verified bound](scale39.md) uses a different method.

[Ercan's abstract](https://doi.org/10.5281/zenodo.25482904) already announces an exponential product bound at $2^{173}$. The full paper was inaccessible during this investigation. Overlap in proof ideas and precise conventions needs checking. The comparison here trades a weaker exponent for a smaller starting index.

## Proposed statement

Use the [same admissible Lucas pairs](scale38.md#theorem), with roots $\alpha,\beta$ of $T^2-PT+Q$ and $D=P^2-4Q$. Write $A=\max(|\alpha|,|\beta|)$ and $S_n$ for the product of odd primes $p\nmid QD$ dividing $U_n$ exactly once and no earlier positive term. I obtain, subject to the checks above,

$$ n\ge 10^{16}\quad\Longrightarrow\quad \log S_n > \varphi(n)\log A/2000. $$

Here $\varphi$ is Euler's totient. The point of the calculation is that even one simple primitive prime follows when the right side is positive. This leaves the finite range of **indices** from 31 to $10^{16}-1$ for the weaker odd-multiplicity problem. No finite enumeration of coefficient pairs follows from this argument alone.

Set $a=\alpha/\beta$, $h=h(a)$ the absolute logarithmic Weil height, $L=\log n$. We have $h=\log A\ge1/3$. Indeed $\alpha,\beta$ generate coprime ideals (use $P,Q$), so the projective height of $[\alpha:\beta]$ has no finite contribution. If $|Q|\ge2$ then $A\ge\sqrt2$, and for $|Q|=1$ the least admissible modulus is at least the golden ratio. In particular $\log|P|\le h+\log2$, $\log|Q|\le2h$, $\log|D|\le2h+\log8$.

## 1. Remove old ranks cheaply

Take $m$ to be the longest initial product of the distinct primes of $n$ in increasing order such that $k=n/m\ge10^5 L$. The empty product is allowed. Put $H=kh$ and $X=a^k/\zeta_m$, with a fixed primitive $m$-th root of unity. Then $X^m=a^n$. Write $J$ for the primes of $n$ omitted from $m$. We claim

$$\sum_{q\in J}1/q<0.142.$$

If $J$ is nonempty, put $q_0=\min J$. Then $mq_0>n/(10^5L)$ and the product of all other omitted primes is less than $10^5L$. For $L\le100$ this gives $q_0\ge29$ since $23\#=223092870<10^{16}/10^7$ (the primorial multiplies primes through 23). There are at most five omitted primes since $31\cdot37\cdot41\cdot43\cdot47>10^7$. Sum the reciprocals of $29,31,37,41,43$. For $L>100$ use the elementary primorial bound $q_0\#\le4^{q_0}$ and $\log(10^5L)<0.17 L$ to get $q_0>0.58 L$. The sum is at most $(1+0.17L/4)/(0.58L)$ since $\log q_0>4$.

For a common Galois field $E$ as below, measure a finite place by $n_v=[E_v:\mathbb Q_p]/[E:\mathbb Q]$ and use $\nu_v=-\log|\cdot|_v$ with $\nu_v(p)=\log p$. In any sum, a positive valuation contributes $n_v\nu_v$. All bounds are invariant under extension. For $p\nmid 6mQD$ with $X\equiv1$, the order $r$ of $a$ in the residue field is the Lucas rank and $r/\gcd(r,k)=m$. Thus $r\mid n$ with the full prime powers of $n$ at the primes of $m$. If $r<n$, there is a $q\in J$ with $r\mid n/q$. Put $u=a^{k/q}/\zeta_m^{q^{-1}\bmod m}$. Then $u^q=X$ and $u\equiv1$ since both sides of $a^{k/q}\equiv\zeta_m^{q^{-1}}$ lie in the group of $m$-th roots and have equal $q$-th powers. Here reduction is unramified for these elements. Odd-prime lifting gives $\nu_v(X-1)=\nu_v(u-1)+\nu_v(q)$. Summing by $q$ costs at most

$$ \sum_{q\in J} ((k/q)h+\log2+\log q)\le 0.142H+2L, $$

using $h(u-1)\le h(u)+\log2$. This charge includes the case $p=q$.

At $p\mid Q$, $a$ has nonzero valuation so $X$ cannot reduce to 1. At $p\mid 6D$, $p\nmid Q$, the positive part of $\nu_v(X-1)$ is bounded by the positive part of $\nu_v(a^n-1)$. The latter is at most $\nu_v(a^{24}-1)+\nu_v(n)$. Indeed for $p\ge5$ dividing $D$, $a\equiv1$ with valuation of $a-1$ at least $(\log p)/2$. At 2 and 3 the residue order divides 3 and 8 respectively in the quadratic field or its subfields. Raising a unit congruent to 1 to the $p$-th power raises its normalized depth $s$ to at least $\min(ps,1+s)$. Starting at depth at least $1/2$, the factors 4 and 3 in 24 take us strictly past $1/(p-1)$. Apply ordinary lifting to $(a^{24})^n$ and use $a^n-1\mid a^{24n}-1$ locally. This costs $24h+\log2+L$ in total.

At $p\mid m$, $p\nmid6QD$, the $p$-part of $\zeta_m$ has order exactly $p$. The other factors of $X$ are unramified. If $X\equiv1$, its distance from 1 has valuation $(\log p)/(p-1)$ by separating that root from the unramified unit. This costs at most $L$. The total discarded is at most $0.142H+4L+24h+\log2$.

## 2. Force rotation, even for a perfect power

Write $K=\mathbb Q(\zeta_{12})$, $F=\mathbb Q(\sqrt3)$ and $B_0=K(a,\zeta_m)$. Take $E=\mathbb Q(\zeta_{144m},a^{1/144})$, a totally imaginary Galois field since the conjugates of $a$ lie in $\{a,a^{-1}\}$. Its degree is at most $41472m$.

We select branches $y$ with $y^d=X$ and $z^{12}=y$ in $E$. We require $y\in B_0$ and $z\notin B_0$. If $X$ has no twelfth root in $B_0$, use $d=1$, $y=X$. Otherwise take $d=12$. All twelve $y$ now lie in $B_0$. Discard those with a twelfth root in $B_0$.

At most two are discarded. Indeed $[B_0\cap\mathbb Q(\zeta_{144}):K]\le2$, by the cyclotomic intersection formula, squarefreeness of $m$, and $[\mathbb Q(a):\mathbb Q]\le2$. The roots of unity in $\mu_{144}\cap B_0$ therefore have order dividing 24 (the group contains $\mu_{12}$ and its order $s$ satisfies $\varphi(s)\le8$). Two discarded labels give roots whose quotient is in this group. Their twelfth powers differ by at most a sign. Equivalently their labels coincide modulo six. Thus, with $M=\sum_y h(y)$ over retained branches,

$$ 5H/6\le M\le H. $$

For each retained branch there is an automorphism over $B_0$ sending $z$ to $\omega z$ with $1\ne\omega\in\mu_{12}$. This is the reason to discard a branch. In the split coordinates of EMW Definition 15.5, the point $[(z,1)P_0]$ has distinct conjugate directions over $F$. For each embedding, group the conjugate rows by right cosets of the cyclic action (compose each embedding on the right with powers of this automorphism). In each orbit the split ratios are rotated by all powers of a fixed nontrivial root, possibly inverted because of the row swap. Their moduli are constant in the orbit. Consequently the off-diagonal entries of EMW's matrix in Lemma 15.9 vanish. The diagonal entries are both one since complex conjugation pairs a ratio with its inverse conjugate.

**Check at equal moduli.** EMW §15.3 states a modulus condition $M_{\rm EMW}>1$. Here the modulus can equal one. The determinant used in Lemma 15.8 is still nonzero because the point has distinct conjugates over $F$. In the proof of Lemma 15.9 use the exact identity matrix just computed in place of the estimate by $2/M_{\rm EMW}$. In detail the integral representatives with split log norms $T+o(1)$ at infinity exist by approximating an expanding vector by the lattice of integral scalars multiplying a fixed integral representative. The limiting normalized graph matrix is the average of the split row projections times two, hence the identity. With $b_E=[E:F]$, $e=[E:\mathbb Q]$ and band logarithm $B$ this gives $j_\lambda=2T-4B/e+\log(b_E/2)+o(1)$ and $S_v=\frac12\log2+o(1)$ at active flags. The product formula gives $\sum n_v\delta_v=T-h_{\rm sp}+o(1)$. Substituting in EMW (3.6) cancels both $2RT$ and $4RB/e$ exactly. See [the correction](audit40.md). This rederives the upper bound in (15.6) at zero off-diagonal error. In particular it does not require a nonreal point.

## 3. Control the cost at every finite place

For a retained branch let $C_y$ be the sum of positive valuations of $y-1$ at $p\nmid6mQD$ of multiplicity at least two, with the weights above. At these primes $a,y,z$ are unramified units locally, by adjoining roots of units of degree prime to $p$. If $y\equiv1$, exactly one $t\in\mu_{12}$ reduces to $z$. Use the flag of $(t,1)P_0$ over $F$ as in EMW §15.3. It has a primitive basis completion since $\mathcal O_F$ is principal. Unimodularity shows the coordinate $s$ has valuation $c_v=\nu_v(z-t)=\nu_v(y-1)$. Activate just the repeated places, taking $w_v=c_v$ and $d_v=c_v/2$. EMW Lemma 15.12 gives the required first-order bound since $c_v-\log p\ge c_v/2$.

At every inactive place take $c_v=w_v=0$ and a coordinate chart where the ratio $s$ is integral. The following gives a bound on the **total negative first-order allowance** in log units,

$$ D_0=\sum_v n_v(-d_v)\quad\text{over inactive places}\quad
 \le \log(144m)+\log|P|+\tfrac12\log|D|+\log|Q|. $$

Here are details since ignoring these places would make the estimate unreliable. Use $V=\nu_v/\log p$ and EMW Definitions 15.11 and 2.8. Invert $z,a$ together if necessary to make $z$ integral. Write $r=12d$, so $z^{rm}=a^n$ with these orientations. The coordinate $s$ is a fractional linear expression in $z$ with coefficients unramified over the completion of $F$ and unit denominator (the matrix $P_0$ has unit determinant). Thus any nonnegative defect bound transfers by Lemma 15.12.

* When $p\nmid Q$, $a$ is a unit and satisfies the monic equation $T^2-(P^2/Q-2)T+1=0$. Substitution of its bracket lift and division by $\xi$ costs no denominator before division by the derivative, since the difference lies in the integral kernel of $\theta$. The derivative has valuation $V(P)+V(D)/2$ by $a-a^{-1}=\pm P\sqrt D/Q$. Powers preserve that defect. Transferring to $z$ costs at most $V(rm)$ by the first-order expansion of $z^{rm}$ as in EMW (15.13), since $z$ is a unit.
* When $p\mid Q$, the original roots split over $\mathbb Q_p$ by Hensel lifting from $0,P$. Thus $a^n$ is unramified and integral in the chosen orientation. Take its canonical integral lift and the $(rm)$-th power of the bracket of $z$. Both have Gauss valuation $rm V(z)$. Division of the difference by $\xi$ gives valuation at least $rm V(z)-g_0$ with $g_0\le1$. Division by $rm\,z^{rm-1}$ leaves at least $V(z)-1-V(rm)$. Allow $1+V(rm)$ here.

Use $r\mid144$ and sum. These bounds work for each embedding inducing the place. Only finitely many allowances are nonzero.

Choose EMW Definition 3.6 with $b=\sqrt3$, $R=7/\sqrt3$, $Y=2-2/\sqrt3$, $B=\log8$ and $\Theta=-0.962$. Write $u=h(y)$. The split height is at most $u/12+\frac12\log2$. By the determinant bound of Lemma 15.8 each line receives weight at most $u/12+\log2$. If the stability margin is at most $R/2$, we have $C_y\le u/6+2\log2+R$. Otherwise apply Theorem 3.5 with the frame computation above. At active places the net gain after flag cost is $Yc_v$ by Lemma 15.10 with ratio $1/2$. At inactive places it is $Rd_v$. Hence

$$
 Y C_y\le R(2h_{\rm sp}+\log(b_E/2)+D_0+B+2D_F+4\Theta)
 \le R(u/6+19+2L+4h)+6 .
$$

Here $2D_F=\log12$ and $R(B+2D_F+4\Theta)<3$. Since $R<4.05$, $Y>0.845$, in either case

$$ C_y\le0.8u+100+10L+20h. $$

## 4. Average the archimedean loss before bounding it

The full finite positive valuation sum of $y-1$ is $h(y-1)$ less the archimedean average of $\log^-|1-y|$, where $\log^- t=\max(0,-\log t)$. Also $h(y-1)\ge h(y)-\log2$. At each embedding, take all $d$ roots for an upper bound on the loss. Invert them simultaneously if they have modulus greater than one. This can only increase the loss. By the factorization of $1-X$, the total is at most $(d-1)\log2+\log^-|1-X'|$ for the corresponding orientation $X'$.

At real $a$, in that orientation $|1-X'|\ge1-|a'|$, where $a'$ is $a$ or its inverse with modulus less than one. The product formula for $1\pm a'$ and degree at most two give a loss at most $2(h+\log2)$.

At nonreal $a$ we have $|a|=1$. Conditional on the image of $a$, the primitive $m$-th roots in the orbit of $\zeta_m$ are equiprobable and number at least $\varphi(m)/2$. At most one lies within distance $1/m$ of $a^k$ by chord spacing. At the exceptional root,
$$ |1-X|\ge |1-a^n|/m. $$
Consequently the average is at most $L+(2/\varphi(m))\log^-|1-a^n|$. This averaging is essential when $m$ is large.

Use Baker–Wüstholz in the form of [Voutier, Lemma 7](https://arxiv.org/pdf/1201.6659#page=10) on $n\log a-2j\log(-1)$, choosing the nearest $2\pi j$ to $n\arg a$. The form is nonzero, has modulus at most $\pi$, and the coefficients have size at most $2n$. If $j=0$, the same estimate follows directly from $|1-a|\ge\exp(-2(h+\log2))$ and $|n\log a|\ge|1-a|$. Otherwise take $r=D_{\rm field}=2$, $h'(a)\le 5h$ and $h'(-1)<1.58$. The constant multiplying $h\log(2n)$ is at most $18\cdot6\cdot8\cdot64^4\log(8)\cdot5\cdot1.58$. Using the chord lower bound $2/\pi$ times the angle, we get
$$ \log^-|1-a^n| < 2.5\cdot10^{11}hL. $$

The exceptional loss divided by $H$ is at most $5\cdot10^{11}(m/\varphi(m))L/n<0.017$. Indeed, up to $L=100$ the first 30 primes have product greater than $e^{100}$ and their product of $p/(p-1)$ is below 9. Use the decrease of $L/e^L$ and $\log(10^{16})<37$. For $L>100$ use
$$
 m/\varphi(m)=\prod_{p\mid m}(1-p^{-2})^{-1}\sum_{j\mid m}1/j
 \le2(1+L)
$$
by squarefreeness and $\sum_{j\ge1}j^{-2}<2$. Now $L(1+L)e^{-L}$ decreases. These bounds also cover $m=1$.

## 5. Surviving mass

Let $S$ be the retained finite mass at $p\nmid6mQD$ of multiplicity one with rank $n$, and $C=\sum_y C_y$. For integral unit branches the positive valuations sum to at most those of $X-1$ by factoring over all branches. Nonunit branches contribute zero at places of $Q$. Combine §§1 and 4, including the $d\log2$ height adjustment. This gives
$$
 M\le S+C+(0.142+0.017)H+30+5L+34h,\qquad
 C\le0.8M+12(100+10L+20h).
$$
The constant and linear errors total at most $1500+140L+300h<0.006H$ by $h\ge1/3$, $L>36$, $k\ge10^5L$. Since $M\ge5H/6$, we have
$$ S>(1/6-0.142-0.017-0.006)H>0.001H. $$

At a surviving place the other branches are distinct modulo $p$. Thus $X-1$ has valuation exactly $\log p$, and so does $a^n-1$ since $p\nmid m$. This is exactly $p\parallel U_n$ by the unit denominator in Binet's formula. For any such rational $p$, at most a fraction $2/\varphi(m)$ of places by weight can have $X\equiv1$. To see this, fix a place over $p$ and count the embeddings into its algebraic closure. Given the image of $a$, at most one image of $\zeta_m$ works since distinct $m$-th roots have distinct reductions. The same orbit count as in §4 applies. Hence
$$
 \log S_n\ge\tfrac12\varphi(m) S> \varphi(m) k h/2000 \ge \varphi(n)h/2000.
$$

## Review and replication

The highest-risk steps are the application of EMW to the rotated frame at modulus one, the simultaneous first-order estimates at inactive primes, and the two conditional orbit counts. They are written out to allow independent scrutiny. The use of the twelve directions and the local defect calculus comes from EMW. Compare also [Pham's work on Kummer covers](https://github.com/robertkohahimn/cyclotomic-hexagonal-kummer). Priority for the variant here has not been established.

Run **python3 audit39.py** and **lean Spectral39.lean** using the [build environment](scale39.md). The Lean statements prove the label count from the congruence, the single-branch numerical implication from its cost inequality, and the last positive margin from the displayed budgets. They do not assert that the arithmetic inputs hold. See the [search notes](literature39.md) for the comparison with existing results.

The independent arithmetic script also checked 340,154 cyclic rank and split choices, including 336,469 old ranks. It tested the small and discriminant prime allowance on 84,816 combinations using the integer numerator of the norm of $a^j-1$, computed by the companion recurrence. Those finite tests can expose mistakes in the reductions. They cannot certify the spectral input or a uniform bound.
