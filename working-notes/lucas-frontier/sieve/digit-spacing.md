# A common restriction on all the digits of a returning angle

**Proof draft for review.** Let $P,Q$ be coprime nonzero integers with $P^2<4Q$ and nontorsion root ratio. In $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$ suppose $q$ is an odd prime outside $Q(P^2-4Q)$ first dividing at $H=2^c h$, $h$ odd. Write $a=\operatorname{rad}(h)\ge5$, with no further size restriction on $q$. At $n=Hq^B$ we want a new prime of odd valuation outside the discriminant.

Use [the retained conductor](power-centers.md#1-one-normalization-for-all-coefficients)
$$
 D=hq^b,\quad t=2^{\max(c-1,0)}q^{B-b},
 \qquad b=B-[Q\equiv2\pmod4\text{ and }c\le1].
$$
Take $b\ge2$. Put $\theta=\arccos(|P|/(2\sqrt Q))/\pi$ and $\rho=\|t\theta\|$ for $c=0$, $\rho=1/2-\|t\theta\|$ otherwise. Here $\|\cdot\|$ measures distance to the nearest integer.

**Claim.** Freeze the tail $r=\{q^{b-1}\rho\}$. At a missing witness the first $b-1$ base-$q$ digits of $\rho$, folded by $j\mapsto\min(j,q-1-j)$, must **all** belong to one set depending only on $h,q,b,r$ and the reference choice below. For every positive integer $L$ with $L<q$ its size is at most
$$
 1+\frac{q-1}{2L}+a\sum_{d=1}^{L-1}2^d d(d-1).
$$
Thus uniformly there are $O(q/\log(q/a))$ possibilities per digit, by taking $L$ of order $\frac12\log_2(q/a)$ for large $q/a$ and using the trivial bound otherwise. The [quarter tests](return-quarters.md) alone give only a constant factor reduction where they apply. No rank, angle or support-size test enters the new count. There is no saving asserted for bounded $q/a$.

For fixed reference and parameters the necessary test cuts out a set of angles $\rho$ of Lebesgue measure at most
$$
 \min\{1,\ (C/\log(q/a))^{b-1}\}
$$
for an absolute $C$. Indeed, for fixed tail each folded digit has at most two lifts, then integrate over tails with the factor $q^{1-b}$. This concerns continuous angles. It does **not** bound the fraction of Lucas sequences that fail or exclude any particular algebraic angle by measure alone.

For instance, take $q=46489$ returning from $H=13$, as in [the two-multiplier example](two-multipliers.md), but with no restriction on $|P|/\sqrt Q$. With $L=4$ the bound gives $1+5811+13(8+48)=6540$ folded possibilities out of $23245$, for **every** tail. The corresponding continuous bound is $(13080/46489)^{b-1}$. These are upper bounds on this one necessary test. The [separate full-rank argument](period-switch.md) actually eliminates this prime for every tail. Even a single surviving digit could repeat indefinitely.

![The isolated exponent can meet another exponent only at a root of a polynomial.](digit-spacing.svg)

## 1. Keep the entire crossing equation

Use binary bits. Set $K=\lfloor D\rho\rfloor$ and
$$
 Y(y)=\sum_{|j|\le K,\ j\equiv y\bmod q}[(j,a)=1],\qquad y\in\mathbb F_q .
$$
It is even, with $Y(0)=0$ by pairing. For the reference $T$ of [the normalization](power-centers.md#1-one-normalization-for-all-coefficients) use the analogous $Y_0$ with $\rho$ replaced by $u=0,1/6$ or $1/3$. Complete periods of $aq$ contribute evenly in the symmetric sum, and reflection folds the residual cutoff. Thus $Y$ is unchanged if $K$ is replaced by
$$
 z=\min(K\bmod aq, aq-1-(K\bmod aq)).
$$
This depends only on the tail since $aq\mid hq$.

Write $c_i$ for folded digit $i$, $1\le i<b$, and $c_0=\lfloor qu\rfloor$. Then for every $x\ne0$
$$
 \sum_{l=1}^{c_i}Y(lx)=w+\sum_{l=1}^{c_0}Y_0(lx),\tag{1}
$$
where $w$ is the sum of $Y+Y_0$ over opposite pairs of nonzero residues. In particular the right side is fixed.

Here are the details of the arithmetic input. At failure, the [normalized element](power-centers.md#1-one-normalization-for-all-coefficients) is one modulo four, and has odd valuation only at the old place over $q$, with sign word the sum of the prefixes for $\rho,u$ up to complement. Put $M=hq^{b-i}$ and $m=qM$. Take $R_\pm=1\pm t'M$ with $t'$ even, $x=-1/t'\bmod q$. Use the real units $E_R(\zeta_m)=\zeta_m^{(1-R)/2}(1-\zeta_m^R)/(1-\zeta_m)$, also valid at negative $R$. They reduce to one at the old place since $\zeta_m$ there has order $h$. Thus both sign pairings vanish by reciprocity, as in the [crossing argument](return-quarters.md#3-two-lists-of-crossings-at-every-level). A full word pairs trivially since the permutation sign of multiplication on the units of $m$ is even (its group has noncyclic Sylow two subgroup).

At each positive prefix entry $j$ prime to $D$, the two base floors $\lfloor\pm t'j/q\rfloor$ sum to $-1$. Adding $j/m$ to their arguments adds one count per height $l$ with $1\le l\le j/M$ and $j\equiv\pm lx\bmod q$, respectively. In each nonzero class the positions before $lM$ have even total since $aq\mid M$ and $\varphi(a)$ is even. Thus the two crossings together give $Y(lx)$ for each $l\le q^i\rho$, with multiples of $q$ ignored. Complete $q$-blocks cancel and the last block folds by evenness, giving $c_i$. The reference works identically, since its corresponding folded digit is always $c_0$ by $q\equiv\pm1\bmod6$. The base floors contribute exactly $w$. This proves (1).

## 2. Why the moving word cannot be constant off zero

On $1,\ldots,q-1$ the lifts $j=y+kq$ between $-z$ and $z$ have at most three intervals of fixed $k$-range. By [the return congruence](period-switch.md#1-the-extra-room) a failure requires $q\ge4a-1$ since $B\ge2$. Thus one contains $a$ consecutive positions, on which the sum is even by the coprimality filter. This rules out constant one.

If $Y=0$, difference by step $a$. This leaves just the two strips
$$
 [-z,-z+a-1],\qquad [z+1,z+a],
$$
each restricted to integers prime to $a$. Their residues modulo $q$ must coincide. All matches lift by the same translation $mq$, since the strip lengths are $a$ and $2a<q$. Modulo $a$ the translation preserves the unit set, forcing $a\mid m$ by reduction at each prime of $a$. The ranges give $m=0$ or $a$. In the first case, if $z\ge1$ the first strip contains a negative unit (use $-1$ if $z<a$, otherwise a complete negative block), impossible in the second. In the second case, if $z<(aq-1)/2$, the translated first strip starts above $(aq-1)/2$, whereas the second contains a unit at or below this midpoint. Indeed the midpoint is a unit, and if it lies past the strip then the whole strip is available.

Both endpoints $z=0,(aq-1)/2$ are impossible by [the inertia comparison](power-centers.md#2-isolating-the-short-interval) at the further retained conductor $aq$. Its folded prefix is precisely the one through $z$, by taking the distance of $(D/(aq))\rho$ to the nearest integer. The sampling factor remains odd relative to $t$, the parity normalization remains allowed, and $a\ge5$. A constant prefix equals the zero or half center on unit pairs, contradicting the Legendre variation in the identity class. This use of the old place is essential.

## 3. A short gap forces a sparse array to cancel

Take two solutions of (1) differing by $d$, with smaller one $s-1$. Then
$$
 \sum_{j=0}^{d-1}Y((s+j)x)=0\quad\text{for every }x .
$$
Work in $\mathbb F_2[Z]/(Z^q-1)$ with $F(Z)=\sum_y Y(y)Z^y$. Put $C(Z)=(1+Z^a)F(Z)$, supported on at most $2a$ exponents by the strip computation. Some exponent $e$ in its support is outside $\{0,a\}$. Otherwise $C(1)=0$ forces $C=0$ or $1+Z^a$, and $F$ or $F+1$ has coefficients invariant under the generating step $a$, contrary to §2.

Changing variables in the gap equation gives $\sum_j F(Z^{1/(s+j)})=0$, with exponents computed modulo $q$. Multiply by all the corresponding factors $1+Z^{a/(s+j)}$. The resulting zero has at most $2a d 2^{d-1}$ terms before cancellations. Their exponents are evaluations at $X=s$ of the rational functions over $\mathbb F_q$
$$
 \frac{e'}{X+j}+\sum_{i\in I}\frac{a}{X+i},
 \qquad e'\in\operatorname{supp} C,\qquad I\subseteq\{0,\ldots,d-1\}\setminus\{j\}.
$$
The term $e/X$ occurs once as a formal function. Its residue at zero forces $j=0,e'=e$, and the other poles force $I$ empty. Yet it must cancel at $s$. Each possible partner gives a nonzero polynomial of degree at most $d-1$ on clearing the common denominator, so there are at most $a2^d d(d-1)$ possible starts. We never divide by a zero divisor in the binary ring.

Order all solutions of (1). Gaps at least $L$ number at most $(q-1)/(2L)$. Sum the bound for shorter gaps to obtain the claim. The method does not exclude an isolated admissible digit or a repeated string of one such digit.

[The audit](audit_digit_spacing.py) checks the two-strip argument, gap bound and paired crossing floors on small inputs. This draft has no Lean verification. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument and computations.
