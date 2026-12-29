# Recovering the entire cutoff at a prime power

Proof draft awaiting independent review. Ian Doxsee used Astra 6.3 extensively. This note uses the comparison of [angle-lock](angle-lock.md) §1, the prefix theorem of [dyadic](dyadic.md) and the two reference results of [thirds](thirds.md) and [sixths](sixths.md). No sign-rank hypothesis is required.

**Claim.** Take coprime nonzero $P,Q$ with $P^2<4Q$ and nontorsion root ratio. Let $q\ge7$ be prime, $N=q^e$, $e\ge1$, and $n=N$ or $2N$. Put
$$
 \rho=\theta/\pi\text{ or }1/2-\theta/\pi,\qquad
 \theta=\arccos(|P|/(2\sqrt Q)),
$$
in the same order. Set $K=\lfloor N\rho\rfloor$. If a witness at $n$ is absent, then

* for $P$ even or $4\mid Q$, $K=0$ or $(N-1)/2$;
* for $PQ$ odd, $K=\lfloor N\rho_0\rfloor$.

Here $\rho_0=1/3$ if $s'Q\equiv1\pmod4$ and $1/6$ otherwise, with $s'=1$ at $N$ and $-1$ at $2N$. Thus **for any fixed sequence in these classes, every sufficiently large prime power with base at least seven gives witnesses at both indices**. In the odd case it suffices that $N>1/|\rho-\rho_0|$. In the first case it suffices that $N>1/\min(\rho,1/2-\rho)$. The excluded class $Q\equiv2\pmod4$ has a different reference and its own argument in [digits](digits.md).

The idea is to test a unit close to one and another close to twice that unit. The first test reads the leading digit. The second reads the same digit rounded to the nearest integer. Both calculations use just the last digit of the cutoff as a weight. Symmetrizing the two tests pins down the leading digit. Keeping the original unsymmetrized test rules out reversing the remaining digits.

## 1. What is known at the last digit

Write $K_0=\lfloor N\rho_0\rfloor$, with $\rho_0=0$ in the first case. For each $m=q^i$, $1\le i\le e$, let $J$ be $K$ reduced modulo $m$ and then folded by replacing a residue $u$ above $(m-1)/2$ by $m-1-u$. Define $J_0$ likewise from $K_0$. Then $J_0=\lfloor m\rho_0\rfloor$ because $q^{e-i}\equiv\pm1\pmod6$.

For a cutoff $j$ in the lower half of $m$, put
$$
 L_m(j,r)=\sum_{1\le z\le j,\ q\nmid z}\lfloor rz/m\rfloor\pmod2 .
$$
The comparison at failure gives a bit $E$ such that for every odd positive $r$ prime to $q$,
$$
 L_m(J,r)+L_m(J_0,r)=E\lambda(r), \qquad (-1)^{\lambda(r)}=(r/q). \tag{1}
$$
Indeed use the unit $E_r(\zeta_m)$ in the top field as in [angle-lock](angle-lock.md) §1. At the possible old place over $q$ it reduces to $r$, independently of $m$. Each full set of opposite pairs contributes the Legendre bit by the sign of multiplication on the cyclic unit group modulo $m$, and the relative degree to the top field is odd. The references in these classes are taken in the top field and have exactly the signs used in that comparison. The unit's sign bit at position $z$ is $\lfloor rz/m\rfloor-\lfloor z/m\rfloor$ modulo two, periodic modulo $m$ and invariant under negation. Thus complete $m$-blocks vanish by pairing, and the remaining part folds as stated. The bit $E$ includes the possible full-set contribution.

Put $h=(q-1)/2$, $s=\lfloor q/3\rfloor$ and $t=\lfloor q/6\rfloor$. At $m=q$ the prefix results already force folded equality with $s$ or $t$ in the odd case, so $E=0$. For zero reference the folded length is 0 or $h$, giving $E=0$ or 1 respectively. For every higher level $m$, if $b=J\bmod q$, its fold is precisely this same last digit, since $m-1\equiv-1\pmod q$.

## 2. Two tests for the first digit

Take $m=q^i$ with $i\ge2$, and set $D=m/q$. Write
$$
 d=\lfloor J/D\rfloor,\quad l=\lfloor J/D+1/2\rfloor,\quad
 A_b(y)=[1\le y\bmod q\le b],\quad H(y)=[y\bmod q>h].
$$
Use subscripts zero for the reference data. For nonzero $x\bmod q$, put
$$
 S_d A(x)=\sum_{u=1}^d A(ux),\qquad
 O_l A(x)=\sum_{u=1}^l A((2u-1)x/2).
$$
The key identities, each **modulo constant functions of $x$**, are
$$
 S_d A_b+S_{d_0}A_{b_0}=E\lambda,\qquad
 O_l(A_b+H)+O_{l_0}(A_{b_0}+H)=0. \tag{2}
$$

Here are details of the projection, since a missing Legendre bit would change the conclusion. Take $x=-1/a$ modulo $q$ with $a$ a positive even lift, and $r=1+aD$. In (1) at $r$, the base floors $\lfloor az/q\rfloor$ over both prefixes sum to $E\lambda(a)$ plus a constant. Indeed use the unit with multiplier $a+q$ at level $q$; the difference consists of $z+\lfloor z/q\rfloor$ independent of $a$. Folding $J,J_0$ again at $q$ leaves exactly the data of (1) there. The right side at $r$ is zero. The extra crossings are
$$
 \lfloor rz/m\rfloor-\lfloor az/q\rfloor
 =\sum_{1\le u\le z/D}[z\equiv ux\pmod q].
$$
For each $u$ the start $uD$ is on a block boundary since $q\mid D$. Every complete block of $q$ contributes one at that nonzero residue, so only $A_b(ux)$ can vary. As $\lambda(a)=\lambda(x)+\lambda(-1)$ this proves the first identity.

Add (1) at $r$ and $2r+m$. The extra integer $z$ is fixed, the two base floors have Legendre bits adding to a constant, and the two right sides are constant as well. Even crossing heights cancel exactly. Odd height $2u-1$ starts at $(2u-1)D/2$, with integer part congruent to $h$ modulo $q$ because $D/q$ is odd. Its residue is $(2u-1)x/2$. Truncating the start and end blocks contributes $A_b+A_h$, which equals $A_b+H$ modulo constants. This works even if the two ends lie in the same block. There are $l$ such heights, proving (2).

## 3. Zero reference

Write $J_3(y)=\lfloor3y/q\rfloor-\lfloor y/q\rfloor\bmod2$. Then
$$
 H(3y)+H(y)=J_3(2y).
$$
Thus if $S_d H$ is constant or differs from $\lambda$ by a constant, its difference under tripling is constant. The dyadic prefix theorem forces $d=0$ or $h$. Moreover $S_h H=\lambda$ by Gauss's lemma, so the two alternatives are distinguishable.

When $E=1$ the last digit is $b=h$ and $A_b=1+H$. The first identity of (2) forces $d=h$. When $E=0$ the last digit is $0$ or $q-1$, so $A_b$ is constant and $O_l H$ is constant. Tripling now gives constant $J_3$ sums on $1,3,\dots,2l-1$. The full list through $q-2$ represents all opposite pairs, and the remaining terms reflect to $2,4,\dots,2(h-l)$. The same prefix theorem gives $l=0$ or $h$. But $O_h H=S_h H(-x)$ as functions evaluated at $x$, since $(2u-1)/2$ runs through $-h,\dots,-1$. This is nonconstant. Hence $l=0$.

These conclusions hold at **every** level. Write $J_i$ for $J$ at $m=q^i$. If $E=0$, $J_i<D/2$ for $i\ge2$, hence $J_i=J_{i-1}$, starting at $J_1=0$. If $E=1$, $J_i=hD+u$ with $0\le u\le(D-1)/2$, so $u=J_{i-1}$, starting at $J_1=h$. Thus $J_e=K$ is exactly the claimed endpoint.

## 4. The two odd references

For $c\le h$ write $B_c(y)=[\min(y\bmod q,-y\bmod q)\le c]$ on nonzero residues. For either orientation $b=c,q-1-c$,
$$
 A_b(y)+A_b(-y)=B_c(y).
$$
In the one-third case $c=s$ and $B_s=1+J_3$. Add the first equation of (2) at $x$ and $-x$. This kills the constant, and $E=0$. Consequently $J_3$ sums over the gap between $d$ and $d_0=s$ are constant. The one-third result gives $d=s$.

For the one-sixth reference, $c=t$ and
$$
 B_t(y)=1+J_3(y)+J_3(2y).
$$
If $d\le s$, add the **first** equation at $x$ and $-x$. This makes the sum of $J_3(ux)$ over the gap between $d$ and $d_0=t$ invariant under $x\mapsto2x$. Both endpoints are in the lower third. The [two-prefix argument](dyadic.md#lower-third) separates any two distinct such endpoints by comparing one with an inverse power of two, so $d=t$.

If $d>s$, add the **second** equation at $x$ and $-x$. Since $H(y)+H(-y)=1$, the two ones cancel. On functions invariant under negation $O_l$ is the sum over the last $l$ of $1,\ldots,h$. Thus
$$
 P(x)=\sum_{h-l<u\le h-l_0} J_3(ux)
$$
satisfies $P(x)=P(2x)$. But $h-l_0=s$, since $l_0$ is the nearest integer to $q/6$, and $0\le h-l<s$ by $l\ge d>s$. This contradicts the same lower-third argument. In both branches only doubling invariance is used. It would be unjustified to infer constancy on all multipliers.

## 5. Why no digit can flip

At each level we now have $d=d_0=c$ for $c=s$ or $t$. Suppose the last digits have opposite orientations, $b=q-1-b_0$. Then $A_b+A_{b_0}=1+B_c$, so the **unsymmetrized** first identity of (2) makes $S_c B_c$ constant. For $c=s$ this says $S_s J_3$ is constant, impossible by the dyadic prefix theorem. For $c=t$ it says
$$
 (S_t J_3)(x)+(S_t J_3)(2x)=\text{constant}.
$$
The constant is zero by taking $x=1$, since $2t\le s$. This again contradicts the dyadic theorem, which detects a difference between multiplier one and some inverse power of two. We conclude $b=b_0$ at every level.

Finally induct on $i$, starting with the folded equality at $q$. At $m=q^i$, reduce $J$ and $J_0$ modulo $D=q^{i-1}$. Their folds are equal by induction, so the two remainders are equal or sum to $D-1$. In the second case reduction modulo $q$ gives $2b\equiv-1\pmod q$ since $b=b_0$, impossible as neither orientation of $c$ is $h$. Thus the remainders agree, and the quotients $d,d_0$ agree as well. At $m=N$ this gives $K=K_0$.

## 6. Including bases three and five

Now let $q=3$ or $5$, $e\ge2$. We use only the signature calculation of [the powers of three note, §1](../interval/odd.md) and [the powers of five note](../interval/five.md), independent of their real-root arithmetic applications. The conjugates of $\xi_N=\zeta_N+\zeta_N^{-1}$ span every binary sign pattern at the real places. These signatures are available in (1) at $m=N$. Indeed $E_{N+2}(\zeta_N)=\zeta_N^{(N-1)/2}+\zeta_N^{(N+1)/2}$ is a conjugate, and $E_r(\zeta_N^u)=E_{ru}(\zeta_N)/E_u(\zeta_N)$ for odd lifts.

The arithmetic comparison at the top still holds. A prime of the odd-coefficient reference $-1\pm\xi_N$ forces reduced order dividing six, so it can only lie over $q$. An index prime two is impossible because $N>3$. For $q=3$ a boundary at $N/3$ is not a unit position and does not affect any sign. No folding to smaller levels is needed.

The vector formed by the two prefix indicators on unit positions plus $E$ times the all-ones vector is orthogonal to all these signatures by (1), since each full sum equals the Legendre bit. Therefore the vector vanishes. At zero reference the only possibilities are again $K=0,(N-1)/2$. At the nonzero references the prefix through $K_0$ contains position one and omits the last unit, so the two nested prefixes cannot be complements. Their sets of unit positions are identical. Two consecutive integers cannot both be divisible by $q$, giving $|K-K_0|\le1$. In particular $N>2/|\rho-\rho_0|$ excludes failure for odd coefficients in these two towers.

## Verification status

Run `python3 -B audit_lifted_digits.py` with no external dependencies. For odd prime powers $q^i<1600$, $i\ge2$, the script tests 24,738 cutoff, reference and Legendre-bit triples against every odd unit multiplier at the top level. It separately checks 74,408 evaluations of the two crossing identities against the unreduced floor sums. It tests the reduced leading and trailing digit conditions in 152,647 cases over primes from 7 through 397. These checks concern the sign equations, independently of their derivation from reciprocity. This note makes no Lean or priority claim.

As an independent check, `python3 -B audit_lifted_lucas.py` uses exact integer arithmetic on 80,760 sequence-index pairs with $Q\le100$ and odd prime powers $7\le N<256$, in the coefficient classes of this note. It tests whether the part of $|U_N/U_{N/q}|$ or $|V_N/V_{N/q}|$ coprime to $q$ is a square. This detects absence of a witness by cyclotomic reduction, since no other old prime is possible. To avoid numerical angles, count sign changes from $U_1$ through $U_N$ to obtain $\lfloor N\theta/\pi\rfloor$. The sign of $U_NV_N$ then distinguishes the two halves of the remaining turn. All four missing-witness cases passed the cutoff test. For example, $P=5$, $Q=21$ gives $U_7=83^2$ with both cutoffs equal to two. This illustrates why the angle bound depends on the coefficients.
