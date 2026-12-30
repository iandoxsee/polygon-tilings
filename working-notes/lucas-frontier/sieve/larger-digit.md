# Reading both exponents at the larger prime

**Proof draft.** Let $P,Q$ be odd coprime integers, $P^2<4Q$, and assume that the ratio of the roots of $X^2-PX+Q$ is not a root of unity. A witness is a prime outside $P^2-4Q$ dividing $U_n$ to odd order at its first occurrence, for $U_0=0,U_1=1,U_{i+2}=PU_{i+1}-QU_i$.

Take primes $7\le p<q-2$, $q>73$. Assume
$$
 q\not\equiv\pm1\pmod p,\qquad q\equiv3\pmod4,\qquad
 2\in\pm\langle p\rangle\pmod q .
$$
At $q$ assume **one** of these:

* a power of 2 is $-1$ modulo $(q-1)/2$,
* full unit signature span as in [the anchor argument](anchored-powers.md),
* $(q-1)/t_q\ge128$ for the [ordinary signature period](sparse-steps.md#2-the-period-from-a-single-prime).

For $N=p^a q^b$, **every $a\ge1$ and $b\ge2$**, there is a witness at $N,2N$ whenever $N>4\pi Q$. There is also a witness at $n=2^cN$, $c\ge2$, whenever $n>24\pi Q$.

This uses no signature or order test at $p$, no upper limit on either prime and no lower bound on their ratio apart from excluding twins. For instance $p=149,q=163$ qualify. In fact 149 has order 162 modulo 163 and $2^{27}=-1\bmod81$. The crucial distinction from [testing one digit at a time](anchor-digits.md) is that a repeated $q$ gives a measurement with resolution $1/q$ **even when the exponent we are raising belongs to $p$**. The orientation of the two last residues supplies the missing initial congruence.

![One measurement at q reads a lift by p](larger-digit.svg)

## 1. What survives projection

Suppose a witness is absent at $N$ or $2N$. Keep the notation and arithmetic hypotheses of [the prime-power calculation](anchored-powers.md#1-from-a-missing-witness-to-equal-sets), with $d=3$ or 6. At every divisor $m$ of $N$ containing both primes, write $K_m$ for the lower fold of the actual cutoff, $R_m=\lfloor m/d\rfloor$ for that of the reference. Their difference on unit pairs is orthogonal to all sine signatures at $m$. Write $h=(q-1)/2$, $s=\lfloor q/d\rfloor$, $t=\lfloor q/(9-d)\rfloor$.

At $q$ the projected difference is zero. The first two tests give this directly. For the third, on the nonzero residues the difference has form
$$
 Y=f_I+f_s+T_p(f_J+f_s),\qquad T_p f(x)=f(x/p)
$$
where $f_j=[|x|_q\le j]$ uses least absolute residues. By the period calculation it has at least 128 multiplicative symmetries counting both signs. Extend to zero by the same expression. Taking additive differences at steps 1 and $p$ uses a kernel of support at most four and leaves at most sixteen positions. Indeed for each interval the difference on its own step has at most two changes, doubled by the other difference. Thus [the sparse array lemma](sparse-steps.md#1-a-sparse-array-lemma) gives constancy off zero since $2\cdot4\cdot16=128$. The signature of $-1$ has odd weight since $h$ is odd, so the constant is zero.

For now suppose $p\not\equiv\pm5^{\pm1}\bmod q$. The [moment argument](anchored-powers.md#2-the-first-digit-at-q) now gives, for **every** such $m$,
$$
       K_m\bmod q,\qquad \lfloor K_m/p\rfloor\bmod q
       \quad\text{both belong to}\quad\{s,q-1-s\}. \tag{1}
$$
Indeed projection to $q$ is transitive and the two reference lengths always fold to $s$. The other exclusions $p\not\equiv\pm2^{\pm1}\bmod q$ follow from $q>p+2$ and the exclusion of $q=2p\pm1$. There is as yet no assertion that the two orientations agree.

## 2. The leading digit without a lower lift

Let $m=qW$, $pq\mid W$. Put
$$
 D=\lfloor K_m/W\rfloor,\qquad B=h-\lfloor K_m/W+1/2\rfloor.
$$
The reference gives $(s,t)$. For $L=K_m,R_m$ define
$$
 A_L(y)=[y\le L\bmod q]+[y/p\le\lfloor L/p\rfloor\bmod q],\qquad
 C(y)=[y\le h]+[y/p\le h]
$$
on nonzero residues, taking least positive representatives. In this section write $A=A_{K_m}, A_0=A_{R_m}$. By (1)
$$
          A(y)+A(-y)=A_0(y)+A_0(-y)= f_s(y)+f_s(y/p).
$$
This suffices for the [two crossing tests](anchor-digits.md#2-one-lift), even though $K_W=R_W$ has **not** been assumed. More explicitly, both expressions
$$
 \sum_{i=1}^D A(ix)+\sum_{i=1}^s A_0(ix),
 \qquad
 \sum_{i=B+1}^h (A+C)(ix)+\sum_{i=t+1}^h (A_0+C)(ix)
 \tag{2}
$$
are constant over nonzero $x$. To check this, take slopes $1+aW$ and $2(1+aW)+m$ with $a$ positive even, $x=-1/a\bmod q$. The base floor parities on the difference are fixed since the residue counts at opposite classes agree modulo two by (1). For fixed nonzero residue $y$ the count of units through $L$ is $A_L(y)$ up to a constant by deleting multiples of $p$. Each complete $W$ block contributes evenly. First crossings start on block boundaries. Adding the two tests cancels even crossings and the odd heights start after half blocks, whose count is $C(y)$ up to constants. Their positions $(2i-1)/2$ run through the negatives of the last $h-B$ or $h-t$ representatives, so negate $x$ in the second formula.

Put $H_j(x)=\sum_{i=1}^j f_s(ix)$. Add each equation at $x$ and $-x$. Since $C$ is even,
$$
                     H_D+H_s,\qquad H_B+H_t
$$
are invariant under $p$, hence under doubling. This forces $D=s$, $B=t$, as we now show.

Write $z=\lfloor q/3\rfloor$, $J(x)=[q<3(x\bmod q)<2q]$. On nonzero residues, $f_s=1+J$ for $d=3$ and $f_s(x)=1+J(x)+J(2x)$ for $d=6$. For either gap $(D,s)$ or $(B,t)$, the sum of $J(ix)$ over indices strictly above the lesser endpoint and through the greater must therefore be invariant under doubling. In the sixth case we first get invariance under quadrupling, equivalent since the group of opposite pairs has odd order.

When both endpoints are at most $z$, the [lower-third dyadic test](dyadic.md#lower-third) forces equality. If $D$ and $B$ are both at most $z$ this finishes. If $D>z$, then $B\le h-D<z$, so $B=t$. But $D+B$ and $s+t$ both lie in $\{h,h-1\}$, so the first gap has length at most one. A single term $J(ix)$ is not invariant under doubling: multiplication by 2 cannot preserve the first $z$ pairs since $2z>z$ and $q-2z>z$. Thus $D=s$. The argument for $B>z$ is identical with the two gaps exchanged.

## 3. Orientations and precision

With $D=s$, the first equation of (2) asserts constancy of $\sum_{i=1}^s(A+A_0)(ix)$. Each orientation difference in (1) contributes $1+f_s(y)$ or $1+f_s(y/p)$ to $A+A_0$. If just one differs, $H_s$ is constant. If both differ, $H_s(x)+H_s(x/p)$ is constant, necessarily zero by summing on the odd-order group of pairs. Thus in either case $H_s$ is invariant under doubling. The preceding lower-third test for the gap $(0,s)$ rules this out. Therefore
$$
 K_m\equiv R_m\pmod q,\qquad
 \lfloor K_m/p\rfloor\equiv\lfloor R_m/p\rfloor\pmod q.
$$
These imply $K_m\equiv R_m\bmod pq$, since their remainders modulo $p$ must agree modulo $q$ and $p<q$.

Moreover $D=s$ and $B=t$ put $K_m/W$ in the same half of the same unit interval as $q/d$, since $R_m$ is its scaled floor and $W>6$. The fractional part of $q/d$ is $1/6,1/3,2/3$ or $5/6$. Consequently
$$
                 |K_m-m/d|\le W/3=m/(3q).                     \tag{3}
$$

## 4. Reading the smaller prime

At $m=pq^2$ the last congruence and (3) force $K_m=R_m$ since $W=pq$. Now lift by either prime, keeping $pq^2\mid m$. If $m=lV$ with $l=p$ or $q$ and the folds agree at $V$, we already know $K_m\equiv R_m\bmod pq$. The reflected possibility $K_m\equiv-1-R_m\bmod V$ is therefore impossible: it would give $0\equiv d(2R_m+1)\equiv d-2(m\bmod d)\bmod q$, a nonzero integer of magnitude at most four modulo $q$. Thus $V$ divides $K_m-R_m$. But by (3)
$$
                   |K_m-R_m|<V/3+1<V.
$$
This proves exact equality at every lift.

At $N$ the [angle bound](anchored-powers.md#4-the-two-reflections-agree) gives the contradiction for $N>4\pi Q$. The proof of [lifting at two](anchored-powers.md#5-lifting-the-sign-choice-through-powers-of-two) uses only the exact prefix conclusion before that size bound, the absence of the old prime and our hypotheses on doubling at $q$. It applies unchanged.

## 5. Two exceptional directions at sixths

Now allow $p\equiv\pm5^{\pm1}\bmod q$. Only $5p\equiv\pm1$ is possible. The [moment argument](anchored-powers.md#2-the-first-digit-at-q) still gives (1) at thirds. At sixths either (1) holds, or the two folded lengths $I,J$ at $q$ are $s+1,s-1$ in some order: this is precisely the remaining solution with interval length one. Here $I$ folds $K_m$ and $J$ folds $\lfloor K_m/p\rfloor$. Their values are independent of $m$, since replacing $K$ by $m-1-K$ reflects both residues. We exclude this singleton alternative using $m=pq^2$ alone.

Even without (1), §2 holds unchanged: the displayed equality of the two symmetrizations is just $Y=0$. In particular (3) holds. Put $F=A+A_0$, an even function on nonzero residues. By the first test of (2) the sum $\sum_{i=1}^s F(ix)$ is constant. Up to an additive constant,
$$
 F(y)=a f_s(y)+b f_s(y/p)+c [y=\pm z]\qquad (a,b,c\in\{0,1\}).
$$
Indeed first reverse either orientation as needed at the unchanged folded length $s$, giving the two terms with coefficients $a,b$. Then each unit change of length toggles one oriented residue. The toggles coincide up to sign by $Y=0$, so they either cancel or give an opposite pair $\pm z$.

We claim $c=0$. Otherwise
$$
        aH_s(x)+bH_s(x/p)+f_s(z/x)=\text{constant}.
$$
At least one of $a,b$ is nonzero. As $H_s(x)=H_s(1/x)$ by counting an intersection, the sum of the first two terms is invariant under $x\mapsto k/x$ with $k=1,p^2,p$ for $(a,b)=(1,0),(0,1),(1,1)$ respectively. Thus the first $s$ pairs would be invariant under $y\mapsto \lambda/y$ for $\lambda=z^2/k$. This cannot happen. Choose the signed representative $w$ of $\lambda$ with $0<|w|\le s$. For every power of two $u\le s$ the signed representative of $\lambda/u$ also has magnitude at most $s$. Successive representatives must therefore be related by ordinary integer halving since $3s<q$. The same holds for division by three since $4s<q$. So both the largest power of two and the largest power of three up to $s$ divide $w$. Their product exceeds $s^2/6>s$.

With $c=0$ the argument of §3 gives $a=b=0$. Hence $K_m-R_m$ and $\lfloor K_m/p\rfloor-\lfloor R_m/p\rfloor$ are each $\pm1\bmod q$. Call their signs $e,f$ respectively, and write $u,u_0$ for the remainders of $K_m,R_m$ modulo $p$. Then
$$
                 u-u_0=e-pf+jq
$$
with $|j|\le1$ by size. We cannot have $j=0$ since $(p-5)/6\le u_0\le(5p-1)/6$ and $p\ge2(q-1)/5>30$. Indeed $5p=2q\pm1$ or $4q\pm1$. For $5p=2q\pm1$ we have $q>2p+1$ and $j=\pm1$ is impossible as well. Thus $5p=4q\pm1$ and $p>58$. Now $K_m-R_m\equiv e+jq\bmod pq$, so by (3) this is an equality.

The interval between the prefixes contains $q\pm1$ positions before deleting nonunits. Its overlap with every multiplicative translate must be even by [quadratic reciprocity](zero-lifts.md#1-the-sign-law), applied to the norm at $m$. Complementation does not change overlap parity since the number of unit pairs is even. Multiply the positions $i$ by six and take representatives $|6i-m|$. They are distinct, positive and below $6(q+2)$ because all positions are on one side of $m/6$. Let $V$ be their maximum and $U$ their minimum. Among six consecutive positions next to $m/6$ at least one is a unit, so $U\le36$. Then $V^2+UV<m$ for $q>73$, $p>58$. The multiplier $V/U$ has exactly one hit: $Vx\equiv\pm Uy\bmod m$ forces $Vx=Uy$, so $x=U,y=V$. This contradicts even overlap.

## 6. Scope

The proof still needs a test at $q$, has no second crossing at $q$ when $b=1$, and leaves twins and $q=\pm1\bmod p$ open. [The direct checks](audit_larger_digit.py) compare 10,314 pairs of crossing sums with literal floors at small moduli and verify the doubling step for 30,164 digit pairs. [LiftPrecision.lean](LiftPrecision.lean) checks the nonzero reference residue and the final lift from the orientation, divisibility and size hypotheses. It assumes the measurements supplied by the preceding argument. No priority claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and computation.
