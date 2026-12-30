# At a single larger prime, one short interval suffices

**Proof draft with a finite check.** Under the hypotheses of [reading both exponents](larger-digit.md), allow $b=1$ as well, with the following provision.

* For $a=1$ there is no further condition.
* For $a>1$ and $b=1$, it suffices that $2\in\pm\langle q\rangle\bmod p$ and that doubling has odd order on opposite pairs modulo $p$ (in particular the latter holds for $p\equiv3\bmod4$). Alternatively use the [digit test](anchor-digits.md#3-a-test-independent-of-the-exponent) at $p$.

Thus for odd coprime coefficients with complex roots and nontorsion root ratio, all the stated prime tests imposed, there is a prime outside the discriminant occurring at its first index with odd valuation at $N=p^a q^b$ and $2N$ if $N>4\pi Q$, and at $2^cN$ for $c\ge2$ if $2^cN>24\pi Q$. There is no upper bound on the primes or exponents. For example $p=151,q=163$ meet the conditions for all exponents. Their respective orders modulo each other are 81 and 150, and $2^{27}=-1\bmod81$. The conditions on $q$ from [the preceding draft](larger-digit.md) remain essential to this proof.

![Multiplication by a small unit detects a short progression](short-anchor.svg)

## 1. What is known at conductor pq?

Suppose a witness is absent at $N$ or $2N$. Put $m=pq$ and work with the folded cutoffs $K=K_m$, $R=\lfloor m/d\rfloor$ from [the projection](larger-digit.md#1-what-survives-projection), $d=3$ or 6. Write $s=\lfloor q/d\rfloor$. That argument and the [moment calculation](anchored-powers.md#2-the-first-digit-at-q) show that
$$
 J=\lfloor K/p\rfloor,\qquad I=\min(K\bmod q,q-1-(K\bmod q))
$$
both equal $s$, except that for $d=6$, $5p\equiv\pm1\bmod q$, one may be $s+1$ and the other $s-1$. Indeed $J\le(q-1)/2$ already, so no fold is needed. We use only this short list. In particular we need no repeated factor of $q$.

Suppose $K\ne R$. By [the sign law](anchored-powers.md#1-from-a-missing-witness-to-equal-sets), the unit positions strictly above the smaller cutoff through the larger have even overlap with every multiplicative translate, identifying opposite residues. This follows by taking the norm to conductor $m$, and complementation does not affect overlap since the number of pairs is even.

Multiply these positions by $d$ and represent them by $x=|dj-m|$ for the old positions $j$. All lie to one side of $m/d$. Thus the new list is exactly
$$
 X=\{1\le x\le D:x\equiv r\bmod d,\ (x,m)=1\},\qquad
 D=\max(dK-m,m-d(K+1)),\quad r=D\bmod d.
$$
Here $r=1$ or $d-1$ and is a unit since $p\ge7$. For $J=s$, the inequality $ps\le K<p(s+1)$ gives $D< (d-1)p\le5p$. For $J=s\pm1$ we have $D<11p$. In both cases $D<m/2$ since $q>73$. The list represents distinct pairs.

## 2. A multiplier giving an odd number of hits

Write $L=5$ in the ordinary case and $L=11$ in the exceptional case. Then $D^2<L^2m$. Take $A=36$ for $L=5$ and $A=132$ for $L=11$. For $D>2021$ and $D>20000$ respectively, choose $u\equiv1\bmod d$ in
$$
                 D/(A+r+d)<u<D/(A+r).
$$
This interval has length greater than $d$ since $D>(A+r)(A+r+d)$. Also $1<u<p$ by $D<Lp$. Consequently $u$ is a unit. There is no wrap since
$$
             (u+1)D < D^2(1/(A+r)+1/D)<m .
$$
An overlap occurs exactly for $x\in X$ with $x\le D/u$. In this range the coprimality filter is empty since $p>D/L>A+r+d$. The count is $A/d+1$, odd in all three cases. This contradicts the sign law.

## 3. The finite remainder

Even for smaller $D$, if $D(D+5)<m$, take the largest and smallest members $V,U$ of $X$. Then $U=r\le5$. The multiplier $V/U$ gives exactly one hit since $Vx\equiv\pm Uy\bmod m$ forces $Vx=Uy$, hence $x=U,y=V$.

We are left with $p<D+5$ and $q<L(D+5)$ by $pq\le D(D+5)$ and $D<Lp$. The [script](audit_short_anchor.py) enumerates these bounded cases. Given $J$ and $i=K\bmod q$ there is at most one candidate $K$ in $[pJ,p(J+1))$ since $p<q$. In the ordinary case we test both possibilities $i=s$ and $i=q-1-s$, since either can be $R\bmod q$. In the exceptional case $5p=2q\pm1$ or $4q\pm1$ by parity. Both orientations are tested. Direct odd overlaps exclude 14,174 ordinary and 228 exceptional candidates. The exceptional loop deliberately permits both assignments without checking their moment ratio.

## 4. Beyond the first level

We have proved $K_{pq}=R_{pq}$. For $b=1$, lift repeatedly by $p$ as in [the two crossing tests](anchor-digits.md#2-one-lift). The stated digit test suffices. Under the alternative doubling hypotheses, its two symmetrizations are invariant under $q$, hence under doubling. Apply [the lower-third argument](larger-digit.md#2-the-leading-digit-without-a-lower-lift) with $p$ playing the role of the measured prime. It uses only that doubling generates the same subgroup as quadrupling on opposite pairs, and $p\ge7$. This forces both measured digits to agree and hence the correct orientation at each lift. The [angle estimate and lifting at two](anchored-powers.md#4-the-two-reflections-agree) now apply unchanged. The case $b\ge2$ uses the preceding draft directly.

Run `python3 audit_short_anchor.py` with SymPy and assertions enabled. The computation checks only the bounded remainder. Neither the arithmetic inputs nor this whole argument are Lean verified. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and checks.

[AnchorArithmetic.lean](AnchorArithmetic.lean) checks the exact progression cutoff once the multiplier bounds hold. See also the [alternative projection tests](anchor-rotations.md) at the larger prime.
