# Four directions for an arbitrary odd squareful index

**Proof draft for review.** Take coprime nonzero integers $P,Q$ with $Q\equiv2\bmod4$. Put $U_0=0,\ U_1=1,\ U_{j+2}=PU_{j+1}-QU_j$, with characteristic roots $\alpha,\beta$ and discriminant $\Delta=P^2-4Q$. Write
$$
 n=N\ \text{or}\ 2N,\qquad N=ms,\qquad m=\operatorname{rad}(N)
$$
where $N$ is odd, has at least two distinct primes and **$m\mid s$**. Thus each prime occurs at least twice in $N$. Let $q$ be the largest.

**Claim.** The homogeneous factor $C_n=\Phi_n(\alpha,\beta)$ cannot be a square or the negative of a square. Consequently there is a prime outside $\Delta$ first dividing $U$ at $n$ to odd order, unless $q$ itself divides $C_n$. In particular the conclusion holds whenever
$$
 N/q^{v_q(N)}\ \text{divides neither }q-1\text{ nor }q+1.
$$
A return of $q$ could leave $C_n=\pm q y^2$ and the proof does not exclude it.

For instance take $N=5^a7^b$ with $a,b\ge2$. Since $5^a$ divides neither 6 nor 8, the claim supplies witnesses at $N$ and $2N$. At $3^2 17^2$ the order test alone allows a return because $9\mid18$.

![Two scales of the same cutoff and the odd positions that give a contradiction.](squareful.svg)

## 1. Two scales of one cutoff

The roots have nontorsion ratio since $P^2/Q$ is nonintegral. For real roots [Granville's Theorem 3](https://arxiv.org/abs/1212.6306) already supplies the required prime, so the square test follows by the order argument below. Take $\Delta<0$ and $P>0$ by alternating signs. Suppose $C_n=\pm y^2$. Since $C_n=\Phi_m(\alpha^s,\pm\beta^s)$ for $n=N,2N$ respectively, $C_n\equiv1\bmod4$. Indeed at 2 the roots reduce to 1 and 0, lift separately, and the second raised to $s$ vanishes modulo four. The other has even exponent $\varphi(m)$. Thus $C_n>0$.

Set $\theta=\arccos(P/(2\sqrt Q))$. Use $k=\lfloor N\theta/\pi\rfloor$ for $N$ and $k=\lfloor N(1/2-\theta/\pi)\rfloor$ for $2N$. The negative signs of the real cyclotomic factors form this prefix of the units below $N/2$, or its complement in the second case. As $\varphi(N)/2$ is even, the prefix contains an even number of units. Let
$$
 h=(m-1)/2,\qquad b=k\bmod m,\qquad c=\min(b,m-1-b).
$$
All unit filters here mean coprimality to $m$, equivalently to $N$. In particular $[1,c]$ contains an even number of units by complete blocks and reflection.

All sign sums below are taken modulo two. We use the [comparison lemma](compression.md#arithmetic-inputs) without an old-prime term. At every odd prime dividing $C_n$, the reduced root ratio has order $n$ with the full power of that prime removed. Outside $n$ this gives a first prime outside $\Delta$ with unchanged valuation, and among primes of $n$ only $q$ is possible since the order divides the prime minus or plus one. Two never divides $U_n$. The square hypothesis gives even valuations even at $q$, since vanishing prescribes a unique degree-one prime in the real cyclotomic field. Hence for odd positive $r$ prime to $N$ we have, in parity,
$$
 \sum_{1\le j\le k}'\lfloor rj/N\rfloor
 =\sum_{w\mid m}[2(r^{-1}\bmod N/w)>N/w]. \tag{1}
$$
The prime on a sum restricts it to units. The suffix gives the same answer by the [full sign calculation](comparison.md#4-replace-a-suffix-by-a-prefix).

At the lower conductor $m$ the corresponding signature has zero sum for every odd $u$ prime to $m$,
$$
 \sum_{1\le j\le k}'\big(\lfloor uj/m\rfloor+\lfloor j/m\rfloor\big)=0. \tag{2}
$$
Indeed the reference $5-2(\zeta_N+\zeta_N^{-1})$ has relative norm congruent to 1 modulo four. The lifts of 1 modulo $m$ are all units, and their roots of unity sum to zero. Apply [the same norm projection](compression.md#why-the-paired-equation-holds) against the unit $E_u$ of conductor $m$. The added floor in (2) accounts for the denominator sign. This sign bit is periodic modulo $m$ and even under reflection. Thus (2) holds on $[1,c]$ as well. Taking $u=m+2$ proves that **an even number of units through $c$ are odd**. The same holds through $h$ by the full sign calculation at $m$.

## 2. The reference at four directions

Take $r=1+as$ for any positive even $a$ prime to $m$. Put $x=-1/a$ modulo $m$. The key benefit of $m\mid s$ is $r^{-1}=1-as\bmod N$. Define
$$
 T(a)=\sum_{w\mid m}[2(wa\bmod m)>m].
$$
The reference bits in (1) for $r$ and $2r+N$ respectively are
$$
 J(x)=1+T(a),\qquad 1+T(a/2).
$$
Indeed modulo $N/w$ the inverse fraction for $r$ is $1/(N/w)-aw/m$ modulo one. The small positive offset is at most $1/m$ and strictly smaller than $1/(2m)$ for $w<m$. The divisor $m$ gives zero and each proper divisor complements its bit in $T(a)$. For $2r+N$ the inverse fraction is $1/2+1/(2N/w)-(a/2)w/m$ modulo one. Only $w=m$ has zero residue in the last term, contributing one.

Write $L(x)=T(a)+T(a/2)$ for the sum of the two bits. We need only this table.

| $x$ | $1$ | $-1$ | $2$ | $-2$ |
|---|---:|---:|---:|---:|
| $J(x)$ | 0 | 1 | 1 | 0 |
| $L(x)$ | 1 | 1 | 0 | 0 |

Indeed $T(-a)=1+T(a)$, $T(1)=0$ and $T(1/2)=1$. Also $T(1/4)=1$ since the inverse of four modulo $d=m/w>1$ lies above half exactly for $d\equiv1\bmod4$. Among all divisors of $m$ the number of such divisors is even, either all or half since $m$ has at least two prime factors. Removing 1 leaves odd parity.

## 3. Read the first and last digits

Let $A_b(y)=[1\le(y\bmod m)\le b]$, $H(y)=[y\bmod m>h]$, and
$$
 d=\lfloor k/s\rfloor,\qquad l=\lfloor k/s+1/2\rfloor .
$$
For binary functions on units define
$$
 S_d A(x)=\sum_{1\le u\le d}' A(ux),\qquad
 O_l A(x)=\sum_{1\le u\le l,\ (2u-1,m)=1} A((2u-1)x/2).
$$
We claim, up to an additive constant in each equation independent of $x$,
$$
 S_d A_b(x)=J(x)+\text{constant},\qquad
 O_l(A_b+H)(x)=L(x)+\text{constant}. \tag{3}
$$

For the first equation subtract the base floors $\lfloor aj/m\rfloor$. Their sum is independent of $a$ by (2) with $u=a+m$. A crossing occurs at each height $u\ge1$ for which $j\ge us$ and $j\equiv ux\bmod m$. Only units $u$ contribute. The start $us$ is a multiple of $m$, so the end block gives $A_b(ux)$ and all complete blocks cost a constant.

For the second equation add (1) at $r$ and $2r+N$. The new base floors $\lfloor 2aj/m\rfloor+j$ again have constant sum by (2). The even heights of the doubled test reproduce and cancel the crossings in the first. An odd height $2u-1$ starts at $(2u-1)s/2$ and selects the residue $(2u-1)x/2$. The floor of that starting point is $h$ modulo $m$ since $s/m$ is odd. Subtracting the starting prefix and adding the ending prefix gives $A_h+A_b$, equivalent to $H+A_b$ up to a constant. This proves (3), adapting [the prime-power argument](lifted-digits.md#2-two-tests-for-the-first-digit).

## 4. Why the four directions disagree

Fold $b$ to $c$. If $b>h$, replace $x$ by $-x$ in (3). Then $A_b(-y)=1+A_c(y)$ and $H(-y)=1+H(y)$ on units. Since $J$ changes by one and $L$ stays fixed, (3) holds with $c$ in place of $b$.

In the first equation $S_d A_c(-1)=0$, so $S_d A_c(-2)=1$ by the table. There must be some $1\le u\le d$ with $m-2u\le c$. This forces $2l\ge2d\ge m-c>h$.

Now $A_c+H$ differs by the constant 1 from the indicator of $c<y\bmod m\le h$. At $x=1$ every tested $(2u-1)/2$ lies in the upper half, so none of these positions contributes to the indicator. At $x=2$ the test takes precisely the odd unit positions in the interval, since $2l>h$ and $l\le h$. Their number is even by (2) and the full sign calculation. Thus the left side of the second equation has equal values at 1 and 2. The table requires opposite values. This contradiction proves the claim.

## Scope and checks

The arithmetic input is [the reciprocity comparison](comparison.md). The calculation requires $m\mid s$ to expand inverses and align crossings. The old-prime case could change both (1) and (2). This does not imply [Granville's conjecture, §7](https://arxiv.org/abs/1212.6306).

Run [audit_squareful.py](audit_squareful.py) with Python 3. This checks 149,998 cutoffs for 17 choices of $(m,s)$, comparing both decompositions with direct floor sums. The finite checks supplement the proof.

[SquarefulFour.lean](SquarefulFour.lean) proves the final contradiction in §4 after folding. It assumes the even count on the interval of odd units and the two required differences, with the size relations on $m,h,c,d,l$. It does not prove the arithmetic comparison, the folding or the derivation of the reference bits. Run `bash verify_squareful.sh` and compare with [the axiom report](squareful-lean.txt).

This is a paper argument, without an end-to-end Lean verification or a priority claim. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, exposition and checks.
