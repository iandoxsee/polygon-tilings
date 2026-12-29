# Four directions for a squareful odd part

**Proof draft for review.** Take coprime nonzero integers $P,Q$ with $Q\equiv2\bmod4$. Put $U_0=0,\ U_1=1,\ U_{j+2}=PU_{j+1}-QU_j$, with characteristic roots $\alpha,\beta$ and discriminant $\Delta=P^2-4Q$. Write
$$
 n=BN,\quad B\in\{1,2,4,8,\ldots\},\qquad N=ms,\qquad m=\operatorname{rad}(N)
$$
where $N$ is odd, has at least two distinct primes and **$m\mid s$**. Thus each prime occurs at least twice in $N$. Let $q$ be the largest.

**Claim.** The homogeneous factor $C_n=\Phi_n(\alpha,\beta)$ cannot be a square or the negative of a square. Consequently if no prime outside $\Delta$ first divides $U$ at $n$ to odd order, then necessarily
$$
 C_n=\pm q y^2,\qquad q\equiv\pm1\bmod8,\qquad
 H:=n/q^{v_q(n)}\mid q-1\ \text{or}\ H\mid q+1.
$$
Moreover $H$ is the first index of $q$. The signs in the last divisibility and the residue condition need not be identified. In particular the witness exists whenever $q\equiv3,5\bmod8$ or $H$ divides neither neighbor of $q$.

**Relation to earlier drafts.** The [four-slope proof](crossings.md) already gives the nonreturn result, and [the prime-power tests](windows.md) include the returning case for $q\le100000$ under their stated hypotheses. This note gives another presentation of the square exclusion and a route to checking its parity argument in Lean. The return condition here is a necessary condition, not evidence that a witness fails.

For instance take $N=5^a7^e$ with $a,e\ge2$. Since $5^a$ divides neither 6 nor 8, this gives a witness for every power of two multiplying $N$. At $3^2 17^2$ the order test alone allows a return because $9\mid18$.

The proof compares a sign test at the original conductor with one at a divisor. Having every odd prime repeated aligns the starting points of all the counts. This makes it possible to use just four directions, regardless of the number of primes. Sections 1–4 treat $N,2N$. Section 5 covers all higher powers of two.

![Two scales of the same cutoff and the odd positions that give a contradiction.](squareful.svg)

## 1. Two scales of one cutoff

First consider $n=N$ or $2N$.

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

## 5. The other powers of two

The same conclusion about signed squares holds at **every** $n=BN$ with $B$ a power of two at least four, still for odd squareful $N$ as above. Thus the witness conclusion follows unless $q$ occurs, again by the order argument. In particular it follows if $BN/q^{v_q(N)}$ divides neither $q-1$ nor $q+1$.

Here the second operation is a test modulo four on the positions themselves. Put $D=n/(2m)$, a multiple of $2m$. Assume $C_n=\pm y^2$ and take the cutoff $k<n/2$ as in [the power-of-two comparison](binary-support.md#1-two-consequences-of-a-failure). That argument uses a size bound to exclude an index prime. Here the signed square assumption already gives even valuations of the norm and of the underlying algebraic integer, including over such a prime.

The lower equation (2) now holds at **both** $2m$ and $4m$, with the unit filter $(j,2m)=1$. In each case there is a repeated odd prime one copy of which can be removed before projecting. Hence the relative trace of the original root sum vanishes and the reference norm is 1 modulo four. At the top the reference for $r=1+aD$ with $a$ odd and prime to $m$ is
$$
 R(x)=\sum_{w\mid m}[1/4<\{w r^{-1}/n\}<3/4],\qquad x=-a^{-1}\bmod 2m .
$$
Since $r^{-1}=1-aD\bmod n$, we may replace the fractional part by $\{aw/(2m)\}$ in this symmetric test. The shift $w/n$ is strictly less than $1/(4m)$ for $w<m$, whereas grid positions are at least $1/(4m)$ from either boundary since $m$ is odd. For $w=m$ the unshifted position is $1/2$ and the shift is at most $1/(4m)$.

Thus $R(1)=R(-1)=1$, since only $w=m$ contributes. Also $R(m+2)=R(m-2)=0$. To see this take $x=m+2$ and $v=m/w$. The odd representative of $a\bmod 2v$ satisfying $2a\equiv-1\bmod v$ is $(v-1)/2$ for $v\equiv3\bmod4$ and $(3v-1)/2$ otherwise. The middle-half bit therefore selects exactly $v\equiv1\bmod4$, including 1. Such divisors are even in number. Negation preserves the bit.

Put $d=\lfloor k/D\rfloor<m$, $b=k\bmod 2m$, $c=\min(b,2m-1-b)<m$. With all residues now modulo $2m$ we get
$$
 \sum_{\substack{1\le u\le d\\(u,2m)=1}} [ux\bmod 2m\le c]=R(x)+\text{constant}. \tag{4}
$$
Indeed the base floors $\lfloor aj/(2m)\rfloor$ sum to a constant by the lower test at $2m$. The crossings $j\ge uD$, $j\equiv ux\bmod 2m$ start at block boundaries as in §3. Folding the end block changes $x$ to $-x$ and adds a constant, leaving the reference unchanged.

At $x=-1$ the sum vanishes. Thus both $x=m+2$ and $x=m-2$ must give one. At $m+2$ the tested residue is $m+2u$ modulo $2m$, so $d>m/2$. At $m-2$ only $u<m/2$ can contribute. The selected $j=m-2u$ are therefore **all** the units $j\le c$ in the class $m-2\bmod4$.

But each odd class modulo four occurs evenly often among the units through $c$. At conductor $4m$ the unit $-1$ gives even total parity. The signature of $E_{2m+1}$, evaluated at $j=2mi+v$ with $0<v<2m$ odd, is
$$
 \lfloor (2m+1)j/(4m)\rfloor+\lfloor j/(4m)\rfloor
 \equiv (v-1)/2+i(m+1)\equiv(v-1)/2\pmod2.
$$
Here $\lfloor1/2+j/(4m)\rfloor+\lfloor j/(4m)\rfloor=\lfloor j/(2m)\rfloor$. Both tests are unchanged by reflecting $v$ to $2m-v$, so full blocks cancel and the parities hold at $c$. This contradicts (4).


## 6. The remaining prime

At all these indices the order argument in §1 allows only $q$ among the index primes. Therefore exclusion of both signs of a square gives the claim about the witness unless $C_n=\pm q y^2$. In that case the order $H$ exceeds two, so $q$ misses the discriminant and has first index $H$. To obtain the residue condition, put $t=s$ at odd $n$ and $t=Bs/2$ otherwise. Then $C_n=\Phi_m(\alpha^t,\pm\beta^t)$, with the negative sign at even $n$. At 2 one root is odd and the other even. As $t\ge3$ the latter power vanishes modulo eight. The even power of the odd root gives $C_n\equiv1\bmod8$, as required.

## Scope and checks

The arithmetic input is [the reciprocity comparison](comparison.md). The calculation requires $m\mid s$ to expand inverses and align crossings. The old-prime case could change both (1) and (2). This does not imply [Granville's conjecture, §7](https://arxiv.org/abs/1212.6306).

Run [audit_squareful.py](audit_squareful.py) with Python 3. This checks 149,998 cutoffs for 17 choices of $(m,s)$, comparing both decompositions with direct floor sums. A further 268,740 cutoffs in 15 cases check §5. The finite checks supplement the proof.

[SquarefulFour.lean](SquarefulFour.lean) proves the final contradiction in §4 after folding. It assumes the even count on the interval of odd units and the two required differences, with the size relations on $m,h,c,d,l$. It also checks the last step of §5 given the parity in the odd parameter $u$ and the two nonzero sums at $m\pm2$. It does not prove the arithmetic comparison, the folding or the derivation of the reference bits. Run `bash verify_squareful.sh` and compare with [the axiom report](squareful-lean.txt).

This is a paper argument, without an end-to-end Lean verification or a priority claim. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, exposition and checks.
