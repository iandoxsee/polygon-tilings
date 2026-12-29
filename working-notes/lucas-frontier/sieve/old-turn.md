# Excluding a returning prime by a quarter turn

**Proof draft for adversarial review.** Fix nonzero coprime integers $P,Q$ with $\Delta=P^2-4Q<0$ and nontorsion root ratio. Use $U_0=0$, $U_1=1$, $U_{i+2}=P U_{i+1}-Q U_i$. A witness first divides $U$ at the specified positive index outside $\Delta$ with odd valuation.

The [complex Padé argument](complex-pade.md) leaves one type of candidate at indices with a large repeated part. An old prime $q$ returns at $n=Hq^a$, where $H$ is its first positive index and divides $q\pm1$. The following test for cube-full indices depends on **$q$ alone**.

**Proposed corollary.** At all sufficiently large cube-full indices (every prime exponent at least three), there is a witness if the largest prime $q$ is odd and
$$
 2^j\equiv-1\pmod{q\,\operatorname{odd}(q-1)}
 \quad\text{for some }j\ge0, \tag{1}
$$
where $\operatorname{odd}$ removes the power of two. The other prime factors can vary freely. For real roots the [earlier argument](balanced-pade.md) proves this without (1).

**Idea.** Project the signs to a prime power $m$. Reciprocity and (1) force a symmetry under multiplication by a square root of $-1$ when it exists. On ordinary intervals these signs also repeat with a short additive period. The two symmetries together force all but boundedly many positions to vanish. A short relation at the middle third rules out what remains.

![Rotating residues modulo a prime power makes a square lattice.](old-turn.svg)

## 1. More precise return statement

Suppose the odd prime $q\nmid PQ\Delta$ first divides $U$ at $H$ with an odd prime factor in $H$. Take $a\ge2$ and put $n=Hq^a$. Write $N=n/2$ for $n\equiv2\pmod4$, otherwise $N=n$. Put
$$
 A=\operatorname{rad}(N/q^a).
$$
Use $m=q^a$, with one adjustment. If $Q\equiv2\pmod4$ and $N/q^a$ is squarefree, use $m=q^{a-1}$ instead and require $a\ge3$.

Along any family with $q\to\infty$, (1) and $A=o(\sqrt m)$, all sufficiently large members have a witness. Here (1) implies the analogous congruence for the odd part of $\varphi(m)$ by raising $2^j$ to an odd power of $q$. We always have $A\le H\le q+1$ by Frobenius. To see the corollary, any unbounded sequence of cube-full exceptions must have the return form by [the Padé argument](complex-pade.md). Its $q$ must tend to infinity on passage to a subsequence, since bounded primes are covered by [fixed support](free-prime.md). Then $m=q^a$, $A^3\le H$ and the hypotheses hold.

## 2. A prime-power sign vector

Assume failure. In the real cyclotomic field of conductor $N$, take the element
$$
 B=P^2-2Q-sQ\xi,\qquad \xi=\zeta_N+\zeta_N^{-1},
 \qquad s=\begin{cases}1&n=N,\\-1&n=2N.\end{cases}
$$
Here $H\to\infty$ since each fixed nonzero $U_H$ has finitely many prime divisors. Use the reference $R$ from [the comparison at a prime](angle-lock.md), except take $R=1$ when $Q\equiv2\pmod4$. In detail, use 1 for $4\mid Q$, use $\pm(2+s\xi)$ for even $P$, and $-1\pm\xi$ for odd $PQ$, choosing the sign to agree with $B$ modulo four. Set
$$
 w=N_{K_N/K_m}(B/R),\qquad K_v=\mathbb Q(\zeta_v+\zeta_v^{-1}).
$$

At odd places $w$ has even valuation except for the unique place over $q$, where it has odd valuation. Indeed $B$ has just one degree-one place dividing it over each norm prime, and $q$ occurs in its norm to exponent one by [local lifting](return-rank.md#1-locate-the-old-factor). Other norm primes away from the index have even exponent under failure. No smaller index prime can occur by the order test. A prime dividing a nonconstant reference would require the reduced order to divide six, impossible for large $H$ and $q$, since removing any prime power leaves either $q$ or the full cofactor $N/q^a$. The same order argument excludes any nonunit at two. These valuations pass to $w$ by the ideal norm.

At two we have $w\equiv1\bmod4$. For $Q\equiv2\pmod4$ this uses the choice of $m$. In this case $B\equiv1+2\xi$ modulo four and the relative trace of $\xi$ is zero. Indeed some repeated prime can be removed above $m$, with every lift of a primitive root at the lower level still primitive. The sum over those lifts vanishes. This includes removal of a repeated 2. The first step of the norm is thus one modulo four.

Let $Y$ be the signature of $w$ on $G_m=(\mathbb Z/m)^\times/\{\pm1\}$. The signs are the sum modulo two of at most two functions of the form
$$
 Y_K(y)=\sum_{\substack{-K\le z\le K\\ z\equiv y\bmod m}}[(z,A)=1], \tag{2}
$$
for integers $K\ge0$. Indeed the negative signs of $B$ and of $R$ are prefixes or suffixes in the positive half, allowing constants. The relative degree is even since $N/q^a$ has an odd prime factor. Thus full lists contribute zero. Counting both signs of each positive position gives (2), since $q\nmid y$.

For positive odd $u$ prime to $q$, the test unit $E_u(\zeta_m)$ reduces to $u$ at $q$. Pairing $w$ with this unit by Hilbert reciprocity gives
$$
 \sum_{y\in G_m}Y(y) S_u(y)=\lambda_q(u), \tag{3}
$$
where $S_u$ is its signature and $\lambda_q$ the Legendre bit, as in [the prime-power comparison](windows.md#1-what-a-missing-witness-would-imply). In particular $Y\ne0$. Every translate of $S_u$ gives the same right side. For $u=3$ we have $S_3(y)=[1/3< (y\bmod m)/m <2/3]$.

## 3. A symmetry and a square lattice

For every $h\in G_m$, $w_h=\sigma_h w/w$ has even valuations at all odd places, because the one exceptional place is unique. At two it is one modulo four. By [self-pairing, §§1–2](self-pairing.md), the vector $v_h(y)=Y(hy)+Y(y)$ has zero autocorrelation and sums to zero on every coset of the subgroup killed by 2. Indeed $G_m$ is cyclic and its odd part passes the exponent test by (1).

If $q\equiv3\bmod4$, $G_m$ has odd order and $v_h=0$ for all $h$, making $Y$ constant. If $q\equiv1\bmod4$, its unique involution is represented by $r$ with $r^2=-1\bmod m$. We have $v_h(ry)=v_h(y)$ for all $h$, so $Y(ry)+Y(y)$ is constant.

In the second case consider the lattice
$$
 \Lambda=\{(x,y)\in\mathbb Z^2:y\equiv rx\pmod m\}.
$$
It is an ideal of the Gaussian integers under $(x,y)\mapsto x+iy$, since it is stable under a quarter turn. The Gaussian integers are Euclidean, so it has a perpendicular basis of length $\sqrt m$ by its index $m$. Two consequences will be used.

* Distinct points have Euclidean distance at least $\sqrt m$.
* In any square of side $10 A\sqrt m$ one can find a point with **any prescribed pair of residues modulo $A$**, and with $q\nmid x$. The residue conditions give a translate of $A\Lambda$ since $(m,A)=1$. Round the center to a nearest point of that translate, at distance at most $A\sqrt{m/2}$. If necessary add a basis vector of $A\Lambda$ with first coordinate prime to $q$. Such a vector exists since the first-coordinate projection is $A\mathbb Z$.

## 4. Long intervals vanish

Partition $[0,m)$ into at most five intervals on each of which $Y$ on units is a function only of the residue modulo $A$. Indeed in (2) write $z=y+tm$. Each end of the allowed integer range for $t$ changes at most once. There are at most two cutoffs. Throughout we use half-open intervals of integer positions, so their lengths count integers.

On each piece the resulting word of length $A$ cannot be identically one. Put $A_0=\operatorname{odd}(A)>1$. At fixed $t$ sum $[(y+tm,A)=1]$ over $A_0$ consecutive positions for odd $A$, or $A_0$ positions at stride two for even $A$. This gives either zero or $\varphi(A_0)$, both even. The number of positions is odd, which rules out constant one for the sum of the words too.

Call a piece long if its length exceeds $11 A\sqrt m$. Some piece is long since $A=o(\sqrt m)$. In the odd-order case constant $Y$ is impossible by this word argument and (3), since every residue occurs on units in the long piece. In the other case use the lattice square formed by this piece on both axes, choosing the same residue on each. Thus the constant $Y(ry)+Y(y)$ is zero. On every long piece use arbitrary residues on the two axes. All bits agree and hence are zero.

## 5. Short intervals cannot carry many positions

Call a piece active if it contains a unit at which $Y=1$. Let $L$ be the longest active length. It is positive by (3) and $L=o(m)$ by §4. We claim $L=O(A)$.

Otherwise pass to a subsequence with $L/A\to\infty$. In the longest active piece take the residue modulo $A$ of one marked unit. All unit positions of that residue are marked. In the list at spacing $A$ at most one out of every $q$ consecutive positions is a nonunit. There are therefore six consecutive unit positions for large $q$. Among their images under $r$ two are in the same active interval, since there are at most five. Their index difference $d$ satisfies $1\le d\le5$, and $rdA$ has a signed representative $b$ with $|b|\le L$. By lattice spacing,
$$
 |b|\ge\sqrt{m-(dA)^2}\ge\tfrac12\sqrt m
$$
eventually.

Traverse every $d$th position of the **whole** list of length at least $\lfloor L/A\rfloor$, taking images under $r$. Since $q>5$ and $dA$ is prime to $q$, missing positions in this traversal are isolated. Omitting them leaves $\gg L/A$ marked images with steps $b$ or $2b$, of the same sign. Expand each active interval by $2|b|$ at both ends. Their total length is at most $25L<m$ and the arcs joining successive marked images stay in this union. Cutting at a point outside the union makes the walk monotone. The number of marked images is $O(1+L/|b|)$. Thus $L/A\ll1+L/\sqrt m$, impossible since $A=o(\sqrt m)$ and $L/A\to\infty$.

Finally the active positions and their images both lie in a union of at most five intervals of length $O(A)$. Each pair of intervals contains at most one graph point by lattice spacing. Thus $Y$ has bounded positive support. But (3) for $u=3$ and every translate says a nonempty bounded sum of multiplicative translates of the middle third has constant parity. The [moving-cutoff lemma](moving-cutoffs.md) rules this out since $q\to\infty$. Use the complement of the centered interval through $1/3$, with no ties. This finishes the proof.

## Checks and limits

Run <code>python3 -B audit_old_turn.py</code>. The [script](audit_old_turn.py) counts all ordered pairs of cutoffs modulo $Am$ in 32 small parameter sets. It groups equal lists of sine-sign sums and rotation differences as binary integers. Of 3,460,554,360 pairs none gives both (3) and a constant rotation difference. The computation tests the final incompatibility directly. Some grids need not meet the asymptotic hypotheses.

The argument uses (1) to obtain the initial symmetry. No proof for arbitrary returning primes is claimed. Ian Doxsee used Astra 6.3 extensively. This is a paper draft subject to independent review.
