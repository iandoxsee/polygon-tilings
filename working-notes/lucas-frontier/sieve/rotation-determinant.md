# Rotating a progression back into two end windows

**Proof draft for independent review.** Let $m=Mq$ be odd squarefree, $M>1$, $q$ prime. Suppose an integer $r\ge2$ satisfies
$$
  \frac{q-1}{t_q}\ge2r,\qquad
  q>\max\{200rM,\ (3M)^{r/(r-1)}\},                  \tag{1}
$$
with the [signature period](sparse-steps.md#2-the-period-from-a-single-prime) $t_q$. Let $P,Q$ be nonzero coprime integers with $Q\equiv2\bmod4$, and $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. Then at every $n=2^cN$, $c\ge0$, $N$ odd with radical $m$, a prime outside $P^2-4Q$ first divides the sequence and has odd valuation there.

The number of primes of $M$ may grow without restriction. For fixed $r$ the size exponent is $1+1/(r-1)$. For $r=1+\lceil2\log(3M)/\log\log(3M)\rceil$ it suffices that $q$ exceed a constant times $M\log M/\log\log M$, since $(3M)^{1/(r-1)}\le\sqrt{\log(3M)}$. This still requires dominance and the indicated period. The [one-rotation bound](rotating-mask.md) may be preferable for small parameters.

## 1. Long progressions of changes

Use the [two-arc decomposition](rotating-mask.md#1-two-arcs-suffice) of
$$
 F(x)=\sum_{|j|\le K,\ j\equiv x\bmod q}[\gcd(j,M)=1]\pmod2,
 \qquad 0\le K\le(m-1)/2 .
$$
Suppose $F$ is invariant under a subgroup $G$ of at least $2r$ multipliers containing both signs. We prove that $K$ is an endpoint. The [Lucas application](rotating-mask.md#4-lucas-application) then applies without change. The period gives the subgroup, and the endpoint argument uses only $q>M$.

Write $D_s=\{x:F(x+s)\ne F(x)\}$. For $b=1,2$ the set $D_{bM}$ lies in **two windows of length $bM$** since the coprimality filter repeats modulo $M$. For any $w\in G$, $D_{bwM}=wD_{bM}$. Thus a progression of $L\ge3$ consecutive points of step $M$ in $D_{bwM}$ rotates back to one of step $w^{-1}M$ lying entirely in the two windows.

For some $c=1,2$ the least absolute residue satisfies
$$
   |cw^{-1}M|_q < bM,\qquad
   \lfloor(L-1)/2\rfloor |cw^{-1}M|_q < 3bM .              \tag{2}
$$
Indeed two of the first three points lie in the same window. Use their index difference $c$ and keep every $c$th point starting with the first. If the two windows have gaps at least $bM$ on both sides, the retained points cannot change windows. Otherwise their union lies in an arc of length at most $3bM$. In either case the progression can be read in an ordinary interval of length at most $3bM$ with no wrap, since $q>4bM$. This proves (2).

![An arithmetic progression of changes rotates into two short windows, forcing a small doubled step.](rotation-determinant.svg)

## 2. The long arc has an intermediate number of lifts

Take a longest arc of length $D\ge q/2$ on which the lift indices $I=\{i:|x+iq|\le K\}$ are fixed. Assume $0<|I|<M$. Its mask $W_I$ has least period $M$ by [the primitive-root calculation](rotating-mask.md#1-two-arcs-suffice).

For $w\in G$ take $b=1$ or $2$ such that $s\equiv bwM\bmod q$, $|s|\le q/3$. We may count changes with either sign of the shift, replacing $w$ by $-w$ if necessary.

* If $M\nmid s$, then $D_s$ contains a progression of length $L\ge\lfloor q/(6M)\rfloor\ge33r$ and step $M$. Indeed at least $D-|s|\ge q/6$ consecutive positions stay within the long arc and the two periodic masks differ. By (2),
$$
                       |2w^{-1}M|_q<M/r.                   \tag{3}
$$
Here $\lfloor(L-1)/2\rfloor\ge15r$, and we double the step if $c=1$.
* If $s=tM$, shift forward by $|s|$ from the last $|s|$ positions of the long arc. They map to the other arc or to the next long arc. On the former piece the masks differ by one summand. On the latter, $W_I(x)$ is compared to $W_I(x-q)$, different by least period. Thus the longer piece supplies a progression of length at least $\lfloor |t|/2\rfloor$.

In the second case $|t|\ge6$ is impossible. Indeed (2) then gives a representative $d$ of $cw^{-1}M$ with $|d|<2M$. If $M\nmid d$, apply the first case with $w^{-1},c,d$ to get $|2wM|_q<M/r$. This is incompatible with $bwM=tM\bmod q$, since $2|t|M\le2q/3$ and $2|t|M>bM/r$. Otherwise $d=\pm M$ and $w=\pm c\bmod q$, forcing $|t|=bc\le4$.

Consequently every $v\in G$ either has $|2vM|_q<M/r$ or is represented by a rational number $b/t$ with $1\le b\le2$, $1\le |t|\le5$. This follows by applying the alternatives to $w=v^{-1}$. Any representative of the second type has reduced numerator and denominator at most two in magnitude. Indeed for $v=b/t$ its inverse $t/b$ has doubled multiple of $M$ of magnitude between $M$ and $10M$, so its small alternative is impossible. Thus the inverse also has the second type of representative. The two rationals are exact reciprocals by cross multiplication since $q>29$. This gives the stated bound.

Take $v=b/t$ in lowest terms with these improved bounds. If its square satisfied the small alternative we would have
$$
                    2b^2M=t^2 z,\qquad |z|<M/r ,
$$
where a congruence lifts to equality by (1). This is impossible since $r\ge2$ and $t^2\le4$. Thus the square has a reduced representative of the same bounded type and it agrees over the rationals with $(b/t)^2$, again by cross multiplication. Iterating in a finite set leaves only $v=\pm1$.

## 3. The long arc has zero or all lifts

Here the long arc is zero, the short arc of length $R=q-D$ is a translate of the coprimality mask. By [counting crossings](rotating-mask.md#3-a-long-empty-or-full-arc), either $R<2M$ or $|wM|_q<2M$ for all $w\in G$.

If $R\ge20rM$, put $s$ equal to a signed representative of $wM$ of magnitude below $2M$. For $w\ne\pm1$ it is not divisible by $M$. Inside the short arc the comparison gives a progression of changes of length at least $20r-2$ by least period. Applying (2) with $b=1$ gives (3) again.

Suppose $R<20rM$. We may assume $r\le M/3$, since otherwise $q>12M^2$ and the [one-rotation proof](rotating-mask.md) applies. After doubling in the full-lift case, the support consists of the signed list of units modulo $M$ through $K$ in the empty-lift case or the signed **odd** units through $R-1$ in the full-lift case, as in [the tail calculation](rotating-mask.md#3-a-long-empty-or-full-arc). The list projects injectively since $2R<q$. Unless at an endpoint it contains 1. Let $J<R$ be its largest positive element, and $z=|w|_q$ for a symmetry other than $\pm1$. Then $2\le z\le J$.

If $R<2M$ and $k=\omega(M)<20$, one of the twenty odd primes through 73 misses $M$. Write $p_0$ for the least such prime. Take $p=2$ for the ordinary list and $p=p_0$ for the odd list. Since $z$ itself belongs, $p\le z$. The first power $y$ of $p$ exceeding $J/z$ satisfies $y\le pJ/z\le J$, so it belongs. Yet $J<zy\le pJ<q-J$ by (1), impossible.

For $R<2M$ and $k\ge20$, if $J<\sqrt M$ then $J<zJ<q-J$, impossible. Otherwise for every power $d$ of two with $2\le d\le J/2$ the list contains two positive entries differing by $d$. Indeed count odd $1\le y\le J/2$ with $y,y+d$ both prime to $M$. Excluding two classes at each prime by inclusion-exclusion gives at least
$$
 \frac J4\prod_{p\mid M}(1-2/p)-3^k\ge\frac{\sqrt M}{4(2k+1)}-3^k>0 .
$$
The product bound telescopes using $p_i\ge2i+1$ in increasing order. For the last inequality $M\ge\prod_{i=1}^k(2i+1)>16(2k+1)^2 9^k$ by direct substitution at 20 and induction. Thus $|dw|_q\le2J$. Since $q>6J$, repeated doubling from $z$ stays within $2J$ without wrapping. The largest such $d$ exceeds $J/4$, giving $z<8$. Again $J<zJ<q-J$, impossible.

For $2M\le R<20rM$, both lists include $M-2^i$ up to sign whenever $2\le2^i<2M$. Indeed $K\ge M$ in the empty-lift case and these odd numbers are coprime to $M$. Therefore
$$
                  |2^i w|_q\le J+|Mw|_q<J+2M .
$$
Since $q>3(J+2M)$, ordinary doubling from $z$ cannot wrap into this range. The last power is greater than $M$, so every symmetry has representative of magnitude at most $20r+2\le21r$. Their squares lift to integer equalities since $(21r)^2+21r<q$ by $r\le M/3$ and (1). Only $\pm1$ can remain, impossible.

## 4. A determinant forbids many small residues

In all nonterminal cases still possible we have $|2wM|_q<M/r$ for every $w\in G$ other than $\pm1$, since inversion permutes these elements. Choose $w_1,\ldots,w_r$ distinct up to sign and take the integer matrix of least signed representatives
$$
                  A_{ij}\equiv2M w_i/w_j\pmod q .
$$
Its diagonal is $2M$ and the sum of absolute off-diagonal entries in each row is below $M$. Thus it is nonsingular by considering a coordinate of largest magnitude in any proposed kernel vector. The determinant has absolute value below $(3M)^r$ by Hadamard. On the other hand the matrix has rank one modulo $q$, so subtracting suitable integer multiples of the first row from each later row shows $q^{r-1}\mid\det A$. This contradicts (1).

## A stronger bound from a large minor

The same proof admits an improvement when extra symmetries are available. Use an integer $r\ge2$ in the geometric estimates and choose an integer $d$ with $r\le d\le r^2$. Assume
$$
  (q-1)/t_q\ge 2d,\qquad
  q>\max\{200rM,(3M)^{k/(k-1)}\},
  \qquad k=\lceil 4d/5\rceil .
$$
The conclusion still holds. In fact all steps through the small-residue conclusion of §4 used only the first size bound and the symmetry count. The fallback to the one-rotation proof for $r>M/3$ is still valid.

Build the matrix with $d$ rows and columns, using the same error bound $M/r$. Its rows have Euclidean norm below $\sqrt5 M$. If it has real rank $l$, and $P_0$ denotes orthogonal projection onto its column space, then
$$
 2Md=\operatorname{tr}(P_0 A)
 \le \|P_0\|_F\|A\|_F < \sqrt l\sqrt{5d}\,M .
$$
Here the Frobenius norm is the Euclidean norm of the list of entries, and the squared norm of a projection is its rank. Thus $l>4d/5$. A nonzero $k$ by $k$ minor now gives the same contradiction by divisibility by $q^{k-1}$ and Hadamard's bound. This argument needs no symmetry of the matrix.

For instance put $L=\log(3M)$ and take $r=\lceil\sqrt{4L/\log L}\rceil$, $d=r^2$. For sufficiently large $M$ we have $k-1\ge 3L/\log L$, so $(3M)^{1/(k-1)}\le L^{1/3}$. With the stated period hypothesis, the required size of $q$ is therefore at most a constant times
$$
                    M\sqrt{\log(3M)/\log\log(3M)}.
$$
This still imposes a hypothesis on the signature period at the largest prime. It says nothing about how often such primes occur.

## 5. Checks and scope

For $M=105$, $q=64667$ take $r=3$. The odd primitive root $g=q+2$ gives $t_q=217$, so $(q-1)/t_q=298$. This suffices for (1) since $q>63000=200rM$ and $q^2>315^3$. Here $q<12M^2$, the [variable difference threshold](sparse-steps.md#4-varying-the-number-of-differences) is at least 384, and the full power-of-two inversion test fails. Indeed modulo 32333, the odd part of $q-1$, the power $2^{2220}$ is one but neither $2^{1110}$ nor $2^{555}$ is minus one. Thus (1) gives the witness for all
$$
                 2^c 3^a5^b7^d64667^f,\qquad c\ge0,\quad a,b,d,f\ge1 .
$$

The size restriction cannot just be dropped from the combinatorial lemma. For $(M,q)=(15,19)$ the cutoff $K=104$ is fixed by $w=8$ of order three modulo signs. This concerns only symmetry of the projected prefix and does not exhibit a missing witness.

The [script](audit_rotation_determinant.py) verifies the numerical claims, including direct comparison at all 3,395,016 interior cutoffs in the four-prime example. It checks (2) for 7,576 progressions with two windows modulo 67. The diagram shows just the geometry of (2), with $q=239$, $M=13$, $w^{-1}=46$. It does not require a missing witness. Run with Python 3.10 or later and SymPy, assertions enabled.

~~~sh
python3 -B audit_rotation_determinant.py
~~~

The argument relies on the linked arithmetic drafts. No end-to-end Lean verification or priority claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks.
