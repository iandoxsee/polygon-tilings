# A sharp squarefree threshold in the complex-root family

**Proposed theorem for independent review.** Let $P,Q$ be coprime nonzero integers with $Q\equiv2\pmod4$ and $P^2<4Q$. Define
$$
 U_0=0,\qquad U_1=1,\qquad U_{j+2}=P U_{j+1}-Q U_j.
$$
At **every squarefree index $n>30$** a prime outside $P^2-4Q$ divides $U_n$ to odd order and divides no earlier positive-index term. Call this a witness.

The cutoff is sharp. For $P=1,Q=2$, $U_{30}=-5^2\cdot11\cdot89$, with the three primes already present at 6, 10 and 15. The theorem allows any number of prime factors. It leaves arbitrary repetitions and the other complex-root coefficient classes in [Granville's question, §7](https://arxiv.org/abs/1212.6306) open.

**Central idea.** At a failure the largest prime $q$ must have appeared earlier. The ratio of the roots then has small order modulo $q$, and the arithmetic forces $q$ to be one unit from an even multiple of the odd cofactor $h$. In the real sign equations, a block of $q$ positions therefore consists of whole periods with **one extra or one missing position**. We choose character tests so that position contributes zero. The last incomplete block is controlled by a single sign and the equation at 3.

![The two branches have opposite arithmetic targets and real counts.](squarefree-complete.svg)

## 1. Inputs and proof map

Take $P>0$ by alternating signs. For at least two odd prime factors put
$$
 n=2^b N,\qquad N=hq,\qquad b=0,1,\quad q\text{ largest prime},\quad h>1\text{ odd}.
$$
Let $\theta=\arccos(P/(2\sqrt Q))$. Put $\lambda=\theta/\pi$ for $b=0$ and $\lambda=1/2-\theta/\pi$ otherwise. Set $K=\lfloor N\lambda\rfloor$ and $a=\lfloor K/q\rfloor$. The root ratio is nontorsion since $P^2/Q$ is nonintegral.

Suppose a witness is absent. We use the following earlier arguments.

1. The [squarefree discriminant argument](sqfree.md) forces $A_n=e q z^2$, where $A_n$ is the homogeneous cyclotomic factor and $e=-(-1/q)$ in Legendre notation. We have $q=2Dh+e$ for an odd positive integer $D$, and $q$ first occurs at $2^b h$. For $e=1$ we also have $q\equiv3\pmod8$.
2. The [two Lucas quotients](triple.md) force $3\mid h$. If $h$ is prime this leaves only $h=3$, treated in §5. Henceforth $h=3m$ is squarefree composite with $m\ge5$.
3. Write $C(t)$ for the parity of the number of $1\le j\le t$ prime to $h$. The [real factor count](realization.md#what-the-sign-recovers) gives
$$
 C(K)+C(a)=[e=-1]. \tag{1}
$$
Indeed the sign of $A_n$ is $e$. From the units to $h$ through $K$ we delete the multiples $qi$ with $i\le a$. For $b=1$ we complement the real signs, harmless since $\varphi(N)/2$ is even.

Write $C_j(t)$ for the parity of those same positions counted by $C(t)$ in class $j\bmod3$. Put $X_j=C_{ej}(K)+C_j(a)$ for $j=1,2$. We will need just the following [level-3 conditions](pair_span.md#1-the-common-system), proved directly below.
$$
 a\not\equiv1\pmod3,\qquad
 a\equiv0\Rightarrow X_2=1,\qquad
 a\equiv2\Rightarrow X_1=1. \tag{2}
$$

All sums of sign bits below are taken modulo two. The two new arguments in §§3–4 are independent of the [doubled-exponent](shifted-jacobi.md) and [folded-angle](quarter-return.md) comparisons. Those supply a separate check on the negative branch.

## 2. The character tests

Write $S_v(j;r)=\lfloor rj/v\rfloor+\lfloor j/v\rfloor$ modulo two for odd $r$ prime to $v$. This is periodic in $j$ modulo $v$. Write $H_v(x)=[2(x\bmod v)>v]$. Use $\sum'$ for $1\le j\le K$ with $(j,h)=1$. We may include $j=0$ in the first block because $h>1$ excludes it. The two formulas we need are
$$
 \sum' S_q(j;r)=H_q((hr)^{-1})+H_q(h^{-1})+[(r/q)=-1], \tag{3}
$$

$$
 \sum'\big(S_{3q}(j;r)+S_3(j;r)\big)
 =\sum_{w\in\{q,3q\}}\big(H_w((mr)^{-1})+H_w(m^{-1})\big). \tag{4}
$$
Each inverse is taken modulo the subscript. In (4) require $r$ prime to $3q$. Formula (4) also holds for $m=1$.

Here are the arithmetic details behind the formulas. The [comparison lemma](comparison.md) with the [order argument for general cofactors](compression.md#arithmetic-inputs) uses the units
$$
 E_r(z)=z^{(1-r)/2}(1-z^r)/(1-z)
$$
at compatible roots of unity. In the real cyclotomic field of conductor $N$, compare the element of norm $A_n$ with the totally positive reference $5-2(\zeta_N+\zeta_N^{-1})$. They agree modulo four, so the dyadic Hilbert symbols against units cancel. Only one prime above $q$ contributes an odd valuation of the first element, with residue field $\mathbb F_q$. Reciprocity gives the real bit as the reference bit plus this local bit. The unit at level $v$ has sign bit $S_v(j;r)$ at embedding $j$. For a suffix the full bit vanishes by the even relative degree for proper conductors here, or by the [permutation sign](comparison.md#4-replace-a-suffix-by-a-prefix) when $v=N=3q$.

Projecting the reference to $v$ replaces its trace modulo four by the conjugate of the lower trace indexed by $(N/v)^{-1}$, up to a sign immaterial after multiplication by two. Indeed the lifts of 1 modulo $v$ sum on the other component to a Möbius sign since $N$ is squarefree. This is the [norm projection](shifts.md#1-project-to-a-single-prime). For $c=N/v$, moving the twist onto the unit gives $E_r(z^c)=E_{cr}(z)/E_c(z)$. The [inverse formula](seven.md#an-existing-inverse-formula) gives reference bit
$$
 \sum_{w\mid v,\ w>1}\big(H_w((cr)^{-1})+H_w(c^{-1})\big).
$$

At $v=q$ the reduced root is 1, so the local contribution is the Legendre bit of $r$. For $E_r(\zeta_{3q})E_r(\zeta_3)$ it vanishes since the second reduction is the $q$th power of the first. The reference contributions with $w=3$ cancel because $q\equiv\pm1\pmod3$ and negation complements both bits. Finally we may restore all positions $j=qi$ prime to $h$. The $q$ signs vanish and $S_{3q}(qi;r)=S_3(i;r)=S_3(qi;r)$ by periodicity and evenness in the argument. This proves (3)–(4).

### Why level 3 suffices

Use (4) at $r=1+uq$, taking $u=4$ for $e=1$ and $u=2$ for $e=-1$. Thus $r\equiv1\bmod q$ and $r\equiv-1\bmod3$. At $q$ the two bits cancel. Modulo $3q$ the two inverses are $iq-6eD$ for $i=1,2$ in some order. Indeed they agree modulo $q$, and take opposite nonzero values modulo 3. They lie in opposite halves since $q>12D$, giving target one.

On the block $iq\le j<(i+1)q$ the paired summand at a unit to $h$ equals
$$
 \left\lfloor (uj+i)/3\right\rfloor+\lfloor i/3\rfloor+1
 \equiv [j\equiv e(i+2)\pmod3]\pmod2.
$$
The final 1 comes from $r\equiv5\bmod6$. The table follows by reducing $i,j$ modulo 3. In a full block every nonzero class among units to $h$ occurs $2D\varphi(m)$ times before the one-position adjustment. For $e=1$ the extra position has class $i$, and for $e=-1$ the missing position has class $-i-1$. Neither belongs to the selected class. Thus only the block with $i=a$ contributes. Class zero gives nothing, so $a\not\equiv1\bmod3$. For $a\equiv0$ the remaining count is $X_2$, and for $a\equiv2$ it is $X_1$. Indeed the prefix before $aq$ can be replaced by the prefix through $a$ for $e=1$, since its endpoint $a$ is not selected. For $e=-1$ reflect the omitted segment from $-a$ to $-1$ in a full period. This gives (2).

## 3. One position missing, $q=2Dh-1$

Test (3) at $q+2$ and $(5q+2)/3$, an odd lift of $2/3$ modulo $q$. Here $q\equiv5\pmod{12}$. The reference bits vanish since $h^{-1}=2D$ and the two other inverses are $D,3D$, all below $q/2$. The Legendre bits differ since $(3/q)=-1$. Thus the sum of the two real tests must be **one**.

But putting $B=\lfloor 2j/q\rfloor$, their combined summand is
$$
 j+B+\left\lfloor\frac{5j+B}{3}\right\rfloor
 \equiv [B-j\equiv1\pmod3]\pmod2 .
$$
Indeed subtract $6j$ inside the numerator and write $B-j$ by division with remainder.

In the block $iq\le j<(i+1)q$, the first $Dh$ positions have $B=2i$ and the remaining $Dh-1$ have $B=2i+1$. The selected residue classes of $j$ are

| $i\bmod3$ | First part | Second part |
|---|---:|---:|
| 0 | 2 | 0 |
| 1 | 1 | 2 |
| 2 | 0 | 1 |

Class zero is never counted. Each nonzero class among units to $h=3m$ occurs $\varphi(m)$ times in every period of length $h$, an even number. The second part is missing just its last position $(i+1)q\equiv-i-1\pmod3$. This is never a selected nonzero class. Every full block therefore contributes zero.

At $i=a$ only the first and last rows are possible by (2). For $a\equiv0$, a partial first part contributes $C_2(K)+C_1(a)=X_1$. Here reflection of the prefix before $aq\equiv-a\pmod h$ gives $C_2(aq-1)=C_1(a)$, since each full period has even counts. If the first part is complete the total is already zero. For $a\equiv2$, only a partial second part can contribute, with parity $C_1(K)+C_2(a)=X_2$. By (1) we have $X_1+X_2=1$, so in each case (2) makes the selected bit zero. This contradicts the required one.

## 4. One extra position, $q=2Dh+1$

Now $q\equiv3\pmod8$. Take $r=(3q+1)/2$, an odd inverse of two modulo $3q$. We claim
$$
 \sum' S_q(j;q+2)=1,\qquad
 \sum' S_q(j;r)=1,\qquad
 \sum'\big(S_{3q}(j;r)+S_3(j;r)\big)=1. \tag{5}
$$
In (3) both Legendre bits are one since $(2/q)=-1$. Also $h^{-1}=-2D$ and the other two inverses are $-D,-4D$ modulo $q$, all in the upper half. In (4) the residues at $q$ are $-12D,-6D$, both upper since $q=6Dm+1>24D$. Modulo $3q$ the inverse of $m$ is $i q-6D$ with $i=1$ or 2 chosen to give an inverse modulo 3. Indeed $-6D$ is an inverse modulo $q$ and cannot work modulo 3. For $i=1$ this lies below $3q/2$ and its double above. For $i=2$ it lies above and its doubled residue $q-12D$ below. Hence (5).

Write $F$ for the first summand of (5) and $G$ for the sum of the other two summands. In a block $j=iq+v$, $0\le v<q$, put $i=3l+t$, $0\le t<3$. At a unit to $h$ we have
$$
 F=j+i+[v>Dh],\qquad
 G=\begin{cases}j+l+1&t=0,\\0&t=1,\\j+l&t=2.\end{cases} \pmod2
$$
For the second formula $S_3(j;r)=1$ since $r\equiv5\pmod6$. The other two floors with multiplier $r$ give $\lfloor(3j+i)/2\rfloor+\lfloor(j+l)/2\rfloor+i+l$ after including the denominator signs. Substitution gives the table.

On any interval of length $2h$, each affine function of $j$ has even sum over the units to $h$ since $\varphi(h)$ is even. Thus in a full block of $2Dh+1$ positions the affine parts sum to just their value at $iq\equiv i\pmod{2h}$ if that position is a unit. For $F$ this is zero. For $G$ it is zero too, as $3\mid i$ in the first row and $i+l$ is even in the last. The indicator in $F$ covers $Dh$ positions and sums to zero.

In the last block $i=a$, the indicator still has even sum. If present, it counts from $aq+Dh+1$ through $K$, with parity $C(K)+C(aq+Dh)=C(K)+C(a)=0$. The affine parts likewise agree in total. The middle row is excluded by (2), so their difference is constant. The portion strictly after $aq$ contains an even number of units by (1), and at $aq$ both contributions vanish or the position is excluded. Hence $\sum' F=\sum' G$, contradicting (5). This settles every composite $h$.

## 5. The small levels

**The cofactor 3.** The [existing two-prime argument](transport.md) covers this case. Here is a smaller independent enumeration using (3)–(4). With $h=3$ we must have $q\equiv5\bmod12$, since the positive branch requires $h\equiv1\bmod4$. Also $q>5$ since $n>30$. For each $w=2,4,5,10$, use (3) and (4), with respective $d=1,3$ and odd lift $r=w+[2\mid w]dq$. Only
$$
 q\bmod120,\qquad L=\lfloor20K/q\rfloor\in[0,29],\qquad z=K\bmod6
$$
are needed. For the targets use (3)–(4) with $m=1$. The Legendre bits of 2 and 5 depend only on $q\bmod40$. To compute $H_v(u^{-1})$ use $(1+iv)/u$ where $i=-v^{-1}\bmod u$ is the least residue. For $u>1,v>2$ its upper bit is $[2i\ge u]$, so the targets are determined modulo 120.

Here $C(v)=v-\lfloor v/3\rfloor\bmod2$ has period three. The floor $\lfloor wj/(dq)\rfloor$ summed over the positions contributes
$$
 \sum_{i=1}^{\lfloor Lw/(20d)\rfloor}\big(C(z)+C(\lfloor(idq-1)/w\rfloor)\big).
$$
This counts each attained height separately. The upper limit uses $w\mid20$. Include the same formula for $w=1$ for the denominator sign. At even $w$ add the parity of the sum of units to 3 through $z$, periodic modulo six. At $d=3$ also add $C(z)\lfloor r/3\rfloor$ from $S_3$, constant on the two unit residues.

Starting with all 180 pairs $(L,z)$ gives the following numbers remaining after each pair of tests.

| $q\bmod120$ | 2 | 4 | 5 | 10 |
|---|---:|---:|---:|---:|
| 17, 41, 89, 113 | 100 | 0 | 0 | 0 |
| 29, 101 | 20 | 20 | 0 | 0 |
| 53 | 20 | 20 | 16 | 0 |
| 77 | 20 | 20 | 8 | 0 |

**One odd prime.** The [seven-test proof](seven.md) covers $p,2p$ for primes $p\ge29$. This leaves $2p$ with $p=17,19,23$. In equation (1) of that note test every odd $1\le r<2p$ prime to $p$. No cutoff and bit survive at 17 or 19. At 23 only $(K,\text{bit})=(6,1)$ survives. The suffix contributes one Legendre bit, so an old prime 23 would have to occur to even order. Thus $A_{46}$ would be a square up to sign. Its sign is negative since $11-6$ is odd. But modulo an odd prime $l\equiv3\pmod4$ dividing $4Q-P^2$, the value is $(P/2)^{22}$, a nonzero square since $\Phi_{46}(1)=1$. Such $l$ exists because $4Q-P^2>0$ is 3 modulo 4. This excludes the negative square and completes the proof draft.

## Verification

[The block audit](audit_blocks.py) reproduces §5, including 87,936 direct comparisons with the unreduced floors. It checks the positive branch at 12,698,666 admissible cutoffs on 91 parameter pairs. [The reference audit](audit_return_reference.py) evaluates the Jacobi symbols by substitution at the original conductor, independently of the inverse formula. [A second check](audit_signs.py) covers both signs. It recomputes the reference and tests every cutoff on 39 negative and 27 positive parameter pairs. Of those cutoffs, 66,550 and 52,082 respectively satisfy the mass and level conditions. Each gives zero for the combined real test.

[ReturnBlocks.lean](ReturnBlocks.lean) proves the §4 contradiction for **all** cutoffs. The theorem `three_targets` assumes $h>2$, $3\mid h$, $q=2Dh+1\equiv3\pmod8$, the mass equality (1) and the four prescribed test values from (4) at $4q+1$ and from (5). It derives the exclusion of the middle row. It needs neither primality of $q$ nor squarefreeness of $h$. [Axiom report](return-blocks-lean.txt). The negative branch, the small levels and the derivation of the arithmetic inputs here remain paper arguments.

~~~sh
python3 -B audit_blocks.py
python3 -B audit_return_reference.py
python3 -B audit_signs.py
set -o pipefail
(cd ../../lean && lake env lean ../lucas-frontier/sieve/ReturnBlocks.lean) | diff - return-blocks-lean.txt
~~~

These checks do not certify the arithmetic comparisons. The proof depends on the linked drafts, particularly the sign conventions in the reference and level-3 calculations. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, tests and exposition. Independent external review is pending. No priority claim is made.
