# Finite centers in even degree

[Lean parity calculations](EvenCenters.lean) · [Direct check](audit-even-centers.py) · [Odd-degree proof](conjugate-route.md) · [Infinity](quartet-infinity.md)

**Paper extension.** Use the prime hypotheses of [Four conjugates at infinity](quartet-infinity.md). Thus $p=2d+1\ge19$ is prime, 2 generates the units modulo $p$ up to sign, and in $B=\mathbb F_{2^d}$ the elements $1,1/\eta_1,\dots,1/\eta_d$ span $B$ over $\mathbb F_2$, where $\eta_j=\zeta^j+\zeta^{-j}$ for a primitive $p$th root. The deep finite-center conclusion of [the earlier proof](conjugate-route.md) extends to **even $d$**. For admissible Lucas pairs every index $2^a p^b$ with $a\ge0,b\ge1$ has an odd-multiplicity primitive prime off the discriminant when

* $P$ is even, or
* $P,Q$ are odd and either $Q\equiv1,3\bmod8$ or $a\ge2$.

These are the same coefficient cases as before, now with one set of prime hypotheses for both the finite-center and infinity arguments. The odd-degree conclusion follows from the earlier note because for odd $d$ the image of $1+\sigma$ on $B$ is the trace-zero space, where $\sigma$ is Frobenius. The span hypothesis makes that image the span of the differences of the $1/\eta_j$.

## 1. Why the descent still applies

Assume $d$ even. Then $p\equiv1\bmod4$. In fact $p\equiv5\bmod8$, since otherwise 2 and $-1$ are both squares modulo $p$, contradicting generation. Hence $d\equiv2\bmod4$ and $d\ge10$.

Here are details of the arithmetic dependency, which also apply to [the infinity calculation](quartet-infinity.md). Write $K=\mathbb Q(\zeta_p)^+$, and let $L$ be the digit there at the single place over two as in that calculation.

* **Global square classes.** The circular units $-1,\eta_j$ have digits $1,1/\eta_j^2$. The span assumption and Frobenius imply full rank $d$ on the circular units. Dirichlet gives dimension $d$ for all units modulo squares. Hence the digit induces an isomorphism on those classes and circular units have odd index. The prime-conductor circular-unit index formula gives odd ordinary class number. An element of even finite valuations has principal ideal $\mathfrak a^2$, forcing $\mathfrak a$ principal, so this element is a unit times a global square. Stripping even powers of two defines its digit independently of the representation. In particular the bit of its negative real sign at a chosen embedding is a fixed linear function of its digit. This reasoning does not require odd $d$ or any assertion on the narrow class number.
* **Ratios and signs.** At a failure the norm and twist calculation in [§1](conjugate-route.md#1-what-the-rank-buys-globally) gives equal digits for the corrected factors $D_i/\lambda_i$, which are dyadic units. The ratios of these corrected factors have even finite valuations because all non-$p$ valuations are even and the sole place at $p$ is fixed by conjugation. Thus the ratios are global squares. This avoids applying the global digit-to-sign map directly to an element of odd valuation at $p$. In particular the evaluation of the sign of a trace difference in the infinity proof needs the quotient by $\pi$, whose digit contribution is 1.
* **Kummer coordinates.** In [§2](conjugate-route.md#2-a-forced-trace-identity) the three cubic roots have unit differences away from $p$, including above two. At $p$ divide the roots and abscissa by $\pi^2$ and the ordinate by $\pi^3$ to restore this property. All three coordinates then have equal negative valuation or at most one positive valuation, so the cubic equation gives even valuations. A nonzero formal point is neither a root nor infinity. Its coordinates have zero digit since multiplication by the square of the formal parameter gives units congruent to one modulo four. They are global squares by the preceding argument. The half construction hence uses global square roots, and the single place over two allows the two relative signs to be selected there. A common reversal corrects the product sign. In the additional half at depth one in the infinity proof, a half cannot be a root because doubling it gives a nonzero point. Its coordinate at the smallest real root is positive. These steps need no assumption on $d$ beyond the stated field hypotheses.

The stride, sign choice near the center and depth reduction in the earlier proof work verbatim. Thus failure forces, for **each** quartet of distinct Frobenius exponents $i,j,k,l$ modulo $d$,
$$
 \operatorname{Tr}((A_i+A_j)(A_k+A_l))=0,\qquad
 A_i=\sigma^i A,\quad A=1/(\eta_1+c),
$$
where $c=0$ for even $P$ and $c=1$ for odd coefficients.

## 2. Off-diagonal pairings may alternate

Write $h(k)=\operatorname{Tr}(A A_k)$. Applying the identity to $(0,1,k,k+1)$ for $2\le k\le d-2$ gives $h(k-1)=h(k+1)$. Thus $h$ depends only on parity among indices $1,\dots,d-1$. A claim of constancy there would be too strong.

By the [earlier Newton calculation](conjugate-route.md#3-why-2-must-fail), $h(0)$ and $h(2)$ are the power sums at 1 and 5 for the reciprocal roots. As $d\equiv2\bmod4$ and $d\not\equiv1\bmod3$, the same 96-periodic computation gives
$$
 h(2)=1,\qquad h(0)=h(2)\quad\text{or}\quad(c=1,\ 3\mid d).
$$
[Lean](EvenCenters.lean) checks the parity step and the bits from the recurrence.

If $h(0)=h(2)$, take the span of all $A_i+A_j$ with $i,j$ of the same parity. Its pairings all vanish, since now every matrix entry, including diagonal entries, depends only on the parity of the index difference. The trace form is nondegenerate, so such a space has dimension at most $d/2$. But

* For $c=0$, adding $1,A_0,A_1$ spans the whole field by hypothesis. Thus the dimension is at least $d-3>d/2$.
* For $c=1$ let $\tau$ be multiplication by 3 on trace indices. The identity $(1+\sigma)A_j=(1+\tau)(1/\eta_{2^j})$ follows from $\eta_{3s}=\eta_s^3+\eta_s$. All adjacent differences therefore span $(1+\tau)B$, since $1+\tau$ kills 1. This has dimension $d-d/r$ for $r$ the order of 3 modulo signs, by the finite-field fixed subfield formula. Here $r\ge3$ since $p>10$. Adding just $A_0+A_1$ to the same-parity differences spans all adjacent differences. Thus the dimension is at least $2d/3-1>d/2$.

Either bound is impossible.

## 3. Multiplication by twelve

It remains to consider $c=1,\ p=12v+1,\ d=6v$. In the self-dual trace basis, $A$ is the sum of traces indexed by $1\le i\le6v$ with $i\equiv2\bmod3$. Indeed multiplication by $1+\eta_1$ replaces each such index by three consecutive indices partitioning the full interval.

The number 12 is a square modulo $p$ by quadratic reciprocity. Hence it agrees up to sign with an even power $2^k$, since $-1$ is square and 2 is nonsquare. Also $12\not\equiv\pm1\bmod p$ by $p\ge19$. Thus $h(k)=h(2)=1$ for $0<k<d$ so chosen.

In fact $h(k)$ is the parity of the selected indices $i$ for which the folded residue of $12i$ modulo $p$ is again 2 modulo 3. As $p\equiv1\bmod3$, this occurs precisely when
$$
 p<12i<2p\quad\text{or}\quad 4p<12i<5p,
$$
equivalently $v<i\le2v$ or $4v<i\le5v$. Translation by $3v$ pairs these two intervals while preserving the residue modulo three. This makes $h(k)=0$, a contradiction. [traceTwelve](EvenCenters.lean) checks the folding and count.

## Checks and limits

The [audit](audit-even-centers.py) uses no Newton recurrence. It multiplies the proposed inverses by their denominators in the trace basis, computes the rank and directly finds a violating quartet. Among $19\le p\le2500$ of the relevant residue class it confirmed both centers for 63 primes, from 37 through 2477. Eleven more primes with one dyadic place failed the rank assumption, starting at 29. The [older computer-assisted descent](../sieve/half.md) already covers many small primes by a separate procedure. The advance here is an argument uniform in the prime subject to the hypotheses. It does not prove infinitude of such primes or treat missing digit classes, multiple dyadic places or the shallow odd-coefficient centers.

Build [ConjugateRoute.lean](ConjugateRoute.lean) followed by [TraceSix.lean](TraceSix.lean), then run `lean EvenCenters.lean` and `python3 -B audit-even-centers.py`. Only the indicated recurrence, parity and count implications were formalized here.

