# Real parameters, rational ratios and Lehmer sequences

[Angular theorem](geometry32.md) · [Sign audit](lehmer32.py)

The Lucas recurrence is meaningful over the reals. Ordinary prime divisibility is vacuous in the field of real numbers, where every prime is invertible. There is, however, an arithmetic normalization even for many irrational coefficients.

Suppose $P,Q$ are real, $P\ne0$, and $P^2/Q=u/v$ in lowest terms with $u>0$. Put $c=P/\sqrt u$, so $P=c\sqrt u$ and $Q=c^2v$. Then
$$
 U_j(P,Q)=c^{j-1} U_j(\sqrt u,v)
 = c^{j-1}
 \begin{cases}L_j &j\ \text{odd},\\ \sqrt u\,L_j&j\ \text{even}.\end{cases}
$$
The integers $L_j$ are the classical Lehmer numbers of the roots of $X^2-\sqrt u X+v$. Indeed $L_0=0,L_1=1$, and $L_j=b_j L_{j-1}-vL_{j-2}$ where $b_j=u$ at odd $j$, 1 at even $j$. Exclude $u/v=1,2,3,4$, precisely the degeneracies. If the root quotient is torsion, its sum with its inverse is $u/v-2$, a rational algebraic integer in $[-2,2]$. Conversely each of the listed values gives a torsion quotient. This gives a canonical integer sequence on which to ask the primitive prime question. It says nothing about factoring an arbitrary real number as an integer. A coprime ordinary integer Lucas representative of this ratio exists exactly when $u$ is square.

**Extension of the angular theorem.** For $0<u/v<4$ outside the degeneracies, the odd-multiplicity primitive-prime rule for $L_n$ holds outside a computable union of at most $n^{1/2+o(1)}$ cuts of total length at most $n^{-1/2+o(1)}$ in $x=\pi^{-1}\arccos(\sqrt{u/v}/2)$. The union is common to all such real inputs. It allows more reference signs than the one for ordinary integer Lucas pairs. This paper result concerns Lehmer numbers. The classical existence of primitive divisors for both kinds of sequences past 30 is due to Bilu, Hanrot and Voutier, *Existence of primitive divisors of Lucas and Lehmer numbers*, J. reine angew. Math. **539** (2001), 75–122.

## What changes for other real inputs

The normalization is the one studied in D. H. Lehmer, *An extended theory of Lucas' functions*, Annals of Mathematics **31** (1930), 419–448. The [earlier repository treatment](lehmer-joint.md) already uses it in a real-root family. For example $(P,Q)=(\sqrt5,1)$ gives $U_1,U_2,U_3,U_4=1,\sqrt5,4,3\sqrt5$. Dividing the even terms by $\sqrt5$ gives $1,1,4,3$. Here $u=5,v=1$ and there is no coprime integer Lucas representative with the same ratio. This is an example of the normalization, outside the nonreal angular theorem.

[Lehmer32.transport](Lehmer32.lean) verifies the identities $U_{2m+1}=t^m L_{2m+1}$ and $U_{2m+2}=Pt^m L_{2m+2}$ over any commutative ring when $P^2=tu$ and $Q=tv$. For the normalization above use $t=c^2$. For irrational algebraic ratios one may instead work in a number field and choose a ring of integers or localize away from denominators. The natural divisors are then prime ideals, and the integer cutoff does not transfer automatically.

There is also a simple polynomial version. If $X=P^2/Q$ is transcendental, take $t=Q,u=X,v=1$. In the ring $\mathbb Z[X]$ evaluated at this number, $L_n$ has a new prime element of multiplicity **one** for every $n>2$. Indeed it factors as below into monic minimal polynomials $A_d(X)$ of $2+\zeta_d+\zeta_d^{-1}$, one for each $d\mid n$ greater than two. These are irreducible by Galois conjugacy and pairwise distinct because the trace recovers the root of unity up to inversion. Evaluation at a transcendental number is injective, so $A_n$ stays prime in the indicated ring. This concerns polynomial prime elements, with no claim about rational prime factors in the field of reals.

## The arithmetic correction still works

Let $\zeta$ have exact order $n>30$, $s=2+\zeta+\zeta^{-1}$, $K=\mathbb Q(s)$, $B=u-vs$ and $A_n=N_{K/\mathbb Q}(B)$. Pairing inverse roots in the homogeneous cyclotomic polynomial gives
$$
 L_n=\prod_{d\mid n,\ d>2} A_d.
$$
Indeed the factor for order one cancels in $U_n$, while the order-two factor at even indices is exactly $\sqrt u$.

Every prime $p\mid A_n$ misses $v$ and singles out one degree-one prime of $K$ by $s\equiv u/v\bmod p$ since $\mathcal O_K=\mathbb Z[s]$. At a prime above this in $\mathbb Q(\zeta)$ the reduction of $\zeta$ has exact order $M=n/p^{v_p(n)}$ and rational trace, hence $M\mid p\pm1$. If $p\nmid n$ this forces $p$ odd, missing $u(u-4v)$, and appearing for the first time at $n$. Indeed reduction at an earlier layer would give the same trace and therefore the same order, which would have to be at most the earlier index. Its exponent in $L_n$ equals its exponent in $|A_n|$.

For $p\mid n$ the exponent in $|A_n|$ is one. To see this write $\zeta=\xi\eta$ with $\xi$ of order $M$ and $\eta$ of order $p^{v_p(n)}$. The trace $\xi+\xi^{-1}$ lies in $\mathbb Z_p$ by the unramified Frobenius action. Normalize the valuation in the full cyclotomic completion by $v_{\rm loc}(\eta-1)=1$, so $v_{\rm loc}(p)=\varphi(p^{v_p(n)})$. The difference between the traces of $\zeta,\xi$ equals
$$
 (\eta-1)(\xi-\xi^{-1}\eta^{-1}),
$$
of valuation 1 for $M>2$, and 2 for $M=1,2$. The valuation of $p$ exceeds these respective values since $M\mid p\pm1$ and $n>30$. As $u-v(2+\xi+\xi^{-1})$ is divisible by $p$ in $\mathbb Z_p$, $B$ has exactly that trace-difference valuation. In the extension down to $K$, the ramification index is 1 for $M>2$ and 2 otherwise, since inversion is in inertia exactly when it fixes $\xi$. This proves the claim. The correction support is therefore as in [the original local argument](geometry30.md#local-signs), with at most one possible returning prime. At a failure all the other exponents of $|A_n|$ must be even.

## Two additional residue classes

Use [the same reciprocity comparison](geometry31.md#an-explicit-list-of-possible-cuts) with the following references satisfying $B_0\equiv B\bmod4$.

* If $u$ is odd choose $\epsilon=\pm1$ congruent to $u\bmod4$. Use $\epsilon$ times the reference for $1-\epsilon v s$, namely $1,1-s,1+2s,s-3$ for $\epsilon v\equiv0,1,2,3\bmod4$ respectively. A negative multiplier complements the reference signs. The Jacobi factor at $1+2s$ is unchanged.
* For even $u$ take $\epsilon=\pm1$ congruent to $v\bmod4$. Use $-\epsilon s$ if $4\mid u$, and $\epsilon(2-s)$ otherwise. An odd zero of $2-s$ forces order 4 after reduction. The unit $U(r)$ in the angular comparison is then one after reduction because $r\equiv1\bmod24$.

At a dyadic zero in the new even row the reduction of $s$ is zero, forcing $M=1$. The reference $2-s$ has valuation one there because $B$ does and their difference is divisible by 4. Thus the original dyadic argument for $M=1$ applies. In the odd rows a dyadic zero forces $M=3$ and the earlier derivative check applies as well. Real signs of $B$ again change exactly at $x$. All references have fixed signs at each embedding independently of $x$. Comparing two cuts of the same row and correction therefore gives exactly the block parity hypothesis in [the four-multiplier proof](geometry32.md). The estimate follows since there are only boundedly many rows.

For reduced ratios with $1\le v\le H$, distinct values of $u/v$ have spacing at least $H^{-2}$. The derivative bound $|(4\cos^2(\pi x))'|\le4\pi$ gives at most $1+4\pi H^2 w$ such ratios in a cut of length $w$. Dividing by the $\gg H^2$ admissible ratios gives exceptional fraction at most $n^{o(1)}(n^{-1/2}+n^{1/2}/H^2)$. This tends to zero for $H\ge n^{1/4+\delta}$ at any fixed $\delta>0$.

For an independent numerical check, run [lehmer32.py](lehmer32.py) with Python and SymPy. The complete Lehmer recurrence and Möbius product verified 174,240 sign comparisons before imposing a square, including 143,264 with nonsquare numerator and 27,104 with numerator twice an odd integer. This extends [the earlier check](audit-geo31.py).
