# A few negative signs suffice for complex roots

**Proof draft for independent review.** Take coprime nonzero integers $P,Q$ with $P^2<4Q$ and nontorsion characteristic-root ratio. Put $U_0=0,U_1=1,U_{k+2}=PU_{k+1}-QU_k$. A witness first divides the sequence at the indicated positive index, avoids $P^2-4Q$, and occurs there to odd order.

Let $K_n=\mathbb Q(\zeta_n+\zeta_n^{-1})$ and $G_n=(\mathbb Z/n)^\times/\{\pm1\}$. Count the negative real embeddings of a unit of $K_n$. Denote the minimum **positive** such count by $d(n)$. The unit $-1$ ensures it exists. The count uses all real embeddings, including conjugate positions related by the Galois action.

**Proposed results.** For each fixed positive $w$ we obtain the following.

1. If $Q\not\equiv2\pmod4$, all sufficiently large $n$ with $d(n)\le w$ have witnesses.
2. If $Q\equiv2\pmod4$, two fixed sequences with distinct normalized pairs $(|P|,Q)$ can both fail at only finitely many of the same $n$ with $d(n)\le w$. For a single sequence in this family we also get the witness assertion at $n$ with $r^2\mid n$ and $d(n/r)\le w$ for any fixed prime $r$, by [sampling](class-growth.md#6-repeated-primes-in-the-remaining-complex-family). The threshold here may depend on $r$. The separate [squarefree result](squarefree-complete.md) applies without a sign condition.

There is no assumption on the number or size of primes dividing $n$, or on signature rank. The unit condition is substantial. We have no proof that $d(n)$ is bounded. The [computational test and obstruction](sign-distance.md) concern a specific supply of units.

![Two overlapping intervals leave an uncancelled jump at the left endpoint.](sparse-signatures.svg)

**Idea.** A unit negative at a few places tests the parity of a few copies of one interval. A missing witness would force an exact cancellation for every multiplicative translate. Along any sequence of increasing conductors we can make the positions vary continuously in a limit. An irrational endpoint then gives a jump that no other copy can remove. Allowing fixed small primes in the conductor requires retaining rational offsets in this limit.

## 1. An interval lemma for arbitrary conductors

For $z\in\mathbb R/\mathbb Z$ let $\|z\|$ be distance to the nearest integer. Write $I_x(z)=[\|z\|<x]$, $0<x<1/2$. Let $F$ be a binary sum of $I_x$ for one or more fixed irrational values $x$, possibly with additional step functions having only rational breakpoints. Assume 1 and the irrational values are linearly independent over $\mathbb Q$.

For fixed $k\ge1$, all sufficiently large $n$ have the following property. For **any** $k$ units $a_1,\ldots,a_k$ distinct up to sign modulo $n$, the function
$$
 j\longmapsto\sum_{i=1}^k F(a_i j/n)\pmod2,\qquad (j,n)=1
$$
is nonconstant.

Suppose there is an infinite sequence of exceptions. Put $v_n=(a_1,\ldots,a_k)/n$ in the $k$-torus. Pass to a subsequence so that for each $u\in\mathbb Z^k$ the value $u\cdot v_n$ is either eventually a fixed rational modulo one or has order tending to infinity. This uses successive extraction and a diagonal subsequence since bounded orders give a finite set. Pass also to a constant output bit. The vectors giving fixed values form a saturated lattice $\Lambda$, since bounded order after multiplication by a fixed nonzero integer implies bounded order before it. Choose a basis of $\Lambda$ and let $D$ be a common denominator of the corresponding values. Then $D\mid n$ eventually if we take the least such denominator.

Use only units $j\equiv1\pmod D$. The distributions of $jv_n$ on this progression converge to uniform measure on the affine subtorus given by the equations of $\Lambda$ with their fixed right sides. Indeed characters in $\Lambda$ have the required fixed phases. For any other character, expand the congruence restriction in additive characters modulo $D$. Each resulting frequency still has order tending to infinity. The normalized sum over units at a frequency of order $s\mid n$ is $\mu(s)/\varphi(s)$ by reduction to modulus $s$ and inclusion-exclusion. It tends to zero. The conditioning set has proportion $1/\varphi(D)$, by surjectivity of reduction of units. Trigonometric approximation proves the convergence. This generalizes [the two-prime limit argument](pair_sparse.md).

By an integral change of coordinates extending a basis of the saturated lattice, the coordinate functions on the limiting torus are $L_i(y)+c_i$ with integral linear forms $L_i$ and rational $c_i$. None is constant since each $a_i$ is a unit and its coordinate has order $n$. No two coordinate functions are equal up to sign modulo one, since such an equality would be an eventual congruence on the original $v_n$. At every point away from the jumps, the sum of the step functions must equal the same bit. Otherwise a neighborhood with positive limiting measure would give a counterexample to constancy.

Take a hyperplane $L_1(y)+c_1=x$ in the real covering space for one irrational endpoint $x$. Only a parallel jump can cancel it at a generic point, by local finiteness. Write $L_i=\lambda L_1$ for a parallel form, with $\lambda$ nonzero rational. The value on the hyperplane is $\lambda x+c_i-\lambda c_1$. It cannot be rational or another irrational endpoint up to sign modulo one. To equal $\pm x$ modulo one it requires $\lambda=\pm1$ with the corresponding offsets equal up to that same sign modulo one, already excluded for $i\ne1$. Thus only the first summand jumps. This contradiction proves the lemma.

## 2. The arithmetic test

Write $x=\arccos(|P|/(2\sqrt Q))/\pi$, irrational by nontorsion. At index $n>12$ use
$$
 B_j=P^2-2Q-Q(\zeta_n^j+\zeta_n^{-j}).
$$
Its negative signs as $j$ varies are precisely $I_x(j/n)$. For $Q\not\equiv2\pmod4$, take $D_j=B_j/R_j$ with the references of [the square-class comparison, §1](class-growth.md#1-from-failure-to-unramified-classes). Its sign is $F(j/n)$ with the single irrational endpoint $x$, up to rational breakpoints and a possible constant. At failure there is a subgroup $J$ of $G_n$ of size at least $\sqrt n/5$ such that $D_h/D_1$ is 1 modulo four at two and has even valuations at every odd place, for all $h\in J$. This includes the nonunit reference exceptions at two.

For the second assertion use $D_j=B_j/B'_j$ from the two sequences instead. Both are dyadic units and congruent modulo four, since $P,P'$ are odd and $Q,Q'\equiv2\pmod4$. The same odd-place proof applies. Any odd valuation at failure can only be above the largest prime of $n$, and if present, the complementary part of the index divides that prime plus or minus one. Thus the same choice of inertia group works for both, taking the whole group if there is no odd valuation. The sign now uses the two irrational endpoints. Their independence is proved below.

Let $A$ be the negative positions of a unit, $1\le |A|\le w$. For large $n$ some $h\in J$ has $hA\ne A$, since otherwise $A$ contains an entire $J$-orbit of size greater than $w$. Pair $D_h/D_1$ with every conjugate of the unit by quadratic Hilbert reciprocity. At odd places the even valuations give trivial symbols. At two the extension is unramified or split by the congruence modulo four. The product over the real places must therefore be one. This says
$$
 \sum_{a\in A\mathbin{\triangle}hA}F(aj/n)=0\pmod2
 \qquad(j\in G_n).
$$
The symmetric difference is nonempty and has at most $2w$ elements. Apply §1 to those finitely many possible lengths. This proves the assertions subject to independence.

## 3. Why the two exceptional angles are independent

Normalize $P>0$ and let $\gamma=\alpha/\beta=\exp(2\pi i x)$ for the two roots. When $Q\equiv2\pmod4$, the polynomial modulo two is $X(X-1)$, so its roots in $\mathbb Q_2$ have valuations 0 and 1 by simple-root lifting and their product. The same holds for the other sequence. A rational dependence of $1,x,x'$ would give $\gamma^a(\gamma')^b=1$ for nonzero integers $a,b$. At a common 2-adic embedding this forces $|a|=|b|$.

The common nonrational power generates each imaginary quadratic field, since a rational power on the unit circle would be $\pm1$. Thus the fields coincide, and $\gamma'$ equals $\gamma$ or its inverse up to a root of unity in that field. Only $\pm1$ occur since the field embeds in $\mathbb Q_2$. The positive choice forces $P^2/Q=(P')^2/Q'$ by taking traces, hence identical normalized pairs by coprimality. The negative choice forces $P^2/Q+(P')^2/Q'=4$. These reduced fractions have equal denominators, so $P^2+(P')^2=4Q$, impossible modulo four. This proves independence.

## Scope

A sufficient condition for bounded $d(n)$ is that the codimension of unit signatures be $O(\log n)$. Indeed if $g=|G_n|\ge\sqrt{n/2}/2$, then for some fixed $l$ the number $\binom gl$ exceeds the size of the quotient by the signatures. Two distinct $l$-subsets have the same image, so their difference gives at most $2l$ negatives. The sparse criterion also applies when the full codimension is much larger.

The argument uses the real signs of complex-root sequences. For real roots the Lucas factor is totally positive and has no irrational boundary. The [class-group method](moving.md) treats both signs under different hypotheses. All conclusions here are paper drafts pending independent review. Ian Doxsee used Astra 6.3 extensively.
