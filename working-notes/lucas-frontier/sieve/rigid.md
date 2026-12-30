# A power bound after summing over a small subgroup

**Draft for independent review.** The earlier [partial-character test](partial-characters.md) counted the odd characters on which many unit signs are missing. Its rank threshold was logarithmic squared in the example of bounded 2-primary group. For a fixed nonreal Lucas sequence we can force a **power of the conductor** even after discarding all self-dual characters and all components missing at most half their signatures, provided the 2-rank is bounded. This is a necessary condition on an infinite exceptional family. We have no general upper bound on these deficiencies.

The new point is that a single short shift for $d$ multipliers is automatically short for their multiples by many small primes. If the shift is concentrated at one prime power, the number of simultaneous approximations can even drop below $d$. The prime labels also separate the remaining collisions by congruences.

## 1. Projected rank

Let $G=(\mathbb Z/n)^\times/\{\pm1\}$ and $D$ a 2-subgroup of size $d$. Use $J=G$, or take $n=m q^e$ with $q$ an odd prime, $(m,q)=1$, $m\le q+1$, and take $J$ the kernel of reduction modulo $m$ up to sign. For an even binary function on unit positions write
$$
 H(j)=\sum_{h\in D}F(hj/n),\qquad
 W=\langle H(aj)+H(abj):a\in G,\ b\in J\rangle_{\mathbb F_2}.
$$
These functions are constant on $D$-cosets. Put $m=1$ for unrestricted $J$, and let $e_D=2\exp(D)$, twice the group exponent. Take a divisor $R$ of $n/m$, and write $L$ for the size of the image of $D$ modulo $R$ up to sign. Define
$$
            A=\min(n^{1/(10e_D)},R^{1/(10L)}).
$$
Using $R=n/m$ gives $A\gg n^{1/(20d)}$, since $n/m\gg\sqrt n$ and $e_D\le2d$. For sufficiently large $n$ require $A\ge(\log n)^{20}$ and $d\le A^{1/8}$. Then
$$
                         \dim W\ge A^{1/3}                     \tag{1}
$$
in either of these settings.

* **Moving prefix.** $n$ odd, $F(t)=[\|t\|<x]$ with distance to the nearest integer, $0<x<1/2$, taking both values on units. The cutoff may vary arbitrarily, choosing it off the sampling grid. Repeated primes are allowed.
* **Fixed signs.** $n$ arbitrary, $F$ a fixed even step function with finitely many boundaries, constant away from the jumps on each component. Some jump $x$ satisfies $x\pm y$ irrational for every boundary $y$ except when $y=\mp x$ modulo one, for the corresponding sign. The Lucas angles below satisfy this. For bounded $d$ no quantitative irrationality estimate is needed. For growing $d$ assume $\|t(x\pm y)\|\gg t^{-\kappa}$ for the irrational differences at all positive integers $t$, with $\kappa\ge1$, $A\ge(\log n)^{20(1+\kappa)}$ and $d\le A^{1/(1+\kappa)}$.

All implied thresholds in the bounded-$d$ case may depend on its bound. Constants can be added to $F$ without changing $W$.

## 2. Multiples of the same directions

First assume the moving cutoff has $\min(x,1/2-x)>10 A^{-6}$. For fixed signs there is no such restriction. Take $\lfloor\sqrt A\rfloor$ distinct primes in $[A,2A]$ avoiding $n$, possible by the prime number theorem. We prove no nonempty sum of the corresponding functions $H(aj)$ is $J$-invariant. For $J=G$ the dimension of their span modulo constants is then at least $\lfloor\sqrt A\rfloor$ and the span of differences loses at most one dimension relative to their span (all translates agree modulo $W$). For restricted $J$, which is cyclic, apply one minus a generator. Its kernel is the invariant space, and the image of the selected span lies in $W$.

Fix a putative nonempty sum and a participating prime $c$. Put $\eta=A^{-6}$. Pigeonhole the vectors $(hi/n\bmod 1)_h$ with one $h$ per image up to sign modulo $R$, using even integers $0\le i<n$ divisible by $n/R$. The other coordinates duplicate these up to sign. There are $\gg R$ inputs but at most $(3A^7)^L\le R^{7/10+o(1)}$ boxes of side at most $A^{-7}/2$ using equal subdivisions. Take a nonzero difference and multiply it until the largest signed residue magnitude of its $D$-multiples first reaches $n A^{-7}/2$. No wrap occurs before reaching this size and the maximum is at most $n A^{-7}$. Multiply the shift by a maximizing signed representative in $D$ so the identity realizes that maximum positively. Call the resulting positive shift $v$. In the variable $j'=cj$ take $V=cv$. The shift is a positive integer $V$ satisfying
$$
      \eta n/2\le V\le 2\eta n,\qquad m\mid V.
$$
If $n$ is even then $V$ is even. Every participating multiplier $u=ah/c\bmod n$ has $|uV|_n\le 2\eta n$ in least absolute residues.

Use integers $nx-V<j'<nx$ with both $j'$ and $j'+V$ prime to $n$. Their ratio belongs to $J$, and the identity coordinate crosses the jump $x$. There are $\gg V/(\log n)^2$ choices by the inclusion-exclusion estimate in [growing signs, §2](growing-signs.md#2-a-shift-with-controlled-size). For any competitor changing value, $u j'$ must lie within $2\eta n$ of $ny$ modulo $n$, for some boundary $y$.

Let $l$ be the least nonzero maximum norm of $(r,s)$ with $s\equiv ur\bmod n$. The [parallel-line count](growing-signs.md#3-no-other-coordinate-can-cover-this-strip) gives $O(1+V/l+V^2/n)$ choices per boundary. Indeed the lattice has determinant $n$, $l\le\sqrt n$, and the relevant box has side $O(V)$. The total for $l>A^2$ is $o(V/(\log n)^2)$ since there are at most $d\sqrt A$ coordinates.

## 3. Short slopes

If $l\le A^2$, both coordinates of a shortest vector are nonzero. Since $h^{e_D}=1\bmod n$,
$$
             (a r)^{e_D}\equiv(c s)^{e_D}\pmod n .
$$
Both powers are below $n$ as $(2A^3)^{e_D}<n$. Thus $ar=\pm cs$ exactly. In particular there are no duplicate coordinates other than the identity itself when $a=c$ and $h=1$.

If $a\ne c$, write $r=ct$, $s=\pm at$. A collision gives, for an integer lift $z$ of $uj'$ near $ny$,
$$
         \pm atj'-ctz=kn.
$$
For each boundary $y$ the possible integer $k$ is unique since $A^2\eta=o(1)$. As $c\nmid n$, one can cancel every factor $c$ of $t$ from $t,k$. Reduction modulo $c$ now restricts $j'$ to one residue class. These competitors cost $O(d\sqrt A(1+V/A))=o(V/(\log n)^2)$ positions in total.

For $a=c$, change the sign of $u$ if necessary so $s=r>0$. Then $u=1+bn/t$ modulo $n$ where $t=l>1$ divides $n$ and $(b,t)=1$. At a unit input $(u-1)j'/n$ modulo one has exact denominator $t$. It must be within $4\eta$ of $y-x$ modulo one. This excludes $y=x$.

For fixed signs and growing $d$, the assumed lower bound excludes $t\le A^{3/(1+\kappa)}$, since a hit implies $\|t(y-x)\|\le4t\eta$. Larger $t$ cost $O(d(1+V/A^{3/(1+\kappa)}+V^2/n))=o(V/(\log n)^2)$. With bounded $d$ one may instead argue as follows. The denominator $t$ must tend to infinity by irrationality. The collision requires one residue modulo $t$, since $8\eta t<1$. Of the admissible pairs of units this class takes proportion at most
$$
 \left(\prod_{p^v\parallel t} p^{v-1}(p-2+[p\mid V])\right)^{-1}+o(1)=o(1).
$$
Indeed use inclusion-exclusion away from $t$ on this progression, with error $O(3^{\omega(n)})$. The product tends to infinity since $2\mid V$ when $2\mid t$.

For moving prefixes the only competing boundary is $-x$. All such hits, over every remaining $u$, require the **same** reduced fraction $b j'/t=\theta\bmod1$, since fractions of denominator at most $A^2$ are separated by $A^{-4}>8\eta$. If there is such a fraction, write it as $a_0/t$ and pick a prime $p\mid t$. The full $p$-part of $n$ divides $t$. Indeed $u$ has order dividing $2d$, a power of two, and $p$ is odd. If $u=1\bmod p$, its order in the principal units modulo the full prime power would also be a power of $p$, hence trivial, contrary to $p\mid t$. Moreover $t\mid V$, as $|(u-1)V|_n\le4\eta n<n/t$. The condition on $j'$ implies
$$
             (u-1)j'\equiv a_0(n/t)\pmod p.
$$
If $p>2d+1$, all competitors together exclude at most half the nonzero residues. Otherwise the nonzero class $j'=-a_0(n/t)\bmod p$ avoids everyone, since it would require $u=0\bmod p$. Thus at least a fraction $1/(2d)$ of admissible pairs survives this step by inclusion-exclusion modulo $p$, with total error $O(A^2 3^{\omega(n)})$. The preceding long-slope and distinct-prime losses are in fact $o(V/(d(\log n)^2))$ under $A\ge(\log n)^{20}$. This leaves an admissible pair at which just one coordinate changes, a contradiction.

## 4. Short moving ends

If $\min(x,1/2-x)\le10\eta$, complement and double the input positions at the upper end as in [moving cutoffs](moving-cutoffs.md#shrinking-ends). This changes no rank. The selected folded units are now all positive units through $K\le 20\eta n$, or only the odd ones, with $K\ge1$ and endpoints chosen by rounding down. The support of $H$ on $G$ has size at most $dK$.

It is nonempty. If $K<n^{1/e_D}$, a collision at two selected positions $i,j$ would give $i^{e_D}=j^{e_D}$ as integers by the torsion argument. This forces $i=j$, impossible for a nonidentity multiplier. Otherwise $K\ge A^{10}$, and the selected set has size $\gg K/\log n$ by inclusion-exclusion **when $K$ is a fixed positive power of $n$**. For smaller $K$ one can use the primes in $(K/2,K]$ avoiding $n$, which always give $\gg K/\log n$ positions in this range. For any $h\ne1$ in $D$ with $l\le A^2$ as in §3, an overlap would give $si=\pm rj$ over the integers since $2KA^2<n$, again forcing $i=j$. The remaining competitors cost $O(d(1+K/A^2+K^2/n))=o(K/\log n)$ positions.

Some $b\in J$ must move this support. In fact every $J$-orbit has size $\gg n/(m\log n)$, whereas each translate of the selected interval meets the orbit in at most $2(K/m+1)$ places by reduction modulo $m$ up to sign. Even $d$ such sets cannot fill an orbit. Now the nonzero difference $H(j)+H(bj)$ has weight at most $2dK$. Its translates cover $G$, so a basis chosen from them still covers $G$. Hence $\dim W\ge |G|/(2dK)>A^{1/3}$ for large $n$.

## 5. What a fixed complex sequence would require

Use [partial characters](partial-characters.md), including its arithmetic hypotheses. Thus $P,Q$ are fixed coprime nonzero integers with nonreal characteristic roots of nontorsion ratio. A failure means no first prime outside the discriminant to odd order. Write $G=O\times T$ with $O$ odd, $T$ its Sylow 2-subgroup of rank $r$. Let $E$ be any translation-stable space of unit signatures in the real cyclotomic field. Put $d_\chi=|T|-\dim E_\chi$ after evaluating at an odd-part character over $\overline{\mathbb F}_2$. Choose $0<\epsilon\le1/2$. Take $D=T[2^b]$ with $2^b$ the least power of two at least $\max(1,r/\epsilon)$, and $d=|D|$.

For $Q\not\equiv2\bmod4$, any sufficiently large failure in the fixed-sign range above requires
$$
 \#\{\chi:\chi^{-1}\notin\{\chi^{2^j}:j\ge0\},\quad
       d_{\chi^{-1}}>(1-\epsilon)|T|\}\ \frac{|T|}{d}
                       \ \ge\ A^{1/3}.                      \tag{2}
$$
Indeed the fixed sign pattern is an irrational prefix up to a constant or a rational reference prefix. For the growing-$d$ version use the linear-forms bound in [growing signs](growing-signs.md). The inertia group is exactly of the allowed type by [first jumps](first-jumps.md#1-sign-vectors-supplied-by-a-failure).

Summing on $D$-cosets is projection to $G/D$. By [partial characters, §1](partial-characters.md#1-a-surviving-component-needs-many-missing-signs), a surviving component of a sign difference must have least weight below $\epsilon$ since every surviving exponent is strictly below $m_i/2^b$ or zero. Thus it is not self-dual and its ideal has dimension greater than $(1-\epsilon)|T|$, forcing the indicated deficiency. Each such character contributes at most $|T|/d$ dimensions to $W$. This proves (2).

For $Q\equiv2\bmod4$ and an odd repeated prime $p$ of an odd index $N$ or twice it, apply (2) with conductor $N/p$ throughout **if the sampled prefix takes both values**, using the moving version and the sampled coefficients $V_p,Q^p$. At twice an odd conductor use the complementary prefix after identifying the unit pairs at $2N/p$ with those at $N/p$. For the least repeated $p$, empty and full sampled prefixes are addressed separately in [reflected grids, §5](reflected-grids.md#5-returning-to-a-fixed-lucas-sequence) and the drafts cited there. When $4\mid n$, fixed sampling at two instead puts the problem in the fixed-sign case at $n/2$.

For bounded rank $r$ and fixed $\epsilon$ the number $d$ is bounded. This forces a polynomial **total** deficiency on the indicated components even if $|T|$ grows. When $|T|$ is bounded, polynomially many characters must themselves qualify. The result does not give an upper bound for these deficiencies or settle Granville's conjecture.

**Allowing many distinct primes.** For fixed $\epsilon$, write $k=\omega(n)$. The 2-rank $r\le k+1$, so $e_D=O_\epsilon(k+1)$ and $\log d=O_\epsilon(k\log(2k))$. With unrestricted $J$, take $R$ the largest prime power exactly dividing $n$. With restricted $J$ take $R=q^e$. Either way $\log R\gg (\log n)/k$. The units modulo a prime power have at most two cyclic factors, and at most one of even order apart from a possible extra factor of order two. Hence $L\le 2e_D$, giving $\log A\gg_\epsilon(\log n)/k^2$. Thus the size conditions hold, for example, whenever
$$
                    k^3\log(2k)=o(\log n).
$$
Here the conclusion is the structural bound (2), with a variable exponent.

## 6. Why the size hypothesis matters

![One hit per folded pair at 21](folded-21.svg)

At $n=21$, $D=\{1,8\}$ on folded labels, the prefix $1,2,4$ meets each orbit exactly once. Thus $H$ is constant, $W=0$, even though $F$ is nonconstant.

| Folded orbit | Prefix hits | Projected bit |
|---|---|---|
| $1,8$ | 1 | 1 |
| $2,5$ | 2 | 1 |
| $4,10$ | 4 | 1 |

Run `python3 audit_rigid.py` with SymPy. It computes ranks by direct binary elimination at every nonconstant prefix on odd moduli $5$ through $301$, for the subgroups killed by 2 and 4, using both available choices of $J$ with at least three distinct images modulo $D$. Of 26,015 comparisons, **102** fall short of the comparison $\dim W\ge n^{1/(60d)}$, 84 with rank zero. These small examples lie outside the size hypothesis. They refute a version without it and are no evidence of a Lucas failure.

## 7. A rational reference and a moving cutoff

There is also a version for the [universal sign comparison](sign-recovery.md#1-separate-the-two-uses-of-unit-signs). Take $n$ odd and prime to three. Under the size conditions of the moving prefix case, (1) holds for **any nonconstant**
$$
 F(t)=[\|t\|<y]+[\|t\|<x],\qquad y\in\{1/3,1/6\},
$$
with arbitrary $x\in[0,1/2]$ chosen off the unit grid. In this display nonconstancy is tested on unit positions. Constant prefixes may be removed.

When $|x-y|>10\eta$, cross the jump at $y$ instead. The long slopes and distinct-prime collisions cost the same as before, even if $x$ is very close to an end. In the same-prime case of §3 a short slope requires a reduced fraction of denominator $t\mid n$, $1<t\le A^2$, within $4\eta$ of one of
$$
                0,\quad -2y,\quad x-y,\quad -x-y
$$
modulo one. The first is impossible, and so is the second since $-2y$ has denominator three. At most one of the last two can occur. Indeed their sum also has denominator three, whereas a sum of two candidate fractions has denominator coprime to three at most $A^4$, so the distance is at least $1/(3A^4)>8\eta$. As before each target admits at most one candidate fraction, and the residue exclusion in §3 finishes.

For $|x-y|\le10\eta$ let $b=1/y$. Multiplying the selected positions by $b$ and folding sends the gap bijectively to the positive units $i<bn|x-y|$ in one residue class modulo $b$. Indeed $i=|bj-n|$ on the gap, with $i\equiv-n\bmod b$ above $y$ and $i\equiv n\bmod b$ below it. The inverse is $j=(n\pm i)/b$, lying in the folded half since the gap is short. Now use §4 with $K\le60\eta n$. For $K\ge A^{10}$ use primes in $(K/2,K]$ in that residue class, avoiding the divisors of $n$, by the prime number theorem for the fixed moduli three and six. The small-$K$ proof only needs nonemptiness.

**Consequence for arbitrary coefficients.** Use squarefree composite $N>30$ prime to six, and apply this result with conductor $n=N$. Take coprime nonzero $P,Q$ with nontorsion root ratio, either discriminant sign, and $Q\not\equiv2\bmod4$. At either index $N,2N$ use the reference of [sign recovery](sign-recovery.md#1-separate-the-two-uses-of-unit-signs). At a failure either the adjusted signs are constant or (2) holds, with no fixed-coefficient hypothesis. Indeed even $PQ$ uses the single moving prefix, odd $PQ$ the two-prefix comparison just proved. The conjugate ratios for the allowed $J$ have even finite valuations and give unramified quadratic algebras at two. Pairing them with their conjugates and with units gives exactly the two identities used in §5. Thus a sufficiently small exceptional character deficiency forces constant adjusted signs, and then [return parity](matched.md#1-the-parity-of-a-returning-prime) applies. This does not establish equality of square classes or exclude all missing witnesses at matched signs.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, tests and writing. The new argument is on paper.
