# Keeping the conductor four and excluding a short quarter relation

**Proof draft for review.** Take nonzero coprime integers $P,Q$ with $Q\equiv2\bmod4$, and put $U_0=0$, $U_1=1$, $U_{j+2}=PU_{j+1}-QU_j$. A witness is a prime outside $P^2-4Q$ first dividing the sequence at the indicated positive index and occurring there to odd order.

Write $n=2^c N>30$, $N$ odd with at least two distinct prime factors. Put $m=\operatorname{rad}N=Mq$, with $q$ the largest odd prime and $L=2^{\omega(M)}$. Use either of the sign conditions

* a power of two is $-1$ modulo the odd part of $q-1$, allowing modulus one, or
* $(q-1)/t\ge 2L4^L$ for the [signature period](sparse-steps.md#2-the-period-from-a-single-prime).

**Claims.** Under either condition there is a witness for every $c\ge0$ in either of the following situations, without an upper bound on the odd exponents.

1. $q>M$, or every odd prime occurs at least twice.
2. $L=4$, $q>4096$, and the sixteen residues $\pm d,\pm2d$ with $d\mid M$ are distinct modulo $q$.

**Other sufficient tests for claim 1.** For $q>M$ one may instead use the hypotheses of [the small rotation criterion](small-rotation.md), including the option with only two odd primes. In particular when $M=p$ is prime, $3$ divides the odd part $e$ of $q-1$, some power of two equals $-1$ modulo $e/3$ and $p^6\ne1\bmod q$, every exponent pattern works. For this last two-prime assertion at $q\le104976$ use [the sampled quarter result](sampled-quarter.md), and above that threshold use the rotation of order three.

There is also a witness for every choice of exponents in the example
$$
 n=2^c\,1229^a\,1997^b\,2477^d\,1000589^e,\qquad
 c\ge0,\quad a,b,d,e\ge1 .
$$
The example uses the first sign condition and a finer quotient. The bound on the number of odd primes in claim 2 does not apply to claim 1.

For $c\le1$ these are consequences of the [quadratic extension](sign-extension.md), [period test](sparse-steps.md), [endpoint descent](endpoint-descent.md) and [four-prime example](translated-polynomial.md). In the all-repeated case, the period test only uses $q>M$ after proving constancy, as explained in the endpoint descent. For the alternative rotation condition at these odd or twice-odd indices use the small rotation criterion itself. The point here is to allow every power of two. At the even indices the conductor four retains the two possible signs without any extra extension. But when all odd primes occur once we can no longer appeal to the squarefree case. A short relation among quarter intervals rules out the remaining symmetry.

![The quarter test compares the two half-block parities at a singleton prime.](full-quarter.svg)

## 1. What is visible at conductor four

Take $c\ge2$. Use [Granville, Theorem 3](https://arxiv.org/abs/1212.6306) for real roots and [the stride-two result](four-complex.md) for $n=4m$. Otherwise write $n=2ms$ with $s\ge4$ even, suppose the roots are nonreal, and assume no witness. Put
$$
 K_v=\mathbb Q(\zeta_v+\zeta_v^{-1}),\qquad
 Z=\operatorname{Norm}_{K_n/K_{4m}}(P^2-2Q-Q(\zeta_n+\zeta_n^{-1})).
$$
By [the even-index comparison](mixed-reflection.md#2-where-the-prefix-ends), $Z$ is one modulo four, since one can remove a repeated prime from $n/(4m)>1$. All odd valuations upstairs are even except possibly at a single degree-one place above $q$. Write $E$ for the parity there, taken as zero if absent. The negative signs upstairs form a prefix on the unit positions through a cutoff $k<n/2$.

The Galois group of $K_{4m}$ is the full unit group modulo $m$ by taking representatives equal to one modulo four. For each $a\equiv1\bmod M$ in this group, $\sigma_a$ lifts to inertia at $q$ upstairs by acting only on the $q$-power roots. It fixes the possible exceptional place. Hence $D=\sigma_aZ/Z$ has even valuation at each odd place. Its signs $v$ have zero multiplicative autocorrelation by Hilbert reciprocity with every conjugate. Indeed at two both entries are units congruent to one modulo four, with split or unramified quadratic algebra. The other finite places contribute trivially by even valuations.

Under the first sign condition, project $v$ onto the full unit group modulo $q$ and then onto opposite pairs. The result is zero by [the cyclic projection argument](sign-extension.md#3-how-the-two-signs-are-recovered), since the first projection preserves zero autocorrelation and the second identifies the involution. As $a$ varies freely at $q$, the projected signs of $Z$ are constant.

Here is the explicit word. Fold $k$ modulo $2m$ as in [the sampled quarter calculation](sampled-quarter.md#1-the-same-test-at-the-odd-radical) to $0\le K\le m-1$, ignoring the nonunit $m$. Put $z=\lfloor(m-K-1)/2\rfloor$. In the symmetric list of odd positions $|j|\le K$, the substitution $j=m-2y$ gives $z<y<m-z$. A complete period contributes $\varphi(M)$ positions in each nonzero class at $q$, an even number. Thus after rescaling the projected sign word is
$$
 F(x)=\sum_{|y|\le z,\ y\equiv x\bmod q}[(y,M)=1]\pmod2
 \qquad(x\ne0).
$$
The lower unit comparison gives orthogonality of $F+E$ to all translates of the primitive-root signature, since the rescaling only permutes these translates. Thus if constant, $F=E$ by the odd weight of that signature. Under the second sign condition use this same orthogonality directly and apply [the several-step period argument](sparse-steps.md#4-varying-the-number-of-differences) with $B_0=1$, yielding $F=E$ as well.

For the small rotation option, use the first projection with an extra quotient by the designated odd subgroup at $q$. This gives exactly [the orbit equation](small-rotation.md#1-the-orbit-equation) for $F$ by the cyclic projection argument with the reduced group order. The interval separation steps in §§2–3 there are unchanged, including the test by translates of the sine unit of multiplier three, available here by the same lower comparison. Hence $F=E$ also in that case.

If $E=1$ the reduced order at $q$ gives $4M\mid q\pm1$, so $q\ge4M-1$. As the representative $x$ runs from 1 to $q-1$, the range of $u$ in $|x+uq|\le z$ changes at most twice. Some constant range spans $M$ consecutive values of $x$. Each fixed $u$ contributes $\varphi(M)$ allowed positions there, contradicting constant one on an odd block. Hence $E=0$ and the cyclotomic factor is a signed square.

If every odd prime repeats, the [square exclusion](squareful.md#5-the-other-powers-of-two) now finishes. Otherwise $z$ is $0$ or $(m-1)/2$ in claim 1 by [separated endpoints](sign-fibers.md#separated-endpoints), and in claim 2 by [the endpoint descent](endpoint-descent.md#2-why-the-intervals-separate). Both are combinatorial implications from the displayed word. For the numerical example we supply the corresponding argument in §3.

These two possibilities allow the original cutoff to move to a multiple of $m$ without crossing a unit. The [transposed quarter lemma](sampled-quarter.md#2-why-an-odd-multiple-of-m-is-impossible) rules out every odd multiple of $m$ since the lower comparisons at $4m$ hold. Consequently the [inverse-slope argument](reflection-bound.md#1-what-this-proves-for-lucas-sequences) gives symmetry (M). In claim 1, if $q$ occurs once it exceeds the product of the other singletons, and if it repeats the totient of the repeated part is at least $q-1>M$. These contradict §§2–3 there for $q\ge7$. At smaller $q$ use [the small-radical proof](mixed-reflection.md).

### Even the individual signs agree

One can transfer the [oriented test](oriented.md) before identifying opposites, without an order condition on two. Modulo $q$, an odd unit position $j$ contributes to $(-1)^{(j-1)/2}j$ by the choice of representative modulo four. In a complete block of $2m$ the positions $j,2m-j$ contribute to opposite classes. Every pair of classes occurs $\varphi(M)$ times among the first half of the block, so the whole block cancels. Translation by $2m$ or reflection within the block negates all contributions, which merely rescales the result. Thus take $0<j\le K$. With $j=m-2y$ these positions give exactly
$$
   (-1)^{(m-1)/2}(-2)\,(-1)^y y,\qquad
   z<y\le(m-1)/2,\quad (y,m)=1.
$$
Hence the oriented sign word is precisely the earlier suffix $T_z$ up to a common multiplier. Its overlap parity depends only on the square class of the shift, since every conjugate difference has zero autocorrelation as above. This identifies the same outstanding interval question in both proofs. In particular the [finite oriented result](oriented.md#2-the-missing-implication) for $q>M$ with $q\le200$ also transfers without either sign condition.

## 2. Test just one singleton, even without dominance

In this subsection assume $q$ occurs once. Write $A_q(x)=[1/4<\{x/q\}<3/4]$. We prove that symmetry (M) is impossible if the list of $d\mid M$, reduced modulo $q$ up to sign, has $l>0$ classes of odd multiplicity and
$$
 q>(4l-3)^{l/2}. \tag{1}
$$
Here $l$ is even since $M>1$.

Indeed, restricting (M) to arguments $Ma$, $a\ne0\bmod q$, the inverse-slope map translates $1/a$ by $sM\bmod q$, nonzero since $q\nmid s$. This gives a connected path after deleting zero from the cycle. The value of the count on the fiber must be constant. By [the divisor formula](singleton-note.md#1-how-translation-counts-the-units), this means
$$
 \sum_{d\mid M} A_q(dx)=\text{constant}\qquad(x\ne0). \tag{2}
$$
To see the change of variable, the terms from divisors not containing $q$ vanish, and the term from the divisor $qM/d$ is the sum of the upper-half bits at $da$ and $da/2$ modulo $q$. That is $A_q(da/2)$, so set $x=a/2$.

Keep only the $l$ surviving directions. Up to complementation on nonzero residues, $A_q$ is the centered interval of radius $D=\lfloor q/4\rfloor$. Work in characteristic two and sum against $X^{2x}$ at every nonidentity $q$th root. With $v=d^{-1}$ the centered interval contributes
$$
 \frac{X^{(2D+1)v}+X^{-(2D+1)v}}{X^v+X^{-v}}
   =\frac{1}{X^{v/2}+X^{-v/2}},
$$
since $2D+1\equiv\pm1/2\bmod q$. Adding all centers has no effect as $l$ is even. Thus the sum of these reciprocal denominators is constant on all such roots.

Clear the denominators. At least two occur, so the polynomial vanishes also at 1. Pair the monomials cancelling modulo $q$ and apply [the lattice lift](small-rotation.md#2-separating-the-rotations) over the ordinary integers with one formal variable for each step $v/2$. Here is the precise bound. Each monomial exponent has coefficients $\pm1$ in all variables except possibly a single zero. If a difference row is entirely even, halve it, which preserves the congruence since $q$ is odd. The resulting row has squared length at most $l$. Otherwise it has at least one entry of magnitude one and squared length at most $4l-3$. Every nonzero minor therefore stays nonzero modulo $q$ by Hadamard and (1). In particular we can lift the steps to nonzero ordinary integers, still distinct up to sign, satisfying all paired equalities over the integers. Take a maximal invertible pivot minor. Assign the nonpivot variables integer representatives of their original residues and solve for the pivots over the rationals. The denominator is prime to $q$ and the solution reduces to the original steps by uniqueness at the pivot columns. Clearing the common denominator preserves nonvanishing and all distinctions up to sign.

The cancellations now hold as a Laurent polynomial identity. Divide back by the denominators and expand at zero. Each lifted step $a$ contributes
$$
            X^{|a|}/(1+X^{2|a|}).
$$
The constant term is zero and the least positive exponent occurs just once, a contradiction. No exclusion of ratios of two is needed.

This also excludes symmetry (E) of the inverse-slope argument, since its extra bit vanishes on the nonunit fiber $Ma$ and the quarter count is the sum of the counts for $Ma$ and $Ma/2$ there. For $M$ the product of two distinct smaller odd primes $p,r$, the obstruction holds for **every** $q$. Indeed $1,p,r$ are distinct up to sign and $pr$ can only collide with 1. Thus $l=2$ or $4$, and (1) suffices for $q>169$. The [small check](audit_full_quarter.py) tests all such triples through $q=256$, finding nonconstant counts on 298 supports with $l=2$ and 23,128 with $l=4$.

A positive $l$ alone cannot guarantee nonconstancy for arbitrary supports. At $q=17$, $M=3\cdot5\cdot7\cdot13$, the eight classes modulo sign each have odd multiplicity. Their sum of quarter bits is constant zero. This counterexample concerns the restricted single-coordinate test only.

In claim 2 with $q$ occurring once we have $l=4$ and $q>4096>13^2$. If $q$ repeats there are at most two singletons. The larger or sole singleton dominates the others, so [the inverse-slope bounds](reflection-bound.md) apply if it is at least seven. Otherwise their product is at most 15 while the repeated totient is at least $q-1>15$. This proves claim 2.

For a version of this test exploiting the multiplicative orders of the steps, see [the singleton calculation](singleton-spectrum.md).

## 3. Four primes with overlapping endpoints

Take the numerical support above. All four primes are $4u+1$ with $u$ prime and $u\equiv3\bmod8$. Consequently a common power of two is $-1$ modulo the four odd parts, by Euler's criterion with the product of the odd exponents $(u-1)/2$. At each smaller prime $p$ take $B_p$ to be the subgroup of order four and let $\mathcal O$ run through cosets of $\prod_{p\mid M} B_p$ in the units modulo $M$.

Since $E=0$, the sign vector of $Z$ itself has zero autocorrelation, by the same finite-place argument as in §1. Project onto the product of the three odd-order quotients by $B_p$ and the full group at $q$. On further identifying opposite elements at $q$ the vector vanishes, by [the simultaneous character argument](overlap-groups.md#1-a-separate-parity-on-each-orbit). Explicitly, the common power of two takes each odd-order character and each root of odd order dividing $q-1$ to their inverses, so the same multiplicity argument applies after evaluation at any character of the three quotients.

Thus the projection of the prefix is zero separately in each coset. To check how this reads in ordinary residues, the representative of an odd $j$ equal to one modulo four is either $j$ or $-j$. These give the same coset since $-1\in B_p$, and the same pair at $q$. Complete periods of $2m$ therefore cancel by reflection. In the folded odd prefix substitute $j=m-2y$ as before. The change of scale permutes the cosets, and the full period now has even weight $4^3$ in each fixed nonzero class at $q$ and each coset. Writing $y=Mx+qd$, the result is
$$
 \sum_{d\in\mathcal O}[|Mx+qd|_m\le z]=0\pmod 2
$$
for all cosets and $x\ne0$, with least absolute residues in magnitude. At zero use pairing of $d,-d$. This is exactly the hypothesis of [the overlap count, §§2–3](overlap-groups.md#2-count-different-displacements-together). Its parameter $D$ is at most $12^3$ since each kernel has size four, and $128D<q$. It follows that $z=0$ or $(m-1)/2$, giving (M) as in §1.

If $q$ occurs once, the eight divisors of $M$ have distinct reductions up to sign and $q>29^4=707281$, so §2 applies. One can also check (2) directly. At $x=1$ just one of the eight terms is one, while at $x=3$ two terms are one. If $q$ repeats and all three other primes occur once, use [the translated polynomial test for four primes](translated-polynomial.md#four-distinct-primes). At most two singletons are handled as in claim 2. This proves the example.

[The sample checks](audit_full_quarter.py) verify the numerical hypotheses, illustrate the change of variables, and test the single-coordinate count at small primes. This argument depends on the linked drafts, particularly the transposed quarter obstruction. The extensions here have no end-to-end Lean verification. No priority claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and checks.
