# Four equal square classes are enough

**Computer-assisted proof draft.** We had been trying to show that a hypothetical failure forces the ratio between labels 1 and 2 to be a square. That specific comparison can be hard to recover when the ordinary class number is even. We can use *any* four labels whose classes must agree. Their product supplies a point on a curve. Equality of their classes supplies a half of a related point. A binary system tests all its possible signs simultaneously.

![At 221 the orbit has six members, four suffice and doubling is absent.](square-orbits.svg)

## 1. Scope

Let $P,Q$ be coprime nonzero integers with distinct roots $\alpha,\beta$ of $X^2-PX+Q$ and nontorsion root ratio. Put $U_0=0,U_1=1$ and $U_{i+2}=PU_{i+1}-QU_i$. A witness is a prime outside $P^2-4Q$ first dividing the sequence at the given positive index and occurring there to odd order.

Let $N>30$ be **composite, squarefree and coprime to six**. The criterion below has no upper bound on $N$ or its number of prime divisors. Here is a finite application, using it together with the complementary tests in §6.

**Claim for the comparison set.** For all 170 such $N\le1200$, a witness exists in the following cases, for both real and nonreal roots.

| Coefficients | Indices |
|---|---|
| $P,Q$ odd, $Q\equiv5,7\bmod8$ | $NL$ and $2NL$, for every positive $L$ whose prime divisors divide $N$ |
| $4\parallel Q$ | $N$ and $2N$ |

In the first row $L$ can contain any powers of the primes of $N$. The [sampling argument](index-reduction.md) reduces this to $L=1$ since $Q^L\equiv Q\bmod8$ and $\alpha^L+\beta^L$ is odd by the period three modulo two. Every prime of the stride divides the base index, so a sampled first appearance lifts to a first appearance at the required index. The depth in the second row changes upon sampling.

The [preceding comparison](sign-recovery.md#3-reproducing-the-comparison) reached 121 of these supports with just one parity assigned to each of the two odd coefficient classes. These are counts for specified methods and include earlier results.

## 2. Recover an orbit even with unknown class group

Let $K=\mathbb Q(\zeta_N)^+$, $G=(\mathbb Z/N)^\times/\{\pm1\}$, $\eta_i=\zeta_N^i+\zeta_N^{-i}$, $s=1,-1$ for $N,2N$ respectively, $z=s(P^2/Q-2)$. Use the following parameters.

| Case | Center $z_0$ | $T_i$ |
|---|---|---|
| Odd coefficients as above | $-c$, where $c=\pm1$ is congruent to $sQ\bmod4$ | $(z-\eta_i)/(z_0-\eta_i)$ |
| $4\parallel Q$ | $\infty$ | $1-\eta_i/z$ |

The local parameter $w$ is $z-z_0$ at finite centers and $1/z$ at infinity. Its 2-adic valuation is exactly two. In the odd case this follows from $P^2\equiv1\bmod8$ and the two allowed residues of $Q$. The finite reference factors are units, by the order of the root after reduction and $(N,6)=1$.

Suppose the [prefix comparison](sign-recovery.md#1-separate-the-two-uses-of-unit-signs) separates the reference cutoff from all others, identifying the ends. For the entire comparison set this is the earlier finite check. A failure to find a witness would give matching signs and even valuations by [return parity](matched.md#1-the-parity-of-a-returning-prime). In particular, writing $y=[T_1]$ in additive square classes and $\partial_j=1+j$ in the binary group ring, we have
$$
                         \partial_j y\in C\quad(j\in G).
$$
Here $C$ is the space of ordinary unramified quadratic characters of $K$. Indeed the adjustments to the matched factor are rational scalars, which cancel in ratios. The ratios are totally positive, of even valuations and one modulo four at two. This last condition gives local unramifiedness. We make no assumption that $y$ itself belongs to $C$.

Let $R$ be any real sign row of a circular unit $E_v(\zeta_t)$, $t\mid N$, $t>1$, or any row of quadratic residue bits of its conjugates at a prime above $\ell\equiv1\bmod4N$. For each such row [polarization](polarization.md#1-the-statement) gives
$$
                \partial_g^a R C=0 \quad(g\in G),
$$
where $a=3$ for sign rows and $a=2$ suffices for the finite rows. For signs apply polarization to the sum of two signs at embeddings 1 and $g$. It kills the invariant classes becoming squares over $\mathbb Q(i,\zeta_N)$. For the finite rows the selected prime splits in that field, so the residue bit itself kills such classes. Passing to the dual reverses the row and changes the outside factors only by translations.

Thus each of the following rows kills $y$, without any class number hypothesis.
$$
                         \partial_g^a\partial_j R.                 \tag{1}
$$
One can use a subset, increase $a$ or take binary sums. If $C^G=0$ we can use the stronger test from [sign recovery, §2](sign-recovery.md#2-adding-rows-invisible-to-ordinary-characters). Namely, include the unmodified rows $R$ and the indicators of cosets of the odd-order subgroup of $G$ in a span. **Any difference** $\partial_h$ in that span kills $y$. Indeed the span kills $C$ by the common-kernel argument, and $\partial_h y$ then belongs to $C^G$ since $\partial_j\partial_h y=0$ for every $j$.

Take all labels $h$ where a comparison $\partial_h y=0$ has been certified. Then $T_h/T_1$ is a square in $K$. The full set of true comparisons is a subgroup by multiplication of translates. The procedure only needs four distinct certified labels. At $N=221$ the finite rows in (1) give
$$
                 1,\ 16,\ 35,\ 69,\ 101,\ 103 .
$$
Doubling is absent from this list. We use the first four labels, without asserting that the other comparisons are impossible.

## 3. What the half must satisfy

Use $a,b,c,f$ now for the traces of the four labels and let $u=\prod_v(1-z_0v)$ for the finite centers, $u=1$ at infinity. Use the [quartic and cubic](composite-half.md#4-a-quartet-with-uniform-bad-reduction)
$$
 Z^2=u\prod_v(z-v),\qquad Y^2=X(X-r)(X-t),\qquad
 r=u(a-b)(f-c),\quad t=u(a-c)(f-b).
$$
A point $A$ exists over $z$ since $\prod T_i$ on these four labels is a square, and the center has a point $A_0$ by the twist or leading coefficient. Under $X=u(f-b)(f-c)(z-a)/(z-f)$ the three Kummer ratios between $A$ and $A_0$ are the first three $T_i$ divided by the fourth, also at infinity by a limit. Thus $A-A_0$ has a global half by the usual Kummer map for the cubic with three rational roots. No second global half is needed.

At an odd place away from $N$, the three differences of cubic roots are units. Above $p\mid N$, compare the four labels modulo $N/p$ up to sign. If all distinct, the differences are again units. If all coincide, the differences have valuation two. Indeed each trace difference factors up to a unit as the product of two differences of roots of unity. In the collision case just one has order-$p$ ratio, giving valuation one. Inversion is nontrivial on the remaining roots, so the ramification index from the real field to the full field is one. The three differences of cubic roots are each products of two trace differences times the twist, which is a unit.

In both cases the Kummer coordinates of the half have even valuations. In the second case scale $X$ and the roots by a uniformizer to the power minus two before testing valuations. With separated roots at most one valuation can be positive, and at a pole all three valuations agree. The cubic equation proves evenness. For mixed collisions one may simply use test units locally square at those places, as in §5. In all cases take the product of the other two coordinates in place of a zero coordinate, and ones at infinity.

## 4. A single binary system for all places above two

Work in $\mathcal B=\mathcal O_K/2$, a product of finite fields. Label doubling is Frobenius $\sigma$. Put $A_v=1/(z_0-v)$ at a finite center, $A_v=v$ at infinity, and
$$
 S=\sum_v A_v,\qquad R=(A_a+A_b)(A_f+A_c),\qquad
 T=(A_a+A_c)(A_f+A_b).
$$
Require $S$ to be a unit. Let $D_r,D_t,D_s$ be the digits of $r,t,r-t$ under $D(x)=(\sigma x-x^2)/(2x^2)\bmod2$ on dyadic units, after removing even powers of two when needed.

The [center calculation](half.md#synchronizing-the-local-choices) gives $b_0^2+b_0=S$ from $b_0=(Y(A)/Y(A_0)-1)/2\bmod2$. If this has no solution the quartet already contradicts failure. Otherwise $1+b_0$ is a unit and the slope for $A-A_0$ has valuation minus one at every dyadic place. The [one-digit equations](half.md#the-one-digit-calculation) for the global half give
$$
 \begin{aligned}
 S^2W&=b_0^2, & i^2+i&=RW, & j^2+j&=TW,\\
 x&=(R+T)W+i^2D_r+j^2D_t,\\
 y'&=TW+i^2(1+D_r)+(i+j)^2(1+D_s).
 \end{aligned}
$$
Here $W=1/(1+b_0)^2$ because $S=b_0(1+b_0)$. The values $x,y'$ are the digits of the first two Kummer coordinates. **Every equation is binary linear** in the unknowns. We allow more choices than the global signs may actually realize.

Let $s_1,s_2$ be the real negative sign vectors of these coordinates. The third is $s_1+s_2$. At every embedding the bit for the least cubic root vanishes, since a point on the cubic has $X$ at least that root. For every admitted unit $V$ with sign row $v$, [Hilbert reciprocity](one-unit.md#2-the-forced-zero) requires
$$
             v\cdot s_1=\operatorname{Tr}(D(V)x),\qquad
             v\cdot s_2=\operatorname{Tr}(D(V)y').
$$
All odd contributions vanish by §3 or the local restrictions in §5. Inconsistency proves the witness claim.

For computation the digit of a trace difference $a-b$ is $b/(a+b)$ modulo two by substitution. The twist digit at $-1,1,\infty$ is respectively $S,S+S^2,0$. The digits of $E_v(\zeta_t)$ are $1/(1+\zeta_t)+1/(1+\zeta_t^v)$ by the geometric sum and doubling. At a split algebra all these equations are used on the full product, so no synchronization hypothesis is hidden in the calculation.

## 5. Choices and independent checks

The [certificate file](orbit_quartets.txt) gives $N$, the maximum number of finite primes, the size of the certified list of labels, and four labels. Use the first indicated number of primes of the form $4Ni+1$ with $1\le i<50$. The same labels work at all three centers.

The stronger fixed-space test in §2 is used at $N=pq$ when at least one prime is three modulo four or the primes are mutual quadratic nonresidues, by [the inertia wedge argument](paired-support.md#5-a-local-sufficient-condition-for-the-fixed-space-to-vanish). Two further applications use exactly that argument. At $595=5\cdot7\cdot17$ the quadratic coordinates modulo signs are the bits at 5 and 17. Inertia at 17 and Frobenius there span, since 17 is nonsquare modulo five. At $665=5\cdot7\cdot19$ take the bit at five and the sum of the bits at seven and nineteen. Inertia at seven and Frobenius there span since seven is nonsquare modulo five. Elsewhere the calculation can use (1) alone, using exponent three also for finite rows, except at 221 where only finite rows and exponent two are used.

For the final Hilbert tests only two rows of the certificate file need local precautions.

* At 35 each of five and seven has a unique place in $K$. The orders of five modulo seven and seven modulo five up to sign are three and two respectively. Use ratios of conjugate units, which have square residue there as the residue character is invariant. Also $-1$ is locally square since five is one modulo four and the residue degree at seven is even.
* At 221 the labels all agree up to sign modulo 17. Only places over 17 can have mixed collisions. Use ratios of units under automorphisms with representative one modulo 13. They act by inertia at 17. Also $-1$ is square there.

Run the following from this directory with Python 3.10+ and SymPy, with assertions enabled.

~~~sh
python3 audit_sign_recovery.py
python3 audit_square_orbits.py
python3 verify_orbit_rows.py
python3 verify_orbit.py
~~~

The [primary check](audit_square_orbits.py) uses the real basis of primitive trace powers and polynomial arithmetic modulo the cyclotomic polynomial. It solves the equations by varying $b_0,i,j$ over the kernels of $u\mapsto u^2+u$. Changing $b_0$ by an idempotent $e$ adds $e/S^2$ to $W$. A corresponding change of $i$ is $e(A_a+A_b)/S$, and similarly for $j$ with $A_a+A_c$. Thus all the variation columns solve their Artin–Schreier equations. It suffices to solve for signs using an independent subset of sign rows, including a basis for the free sign choices, and test whether the least-root conditions can all hold.

The [independent orbit check](verify_orbit_rows.py) uses generators at the separate primes, different elimination and direct finite-field evaluation of circular units. The [independent half check](verify_orbit.py) sets up the equations directly in the binary cyclic ring with $X^N=1$. In it the idempotent $e=\sum_{(j,N)=1}X^j$ projects onto primitive roots by the Ramanujan sum. Indeed at a root of order $d\mid N$ the value is $\varphi(N)/\varphi(d)$ times $\mu(d)$ modulo two. Only $d=N$ gives one. In this component the trace of a symmetric element $U$ paired with $X^j+X^{-j}$ is the coefficient $U_j$. This follows by expanding in symmetric pairs and using $eU=U$, since the trace of a pair is the coprimality indicator. The constant term of a symmetric element in this component is zero by the same product identity at index zero. Thus the half-length dot products in the check implement the real trace. Allowing unknowns in the larger symmetric space only weakens the necessary equations. The independent check verifies invertibility of $S$ on the primitive component by polynomial gcd and reduces all the equations together.

## 6. Accounting for the whole set

| Test used in order | Supports counted here |
|---|---:|
| [Fourth powers](fourth-powers.md), single shifts with multipliers 3 and 5 where allowed | 48 |
| [Transitive halving](composite-half.md), the seven listed supports prime to six | 7 |
| [Quartic field](joint-quartic.md) at 65 and 1105 | 2 |
| §5, all three shallow centers | 113 |
| **Total** | **170** |

For the first row the [earlier script](audit_paired_support.py) tests every eligible divisor. For the second row run the two checks in the linked note. To justify the third row take the degree-four field of conductor $65$ there. Use the difference of the discrete logarithms at five and thirteen, each to base two, modulo four. It kills doubling and inversion. Three is a nonsquare at five and a square at thirteen, so $w(3)=1$. At $1105=65\cdot17$, seventeen has the same pair of quadratic bits and $w(17)=1$. The joint quartic bound therefore works for both odd-coefficient choices.

For $4\parallel Q$, the same field $E$ works directly. A missing witness would make $F=P^2-2Q-sQ\eta_1$ of even valuations by the matched-sign test. It is one modulo four and its digit $(F-1)/4$ is $\eta_1$ modulo two. Thus its norm to $E$ defines a character unramified at finite places. By [the fixed-character argument](joint-quartic.md#2-a-fixed-character-test) the digit of that norm must be constant across the four dyadic places. But tracing $\eta_1$ first to conductor 65 gives a primitive trace there, at 1105 by summing the lifts and removing the one of order 65. Its further trace to $E$ is one coset sum of the primitive trace basis. The four disjoint coset sums are independent, permuted transitively, so one of them cannot be constant. This gives the contradiction.

[OrbitTrace.lean](OrbitTrace.lean) verifies the normalization and change of a center column, the lift of the change to a Kummer equation, the implication from an operator relation to equality on a class, and the correlation identity of the [earlier reflection test](paired-support.md#2-why-collisions-do-not-cost-a-trace-equation). From **../../lean** run **lake env lean -DwarningAsError=true ../lucas-frontier/sieve/OrbitTrace.lean**. Lean 4.24.0 reported only standard axioms. The number-field implications and elliptic descent are proof drafts, and the certificate computations run outside Lean. No universal assertion about the success of the tests or priority claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with proofs, testing and writing.
