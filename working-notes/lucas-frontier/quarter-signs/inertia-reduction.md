# Comparing orbits by descent through the 2-part

[Genus test and its limit](plane-test.md) · [Composite descent](composite-orbit.md) · [Local theorem](closed-orbit.md) · [Lean](InertiaReduction.lean) · [Kernel replay](inertia-checks.txt) · [Census](index-census.md)

**Computer-assisted proof draft for mathematical review.** For every admissible Lucas pair as in the [census](index-census.md), the proposed conclusion is a new odd prime away from the discriminant with odd multiplicity at every index with odd prime support exactly that of any one of the following squarefree numbers.

| Argument for starting square ratios | Odd squarefree supports |
|---|---|
| Existing odd subgroup criterion, new orbit choices | 741, 763, 777, 793, 813, 815, 897, 905, 995 |
| Cyclic inertia, §3 | 689, 745, 831, 901 |
| Cancellation with an order-three automorphism, §§4–6 | 703, 915, 921, 949 |

The proof uses both $N$ and $2N$ and the earlier [shared-support sampling theorem](PowerDescent.lean). No bound on coefficients is imposed. The hypotheses do not automatically hold at a variable conductor. In particular the last section gives a reason this criterion cannot finish two other examples.

## 1. Arithmetic setup

Use $K=\mathbb Q(\zeta_N)^+$, $G=(\mathbb Z/N)^\times/\{\pm1\}$, $D=|G|$, $\eta_i=\zeta_N^i+\zeta_N^{-i}$. Write $s=1,-1$ for $N,2N$ respectively,
$$
 z=s(P^2/Q-2),\qquad B_i=P^2-Q(2+s\eta_i)=sQ(z-\eta_i).
$$
Let $H$ be an odd subgroup of order $h$, $M=K^H$, $I=H\cup kH$, $k\notin H$. The [orbit table](inertia-orbits.txt) begins each row with $N,h,k$, a generator of $H$, the size of the starting subgroup $J$, and its computed digit rank. In the first nine cases $J=\langle H,k\rangle$. In the other eight $J=H$. All ranks equal $D-D/|J|$. Also $J$ fixes every place above $N$, checked directly by reduction modulo each complementary conductor. We rely on [the composite projected class theorem §§1–3](composite-orbit.md). On the component of square classes of even valuations killed by the $J$-sum, the dyadic digit determines the class and recovers its signs. The same holds for $H$.

At failure the [valuation argument](composite-lift.md) gives even valuations for $B_i$ outside $N$ and the $B_i$ are dyadic units. For $Q\equiv2\bmod4$ the projected digit of $B_1$ is $e_H\eta_1^2$ with $e_H=1+\sum_{a\in H}a$ on binary modules. The computed signature differs from every projected prefix in the ordering by least positive representative, including the empty and full prefixes. This excludes the row since a negative set of $B_1$ is a prefix or its complement. Both local programs check it.

Otherwise set $U_i=B_i/\lambda_i$ with $\lambda_i=1$ for even $PQ$ and $\lambda_i=1+c'\eta_i$ for odd $PQ$, where $c'=\pm1$ agrees with $sQ$ modulo four. As in [composite descent §4](composite-orbit.md), the ratios have zero digit. Their valuations outside $N$ are even. For $i,j\in J$ their $J$-sum vanishes by conjugation, so valuations over $N$ are also even and the ratios are squares. This completes the starting comparison for the first nine cases.

In the other eight cases put
$$
 v=N_{K/M}U_1,\qquad w=v/(k v)\in M^\times.
$$
The class of $v$ in $K$ equals that of $U_1$ since $h$ is odd. It suffices to prove $w$ square in $M$. This is the only missing comparison for $I$.

* The signs of $U_1$ are constant on $H$-cosets. Its negative set is an interval between two cuts, or its complement. One cut comes from $B_1$ and one is at $0,N/6$ or $N/3$ from $\lambda_1$, with cuts taken on the ordered unit labels. The program tests all these intervals. The only invariant ones are empty or full. Thus $w$ is totally positive.
* Only $q=\max\{p:p\mid N\}$ can give odd valuations of $B_1$ among the index primes. Reduction at a prime $p\mid N$ forces $N/p\mid p\pm1$, as the residual root of unity has order $N/p$ and its trace is rational over the prime field. The ideals of the $\lambda_i$ are conjugation-invariant by the cyclotomic factorizations of $1\pm\eta_i$. Whenever $N/q\mid q\pm1$, the chosen $k$ is $\pm1$ modulo $N/q$. Hence it fixes places over $q$. This proves even valuations of $U_1/U_k$ everywhere.
* An even-valuation class of zero digit gives an extension unramified at every finite place, including two. These properties descend for $w$ from $K$ to $M$ since the relative degree is odd. Thus the extension by $\sqrt w$ splits at infinity and is everywhere unramified.

## 2. Two ways to descend a potential obstruction

Allow a list of auxiliary rational primes $\ell$ split completely in $K$ where $w$ has square residues at every place. At such primes the representatives used here are units. Equivalently the extension splits there. The space of everywhere unramified square classes of $M$ split at infinity and all those places is a Galois-stable binary space. We can also impose a zero sum under any odd subgroup.

**Fixed-vector step.** A nonzero subspace stable under a finite abelian 2-group $T$ contains a nonzero $T$-fixed class. Indeed $1+\tau$ is nilpotent for each generator $\tau$ by the power-of-two identity. Pass to successive kernels, which are stable under the remaining generators. See [fixed_test](InertiaReduction.lean). Put $L=M^T$.

**Inertia step.** Suppose $T$ is cyclic and a prime is totally ramified in $M/L$. For a fixed nonsquare class $u$, $E=M(\sqrt u)$ is Galois over $L$. Its order-two kernel over $M$ is central. The inertia group over that prime maps isomorphically to $T$, since $E/M$ is unramified and ramification indices multiply. Hence the extension group is a direct product and $E$ is the compositum of $M$ with a quadratic extension of $L$.

**Odd-action step.** Alternatively suppose an automorphism $\kappa$ commuting with $T$ has order three on $M$ and restrict to the kernel of $1+\kappa+\kappa^2$. The fixed class $[u]$ supplied above lies in this kernel. For $\tau\in T$ choose $b_\tau^2=\tau u/u$. Then
$$
 c_\tau=b_\tau/\kappa b_\tau,\qquad
 c_{\tau\nu}=c_\tau\,\tau c_\nu.
$$
The possible sign in composing square roots cancels. This is [quotient_cocycle](InertiaReduction.lean). Hilbert 90 writes $c_\tau=\tau a/a$. Consequently $y=(u/\kappa u)/a^2\in L^\times$. Replacing $y$ by $y/\kappa y$ puts its class in the zero-sum space already over $L$. Its restriction is still nonzero since $1+\kappa$ is injective there by [three_test](InertiaReduction.lean). This argument tolerates arbitrary abelian 2-parts without a ramification assumption.

In both cases we have produced a class downstairs with **nonzero restriction to $M$**. It is totally positive, split above the auxiliary primes, and unramified outside $N$ since $M/L$ is unramified there. In particular it is unramified over two. Primes above $N$ must be allowed downstairs. In the odd-action case their valuation parities vanish wherever $\kappa$ fixes the prime. These statements also apply after taking conjugates and odd-degree norms.

### Supplying the auxiliary splitting

For each listed $\ell\equiv\pm1\bmod N$, reduce all $\eta_i$ into $\mathbb F_\ell$ and enumerate $x\in\mathbb P^1(\mathbb F_\ell)$. Require the nonzero quadratic characters of $x-\eta_i$ to agree within each $H$-coset separately. Also run two separate tests on $(x-\eta_i)(c-\eta_i)$ for $c=\pm1$. The first factor at infinity is 1. The survivors in the unadjusted test are exactly $2,-2,\infty$, and in the adjusted tests just $c$. All have no zero entries and characters agreeing across **all** cosets. Changing the prime over $\ell$ only permutes the cosets. These finite checks give splitting by the argument of [the period comparison §2](period-bridge.md), taking $x=z$ or infinity for $\ell\mid Q$, and $c=-c'$ for odd $PQ$. Whenever the list is empty no splitting is assumed.

## 3. Cyclic inertia and a one-dimensional kernel

| $N$ | $[M:\mathbb Q]$ | $L$ inside the real field of conductor | $[L:\mathbb Q]$ | $|T|$ | Totally ramified above | Rank attained |
|---:|---:|---:|---:|---:|---:|---:|
|689|24|13|6|4|53|12|
|745|8|5|2|4|149|4|
|831|12|277|3|4|277|7|
|901|32|53|2|16|17|4|

Here $L$ is the unique subfield of the indicated degree. In the first two rows $H$ lies in inertia at the larger prime and $T$ is the remaining inertia there. For 831 the full real group identifies with the units mod 277 by fixing the component mod 3. Inertia at 277 surjects onto this group. For 901 the subgroup $H$ of order 13 lies on the 53 side and the units mod 17 give the full order-16 kernel over $L$. Thus the inertia step applies.

Let $S$ contain all primes of $L$ over $N$, also those above 2 for 831. The class group after inverting $S$ is trivial. In degree $d$ and prime conductor $p$ use the totally real Minkowski bound $\lfloor d!p^{(d-1)/2}/d^d\rfloor$. At 689, 745, 901 the bounds are 9, 1, 3 respectively and leave only principal inert or inverted primes. At 831 the bound is 61. The split primes are $2,13,19,37,41,59,61$. For each except 2 the program verifies a period element of absolute norm that prime times a power of two. Conjugating gives all primes above it.

Every downstairs class is therefore an $S$-unit modulo squares. This space has dimension $d+|S|$. The [residue-character calculation](inertia-primes.py) reaches $d+|S|-1$ in each case. The one-dimensional kernel is accounted for by the unique quadratic subextension of $M/L$, unramified outside $N$ and split at all auxiliary primes. Its class restricts to zero upstairs, a contradiction. This is why the calculation can stop one dimension short.

The certificates use periods $\theta_i=\sum_{j\equiv i\bmod d}\zeta_p^{g^j}$ for a primitive root $g$ and $0\le j<p-1$. Vectors specify linear combinations. The code evaluates norms by products of conjugates modulo split primes until their product exceeds twice the triangle-inequality bound. It includes $-1$, the other conductor prime, the norm of $2-\eta_1$ from the real prime field, and 2 when inverted. The [output](inertia-primes.txt) lists all auxiliary primes. Traces for $\ell\equiv-1$ are computed in the quadratic extension and checked by the trace recurrence.

## 4. Removing an entire 2-part

For the other four comparisons take $T$ to be the Sylow 2-subgroup of $\operatorname{Gal}(M/\mathbb Q)$ and $\kappa=k$ on $M$. In each case $k^3\in H$, $k\notin H$. The starting class $[w]$ has zero $\kappa$-sum by telescoping. Apply the odd-action step.

| $N$ | $k$ | $[M:\mathbb Q]$ | Odd field $L$ | Places over $N$ possibly moved by $\kappa$ |
|---:|---:|---:|---|---|
|703|132|108|degree 9 at 19 times degree 3 at 37|none|
|915|14|48|degree 3 at 61|above 3|
|921|2|18|degree 9 at 307|above 3|
|949|105|144|degree 3 at 13 times degree 3 at 73|none|

The products denote composita of the indicated prime-conductor fields. These descriptions follow by CRT and projection to the odd parts. At 703 and 949, $H$ has order three in the larger prime component, and $\kappa$ generates the remaining cubic factor there. The smaller prime is not a cube modulo the larger one, so its Frobenius generates that cubic factor. The larger prime has that factor as inertia. Both fix every prime as required. At 915 and 921 the remaining field comes from the largest prime. At 915 the prime 5 is inert there. At both indices 3 splits completely.

### Signature fact used below

For a totally real cyclic field $A$ of degree $d=3$ or 9 here let $B$ be its index-three subfield. Suppose all characters of exact order $d$ are primitive of conductor $f$. Full rank $d-d/3$ for signs of circular units on the component killed by the relative norm implies oddness of the ordinary class group on that component. Thus a totally positive square class on that component with even valuations is trivial. Indeed its half ideal class has order dividing two and is on the same component. Once principal, use the full unit signs to eliminate the remaining unit on that component, by Dirichlet and odd averaging.

For clarity, here is the regulator justification, also for composite $f$. Use log coordinates on the embeddings of $A$ and let $b$ be the vector obtained by summing $\log|1-\zeta_f^i|$ over each fiber of the real labels modulo sign. Differences of shifts are logs of norms of real sine quotients. On the integral lattice with coordinate sums zero on each triple over $B$, convolution by $b$ has determinant in absolute value
$$
 \prod_{\operatorname{ord}\chi=d}\frac{\sqrt f}{2}|L(1,\chi)|
   =\frac{h_A R_A}{h_B R_B}.
$$
The first expression is the primitive even character log-sine formula. The second follows from the analytic class number formulas and the conductor-discriminant formula. The lattice is generated by differences inside triples, so its image consists of relative units at the log level. Its covolume is $3^{[B:\mathbb Q]/2}$. The relative unit lattice has covolume $R_A/R_B$ times a power of $\sqrt3$, by projecting the full log lattice onto the constant-on-triples subspace. Indeed the norm image contains cubes of the downstairs units and the orthogonal projection repeats the norm log divided by three. Consequently the 2-part of the relative index is that of $h_A/h_B$. On the 2-parts extension and norm identify the fixed class group with the downstairs group. The tested units are differences of shifts projected by another difference within triples, so full sign rank proves the relative index odd. Signs give the rank of the log lattice modulo two here because the norm-one units contain no $-1$. This establishes the fact.

## 5. The two fields of prime conductor

**915.** The cubic at 61 has full relative signature rank two. Only the three primes above 3 need be inverted. On the moving part, the space of classes with even valuations elsewhere has dimension at most four by the signature fact and the two possible dimensions of moving valuation parities. More explicitly the unit part has dimension two and the moving part of the ordinary 2-class group is zero. In [the cubic checker](inertia-cubic.py) the period vector $(-11,-9,-7)$ has absolute norm three. Its conjugate ratios and those of the normed sine quotient for multiplier 63 give residue rank four using 1831 and 7321. Hence no nonzero class survives. In evaluating the sine quotient modulo these primes the root-of-unity factor is square since it has odd order.

**921.** No auxiliary split primes are needed. Let $u$ be the norm of the sine quotient of multiplier 5 from the real field at 307 down to $L$. Its conjugates give all nine signatures. At the nine primes over 3 its conjugates give only seven independent quadratic residue bits. But the conjugate ratios $u/\kappa u$ give **all six** dimensions of the component killed by the sum over the order-three subgroup. The choice of either generator gives the same span.

Pair the descended class with these units by quadratic Hilbert reciprocity. The contribution at infinity vanishes by positivity, at two by unramifiedness, and at odd primes outside 3 by even valuations. At the nine places above 3 the pairing is the dot product of valuation parities with residue characters. The moving space is nondegenerate under this pairing since odd averaging is a self-adjoint projector. Thus the moving valuation vector vanishes. The class is now trivial by the signature fact. The [finite calculation](inertia-nine.py) takes place in $\mathbb F_3[Z]/\Phi_{307}$, where the residues of $u$ are signs since 3 splits in $L$. It counts distinct products of shifts and of their order-three differences. The [output](inertia-nine.txt) records both ranks.

## 6. The two composita

At 703 and 949 the descended class has even valuations everywhere. It suffices to kill its norm images in the cyclic subfields corresponding to characters nontrivial on $\kappa$. Indeed the group has odd order, and over an algebraic closure of the binary field its character spaces separate the module. Summing over the kernel of a character acts as identity on that character space. The norms retain positivity, even valuations and splitting at auxiliary places. At 703 the group is $C_9\times C_3$. At 949 it is $C_3\times C_3$.

* In the larger prime's cubic subfield use the signature fact at 37 and 73.
* At 703 the order-nine quotients active on $\kappa$ are given by log weights $(1,3),(1,6)$ modulo nine on the two local primitive-root exponents. Their primitive characters have conductor 703. The image of $\kappa$ generates the order-three subgroup. The tested relative signs have rank six in each, so use the same fact.
* The two mixed cubic quotients at either conductor have weights $(1,1),(2,1)$ modulo three. We give a direct check for both, avoiding any class number or sign assumption.

For a mixed cubic field, invert all places over the conductor and every split prime at most five. The discriminant is $N^2$. For every larger split prime through $\lfloor2N/9\rfloor$ an exact period norm is that prime times a product of smaller split primes and conductor primes. Conjugation and induction prove generation of the class group after accounting for the inert principal primes. The periods here sum $\zeta_N^j$ over primitive exponents with each of the three specified log weights. The search is bounded and all norm checks use exact CRT with explicit bounds. Thus the class is an $S$-unit modulo squares. Each ramified prime has only one place and contributes nothing on the moving part. With $b$ inverted split primes the moving dimension is $2+2b$ by the unit theorem and averaging. Ratios of consecutive conjugates of the supplied vectors attain this full rank at the auxiliary primes. The [checker](inertia-cubic.py) and [log](inertia-cubic.txt) give the prime lists and dimensions. This finishes the missing starting comparisons.

## 7. From comparison to contradiction

In all 17 cases the $U_i$ have the same square class on $I$. For $4\mid Q$ use $t=1/z$, $a_i=\eta_i$. For even $P$ take $c=\pm2$ agreeing with $z$ modulo eight. For odd $PQ$ take $c=-c'$. In the finite cases $t=z-c$, $a_i=1/(\eta_i-c)$. The factors $1-ta_i$ have square ratios, using the sine quotient for the ratios at $\pm2$. Their product is square over $K$ and descends to $M$ by odd degree. This supplies a point on $y^2=\prod_{i\in I}(x-a_i)$ with $x=1/t$.

Apply [composite descent §4](composite-orbit.md) and [the closed local theorem §4](closed-orbit.md). Subsequent Kummer ratios already have zero $H$-sum by the two odd orbits, even before placing valuation restrictions at the index primes. Thus only the full $H$-projected test is needed for global division. The local checks include all branch reversals and torsion corrections. At 703 the orbits split locally and the trace obstructions apply. At 831 the two even centers use the second differential with $S=1$, as in [orbit descent §6](orbit-descent.md). In all other cases the first deep test suffices. Every needed shallow test gives an insoluble equation or a mismatch outside the branch space. This contradicts failure, conditional on the cited paper arguments.

The [primary program](inertia-orbits.py) calls [closed-orbit.py](closed-orbit.py). The five tuples are for infinity, $2,-2,1,-1$, in order. They contain torsion rank, branch rank, deep result, shallow result. The [independent local program](audit-inertia.py) uses primitive trace coordinates via CRT, circular differences instead of averaged columns, and solves Artin–Schreier equations by cyclic prefix sums. It compares the required ranks, deep tests and shallow outcomes. Raw shallow counts can differ because different Artin–Schreier solutions differ by branch masks. Both computations require nonzero obstruction after allowing all masks. [Local audit log](audit-inertia.txt).

## 8. Where this method stops

At 679 and 903 every subgroup of odd prime order fails the projected digit requirement. The [exhaustion](inertia-stops.py) computes the ranks of differences under a generator, with [results](inertia-stops.txt). The best order-three results are 190 of 192 and 164 of 168 respectively. The order-seven result at 903 is 204 of 216. If any larger odd subgroup passed, projection onto each of its prime-order subgroups would give full rank there, impossible. Thus changing the orbits alone cannot finish these indices with this hypothesis. The [weaker paired criterion](orbit-ambiguity.md) is a different possibility. No counterexample to the Lucas rule follows.

## Reproduction

Run from this directory with Python 3.10+, SymPy and assertions enabled.

```sh
python3 -B inertia-primes.py
python3 -B inertia-cubic.py
python3 -B inertia-nine.py
python3 -B inertia-orbits.py > inertia-orbits.txt
python3 -B audit-inertia.py
python3 -B inertia-stops.py
python3 -B audit-inertia-fields.py
```

For Lean 4.34.1 use the compiled dependencies of [TraceScreen](TraceScreen.lean) and an output directory on the Lean path. Run `lean -o InertiaReduction.olean InertiaReduction.lean` followed by `leanchecker -v InertiaReduction`. The three lemmas cover the fixed-vector step, sign cancellation and the order-three test. The global number-field arguments, Jacobians and numerical certificates remain outside the Lean kernel. The two local implementations share the underlying theorem. A [second check](audit-inertia-fields.py) reconstructs the field degrees, inertia orbits and all 87 auxiliary character screens by a trace recurrence and bitsets. See the [output](audit-inertia-fields.txt). The norm, regulator and unit-rank arguments do not have two full implementations.
