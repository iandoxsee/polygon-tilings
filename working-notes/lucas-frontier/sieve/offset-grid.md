# Separating a moving angle from the reference angle

**Proof draft for independent review.** Under a simultaneous congruence on the conductor, we can drop the distance test to a rational center altogether. The remaining issue is whether the moving interval gives the very same binary word as the reference. A simple height bound prevents that equality. The argument allows the coefficients to vary with the index.

## Scope

Use the [retained conductor normalization](power-centers.md#1-one-normalization-for-all-coefficients). Take nonzero coprime integers $P,Q$ with $P^2<4Q$ and nontorsion root ratio. Write $U_0=0,U_1=1,U_{i+2}=P U_{i+1}-Q U_i$. A witness at $n$ is a prime outside $P^2-4Q$ first dividing $U_n$ there, to odd order.

Choose an odd divisor $D$ of $n$ containing all odd prime factors of $n$. Let $q$ be its largest prime and $M=D/q^{v_q(D)}\ge5$. Put $t=n/D$ for odd $n$, $n/(2D)$ otherwise. Require $4\mid Q^t$ if $Q$ is even. Let $\theta=\arccos(|P|/(2\sqrt Q))/\pi$ and $\rho=\|t\theta\|$ for odd $n$, $1/2-\|t\theta\|$ otherwise, using distance to the nearest integer.

Write $F_x(y)=[\|y\|<x]$ on the circle. On unit residues $i$ modulo $D$, let

$$ W(i)=F_\rho(i/D)+T(i/D)\pmod2. $$

Here $T=0$ for even $Q$. For odd $Q$ let $a\in\{1,-1,2\}$ represent $2\cos(2\pi\rho)$ modulo four, reducing the odd denominator. Take $T=F_{1/6},F_{1/3},0$ respectively. The cutoff convention at a point of equality is immaterial on units by nontorsion and $M\ge5$.

**Claim.** Fix $k\ge2$ and $B_0\ge1$. Allow at most $k$ distinct primes in $D$. At every $p^e\Vert D$ choose an odd $b_p\mid p-1$ with $b_p\le B_0$. Assume there is one integer $j\ge0$ such that simultaneously

$$ 2^j\equiv-1\pmod{p^{e-1}\operatorname{oddpart}(p-1)/b_p}. $$

For all sufficiently large $D$ depending only on $k,B_0$, **if $W$ takes both values then a witness exists**. No inequality comparing the prime factors is needed. The proof gives no effective threshold. In the returning case $E=1$ below even a constant word is impossible under failure, by [the inertia comparison](power-centers.md#2-isolating-the-short-interval) applied directly to the autocorrelation of $W$.

In particular the word condition is automatic when

$$ D>4\pi(2\cdot4^k+2)Q^t. $$

Indeed $\cos(2\pi\rho)$ has denominator dividing $2Q^t$ and differs from the cosine at each of $0,1/6,1/3,1/2$. The mean value bound gives distance at least $1/(4\pi Q^t)$ to each. Each relevant interval then contains a unit by inclusion-exclusion, with main term at least its length in grid steps divided by $2^k$ and error at most $2^k$ for a half-open interval. For a nonzero reference the two prefixes agree near zero and differ between their ends.

For example $D=11^h19^l$ works for every $h,l\ge1$, with $b_{11}=5,b_{19}=1$. Indeed $2^5=-1$ modulo 11, $2^9=-1$ modulo 19 and modulo 9. Lifting by odd prime powers gives a shared exponent, for instance $45\cdot11^{h-1}19^{l-1}$. Here $n=D,2D$ allow $Q$ to grow linearly in $D$ with a sufficiently small constant, subject to the stated normalization. The simultaneous congruence remains a real restriction, especially when the prime factors themselves vary.

## 1. A bounded list of multipliers

Suppose failures with nonconstant words occur along $D\to\infty$. Let $G=(\mathbb Z/D)^\times/\{\pm1\}$. By [normalization](power-centers.md#1-one-normalization-for-all-coefficients), the normalized element has sign bit $W$ up to a constant, is one modulo four, and has even valuations except possibly at one place over $q$. Denote this exceptional parity by $E$.

For $E=0$ its sign vector has zero binary autocorrelation by Hilbert reciprocity. For $E=1$ the same holds for $W(i)+W(vi)$ whenever $v\equiv1\pmod M$, since the quotient by that conjugate has even valuations everywhere finite. In both cases odd local symbols are trivial by even valuations, and dyadic symbols are trivial because the first entry defines a split or unramified extension and the second is a unit.

Let $s$ be the smallest power of two at least $2k$. In the full unit group take $A=\prod A_p$ with $A_p$ the subgroup modulo $p^e$ of order $b_p\gcd(2s,p-1)$. Its size is bounded, each factor contains $-1$, and distinct elements of a factor are distinct modulo $p$.

By [the binary group algebra argument](self-pairing.md#2-multiple-cyclic-factors), either vector with zero autocorrelation sums to zero on cosets of the image of $A$. Indeed first quotient by the product of the subgroups of orders $b_p$. The odd exponent then admits inversion by the stated power of two. The 2-rank is at most $k$, so the argument gives zero on fibers after quotienting out the $s$-torsion in the 2-part. Its preimage lies in the image of $A$ since $s$-torsion modulo sign lifts to $2s$-torsion on that part.

For $E=1$, $M\mid q\pm1$ by the rank argument and hence $R_q=q^{v_q(D)}\to\infty$. Choose $v$ as above with $vi\not\equiv aj\pmod{R_q}$ for $a\in A_q$ and $0<|i|,|j|\le R_q^{1/10}$. At most $4|A_q|R_q^{3/10}$ choices are excluded, counting the possible gcd of $i$ with $R_q$. Thus $vA$ and $A$ are disjoint. Take a list $\mathcal L$ of representatives modulo overall sign from $A$ if $E=0$, from $A\cup vA$ otherwise. We have obtained

$$ \sum_{u\in\mathcal L} W(ux)=\text{constant}\pmod2 \qquad (x\text{ a unit}). \tag{1} $$

## 2. The fixed offsets

Pass to a subsequence on which every prime-power factor is fixed or tends to infinity, each underlying prime is fixed or tends to infinity, and $T,E$ are fixed. Let $B$ be the product of the fixed prime powers and $R=D/B$. Partition the list by equality modulo $R$ up to sign. Orient representatives inside each group to be equal modulo $R$. We can fix group sizes and labels by subselection.

For representatives $u,w$ of different groups, no fixed nonzero integers $i,j$ satisfy $ui=wj\bmod R$ infinitely often. Across cosets this follows from the choice of $v$. Within a coset, raising to a common even multiple of the bounded orders in $A$ gives $i^d=j^d\bmod R$ and hence $i=\pm j$. On each growing prime power, unequal components of the ratio and this sign differ by a unit, so that prime power would divide $i$, impossible.

For $x=1\bmod B$ the arguments in a group are $ux/D+c/B$ modulo one, with $u$ a chosen group representative. The set $C$ of offsets $c$ is an affine copy modulo $B$ of $\prod_{p\mid B} A_p$, since $c=(w-u)/R\bmod B$ and the fixed components run independently. Pass to a subsequence to fix those sets too.

![For fixed grid B=3, two translated differences leave four jumps.](offset-grid.svg)

## 3. A limiting word cannot flatten under these offsets

Take $\rho\to\gamma$. Write $T=F_\beta$ with $\beta=0$ when $T=0$. First suppose $\gamma\ne\beta$ and exclude also $\gamma=1/2$ when $\beta=0$. In each group the function

$$ g(y)=\sum_{c\in C} (F_\gamma+F_\beta)(y+c/B)\pmod2 $$

is nonconstant away from its finitely many endpoints. Here is the key check.

There exists a primitive $B$th root $\xi$ in $\overline{\mathbb F}_2$ such that $\sum_{c\in C}\xi^{-c}\ne0$. By the Chinese remainder theorem it suffices to do this at each fixed prime power $p^e$. A nonzero polynomial of degree less than $p^e$ supported on fewer than $p$ terms cannot vanish on every primitive root there. Otherwise it is divisible by $\Phi_{p^e}=\sum_{h=0}^{p-1} X^{hp^{e-1}}$ since the roots are simple, and the shifted blocks of the quotient are disjoint. Our local size is at most $p-1$. For $B=1$ take $\xi=1$.

If $g$ were constant off its endpoints, every jump would cancel. An interior $\gamma$ jump must meet another jump, so $2\gamma$ or $\gamma\pm\beta$ lies on the $B$-grid. Thus all endpoints lie on the $6B$-grid, also true for $\gamma=0,1/2$. Extend the character $1/B\mapsto\xi$ to one of order $3B$ on that grid, possible by lifting a unit exponent modulo $B$ to a unit modulo $3B$. Denote its values at $\gamma,\beta$ by $a,b$. Evaluating the jump multiset and dividing by the nonzero offset sum gives $a+a^{-1}=b+b^{-1}$, including doubled endpoints which contribute zero. Hence $a=b^{\pm1}$ and $\gamma=\pm\beta$ modulo $1/2$. The only remaining case interchanges $1/3$ and $1/6$. Offsets of odd denominator preserve the distinction between odd and even reduced denominator, so the two sets of jumps would have to cancel separately. This contradicts $b+b^{-1}\ne0$.

## 4. Isolating one change

Let $H$ be $B$ times the product of the fixed primes whose powers grow. For $x$ uniform modulo $D$ with $x=1\bmod H$, the group coordinates $ux/D$ converge individually and pairwise to uniform measure on the circle and the two-torus. Indeed each fixed nontrivial Fourier mode averages to zero eventually by the geometric series. A surviving joint mode would give $D\mid H(iu+jw)$, excluded by §2 after multiplying the fixed coefficients by $H$. A single mode is immediate. Deleting $x$ for which either $x$ or $x+z$ is a nonunit costs $o(1)$ for every multiple $z$ of $H$, since only boundedly many primes tending to infinity remain.

Let $J_u$ count the actual jumps of each limiting group function. Choose $\eta>0$ smaller than every separation between distinct jumps and with $\eta\sum J_u<1/2$. Choose a multiple $z$ of $H$ for which the maximum of $\|uz/D\|$ over group representatives lies in $[\eta/2,\eta]$. Indeed the $D/H$ distinct tuples for multiples of $H$ give a nonzero difference with maximum below $\eta/2$ by pigeonholing in fixed small boxes. Multiply the difference until the maximum first reaches $\eta/2$. Take a subsequence on which all displacements converge, with limits $\delta_u$ modulo one.

The probability of a parity change in group $u$ between $x$ and $x+z$ tends to $J_u\|\delta_u\|$. Pairwise intersections tend to the products, since the moving functions converge outside arbitrarily small neighborhoods of finitely many endpoints. Pick a group attaining the largest displacement. By the union bound, the limiting lower probability of just this group changing is at least its positive change probability times $1-\eta\sum J_u$. This contradicts (1).

## 5. Collapsing endpoints

It remains that $\gamma=\beta$, or $\gamma=1/2$ with $\beta=0$. After a possible complement, the support is in one or two arcs of total length $2w$ in grid steps, $w=D|\rho-\gamma|=o(D)$. The parity constant in (1) after this adjustment is zero since there are at least $D/2^k$ units. Some unit hits the support by hypothesis.

Two members of one group never hit together for large $D$. For every unit their arguments differ by a nonzero multiple of $1/B$ modulo one. At the endpoints $0,1/2$ the support is a single shrinking arc. For the other centers the two arcs at opposite centers point in opposite directions. If translation aligns these centers exactly, the arcs are adjacent with the shared center excluded on units. Otherwise the limiting separation is positive.

For different groups with multipliers $u,v'$ and bounded $w$, a simultaneous hit gives two bounded nonzero signed residues of $6ux,6v'x$ modulo $D$. Cross multiplication and cancellation of $x$ contradict §2. In the unbounded case pass to $w\to\infty$. The lattice of pairs $(a,b)$ with $v'a=ub\bmod D$ has determinant $D$ and shortest nonzero sup length $l\to\infty$ by §2. Also $l=O(\sqrt D)$ by pigeonholing. A box of side $O(w)$ has

$$ O((1+wl/D)(1+w/l))=O(1+w/l+w^2/D)=o(w) $$

points. Indeed the determinant with a shortest vector ranges over multiples of $D$ in an interval of length $O(wl)$, and each value gives a line with spacing at least $l$. There are only boundedly many boxes. By inclusion-exclusion any one multiplier hits on $\gg_k w$ units, so some unit gives exactly one hit. This contradicts (1) and completes the draft.

## Finite pressure tests

Run `python3 -B audit_offset_grid.py`. The [audit](audit_offset_grid.py) checks 15,720 translated jump multisets, including sets which are not subgroups. It also sweeps every unit prefix against the three references for six conductors $11^h19^l$. The last columns count nonconstant input words giving constant orbit sums. For the union we use one admissible inertia multiplier per conductor as a combinatorial stress test, irrespective of whether an actual old prime is possible.

| $D$ | Nonconstant inputs with multiplicity | Constant on $A$ cosets | Constant on unions |
|---:|---:|---:|---:|
|209|269|2|6|
|2,299|2,969|0|0|
|3,971|5,129|0|0|
|25,289|32,669|0|0|
|43,681|56,429|0|0|
|75,449|97,469|0|0|

The first row warns against dropping “sufficiently large” from the orbit argument. The counts give no counterexample to the witness claim at any index. The audit does not certify the asymptotic proof or the arithmetic inputs.

Ian Doxsee used Astra 6.3 extensively in this research. ChatGPT and Codex assisted with the argument and checks.
