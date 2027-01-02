# What survives arbitrarily many new primes?

[The two-prime calculation](shared-residues.md) · [Class obstruction](ray-criterion.md) · [Stress tests](shared-stress.md) · [Lean implications](SharedResidues.lean)

There are two different results. First, a general theorem about the norm to **any fixed old field**. Second, an explicit test for an infinite family where the growing class obstruction from the cubic at 7 is present. Both concern necessary square relations at the initial Lucas step.

## 1. Old fields on a density-one set

**Paper theorem.** Fix any odd squarefree $d>1$. For a set of relative density one among odd squarefree multiples $N$ of $d$, simultaneously for every admissible pair, failure at $N$ or $2N$ implies
$$
                 N_{K_N/K_d}(B_N)\in K_d^{\times 2}.                \tag{1}
$$
Here $K_m=\mathbb Q(\zeta_m)^+$, $\eta_m=\zeta_m+\zeta_m^{-1}$ and $B_m=sQ(z-\eta_m)$ as in [the previous note](shared-residues.md). The set can be chosen for any fixed finite list of divisors of $d$ at once. A sufficient condition uses a fixed divisibility requirement and the absence of a possible returning prime. The density refers to the availability of **this relation**, not coverage of the Lucas conjecture.

**Proof.** Put $C_0=2,C_1=X,C_{i+1}=XC_i-C_{i-1}$. Then $C_i(u+u^{-1})=u^i+u^{-i}$. With compatible roots and a prime $q\nmid m$, the exact polynomial identity is
$$
 N_{K_{mq}/K_m}(X-\eta_{mq})=
 \frac{C_q(X)-\eta_m}{X-\sigma_{q^{-1}}\eta_m}.
                                                               \tag{2}
$$
The $q$ lifts of one unit exponent modulo $m$ give all the roots of the numerator, with exactly one nonunit lift, the deleted linear factor. The index on $\sigma$ acts on the root of unity. In particular $q^{-1}$ is taken modulo $m$.

Let $V_d$ be the group of square classes of $K_d$ with even finite valuations. This is finite by the unit theorem and finiteness of the ideal class group. There is a finite set $S$ of odd rational primes split completely in $K_d$ detecting $V_d$ by restriction to all places above them. Indeed the multiquadratic extension corresponding to $V_d$ is Galois over the rationals by stability. For each nonzero class take an automorphism over $K_d$ acting nontrivially on its square root. Chebotarev provides a prime and a place with that Frobenius, and its restriction is trivial on $K_d$. Avoid the finitely many bad primes. This is an existence argument and gives no small bound for $S$.

Suppose no prime $p\mid N$ satisfies $N/p\mid p-1$ or $N/p\mid p+1$. At failure the [valuation argument](inertia-reduction.md) gives even valuations everywhere for $B_N$, hence its norm lies in $V_d$. Require $N$ to contain a further prime $r>\max(S\cup\{d\})+1$ and a prime $q\ne r$ congruent to 1 modulo
$$
                       d\prod_{\ell\in S}(\ell^2-1),
$$
with $q$ distinct from $d$'s factors and from $S$. For each $\ell$, take $m=N/q$. Modulo $\ell$, every trace of order $m$ still has order divisible by $r$ for the underlying root of unity, even if $\ell\mid m$. It cannot lie in $\mathbb F_\ell$ since $r>\ell+1$. Thus (2) has no zero numerator or denominator at any finite rational residue of $z$. We have $C_q(z)=z$ there since the two roots of $Y^2-zY+1$ lie in $\mathbb F_{\ell^2}^\times$. Taking the remaining norm to $K_d$ makes the quotient 1 modulo $\ell$, as $\sigma_{q^{-1}}$ is trivial there. Congruence of integral local units is preserved by norm, including at ramified places. The scalar $(sQ)^{q-1}$ is square. When $\ell\mid Q$, use $B_N\equiv P^2\bmod\ell$ directly. This gives (1).

One can also take the detector prime itself as the added prime in each test. If $S\mid N$ in the sense that all its members divide $N$, put $q=\ell$ separately for each one. Then $C_\ell(z)=z$ on the prime field, and splitting makes $\sigma_{\ell^{-1}}$ trivial on $K_d$. The large factor $r$ still keeps both evaluations away from zero. This gives the fixed divisibility version.

For the density assertion, infinitely many $q$ in the displayed progression have divergent reciprocal sum by Dirichlet's theorem on primes in progressions in its reciprocal-sum form. For any finite list of such primes, divisibility on squarefree multiples of fixed $d$ is independent with probabilities $1/(q+1)$ by the Euler product. Thus having two large such primes, one usable as $r$, has relative density one. Possible returning primes form a set of density zero. Indeed for $N\le X$ and $p\le X^{1-\delta}$ the count is at most the sum of the divisor counts of $p\pm1$, which is $o(X)$ for fixed $0<\delta<1$ by the divisor bound. For larger $p$ use $\sum X/p\le(-\log(1-\delta)+o(1))X$ by Mertens' theorem for primes, then let $\delta$ decrease to zero. Fixed squarefree multiples have positive density. This proves the claim.

**Scope.** For a prime $p\mid N$ with even ramification in $K_N/K_d$, a class already coming from $K_d$ may have trivial norm for the elementary reason that the relative degree is even. In general (1) asserts zero after summation over the whole relative group. It does not assert that each factor is square. A method using only these norms will encounter a large kernel.

## 2. A concrete family with unboundedly many primes

Now fix $d=8729$, and $E,L,A,T,e,f,g,w$ as in [the two-prime calculation](shared-residues.md). For $N=dM$ take **any nonempty squarefree product** $M$ of primes $q$ satisfying the following conditions.

* Choose $a=q$ or $-q$ with $a\equiv1\bmod7$. Require $a^7\equiv1\bmod29$, $a^{21}\equiv1\bmod43$ and $a\not\equiv1\bmod d$. The first three congruences say that $q$ splits completely in $E$.
* Require $q^2\equiv\pm1\bmod196$ and $q^6\equiv\pm1\bmod198$.
* At least one factor must additionally satisfy $q\equiv\pm1\bmod280$ and $q\equiv\pm1\bmod282$. The signs may differ.

For example $29017801$ satisfies even the last test, and $28027,49391,54979$ are eligible factors. These are residue conditions, and the first example is coprime to the common modulus. Dirichlet supplies arbitrarily many distinct eligible primes. All added primes split in the old cubic, so the [previous obstruction bound](ray-criterion.md) grows by at least two dimensions per added prime in the sense that its lower bound is $2(1+\omega(M))$ for the full cubic action.

**Theorem.** For every admissible $P,Q$, failure at $N$ or $2N$ implies
$$
                    e[N_{K_N/E}B_N]=0.                              \tag{3}
$$
Thus the cubic variation in this particular norm is zero. This time the norm to $E$ has even degree and (3) is weaker than eliminating a full character component upstairs. The proof uses the same fields and the same finite computation for every number of factors.

### The fixed classes with one extra splitting condition

No index prime gives a correction. For a new prime $q$ that would require $q\equiv\pm1\bmod d$, and the three old primes already fail the size test. The argument even permits 197 as an added prime. Reduction may remove this factor from the order of the root of unity, but leaves the entire old conductor $d$, which does not divide $197\pm1$ or $281\pm1$. The $Q\equiv2\bmod4$ case is impossible by [squarefreeScreen](squarefree-frontier.md). Otherwise the projected norm $x$ in (3) lies in $eX_f(E)$, allowing either sign at infinity. Indeed the finite valuations are even. The digit of $U_N$ is constant, and the norm of the adjustment $\lambda_N$ to $E$ is square for $M>1$. For this last fact use (2) at $c=\pm1$ on removing any new prime, since $C_q(c)=c$ for $q$ coprime to 6 and $\sigma_{q^{-1}}$ fixes $E$. The signs of the scalar factors disappear. This also shows that (3) holds with $U_N$.

The class $x$ is square above **281**. Remove the factor satisfying the last condition in (2). At 281 every $z$ satisfies $C_q(z)=z$ since the two possible orders divide 280 or 282. The old conductor $d$ alone prevents any zero trace factor. After the remaining norm to $E$ the quotient cancels since $q$ splits in $E$. As before, use $B_N$ directly at infinity.

Put $Y=eX_f(E)$ with this additional splitting. For $Y^T$ descend to $L$, allowing both 29 and 43. Even valuations everywhere and dyadic unramifiedness already force the zero class in $L$ without a sign condition. Indeed the class number is one and reciprocity with every unit forces the signs to vanish by the full unit signatures. Hence the moving valuations inject the downstairs space into a space of dimension four, two per prime. For each of 29 and 43 alone the elements
$$
                1+4t,\qquad 2-3t
$$
have norms $29,-43$ respectively and are square modulo four (roots $1,1+t+t^2$). Take their ratios with a cyclic shift and conjugate. Their characters at 281 span the moving plane for either prime alone, by the [calculation](shared-extension.txt). This proves that splitting at 281 leaves dimension at most two, or zero when either prime is omitted. The old $w$ has trivial characters at 281 and is still detected at 197. It follows exactly as before that (1) of the [previous note](shared-residues.md) holds on $Y$, and that **197 alone detects $Y$**. This argument is why no large-conductor signature enumeration is needed.

### Uniform control of the shared parameter

Write $R_m(z)$ for the projected vector of residue characters at 197 of the norm of $z-\eta_m$ to $E$, for $d\mid m\mid N$. Its input runs over $\mathbb F_{197}$ and put $R_m(\infty)=0$. The factors are units and rational constants disappear on projection. Formula (2) gives
$$
                   R_{mq}(z)=R_m(C_q(z))+R_m(z).
$$
At a finite input choose a root $u$ with $z=u+1/u$. Its order divides $h=196$ or $198$. All new exponents, reduced up to sign, belong to one of these groups

| $h$ | group $D_h$ |
|---:|---|
| 196 | $1,97$ |
| 198 | $1,23,43,65,67,89$ |

Expanding the recursion gives an even number of terms. Thus the output belongs to the span
$$
        W_z=\langle R_d(C_j(z))+R_d(z): j\in D_h\rangle.
$$
The number of primes has disappeared. The span has dimension at most five. Let $P$ test equality across $g$ and zero sums along $f$. The [primary calculation](shared-extension.py) verifies $\dim P(W_z)=\dim W_z$ for every $z$ on both tori. The [second calculation](audit-shared-residues.py) enumerates every element of every such span using independent residue products. Thus $W_z\cap\ker P=0$. Since $x\in Y$ gives zero under $P$, it is split above 197 and therefore zero. This proves (3).

### Reuse and limitations

The expansion into differences works for any old field and prime where the norms are units and all appended primes act trivially on the field. A different group of allowed exponents changes the span. If a new prime acts nontrivially on the field, (2) requires an extra permutation in the second summand. The computation here does not cover that case. Neither the density theorem nor (3) controls the kernel of the relative norm or the later Jacobian halves.

Run the [primary](shared-extension.py) and [second](audit-shared-residues.py) calculations beside [shared-residues.py](shared-residues.py) with assertions enabled, Python 3.10+, SymPy and NumPy. [Primary output](shared-extension.txt) · [Audit output](audit-shared-residues.txt).

## 3. A limitation for height estimates

The proof of (1) has a converse lesson for a finite list of local tests. Fix any finite set of old conductors and any finite set of odd auxiliary primes. Restrict to squarefree multiples of the least common multiple of the conductors. For a relative-density-one subset, the **entire** residue map of each corresponding norm at every listed prime is zero modulo squares for every primitive coefficient pair. This holds even without assuming failure. Use the same two large factors in the proof, with the modulus enlarged to include all conductors and all the listed primes. The argument checks every projective input. Thus even an arbitrarily large fixed list of such tests cannot force coefficient height growth on that subset. This is a limitation of these norm observations, not of other local tests on individual labels.

At the base conductor there is a concrete gain. After the contradiction in the two-prime calculation the remaining residues at 197 and 239 are the centers, as the full tables show. Thus their product 47083 divides the nonzero integer $PQ(P^2-4Q)$ for even $PQ$, or $P^2-(2+sc)Q$ for odd $PQ$. In the latter case $c$ is the same adjusted center at both primes. With $H=\max(P^2,|Q|)$ the respective upper bounds are $5H^{5/2}$ and $4H$. This is only a lower height bound. It gives no upper cutoff or improvement to the [effective tail](price-review.md).

A remaining target is to control a class invisible to all of these norms. For instance, a nontrivial binary class pulled up from a smaller field and still nontrivial after restriction has zero norm back through an even-degree step. The disjointness argument in the first note uses the actual local image of the class *before* killing it by a norm. Extending that test to a family of fields retaining the new inertia actions would address this kernel.
