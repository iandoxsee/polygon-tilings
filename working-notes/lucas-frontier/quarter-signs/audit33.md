# Arbitrarily deep tests on both factors can pass with an outside witness in each

[Real recovery](audit32.md) · [Quadratic tests and local construction](joint32.md) · [Four signs](four32.md) · [Exact check](audit33.py)

## Statements

Use admissible integer Lucas coefficients and $n>30$. Let $F(X,Y)=\prod_i(X-s_iY)$ with $s_i=2+\zeta_n^i+\zeta_n^{-i}$, one index per inverse pair. The signed layer is $F(P^2,Q)$ and the correction $g=\gcd(n,|F(P^2,Q)|)$. Write $T=|F(P^2,Q)|/g$ for the entire primitive part.

Fix any positive external modulus $M$ and any precision $k\ge3$.

* **Every index.** There is a prime $p$ and arbitrarily large admissible pairs with real roots and $g=1$ for which
$$
 T\equiv p^2\pmod{M p^k},\qquad v_p(T)=2,
$$
yet a fresh primitive prime occurs exactly once.
* **Every test-2 split.** Fix positive squarefree $b$ satisfying [test 2](blocks31.md) at $n$, and write $Q=bq^2$. Use the two monic integral factors $f_1(P,q),f_2(P,q)$ of $F(P^2,bq^2)$ constructed in [the determinant argument](joint32.md). There exist distinct primes $p_1,p_2$ and arbitrarily large admissible pairs with $P>2\sqrt b\,q>0$ and $g=1$ satisfying **both**
$$
 f_i(P,q)\equiv p_i^2\pmod{M(p_1p_2)^k} \quad (i=1,2).
$$
Each $p_i$ occurs exactly twice and only in its own factor. Each factor also has a different fresh primitive prime occurring exactly once. The ratio $P/q$ may approach any prescribed real number greater than $2\sqrt b$.

Thus even the signed tests with cofactor one at the marked primes, applied at every prescribed finite precision and including the other factor's primes, do not prove exact equality. The coefficient sizes in this construction are uncontrolled. In particular **no claim of passing the recovery bound with the partial modulus** is made. The full-square problem requires relating the size of that modulus to the size of the coefficients, or another genuinely global condition.

## Elementary prime selection

Any finite list of algebraic numbers with finitely many specified nonzero differences, nonzero entries and polynomial identities can be reduced into $\mathbb F_p$ at infinitely many rational primes $p$ preserving these conditions. Include inverses of the required nonzero elements. Choose an integral primitive element for the number field and invert a common integer denominator so all entries are polynomials in it. Infinitely many primes give a root of the minimal polynomial modulo $p$. Indeed for a nonconstant integral polynomial $G$ choose $z$ with $G(z)\ne0$. For any finite product of primes $D$, $G(z+D G(z)t)/G(z)$ is an integer congruent to one modulo $D$, and its absolute value eventually exceeds one. A prime divisor outside the list divides the polynomial value. Exclude the denominator primes, then evaluate the entries at the modular root. Including a primitive $A$th root of unity and keeping its powers distinct forces $p\equiv1\bmod A$.

## Simultaneous construction

Each binary factor has degree $d=\varphi(n)/2$, simple zeros at finite values of $P/q$ and no common zeros with the other factor. Use $A=2bnM$.

Choose a root $a_1$ of $f_1(X,1)$. Adjoin a nonzero $t_1$ satisfying $t_1^d f_2(a_1,1)=1$. Select a prime $p_1\equiv1\bmod A$ as above preserving the root, its nonzero derivative and these data. Exclude divisors of $d$. Next use a root $a_2$ of $f_2(X,1)$ and $t_2^d f_1(a_2,1)=p_1^2$ to select $p_2\equiv1\bmod A p_1$ in the same way.

At $p_i$ the variables $x=P/q$ and $t=q$ start at $(a_i,t_i)$. The two desired congruences already hold modulo $p_i$, since $p_2^2\equiv1\bmod p_1$. The map
$$
 (x,t)\mapsto(t^d f_i(x,1),t^d f_{3-i}(x,1))
$$
has invertible derivative matrix there. The first row is $(t_i^d f_i'(a_i,1),0)$ with nonzero first entry, and the last diagonal entry is $dt_i^{d-1} f_{3-i}(a_i,1)\ne0$. Here the prime denotes differentiation in the first argument. Correct first $x$, then $t$, at each subsequent digit through modulus $p_i^k$. These choices give $P=xt$, $q=t$ modulo that power.

Select two further distinct primes $r_i$ outside $A p_1 p_2$ where $f_i(X,1)$ has a simple root and the companion does not vanish there. Take $q=1$ and lift $P$ at each $r_i$ so its own factor has valuation exactly one. At the external modulus $A$ take $P=1,q=0$ so both factors are one. CRT combines everything in one class modulo $D=A(p_1p_2)^k(r_1r_2)^2$. This forces $g=1$, and the four selected primes are primitive by the exact layer criterion.

No prime of $D$ divides both coordinates, and every prime of $b$ divides $D$. In the class choose $q_0>0$ and then $P_0$ coprime to it by avoiding zero at the finitely many remaining primes of $q_0$. For any positive rational slope $u/v$ different from $P_0/q_0$, put $J=|vP_0-uq_0|$. The pairs
$$
 (P,q)=(P_0,q_0)+DJj(u,v),\qquad j=1,2,\ldots
$$
remain coprime because any common prime divides $J$, where the coordinates agree with the original coprime pair. Their ratios tend to $u/v$. Approximate any requested real slope by such rational slopes, always above $2\sqrt b$, and choose $j$ sufficiently large in each progression. Positivity of both factors follows from their real roots in $(-2\sqrt b,2\sqrt b)$ and monicity.

For the assertion without any split, use $P=1$, $A=2nM$ and a root of $F(1,Y)$, which is simple since the $s_i$ are nonzero and distinct. Select $p\equiv1\bmod A$ and lift at this root to the prescribed value $p^2$ modulo $p^k$. Use a distinct fresh simple root prime with valuation one. Take $Q=0\bmod A$ and combine by CRT. Arbitrarily large negative choices of $Q$ give the real-root assertion with $F(1,Q)>0$.

## Audit of the inputs

* In [recovery](AllReal32.lean) the modulus is the square root of the entire primitive part. The determinant estimate compares residues of competing ratios at the same height. Neither the residue nor the modulus alone specifies the pair. The 207-case Python calculation is independent of the kernel decisions.
* In [support](support32.md), for $Q<0$ the dominant root satisfies $\alpha+|Q|/\alpha=\sqrt\Delta$, accounting for the phase shift by $\pi/2$. The Taylor polynomial through degree 16 is an upper bound on $[0,\pi]$ because the tail starting at degree 18 is alternating with decreasing terms. The product check uses the lower bound only after verifying positivity of each rounded term.
* In [the determinant proof](joint32.md), integral columns follow from $\rho\mid D$. At each good prime the conic map is an invertible linear transform of the degree-two Veronese map, so $\rho$ is a unit. Only even total radical degree permits the displayed common row scaling. At a simple branch point one radical is a parameter and the other derivatives are units. The resulting bound counts points and leaves singleton classes possible.
* In [the four-sign proof](four32.md), the norm is nonzero because each polynomial has at least one simple root away from all roots of the other. Dividing by the guaranteed power $X^J$ leaves degree at most $4d$. Nonzero rational roots of that remaining polynomial must be retained. A local branch need not agree with the real branch. The four caps use the smaller estimate only on the real branch.

No gap was found in these reductions. The new construction is a paper argument. The independent check uses polynomial division of the Lucas recurrence and reevaluates the primitive layer by its lcm definition, including direct tests of all earlier terms for all four selected primes.

[The check](audit33.py) passed all 50 unpartitioned examples for $31\le n\le80$ and 39 split examples in the same interval, all at $k=5$. In the split checks the chosen squarefree class $b$ divides $2n$ so it suffices to choose $A=2n$ with $M=2n$.

As a separate stress test after the construction, [the Jacobi probes](probe33.md) gave a negative symbol in at most 13 steps on all 89 examples. The right side of the reciprocity identity was checked using the independently constructed layer on every attempt. Neither the construction nor the known outside primes were used to select the probe numbers.

## Appendix. Which primes can carry the sign vectors?

Let $K=\mathbb Q(\zeta_n)^+$, $G=\operatorname{Gal}(K/\mathbb Q)$, $d=|G|=\varphi(n)/2$. This appendix applies to a comparison with **all** $d$ individual conjugate ratios squares in $K$. Suppose the sign table from that comparison is weighted by places of $K$ over rational primes dividing a nonzero integer $a$, and possibly its real embeddings. Normalize by the total positive weight. Write $w(x)$ for the resulting mass on $x\in\{\pm1\}^G$, so $\sum_x w(x)=1$. Suppose for every nonempty subset $I$ of coordinates the normalized bias satisfies
$$
 \left|\sum_x w(x)\prod_{i\in I}x_i\right|\le\delta.
$$

The following additional hypothesis is essential. The vectors must be equivariant under the regular permutation of coordinates by $G$. This follows when the individual ratios are conjugates and each comparison is with the local power series branches with constant term one. Choose one square root of the original ratio in $K$ and use all of its conjugates, including any common rational normalizing factor. Each conjugation sends the power series at a place to the corresponding power series at the transported place because all rational coefficients and the constant term are fixed. Thus the resulting sign vector is transported by the same permutation. Equivalently, reorient each coordinate once if necessary, which preserves absolute bias. If a real vector is assigned purely for a bounded error term outside the convergence range, choose it equivariantly on the real orbit.

A vector is *free* when its stabilizer is trivial. Each rational prime contributes vectors in only one orbit since the places above it are permuted transitively. Each vector is fixed by its place's decomposition group, so a free vector at a finite place requires a completely split prime. In the real cyclotomic field at $n>30$ these primes satisfy $p\equiv\pm1\bmod n$. Indeed for $p\nmid n$ use the Frobenius class. For $p\mid n$, put $n=p^e m$ with $(p,m)=1$. When $m\le2$ inertia has order $d$. When $m>2$ inversion is not in inertia in the full cyclotomic field, and inertia in $K$ has order $\varphi(p^e)$. The only remaining possibility is $p^e=2$, in which case the field is the one of odd conductor $m$ and $2\not\equiv\pm1\bmod m$. The real places together cost at most one orbit.

**Every pattern regime.** If $(2^d-1)\delta<1$, Walsh inversion forces every vector to occur. Each $g\ne1$ fixes at most $2^{d/2}$ vectors since each permutation cycle has length at least two. Consequently at least
$$
 \frac{2^d-(d-1)2^{d/2}}{d}-1
$$
distinct completely split primes must divide $a$, allowing one orbit at infinity. In this range one can also count the required prime orbits exactly by computing the number of free vectors by subgroup inclusion-exclusion.

**Polynomial precision regime.** The same principle is useful at much lower precision. For each $g\ne1$ the vectors fixed by $g$ form a binary linear subspace of codimension $c\ge d/2$. Its indicator is the average of the $2^c$ sign characters trivial on that subspace. Its mass is at most $2^{-c}+\delta$. By the union bound the total mass on free vectors is at least
$$
 W=\max(0,1-(d-1)(2^{-d/2}+\delta)).
$$
[Parseval](Signs33.lean) gives $\sum_x w(x)^2\le2^{-d}+\delta^2$. Cauchy applied to the occupied free vectors gives the following lower bound on **distinct** prime divisors of the determinant:
$$
 \#\{p\mid a:p\equiv\pm1\bmod n\}
 \ \ge\ \frac{W^2}{d(2^{-d}+\delta^2)}-1 .
$$
For instance, when $d\ge16$ and $\delta\le1/(16d)$, one has $W\ge7/8$ and $2^{-d}\le1/(256d^2)$, first at $d=16$ and thereafter by monotonicity. Thus at least **$98d-1$ distinct completely split primes** are necessary. This also gives $|a|\ge(n-1)^{98d-1}$. This implication requires the stated bias bound. It does not supply that bound at arbitrary coefficient heights or bound the number of prime factors of an unrestricted integer from above.
