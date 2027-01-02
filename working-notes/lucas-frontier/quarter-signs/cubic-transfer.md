# Using the cubic norm at 709 and 853

[Norm check](cubic-transfer.py) · [Local audit](audit-cubic-local.py) · [General local checker](cubic-local-run.py) · [Census](index-census.md)

**Computer-assisted paper argument.** For each $p=709,853$ the two original quartet computations stop at the unit rank. We can still give the odd-multiplicity witness at all indices $2^a p^b$, $a\ge0$, $b\ge1$, for every admissible coefficient pair, using the earlier geometric and arithmetic inputs. We use a norm to a cubic field to compare the two orbits. The method does not require a bound on the full narrow class rank.

## Comparison in degree three

Suppose $p=12h+1$, $h$ odd, and 2 is primitive modulo $p$. Write $K=\mathbb Q(\zeta_p)^+$, $\sigma=\sigma_2$, $H=\langle \sigma^6\rangle$, $k=K^H$ and $F=k^{\langle\sigma^3\rangle}$. The degrees of $k,F$ are six and three. Assume full circular digit rank **on the moving part for $H$**, as in [Orbit descent §2](orbit-descent.md#2-retain-just-the-necessary-square-classes).

Work at $p,2p$ and suppose there is no witness. For $Q\equiv2\bmod4$ use the previous [real-root](trace-screen.md#a-uniform-check-in-the-real-root-case) and [negative discriminant](../sieve/squarefree-complete.md) arguments. Otherwise take the normalized factors $U_i=B_i/(\delta\lambda_i(-\pi_i)^e)$ of [the valuation calculation](individual-collapse.md#2-arithmetic-input). They have even finite valuations and zero dyadic digit. Their classes are constant on $H$-orbits, because the ratios have trivial $H$-norm and projected digit zero.

Put
$$
      v=N_{K/k}U_1,\qquad w=N_{k/F}v .
$$
In $K$ the class of $v$ is that of $U_1$ by odd order. Consequently $w$ represents $U_1/U_8$ modulo squares. Its valuations in $F$ are even by the norm formula. Only this class in degree three has to be killed. We only use that a rational class of even valuations is $\pm1$, and that $w$ is a square at some split auxiliary prime congruent to 3 modulo 4.

Use the five split primes for each conductor in the [norm log](cubic-transfer.txt). For each $\ell$ enumerate $z=s(P^2/Q-2)$ in $\mathbb P^1(\mathbb F_\ell)$, with $s=\pm1$. As in the [period-six calculation](cubic-witness.md#3-the-lucas-classes-lie-in-the-smaller-space), require the quadratic characters of $z-t_i$ or $(z-t_i)(v_0-t_i)$ to agree within each of the six $H$-orbits wherever nonzero. Here $t_i=\zeta^i+\zeta^{-i}$ reduced at $\ell$, $v_0=\pm1$ in the odd coefficient rows and $z-t_i$ is replaced by 1 at infinity. The adjustments do not change these comparisons, since $\pi_i/\pi_j$ is square. The only survivors are $2,-2,\infty$ or $v_0$ respectively. There are no zero factors at the survivors and the characters agree across all orbits. Thus $w$ is square at every place over the five primes. This descends from $K$ by complete splitting.

Here is the cubic certificate, adapting the [calculation at 651](bridge651.md#3-cubic-certificate). Take $T$ to consist of the places of $F$ above primes at most $2p/9$. The three periods on cubic character classes have discriminant $p^2$ by the checked multiplication table. They form an integral basis by the conductor-discriminant formula. Minkowski's bound shows that inverting $T$ kills the class group, so $w$ has a $T$-unit representative modulo squares. If $s_0$ rational primes up to that cutoff split completely, the moving part under the cubic automorphism of the $T$-unit square classes has dimension $2+2s_0$ by Dirichlet and odd-order descent of the invariants.

On this moving part test valuation parity at the small split primes and residue characters at the five auxiliary primes. The program finds rank 26 of 26 for each conductor. It builds moving classes by multiplying a period combination with its cyclic conjugate, using only combinations with norm supported on the small primes. At every split divisor of a norm only candidates with a single zero among the three reductions are used so its valuation follows from the norm exponent. At the auxiliary primes the reductions use primitive roots of unity. The full rank forces the moving projection of $w$ to vanish. The invariant class is the restriction of its rational norm class, hence trivial by the sign test above. This proves $U_1/U_8$ square and supplies the two orbits $H,8H$ required for the curve.

## Local checks

The [general calculation](closed-orbit.md) and the [trace-basis check](audit-cubic-local.py) use the same local formulas and different representations and linear algebra. The second uses the ordered trace basis at powers of two, removes six orbit parities to project off invariants, solves Artin–Schreier equations by a cumulative sum, and uses circular ratios $E_i/\sigma^6 E_i$ to recover signs. The projected ranks are 348 and 420. There is a single dyadic place, so no nondiagonal local torsion choices remain. For the sign test one representative of each of the six real embedding orbits suffices by equivariance.

| Prime | Center | Deep mismatches per orbit | Shallow mismatches per orbit |
|---:|---|---:|---:|
|709|Infinity|164|180|
|709|Both odd|180|180|
|709|Both even|176 on second digit|Inapplicable|
|853|Infinity|212|204|
|853|Both odd|220|220|
|853|Both even|200 on second digit|Inapplicable|

The second digit is essential in the two even rows. The scripts check $S=1$ before invoking the [second tangent](orbit-descent.md#6-the-contradiction-and-the-second-digit). See the [general output](cubic-local-run.txt) and [independent output](audit-cubic-local.txt). The [sampling theorem](PowerDescent.lean) now gives the exponents in the claim. This inherits the earlier two-orbit descent, class-field, local geometry and formal logarithm arguments. The new cubic and local computations are outside Lean.
