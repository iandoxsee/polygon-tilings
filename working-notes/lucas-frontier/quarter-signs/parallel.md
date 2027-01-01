# Granville’s question after the four parallel investigations

**Follow-up.** [Signed strides](signed-stride.md) updates the finite totals in §3. [The coefficient profile](coefficient-profile.md) analyzes the same rules as the box grows.

For coprime nonzero $P,Q$ with nondegenerate roots, a witness for $U_n$ is a prime outside $P^2-4Q$ that first divides the sequence at $n$ and has odd valuation there. The goal is a witness at every sufficiently large index for each fixed pair.

**Status.** These are research proofs for review, with finite checks. They do not prove the general conjecture or remove the last restriction at $Q=15$. There is no claim of novelty or of a complete Lean proof. [Scaling](scaling.md) records the starting point. The Lucas applications use the repository's [written inputs at a526915](https://github.com/iandoxsee/polygon-tilings/tree/a526915/working-notes/lucas-frontier/sieve).

## 1. What changed

| Investigation | Result | Limitation |
|---|---|---|
| Any single missing prime | [Five ratios](five-ratios.md) works at the original level, independently of the multiplier. [The separate certificate for 7](leaf7.md) supplies a second test. | Both use sufficient conditions. Small multiplicative subgroups can escape. |
| Simultaneous signs and rank | [Simultaneous density](simultaneous-density.md) gives a common set of typical supports for all three operators and all missing sets of bounded product, with the product budget growing. [Deleting primes](robust.md) allows arbitrarily large deleted primes. | Density one still permits infinitely many exceptions, even all sufficiently large primes as far as the density estimate alone is concerned. |
| Both 3 and 5 missing | [An isolated pole](leaf15.md) gives infinite families for both remaining parity classes. [The general recurrence](arbitrary.md) works for any finite list and retains repeated factors in the binary polynomials. | The unrestricted triple test remains open. |
| Arithmetic beyond the previous table | [Low powers of two](low-turns.md) places all of row C under sign tests. [Jacobi differences](jacobi-dyadic.md) give families even for the positive nonsquare class where the local comparison is trivial. | The Jacobi families impose index conditions. Row C has stronger sign requirements at low powers of two. |

### The most useful change for a general proof

There is now a single short identity independent of the number and sizes of missing primes. The function $J$ is a quarter autocorrelation. On the projective product at squarefree composite level it satisfies
$$
 J(x)+J(2x+1)+J(x/(2x+1))+J(x+1)+J((2x+1)/(x+1))=0.
$$
At a prime one uses only generic arguments. Missing primes enter a **separate linear recurrence**. For example at a prime level $p$ with both 3 and 5 missing, let $X$ denote one step round the units modulo signs and $b(s)$ the position of $s$ in that ordering. A miss forces
$$
            (1+X)(1+X^{b(3)})(1+X^{b(5)})J=0.
$$
The first factor kills the possible constant. The same identity works with any list of extra factors. This gives a precise linear algebra problem that can be studied before doing more calculations at specific auxiliary conductors.

For $Q=15v^2$, $v$ odd, $P$ even, real roots and the usual coprimality, one example is every index whose odd part is divisible by 71 and prime to 15, with $\gcd(q-1,35)=1$ at every other odd prime $q$ of the index. The remaining open cases in general are $4\mid P$ with odd $n$, and $2\parallel P$ with $4\parallel n$, both with $\gcd(n,15)=1$. The [previous 100,000 certificate](q15.md) continues to apply.

### How strong is the density result?

Put $L=\log\log X$. Outside $o(X)$ starting integers through $X$ one may delete up to $2^{-300}\sqrt L$ odd prime factors of any size from the odd radical. Even after these deletions, some divisor with at most $\sqrt L$ prime factors suffices to certify every intermediate support containing that divisor, with arbitrary positive exponents. The sign tests work simultaneously for $t=2,4,8$ and missing sets of product at most $\exp(10^{-4}\sqrt L)$. This is asymptotic, with deliberately conservative constants.

For fixed coefficients in rows A–D of [Peeling](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/peeling.md), or the [second splitting](audit-transfer.md), reserve room for the fixed coefficient primes in that product budget. Together with the transfers, this gives the Lucas conclusion for all powers of two on these typical supports. Row C uses the new low-power argument. In particular $1+\sigma_2+\sigma_4$ is sufficient at odd indices and a successful $\delta_8$ test implies its success. The project's [All supports](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/all-supports.md) already covers density one of supports for each fixed sequence, including nonreal roots. The new features here are the sign assertion itself, simultaneous missing sets and deletions unrestricted in prime size.

## 2. Independent checks and caveats

* **Prime and composite levels.** At a prime the raw half differences can be half-integral. Only their differences are used. The checks confirm that the quadratic-bit triples span the affine cube at 7, 11 and 13, and the telescoping via $U(2x)=2U^2x$, $U(x)=x/(x+1)$. The composite recurrence uses the full order $p-1$ and five separate functions. Quotienting by signs at a single coordinate of a composite product would incorrectly impose independent reflection.
* **The conditional relation at 15.** The search used reduction by primitive numerator and denominator rows. A separate symbolic implementation from the earlier conductor-eight work normalized whole matrices, reconstructed every term and checked that none of the 100 substitutions used the extra conductor-eight equation. At 71 a ten-input sum verifies the needed span directly. The infinity case is included in the proof.
* **Actual floor checks.** [The independent checker](audit_parallel.py) builds the autocorrelation by counting quarter overlaps. In 1,047 cases the cyclic recurrence held exactly when the original floor test missed. This includes a repeated multiplier and all three operators. [The general checker](check_arbitrary.py) independently tests all residual two-prime cases with direct floors after trying the prime projections. For 3,5 it finds 4,182 of 4,186 by projection, then verifies the four others. This finite range is a method comparison inside the earlier smooth-prime result.
* **Local arithmetic.** The independent checker cross-multiplies the depth-seven square removal in the ring modulo 4 with $\theta^4=-1$ and $1+w+\cdots+w^{m-1}=0$. This checks the unexpanded product for both choices of $X$ at all 38 odd orders from 5 to 79. The expression $C\equiv2\sqrt2\bmod4$ uses the valuation estimate in Low powers of two. This checks the algebra, leaving local reciprocity and the exceptional-place arguments as paper inputs. The Lucas recurrence checks found a witness in all 867,241 successful tests at odd and twice-odd indices in the specified box. The Jacobi calculation separately checks 2,915 symbol cases including 1,013 negative differences. Zero symbols are never divided out.
* **Density proof.** The promotion step isolates the coefficient at exponent 8 of the promoted variable before multiplying the other factors. The unpromoted minimum-degree estimate is used in the smaller quotient with lengths $h_i/16$. For the analytic estimates, dyadic classes have real-character coefficients of positive sign, so small quadratic conductors require only an upper bound for the prime sum. The counting argument uses a sieve upper bound on exact moderate supports, then Fourier expansion under reciprocal weights. This order avoids an independence assumption on primes dividing the same integer. Finite checks of the algebra cannot certify the asymptotic estimates.

[Run log](parallel-checks.txt). Use Python 3.10+ with assertions and the scripts in the log. See the [reproduction instructions](README.md#reproduction).

## 3. What to prioritize now

First study the minimum cyclic span of nonconstant solutions to the five-ratio equation on primes, [§5 here](arbitrary.md). A lower bound growing faster than $p/\log p$ suffices for all fixed lists there. It would also cover one growing prime with all other primes drawn from a fixed finite set. The next step is the corresponding problem with two independently growing primes, retaining both coordinates. Merely adding a varying multiplier at one prime loses uniformity. The higher-rank density proof uses many primes and gives little leverage in those cases.

On the arithmetic side, prioritize $2\parallel P$ and positive nonsquare $Q\equiv1\bmod4$. The new Jacobi transfer handles some moving supports but needs at least two distinct odd index primes. The unramified obstruction to the previous comparison persists.

The [updated scenario count](reach_census.py) gives **1,992,288 of 2,433,528** signed pairs in the original box **if** the rank divergence hypothesis of Scaling is established. That would add 101,428 pairs beyond the previous conditional projection because row C now has all its index classes represented. The count credited with eventual results under the earlier drafts remains 1,507,678. No density-only or partial-index theorem has been counted as a full tail.
