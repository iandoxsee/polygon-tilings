# Exact divisibility and the last surviving coefficient class

[Half-depth bound](half-depth.md) · [Reconstruction](lift29.md) · [Forbidden intervals](geometry29.md) · [Exact cofactor](margin29.md) · [Checks](every-prime-checks.txt)

## What is still possible?

Take nonzero coprime integers $P,Q$ with $P^2\ne4Q$ and $P^2\ne Q$. The sequence starts at $U_0=0,U_1=1$ and satisfies $U_{i+2}=PU_{i+1}-QU_i$. A prime is primitive at $n$ if it first divides a positive-index term there and misses $P^2-4Q$. Write
$$
 O=\operatorname{lcm}_{p\mid n,\ p\text{ prime}}|U_{n/p}|,\qquad
 L=|U_n|/O,\qquad g=\gcd(n,L),\qquad T=L/g.
$$
For $n>12$, $T$ contains precisely the primitive prime powers, including their full exponents. [The rule fails exactly when $T$ is a square](audit27.md). The goal remains to exclude all such squares for $n>30$.

Three conclusions change how to attack the last class.

* **Exact divisibility can always be arranged at any finite list of primes**, even simultaneously across the entire sequence. An argument based solely on finding an odd witness inside such a list cannot be uniform in the coefficients.
* **Size restricts the same congruences very strongly.** At a failure write $T=m^2$. For $n\ge10^{17}$ the residue of $Q/P^2$ modulo $m$ already fixes $|P|,Q$ among admissible pairs up to the given height. For real roots this holds from $10^4$. [Proof and precise scope](half-depth.md). The single surviving lift to $m^2$ then has to agree with that very same rational number. [Newton formula and approximation constraints](lift29.md).
* **Some individual squares are excluded by signs.** For example, for every sufficiently large $n$, even $P$ and $g=1$, there is an odd-multiplicity primitive divisor throughout $nP^2\le Q\le n^{5/3}P^2$. The [paper proof](geometry29.md) gives a wider range and other centers. It leaves coefficients outside those hypotheses open.

The [exact cofactor calculation](margin29.md) also shows why increasing a positive numerical margin can miss the obstruction. The inequality for the full cost holds even on successful pairs. Integrality and the square class of the residual quotient distinguish a failure.

## A permutation at every depth

Fix the original pair, $n>12$, any positive divisor $d$ of $T$, any integer $W$ coprime to $d$, and any integer $k\ge0$. Then
$$
 x\longmapsto \frac{U_n(P,Q+dWx)}{d}\pmod {d^k}
$$
is a permutation of the residue classes modulo $d^k$. In particular the division is exact. The divisor $d$ may involve repeated primes.

Here is the proof in [Permutation29.lean](Permutation29.lean). For $p\mid d$ prime and $X,Y$ congruent to $Q$ modulo $p$, Taylor expansion gives
$$
 (P^2-4X)(U_n(P,Y)-U_n(P,X))=(Y-X)
 \left(nP U_{n-1}(P,X)-2(n-1)U_n(P,X)+(Y-X)E\right)
$$
for an integer $E$. Both the discriminant and the expression in parentheses are units modulo $p$. Indeed $p$ misses $nP$ and $U_{n-1}$, while $U_n(P,X)$ vanishes modulo $p$. Thus for every $j$ the differences on the two sides have exactly the same divisibility by $p^j$. Combining this at all prime powers dividing $d^{k+1}$ and cancelling $d$ proves that two inputs have equal outputs precisely when they are equal modulo $d^k$. Finite injectivity gives surjectivity.

For $d=p$, exactly one of the $p$ lifts of $Q$ modulo $p^2$ makes $p^2$ divide the term. Of its $p$ continuations modulo $p^3$, exactly $p-1$ give multiplicity two and one continues to depth three. This works at every depth. [Prescribe29.lean](Prescribe29.lean) also gives arbitrarily large admissible representatives if $W>0$ is a multiple of $P$, for instance $W=P^2$.

## Prescribe once, before choosing the index

Fix **any finite set** $A$ of primes and arbitrary positive desired multiplicities $f(p)$ for $p\in A$. There is an integer $a$ giving a progression
$$
 S=Q+P^2\left(a+z\prod_{p\in A}p^{f(p)+1}\right),\qquad z\in\mathbb Z .
$$
For all sufficiently large $z$, the pair $(P,S)$ is admissible. For every $p\in A$ we have $S\equiv Q\bmod p$. Consequently all divisibility tests modulo $p$ and discriminant status are unchanged. **For every $n>12$** at which $p$ is primitive, we have
$$
 U_n(P,S)\equiv p^{f(p)}\pmod {p^{f(p)+1}}.
$$
The prime then has exactly the desired multiplicity. No index bound enters this statement.

Each prime has at most one first rank. For a relevant prime use the permutation with $d=p$, $W=P^2$ to solve that single congruence. For a prime with no relevant rank keep the change zero locally. The Chinese remainder theorem combines the choices. Taking $S>P^2$ preserves nondegeneracy, and the factor $P^2$ preserves coprimality. See [progression](PrescribedRanks29.lean) and [realize](Escape29.lean). This construction uses no ABC estimate.

### How far witnesses can move

Take every prime up to an arbitrary bound $D$ and prescribe multiplicity two. There are arbitrarily large $S$ preserving the starting residues such that **simultaneously at every $n>30$** the following hold.

1. There exists a primitive prime of multiplicity exactly one.
2. Every primitive prime of odd multiplicity exceeds $D$.

For existence in item 1, take $S$ beyond the [earlier coefficient radius](FiniteSimple28.lean). This is the one step of [escape](Escape29.lean) that uses the effective ABC result. Item 2 follows directly from the exact prescription. The statement holds even if $D$ is chosen to cover all primitive primes seen in an arbitrarily long finite initial segment of the original sequence.

The changed coefficient $S$ need not stay within any given height bound. New primes may appear outside the list. This construction gives no counterexample, and it does not rule out methods that select primes using the final coefficients, use symbols at auxiliary primes, or impose the global equation $T=m^2$.

## Audit and remaining problem

* The exact tests, local construction, Newton update, real inequalities and determinant bounds are Lean theorems. The large-index estimate for nonreal roots invokes Baker–Wüstholz on paper. The passage from a real approximation to a continued fraction uses Legendre's theorem on paper.
* For the angular argument, Lean verifies the separation estimates and the two-denominator contradiction under explicit hypotheses. The Hilbert symbols, density arguments, sign-switch derivation and Burgess estimate are mathematics on paper. The independent integer test checks the switch count, with no inference from sampled cases to general validity.
* There is no proof yet that the square condition is impossible for the one reconstructed ratio. A useful next target is a bound on the **smallest height of a rational representative that passes the Newton congruence** for a prescribed half-depth residue. It must use the fact that the modulus accounts for the entire primitive part. The permutation shows exactly what is lost by treating a finite selection of its prime factors in isolation.

Run `sh check-local-depth.sh` with the preceding pressure build and prerequisites on `LEAN_PATH`. The [check log](every-prime-checks.txt) records the kernel replays and axiom reports.
