# Exactly when Fibonacci has a new prime to odd order

**Lean-checked corollary.** Write $F_0=0,F_1=1,F_{n+2}=F_{n+1}+F_n$. At a positive index $n$ ask for a prime $\ell\ne5$ which first divides the sequence there and whose exponent in $F_n$ is odd. We exclude five because it divides the discriminant $1^2+4=5$.

* For **all positive indices**, the exceptions are exactly $1,2,5,6,12$.
* For **squarefree indices**, this works exactly at $3$ and at every squarefree $n\ge7$.

![First qualifying Fibonacci primes through index 13](fib-exact.svg)

Squarefree describes the index. For instance $10$ is squarefree and $F_{10}=55$ has the witness 11. The result makes no assertion that every prime in a term appears to exponent one, or that the whole term is squarefree. Even $F_{18}=2584=2^3\cdot17\cdot19$ has the witness 19.

## Proof and reproducibility

The project's [existing theorem](../../lean/FirstPrimes/Unrestricted.lean) gives the statement for all $n\ge13$ by specializing the recurrence with a plus sign to $P=C=1$. In the minus-sign convention used elsewhere this is $P=1,Q=-1$. The [rank equivalence](../../lean/FirstPrimes/TargetEquivalence.lean) gives the exact condition $\ell\mid F_j$ if and only if $n\mid j$ for every natural $j$.

The first two terms are units, $F_5=5$ is excluded, $F_6=2^3$ uses a prime seen at 3, and $F_{12}=144=2^4\cdot3^2$ uses only primes seen at 3 and 4. At $3,4,7,8,9,10,11$ take $2,3,13,7,17,11,89$ respectively. Each occurs once there. Removing 12 from the exception list gives the squarefree statement since $4\mid12$.

[The Lean file](FibExact.lean) states both equivalences directly using `Nat.fib`. With the project's dependencies built, run from `../../lean`

~~~sh
lake env lean -DwarningAsError=true ../lucas-frontier/sieve/FibExact.lean
~~~

Lean 4.24.0 checked both declarations against the existing compiled imports. Their axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. This is an explicit specialization and a small-index completion, with no claim of priority.

## How this relates to earlier work

[Granville, §7](https://arxiv.org/abs/1212.6306) explicitly discusses Fibonacci in asking for a threshold for each sequence. His Theorem 3 treats positive discriminant and second coefficient congruent to two modulo four. Fibonacci has second coefficient one in his convention. We work with nondegenerate sequences throughout. In particular we exclude a repeated root, since the recurrence giving $U_n=n$ would otherwise prevent an eventual assertion.

The [primitive divisor theorem of Bilu, Hanrot and Voutier](https://doi.org/10.1515/crll.2001.080) allows even multiplicity. [Riasat](https://arxiv.org/abs/2611.20650) gives multiplicity one for almost all indices assuming the rational abc conjecture and unconditional information in special cases. [Kym](https://arxiv.org/abs/2605.24909) treats products at pairwise coprime indices. Each comparison changes an important hypothesis or quantifier.

The potential research contribution here is the all-index odd-multiplicity theorem in the [earlier manuscript](../../fibonacci/unrestricted.md). The exact small list above is a corollary. A search of arXiv and Crossref and the project's [literature comparisons](../../fibonacci/release/REVIEW.md) did not locate a prior proof of the same all-index Fibonacci assertion. This is not a priority determination.

## Why use Fibonacci as a check?

A proposed test that predicts a genuine failure above 12 for this sequence is wrong. A sufficient test that stays silent there can still be valid. The distinction matters when checking new methods for complex roots and even coefficients. Also, [sampling](index-reduction.md) every third term gives coefficients $4,-1$, so a proof confined to the original Fibonacci recurrence does not supply the required theorem for arbitrary sampled coefficients.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with formalization, examples and writing.
