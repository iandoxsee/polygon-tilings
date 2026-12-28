# Attempts to break the unrestricted proof

[Revised manuscript](../unrestricted.pdf) · [Version tested](https://github.com/iandoxsee/polygon-tilings/blob/41131d6749c24d70db4af84643c9f17d3364daed/working-notes/fibonacci/unrestricted.md) · [Reproduction log](audit-log.txt) · [Formal proof boundaries](../../lean/README.md)

Three separate AI-assisted reviews examined the arithmetic signs, the finite calculation, and the modular obstruction. They found two statements requiring correction. Neither correction changes the proposed theorem. No independent human referee or end-to-end formal proof has verified the argument. Ian Doxsee used Astra 6.3 extensively in this project. ChatGPT and Codex assisted with the audits, code, proofs and exposition.

## What failed

| Location | Test that breaks the earlier wording | Revision |
|---|---|---|
| §2, interval cancellation | With $s=-1$, $k=7$, $g=1$, $u=3$, the scaled open interval is empty. The unscaled indices 2 and 3 give parity one. | Require positive $s$. Every application already has positive $s$. |
| §7, Fourier coefficient | For $L=3645=3^6\cdot5$, $v_0=81$. The series $V_L$ modulo 2 has a term at degree 64, earlier than $3v_0=243$. | Extract the even powers of the Jordan factors before looking for the first odd degree. At degree 81 the coefficient of $Z^3$ is still one. |

The second correction is important even in cases where there are no visible early terms. Write the reduction as $U(X^2)V(X)$ with $U(0)=1$. At the first nonzero odd degree of $V$, each positive shift introduced by $U(X^2)$ multiplies a smaller odd coefficient of $V$, which is zero. The constant term passes the desired coefficient through unchanged. [OddDegree.lean](../../lean/FirstPrimes/OddDegree.lean) proves this and the resulting obstruction to bounded denominators under the stated factorization hypotheses.

## Three attempts to force a failure

### 1. Reciprocity and the old prime

Testing only hypothetical failures of the main theorem risks an empty test set. [hilbert.py](hilbert.py) instead tests the product formula with **all** primes of odd valuation retained. For each prime it solves for the trace of the root of unity from the linear factor $B$ and builds the traces of powers recursively. These give the residue of the geometric unit and, when needed, its conjugate. The resulting product is compared with the sign from the floor sums. The loop uses odd $1\le P\le13$, odd $-19\le C\le19$, admissible parameters, indices 13 through 125 with odd part greater than three, and cyclotomic factors up to 68 bits.

* 1,181,852 sign comparisons across 2,840 factors passed. These include 954 negative-$C$ cases, 1,050 uses of the conjugate and 308 occurrences of the largest index prime.
* At $(P,C,N,h,u)=(1,3,13,1,5)$ dropping the conjugate gives the wrong answer. At $(3,5,21,1,5)$ the old prime by itself has a nontrivial symbol even though $d$ does not divide $h$. Other primes of odd valuation occur. The square-ideal hypothesis away from the old prime is essential here.
* [reduction.py](reduction.py) tested 4,689,752 removals of a single 3, 966,044 reductions of repeated powers, 2,144 old-prime cancellations and both witnesses for 5,130 primes between 5 and 50,000.

These tests evaluate the predicted equality. They do not verify Hilbert reciprocity, the ideal factorization or the argument at every dyadic completion.

### 2. Moving a prime between coordinates

[weaker.py](weaker.py) constructs an artificial function at level 105 satisfying sign, swap, scaling, the four-term relation, the axis and diagonal values, and the boundary values for $J=0$. It has $H(1,31)=1$, violating (5). It also has $H(1,30)\ne H(85,6)$, violating (4) at $p=5$. This shows why the factor move matters. The example is an abstract function and cannot be the arithmetic sum in the manuscript.

[attack.cpp](attack.cpp) computes the actual sums with integer numerators. It checked all 6,694,464 primitive ordered pairs across 93 odd levels, including 1,987,472 factor moves. It tested 16,180 interval comparisons and 6,608 transfers between levels. The constant $K_k$ need only be even at the indicated reduced levels. For example $K_{21}=-15$ cautions against applying that step at the lower level of the pair 63 and 21.

The revision replaces the counting argument by avoiding at most five residues. It also uses subtraction directly on the two integer coordinates, since their gcd with the level is unchanged throughout. See [the Lean statements](../../lean/statements.txt) for the hypotheses still needed.

### 3. Paths and modular functions

[stress.py](stress.py) inserted extra vertices into paths with signed endpoints. It checked (10) before Möbius summation 8,425 times, and independently evaluated 144 weighted periods by decomposing matrices into modular generators. [branch.py](branch.py) directly summed the canonical logarithm at 46 pairs, with discrepancy below $10^{-30}$ at the chosen precision. This last test is numerical. [series.py](series.py) used exact binary power series for 51 levels and reproduced the degree-64 example above.

The eta transformation and bounded-denominator statement were compared with [Lägeler, equation (1.1) and Lemma 6.1](https://arxiv.org/abs/2612.03767v1). The audit did not independently check Shimura's original book. The cusp and bounded-denominator arguments remain on paper.

## Replay

Run `sh run.sh` in this directory with Python 3.10 or newer, SymPy, mpmath, and a C++17 compiler. Allow memory for three dense matrices at the largest level. Leave assertions enabled. Compare with [the saved output](audit-log.txt). The original [path and transfer checks](../unrestricted.py) are separate.
