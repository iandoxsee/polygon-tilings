# What can domino tilings tell us about fluctuations?

[Seven-page draft](response.pdf) · [Source](response.md) · [Original domino notes](../../dominoes/README.md) · [Lucas proofs](../quartic/README.md)

**[Which patterns can a domino count detect?](patterns.md)** · [Spatial response and boundaries](fields.pdf) · [New weighted recurrence families](weighted.pdf) · [What the literature already says](literature.md)

![Two reflected tilings with equal vertical counts and opposite left-right contrasts](contrast.svg)

Imagine molecules that each occupy two adjacent sites on a square grid, with no gaps or overlaps. A vertical molecule might have slightly lower energy than a horizontal one. How much does this favor vertical alignment? How strongly does the alignment fluctuate? This idealization is the close-packed dimer model.

Give each vertical domino a weight $x$ and each horizontal one weight 1. On a two-by-two board the horizontal tiling has weight 1 and the vertical tiling has weight $x^2$. If $x=2$, the probability of the vertical tiling is $4/5$. The same rule gives the distributions below on a much larger board.

![Probability of each even count of vertical dominoes on a 13 by 20 board](strip.svg)

| Vertical weight | Mean vertical count out of 130 | Standard deviation |
|---:|---:|---:|
| 0.5 | 37.81 | 5.71 |
| 1 | 63.88 | 6.36 |
| 2 | 89.95 | 5.69 |

At equal weights the mean is close to 65. The slight offset comes from the edges. Rotating the whole rectangle exchanges the roles of the two orientations. We checked the probability of every count by direct integer enumeration using column states and separately with the classical dimer product.

## Why the width matters

Increasing $\log x$ changes the mean at a rate exactly equal to the variance. On an infinite square lattice the response per site peaks at equal weights. On a long strip with free edges, the strongest response shifts toward vertical dominoes, which point across the strip.

![Stationary weights of the response for even and odd widths approach one at different rates](peak.svg)

Section 6 derives the shift for sufficiently wide strips, including the first correction that distinguishes even and odd widths. At width 13 the numerical stationary point is near 1.03465. This is a prediction for the ideal model. It would be useful as a benchmark for simulations with edges, before adding interactions or allowing vacancies.

## What the arithmetic adds

At fixed width, list the answers for lengths 0, 1, 2 and so on, including a zero whenever no tiling exists. A recurrence of order 112 uses the last 112 entries to compute the next. The ordinary order at width 13 and equal weights was already known from Guo and Tao. Our proposed theorem concerns **all powers of the vertical count**, summed over tilings with their weights.

| Width 13 | Partition function | First moment sum | Second moment sum | Third moment sum |
|---|---:|---:|---:|---:|
| Equal weights | 112 | 224 | 336 | 448 |
| Any other positive rational weight | 128 | 256 | 384 | 512 |

* **At equal weights, every width at least two.** The minimal denominator for the sum of the $r$th powers is the ordinary minimal denominator raised to $r+1$. The proof in §§1–3 works independently of the proposed all-width order formula and our newer Lucas results. The average and variance are computed from ratios of the sums. The recurrence theorem applies to the sums.
* **At positive rational weights.** Section 4 uses the companion number theory drafts. It classifies all widths for which $k+1$ has only 2, 3 and 7 as possible prime factors, and also any power of 2 times a positive power of one of 11, 13, 17 or 19. The order shortens exactly when $14$ divides $k+1$ and $x=1$. Width 11 at $x=\sqrt5$ illustrates why the word rational matters.
* **At general positive weights.** Only finitely many algebraic weights at each fixed width can be exceptional. The thermodynamic formulas in §§5–6 work at positive real weights independently of any classification.

A shorter recurrence means that some exponential contributions become indistinguishable. The bulk response remains smooth. There is no evidence here for a phase transition or for a new material effect.

## What if the dimers are quantum?

For a specific quantum dimer ground state, a measurement of the total vertical count alone captures all the quantum Fisher information about the log weight. The same variance describes the best local sensitivity to that parameter. [Read the derivation and small-board tests](quantum.md).

![Amplitudes and probabilities for a local quantum dimer flip](flip.svg)

## Reproduce the checks

Use Python 3, PARI/GP 2.17 and a C++17 compiler with assertions enabled.

~~~sh
python3 distribution.py
python3 peak.py
gp -qf small.gp
g++ -O3 -std=c++17 check.cpp -o check
./check
~~~

* [Distribution](distribution.py) compares integer counts and floating point probabilities bin by bin. [Output](distribution.txt).
* [Peak](peak.py) checks the asymptotic coefficients numerically. The uniqueness proof for large widths is analytic. [Output](peak.txt).
* [Small blocks](small.gp) checks the exact resultants and the exceptional weight 4 in §4. Check for GP errors as well as the final success line. The stack size notice is normal. [Output](small.txt).
* [Transfer](check.cpp) computes four sequences directly modulo 1,000,003 and compares the full recurrence polynomials recovered from finite prefixes. This is a test for errors, with no inference of a general theorem from a finite sample. [Output](check.txt).

These are research proposals for review. The recurrence and physics results have no end-to-end formalization or claim of priority. Ian Doxsee used Astra 6.3 extensively in the project. ChatGPT and Codex assisted with the extensions, arguments, code and writing.
