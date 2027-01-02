# Smaller inputs for the earlier census

**Conditional audit.** The old range can be covered without the detailed results for the exceptional prime orbits, the 607, 651, 679 or 903 calculations, or the period bridges at 827 and 941. This uses both inequalities of [Profile41](profile41.md) as hypotheses again. It does not independently establish those inequalities. If they fail, the original [census](index-census.md) remains a separate, longer proposed proof of this range.

The exact input needed after [minimal descent](MinimalIndices.lean) is every minimal index in $[31,1000]$ and just eight even entries of the last twenty. The stronger old hypothesis of [Profile41.assemble](Profile41.lean) would require *all* even indices from 1002 through 2000. In its proof only eight are used, since the other twelve entries are the six specified pairs. A narrowed implication should use the eight explicitly.

## Reusing the inequalities at small indices

Of the **589** squarefree integers in $[31,1000]$, **447** pass both height tests at $h=4$. For these 447, the low-height program checked **90,376,248** combinations (202,184 coefficient pairs, largest auxiliary prime 401). This is the signed-square test of [small41.cpp](small41.cpp), changing only its input list, filter and count. The same test applies here since the squarefree index is above 30. There is at most one prime $q\mid n$ with $n/q\le q+1$. Two different odd candidates are impossible since the larger would have to be at most one greater than the smaller, and 2 would force $n\le6$. A primitive prime has rank $n$ and therefore exceeds 5, as needed for the chosen flags.

A qualification in the real comparison matters at small indices. Let $W=2^{\omega(n)-1}$, with $\omega$ counting distinct primes. For even squarefree $n$ and negative root ratio, $\Phi_n(-x)=\Phi_{n/2}(x)$ for $0<x<1$. When $n/2$ is prime its geometric sum is at least one. Otherwise pairing on the smallest odd prime $p_1$ leaves $W/4$ denominator sums, each bounded by $p_1$. Use
$$
\max\{W\log 2,(W/4)\log p_1\}
$$
in place of $W\log 2$ in (3) for the composite case. Four indices require the extra charge, 646, 782, 874 and 986. All pass. The [audit](audit-upstream42.py) gets candidate divisors from Profile41, then independently evaluates both strict inequalities at height 4 using exact fractions, fresh logarithm bounds and divisibility checks. No prior scan CSV enters this step.

## What remains of the old geometry

There are $142+28+8=178$ required rows (remaining squarefree, repeated, extra even).

| Index rows | Source |
|---:|---|
| 16 | [Small base drafts](../sieve/through-thirty.md) and [last four](../sieve/last-four.md) |
| 152 | 75 distinct odd conductors via [prime quartets](../sieve/half.md) and [composite quartets](../sieve/composite-halves.md) |
| 10 | Both parities at [145, 183, 205, 435](../sieve/twelve.md) and [615](twist-exclusion.md) |

The eight extra even rows reduce to odd conductors as follows.

| Index | 1110 | 1190 | 1230 | 1290 | 1330 | 1410 | 1430 | 1610 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Conductor | 555 | 595 | 615 | 645 | 665 | 705 | 715 | 805 |

Only 615 uses the two-orbit argument here. The proof at each conductor must cover its **doubled** index. Sampling at an odd base alone cannot add a factor of two. Every sampling assignment checks that the base divides the index with exactly the same prime support.

Both implementations agreed at all 75 quartet conductors. The missing rational row at 11 requires a numerator divisible by four, impossible for $s(P^2-2Q)$ with odd denominator. The extra center at 13 gives only the exceptional odd-base pair with $Q=2$, impossible after a stride greater than one. At 23 the extra center would need $P^2/Q=3/2$ or $5/2$. The recentered row at 21 would need $2/3$ or $10/3$. None has a square numerator in lowest terms. The two-orbit programs rejected all applicable directions on all five conductors, in both implementations. The primary split-prime tests left exactly the prescribed centers.

At 183 the extra cubic argument can be checked separately. Convolution of the 20 exponents modulo 61 verifies $x^3+x^2-20x-9=0$ for the period by giving a constant coefficient vector on all 61 residues. Reduction modulo two verifies degree three. With $z=(x^2+5x)/3$, substitution gives $z^3-12z^2-13z-3=0$ of discriminant $61^2$. This gives the bound used in [the cubic argument](../sieve/twelve.md#4-the-cyclic-row-at-183). The audit independently checks the primes splitting below 14, norms of the listed generators, and signs by rational isolating intervals. The six bit masks in that document's basis are $43,15,37,7,5,59$, spanning all 64 vectors. This checks the numerical certificate, subject to the class field argument there.

## Reproduction and limits

Run from this directory with the sibling sieve programs present, assertions enabled and a C++17 compiler.

~~~sh
python3 audit-upstream42.py --low --quartets --orbits
~~~

Without flags the program checks the partition, high-height budgets and cubic calculation. The low box reuses the original modular implementation. The geometric replays share the underlying mathematical descent. In particular the class-number and regulator deductions, global division and local tangent arguments and the 16 small-base assignments remain paper inputs. The audit does not turn those computations into Lean proofs or independently verify all the earlier papers.
