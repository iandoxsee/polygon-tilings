# Review checklist for the Pell, weight and forest drafts

These are working results developed with extensive assistance from Astra. The computations below have been run. They do not replace independent checking of the mathematical reductions. No Lean formalization has been attempted for these results.

## Where to try to break the proofs

1. In the [first-exponent proof](pell-prime.md) check the local removal of square factors from the discriminant, the rank and regulator conventions and the constants in the logarithmic lower bound. For a power-of-two multiplier, the preliminary period can preserve only the quadratic character. The sign argument is needed.
2. In the [second-exponent proof](pell-second.md) check the direction of each coefficient shift and the lower bound obtained by the backwards recurrence. The [uniform extension](pell-support.md) needs integer-valued polynomials, a bound on the entire row of the operator and cancellation beyond the retained term. An error estimate that stops immediately after the retained term need not work uniformly in the prime.
3. The two congruence sieves have different starting moduli for lifting. The first uses 720720. For the second the initial calculation modulo 720720 implies the required congruence only modulo 48048 in general. The smaller modulus is used for all subsequent divisibility tests. In particular 6, 10 and 30 left extra residues before this change.
4. In the [domino argument at 2](local-two.md) use the field of the squared modes. Enlarging the field unnecessarily can merge square classes. In the ramified case compare top positions before dividing by elements of the residue ring, which can have zero divisors. The [five-position argument](five-weights.md) has an independent reduction for twice an odd integer.
5. In the [second proof at 2](local-two-more.md) check the choice of truncation length when one denominator is a nonunit and the argument grouping eight roots modulo 2. The last elimination requires a gcd of all cyclotomic coordinates.
6. In the [forest calculation](forest-five.md), check the bound on the derivative variation, the nonvanishing of the Laurent polynomial under an angular shift, and the passage from a square in a larger abelian field to a square of a quotient in a smaller one. The two finite-field programs exclude orders and then test arguments. The large test must produce **empty standard output and six completion lines on standard error**.

## Rank test and smaller-field estimate

* In [the rank proof](paley-rank.md), check the quotient before taking the symbol. The two original terms can both have zero symbol. Check the even denominator and the cancellation of the factors at 2. The [two implementations](paley-sieve.md) both found 50,817,342 primes and one survivor eliminated at 67.
* In [the smaller-field proof](pell-radical.md), check that all powers of the two roots can be moved into the arguments, that only odd valuations outside $2R$ contribute to the ideal estimate, and that the use of $Z\le L_a$ is confined to the stronger special case. Check the unit-height assumptions against Lemmas 3.5, 3.9 and Proposition 3.10 of the linked paper.

## New checks on repeated primes

* Audit the [Lucas estimates](lucas-audit.md) and the [corner argument](lucas-corners.md) separately. In particular a product of powers need not be uniformly distributed on all nonzero residues. Check the proper subgroup average and re-run the [3,240 identities](lucas-corners.py).
* For [two prime powers](pell-pair-powers.md), track which prime is repeated in every lift. Check the Jacobi descent for indices sharing a proper factor with the smaller prime power. In the appendix the derivative order must stop before a diagonal contribution appears.
* For the [sparse series](pell-shifts.md), check the input window on each side of the product-rule identity and the numerical comparisons in Section 3. The [322 exact coefficient tests](pell-shifts-test.py) use small parameters only.

## Lucas, twins and paired traces

1. Check [uniformity in the modulus](lucas-density.md#2-uniform-supply-of-auxiliary-primes) before allowing sequences and power exponents to vary. The alternating product over shifts must keep the Möbius signs. The prime witnessing a failure to be a power can depend on the exponent.
2. For [midpoint reflection](lucas-gaps.md) verify that the two sets of roots are disjoint and that the count of split primes is uniform in the growing Kummer field. The stronger fixed-prime-divisor argument uses a fixed field only after selecting a large enough level. The [local code](lucas-check.py) checked 24,000 shifts and 19,044 reflections.
3. For the [twin-prime verifier](pell-twins.md), check the starting sign, the two shifted recurrences and the allowed prime factors in each lifting multiplier. The finite argument uses no analytic estimates.
4. In the [paired trace calculation](pell-next.md), verify that one differential operator acts on both expansions, at zero and infinity, with the same integral coefficients. The coefficient at infinity must be identical for two different retained shifts. The [exact regression](pell-next-test.py) passed ten small cases.

For [all powers of twin primes](pell-twins-powers.md), check the negation that interchanges the two cases of total exponent three. The [real Lucas finiteness note](lucas-units.md) needs the logarithmic argument also for multipliers one and two. Verify separately the Fibonacci scale adjustment and the odd trace error in Section 2.

## Two-prime square test

The [pair verifier](pell-pairs.md) passed all 47 fixed primes, 43 additional primes and 903 pairs of additional primes. The two key checks are completeness of the equal-residue case with square 1 and the order of the loop using earlier primes. A separate calculation using direct Pell numbers found a negative character at an auxiliary prime at most 83 for each of the 1,081 pairs up to 211. An additional build of the C++ checker passed with the following flags.

~~~sh
g++ -O2 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=all -D_GLIBCXX_ASSERTIONS dominoes/pell-pairs.cpp -o pell-pairs-audit
./pell-pairs-audit
~~~

## Additional review for the density results

* In the [box estimate](pell-box.md), check that the largest shift has a simple root even with the small factor $a$ present. Check the distinction between period $sR$ for the Pell character and the extra factor $\ell$ when a variable multiplier is used. The Fourier weights give exact uniformity for each pair of periods.
* In the [divisor estimate](pell-tail.md), check the independent valuation comparison uniformly in $N$ and the ordering of events. The gap belongs to $n$ and is inherited by all divisors. The union bound over eligible divisors is unconditional.
* In the [density theorem](stanley-density.md), check that the prime detecting a new radical stays unramified in the earlier field. In the even case the largest prime must be handled before appending the blocks that involve it.

The small [box test](pell-box-test.py) checks the character identities on 287,568 residue tuples in 16 cases. The asymptotic estimates have no computational certification.

## What was checked

| Calculation | Observed result |
|---|---|
| [Segmented Pell check](pell-32.cpp) | 4,294,967,291 successes, excluding indices 7 and 30 from the range starting at 3. Largest auxiliary prime 379 |
| [First exponent](pell-lift.cpp) | 98 rows. At multiplier 97 the bound on the natural logarithm is 44,838, and the last lifting prime is 48,593 |
| [Second exponent](pell-second.cpp) | 98 rows with last lifting prime 97 |
| [Prime times a square](pell-multiplier.py) | 183 pairs, largest combined exponent period 90 |
| [Normalized operator](pell-operator-test.py) | Eight exact small examples, including both signs |
| [Local weight test](local-two-test.py) | 90 independent finite-field checks |
| [Squared weight twice an odd ratio](local-two-more.py) | Nine pairs at each odd modulus and 52 polynomial tests. Maximum gcd degree 70 |
| [Five domino positions](five-weights.py) | Final lists give 32 and 256 distinct subset products |
| [Lightweight forest check](forest-small.py) | All 64 subset products distinct at the final six positions |

A separate development test compared the Pell trace character calculation against the original Pell quotients at sample primes. The first and second exponent calculations share polynomial generation and some routines. The independent checks do not rule out all implementation errors.

The [Pell guide](pell-result.md) links the exact commands, including the optional long sweep. The two other entry points are [weighted dominoes](local-two.md) and [rooted forests](forest-five.md). Use Python 3.10 or later with SymPy and a GNU-compatible C++17 compiler. Keep assertions enabled. The largest programs here can take several minutes.

## Limits of the literature comparison

[OEIS A008555](https://oeis.org/A008555) records Noe's 2009 check through 10,000. [Guo and Tao](https://arxiv.org/abs/2605.28195v1) discuss the same question in connection with dominoes. [Ribenboim](https://publi.math.unideb.hu/paper/1189/download/10_5486_PMD_1999_1987.pdf) treats square classes of Pell and associated Pell numbers. The [priority notes](priority.md) identify overlapping work on powerful indices, prime powers and fixed prime supports. This comparison is limited. We have not established a record, priority for the infinite families, or novelty of the weight and forest arguments.
