# Adversarial checks

These are separate AI-assisted reviews of working drafts, preserved to show where the arguments were challenged. They share mathematical inputs and are not external referee reports. The drafts incorporate the corrections described below. None of these checks establishes priority.

## How we review a proof

Start with the exact claim in the author's notation. Explain the idea in a few sentences, then work one example by hand before introducing the general machinery. A reader should be able to see what each lemma buys, why the next step is natural and which hypotheses it spends.

* **Try to disprove it.** Vary a sign, remove a hypothesis and try the first excluded case. Check that necessity has not become sufficiency. At [23](../sieve/seven.md#where-the-proof-stops), a surviving cutoff is compatible with a term that has a primitive prime.
* **Trace the dependencies.** Check the conventions and hypotheses of each cited theorem. Distinguish the borrowed fact from the step being proposed. Trace every quantifier back to its source. In the [comparison lemma](../sieve/comparison.md), one cutoff must serve all tests.
* **Make the difficult calculation reproducible.** Compress routine algebra. Expand steps where cancellation, a boundary or an exceptional prime could change the answer. When a table carries the proof, [check the printed entries](../sieve/check_tables.py) as well as the program that produced them.
* **State the limits.** Identify what is proved on paper, what a program enumerates, what Lean proves, and what was only sampled. Name any gap and the lemma or evidence needed to close it.

The final check is whether a reader can reconstruct the argument, explain why it works and tell which parts can be reused in a different problem.

## Reviews

| Review | Main check |
|---|---|
| [Removing one prime](../sieve/descent.md) | [Direct arithmetic checks](../sieve/audit_descent.py) and [all coordinates through 150](../sieve/reference_descent.py). Both uniform sign questions remain open. |
| [Two-level comparison](../sieve/compression.md) | [Actual Lucas norms and sine signs](../sieve/audit_compress.py), [Lean horizontal counts](../sieve/Compress.lean) |
| [Variable prime support](../sieve/products.md) | [Finite closure](../sieve/classes.py), [direct three-state check](../sieve/cubic.py) and [independent grid sweep](../sieve/grid.py) |
| [Paired tests](../sieve/half-step.md) | [Lean parity proof](../sieve/HalfStep.lean) and [small-prime computation](../sieve/dyadic.py) |
| [Odd prime pairs](../sieve/odd-pairs.md) | [Direct comparisons](../sieve/audit_pairs.py) against Jacobi symbols and checks on replacing a prime by a residue representative |
| [Prime powers](../sieve/digits.md) | [Lean block proof](../sieve/Block.lean), [kernel-checked tables](../sieve/Digits.lean), and [checks of the transition from original symbols to digit tests](../sieve/audit_digits.py) |
| [Two growing exponents](../sieve/mixed-digits.md) | [Exact area and residue checks](../sieve/mixed_digits.py), [sample symbol and boundary comparisons](../sieve/audit_mixed.py) and examples where the test cannot decide the question |
| [Seven tests and fixed multiples](../sieve/comparison.md) | [Checks on actual sequences](../sieve/check_comparison.py), [the prime 23 and the hand proof](../sieve/seven.md#where-the-proof-stops), and [exhaustiveness of the fixed-multiple search](../sieve/multiples.md#4-why-the-finite-search-is-exhaustive) |
| [Composite and joint arguments](../interval/cross.md) | Field intersections, class number, valuation transfer and direct tests |
| [Odd prime towers](../interval/vertical-review.md) | Bounded deficiency, sign patterns and telescoping of square classes |
| [Individual complex-root indices](../sieve/assessment.md) | Endpoint uniformity, finite test and a stronger sieve estimate |
| [Descent and prime levels](descent.md) | Norm certificates, class number, sign projection and correction at 33. The later [composite extension](../interval/composite.md) and [joint comparison](../interval/joint.md) are outside this review. |
| [Density-one argument](density-one.md) | Uniform cofactor estimates and a needed separate discard at the lower endpoint |
| [Two square-coefficient proofs](squares.md) | Signed four-term identity, prime-level paths, Frobenius shift and extra prime |
| [Even indices](even.md) | A counterexample at conductor 16 to an integrality claim, [Hensel repair](../even-indices.md) and signed paths |
| [Nonsquare odd multiples](quadratic.md) | Separate the vanishing residue before using Frobenius. Compute the norm sign by a permutation. |
| [Nonsquare even multiples](../even-quadratic.md) | The reduced unit can have negative norm at a pure power of two. The valuation is even in that case. This review is incorporated in the proof. |
| [Larger step](../four-d.md) | The two signs cancel at prime odd part. The first transformed term remains unique. See [tests](even-tests/four_d.py). |
| [One missing odd prime](../missing.md) | Check coset signs and old-prime shifts, then [test the two types of periods](../missing.py). |
| [Missing factor of four](../missing-two.md) | For the sine permutation quotient identify $j$ with $(4m-1)j$, since negating $j$ negates the sine. Check the [prime correction and jumps](../missing-two.py). |
| [Paired tests and density](../sieve/uniform.md) | Check the even lifts, uniform estimates in growing progressions and final density sum. [Compare residuals directly](../sieve/check_pairs.py). |
| [Heights and Fourier sums](heights.md) | Degree dependence and fixed prime sets |
| [Prime-index sieve](sieve.md) | Distribution, excluded residue classes and the large sieve |

The Python checks here use Python 3.10+, SymPy and mpmath. Run individual files from this directory. The even-index tests in [even-tests](even-tests/) use local imports. Run those scripts from that subdirectory. The files named in the reviews are supporting experiments, some with sampled inputs. The proof drafts give the mathematical arguments. See the [Lean project](../../lean/README.md) for the exact machine-checked claims.

The later independent AI checks covered the uniform sieve argument and composite missing-prime reductions. The single-prime branches added after these reviews have had a separate numerical check but still warrant independent mathematical review.
