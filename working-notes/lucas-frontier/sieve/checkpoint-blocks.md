# Checkpoint on squarefree indices and arbitrary exponents

These are proof drafts for independent review. [Granville, §7](https://arxiv.org/abs/1212.6306) asks for an eventual threshold for **each** nonperiodic Lucas sequence. In our convention the recurrence subtracts $Q U_j$, so his $c=-Q$. We work with coprime nonzero coefficients and nontorsion root ratio. A witness is a new prime of odd valuation outside the discriminant. None of the results below establishes the eventual statement in general.

## What changed

* [All powers simultaneously](tower-signs.md). For any fixed coprime nondegenerate complex-root Lucas or Lehmer sequence and fixed $B$, at most $X/(\log X)^{3/2-o(1)}$ primes $p\le X$ fail at even one $2^b p^a$ with $a\ge1$ and $0\le b\le B$. The earlier product bound on exponents is unnecessary in this setting. The essential observation is that a pair of primes $d$ at which $|W_d|\equiv3\bmod4$ can force conflicting signs at every exponent simultaneously. The Lehmer correction in (2) is essential, as are the quantifiers on $B$.
* [Real-root symbol table](jacobi-table.md). Under the hypotheses of Granville’s Corollaries 6.3–6.4 the ordinary Jacobi tests at odd mixed indices collapse to one Legendre symbol per distinct prime, with a separate endpoint rule. Keeping only the coprime tests misses this information. The first claim that every companion symbol is one failed at multiples of the index, for instance $P=1,Q=-4,N=j=15$. The corrected endpoint is $(2/A_N)$. The same factorization gives an elementary check of the reference in [§2](squarefree-complete.md#independent-calculation-of-the-reference).

* [Squarefree theorem](squarefree-complete.md). For $Q\equiv2\pmod4$ and $P^2<4Q$ the draft covers every squarefree $n>30$. At 30 the pair $(1,2)$ fails. The [two quotients](triple.md) force a factor of 3 at the smaller level. Instead of requiring uniform inconsistency of the abstract [linear system](dual.md), retain the arithmetic sign, then compare two or three tests in blocks of length $q$. This also handles the residual $h=3m$ with many prime factors. The [angle argument](quarter-return.md) is a second route for one sign. The key arithmetic review items are the local bit at the returning prime, projection of the dyadic reference in (3)–(4), and the suffix convention at 46.
* [Exponent-uniform estimate](power-box.md). Fix the sequence, the target exponent divisor $k\ge2$ and the number $r$ of varying primes. With $M=1$, each exponent vector gives $O(X^{r-3/10}\log X)$ exceptions among distinct prime tuples up to $X$. The note specifies conditions on an extra multiplier $M$. The [height bound](free-prime.md) limits the exponents at an exception. A small fraction representing a power residue controls the degree in the character sum. At one prime the reflection separates adjacent exponents. The simultaneous conclusion only ranges over vectors with product at most $X^{3/10-\varepsilon}$ by a union bound. This does not cover a moving exceptional exponent of arbitrary size.
* [Uniform gcd argument](uniform-gcd.md). When $n$ and $Q$ each have fixed finite allowed prime supports, the gcd of new exponents is one outside an effectively finite set of triples, allowing $P,Q$ to vary. The threshold is $\varphi(n)\ge4$ for Lucas and $\varphi(n)\ge6$ for unrestricted Lehmer parameters. Infinitely many failures exist at the preceding totients. The effective estimates depend on the allowed primes.
* [Lean reductions](valuations.md). The five valuation files work with signed factors. In particular for a prime $p$ away from the discriminant, failure at $p^a$ is equivalent to the absolute quotient by the term at $p^{a-1}$ being a square. [ReturnBlocks](ReturnBlocks.lean) and [MissingBlock](MissingBlock.lean) prove both parity contradictions at all cutoffs with the specified inputs. Neither the full reciprocity proof nor the analytic estimates are formalized.

## Next obligations

The best direct target is the exceptional prime-power set in the new simultaneous theorem. Test at odd composite $d\mid p\pm1$ as well as primes. Include the exact sign at a hypothetical failure. For odd $p\nmid A Q\Delta$ that sign must be $(\Delta/p)$, since $B_a\equiv\Delta^{\varphi(p^a)/2}\equiv(\Delta/p)\bmod p$ by cyclotomic reduction, whereas every prime dividing $B_a$ has order condition $p^a\mid\ell\pm1$, so a square made out of them is 1 modulo $p$. Thus just one contrary test suffices. This also excludes every inert tower for real roots by positivity. A direct extension to several odd primes faces cancellation. A test acting by the same sign on every edge in one coordinate cancels in the higher difference.

1. Compare the new elementary projection in §2 with the original Hilbert pairings, particularly at $m=1$. Connect both formalized counts to the arithmetic.
2. For general coefficients, keep the lower factor in $U_{p^2}/U_p$. Bounding a changing twist by the height of $U_p$ loses too much. Seek a simultaneous local obstruction or height bound on the quotient that avoids this cost.
3. For repeated factors in the restricted family, use [the upper-field comparisons](crossings.md) and [old-prime tests](windows.md). Simply replacing the roots by their $t$th powers for $t=n/\operatorname{rad}(n)>1$ changes $Q$ to $Q^t\equiv0\pmod4$. The reference bits used in the squarefree proof cannot be assumed.

## Reproduce

Run here with Python 3.10+, SymPy, Bash and the [Lean project](../../lean/README.md) available.

~~~sh
python3 -B tower-signs.py
python3 -B jacobi-table.py
python3 -B audit_blocks.py
python3 -B audit_return_reference.py
python3 -B audit_signs.py
python3 -B audit_quarter_return.py
python3 -B power-box.py
python3 -B uniform-gcd.py
set -o pipefail
bash verify_valuations.sh | diff - valuations-lean.txt
bash verify_blocks.sh | diff - <(cat return-blocks-lean.txt missing-block-lean.txt)
~~~

The sign audit recomputes the reference at the full conductor on 66 parameter pairs. The two branches give 118,632 cutoffs satisfying the initial conditions. The character-sum checks exercise the local algebra only. The Lean reports use only standard axioms. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proofs, checks and exposition. External review and a priority assessment remain open.
