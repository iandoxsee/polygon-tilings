# What remains after sampling

**Update.** The [eight universal positions](universal.md) now leave 20 of the original 28 additional tests under the arithmetic proof drafts. The reductions below record the earlier stages.

Fix $P,Q$ as in the [sampling note](sample-boundary.md). A witness at $n$ is a first prime divisor of $U_n$ outside $P^2-4Q$ with odd valuation. Call an index covered if it works for every sample with positive stride supported on its prime factors. We want witnesses at **all** $n>30$ on the original sequence.

![The 28 additional tests land in just eight families.](sample-coverage.svg)

## 1. A single squarefree question when Q is twice an odd number

For any fixed sequence the desired assertion is equivalent to the following two requirements.

1. Every squarefree $i>30$ is covered.
2. Every $n>30$ supported on $\{2,3,q\}$ has a witness, for each $q=5,7,11,13,17,19,23,29$.

For the forward direction use the [sampling identity](index-reduction.md#what-changes-under-sampling). Conversely each of the [28 additional tests](index-reduction.md) divides $(6q)^5$ for one of these eight primes. Multiplication by **any** supported stride leaves the prime factors in that same set. So the second condition covers all 28 tests, including their samples. The [fixed-sequence equivalence](sample-boundary.md) now applies.

For coprime nonzero coefficients with $Q\equiv2\bmod4$ the second requirement is already a consequence of the [small-radical proof draft](odd-radical.md), since $3q\le87$. This works for both discriminant signs. All that remains in this coefficient class is to prove for each squarefree $i>30$ and each $r\ge1$ supported on its primes that
$$
              U_i(V_r(P,Q),Q^r)
$$
has a witness in its own sequence. The [ordinary squarefree theorem](squarefree-complete.md) treats $r=1$. The [quarter argument](sampled-quarter.md) and [extensions](full-quarter.md) handle some families of $i$ for every $r$. Neither the small-radical theorem nor these extensions have end-to-end Lean proofs.

## 2. For arbitrary admissible coefficients

Here we do not assume the small-radical result. Five paper arguments propose that the individual indices below work universally for coprime nonzero $P,Q$ with distinct characteristic roots of nontorsion ratio. For each one, if the universal statement holds, it holds on every admissible sample as well. The families in the right column follow with no additional arithmetic inputs.

| Index | Main argument | Original indices, $a,b,c\ge0$ |
|---|---|---|
| [32](thirty-two.md) | Two quartic twists and a negative rational square | $32\cdot2^a$ |
| [36](thirty-six.md) | Two elliptic heights and a finite sieve | $36\cdot2^a3^b$ |
| [40](forty-sixty.md) | Unit classes modulo eight and a separate sign test | $40\cdot2^a5^b$ |
| [48](forty-eight.md) | Incompatible reduced numerators on two elliptic curves | $48\cdot2^a3^b$ |
| [60](forty-sixty.md) | Unit classes and elliptic logarithms | $60\cdot2^a3^b5^c$ |

See the independent calculations for [32](independent-32.md), [36](cross_thirty_six.gp), and [40 and 60](independent-4060.md). At 48 [Lean checks the congruence invariant](Numerator48.lean) given the multiplication congruence and denominator update. These are checks within the proofs. External review of all five arguments remains necessary.

Conditional on the five universal statements, the remaining additional tests, alongside the squarefree ones, are

~~~text
44  45  49  50  52  54  56  63  75  81  90  98
121 125 147 150 169 242 289 338 361 529 841
~~~

An entry on this list is a proof obligation. It does not assert the existence of an exceptional sequence.

## Update with a sixth proposed universal index

The [new draft at 28](twenty-eight.md) would give every $2^a7^b$ with $a\ge2$, $b\ge1$. Thus the test it clears in the list above is **56**. The base index 28 itself lies below the conjectured cutoff. The [independent descent](descent28.md) checks the rank inputs. In [SixIndices.lean](SixIndices.lean), the theorem **remaining22** explicitly assumes the six arithmetic statements at $28,32,36,40,48,60$. It proves the remaining list has 22 distinct entries and that these tests together with the sampled squarefree question suffice and are necessary. Each test still ranges over all allowed samples. [Compilation output](six-indices-lean.txt) is reproducible with the following command in this directory.

~~~sh
bash verify_six_indices.sh | diff - six-indices-lean.txt
~~~

## 3. Lean

[SampleCoverage.lean](SampleCoverage.lean) proves **eight_iff** without assumptions on the coefficients. **remaining23** takes the five universal statements as hypotheses. **lift32**, **lift40**, **lift48** and **lift60** each take just the corresponding statement, as does **lift36** in [SampleBoundary.lean](SampleBoundary.lean).

From the [Lean project](../../lean/) follow the [earlier build instructions](sample-boundary.md#verification) through compiling SupportReduction, then run

~~~sh
lake build FirstPrimes.FibSampling
lake env sh -c 'set -e
D=../lucas-frontier/sieve
test -f "$D/IndexReduction.lean"
export LEAN_PATH="$D:$LEAN_PATH"
lean -R "$D" -o "$D/IndexReduction.olean" "$D/IndexReduction.lean"
lean -R "$D" -o "$D/SupportReduction.olean" "$D/SupportReduction.lean"
lean -R "$D" -o "$D/SampleBoundary.olean" "$D/SampleBoundary.lean"
lean -R "$D" -o "$D/SampleCoverage.olean" "$D/SampleCoverage.lean"
lean -R "$D" -o "$D/Numerator48.olean" "$D/Numerator48.lean"'
~~~

All printed dependencies are among propext, Classical.choice and Quot.sound. No priority claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, computation and Lean formalization.
