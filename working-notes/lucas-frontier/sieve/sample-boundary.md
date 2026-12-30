# Which squarefree theorem would suffice for a fixed sequence?

**Lean-checked reduction.** Fix a Lucas sequence with $U_0=0$, $U_1=1$, $U_{j+2}=P U_{j+1}-Q U_j$. As usual a witness is a prime away from $P^2-4Q$ dividing $U_n$ for the first time at positive index $n$ with odd valuation. Write $V_0=2,V_1=P$ with the same recurrence.

A theorem about squarefree indices can fail to apply after sampling. For example, if $Q\equiv2\bmod4$, already $Q^2$ fails that hypothesis. The following version of the [28-index reduction](index-reduction.md) keeps the original coefficients fixed from start to finish.

Call $i$ **covered under sampling** if for every positive $r$ whose prime factors divide $i$, the sequence with coefficients
$$
                         (V_r(P,Q),Q^r)
$$
has a witness at $i$. This includes $r=1$.

**Exact equivalence.** The original sequence has a witness at every $n>30$ if and only if both conditions hold.

* Every squarefree $i>30$ is covered under sampling.
* Each of the [28 additional indices](index-reduction.md) is covered under sampling.

There are infinitely many strides even at one fixed index. For example, the [two-prime calculation](sampled-quarter.md) covers $i=70$ for $Q\equiv2\bmod4$ with **every** stride $2^u5^v7^w$. A theorem only about $r=1$ at 70 would miss the original index 700, among many others.

![Sampling can stop at 36 even though the squarefree radical is 6.](sample-boundary.svg)

## Proof

For $i>1$ the [sampling identity](index-reduction.md#what-changes-under-sampling) identifies the witness primes at $i$ on the sample and at $ri$ on the original sequence, with the same valuations. Consequently coverage at $i$ is inherited by $pi$ for any prime $p\mid i$. Any allowed stride at $pi$, multiplied by $p$, is allowed at $i$.

For any threshold $B\ge1$, divide out repeated primes while the next index stays above $B$. One stops at an index $i>B$ satisfying
$$
                   p^2\mid i \quad\Longrightarrow\quad i\le Bp
$$
for every prime $p$. Coverage at every such index therefore suffices, and necessity follows since $ri\ge i>B$. At $B=30$, if a prime repeats then $i=pj$ with $p\mid j$ and $p\le j\le30$. The finite test in Lean bounds the remaining possibilities by the same 28 indices as before. This proves the equivalence.

## What one universal index buys

For coprime nonzero $P,Q$ with distinct roots of nontorsion ratio, sampling preserves these hypotheses. Thus a proof at 36 for **all** such coefficients would cover it for every sample. It would simultaneously give every $2^{a+2}3^{b+2}$ and reduce the additional tests to 27. The [index-36 calculation](thirty-six.md) is a separate proof draft. None of the Lean declarations assume that its conclusion has been verified.

## Verification

[SampleBoundary.lean](SampleBoundary.lean) proves **sampled_boundary_iff**, **sampled_sharp_iff** and, with the explicit hypothesis **Good 36**, **lift36** and **remaining27**. The sign convention in Lean is $C=-Q$. With the [Lean project](../../lean/) and mathlib ready, run from its root

~~~sh
lake build FirstPrimes.FibSampling
lake env sh -c 'set -e
D=../lucas-frontier/sieve
test -f "$D/IndexReduction.lean"
export LEAN_PATH="$D:$LEAN_PATH"
lean -R "$D" -o "$D/IndexReduction.olean" "$D/IndexReduction.lean"
lean -R "$D" -o "$D/SupportReduction.olean" "$D/SupportReduction.lean"
lean -R "$D" -o "$D/SampleBoundary.olean" "$D/SampleBoundary.lean"'
~~~

The checked results use only propext, Classical.choice and Quot.sound. This equivalence makes no assertion that all its tests pass. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, writing and formalization.
