# Squarefree sampling for one fixed Lucas sequence

**The squarefree index and the sampling step can grow together.** The [earlier reduction](index-reduction.md) asks when a single cutoff works across all coefficient pairs. [Granville's question in §7](https://arxiv.org/abs/1212.6306) permits a different cutoff for each fixed sequence. This distinction changes the problem even if we can control squarefree indices in every individual sequence.

Take $U_0=0$, $U_1=1$, $U_{j+2}=PU_{j+1}-QU_j$ with coprime nonzero integers $P,Q$, nonzero discriminant $\Delta=P^2-4Q$, and a nontorsion ratio of the characteristic roots $\alpha,\beta$. Both signs of $\Delta$ are allowed. A **strict witness** at $n$ is a prime outside $\Delta$ that divides $U_n$ to odd order and no earlier positive term. Lean uses $C=-Q$.

## Two equivalent descriptions of eventual success

For each $r\ge1$, sample the sequence by using the new coefficients $P_r=\alpha^r+\beta^r$ and $Q_r=Q^r$. A pair $(r,i)$ is eligible if $i>1$ is squarefree and each prime dividing $r$ divides $i$. A failure means no strict witness at $i$ **in this sample**. Call $i$ a bad support if a failure occurs for at least one eligible $r$.

[SupportReduction.lean](SupportReduction.lean) proves that every sufficiently large original index has a strict witness if and only if both conditions below hold.

1. **Fixed supports.** For each $L\ge1$, there is a cutoff $B_L$ beyond which every original index with all its prime factors dividing $L$ has a strict witness. Exponents are unrestricted.
2. **Finitely many bad supports.** Across all samples of this original sequence the set of bad $i$ is finite.

The equivalence is unconditional. Using condition 1 to leave only condition 2 requires a separate result, such as the [fixed-support argument](free-prime.md). That arithmetic argument is not proved by this Lean package.

To see the equivalence, write $n=ri$ with $i$ the product of its distinct prime divisors. For example, $72=12\cdot6$, so the relevant test is at six in the twelfth sample. Lean constructs the split by removing one copy of a repeated prime at a time. The [sampling equivalence](../../lean/FirstPrimes/FibSampling.lean) gives exactly the same witnesses on the two sides. Every bad support $i$ therefore occurs below any eventual cutoff for the original sequence, since $i\le ri$. Conversely, if every bad support is at most $M$, every failing $n>1$ uses only primes dividing $M!$. The single cutoff $B_{M!}$ handles them all.

## Why a separate theorem for every sample can fall short

![Rows fix the sampling step and columns fix the squarefree support. Prime squares have both coordinates equal, so arbitrarily large ones lie in the upper-right region.](support-tail.svg)

Assume condition 1. Suppose also that each fixed sampling step $r$ has an eventual cutoff for its eligible squarefree indices $i$. A pointwise squarefree theorem for every admissible recurrence would imply this assumption by applying it to each sample.

[SampleDiagonal.lean](SampleDiagonal.lean) proves that under these two hypotheses the original sequence fails eventuality **if and only if**
$$
 \text{for every } M \text{ there is a failing eligible pair with }r>M\text{ and }i>M.
$$
Indeed, failure requires unboundedly many bad supports. Given $M$, take the maximum of the finitely many sample cutoffs for $1\le r\le M$. A bad support larger than this maximum and $M$ must come from a step larger than $M$. The reverse implication follows immediately from $n=ri$. The term `Diagonal` in the code means simultaneous growth, without requiring $r=i$ or any bound on their ratio.

At $n=pq$ for distinct primes the coordinates are $(1,pq)$, so a cutoff for the first sample already addresses these indices. At $p^2$ the coordinates are $(p,p)$. This example explains the obstruction at the level of quantifiers. It supplies no actual infinite family of failures.

## Which primitive-divisor convention?

[FirstOccurrenceTail.lean](FirstOccurrenceTail.lean) proves that allowing primes dividing the discriminant gives the same *eventual* assertion whenever $\Delta\ne0$. Each prime at most $|\Delta|$ can have only one first occurrence. The proof takes a cutoff past all such occurrences that exist. The two conventions can still differ at individual indices. The sample equivalence uses the strict convention.

## Rebuild

Run the [rebuild script](verify_support.sh) in this directory with the adjacent Lean project.

```sh
bash verify_support.sh | diff - support.txt
```

The [output](support.txt) records [axiom inspections and theorem types](SupportChecks.lean). The version banner can vary by platform. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and formalization. No priority claim is made.
