# Squarefree indices and 28 further tests

**Update.** See the [new positions and reductions](through-thirty.md) for the earlier universal indices and the reduction to eight additional tests.

**Update.** See the [eight universal positions](universal.md) for the proposed reduction from 28 extra tests to 20, conditional in Lean on the eight arithmetic statements.

**Lean-checked reduction.** Consider all coprime nonzero integers $P,Q$ with $\Delta=P^2-4Q\ne0$ and nontorsion ratio of the roots $\alpha,\beta$ of $X^2-PX+Q$. Use $U_0=0,U_1=1,U_{i+2}=PU_{i+1}-QU_i$. A witness is a prime outside $\Delta$ that divides $U_n$ to odd order and divides no earlier positive term. Say an index works if **every such sequence** has a witness there.

The following two statements are equivalent.

1. Every index above 30 works.
2. Every squarefree index above 30 works, and so do these 28 indices.

~~~text
32   36   40   44   45   48   49
50   52   54   56   60   63   75
81   90   98  121  125  147  150
169 242  289  338  361  529  841
~~~

Both statements are conjectural. Each listed index concerns infinitely many coefficient pairs. See the [fixed-sequence reduction](sample-boundary.md) and the [proposed proof at 36](thirty-six.md). The [finite screen](../threshold/README.md) motivates 30. The example at 30 with $P=1,Q=2$ prevents a smaller universal cutoff.

**Update.** See [the eight-support reduction and the five universal proof drafts](sample-coverage.md). The [sixth proposed case](sample-coverage.md#update-with-a-sixth-proposed-universal-index) gives a conditional reduction to 22 extra tests. The compiled reductions keep the arithmetic statements explicit as hypotheses.

## What changes under sampling

Put $V_r=\alpha^r+\beta^r$. The recurrence with coefficients $P'=V_r,Q'=Q^r$ satisfies
$$
 U_{ri}(P,Q)=U_r(P,Q)\,U_i(P',Q'),\qquad
 \Delta'=\Delta U_r(P,Q)^2 .
$$
The new coefficients are coprime since $V_r\equiv P^r\pmod Q$. The new root ratio is the old one raised to $r$, hence still nontorsion. The discriminant keeps its sign.

For $i>1$ suppose every prime dividing $r$ divides $i$. The **same primes with the same valuations** qualify as primitive outside the discriminant at $ri$ in the original and at $i$ in the sample. Indeed a primitive prime at $ri$ avoids $U_r$, so the identities give the forward direction. Conversely, a sampled primitive prime avoids $U_r$ by the discriminant identity. If its original first index is $d$, its sampled first index is $d/\gcd(d,r)$ by the divisibility law for first occurrences. This equals $i$. At each prime of $r$, the positive exponent in $i$ forces the exponent in $d$ to be the sum of those in $r$ and $i$. At every other prime the exponent in $d$ is the one in $i$. Thus $d=ri$, and division by $U_r$ preserves the valuation.

![Sampling gives the same new part, while keeping the coefficients unchanged gives a different result.](index-reduction.svg)

At $(P,Q)=(1,-4)$ the new part of $U_{18}$ is $19^2$. Sampling every third term changes the pair to $(13,-64)$, and the new part at index 6 is again $19^2$. But at index 6 of the original sequence the new part is $13$. Here the new part means the product of all primitive primes outside the discriminant with their full multiplicities.

## Where the 28 come from

Given a cutoff $B$, take a smallest failing index $n>B$ over the entire family, if one exists. If $p^2\mid n$, sampling with $r=p$ forces failure at $n/p$ for the sampled sequence. Minimality implies $n/p\le B$. Thus we need only examine indices above $B$ satisfying
$$
 p^2\mid n\quad\Longrightarrow\quad n\le Bp\qquad(p\text{ prime}).
$$
Every squarefree index passes this test. If $p$ repeats then $p\le n/p\le B$, so $n\le B^2$. For $B=30$ the nonsquarefree indices passing this test are the 28 listed above. For instance, 49 stays because its only reduction goes to 7. By contrast 100 reduces to 50, which stays. Just checking one repeated prime can miss a reduction.

[The Lean proof](IndexReduction.lean) implements the descent by strong induction. Its finite calculation proves the listed indices suffice by writing $n=ps$ with $p\mid s$, $p,s\le30$, and checking the additional reductions at two and three. [The Python check](audit_index_reduction.py) enumerates the whole range through 900 with every repeated prime and verifies the example by gcd against each prior term. No priority claim is made for the elementary reduction.

## What this means for the eventual question

Taking $i=R=\operatorname{rad}(n)$ and $r=n/R$ transfers every exponent pattern to one squarefree index. The cost is that the sampled coefficients vary with $r$. A theorem for all large squarefree indices with a cutoff **independent of the coefficients** would yield a uniform eventual theorem at all indices, conditional on the [smooth-index finiteness argument](../../smooth/smooth.md). Indeed only bounded radicals remain, hence a fixed finite set of available primes. That argument uses Faltings and is outside the Lean equivalence.

[Granville, §7](https://arxiv.org/abs/1212.6306) allows a different cutoff for each sequence. A squarefree theorem with that weaker quantifier would control every bounded collection of sampling steps, by taking the maximum of finitely many cutoffs. It would leave the case of unbounded sampling steps. For a fixed original sequence the missing uniformity is over its samples, only at squarefree indices divisible by every prime of the step.

## Reproduction and scope

Lean uses the plus convention $C=-Q$ and expresses nontorsion by nonvanishing of all positive terms with nonzero discriminant and $C\ne0$. This is equivalent by the root formula and implies $P\ne0$ at index two. The proof builds on [Transfer](../../lean/FirstPrimes/Transfer.lean) and [the reverse implication](../../lean/FirstPrimes/FibSampling.lean). The name NoRepeat means precisely that no prime square divides the index.

Run from the sieve directory with the adjacent Lean project and its dependencies. The [rebuild script](verify_index_reduction.sh) recompiles the local imports. Compare [the axiom output](index-reduction.txt), allowing for platform differences.

~~~sh
bash verify_index_reduction.sh
python3 -B audit_index_reduction.py
~~~

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument, formalization, checks and exposition.
