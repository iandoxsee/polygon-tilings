# Eight universal positions in Lucas sequences

**Update.** See the [new positions and reductions](through-thirty.md) for the earlier universal indices and the reduction to eight additional tests.

**Computer-assisted theorem draft for independent review.** Take nonzero coprime integers $P,Q$. Assume $X^2-PX+Q$ has distinct roots $\alpha,\beta$ and $\alpha/\beta$ is not a root of unity. Define
$$ U_0=0,\quad U_1=1,\quad U_{n+2}=PU_{n+1}-QU_n,\quad \Delta=P^2-4Q. $$

**Theorem.** For each index in the table there is a prime $\ell$ with
$$
 \ell\nmid\Delta,\qquad v_\ell(U_n)\equiv1\pmod2,\qquad
 \ell\nmid U_i\quad(1\le i<n).
$$
This holds for both signs of $\Delta$. The prime can depend on the sequence and on $n$. All exponents in the table are integers.

| Base | All indices obtained by sampling | Proof of the base |
|---:|---|---|
| 28 | $2^a7^b,\ a\ge2,\ b\ge1$ | [Two heights on a genus-two curve](twenty-eight.md) |
| 32 | $2^a,\ a\ge5$ | [A quartic field and the negative square](thirty-two.md) |
| 36 | $2^a3^b,\ a,b\ge2$ | [Two heights and an extra twist](thirty-six.md) |
| 40 | $2^a5^b,\ a\ge3,\ b\ge1$ | [Elliptic curves over quartic fields](forty-sixty.md) |
| 44 | $2^a11^b,\ a\ge2,\ b\ge1$ | [Two conjugate factors at 11](two-primes.md) |
| 48 | $2^a3^b,\ a\ge4,\ b\ge1$ | [Incompatible numerators](forty-eight.md) |
| 52 | $2^a13^b,\ a\ge2,\ b\ge1$ | [Two conjugate factors at 13](two-primes.md) |
| 60 | $2^a3^b5^c,\ a\ge2,\ b,c\ge1$ | [Elliptic curves over quartic fields](forty-sixty.md) |

![Eight base indices and how to lift 44 to 968.](universal.svg)

## Why one position gives an infinite family

Suppose the result holds at $m$ for every admissible pair. For a positive $r$ with all primes dividing $m$, form the sequence with roots $\alpha^r,\beta^r$. Its coefficients are $V_r=\alpha^r+\beta^r$ and $Q^r$. They are coprime since $V_r\equiv P^r\bmod Q$, and nondegeneracy persists. Its discriminant is $\Delta U_r^2$ and its term at $m$ is $U_{mr}/U_r$.

The witness for the new sequence therefore avoids $U_r$ and has the same valuation in $U_{mr}$. It cannot divide $Q$ by the recurrence. Let $d$ be the order of the original root ratio over the residue field or its quadratic extension. The first vanishing index is $d$ by the root formula. Hence $d/\gcd(d,r)=m$. Every prime in $r$ divides $m$, so comparing valuations gives $d=mr$. This proves every lift in the table. For example $968=44\cdot22$ is allowed. This argument alone says nothing about $44\cdot17$, since the order could still be 44.

## Proof of the bases and audit trail

The linked proofs are parts of this theorem. Their common step is to assume failure and track the square class of the homogeneous cyclotomic factor $\Phi_m(\alpha,\beta)$. An old prime or a sign can survive that reduction. The cases differ in how one excludes the resulting rational parameters.

* At 28 and 36, compare two elliptic heights on the same parameter. The [rank arguments for 28](descent28.md) and [36](descent36.md) give alternatives to using the rank calculations as black boxes. The [height audit](height-audit.md) details the coefficientwise convergence needed for uniqueness on each disc and checks the sign of the corrections. At 48 the [earlier descent](lowpowers.md) and the numerator argument use different coefficient parities.
* For 32, 40 and 60 use the [quartic calculation](../../quartic/paper.md) and the additional twists in the table's proofs. See the second calculations for [32](independent-32.md) and [40 and 60](independent-4060.md). All seven curves in the latter calculation remain in the verification run, even though [real signs eliminate two](fewer-twists.md). The [general quarter calculation](quarter-12p.md) explains one obstruction at every $12p$ under specific hypotheses. It does not settle every $12p$.
* At 44 and 52 multiply two conjugates to cancel a possible ramified square class. The [descent certificate](two-primes.gp) bounds the four ranks by $1,1,1,2$. Rationality forces the elliptic logarithm into one of three types of neighborhoods. The tangent test works in eleven of twelve cases. The last case requires six further tests modulo nine. [A second calculation](audit_two_primes.py) uses Jacobian addition to check the local part without the division-polynomial implementation. It takes the rank bounds as input.

We know of no remaining internal gap in the paper arguments for the eight bases. The computer algebra, the completeness of the cases and the local-to-global arguments still need external mathematical review. There is no claim of priority.

## The exact residual problem

For a theorem over **all** admissible coefficients, after these eight results, proving the witness assertion at every $n>30$ is equivalent to proving it at every squarefree $n>30$ and at these twenty indices for all coefficients.

~~~text
45  49  50  54  63  75  81  90  98  121
125 147 150 169 242 289 338 361 529 841
~~~

For a **fixed** pair use all supported samples at the test indices. See the [index reduction](index-reduction.md) and [sampling equivalence](sample-boundary.md). The original 28 extra indices included 56, handled by 28. The six earlier results left 22, and 44 and 52 reduce this to 20. The squarefree clause is still infinite. The proposed cutoff 30 is stronger than eventuality for each fixed sequence in [Granville §7](https://arxiv.org/abs/1212.6306).

## Reproduction

From this directory with PARI/GP 2.17, Python 3 with assertions enabled and the repository's [Lean project](../../lean/), run

~~~sh
bash verify_universal.sh
bash verify_twist_residues.sh
bash verify_shared48.sh
bash verify_eight_indices.sh
~~~

[The arithmetic runner](verify_universal.sh) treats diagnostic output from GP as failure. The Lean results include [two cubic obstructions](TwistResidues.lean), [the numerator argument under multiplication hypotheses](Shared48.lean) and [the sampling and reduction theorems](EightIndices.lean). The latter include **universal20** and **target20**. Read their hypotheses alongside the [axiom report](eight-indices-lean.txt). Lean uses $C=-Q$. The eight arithmetic base assertions are hypotheses in this formalization. The arithmetic runner and the Lean results together do not constitute a formal proof of the bases.

Ian Doxsee used Astra 6.3 extensively in developing this work. ChatGPT and Codex assisted with proofs, drafting, adversarial checks and formalization.
