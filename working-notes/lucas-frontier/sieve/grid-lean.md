# Why the grid lifts through every exponent

[The grid argument](grid.md#3-removing-a-repeated-prime) reduces an interior cutoff to a small set of possibilities. A repeated prime gives a smaller test at no cost. Two distinct repeated primes usually give the answer without searching. These implications are now formalized, including the induction over all exponents. The base cases and the tests of the surviving candidates remain explicit inputs.

## What the reduction sees

Write $N=MA$ with $N$ odd and $M,A$ coprime. The Lean files call this factor $A$ by the name `Q`. This symbol is unrelated to the Lucas recurrence coefficient. In the intended application $A$ is the full power of the largest prime in $N$. For each divisor $d$ define its comparison period by

$$
L_d=d/\gcd(d,A).
$$

Thus $L_N=M$. Let $W_d(x)$ be the parity of the magnitude of the least absolute residue of $x$ modulo $d$. Write

$$
 F_N(k,a)=\sum_{1\le j\le k,\,(j,N)=1}W_N(aj).
$$

Calculations take place in a field of characteristic two. The predicate `Meets N M f g` means that $f(a)+f(a+M)=g(a)+g(a+M)$ for all $0<a<a+M<N$. The formal predicate checks $0<a$ and $a+M<N$, allowing $M=0$ as well. Here $g$ is zero or the [arithmetic correction](spacing-lean.md) $D_N$. The formalization uses exactly the divisor expression $D$ from that package.

**Direct projection.** Let $d<N$ divide $N$ and retain every prime factor. Put $s=N/d$ and

$$
   k'=\min(k\bmod d,\ d-1-(k\bmod d)).
$$

For every $a$ the formalized identities are

$$
   F_N(k,sa)=F_d(k',a),\qquad D_N(sa)=0.
$$

Thus either target at $N$ gives the zero target at $d$. This works in one step even when many exponents decrease at once. Equality for every adjacent comparison suffices, since $M\mid sL_d$ and the intermediate arguments stay strictly between zero and $N$.

Why does this work? The filter selecting the units is unchanged. Multiplying by the odd number $s$ preserves the folded parity on moving from $d$ to $N$. Whole periods cancel in opposite pairs. The induction in [GridFold.lean](GridFold.lean) follows one position at a time, including the wrap through zero. Finally, each prime dividing $s$ occurs at least twice in $N$. Every contributing modulus in $D_N$ contains that prime, so the argument $sa$ cannot be a unit there. This last fact is independent of the particular inverse algorithm.

## What happens at the endpoints

Write $H(d)$ for the statement that the only integer cutoffs $0\le k<d/2$ meeting the zero target are $0$ and $\lfloor d/2\rfloor$. For $p^2\mid N$, assume $H(N/p)$. Projection forces

$$
            2k+1\equiv0,1,-1\pmod{N/p}.
$$

If $r^2\mid N$ for a second prime $r$, assume $H(N/r)$ too. [Gluing the residues](ResidueGlue.lean) then forces an extreme cutoff at $N$, even for the correction target.

For example at $N=225$ the two moduli are 75 and 45. The signed representatives differ by a multiple of 15. Their difference has magnitude at most two, so they agree. Between 1 and 225 the only odd numbers congruent to $0,1,-1$ modulo 225 are 1 and 225. These give cutoffs 0 and 112.

With just one projection, each interior survivor has **the same whole function** $F_N$ as one of

$$
  k_t=\lfloor t(N/p)/2\rfloor,\qquad 1\le t<p.
$$

For even $t$ a possible extra endpoint at $t(N/p)/2$ has zero contribution since it is a nonunit. At $N=45$ the only grid positions are 7 and 15. The same argument gives just two candidates at $5\cdot3^{1000}$.

## A full row cancels for every multiplier

![Four unrestricted sums at 15 leave zero after both filters.](grid-lean.svg)

The complete prefix has sum zero **before** pairing the multipliers, for every odd $N$ with two distinct prime factors. This includes zero and nonunit multipliers. Here is a direct proof, now formalized.

First omit the coprimality filter. Write $D(n)=n/\gcd(n,a)$ for a fixed multiplier $a$. This local abbreviation is separate from the inverse correction. The unrestricted sum through $\lfloor n/2\rfloor$ at odd $n$ equals
$$
             f(n)=\left\lfloor\frac{D(n)+1}{4}\right\rfloor\bmod2 .
$$
Indeed divide the multiplier and modulus by their odd gcd. Complete periods cancel and the remaining half-period gives one representative from each opposite pair, permuted by the reduced multiplier. Among $1,\ldots,(D(n)-1)/2$ exactly $\lfloor(D(n)+1)/4\rfloor$ entries are odd. See [GridFullSum](GridFullSum.lean).

Deleting multiples of a prime $p\mid n$ adds the unrestricted sum at $n/p$ in characteristic two. The same rule holds with other prime filters already active, because scaling by $p$ preserves them. For two distinct primes $p,r\mid n$ we have
$$
            D(n)D(n/(pr))=D(n/p)D(n/r).
$$
For example, this follows prime by prime since removing $p$ has no effect at $r$ and conversely. The function on odd integers $x\mapsto\lfloor(x+1)/4\rfloor\bmod2$ takes products to sums by the four odd classes modulo eight. Thus
$$
              f(n)+f(n/p)+f(n/r)+f(n/(pr))=0.
$$
[GridFactor](GridFactor.lean) proves this identity. [GridEndpoint](GridEndpoint.lean) groups the filters into these cancelling sets of four and gives the unconditional result as `fullZero`. The theorem `exclusionMixed` feeds this result directly into the correction exclusion theorem.


## Exact scope

| Lean files | What they establish |
|---|---|
| [GridProjection](GridProjection.lean), [GridRows](GridRows.lean) | Scaling, cancellation, the actual filtered prefix as a finite-set row, and projection of paired comparisons. |
| [GridStride](GridStride.lean) | `projectDirect` for any proper divisor with the same prime support. |
| [GridLift](GridLift.lean) | `twoPrimes` and `gridReduction` for both targets from the stated lower-level $H$ hypotheses. |
| [GridInduction](GridInduction.lean) | `allExponents` proves $H$ by strong induction through all divisors retaining the support, given the squarefree base and one-repeated-prime grid tests for the zero target. |
| [GridConclusion](GridConclusion.lean) | `gridByComparisons` reduces each grid exclusion to a single mismatched pair. `zeroTarget` specializes the induction to $N$. `arithmeticExclusion` rules out the correction at a conductor with a repeated prime under the additional hypotheses below. |

For the mixed-conductor version `exclusionMixed` the full-cutoff identity is now proved. One still needs the nonzero paired correction and a top-level correction grid test when exactly one prime repeats. No hypothesis of correction exclusion at the squarefree base is needed in that theorem. This matters for the exceptional base 15.

These formal implications have **no numerical bound**. Lean has not checked the finite C++ search, the reduction of its tests to periods in the exponent, the nonzero-correction input, or the implication from a missing Lucas witness. In particular the bound 15,001 in the paper remains a separate computer-assisted claim.

## Replay

Keep the files beside the [spacing package](spacing-lean.md) and run

```sh
bash verify_grid.sh
```

The script uses the Lean project in `../../lean` or the path in `LUCAS_LEAN_DIR`. With Lean and compiled mathlib already on the paths, set `LUCAS_PREBUILT=1`. It recompiles the required spacing modules and all grid modules in a temporary directory with warnings treated as errors. [GridChecks.lean](GridChecks.lean) prints axiom dependencies for 46 grid declarations. The script also compiles [GridCancellation](GridCancellation.lean), which reports three further axiom checks for the [separate cancellation lemma](cancellation.md). The replay on Lean 4.24.0 used only `propext`, `Classical.choice` and `Quot.sound`.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the formalization, verification and exposition.
