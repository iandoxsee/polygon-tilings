# From Lucas terms to consecutive cutoffs

**Later update.** [The exact square criterion](square-criterion.md) now proves the full return-prime reduction in Lean, including exclusion of both previously retained orders, for $4\mid Q$ and $n>3$ under the real-root and coprimality assumptions. [The lattice argument](lattice-digit.md) gives a second route to the trace test. The [combined build](verify_lattice.sh) includes both. The construction of the cyclotomic lattices and coordinates remains open in Lean.

**Research draft. The Lean proof is incomplete.** The [paper argument](split-four.md) starts with coprime nonzero integers $P,Q$, positive discriminant $\Delta=P^2-4Q$, and $v_2(Q)=2$ or $3$. At index $n$ a witness is a prime outside $\Delta$ that divides $U_n$ to odd order and divides no earlier positive term. Here $U_0=0$, $U_1=1$, $U_{j+2}=PU_{j+1}-QU_j$.

![The missing implication is from even valuations outside the index to the trace equations.](cutoff-lean.svg)

## What is actually proved in Lean?

Start with [SplitFamilies.conditional](SplitFamilies.lean). It uses the actual integer recurrence and quantifies over all indices. It takes a hypothesis named **Transfer**. No theorem here supplies it from the coefficient conditions. Proving it would finish the four positive families in that file. In particular the axiom reports do not discharge this hypothesis. The two solid parts can be checked independently.

* **At the start**, [SplitLucas.outside](SplitLucas.lean) proves from a failed witness that the signed final factor is odd and has even valuations away from $n$. The proof includes negative $P$. The witness formulation asks that the prime divide $U_j$ exactly at multiples of $n$.
* **At the end**, [SplitFamilies.incompatible](SplitFamilies.lean) proves that the individual trace equations cannot hold above the stated thresholds. It takes neither a Lucas hypothesis nor a reciprocity law. For odd part $N>1$ the input is the common value of the explicit sums from (5) after coefficient extraction. For $N=1$ it is the alternate equation (9). The theorem handles arbitrary powers of two.
* **For general $D_0$**, [SplitLucas.excludes](SplitLucas.lean) proves incompatibility of the collected odd trace and the power-of-two test beyond the explicit bound below. [SplitCutoff](SplitCutoff.lean) combines the estimates. The transfer for arbitrary $D_0$ is also open in Lean.

### What remains inside Transfer

[GlobalSplit](GlobalSplit.lean) proves evenness of valuations of the ratios under the indicated local alternatives. It proves the global sum comparison from explicit reciprocity and projection laws in a quadratic extension. [LocalSplit](LocalSplit.lean) proves the Steinberg calculation, descent of monomials, and the middle-coefficient formula under explicit local symbol laws. These lemmas have **not** been instantiated and linked into the final declaration.

To close the implication one must still provide the following.

1. Realize the cyclotomic fields and the two halves in §2. Prove the valuation profiles from the Lucas factor, including the return argument of §1 and the ramified index primes of orders one and two.
2. Construct the pairings and their compatibility for these fields, or replace them with a proved reciprocity comparison. The assumptions include the global product formula, compatibility with norms, and the local unramified bit.
3. Identify the actual reductions of the coefficients in the dyadic tower, extract the two geometric fractions, and prove that summing their residue traces enumerates the primitive roots exactly once. Include the alternate test for pure powers of two. This must produce the stated equations in a common characteristic-two field, for example an algebraic closure of the binary field.

These are substantial number-theoretic obligations. An independent review of the manuscript addresses a different question from filling them in Lean.

## Why the size bound improved

Keep the paper notation $n=2^a N$, $N$ odd, $J=\{p:p^2\mid N\}$, $D=D_0/\gcd(D_0,N)$. The four cases of §4 all reduce to one rational function. Write $u=(1+X)^{-1}$. The pair of terms in each row is $(u+u^r)^{2^k}$ with $r=2$ or 4. Replacing $X/(1+X)$ by $u$ changes both summands by one, which cancels. The cube sum from the Fourier filter is zero. Frobenius is additive and injective, so remove the outer power **before** clearing denominators. When $r=2$, add the square of the resulting equation to itself. Either way, the summand is now

$$
               u+u^2+u^4+u^8 .
$$

At denominator $v=1+(cX)^d$ this has numerator $v^7+v^6+v^4+1$ over $v^8$. The numerator equals one where $v=0$. [PoleOffset](PoleOffset.lean) isolates a single vanishing denominator at a primitive $D$th root and excludes all poles at the inputs. [PoleCount](PoleCount.lean) and [SplitDegree](SplitDegree.lean) give the sharper version of (7),

$$
 \varphi(N)\le 8\cdot 2^{|J|}\sigma(D).
$$

[OddSize](OddSize.lean) proves $N 4^{|J|}\le\varphi(N)^2$. [LargeTwo](LargeTwo.lean) uses a geometric sum to isolate one frequency and bound the power of two. Combining $2^a<4ND_0$ for $N>1$ with $2^a<36D_0$ for $N=1$ gives a necessary condition for failure above 12,

$$
       n<4D_0(8\sigma(D_0))^4.
$$

The earlier displayed threshold was $12D_0(16\sigma(D_0))^4$, 48 times larger. Both are deliberately loose. The [asymptotic estimate](runs.md) is stronger for large $D_0$ but has an unspecified constant.

## How the finite calculation is checked

[LiftRows](LiftRows.lean) adds the allowed lifts. [OddRaw](OddRaw.lean) reindexes the primitive roots. [LiftProduct](LiftProduct.lean), [LiftDescent](LiftDescent.lean) and [RawDescent](RawDescent.lean) convert the full-level equation to the input of [FourierFilter](FourierFilter.lean). This removes the need for a separate lower-level assumption.

For $D_0=1,3$ the odd part is bounded by 64 and 1024 respectively. [OddPowerSum](OddPowerSum.lean) proves the Ramanujan parity identity from [Ramanujan](Ramanujan.lean). [FiniteOdd](FiniteOdd.lean) checks separating inputs for **all 538** pairs with $7\le N$ odd in those ranges. The supplied integers select witnesses. Lean recomputes the interval counts in the kernel. [FiniteTwo](FiniteTwo.lean) deals directly with $N=1,3,5$, and [SplitUniform](SplitUniform.lean) combines these checks. No bound on the number or sizes of prime factors of the original index is an assumption.

## Additional families from the same test

Let $q_* = Q/4$ when $Q>0$ and $q_* = Q\Delta/4$ when $Q<0$. Since $\Delta\equiv1\bmod4$, this replacement in the negative case preserves the dyadic test for $q=Q/4$. It also gives exactly the odd squarefree part of $c^2$ in §2. Multiplication by an odd square leaves every test unchanged. Thus a single computation handles each column below with **arbitrary odd $u$**. Both signs in the final column have identical two-monomial tests.

The table gives the first index of an uninterrupted tail **certified by the paper argument and finite calculation**, with no claim of optimality. The first two rows have the Lean trace verification above. The remaining rows rely on computation for the final finite exclusions.

| $D_0$ | $q_*=D_0u^2$ | $q_*=-D_0u^2$ | $q_*=\pm2D_0u^2$ |
|---:|---:|---:|---:|
| 1 | 13 | 13 | 25 |
| 3 | 13 | 13 | 25 |
| 5 | 25 | 25 | 49 |
| 7 | 31 | 25 | 49 |
| 11 | 61 | 61 | 121 |
| 13 | 25 | 35 | 49 |
| 15 | 25 | 25 | 49 |

For example, $Q=28u^2$ has $D_0=7$. Of 400 candidate indices above 12, the calculation leaves only 16, 24 and 30 unresolved. For $Q=4u^2$ an [earlier paper argument](lehmer-even.md) already gives the stronger threshold 5. For negative $Q$ the condition involves $P$ too. For instance $P=3,Q=-4$ has $\Delta=25$ and $q_*=-25$, in the first row.

Run the checks from this directory.

~~~sh
python3 audit_runs.py --extended --cross-check
bash verify_cutoff_proof.sh
~~~

The [Python checker](audit_runs.py) uses independent polynomial and Ramanujan implementations of the same trace. The [Lean rebuild](verify_cutoff_proof.sh) uses the pinned project toolchain. See the [Lean transcript](cutoff-proof-lean.txt) and [finite results](cutoff-tables.txt). The Python counts are separate from the kernel computations.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof, formalization and checks. Independent mathematical review is pending.
