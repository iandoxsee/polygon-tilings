# How the two-prime proofs fit together

**Proof drafts for independent review.** Let $P,Q$ be nonzero coprime integers with $Q\equiv2\bmod4$. Put $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. A witness is a prime $\ell$ outside $P^2-4Q$ first dividing $U$ at the specified positive index and occurring there with odd valuation.

Let $5\le p<q$ be odd primes dividing the **index**. The following tests each give a witness for every
$$
                  n=2^c p^a q^b,\qquad a,b\ge1,\quad c\ge0.
$$
Both real and complex roots are included. Granville's [Theorem 3](https://arxiv.org/abs/1212.6306) gives the real case. Our claims about complex roots depend on the linked arguments.

For the test at $v$, let $r$ be the other prime modulo $v$. Any one of the following suffices.

* Some power of two is $-1$ modulo the odd part of $v-1$ (allow modulus one).
* For $v>65536$ the [signature period](sparse-steps.md#2-the-period-from-a-single-prime) satisfies $(v-1)/t_v\ge6$, or the ratio is four and $r^2\ne-1\bmod v$. See [six symmetries](six-symmetries.md).
* At the smaller prime only, $p\le104976$ in the absence of an odd old valuation. The [all-directions check](six-symmetries.md#5-removing-the-test-at-small-primes-for-every-direction) leaves $p=29$, $q\equiv\pm12\bmod29$ in the projection. The [one-step calculation](divisors.md#3-the-exceptional-smaller-prime-29) removes this exception.

| Sufficient range | Prime needing a test | Argument |
|---|---|---|
| $q\le104976$ | Neither | [Finite range](sampled-quarter.md) |
| All $q>p$ | $q$ | [Earlier proof](full-quarter.md) |
| $q<3p$, every residue | $p$ | [Comparable](comparable.md) and [the two neighbours](twice-neighbors.md) |
| $q\not\equiv\pm1\bmod p$ and either $q<p^2$ or $150(\lfloor q/p^2\rfloor+1)<p$ | $p$ | Explicit proof below |
| $q\not\equiv\pm1\bmod p$, $q\le p^C$ for fixed $C>1$, $p$ sufficiently large depending on $C$ | $p$ | [Reciprocal phases](power-gap.md) |
| $q=4p\pm1$ | $p$ | [Twenty-seven multipliers](fourfold.md) |
| $p\ge20000$ and $q\not\equiv\pm1\bmod p$, arbitrary $q>p$ | $p$ | [Common remainders](unbounded.md) |

Consequently **no prime needs a test** if $p\le104976$ in the third, fourth, sixth or seventh row. These are sufficient conditions. Other proofs can overlap these ranges. The fifth row and its [strengthening to a growing exponent](smooth.md) have **no numerical starting point** here. Choosing $C$ after seeing a pair does not remove that limitation.

![Two slopes and the number of positions in each line.](clipped.svg)

### Six residue classes left by the combined test

For **each** of the 7,760 primes $20000<p\le104976$ the witness conclusion above now follows for every larger prime $q$ satisfying
$$
         q\not\equiv\pm1\pmod{8p},\qquad q\not\equiv\pm1\pmod{12p}.
$$
There is no upper bound on $q$ and no signature test at either prime. For $p>104976$ the same combined statement holds if $(p-1)/t_p\ge6$, or if the ratio is four and $q^2\not\equiv-1\bmod p$.

Indeed if $q\not\equiv\pm1\bmod p$, use the last row above. Otherwise write $q=kp+e$, with $k$ even and $e=\pm1$. The restrictions give $8\nmid k$ and $12\nmid k$.

* For $3\nmid k$ use [three crossings](aligned-neighbors.md).
* For $3\mid k$ we have $k\equiv2\bmod4$. Use [four and eight crossings](quarter-neighbors.md) with the [six-offset calculation](quarter-sieve.md).

The new cases share a [boundary argument](boundary-rotation.md) and require just $(p-1)/t_p\ge4$ beyond the finite range. For example $p=20011$, $q=120067=6p+1$ passes the second test. By contrast $240131=12p-1$ is outside the combined criterion at this $p$.

![How the odd positions pair at eight crossings.](quarter-neighbors.svg)

Among $8(p-1)$ invertible residue classes modulo $24p$, the criterion omits exactly six. For each sign, the possibilities $k=0,8,16\bmod24$ give two classes after excluding the multiple of three, and $k=12\bmod24$ gives one more. These are limitations of this criterion. Other arguments may still apply at those primes.

Without the test at either prime, the [endpoint grid argument](one-step.md) also bounds both ends of the possible cutoff range for $q\not\equiv\pm1\bmod p$. For complex roots with even $P$ or $4\mid Q$, see the separate [lifting theorem](zero-lifts.md) with a size condition and different signature hypotheses.

### Two further criteria

* In the fifth row one may replace the fixed exponent by $C(p)=10^{-4}\log\log p$ for all sufficiently large $p$. The [proof](smooth.md) uses short progressions in which inversion is polynomial and a comparison of several overlapping lines.
* For $q=2p\pm1$ or $4p\pm1$, the [short-orbit test](short-orbit.md) also suffices at $p$. In each case the old valuation is even if a witness is absent, as shown in the corresponding proof. Thus the equal-step identity at $p$ follows from orbit sums, and the respective tests at $q$ are unchanged.

## The explicit bound

Assume the test at $p$ and $q\not\equiv\pm1\bmod p$. If the witness is absent, [the reduction](comparable.md#1-two-consequences-of-a-missing-witness) forces an interval with even overlap with every multiplicative translate on the units up to sign modulo $pq$. The two terminal cutoffs have already been [excluded](comparable.md#2-three-multipliers). The two remaining possibilities have the common form
$$
 0<x<K,\quad p\nmid x,\quad K=eLp<q,\quad L\ge1.
$$
Here $K$ denotes the **open** bound of the short list, not the original cutoff. For $e=1$ use all such $x$. For $e=2$ use just the odd $x$, after complementing and doubling. These lists still have even overlap with every translate. The strict inequality for $e=1$ follows because $Lp\le q$ and $p\nmid q$.

* The [single-line proof](single-block.md) forces $L\ge p$ for $e=1$ and $2L\ge p$ for $e=2$. Thus $K\ge p^2$. Its two calculations use only the stated bounds on $L$ to derive a contradiction.
* The [two-slope proof](clipped.md) forces $p\le150(\lfloor q/K\rfloor+1)$. Thus $p\le150(\lfloor q/p^2\rfloor+1)$.

This proves the fourth row. The useful point is that one test eliminates short lists while the other eliminates long ones. In particular $q<p^3/300$ suffices when $p>300$ and $q\not\equiv\pm1\bmod p$ under the test at $p$.

For example take $p=105269$ and $q=5832724941037$. The odd part of $p-1$ is 26317 and $2^{34}\equiv-1$ modulo 26317. The larger prime has $7\mid q-1$, where two has order three, so it fails the inversion test. Yet $\lfloor q/p^2\rfloor=526$ and $150\cdot527=79050<p$. This uses no computation of the signature period at $q$. The [script](audit_clipped.py) checks the example, including primality by trial division.

## Verification and remaining questions

[LineOverlap.lean](LineOverlap.lean) checks the algebra that confines signed hits to one line after orientation, and combines the two inequalities as hypotheses. [SingleOverlap.lean](SingleOverlap.lean) checks the three special multiplier calculations, and [NoWrap.lean](NoWrap.lean) checks the list identity used by the asymptotic proof. In the [Lean project](../../lean/) run

~~~sh
lake build FirstPrimes.QuarterObstruction
lake env lean ../lucas-frontier/sieve/LineOverlap.lean
lake env lean ../lucas-frontier/sieve/SingleOverlap.lean
lake env lean ../lucas-frontier/sieve/NoWrap.lean
~~~

A [further restriction](full-strip.md) for $q\not\equiv\pm1\bmod p$ shows that every surviving list has $\lfloor q/K\rfloor>p^{2-\epsilon}$ for sufficiently large $p$, with no upper bound on $q$.

The [common remainder proof](unbounded.md) removes the growth condition altogether in the seventh row. Even if both prime tests are dropped, it rules out the two extreme blocks of the folded cutoff under that row's size and residue assumptions.

The prime signature tests, arithmetic reductions and the new analytic and combinatorial theorems have no end-to-end Lean proof. Some remaining issues are the two residue classes for larger $q$, unrestricted $q$ for smaller fixed $p$, and removing the smaller-prime test when the larger one is unavailable. The [quarter argument](rational-centers.md) addresses some interior cutoffs without either test. Nothing here extends the stated conclusions to arbitrary coefficients. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proofs, formalization and verification. No priority claim is made.
