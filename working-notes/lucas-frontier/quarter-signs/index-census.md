# Which indices can still be exceptions?

[Download the offline map](index-map.html) · [All 970 rows](index-census.csv) · [Counts](index-census.txt) · [Inventory code](index-census.py) · [Two-step theorem](two-step.md)

**Paper coverage, including computer-assisted proofs subject to review.** For coprime nonzero integers $P,Q$, take $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$ with distinct characteristic roots of nontorsion ratio. The desired witness is an odd prime outside $P^2-4Q$ that first divides at $n$ and occurs there with odd multiplicity. The census counts arguments for every such pair with no height restriction. It does not require multiplicity one.

| Indices from 31 through 1,000 | Covered by drafts | Total |
|---|---:|---:|
| Even | 485 | 485 |
| Odd prime | 158 | 158 |
| Odd composite | 327 | 327 |
| **All** | **970** | **970** |

The initial continuous stretch is **31 through 1,000**. The first even stretch runs from **32 through 2,000** in steps of two. The first index outside this inventory is $1001=7\cdot11\cdot13$. This inventory does not establish a counterexample there.

The [paired calculation](paired-core.md) recovers **679 and 903**, the last two gaps in this range. Both still fail the older [subgroup test](inertia-stops.txt). See [what changes when adding a prime](ray-criterion.md) for the general arithmetic result and limitations.

## What was counted

Let $m$ be the product of the distinct odd primes dividing $n$. The [sampling step](PowerDescent.lean) uses the base $m$ or $2m$ with the same set of prime factors as $n$, using separate small bases as needed. A proof for one odd support gives infinitely many indices with that **exact** odd support. For example $709$, $2\cdot709$ and $2^{50}709^{20}$ are covered by one argument. Adding an unrelated prime requires a further proof.

1. Through 678 we take the [small bases and tables](../sieve/twelve.md), [bookkeeping](../sieve/count_bases.py), [extension through 606](../sieve/matched.md) and [extension through 678](twist-exclusion.md) as inputs.
2. From 679 through 1,000 there are 129 odd squarefree supports. Exactly 105 pass all nine checks in both implementations of the [prime](../sieve/half.md) or [composite](../sieve/composite-halves.md) argument. See the [earlier scan](quartet-scan.txt) and [new scan](quartet-1000.txt).
3. Of the 24 stops, the [cubic norm argument](cubic-transfer.md) recovers 709 and 853. The projected calculation below recovers 937. The [degree-five and degree-seven comparison](period-bridge.md) with the [second differential](genus-anchor.md) recovers 827 and 941. These five recoveries require arithmetic beyond the [two-step sign theorem](two-step.md).
4. For nine further stops, new choices of odd subgroups work in the [existing two-orbit proof](composite-orbit.md). For eight more, [descent through the 2-part](inertia-reduction.md) supplies the missing starting comparisons. The [primary](inertia-orbits.txt) and [independent](audit-inertia.txt) local computations cover all 17.
5. For 679 and 903, [real pairs and shared valuations](paired-core.md) replace the separate full rank tests. See [primary](paired-core.txt) and [independent](audit-paired-core.txt) local calculations.
6. Beyond 1,000 the inventory includes selected further supports from [recursive norms](recursive-norm.md), [relative norms](relative-norm.md), [sign graphs](sign-graph.md) and [composite pairs](composite-pairs.md). The resulting 414 supports give at least 3,606 indices through 10,000 and 89,666 through a billion. This is a lower bound on draft coverage, with no extrapolation to the density of all valid indices. The [separate effective tail](effective-granville.md) is outside the census.

## The extra calculation at 937

Use [orbit descent §§2–3](orbit-descent.md) at $937$ and $2\cdot937$. In $G=(\mathbb Z/937)^\times/\{\pm1\}$ of order 468, doubling generates $D$ of order 117. Take $J=\langle8\rangle$ of order 39 and its subgroup $H$ of order three. The two distinct orbits $H,8H$ lie in $J$. For $Q\equiv2\bmod4$ use the separate [positive](trace-screen.md#a-uniform-check-in-the-real-root-case) and [negative](../sieve/squarefree-complete.md) discriminant arguments.

In the other coefficient rows, the projected circular unit digits have ranks $468-12=456$ on $e_J$ and $468-156=312$ on $e_H$. The normalized ratios have trivial $J$-norm by permutation and digit zero, hence are squares by the first projected test. The second supplies the global division step for the genus-two curve. Here $r=[G:D]=4$ and $b=[G:HD]=4$, so the required branch reversal rank is $2r-b-1=3$.

The [driver](orbit-937.py) applies both the [closed formulas](closed-orbit.md) and the [interpolation calculation](orbit-descent.py). The [log](orbit-937.txt) gives rank three and nonzero deep obstructions at infinity and both odd and both even centers. The shallow obstructions are nonzero wherever required. The interpolation computation checks all 16 local choices in the applicable rows and the two projected ranks by assertions. The earlier descent and sampling arguments therefore give every $2^a937^b$ with $a\ge0,b\ge1$ on paper.

## Why the two prime cases required another argument

A [second digit calculation](audit-prime-gaps.py) checks the ranks at 937 and diagnoses 827 and 941. It uses the projected sine quotient of [the closed calculation](closed-orbit.md). In the binary cyclotomic algebra,
$$
 (1+z)^{-1}=z+z^3+\cdots+z^{p-2}
$$
for a primitive $p$th root $z$, by multiplication. Project this vector by $e_H$ for the odd subgroup of order $h$ and take the rank of its conjugates. The [output](audit-prime-gaps.txt) gives $p,h$ and the shortfall from $d-d/h$. The ranks agree with a separate calculation using differences of real traces.

| $p$ | Smaller $h$ | Shortfall | Larger $h$ | Shortfall |
|---:|---:|---:|---:|---:|
|827|7|6|59|0|
|941|5|8|47|0|
|937|3|0|39|0|

At 937 the order-three subgroup is inside the order-39 group. At 827 and 941 the two subgroups in each row are incomparable. Full projected rank for the larger one gives comparison within each orbit, leaving comparison **between** orbits open. For the larger choices the fixed fields have degrees seven and ten respectively. The [new argument](period-bridge.md) works in degree seven for 827 and takes one more norm to degree five for 941.

## Reproduction and limitations

Run from this directory with the sibling sieve directory, Python 3.10 or later, the dependencies of the cited scripts, and assertions enabled. To regenerate the input logs use [quartet-scan.py](quartet-scan.py), [quartet-1000.py](quartet-1000.py), the [cubic checks](cubic-transfer.md) [orbit-937.py](orbit-937.py) the [prime certificate checks](period-bridge.md#reproduction) the [composite checks](inertia-reduction.md#reproduction) and the [paired checks](paired-core.md#3-verification-and-limits). To rebuild the census from the stored logs run

~~~sh
python3 index-census.py
python3 index-map.py
~~~

The inventory checks exact scan coverage, compares both outputs and independently enumerates the sampled indices through 10,000. It takes the other cited results as inputs. The two implementations share mathematical reductions. Their agreement cannot check those reductions. The number field and geometric arguments and the census are outside the Lean kernel. The [Lean results](TwoStep.lean) for the new sign argument prove conditional implications.
