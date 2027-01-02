# A shorter conditional route above 30

**Status.** No counterexample emerged. [Link42.conditional42](Link42.lean) is a kernel-checked **implication** for the actual integer Lucas recurrence. It has four external premises. It is not an unconditional Lean proof of the threshold 30. The unconditional formal cutoff remains [scale39](scale39.md). The definition of a witness and the pair hypotheses are those in [Profile41](profile41.md).

## What changed on review

* [Spectral audit](spectral42.md). The reflected contribution in (1) is $\epsilon D_+(b)/2$. The draft displayed a weaker upper bound without the half but used the half in the computation. We corrected the display and give a direct argument from Theorem 10.2, which avoids applying a common-metric theorem to different metrics. Rational recalculation gives a nonreal coefficient above 0.119274 and a real constant below 5.452384 before the extra label fee. The preprints and the local field arguments are paper inputs.
* [Unit audit](units42.md). Direct membership in the image of the units reproduces the six pairs in all 30 charts. Reversing a difference in the reciprocal chart changes an intermediate digit. The change vanishes under projection. At conductor 1785 one nontrivial invariant positive unramified class really survives before testing splitting. Removing the auxiliary condition would leave a gap. The new calculation shares the half formulas with the first one.
* [Earlier indices](upstream42.md). The same comparisons handle 447 of 589 squarefree indices from 31 through 1000, with a separate low-height calculation. This reduces the residual geometric work there and at eight extra even indices to 178 assignments. The audit checks the partition, the computations for 75 quartet conductors and five two-orbit conductors, and the cubic numerical certificate at 183. Sixteen small-base assignments and the structural geometric arguments still depend on paper proofs.
* The argument below dispenses with the previous 1,500,000 cutoff, the intervening scan and the archimedean angle estimates. It retains the old-prime bound and the inherited support calculation. It does not assume that the previous 840-row inventory was exhaustive.

## Two inequalities suffice for the new range

Suppose that a witness is absent. By [minimal descent](MinimalIndices.lean) it suffices above 1000 to consider squarefree $n$. Write its primes in strictly increasing order. The root height $h=\log\max(|\alpha|,|\beta|)$ is at least $1/3$. Indeed $|Q|\ge2$ gives $h\ge\log(2)/2$. For $|Q|=1$ the smallest possible admissible house is at least the golden ratio, by the quadratic formula and exclusion of degeneracies.

Split the list after a prefix of product $m$. The remaining $j$ primes have product $k\ge30$. Put $f=\varphi(m)$, $C=\varphi(k)$, $S=\sum_{q\mid k}1/q$ over primes, $b=kS$, $M_d=\log(m/\gcd(m,d))$, and $\Delta=1.5$ for $m=1$ or $1$ otherwise. Write $r$ for the full length and $W=2^{r-1}$. The [two comparisons](spectral42.md), using [the inherited support bound](parity40.md) and [the old-prime bound](arch40.md), would force, respectively,

$$
 h(0.119 k-\Delta-b/2-11/k) \le 8+M_6+j\log(2)/2
$$

for nonreal roots and

$$
 h f(C-0.6761 k-10.15)\le 10.15 f(5.5+M_{30})+B+\log n
$$

for real roots. In particular there is a fee for labels with factors outside 30. The safe loss $B=W\log n$ always works. At exact prime lists one can take $W\log p_0$ for odd $n$ and $W\max(\log2,(\log p_1)/4)$ for even $n$, with $p_0$ the least prime and $p_1$ the least odd prime. This includes the conductor change for a negative real ratio. The two comparisons may use different cuts.

### Ten or more primes

Take $j=\lceil r/4\rceil$ and $i=r-j$. Then $i\ge7$, $j\ge3$, $i\le3j$ and $r-1\le2i-3$. The zero-based list $2,3,5,7,11,13,17,19,23,25,\ldots$ includes every prime. Its element $w_i$ satisfies $25j\le4w_i$ by [split_many](Bounds42.lean). Thus $S\le0.16$, $C\ge(1-S)k$ by the product inequality and $k\ge19\cdot23\cdot25>10000$. Further,

* $f\ge2\cdot4^{i-2}\ge W$ by the first two factors and the lower bound 5 thereafter.
* Sorting gives $\log m\le (i/j)\log k\le 3\log k$ and $j\le\log k$.
* $(B+\log n)/f\le 2\log n\le 8\log k$.

With $M=\log m$, enlarging the right sides accordingly, dividing the real estimate by $f$ and weakening $\Delta$ to 1.5 gives exactly the alternatives in `ManyDebt`. Both are impossible by [large_cut](Bounds42.lean). It suffices to bound $\log k\le8.8+k/16384$ by the tangent line at $2^{14}$. There is no upper limit on the number of prime factors here.

### Up to nine primes

At a node fix an initial segment. Bound the remaining entries below by the next available entries of the list $w$. At this comparison list evaluate both tests using only cuts inside the fixed part. For the entries $x$ in that list use products of $x-1$ even if an entry is composite. No arithmetic property of the composite integer is assumed.

When the remaining entries increase coordinatewise, $k$ and $n$ grow by the same factor $u\ge1$. The sum of reciprocals decreases and the product of $1-1/x$ increases. Hence the true $b'$ is at most $ub$ and the true $C'$ at least $uC$. The fixed factors and the lengths stay unchanged. Thus failure implies the weaker comparison at $ub,uC$ in [Debt](Link42.lean). Every cut used has comparison product $n\ge k\ge30$, so $\log(nu)\le u\log n$. The two strict contradictions persist by [grow_d6 and grow_c30](Bounds42.lean). The comparison values $n,k$ in this paragraph refer to the lower list.

If both tests succeed at $h=1/3$, stop. Otherwise take the next entry or skip it. At a full list use the sharper real loss and $h=4$. All comparisons are strict and use upper bounds in tenths, with $7(\lfloor\log_2 x\rfloor+1)$ for $10\log x$ when $x>1$. [Tree42](Tree42.lean) checks the integer tree by kernel reduction. [Route42](Route42.lean) proves the take-or-skip recursion covers every ascending prime list of length at most nine. Exhausting the recursion fuel returns false, never a spurious success. The only extraneous product above 1000 surviving both final tests in the overcount is 1050, reached twice. Its factor 25 rules it out.

[Bounds42](Bounds42.lean) proves the log rounding, both integer-to-real implications and persistence. [Link42](Link42.lean) extracts the successful cut for the required sign and derives the contradiction. The remaining 20 are exactly the eight even inputs of [upstream42](upstream42.md) and the six pairs $N,2N$ for $N=1155,1365,1785,1995,2145,2415$ from [units42](units42.md). The route needs only inclusion in this list, not minimality of the list.

### The finite low-height premise

If neither the many-factor argument nor a successful whole branch applies, a real prime list must reach a terminal node. Indeed, follow the actual list in the recursion. A successful early stop would give precisely the forbidden branch. The [enumerator](tree42.py) generates all such leaves, including artificial ones, with exhaustion of its trial entries treated as an error. Discard composites and indices already handled. Keep the first successful sharp test at heights $1/3,1,2,3,4$. The minimum height covers the first group immediately. For the others [small42.csv](small42.csv) gives the following bounds.

| First passing height | Upper bound $A$ on the house below this height | Indices |
|---:|---:|---:|
| 1 | 3 | 780 |
| 2 | 8 | 131 |
| 3 | 21 | 31 |
| 4 | 55 | 6 |

If the actual height is at least the recorded threshold, take three times that threshold as $H$ in the Lean low-height premise. Otherwise change the sign of $P$ if needed, preserving term valuations. We have $0<P<2A$, $0<|Q|<A^2$ and $Q>PA-A^2$ since $(A-\alpha)(A-\beta)>0$. Coprimality, $D\ne0$ and $P^2\ne Q$ are necessary. The latter excludes a zero at index 3.

By [the valuation argument](parity40.md), failure forces $\prod_{d\mid n}U_d$ into a signed square class $1$ or $q$ up to sign. Indeed the squarefree Möbius quotient has this same class since each exponent is $1$ or $-1$. The possible old prime $q$ divides $n$ and satisfies $n/q\le q+1$, hence can only be the largest prime. A negative quadratic character at even one auxiliary prime rules out each proposed signed class. A zero character never suffices.

[small42.cpp](small42.cpp) uses recurrence periods and primes congruent to 1 modulo 4. [audit-small42.cpp](audit-small42.cpp) evaluates every divisor term by doubling without a period, testing the four signs and twists separately even when the twist is unnecessary. Both reject **1,661,300** index-pair combinations above 1000. This replaces 169,834,560 in the previous high-index box calculation. The 90,376,248 checks below 1001 in the alternative earlier audit are separate.

## Formal boundary

The four premises of [conditional42](Link42.lean) are as follows.

| Premise | What the caller still owes |
|---|---|
| old | Minimal indices through 1000 and the eight extra even entries, as in the earlier audit |
| pairs | Both parities of each of the six remaining odd bases |
| paper | For actual admissible coefficients at failure, the height lower bound and the necessary inequalities in Comparisons, including the arithmetic that supplies the products, growth ratios and large-factor parameters |
| low | On the remaining terminal lists a failure must already be at a height where a sharp test passes, via the finite calculation above |

The last two inputs must use the **same** height function on the integer coefficients. The theorem quantifies over it. The printed axiom list does not certify any of the premises. The spectral preprints, the application of their local comparisons, the earlier geometric descents, and the external finite certificates are still outside this formal result. A useful next independent target is to prove the low-height premise from checked modular certificates and the square-class identity. For the paper proof the highest-risk work is checking the relative local derivatives and the passage from global square classes to simultaneous local halves.

## Reproduction

Use Lean 4.34.1 with the project dependencies and MinimalIndices on LEAN_PATH. Use Python with SymPy and assertions enabled. The earlier census audit needs the sibling sieve directory.

~~~sh
set -e
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
for module in Profile41 Tree42 Route42 Bounds42 Link42
do
  lean -o "$out/$module.olean" "$module.lean"
  (cd "$out" && leanchecker -v "$module")
done
python3 tree42.py
g++ -std=c++17 -O3 small42.cpp -o "$out/small"
g++ -std=c++17 -O3 audit-small42.cpp -o "$out/doubling"
"$out/small"
"$out/doubling"
python3 audit-spectral42.py
python3 audit-units42.py
python3 audit-upstream42.py --low --quartets --orbits
~~~

See [selected replay output](audit42-checks.txt), [unit calculations](units42-checks.txt) and the individual audit notes for scope.
