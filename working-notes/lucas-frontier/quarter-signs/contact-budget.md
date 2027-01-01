# What the contact proof verifies

The [full reduction](granville-proof.md) works directly with real weights in [RealContact.lean](RealContact.lean). It bypasses the optional integer certificate described below.

This Lean Std argument concerns existence of one primitive prime of exponent **exactly one** at every sufficiently large index, uniformly in the coefficients. It needs one primitive root of unity for each chosen split. The stronger asymptotic for the product of all such primes would also require summing over roots and checking the reverse descent.

## Local input

In [LucasContact.lean](LucasContact.lean), a place is represented by a commutative domain with a nonzero prime element $\pi$ such that $(\pi)\cap\mathbb Z=(\ell)$. One can take the local ring at the place. No global principality assumption is involved. [LocalInput.lean](LocalInput.lean) builds the data for a simple row directly from $\pi\mid1-x$, $\pi^2\nmid1-x$, $g^k=\zeta x$, the ordinary root identities, good-prime exclusions and primitivity of $\zeta$. The reduced order is constructed by least positive exponent and Euclidean division.

For the local calculation use
$$
 X^m-Y^m=(X-Y)t,\qquad Yt=mY^m+(X-Y)u.
$$
If $X\equiv Y\pmod\pi$, $Y^m=1$ and $\ell\nmid m$, then $\pi\nmid t$. This gives injectivity on $m$th roots and preserves simplicity from $g^k-\zeta$ to $g^{km}-1$. The proof derives the Binet identity from the actual integer recurrence. In the direction needed here, **ramification is irrelevant**. If $\ell^2\mid U_{km}$ then $\pi^2\mid U_{km}$ already. More precise valuation equalities in the reverse direction require extra information.

[ContactSieve.lean](ContactSieve.lean) constructs a positive inverse $ps=1+mt$ for each missing prime $p$, including $m=1$. At a contact of reduced order $d\mid(k/p)m$, the place divides the single factor $g^{k/p}-\zeta^s$. The same $s$ works at every such place for this $p$.

## From heights to an integer certificate

[ContactBudget.lean](ContactBudget.lean) exposes the outstanding input as `LucasContact.Supply`. Let $C$ be a nonnegative integer majorizing the field constant for $\varepsilon=u=1/8$ at relative degree one. For a split from [IndexSplit.lean](IndexSplit.lean) with $t=2$, select one primitive $m$th root. Let $R,M$ be the good-contact weight and its multiplicity-weighted version, and let $W_{p,s}$ denote the weight of good simple contacts where $g^{k/p}-\zeta^s$ also vanishes modulo the place. Write $E=\lceil\sqrt{k}\rceil$. The required real estimates before rounding are
$$
 8kh\le9(R+34Eh)+400CEh,\qquad M\le kh+2h,\qquad
 W_{p,s}\le (k/p)h+2h.
$$
They follow on paper from the field and bad-place estimates, the height inequality and the product formula. For example, $W_{p,s}$ is bounded by the height of $1-g^{k/p}/\zeta^s$. Only $p\in L$ and an inverse $s$ are needed.

For a concrete rounding rule choose an integer scale $D$ with $Dh\ge1$ and $Dh\ge k+\#\text{rows}$. Set $H=\lceil Dh\rceil$ and round **each weight down** after multiplying it by $D$. The two upper bounds only improve. In the radical lower bound the extra loss is at most $8k+9\#\text{rows}\le9EH$. Hence the formal integer bounds with $35,420,3$ in place of $34,400,2$ suffice. The scale can depend on the pair and split. This rounding observation is a paper argument.

Under failure, every simple row must be covered by at least one missing prime. Lean proves the weighted union bound using the prescribed exponent separately for each prime and the inequality $2\sum_{p\in L}k/p\le k$. Combining with $2R\le M+T$ gives the integer obstruction $5kH\le1800(C+1)EH$. The split bounds contradict this for $n>4(720(C+1))^6$.

Theorems `uniformSimple` and `uniform` quantify over any admissibility predicate and assume a single uniform $C$ supplying those certificates. The first concludes multiplicity one. The second returns the repository's `LayerPrimitive.HasWitness`. Neither verifies the bridge from the number-field theorem to `Supply`, gives a numerical value of $C$, or proves the cutoff 30.

## Reproduction

With Lean 4.24.0 in PATH and the sources in one directory, use

```sh
export LEAN_PATH=.
for name in LayerPrimitive CyclotomicOrderSieve IndexSplit LucasContact LocalInput ContactSieve ContactBudget
do
  lean -o "$name.olean" "$name.lean" || exit 1
done
```
