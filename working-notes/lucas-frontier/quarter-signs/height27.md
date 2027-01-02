# A uniform Lucas cutoff within lower-order terms of the setup floor

[Proof in Lean](Height27.lean) · [Replay](height27-checks.txt) · [Earlier cutoff and exact setup constraint](price-review.md)

Write $s=\lceil e^{4000}\rceil$, $b=2^{\lceil s^{300}/\log 2\rceil}$ and $B=1000b^{10000}$. For **every admissible pair** the stronger primitive prime rule with multiplicity exactly one holds when
$$
   \log n \ge B+2b^{7000}.
$$
Thus a uniform odd-multiplicity cutoff is $N=\lceil\exp(B+2b^{7000})\rceil$. In the Lean namespace `Granville.Height27`, see `logTail` and `oddTail`. The comparison `gainBase` proves
$$
   N\exp(0.21b^{10000})\le 2^{1443b^{10000}}.
$$
The factor saved in $n$ is enormous. Measured in $\log n$, it is about 0.021% of the previous cutoff. The excess of the new log criterion over $B$, as a fraction of $B$, is $1/(500 b^{3000})$. Here $B$ is the least possible $\log H$ in the current setup. The setup measures height, so this comparison gives no lower bound on what is possible for the index. The [independent coefficient bound](finite-box.md) covers every smaller index above 30.

## A reusable estimate on prime factors

For an increasing list $L$ of primes all at least $A>0$, take any integer $T\ge A$ with $\sum_{p\in L}\log p\le T$. For every natural $k$, the lemma `primeTail` gives
$$
   (\log A)\sum_{p\in L}\lfloor k/p\rfloor
      \le k\left(1.387\log(T/A)+1\right).
$$
This uses no restriction on the number of primes, their congruences or their separation. For a discrete partial summation proof, define
$$
   V(t)=\sum_{p\in L}\log p\max(1/p-1/t,0).
$$
We have $V(A)=0$. Its increment at integer $t\ge A$ is
$$
   V(t+1)-V(t)=
   (1/t-1/(t+1))\log\prod_{p\in L,\ p\le t}p
   \le 1.387\log((t+1)/t).
$$
Indeed the product divides the primorial, bounded by $4^t$, and $1/(t+1)\le\log((t+1)/t)$. Telescope, then add $\sum\log p/T\le1$ to recover an upper bound on $\sum(\log p)/p$. This last correction also covers primes greater than $T$.

## How the estimate enters the height argument

The previous tail already covers $n\ge 2^{1443b^{10000}}$. Below that bound take $A=b^{7000}$ and $T=1001b^{10000}\ge\log n$. Split $n=mk$ by taking one copy of each prime divisor below $A$ for $m$. The remaining distinct primes outside $m$ give $L$ and their product divides $k$. Two costs now fit together.

* The removed log mass satisfies $\log m\le 1.387b^{7000}$, so $\log(k/3)\ge B$. The bound on the relative field degree from `field_budget_log` still applies.
* The prime estimate gives $\sum\lfloor k/p\rfloor\le0.595k$ since $1.387\cdot3000/7000<0.595$ and $\log b\ge10^{12}$. The additive six fits inside $0.596k$. The remaining logarithmic terms cost at most $k/400$.

Since the root height is at least $1/3$, the total relative loss is bounded by $0.596+3/400<0.604$. Apply `PriceReview.lowerHeight`. The same argument handles repeated factors because only the distinct primes outside $m$ enter the estimate.

Further improvements in this splitting step alone have very little room on the log scale for pairs of bounded height. A substantially smaller cutoff through the same height argument would require a change in the underlying scale constraints.

## Reproduction

Use Lean 4.34.1 with the [PriceReview](price-review.md#reproduction) build on LEAN_PATH.

~~~sh
out=$(mktemp -d)
lean -o "$out/Height27.olean" Height27.lean
LEAN_PATH="$out:$LEAN_PATH" leanchecker -v Height27
~~~
