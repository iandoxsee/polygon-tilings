# From folded masks to threshold counts

The earlier [threshold proof](third-step.md) assumed two parity equations. The [new Lean checks](switches-lean.txt) derive both from the actual folded signs, in both directions. They also close the odd-length case of the [three-times-a-prime sign argument](edge3.md) after its reduction to two short lists.

## Any odd modulus and any set of positions

Let $N$ be odd, $a$ even, and $S$ any subset of $\{0,\ldots,N-1\}$. Put
$$
 B_a(x)=\min(ax\bmod N,N-(ax\bmod N))\bmod2.
$$
The theorem [switch_count](MaskThresholds.lean) gives
$$
 \sum_{x\in S} B_a(x)\equiv
 \#\{0<i<2a:\ i\text{ odd},\ \#\{x\in S:Ni<2ax\}\text{ odd}\}\pmod2.
$$
The nearest integer to $ax/N$ has the same parity as the folded residue, since $ax$ is even and $N$ is odd. This integer counts the odd thresholds $Ni$ strictly below $2ax$. Counting first by $x$ and then by threshold gives the formula.

For a concrete example, let $N=21$, $a=4$, $S=\{1,2,4\}$. The folded magnitudes are $4,8,5$. Exactly one threshold, $21$, lies below an odd number of values in $\{8,16,32\}$.

With an arbitrary membership rule $P$, take $S=\{x\le T:P(x)\}$. At odd cardinality, [odd_prefix](PrefixSwitches.lean) reduces the right side to counting odd $i$ such that
$$
 Ni<2aT,\qquad \#\{x\le\lfloor Ni/(2a)\rfloor:P(x)\}\text{ is even}.
$$
These statements impose no primality or coprimality hypothesis.

## Odd lists at $N=3q$

Assume $T<q$, $q$ odd and $3\nmid q$. The lower list omits multiples of three. The upper list keeps just residues one and five modulo six. Suppose the chosen list has odd size.

1. [OddLists](OddLists.lean) states the required folded equations in `Tests`. The right sides use the explicit residue bits for the quadratic symbols of $-1$ and $2$. The masks at $q,1,1/2,3/2$ force $E=1$ and $q\equiv7\pmod8$.
2. For every even positive $m$, [lower_iff and upper_iff](EdgeConnection.lean) prove that mask parities zero at $3m$ and one at $m$ are equivalent to the two threshold parities in [ThirdStep](ThirdStep.lean). At $m=2$ the counts force $24\mid q+1$ and $4T>3q$.
3. The earlier induction now gives a contradiction. The combined theorem is `odd_list_impossible`. Its input is the prescribed sign equations on the reduced list itself.

Run `bash verify_switches.sh` with the repository Lean project. The output includes the nine checks from the existing induction and nineteen further axiom checks. The reduction of a general prefix to these lists, the even-length cases, the derivation from Lucas numbers and the number-theoretic interpretation of the symbol bits remain outside this proof. The last check concerns a [counterexample to a stronger sign test](orbit-pq.md).

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematics, testing and formalization.
