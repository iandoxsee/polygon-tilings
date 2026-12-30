# Three doubling orbits miss a four-term prefix

**Sign counterexample.** Extending the [three-times-a-prime argument](edge3.md) by replacing three with an arbitrary odd prime $p$ fails even for a zero right side. The obstruction concerns the selected sign equations only. It gives no counterexample to an odd-valuation Lucas witness.

At $N=5\cdot17=85$, take the prefix $1,2,3,4$ of positive unit representatives below $N/2$. For every $k\ge0$ its folded sign sum is even for all three multipliers
$$
 2^k,\qquad 5\cdot2^k,\qquad 17\cdot2^k.
$$
The sum is odd at 11 and at $3\cdot2^2=12$. [Lean proof](SignCounterexample.lean), included in [the replay](switches-lean.md), reduces $k$ modulo eight and checks all residues. Since doubling is invertible this also covers negative exponents.

## A family explaining the failure

Put $s=4h$ for $h\ge1$, $q=2^s+1$ and $N=5q$. We do not require $q$ prime for this sign computation. The two-prime examples include every Fermat prime from 17 onwards. Again $1,2,3,4$ are the first four unit representatives.

For a multiplier $a$ put $r=|a|_N/N$, where the bars denote folded magnitude. In summing the folded signs of $ja$ for $1\le j\le4$, the terms $j|a|_N$ sum to an even integer. Folding subtracts a multiple of the odd number $N$ and may change sign. Thus the parity is the sum of the four nearest integers to $jr$. The switches in $0<r<1/2$ occur at $1/8,1/6,1/4,3/8$. No tie is possible. The sum is odd precisely on
$$
    (1/8,1/6)\quad\text{or}\quad(1/4,3/8).
$$

* For $q\cdot2^k$ the folded fractions are $1/5,2/5$.
* For $5\cdot2^k$, reduce $k$ modulo $s$ up to sign. The last two fractions $2^{s-2}/q$ and $2^{s-1}/q$ are in $(1/6,1/4)$ and $(3/8,1/2)$, respectively. All earlier ones are below $1/8$.
* For $2^k$, reduce $k$ modulo $2s$ since $2^{2s}\equiv1\pmod{5q}$. For $k<s$ the fraction is below $1/10$. For $k=s+j$, $0\le j<s$, the unfolded value is $2^j/5-\delta$ with $\delta=2^j/(5q)$. The four cases are as follows.

| $j\bmod4$ | Folded fraction | Upper bound on $\delta$ |
|---|---|---|
| 0 | $1/5-\delta$ | $1/80$ |
| 1 | $2/5-\delta$ | $1/40$ |
| 2 | $1/5+\delta$ | $1/20$ |
| 3 | $2/5+\delta$ | $1/10$ |

All bounds are strict, by taking the largest possible $j$ in each class. None of the intervals with odd sum is reached. However $3\cdot2^{s-2}/(5q)=3(q-1)/(20q)$ lies in the first one. The general family is a paper argument.

## Finite search for other failures

Run `bash verify_orbit_pq.sh` with a C++17 compiler. [Source](orbit_pq.cpp) and [recorded output](orbit-pq.txt). For every pair of odd primes $p<q\le2200$ with $pq\le110000$, the program tests every nonempty proper prefix against the following possible vectors.

* $E=0$ gives the zero vector.
* When $q\equiv\pm1\pmod p$, include $E=1$ and all reductions of the trace at $q$. For $x\in\mathbb F_q$ write $V_0=2,V_1=x,V_{j+2}=xV_{j+1}-V_j$. The choices satisfy $x\ne2,V_p=2$. Indeed if $x=z+z^{-1}$ over the algebraic closure then $V_p=2$ gives $(z^p-1)^2=0$. The entry at multiplier $a$ is the quadratic nonresidue bit of $V_{a/2\bmod p}$.

The weak test uses $q,2^k,p2^k$. The strong test also includes $q2^k$. The extended test adds the triples of these three orbits, ignoring zero multipliers. Over 9,258 pairs there were 995 returning pairs with 8,308 trace choices. The strong test left 48 prefixes on ten supports, all at $E=0$. The extended test removed all 48. This does not prove the extended test is sufficient in general.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematics, testing and formalization.
