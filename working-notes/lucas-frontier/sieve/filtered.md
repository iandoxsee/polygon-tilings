# Formal scope of the filtered argument

The [three-prime draft](trifast.md) starts with two sums. A position may be skipped in both sums because it shares a factor with an extra multiplier $m$. At a multiple of $q$ a crossing can land exactly on the endpoint. Both features matter.

![Multiples of three skipped in the first fifteen positions](filtered.svg)

## What was proved

[FilteredBands.lean](FilteredBands.lean) works with the binary sum
$$
 W_f(b,K;q,D,B)=\sum_{j=1}^B f(j)
 \left\lfloor\frac{Kj+\lfloor Dj/q\rfloor}{b}\right\rfloor\bmod2.
$$
The mask $f$ is any binary function periodic modulo $m$. Taking $f(j)=[(j,m)=1]$ gives the application.

Write $q=cmp+e$, $V=CmP+e$, $e=\pm1$, $L$ positive even, $R=2L$, $c,C$ positive, $C\ge LR$ and $V>mRLC$. Assume $c\equiv C$, $p\equiv P$ modulo $R$, hence $q\equiv V\bmod mR$. The last congruence is passed explicitly. For each $0\le A,B<mq/2$ there are $0\le X,Y<mV/2$ such that for **all masks simultaneously**, all positive $a,b$ with $ab\mid L$, and all nonnegative $K,J$,
$$
 \begin{aligned}
 W_f(mb,K;q,a,A)&=W_f(mb,K;V,a,X),\\
 W_f(b,J;q,ca,B)&=W_f(b,J;V,Ca,Y).
 \end{aligned}
$$
The endpoints also preserve the coarse cells and residues needed for the $-1$ test. These are the statements **first_prefix**, **second_prefix** and **negBit_eq**. The proof counts from $\lceil iq/D\rceil$ by subtracting the positions through $\lfloor(iq-1)/D\rfloor$. The minus one puts a tie on the right side of the boundary. In **row_cancel**, weights over $mb$ residues sum to $b$ copies of one period, so pairing all eligible heights still has even weight.

The theorem **exclude** combines the transfers for any finite list of normalized fractions, a bias term (the $1/1$ term in the application), the $-1$ test and a fixed target. If no pair passes in the auxiliary box, no pair passes at the original modulus. The choice of lift parameters and the computation of the target for the arithmetic application are external to this statement.

## A finite exclusion verified twice

Take $m=3,p=5,q=29,c=2$. Then $A,B$ range from 0 to 43. [Check29.lean](Check29.lean) proves two statements by reduction in the Lean kernel.

* **excluded** checks the normalized formulas above for $-1$ and seven fractions, with their lift parameters and target bits supplied as data.
* **direct** checks that no pair works for every nonzero residue modulo 29, independently using the original odd representatives. The two steps are $10=3^{-1}\bmod29$ and $2$. The right side uses $r^{27}$ for inversion and $r^{14}$ for the Legendre symbol modulo 29.

These are independent finite statements about that one input. They do not certify the full scan for all $3pq$, the implementation of the large searches, or the underlying arithmetic comparison. The second check also gives a way to detect a mistaken choice of lifts that changes the conclusion.

## Replay

With the [pinned Lean project](../../lean/README.md) and its dependencies available, run from this directory

~~~sh
bash verify-filtered.sh
~~~

The [script](verify-filtered.sh) builds the local modules in a fresh temporary directory and compares the printed dependencies with the reports for [ordinary transport](threshold-bands-lean.txt), [filtered transport](filtered-lean.txt) and [the finite example](check29-lean.txt). No native evaluation is needed.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, checks and writing. Draft for independent review.
