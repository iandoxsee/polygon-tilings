# Two signs, one comparison

[Lean statements](CheckSigned.lean) · [Explicit bounds](SignedCutoffs.lean) · [Sampling and its limits](high-digit.md) · [Rebuild](verify_signed.sh) · [Verification log](signed-lean.txt)

For coprime integers $P,Q$ with $\Delta=P^2-4Q>0$, write

$$
U_0=0,\qquad U_1=1,\qquad U_{j+2}=PU_{j+1}-QU_j.
$$

At index $n$, we seek a prime $\ell$ outside $\Delta$ which occurs for the first time and has **odd** multiplicity. For example, if removing all old prime powers and all primes of $\Delta$ leaves $19^2$, there is a new prime but it fails the odd-multiplicity requirement.

**Theorem.** If $4\mid Q$ and $16\nmid Q$, then for every sufficiently large $n$ there is a prime $\ell$ such that

$$
\ell\nmid\Delta,\qquad v_\ell(|U_n|)\ \text{is odd},\qquad
\ell\mid U_j\ \Longleftrightarrow\ n\mid j\quad(j\ge0).
$$

This holds for both signs of each coefficient. The conclusion also holds when $Q=v^2$ with $v>0$, $4\mid v$ and $16\nmid v$. No index factorization is excluded. The cutoff can depend on the sequence.

This extends the [previous positive-coefficient Lean theorem](four-families.md) and verifies the negative part of the [earlier paper argument](split-four.md) by a different method. These are restricted cases of the first-prime question in [Granville, §7](https://arxiv.org/abs/1212.6306), using $b=P,c=-Q$. The general problem remains open here.

## Calculating the cutoff

In each row factor the indicated positive integer $T$ as $4D u^2$ or $8D u^2$ with $u$ odd and $D$ odd, positive and squarefree. Equivalently, $D$ is the product of the odd primes occurring with odd exponent.

| Coefficient class | $T$ | Order tested | If $D=1$ or $3$ and $T=4Du^2$ | If $D=1$ or $3$ and $T=8Du^2$ |
|---|---|---:|---:|---:|
| $Q>0$, $v_2(Q)=2,3$ | $Q$ | $n$ | $n\ge13$ | $n\ge25$ |
| $Q<0$, $v_2(Q)=2,3$ | $-Q\Delta$ | $n$ | $n\ge13$ | $n\ge25$ |
| $Q=v^2$, $v>0$, $v_2(v)=2,3$ | $v(\lvert P\rvert+2v)$ | $2n$ | $n\ge7$ | $n\ge13$ |

For **any** such $D$, it suffices that $n>3$ and the tested order be at least

$$
12D(8\sigma(D))^3,\qquad \sigma(D)=\sum_{d\mid D}d.
$$

The [adjustable bounds](four-families.md) also apply to the tested order. In [PairModel.Beyond](PairModel.lean) one can use either of these estimates or the finite exclusions in the table. [ShapeUnique](ShapeUnique.lean) ensures that the input decomposition agrees with the one built in the proof. These are sufficient cutoffs. Their optimal values are unknown here.

![Four examples. The green rays start at 13 and 7. Gray rows have an eventual proof with a larger bound.](signed-cutoffs.svg)

* For $(3,-4)$, $T=100$ and $D=1$. Every index from 13 works. For $(1,-4)$, $T=68$ and $D=17$. At index 18 the new part is $19^2$. [Lean verifies failure](HighDigitChecks.lean) from the square product $U_{18}U_3U_6U_9=(19\cdot65\cdot1165)^2$. This rules out transferring the positive cutoff for $Q=4$ merely by changing its sign.
* For $(19,16)$, $T=108$ and $D=3$. [Lean gives every index from 7](CheckSigned.lean). It cannot come from simply sampling an integer recurrence at stride two, since neither $19+8$ nor $19-8$ is a square. For $(11,16)$ we have $D=19$, and removing old and discriminant primes at index 10 leaves $79^2$.

## Why the same proof works

The [square criterion](square-criterion.md) forces the final cyclotomic factor $C_n$ to be a square up to sign and coprime to $n$ if a witness is missing at $n>3$. Pairing inverse roots of unity in this factor gives blocks of the form

$$
B=P^2-Q(Z+Z^{-1})^2,\qquad Z^2\text{ of exact order }n.
$$

We need real factors that yield a nonzero coefficient after division by two and reduction modulo two. There are two ways to obtain them.

**Negative $Q$.** In a suitable cyclotomic order put $w^2=\Delta$ and $u_0^2=Q$. Conjugation fixes $w$ and negates $u_0$. Then

$$
B=(w+u_0(Z-Z^{-1}))(w-u_0(Z-Z^{-1})).
$$

The two factors are real. Each has the sign of $w$ at each real embedding because $4|Q|<\Delta$. That sign may change between embeddings. This is precisely where a proof requiring a single totally positive factor would fail.

**Positive $Q=v^2$.** By reflection assume $P>2v$. Choose $Y^2$ of order $2n$ and put $Z=Y^2$. The first split gives a factor $P-v(Z+Z^{-1})$. Split it once more, taking $w^2=P+2v$ and $u_0^2=v$. Then

$$
P-v(Y^2+Y^{-2})=(w+u_0(Y+Y^{-1}))(w-u_0(Y+Y^{-1})).
$$

Both factors have the sign of $w$ since $4v<P+2v$. Passing from $Q$ to $v$ makes the second split sensitive to the binary coefficient again. The order has doubled, which explains the smaller thresholds. The argument allows irrational $w$.

### Where the sign is removed

In both cases write an admissible factor as $A_x=w+2x$, where $x$ is the relative trace of $cZ$ or $cY$, with $2c=u_0$. The key step is to compare **a product with a square**. At each embedding the two factors $A_x,A_z$ have the same nonzero sign. Thus $A_xA_z$ and $A_z^2$ are both totally positive.

The [branch lemma](SplitBranch.lean) shows that two selected factors are equal or coprime. Distinct inverse pairs are separated by differences of roots of unity, which divide $n$ and hence are coprime to the failed final factor. Within one block, equal parents of the form $(w+x)(w-x)$ and $(w+y)(w-y)$ force $x=y$ or $x=-y$. In the second case the factors are companions and are coprime. At the negative split this uses that $Z-Z^{-1}$ divides $Z^2-Z^{-2}$. At the second positive split one uses differences of fourth powers. The [negative](NegProduct.lean) and [positive-square](HighProduct.lean) proofs include descent to the real order.

Consequently the product either is a square or has a coprime complement making it a square. In the first case take complement 1. This lets us use the [integral lattice comparison](four-families.md) twice. Since $w^2$ is odd, both inputs equal 1 modulo two. Their difference after removing that common residue is

$$
\frac{A_xA_z-1}{2}-\frac{A_z^2-1}{2}
=(w+2z)(x-z)\equiv w(x-z)\pmod 2.
$$

The term $(w^2-1)/2$ cancels, even when the reduction of $w$ differs from 1. The surviving coefficient is $wc$, whose square equals $Q\Delta/4$ or $v(P+2v)/4$ respectively. That explains the quantities in the table. [PairBit](PairBit.lean) proves the cancellation, [PairedRows](PairedRows.lean) yields the trace equations and [PairModel](PairModel.lean) applies the same exclusions at either order.

The construction of $w$ and $c$ uses [quadratic Gauss sums](LatticeGauss.lean). The uncorrected Gauss sum reduces to 1. For an odd prime congruent to 3 modulo 4, correcting the sign of its square introduces the reduction of $i$. This can differ from 1 because the ring modulo two has nilpotents. The precise reductions appear in [NegCoeff](NegCoeff.lean) and [HighCoeff](HighCoeff.lean).

## Independent checks and scope

From the repository root with Lean 4.24.0 available, run

~~~sh
bash working-notes/lucas-frontier/sieve/verify_signed.sh
python3 working-notes/lucas-frontier/sieve/audit_negative.py
python3 working-notes/lucas-frontier/sieve/audit_high_square.py
~~~

The [build](verify_signed.sh) compiles the local modules in a fresh directory with warnings treated as errors. The [recorded run](signed-lean.txt) used previously built pinned Mathlib and FirstPrimes dependencies. The [kernel replay](ReplaySigned.lean) checks the local modules and their FirstPrimes dependencies against the external imports. Standard Lean axioms are used. Replay exclusions and counts appear at the end of the log.

* [The broad screen](audit_negative.py) checked 184,742 negative-coefficient cases, including 3,576 inside the two small-cutoff tails. It also tested positive squares and sampled sequences. Expected failures outside the bounds were recorded.
* [The targeted screen](audit_high_square.py) tested 151,856 positions at or above the positive-square cutoffs. These include 53,764 positions where neither sign of the square root gives an integral two-step sample. It also checked 180 larger indices by a separate matrix calculation. All tests inside the stated ranges passed. The screens can overlap.

The [norm modulo eight](norm-sixteen.md) also handles infinitely many indices for every eligible $Q$ with $v_2(Q)=4$, including nonsquares. [Sampling](high-digit.md) extends these conclusions to unbounded powers of two in matched coefficient pairs. At $32\mid Q$ the original first-split ratios are squares modulo every power of two. This is an obstruction to refining that particular test. It does not exclude other constructions. The cases above leave general coefficients with $16\mid Q$ open, as well as nonreal roots. No universal cutoff of 31 is claimed.

Ian Doxsee used Astra 6.3 extensively for mathematical exploration, formalization, testing and exposition. Independent human review and priority assessment remain pending.
