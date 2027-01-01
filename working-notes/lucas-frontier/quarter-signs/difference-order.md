# Exact degree replaces the half-turn condition

[Lean](DifferenceOrder.lean) · [Finite checker](check_difference_order.py) · [Log](deterministic-checks.txt) · [Mixed orders](mixed-orders.md) · [Previous example](fixed-56.md)

The earlier [half-turn proof](antipodal.md) only used target weights that were powers of two. Here the target can be **any positive integer**. The word still has to come from the sequence. We give explicit rows below.

## 1. An exact criterion checked in Lean

Write $D_j f(x)=f(x)+f(x+j)$ in bits, $D=D_1$. For a nonzero word of period dividing $2^u$, define its degree to be the unique $d$ for which $D^d f$ is identically one. Indeed $D^{2^u}=0$ on such words, and the last nonzero derivative is constant. For positive shifts $j_i$ set $W=\sum_i 2^{v_2(j_i)}$. Then
$$
  (\prod_i D_{j_i})f\equiv1 \quad\Longleftrightarrow\quad D^W f\equiv1.
$$
This is an equivalence for **every** starting point, not for a single evaluation. Use $D^{2^k}=D_{2^k}$. An odd number of steps preserves a constant flip, and on a dyadic cycle the odd multiplier can be undone by another odd multiplier. See detect and necessary. The forward construction from $D^W f=1$ works even on a nonperiodic word.

If a binary sum of rows has degree $W$, at least one row gives 1 at each start, possibly a different row at different starts (detect_batch). The rows may be extended to a common dyadic period. The Pascal words $\binom{x}{d}\bmod2$ have degree $d$ and period dividing $2^u$ for $d<2^u$, by repeated discrete summation (pascal_correct). They form a basis by triangularity on $0,\ldots,2^u-1$. Thus ordinary binary elimination from the highest Pascal coefficient finds all degrees obtainable by a fixed sum of rows. The Lean proof uses discrete summation. The basis interpretation is elementary linear algebra.

## 2. Applying the criterion to a fixed pair

Use the [eligibility and witness conventions](antipodal.md). Let $n=2^c m>30$ with $m$ odd having at least two distinct prime factors. Write
$$
    w(p)=2^{v_2(p^2-1)-3},\qquad W=\sum_{p\mid m,\ p\text{ prime}}w(p).
$$
Let $\ell\nmid 2Q\Delta$ have exact rank $2^k$. Take $t=2^{\max(c-1,0)}$, $D_0=2^k/t\ge4$. On odd inputs put $L(a)=U_a$ for $c=0$, and $L(a)=V_{ta}$ otherwise, where $V_j$ is the power sum of the two roots. All these inputs are units at $\ell$ by the ratio order. The nonsquare bit of $L(a)$ has period dividing $2D_0$ since the common $2^k$th root power is fixed by Frobenius and shifting multiplies by its square. Let $f(x)$ be the bit at $a=5^x$, of period dividing $N=D_0/2$.

**Test.** If $f$ has degree $W$, then $C_n$ has nonsquare symbol at $\ell$. A sum of rows of degree $W$ in the sense of §1 guarantees a nonsquare symbol at some row.

By [Möbius inversion](antipodal.md#1-a-bit-that-changes-under-a-half-turn) we take the multiplicative differences for the distinct primes of $m$ at $m/\operatorname{rad}(m)$. Negating an odd argument adds a constant bit, by $U_{-a}=-Q^{-a}U_a$ and $V_{-j}=Q^{-j}V_j$. Negating one multiplier therefore has no effect after taking another difference. The starting point can be oriented too. Work modulo the largest $2D_0$ in the batch. Orient each $p$ to be 1 modulo four, and write it as $5^j$ there. For $0<j<N$ one has $v_2(5^j-1)=2+v_2(j)$ by repeated squaring. Thus $2^{v_2(j)}=w(p)$, since exactly one of $p\pm1$ has valuation 1. A zero shift would imply $w(p)\ge N$, impossible for a degree $W<N$ in the common period. Reducing the same shifts on shorter rows handles even a zero shift there. Now apply §1.

**Real roots.** Every table entry with $W$ as above gives a witness, using the repository's [Return proof draft](../sieve/return-rank.md). Indeed $C_n>0$, and failure would require the largest index prime to return at rank $n/q^{v_q(n)}>2$, precisely the case of Return. This step is a paper dependency. For **nonreal roots** one must exclude negative squares and returning primes separately.

## 3. Concrete rows

Each list gives successive target weights for $c=0,1,2,\ldots$ through the displayed entries. The checker computes the recurrence, verifies primality and first zero, and takes cyclic differences directly.

| $(P,Q)$ | $\ell$ | $k$ | degrees |
|---|---:|---:|---|
| $(56,15)$ | 193 | 6 | 15, 15, 7, 3 |
| $(56,15)$ | 257 | 7 | 30, 30, 14, 6, 2 |
| $(6,5)$ | 17 | 4 | 3, 3 |
| $(6,5)$ | 641 | 6 | 15, 15, 7, 3 |
| $(6,5)$ | 769 | 7 | 31, 31, 15, 7, 3 |
| $(6,5)$ or $(4,3)$ | 257 | 8 | 62, 62, 30, 14, 6, 2 |
| $(4,3)$ | 17 | 4 | 3, 3 |
| $(5,4)$ | 641 | 5 | 7, 7, 3 |
| $(2,-1)$ | 257 | 6 | 14, 14, 6, 2 |
| $(3,2)$ | 257 | 4 | 2, 2 |
| $(3,2)$ | 641 or 6700417 | 6 | 15, 15, 7, 3 |
| $(3,2)$ | XOR of the previous two tests | 6 | 8, 8 |

In particular, at $(56,15)$ choose any 15 or 30 distinct primes from the classes 3 and 5 modulo 8, independently and with arbitrary positive exponents. Both the resulting odd index and its double work. These targets are additional to the earlier $2,8,16,128$.

**A family with both signs of the discriminant.** Let $Q=2z^2$ and take any eligible $P$. For an odd index made of distinct primes $3,5\bmod8$ to arbitrary positive powers, the following conditions suffice, with $r$ the number of distinct primes.

* $r=2$ and $P\equiv\pm3z\bmod257$, $257\nmid z$.
* $r=15$ and $P\equiv\pm3z$ modulo either 641 or 6700417 with $z$ a unit there.
* $r=8$ and the same condition at both 641 and 6700417.

In fact all three auxiliary primes are 1 modulo four. The $c=0$ bits equal those of $(3,2)$ by homogeneity at odd indices. Every index prime is excluded by the argument in [the pair proof](mersenne-pair.md), so either sign of $C_n$ is covered without Return. For example taking $P=1$ and $3z\equiv1$ modulo the product of the three tests gives infinitely many nonreal sequences satisfying all three conclusions. The first case includes 15 by the direct pair proof. These are paper extensions of the kernel-checked combinatorics.
