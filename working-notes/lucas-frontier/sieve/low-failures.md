# Why the uniform bound cannot start before 31

For coprime nonzero integers $P,Q$, write $\Delta=P^2-4Q\ne0$ and
$$ U_0=0,\quad U_1=1,\quad U_{i+2}=PU_{i+1}-QU_i. $$
Assume the characteristic-root ratio has infinite order. We ask for a prime outside $\Delta$ first dividing at $n$ with odd multiplicity.

**At 30 even a new prime can fail the multiplicity test.** In the Pell sequence $(P,Q)=(2,-1)$,
$$
 U_{30}=2\cdot5^2\cdot7\cdot29\cdot41\cdot269\cdot31^2.
$$
The first six primes already occur among $U_6,U_{10},U_{15}$. The prime 31 appears for the first time, but exactly twice. For the complex-root example $(1,2)$, every prime of $U_{30}$ has already appeared. Thus for either sign of $\Delta$ a universal statement for all $n>B$ requires $B\ge30$. This does not prove sufficiency of 30.

![First occurrence of the seven prime factors of the thirtieth Pell number.](low-failures.svg)

## Sixteen indices with explicit failures

Here is a compact way to verify each row. Write $U_n=mz^2$. Form $T$ by multiplying $\Delta$ by the earlier terms in the last column, using $\Delta$ alone for a dash. In every row $m\mid T^4$. Thus a new prime outside $\Delta$ cannot divide $m$ and can occur only to even order. No factorization is necessary.

| $n$ | $P$ | $Q$ | $m$ | $z$ | Earlier indices |
|---:|---:|---:|---:|---:|:---|
| 1 | 1 | −1 | 1 | 1 | – |
| 2 | 1 | −1 | 1 | 1 | – |
| 3 | 1 | −2 | 3 | 1 | – |
| 4 | 2 | 3 | −4 | 1 | – |
| 5 | 1 | −1 | 5 | 1 | – |
| 6 | 1 | −1 | 8 | 1 | 3 |
| 7 | 1 | 2 | 7 | 1 | – |
| 8 | 1 | 2 | −3 | 1 | 4 |
| 9 | 4 | −107 | 369 | 1007 | 3 |
| 10 | 2 | −3 | 122 | 11 | 5 |
| 12 | 1 | −1 | 144 | 1 | 3, 4 |
| 13 | 1 | 2 | −1 | 1 | – |
| 14 | 3 | 5 | −213 | 13 | 2, 7 |
| 16 | 1 | 5 | 279 | 17 | 8 |
| 18 | 1 | 2 | 85 | 1 | 6, 9 |
| 30 | 1 | 2 | −24475 | 1 | 6, 10, 15 |
| 30 | 2 | −1 | 111944350 | 31 | 6, 10, 15 |

For $|Q|>1$, $U_i\equiv P^{i-1}\bmod Q$ for every $i\ge1$. Coprimality makes this nonzero. The remaining rows have $Q=-1$ and strictly positive terms at positive indices. Therefore all examples satisfy the nonvanishing condition in [the index reduction](IndexReduction.lean). This is equivalent to nontorsion of the root ratio by the formula for $U_i$ in terms of the distinct nonzero roots.

[LowFailures.lean](LowFailures.lean) checks the rows, including nonvanishing at all positive indices, with the convention $C=-Q$. The theorem **pell_new** checks the exact first occurrence and exponent of 31. The theorem **lower_bound** gives the necessary cutoff. Compare the [compiler output](low-failures-lean.txt) by running

~~~sh
bash verify_low_failures.sh | diff - low-failures-lean.txt
~~~

The table leaves the other indices unclassified. See also the [finite screen](../threshold/README.md). No priority claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with proofs and checks.
