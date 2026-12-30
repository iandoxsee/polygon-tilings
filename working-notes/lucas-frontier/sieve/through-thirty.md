# The least universal position and the eight remaining tests

**Computer-assisted theorem drafts.** Fix coprime nonzero integers $P,Q$ with distinct characteristic roots of nontorsion ratio. Set $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$. An index is universal if for every such pair there is a prime $\ell$ outside $P^2-4Q$ first dividing at that index, with odd valuation. The prime is allowed to vary. All rows include both real and nonreal roots unless otherwise stated.

**Eleven is the first proposed universal index.** There are seven below 28 for which we now give proof drafts. This does not make 11 a cutoff. For example $U_{13}(1,2)=-1$ and even $U_{30}$ can fail.

![Proposed universal positions, counterexamples and unresolved indices through 30.](through-thirty.svg)

| Result through 30 | Indices | Basis |
|---|---|---|
| Universal in the drafts | 11, 17, 19, 22, 23, 25, 27, 28, 29 | [11 and 22](first-eleven.md), [five conductors](more-covers.md), [extra case at 23](twice23.md), [27](twenty-seven.md), [28](twenty-eight.md) |
| Counterexamples | 1–10, 12, 13, 14, 16, 18, 30 | [Lean-checked examples](low-failures.md) |
| Unresolved here | 15, 20, 21, 24, 26 | A finite search cannot certify universality |

## How far the same proof goes

[Sampling](universal.md#why-one-position-gives-an-infinite-family) allows exponents to increase at primes already in the index. In particular the proofs give the following simple description for indices with at most one distinct odd prime factor at most 29. Here the index is $2^a p^b$ with $a\ge0,b\ge1$, or a pure power of two.

| Odd prime | Claimed coverage above 30 |
|---|---|
| None | All by [32](thirty-two.md) |
| 3 | All by [27 and 54](twenty-seven.md), [36](thirty-six.md) and [48](forty-eight.md) |
| 5 | All by [25 and 50](more-covers.md) and [40](forty-sixty.md) |
| 7 | All by [49 and 98](forty-nine.md) and [28](twenty-eight.md) |
| 11, 17, 19, 23, 29 | All, including the odd powers, by the paired proofs above |
| 13 | All with $a\ge2$ by [52](two-primes.md). For $a=0,1$ the bases 169 and 338 remain |

There is no upper bound on the exponents. At 7, for example, the proof at 28 handles $a\ge2$ and the new pair 49 and 98 handles $b\ge2$. This distinction is necessary since both 7 and 14 have counterexamples.

## What remains for the target above 30

![Twelve tests cleared and eight remaining.](remaining-eight.svg)

The [original reduction](index-reduction.md) left the squarefree indices above 30 and 28 additional positions. The [eight earlier proofs](universal.md) reduced 28 to 20. The new proofs remove twelve more.

| Bases | Additional tests removed |
|---|---|
| 11 and 22 | 121, 242 |
| 17, 19, 23 and 29 | 289, 361, 529, 841 |
| 25 and 50 | 125, 50 |
| 27 and 54 | 81, 54 |
| 49 and 98 | 49, 98 |

Thus the statement for all admissible coefficients at all indices above 30 is equivalent, given the draft results, to the squarefree assertion above 30 together with
$$
 \boxed{45,\ 63,\ 75,\ 90,\ 147,\ 150,\ 169,\ 338}.
$$
For a fixed sequence use all supported samples at the test positions. See [PrimeBases.lean](PrimeBases.lean), in particular **universal8** and **remaining8**. These are conditional statements. [TwelveIndices.lean](TwelveIndices.lean) records the intermediate reduction to sixteen. Lean uses $C=-Q$.

The next three useful low positions are 15, 21 and 26. If they work, they clear respectively $(45,75)$, $(63,147)$ and 338. The conditional theorem **next_three** leaves 90, 150 and 169 besides the squarefree clause. At 90 and 150 the only lower squarefree base with the same support is 30, where the claim is false. At 169 it is 13, also false. One can still try to use **samples** at the failed bases, since sampled coefficients satisfy additional identities.

The two tasks are logically separate in this reduction. A nonsquarefree integer cannot divide a squarefree index. Clearing the eight by lifting alone therefore does nothing to prove the squarefree clause. What can transfer is a method for controlling square classes, ranks and rational parameters as the conductor varies. The calculations above exploit a low-dimensional span of elliptic logarithms compared with the degree of the field. We have no uniform theorem providing these rank bounds for arbitrary conductors. This is also why the proofs do not yet imply the eventual statement asked about in [Granville §7](https://arxiv.org/abs/1212.6306).

## Checks

From the sieve directory with PARI/GP 2.17, Python 3 with assertions enabled, and the [Lean project](../../lean/), run

~~~sh
bash verify_prime_covers.sh
bash verify_low_failures.sh
bash verify_twelve_indices.sh
bash verify_prime_bases.sh
~~~

The [replay script](verify_prime_covers.sh) checks GP diagnostics and compares outputs. The independent arithmetic implementations share the proposed curves and some witness data. The [formal reduction](prime-bases-lean.txt) assumes the arithmetic claims. External review and end-to-end Lean proofs of those claims remain open. No priority claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with proofs, computation and formalization.
