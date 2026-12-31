# Which Lucas sequences do the current proofs cover?

[Download the full matrix and reproducible checks](https://raw.githubusercontent.com/iandoxsee/polygon-tilings/main/working-notes/lucas-frontier/census/lucas-census.zip) · [Code key and counts](legend.csv) · [Sampling details](samples.csv)

For each ordered integer pair with $-1000\le P,Q\le1000$, start at $U_0=0$, $U_1=1$ and use $U_{n+2}=PU_{n+1}-QU_n$. A witness is a prime outside $\Delta=P^2-4Q$ that first divides the sequence at positive index $n$ and occurs there to an **odd** power.

**Of 2,433,528 eligible pairs, the project's Lean results and Granville's published theorem, including sampling, cover 1,493,310 (61.36%) for every sufficiently large index.** Including two families based on proof drafts raises this to 1,499,778 (61.63%). The cutoff can depend on the pair. The count measures the reach of the listed criteria at [this research snapshot](https://github.com/iandoxsee/polygon-tilings/tree/5c4da8298d9e8a265d7f3f422270642ff907bb52/working-notes/lucas-frontier). Further arguments might cover more.

![Eligible pairs by status and the composition of the remaining gap](coverage.svg)

| Evidence included | Every sufficiently large index | Every index from 31 |
|---|---:|---:|
| Project Lean theorem families and sampling | 1,096,366 (45.05%) | 809,534 (33.27%) |
| Above plus Granville's Theorem 3 and sampling | 1,493,310 (61.36%) | 1,206,500 (49.58%) |
| Above plus written drafts and extended cutoff calculations | 1,499,778 (61.63%) | 1,228,942 (50.50%) |

The rows are cumulative unions. Counting the project's families including drafts **without using Granville's coefficient class as a separate rule** gives 1,102,834 (45.32%) for the eventual question. The direct Lean rules before sampling give 1,096,254. Sampling adds 112 there. In the last row sampling adds 158 pairs beyond all the direct rules combined. Counts are by signed pair, with $P$ and $-P$ kept separate. Their absolute terms agree.

## Denominator and remaining gap

Of the 4,004,001 inputs, 4,001 have a zero coefficient and another 1,566,468 have a common factor greater than one. Four further pairs are degenerate. With nonzero coprime coefficients, a root ratio that is a root of unity forces its sum with its reciprocal, $P^2/Q-2$, to be an integer in $[-2,2]$. Thus $Q=1$ and $|P|=1$ or $2$, including repeated roots. These exclusions define the problem's domain. Including excluded inputs in the denominator gives **37.46%** for the broadest eventual count.

| Eligible inputs | Total | Eventual, including drafts | Remaining |
|---|---:|---:|---:|
| Real roots | 2,382,252 | 1,499,778 (62.96%) | 882,474 |
| Nonreal conjugate roots | 51,276 | 0 | 51,276 |
| Both | 2,433,528 | 1,499,778 | 933,750 |

Of the real-root remainder, 787,848 have even $P$ and odd $Q$, and 94,626 have $16\mid Q$. These are gaps in the catalogue. No counterexample follows from an open cell. [Restricted index results](../sieve/all-supports.md) can still apply, including to nonreal roots. A result for any fixed finite set of index primes allows the threshold to vary with that set, so it does not establish the required single cutoff.

## Rules used

All the following direct rules require eligible coefficients and **real roots**.

* [Odd coefficients](../../lean/proof.md) give every index from 13 in Lean.
* [Signed cutoffs](../sieve/signed-cutoffs.md) give an eventual Lean proof for $4\mid Q$, $16\nmid Q$, and for $Q=v^2$ with positive $v$, $4\mid v$, $16\nmid v$. The proof uses $T=Q$ for the first class with positive $Q$, $T=-Q\Delta$ for negative $Q$, and $T=v(|P|+2v)$ in the square class. Write $T=4Du^2$ or $8Du^2$ with $u$ odd and $D$ odd and squarefree. At $D=1,3$ the Lean cutoffs are at most 25.
* [Granville, Theorem 3](https://arxiv.org/abs/1212.6306) gives every index from 7 for $Q\equiv2\pmod4$, using $b=P$ and $c=-Q$.
* The [odd](../even/all-odd.md) and [even](../even-indices.md) drafts together give every index from 4 for $4\mid P$ and positive odd square $Q$.
* The [conic](../../lucas-even/README.md) and [nine families](../../nine/README.md) drafts together give every index from 31 when $|P|=2t$, $Q=-H^2$ and $t^2+H^2=2s^2$ for positive odd $t,H,s$. This depends on the sign arguments cited there.

**Sampling.** If $V_0=2,V_1=P$ and $V$ follows the same recurrence, a proof at $dn$ transfers to $(V_d,Q^d)$ at $n>1$. Indeed $U_{dn}=U_d U_n(V_d,Q^d)$ and the new discriminant is $\Delta U_d^2$. The prime misses $U_d$ and every earlier sampled term, and retains its exact exponent. See the [sampling proof](../sieve/high-digit.md) and [Lean lemma](../../lean/FirstPrimes/Stride.lean). For example, taking every third Fibonacci term and dividing by $U_3$ gives $(4,-1)$.

This search is exhaustive for transfers from the listed direct classes. Strides compose. For $d\ge2$, $|Q^d|\le1000$ forces $|Q|\le31$. By reflection take $P>0$. Then $V_d$ increases strictly from $d=1$ on. For $Q<0$ this follows from the recurrence. For $Q>0$ the roots satisfy $\alpha>\beta>0$ and $P\ge3$. If $\beta<1$ then $\alpha>2$, so $\alpha^d(\alpha-1)>\beta^d(1-\beta)$, and if $\beta\ge1$ both powers are nondecreasing with the larger strictly increasing. Thus no parent with $P>1000$ is needed.

**The stronger column.** The final row also uses the [extended cutoff table](../sieve/cutoff-lean.md) for $D=5,7,11,13,15$ at tested order $n$ or $2n$ in the higher square case. We take the larger bound across signs. The script checked all 141,462 intervening cases with positive $P$ from index 31 up to the applicable bound, using reflection for negative $P$. Strong divisibility means a previously occurring prime at $n$ divides some $U_{n/r}$ with $r$ prime dividing $n$. Strip all powers of those primes and the discriminant primes. The remainder must be nonsquare. The finite checks establish only the bridge to the cited tail. The extended table and the enumeration are computational, outside Lean.

## How to read and reproduce the files

Open **pairs.csv** from the download in a spreadsheet. Find $P$ down the left, $Q$ across the top and look up the cell in [legend.csv](legend.csv). Each pair has one code. The alternative sources in [samples.csv](samples.csv) use $|P|$. In particular 14 pairs coded W have a Lean eventual result and a Granville transfer from 31. Eight pairs coded E also have a Granville transfer, so the second row's 31 count includes them before the extended table is used.

Run with Python 3.10 or later, standard library only.

~~~sh
python3 census.py --long
python3 audit.py
~~~

The optional flag writes a 4,004,001-row ordered-pairs.csv in addition to the matrix. The audit recomputes the eventual classifications with separate rules, reconstructs all 844 sampling formulas by companion matrices, checks all cells against those rules and verifies the eligible total using Euler's totient. It does not reprove the underlying mathematics or independently validate the extended cutoffs.

Ian Doxsee used Astra 6.3 extensively for the underlying research. ChatGPT and Codex assisted with the census and checks. Independent mathematical review is pending.
