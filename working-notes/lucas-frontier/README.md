# Beyond odd coefficients and real roots

In the Lucas sequence $U_0=0$, $U_1=1$, $U_{n+2}=PU_{n+1}-QU_n$, ask whether a prime **arrives for the first time** at index $n$, avoids $P^2-4Q$, and divides $U_n$ an odd number of times. Call such a prime a witness. This is the question in [Granville, §7](https://arxiv.org/abs/1212.6306) with nondegeneracy made explicit. We assume coprime nonzero integer coefficients and that the ratio of the two characteristic roots is not a root of unity.

![Example showing how the recurrence for P=1, Q=2 gives an old prime 3 and a new prime 31 at index 16.](example.svg)

An old prime can occur again. A new prime with an odd exponent cannot be cancelled by multiplying by earlier terms. This explains the link to square products. The original [Lean theorem](../lean/proof.md) gives a witness at **every** $n\ge13$ when both coefficients are odd and $P^2>4Q$. Here we investigate what survives when we leave that setting.

## Results and evidence

| Scope | Conclusion | Status |
|---|---|---|
| [Sampling](../lean/FirstPrimes/Stride.lean) from the odd, real-root family | Every positive stride $r$ gives a witness at $n>1$ if $rn\ge13$. For $r\ge7$ only the empty set and $\{1\}$ give square products of absolute values at distinct positive indices. | Lean |
| [Comparing signs](../lean/FirstPrimes/MovingLaw.lean) for trace norms at odd conductor $m>3$ | The Jacobi symbol has an exact correction for every real place where the linear form is negative. | Lean |
| [All coefficient types](heights.md), either sign of discriminant | Uniform finiteness for a fixed finite prime set. A separate effective result permits a growing radical. | Written proof using Faltings and a published height bound in separate arguments |
| [Odd $P$, $Q=s^2$, $s\equiv2\pmod4$](four/split.md), $\lvert P\rvert>2s$, $s>0$ | Every $n\ge5$, with sharp threshold. | Written proof using Granville’s parity witnesses |
| [Quarter-interval obstruction](../lean/FirstPrimes/QuarterObstruction.lean) | A single multiplier can distinguish two inputs of equal gcd at every odd squarefree composite level. | Lean |
| $4\mid P$, $Q=H^2$ odd, $\lvert P\rvert>2\lvert H\rvert$ | Every $n\ge4$ by the [odd](even/all-odd.md) and [even](even-indices.md) arguments. | Proof drafts |
| $4\mid P$, $Q=h^2D$ odd, $D>1$ squarefree, $D\equiv1\bmod4$, $P^2>4Q$ | Every multiple $n>5$ of $D$, [odd](quadratic.md) or [even](even-quadratic.md). | Proof drafts |
| [All positive odd $Q=h^2D$](four-d.md) with $D$ squarefree, $4\mid P$, $P^2>4Q$ | Every multiple of $8D$. The new case uses the quadratic character of conductor $4D$ for $D\equiv3\bmod4$. | Proof draft |
| [Complex roots](sieve/prime-sieve.md), fixed sequence and fixed positive $M$ | Among primes $p\le X$, at most $O_{P,Q,M,A}(X/(\log X)^A)$ failures at $Mp$ for any fixed $A>0$. For $M$ a power of two, including 1, the bound improves to $O_{P,Q,M}(\sqrt X\log X)$. | Proof draft |
| [Threshold search](threshold/README.md) | 18 failures in 140,068,747,776 tests. None above 30. | Finite calculation |

These are research drafts. No claim of priority or of a solution in general. Ian Doxsee used **Astra 6.3 extensively**, including for mathematical discovery, proof attempts, code and exposition. ChatGPT and Codex assisted with further mathematical exploration, formal proofs, testing and writing.

## Why the quarter matters

A real conjugate of a cyclotomic trace $2\cos(2\pi j/k)$ is negative precisely on the upper quarter of our representatives, $k/4<j<k/2$. Sum $\lfloor jx/k\rfloor$ there over $j$ coprime to $k$. At level 15 we add just two floors. Multiplying by 7 changes the parity for one input but leaves it alone for another, even though both are coprime to 15.

![At level 15 multiplication by seven changes the sum from zero to four at one and from four to thirty-five at seven.](quarter.svg)

The [Lean theorem](../lean/FirstPrimes/QuarterObstruction.lean) proves such a disagreement exists at **every odd squarefree level with at least two prime factors**. The two inputs must have the same gcd with the level, which need not be one. This gives us a target for the arithmetic. If a missing witness would make every change depend only on the multiplier and the gcd, we have a contradiction. With nonsquare $Q$ there is an extra sign. Comparing two inputs cancels it in the conductor range of the drafts.

| Example | Indices illustrating the scope |
|---|---|
| $P=4,Q=1$ | $4,5,6,7,8,\ldots$ including powers of two |
| $P=8,Q=5$ | $10,15,20,25,30,\ldots$ with no claim here at 5 or between multiples |
| $P=4,Q=3$ | $24,48,72,96,\ldots$ from the larger step in the path argument |
| $P=1,Q=2$ | At $M=1$ count failures along $2,3,5,7,11,\ldots$. At $M=6$ count them along $12,18,30,42,66,\ldots$. The bounds allow individual exceptions, including 30. |

The [review notes](review/README.md) record attempts to break the proofs, including a false dyadic substitution and a false norm assertion at a reduced conductor. The current drafts incorporate repairs. The main open issue is a uniform argument for arbitrary coefficients and indices. In particular the prime-index estimates allow infinitely many exceptions and their constants can depend on the multiplier.

## Four examples to keep in mind

| Starting point | Calculation | What it illustrates |
|---|---|---|
| Fibonacci, every ninth term | $F_9/34=1$, $F_{18}/34=76$, $F_{27}/34=5777$ | The new coefficients are $76,-1$. An even coefficient can be reached by sampling. |
| $P=1, Q=2$ | $U_{16}=3\cdot31$, $U_4=-3$ | The discriminant is $-7$. The prime 31 is new, while 3 is old. |
| $P=7, Q=4$ | $U_5=31\cdot59$ | Both primes are new. The doubled conductor proof applies even though neither $7+4$ nor $7-4$ is a square. |
| $P=4, Q=1$ | $U_7=41\cdot71$ | The positive-sign norm is 41. At $m=7$ the indices $j=2,3$ lie in the upper quarter. Their floors at multiplier 3 are 0 and 1, detecting a nonsquare. |

## How sampling and sign changes work

Write $V_r=\alpha^r+\beta^r$ for the companion sequence, starting at $2,P$. The sampled sequence has coefficients $V_r,Q^r$ and term $U_{rn}/U_r$. A prime first appearing at $rn$ does not divide $U_r$ when $n>1$, so its exact exponent survives. The converse also holds if all primes dividing $r$ divide $n$. The Lean file uses $C=-Q$ and takes the starting $P$ positive in the existence results. Replacing $P$ by $-P$ changes only alternating signs. In particular stride three gives $(P(P^2-3Q),Q^3)$ for every $n\ge5$. The same transfer applied to Granville's Theorem 3 gives $rn\ge7$, $n>1$ for samples of his real-root family $Q\equiv2\pmod4$ on paper.

Put $\xi_j=2\cos(2\pi j/m)$ for $0<j<m/2$ coprime to $m$. The old comparison used positivity of $b+v\xi_j$ at every $j$. [MixedSigns](../lean/FirstPrimes/MixedSigns.lean) keeps the negative signs in the matrix calculation. [TraceParity](../lean/FirstPrimes/TraceParity.lean) and [MovingCut](../lean/FirstPrimes/MovingCut.lean) give the odd absolute norm and comparison for arbitrary coprime coefficients. [MovingLaw.lucas](../lean/FirstPrimes/MovingLaw.lean) specializes this calculation to odd Lucas coefficients without assuming positive discriminant. A correction bit is added for each negative place at which the test unit is also negative. Proving that the resulting signs force a new prime at every large index remains open.

## What happens at small indices?

The [larger search and sieve proof](threshold/README.md) cover $1\le P,\lvert Q\rvert\le 30000$ through index 140 starting at 13. An earlier [search](scan.py) across **48,924** sequences with $1\le P\le200$ and $1\le |Q|\le200$ found **13 exceptions** at indices 13 through 150, all at 13, 14, 16, 18 or 30. There were no exceptions between 31 and 150 in this box. See the [full counts](scan.txt). This does not establish a universal threshold.

For instance $P=1,Q=8$ gives
$$
U_{30}=-7\cdot23\cdot29^2\cdot41\cdot281\cdot6599.
$$
Only 29 is new and it occurs twice. With $P=2,Q=-1$ the new part at the same index is $31^2$. Any threshold valid for all pairs would have to be at least 31.

The search removes all prime factors shared with the discriminant or a term $U_{n/p}$ for a prime $p\mid n$, by taking gcds until coprime. To see why this suffices, a prime dividing $U_n$ is coprime to $Q$. Outside the discriminant its first index is the multiplicative order of the reduced root ratio, hence divides $n$. Any proper divisor of $n$ divides at least one $n/p$. The remaining part is a square exactly when there is no witness.

## What to check first

1. In [the height proof](heights.md), check the square class when the trace polynomial has odd degree, then the dependence on the degree in the effective estimate. The [alternate Fourier argument](fourier/smooth.md) is narrower, but its nonvanishing lemma may have uses beyond the height proof.
2. In [the doubled conductor proof](four/split.md), check the reference sign and the lifts of the parity witnesses in the extra-prime case.
3. In [the all-odd proof](even/all-odd.md), check the signed four-term relation before reducing modulo two, then the divisibility required at a single prime level. The [independent quarter-interval argument](even/split.md) covers many subfamilies without the weighted paths.

## Reproduce the checks

Run from this directory with Python 3.10+, SymPy and a C++17 compiler. The tests below use exact arithmetic. The [Lean instructions](../lean/README.md#reproduce) cover the machine proofs.

~~~sh
python3 scan.py
python3 check_heights.py
python3 four/check.py
python3 even/check.py
python3 even/pairs.py
g++ -std=c++17 -Wall -Wextra -O3 even/verify.cpp -o /tmp/quarter-check
/tmp/quarter-check
python3 fourier/verify.py
~~~

Compare with the [height checks](heights.txt), [doubled conductor checks](four/check.txt), [quarter symbols](even/check.txt), [pair identities](even/pairs.txt), [integer certificate](even/verify.txt) and [Fourier diagnostics](fourier/checks.txt). The finite computations test identities and examples. They cannot establish the infinite conclusions by themselves.
