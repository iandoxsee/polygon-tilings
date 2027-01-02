# Which result would actually exclude a single exception?

[Simultaneous stress test](balance35.md) · [Exact curve and global test](disk35.md) · [Checks](reset35-checks.txt) · [Replay](check-reset35.sh)

**The universal claim above 30 remains open.** The main change is that we can give a mathematical reason to stop pursuing several improvements together. A common family defeats them simultaneously. This round adds no indices to the census.

## Start with the decision we need

Take nonzero coprime integers $P,Q$ with $P^2\ne4Q$ and $P^2\ne Q$. Set $U_0=0,\ U_1=1,\ U_{j+2}=P U_{j+1}-Q U_j$. The goal at $n>30$ is an odd prime outside the discriminant $P^2-4Q$ which first divides a positive-index term at $n$ and occurs there to odd multiplicity. Define
$$
 O=\operatorname{lcm}_{p\mid n,\ p\ {\rm prime}}|U_{n/p}|,\qquad
 L=|U_n|/O,\qquad T=L/\gcd(n,L).
$$
The [admissibility check](Admissible27.lean) and [layer proof](Audit27.lean) give an exact decision. **Failure means $T$ is a square**, including 1. For a prime index $p$ with positive discriminant and $p\nmid P^2-4Q$, this already requires excluding $U_p=m^2$. An odd prime index makes $U_p$ positive for real roots and $U_1=1$ removes the old part. The rank law excludes the correction here.

Three levels of existing evidence should be kept separate.

* The [effective tail](effective-granville.md) and [coefficient box](finite-box.md) give a finite decision for the unrestricted problem. The Lean theorem [correct](FiniteLucas.lean) identifies the value the decision must have for success. Evaluating it is far beyond current reach.
* [Sampling](AboveThirty.lean) leaves squarefree indices and 28 repeated bases below the tail. The [earlier drafts](../sieve/through-thirty.md) and subsequent [census](index-census.md) give substantial additional coverage. The census lists all 970 indices from 31 through 1,000, including all 158 primes, using paper and computer-assisted arguments subject to review. A proof for a fixed set of prime factors propagates to infinitely many powers. It leaves the addition of an arbitrary new prime unresolved.
* The work below checks the logical reach of proposed methods. We replayed the two new modules only. We have not re-certified the census or the whole earlier Lean development.

## What the earlier work already gave

I had credited too much qualitative coverage to the recent repetition bounds. The [three-trace argument](../sieve/trace-height.md) already proposed effective finiteness when the allowed prime divisors of both $n$ and $Q$ are fixed, uniformly in $P$. The [balanced Padé](../sieve/balanced-pade.md) and [complex Padé](../sieve/complex-pade.md) arguments also exploit repeated factors. [Rounding](repeat34.md) gives a useful explicit inequality independent of $P$ in its branch, and [support](support34.md) gives another bound. Neither addresses arbitrary squarefree indices through repetition.

| Tool | What still allows one exception |
|---|---|
| [Recovery](signed-lift.md) and [the 30,031 threshold](angle33.md) | A residue can determine a unique small pair. It can even lift through the square of its modulus while leaving a cofactor. Uniqueness permits one pair. |
| [Degree margin](margin29.md) and [pressure](pressure.md) | The margin under its size hypothesis holds even on successful pairs. The failure-specific lower bound needs an opposing upper bound for the radical ratio on the same trace triple. |
| [Counting on curves](margin33.md) | A power of height with a very small positive exponent still permits one point. Even finiteness at fixed index permits one. |
| [Primitive-prime restrictions](degree34.md) | A positive density of detecting primes need never be visited by a particular term on density grounds alone. Completely split primes can evade the restriction. |
| [Jacobi tests](audit34.md) and [local square tests](../sieve/local-limits.md) | Earlier examples already passed prescribed local tests, including tests of individual factors. The adaptive test still needs a proof of a hit on every input. |

## A joint failure of the proposed shortcuts

The [construction](balance35.md) works for any finite collection of indices and any prescribed finite set of test primes. It gives infinitely many common pairs. Each of the six numbers $Q,P^2,P^2-Q,\ldots,P^2-4Q$ splits into two coprime factors of comparable size, with arbitrarily many distinct primes available in every row. The normalized gap $\eta$ in the [height inequality](../sieve/gap-theorem.md) satisfies $H\eta^2\to0$ in all six rows, where $H$ is logarithmic height. Even an arbitrarily small fixed positive upper bound on this quantity would allow these pairs.

For each index one integer can also match all applicable sign congruences simultaneously up to total order $h$ with $2h<\varphi(n)/2$, and its relative error as an approximation to the true root tends to zero. Yet a fresh prime occurs exactly once at each index. This rules out an incompatibility based solely on those balances, prime counts, local tests and that precision range. It leaves room for restrictions on exact roots, higher precision and correlations between assignments.

For example, in the [independent recurrence check](balance35.py) at 165 the same root candidate passed all six moduli cubed. Their product had 234,421 bits, the layer had 520,955 bits and the relative error was below $2^{-26055}$. The prime 331 first appeared at 165 and occurred exactly once. At prime index 31 the test used just the seventh power of $Q$. These are tests of the proposed inference, not evidence about the frequency of exceptions.

## One decision before further expansion

The [exact rational curve](disk35.md) retains the restriction that the numerator of $x=P^2/Q$ be a square up to sign. For all squarefree $n>30$, reduction at three needs only four possible residues of $x$, including infinity. A global bound on the directions supplied by rational divisor classes could exclude a whole residue at once. The proposed test already fails automatically on one sheet at 42 because known points supply all directions. This is a failure of the test itself.

**First target.** For arbitrary primes $p>30$ on the positive uncorrected branch with $3\mid Q$, use the curve $C_1$ of the note. Both points at infinity are rational. Thus the global space in the infinity test needs no auxiliary local vectors. In the indicated coordinates, decide whether
$$
 (0,\ldots,0,1)\notin
 \left(\operatorname{span}_{\mathbb Q_3}\log J(\mathbb Q)\cap\mathbb Z_3^g\right)\bmod3 .
$$
Indeed $1/x=Q/P^2$ is divisible by three, and the last differential alone has nonzero constant term in this parameter. Proving the displayed separation uniformly would exclude every such pair with no height cutoff. This is a benchmark for a method, not a reduction of the whole conjecture to this branch.

First look for the forbidden direction in the saturated span from known points. If it occurs, the proposed uniform criterion fails. If it does not, the next necessary input is a proven **upper** space for the full rational group, for example by descent, including control of any missing rank. More lower bounds from known points or more examples of favorable local directions cannot substitute for it. Only a proof of separation would justify expanding this strategy to the other residues, signs, corrections and composite indices.

[Balance35.lean](Balance35.lean) and [Disk35.lean](Disk35.lean) check 13 algebraic statements behind these arguments. The global arithmetic and the infinite construction remain paper proofs. The [second Python check](disk35.py) verifies the trace polynomial at 42 and the cubic term in the local test on sample inputs.
