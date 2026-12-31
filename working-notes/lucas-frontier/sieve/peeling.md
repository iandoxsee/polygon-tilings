# How a missed index would have to grow

**Research draft for review.** Ian Doxsee used Astra 6.3 extensively. We use $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$. A witness is a prime outside $P^2-4Q$ first dividing at $n$ with odd valuation. [Granville, §7](https://arxiv.org/abs/1212.6306) asks for a witness at every sufficiently large index for fixed coefficients. The unrestricted question remains open.

Write $n=2^a m$ with $m$ odd. Assume $P,Q$ are nonzero coprime integers and $P^2>4Q$. Let $\operatorname{sf}_o$ denote the product of odd primes of odd exponent.

| Row | Coefficients | $D$ | Domain of the sign test |
|---|---|---|---|
| A | $4\mid P,\ Q>0$ | $\operatorname{sf}_o(Q)$ | all $a$ |
| B | $P\equiv2\bmod4,\ Q<0,\ Q\equiv1\bmod4$ | $\operatorname{sf}_o((-Q)(P^2/4-Q))$ | all $a$ |
| C | $P\equiv2\bmod4,\ Q<0,\ Q\equiv3\bmod4$ | same as B | $a\ge2$ |
| D | $P\equiv2\bmod4,\ Q>0,\ Q\equiv3\bmod4$ | $\operatorname{sf}_o(Q)$ | all $a$ |

The test applies at $n\ge13$, $m>3$. The [first three rows](common-quarter.md) and the [fourth row](critical-quarter.md) are separate written arguments. The fourth adds 96,980 signed pairs to the partial results among the 787,848 previously unresolved real pairs with even $P$ and odd $Q$ in the [census](../census/). The first three already reached 390,772. These counts measure access to a test or progression. The count for complete tails is unchanged.

## 1. Two tests together give an effective bound

Fix row A or B. Write $B$ for the largest prime of $mD$, and let
$$
 C_D=\sum_{\ell\mid D,\ \ell\ {\rm prime}}2^{v_2(\ell^2-1)-3}.
$$
For $m>1$ and $n\ge13$, a missing witness forces
$$
 n < (16+8 C_D B)\prod_{\substack{3\le p\le B\\p\ {\rm prime}}} B^{p-1}.
$$
Indeed, the [last-digit bound](last-kernel.md) gives $p^b<B^{p-1}$ at every $p^b\parallel m$. For $m=3$ this follows directly. The [dyadic bound](dyadic-budget.md) gives $2^a<16+8C_D B$ because $2^{v_2(p-1)}\le B$. This also holds for $a<4$.

Consequently for fixed coefficients, any unbounded sequence of exceptions with $m>1$ requires
$$
 B\ge (1-o(1))\sqrt{2\log n}
$$
by partial summation over primes. The list of primes can grow. Pure powers of two from 32 onward have a [separate computer-assisted proof draft](universal.md).

Also $m$ must grow without bound. At every divisor $d$ with $\log d/\log m\to1$, the [rank bound](all-levels.md) forces at least $(1/2-o(1))\varphi(d)/2$ missing independent signs. These are simultaneous necessary conditions. We cannot yet prove that they contradict each other.

## 2. Delete a prime for every possible exponent at once

Suppose the odd prime factors of $m$ belong to a finite set $L$ and put $T=\{p:p\mid D\}$ over primes. For $p\in L$, test whether
$$
 \delta_2 \prod_{r\in (L\cup T)\setminus\{p\}}\delta_r\,T_p(y,u)
$$
is ever one, with the notation of [Common quarter](common-quarter.md). If it is, delete $p$ from $L$. Repeat with the smaller set. A prime in $T$ remains a multiplier for other tests even if deleted from $L$.

**Why deletion works.** If $p\mid m$, substituting $x=(m/p)y$ projects onto $p$. The odd interval multiplier $m/p$ reduces to the same quarter by reflection. Multiples of the other index primes are removed by inclusion-exclusion, once per prime. At $p$ the summand already omits multiples of $p$. Every unit at $p$ lifts by CRT. Thus the projected multipliers besides 2 are exactly
$$
 (\operatorname{supp}(m)\cup T)\setminus\{p\}
$$
without repetitions. This works even for $p^2\mid m$. A vanishing function stays zero under additional differences. Therefore a positive test with **all** candidates excludes $p$ from every missed $m$ still possible.

**How the calculation is certified.** [audit_peel.py](audit_peel.py) uses a primitive root $g$ at $p$ and chooses $u$ to be its odd lift. Index folded units by $g^i$, with exponents modulo $(p-1)/2$. Put $Q_i=[p<4(g^i\bmod p)<3p]$ and $E_i$ equal to the XOR of the parities of the least residues of $g^i$ and $g^{i+1}$. This last bit is the difference of floors for the odd multiplier $u$, by reducing the numerators modulo odd $p$. Both words respect folding. The coefficients of
$$
 \left(\sum_i Q_i X^{-i}\right)\left(\sum_i E_i X^i\right)
 \pmod{2,\ X^{(p-1)/2}-1}
$$
are $T_p(g^k,u)$ at exponents $k$. Each difference adds a rotation of this word to itself. Reversing a shift changes the answer only by a rotation. A nonzero word suffices.

![Deletion for D equal to three and the remaining tests](peeling.svg)

## 3. An infinite example with a small final check

**In rows A, B and D with $D=3$, every $n\ge21$ with all prime factors at most 10,000 has a witness**, subject to the linked proof drafts. No bound is imposed on the number of times a prime occurs. We first handle indices from 31 using three earlier computer-assisted base cases, then lower the threshold.

Start with the 1,228 odd primes through 10,000. The descending pass leaves 61 candidates. Repeated simultaneous passes give 42, 27, 14, 9, 6, 5, 4, 3 and finally 2. Only 3 and 5 remain. Neither can repeat in a missed odd part because $5^2\not\equiv1\bmod9$ and $3^4\not\equiv1\bmod25$. The four possibilities are $1,3,5,15$. At 15 the sign test succeeds with $x=1,u=7$. The other three require a separate argument.

| Odd part | First possible index from 31 | Prior result used |
|---:|---:|---|
| 1 | 32 | 32 and doubling |
| 3 | 48 | 48 and doubling |
| 5 | 40 | 40 and doubling |

These are the [universal bases](universal.md), which pass to every doubling by sampling. For $(4,3),(2,-3),(10,3)$ the script also checks $16,20,24$ directly, giving the same conclusion from **13**. It removes all prime factors shared with the discriminant or any $U_{n/p}$ for primes $p\mid n$, then checks the remainder is nonsquare. Strong divisibility makes this sufficient. A sign miss alone is never a counterexample.

The 10,000 limit applies only to this computed certificate. For a largest prime above the coefficient primes, [the sparse argument](sparse-quarter.md) gives a separate sufficient criterion with no numerical cutoff. It allows arbitrarily many smaller factors. Neither argument proves that every large prime is removable.

### Smaller starting indices

For these same rows with $D=3$, one has $3\mid Q$. In B, the positive odd integer $-Q$ is three modulo four and coprime to $P^2/4-Q$, so its squarefree part must be 3. After the first two checks below, the only remaining index from 13 in these rows is **20**. For $|Q|=3$ it too can be removed, uniformly in $P$.

Here are direct proofs for the small indices. Write $V_j=\alpha^j+\beta^j$ for the roots of the recurrence and $C_n=\Phi_n(\alpha,\beta)$ for the homogeneous cyclotomic factor. Recall the [order calculation](return-rank.md#1-locate-the-old-factor). A prime of $C_n$ outside the index gives a first divisor outside the discriminant with its exact valuation. In the three cases below a failure therefore forces a square after removal of any index primes.

* At 16, $C_{16}=V_8$. Repeated squaring via $V_{2j}=V_j^2-2Q^j$ gives $V_8\equiv2\bmod4$ and $V_8\equiv1\bmod3$. Hence $V_8/2$ is two modulo three and cannot be square.
* At 24, $C_{24}=V_4^2-3Q^4$ is odd and one modulo three. If it equals $Y^2$ then $(V_4-Y)(V_4+Y)=3Q^4$. The two positive odd factors are coprime since $V_4$ is prime to $3Q$. The one prime to 3 must be a fourth power, hence one modulo three. But their sum is $2V_4\equiv2\bmod3$.
* At 20 and $|Q|=3$, put $V=V_2=P^2-2Q\ge10$. Then $C_{20}=V^4-45V^2+405$ is odd and one modulo three. Even if the index prime 5 occurs, $5Y^2$ is impossible modulo three. A square $Y^2$ gives $(2V^2-45-2Y)(2V^2-45+2Y)=405$. Both factors are positive, with average at least 155. The only such pair is $1,405$, which gives $V^2=124$.

These calculations use the same prime-factor restriction on $n$ only for the other indices. In particular **for every even $P$ coprime to 3 with $P^2>12$ and $Q=3$**, the proposed range starts at 13.

## 4. A single prime has to account for every repetition

Here is a sharper bound when large primes tend to repeat. Write $m=RN$ where $R$ contains just the primes occurring **exactly once**, and $N$ is the product of all the remaining prime powers. Let $K=\operatorname{rad}(N)$ and suppose $N>1$. Let $S$ contain the primes of $D$ absent from $m$. Set $M=\operatorname{lcm}_{p\mid K}(p-1)$. All products and least common multiples in this section run over primes.

The [simultaneous last-digit argument](mixed-digit.md#5-what-this-buys-in-the-common-quarter-test), using [the single-prime argument](last-kernel.md) when $K$ is prime, implies the following simple necessary condition for a sign miss. There must be a **single prime** $\ell$ in $S$ or dividing $R$ with
$$
                      N\mid\ell^M-1.
$$
Indeed at every $p^b\parallel N$ the prime-to-$p$ part of the order divides $p-1$. The $p$-part divides $M$ by the simultaneous condition (7). This also gives the usually more useful bound
$$
 b\le v_p(\ell^{p-1}-1)+v_p(M)
$$
by lifting the exponent, as $p$ is odd. The same prime must work in each of these inequalities. The converse is not asserted.

For example take $m=3^2\cdot11^2=1089$, $S=\{19,241\}$. Here $M=10$. Neither 3 nor 11 divides $M$. Each separate test has a possible explanation, yet no column in the table works for both rows.

| Required remainder 1 | $\ell=19$ | $\ell=241$ |
|---|---:|---:|
| $\ell^2\bmod9$ | **1** | 4 |
| $\ell^{10}\bmod121$ | 89 | **1** |

Thus the sign test must succeed. Direct evaluation confirms this with $x=1,u=5$. This example occurs in row A with $P=140$, $Q=19\cdot241$.

**Consequence for size.** Fix coefficients in row A or B and fix $T\ge3$. Assume the odd primes occurring exactly once in $m$ and the missing primes of $D$ are all at most $T$. For $N>1$ a miss now gives
$$
 m\le R M\prod_{p\mid K}(\ell^{p-1}-1)
 \le R\prod_{p\le B,\ p\ \mathrm{odd}}(p-1)T^{p-1}.
$$
Here $B$ is still the largest prime of $mD$. Along any unbounded sequence of exceptions with $m>1$, the dyadic bound forces $B\to\infty$. Since $R$ stays bounded we eventually have $N>1$. The log of the extra product of $p-1$ is $O(B)$ by the prime number theorem. The logarithm of the dyadic part is $O_D(\log B)$. Hence
$$
 \log n\le(\log T+o(1))\frac{B^2}{2\log B},
 \qquad
 B\ge(1-o(1))\sqrt{\frac{\log n\,\log\log n}{\log T}}.
$$
For the inversion, §1 gives $2\log B\ge\log\log n+O(1)$. This improves §1 for fixed $T$. It allows arbitrarily many repeated primes of growing size, with arbitrary exponents from two onward. If there are no outside primes at all, even a single repeated prime rules out failure by the simultaneous argument. No part of this last section treats a wholly squarefree odd part.

## Verification and dependencies

Run the six Python scripts linked here and in the companion notes using Python 3.10 or later with assertions enabled. Only the deletion script needs SymPy. [QuarterDescent.lean](QuarterDescent.lean) proves the doubling sign obstruction for odd $m$ with at least two distinct prime factors or $m=3^b$, $b\ge2$. Its witness theorem takes arithmetic orthogonality as a hypothesis. [HalfSignature.lean](HalfSignature.lean) checks the dimension bounds under explicit linear hypotheses. [OneExponent.lean](OneExponent.lean) proves the common-exponent divisibility given the local order bounds, coprimality and the common multiple in §4. See the [Lean 4.24.0 output](half-signature-lean.txt). In the [Lean project](../../lean/), build FirstPrimes.QuarterTwoThree, then use lake env lean -DwarningAsError=true on all three files. The new Lucas results remain written drafts for independent review.

