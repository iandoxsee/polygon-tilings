# From one sign interval to global square tests

**Proof draft.** Suppose the [sign sieve](spacing.md) has reduced the possibilities to its reference interval. One extra unit detects the parity missing from that comparison, even for repeated factors. It either rules out a return of an old prime, or in one specific case forces a return. This allows comparison of conjugates outside the inertia group.

The [computations below](#3-extending-the-universal-positions) also extend the proposed universal witness range through **606**. These depend on the earlier descent arguments and the indicated rank checks. The general parity lemma alone does not establish the full witness claim.

![A unit from the largest prime detects the missing parity.](matched.svg)

## 1. The parity of a returning prime

Let $P,Q$ be coprime nonzero integers with distinct characteristic roots of nontorsion ratio. Take $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. A witness first divides the sequence at the specified index, lies outside $\Delta=P^2-4Q$ and occurs to odd order.

Let $N=Mq^e$ be odd, $q$ its largest prime divisor, $e=v_q(N)$ and $M>1$. For $n=N,2N$ respectively let $s=1,-1$. Use
$$
 K=\mathbb Q(\zeta_N)^+,\qquad \eta_i=\zeta_N^i+\zeta_N^{-i},\qquad
 D_i=P^2-2Q-sQ\eta_i.
$$
Suppose $Q\not\equiv2\bmod4$. Put $c=0$ if $PQ$ is even, otherwise take $c=\pm1$ with $c\equiv sQ\bmod4$. Write
$$
             \lambda_i=1+c\eta_i,\qquad Z=D_1/\lambda_1 .
$$
Say that the signs match if $Z$ has constant sign at its real embeddings. This means exactly the two exterior intervals if $c=0$, or the common prefix with the reference $-c$ at the other two centers, as in [the sign comparison](spacing.md#3-from-a-missing-lucas-witness-to-a-target-vector). In the latter case the reference is strictly between the extreme traces.

**Lemma.** Assume that the signs match. Then absence of a witness implies that $Z$ has even valuation at every finite prime. In particular, it implies
$$
 q\mid C_n
 \quad\Longleftrightarrow\quad
                   M=3\text{ and } c=1. \tag{1}
$$
Here $C_n=N_{K/\mathbb Q}(D_1)$ is the rational cyclotomic factor.

**Proof.** The [local calculation](spacing.md#3-from-a-missing-lucas-witness-to-a-target-vector) gives the following facts about $Z$ at a failure.

* All finite valuations off $q$ are even. At two, $Z$ is a unit congruent to a square modulo four after multiplication by one common sign.
* At most one prime above $q$ divides $D_1$, and if it exists it has residue degree one, since $D_1$ prescribes a prime-field reduction for the integral generator $\eta_1$.
* The factor $\lambda_1$ is a unit except for $M=3,c=1$. In that case $K$ has just one prime above $q$, totally ramified. Indeed inertia acting on $\zeta_{q^e}$ and fixing $\zeta_3$ has order $\varphi(q^e)=[K:\mathbb Q]$ in the real group. Also $1+\eta_1=\zeta_N^{-1}(1-\zeta_N^3)/(1-\zeta_N)$ has valuation one there. The numerator factor is a prime-power uniformizer and the denominator is a unit.

Choose a positive odd integer $r$ nonsquare modulo $q$. The real unit
$$
 T=\zeta_q^{(1-r)/2}(1-\zeta_q^r)/(1-\zeta_q)
$$
has two useful properties. Its norm from $K$ is positive since $[K:\mathbb Q(\zeta_q)^+]=q^{e-1}\varphi(M)$ is even. At every prime over $q$ its residue is $r$, by the geometric sum. This is the same lower-conductor test underlying [the two-prime equations](firststrip.md#1-why-the-local-equations-hold).

Apply quadratic Hilbert reciprocity to $T$ and the signed adjustment of $Z$. At the real places the combined contribution is trivial because the signs match and the norm of $T$ is positive. At the dyadic places the signed class is unramified or split, and $T$ is a unit. The odd places away from $q$ contribute trivially by even valuation. At the only possible place over $q$ with nonzero valuation, the residue degree is one. The local bit is therefore exactly the valuation parity, since $T$ reduces to a nonsquare. It must vanish.

To pass from parity to (1), note that any positive $q$-valuation of $D_1$ is one. Indeed the reduced root ratio has order $H=n/q^e>2$. Thus $q\nmid Q\Delta$ and the quotient of the roots is a unit in an unramified local extension. At $q$ the valuation of its $Hq^e$th power minus one exceeds that for $Hq^{e-1}$ by exactly one, by binomial expansion. In the cyclotomic factorization of the quotient only the factor at $Hq^e$ can contain $q$ by the reduced order, as in [the return argument](return-rank.md#1-locate-the-old-factor). This uses no assumption at the real places. Now (1) follows by subtracting the valuation of $\lambda_1$.

## 2. Consequences and limitations

When $M=3$, every reduction of $\eta_1$ above $q$ equals $-1$. Thus (1) requires
$$
                  q\mid P^2-(2-s)Q\quad\Longleftrightarrow\quad c=1.
$$
This excludes the entire matched cell whenever the test fails. For instance at $s=1,c=1$ and fixed coefficients, only prime divisors of the nonzero integer $P^2-Q$ remain. When $M>3$ a return of $q$ at a matched cell always yields a witness, for either root type.

**An infinite example inside the remaining cell.** For every prime $q\ge5$, $e\ge1$ and $N=3q^e$, take any odd $P\ge N$. There is a witness in each of these families:
$$
 n=N,\quad Q=P^2+4,\qquad\text{or}\qquad
 n=2N,\quad Q=(P^2-4)/3,\quad 3\nmid P.
$$
Indeed $P,Q$ are coprime, $c=1$ and $z=-1-4/Q$ in both cases. The discriminants are negative and the nonintegral rational trace of the root ratio excludes torsion. The distance $4/Q$ is at most $12/(N^2-4)<2\pi/N$. By the mean value theorem $-1-\eta_{N/3+1}\ge 2\pi/N$, since the sine stays above $1/2$ from $2\pi/3$ to $2\pi/3+2\pi/N$ for $N\ge15$. The reference index $N/3$ is a nonunit. The signs therefore match, yet the required divisibility is impossible since $P^2-(2-s)Q=\pm4$. This deduction uses no finite coverage bound.

Whenever the sieve proves that a failure forces matching signs, this conclusion needs no angular hypothesis. This includes the [verified conductors](spacing.md#4-testing-complete-coverage) through 15001. Outside that range the proof here still applies to the specified cells.

Moreover every conjugate quotient $\sigma Z/Z$ is totally positive with even valuations and square modulo four at two. Hence it is square if the ordinary class number is odd, by the ordinary Hilbert class field theorem. Without that hypothesis, for a multiplier of odd order it suffices to check the [relative sign and digit rank](orbit_index.md#2-the-square-test) on the moving part when the hypotheses of that test apply. No restriction that $\sigma$ fix the places over $q$ is needed for this **initial** comparison. Subsequent Kummer coordinates on the descent curve still require their own valuation argument. Even when all the quotients are square one needs further work at the centers.


## 3. Extending the universal positions

**Computer-assisted corollary.** Assume the earlier arithmetic proof drafts, including the [coverage through 500](twelve.md). Then every index from 31 through 606 has a witness for every admissible sequence. More generally, let $N$ be any odd squarefree integer from 501 through 603. Every index
$$
                  2^a \prod_{p\mid N}p^{b_p},\qquad a\ge0,\ b_p\ge1,
$$
has a witness. Unlike the parity lemma, this includes $Q\equiv2\bmod4$.

Here is where the global obstruction enters. Four adjusted factors with common square class give a point on a quartic curve. The parameter of that point must be close to a known center at two. The [four-conjugate descent](half.md) uses global halves to reduce arbitrarily close approaches to a single depth and then checks that depth. But sometimes the global units are not distinguished by their signs and first digits. The fallback uses two orbits of factors and works only with classes that move under a chosen odd-order symmetry.

There are 15 prime and 26 composite odd squarefree integers in this range. Except for the five below the [prime](half.md) and [composite](composite-halves.md) quartet tests pass in their **first** permitted quartet in all nine columns. The hypotheses on conductor, twists and denominator valuations there are unchanged. In detail the programs check full joint unit rank, the initial sign comparison, injectivity for the two-descent, and the local tests at every relevant depth. In particular this part does not require an extrapolation from previous conductors. The 14 successful prime and 22 successful composite rows suffice at $N$ and $2N$, with no exceptions for noncentral rational parameters.

### The five two-orbit calculations

Use the [relative regulator](orbit_index.md#1-a-relative-regulator) and the [two-orbit criterion](twelve.md#5-descent-and-verification). With $d=\varphi(N)/2$ choose an order-$r$ multiplier $\tau$ acting only at the displayed prime $q$. Choose the second multiplier $b$ of order $H$ acting only at $q$ except at 511, where it acts only at 7.

| $N$ | $d$ | $q$ | $\tau$ | $r$ | $b$ | $H$ | First moving rank | Second moving rank |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 505 | 200 | 101 | 36 | 5 | 16 | 25 | 160 | 192 |
| 511 | 216 | 73 | 8 | 3 | 74 | 3 | 144 | 144 |
| 545 | 216 | 109 | 281 | 3 | 16 | 9 | 144 | 192 |
| 547 | 273 | 547 | 9 | 7 | 46 | 13 | 234 | 252 |
| 589 | 270 | 31 | 191 | 3 | 20 | 15 | 180 | 252 |

For clarity we give the precise arithmetic interface.

* At the composite rows the sign sieve gives matching signs and eliminates the twice-odd case. By §1 every adjusted quotient therefore has even valuations. The programs independently check the prefixes via the moving unit test under $\tau$. At the prime 547 use that prefix test directly, since the place over 547 is unique and taking ratios always cancels its valuation. The [prime relative index proof](orbits.md#1-a-relative-square-test) applies to the odd-order multipliers there as well.
* In each case the joint ranks in the table are $d-d/r$ and $d-d/H$. The sign and digit maps are therefore injective on the respective moving classes of even valuations by [the relative square test](orbit_index.md#2-the-square-test). The two quotients $Z/\tau Z$ and $Z/bZ$ are moving under the respective multiplier by telescoping. Their signs and digits vanish, so both are squares. Consequently the $2r$ factors at the indices $\tau^j,b\tau^j$ for $0\le j<r$ have a common square class.
* For the subsequent descent all twists are units. A collision between two distinct traces at an odd prime $v$ requires $v\mid N$ and equality of the indices up to sign modulo $N/v$. The programs check $\tau\equiv\pm v^j\bmod N/v$ at each possible collision, so $\tau$ fixes the corresponding places. This is automatic at 547. Thus the later valuation condition holds by [the same fixed-place argument](twelve.md#5-descent-and-verification). The center and candidate are fixed by $\tau$ since their abscissas are rational and $r$ is odd.

The genus is $g=r-1$. Put $h_2$ equal to the number of dyadic places. The following ranks hold for all four twists at each conductor.

| $N$ | $h_2$ | Global image | Local torsion | Tangent | Extra center columns |
|---:|---:|---:|---:|---:|---:|
|505|4|1440|32|768|3|
|511|24|720|96|336|23|
|545|12|720|48|384|11|
|547|1|3042|12|1626|0|
|589|3|900|12|528|2|

These attain the required values $(2g+1)(d-d/r)$, $2g h_2$, $gd-2g h_2$, $h_2-1$. In the terminology of the [two-orbit verification](twelve.md#5-descent-and-verification), the deep and applicable shallow directions are all rejected by the matrix, except as follows. At 511 all shallow inputs fail the Artin–Schreier test. At 589 only the deep infinity test requires the global matrix, and the remaining directions fail locally. The even-$P$ center has no shallow input. Thus the descent excludes all noncentral possibilities. The centers themselves are incompatible with the original coefficients and nontorsion hypothesis.

Finally [sampling](index-reduction.md) gives all exponents. An index up to 606 whose odd squarefree support is not new is checked by the existing [base bookkeeping](count_bases.py), including the small supports where the exponent matters. For clarity the earlier inputs are [the small bases](through-thirty.md), [the last four](last-four.md), [the prime table](half.md), [the exceptional prime orbits](orbits.md) with [the second tangent](curvature.md), and the two composite tables [here](composite-halves.md) and [here](twelve.md). At 605 the support is 55. Every even index from 502 to 606 has odd squarefree support at most 303 and uses these earlier bases. Each new odd support is checked at both $N$ and $2N$ to obtain all exponents, not only to extend the contiguous range.

### Reproduction

Run `python3 audit_606.py` with Python 3.10 or later. The [driver](audit_606.py) invokes two implementations for every row. Individual supports can be selected, for example `python3 audit_606.py 505 511 545 547 589`. The two-orbit implementations are [the trace power basis](twelve.py) and [the separate dyadic fields](audit_twelve.py). They now interpret congruence to one modulo one correctly at a prime conductor. The second implementation also allows more candidate traces to isolate a dyadic component and precomputes square roots of the power basis, checking them by squaring. The audit shares the underlying mathematical descent. It is not a separate proof of the descent criterion.

These arguments have not been checked end to end in Lean. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with proofs, calculations and exposition.
