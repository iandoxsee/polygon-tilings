# Two independent exponents for complex roots

**Proof draft for adversarial review.** Take coprime nonzero integers $P,Q$ with $P^2<4Q$ and nontorsion root ratio. Write $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. A witness at $n$ is a prime outside the discriminant which first divides the sequence at $n$ and has odd valuation there.

**Proposed theorem.** For every such sequence, every index
$$
 n=2^b p^a,\qquad p\text{ any odd prime},\quad a\ge1,\quad b\ge0
$$
has a witness if $n>13Q$. The bound is independent of all three index parameters. The earlier [height argument](free-prime.md) allowed a slowly growing multiplier of a prime or a small radical. Those bounds alone do not handle $p^2$ as $p$ grows.

The new step is a descent from $n$ to $n/2$ followed by a test for a wrong choice of half. The first descent gives two possible sign patterns. If the choice is wrong, the discrepancy at half the conductor projects to a prefix that would be invariant under multiplication by four. Its response to inverse powers of two rules this out.

![Doubling identifies two possible intervals. The next sign test distinguishes them.](mixed-binary.svg)

## 1. The elementary obstruction

Let $p\ge7$ be prime, $s=\lfloor p/3\rfloor$, $t=\lfloor p/6\rfloor$, $T=(p-1)/2-s$, so $p=6T+\epsilon$, $\epsilon=\pm1$. On the nonzero residues modulo $p$ put
$$
 J(y)=[p<3(y\bmod p)<2p],\qquad P_k(x)=\sum_{j=1}^k J(jx)\pmod2.
$$

**Lemma.** $P_s$ is not invariant under multiplication by four. The sum on the odd positions through $s$ is not invariant under multiplication by two.

For the second assertion there are $T$ such positions. Their sum is zero at 1. If $T$ is odd use $1/2$, which selects every odd position in the lower third. Otherwise use the [odd-block count](thirds.md) with $d=4\cdot2^{v_2(T)}$. The $T$ positions comprise an odd number of blocks of $d/4$ consecutive odd positions, each of odd weight at $1/d$.

For the first assertion, a useful transposition identity is
$$
 P_s(x)+P_s(2x)=s+t+P_t(x^{-1})\pmod2.
$$
Indeed write $B_c(y)=[\min(y\bmod p,-y\bmod p)\le c]$ on nonzero residues. We have $B_s=1+J$ and $B_t(y)=1+J(y)+J(2y)$ modulo two by splitting the circle at the sixths. Count pairs $1\le j\le s$, $1\le k\le t$ with $xj=\pm k\bmod p$. Counting by $j$ gives $s+P_s(x)+P_s(2x)$ modulo two, while counting by $k$ gives $t+P_t(x^{-1})$. If $P_s$ were invariant by four the left side of the identity would be invariant by two, contradicting [dyadic separation](dyadic.md) for the nonempty proper prefix through $t$.

**Lean scope.** [PrefixTranspose.lean](PrefixTranspose.lean) checks the double count, interval identities, period transfer and its contrapositive for residues doubled up to sign. Use the group of units modulo sign in this application. The formal statement takes a finite commutative group with such a representative map and the nonperiod of the shorter prefix as inputs. The [dyadic extension](dyadic-lean.md) constructs the group on squares, supplies the shorter-prefix input and proves the contradiction from doubling invariance for both cutoffs at primes at least seven. The Lucas arithmetic and the small primes remain separate. Run `bash verify_transpose.sh | diff - transpose-lean.txt` with the project Lean environment. [Recorded output](transpose-lean.txt) lists five declarations.

## 2. What doubling leaves undecided

First suppose $Q\not\equiv2\pmod4$ and $p\ge7$. Put $f=p^a$, $x=\arccos(|P|/(2\sqrt Q))/\pi$. At a missing witness we claim the following **exact** statement for $N=2^b f$, $b\ge2$. Among unit positions $1\le j<N/2$ the prefix $j<Nx$ is

* empty or full when $PQ$ is even,
* identical to $j<N/3$ when $PQ$ is odd and $Q\equiv1\pmod4$,
* identical to $j<N/6$ when $PQ$ is odd and $Q\equiv3\pmod4$.

Sample at stride two. The new coefficients are $P^2-2Q,Q^2$, the new angle fraction is $y=\|2x\|$ (distance to the nearest integer), and failure persists at $M=N/2$ since $2\mid M$ by [sampling](class-growth.md#6-repeated-primes-in-the-remaining-complex-family). For odd coefficients the sampled second coefficient is always 1 modulo four.

At $b=2$, the [prime-power result](lifted-digits.md) for the sampled sequence at $2f$ puts $\lfloor f(1/2-y)\rfloor$ at 0 or $(f-1)/2$ for even product, and at $\lfloor f/6\rfloor$ for odd product. Thus $My$ lies between two consecutive odd integers $f-2k-2$ and $f-2k$, with $k$ this floor. For $k=0$ the interval ends at $f$, a nonunit. For $k=(f-1)/2$ it ends at 1. For $k=\lfloor f/6\rfloor$ it contains $2f/3$. Therefore on odd unit positions below $M/2$, the prefix at $My$ is empty or full in the even-product case, and agrees with the one-third prefix in the odd-product case. At $b>2$ this is the induction hypothesis.

Since $Nx=My$ or $M-My$, reflection about $M/2$ now leaves just one additional possibility in each case. If $PQ$ is even this is the quarter prefix $j<N/4$. For odd product it is the other of the one-third and one-sixth prefixes. Reflection preserves unithood and the center $M/2$ is not a unit. Hence these statements remain exact at the ends.

## 3. Project the wrong choice

Suppose the additional possibility occurs. In the real field of conductor $N$ use the [arithmetic comparison](angle-lock.md#1-what-is-being-measured) directly at the top level, with $\xi=\zeta_N+\zeta_N^{-1}$ and $B=P^2-Q(2+\xi)$. The reference is 1 for $4\mid Q$, is $\pm(2+\xi)$ for even $P$, and is $-1-\xi$ or $-1+\xi$ in the two odd cases respectively. They agree with $B$ modulo four with the sign chosen as in the comparison. All are dyadic units, since the reduced root has order $f\ge7$ in characteristic two. No odd reference prime is possible, since the remaining order would have to divide six, whereas removing $p$ leaves a multiple of four. At failure the only possible odd valuation of $B$ is over $p$.

Take any positive odd $r\equiv1\pmod{2^{b+1}}$, $r\equiv3\pmod p$. Use all conjugates of
$$
 E_r(z)=z^{(1-r)/2}(1-z^r)/(1-z),\qquad z=\zeta_N.
$$
They reduce to 1 at $p$, since the remaining order is $2^b$. By quadratic Hilbert reciprocity the sign discrepancy for $B$ and the reference is orthogonal to all their signatures. Up to a constant this discrepancy is the quarter prefix in the even case or the interval $N/6<j<N/3$ in the odd case.

In the even case **add the translate by 3**. This preserves orthogonality and removes the constant. On $0<j<N/4$ the resulting indicator is $[j>N/12]$, since tripling crosses the quarter at $N/12$ and does not reach $3N/4$. It is unchanged by $j\mapsto N/2-j$ since both quarter indicators change. In the odd case the discrepancy is already unchanged by this reflection. Consequently both descend to the real field of conductor $M$, where on $0<j<M/2$ they are, up to constants,
$$
 [j>M/6]\quad(PQ\text{ even}),\qquad [j>M/3]\quad(PQ\text{ odd}).
$$
These are exactly the pairs over each embedding at $M$, also when $M=2f$.

The relative norm of $E_r(\zeta_N)$ is $E_r(\zeta_M)$, by multiplying over $z,-z$ and using $r\equiv1\pmod4$. Thus the descended discrepancy is orthogonal to its translated signatures. Sum the translates over the kernel of restriction from conductor $M$ to $p$. This replaces the unit by its relative norm to $p$, which up to an overall sign is
$$
 \frac{E_r(\zeta_p)}{E_r(\zeta_p^{1/2})}.
$$
Here $1/2$ denotes inversion modulo $p$. Indeed removing a repeated prime multiplies the geometric ratios over all lifts, giving the ratio below. Removing the last factor two omits the even lift and gives the displayed quotient. The remaining root-of-unity factor is real, hence a sign. Equivalently, use the product of $1-z$ over the lifts in both numerator and denominator. The exponent $r$ reduces to 3 modulo $2p$, so the translated sign bits downstairs at multiplier $u$ are
$$
 J(uj)+J(uj/2)
$$
up to a constant independent of $u$ and $j$. In fact the sign is positive in the norm formula. In a repeated odd-prime step the extra roots cancel by multiplying all lifts, and at conductor $2p$ substitute $z=-\zeta_p^{1/2}$, using $r\equiv1\pmod4$. Thus the full sum at $M$ vanishes by permutation.

Complement the discrepancy if needed. Put $c=6$ or $3$ in the two cases. For every nonzero $u\bmod p$ we have
$$
 W(u)=W(u/2),\qquad W(u)=\sum_{1\le j<M/c,\ j\text{ odd},\ p\nmid j}J(uj).
$$
Include all positions and subtract the even ones. Complete $p$-blocks cancel by reflection, and a remaining prefix of length $v>p/2$ folds to $p-1-v$. Since powers of two and $p$ are $\pm1$ modulo three, an upper bound $2^i f/3$ for $i\ge0$ always gives folded length $s$. An upper bound $f/6$ gives $t$. Therefore
$$
 W(u)=P_s(u)+P_s(2u)
$$
except when $M=2f$ and $c=6$, where $W(u)=P_s(u)+P_t(2u)$. In the first case invariance gives $P_s(2u)=P_s(u/2)$, contradicting §1. In the second, $2t\le s<2t+2$ so $W$ is the sum over odd positions through $s$, also excluded in §1. This proves the induction.

## 4. Repeated small odd primes

Take $f=p^a$, $p=3,5$ and $a\ge2$. We prove the same exact conclusion as §2 for $Q\not\equiv2\pmod4$. At $b=2$ the sampled test gives equality of prefixes on **unit positions** by [§6 of the digit proof](lifted-digits.md#6-including-bases-three-and-five). This suffices even if the integer cutoffs differ by one. Indeed $j\mapsto(f-j)/2$ bijects odd unit positions below $f$ with unit positions through $(f-1)/2$, reversing the comparison with $2fy$ into the complementary comparison with $f(1/2-y)$. The reference boundary is never a unit. Thus the same two choices remain after reflection.

This time project from $M$ to $f$, retaining all the digits. In §3 allow $r$ to run through **all** units modulo $2f$, still $1\bmod 2^{b+1}$. The same finite-place argument applies since $f>3$. When $p=3$ and $PQ$ is even replace the translate by 3 by the translate by **5**. Five times a position below $N/4$ is in the negative half of the quarter test precisely between $N/20$ and $3N/20$. Thus the descended masks to test on odd units $0<j<M/2$ are, up to complement,

| Condition | Mask |
|---|---|
| $PQ$ odd | $j<M/3$ |
| $PQ$ even and $p=5$ | $j<M/6$ |
| $PQ$ even and $p=3$ | $M/10<j<3M/10$ |

Write $Y$ for their counts modulo two in the opposite pairs of unit residues modulo $f$. The norm calculation of §3 pairs $Y$ with every signature of $E_r$ at $f$ plus its translate by inverse doubling. Their full sums vanish, so complements are immaterial. Since the translates of the individual signatures span all sign patterns by the same §6, $Y$ must be invariant by doubling. In fact 2 generates the units modulo $f$, by lifting its order modulo $p$ using $2^{p-1}\not\equiv1\bmod p^2$. So $Y$ must be constant.

Here is the contradiction. Except in the last two rows at $M=2f$, one has
$$
 Y(j)=C(j)+C(j/2),\qquad
 C(j)=\begin{cases}
 [\|j/f\|<1/3]&\text{first two rows},\\
 [1/5<\|j/f\|<2/5]&\text{last row}.
 \end{cases}
$$
The argument $j/2$ means division modulo $f$. To see this, count all positions then remove the evens. A full block of $f$ contributes twice per pair. Fold the two endpoints of the remainder about $f/2$. For thirds each power of two gives the same folded endpoint. For fifths the pair of endpoints multiplied by any power of two folds to the unordered pair $1/5,2/5$. In the first two rows $C$ is one at 1 and 2 but zero at $(f-1)/2$, so $Y(2)=0$ and $Y$ cannot vanish everywhere. In the last row $C$ differs at 1 and $f/3-1$. The group of opposite pairs has odd order, so $Y$ has even weight and cannot be identically one either.

For the two remaining masks at $M=2f$, use $1\le j<f/2$ as representative. If $p=5$, $Y$ selects odd $j<f/3$, distinguishing 1 and 2. If $p=3$, the odd representative below $f$ is $j$ or $f-j$, so $Y$ selects odd $j>f/5$ and even $j>2f/5$, distinguishing 1 and $(f-1)/2$. This completes the induction.

## 5. A single small odd prime

For $N=Bp$, $B=2^b\ge32$, $p=3,5$, $Q\not\equiv2\pmod4$, project the original discrepancy to the real field of conductor **$B$**. Write $Z$ for the parity counts in each opposite pair of odd residues modulo $B$. We claim $Z$ is constant.

Indeed no old odd prime can occur since $B>p+1$ and $B\nmid6$. Use the ratios of conjugates of $B_j/R_j$ in [the unramified comparison, §1](class-growth.md#1-from-failure-to-unramified-classes), where $B_j$ there denotes the conjugate of the Lucas factor, unrelated to our dyadic modulus. The ratios are 1 modulo four at two even when $p=3$ and the odd-product reference is a uniformizer. Apply reciprocity against every unit from conductor $B$. The projected discrepancy plus any translate is orthogonal to every such signature. By [full dyadic signatures](two-base.md) it vanishes, proving the claim.

At $B=32$ this gives the following complete list of possible last included units, writing 0 for the empty prefix.

| $p$ | constant reference | third | sixth |
|---|---|---|---|
| 3 | 0, 47 | 31 | 13 |
| 5 | 0, 79 | 53 | 23 |

To reproduce the table, start with one eight-bit word at zero. At each odd $j<N/2$ prime to $p$, toggle bit $\lfloor\min(j\bmod32,-j\bmod32)/2\rfloor$. Keep the empty and successive words equal to the reference word or its complement. These are precisely the prefixes asserted in §2.

For $B\ge64$ use §2 by induction. The two possible wrong discrepancies are the quarter and the interval between the sixth and third. The quarter projects to $C(j)+C(j/p)$ with $C(j)=[\|j/B\|<1/4]$, by folding the prefix at $pB/4$ and removing the multiples of $p$. It is zero at $p$ and one at $pu$ for an odd $u$ within one of $B/(2p)$. For the middle interval use $C(j)=[1/6<\|j/B\|<1/3]$. Folding the two endpoints gives $1+C(j/p)$ if $p=3$, which is nonconstant. At $p=5$ it gives $C(j)+C(j/p)$, zero at $p$ and one at $pu$ for an odd $B/30<u<B/15$, which exists since the interval has length greater than two. This proves the claim on prefixes.

## 6. The uniform bound

For $b=0,1$ apply the [sharp prime-power bound](linear.md). Now take $b\ge2$. In §§2–5 the exact conclusion forces one of the following inequalities at failure.

* For $PQ$ even, $N\le2\pi\sqrt Q$. Indeed the first and last units are $1,N/2-1$, and $\min(x,1/2-x)\ge 1/(2\pi\sqrt Q)$ by $\sin t\le t$.
* For odd product, $N\le4\pi Q$. Any four consecutive integers include two odds, at most one divisible by $p$. Thus the gap between $Nx$ and its reference has length at most four. But $P^2-\kappa Q$ is a nonzero multiple of four for $\kappa=1,3$ respectively. The derivative of $4\cos^2(\pi x)$ is bounded in magnitude by $4\pi$, so the distance in angle fractions is at least $1/(\pi Q)$.

If $Q\equiv2\pmod4$ and $b\ge3$, sample once at stride two. The sampled sequence has $4\mid Q'=Q^2$, so only the first inequality applies and $N/2\le2\pi Q$. At $b=2$ use [the paired test](half-step.md) for $a\ge2$ and [the single unit test](four-prime.md) for $a=1$, $p\ge5$. The remaining index 12 is below the threshold.

The small cases omitted when applying §5, including after sampling, have $p=3,5$, $a=1$, $2\le b\le5$. For $N>13Q$ there are just 63 admissible triples $(N,|P|,Q)$ in this box. All have witnesses. The [short enumeration](audit_small_halves.py) loops over $2\le Q\le\lfloor(N-1)/13\rfloor$ and $1\le |P|<2\sqrt Q$, requiring coprimality and $Q\nmid P^2$. This last condition is equivalent here to nontorsion by the rational trace of the root ratio. Remove from $|U_N|$ all factors shared with the discriminant or any earlier term by repeated gcd. In every case the remainder is nonsquare. Since $4\pi<13$, this completes the bound.

## Checks and limits

Run `python3 audit_small_halves.py` for both finite checks and samples of the two projections. [The larger-base check](audit_binary_lift.py) tests 659,624 angle cells and both wrong masks at 322 conductors. [The arithmetic check](audit_binary_arithmetic.py) uses 211,624 sequence-index pairs and 11,556 unit symbols, including 475 with the index prime dividing the norm. These checks supplement the proof. The argument leaves indices containing two distinct odd primes open in general. This is a paper proof with the partial Lean checks described in §1. We make no claim of priority. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and checks.
